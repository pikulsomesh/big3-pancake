import EvenSix.Turn
import EvenSix.Walk
import EvenEight.Two
import EvenFour.Main

/-! Six neighbours: either a closed walk gives a Hamilton cycle, or a neighbour of `P` shares a hexagon that
does not meet `P` with at most one other neighbour of `P`. -/

namespace EvenSix

universe u

open PathTheorem hiding ev
open HardCase TheoremD EvenEight EvenEight.Cert
open ReflEvenCore (quot_facts)
open VertexLink
open Explode (flag2 mk_one tri_unique BNorm)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

set_option maxRecDepth 100000 in
lemma cA_ok : proves qA cA wA = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma cB_ok : proves qB cB wB = true := by decide +kernel

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- On hexagons that do not meet `P`, a neighbour of `P` meets at most one other neighbour of `P`. -/
def One (a b : G) (D : Subgroup G) : Prop := ∀ p q q' : G ⧸ D, ∀ g g' : G, p ∈ nbrs a D → q ∈ nbrs a D →
  q' ∈ nbrs a D → ((1 : G) : G ⧸ D) ∉ tri a b D g → ((1 : G) : G ⧸ D) ∉ tri a b D g' → p ∈ tri a b D g →
  q ∈ tri a b D g → p ∈ tri a b D g' → q' ∈ tri a b D g' → p ≠ q → p ≠ q' → q = q'

/-- `a, b, c` invert the elements of `K`. -/
lemma inv_K (H : Pts a b c D) (I : Invs a b c) {z : G} (hz : ∀ x ∈ Subgroup.zpowers z, b * x * b = x⁻¹)
    (hz' : ∀ x ∈ Subgroup.zpowers z, c * x * c = x⁻¹) (ha : a * z * a ∈ Subgroup.zpowers z) :
    ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ Subgroup.zpowers z, s * x * s * x = 1 := by
  have a2 := I.a2
  have b2 := I.b2
  have a2' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, a2, one_mul]
  have b2' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, b2, one_mul]
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have hzz := Subgroup.mem_zpowers z
  have h1 : a * b * a * z * (a * b * a) = z⁻¹ := by
    have h := hz _ ha
    calc a * b * a * z * (a * b * a) = a * (b * (a * z * a) * b) * a := by simp only [mul_assoc]
      _ = a * (a * z * a)⁻¹ * a := by rw [h]
      _ = z⁻¹ := by simp only [mul_inv_rev, ia, mul_assoc, a2', a2, mul_one]
  have h2 : a * b * a * z * (a * b * a) = a * z * a := by
    rw [H.braid]
    have h := hz _ ((Subgroup.zpowers z).inv_mem ha)
    calc b * a * b * z * (b * a * b) = b * (a * (b * z * b) * a) * b := by simp only [mul_assoc]
      _ = b * (a * z * a)⁻¹ * b := by rw [hz _ hzz]; simp only [mul_inv_rev, ia, mul_assoc]
      _ = _ := by rw [h, inv_inv]
  have hza : a * z * a = z⁻¹ := h2.symm.trans h1
  have hall : ∀ x ∈ Subgroup.zpowers z, a * x * a = x⁻¹ := by
    rintro _ ⟨n, rfl⟩
    change a * z ^ n * a = (z ^ n)⁻¹
    have h := conj_zpow (i := n) (a := a) (b := z)
    rw [ia] at h
    rw [← h, hza, inv_zpow]
  rintro s (rfl | rfl | rfl) x hx
  · rw [hall x hx, inv_mul_cancel]
  · rw [hz x hx, inv_mul_cancel]
  · rw [hz' x hx, inv_mul_cancel]

/-- Words of rotations are inverted by `b` and `c`. -/
lemma inv_rot (I : Invs a b c) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) :
    b * x * b = x⁻¹ ∧ c * x * c = x⁻¹ := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  obtain ⟨n, rfl⟩ := hx
  change b * (b * c) ^ n * b = ((b * c) ^ n)⁻¹ ∧ c * (b * c) ^ n * c = ((b * c) ^ n)⁻¹
  constructor
  · have h := conj_zpow (i := n) (a := b) (b := b * c)
    rw [ib] at h
    rw [← h, ← inv_zpow]; congr 1
    rw [mul_inv_rev, ib, ic, ← mul_assoc b b, I.b2, one_mul]
  · have h := conj_zpow (i := n) (a := c) (b := b * c)
    rw [ic] at h
    rw [← h, ← inv_zpow]; congr 1
    rw [mul_inv_rev, ib, ic, mul_assoc, mul_assoc, I.c2, mul_one]

/-- **Six neighbours.** -/
theorem ham_or_one [Fintype G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hv : Even (Nat.card (G ⧸ D))) (hd : (nbrs a D).ncard = 6) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨ One a b D := by
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  obtain ⟨K, hnorm, hin, hKe⟩ := kernel_facts H I xa xb xc hrot
  have hcard : 6 * Nat.card K = Nat.card D := by rw [hKe, ← hd]; exact Explode.card_nbrs (D := D) ha2
  have hDm : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
  rw [← H.D_eq] at hDm
  have hKpos : 0 < Nat.card K := Nat.card_pos
  have hbcK : b * c ∉ K := fun h => by
    have h4 : orderOf (b * c) ≤ Nat.card K := by
      rw [← Nat.card_zpowers]
      exact Subgroup.card_le_of_le ((Subgroup.zpowers_le).2 h)
    omega
  let π : G →* G ⧸ K := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = K := QuotientGroup.ker_mk' _
  have hkr : ∀ x ∈ π.ker, x ∈ Subgroup.zpowers (b * c) := by
    rw [hk]; exact fun x hx => hrot x ((hin x).1 hx).1 ((hin x).1 hx).2
  obtain ⟨Iq, Hq, hKD, χq, hχ⟩ := quot_facts H I xa xb xc hπ hkr (by rwa [hk])
  have hvq : Nat.card ((G ⧸ K) ⧸ D.map π) = Nat.card (G ⧸ D) := Subgroup.index_map_eq _ hπ hKD
  have hback : ∀ x, π x ∈ D.map π → x ∈ D := by
    rintro x ⟨y, hy, h⟩
    have h1 : y⁻¹ * x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    exact (D.mul_mem_cancel_left (D.inv_mem hy)).1 (hKD h1)
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
  have hQ : Nat.card (G ⧸ K) = Nat.card (G ⧸ D) * 6 := by
    refine Nat.eq_of_mul_eq_mul_right hKpos ?_
    rw [← h1, h2, ← hcard, mul_assoc]
  have hm : orderOf (π b * π c) = 3 := by
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.map π)
    rw [hvq, hQ] at h3
    have h5 := Nat.eq_of_mul_eq_mul_left Nat.card_pos h3
    have h6 : Nat.card (Subgroup.closure {π b, π c}) = 2 * orderOf (π b * π c) := card_dihedral Iq
    rw [← Hq.D_eq, ← h5] at h6
    omega
  have hfree : ∀ x ∈ D.map π, π a * x * π a ∈ D.map π → x = 1 := by
    rintro _ ⟨x, hx, rfl⟩ h
    rw [← map_mul, ← map_mul] at h
    have h1 : x ∈ π.ker := by rw [hk, hin]; exact ⟨hx, hback _ h⟩
    exact h1
  have hv8 : 8 ≤ Nat.card (G ⧸ D) := by
    have h1 : ((1 : G) : G ⧸ D) ∉ nbrs a D := by
      rintro ⟨x, hx, h⟩
      exact H.ne1 x (by rw [← h]; exact mk_one H hx)
    have h2 := Set.ncard_insert_of_notMem h1 (Set.toFinite _)
    have h3 : (insert ((1 : G) : G ⧸ D) (nbrs a D)).ncard ≤ Nat.card (G ⧸ D) := Set.ncard_le_card _
    rw [h2, hd] at h3
    obtain ⟨j, hj⟩ := hv; omega
  -- the generator of `K`
  have hzK : (b * c) ^ 3 ∈ K := by
    rw [← hk, MonoidHom.mem_ker, map_pow, map_mul, ← hm, pow_orderOf_eq_one]
  have hKz : K = Subgroup.zpowers ((b * c) ^ 3) := by
    refine (Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hzK) ?_).symm
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (by norm_num) (Dvd.intro (Nat.card K) (by omega))]
    omega
  have hinv : ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ K, s * x * s * x = 1 := by
    have h3 : ∀ x ∈ Subgroup.zpowers ((b * c) ^ 3), x ∈ Subgroup.zpowers (b * c) := fun x hx =>
      hkr x (by rw [hk, hKz]; exact hx)
    intro s hs x hx
    rw [hKz] at hx
    refine inv_K H I (fun x hx => (inv_rot I (h3 x hx)).1) (fun x hx => (inv_rot I (h3 x hx)).2) ?_ s hs x hx
    have := hnorm.conj_mem _ hzK a
    rwa [ia, hKz] at this
  have z_eq : ev a b c [1, 2, 1, 2, 1, 2] = (b * c) ^ 3 := by
    simp only [ev, lt, List.map, List.prod_cons, List.prod_nil, mul_one, pow_succ, pow_zero, one_mul, mul_assoc]
  have ab_eq : ev a b c [0, 1, 0, 1, 0, 1] = 1 := by
    have h3 : a * b * a = b * a * b := by simpa [mul_assoc] using H.braid
    simp only [ev, lt, List.map, List.prod_cons, List.prod_nil, mul_one]
    calc a * (b * (a * (b * (a * b)))) = (a * b * a) * (b * a * b) := by group
      _ = (a * b * a) * (a * b * a) := by rw [h3]
      _ = a * b * (a * a) * b * a := by group
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  -- the closed walk
  have walk : ∀ (Cq Cz : Cert) (W R l : List ℕ), (Cq.ok && noLoop Cq && onWalk Cq W) = true →
      (∀ i < 48, W.getD i 0 < 3) → Cq.rels = [[0, 1, 0, 1, 0, 1], [1, 2, 1, 2, 1, 2], R] →
      Cz.rels = [[0, 1, 0, 1, 0, 1], [0, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2], 0 :: (R ++ 0 :: R),
        1 :: (R ++ 1 :: R), 2 :: (R ++ 2 :: R), W] → Cz.words.getD 0 [] = [] →
      proves Cz l [1, 2, 1, 2, 1, 2] = true → ev a b c R ∈ K → ev a b c W ∈ K →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    intro Cq Cz W R l h3 h4 h5 h6 h7 h8 hR hW
    have hL : K = Subgroup.zpowers (ev a b c W) := by
      refine le_antisymm ?_ ((Subgroup.zpowers_le).2 hW)
      set L := Subgroup.zpowers (ev a b c W) with hLdef
      have hLK : L ≤ K := (Subgroup.zpowers_le).2 hW
      have hLs : ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ L, s * x * s⁻¹ ∈ L := by
        intro s hs x hx
        have h9 := hinv s hs x (hLK hx)
        have h10 : s⁻¹ = s := by
          rcases hs with rfl | rfl | rfl
          exacts [ia, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
        rw [h10, eq_inv_of_mul_eq_one_left h9]; exact L.inv_mem hx
      have hLn : L.Normal := by
        refine ⟨fun x hx g => ?_⟩
        have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [H.gen]; trivial
        induction hg using Subgroup.closure_induction_left generalizing x with
        | one => simpa using hx
        | mul_left s hs g _ ih =>
          rw [show s * g * x * (s * g)⁻¹ = s * (g * x * g⁻¹) * s⁻¹ by group]
          exact hLs s hs _ (ih x hx)
        | inv_mul_cancel s hs g _ ih =>
          have h10 : s⁻¹ = s := by
            rcases hs with rfl | rfl | rfl
            exacts [ia, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
          rw [show s⁻¹ * g * x * (s⁻¹ * g)⁻¹ = s⁻¹ * (g * x * g⁻¹) * s⁻¹⁻¹ by group, h10]
          exact hLs s hs _ (ih x hx)
      let ψ : G →* G ⧸ L := QuotientGroup.mk' L
      have hψ : ∀ {x}, ψ x = 1 ↔ x ∈ L := fun {x} => QuotientGroup.eq_one_iff x
      have sq : ∀ {x : G}, x * x = 1 → ψ x * ψ x = 1 := fun h => by rw [← map_mul, h, map_one]
      have tw : ∀ (s : ℕ) (x : List ℕ), lt a b c s ∈ ({a, b, c} : Set G) → ev a b c x ∈ K →
          ev a b c (s :: (x ++ s :: x)) = 1 := fun s x hs hx => by
        rw [ev_cons, ev_append, ev_cons, ← hinv _ hs _ hx]; simp only [mul_assoc]
      have h11 := proves_sound (sq I.a2) (sq I.b2) (sq I.c2) Cz (l := l) (w := [1, 2, 1, 2, 1, 2])
        (fun r hr => by
          rw [← ev_map, hψ]
          rw [h6] at hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ab_eq]; exact L.one_mem
          · have := tw 0 [1, 2, 1, 2, 1, 2] (by simp [lt]) (by rw [z_eq]; exact hzK)
            change ev a b c (0 :: ([1, 2, 1, 2, 1, 2] ++ 0 :: [1, 2, 1, 2, 1, 2])) ∈ L
            rw [this]; exact L.one_mem
          · rw [tw 0 R (by simp [lt]) hR]; exact L.one_mem
          · rw [tw 1 R (by simp [lt]) hR]; exact L.one_mem
          · rw [tw 2 R (by simp [lt]) hR]; exact L.one_mem
          · exact Subgroup.mem_zpowers _) h7 h8
      rw [← ev_map, hψ, z_eq] at h11
      rw [hKz]; exact (Subgroup.zpowers_le).2 h11
    exact (ham_of_walk I H.gen K Cq W h3 h4 (fun r hr => by
      rw [h5] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [ab_eq]; exact K.one_mem
      · rw [z_eq]; exact hzK
      · exact hR) (by omega) hL).2
  -- the walk is closed modulo `K`
  have closed : ∀ (Cq : Cert) (W R : List ℕ) (l : List ℕ), proves Cq l W = true →
      Cq.words.getD 0 [] = [] → Cq.rels = [[0, 1, 0, 1, 0, 1], [1, 2, 1, 2, 1, 2], R] →
      ev a b c R ∈ K → ev a b c W.reverse ∈ K := by
    intro Cq W R l h3 h4 h5 hR
    rw [ev_reverse I.a2 I.b2 I.c2]
    refine K.inv_mem ?_
    have := proves_sound Iq.a2 Iq.b2 Iq.c2 Cq (l := l) (w := W) (fun r hr => by
      rw [← ev_map]
      change _ ∈ π.ker
      rw [hk]
      rw [h5] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [ab_eq]; exact K.one_mem
      · rw [z_eq]; exact hzK
      · exact hR) h4 h3
    rw [← ev_map] at this
    rw [← hk]; exact this
  by_cases hA : ev (π a) (π b) (π c) (rel3 2 3 4) = 1
  · left
    have hR : ev a b c (rel3 2 3 4) ∈ K := by rw [← ev_map] at hA; rw [← hk]; exact hA
    exact walk qA zA wA.reverse _ gA qA_ok (by decide) rfl rfl rfl zA_ok hR
      (closed qA _ _ cA cA_ok rfl rfl hR)
  by_cases hB : ev (π a) (π b) (π c) (rel3 2 4 5) = 1
  · left
    have hR : ev a b c (rel3 2 4 5) ∈ K := by rw [← ev_map] at hB; rw [← hk]; exact hB
    exact walk qB zB wB.reverse _ gB qB_ok (by decide) rfl rfl rfl zB_ok hR
      (closed qB _ _ cB cB_ok rfl rfl hR)
  right
  obtain ⟨r, hr⟩ := turn6 Hq Iq hm (χ := χq) (by rw [hχ, xa]) (by rw [hχ, xb]) (by rw [hχ, xc]) hfree
    (by rw [hvq]; omega) (by
      rw [hvq, hQ]
      obtain ⟨j, hj⟩ := hv
      rcases (by omega : Nat.card (G ⧸ D) = 8 ∨ 9 < Nat.card (G ⧸ D)) with h | h
      · right; rw [h]; norm_num
      · exact Or.inl h) hA hB
  have same : ∀ x ∈ D, ∀ y ∈ D, π x = π y → ((x * a : G) : G ⧸ D) = (y * a : G) := by
    intro x _ y _ h
    have h1 : x⁻¹ * y ∈ K := by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    refine QuotientGroup.eq.2 ?_
    rw [show (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a by rw [mul_inv_rev, ia]; group]
    exact ((hin _).1 h1).2
  have hnrm : BNorm a b D := by
    obtain ⟨n, R, -⟩ := Explode.exists_rots H hrot
    exact Explode.bnorm H R
  have turn : ∀ x ∈ D, ∀ q ∈ nbrs a D, ∀ g, ((1 : G) : G ⧸ D) ∉ tri a b D g →
      ((x * a : G) : G ⧸ D) ∈ tri a b D g → q ∈ tri a b D g → ((x * a : G) : G ⧸ D) ≠ q →
      ∃ y ∈ D, q = ((y * a : G) : G ⧸ D) ∧ π (x⁻¹ * y) = r := by
    rintro x hx q ⟨y, hy, hq⟩ g h1 h2 h3 h4
    refine ⟨y, hy, hq, hr _ (Subgroup.mem_map_of_mem π (D.mul_mem (D.inv_mem hx) hy)) (fun h => h4 ?_)
      (fun h => h1 ?_) ?_⟩
    · rw [hq]; refine same x hx y hy ?_
      rw [map_mul, map_inv] at h; exact inv_mul_eq_one.1 h
    · have h5 : q = ((x * b * a : G) : G ⧸ D) := by
        rw [hq]; refine same y hy (x * b) (D.mul_mem hx H.b_mem) ?_
        rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at h
        rw [h, map_mul]
      have h6 : tri a b D g = tri a b D x := tri_unique H hnrm h4 h2 h3 (by simp [tri])
        (by rw [h5]; simp [tri])
      rw [h6, tri, mk_one H hx]; simp
    · obtain ⟨f, k1, k2, -⟩ := flag2 H h2 h3 h4
      have m1 : (x * a)⁻¹ * f ∈ D := QuotientGroup.eq.1 k1.symm
      have m2 : (y * a)⁻¹ * (f * a) ∈ D := QuotientGroup.eq.1 (by rw [k2, hq])
      refine ⟨_, Subgroup.mem_map_of_mem π m1, _, Subgroup.mem_map_of_mem π (D.inv_mem m2), ?_⟩
      simp only [← map_mul]
      congr 1
      simp only [mul_inv_rev, ia, inv_inv, mul_assoc]
      simp only [← mul_assoc a a, ha2, one_mul, mul_inv_cancel_left, inv_mul_cancel_left]
  rintro p q q' g g' ⟨x, hx, rfl⟩ hq hq' h1 h1' h2 h3 h2' h3' h4 h4'
  obtain ⟨y, hy, rfl, e⟩ := turn x hx q hq g h1 h2 h3 h4
  obtain ⟨y', hy', rfl, e'⟩ := turn x hx q' hq' g' h1' h2' h3' h4'
  refine same y hy y' hy' ?_
  rw [map_mul] at e e'
  exact mul_left_cancel (e.trans e'.symm)

end EvenSix
