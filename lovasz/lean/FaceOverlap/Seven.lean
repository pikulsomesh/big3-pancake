import FaceOverlap.Six
import FaceOverlap.Four
import HardCase.EdgeTransitive

/-! Theorem 7 of `lovasz/FACE_OVERLAP.md`: a face that leaves any number of cycles. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem
open TheoremD (Invs)
open HardCase.Pts (Kept)
open FaceAny (Arc)
open FaceSmall (unit unit_mul)
open Face (KK Rep0)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} [Fintype G]

/-- Triples with exactly one point in `Z`, from the numbers of neighbours in `Z` of the points of `Z`. -/
lemma single_ge (H : Pts a b c D) (Z : Finset (G ⧸ D)) :
    Z.card * (3 * Nat.card D) ≤ single a b D Z + unit a D * ∑ x ∈ Z, zeta a Z x := by
  have h1 : unit a D * ∑ x ∈ Z, zeta a Z x = ∑ g : G, ntr a b D Z g * (ntr a b D Z g - 1) := by
    have e1 : ∀ x ∈ Z, unit a D * zeta a Z x =
        ∑ g : G, if x ∈ tri a b D g then ntr a b D Z g - 1 else 0 := by
      intro x hx
      have e2 : ∀ g : G, (if x ∈ tri a b D g then ntr a b D Z g - 1 else 0) =
          ∑ y ∈ Z.erase x, if x ∈ tri a b D g ∧ y ∈ tri a b D g then 1 else 0 := by
        intro g
        by_cases h : x ∈ tri a b D g
        · rw [ite_eq_left h, ntr]
          simp only [h, true_and]
          rw [← card_filter, ← card_erase_of_mem (mem_filter.2 ⟨h, hx⟩ : x ∈ (tri a b D g).filter fun p => p ∈ Z)]
          congr 1; ext y; simp only [mem_erase, mem_filter]; tauto
        · simp [h]
      rw [sum_congr rfl fun g _ => e2 g, sum_comm]
      simp only [← card_filter]
      have e3 : zeta a Z x = ((Z.erase x).filter fun y => Arc a D x y).card := by
        rw [zeta]; congr 1; ext y; simp only [mem_erase, mem_filter]
        exact ⟨fun h => ⟨⟨fun e => arc_irr H x (e ▸ h.2), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      have e4 : ∑ y ∈ Z.erase x, (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card =
          unit a D * ((Z.erase x).filter fun y => Arc a D x y).card := by
        rw [sum_congr rfl fun y hy => cod_arc H x y (ne_of_mem_erase hy).symm, ← sum_filter, sum_const,
          smul_eq_mul, mul_comm]
      rw [e3, ← e4]
    rw [mul_sum, sum_congr rfl e1, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, ntr]
    congr 2; ext x; simp only [mem_filter, and_comm]
  have h2 : single a b D Z = ∑ g : G, if Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z then 1 else 0 := by
    rw [single, card_filter]
  rw [h1, h2, ← ntr_sum H, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have e : Kept a b D Z g ↔ ntr a b D Z g ≤ 1 := by unfold Kept ntr; congr!
  simp only [e, ntr_pos]
  have h3 : ntr a b D Z g ≤ 3 := (card_filter_le _ _).trans (H.tri_card g).le
  generalize ntr a b D Z g = i at *
  interval_cases i <;> simp

/-- a bound for the triples with exactly one point in `Z` when no point of `Z` has more than `J` neighbours there -/
lemma single_ge' (H : Pts a b c D) (Z : Finset (G ⧸ D)) {J : ℕ} (hJ : ∀ x ∈ Z, zeta a Z x ≤ J) :
    Z.card * ((nbrs a D).ncard * unit a D) ≤ 2 * single a b D Z + 2 * (Z.card * J) * unit a D := by
  have h1 := single_ge H Z
  have h2 := sum_le_card_nsmul Z _ _ hJ
  rw [smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_left (unit a D) h2
  rw [← unit_mul]
  nlinarith

end

/-- **Lemma 6, the number of faces.** If there are at least `l² + 2.2 l` points in `G/N`, enough faces are
disjoint from the given one. -/
lemma away_ge {G : Type u} [Group G] [Fintype G] {a c : G} {D : Subgroup G} (N : Subgroup G) [N.Normal]
    (hcD : (c : G ⧸ N) ∈ im N D) (hc : (c : G ⧸ N) ≠ 1) {Y : Finset ((G ⧸ N) ⧸ im N D)} {l : ℕ} (hY : Y.card = l)
    (hE : Nat.card (im N (Subgroup.closure ({a, c} : Set G))) = 2 * l)
    (hv : 5 * l ^ 2 + 11 * l ≤ 5 * Nat.card ((G ⧸ N) ⧸ im N D)) :
    11 * Nat.card (im N D) ≤ 10 * (away N a c D Y).card := by
  set E := im N (Subgroup.closure ({a, c} : Set G)) with hEd
  have hcE : (c : G ⧸ N) ∈ E := ⟨c, Subgroup.subset_closure (by simp), rfl⟩
  have h1 : 2 * (away N a c D Y)ᶜ.card ≤ (univ.filter fun x : G ⧸ N => (x : (G ⧸ N) ⧸ im N D) ∈ Y).card := by
    have h : ∀ F ∈ (away N a c D Y)ᶜ, 2 ≤ ((univ.filter fun x : G ⧸ N => (x : (G ⧸ N) ⧸ im N D) ∈ Y).filter
        fun x : G ⧸ N => (x : (G ⧸ N) ⧸ E) = F).card := by
      intro F hF
      simp only [away, mem_compl, mem_filter, mem_univ, true_and] at hF
      push Not at hF
      obtain ⟨x, hx1, hx2⟩ := hF
      have hne : x ≠ x * c := fun e => hc (by simpa using e.symm)
      rw [← card_pair hne]
      refine card_le_card fun y hy => ?_
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hx2⟩, hx1⟩
      · rw [mem_singleton.1 hy]
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · rwa [QuotientGroup.mk_mul_of_mem x hcD]
        · rw [QuotientGroup.mk_mul_of_mem x hcE]; exact hx1
    have h2 := card_nsmul_le_sum _ _ _ h
    have h3 := sum_card_fiberwise_eq_card_filter (univ.filter fun x : G ⧸ N => (x : (G ⧸ N) ⧸ im N D) ∈ Y)
      (away N a c D Y)ᶜ fun x : G ⧸ N => (x : (G ⧸ N) ⧸ E)
    rw [smul_eq_mul, mul_comm] at h2
    exact (h2.trans (le_of_eq (by convert h3))).trans (card_filter_le _ _)
  have h2 : (univ.filter fun x : G ⧸ N => (x : (G ⧸ N) ⧸ im N D) ∈ Y).card = Y.card * Nat.card (im N D) := by
    have hm : Set.MapsTo (fun x : G ⧸ N => (x : (G ⧸ N) ⧸ im N D))
        (univ.filter fun x : G ⧸ N => (x : (G ⧸ N) ⧸ im N D) ∈ Y) Y := fun x hx => by simpa using hx
    rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine card_bij (fun (d : im N D) _ => g * d.1) (fun d _ => ?_) (fun _ _ _ _ e => Subtype.ext (mul_left_cancel e))
      fun x hx => ⟨⟨g⁻¹ * x, QuotientGroup.eq.1 (mem_filter.1 hx).2.symm⟩, mem_univ _, mul_inv_cancel_left _ _⟩
    have e : ((g * d.1 : G ⧸ N) : (G ⧸ N) ⧸ im N D) = g := QuotientGroup.mk_mul_of_mem g d.2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, by rw [e]; exact hp⟩, e⟩
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (im N D)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup E, hE, Nat.card_eq_fintype_card (α := (G ⧸ N) ⧸ E),
    ← card_add_card_compl (away N a c D Y)] at h3
  rw [h2, hY] at h1
  have hpos : 0 < l := by
    have : 0 < Nat.card E := Nat.card_pos
    omega
  generalize Nat.card ((G ⧸ N) ⧸ im N D) = v at *
  generalize Nat.card (im N D) = q at *
  generalize (away N a c D Y).card = f at *
  generalize (away N a c D Y)ᶜ.card = m at *
  refine Nat.le_of_mul_le_mul_left (?_ : (2 * l) * (11 * q) ≤ (2 * l) * (10 * f)) (by omega)
  have h4 := Nat.mul_le_mul_right q hv
  have h5 := Nat.mul_le_mul_left l h1
  nlinarith

/-- **Theorem 7** of `lovasz/FACE_OVERLAP.md`. A finite group `G` is generated by distinct involutions
`a, b, c` with `(ab)³ = 1`, and `|ac|` is even. `K = ⟨ac⟩ ∩ ⟨bc⟩` has `k` elements and
`(bc)^(|bc|/k) = (ac)^u`. Let `N` be the largest normal subgroup of `G` in `⟨ac⟩`. In `G/N` let `l` be the
order of `ac`, let the points be the cosets of `⟨b, c⟩` and let `d ≥ 40` be the number of neighbours of a
point. Let `l ≤ 4d/9 - 40/9`. If `N` is larger than `K`, let `l ≥ 4` and let there be at least `l² + 2.2 l`
points in `G/N`, or at least `2.2 m` faces of `G/N` that are disjoint from the face `⟨a, c⟩`, where `m` is the
order of `bc` in `G/N`.

In `G` let `Z` be the set of points of the face `⟨a, c⟩`, let `2n` be the number of neighbours of a point, let
every point outside `Z` have at most `zmax` neighbours in `Z`, and let `z` be the number of units of triples
with exactly one point in `Z`. The face leaves `g = gcd(k, u - 1)` cycles. If `g = 1`, or if
`z/n ≥ max(4, g, (2g/(g - 1)) n/(n - zmax))`, the Cayley graph of `G` for `a, b, c` has a Hamilton cycle. There
is no condition on the parity of `l`, `|Z|` or the number of points. -/
theorem theorem7 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c)))
    (u : ℤ) (k l d g zmax : ℕ) (n z : ℚ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hg : Int.gcd k (u - 1) = g)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : (nbrs (a : G ⧸ N) (im N (Subgroup.closure {b, c}))).ncard = d) (h40 : 40 ≤ d) (hld : 9 * l + 40 ≤ 4 * d)
    (hfaces : N ≤ Subgroup.zpowers (b * c) ∨ 4 ≤ l ∧
      (5 * l ^ 2 + 11 * l ≤ 5 * Nat.card ((G ⧸ N) ⧸ im N (Subgroup.closure {b, c})) ∨
        11 * orderOf ((b * c : G) : G ⧸ N) ≤ 5 * Nat.card {F : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G)) //
          ∀ x : G ⧸ N, (x : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G))) = F →
            ∀ y ∈ im N (Subgroup.closure ({a, c} : Set G)),
              (x : (G ⧸ N) ⧸ im N (Subgroup.closure {b, c})) ≠ y}))
    (Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)))
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = p)
    (hn : n = (nbrs a (Subgroup.closure {b, c})).ncard / 2) (hzmax : ∀ p ∉ Z, zeta a Z p ≤ zmax)
    (hz : z = single a b (Subgroup.closure {b, c}) Z / unit a (Subgroup.closure {b, c}))
    (hgz : g = 1 ∨ g * n ≤ z ∧ 2 * n ^ 2 * g ≤ (g - 1) * (n - zmax) * z ∧ 4 * n ≤ z) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c
  swap
  · push Not at hrefl
    obtain ⟨i, j, h⟩ := hrefl
    exact cycle_of_reflection ha hb hc hab hac hbc hgen h3 h
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) with hv | hv
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 (Nat.not_even_iff_odd.2 hv)
  subst hk
  have R : Rep0 a b c u := ⟨I, hu, hrefl⟩
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  have hKn := normal_K hgen I
  have hN' : N ≤ Subgroup.zpowers (a * c) := hN ▸ Subgroup.normalCore_le _
  have hcR : c ∉ Subgroup.zpowers (a * c) := by
    rintro ⟨i, hi⟩
    exact hrefl i 0 (by rw [zpow_zero, one_mul]; exact hi)
  have haR : a ∉ Subgroup.zpowers (a * c) := fun h => hcR (by
    have := Subgroup.mul_mem _ (Subgroup.inv_mem _ h) (Subgroup.mem_zpowers (a * c))
    rwa [inv_mul_cancel_left] at this)
  have hbR : b ∉ Subgroup.zpowers (a * c) := by
    rintro ⟨i, hi⟩
    exact hrefl i 1 (by rw [zpow_one, mul_assoc, I.c2, mul_one]; exact hi)
  have haD : (a : G ⧸ N) ∉ im N (Subgroup.closure {b, c}) := notMem_of_degree (by omega)
  obtain ⟨hK, HQ, Y, hYm, hYc, hYG⟩ := quot_face I hgen HX N hN' (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left)
    hrefl _ rfl haD
  have H : Pts a b c (Subgroup.closure {b, c}) := ⟨HX, I.c2, rfl, hgen, fun h => haD ⟨a, h, rfl⟩⟩
  obtain rfl : Z = above N Y := by
    ext p; rw [hZ, mem_above, hYG]
  rw [hl] at hYc
  -- degrees
  have hdd : d ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := by
    have h1 : Arc (a : G ⧸ N) (im N (Subgroup.closure ({b, c} : Set G)))
        (below N ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)))
        (below N ((1 * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G))) := arc_below N ⟨1, rfl, rfl⟩
    have h2 := fib_mul N h1
    rw [hd] at h2
    refine Nat.le_of_dvd (Nat.pos_of_ne_zero fun h => ?_) ⟨_, h2.symm⟩
    have h3 := unit_mul (a := a) (D := Subgroup.closure ({b, c} : Set G))
    rw [h] at h3
    have : 0 < Nat.card (Subgroup.closure ({b, c} : Set G)) := Nat.card_pos
    omega
  have hzb : ∀ t : ℕ, d * t ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard * l →
      9 * t + 40 ≤ 4 * (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := by
    intro t ht
    generalize (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard = e at *
    refine Nat.le_of_mul_le_mul_left (?_ : d * (9 * t + 40) ≤ d * (4 * e)) (by omega)
    have := Nat.mul_le_mul_left e hld
    nlinarith
  have hz1 : ∀ p, 9 * zeta a (above N Y) p + 40 ≤ 4 * (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := fun p => by
    have := zeta_above N (a := a) Y p
    rw [hd, hYc] at this
    exact hzb _ this
  have hYpos : 0 < (above N Y).card := card_pos.2 ⟨((1 : G) : G ⧸ _), (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
  -- condition (H3)
  have hH3 : 0 < single a b (Subgroup.closure {b, c}) (above N Y) := by
    have h1 := single_ge H (above N Y)
    have h2 := sum_le_sum fun x (_ : x ∈ above N Y) => hz1 x
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, ← mul_sum] at h2
    have h3 := unit_mul (a := a) (D := Subgroup.closure ({b, c} : Set G))
    have h4 := unit_pos (a := a) (D := Subgroup.closure ({b, c} : Set G))
    have h5 := Nat.mul_le_mul_left (unit a (Subgroup.closure ({b, c} : Set G))) h2
    have h6 := Nat.mul_pos hYpos h4
    generalize (above N Y).card = x at *
    generalize (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard = e at *
    generalize unit a (Subgroup.closure ({b, c} : Set G)) = w at *
    generalize ∑ x ∈ above N Y, zeta a (above N Y) x = s at *
    have h7 : 2 * (x * (3 * Nat.card (Subgroup.closure ({b, c} : Set G)))) = x * (e * w) := by rw [← h3]; ring
    by_contra h
    have h : single a b (Subgroup.closure {b, c}) (above N Y) = 0 := by omega
    rw [h, zero_add] at h1
    nlinarith
  obtain ⟨g0, hg0⟩ := card_pos.1 hH3
  -- the faces
  have hor : (∀ n ∈ N, ∀ p : G ⧸ Subgroup.closure ({b, c} : Set G), n • p = p) ∨
      4 ≤ Y.card ∧ 11 * Nat.card (im N (Subgroup.closure ({b, c} : Set G))) ≤
        10 * (away N a c (Subgroup.closure ({b, c} : Set G)) Y).card := by
    refine hfaces.imp (fun h n hn p => ?_) fun ⟨h4, h⟩ => ⟨hYc ▸ h4, ?_⟩
    · refine fix_smul N hK hn ?_ p
      obtain ⟨i, hi⟩ := h hn
      exact (mem_dihedral I.b2 I.c2).2 ⟨i, Or.inl hi.symm⟩
    · have sq : ∀ x : G, x * x = 1 → (x : G ⧸ N) * (x : G ⧸ N) = 1 := fun x hx => by
        rw [← QuotientGroup.mk_mul, hx]; rfl
      have hne : ∀ x : G, x ∉ Subgroup.zpowers (a * c) → (x : G ⧸ N) ≠ 1 := fun x hx h =>
        hx (hN' ((QuotientGroup.eq_one_iff x).1 h))
      have him : ∀ x y : G, im N (Subgroup.closure ({x, y} : Set G)) = Subgroup.closure {(x : G ⧸ N), (y : G ⧸ N)} :=
        fun x y => by rw [im, MonoidHom.map_closure, Set.image_pair]; rfl
      rcases h with h | h
      · refine away_ge N ⟨c, Subgroup.subset_closure (by simp), rfl⟩ (hne c hcR) hYc ?_ h
        rw [him, card_two_involutions (sq a I.a2) (sq c I.c2) (hne a haR) (hne c hcR), ← QuotientGroup.mk_mul, hl]
      · have e1 : Nat.card (im N (Subgroup.closure ({b, c} : Set G))) = 2 * orderOf ((b * c : G) : G ⧸ N) := by
          rw [him, card_two_involutions (sq b I.b2) (sq c I.c2) (hne b hbR) (hne c hcR), ← QuotientGroup.mk_mul]
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
        have e2 : (away N a c (Subgroup.closure ({b, c} : Set G)) Y) =
            univ.filter fun F : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G)) =>
              ∀ x : G ⧸ N, (x : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G))) = F →
                ∀ y ∈ im N (Subgroup.closure ({a, c} : Set G)),
                  (x : (G ⧸ N) ⧸ im N (Subgroup.closure {b, c})) ≠ y := by
          refine filter_congr fun F _ => forall_congr' fun x => imp_congr_right fun _ => ?_
          rw [hYm]
          push Not
          constructor
          · rintro h _ ⟨e, he, rfl⟩; exact (h e he).symm
          · intro h e he; exact (h _ ⟨e, he, rfl⟩).symm
        rw [e1, e2]
        omega
  -- the number of cycles
  have hg' : Int.gcd (orderOf (a * c)) (u - 1) = g := by
    rw [← hg, ← Nat.div_mul_cancel (Rep0.card_dvd (a := a) (b := b) (c := c)).1]
    have h1 : IsCoprime ((orderOf (a * c) / Nat.card (KK a b c) : ℕ) : ℤ) (u - 1) := by
      obtain ⟨t, ht⟩ := R.dvd_u
      exact ⟨t, -1, by rw [mul_comm t, ← ht]; ring⟩
    exact Nat.Coprime.gcd_mul_left_cancel _ (Int.isCoprime_iff_gcd_eq_one.1 h1)
  have hdq : (40 : ℚ) ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := by exact_mod_cast h40.trans hdd
  have hz1q : ∀ p, 9 * (zeta a (above N Y) p : ℚ) + 40 ≤ 4 * (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard :=
    fun p => by exact_mod_cast hz1 p
  refine hamilton_of_conditions R hZ H hv heven (h40.trans hdd)
    (m := min zmax ((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 2 - 4))
    (le_min (Nat.cast_nonneg _) (by linarith)) (min_le_right _ _)
    (fun p hp => le_min (by exact_mod_cast hzmax p hp) (by have := hz1q p; linarith))
    (fun W hW k1 k2 => cut6 N H HQ I hN' hK haR hYm (hd ▸ h40) (hd ▸ hdd) (by rw [hYc, hd]; exact hld) hor hW k1 k2)
    ⟨g0, (mem_filter.1 hg0).2⟩ g hg' z n hz hn (hgz.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2.trans ?_, k3⟩)
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  rcases Nat.eq_zero_or_pos g with rfl | hgp
  · have h1 : n = 0 ∨ z = 0 := by
      have hn0 : 0 < n := by rw [hn]; linarith
      by_contra h
      push Not at h
      -- `g = gcd(k, u - 1)` is positive
      have : Int.gcd (Nat.card (KK a b c) : ℤ) (u - 1) ≠ 0 := by
        rw [Ne, Int.gcd_eq_zero_iff]; exact fun h => Rep0.kpos.ne' (by exact_mod_cast h.1)
      exact this hg
    rcases h1 with h1 | h1
    · rw [hn] at h1; linarith
    · rw [h1]; simp
  · have h1 : (1 : ℚ) ≤ g := by exact_mod_cast hgp
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) hz0
    linarith [min_le_left (zmax : ℚ) ((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 2 - 4)]

/-- **The remark after Theorem 7.** With `G`, `N`, `l`, `d`, `k`, `u`, `g` and the conditions on `G/N` as in
`theorem7`: if every point has at most `n/2` neighbours on the face (`J ≤ n/2` for the points on it and
`zmax ≤ n/2` for the others, where `2n` is the number of neighbours of a point) and the face visits at least
`max(16, 2g)` points, there is a Hamilton cycle. -/
theorem theorem7_half {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c)))
    (u : ℤ) (k l d g : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hg : Int.gcd k (u - 1) = g)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : (nbrs (a : G ⧸ N) (im N (Subgroup.closure {b, c}))).ncard = d) (h40 : 40 ≤ d) (hld : 9 * l + 40 ≤ 4 * d)
    (hfaces : N ≤ Subgroup.zpowers (b * c) ∨ 4 ≤ l ∧
      (5 * l ^ 2 + 11 * l ≤ 5 * Nat.card ((G ⧸ N) ⧸ im N (Subgroup.closure {b, c})) ∨
        11 * orderOf ((b * c : G) : G ⧸ N) ≤ 5 * Nat.card {F : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G)) //
          ∀ x : G ⧸ N, (x : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G))) = F →
            ∀ y ∈ im N (Subgroup.closure ({a, c} : Set G)),
              (x : (G ⧸ N) ⧸ im N (Subgroup.closure {b, c})) ≠ y}))
    (hzeta : ∀ Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)), IsFace a c (Subgroup.closure {b, c}) Z →
      ∀ p, 4 * zeta a Z p ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard)
    (hgl : g = 1 ∨ 16 ≤ orderOf (a * c) / k ∧ 2 * g ≤ orderOf (a * c) / k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c
  swap
  · push Not at hrefl
    obtain ⟨i, j, h⟩ := hrefl
    exact cycle_of_reflection ha hb hc hab hac hbc hgen h3 h
  subst hk
  have R : Rep0 a b c u := ⟨I, hu, hrefl⟩
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  have hKn := normal_K hgen I
  have haD : (a : G ⧸ N) ∉ im N (Subgroup.closure {b, c}) := notMem_of_degree (by omega)
  obtain ⟨hK, HQ, Y, hYm, hYc, hYG⟩ := quot_face I hgen HX N (hN ▸ Subgroup.normalCore_le _)
    (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) hrefl _ rfl haD
  have H : Pts a b c (Subgroup.closure {b, c}) := ⟨HX, I.c2, rfl, hgen, fun h => haD ⟨a, h, rfl⟩⟩
  have hZ : IsFace a c (Subgroup.closure {b, c}) (above N Y) := fun p => by rw [mem_above, hYG]
  have hzeta := hzeta _ hZ
  refine theorem7 a b c ha hb hc hab hac hbc hgen h3 heven u _ l d g
    ((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 4) _ _ rfl hu hg N hN hl hd h40 hld
    hfaces (above N Y) hZ rfl (fun p _ => by have := hzeta p; omega) rfl
    (or_iff_not_imp_left.2 fun hg1 => ?_)
  obtain ⟨h16, h2g⟩ := hgl.resolve_left hg1
  have hg2 : 2 ≤ g := by
    have : g ≠ 0 := by
      rw [← hg, Ne, Int.gcd_eq_zero_iff]; exact fun h => Rep0.kpos.ne' (by exact_mod_cast h.1)
    omega
  have h1 := single_ge' H (above N Y) (J := (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 4)
    fun p _ => by have := hzeta p; omega
  rw [(Nat.div_eq_of_eq_mul_left Rep0.kpos (R.card_pts hZ).symm).symm] at h1
  have hw : (0 : ℚ) < unit a (Subgroup.closure ({b, c} : Set G)) := by
    exact_mod_cast unit_pos (a := a) (D := Subgroup.closure ({b, c} : Set G))
  have hJ : (((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 4 : ℕ) : ℚ) ≤
      (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 4 := Nat.cast_div_le
  have h1 : ((orderOf (a * c) / Nat.card (KK a b c) : ℕ) : ℚ) * ((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard *
      unit a (Subgroup.closure ({b, c} : Set G))) ≤ 2 * single a b (Subgroup.closure ({b, c} : Set G)) (above N Y) +
      2 * ((orderOf (a * c) / Nat.card (KK a b c) : ℕ) * ((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 4 : ℕ)) *
        unit a (Subgroup.closure ({b, c} : Set G)) := by exact_mod_cast h1
  have h16 : (16 : ℚ) ≤ (orderOf (a * c) / Nat.card (KK a b c) : ℕ) := by exact_mod_cast h16
  have h2g : (2 * g : ℚ) ≤ (orderOf (a * c) / Nat.card (KK a b c) : ℕ) := by exact_mod_cast h2g
  have hg2 : (2 : ℚ) ≤ g := by exact_mod_cast hg2
  have he : (0 : ℚ) ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := Nat.cast_nonneg _
  generalize ((orderOf (a * c) / Nat.card (KK a b c) : ℕ) : ℚ) = L at *
  generalize (((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard / 4 : ℕ) : ℚ) = J at *
  generalize ((nbrs a (Subgroup.closure ({b, c} : Set G))).ncard : ℚ) = e at *
  -- `L e / 4 ≤ z`
  have h2 : L * e / 4 ≤ single a b (Subgroup.closure ({b, c} : Set G)) (above N Y) /
      unit a (Subgroup.closure ({b, c} : Set G)) := by
    rw [le_div_iff₀ hw]
    have : L * J * unit a (Subgroup.closure ({b, c} : Set G)) ≤ L * (e / 4) * unit a (Subgroup.closure ({b, c} : Set G)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by linarith)) hw.le
    nlinarith
  generalize (single a b (Subgroup.closure ({b, c} : Set G)) (above N Y) /
      unit a (Subgroup.closure ({b, c} : Set G)) : ℚ) = z at *
  have h3 : 16 * e ≤ L * e := mul_le_mul_of_nonneg_right h16 he
  have h4 : 2 * g * e ≤ L * e := mul_le_mul_of_nonneg_right h2g he
  refine ⟨by linarith, ?_, by linarith⟩
  have h5 : (g - 1) * (e / 4) * (4 * e) ≤ (g - 1) * (e / 2 - J) * z :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith) (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.2 hg2) (mul_nonneg he he)]

/-- **Theorem 7, a simple case.** With `G`, `N`, `l`, `d ≥ 40`, `k`, `u` and `g = gcd(k, u - 1)` as in
`theorem7`: if `4l ≤ d`, if `N = K` or there are at least `l² + 2.2 l` points in `G/N` and `l ≥ 4`, and if
`g = 1` or the face visits at least `max(16, 2g)` points (`|ac|/k` is their number), there is a Hamilton cycle. -/
theorem theorem7_simple {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (heven : Even (orderOf (a * c)))
    (u : ℤ) (k l d g : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hg : Int.gcd k (u - 1) = g)
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : (nbrs (a : G ⧸ N) (im N (Subgroup.closure {b, c}))).ncard = d) (h40 : 40 ≤ d) (hld : 4 * l ≤ d)
    (hfaces : N ≤ Subgroup.zpowers (b * c) ∨ 4 ≤ l ∧
      5 * l ^ 2 + 11 * l ≤ 5 * Nat.card ((G ⧸ N) ⧸ im N (Subgroup.closure {b, c})))
    (hgl : g = 1 ∨ 16 ≤ orderOf (a * c) / k ∧ 2 * g ≤ orderOf (a * c) / k) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c
  swap
  · push Not at hrefl
    obtain ⟨i, j, h⟩ := hrefl
    exact cycle_of_reflection ha hb hc hab hac hbc hgen h3 h
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  have hKn := normal_K hgen I
  have haD : (a : G ⧸ N) ∉ im N (Subgroup.closure {b, c}) := notMem_of_degree (by omega)
  obtain ⟨hK, HQ, Y, hYm, hYc, hYG⟩ := quot_face I hgen HX N (hN ▸ Subgroup.normalCore_le _)
    (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) hrefl _ rfl haD
  refine theorem7_half a b c ha hb hc hab hac hbc hgen h3 heven u k l d g hk hu hg N hN hl hd h40 (by omega)
    (hfaces.imp id fun h => ⟨h.1, Or.inl h.2⟩) (fun Z hZ p => ?_) hgl
  obtain rfl : Z = above N Y := by ext p; rw [hZ, mem_above, hYG]
  have h1 := zeta_above N (a := a) Y p
  rw [hd, hYc, hl] at h1
  refine Nat.le_of_mul_le_mul_left (?_ : d * _ ≤ d * _) (by omega : 0 < d)
  have := Nat.mul_le_mul_left (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard hld
  nlinarith

end FaceOverlap

#print axioms FaceOverlap.theorem7
#print axioms FaceOverlap.theorem7_half
#print axioms FaceOverlap.theorem7_simple
