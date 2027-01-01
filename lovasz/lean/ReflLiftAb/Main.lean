import ReflLiftAb.Tree
import NormalLift.Loops

/-! The lifting theorem: a closed walk of points of `G/N`, whose letters are `b` and `c`, and a forest of `G/N`
give a Hamilton cycle of `G`, for every normal subgroup `N = (N ∩ D)(N ∩ aDa)` with `N ∩ D ∩ aDa = 1`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift Classical

universe u v

section
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {a b c : G} {D : Subgroup G} {φ : G →* Q}

/-- `E` lists triples. The first corner of each is in `C` or a corner of an earlier triple, the other two are new,
and at the end all points are reached. -/
def Pr (a b : Q) (D : Subgroup Q) : Set (Q ⧸ D) → List Q → Prop
  | C, [] => C = Set.univ
  | C, e :: E => ((e : Q) : Q ⧸ D) ∈ C ∧ ((e * a : Q) : Q ⧸ D) ∉ C ∧ ((e * b * a : Q) : Q ⧸ D) ∉ C ∧
      Pr a b D (C ∪ cor a b D e) E

/-- Two points above two corners of a triple lie on one lift of it. -/
lemma latin (H : Hex a b D) (hN : Two a D φ) {e : Q} {q₁ q₂ : G ⧸ D} (h1 : down φ D q₁ = (e * φ a : Q))
    (h2 : down φ D q₂ = (e * φ b * φ a : Q)) :
    ∃ g : G, down φ D (g : G ⧸ D) = (e : Q) ∧ ((g * a : G) : G ⧸ D) = q₁ ∧ ((g * b * a : G) : G ⧸ D) = q₂ := by
  have Hq := Hex.map H φ
  obtain ⟨x₁, rfl, e1⟩ := lift_mem h1
  obtain ⟨x₂, rfl, e2⟩ := lift_mem h2
  have hba : b * (b * a * b) * b = b * (a * b * a) * b := by rw [H.braid]
  have hm : b * ((x₁ * (a * b * a))⁻¹ * x₂) * b ∈ φ.ker := by
    have h3 : φ x₂ = φ (x₁ * (a * b * a)) := by
      rw [e2]; simp only [map_mul]; rw [e1]; simp only [mul_assoc]; rw [← mul_assoc (φ a) (φ a), Hq.a2, one_mul]
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, h3, inv_mul_cancel, mul_one, ← map_mul, H.b2, map_one]
  obtain ⟨x, hx, y, hy, hn⟩ := hN _ hm
  have hbx := conj_b H hx
  have e3 : x₂ = x₁ * (b * x * b) * a * b * a * (b * y * b) := by
    have h4 : x₂ = x₁ * (a * b * a) * (b * (a * x * a * y) * b) := by
      rw [← hn]; simp only [← mul_assoc, H.bb]
      simp only [mul_assoc, H.b2, mul_one]
      simp only [← mul_assoc, mul_inv_cancel_right, H.bb, H.aa]
      group
    rw [h4]
    have h5 : a * b * a * (b * (a * x * a * y) * b) = b * x * a * y * b := by
      rw [H.braid]; simp only [← mul_assoc, H.bb, H.aa]
    have h6 : ∀ t : G, b * (a * (b * (a * (b * t)))) = a * t := fun t => by
      rw [show b * (a * (b * (a * (b * t)))) = b * (a * b * a) * b * t by simp only [mul_assoc], H.braid]
      simp only [← mul_assoc, H.b2, one_mul, H.bb]
    rw [mul_assoc x₁, h5]
    simp only [mul_assoc, h6]
  refine ⟨x₁ * (b * x * b) * a, ?_, ?_, ?_⟩
  · rw [down_mk, map_mul, map_mul, MonoidHom.mem_ker.1 hbx.1, mul_one, e1, Hq.aa]
  · rw [H.aa]; exact QuotientGroup.mk_mul_of_mem _ hbx.2
  · rw [e3]; exact (QuotientGroup.mk_mul_of_mem _ (D.mul_mem (D.mul_mem H.b_mem hy.2) H.b_mem)).symm

/-- The points above the walk that the walk does not meet. -/
theorem pairs [Finite G] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ) {W : Set (G ⧸ D)} {o : ℕ} :
    ∀ (E : List Q) (C : Set (Q ⧸ D.map φ)), (∀ p ∉ C, (W ∩ down φ D ⁻¹' {p}).ncard = o) → Pr (φ a) (φ b) (D.map φ) C E →
    ∃ T : Finset G, T.card ≤ E.length * (deg φ D - o) ∧ ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ x ∈ W, R z x) →
      (∀ q, down φ D q ∈ C → R z q) → (∀ f ∈ T, R (f : G) (f * a : G) ∧ R (f : G) (f * b * a : G)) → ∀ q, R z q := by
  intro E
  induction E with
  | nil =>
    intro C _ hC
    exact ⟨∅, by simp, fun R z _ h _ q => h q (by rw [show C = Set.univ from hC]; trivial)⟩
  | cons e E ih =>
    rintro C hW ⟨h1, h2, h3, h4⟩
    obtain ⟨T₂, t1, t2⟩ := ih _ (fun p hp => hW p fun h => hp (Or.inl h)) h4
    have cnt : ∀ p ∉ C, (down φ D ⁻¹' {p} \ W).ncard = deg φ D - o := fun p hp => by
      have h5 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (down φ D ⁻¹' {p}) W (Set.toFinite _)
      rw [Set.inter_comm, hW p hp, card_above hφ] at h5
      omega
    have := Fintype.ofFinite (G ⧸ D)
    obtain ⟨F⟩ : Nonempty (↥(down φ D ⁻¹' {((e * φ a : Q) : Q ⧸ D.map φ)} \ W) ≃
        ↥(down φ D ⁻¹' {((e * φ b * φ a : Q) : Q ⧸ D.map φ)} \ W)) := by
      refine Finite.card_eq.1 ?_
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, cnt _ h2, cnt _ h3]
    have hex : ∀ q : ↥(down φ D ⁻¹' {((e * φ a : Q) : Q ⧸ D.map φ)} \ W), ∃ g : G, down φ D (g : G ⧸ D) = (e : Q) ∧
        ((g * a : G) : G ⧸ D) = q.1 ∧ ((g * b * a : G) : G ⧸ D) = (F q).1 := fun q => latin H hN q.2.1 (F q).2.1
    choose f f1 f2 f3 using hex
    have : Fintype ↥(down φ D ⁻¹' {((e * φ a : Q) : Q ⧸ D.map φ)} \ W) := Fintype.ofFinite _
    refine ⟨Finset.univ.image f ∪ T₂, ?_, fun R z hR hC hT => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have h6 : (Finset.univ.image f).card ≤ deg φ D - o := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, cnt _ h2]
      rw [List.length_cons, Nat.succ_mul]; omega
    · have hg : ∀ q, R z (f q : G) := fun q => hC _ (by rw [f1]; exact h1)
      have ht := fun q => hT (f q) (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ q)))
      refine t2 R z hR (fun q hq => ?_) fun e he => hT e (Finset.mem_union_right _ he)
      by_cases hqW : q ∈ W
      · exact hR q hqW
      rcases hq with hq | hq | hq | hq
      · exact hC q hq
      · exact hC q (by rw [hq]; exact h1)
      · have h7 := f2 ⟨q, hq, hqW⟩
        have h8 := (ht ⟨q, hq, hqW⟩).1
        rw [h7] at h8
        exact R.trans (hg _) h8
      · have h7 := f3 (F.symm ⟨q, hq, hqW⟩)
        have h8 := (ht (F.symm ⟨q, hq, hqW⟩)).2
        rw [h7, Equiv.apply_symm_apply] at h8
        exact R.trans (hg _) h8

/-- `|N ∩ D|` is at most the number of points above one point, if `N ∩ D ∩ aDa = 1`. -/
lemma card_deg [Finite G] (ha : a * a = 1) (h1 : ∀ n ∈ φ.ker, n ∈ D → a * n * a ∈ D → n = 1) :
    Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D := by
  have hk : ∀ n ∈ φ.ker, a * n * a ∈ φ.ker := fun n hn => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 hn, mul_one, ← map_mul, ha, map_one]
  refine Nat.card_le_card_of_injective
    (fun x : ↥(φ.ker ⊓ D) => ((⟨a * x.1 * a, hk _ x.2.1⟩ : φ.ker) : φ.ker ⧸ D.subgroupOf φ.ker)) fun x y h => ?_
  have h2 := QuotientGroup.eq.1 h
  rw [Subgroup.mem_subgroupOf] at h2
  have e : ((⟨a * x.1 * a, hk _ x.2.1⟩ : φ.ker)⁻¹ * ⟨a * y.1 * a, hk _ y.2.1⟩ : φ.ker).1 = a * (x.1⁻¹ * y.1) * a := by
    change (a * x.1 * a)⁻¹ * (a * y.1 * a) = _
    rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left ha]
    simp only [mul_assoc]; rw [← mul_assoc a a, ha, one_mul]
  rw [e] at h2
  exact Subtype.ext (inv_mul_eq_one.1 (h1 _ (φ.ker.mul_mem (φ.ker.inv_mem x.2.1) y.2.1)
    (D.mul_mem (D.inv_mem x.2.2) y.2.2) h2))

/-- The walk run through `o` times, where `o` is the order of its element `w`. -/
lemma shortWalk [Finite G] {r : ℕ} {x : ℕ → G} (hr : 0 < r) (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) (D.map φ) r (φ ∘ x))
    (hfree : ∀ i < r, ∀ k : ℤ, (walk a x i)⁻¹ * walk a x r ^ k * walk a x i ∈ D → walk a x r ^ k = 1) :
    ShortWalk a b c D (r * orderOf (walk a x r)) (rep r x) := by
  set w := walk a x r with hw
  have hwk : w ∈ φ.ker := by rw [MonoidHom.mem_ker, hw, map_walk, W.closed]
  refine ⟨fun i => hx _, ?_, ?_⟩
  · have := walk_rep (a := a) (r := r) x (orderOf w) 0 (Nat.zero_le _)
    rw [add_zero] at this
    rw [this, ← hw, pow_orderOf_eq_one]; simp [walk]
  have key : ∀ i < r * orderOf w, walk a (rep r x) i = w ^ (i / r) * walk a x (i % r) := by
    intro i _
    conv_lhs => rw [← Nat.div_add_mod i r]
    exact walk_rep x _ _ (Nat.mod_lt _ hr).le
  intro i hi j hj h
  rw [key i hi, key j hj] at h
  have h1 : i % r = j % r := by
    refine W.distinct _ (Nat.mod_lt _ hr) _ (Nat.mod_lt _ hr) ?_
    have h2 := congrArg (down φ D) h
    simpa only [down_mk, map_mul, map_pow, MonoidHom.mem_ker.1 hwk, one_pow, one_mul, map_walk] using h2
  rw [h1] at h
  have h2 := QuotientGroup.eq.1 h
  have h3 : (w ^ (i / r) * walk a x (j % r))⁻¹ * (w ^ (j / r) * walk a x (j % r)) =
      (walk a x (j % r))⁻¹ * w ^ (-(i / r : ℕ) + (j / r : ℕ) : ℤ) * walk a x (j % r) := by
    rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; group
  rw [h3] at h2
  have h4 := hfree _ (Nat.mod_lt _ hr) _ h2
  rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at h4
  have h6 : i / r = j / r := pow_injOn_Iio_orderOf
    (Set.mem_Iio.2 (Nat.div_lt_of_lt_mul hi)) (Set.mem_Iio.2 (Nat.div_lt_of_lt_mul hj)) h4
  rw [← Nat.div_add_mod i r, ← Nat.div_add_mod j r, h1, h6]

/-- The walk has `o` points above each of its points in the quotient. -/
lemma count_walk [Finite G] {r o : ℕ} {x : ℕ → G} (hr : 0 < r) (h0 : φ (walk a x r) = 1)
    (W : ShortWalk a b c D (r * o) (rep r x)) (W' : ShortWalk (φ a) (φ b) (φ c) (D.map φ) r (φ ∘ x)) {p : Q ⧸ D.map φ}
    (hp : p ∈ walkPoints (φ a) (D.map φ) r (φ ∘ x)) :
    ((walkPoints a D (r * o) (rep r x) : Set (G ⧸ D)) ∩ down φ D ⁻¹' {p}).ncard = o := by
  obtain ⟨i, hi, rfl⟩ := mem_walkPoints.1 hp
  have hd : ∀ n, down φ D (walk a (rep r x) n : G) = ((walk (φ a) (φ ∘ x) (n % r) : Q) : Q ⧸ D.map φ) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n r, walk_rep x _ _ (Nat.mod_lt _ hr).le]
    rw [down_mk, map_mul, map_pow, h0, one_pow, one_mul, map_walk]
  have e : ((walkPoints a D (r * o) (rep r x) : Set (G ⧸ D)) ∩ down φ D ⁻¹' {((walk (φ a) (φ ∘ x) i : Q) : Q ⧸ D.map φ)}) =
      (fun j => ((walk a (rep r x) (r * j + i) : G) : G ⧸ D)) '' (Finset.range o : Set ℕ) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨n, hn, rfl⟩ := mem_walkPoints.1 (Finset.mem_coe.1 h1)
      have h2' : down φ D (walk a (rep r x) n : G) = _ := h2
      rw [hd] at h2'
      have h3 := W'.distinct _ (Nat.mod_lt _ hr) _ hi h2'
      refine ⟨n / r, by simpa using Nat.div_lt_of_lt_mul hn, ?_⟩
      change ((walk a (rep r x) (r * (n / r) + i) : G) : G ⧸ D) = _
      rw [← h3, Nat.div_add_mod]
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < o := by simpa using hj
      refine ⟨Finset.mem_coe.2 (mem_walkPoints.2 ⟨_, ?_, rfl⟩), ?_⟩
      · calc r * j + i < r * j + r := by omega
          _ = r * (j + 1) := by ring
          _ ≤ r * o := Nat.mul_le_mul_left _ hj'
      · change down φ D (walk a (rep r x) (r * j + i) : G) = _
        rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro j hj k hk h
  have hj' : j < o := by simpa using hj
  have hk' : k < o := by simpa using hk
  have b1 : ∀ j < o, r * j + i < r * o := fun j hj => by
    calc r * j + i < r * j + r := by omega
      _ = r * (j + 1) := by ring
      _ ≤ r * o := Nat.mul_le_mul_left _ hj
  have h5 := W.distinct _ (b1 j hj') _ (b1 k hk') h
  exact Nat.eq_of_mul_eq_mul_left hr (by omega)
end

/-- **The lifting theorem.** A finite group `G` is generated by distinct involutions `a, b, c` with `(ab)³ = 1`, `D = ⟨b, c⟩`,
and `N` is the kernel of `φ : G → Q`. Let `N = (N ∩ aDa)(N ∩ D)` and `N ∩ D ∩ aDa = 1`. In `Q` let there be a closed walk
of `r` different points with letters `b`, `c`, a forest `S` of triples that joins all points when the walk is contracted,
and a list of `r/2` triples that reaches the points of the walk two at a time. In `G` let no power `≠ 1` of the element `w`
of the walk fix a point of the walk. Then the Cayley graph of `G` has a Hamilton cycle. `|N|` may be even or odd, and there
is no bound. -/
theorem hamilton_of_lift {G : Type u} [Group G] [Fintype G] [DecidableEq G] {Q : Type v} [Group Q] [Finite Q] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h3 : (a * b) ^ 3 = 1)
    {φ : G →* Q} (hφ : Function.Surjective φ) (hN : Two a (Subgroup.closure {b, c}) φ)
    (hN1 : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → a * n * a ∈ Subgroup.closure {b, c} → n = 1)
    {r : ℕ} (hr : 0 < r) {x : ℕ → G} (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hfree : ∀ i < r, ∀ k : ℤ, (walk a x i)⁻¹ * walk a x r ^ k * walk a x i ∈ Subgroup.closure {b, c} →
      walk a x r ^ k = 1)
    {S : Finset Q} (hS : JoinsAll (φ a) (φ b) (walkPoints (φ a) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x) :
      Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S)
    (hS' : 2 * S.card + r = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))
    {E : List Q} (hE : Pr (φ a) (φ b) ((Subgroup.closure {b, c}).map φ)
      (walkPoints (φ a) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x) : Set (Q ⧸ (Subgroup.closure {b, c}).map φ))ᶜ E)
    (hE' : 2 * E.length = r) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  set D := Subgroup.closure {b, c} with hD
  have H : Hex a b D := ⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩
  have W₁ := shortWalk hr hx W hfree
  set o := orderOf (walk a x r) with ho
  have o0 : 0 < o := orderOf_pos _
  have h0 : φ (walk a x r) = 1 := by rw [map_walk, W.closed]
  set P := walkPoints (φ a) (D.map φ) r (φ ∘ x) with hP
  set Z := walkPoints a D (r * o) (rep r x) with hZ
  have cP : (P : Set (Q ⧸ D.map φ)).ncard = r := by rw [Set.ncard_coe_finset]; exact W.card_points
  have cZ : Z.card = r * o := W₁.card_points
  have cnt := fun p hp => count_walk (p := p) hr h0 W₁ W hp
  have hPn : (P : Set (Q ⧸ D.map φ)).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), cP]; exact hr
  obtain ⟨T₁, t1, t2⟩ := forest H hφ hN S.card S (P : Set (Q ⧸ D.map φ)) (Z : Set (G ⧸ D)) rfl hPn hS (by rw [cP]; omega)
    (fun p hp => by
      have h1 : ((Z : Set (G ⧸ D)) ∩ down φ D ⁻¹' {p}).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _), cnt p (Finset.mem_coe.1 hp)]; exact o0
      obtain ⟨q, h2, h3⟩ := h1
      exact ⟨q, h2, h3⟩)
  obtain ⟨T₂, t3, t4⟩ := pairs (o := o) (W := (Z : Set (G ⧸ D))) H hφ hN E _ (fun p hp => cnt p (by simpa using hp)) hE
  have hj : JoinsAll a b (Z : Set (G ⧸ D)) (T₁ ∪ T₂) := by
    intro R hR
    obtain ⟨z, hz⟩ : (Z : Set (G ⧸ D)).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_coe_finset, cZ]; positivity
    have h4 := t4 R z (fun q hq => hR.1 z hz q hq)
      (fun q hq => t2 R (fun x hx y hy => hR.1 x hx y hy) (fun f hf => hR.2 f (Finset.mem_union_left _ hf)) q hq z hz)
      (fun f hf => hR.2 f (Finset.mem_union_right _ hf))
    exact fun x y => R.trans (R.symm (h4 x)) (h4 y)
  refine W₁.hamiltonian (Nat.mul_pos hr o0) I braid hj ?_
  have l1 := card_le H _ _ _ rfl (by rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_coe_finset, cZ]; positivity) hj
  rw [Set.ncard_coe_finset] at l1
  have l2 := Finset.card_union_le T₁ T₂
  have l3 := card_deg (φ := φ) (D := D) I.a2 hN1
  have l4 := card_points (D := D) hφ
  have l5 : o ≤ deg φ D := by
    obtain ⟨p, hp⟩ := hPn
    rw [← cnt p (Finset.mem_coe.1 hp), ← card_above hφ p]
    exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have l6 := Nat.mul_le_mul_left S.card l3
  rw [cZ] at l1 ⊢
  change 2 * (T₁ ∪ T₂).card + r * o = Nat.card (G ⧸ D)
  have l7 : Nat.card (G ⧸ D) = 2 * (S.card * deg φ D) + 2 * (E.length * (deg φ D - o)) + r * o := by
    rw [l4, ← hS', ← hE']
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le l5
    rw [hk, Nat.add_sub_cancel_left]; ring
  omega

end ReflLiftAb
