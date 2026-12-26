import PathTheorem.ContractGroup

/-! The triples of a group with a set `Z` of points contracted. -/

namespace PathTheorem

universe u

open Finset HardCase Pts
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {m : ℕ}

/-- triples through `p` that are lost when `Z` is contracted -/
noncomputable def lost (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (p : G ⧸ D) : ℕ :=
  (univ.filter fun g => p ∈ tri a b D g ∧ ¬ Kept a b D Z g).card

/-- the same for a point of the contracted system -/
noncomputable def lost' (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) :
    Option {p // p ∉ Z} → ℕ
  | none => 0
  | some p => lost a b D Z p.1

/-- the points of `G ⧸ D` over a set of points of the contracted system -/
noncomputable def above {Z : Finset (G ⧸ D)} (A : Finset (Option {p // p ∉ Z})) : Finset (G ⧸ D) :=
  univ.filter fun p => proj Z p ∈ A

section Over
variable {Z : Finset (G ⧸ D)} {A : Finset (Option {p // p ∉ Z})}

lemma mem_over {p : G ⧸ D} : p ∈ above A ↔ proj Z p ∈ A := by simp [above]

lemma over_notMem (hA : none ∉ A) {p : G ⧸ D} (hp : p ∈ above A) : p ∉ Z := fun h =>
  hA (by rw [← proj_none.2 h]; exact mem_over.1 hp)

lemma sum_over (hA : none ∉ A) (f : Option {p // p ∉ Z} → ℕ) (f' : G ⧸ D → ℕ)
    (h : ∀ p : {p // p ∉ Z}, f (some p) = f' p.1) : ∑ x ∈ A, f x = ∑ p ∈ above A, f' p := by
  symm
  refine sum_bij (fun p _ => proj Z p) (fun p hp => mem_over.1 hp) (fun p hp q hq h => ?_)
    (fun x hx => ?_) (fun p hp => ?_)
  · exact (proj_inj h).resolve_right fun h => over_notMem hA hp h.1
  · cases x with
    | none => exact absurd hx hA
    | some p => exact ⟨p.1, mem_over.2 (by rwa [proj_some.2 rfl]), proj_some.2 rfl⟩
  · have hpZ := over_notMem hA hp
    rw [proj_some.2 (show p = (⟨p, hpZ⟩ : {p // p ∉ Z}).1 from rfl), h]

lemma card_over (hA : none ∉ A) : (above A).card = A.card := by
  have := sum_over hA (fun _ => 1) (fun _ => 1) fun _ => rfl
  simpa using this.symm

end Over

namespace Free2
variable (H : Free2 a b c D m) {Z : Finset (G ⧸ D)}
include H

omit [Fintype G] in
/-- A triple with a point outside `Z` has at most two points in `Z`, and no other point outside if
it is lost. -/
lemma tri_split (g : G) :
    ((tri a b D g).filter fun p => p ∈ Z).card + ((tri a b D g).filter fun p => p ∉ Z).card = 3 := by
  rw [card_filter_add_card_filter_not, H.tri_card]

lemma deg_split (p : G ⧸ D) :
    (univ.filter fun g => p ∈ tri a b D g ∧ Kept a b D Z g).card + lost a b D Z p = 6 * m := by
  have h1 := H.deg_eq p
  rw [H.cardD, ← card_filter_add_card_filter_not fun g => Kept a b D Z g, filter_filter,
    filter_filter] at h1
  unfold lost
  omega

/-- `z + 2 bl` counts the triples that join `p` with a point of `Z`. -/
lemma zc_eq {p : {p // p ∉ Z}} :
    zc (ctri a b D Z) none (some p) + 2 * lost a b D Z p.1 = ∑ z ∈ Z, cod a b D p.1 z := by
  have h1 : zc (ctri a b D Z) none (some p) =
      (univ.filter fun g => p.1 ∈ tri a b D g ∧ Kept a b D Z g ∧ ∃ z ∈ tri a b D g, z ∈ Z).card := by
    unfold zc
    rw [← card_kept (Z := Z) (Q := fun g => p.1 ∈ tri a b D g ∧ Kept a b D Z g ∧
      ∃ z ∈ tri a b D g, z ∈ Z) fun g hg => hg.2.1]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_ctri]
    refine and_congr_right fun _ => ?_
    simp only [t.2, true_and, ctri, mem_image, proj_none]
  rw [h1, lost]
  simp only [cod, card_filter]
  rw [mul_sum, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : p.1 ∈ tri a b D g
  swap
  · simp [hp]
  simp only [hp, true_and]
  rw [← card_filter]
  have e : (Z.filter fun z => z ∈ tri a b D g) = (tri a b D g).filter fun z => z ∈ Z := by
    ext z; simp [and_comm]
  rw [e]
  have h2 := H.tri_split (Z := Z) g
  have h3 : 0 < ((tri a b D g).filter fun q => q ∉ Z).card :=
    card_pos.2 ⟨p.1, mem_filter.2 ⟨hp, p.2⟩⟩
  have h4 : (∃ z ∈ tri a b D g, z ∈ Z) ↔ 0 < ((tri a b D g).filter fun z => z ∈ Z).card := by
    rw [card_pos]
    exact ⟨fun ⟨z, h, h'⟩ => ⟨z, mem_filter.2 ⟨h, h'⟩⟩, fun ⟨z, h⟩ => ⟨z, mem_filter.1 h⟩⟩
  simp only [h4, Kept]
  rcases (by omega : ((tri a b D g).filter fun z => z ∈ Z).card = 0 ∨
    ((tri a b D g).filter fun z => z ∈ Z).card = 1 ∨
    ((tri a b D g).filter fun z => z ∈ Z).card = 2) with h | h | h <;> simp [h]

lemma sum_zeta {A : Finset (Option {p // p ∉ Z})} (hA : none ∉ A) :
    ∑ x ∈ A, (zc (ctri a b D Z) none x + 2 * lost' a b D Z x) =
      ∑ z ∈ Z, ∑ p ∈ above A, cod a b D z p := by
  rw [sum_over hA _ (fun p => ∑ z ∈ Z, cod a b D p z) fun p => H.zc_eq, sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun p _ => cod_comm _ _

/-- Each lost triple has one point outside `Z`. -/
lemma sum_lost_le {A : Finset (Option {p // p ∉ Z})} (hA : none ∉ A) :
    ∑ x ∈ A, lost' a b D Z x ≤
      (univ.filter fun g => 2 ≤ ((tri a b D g).filter fun p => p ∈ Z).card).card := by
  rw [sum_over hA _ (lost a b D Z) fun p => rfl]
  simp only [lost, card_filter _ (univ : Finset G)]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  by_cases h : Kept a b D Z g
  · simp [h]
  have h1 : 2 ≤ ((tri a b D g).filter fun p => p ∈ Z).card := by unfold Kept at h; omega
  simp only [h, not_false_iff, and_true, h1, ite_true]
  rw [← card_filter]
  have h2 := H.tri_split (Z := Z) g
  have h3 : ((above A).filter fun p => p ∈ tri a b D g) ⊆ (tri a b D g).filter fun p => p ∉ Z :=
    fun p hp => mem_filter.2 ⟨(mem_filter.1 hp).2, over_notMem hA (mem_filter.1 hp).1⟩
  have := card_le_card h3
  omega

omit H in
/-- A triple that crosses `A` is kept, or it is lost at a point of `A`. -/
lemma cr_le {A : Finset (Option {p // p ∉ Z})} (hA : none ∉ A) :
    cr a b D (above A) ≤ kcr (ctri a b D Z) A + ∑ x ∈ A, lost' a b D Z x := by
  have h1 : kcr (ctri a b D Z) A = (univ.filter fun g => Kept a b D Z g ∧
      (∃ p ∈ tri a b D g, p ∈ above A) ∧ ∃ p ∈ tri a b D g, p ∉ above A).card := by
    unfold kcr
    rw [← card_kept (Z := Z) (Q := fun g => Kept a b D Z g ∧
      (∃ p ∈ tri a b D g, p ∈ above A) ∧ ∃ p ∈ tri a b D g, p ∉ above A) fun g hg => hg.1]
    congr 1
    ext t
    simp only [mem_filter, mem_univ, true_and, ex_ctri, mem_over, t.2]
  rw [h1, sum_over hA _ (lost a b D Z) fun p => rfl, cr]
  simp only [lost, card_filter _ (univ : Finset G)]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases h : (∃ p ∈ tri a b D g, p ∈ above A) ∧ ∃ p ∈ tri a b D g, p ∉ above A
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  by_cases hk : Kept a b D Z g
  · simp [h, hk]
  · obtain ⟨p, hp, hpA⟩ := h.1
    have : 1 ≤ ∑ p ∈ above A, if p ∈ tri a b D g ∧ ¬ Kept a b D Z g then 1 else 0 := by
      refine le_trans ?_ (single_le_sum (f := fun p =>
        if p ∈ tri a b D g ∧ ¬ Kept a b D Z g then 1 else 0) (fun _ _ => Nat.zero_le _) hpA)
      simp [hp, hk]
    rw [ite_eq_left h]; omega

lemma card_points : 2 * m + 1 ≤ Fintype.card (G ⧸ D) := by
  have h1 := H.deg_two_m
  have h2 : (nbrs a D).toFinset ⊆ univ.erase ((1 : G) : G ⧸ D) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Set.mem_toFinset.1 hp
    refine mem_erase.2 ⟨fun h => H.a_notMem ?_, mem_univ _⟩
    have h3 := QuotientGroup.eq.1 h
    rw [mul_one, inv_mem_iff] at h3
    exact (Subgroup.mul_mem_cancel_left _ hx).1 h3
  have h3 := card_le_card h2
  rw [Set.ncard_eq_toFinset_card'] at h1
  rw [h1, card_erase_of_mem (mem_univ _), card_univ] at h3
  have := H.mpos
  omega

omit H in
lemma card_opt : Fintype.card (Option {p // p ∉ Z}) + Z.card = Fintype.card (G ⧸ D) + 1 := by
  have := card_le_univ Z
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
  omega

lemma two_in_Z : (univ.filter fun g => 2 ≤ ((tri a b D g).filter fun p => p ∈ Z).card).card +
    3 * Z.card ≤ 3 * (Z.card * Z.card) := by
  have h := pairs_le_of (V := G ⧸ D) (T := G) (τ := tri a b D) (A := Z) (by
    intro x _ y _ hne
    have := H.cod_le hne
    unfold cod at this
    convert this)
  convert h

/-- The contracted system satisfies the assumptions of the abstract Contraction Lemma. -/
lemma csys (hm : 18 ≤ m) (hv : Even (Nat.card (G ⧸ D))) (hZ : Even Z.card) (hZ2 : 2 ≤ Z.card)
    (hZm : 2 * Z.card ≤ m) : CSys (ctri a b D Z) none m Z.card (lost' a b D Z) where
  card3 t := by
    rw [ctri, card_image_of_injOn, H.tri_card]
    intro p hp q hq h
    by_contra hne
    refine hne ((proj_inj h).resolve_right fun ⟨hp', hq'⟩ => ?_)
    have : 1 < ((tri a b D t.1).filter fun p => p ∈ Z).card :=
      one_lt_card.2 ⟨p, mem_filter.2 ⟨hp, hp'⟩, q, mem_filter.2 ⟨hq, hq'⟩, hne⟩
    exact absurd t.2 (by unfold Kept; omega)
  odd := by
    have h1 := card_opt (Z := Z)
    rw [Nat.card_eq_fintype_card] at hv
    obtain ⟨i, hi⟩ := hv
    obtain ⟨j, hj⟩ := hZ
    exact ⟨i - j, by omega⟩
  hm := hm
  hl := hZ2
  hlm := hZm
  hv := by
    have h1 := card_opt (Z := Z)
    have h2 := H.card_points
    omega
  deg x hx := by
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    rw [← H.deg_split (Z := Z) p.1, ← card_kept (Z := Z)
      (Q := fun g => p.1 ∈ tri a b D g ∧ Kept a b D Z g) fun g hg => hg.2]
    change _ + lost a b D Z p.1 = _
    congr 2
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_ctri, t.2, and_true]
  codeg x y hx hy hxy := by
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    refine le_trans ?_ (H.cod_le (p := p.1) (q := q.1) fun h => hxy (by rw [Subtype.ext h]))
    unfold cod
    refine card_le_card_of_injOn (fun t => t.1) (fun t ht => ?_) fun _ _ _ _ h => Subtype.ext h
    simpa only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_ctri] using ht
  zx x hx := by
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    change _ + 2 * lost a b D Z p.1 ≤ _
    rw [H.zc_eq, mul_comm]
    exact sum_le_card_nsmul _ _ _ fun z hz => H.cod_le fun h => p.2 (h ▸ hz)
  zsum A hA := by
    rw [H.sum_zeta hA]
    refine (sum_le_card_nsmul _ _ (12 * m) fun z hz => ?_).trans (le_of_eq ?_)
    · rw [← H.sum_cod z]
      exact sum_le_sum_of_subset fun p hp =>
        mem_erase.2 ⟨fun h => over_notMem hA hp (h ▸ hz), mem_univ _⟩
    · rw [smul_eq_mul]; ring
  blsum A hA := by
    have h1 := H.two_in_Z (Z := Z)
    have h2 := H.sum_lost_le hA
    omega
  c1 A hA := by
    have h1 := H.cut_small (above A)
    have h2 := cr_le (a := a) (b := b) hA
    rw [card_over hA] at h1
    omega
  c2 A hA h1 h2 := by
    have h3 := card_add_card_compl (above A)
    have h4 := card_opt (Z := Z)
    have h5 := cr_le (a := a) (b := b) hA
    rw [card_over hA] at h3
    have h6 := H.cut_large hm (above A) (by rwa [card_over hA]) (by omega)
    omega
  c3 A hA := by
    rw [H.sum_zeta hA]
    have h1 : ∀ z ∈ Z, 12 * m + 6 * A.card + 6 ≤
        ∑ p ∈ above A, cod a b D z p + 6 * Fintype.card (G ⧸ D) := by
      intro z hz
      have hsub : above A ⊆ univ.erase z := fun p hp =>
        mem_erase.2 ⟨fun h => over_notMem hA hp (h ▸ hz), mem_univ _⟩
      have h2 := sum_sdiff (f := fun p => cod a b D z p) hsub
      rw [H.sum_cod] at h2
      have h3 : ∑ p ∈ univ.erase z \ above A, cod a b D z p ≤ (univ.erase z \ above A).card * 6 :=
        sum_le_card_nsmul _ _ _ fun p hp =>
          H.cod_le (ne_of_mem_erase (mem_sdiff.1 hp).1).symm
      have h4 := card_sdiff_add_card_eq_card hsub
      rw [card_erase_of_mem (mem_univ _), card_univ, card_over hA] at h4
      have h5 := H.card_points
      omega
    have h2 := card_nsmul_le_sum Z _ _ h1
    rw [sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul] at h2
    have h3 := card_opt (Z := Z)
    have h4 : Z.card * (6 * Fintype.card (G ⧸ D)) + 6 * Z.card =
        6 * (Z.card * (Fintype.card (Option {p // p ∉ Z}) + Z.card)) := by rw [h3]; ring
    have h5 : Z.card * (12 * m + 6 * A.card + 6) =
        12 * (Z.card * m) + 6 * (Z.card * A.card) + 6 * Z.card := by ring
    omega

/-- **The Contraction Lemma** of `CYCLES.md`. `D ∩ aDa = 1`, `m = |bc| ≥ 18`, the number `v` of
points is even, and `Z` is any even set of at least 2 and at most `m/2` points. Then `(v - |Z|)/2`
triples join everything after `Z` is contracted. -/
theorem contraction (hP : GraphicParity.{u}) (hm : 18 ≤ m) (hv : Even (Nat.card (G ⧸ D)))
    (hZ : Even Z.card) (hZ2 : 2 ≤ Z.card) (hZm : 2 * Z.card ≤ m) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨S, hS, hcard⟩ := (H.csys hm hv hZ hZ2 hZm).exists_forest hP
  have hZ0 : Z.Nonempty := card_pos.1 (by omega)
  refine ⟨S.image Subtype.val, Pts.joinsAll hZ0 ?_, ?_⟩
  · rw [IsForest, Nat.card_eq_fintype_card] at hS
    have h3 : classes (joinS (ctri a b D Z) (S : Set _)) = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.1 h3).1
    exact fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))
  · rw [card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card]
    have := card_opt (Z := Z)
    omega

end Free2

end PathTheorem
