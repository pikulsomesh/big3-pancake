import PathTheorem.Symmetry
import PathTheorem.Rank

/-! The dimension bound of `PathTheorem/Bound.lean` for a symmetric family of triples of points
that need not come from a group. It is used for `lovasz/EDGE_TRANSITIVE.md`. -/

open Module Parity PathTheorem

namespace HardCase

variable {F : Type*} [Field F] {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
  [DecidableEq P] {x y z : ι → P}

omit [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] in
/-- A relabelling of triples and points gives a symmetry of the differences. -/
lemma dl_sym (e : ι ≃ ι) (s : P ≃ P) (hx : ∀ i, x (e i) = s (x i)) (hy : ∀ i, y (e i) = s (y i))
    (hz : ∀ i, z (e i) = s (z i)) :
    Sym (dl (F := F) x y) (dl x z) e (LinearEquiv.funCongrLeft F F s.symm) := by
  constructor <;> intro i f <;>
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hx, hy, hz]

/-- A family of triples `{x i, y i, z i}` of points with enough symmetry. -/
structure SymSys (F : Type*) [Field F] (x y z : ι → P) : Prop where
  xy : ∀ i, x i ≠ y i
  xz : ∀ i, x i ≠ z i
  yz : ∀ i, y i ≠ z i
  /-- symmetries are transitive on the points -/
  trans : ∀ q q' : P, ∃ (e : ι ≃ ι) (s : P ≃ P), (∀ i, x (e i) = s (x i)) ∧
    (∀ i, y (e i) = s (y i)) ∧ (∀ i, z (e i) = s (z i)) ∧ s q = q'
  /-- a triple meets the core in nothing or in everything -/
  core : ∀ (i : ι) (p q : F), ¬ (p = 0 ∧ q = 0) →
    p • dl x y i + q • dl x z i ∈ core (dl (F := F) x y) (dl x z) →
    ∀ j, dl x y j ∈ core (dl (F := F) x y) (dl x z) ∧ dl x z j ∈ core (dl (F := F) x y) (dl x z)
  /-- the triples connect the points -/
  conn : ∀ R : Setoid P, (∀ i, R (x i) (y i) ∧ R (x i) (z i)) → ∀ q q', R q q'

namespace SymSys
variable (H : SymSys F x y z)
include H

omit [DecidableEq ι] [Fintype P] [DecidableEq P] in
/-- A labelling of triples that agrees on triples with a common point is constant. -/
lemma label {C : Type*} (f : ι → C) (hf : ∀ (q : P) i j, (q = x i ∨ q = y i ∨ q = z i) →
    (q = x j ∨ q = y j ∨ q = z j) → f i = f j) (i j : ι) : f i = f j := by
  let R : Setoid P :=
    { r := fun q q' => q = q' ∨ ∃ i j, (q = x i ∨ q = y i ∨ q = z i) ∧
        (q' = x j ∨ q' = y j ∨ q' = z j) ∧ f i = f j
      iseqv := by
        refine ⟨fun q => Or.inl rfl, ?_, ?_⟩
        · rintro q q' (rfl | ⟨i, j, h1, h2, h3⟩)
          exacts [Or.inl rfl, Or.inr ⟨j, i, h2, h1, h3.symm⟩]
        · rintro q q' q'' (rfl | ⟨i, j, h1, h2, h3⟩) (rfl | ⟨k, l, h4, h5, h6⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨k, l, h4, h5, h6⟩
          · exact Or.inr ⟨i, j, h1, h2, h3⟩
          · exact Or.inr ⟨i, l, h1, h5, h3.trans ((hf q' j k h2 h4).trans h6)⟩ }
  rcases H.conn R (fun i => ⟨Or.inr ⟨i, i, by simp, by simp, rfl⟩,
    Or.inr ⟨i, i, by simp, by simp, rfl⟩⟩) (x i) (x j) with h | ⟨k, l, h1, h2, h3⟩
  · exact hf (x i) i j (Or.inl rfl) (Or.inl h)
  · exact (hf (x i) i k (Or.inl rfl) h1).trans (h3.trans (hf (x j) l j h2 (Or.inl rfl)))

omit [DecidableEq ι] [DecidableEq P] in
lemma rank_two {T : Set ι} {g : ι} (hg : g ∈ T)
    (hT : ¬ ∀ j, dl x y j ∈ PathTheorem.core (dl (F := F) x y) (dl x z) ∧
      dl x z j ∈ PathTheorem.core (dl (F := F) x y) (dl x z)) :
    finrank F (PathTheorem.core (dl (F := F) x y) (dl x z)) + 2 ≤
      finrank F ↥(PathTheorem.core (dl (F := F) x y) (dl x z) ⊔ pairSpan F (dl (F := F) x y) (dl x z) T) := by
  set α := dl (F := F) x y
  set β := dl (F := F) x z
  let L : F × F →ₗ[F] pairSpan F α β T :=
    LinearMap.codRestrict _ ((LinearMap.fst F F F).smulRight (α g) +
      (LinearMap.snd F F F).smulRight (β g)) fun x =>
        (pairSpan F α β T).add_mem (Submodule.smul_mem _ _ (left_mem α β hg))
          (Submodule.smul_mem _ _ (right_mem α β hg))
  let M : (PathTheorem.core α β) × (F × F) →ₗ[F] ↥(PathTheorem.core α β ⊔ pairSpan F α β T) :=
    (Submodule.inclusion le_sup_left).comp (LinearMap.fst F _ _) +
      ((Submodule.inclusion le_sup_right).comp L).comp (LinearMap.snd F _ _)
  have hM : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, p, q⟩ h
    have h1 : (k : Dual F (P → F)) + (p • α g + q • β g) = 0 := congrArg Subtype.val h
    have h2 : p • α g + q • β g ∈ PathTheorem.core α β := by
      rw [eq_neg_of_add_eq_zero_right h1]; exact Submodule.neg_mem _ k.2
    have h3 : p = 0 ∧ q = 0 := by
      by_contra hpq
      exact hT (H.core g p q hpq h2)
    obtain ⟨rfl, rfl⟩ := h3
    have : k = 0 := Subtype.ext (by simpa using h1)
    rw [this]; rfl
  have := LinearMap.finrank_le_finrank_of_injective hM
  simpa using this

omit [DecidableEq ι] [DecidableEq P] in
/-- Functions that vanish on all differences are constant. -/
lemma null : finrank F (pairSpan F (dl (F := F) x y) (dl x z) Set.univ).dualCoannihilator ≤ 1 := by
  by_cases hP : Nonempty P
  swap
  · have : IsEmpty P := not_nonempty_iff.1 hP
    refine (Submodule.finrank_le _).trans ?_
    simp
  obtain ⟨o⟩ := hP
  refine finrank_le_one ⟨fun _ => 1, ?_⟩ fun f => ?_
  · rw [Submodule.mem_dualCoannihilator]
    intro m hm
    have : pairSpan F (dl (F := F) x y) (dl x z) Set.univ ≤
        LinearMap.ker (LinearMap.applyₗ (R := F) (fun _ : P => (1 : F))) :=
      pairSpan_le fun i _ => by constructor <;> simp
    exact this hm
  · refine ⟨f.1 o, Subtype.ext (funext fun q => ?_)⟩
    have h1 := (Submodule.mem_dualCoannihilator _).1 f.2
    have := H.conn (Setoid.ker f.1) (fun i =>
      ⟨(sub_eq_zero.1 (h1 _ (left_mem _ _ (Set.mem_univ i)))).symm,
        (sub_eq_zero.1 (h1 _ (right_mem _ _ (Set.mem_univ i)))).symm⟩) o q
    have h2 : f.1 o = f.1 q := this
    simp [h2]

open Classical in
/-- **The dimension bound.** -/
theorem exists_small_kernel [Infinite F] :
    ∃ t, Opt (dl (F := F) x y) (dl x z) t ∧
      finrank F (LinearMap.ker (form (dl (F := F) x y) (dl x z) t)) ≤ 2 := by
  have hW : finrank F (P → F) = Fintype.card P := finrank_fintype_fun_eq_card F
  have hnull := H.null
  by_cases hT : ∀ g, dl x y g ∈ PathTheorem.core (dl (F := F) x y) (dl x z) ∧
      dl x z g ∈ PathTheorem.core (dl (F := F) x y) (dl x z)
  · obtain ⟨t, ht⟩ := exists_opt (dl (F := F) x y) (dl x z)
    refine ⟨t, ht, le_trans (Submodule.finrank_mono fun f hf => ?_) (hnull.trans one_le_two)⟩
    rw [Submodule.mem_dualCoannihilator]
    have : pairSpan F (dl (F := F) x y) (dl x z) Set.univ ≤ PathTheorem.core (dl (F := F) x y) (dl x z) :=
      pairSpan_le fun g _ => hT g
    exact fun m hm => this hm t ht f hf
  obtain ⟨t, p, ht, hp, hle⟩ := exists_invariant (α := dl (F := F) x y) (β := dl x z)
    fun e he => hT (H.core e 1 0 (by simp) (by simpa using he.1))
  refine ⟨t, ht, ?_⟩
  let N : ι → Finset P := fun c => touched x y z (p ⁻¹' {c})
  -- the colours at a point
  let S : P → Finset ι := fun q => Finset.univ.filter fun g => q = x g ∨ q = y g ∨ q = z g
  let B : P → Finset ι := fun q => (S q).image p
  have hBN : ∀ q c, c ∈ B q ↔ q ∈ N c := by
    intro q c
    simp only [B, S, N, mem_touched, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩⟩
  have hBle : ∀ q q', (B q').card ≤ (B q).card := by
    intro q q'
    obtain ⟨e, s, hx, hy, hz, hq⟩ := H.trans q q'
    obtain ⟨σ', hσ'⟩ := (dl_sym (F := F) e s hx hy hz).exists_res
    have hinv : ∀ i j, p i = p j → p (e i) = p (e j) := fun i j hij =>
      (hp _ _).2 (hσ'.rel ((hp _ _).1 hij))
    have h1 : B q' ⊆ (S q).image fun g => p (e g) := by
      intro c hc
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨g, rfl⟩ := e.surjective g
      refine Finset.mem_image.2 ⟨g, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hx, hy, hz, ← hq,
        s.injective.eq_iff] at hg ⊢
      exact hg
    exact (Finset.card_le_card h1).trans (card_image_le' _ _ _ fun i j hij => hinv i j hij)
  by_cases hP : Nonempty P
  swap
  · have : IsEmpty P := not_nonempty_iff.1 hP
    refine (Submodule.finrank_le _).trans ?_
    simp
  obtain ⟨o⟩ := hP
  set β₀ := (B o).card with hβ₀
  have hB : ∀ q, (B q).card = β₀ := fun q => le_antisymm (hBle o q) (hBle q o)
  set K := PathTheorem.core (dl (F := F) x y) (dl x z) with hK
  by_cases hβ : 2 ≤ β₀
  · -- several blocks at each point
    obtain ⟨Q, hQk, hQ⟩ := exists_pivots
      (fun q => LinearMap.applyₗ (R := F) (Pi.single q 1 : P → F)) _ K rfl
      (fun m _ hm => by
        refine LinearMap.pi_ext fun q c => ?_
        have : (Pi.single q c : P → F) = c • Pi.single q 1 := by
          rw [← Pi.single_smul]; simp
        rw [this, map_smul]
        have h0 : m (Pi.single q 1) = 0 := hm q
        rw [h0]; simp)
    let r : ι → ℕ := fun c =>
      (finrank F ↥(K ⊔ pairSpan F (dl (F := F) x y) (dl x z) (p ⁻¹' {c})) - finrank F K) / 2
    have hblock : ∀ c, (N c).card ≤ 4 * r c + 2 * (Q ∩ N c).card := by
      intro c
      by_cases hne : ∃ g, p g = c
      swap
      · have : N c = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
          obtain ⟨g, hg, -⟩ := mem_touched.1 hq
          exact hne ⟨g, hg⟩
        simp [this]
      obtain ⟨g, hg⟩ := hne
      have h1 := H.rank_two (T := p ⁻¹' {c}) (g := g) hg hT
      rw [← hK] at h1
      obtain ⟨d, hd, h2⟩ := rank_mod (F := F) x y z H.xy H.xz H.yz (p ⁻¹' {c}) K Q hQ
      change 3 * d ≤ (N c).card at hd
      change (N c).card + _ ≤ _ + d + (Q ∩ N c).card at h2
      simp only [r]
      omega
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hblock c
    have hc1 : ∀ Q' : Finset P, ∑ c, (Q' ∩ N c).card = Q'.card * β₀ := by
      intro Q'
      have : ∀ c, (Q' ∩ N c).card = ∑ q ∈ Q', if c ∈ B q then 1 else 0 := by
        intro c
        rw [Finset.card_eq_sum_ones, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext q
        simp [hBN]
      simp only [this]
      rw [Finset.sum_comm]
      simp [hB]
    have hc2 := hc1 Finset.univ
    simp only [Finset.univ_inter, Finset.card_univ] at hc2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1, hc2] at hsum
    have hval : value (dl (F := F) x y) (dl x z) K p = finrank F K + ∑ c, r c := rfl
    rw [hval] at hle
    have hfin : Fintype.card P ≤ 2 * ∑ c, r c + 2 * Q.card := by
      by_contra hlt
      push Not at hlt
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd] at hsum
      have := Nat.mul_le_mul_left (2 * ∑ c, r c + d + 1) hβ
      linarith
    have hQk' : Q.card ≤ finrank F K := hQk
    omega
  · -- one block
    have hall : ∀ g g', p g = p g' := H.label p fun q g g' hg hg' => by
      have h1 : (B q).card ≤ 1 := by rw [hB]; omega
      exact Finset.card_le_one.1 h1 _ (Finset.mem_image_of_mem _ (by simp [S, hg])) _
        (Finset.mem_image_of_mem _ (by simp [S, hg']))
    by_cases hι : Nonempty ι
    swap
    · have h1 : pairSpan F (dl (F := F) x y) (dl x z) Set.univ ≤
          LinearMap.range (0 : (P → F) →ₗ[F] Dual F (P → F)) :=
        pairSpan_le fun i _ => absurd ⟨i⟩ hι
      refine le_trans (Submodule.finrank_mono fun f _ => ?_) (hnull.trans one_le_two)
      rw [Submodule.mem_dualCoannihilator]
      intro m hm
      obtain ⟨w, rfl⟩ := h1 hm
      rfl
    obtain ⟨o'⟩ := hι
    have hT1 : p ⁻¹' {p o'} = Set.univ := by ext g; simp [hall g o']
    have h1 : (finrank F ↥(K ⊔ pairSpan F (dl (F := F) x y) (dl x z) Set.univ) - finrank F K) / 2
        + finrank F K ≤ value (dl (F := F) x y) (dl x z) K p := by
      rw [value, add_comm]
      refine Nat.add_le_add_left ?_ _
      have := Finset.single_le_sum (f := fun c =>
        (finrank F ↥(K ⊔ pairSpan F (dl (F := F) x y) (dl x z) (p ⁻¹' {c})) - finrank F K) / 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p o'))
      rwa [hT1] at this
    have h2 := Submodule.finrank_mono
      (le_sup_right : pairSpan F (dl (F := F) x y) (dl x z) Set.univ ≤ K ⊔ _)
    have h3 := Submodule.finrank_mono
      (le_sup_left : K ≤ K ⊔ pairSpan F (dl (F := F) x y) (dl x z) Set.univ)
    have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq
      (pairSpan F (dl (F := F) x y) (dl x z) Set.univ).dualCoannihilator
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at h4
    omega

end SymSys

end HardCase
