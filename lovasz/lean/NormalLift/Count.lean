import NormalLift.Relations

/-! The tree theorem when no triple is dead: the smallest kernel consists of the constants. -/

open Module Parity PathTheorem

namespace NormalLift

universe u v
variable {F : Type v} [Field F]

/-- Elements of `S` in `K` that `Q` does not see lie in `K₁`; so passing from `K₁` to `K` costs at
most `|Q|` dimensions. -/
lemma rank_drop {U κ : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {K₁ K S : Submodule F U} (Q : Finset κ) (ev : κ → Dual F U)
    (hQ : ∀ m ∈ K, m ∈ S → (∀ q ∈ Q, ev q m = 0) → m ∈ K₁) :
    finrank F ↥(K₁ ⊔ S) + finrank F K ≤ finrank F ↥(K ⊔ S) + finrank F K₁ + Q.card := by
  let L : ↥(K ⊓ S) →ₗ[F] (Q → F) := LinearMap.pi fun q => (ev q).comp (K ⊓ S).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : finrank F (LinearMap.range L) ≤ Q.card := by
    refine (Submodule.finrank_le _).trans ?_
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h3 : finrank F (LinearMap.ker L) ≤ finrank F ↥(K₁ ⊓ S) := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨hQ _ m.2.1 m.2.2 fun q hq => congrFun hm ⟨q, hq⟩, m.2.2⟩
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq K S
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq K₁ S
  omega

/-- Few functionals from a separating family separate `K` modulo `K₁`. -/
lemma pivots {U κ : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U] [DecidableEq κ]
    {K₁ K : Submodule F U} (h : K₁ ≤ K) (ev : κ → Dual F U) (hev : ∀ q, ∀ m ∈ K₁, ev q m = 0)
    (hs : ∀ m, (∀ q, ev q m = 0) → m ∈ K₁) :
    ∃ Q : Finset κ, Q.card + finrank F K₁ ≤ finrank F K ∧
      ∀ m ∈ K, (∀ q ∈ Q, ev q m = 0) → m ∈ K₁ := by
  obtain ⟨Q, h1, h2⟩ := exists_pivots (E := U ⧸ K₁)
    (fun q => K₁.liftQ (ev q) fun m hm => hev q m hm) _ (K.map K₁.mkQ) rfl (by
      rintro _ ⟨m, -, rfl⟩ h
      exact (Submodule.Quotient.mk_eq_zero _).2 (hs m fun q => h q))
  refine ⟨Q, ?_, fun m hm h => (Submodule.Quotient.mk_eq_zero _).1
    (h2 _ (Submodule.mem_map_of_mem hm) h)⟩
  have h3 := LinearMap.finrank_range_add_finrank_ker (K₁.mkQ.domRestrict K)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h3
  omega

/-- The classes of an equivalence relation with transitive symmetries have the same size. -/
lemma class_size {P : Type*} [Fintype P] [DecidableEq P] (R : Setoid P) [Fintype (Quotient R)]
    [DecidableEq (Quotient R)]
    (h : ∀ p q, ∃ s : P ≃ P, (∀ a b, R a b → R (s a) (s b)) ∧ s p = q) :
    ∃ n, Fintype.card P = Fintype.card (Quotient R) * n ∧
      ∀ d : Quotient R, (Finset.univ.filter fun p => Quotient.mk R p = d).card = n := by
  by_cases hP : Nonempty P
  swap
  · have : IsEmpty P := not_nonempty_iff.1 hP
    exact ⟨0, by simp, fun d => by simp⟩
  obtain ⟨o⟩ := hP
  have key : ∀ p q : P, (Finset.univ.filter fun r => Quotient.mk R r = Quotient.mk R p).card ≤
      (Finset.univ.filter fun r => Quotient.mk R r = Quotient.mk R q).card := by
    intro p q
    obtain ⟨s, hs, rfl⟩ := h p q
    refine Finset.card_le_card_of_injOn s (fun r hr => ?_) s.injective.injOn
    have hr : Quotient.mk R r = Quotient.mk R p := by simpa using hr
    simpa using (Quotient.sound (hs _ _ (Quotient.exact hr)) :
      Quotient.mk R (s r) = Quotient.mk R (s p))
  have h2 : ∀ d : Quotient R, (Finset.univ.filter fun p => Quotient.mk R p = d).card =
      (Finset.univ.filter fun p => Quotient.mk R p = Quotient.mk R o).card := by
    intro d
    obtain ⟨p, rfl⟩ := Quotient.exists_rep d
    exact le_antisymm (key _ _) (key _ _)
  refine ⟨_, ?_, h2⟩
  have h1 := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk R) (s := (Finset.univ : Finset P))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rwa [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Finset.card_univ] at h1

namespace TSys
variable {ι : Type*} {P : Type u} [Fintype ι] [Fintype P] {x y z : ι → P} (H : TSys x y z)
variable [Infinite F] [DecidableEq ι]
include H

omit [Infinite F] [DecidableEq ι] in
/-- The number of classes divides the number of points. -/
lemma card_cl_dvd [Fintype (Cl F x y z)] : Fintype.card (Cl F x y z) ∣ Fintype.card P := by
  classical
  obtain ⟨n, h, -⟩ := class_size (cl F x y z) fun p q => by
    obtain ⟨e, s, hx, hy, hz, h⟩ := H.trans p q
    exact ⟨s, fun a b => cl_sym hx hy hz, h⟩
  exact ⟨n, h⟩

/-- **No dead triple.** On an odd number of points the smallest kernel consists of the constants. -/
theorem ker_of_free (hodd : Odd (Fintype.card P)) (hfree : ∀ i, ¬ Dead F x y z i) :
    ∃ t, Opt (dl (F := F) x y) (dl x z) t ∧
      finrank F (LinearMap.ker (form (dl (F := F) x y) (dl x z) t)) ≤ 1 := by
  classical
  have : Fintype (Cl F x y z) := Fintype.ofFinite _
  obtain ⟨t, p, ht, hp, hle⟩ := exists_invariant (α := dl (F := F) x y) (β := dl x z) hfree
  refine ⟨t, ht, ?_⟩
  rw [finrank_fintype_fun_eq_card] at hle
  have hcodd : Odd (Fintype.card (Cl F x y z)) := hodd.of_dvd_nat (H.card_cl_dvd (F := F))
  have hdim := H.dim_K1 hfree
  -- separate `K` modulo `K1`
  let ev : Cl F x y z × (K1 F x y z).dualCoannihilator → Dual F (Dual F (P → F)) :=
    fun q => LinearMap.applyₗ (R := F) (cut {q.1} q.2.1)
  have hev : ∀ q m, ev q m = m (cut {q.1} q.2.1) := fun _ _ => rfl
  obtain ⟨Q, hQc, hQ⟩ := pivots (K1_le (F := F) (x := x) (y := y) (z := z)) ev
    (fun q m hm => (Submodule.mem_dualCoannihilator _).1 q.2.2 _ (K1_cut {q.1} hm))
    (fun m hm => by
      rw [← (Subspace.dualCoannihilator_dualAnnihilator_eq :
        (K1 F x y z).dualCoannihilator.dualAnnihilator = K1 F x y z), Submodule.mem_dualAnnihilator]
      intro f hf
      have : f = ∑ d : Cl F x y z, cut {d} f := by
        funext q
        simp [Finset.sum_apply, cut_apply]
      rw [this, map_sum]
      exact Finset.sum_eq_zero fun d _ => hm (d, ⟨f, hf⟩))
  -- the blocks
  let T : ι → Finset ι := fun c => Finset.univ.filter fun i => ¬ Tied F x y z i ∧ p i = c
  let N : ι → Finset (Cl F x y z) := fun c => cls (T c)
  let r : ι → ℕ := fun c => (finrank F ↥(K F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z)
    (p ⁻¹' {c})) - finrank F (K F x y z)) / 2
  let q : ι → ℕ := fun c => (Q.filter fun e => e.1 ∈ N c).card
  have hval : value (dl (F := F) x y) (dl x z) (K F x y z) p = finrank F (K F x y z) + ∑ c, r c := rfl
  rw [show core (dl (F := F) x y) (dl x z) = K F x y z from rfl, hval] at hle
  have hTp : ∀ c, K F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) (T c : Set ι) ≤
      K F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) (p ⁻¹' {c}) := fun c =>
    sup_le_sup_left (pairSpan_mono _ _ fun i hi => (Finset.mem_filter.1 hi).2.2) _
  have hdrop : ∀ c, finrank F ↥(K1 F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) (T c : Set ι))
      + finrank F (K F x y z) ≤
      finrank F ↥(K F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) (p ⁻¹' {c}))
        + finrank F (K1 F x y z) + q c := by
    intro c
    refine (rank_drop (Q.filter fun e => e.1 ∈ N c) ev fun m hm hmS h => ?_).trans ?_
    · refine hQ m hm fun e he => ?_
      by_cases hN : e.1 ∈ N c
      · exact h e (Finset.mem_filter.2 ⟨he, hN⟩)
      · have := span_cut (D := {e.1}) (fun d hd h => hN (by rwa [← Set.mem_singleton_iff.1 h])) hmS
        exact congrArg (fun m => m e.2.1) this
    · have := Submodule.finrank_mono (hTp c)
      change _ ≤ _ + (Q.filter fun e => e.1 ∈ N c).card
      omega
  have hblock : ∀ c, (N c).card ≤ 4 * r c + 2 * q c := by
    intro c
    by_cases hne : (T c).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : N c = ∅ := by simp only [N, hne, cls, Finset.biUnion_empty]
      simp [this]
    obtain ⟨g, hg⟩ := hne
    have h1 := rank_cls (F := F) (x := x) (y := y) (z := z) (T c) fun i hi =>
      (Finset.mem_filter.1 hi).2.1
    have h2 := hdrop c
    have h3 : finrank F (K F x y z) + 2 ≤
        finrank F ↥(K F x y z ⊔ pairSpan F (dl (F := F) x y) (dl x z) (p ⁻¹' {c})) := by
      obtain ⟨-, h4, h5⟩ := Finset.mem_filter.1 hg
      refine add_two le_sup_left (Submodule.mem_sup_right (left_mem _ _ (i := g) h5))
        (Submodule.mem_sup_right (right_mem _ _ (i := g) h5)) fun a b hab => ?_
      by_contra h0
      exact h4 ⟨a, b, h0, hab⟩
    change 2 * (N c).card + _ ≤ _ at h1
    simp only [r]
    omega
  -- the blocks at a point
  let B : P → Finset ι := fun o => (Finset.univ.filter fun i => ¬ Tied F x y z i ∧
    (cm F x y z o = cm F x y z (x i) ∨ cm F x y z o = cm F x y z (y i) ∨
      cm F x y z o = cm F x y z (z i))).image p
  have hBN : ∀ o c, c ∈ B o ↔ cm F x y z o ∈ N c := by
    intro o c
    simp only [B, N, T, mem_cls, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨g, ⟨h0, h1⟩, h2⟩ => ⟨g, ⟨h0, h2⟩, h1⟩, fun ⟨g, ⟨h0, h2⟩, h1⟩ => ⟨g, ⟨h0, h1⟩, h2⟩⟩
  have hBle : ∀ o o', (B o').card ≤ (B o).card := by
    intro o o'
    obtain ⟨e, s, hx, hy, hz, hq⟩ := H.trans o o'
    obtain ⟨σ', hσ'⟩ := (HardCase.dl_sym (F := F) e s hx hy hz).exists_res
    have hinv : ∀ i j, p i = p j → p (e i) = p (e j) := fun i j hij =>
      (hp _ _).2 (hσ'.rel ((hp _ _).1 hij))
    have hcm : ∀ a b, cm F x y z (s a) = cm F x y z (s b) → cm F x y z a = cm F x y z b := by
      intro a b h
      have := cl_sym (F := F) (x := x) (y := y) (z := z) (e := e.symm) (s := s.symm)
        (fun i => by rw [Equiv.eq_symm_apply, ← hx, Equiv.apply_symm_apply])
        (fun i => by rw [Equiv.eq_symm_apply, ← hy, Equiv.apply_symm_apply])
        (fun i => by rw [Equiv.eq_symm_apply, ← hz, Equiv.apply_symm_apply]) (Quotient.exact h)
      rw [s.symm_apply_apply, s.symm_apply_apply] at this
      exact Quotient.sound this
    have h1 : B o' ⊆ (Finset.univ.filter fun i => ¬ Tied F x y z i ∧
        (cm F x y z o = cm F x y z (x i) ∨ cm F x y z o = cm F x y z (y i) ∨
          cm F x y z o = cm F x y z (z i))).image fun g => p (e g) := by
      intro c hc
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨g, rfl⟩ := e.surjective g
      refine Finset.mem_image.2 ⟨g, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, hy, hz, ← hq,
        tied_sym hx hy hz] at hg ⊢
      exact ⟨hg.1, hg.2.imp (hcm _ _) (Or.imp (hcm _ _) (hcm _ _))⟩
    exact (Finset.card_le_card h1).trans (card_image_le' _ _ _ fun i j hij => hinv i j hij)
  obtain ⟨o⟩ : Nonempty P := Fintype.card_pos_iff.1 hodd.pos
  set β₀ := (B o).card with hβ₀
  have hB : ∀ q, (B q).card = β₀ := fun q => le_antisymm (hBle o q) (hBle q o)
  have hBd : ∀ d : Cl F x y z, (Finset.univ.filter fun c => d ∈ N c).card = β₀ := by
    intro d
    obtain ⟨a, rfl⟩ := Quotient.exists_rep d
    rw [← hB a]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hBN a c).symm
  by_cases hβ : 2 ≤ β₀
  · -- several blocks at each point
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hblock c
    have hc1 : ∑ c, (N c).card = Fintype.card (Cl F x y z) * β₀ := by
      have : ∀ c, (N c).card = ∑ d : Cl F x y z, if d ∈ N c then 1 else 0 := fun c => by simp
      simp only [this]
      rw [Finset.sum_comm]
      simp [hBd]
    have hc2 : ∑ c, q c = Q.card * β₀ := by
      have : ∀ c, q c = ∑ e ∈ Q, if e.1 ∈ N c then 1 else 0 := fun c => by
        simp only [q, Finset.card_filter]
      simp only [this]
      rw [Finset.sum_comm]
      simp [hBd]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1, hc2] at hsum
    have hfin : Fintype.card (Cl F x y z) ≤ 2 * ∑ c, r c + 2 * Q.card := by
      by_contra hlt
      push Not at hlt
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd] at hsum
      have := Nat.mul_le_mul_left (2 * ∑ c, r c + d + 1) hβ
      linarith
    omega
  · -- one block
    by_cases hc1 : Fintype.card (Cl F x y z) = 1
    · omega
    have hsub : ∀ a, ∀ c ∈ B a, ∀ c' ∈ B a, c = c' := fun a =>
      Finset.card_le_one.1 (by rw [hB]; omega)
    have hpB : ∀ i, ¬ Tied F x y z i → p i ∈ B (x i) ∧ p i ∈ B (y i) ∧ p i ∈ B (z i) := by
      intro i hi
      refine ⟨?_, ?_, ?_⟩ <;> refine Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hi, by simp⟩)
    have hBconst : ∀ a b, B a = B b := by
      refine H.conn (Setoid.ker B) fun i => ?_
      by_cases hi : Tied F x y z i
      · obtain ⟨h1, h2⟩ := cl_tied hi
        have h1 : cm F x y z (x i) = cm F x y z (y i) := Quotient.sound h1
        have h2 : cm F x y z (x i) = cm F x y z (z i) := Quotient.sound h2
        constructor <;> refine Setoid.ker_def.2 (Finset.ext fun c => ?_)
        · rw [hBN, hBN, h1]
        · rw [hBN, hBN, h2]
      · obtain ⟨h1, h2, h3⟩ := hpB i hi
        have key : ∀ a, p i ∈ B a → B a = {p i} := fun a ha =>
          Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun c hc => hsub a c hc _ ha⟩
        exact ⟨Setoid.ker_def.2 ((key _ h1).trans (key _ h2).symm),
          Setoid.ker_def.2 ((key _ h1).trans (key _ h3).symm)⟩
    obtain ⟨g, hg⟩ : ∃ g, ¬ Tied F x y z g := by
      by_contra hcon
      push Not at hcon
      apply hc1
      rw [Fintype.card_eq_one_iff]
      refine ⟨cm F x y z o, fun d => ?_⟩
      obtain ⟨a, rfl⟩ := Quotient.exists_rep d
      exact Quotient.sound (H.conn (cl F x y z) (fun i => cl_tied (hcon i)) a o)
    have hpg : ∀ i, ¬ Tied F x y z i → p i = p g := fun i hi =>
      hsub (x i) _ (hpB i hi).1 _ (hBconst (x g) (x i) ▸ (hpB g hg).1)
    -- the untied triples connect the classes
    set S := pairSpan F (dl (F := F) x y) (dl x z) (T (p g) : Set ι) with hS
    have hrank : finrank F (K1 F x y z) + Fintype.card (Cl F x y z) ≤
        finrank F ↥(K1 F x y z ⊔ S) + 1 := by
      let Z := (K1 F x y z).dualCoannihilator
      let Y := (K1 F x y z ⊔ S).dualCoannihilator
      let L : (Cl F x y z → F) →ₗ[F] (P → F) := LinearMap.funLeft F F (cm F x y z)
      have hL : Function.Injective L :=
        LinearMap.funLeft_injective_of_surjective F F _ Quotient.mk_surjective
      have hLZ : LinearMap.range L ≤ Z := by
        rintro _ ⟨f, rfl⟩
        rw [Submodule.mem_dualCoannihilator]
        intro m hm
        have : K1 F x y z ≤ LinearMap.ker (LinearMap.applyₗ (R := F) (L f)) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨hK, i, a, b, rfl⟩
          by_cases h0 : a = 0 ∧ b = 0
          · simp [h0.1, h0.2]
          obtain ⟨h1, h2⟩ := cl_tied (i := i) ⟨a, b, h0, hK⟩
          have h1 : cm F x y z (y i) = cm F x y z (x i) := (Quotient.sound h1).symm
          have h2 : cm F x y z (z i) = cm F x y z (x i) := (Quotient.sound h2).symm
          simp [L, LinearMap.funLeft_apply, h1, h2]
        exact this hm
      have hYZ : Y ≤ Z := Submodule.dualCoannihilator_anti le_sup_left
      have hinf : finrank F ↥(Y ⊓ LinearMap.range L) ≤ 1 := by
        refine finrank_le_one ⟨fun _ => 1, ?_, ⟨fun _ => 1, rfl⟩⟩ ?_
        · rw [SetLike.mem_coe, Submodule.mem_dualCoannihilator]
          intro m hm
          have : K1 F x y z ⊔ S ≤ LinearMap.ker (LinearMap.applyₗ (R := F) (fun _ : P => (1 : F))) := by
            refine sup_le (Submodule.span_le.2 ?_) (pairSpan_le fun i _ => ?_)
            · rintro _ ⟨-, i, a, b, rfl⟩; simp
            · constructor <;> simp
          exact this hm
        · rintro ⟨f, hf, ⟨f', rfl⟩⟩
          refine ⟨L f' o, Subtype.ext (funext fun a => ?_)⟩
          have := H.conn (Setoid.ker (L f')) (fun i => by
            by_cases hi : Tied F x y z i
            · obtain ⟨h1, h2⟩ := cl_tied hi
              have h1 : cm F x y z (x i) = cm F x y z (y i) := Quotient.sound h1
              have h2 : cm F x y z (x i) = cm F x y z (z i) := Quotient.sound h2
              exact ⟨congrArg f' h1, congrArg f' h2⟩
            · have hiT : i ∈ (T (p g) : Set ι) :=
                Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hpg i hi⟩)
              have h3 := (Submodule.mem_dualCoannihilator _).1 hf
              exact ⟨(sub_eq_zero.1 (h3 _ (Submodule.mem_sup_right (left_mem _ _ hiT)))).symm,
                (sub_eq_zero.1 (h3 _ (Submodule.mem_sup_right (right_mem _ _ hiT)))).symm⟩) o a
          have h4 : L f' o = L f' a := this
          simp [h4]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.range L)
      have h2 := Submodule.finrank_mono (sup_le hYZ hLZ)
      have h3 := LinearMap.finrank_range_of_inj hL
      rw [finrank_fintype_fun_eq_card] at h3
      have h4 := dim_add (K1 F x y z)
      have h5 := dim_add (K1 F x y z ⊔ S)
      change finrank F Z + _ = _ at h4
      change finrank F Y + _ = _ at h5
      omega
    have h1 := hdrop (p g)
    rw [← hS] at h1
    have h2 : q (p g) ≤ Q.card := Finset.card_filter_le _ _
    have h3 : r (p g) ≤ ∑ c, r c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    obtain ⟨m, hm⟩ := hcodd
    have h4 : 2 * m + 1 + finrank F (K F x y z) ≤ finrank F ↥(K F x y z ⊔ pairSpan F
      (dl (F := F) x y) (dl x z) (p ⁻¹' {p g})) + Q.card + 1 := by omega
    have h5 : m ≤ r (p g) + Q.card := by simp only [r]; omega
    omega

end TSys
end NormalLift
