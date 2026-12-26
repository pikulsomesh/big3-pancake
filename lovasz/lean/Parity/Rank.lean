import Parity.Blocks

/-! Counting: the rank of a generic sum of `αᵢ ∧ βᵢ` against the min-max value, and matchings. -/

open Module

namespace Parity

universe u v
variable {F : Type v} [Field F] {ι : Type*}

section Codim
variable {E : Type*} [AddCommGroup E] [Module F E]

lemma decompose {φ ψ : Dual F E} {x y : E} (hD : φ x * ψ y - ψ x * φ y ≠ 0) (v : E) :
    ∃ p q : F, φ (v - p • x - q • y) = 0 ∧ ψ (v - p • x - q • y) = 0 := by
  refine ⟨(φ v * ψ y - ψ v * φ y) / (φ x * ψ y - ψ x * φ y),
    (φ x * ψ v - ψ x * φ v) / (φ x * ψ y - ψ x * φ y), ?_, ?_⟩
  · simp only [map_sub, map_smul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_sub, ← add_div, sub_eq_zero, eq_div_iff hD]
    ring
  · simp only [map_sub, map_smul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, sub_sub, ← add_div, sub_eq_zero, eq_div_iff hD]
    ring

variable [FiniteDimensional F E]

lemma finrank_codim {φ ψ : Dual F E} {x y : E} (hD : φ x * ψ y - ψ x * φ y ≠ 0) :
    finrank F ↥(LinearMap.ker φ ⊓ LinearMap.ker ψ) + 2 = finrank F E := by
  have hs : Function.Surjective (φ.prod ψ) := by
    rintro ⟨a, b⟩
    refine ⟨((a * ψ y - b * φ y) / (φ x * ψ y - ψ x * φ y)) • x +
      ((φ x * b - ψ x * a) / (φ x * ψ y - ψ x * φ y)) • y, ?_⟩
    refine Prod.ext ?_ ?_
    · show φ _ = a
      simp only [map_add, map_smul, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring
    · show ψ _ = b
      simp only [map_add, map_smul, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]; ring
  have h := LinearMap.finrank_range_add_finrank_ker (φ.prod ψ)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, LinearMap.ker_prod] at h
  simp only [finrank_prod, finrank_self] at h
  omega

end Codim

/-- A nondegenerate alternating form lives in even dimension. -/
lemma even_of_alt : ∀ (n : ℕ) (E : Type u) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (B : E →ₗ[F] Dual F E), finrank F E = n → (∀ x, B x x = 0) → (∀ x, B x = 0 → x = 0) →
    Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ _ B hn halt hinj
    have hsw : ∀ x y, B x y = - B y x := fun x y => by
      have := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt] at this
      linear_combination this
    by_cases h0 : ∃ x : E, x ≠ 0
    · obtain ⟨x, hx⟩ := h0
      obtain ⟨y, hy⟩ : ∃ y, B x y ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (hinj x (LinearMap.ext h))
      have hD : B x x * B y y - B y x * B x y ≠ 0 := by
        rw [halt, hsw y x]; simpa using hy
      have hdim := finrank_codim hD
      set E' := LinearMap.ker (B x) ⊓ LinearMap.ker (B y) with hE'
      have := ih (finrank F E') (by omega) E' (E'.dualRestrict.comp (B.comp E'.subtype)) rfl
        (fun z => halt z.1) (fun z hz => by
          refine Subtype.ext (hinj _ (LinearMap.ext fun v => ?_))
          obtain ⟨p, q, h1, h2⟩ := decompose hD v
          have h3 : B z.1 (v - p • x - q • y) = 0 :=
            congrArg (fun φ => φ ⟨v - p • x - q • y, h1, h2⟩) hz
          have h4 : B z.1 x = 0 := by rw [hsw]; simpa using z.2.1
          have h5 : B z.1 y = 0 := by rw [hsw]; simpa using z.2.2
          simpa [map_sub, h4, h5] using h3)
      rw [← hn, ← hdim]
      exact this.add even_two
    · push Not at h0
      have : Subsingleton E := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
      rw [← hn, finrank_zero_of_subsingleton]; exact Even.zero

section Spans
variable {U : Type*} [AddCommGroup U] [Module F U]

variable (F) in
/-- The span of the pairs with index in `T`. -/
def pairSpan (a b : ι → U) (T : Set ι) : Submodule F U :=
  Submodule.span F {m | ∃ i ∈ T, m = a i ∨ m = b i}

lemma left_mem (a b : ι → U) {T : Set ι} {i : ι} (h : i ∈ T) : a i ∈ pairSpan F a b T :=
  Submodule.subset_span ⟨i, h, Or.inl rfl⟩

lemma right_mem (a b : ι → U) {T : Set ι} {i : ι} (h : i ∈ T) : b i ∈ pairSpan F a b T :=
  Submodule.subset_span ⟨i, h, Or.inr rfl⟩

lemma pairSpan_le {a b : ι → U} {T : Set ι} {P : Submodule F U}
    (h : ∀ i ∈ T, a i ∈ P ∧ b i ∈ P) : pairSpan F a b T ≤ P := by
  refine Submodule.span_le.2 ?_
  rintro m ⟨i, hi, rfl | rfl⟩
  exacts [(h i hi).1, (h i hi).2]

lemma pairSpan_mono (a b : ι → U) {T T' : Set ι} (h : T ⊆ T') :
    pairSpan F a b T ≤ pairSpan F a b T' :=
  pairSpan_le fun _ hi => ⟨left_mem a b (h hi), right_mem a b (h hi)⟩

lemma map_pairSpan {U' : Type*} [AddCommGroup U'] [Module F U'] (R : U →ₗ[F] U') (a b : ι → U)
    (T : Set ι) : (pairSpan F a b T).map R = pairSpan F (fun i => R (a i)) (fun i => R (b i)) T := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    exact pairSpan_le fun i hi => ⟨left_mem (fun i => R (a i)) (fun i => R (b i)) hi,
      right_mem (fun i => R (a i)) (fun i => R (b i)) hi⟩
  · exact pairSpan_le fun i hi => ⟨Submodule.mem_map_of_mem (left_mem a b hi),
      Submodule.mem_map_of_mem (right_mem a b hi)⟩

lemma finrank_pairSpan_le [FiniteDimensional F U] [DecidableEq ι] (a b : ι → U) (S : Finset ι) :
    finrank F (pairSpan F a b S) ≤ 2 * S.card := by
  classical
  have h : pairSpan F a b S = Submodule.span F ((S.image a ∪ S.image b : Finset U) : Set U) := by
    unfold pairSpan
    congr 1
    ext m
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_image, Set.mem_union,
      Set.mem_image]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩]
  rw [h]
  refine (finrank_span_finset_le_card _).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_image_le (s := S) (f := a)
  have := Finset.card_image_le (s := S) (f := b)
  omega

/-- The right hand side of the min-max formula: `dim K + ∑ ⌊r_c / 2⌋`, where `r_c` is the rank
modulo `K` of the pairs of colour `c`. -/
noncomputable def value [Fintype ι] (a b : ι → U) (K : Submodule F U) (p : ι → ι) : ℕ :=
  finrank F K + ∑ c, (finrank F ↥(K ⊔ pairSpan F a b (p ⁻¹' {c})) - finrank F K) / 2

end Spans

variable [Fintype ι] [DecidableEq ι]
variable {W : Type u} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

section Matching
variable (α β : ι → Dual F W)

/-- If a coordinate matters for the size of the kernel, its pair is independent on the kernel. -/
lemma drop [Infinite F] {t₀ : ι → F} {e : ι} {s₁ : F} (h0 : ¬ Opt α β t₀)
    (h1 : Opt α β (t₀ + Pi.single e s₁)) :
    ∃ f f', form α β t₀ f = 0 ∧ form α β t₀ f' = 0 ∧ bf α β e f f' ≠ 0 := by
  by_contra hcon
  have hi : ∀ f f', form α β t₀ f = 0 → form α β t₀ f' = 0 → bf α β e f f' = 0 := by
    intro f f' hf hf'
    by_contra h
    exact hcon ⟨f, f', hf, hf', h⟩
  have key : ∀ s, Opt α β (t₀ + Pi.single e s) →
      ¬ finrank F (LinearMap.ker (form α β t₀)) ≤
        finrank F (LinearMap.ker (form α β (t₀ + Pi.single e s))) :=
    fun s hs hle => h0 fun t' => hle.trans (hs t')
  by_cases hn : ∃ f₀, form α β t₀ f₀ = 0 ∧ ¬ Null α β e f₀
  · obtain ⟨f₀, hf₀, hn⟩ := hn
    obtain ⟨a, ha, hp⟩ := normal α β hn
    obtain ⟨w, hw⟩ := mem_range α β (t := t₀) (φ := bfl α β e f₀) fun f hf => by
      rw [bfl_apply]; exact hi _ _ hf₀ hf
    have M : Move α β t₀ e f₀ w a := ⟨hf₀, hw, ha, hp⟩
    have hfin := copen_opt α β _ h1 e
    have hfin' : {s | t₀ + Pi.single e s ∉ {t | Opt α β t}}.Finite := by
      refine (hfin.image (fun s => s₁ + s)).subset fun s hs => ⟨s - s₁, ?_, by simp⟩
      have : t₀ + Pi.single e s₁ + Pi.single e (s - s₁) = t₀ + Pi.single e s := by
        rw [add_assoc, ← Pi.single_add, add_sub_cancel]
      show _ ∉ _
      rw [this]; exact hs
    obtain ⟨s, -, hs, hsO⟩ := exists_s (a w) hfin'
    refine key s (by simpa using hsO) (finrank_le_of_injOn
      ((1 + s * a w) • LinearMap.id - s • a.smulRight w) _ _ (fun f hf => ?_) fun f hf h => ?_)
    · have := M.sol s (hi _ _ hf₀ (LinearMap.mem_ker.1 hf))
      rw [LinearMap.mem_ker.1 hf, smul_zero] at this
      simpa [mul_smul] using this
    · have h2 : (1 + s * a w) • f - (s * a f) • w = 0 := by simpa [mul_smul] using h
      have h3 := congrArg a h2
      simp only [map_sub, map_smul, map_zero, smul_eq_mul] at h3
      have h4 : a f = 0 := by linear_combination h3
      rw [h4] at h2
      simpa [hs] using h2
  · push Not at hn
    refine key s₁ h1 (Submodule.finrank_mono fun f hf => ?_)
    have := hn f (LinearMap.mem_ker.1 hf)
    rw [LinearMap.mem_ker, form_move, LinearMap.mem_ker.1 hf]
    simp [bfl, this.1, this.2]

end Matching

omit [DecidableEq ι] [FiniteDimensional F W] in
lemma form_restrict (α β : ι → Dual F W) (W' : Submodule F W) (t : ι → F) (f g : W') :
    form (fun i => W'.dualRestrict (α i)) (fun i => W'.dualRestrict (β i)) t f g
      = form α β t f.1 g.1 := by
  simp [form_apply, bf]

/-- A generic form of rank `2ν` contains `ν` pairs that are independent together. -/
theorem exists_matching [Infinite F] : ∀ (n : ℕ) (W : Type u) [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (α β : ι → Dual F W), finrank F W = n →
    ∃ (S : Finset ι) (t : ι → F), finrank F (pairSpan F α β S) = 2 * S.card ∧
      finrank F W ≤ 2 * S.card + finrank F (LinearMap.ker (form α β t)) ∧ Opt α β t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ α β hn
    classical
    have hne : ∃ d, ∃ t, Opt α β t ∧ (Finset.univ.filter (fun i => t i ≠ 0)).card = d :=
      let ⟨t, ht⟩ := exists_opt α β; ⟨_, t, ht, rfl⟩
    obtain ⟨t, ht, hd⟩ := Nat.find_spec hne
    by_cases h0 : t = 0
    · refine ⟨∅, t, ?_, ?_, ht⟩
      · have := finrank_pairSpan_le (F := F) α β ∅
        simpa using this
      · have : LinearMap.ker (form α β t) = ⊤ := by
          rw [LinearMap.ker_eq_top]; simp [h0, form]
        rw [this, finrank_top]; omega
    · obtain ⟨e, he⟩ := Function.ne_iff.1 h0
      set t₀ := t + Pi.single e (- t e) with ht₀
      have hback : t₀ + Pi.single e (t e) = t := by
        rw [ht₀, add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
      have hnot : ¬ Opt α β t₀ := by
        intro ho
        refine Nat.find_min hne (m := (Finset.univ.filter (fun i => t₀ i ≠ 0)).card) ?_
          ⟨t₀, ho, rfl⟩
        rw [← hd]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨e, by simpa using he, by simp [ht₀]⟩
        · intro i hi
          by_cases hie : i = e
          · subst hie; simp [ht₀] at hi
          · simpa [ht₀, hie] using hi
      obtain ⟨f, f', hf, hf', hb⟩ := drop α β hnot (hback ▸ ht)
      have hD : α e f * β e f' - β e f * α e f' ≠ 0 := hb
      have hdim := finrank_codim hD
      set W' := LinearMap.ker (α e) ⊓ LinearMap.ker (β e) with hW'
      obtain ⟨S, t', hS, hle, ho⟩ := ih (finrank F W') (by omega) W'
        (fun i => W'.dualRestrict (α i)) (fun i => W'.dualRestrict (β i)) rfl
      have hker : finrank F (LinearMap.ker (form (fun i => W'.dualRestrict (α i))
          (fun i => W'.dualRestrict (β i)) t₀)) ≤ finrank F (LinearMap.ker (form α β t)) := by
        rw [← Submodule.finrank_map_subtype_eq]
        apply Submodule.finrank_mono
        rintro _ ⟨v, hv, rfl⟩
        rw [LinearMap.mem_ker, ← hback, form_move]
        have h1 : form α β t₀ v.1 = 0 := by
          ext x
          obtain ⟨p, q, hp, hq⟩ := decompose hD x
          have h2 := form_restrict α β W' t₀ v ⟨x - p • f - q • f', hp, hq⟩
          rw [LinearMap.mem_ker.1 hv] at h2
          simp only [map_sub, map_smul, LinearMap.zero_apply] at h2
          rw [form_swap α β t₀ v.1 f, form_swap α β t₀ v.1 f', hf, hf'] at h2
          simpa using h2.symm
        have h2 : α e v.1 = 0 := v.2.1
        have h3 : β e v.1 = 0 := v.2.2
        simp [h1, bfl, h2, h3]
      have hP : 2 * S.card + 2 ≤ finrank F (pairSpan F α β ↑(insert e S)) := by
        set P := pairSpan F α β ↑(insert e S) with hPdef
        have h1 := LinearMap.finrank_range_add_finrank_ker (W'.dualRestrict.domRestrict P)
        have h2 : finrank F (pairSpan F (fun i => W'.dualRestrict (α i))
            (fun i => W'.dualRestrict (β i)) S) ≤
            finrank F (LinearMap.range (W'.dualRestrict.domRestrict P)) := by
          apply Submodule.finrank_mono
          refine pairSpan_le fun i hi => ⟨⟨⟨α i, left_mem α β ?_⟩, rfl⟩, ⟨⟨β i, right_mem α β ?_⟩, rfl⟩⟩
          all_goals simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hi
        have hae : α e ∈ P := left_mem α β (by simp)
        have hbe : β e ∈ P := right_mem α β (by simp)
        let L : F × F →ₗ[F] LinearMap.ker (W'.dualRestrict.domRestrict P) :=
          LinearMap.codRestrict _ (LinearMap.codRestrict P
            ((LinearMap.fst F F F).smulRight (α e) + (LinearMap.snd F F F).smulRight (β e))
            (fun x => P.add_mem (P.smul_mem _ hae) (P.smul_mem _ hbe))) (fun x => by
              rw [LinearMap.mem_ker]
              ext v
              have h2 : α e v.1 = 0 := v.2.1
              have h3 : β e v.1 = 0 := v.2.2
              simp [LinearMap.domRestrict_apply, h2, h3])
        have hL : Function.Injective L := by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          rintro ⟨x, y⟩ hxy
          have h3 : x • α e + y • β e = 0 := congrArg (fun z => z.1.1) hxy
          have h4 := congrArg (fun φ => φ f) h3
          have h5 := congrArg (fun φ => φ f') h3
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.zero_apply] at h4 h5
          have hx : x = 0 := (mul_eq_zero.1 (by linear_combination β e f' * h4 - β e f * h5 :
            x * (α e f * β e f' - β e f * α e f') = 0)).resolve_right hD
          have hy : y = 0 := (mul_eq_zero.1 (by linear_combination α e f * h5 - α e f' * h4 :
            y * (α e f * β e f' - β e f * α e f') = 0)).resolve_right hD
          rw [hx, hy]; rfl
        have h3 := LinearMap.finrank_le_finrank_of_injective hL
        simp only [finrank_prod, finrank_self] at h3
        omega
      have hP' := finrank_pairSpan_le (F := F) α β (insert e S)
      have hc := Finset.card_insert_le e S
      have ho' := ho t₀
      exact ⟨insert e S, t, by omega, by omega, ht⟩

end Parity
