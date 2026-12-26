import Parity.Rank

/-! Lovász's min-max formula for linear matroid parity over an infinite field. -/

open Module

namespace Parity

universe u v
variable {F : Type v} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Sums
variable {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

omit [DecidableEq ι] in
/-- Independent subspaces inside `R` have total dimension at most `dim R`. -/
lemma sum_finrank_le (M : ι → Submodule F U) (R : Submodule F U) (hM : ∀ c, M c ≤ R)
    (hind : ∀ x : (c : ι) → M c, ∑ c, (x c : U) = 0 → x = 0) :
    ∑ c, finrank F (M c) ≤ finrank F R := by
  let L : ((c : ι) → M c) →ₗ[F] U := ∑ c, (M c).subtype.comp (LinearMap.proj c)
  have hL : ∀ x, L x = ∑ c, (x c : U) := fun x => by simp [L]
  rw [← finrank_pi_fintype F, ← LinearMap.finrank_range_of_inj (f := L) (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => hind x (by rw [← hL, hx]))]
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  rw [hL]
  exact R.sum_mem fun c _ => hM c (x c).2

omit [Fintype ι] in
lemma matching_subset {a b : ι → U} {S T : Finset ι} (hS : finrank F (pairSpan F a b S) = 2 * S.card)
    (hT : T ⊆ S) : finrank F (pairSpan F a b T) = 2 * T.card := by
  have h1 : pairSpan F a b S ≤ pairSpan F a b T ⊔ pairSpan F a b ↑(S \ T) :=
    pairSpan_le fun i hi => by
      by_cases h : i ∈ T
      · exact ⟨Submodule.mem_sup_left (left_mem a b h), Submodule.mem_sup_left (right_mem a b h)⟩
      · have h' : i ∈ (↑(S \ T) : Set ι) := by simpa using ⟨hi, h⟩
        exact ⟨Submodule.mem_sup_right (left_mem a b h'), Submodule.mem_sup_right (right_mem a b h')⟩
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (pairSpan F a b T) (pairSpan F a b ↑(S \ T))
  have h4 := finrank_pairSpan_le (F := F) a b T
  have h5 := finrank_pairSpan_le (F := F) a b (S \ T)
  have h6 := Finset.card_sdiff_add_card_eq_card hT
  omega

/-- The easy half, in a sharp form: only the part of `K` inside the span of the matching counts. -/
theorem card_add_le_value {a b : ι → U} {S : Finset ι}
    (hS : finrank F (pairSpan F a b S) = 2 * S.card) (K : Submodule F U) (p : ι → ι) :
    S.card + finrank F K ≤ value a b K p + finrank F ↥(K ⊓ pairSpan F a b S) := by
  let T : ι → Finset ι := fun c => S.filter (fun i => p i = c)
  let P : ι → Submodule F U := fun c => pairSpan F a b (T c)
  have hP : ∀ c, finrank F (P c) = 2 * (T c).card := fun c =>
    matching_subset hS (Finset.filter_subset _ _)
  have hcard : S.card = ∑ c, (T c).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  let L : ((c : ι) → P c) →ₗ[F] U := ∑ c, (P c).subtype.comp (LinearMap.proj c)
  have hL : ∀ x, L x = ∑ c, (x c : U) := fun x => by simp [L]
  have hker : LinearMap.ker L = ⊥ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : pairSpan F a b S ≤ LinearMap.range L := by
      have h3 : ∀ c, P c ≤ LinearMap.range L := fun c u hu => by
        refine ⟨Pi.single c ⟨u, hu⟩, ?_⟩
        rw [hL, Finset.sum_eq_single c]
        · simp
        · intro d _ hd; rw [Pi.single_eq_of_ne hd]; rfl
        · simp
      refine pairSpan_le fun i hi => ?_
      have hi' : i ∈ (↑(T (p i)) : Set ι) := by simpa [T] using hi
      exact ⟨h3 _ (left_mem a b hi'), h3 _ (right_mem a b hi')⟩
    have h3 := Submodule.finrank_mono h2
    rw [finrank_pi_fintype, Finset.sum_congr rfl fun c _ => hP c, ← Finset.mul_sum, ← hcard] at h1
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hD : ∑ c, finrank F ↥(K ⊓ P c) ≤ finrank F ↥(K ⊓ pairSpan F a b S) := by
    refine sum_finrank_le _ _ (fun c => inf_le_inf_left K
      (pairSpan_mono a b (Finset.coe_subset.2 (Finset.filter_subset _ _)))) fun x hx => ?_
    have h1 : (fun c => (⟨(x c : U), (x c).2.2⟩ : P c)) = 0 := by
      rw [← Submodule.mem_bot F, ← hker, LinearMap.mem_ker, hL]; exact hx
    funext c
    exact Subtype.ext (congrArg (fun z : P c => (z : U)) (congrFun h1 c))
  have hc : ∀ c, (T c).card ≤ finrank F ↥(K ⊓ P c) +
      (finrank F ↥(K ⊔ pairSpan F a b (p ⁻¹' {c})) - finrank F K) / 2 := by
    intro c
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (P c)
    have h2 : finrank F ↥(K ⊔ P c) ≤ finrank F ↥(K ⊔ pairSpan F a b (p ⁻¹' {c})) :=
      Submodule.finrank_mono (sup_le_sup_left (pairSpan_mono a b fun i hi => by
        simpa using (Finset.mem_filter.1 hi).2) _)
    have h3 := hP c
    omega
  have h := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hc c
  rw [Finset.sum_add_distrib, ← hcard] at h
  rw [value]
  omega

/-- The easy half: a matching is never larger than a value. -/
theorem card_le_value {a b : ι → U} {S : Finset ι} (hS : finrank F (pairSpan F a b S) = 2 * S.card)
    (K : Submodule F U) (p : ι → ι) : S.card ≤ value a b K p := by
  have h1 := card_add_le_value hS K p
  have h2 := Submodule.finrank_mono (inf_le_left : K ⊓ pairSpan F a b S ≤ K)
  omega

end Sums

section Critical
variable {W : Type u} [AddCommGroup W] [Module F W] [FiniteDimensional F W] {α β : ι → Dual F W}

/-- Vectors at which all pairs of a block take a common multiple of their value at `f`. -/
def flatSub (α β : ι → Dual F W) (b : ι) (f : W) : Submodule F W where
  carrier := {w | ∃ κ, ∀ i, Rel α β b i → Pr α β i w f κ}
  zero_mem' := ⟨0, fun i _ => by simp [Pr]⟩
  add_mem' := by
    rintro x y ⟨κ, h⟩ ⟨κ', h'⟩
    exact ⟨κ + κ', fun i hi => ⟨by rw [map_add, (h i hi).1, (h' i hi).1]; ring,
      by rw [map_add, (h i hi).2, (h' i hi).2]; ring⟩⟩
  smul_mem' := by
    rintro c x ⟨κ, h⟩
    exact ⟨c * κ, fun i hi => ⟨by rw [map_smul, (h i hi).1, smul_eq_mul]; ring,
      by rw [map_smul, (h i hi).2, smul_eq_mul]; ring⟩⟩

variable [Infinite F]

lemma ker_flat {t : ι → F} (G : Gen α β t) {b : ι} {f g : W} (hf : Gd α β t b f)
    (hg : form α β t g = 0) : g ∈ flatSub α β b f :=
  block_pr G hf (fun hn => exists_pr hn (iso α β G.1 b hf.1 hg))
    fun _ _ _ _ _ hA _ _ hx => pr_ker hA hf.1 hg hx

/-- The critical case. The colours are the classes of `Rel`, which depends only on `α` and `β`. -/
lemma critical
    (hJ : ∀ m : Dual F W, (∀ t, Opt α β t → ∀ f, form α β t f = 0 → m f = 0) → m = 0) :
    ∃ (t : ι → F) (p : ι → ι), (∀ i j, p i = p j ↔ Rel α β i j) ∧
      2 * value α β (⊥ : Submodule F (Dual F W)) p + finrank F (LinearMap.ker (form α β t)) ≤ finrank F W := by
  classical
  obtain ⟨hO, t, G⟩ := gen_copen hJ
  have G : Gen α β t := G
  let q : Setoid ι := ⟨Rel α β, rel_eqv⟩
  let p : ι → ι := fun i => (Quotient.mk q i).out
  have hp : ∀ i, Rel α β (p i) i := fun i => Quotient.exact (Quotient.out_eq (Quotient.mk q i))
  have hpp : ∀ i j, Rel α β i j → p i = p j := fun i j h => by
    show (Quotient.mk q i).out = (Quotient.mk q j).out
    rw [Quotient.sound (s := q) h]
  refine ⟨t, p, fun i j => ⟨fun h => rel_eqv.trans (rel_eqv.symm (hp i)) (h ▸ hp j), hpp i j⟩, ?_⟩
  choose f hf using exists_gd G
  let A := form α β t
  let M : ι → Submodule F (Dual F W) := fun c =>
    if p c = c then UB α β c ⊓ LinearMap.range A else ⊥
  have hM1 : ∀ c, M c ≤ LinearMap.range A := fun c => by
    by_cases h : p c = c <;> simp [M, h]
  have hfl : ∀ c w, A w ∈ M c → ∀ b, p b = b → b ≠ c → w ∈ flatSub α β b (f b) := by
    intro c w hw b hb hbc
    by_cases h : p c = c
    · simp only [M, h, ite_true] at hw
      exact flat_other hO G (fun h' => hbc (by rw [← h, ← hb, hpp _ _ h'])) (hf b) hw.1
    · simp only [M, h, ite_false, Submodule.mem_bot] at hw
      exact ker_flat G (hf b) hw
  have hzero : ∀ w, (∀ b, p b = b → w ∈ flatSub α β b (f b)) → A w = 0 := by
    intro w hw
    refine flat_zero hJ G ⟨w, rfl, fun b => ?_⟩
    obtain ⟨κ, hκ⟩ := hw (p b) (hpp _ _ (hp b))
    exact ⟨f (p b), ⟨(hf _).1, fun i hi => (hf _).2 i (rel_eqv.trans (hp b) hi)⟩, κ,
      fun i hi => hκ i (rel_eqv.trans (hp b) hi)⟩
  have hsum : ∑ c, finrank F (M c) ≤ finrank F (LinearMap.range A) := by
    refine sum_finrank_le M _ hM1 fun x hx => ?_
    choose w hw using fun c => hM1 c (x c).2
    funext c
    refine Subtype.ext ?_
    show (x c : Dual F W) = 0
    rw [← hw c]
    refine hzero _ fun b hb => ?_
    by_cases hbc : b = c
    · subst hbc
      have h1 : w b = (∑ d, w d) - ∑ d ∈ Finset.univ.erase b, w d := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]; abel
      rw [h1]
      refine Submodule.sub_mem _ (ker_flat G (hf b) ?_) (Submodule.sum_mem _ fun d hd => ?_)
      · rw [map_sum, ← hx]; exact Finset.sum_congr rfl fun d _ => hw d
      · exact hfl d _ (by rw [hw d]; exact (x d).2) b hb (Finset.ne_of_mem_erase hd).symm
    · exact hfl c _ (by rw [hw c]; exact (x c).2) b hb hbc
  have hsub : ∀ c, p c = c → pairSpan F α β (p ⁻¹' {c}) = UB α β c := by
    intro c hc
    have : p ⁻¹' {c} = {i | Rel α β c i} := by
      ext i
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => h ▸ hp i, fun h => by rw [← hpp _ _ h, hc]⟩
    rw [this]; rfl
  have hkill : ∀ c u, u ∈ UB α β c → u (f c) = 0 → u ∈ LinearMap.range A := by
    intro c u hu h0
    exact mem_range α β fun g hg => by
      obtain ⟨κ, hκ⟩ := ker_flat G (hf c) hg
      rw [span_pr hκ hu, h0, mul_zero]
  have hdim : ∀ c, 2 * (finrank F (pairSpan F α β (p ⁻¹' {c})) / 2) ≤ finrank F (M c) := by
    intro c
    by_cases hc : p c = c
    · have hMc : M c = UB α β c ⊓ LinearMap.range A := by simp [M, hc]
      rw [hsub c hc]
      have h1 : finrank F (UB α β c) ≤ finrank F (M c) + 1 := by
        let E : UB α β c →ₗ[F] F := (LinearMap.applyₗ (f c)).comp (UB α β c).subtype
        have h2 := LinearMap.finrank_range_add_finrank_ker E
        have h3 : finrank F (LinearMap.range E) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range E)
        have h4 : finrank F (LinearMap.ker E) ≤ finrank F (M c) := by
          rw [← Submodule.finrank_map_subtype_eq]
          apply Submodule.finrank_mono
          rintro _ ⟨u, hu, rfl⟩
          rw [hMc]
          exact ⟨u.2, hkill c _ u.2 hu⟩
        omega
      have h2 : Even (finrank F (M c)) := by
        choose w hw using fun x : M c => hM1 c x.2
        obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
          (LinearMap.range_rangeRestrict A)
        let τ : M c →ₗ[F] W := σ.comp (Submodule.inclusion (hM1 c))
        have hτ : ∀ x : M c, A (τ x) = x := fun x =>
          congrArg Subtype.val (LinearMap.congr_fun hσ (Submodule.inclusion (hM1 c) x))
        refine even_of_alt _ (M c) (LinearMap.compl₁₂ A τ τ) rfl (fun x => form_self α β t _)
          fun x hx => Subtype.ext ?_
        rw [← hτ x]
        refine hzero _ fun b hb => ?_
        by_cases hbc : b = c
        · subst hbc
          have hU : ∀ u ∈ UB α β b, u (f b) = 0 → u (τ x) = 0 := by
            intro u hu h0
            have hu' : u ∈ M b := by rw [hMc]; exact ⟨hu, hkill b u hu h0⟩
            have h3 : A (τ x) (τ ⟨u, hu'⟩) = 0 := LinearMap.congr_fun hx ⟨u, hu'⟩
            have h4 : A (τ ⟨u, hu'⟩) (τ x) = 0 := by
              rw [form_swap]; exact neg_eq_zero.2 h3
            rwa [hτ] at h4
          by_cases hex : ∃ u ∈ UB α β b, u (f b) ≠ 0
          · obtain ⟨u, hu, hne⟩ := hex
            have key : ∀ v ∈ UB α β b, v (τ x) = u (τ x) / u (f b) * v (f b) := by
              intro v hv
              have := hU (v - (v (f b) / u (f b)) • u)
                (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hu)) (by simp [hne])
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at this
              rw [this]; ring
            exact ⟨_, fun i hi => ⟨key _ (left_mem α β hi), key _ (right_mem α β hi)⟩⟩
          · push Not at hex
            refine ⟨0, fun i hi => ?_⟩
            have := (hf b).2 i hi ⟨hex _ (left_mem α β hi), hex _ (right_mem α β hi)⟩
            simp [Pr, this.1, this.2]
        · exact hfl c _ (by rw [hτ]; exact x.2) b hb hbc
      obtain ⟨k, hk⟩ := h2
      omega
    · have : p ⁻¹' {c} = ∅ := by
        ext i
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro rfl
        exact hc (hpp _ _ (hp i))
      have h0 : pairSpan F α β (p ⁻¹' {c}) = ⊥ := by rw [this]; simp [pairSpan]
      rw [h0, finrank_bot]; omega
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 : 2 * value α β (⊥ : Submodule F (Dual F W)) p ≤ ∑ c, finrank F (M c) := by
    rw [value, finrank_bot, zero_add, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [bot_sup_eq, Nat.sub_zero]
    exact hdim c
  show _ + finrank F (LinearMap.ker A) ≤ _
  omega

end Critical

section Reduction

lemma finrank_comap_eq {U U' : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup U'] [Module F U'] (A : U →ₗ[F] U') (hA : Function.Surjective A)
    (D : Submodule F U') : finrank F (D.comap A) = finrank F (LinearMap.ker A) + finrank F D := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.domRestrict (D.comap A))
  have h2 : LinearMap.range (A.domRestrict (D.comap A)) = D := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, LinearMap.range_eq_top.2 hA, top_inf_eq]
  have hle : LinearMap.ker A ≤ D.comap A := fun f hf => by
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hf]; exact D.zero_mem
  have h3 : finrank F (LinearMap.ker (A.domRestrict (D.comap A))) = finrank F (LinearMap.ker A) := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [h2, h3] at h1
  omega

theorem exists_value [Infinite F] : ∀ (n : ℕ) (W : Type u) [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (α β : ι → Dual F W), finrank F W = n →
    ∃ (t : ι → F) (K : Submodule F (Dual F W)) (p : ι → ι),
      2 * value α β K p + finrank F (LinearMap.ker (form α β t)) ≤ finrank F W := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ α β hn
    by_cases hJ : ∀ m : Dual F W, (∀ t, Opt α β t → ∀ f, form α β t f = 0 → m f = 0) → m = 0
    · obtain ⟨t, p, -, h⟩ := critical hJ
      exact ⟨t, ⊥, p, h⟩
    push Not at hJ
    obtain ⟨k, hk, hk0⟩ := hJ
    set W' := LinearMap.ker k with hW'
    have hdim : finrank F W' + 1 = finrank F W := by
      have h1 := LinearMap.finrank_range_add_finrank_ker k
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hk0), finrank_top, finrank_self] at h1
      rw [hW']; omega
    set R := W'.dualRestrict with hR
    obtain ⟨t', K', p, hle⟩ := ih (finrank F W') (by omega) W' (fun i => R (α i)) (fun i => R (β i)) rfl
    obtain ⟨t, ht, ht'⟩ := walk' (copen_opt α β) (copen_opt (fun i => R (α i)) (fun i => R (β i)))
      (exists_opt _ _) (exists_opt _ _)
    have hRs : Function.Surjective R := Subspace.dualRestrict_surjective
    have hRk : finrank F (LinearMap.ker R) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker R
      rw [LinearMap.range_eq_top.2 hRs, finrank_top, Subspace.dual_finrank_eq,
        Subspace.dual_finrank_eq] at h1
      omega
    refine ⟨t, K'.comap R, p, ?_⟩
    have hval : value α β (K'.comap R) p = value (fun i => R (α i)) (fun i => R (β i)) K' p + 1 := by
      have h1 : ∀ T : Set ι, K'.comap R ⊔ pairSpan F α β T
          = (K' ⊔ pairSpan F (fun i => R (α i)) (fun i => R (β i)) T).comap R := by
        intro T
        have hk' : LinearMap.ker R ≤ K'.comap R ⊔ pairSpan F α β T :=
          le_sup_of_le_left fun f hf => by
            rw [Submodule.mem_comap, LinearMap.mem_ker.1 hf]; exact K'.zero_mem
        refine (Submodule.comap_map_eq_self hk').symm.trans ?_
        rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hRs, map_pairSpan]
      have h2 : ∀ T : Set ι, finrank F ↥(K'.comap R ⊔ pairSpan F α β T)
          = 1 + finrank F ↥(K' ⊔ pairSpan F (fun i => R (α i)) (fun i => R (β i)) T) := by
        intro T
        rw [h1, finrank_comap_eq R hRs, hRk]
      simp only [value, h2, finrank_comap_eq R hRs, hRk, Nat.add_sub_add_left]
      omega
    have hker : finrank F (LinearMap.ker (form α β t)) + 1 ≤
        finrank F (LinearMap.ker (form (fun i => R (α i)) (fun i => R (β i)) t)) := by
      obtain ⟨w, hw⟩ := mem_range α β (hk t ht)
      have hw0 : k w = 0 := by rw [← hw]; exact form_self α β t w
      have hlt : LinearMap.ker (form α β t) <
          (LinearMap.ker (form (fun i => R (α i)) (fun i => R (β i)) t)).map W'.subtype := by
        refine lt_of_le_of_ne (fun f hf => ?_) fun heq => ?_
        · refine ⟨⟨f, hk t ht f hf⟩, ?_, rfl⟩
          show form _ _ t _ = 0
          ext g
          rw [form_restrict α β W', LinearMap.mem_ker.1 hf]; rfl
        · have h1 : w ∈ LinearMap.ker (form α β t) := by
            rw [heq]
            refine ⟨⟨w, hw0⟩, ?_, rfl⟩
            show form _ _ t _ = 0
            ext g
            rw [form_restrict α β W', hw]; exact g.2
          exact hk0 (by rw [← hw]; exact h1)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rwa [Submodule.finrank_map_subtype_eq] at this
    have h3 := ht' t'
    rw [hval]
    omega

end Reduction

section Final
variable {U : Type u} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- The pairs with index in `S` are independent together. -/
def IsMatching (F : Type v) [Field F] {ι U : Type*} [AddCommGroup U] [Module F U] (a b : ι → U)
    (S : Finset ι) : Prop :=
  LinearIndependent F (Sum.elim (fun i : S => a i) (fun i : S => b i))

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional F U] in
lemma isMatching_iff (a b : ι → U) (S : Finset ι) :
    IsMatching F a b S ↔ finrank F (pairSpan F a b S) = 2 * S.card := by
  have h : Submodule.span F (Set.range (Sum.elim (fun i : S => a i) (fun i : S => b i)))
      = pairSpan F a b S := by
    unfold pairSpan
    congr 1
    ext m
    simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr, Subtype.exists,
      Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [⟨i, hi, Or.inl rfl⟩, ⟨i, hi, Or.inr rfl⟩]
    · rintro ⟨i, hi, rfl | rfl⟩
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
  rw [IsMatching, linearIndependent_iff_card_eq_finrank_span, Set.finrank, h]
  simp only [Fintype.card_sum, Fintype.card_coe]
  constructor <;> intro h <;> omega

/-- **Lovász's min-max formula for linear matroid parity**, over an infinite field.
Every matching `S` has at most `dim K + ∑_c ⌊r_c / 2⌋` pairs, for each subspace `K` and each
colouring `p` of the pairs, where `r_c` is the rank modulo `K` of the pairs of colour `c`;
and for some `S`, `K`, `p` equality holds. -/
theorem matroid_parity [Infinite F] (a b : ι → U) :
    (∀ S (K : Submodule F U) p, IsMatching F a b S → S.card ≤ value a b K p) ∧
    ∃ S, ∃ K : Submodule F U, ∃ p, IsMatching F a b S ∧ S.card = value a b K p := by
  have h1 : ∀ S (K : Submodule F U) p, IsMatching F a b S → S.card ≤ value a b K p := fun S K p h =>
    card_le_value ((isMatching_iff a b S).1 h) K p
  refine ⟨h1, ?_⟩
  let e := Module.evalEquiv F U
  obtain ⟨S, t, hS, hle, ht⟩ := exists_matching _ (Dual F U) (fun i => e (a i)) (fun i => e (b i)) rfl
  obtain ⟨t', K, p, hv⟩ := exists_value _ (Dual F U) (fun i => e (a i)) (fun i => e (b i)) rfl
  have ht' := ht t'
  have hS' : IsMatching F a b S := by
    rw [isMatching_iff, ← hS]
    have := map_pairSpan (F := F) e.toLinearMap a b (S : Set ι)
    exact (LinearEquiv.finrank_map_eq e _).symm.trans (congrArg (fun P : Submodule F _ => finrank F P) this)
  refine ⟨S, K.comap e.toLinearMap, p, hS', le_antisymm (h1 _ _ _ hS') ?_⟩
  have h2 : value a b (K.comap e.toLinearMap) p = value (fun i => e (a i)) (fun i => e (b i)) K p := by
    have h3 : ∀ D : Submodule F (Dual F (Dual F U)), finrank F (D.comap e.toLinearMap) = finrank F D := by
      intro D
      rw [finrank_comap_eq _ e.surjective, LinearMap.ker_eq_bot.2 e.injective, finrank_bot, zero_add]
    have h4 : ∀ T : Set ι, K.comap e.toLinearMap ⊔ pairSpan F a b T
        = (K ⊔ pairSpan F (fun i => e (a i)) (fun i => e (b i)) T).comap e.toLinearMap := by
      intro T
      have h5 : (pairSpan F a b T).map e.toLinearMap
          = pairSpan F (fun i => e (a i)) (fun i => e (b i)) T := map_pairSpan e.toLinearMap a b T
      apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
      rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective e.surjective,
        Submodule.map_comap_eq_of_surjective e.surjective, h5]
    have h6 : ∀ T : Set ι, finrank F ↥(K.comap e.toLinearMap ⊔ pairSpan F a b T)
        = finrank F ↥(K ⊔ pairSpan F (fun i => e (a i)) (fun i => e (b i)) T) := by
      intro T
      rw [h4, h3]
    simp only [value, h6, h3]
  rw [h2]
  omega

omit [DecidableEq ι] in
/-- Lemma N2 of `NONBIPARTITE.md`: if `K` and `p` attain the minimum, `K` lies in the span of every
matching of the largest size. -/
theorem le_span_of_card_eq {a b : ι → U} {S : Finset ι} (hS : IsMatching F a b S)
    {K : Submodule F U} {p : ι → ι} (h : S.card = value a b K p) : K ≤ pairSpan F a b S := by
  classical
  have h1 := card_add_le_value ((isMatching_iff a b S).1 hS) K p
  exact inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left (by omega))

end Final

end Parity
