import Parity.Main

/-! The functionals that vanish on every smallest kernel attain the minimum in the min-max formula,
as long as they do not contain a whole pair. So the minimum is attained by a subspace and a partition
that every symmetry of the pairs preserves. -/

open Module

namespace PathTheorem

open Parity

universe u v
variable {F : Type v} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type u} [AddCommGroup W] [Module F W]

/-- The functionals that vanish on every smallest kernel. -/
def core (α β : ι → Dual F W) : Submodule F (Dual F W) where
  carrier := {m | ∀ t, Opt α β t → ∀ f, form α β t f = 0 → m f = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun hx hy t ht f hf => by simp [hx t ht f hf, hy t ht f hf]
  smul_mem' := fun c x hx t ht f hf => by simp [hx t ht f hf]

variable {α β : ι → Dual F W}

omit [DecidableEq ι] in
lemma mem_core {m : Dual F W} :
    m ∈ core α β ↔ ∀ t, Opt α β t → ∀ f, form α β t f = 0 → m f = 0 := Iff.rfl

variable (α β) in
/-- Weights of largest rank for which no pair vanishes on the kernel. -/
def Free (t : ι → F) : Prop :=
  Opt α β t ∧ ∀ e, ∃ f, form α β t f = 0 ∧ ¬ Null α β e f

variable [FiniteDimensional F W] [Infinite F]

lemma copen_free (hT : ∀ e, ¬ (α e ∈ core α β ∧ β e ∈ core α β)) :
    COpen {t | Free α β t} ∧ {t | Free α β t}.Nonempty := by
  let N : ι → Set (ι → F) := fun i => {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ α i f ≠ 0} ∪
    {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ β i f ≠ 0}
  have h := copen_iInter (Finset.univ : Finset ι) N (copen_opt α β) (exists_opt α β)
    (fun i _ => (copen_ne α β _).union' (copen_ne α β _)) (fun i _ => by
      by_contra hne
      refine hT i ⟨fun t ht f hf => ?_, fun t ht f hf => ?_⟩ <;> by_contra h0
      · exact hne ⟨t, Or.inl ⟨ht, f, hf, h0⟩⟩
      · exact hne ⟨t, Or.inr ⟨ht, f, hf, h0⟩⟩)
  have heq : {t | Free α β t} = {t | t ∈ {t | Opt α β t} ∧ ∀ k ∈ Finset.univ, t ∈ N k} := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i _ => ?_⟩
      obtain ⟨f, hf, hn⟩ := h2 i
      by_cases ha : α i f = 0
      · exact Or.inr ⟨h1, f, hf, fun hb => hn ⟨ha, hb⟩⟩
      · exact Or.inl ⟨h1, f, hf, ha⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i => ?_⟩
      rcases h2 i (Finset.mem_univ _) with ⟨-, f, hf, hn⟩ | ⟨-, f, hf, hn⟩
      · exact ⟨f, hf, fun h => hn h.1⟩
      · exact ⟨f, hf, fun h => hn h.2⟩
  rw [heq]
  exact h

variable (α β) in
/-- `m` takes the value `x` at a solution of `form t w = u`. -/
def Val (u m : Dual F W) (x : F) (t : ι → F) : Prop := ∃ w, form α β t w = u ∧ m w = x

omit [Infinite F] in
/-- For `u`, `m` in the core, the value does not change with the weights. -/
lemma val_move {u m : Dual F W} (hu : u ∈ core α β) (hm : m ∈ core α β) {x : F} {t : ι → F}
    (ht : Free α β t) (hv : Val α β u m x t) (e : ι) :
    {s | Free α β (t + Pi.single e s) ∧ ¬ Val α β u m x (t + Pi.single e s)}.Finite := by
  obtain ⟨v, hv, hx⟩ := hv
  obtain ⟨f₀, hf₀, hn₀⟩ := ht.2 e
  obtain ⟨w, a, M⟩ := exists_move α β ht.1 hf₀ hn₀
  refine ((lin_finite (q := a w) one_ne_zero).insert 0).subset ?_
  rintro s ⟨hs, hnv⟩
  by_contra hcon
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or] at hcon
  obtain ⟨hs0, hs1⟩ := hcon
  have key : ∀ m ∈ core α β, m w = 0 := by
    intro m hm
    have h1 := hm _ hs.1 _ (M.ker_mem ht.1 s hf₀)
    rw [map_sub, map_smul, map_smul, hm t ht.1 _ hf₀, M.a_one] at h1
    simpa [hs0] using h1
  have hb : bf α β e f₀ v = 0 := by
    rw [← bfl_apply, ← M.w_eq, form_swap, hv, key u hu, neg_zero]
  refine hnv ⟨(1 + s * a w)⁻¹ • ((1 + s * a w) • v - (s * a v) • w), ?_, ?_⟩
  · rw [map_smul, M.sol s hb, smul_smul, inv_mul_cancel₀ hs1, one_smul, hv]
  · rw [map_smul, map_sub, map_smul, map_smul, key m hm, hx]
    simp [hs1]

omit [DecidableEq ι] [FiniteDimensional F W] [Infinite F] in
lemma form_smul (c : F) (t : ι → F) (f : W) : form α β (c • t) f = c • form α β t f := by
  ext g
  simp only [form_apply, LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] [FiniteDimensional F W] [Infinite F] in
lemma form_smul_eq {c : F} (hc : c ≠ 0) (t : ι → F) (f : W) :
    form α β (c • t) f = 0 ↔ form α β t f = 0 := by
  rw [form_smul, smul_eq_zero, or_iff_right hc]

omit [DecidableEq ι] [FiniteDimensional F W] [Infinite F] in
lemma free_smul {c : F} (hc : c ≠ 0) {t : ι → F} (ht : Free α β t) : Free α β (c • t) := by
  have h : LinearMap.ker (form α β (c • t)) = LinearMap.ker (form α β t) := by
    ext f; simp only [LinearMap.mem_ker, form_smul_eq hc]
  exact ⟨fun t' => by rw [h]; exact ht.1 t', fun e => by simpa only [form_smul_eq hc] using ht.2 e⟩

/-- The core is isotropic for the inverse form: rescaling the weights rescales the value, but
the value is constant. -/
lemma isotropic (hT : ∀ e, ¬ (α e ∈ core α β ∧ β e ∈ core α β)) {t : ι → F} (ht : Free α β t)
    {w : W} (hw : form α β t w ∈ core α β) {m : Dual F W} (hm : m ∈ core α β) : m w = 0 := by
  classical
  by_contra hne
  obtain ⟨c, hc⟩ := (({0, 1} : Set F).toFinite).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  obtain ⟨hc0, hc1⟩ := hc
  have hO := (copen_free hT).1
  obtain ⟨t', ⟨w₁, h1, h2⟩, hfr, ⟨w₂, h3, h4⟩⟩ :
      ∃ t', Val α β (form α β t w) m (m w) t' ∧
        Free α β t' ∧ Val α β (form α β t w) m (c⁻¹ * m w) t' := by
    obtain ⟨t', h, hQ⟩ := walk hO (O' := {t' | Free α β t' ∧ Val α β (form α β t w) m (c⁻¹ * m w) t'})
      (fun t' h e => ((hO t' h.1 e).union (val_move hw hm h.1 h.2 e)).subset fun s hs => by
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hcon
        exact hs ⟨hcon.1, hcon.2 hcon.1⟩)
      ⟨c • t, free_smul hc0 ht, c⁻¹ • w, by
        rw [form_smul, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul], by simp⟩
      (Val α β (form α β t w) m (m w)) (fun t' h hv e => val_move hw hm h hv e) ht ⟨w, rfl, rfl⟩
    exact ⟨t', hQ, h.2⟩
  have h5 := hm t' hfr.1 (w₁ - w₂) (by rw [map_sub, h1, h3, sub_self])
  rw [map_sub, h2, h4, sub_eq_zero] at h5
  apply hc1
  have h6 : c * m w = c * (c⁻¹ * m w) := congrArg (c * ·) h5
  rw [← mul_assoc, mul_inv_cancel₀ hc0] at h6
  exact mul_right_cancel₀ hne h6

variable (α β) in
/-- The common zeros of the core. -/
def sub : Submodule F W := (core α β).dualCoannihilator

omit [DecidableEq ι] [Infinite F] in
lemma ker_restrict : LinearMap.ker (sub α β).dualRestrict = core α β := by
  rw [Submodule.dualRestrict_ker_eq_dualAnnihilator, sub, Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- Pairs restricted to the common zeros of the core. -/
def res (α β γ : ι → Dual F W) : ι → Dual F (sub α β) := fun i => (sub α β).dualRestrict (γ i)

/-- **The min-max formula with an invariant minimiser.** The subspace is the core and the blocks are
the classes of `Rel` for the pairs restricted to the common zeros of the core. -/
theorem exists_invariant (hT : ∀ e, ¬ (α e ∈ core α β ∧ β e ∈ core α β)) :
    ∃ (t : ι → F) (p : ι → ι), Opt α β t ∧
      (∀ i j, p i = p j ↔ Rel (res α β α) (res α β β) i j) ∧
      2 * value α β (core α β) p + finrank F (LinearMap.ker (form α β t)) ≤ finrank F W := by
  classical
  set K := core α β with hK
  set α' := res α β α with hα'
  set β' := res α β β with hβ'
  have hform : ∀ t (f g : sub α β), form α' β' t f g = form α β t f.1 g.1 := fun t f g => by
    simp [form_apply, bf, hα', hβ', res]
  have hW'K : ∀ {f : W}, f ∈ sub α β ↔ ∀ m ∈ K, m f = 0 := by
    intro f; rw [sub, Submodule.mem_dualCoannihilator]
  -- a kernel element stays one
  have hkr : ∀ t, Opt α β t → ∀ f, form α β t f = 0 → ∃ hf : f ∈ sub α β, form α' β' t ⟨f, hf⟩ = 0 := by
    intro t ht f hf
    refine ⟨hW'K.2 fun m hm => hm t ht f hf, ?_⟩
    ext g; rw [hform]; simp [hf]
  have hRs : Function.Surjective (sub α β).dualRestrict := Subspace.dualRestrict_surjective
  have hcrit : ∀ m : Dual F (sub α β), (∀ t, Opt α' β' t → ∀ f, form α' β' t f = 0 → m f = 0) → m = 0 := by
    intro m hm
    obtain ⟨m, rfl⟩ := hRs m
    rw [← LinearMap.mem_ker, ker_restrict]
    intro t ht f hf
    by_contra hne
    obtain ⟨t', ⟨ht', f', hf', hne'⟩, ho⟩ := walk' (copen_ne α β m) (copen_opt α' β')
      ⟨t, ht, f, hf, hne⟩ (exists_opt _ _)
    obtain ⟨h1, h2⟩ := hkr t' ht' f' hf'
    exact hne' (hm t' ho _ h2)
  obtain ⟨t', p, hp, hle⟩ := critical hcrit
  obtain ⟨t, ht, ho⟩ := walk' (copen_free hT).1 (copen_opt α' β') (copen_free hT).2 (exists_opt _ _)
  refine ⟨t, p, ht.1, hp, ?_⟩
  -- the kernel grows by `dim K`
  have hker : finrank F (LinearMap.ker (form α β t)) + finrank F K ≤
      finrank F (LinearMap.ker (form α' β' t)) := by
    let A := form α β t
    let N := K.comap A
    have h1 := LinearMap.finrank_range_add_finrank_ker (A.domRestrict N)
    have h2 : LinearMap.range (A.domRestrict N) = K := by
      rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, inf_eq_right]
      exact fun m hm => mem_range α β fun f hf => hm t ht.1 f hf
    have h3 : finrank F (LinearMap.ker (A.domRestrict N)) = finrank F (LinearMap.ker A) := by
      rw [LinearMap.ker_domRestrict]
      refine (Submodule.comapSubtypeEquivOfLe fun f hf => ?_).finrank_eq
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hf]; exact K.zero_mem
    have h4 : finrank F N ≤ finrank F (LinearMap.ker (form α' β' t)) := by
      rw [← Submodule.finrank_map_subtype_eq]
      refine Submodule.finrank_mono fun w hw => ?_
      have hw' : w ∈ sub α β := hW'K.2 fun m hm => isotropic hT ht hw hm
      refine ⟨⟨w, hw'⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext g
      rw [hform]
      exact hW'K.1 g.2 _ hw
    rw [h2, h3] at h1
    change finrank F (LinearMap.ker A) + _ ≤ _
    omega
  have hdim : finrank F (sub α β) + finrank F K = finrank F W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (sub α β).dualRestrict
    rw [LinearMap.range_eq_top.2 hRs, finrank_top, ker_restrict, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq] at h1
    exact h1
  have hval : value α β K p = finrank F K + value α' β' (⊥ : Submodule F (Dual F (sub α β))) p := by
    have h1 : ∀ T : Set ι, K ⊔ pairSpan F α β T = (pairSpan F α' β' T).comap (sub α β).dualRestrict := by
      intro T
      have hk' : LinearMap.ker (sub α β).dualRestrict ≤ K ⊔ pairSpan F α β T := by
        rw [ker_restrict]; exact le_sup_left
      refine (Submodule.comap_map_eq_self hk').symm.trans ?_
      have h5 := map_pairSpan (F := F) (sub α β).dualRestrict α β T
      rw [Submodule.map_sup, h5]
      have : K.map (sub α β).dualRestrict = (⊥ : Submodule F (Dual F (sub α β))) := by
        rw [hK, ← ker_restrict, eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      rw [this, bot_sup_eq]; rfl
    have h2 : ∀ T : Set ι, finrank F ↥(K ⊔ pairSpan F α β T)
        = finrank F K + finrank F (pairSpan F α' β' T) := by
      intro T
      rw [h1, finrank_comap_eq (F := F) (sub α β).dualRestrict hRs, ker_restrict]
    simp only [value, h2, Nat.add_sub_cancel_left, finrank_bot, zero_add, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [bot_sup_eq]
  have := ho t'
  rw [hval]
  omega

end PathTheorem
