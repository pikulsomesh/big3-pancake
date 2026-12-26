import Parity.Form

/-! The blocks of pairs that depend on each other, when no functional is killed by every
smallest kernel. -/

open Module

namespace Parity

universe u v
variable {F : Type v} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type u} [AddCommGroup W] [Module F W]
variable (α β : ι → Dual F W)

/-- The pair `(αᵢ, βᵢ)` takes `c` times the value at `w` that it takes at `f`. -/
def Pr (i : ι) (w f : W) (c : F) : Prop := α i w = c * α i f ∧ β i w = c * β i f

/-- The pair is zero. -/
def Dead (i : ι) : Prop := α i = 0 ∧ β i = 0

variable {α β}

omit [Fintype ι] [DecidableEq ι] in
lemma exists_pr {i : ι} {f w : W} (hf : ¬ Null α β i f) (h : bf α β i f w = 0) :
    ∃ c, Pr α β i w f c := by
  obtain ⟨a, -, ha⟩ := normal α β hf
  exact ⟨a w, ha w h⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Pr.bf {i : ι} {f w : W} {c : F} (h : Pr α β i w f c) : bf α β i f w = 0 := by
  simp only [Parity.bf, h.1, h.2]; ring

omit [Fintype ι] [DecidableEq ι] in
lemma Pr.unique {i : ι} {f w : W} {c d : F} (hf : ¬ Null α β i f) (h : Pr α β i w f c)
    (h' : Pr α β i w f d) : c = d := by
  by_contra hne
  have hne := sub_ne_zero.2 hne
  exact hf ⟨(mul_eq_zero.1 (by linear_combination h'.1 - h.1 : (c - d) * α i f = 0)).resolve_left hne,
    (mul_eq_zero.1 (by linear_combination h'.2 - h.2 : (c - d) * β i f = 0)).resolve_left hne⟩

variable [FiniteDimensional F W]

/-- Avoid zero, a root of `1 + s c`, and a finite set. -/
lemma exists_s [Infinite F] (c : F) {T : Set F} (hT : T.Finite) :
    ∃ s, s ≠ 0 ∧ 1 + s * c ≠ 0 ∧ s ∉ T := by
  obtain ⟨s, hs⟩ := (((lin_finite (q := c) one_ne_zero).insert 0).union hT).exists_notMem
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, not_or] at hs
  exact ⟨s, hs.1.1, hs.1.2, hs.2⟩

variable [Infinite F]

lemma Adj.symm {t : ι → F} {i j : ι} (h : Adj α β t i j) : Adj α β t j i := by
  have ht := h.1
  obtain ⟨f, f', w, hf', hf, hw, hb⟩ := (adj_iff α β ht i j).1 h
  obtain ⟨w', hw'⟩ := mem_range α β (t := t) (φ := bfl α β i f') fun g hg => by
    rw [bfl_apply]; exact iso α β ht i hf' hg
  refine (adj_iff α β ht j i).2 ⟨f', f, w', hf, hf', hw', fun h0 => hb ?_⟩
  rw [← bfl_apply, ← hw', form_swap, hw, bfl_apply, h0, neg_zero]

/-- Dependent pairs vanish at the same kernel elements. -/
lemma null_adj {t : ι → F} {i j : ι} (h : Adj α β t i j) {g : W} (hg : form α β t g = 0)
    (hi : Null α β i g) : Null α β j g := by
  have ht := h.1
  obtain ⟨f, f', w, hf', hf, hw, hb⟩ := (adj_iff α β ht i j).1 h
  have hn : ¬ Null α β j f := by
    intro hn
    exact hb (iso α β ht i hf' (by rw [hw]; simp [bfl, hn.1, hn.2]))
  obtain ⟨a, ha, hp⟩ := normal α β hn
  have M : Move α β t j f w a := ⟨hf, hw, ha, hp⟩
  obtain ⟨s, hs0, hs, -⟩ := exists_s (a w) Set.finite_empty
  have h1 := iso α β (M.opt ht hs) i (M.ker_mem ht s hg) (M.ker_mem ht s hf')
  have h2 : (s * (1 + s * a w)) * bf α β i f' w * a g = 0 := by
    simp only [bf, map_sub, map_smul, smul_eq_mul, hi.1, hi.2] at h1 ⊢
    linear_combination h1
  have h3 : a g = 0 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (mul_ne_zero hs0 hs) hb)
  have h4 := hp g (iso α β ht j hf hg)
  simpa [Null, h3] using h4

lemma pr_ker {t : ι → F} {i j : ι} (h : Adj α β t i j) {f w : W} (hf : form α β t f = 0)
    (hw : form α β t w = 0) {x : F} (hx : Pr α β j w f x) : Pr α β i w f x := by
  have := null_adj h.symm (g := w - x • f) (by rw [map_sub, map_smul, hf, hw]; simp)
    ⟨by simp [hx.1], by simp [hx.2]⟩
  simpa [Null, Pr, sub_eq_zero] using this

lemma adj_ne {t : ι → F} {k l : ι} (h : Adj α β t k l) {f w : W} {a : Dual F W}
    (M : Move α β t l f w a) (hk : ¬ Null α β k f) : bf α β k f w ≠ 0 := by
  have ht := h.1
  obtain ⟨g, g', v, hg', hg, hv, hb⟩ := (adj_iff α β ht k l).1 h
  intro h0
  apply hb
  obtain ⟨x, hx⟩ := exists_pr hk (iso α β ht k M.f₀_mem hg')
  have h1 : form α β t (v - a g • w) = 0 := by
    rw [map_sub, map_smul, hv, M.w_eq, M.bfl_eq (iso α β ht l M.f₀_mem hg), sub_self]
  have h2 := iso α β ht k M.f₀_mem h1
  simp only [bf, map_sub, map_smul, smul_eq_mul, hx.1, hx.2] at h0 h2 ⊢
  linear_combination x * h2 + x * a g * h0

/-- Comparing the factors of two dependent pairs. -/
lemma factor_eq {t : ι → F} {k l : ι} (h : Adj α β t k l) {f wl w : W} {a : Dual F W}
    (M : Move α β t l f wl a) (hk : ¬ Null α β k f) {x y s : F} (hs0 : s ≠ 0)
    (hs : 1 + s * a wl ≠ 0) (hy : Pr α β k w f y)
    (h0 : bf α β k ((1 + s * a wl) • f - (s * a f) • wl) ((1 + s * a wl) • w - (s * x) • wl) = 0) :
    y = x := by
  have hne := adj_ne h M hk
  have h1 : (s * (1 + s * a wl)) * bf α β k f wl * (y - x) = 0 := by
    simp only [bf, map_sub, map_smul, smul_eq_mul, hy.1, hy.2, M.a_one] at h0 ⊢
    linear_combination h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero (mul_ne_zero hs0 hs) hne))

variable (α β) in
/-- The pairs depend on each other for some weights. -/
def Dep (i j : ι) : Prop := ∃ t, Adj α β t i j

variable (α β) in
/-- The blocks are the classes of this relation. -/
def Rel : ι → ι → Prop := Relation.EqvGen (Dep α β)

omit [Infinite F] [FiniteDimensional F W] in
lemma rel_eqv : Equivalence (Rel α β) := Relation.EqvGen.is_equivalence _

omit [Infinite F] [FiniteDimensional F W] in
lemma not_adj {t : ι → F} {i j : ι} (h : ¬ Rel α β i j) : ¬ Adj α β t i j :=
  fun h' => h (.rel _ _ ⟨t, h'⟩)

/-- A solution for a pair outside a block has one common factor on the block. -/
lemma flat_step {t : ι → F} {i j k : ι} (h : Adj α β t i j) (hik : ¬ Rel α β i k)
    {f g w : W} (hf : form α β t f = 0) (hi : ¬ Null α β i f) (hj : ¬ Null α β j f)
    (hg : form α β t g = 0) (hw : form α β t w = bfl α β k g) {x : F} (hx : Pr α β j w f x) :
    Pr α β i w f x := by
  have ht := h.1
  by_cases hk : Null α β k g
  · exact pr_ker h hf (by rw [hw]; simp [bfl, hk.1, hk.2]) hx
  have hij : Rel α β i j := .rel _ _ ⟨t, h⟩
  have hkj : ¬ Rel α β k j := fun h' => hik (rel_eqv.trans hij (rel_eqv.symm h'))
  have hna : ∀ t', Opt α β t' → ∀ g g' v, form α β t' g' = 0 → form α β t' g = 0 →
      form α β t' v = bfl α β k g → bf α β i g' v = 0 := by
    intro t' ht' g g' v h1 h2 h3
    by_contra h4
    exact not_adj hik ((adj_iff α β ht' i k).2 ⟨g, g', v, h1, h2, h3, h4⟩)
  obtain ⟨y, hy⟩ := exists_pr hi (hna t ht g f w hf hg hw)
  obtain ⟨wj, a, M⟩ := exists_move α β ht hf hj
  have hkw : bf α β k g wj = 0 := by
    by_contra h4
    exact not_adj hkj ((adj_iff α β ht k j).2 ⟨f, g, wj, hg, hf, M.w_eq, h4⟩)
  obtain ⟨κ, hκ⟩ := exists_pr hk hkw
  obtain ⟨s, hs0, hs, hsκ⟩ := exists_s (a wj)
    (lin_finite (q := a wj - a g * κ) one_ne_zero)
  have hax : a w = x := (Pr.unique hj (M.prop w hx.bf) hx)
  have e1 : bfl α β k ((1 + s * a wj) • g - (s * a g) • wj)
      = (1 + s * a wj - s * a g * κ) • bfl α β k g := by
    apply bfl_of_prop
    · simp only [map_sub, map_smul, smul_eq_mul, hκ.1]; ring
    · simp only [map_sub, map_smul, smul_eq_mul, hκ.2]; ring
  have key : (1 + s * a wj - s * a g * κ) * bf α β i ((1 + s * a wj) • f - (s * a f) • wj)
      ((1 + s * a wj) • w - (s * x) • wj) = 0 := by
    have := hna _ (M.opt ht hs) _ _ (((1 + s * a wj - s * a g * κ) * (1 + s * a wj)⁻¹) •
      ((1 + s * a wj) • w - (s * a w) • wj)) (M.ker_mem ht s hf) (M.ker_mem ht s hg) (by
        rw [map_smul, M.sol s hx.bf, smul_smul, e1, hw, mul_assoc, inv_mul_cancel₀ hs, mul_one])
    rw [hax] at this
    have h5 : ∀ (c : F) (p q : W), bf α β i p (c • q) = c * bf α β i p q := fun c p q => by
      simp only [bf, map_smul, smul_eq_mul]; ring
    rw [h5, mul_right_comm] at this
    exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero hs)
  have hne : 1 + s * a wj - s * a g * κ ≠ 0 := fun h0 => hsκ (by
    show 1 + s * (a wj - a g * κ) = 0
    linear_combination h0)
  exact factor_eq h M hi hs0 hs hy ((mul_eq_zero.1 key).resolve_left hne) ▸ hy

variable (α β) in
/-- Weights where nothing special happens. -/
def Gen (t : ι → F) : Prop := Opt α β t ∧
  (∀ i, ¬ Dead α β i → ∃ f, form α β t f = 0 ∧ ¬ Null α β i f) ∧
  ∀ i j, Dep α β i j → Adj α β t i j

omit [Infinite F] [FiniteDimensional F W] [Fintype ι] in
lemma COpen.union' {O O' : Set (ι → F)} (h : COpen O) (h' : COpen O') : COpen (O ∪ O') := by
  rintro t (ht | ht) e
  · exact (h t ht e).subset fun s hs hc => hs (Or.inl hc)
  · exact (h' t ht e).subset fun s hs hc => hs (Or.inr hc)

omit [Infinite F] [FiniteDimensional F W] [Fintype ι] in
lemma copen_imp (P : Prop) {O : Set (ι → F)} (h : COpen O) : COpen {t | P → t ∈ O} := by
  intro t ht e
  by_cases hP : P
  · simpa [hP] using h t (ht hP) e
  · simp [hP]

/-- Hypothesis of the critical case: no nonzero functional vanishes on all smallest kernels. -/
lemma gen_copen (hJ : ∀ m : Dual F W, (∀ t, Opt α β t → ∀ f, form α β t f = 0 → m f = 0) → m = 0) :
    COpen {t | Gen α β t} ∧ {t | Gen α β t}.Nonempty := by
  have hne : ∀ m : Dual F W, m ≠ 0 → {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ m f ≠ 0}.Nonempty := by
    intro m hm
    by_contra h
    refine hm (hJ m fun t ht f hf => ?_)
    by_contra h'
    exact h ⟨t, ht, f, hf, h'⟩
  let N : ι → Set (ι → F) := fun i => {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ α i f ≠ 0} ∪
    {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ β i f ≠ 0}
  let O : ι ⊕ (ι × ι) → Set (ι → F) := Sum.elim (fun i => {t | ¬ Dead α β i → t ∈ N i})
    (fun q => {t | Dep α β q.1 q.2 → t ∈ {t | Adj α β t q.1 q.2}})
  have h := copen_iInter (Finset.univ : Finset (ι ⊕ (ι × ι))) O (copen_opt α β)
    (exists_opt α β) (by
      rintro (i | q) -
      · exact copen_imp _ ((copen_ne α β _).union' (copen_ne α β _))
      · exact copen_imp _ (copen_adj α β _ _)) (by
      rintro (i | q) -
      · by_cases hd : Dead α β i
        · exact ⟨0, fun h => absurd hd h⟩
        · by_cases ha : α i = 0
          · obtain ⟨t, ht⟩ := hne (β i) fun hb => hd ⟨ha, hb⟩
            exact ⟨t, fun _ => Or.inr ht⟩
          · obtain ⟨t, ht⟩ := hne (α i) ha
            exact ⟨t, fun _ => Or.inl ht⟩
      · by_cases hd : Dep α β q.1 q.2
        · obtain ⟨t, ht⟩ := hd
          exact ⟨t, fun _ => ht⟩
        · exact ⟨0, fun h => absurd h hd⟩)
  have heq : {t | Gen α β t} = {t | t ∈ {t | Opt α β t} ∧ ∀ k ∈ Finset.univ, t ∈ O k} := by
    ext t
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      rintro (i | q) -
      · intro hd
        obtain ⟨f, hf, hn⟩ := h2 i hd
        by_cases ha : α i f = 0
        · exact Or.inr ⟨h1, f, hf, fun hb => hn ⟨ha, hb⟩⟩
        · exact Or.inl ⟨h1, f, hf, ha⟩
      · exact h3 _ _
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun i hd => ?_, fun i j hd => h2 (.inr (i, j)) (Finset.mem_univ _) hd⟩
      rcases h2 (.inl i) (Finset.mem_univ _) hd with ⟨-, f, hf, hn⟩ | ⟨-, f, hf, hn⟩
      · exact ⟨f, hf, fun h => hn h.1⟩
      · exact ⟨f, hf, fun h => hn h.2⟩
  rw [heq]
  exact h

lemma null_rel {t : ι → F} (G : Gen α β t) {i j : ι} (h : Rel α β i j) {g : W}
    (hg : form α β t g = 0) : Null α β i g ↔ Null α β j g := by
  induction h with
  | rel i j h => exact ⟨null_adj (G.2.2 _ _ h) hg, null_adj (G.2.2 _ _ h).symm hg⟩
  | refl i => rfl
  | symm i j _ ih => exact ih.symm
  | trans i j k _ _ h1 h2 => exact h1.trans h2

variable (α β) in
/-- A kernel element at which no pair of the block of `b` vanishes. -/
def Gd (t : ι → F) (b : ι) (f : W) : Prop :=
  form α β t f = 0 ∧ ∀ i, Rel α β b i → Null α β i f → Dead α β i

lemma exists_gd {t : ι → F} (G : Gen α β t) (b : ι) : ∃ f, Gd α β t b f := by
  by_cases h : ∃ j, Rel α β b j ∧ ¬ Dead α β j
  · obtain ⟨j, hj, hd⟩ := h
    obtain ⟨f, hf, hn⟩ := G.2.1 j hd
    exact ⟨f, hf, fun i hi h0 =>
      absurd ((null_rel G (rel_eqv.trans (rel_eqv.symm hi) hj) hf).1 h0) hn⟩
  · push Not at h
    exact ⟨0, map_zero _, fun i hi _ => h i hi⟩

/-- One factor for the whole block. -/
lemma block_pr {t : ι → F} (G : Gen α β t) {b : ι} {f w : W} (hf : Gd α β t b f)
    (h0 : ¬ Null α β b f → ∃ κ, Pr α β b w f κ)
    (step : ∀ i j x, Rel α β b i → Rel α β b j → Adj α β t i j → ¬ Null α β i f → ¬ Null α β j f →
      Pr α β j w f x → Pr α β i w f x) :
    ∃ κ, ∀ i, Rel α β b i → Pr α β i w f κ := by
  by_cases hn : Null α β b f
  · refine ⟨0, fun i hi => ?_⟩
    have := hf.2 i hi ((null_rel G hi hf.1).1 hn)
    simp [Pr, this.1, this.2]
  · obtain ⟨κ, hκ⟩ := h0 hn
    have hnn : ∀ i, Rel α β b i → ¬ Null α β i f := fun i hi h => hn ((null_rel G hi hf.1).2 h)
    have key : ∀ i j, Rel α β i j → Rel α β b i → (Pr α β i w f κ ↔ Pr α β j w f κ) := by
      intro i j h
      induction h with
      | rel i j h =>
        intro hi
        have hj := rel_eqv.trans hi (.rel _ _ h)
        have hA := G.2.2 _ _ h
        exact ⟨step j i κ hj hi hA.symm (hnn j hj) (hnn i hi),
          step i j κ hi hj hA (hnn i hi) (hnn j hj)⟩
      | refl i => exact fun _ => Iff.rfl
      | symm i j h ih => exact fun hj => (ih (rel_eqv.trans hj (rel_eqv.symm h))).symm
      | trans i j k h _ h1 h2 => exact fun hi => (h1 hi).trans (h2 (rel_eqv.trans hi h))
    exact ⟨κ, fun i hi => (key b i hi (rel_eqv.refl b)).1 hκ⟩

variable (α β) in
/-- The span of the block of `b`. -/
def UB (b : ι) : Submodule F (Dual F W) :=
  Submodule.span F {m | ∃ i, Rel α β b i ∧ (m = α i ∨ m = β i)}

omit [Infinite F] [FiniteDimensional F W] in
lemma span_pr {b : ι} {f w : W} {κ : F} (h : ∀ i, Rel α β b i → Pr α β i w f κ)
    {m : Dual F W} (hm : m ∈ UB α β b) : m w = κ * m f := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i, hi, rfl | rfl⟩ := hm
    · exact (h i hi).1
    · exact (h i hi).2
  | zero => simp
  | add x y _ _ hx hy => simp only [LinearMap.add_apply, hx, hy]; ring
  | smul a x _ hx => simp only [LinearMap.smul_apply, hx, smul_eq_mul]; ring

/-- The solution for a pair outside the block is flat on the block. -/
lemma flat_out {t : ι → F} (G : Gen α β t) {b k : ι} (hk : ¬ Rel α β b k) {f g w : W}
    (hf : Gd α β t b f) (hg : form α β t g = 0) (hw : form α β t w = bfl α β k g) :
    ∃ κ, ∀ i, Rel α β b i → Pr α β i w f κ := by
  refine block_pr G hf (fun hn => exists_pr hn ?_) fun i j x hi _ hA h1 h2 h3 =>
    flat_step hA (fun h => hk (rel_eqv.trans hi h)) hf.1 h1 h2 hg hw h3
  by_contra h4
  exact not_adj hk ((adj_iff α β G.1 b k).2 ⟨g, f, w, hf.1, hg, hw, h4⟩)

/-- Different blocks are orthogonal, first step. -/
lemma cross {t : ι → F} (G : Gen α β t) {b k : ι} (hk : ¬ Rel α β b k) {g w : W}
    (hg : form α β t g = 0) (hw : form α β t w ∈ UB α β b) : bf α β k g w = 0 := by
  obtain ⟨f, hf⟩ := exists_gd G b
  obtain ⟨v, hv⟩ := mem_range α β (t := t) (φ := bfl α β k g) fun h hh => by
    rw [bfl_apply]; exact iso α β G.1 k hg hh
  obtain ⟨κ, hκ⟩ := flat_out G hk hf hg hv
  have := span_pr hκ hw
  rw [form_swap α β t w f, hf.1, form_swap, hv, bfl_apply] at this
  simpa using this

/-- Different blocks are orthogonal. -/
lemma flat_other (hO : COpen {t | Gen α β t}) {t : ι → F} (G : Gen α β t) {b k : ι}
    (hk : ¬ Rel α β b k) {f w : W} (hf : Gd α β t k f) (hw : form α β t w ∈ UB α β b) :
    ∃ κ, ∀ i, Rel α β k i → Pr α β i w f κ := by
  refine block_pr G hf (fun hn => exists_pr hn (cross G hk hf.1 hw)) ?_
  intro i l x hi hl hA hni hnl hx
  have hbi : ¬ Rel α β b i := fun h => hk (rel_eqv.trans h (rel_eqv.symm hi))
  obtain ⟨y, hy⟩ := exists_pr hni (cross G hbi hf.1 hw)
  obtain ⟨wl, a, M⟩ := exists_move α β G.1 hf.1 hnl
  obtain ⟨s, hs0, hs, hsG⟩ := exists_s (a wl) (hO t G l)
  have hG' : Gen α β (t + Pi.single l s) := by simpa using hsG
  have hax : a w = x := Pr.unique hnl (M.prop w hx.bf) hx
  have hsol := M.sol s hx.bf
  rw [hax] at hsol
  exact factor_eq hA M hni hs0 hs hy
    (cross hG' hbi (M.ker_mem G.1 s hf.1) (by rw [hsol]; exact Submodule.smul_mem _ _ hw)) ▸ hy

variable (α β) in
/-- `m` has a preimage that is flat on every block. -/
def Flat (t : ι → F) (m : Dual F W) : Prop := ∃ w, form α β t w = m ∧
  ∀ b, ∃ f, Gd α β t b f ∧ ∃ κ, ∀ i, Rel α β b i → Pr α β i w f κ

lemma flat_move {t : ι → F} (G : Gen α β t) {m : Dual F W} (hQ : Flat α β t m) (e : ι) :
    {s | t + Pi.single e s ∈ {t | Gen α β t} ∧ ¬ Flat α β (t + Pi.single e s) m}.Finite := by
  obtain ⟨w, hw, hflat⟩ := hQ
  by_cases hd : Dead α β e
  · have h1 : ∀ s, form α β (t + Pi.single e s) = form α β t := fun s => by
      ext f g; rw [form_move]; simp [bfl, hd.1, hd.2]
    convert Set.finite_empty (α := F)
    rw [Set.eq_empty_iff_forall_notMem]
    rintro s ⟨-, h2⟩
    exact h2 ⟨w, by rw [h1, hw], by simpa only [Gd, h1] using hflat⟩
  obtain ⟨f₀, hf₀, hn₀⟩ := G.2.1 e hd
  obtain ⟨we, a, M⟩ := exists_move α β G.1 hf₀ hn₀
  choose f hf κ hκ using hflat
  -- the bad values of `s`
  have hfin : ∀ i b, {s | ¬ Null α β i (f b) ∧
      Null α β i ((1 + s * a we) • f b - (s * a (f b)) • we)}.Finite := by
    intro i b
    by_cases hn : Null α β i (f b)
    · simp [hn]
    · by_cases ha : α i (f b) = 0
      · have hb : β i (f b) ≠ 0 := fun hb => hn ⟨ha, hb⟩
        refine (lin_finite (q := a we * β i (f b) - a (f b) * β i we) hb).subset fun s hs => ?_
        have := hs.2.2
        simp only [map_sub, map_smul, smul_eq_mul] at this
        show _ = _
        linear_combination this
      · refine (lin_finite (q := a we * α i (f b) - a (f b) * α i we) ha).subset fun s hs => ?_
        have := hs.2.1
        simp only [map_sub, map_smul, smul_eq_mul] at this
        show _ = _
        linear_combination this
  refine ((lin_finite (q := a we) one_ne_zero).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun b => hfin i b)).subset ?_
  rintro s ⟨-, hs⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hcon
  obtain ⟨hs1, hs2⟩ := hcon
  apply hs
  obtain ⟨c₀, hc₀⟩ := exists_pr hn₀ (iso α β G.1 e hf₀ (hf e).1)
  have hw0 : bf α β e f₀ w = 0 := by
    have h1 := hκ e e (rel_eqv.refl e)
    simp only [bf, h1.1, h1.2, hc₀.1, hc₀.2]; ring
  refine ⟨(1 + s * a we)⁻¹ • ((1 + s * a we) • w - (s * a w) • we), ?_, fun b => ?_⟩
  · rw [map_smul, M.sol s hw0, smul_smul, inv_mul_cancel₀ hs1, one_smul, hw]
  have hgd : Gd α β (t + Pi.single e s) b ((1 + s * a we) • f b - (s * a (f b)) • we) := by
    refine ⟨M.ker_mem G.1 s (hf b).1, fun i hi h0 => (hf b).2 i hi ?_⟩
    by_contra hn
    exact hs2 i b hn h0
  refine ⟨_, hgd, ?_⟩
  suffices h : ∃ κ', ∀ i, Rel α β b i → Pr α β i ((1 + s * a we) • w - (s * a w) • we)
      ((1 + s * a we) • f b - (s * a (f b)) • we) κ' by
    obtain ⟨κ', h⟩ := h
    refine ⟨(1 + s * a we)⁻¹ * κ', fun i hi => ⟨?_, ?_⟩⟩
    · rw [map_smul, (h i hi).1, smul_eq_mul, mul_assoc]
    · rw [map_smul, (h i hi).2, smul_eq_mul, mul_assoc]
  by_cases hbe : Rel α β b e
  · have h1 := hκ b e hbe
    have h2 := M.prop w hw0
    have h3 := M.prop (f b) (iso α β G.1 e hf₀ (hf b).1)
    have h4 : a w = κ b * a (f b) := Pr.unique hn₀ h2
      ⟨by rw [h1.1, h3.1, mul_assoc], by rw [h1.2, h3.2, mul_assoc]⟩
    refine ⟨κ b, fun i hi => ?_⟩
    have h5 := hκ b i hi
    constructor
    · simp only [map_sub, map_smul, smul_eq_mul, h5.1, h4]; ring
    · simp only [map_sub, map_smul, smul_eq_mul, h5.2, h4]; ring
  · obtain ⟨κe, hκe⟩ := flat_out G hbe (hf b) hf₀ M.w_eq
    by_cases hl : 1 + s * a we - s * a (f b) * κe = 0
    · refine ⟨0, fun i hi => ?_⟩
      have h5 := hκe i hi
      have := hgd.2 i hi ⟨by
        simp only [map_sub, map_smul, smul_eq_mul, h5.1]; linear_combination α i (f b) * hl, by
        simp only [map_sub, map_smul, smul_eq_mul, h5.2]; linear_combination β i (f b) * hl⟩
      simp [Pr, this.1, this.2]
    · refine ⟨((1 + s * a we) * κ b - s * a w * κe) / (1 + s * a we - s * a (f b) * κe),
        fun i hi => ?_⟩
      have h5 := hκe i hi
      have h6 := hκ b i hi
      constructor
      · simp only [map_sub, map_smul, smul_eq_mul, h5.1, h6.1]
        rw [div_mul_eq_mul_div, eq_div_iff hl]; ring
      · simp only [map_sub, map_smul, smul_eq_mul, h5.2, h6.2]
        rw [div_mul_eq_mul_div, eq_div_iff hl]; ring

/-- In the critical case only zero has a flat preimage. -/
lemma flat_zero
    (hJ : ∀ m : Dual F W, (∀ t, Opt α β t → ∀ f, form α β t f = 0 → m f = 0) → m = 0)
    {t : ι → F} (G : Gen α β t) {m : Dual F W} (hQ : Flat α β t m) : m = 0 := by
  refine hJ m fun t₁ ht₁ f₁ hf₁ => ?_
  by_contra hne
  obtain ⟨t', ⟨-, -, f, hf, hm⟩, w, hw, -⟩ := walk (gen_copen hJ).1 (copen_ne α β m)
    ⟨t₁, ht₁, f₁, hf₁, hne⟩ (fun t => Flat α β t m) (fun t ht hQ e => flat_move ht hQ e) G hQ
  rw [← hw, form_swap, hf] at hm
  simp at hm

end Parity
