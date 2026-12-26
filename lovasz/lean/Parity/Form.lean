import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Sums `∑ tᵢ (αᵢ ∧ βᵢ)` over an infinite field, with the smallest possible kernel. -/

open Module

namespace Parity

universe u v
variable {F : Type v} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type u} [AddCommGroup W] [Module F W]

/-- `(αᵢ ∧ βᵢ)(f, g)`. -/
def bf (α β : ι → Dual F W) (i : ι) (f g : W) : F := α i f * β i g - β i f * α i g

/-- The alternating form `∑ tᵢ (αᵢ ∧ βᵢ)`, as a map to the dual space. -/
noncomputable def form (α β : ι → Dual F W) (t : ι → F) : W →ₗ[F] Dual F W :=
  ∑ i, t i • ((α i).smulRight (β i) - (β i).smulRight (α i))

variable (α β : ι → Dual F W)

omit [Fintype ι] [DecidableEq ι] in
lemma bf_swap (i : ι) (f g : W) : bf α β i f g = - bf α β i g f := by simp only [bf]; ring

/-- `(αᵢ ∧ βᵢ)(f, ·)` as a functional. -/
def bfl (i : ι) (f : W) : Dual F W := α i f • β i - β i f • α i

omit [Fintype ι] [DecidableEq ι] in
lemma bfl_apply (i : ι) (f g : W) : bfl α β i f g = bf α β i f g := by simp [bfl, bf]

omit [DecidableEq ι] in
lemma form_apply (t : ι → F) (f g : W) : form α β t f g = ∑ i, t i * bf α β i f g := by
  simp [form, LinearMap.sum_apply, bf]

omit [DecidableEq ι] in
lemma form_swap (t : ι → F) (f g : W) : form α β t f g = - form α β t g f := by
  rw [form_apply, form_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [bf_swap]; ring

omit [DecidableEq ι] in
lemma form_self (t : ι → F) (f : W) : form α β t f f = 0 := by
  rw [form_apply]
  exact Finset.sum_eq_zero fun i _ => by simp only [bf]; ring

lemma form_move (t : ι → F) (e : ι) (s : F) (f : W) :
    form α β (t + Pi.single e s) f = form α β t f + s • bfl α β e f := by
  ext g
  simp only [form_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, LinearMap.add_apply,
    LinearMap.smul_apply, bfl_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

/-- `t` has the smallest possible kernel. -/
def Opt (t : ι → F) : Prop :=
  ∀ t', finrank F (LinearMap.ker (form α β t)) ≤ finrank F (LinearMap.ker (form α β t'))

omit [DecidableEq ι] in
lemma exists_opt : ∃ t, Opt α β t := by
  classical
  have hne : ∃ d, ∃ t, finrank F (LinearMap.ker (form α β t)) = d := ⟨_, 0, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hne
  exact ⟨t, fun t' => by rw [ht]; exact Nat.find_min' hne ⟨t', rfl⟩⟩

/-- `αᵢ` and `βᵢ` both vanish at `f`. -/
def Null (i : ι) (f : W) : Prop := α i f = 0 ∧ β i f = 0

omit [Fintype ι] [DecidableEq ι] in
/-- The kernel of `(αᵢ ∧ βᵢ)(f, ·)` consists of vectors where `(αᵢ, βᵢ)` is proportional to its
value at `f`. -/
lemma normal {i : ι} {f : W} (hf : ¬ Null α β i f) : ∃ a : Dual F W, a f = 1 ∧
    ∀ h, bf α β i f h = 0 → α i h = a h * α i f ∧ β i h = a h * β i f := by
  by_cases hx : α i f = 0
  · have hy : β i f ≠ 0 := fun h => hf ⟨hx, h⟩
    refine ⟨(β i f)⁻¹ • β i, by simp [hy], fun h hh => ?_⟩
    simp only [bf, hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hy, false_or] at hh
    simp [hh, hx, hy, mul_comm]
  · refine ⟨(α i f)⁻¹ • α i, by simp [hx], fun h hh => ?_⟩
    simp only [bf] at hh
    simp only [LinearMap.smul_apply, smul_eq_mul]
    constructor
    · field_simp
    · field_simp; linear_combination hh

omit [Fintype ι] [DecidableEq ι] in
lemma bfl_of_prop {i : ι} {f h : W} {c : F} (h1 : α i h = c * α i f) (h2 : β i h = c * β i f) :
    bfl α β i h = c • bfl α β i f := by
  simp only [bfl, h1, h2, smul_sub, smul_smul]

variable [FiniteDimensional F W]

omit [DecidableEq ι] in
/-- A functional that vanishes on the kernel is in the range. -/
lemma mem_range {t : ι → F} {φ : Dual F W} (h : ∀ f, form α β t f = 0 → φ f = 0) :
    ∃ w, form α β t w = φ := by
  have h1 : φ ∈ LinearMap.range (form α β t).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun f hf => h f (LinearMap.mem_ker.1 hf)
  obtain ⟨ψ, hψ⟩ := h1
  obtain ⟨w, rfl⟩ := (Module.evalEquiv F W).surjective ψ
  refine ⟨-w, ?_⟩
  ext g
  rw [← hψ, map_neg, LinearMap.neg_apply, form_swap]
  simp

/-- The rank two forms vanish on the smallest kernel. -/
lemma iso {t : ι → F} (ht : Opt α β t) (i : ι) {f f' : W} (hf : form α β t f = 0)
    (hf' : form α β t f' = 0) : bf α β i f f' = 0 := by
  by_contra hne
  have hz : ∀ h, form α β (t + Pi.single i 1) h = 0 → Null α β i h ∧ form α β t h = 0 := by
    intro h hh
    have h1 : ∀ g, form α β t h g + bf α β i h g = 0 := fun g => by
      have := congrArg (fun φ => φ g) ((form_move α β t i 1 h).symm.trans hh)
      simpa [bfl_apply] using this
    have e1 := h1 f
    have e2 := h1 f'
    rw [form_swap, hf] at e1
    rw [form_swap, hf'] at e2
    simp only [LinearMap.zero_apply, neg_zero, zero_add, bf] at e1 e2
    have ha : α i h = 0 := by
      apply (mul_eq_zero.1 (?_ : α i h * bf α β i f f' = 0)).resolve_right hne
      simp only [bf]; linear_combination α i f * e2 - α i f' * e1
    have hb : β i h = 0 := by
      apply (mul_eq_zero.1 (?_ : β i h * bf α β i f f' = 0)).resolve_right hne
      simp only [bf]; linear_combination β i f * e2 - β i f' * e1
    refine ⟨⟨ha, hb⟩, ?_⟩
    ext g
    simpa [bf, ha, hb] using h1 g
  have hlt : LinearMap.ker (form α β (t + Pi.single i 1)) < LinearMap.ker (form α β t) := by
    refine lt_of_le_of_ne (fun h hh => (hz h (LinearMap.mem_ker.1 hh)).2) fun heq => ?_
    have : f ∈ LinearMap.ker (form α β (t + Pi.single i 1)) := heq ▸ LinearMap.mem_ker.2 hf
    obtain ⟨⟨ha, hb⟩, -⟩ := hz f (LinearMap.mem_ker.1 this)
    exact hne (by simp [bf, ha, hb])
  exact absurd (ht _) (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))

omit [DecidableEq ι] in
lemma finrank_le_of_injOn (L : W →ₗ[F] W) (K K' : Submodule F W) (h : ∀ f ∈ K, L f ∈ K')
    (hinj : ∀ f ∈ K, L f = 0 → f = 0) : finrank F K ≤ finrank F K' := by
  have h1 : Function.Injective (L.domRestrict K) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    exact Subtype.ext (hinj f hf h0)
  rw [← LinearMap.finrank_range_of_inj h1]
  apply Submodule.finrank_mono
  rintro _ ⟨f, rfl⟩
  exact h _ f.2

/-- What a change of one coordinate does, seen from an element `f₀` of the kernel. -/
structure Move (t : ι → F) (e : ι) (f₀ w : W) (a : Dual F W) : Prop where
  f₀_mem : form α β t f₀ = 0
  w_eq : form α β t w = bfl α β e f₀
  a_one : a f₀ = 1
  prop : ∀ h, bf α β e f₀ h = 0 → α e h = a h * α e f₀ ∧ β e h = a h * β e f₀

lemma exists_move {t : ι → F} (ht : Opt α β t) {e : ι} {f₀ : W} (hf₀ : form α β t f₀ = 0)
    (hn : ¬ Null α β e f₀) : ∃ w a, Move α β t e f₀ w a := by
  obtain ⟨a, ha, hp⟩ := normal α β hn
  obtain ⟨w, hw⟩ := mem_range α β (t := t) (φ := bfl α β e f₀) fun f hf => by
    rw [bfl_apply]; exact iso α β ht e hf₀ hf
  exact ⟨w, a, hf₀, hw, ha, hp⟩

variable {α β}

namespace Move
variable {t : ι → F} {e : ι} {f₀ w : W} {a : Dual F W} (M : Move α β t e f₀ w a)
include M

omit [DecidableEq ι] [FiniteDimensional F W] in
lemma w_zero : bf α β e f₀ w = 0 := by
  rw [← bfl_apply, ← M.w_eq]; exact form_self α β t w

omit [DecidableEq ι] [FiniteDimensional F W] in
lemma bfl_eq {h : W} (hh : bf α β e f₀ h = 0) :
    bfl α β e h = a h • bfl α β e f₀ :=
  bfl_of_prop α β (M.prop h hh).1 (M.prop h hh).2

omit [FiniteDimensional F W] in
/-- The solution of `form t v = φ` moves to a solution of `form t' v' = (1 + s c) φ`. -/
lemma sol (s : F) {v : W} (hv : bf α β e f₀ v = 0) :
    form α β (t + Pi.single e s) ((1 + s * a w) • v - (s * a v) • w)
      = (1 + s * a w) • form α β t v := by
  rw [form_move, map_sub, map_smul, map_smul, M.w_eq,
    bfl_of_prop α β (f := f₀) (c := a v) (h := (1 + s * a w) • v - (s * a v) • w) ?_ ?_, smul_smul]
  · rw [sub_add]
    simp only [sub_self, sub_zero]
  · have h1 := M.prop v hv
    have h2 := M.prop w M.w_zero
    simp only [map_sub, map_smul, smul_eq_mul, h1.1, h2.1]; ring
  · have h1 := M.prop v hv
    have h2 := M.prop w M.w_zero
    simp only [map_sub, map_smul, smul_eq_mul, h1.2, h2.2]; ring

lemma ker_mem (ht : Opt α β t) (s : F) {f : W} (hf : form α β t f = 0) :
    form α β (t + Pi.single e s) ((1 + s * a w) • f - (s * a f) • w) = 0 := by
  rw [M.sol s (iso α β ht e M.f₀_mem hf), hf, smul_zero]

omit [FiniteDimensional F W] in
lemma ker_back {s : F} (hs : s ≠ 0) {f : W} (hf : form α β (t + Pi.single e s) f = 0) :
    form α β t (f + (s * a f) • w) = 0 ∧ bf α β e f₀ f = 0 := by
  have h0 : bf α β e f₀ f = 0 := by
    have := congrArg (fun φ => φ f₀) ((form_move α β t e s f).symm.trans hf)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, bfl_apply, smul_eq_mul,
      LinearMap.zero_apply] at this
    rw [form_swap, M.f₀_mem, LinearMap.zero_apply, neg_zero, zero_add] at this
    rw [bf_swap, (mul_eq_zero.1 this).resolve_left hs, neg_zero]
  refine ⟨?_, h0⟩
  rw [form_move, M.bfl_eq h0] at hf
  rw [map_add, map_smul, M.w_eq, mul_smul]; exact hf

lemma opt (ht : Opt α β t) {s : F} (hs : 1 + s * a w ≠ 0) : Opt α β (t + Pi.single e s) := by
  intro t'
  refine le_trans ?_ (ht t')
  by_cases h0 : s = 0
  · subst h0; rw [Pi.single_zero, add_zero]
  refine finrank_le_of_injOn (LinearMap.id + s • a.smulRight w) _ _ (fun f hf => ?_)
    fun f hf h => ?_
  · have := (M.ker_back h0 (LinearMap.mem_ker.1 hf)).1
    simpa [mul_smul] using this
  · have h1 : f + (s * a f) • w = 0 := by simpa [mul_smul] using h
    have h2 := congrArg a h1
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h2
    have h3 : a f = 0 :=
      (mul_eq_zero.1 (by linear_combination h2 : a f * (1 + s * a w) = 0)).resolve_right hs
    rw [h3] at h1
    simpa using h1

end Move

variable (α β)

/-- Along a coordinate line, kernel elements extend to linear families of kernel elements. -/
lemma line {t : ι → F} (ht : Opt α β t) (e : ι) : ∃ c : F,
    (∀ s, 1 + s * c ≠ 0 → Opt α β (t + Pi.single e s)) ∧
    ∀ f, form α β t f = 0 → ∃ g, ∀ s, form α β (t + Pi.single e s) (f + s • g) = 0 := by
  by_cases hn : ∃ f₀, form α β t f₀ = 0 ∧ ¬ Null α β e f₀
  · obtain ⟨f₀, hf₀, hn⟩ := hn
    obtain ⟨w, a, M⟩ := exists_move α β ht hf₀ hn
    refine ⟨a w, fun s hs => M.opt ht hs, fun f hf => ⟨a w • f - a f • w, fun s => ?_⟩⟩
    rw [← M.ker_mem ht s hf]
    congr 1
    rw [add_smul, one_smul, mul_smul, mul_smul, smul_sub]; abel
  · push Not at hn
    obtain ⟨p, hp⟩ := mem_range α β (t := t) (φ := α e) fun f hf => (hn f hf).1
    obtain ⟨q, hq⟩ := mem_range α β (t := t) (φ := β e) fun f hf => (hn f hf).2
    have h1 : α e p = 0 := by rw [← hp]; exact form_self ..
    have h2 : β e q = 0 := by rw [← hq]; exact form_self ..
    have h3 : β e p = - α e q := by rw [← hq, form_swap, hp]
    refine ⟨α e q, fun s hs t' => (?_ : _ ≤ _).trans (ht t'), fun f hf => ⟨0, fun s => ?_⟩⟩
    · apply Submodule.finrank_mono
      intro f hf
      rw [LinearMap.mem_ker, form_move] at hf
      have hz : form α β t (f + (s * α e f) • q - (s * β e f) • p) = 0 := by
        rw [map_sub, map_add, map_smul, map_smul, hp, hq, ← hf]
        simp only [bfl, smul_sub, mul_smul]; abel
      have hz2 := hn _ hz
      simp only [Null, map_add, map_sub, map_smul, smul_eq_mul, h1, h2, h3] at hz2
      have e1 : α e f = 0 := (mul_eq_zero.1 (by linear_combination hz2.1 :
        α e f * (1 + s * α e q) = 0)).resolve_right hs
      have e2 : β e f = 0 := (mul_eq_zero.1 (by linear_combination hz2.2 :
        β e f * (1 + s * α e q) = 0)).resolve_right hs
      simpa [e1, e2] using hz
    · have := hn f hf
      rw [smul_zero, add_zero, form_move, hf]
      simp [bfl, this.1, this.2]

/-! ### Conditions that hold for all but finitely many points of a coordinate line -/

/-- If the condition holds at one point, it holds almost everywhere on each coordinate line. -/
def COpen (O : Set (ι → F)) : Prop :=
  ∀ t ∈ O, ∀ e, {s | t + Pi.single e s ∉ O}.Finite

omit [Fintype ι] [FiniteDimensional F W] in
lemma COpen.inter {O O' : Set (ι → F)} (h : COpen O) (h' : COpen O') : COpen (O ∩ O') := by
  intro t ht e
  refine ((h t ht.1 e).union (h' t ht.2 e)).subset fun s hs => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hs hcon

/-- A walk along coordinate lines inside `O` reaches every condition `O'`, and a property that
survives almost all moves can be carried along. -/
lemma walk [Infinite F] {O O' : Set (ι → F)} (hO : COpen O) (hO' : COpen O') (hne : O'.Nonempty)
    (Q : (ι → F) → Prop)
    (hQ : ∀ t ∈ O, Q t → ∀ e, {s | t + Pi.single e s ∈ O ∧ ¬ Q (t + Pi.single e s)}.Finite)
    {t : ι → F} (ht : t ∈ O) (hQt : Q t) : ∃ t' ∈ O ∩ O', Q t' := by
  obtain ⟨t₁, ht₁⟩ := hne
  have key : ∀ T : Finset ι, ∃ t' ∈ O, Q t' ∧ T.piecewise t' t₁ ∈ O' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨t, ht, hQt, by simpa using ht₁⟩
    | insert e T he ih =>
      obtain ⟨t', h1, h2, h3⟩ := ih
      have hbad : ({s | t' + Pi.single e s ∉ O} ∪
          {s | t' + Pi.single e s ∈ O ∧ ¬ Q (t' + Pi.single e s)} ∪
          (fun s => t' e + s - t₁ e) ⁻¹' {s | T.piecewise t' t₁ + Pi.single e s ∉ O'}).Finite :=
        ((hO t' h1 e).union (hQ t' h1 h2 e)).union
          ((hO' _ h3 e).preimage (fun x _ y _ h => by simpa using h))
      obtain ⟨s, hs⟩ := hbad.exists_notMem
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not, not_and] at hs
      refine ⟨t' + Pi.single e s, hs.1.1, hs.1.2 hs.1.1, ?_⟩
      convert hs.2 using 1
      funext x
      by_cases hx : x = e
      · subst hx; simp [he]
      · by_cases hxT : x ∈ T <;> simp [hx, hxT, Finset.mem_insert]
  obtain ⟨t', h1, h2, h3⟩ := key Finset.univ
  exact ⟨t', ⟨h1, by simpa using h3⟩, h2⟩

lemma walk' [Infinite F] {O O' : Set (ι → F)} (hO : COpen O) (hO' : COpen O') (hne : O.Nonempty)
    (hne' : O'.Nonempty) : (O ∩ O').Nonempty := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨t', h, -⟩ := walk hO hO' hne' (fun _ => True) (fun _ _ _ _ => by simp) ht trivial
  exact ⟨t', h⟩

lemma copen_iInter [Infinite F] {κ : Type*} (T : Finset κ) (O : κ → Set (ι → F))
    {O₀ : Set (ι → F)} (h₀ : COpen O₀) (hne₀ : O₀.Nonempty) (h : ∀ k ∈ T, COpen (O k))
    (hne : ∀ k ∈ T, (O k).Nonempty) :
    COpen {t | t ∈ O₀ ∧ ∀ k ∈ T, t ∈ O k} ∧ {t | t ∈ O₀ ∧ ∀ k ∈ T, t ∈ O k}.Nonempty := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using ⟨h₀, hne₀⟩
  | insert e T he ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      (fun k hk => hne k (Finset.mem_insert_of_mem hk))
    have h3 := h e (Finset.mem_insert_self _ _)
    have heq : {t | t ∈ O₀ ∧ ∀ k ∈ insert e T, t ∈ O k}
        = {t | t ∈ O₀ ∧ ∀ k ∈ T, t ∈ O k} ∩ O e := by
      ext t
      simp only [Finset.forall_mem_insert, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    rw [heq]
    exact ⟨h1.inter h3, walk' h1 h3 h2 (hne e (Finset.mem_insert_self _ _))⟩

omit [Fintype ι] [DecidableEq ι] in
lemma quad_finite {p q r : F} (hp : p ≠ 0) : {s : F | p + s * q + s * s * r = 0}.Finite := by
  classical
  let P : Polynomial F := Polynomial.C p + Polynomial.X * Polynomial.C q
    + Polynomial.X * Polynomial.X * Polynomial.C r
  have hP : P ≠ 0 := fun h => hp (by
    have := congrArg (Polynomial.eval 0) h
    simpa [P] using this)
  refine (P.roots.toFinset.finite_toSet).subset fun s hs => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  have hs' : p + s * q + s * s * r = 0 := hs
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact hs'

omit [Fintype ι] [DecidableEq ι] in
lemma lin_finite {p q : F} (hp : p ≠ 0) : {s : F | p + s * q = 0}.Finite := by
  simpa using quad_finite (q := q) (r := 0) hp

lemma copen_opt : COpen {t | Opt α β t} := by
  intro t ht e
  obtain ⟨c, hc, -⟩ := line α β ht e
  refine (lin_finite (q := c) one_ne_zero).subset fun s hs => ?_
  by_contra h
  exact hs (hc s h)

/-- Some kernel element is not killed by the functional `m`. -/
lemma copen_ne (m : Dual F W) :
    COpen {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ m f ≠ 0} := by
  rintro t ⟨ht, f, hf, hm⟩ e
  obtain ⟨-, -, h⟩ := line α β ht e
  obtain ⟨g, hg⟩ := h f hf
  refine ((copen_opt α β t ht e).union (lin_finite (q := m g) hm)).subset fun s hs => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hs ⟨hcon.1, _, hg s, by simpa using hcon.2⟩

/-- `i` depends on the weight of `j`. -/
def Adj (t : ι → F) (i j : ι) : Prop := Opt α β t ∧ ∃ s₀, Opt α β (t + Pi.single j s₀) ∧
  ∃ f f', form α β t f = 0 ∧ form α β (t + Pi.single j s₀) f' = 0 ∧ bf α β i f f' ≠ 0

lemma copen_adj (i j : ι) : COpen {t | Adj α β t i j} := by
  rintro t ⟨ht, s₀, ht₂, f, f', hf, hf', hb⟩ e
  obtain ⟨-, -, h⟩ := line α β ht e
  obtain ⟨-, -, h'⟩ := line α β ht₂ e
  obtain ⟨g, hg⟩ := h f hf
  obtain ⟨g', hg'⟩ := h' f' hf'
  refine (((copen_opt α β t ht e).union (copen_opt α β _ ht₂ e)).union (quad_finite
    (q := bf α β i f g' + bf α β i g f') (r := bf α β i g g') hb)).subset fun s hs => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  have hcomm : t + Pi.single j s₀ + Pi.single e s = t + Pi.single e s + Pi.single j s₀ := by abel
  refine hs ⟨hcon.1.1, s₀, hcomm ▸ hcon.1.2, _, _, hg s, hcomm ▸ hg' s, fun h0 => hcon.2 ?_⟩
  rw [← h0]
  simp only [bf, map_add, map_smul, smul_eq_mul]; ring

/-- Dependence in terms of solutions of the linear system. -/
lemma adj_iff [Infinite F] {t : ι → F} (ht : Opt α β t) (i j : ι) : Adj α β t i j ↔
    ∃ f f' w, form α β t f' = 0 ∧ form α β t f = 0 ∧ form α β t w = bfl α β j f ∧
      bf α β i f' w ≠ 0 := by
  constructor
  · rintro ⟨-, s₀, ht₂, f, f', hf, hf', hb⟩
    have hs : s₀ ≠ 0 := by
      rintro rfl
      exact hb (iso α β ht i hf (by simpa using hf'))
    by_cases hn : ∃ f₀, form α β t f₀ = 0 ∧ ¬ Null α β j f₀
    · obtain ⟨f₀, hf₀, hn⟩ := hn
      obtain ⟨w, a, M⟩ := exists_move α β ht hf₀ hn
      refine ⟨f₀, f, w, hf, hf₀, M.w_eq, fun h0 => hb ?_⟩
      have h1 := iso α β ht i hf (M.ker_back hs hf').1
      simp only [bf, map_add, map_smul, smul_eq_mul] at h0 h1 ⊢
      linear_combination h1 - s₀ * a f' * h0
    · push Not at hn
      exfalso
      have hle : LinearMap.ker (form α β t) ≤ LinearMap.ker (form α β (t + Pi.single j s₀)) := by
        intro g hg
        have := hn g (LinearMap.mem_ker.1 hg)
        rw [LinearMap.mem_ker, form_move, LinearMap.mem_ker.1 hg]
        simp [bfl, this.1, this.2]
      have heq := Submodule.eq_of_le_of_finrank_le hle (ht₂ t)
      have : f' ∈ LinearMap.ker (form α β t) := heq ▸ LinearMap.mem_ker.2 hf'
      exact hb (iso α β ht i hf (LinearMap.mem_ker.1 this))
  · rintro ⟨f, f', w, hf', hf, hw, hb⟩
    have hn : ¬ Null α β j f := by
      intro hn
      have : form α β t w = 0 := by rw [hw]; simp [bfl, hn.1, hn.2]
      exact hb (iso α β ht i hf' this)
    obtain ⟨a, ha, hp⟩ := normal α β hn
    have M : Move α β t j f w a := ⟨hf, hw, ha, hp⟩
    obtain ⟨s, hs⟩ := ((lin_finite (q := a w) one_ne_zero).insert 0).exists_notMem
    rw [Set.mem_insert_iff, not_or] at hs
    refine ⟨ht, s, M.opt ht hs.2, f', _, hf', M.ker_mem ht s hf, fun h0 => hb ?_⟩
    have h1 := iso α β ht i hf' hf
    rw [ha] at h0
    have h2 : s * bf α β i f' w = 0 := by
      simp only [bf, map_sub, map_smul, smul_eq_mul] at h0 h1 ⊢
      linear_combination (1 + s * a w) * h1 - h0
    exact (mul_eq_zero.1 h2).resolve_left hs.1

end Parity
