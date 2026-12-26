import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Linear algebra: a sum of rank two alternating forms, and what a generic one looks like. -/

open Module

universe u

namespace TheoremD

variable {ι : Type*} [Fintype ι]

section Form
variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The alternating form `∑ tᵢ (αᵢ ∧ βᵢ)`, as a map to the dual space. -/
noncomputable def form (α β : ι → Dual ℚ W) (t : ι → ℚ) : W →ₗ[ℚ] Dual ℚ W :=
  ∑ i, t i • ((α i).smulRight (β i) - (β i).smulRight (α i))

lemma form_apply (α β : ι → Dual ℚ W) (t : ι → ℚ) (f g : W) :
    form α β t f g = ∑ i, t i * (α i f * β i g - β i f * α i g) := by
  simp [form, LinearMap.sum_apply]

lemma form_swap (α β : ι → Dual ℚ W) (t : ι → ℚ) (f g : W) :
    form α β t f g = - form α β t g f := by
  rw [form_apply, form_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma form_self (α β : ι → Dual ℚ W) (t : ι → ℚ) (f : W) : form α β t f f = 0 := by
  have := form_swap α β t f f
  linarith

lemma form_update [DecidableEq ι] (α β : ι → Dual ℚ W) (t : ι → ℚ) (e : ι) (s : ℚ) (f g : W) :
    form α β (t + Pi.single e s) f g
      = form α β t f g + s * (α e f * β e g - β e f * α e g) := by
  simp only [form_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

/-- A functional that vanishes on the kernel is in the range. -/
lemma mem_range_of_ker [FiniteDimensional ℚ W] (α β : ι → Dual ℚ W) (t : ι → ℚ) (φ : Dual ℚ W)
    (h : ∀ f, form α β t f = 0 → φ f = 0) : ∃ w, form α β t w = φ := by
  have h1 : φ ∈ LinearMap.range (form α β t).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro f hf
    exact h f (by simpa using hf)
  obtain ⟨ψ, hψ⟩ := h1
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℚ W).surjective ψ
  refine ⟨-w, ?_⟩
  ext g
  rw [← hψ, map_neg, LinearMap.neg_apply, form_swap]
  simp

end Form

/-- A nondegenerate sum of `αᵢ ∧ βᵢ` contains a set of `i` whose `αᵢ, βᵢ` form a basis of the dual. -/
lemma exists_basis_aux (n : ℕ) : ∀ (W : Type u) [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (α β : ι → Dual ℚ W) (t : ι → ℚ), finrank ℚ W ≤ n →
    (∀ f, form α β t f = 0 → f = 0) →
    ∃ S : Finset ι, (∀ x y : ι → ℚ, ∃ f, ∀ i ∈ S, α i f = x i ∧ β i f = y i) ∧
      (∀ f, (∀ i ∈ S, α i f = 0 ∧ β i f = 0) → f = 0) := by
  classical
  induction n with
  | zero =>
    intro W _ _ _ α β t hn _
    have : Subsingleton W := finrank_zero_iff.mp (Nat.le_zero.mp hn)
    exact ⟨∅, by simp, fun f _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro W _ _ _ α β t hn hA
    rcases Nat.eq_zero_or_pos (finrank ℚ W) with h0 | hpos
    · have : Subsingleton W := finrank_zero_iff.mp h0
      exact ⟨∅, by simp, fun f _ => Subsingleton.elim _ _⟩
    have hr : ∀ φ : Dual ℚ W, ∃ w, form α β t w = φ := fun φ =>
      mem_range_of_ker α β t φ fun f hf => by rw [hA f hf, map_zero]
    choose a ha using fun i => hr (α i)
    choose b hb using fun i => hr (β i)
    -- some pair has `A (a i) (b i) ≠ 0`, by taking the trace of the identity
    have hex : ∃ i, form α β t (a i) (b i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hid : (LinearMap.id : W →ₗ[ℚ] W)
          = ∑ i, t i • ((α i).smulRight (b i) - (β i).smulRight (a i)) := by
        ext w
        have : form α β t (w - (∑ i, t i • ((α i).smulRight (b i) - (β i).smulRight (a i))) w)
            = 0 := by
          rw [map_sub, sub_eq_zero]
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.smulRight_apply, map_sum, map_smul, map_sub, ha, hb]
          simp [form, LinearMap.sum_apply]
        simpa [sub_eq_zero] using hA _ this
      have htr := congrArg (LinearMap.trace ℚ W) hid
      have h0 : ∀ i, α i (b i) = 0 ∧ β i (a i) = 0 := fun i => by
        refine ⟨by rw [← ha i]; exact hcon i, ?_⟩
        rw [← hb i, form_swap, hcon i, neg_zero]
      rw [LinearMap.trace_id] at htr
      simp only [map_sum, map_smul, map_sub, LinearMap.trace_smulRight, (h0 _).1, (h0 _).2] at htr
      simp at htr
      omega
    obtain ⟨e, he⟩ := hex
    set c := form α β t (a e) (b e) with hc
    have haa : α e (a e) = 0 := by rw [← ha e]; exact form_self ..
    have hab : α e (b e) = c := by rw [← ha e]
    have hba : β e (a e) = -c := by rw [← hb e, form_swap]
    have hbb : β e (b e) = 0 := by rw [← hb e]; exact form_self ..
    let U : Submodule ℚ W := LinearMap.ker (α e) ⊓ LinearMap.ker (β e)
    have hU : ∀ u, u ∈ U ↔ α e u = 0 ∧ β e u = 0 := fun u => by simp [U]
    have hdec : ∀ u : W, u - (α e u / c) • b e + (β e u / c) • a e ∈ U := fun u => by
      rw [hU]
      constructor
      · simp only [map_add, map_sub, map_smul, haa, hab, smul_eq_mul]; field_simp; ring
      · simp only [map_add, map_sub, map_smul, hba, hbb, smul_eq_mul]; field_simp; ring
    have hlt : finrank ℚ U < finrank ℚ W := by
      apply Submodule.finrank_lt
      intro htop
      have : b e ∈ U := htop ▸ Submodule.mem_top
      exact he (hab ▸ ((hU _).1 this).1)
    have hform : ∀ u v : U, form (fun i => (α i).comp U.subtype) (fun i => (β i).comp U.subtype) t
        u v = form α β t u v := fun u v => by simp [form_apply]
    obtain ⟨S, hS1, hS2⟩ := ih U (fun i => (α i).comp U.subtype) (fun i => (β i).comp U.subtype) t
      (by omega) (by
        intro u hu
        have : form α β t (u : W) = 0 := by
          ext v
          have hd := hdec v
          have h1 : form α β t (u : W) (v - (α e v / c) • b e + (β e v / c) • a e) = 0 := by
            have := hform u ⟨_, hd⟩
            rw [hu] at this
            simpa using this.symm
          have h2 : form α β t (u : W) (a e) = 0 := by
            rw [form_swap, ha, ((hU u).1 u.2).1, neg_zero]
          have h3 : form α β t (u : W) (b e) = 0 := by
            rw [form_swap, hb, ((hU u).1 u.2).2, neg_zero]
          simpa [h2, h3] using h1
        exact Subtype.ext (hA _ this))
    have heS : ∀ i ∈ S, i ≠ e := by
      rintro i hi rfl
      obtain ⟨f, hf⟩ := hS1 (fun _ => 1) (fun _ => 1)
      have := (hf i hi).1
      simp [((hU f).1 f.2).1] at this
    refine ⟨insert e S, ?_, ?_⟩
    · intro x y
      let f1 : W := (x e / c) • b e - (y e / c) • a e
      have h1 : α e f1 = x e := by simp [f1, haa, hab]; field_simp
      have h2 : β e f1 = y e := by simp [f1, hba, hbb]; field_simp
      obtain ⟨u, hu⟩ := hS1 (fun i => x i - α i f1) (fun i => y i - β i f1)
      refine ⟨f1 + u, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · simp [h1, h2, ((hU u).1 u.2).1, ((hU u).1 u.2).2]
      · have := hu i hi
        simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
        simp [this.1, this.2]
    · intro f hf
      have hfU : f ∈ U := (hU f).2 (hf e (Finset.mem_insert_self _ _))
      have := hS2 ⟨f, hfU⟩ fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simpa using congrArg Subtype.val this

variable {W : Type u} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- The same without nondegeneracy: the basis is of the dual of `W / ker`. -/
lemma exists_basis (α β : ι → Dual ℚ W) (t : ι → ℚ) :
    ∃ S : Finset ι, (∀ x y : ι → ℚ, ∃ f, ∀ i ∈ S, α i f = x i ∧ β i f = y i) ∧
      finrank ℚ W = 2 * S.card + finrank ℚ (LinearMap.ker (form α β t)) ∧
      ((∀ i, ∀ f, form α β t f = 0 → α i f = 0 ∧ β i f = 0) →
        ∀ f, (∀ i ∈ S, α i f = 0 ∧ β i f = 0) → form α β t f = 0) := by
  classical
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker (form α β t))
  have hsplit : ∀ f : W, ∃ n u, form α β t n = 0 ∧ u ∈ U ∧ f = n + u := fun f => by
    have : f ∈ LinearMap.ker (form α β t) ⊔ U := hU.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨n, hn, u, hu, rfl⟩ := Submodule.mem_sup.1 this
    exact ⟨n, u, by simpa using hn, hu, rfl⟩
  have hform : ∀ u v : U, form (fun i => (α i).comp U.subtype) (fun i => (β i).comp U.subtype) t
      u v = form α β t u v := fun u v => by simp [form_apply]
  obtain ⟨S, hS1, hS2⟩ := exists_basis_aux (finrank ℚ U) U (fun i => (α i).comp U.subtype)
    (fun i => (β i).comp U.subtype) t le_rfl (by
      intro u hu
      have h0 : form α β t (u : W) = 0 := by
        ext v
        obtain ⟨n, w, hn, hw, rfl⟩ := hsplit v
        have h1 := hform u ⟨w, hw⟩
        rw [hu] at h1
        have h2 : form α β t (u : W) n = 0 := by rw [form_swap, hn]; simp
        rw [map_add, h2, zero_add]
        simpa using h1.symm
      have : (u : W) ∈ LinearMap.ker (form α β t) ⊓ U := ⟨by simpa using h0, u.2⟩
      rw [hU.inf_eq_bot] at this
      simpa using this)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨f, hf⟩ := hS1 x y
    exact ⟨f, hf⟩
  · have h1 : finrank ℚ U = 2 * S.card := by
      let L : U →ₗ[ℚ] (S → ℚ × ℚ) :=
        LinearMap.pi fun i => ((α i).comp U.subtype).prod ((β i).comp U.subtype)
      have hinj : Function.Injective L := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro f hf
        apply hS2
        intro i hi
        have := congrFun hf ⟨i, hi⟩
        simpa [L, Prod.ext_iff] using this
      have hsurj : Function.Surjective L := by
        intro z
        obtain ⟨f, hf⟩ := hS1 (fun i => if h : i ∈ S then (z ⟨i, h⟩).1 else 0)
          (fun i => if h : i ∈ S then (z ⟨i, h⟩).2 else 0)
        refine ⟨f, funext fun i => ?_⟩
        have := hf i i.2
        simp only [i.2, dite_true] at this
        exact Prod.ext this.1 this.2
      rw [(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq]
      simp [Module.finrank_pi_fintype, mul_comm]
    have := Submodule.finrank_add_eq_of_isCompl hU
    omega
  · intro hk f hf
    obtain ⟨n, u, hn, hu, rfl⟩ := hsplit f
    have : (⟨u, hu⟩ : U) = 0 := hS2 _ fun i hi => by
      have h1 := hf i hi
      have h2 := hk i n hn
      simpa [h2.1, h2.2] using h1
    have hu0 : u = 0 := by simpa using congrArg Subtype.val this
    simp [hn, hu0]

/-! ### The generic form -/

lemma exists_good {X : Type*} [Finite X] (p q : X → ℚ) (h : ∀ x, p x ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∀ x, p x + c * q x ≠ 0 := by
  have hfin : (insert (0 : ℚ) (Set.range fun x => - p x / q x)).Finite :=
    (Set.finite_range _).insert _
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  rw [Set.mem_insert_iff, not_or] at hc
  refine ⟨c, hc.1, fun x hx => ?_⟩
  by_cases hq : q x = 0
  · rw [hq, mul_zero, add_zero] at hx; exact h x hx
  · exact hc.2 ⟨x, by field_simp; linarith⟩

variable {V : Type*} [Fintype V]

open Classical in
/-- Number of pairs of points separated by `f`. -/
noncomputable def sep (ev : V → Dual ℚ W) (f : W) : ℕ :=
  (Finset.univ.filter fun q : V × V => ev q.1 f ≠ ev q.2 f).card

omit [FiniteDimensional ℚ W] [Fintype V] in
/-- Perturbing keeps separated pairs separated. -/
lemma exists_perturb [Finite V] (ev : V → Dual ℚ W) (f w : W) (r : ℚ) :
    ∃ c : ℚ, c ≠ 0 ∧ 1 + c * r ≠ 0 ∧
      ∀ x y, ev x f ≠ ev y f → ev x (f + c • w) ≠ ev y (f + c • w) := by
  let X := Option {q : V × V // ev q.1 f ≠ ev q.2 f}
  obtain ⟨c, hc, h⟩ := exists_good (X := X)
    (fun x => x.elim 1 fun q => ev q.1.1 f - ev q.1.2 f)
    (fun x => x.elim r fun q => ev q.1.1 w - ev q.1.2 w)
    (by rintro (_ | q); · simp
        · simpa [sub_eq_zero] using q.2)
  refine ⟨c, hc, h none, fun x y hxy heq => h (some ⟨(x, y), hxy⟩) ?_⟩
  simp only [map_add, map_smul, smul_eq_mul] at heq
  simp only [Option.elim]
  linarith

omit [FiniteDimensional ℚ W] in
lemma sep_lt (ev : V → Dual ℚ W) (f f' : W)
    (h : ∀ x y, ev x f ≠ ev y f → ev x f' ≠ ev y f') {x y : V}
    (hxy : ev x f = ev y f) (hxy' : ev x f' ≠ ev y f') : sep ev f < sep ev f' := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨(x, y), by simpa using hxy', by simpa using hxy⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact h _ _ hq

lemma finrank_le_of_injOn (L : W →ₗ[ℚ] W) (K K' : Submodule ℚ W) (h : ∀ f ∈ K, L f ∈ K')
    (hinj : ∀ f ∈ K, L f = 0 → f = 0) : finrank ℚ K ≤ finrank ℚ K' := by
  have h1 : Function.Injective (L.domRestrict K) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h0
    exact Subtype.ext (hinj f hf h0)
  rw [← LinearMap.finrank_range_of_inj h1]
  apply Submodule.finrank_mono
  rintro _ ⟨f, rfl⟩
  exact h _ f.2

lemma finrank_comap_eq {W' : Type*} [AddCommGroup W'] [Module ℚ W'] (A : W →ₗ[ℚ] W')
    (D : Submodule ℚ W') (h : D ≤ LinearMap.range A) :
    finrank ℚ (D.comap A) = finrank ℚ (LinearMap.ker A) + finrank ℚ D := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (A.domRestrict (D.comap A))
  have h2 : LinearMap.range (A.domRestrict (D.comap A)) = D := by
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq, inf_eq_right]
    exact h
  have hle : LinearMap.ker A ≤ D.comap A := fun f hf => by
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hf]; exact D.zero_mem
  have h3 : finrank ℚ (LinearMap.ker (A.domRestrict (D.comap A)))
      = finrank ℚ (LinearMap.ker A) := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [h2, h3] at h1
  omega

set_option maxHeartbeats 1000000 in
/-- The generic form and a generic element of its kernel. -/
theorem exists_generic (α β : ι → Dual ℚ W) (ev : V → Dual ℚ W)
    (hev : Submodule.span ℚ (Set.range ev) = ⊤) :
    ∃ (t : ι → ℚ) (f₀ : W) (E : Submodule ℚ W), form α β t f₀ = 0 ∧
      LinearMap.ker (form α β t) ≤ E ∧
      (∀ g ∈ E, ∀ i, α i f₀ * β i g = β i f₀ * α i g) ∧
      finrank ℚ (LinearMap.ker (form α β t)) + finrank ℚ W
        ≤ finrank ℚ E + (Set.range fun x => ev x f₀).ncard := by
  classical
  -- choose `t` with the smallest kernel
  obtain ⟨d, ⟨t1, ht1⟩, hdmin⟩ : ∃ d, (∃ t, finrank ℚ (LinearMap.ker (form α β t)) = d) ∧
      ∀ t, d ≤ finrank ℚ (LinearMap.ker (form α β t)) := by
    have hne : ∃ d, ∃ t, finrank ℚ (LinearMap.ker (form α β t)) = d := ⟨_, 0, rfl⟩
    exact ⟨Nat.find hne, Nat.find_spec hne, fun t => Nat.find_min' hne ⟨t, rfl⟩⟩
  -- then `t, f₀` separating the most pairs
  let P : ℕ → Prop := fun n => ∃ t f, finrank ℚ (LinearMap.ker (form α β t)) = d ∧
    form α β t f = 0 ∧ sep ev f = n
  have hbd : ∀ n, P n → n ≤ Fintype.card (V × V) := by
    rintro n ⟨t, f, -, -, rfl⟩
    exact Finset.card_le_univ _
  have hP0 : ∃ n, P n := ⟨_, t1, 0, ht1, by simp, rfl⟩
  obtain ⟨n0, hn0⟩ := hP0
  have hsp := Nat.findGreatest_spec (P := P) (hbd _ hn0) hn0
  obtain ⟨t, f₀, htd, hf₀, hsep⟩ := hsp
  have hmax : ∀ t' f', finrank ℚ (LinearMap.ker (form α β t')) = d → form α β t' f' = 0 →
      sep ev f' ≤ sep ev f₀ := fun t' f' h1 h2 => by
    rw [hsep]
    exact Nat.le_findGreatest (hbd _ ⟨t', f', h1, h2, rfl⟩) ⟨t', f', h1, h2, rfl⟩
  -- kernel elements do not separate more than `f₀`
  have hker : ∀ f, form α β t f = 0 → ∀ x y, ev x f₀ = ev y f₀ → ev x f = ev y f := by
    intro f hf x y hxy
    by_contra hne
    obtain ⟨c, hc, -, hcs⟩ := exists_perturb ev f₀ f 0
    have := hmax t (f₀ + c • f) htd (by simp [hf₀, hf])
    refine absurd (sep_lt ev f₀ _ hcs hxy ?_) (not_lt.2 this)
    simp only [map_add, map_smul, smul_eq_mul, hxy]
    intro h
    exact hne (mul_left_cancel₀ hc (add_left_cancel h))
  -- the forms `αᵢ ∧ βᵢ` vanish on the kernel
  have hiso : ∀ i f f', form α β t f = 0 → form α β t f' = 0 →
      α i f * β i f' - β i f * α i f' = 0 := by
    intro i f f' hf hf'
    by_contra hne
    have hlt : LinearMap.ker (form α β (t + Pi.single i 1)) < LinearMap.ker (form α β t) := by
      have hz : ∀ h, form α β (t + Pi.single i 1) h = 0 →
          α i h = 0 ∧ β i h = 0 ∧ form α β t h = 0 := by
        intro h hh
        have h1 : ∀ g, form α β t h g + (α i h * β i g - β i h * α i g) = 0 := fun g => by
          have := form_update α β t i 1 h g
          rw [hh] at this
          simpa using this.symm
        have e1 := h1 f
        have e2 := h1 f'
        rw [form_swap, hf] at e1
        rw [form_swap, hf'] at e2
        simp only [LinearMap.zero_apply, neg_zero, zero_add] at e1 e2
        have ha : α i h = 0 := by
          apply (mul_eq_zero.1 (?_ : α i h * (α i f * β i f' - β i f * α i f') = 0)).resolve_right hne
          linear_combination α i f * e2 - α i f' * e1
        have hb : β i h = 0 := by
          apply (mul_eq_zero.1 (?_ : β i h * (α i f * β i f' - β i f * α i f') = 0)).resolve_right hne
          linear_combination β i f * e2 - β i f' * e1
        refine ⟨ha, hb, ?_⟩
        ext g
        simpa [ha, hb] using h1 g
      refine lt_of_le_of_ne (fun h hh => by simpa using (hz h (by simpa using hh)).2.2) ?_
      intro heq
      have : f ∈ LinearMap.ker (form α β (t + Pi.single i 1)) := heq ▸ (by simpa using hf)
      obtain ⟨ha, hb, -⟩ := hz f (by simpa using this)
      exact hne (by rw [ha, hb]; ring)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := hdmin (t + Pi.single i 1)
    omega
  -- the main perturbation step
  have hmain : ∀ i (a b : Dual ℚ W), (∀ f g, a f * b g - b f * a g = α i f * β i g - β i f * α i g) →
      a f₀ = 1 → b f₀ = 0 → ∀ g x y, ev x f₀ = ev y f₀ → form α β t g = ev x - ev y → b g = 0 := by
    intro i a b hab ha hb g x y hxy hg
    by_contra hbg
    obtain ⟨w, hw⟩ := mem_range_of_ker α β t b fun f hf => by
      have := hiso i f₀ f hf₀ hf
      rw [← hab, ha, hb] at this
      simpa using this
    obtain ⟨c, hc, hcr, hcs⟩ := exists_perturb ev f₀ w (a w)
    have hbw : b w = 0 := by rw [← hw]; exact form_self ..
    let s : ℚ := -c / (1 + c * a w)
    have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) hcr
    have hs1 : s * (1 + c * a w) = -c := by simp only [s]; field_simp
    have hs2 : 1 + s * a w ≠ 0 := by
      intro h
      have : (1 + s * a w) * (1 + c * a w) = 1 := by linear_combination a w * hs1
      rw [h, zero_mul] at this
      exact zero_ne_one this
    have hup : ∀ f h, form α β (t + Pi.single i s) f h
        = form α β t f h + s * (a f * b h - b f * a h) := fun f h => by
      rw [form_update, hab]
    have hf1 : form α β (t + Pi.single i s) (f₀ + c • w) = 0 := by
      ext h
      rw [hup]
      simp only [map_add, map_smul, hf₀, hw, ha, hb, hbw, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
      linear_combination b h * hs1
    have hle : finrank ℚ (LinearMap.ker (form α β (t + Pi.single i s))) ≤ d := by
      have hk : ∀ f, form α β (t + Pi.single i s) f = 0 →
          b f = 0 ∧ form α β t (f + (s * a f) • w) = 0 := by
        intro f hf
        have h1 : ∀ h, form α β t f h + s * (a f * b h - b f * a h) = 0 := fun h => by
          rw [← hup, hf]; rfl
        have hbf : b f = 0 := by
          have := h1 f₀
          rw [form_swap, hf₀, ha, hb] at this
          simpa [hs] using this
        refine ⟨hbf, ?_⟩
        ext h
        have := h1 h
        rw [hbf] at this
        simp only [map_add, map_smul, hw, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.zero_apply]
        linear_combination this
      let L : W →ₗ[ℚ] W := LinearMap.id + s • a.smulRight w
      have hL : ∀ f, L f = f + (s * a f) • w := fun f => by simp [L, mul_smul]
      rw [← htd]
      refine finrank_le_of_injOn L _ _ (fun f hf => ?_) (fun f hf h0 => ?_)
      · rw [LinearMap.mem_ker, hL]; exact (hk f (LinearMap.mem_ker.1 hf)).2
      rw [hL] at h0
      have h2 := congrArg a h0
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h2
      have h3 : a f = 0 :=
        (mul_eq_zero.1 (by linear_combination h2 : a f * (1 + s * a w) = 0)).resolve_right hs2
      rw [h3] at h0
      simpa using h0
    have := hmax _ _ (le_antisymm hle (hdmin _)) hf1
    refine absurd (sep_lt ev f₀ _ hcs hxy ?_) (not_lt.2 this)
    have h1 : ev x w - ev y w = - b g := by
      have := congrArg (fun φ => φ w) hg
      simp only [LinearMap.sub_apply] at this
      rw [← this, form_swap, hw]
    simp only [map_add, map_smul, smul_eq_mul, hxy]
    intro h
    have := mul_left_cancel₀ hc (add_left_cancel h)
    exact hbg (by linarith)
  let D : Submodule ℚ (Dual ℚ W) :=
    Submodule.span ℚ {φ | ∃ x y, ev x f₀ = ev y f₀ ∧ φ = ev x - ev y}
  refine ⟨t, f₀, D.comap (form α β t), hf₀, ?_, ?_, ?_⟩
  · intro f hf
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hf]
    exact D.zero_mem
  · intro g hg i
    rw [Submodule.mem_comap] at hg
    -- the functional `αᵢ ∧ βᵢ (f₀, ·)` is `form w`; so it is enough to test on generators of `D`
    obtain ⟨w, hw⟩ := mem_range_of_ker α β t (α i f₀ • β i - β i f₀ • α i) fun f hf => by
      simpa using hiso i f₀ f hf₀ hf
    have key : ∀ φ ∈ D, φ w = 0 := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ h =>
        obtain ⟨x, y, hxy, rfl⟩ := h
        obtain ⟨g', hg'⟩ := mem_range_of_ker α β t (ev x - ev y) fun f hf => by
          simp [hker f hf x y hxy]
        have h0 : α i f₀ * β i g' - β i f₀ * α i g' = 0 := by
          by_cases hp : α i f₀ = 0
          · by_cases hq : β i f₀ = 0
            · rw [hp, hq]; ring
            have := hmain i ((β i f₀)⁻¹ • β i) (-(β i f₀) • α i) (fun f g => by
              simp only [LinearMap.smul_apply, smul_eq_mul]; field_simp; ring)
              (by simp [hq]) (by simp [hp]) g' x y hxy hg'
            simp only [LinearMap.smul_apply, smul_eq_mul] at this
            rw [hp]; linear_combination this
          · have := hmain i ((α i f₀)⁻¹ • α i) (α i f₀ • β i - β i f₀ • α i) (fun f g => by
              simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]; field_simp; ring)
              (by simp [hp]) (by simp; ring) g' x y hxy hg'
            simpa only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] using this
        rw [← hg', form_swap, hw]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith
      | zero => simp
      | add φ ψ _ _ h1 h2 => simp [h1, h2]
      | smul r φ _ h => simp [h]
    have := key _ hg
    rw [form_swap, hw] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, neg_eq_zero] at this
    linarith
  · have h1 := finrank_comap_eq (form α β t) D fun φ hφ => by
      obtain ⟨g, hg⟩ := mem_range_of_ker α β t φ fun f hf => by
        have hsub : D ≤ (LinearMap.ker (Module.evalEquiv ℚ W f)) := by
          rw [Submodule.span_le]
          rintro _ ⟨x, y, hxy, rfl⟩
          simp [hker f hf x y hxy]
        simpa using hsub hφ
      exact ⟨g, hg⟩
    have h2 : finrank ℚ W ≤ finrank ℚ D + (Set.range fun x => ev x f₀).ncard := by
      let R := Set.range fun x => ev x f₀
      have hR : R.Finite := Set.finite_range _
      choose r hr using fun z : R => z.2
      let Q : Submodule ℚ (Dual ℚ W) := Submodule.span ℚ (Set.range fun z : R => ev (r z))
      have hDQ : D ⊔ Q = ⊤ := by
        rw [eq_top_iff, ← hev, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        have hx : ev x = (ev x - ev (r ⟨_, x, rfl⟩)) + ev (r ⟨_, x, rfl⟩) := by abel
        rw [hx]
        refine Submodule.add_mem_sup (Submodule.subset_span ⟨x, _, ?_, rfl⟩)
          (Submodule.subset_span ⟨_, rfl⟩)
        exact (hr ⟨_, x, rfl⟩).symm
      have hQ : finrank ℚ Q ≤ R.ncard := by
        have := hR.fintype
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
        exact finrank_range_le_card _
      have := Submodule.finrank_add_le_finrank_add_finrank D Q
      rw [hDQ, finrank_top, Subspace.dual_finrank_eq] at this
      change _ ≤ _ + R.ncard
      omega
    omega

end TheoremD
