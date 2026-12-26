import TwoGen.Fiber
import TwoGen.Coset

/-! `b` has order 6 and `a` has even order at least 4. The cosets of `⟨b⟩` are hexagons, and the
cosets of `⟨a⟩` glue their vertices together. -/

open Finset SimpleGraph Subgroup Girth6

namespace TwoGen

section Rotation
variable {H : Type*} {τ : H × Fin 6 → H × Fin 6}

/-- A symmetry that moves every vertex of `h` two steps further is a rotation. -/
lemma rot_of_add_two (g : Sym τ) (h : H) (hg : ∀ i, g.app (h, i) = (h, i + 2)) :
    g.σ h = h ∧ g.fl h = false ∧ ∀ x, g.π h x ≠ x := by
  have hj : ∀ j, g.j h j = j + 2 := fun j => congrArg Prod.snd (hg j)
  refine ⟨congrArg Prod.fst (hg 0), rot_pi (g.π h) (g.fl h) 2 (Or.inl rfl) fun j => ?_⟩
  rw [← hj]
  exact ⟨g.ha h j, g.hb h j⟩

end Rotation

variable {G : Type*} [Group G] [Fintype G] {b : G} (hb : orderOf b = 6)

/-- Neighbours on a hexagon are joined by `b`. -/
lemma nb_ce (x y : (G ⧸ zpowers b) × Fin 6) :
    nb x y ↔ ce b 6 hb y = ce b 6 hb x * b ∨ ce b 6 hb x = ce b 6 hb y * b := by
  have h1 : ∀ x : (G ⧸ zpowers b) × Fin 6, ce b 6 hb x * b = ce b 6 hb (x.1, x.2 + 1) := by
    rintro ⟨q, i⟩
    rw [ce_add]
    change _ = _ * b ^ 1
    rw [pow_one]
  rw [h1, h1, (ce b 6 hb).apply_eq_iff_eq, (ce b 6 hb).apply_eq_iff_eq]
  obtain ⟨q, i⟩ := x
  obtain ⟨q', j⟩ := y
  simp only [nb, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h | h⟩
    exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [⟨h.symm, Or.inl h'⟩, ⟨h, Or.inr h'⟩]

/-- Multiplication on the right by `t`, in coordinates. -/
noncomputable def rmul (t : G) (x : (G ⧸ zpowers b) × Fin 6) : (G ⧸ zpowers b) × Fin 6 :=
  (ce b 6 hb).symm (ce b 6 hb x * t)

/-- Multiplication on the left gives a symmetry. -/
lemma lmul_sym [DecidableEq (G ⧸ zpowers b)] (t u : G) : ∃ g : Sym (rmul hb t), ∀ x,
    ce b 6 hb (g.app x) = u * ce b 6 hb x := by
  obtain ⟨g, hg⟩ := exists_sym (τ := rmul hb t)
    (fun x => (ce b 6 hb).symm (u * ce b 6 hb x))
    (fun x y h => by simpa using h) (fun x => by simp [rmul, mul_assoc])
    (fun x y h => by
      rw [nb_ce hb] at *
      simpa [mul_assoc] using h)
  exact ⟨g, fun x => by rw [hg]; simp⟩

lemma rot_rmul [DecidableEq (G ⧸ zpowers b)] {t : G} (ht : t * t = 1) (ht1 : t ≠ 1) :
    Rot (rmul hb t) where
  inv x := by simp [rmul, mul_assoc, ht]
  ne x h := by
    have := congrArg (ce b 6 hb) h
    simp only [rmul, Equiv.apply_symm_apply] at this
    exact ht1 (mul_eq_left.1 this)
  rot h := by
    obtain ⟨g, hg⟩ := lmul_sym hb t (h.out * b ^ 2 * h.out⁻¹)
    refine ⟨g, rot_of_add_two g h fun i => (ce b 6 hb).injective ?_⟩
    rw [hg, ce_add, ce_apply]
    change _ = _ * b ^ 2
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← pow_add, ← pow_add, add_comm]

variable {a : G} {r : ℕ}

/-- Generic solutions that are constant on the cosets of `⟨a⟩` are constant on hexagons. -/
theorem half_const (ha : orderOf a = 2 * r) (hr : 2 ≤ r) [DecidableEq (G ⧸ zpowers b)]
    [Fintype (G ⧸ zpowers b)] {P : (G ⧸ zpowers b) → Fin 3 → Rat2 ((G ⧸ zpowers b) × Bool)}
    (hP : ∀ g, val gu gv P ((ce b 6 hb).symm (g * a)) = val gu gv P ((ce b 6 hb).symm g))
    (h : G ⧸ zpowers b) : ¬ NC (P h) := by
  classical
  have : NeZero (2 * r) := ⟨by omega⟩
  have : Fintype (G ⧸ zpowers a) := Fintype.ofFinite _
  have ht : a ^ r * a ^ r = 1 := by rw [← pow_add, ← two_mul, ← ha, pow_orderOf_eq_one]
  have ht1 : a ^ r ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
    omega
  refine fiber_const (ρ := fun x => ((ce b 6 hb x : G) : G ⧸ zpowers a)) (rot_rmul hb ht ht1)
    (fun x => ?_) (fun h k => ?_) ?_ (fun x y e => ?_) h
  · simp only [rmul, Equiv.apply_symm_apply]
    exact QuotientGroup.mk_mul_of_mem _ (npow_mem_zpowers a r)
  · obtain ⟨g, hg⟩ := lmul_sym hb (a ^ r) (k.out * h.out⁻¹)
    refine ⟨g, ?_, fun x y e => ?_⟩
    · have h1 : g.app (h, 0) = (k, 0) := (ce b 6 hb).injective (by
        rw [hg, ce_apply, ce_apply]; simp)
      exact congrArg Prod.fst h1
    · simp only [hg] at e
      rw [QuotientGroup.eq] at e ⊢
      simpa [mul_assoc] using e
  · have h1 := Fintype.card_congr (ce b 6 hb)
    have h2 := Fintype.card_congr (ce a (2 * r) ha)
    rw [Fintype.card_prod, Fintype.card_fin] at h1 h2
    have h3 : Fintype.card (G ⧸ zpowers a) * 4 ≤ Fintype.card (G ⧸ zpowers a) * (2 * r) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · let f : G → Rat2 ((G ⧸ zpowers b) × Bool) := fun g => val gu gv P ((ce b 6 hb).symm g)
    have h1 : ∀ x, val gu gv P x = f (ce b 6 hb x) := fun x => by simp [f]
    have h2 : ∀ g, f g = f (ce a (2 * r) ha ((g : G ⧸ zpowers a), 0)) := by
      intro g
      obtain ⟨x, rfl⟩ := (ce a (2 * r) ha).surjective g
      rw [ce_mk]
      exact coset_const ha hP x.1 x.2 0
    have e' : ((ce b 6 hb x : G) : G ⧸ zpowers a) = (ce b 6 hb y : G) := e
    rw [h1, h1, h2, h2 (ce b 6 hb y), e']

/-- Partners in the two matchings of a hexagon. -/
def m6 (c : Bool) : Fin 6 → Fin 6 := if c then ma else mb

lemma m6_m6 (c : Bool) (i : Fin 6) : m6 c (m6 c i) = i := by revert c i; decide

/-- A function that agrees on partners has the form used for hexagons. -/
lemma exists_triple {F : Type*} [Field F] (c : Bool) (f : Fin 6 → F) (h : ∀ i, f (m6 c i) = f i) :
    ∃ p : Fin 3 → F, ∀ i,
      f i = (if c then (1 : F) else 0) * p (sa i) + (if c then (0 : F) else 1) * p (sb i) := by
  cases c
  · have e2 : f 1 = f 2 := h 2
    have e4 : f 3 = f 4 := h 4
    have e5 : f 0 = f 5 := h 5
    refine ⟨![f 3, f 0, f 1], fun i => ?_⟩
    fin_cases i <;> simp [sb, e2, e4, e5]
  · have e1 : f 0 = f 1 := h 1
    have e3 : f 2 = f 3 := h 3
    have e5 : f 4 = f 5 := h 5
    refine ⟨![f 0, f 2, f 4], fun i => ?_⟩
    fin_cases i <;> simp [sa, e1, e3, e5]

/-- One matching can be chosen in each coset of `⟨b⟩` so that the chosen edges connect the
cosets of `⟨a⟩`. -/
theorem half_choice (ha : orderOf a = 2 * r) (hr : 2 ≤ r) (hgen : closure {a, b} = ⊤) :
    ∃ c : G ⧸ zpowers b → Bool, ∀ f : G → ZMod 2, (∀ g, f (g * a) = f g) →
      (∀ q i, f (ce b 6 hb (q, m6 (c q) i)) = f (ce b 6 hb (q, i))) → ∀ x y, f x = f y := by
  classical
  have : Fintype (G ⧸ zpowers b) := Fintype.ofFinite _
  let H := G ⧸ zpowers b
  let L := Rat2 (H × Bool)
  let t := a ^ r
  have ht : t * t = 1 := by
    change a ^ r * a ^ r = 1
    rw [← pow_add, ← two_mul, ← ha, pow_orderOf_eq_one]
  have ht1 : t ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)
    omega
  have R := rot_rmul hb ht ht1
  let ρ : H × Fin 6 → G ⧸ zpowers a := fun x => ((ce b 6 hb x : G) : G ⧸ zpowers a)
  have hFc : ∀ {F : Type _} (f : H × Fin 6 → F), Fc ρ f →
      ∀ g, f ((ce b 6 hb).symm (g * a)) = f ((ce b 6 hb).symm g) := fun f hf g => hf _ _ (by
    simp only [ρ, Equiv.apply_symm_apply]
    exact QuotientGroup.mk_mul_of_mem _ (mem_zpowers a))
  have hO : Only L (rmul hb t) ρ gu gv := by
    intro f hf hr'
    obtain ⟨h1, h2⟩ := hf
    choose P hP using h2
    have hval : ∀ x, val gu gv P x = f x := fun x => (hP x.1 x.2).symm
    have hc := half_const hb ha hr (P := P) fun g => by rw [hval, hval]; exact hFc f hr' g
    have h3 : ∀ h i, f (h, i) = f (h, 0) := fun h i => by
      rw [← hval, ← hval, val_of_const (hc h), val_of_const (hc h)]
    have h4 := const_of_gen hgen (f := fun g => f ((ce b 6 hb).symm g)) (hFc f hr')
      (of_coset_const hb (f := fun g => f ((ce b 6 hb).symm g)) fun q i => by simpa using h3 q i)
    intro x y
    simpa using h4 (ce b 6 hb x) (ce b 6 hb y)
  obtain ⟨c, hc⟩ := only_choice R.inv R.ne _ _ gu_add_gv_ne hO
  refine ⟨c, fun f h1 h2 x y => ?_⟩
  let j : ZMod 2 →+* L := ZMod.castHom (dvd_refl 2) L
  have h3 := hc (fun x => j (f (ce b 6 hb x))) ⟨fun x => ?_, fun q => ?_⟩ (fun x y e => ?_)
    ((ce b 6 hb).symm x) ((ce b 6 hb).symm y)
  · exact j.injective (by simpa only [Equiv.apply_symm_apply] using h3)
  · simp only [rmul, Equiv.apply_symm_apply]
    congr 1
    have key : ∀ (k : ℕ) g, f (g * a ^ k) = f g := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro g; rw [pow_succ, ← mul_assoc, h1, ih]
    exact key r _
  · exact exists_triple (c q) (fun i => j (f (ce b 6 hb (q, i)))) fun i => congrArg j (h2 q i)
  · have : NeZero (2 * r) := ⟨by omega⟩
    have e' : ((ce b 6 hb x : G) : G ⧸ zpowers a) = (ce b 6 hb y : G) := e
    have h2 : ∀ g, f g = f (ce a (2 * r) ha ((g : G ⧸ zpowers a), 0)) := by
      intro g
      obtain ⟨x, rfl⟩ := (ce a (2 * r) ha).surjective g
      rw [ce_mk]
      exact coset_const ha h1 x.1 x.2 0
    change j (f (ce b 6 hb x)) = j (f (ce b 6 hb y))
    rw [h2, h2 (ce b 6 hb y), e']

end TwoGen
