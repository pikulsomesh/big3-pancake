import ShortestLoop.ThmQ
import ShortestLoop.Count
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Theorem T of `lovasz/SHORTEST_LOOP.md`: the parity as a quadratic form on the first homology
group mod 2, and its first corollary. No published theorem is used. -/

open Finset Equiv

namespace ShortestLoop

universe u
variable {G : Type u} [Group G]

/-- The cycles mod 2 of the Cayley graph. -/
def cyc (a b c : G) : Submodule (ZMod 2) (G → Fin 3 → ZMod 2) where
  carrier := {z | IsZ (rt (gen a b c)) z}
  add_mem' h h' := IsZ.add h h'
  zero_mem' := IsZ.zero
  smul_mem' t z h := ⟨fun k g => by simp only [Pi.smul_apply, h.sym], fun g => by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination t * h.even g⟩

/-- The boundaries mod 2. -/
def bnd (a b c : G) : Submodule (ZMod 2) (G → Fin 3 → ZMod 2) where
  carrier := {z | ∃ f₁ f₂ f₃, z = bdry a b c f₁ f₂ f₃}
  add_mem' := by
    rintro _ _ ⟨f₁, f₂, f₃, rfl⟩ ⟨f₁', f₂', f₃', rfl⟩
    refine ⟨f₁ + f₁', f₂ + f₂', f₃ + f₃', ?_⟩
    funext g k
    simp only [bdry, Pi.add_apply]
    split_ifs <;> ring
  zero_mem' := ⟨0, 0, 0, by funext g k; simp [bdry]⟩
  smul_mem' := by
    rintro t _ ⟨f₁, f₂, f₃, rfl⟩
    refine ⟨t • f₁, t • f₂, t • f₃, ?_⟩
    funext g k
    simp only [bdry, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The first homology group mod 2 of the surface that has a disc glued to every coset of `⟨a, b⟩`,
`⟨a, c⟩` and `⟨b, c⟩`: cycles modulo boundaries. -/
abbrev H1 (a b c : G) : Type u := cyc a b c ⧸ (bnd a b c).submoduleOf (cyc a b c)

/-- The homology class of a cycle. -/
def cls {a b c : G} {z : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z) : H1 a b c :=
  Submodule.Quotient.mk ⟨z, hz⟩

section
variable {a b c : G}

lemma cls_surj (x : H1 a b c) : ∃ z, ∃ hz : IsZ (rt (gen a b c)) z, x = cls hz := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨z, hz, rfl⟩

lemma cls_eq {z z' : G → Fin 3 → ZMod 2} {hz : IsZ (rt (gen a b c)) z}
    {hz' : IsZ (rt (gen a b c)) z'} : cls hz = cls hz' ↔ Homologous a b c z z' := by
  unfold cls Homologous
  rw [Submodule.Quotient.eq]
  have : (z - z' : G → Fin 3 → ZMod 2) = z + z' := by
    funext g k; exact CharTwo.sub_eq_add _ _
  show (z - z' : G → Fin 3 → ZMod 2) ∈ bnd a b c ↔ _
  rw [this]; rfl

lemma cls_add {z z' : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z)
    (hz' : IsZ (rt (gen a b c)) z') : cls (hz.add hz') = cls hz + cls hz' := rfl

end

variable [Fintype G] {a b c : G} {χ : G →* ℤˣ}

lemma I_add_left (z z' w : G → Fin 3 → ZMod 2) : I (z + z') w = I z w + I z' w := by
  simp [I, add_mul, sum_add_distrib]

lemma I_hom_left (P : Odd3 a b c χ) {z z' w : G → Fin 3 → ZMod 2} (hw : IsZ (rt (gen a b c)) w)
    (h : Homologous a b c z z') : I z w = I z' w := by
  obtain ⟨f₁, f₂, f₃, h⟩ := h
  apply eq_of_add
  rw [← I_add_left, h, I_bdry P hw]

lemma I_hom_right (P : Odd3 a b c χ) {z w w' : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z)
    (hw : IsZ (rt (gen a b c)) w) (hw' : IsZ (rt (gen a b c)) w')
    (h : Homologous a b c w w') : I z w = I z w' := by
  classical
  rw [I_symm ord_ord P.inv3.col hz hw, I_symm ord_ord P.inv3.col hz hw', I_hom_left P hz h]

/-- The intersection number on homology: if `z` and `w` are cycles, it is the number mod 2 of
elements at which `z` uses the letter `c` and `w` uses the letter `b` (`inter_cls`). -/
def inter (P : Odd3 a b c χ) : H1 a b c → H1 a b c → ZMod 2 :=
  Quotient.lift₂ (fun z w => I z.1 w.1) fun z w z' w' h h' => by
    have h1 : cls z.2 = cls z'.2 := Quotient.sound h
    have h2 : cls w.2 = cls w'.2 := Quotient.sound h'
    exact (I_hom_left P w.2 (cls_eq.1 h1)).trans (I_hom_right P z'.2 w.2 w'.2 (cls_eq.1 h2))

lemma inter_cls (P : Odd3 a b c χ) {z w : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z)
    (hw : IsZ (rt (gen a b c)) w) : inter P (cls hz) (cls hw) = ∑ g, z g 2 * w g 1 := rfl

/-- The quadratic form on homology. -/
noncomputable def q (P : Odd3 a b c χ) (O : OddOrders a b c) : H1 a b c → ZMod 2 :=
  Quotient.lift (fun z => Qv a b c χ z.1) fun z z' h => by
    classical
    have h1 : cls z.2 = cls z'.2 := Quotient.sound h
    exact Qv_hom P O z.2 z'.2 (cls_eq.1 h1)

lemma q_cls (P : Odd3 a b c χ) (O : OddOrders a b c) {z : G → Fin 3 → ZMod 2}
    (hz : IsZ (rt (gen a b c)) z) : q P O (cls hz) = Qv a b c χ z := rfl

/-- **Theorem T, first part.** `q (x + y) = q x + q y + x · y`. -/
theorem q_add (P : Odd3 a b c χ) (O : OddOrders a b c) (x y : H1 a b c) :
    q P O (x + y) = q P O x + q P O y + inter P x y := by
  obtain ⟨z, hz, rfl⟩ := cls_surj x
  obtain ⟨w, hw, rfl⟩ := cls_surj y
  exact QF_add ord_ord P.inv3.col hz hw

theorem inter_add_left (P : Odd3 a b c χ) (x x' y : H1 a b c) :
    inter P (x + x') y = inter P x y + inter P x' y := by
  obtain ⟨z, hz, rfl⟩ := cls_surj x
  obtain ⟨z', hz', rfl⟩ := cls_surj x'
  obtain ⟨w, hw, rfl⟩ := cls_surj y
  exact I_add_left z z' w

theorem inter_symm (P : Odd3 a b c χ) (x y : H1 a b c) : inter P x y = inter P y x := by
  obtain ⟨z, hz, rfl⟩ := cls_surj x
  obtain ⟨w, hw, rfl⟩ := cls_surj y
  exact I_symm ord_ord P.inv3.col hz hw

theorem q_zero (P : Odd3 a b c χ) (O : OddOrders a b c) : q P O 0 = 0 := QF_zero

/-- `q` as a quadratic form of mathlib. -/
noncomputable def qForm (P : Odd3 a b c χ) (O : OddOrders a b c) :
    QuadraticForm (ZMod 2) (H1 a b c) :=
  have hp : ∀ x y, QuadraticMap.polar (q P O) x y = inter P x y := fun x y => by
    unfold QuadraticMap.polar; rw [q_add]; ring
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  QuadraticMap.ofPolar (q P O)
    (fun t x => by
      rcases h01 t with rfl | rfl
      · rw [zero_smul, q_zero]; simp
      · simp)
    (fun x x' y => by rw [hp, hp, hp, inter_add_left])
    (fun t x y => by
      rcases h01 t with rfl | rfl
      · rw [zero_smul, zero_smul, hp]
        have := inter_add_left P 0 0 y
        rw [add_zero] at this
        simpa using this
      · simp)

/-- **Theorem T, loops.** On the class of a set of disjoint loops the form is the number of steps
plus the number of loops. -/
theorem q_loops [DecidableEq G] (P : Odd3 a b c χ) (O : OddOrders a b c) {π : Perm G}
    (h : IsLoops a b c χ π) : q P O (cls (h.isZ P)) = parity π := h.val P

/-- **Theorem T, simple cycles.** On the class of a simple cycle of length `2n` (vertices `v i`,
letters `κ i`) the form is `n + 1` plus the number of vertices whose `a`-edge leaves the cycle to
the left. -/
theorem q_cycle [DecidableEq G] (P : Odd3 a b c χ) (O : OddOrders a b c) {v : ℕ → G}
    {κ : ℕ → Fin 3} {n : ℕ} (C : Cyc (rt (gen a b c)) v κ (2 * n)) :
    q P O (cls (C.isZ P.inv3.col)) =
      n + 1 + ∑ i ∈ range (2 * n), left (ev χ) (v (i + 1)) (κ i) (κ (i + 1)) :=
  C.QF_eq ord_ord P.inv3.col

omit [Fintype G] in
lemma isZ_translate {z : G → Fin 3 → ZMod 2} (hz : IsZ (rt (gen a b c)) z) (h : G) :
    IsZ (rt (gen a b c)) (fun g => z (h * g)) :=
  ⟨fun k g => by rw [← hz.sym k (h * g)]; simp only [rt, mul_assoc], fun g => hz.even _⟩

/-- **Theorem T, symmetry.** The form is invariant under left multiplication by any element, even
or odd. -/
theorem q_translate (P : Odd3 a b c χ) (O : OddOrders a b c) {z : G → Fin 3 → ZMod 2}
    (hz : IsZ (rt (gen a b c)) z) (h : G) :
    q P O (cls (isZ_translate hz h)) = q P O (cls hz) := by
  rw [q_cls, q_cls]
  unfold Qv
  have hr : ∀ k g, Equiv.mulLeft h (rt (gen a b c) k g) = rt (gen a b c) k (Equiv.mulLeft h g) :=
    fun k g => by simp [rt, mul_assoc]
  rcases Int.units_eq_one_or (χ h) with hh | hh
  · exact QF_equiv ord_ord P.inv3.col (Equiv.mulLeft h) hr (fun g => by simp [ev, hh]) hz
  · -- an odd element: go through an auxiliary form with the classes exchanged
    have hz1 := isZ_translate hz h
    let c' : G × Fin 3 → G × Fin 3 → ZMod 2 := fun p q => ord (h * p.1, p.2) (h * q.1, q.2)
    have hc' : Ord c' := ⟨fun p q hpq => ord_ord.add _ _ fun h' => hpq (by
        simp only [Prod.mk.injEq, mul_right_inj] at h'; exact Prod.ext h'.1 h'.2),
      fun v w hvw k y k' y' => ord_ord.ne _ _ (fun h' => hvw (mul_left_cancel h')) _ _ _ _,
      fun v k y => ord_ord.same _ _ _⟩
    rw [← QF_flip ord_ord P.inv3.col hz, QF_ord ord_ord hc' P.inv3.col hz1]
    have hf : ∀ g, (!ev χ (h * g)) = ev χ g := fun g => by
      unfold ev; rw [map_mul, hh]
      rcases Int.units_eq_one_or (χ g) with h1 | h1 <;> rw [h1] <;> decide
    let τ : {g : G // ev χ g = true} ≃ {g : G // (!ev χ g) = true} :=
      (Equiv.mulLeft h).subtypeEquiv fun g => by simp only [Equiv.coe_mulLeft, hf]
    have col' : Col3 (rt (gen a b c)) (fun g => !ev χ g) :=
      ⟨P.inv3.col.inv, fun k g => by simp [P.inv3.col.flip]⟩
    let σ : Ed (ev χ) ≃ Ed (fun g => !ev χ g) := τ.prodCongr (Equiv.refl _)
    have s1 : ∀ e e', X ord (rt (gen a b c)) (fun g => !ev χ g) (σ e) (σ e')
        = X c' (rt (gen a b c)) (ev χ) e e' := fun e e' => by
      show cr ord (h * e.1.1, e.2) (h * e.1.1 * _, e.2) (h * e'.1.1, e'.2) (h * e'.1.1 * _, e'.2) = _
      rw [mul_assoc, mul_assoc]; rfl
    unfold QF
    congr 1
    · congr 1
      · conv_rhs => rw [sumlt_equiv σ, sumlt_order ((epos_inj _).comp σ.injective) (epos_inj (ev χ))
          (fun e e' => by rw [X_symm ord_ord col', mul_comm (z _ _)])]
        congr 1
        funext e' e
        rw [s1]; rfl
      · conv_rhs => rw [← σ.sum_comp]
        refine sum_congr rfl fun e _ => ?_
        show ord (h * e.1.1, e.2) (h * (e.1.1 * _), e.2) * _
          = ord (h * e.1.1, e.2) (h * e.1.1 * _, e.2) * _
        rw [mul_assoc]; rfl
    · conv_rhs => rw [← τ.sum_comp]
      rfl

/-! ### The intersection form is nondegenerate -/

omit [Fintype G] in
/-- A function that does not change along the letters `s`, `t` comes from the cosets. -/
lemma descend {s t : G} (hs : s * s = 1) (ht : t * t = 1) (F : G → ZMod 2)
    (h1 : ∀ g, F (g * s) = F g) (h2 : ∀ g, F (g * t) = F g) :
    ∃ f : G ⧸ Subgroup.closure {s, t} → ZMod 2, ∀ g : G, f g = F g := by
  have key : ∀ w ∈ Subgroup.closure {s, t}, ∀ g, F (g * w) = F g := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | hx; exacts [h1, by rw [show x = t from hx]; exact h2]
    | one => simp
    | mul x y _ _ hx hy => intro g; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro g; rw [← hx (g * x⁻¹), inv_mul_cancel_right]
  refine ⟨Quotient.lift F fun g g' hg => ?_, fun g => rfl⟩
  have := key _ (QuotientGroup.leftRel_apply.1 hg) g
  rw [mul_inv_cancel_left] at this
  exact this.symm

/-- Poincaré duality for this surface. -/
theorem inter_nondeg (P : Odd3 a b c χ) (x : H1 a b c) (h : ∀ y, inter P x y = 0) : x = 0 := by
  classical
  obtain ⟨z, hz, rfl⟩ := cls_surj x
  -- sets of edges without a condition at the vertices
  let S : Submodule (ZMod 2) (G → Fin 3 → ZMod 2) :=
    { carrier := {w | ∀ k g, w (rt (gen a b c) k g) k = w g k}
      add_mem' := fun h h' k g => by simp only [Pi.add_apply, h k g, h' k g]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun t w h k g => by simp only [Pi.smul_apply, h k g] }
  let D : S →ₗ[ZMod 2] (G → ZMod 2) :=
    { toFun := fun w g => w.1 g 0 + w.1 g 1 + w.1 g 2
      map_add' := fun w w' => by funext g; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun t w => by
        funext g; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let ψ : S →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => ∑ g, z g 2 * w.1 g 1
      map_add' := fun w w' => by simp [mul_add, sum_add_distrib]
      map_smul' := fun t w => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hψ : ψ ∈ (LinearMap.ker D).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    have hw' : IsZ (rt (gen a b c)) w.1 := ⟨w.2, fun g => congrFun (LinearMap.mem_ker.1 hw) g⟩
    exact h (cls hw')
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hψ
  obtain ⟨φ, hφ⟩ := hψ
  let f : G → ZMod 2 := fun g => φ (Pi.single g 1)
  have hf : ∀ g k, f g + f (rt (gen a b c) k g)
      = if k = 1 then z g 2 + z (rt (gen a b c) k g) 2 else 0 := by
    intro g k
    let ε : S := ⟨fun u j => dl g k u j + dl (rt (gen a b c) k g) k u j, by
      intro j u
      have h1 : dl g k (rt (gen a b c) j u) j = dl (rt (gen a b c) k g) k u j := by
        unfold dl; congr 1; simp only [eq_iff_iff]
        constructor
        · rintro ⟨h3, rfl⟩; exact ⟨by rw [← h3, P.inv3.col.inv], rfl⟩
        · rintro ⟨h3, rfl⟩; exact ⟨by rw [h3, P.inv3.col.inv], rfl⟩
      have h2 : dl (rt (gen a b c) k g) k (rt (gen a b c) j u) j = dl g k u j := by
        unfold dl; congr 1; simp only [eq_iff_iff]
        constructor
        · rintro ⟨h3, rfl⟩
          exact ⟨by rw [← P.inv3.col.inv j u, h3, P.inv3.col.inv], rfl⟩
        · rintro ⟨h3, rfl⟩; exact ⟨by rw [h3], rfl⟩
      show dl _ _ _ _ + dl _ _ _ _ = _
      rw [h1, h2, add_comm]⟩
    have h1 : φ (D ε) = ψ ε := by rw [← hφ]; rfl
    have h2 : D ε = Pi.single g 1 + Pi.single (rt (gen a b c) k g) 1 := by
      funext u
      have e1 := sum_dl g k u
      have e2 := sum_dl (rt (gen a b c) k g) k u
      show (dl g k u 0 + dl _ k u 0) + (dl g k u 1 + dl _ k u 1) + (dl g k u 2 + dl _ k u 2) = _
      rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
      linear_combination e1 + e2
    rw [h2, map_add] at h1
    rw [show f g + f (rt (gen a b c) k g) = ψ ε from h1]
    show ∑ u, z u 2 * (dl g k u 1 + dl (rt (gen a b c) k g) k u 1) = _
    simp only [dl, mul_add, sum_add_distrib]
    by_cases hk : k = 1
    · subst hk; simp
    · have : ¬ (1 : Fin 3) = k := fun h => hk h.symm
      simp [hk, this]
  have hsum : ∀ {s t r : ZMod 2}, s + t = r → t = s + r := fun {s t r} h => by
    rw [← h]; linear_combination -two s
  have f0 : ∀ g, f (g * a) = f g := fun g => (eq_of_add (hf g 0)).symm
  have f2 : ∀ g, f (g * c) = f g := fun g => (eq_of_add (hf g 2)).symm
  have f1 : ∀ g, f (g * b) = f g + (z g 2 + z (g * b) 2) := fun g => hsum (hf g 1)
  have za : ∀ g, z (g * a) 0 = z g 0 := hz.sym 0
  have zb : ∀ g, z (g * b) 1 = z g 1 := hz.sym 1
  have zc : ∀ g, z (g * c) 2 = z g 2 := hz.sym 2
  have zz : ∀ g, z g 1 = z g 0 + z g 2 := fun g => eq_of_add (by linear_combination hz.even g)
  obtain ⟨F₂, hF₂⟩ := descend P.a2 P.c2 f f0 f2
  obtain ⟨F₃, hF₃⟩ := descend P.b2 P.c2 (fun g => f g + z g 2)
    (fun g => by simp only [f1]; linear_combination two (z (g * b) 2))
    (fun g => by simp only [f2, zc])
  obtain ⟨F₁, hF₁⟩ := descend P.a2 P.b2 (fun g => f g + z g 0)
    (fun g => by simp only [f0, za])
    (fun g => by
      simp only [f1]
      have h1 := zz g; have h2 := zz (g * b); rw [zb] at h2
      linear_combination h1 - h2 + two (z g 2))
  refine (cls_eq (hz' := IsZ.zero)).2 ⟨F₁, F₂, F₃, ?_⟩
  funext g k
  simp only [bdry, hF₁, hF₂, hF₃, Pi.add_apply, Pi.zero_apply, add_zero]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases hk with rfl | rfl | rfl
  · simp only [if_true]; linear_combination -two (f g)
  · simp only [one_ne_zero, if_false, if_true]; linear_combination zz g - two (f g)
  · rw [if_neg (by decide), if_neg (by decide)]; linear_combination -two (f g)

/-! ### Corollary 1 -/

/-- **Corollary 1.** If two loops with an odd number of steps have intersection number 1, then every
set of disjoint loops in the sum of their classes has a member with an even number of steps. -/
theorem crossing_loops [DecidableEq G] (P : Odd3 a b c χ) (O : OddOrders a b c) {L₁ L₂ L : Perm G}
    (h₁ : IsLoops a b c χ L₁) (h₂ : IsLoops a b c χ L₂) (h : IsLoops a b c χ L)
    (c₁ : L₁.IsCycle) (c₂ : L₂.IsCycle) (o₁ : Odd L₁.support.card) (o₂ : Odd L₂.support.card)
    (hi : inter P (cls (h₁.isZ P)) (cls (h₂.isZ P)) = 1)
    (hs : cls (h.isZ P) = cls (h₁.isZ P) + cls (h₂.isZ P)) :
    ∃ σ ∈ L.cycleFactorsFinset, IsLoops a b c χ σ ∧ σ.IsCycle ∧ Even σ.support.card := by
  apply h.exists_even_loop
  rw [← q_loops P O h, hs, q_add, hi, q_loops P O h₁, q_loops P O h₂, parity_isCycle c₁, parity_isCycle c₂,
    odd_cast o₁, odd_cast o₂]
  simp

end ShortestLoop
