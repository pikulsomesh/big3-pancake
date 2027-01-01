import Straight.Sym
import Straight.Signed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Every point on an odd number `n ≥ 27` of hexagons, in a bipartite graph (`STRAIGHT.md`,
section 5). Each free hexagon gets a sign, and independent signed hexagons give one circle. -/

namespace Straight

universe u

open Finset HardCase ExplodeSharp
open Classical

set_option linter.unusedSectionVars false

/-- The field of the signed vectors. -/
abbrev 𝔽₂ := AlgebraicClosure (ZMod 2)

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ} {cr : E → Prop}
  {Γ : Type*} [Group Γ] [MulAction Γ Q] {P₀ : Q}

section
variable (H : PS Z pt n) (S : Symm Z pt cr n Γ)
include H

/-- One of the two points of every pair at `P₀`. -/
lemma exists_sign (P₀ : Q) : ∃ δ : Q → ZMod 2, (∀ p, ¬ (∃ q, Pr Z pt P₀ p q) → δ p = 0) ∧
    ∀ p q, Pr Z pt P₀ p q → δ p + δ q = 1 := by
  choose r hr using V_nonempty (Z := Z) (pt := pt) (P₀ := P₀)
  refine ⟨fun p => if ∃ h : p ≠ P₀, (∃ q, Pr Z pt P₀ p q) ∧ r (vt h) ≠ p then 1 else 0,
    fun p hp => ite_eq_right fun h => hp h.2.1, fun p q hpq => ?_⟩
  have h1 := hpq.ne H
  have h2 := (hpq.symm H).ne H
  have hv : vt (Z := Z) (pt := pt) h2.2 = vt h1.2 :=
    V_eq H (mem_vt _) (mem_cls.2 (Or.inr hpq))
  have hrp : r (vt h1.2) = p ∨ r (vt h1.2) = q := by
    rcases mem_cls.1 (hr (vt h1.2)) with h | h
    · exact Or.inl h
    · exact Or.inr (h.unique H hpq)
  have e1 : (∃ h : p ≠ P₀, (∃ q, Pr Z pt P₀ p q) ∧ r (vt h) ≠ p) ↔ r (vt h1.2) ≠ p :=
    ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨h1.2, ⟨q, hpq⟩, h⟩⟩
  have e2 : (∃ h : q ≠ P₀, (∃ r, Pr Z pt P₀ q r) ∧ r (vt h) ≠ q) ↔ r (vt h1.2) ≠ q := by
    rw [← hv]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨h2.2, ⟨p, hpq.symm H⟩, h⟩⟩
  simp only [e1, e2]
  rcases hrp with h | h <;> rw [h]
  · simp [h1.1]
  · simp [h1.1.symm]

end

/-- The triples connect all vertices. -/
lemma conn_all {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {u : ℕ}
    (H : SysS τ w n u) (hn : 14 ≤ n) (hne : Nonempty V) : classes (joinS τ Set.univ) = 1 := by
  by_contra h
  have h1 : 1 ≤ classes (joinS τ Set.univ) := by
    have : Nonempty (Quotient (joinS τ Set.univ)) := hne.map (Quotient.mk _)
    exact Nat.card_pos
  have h2 : classes (joinS τ Set.univ) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective
  have h3 : ({t | (fun _ : T => ()) t = ()} : Set T) = Set.univ := by ext; simp
  obtain ⟨c, hc⟩ := colour_one H hn (fun _ => ()) (by
    rw [univ_unique, sum_singleton]
    change 2 * ((Fintype.card V - classes (joinS τ {t | (fun _ : T => ()) t = ()})) / 2) + 2 ≤ _
    rw [h3]; omega)
  exact h (by rw [← h3]; exact hc)

/-- A subspace is large if only multiples of the sum vanish on it. -/
lemma span_ge {V : Type u} [Fintype V] {F : Type*} [Field F] (L : Submodule F ((V → F) × F))
    (h : ∀ (m : V → F) (κ : F), (∀ u ∈ L, ∑ v, u.1 v * m v + u.2 * κ = 0) →
      κ = 0 ∧ ∀ v w, m v = m w) : Fintype.card V ≤ Module.finrank F L := by
  let σ : Module.Dual F ((V → F) × F) := (∑ v, LinearMap.proj v) ∘ₗ LinearMap.fst F (V → F) F
  have hσ : ∀ u, σ u = ∑ v, u.1 v := fun u => by simp [σ]
  have h1 : L.dualAnnihilator ≤ Submodule.span F {σ} := by
    intro f hf
    rw [Submodule.mem_dualAnnihilator] at hf
    have hfu : ∀ u : (V → F) × F, f u = ∑ v, u.1 v * f (Pi.single v 1, 0) + u.2 * f (0, 1) := by
      rintro ⟨u, c⟩
      have e1 : ((u, c) : (V → F) × F) = ∑ v, u v • ((Pi.single v 1, 0) : (V → F) × F) +
          c • ((0, 1) : (V → F) × F) := by
        refine Prod.ext ?_ ?_
        · ext w
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      refine (congrArg f e1).trans ?_
      rw [map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul]
    obtain ⟨h2, h3⟩ := h (fun v => f (Pi.single v 1, 0)) (f (0, 1)) fun u hu => by
      rw [← hfu]; exact hf u hu
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      refine Submodule.mem_span_singleton.2 ⟨f (Pi.single v₀ 1, 0), LinearMap.ext fun u => ?_⟩
      rw [LinearMap.smul_apply, hσ, hfu u, h2, mul_zero, add_zero, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun v _ => by rw [h3 v v₀, mul_comm]
    · have : f = 0 := LinearMap.ext fun u => by
        rw [hfu, h2, mul_zero, add_zero]
        exact sum_eq_zero fun v _ => (hV ⟨v⟩).elim
      rw [this]; exact Submodule.zero_mem _
  have h2 := Submodule.finrank_mono h1
  have h3 : Module.finrank F (Submodule.span F {σ}) ≤ 1 := by
    have := finrank_span_le_card (R := F) ({σ} : Set (Module.Dual F ((V → F) × F)))
    simpa using this
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h4
  omega

section
variable (H : PS Z pt n) (S : Symm Z pt cr n Γ)
include H S

/-- **Lemma 7.** The signed free hexagons are not balanced: no function `h` on the points off `P₀` is
constant on free hexagons and takes different values at the two points of every pair. -/
lemma not_balanced (hn : 3 ≤ n) (h : Q → ZMod 2)
    (h1 : ∀ x, P₀ ∉ tri Z pt x → h (pt (Z.α x)) = h (pt x) ∧ h (pt (Z.β x)) = h (pt x))
    (h2 : ∀ p q, Pr Z pt P₀ p q → h p + h q = 1) : False := by
  have hz : ∀ a b : ZMod 2, a + b = 1 → (a = 0 ↔ b ≠ 0) := by decide
  -- one point of every pair on each side
  have key : ∀ A : Finset Q, (∀ p q, Pr Z pt P₀ p q → (p ∈ A ↔ q ∉ A)) → n ≤ A.card := by
    intro A hA
    have h3 : ∀ x : VV Z pt P₀, ww x = 2 → ∃ p ∈ x.1, p ∈ A := by
      intro x hx
      obtain ⟨p, hp⟩ := V_nonempty x
      obtain ⟨q, hq⟩ := (nb_iff H).1 ((ww_two H hp).1 hx)
      by_cases h4 : p ∈ A
      · exact ⟨p, hp, h4⟩
      · refine ⟨q, ?_, by_contra fun h5 => h4 ((hA p q hq).2 h5)⟩
        rw [(mem_V H hp).2]; exact mem_cls.2 (Or.inr hq)
    have hne : Nonempty Q := ⟨P₀⟩
    choose! r hr hrA using h3
    rw [← sum_two H (P₀ := P₀)]
    refine card_le_card_of_injOn r (fun x hx => hrA x (mem_filter.1 hx).2) fun x hx y hy hxy => ?_
    exact V_eq H (hr x (mem_filter.1 hx).2) (hxy ▸ hr y (mem_filter.1 hy).2)
  let A : Finset Q := univ.filter fun p => h p = 0
  have hA : ∀ p, p ∈ A ↔ h p = 0 := fun p => by simp [A]
  have k1 := key A fun p q hpq => by rw [hA, hA]; exact hz _ _ (h2 p q hpq)
  have k2 := key Aᶜ fun p q hpq => by
    rw [mem_compl, mem_compl, hA, hA, not_not]
    have := hz _ _ (h2 p q hpq); tauto
  have k3 : cut Z pt A ≤ 6 * n := by
    rw [← H.deg_eq P₀, cut]
    refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
    obtain ⟨-, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 hx
    by_contra h0
    obtain ⟨e1, e2⟩ := h1 x h0
    have e3 : ∀ r ∈ tri Z pt x, h r = h (pt x) := by
      intro r hr
      simp only [tri, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      exacts [rfl, e1, e2]
    rw [hA] at hpA hqA
    exact hqA (by rw [e3 q hq, ← e3 p hp, hpA])
  have k4 := H.cut_ninth S (by omega) A (by omega) (by omega)
  have k5 : 6 * (4 * n * n) = 24 * n * n := by ring
  have k6 : 24 * 3 * n ≤ 24 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 24 hn)
  omega

end

/-- A linear map to the field with two elements. -/
lemma exists_coord : ∃ l : 𝔽₂ →ₗ[ZMod 2] ZMod 2, ∀ c : ZMod 2, l (algebraMap (ZMod 2) 𝔽₂ c) = c := by
  obtain ⟨l, hl⟩ : ∃ l : 𝔽₂ →ₗ[ZMod 2] ZMod 2, l 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) (1 : 𝔽₂)).1 h)
  have h1 : l 1 = 1 := by
    have : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    exact this _ hl
  exact ⟨l, fun c => by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]⟩

lemma ed_sum {V : Type u} [Fintype V] {F : Type*} [Field F] (x y : V) (m : V → F) :
    ∑ v, Graphic.edF F x y v * m v = m x - m y := by
  simp [Graphic.edF, sub_mul, sum_sub_distrib, Pi.single_apply]

section
variable (H : PS Z pt n) (S : Symm Z pt cr n Γ)
include H S

/-- The signed vectors of the free hexagons span a space of dimension `|V|`. -/
lemma signed_span (hn : 14 ≤ n) (hne : Nonempty (VV Z pt P₀)) {δ : Q → ZMod 2}
    (hδ : ∀ p q, Pr Z pt P₀ p q → δ p + δ q = 1) {h0 : ∀ t : TT Z pt P₀, pt t.fl ≠ P₀}
    {h1 : ∀ t : TT Z pt P₀, pt (Z.α t.fl) ≠ P₀} {h2 : ∀ t : TT Z pt P₀, pt (Z.β t.fl) ≠ P₀}
    (htv : ∀ t, tv t = {vt (Z := Z) (pt := pt) (h0 t), vt (h1 t), vt (h2 t)}) :
    Fintype.card (VV Z pt P₀) ≤ Module.finrank 𝔽₂ (Parity.pairSpan 𝔽₂
      (fun t => ((Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h1 t)),
        algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.α t.fl)))) : (VV Z pt P₀ → 𝔽₂) × 𝔽₂))
      (fun t => ((Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h2 t)),
        algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.β t.fl)))) : (VV Z pt P₀ → 𝔽₂) × 𝔽₂))
      Set.univ) := by
  refine span_ge _ fun m κ hm => ?_
  have ha : ∀ t, m (vt (h0 t)) - m (vt (h1 t)) +
      algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.α t.fl))) * κ = 0 := fun t => by
    rw [← ed_sum]; exact hm _ (Parity.left_mem _ _ (Set.mem_univ t))
  have hb : ∀ t, m (vt (h0 t)) - m (vt (h2 t)) +
      algebraMap (ZMod 2) 𝔽₂ (δ (pt t.fl) + δ (pt (Z.β t.fl))) * κ = 0 := fun t => by
    rw [← ed_sum]; exact hm _ (Parity.right_mem _ _ (Set.mem_univ t))
  have hκ : κ = 0 := by
    by_contra hκ
    obtain ⟨l, hl⟩ := exists_coord
    have hdiv : ∀ (a b : 𝔽₂) (c : ZMod 2), a - b + algebraMap (ZMod 2) 𝔽₂ c * κ = 0 →
        l (b / κ) = l (a / κ) + c := by
      intro a b c h
      have h3 : b / κ = a / κ + algebraMap (ZMod 2) 𝔽₂ c := by
        field_simp
        linear_combination -h
      rw [h3, map_add, hl]
    have h2z : ∀ a b c : ZMod 2, a + (b + c) + c = a + b := by decide
    refine not_balanced H S (P₀ := P₀) (by omega)
      (fun p => if hp : p ≠ P₀ then l (m (vt hp) / κ) + δ p else 0) (fun x hx => ?_) fun p q hpq => ?_
    · have e0 := h0 ⟨x, hx⟩
      have e1 := h1 ⟨x, hx⟩
      have e2 := h2 ⟨x, hx⟩
      have k1 := hdiv _ _ _ (ha ⟨x, hx⟩)
      have k2 := hdiv _ _ _ (hb ⟨x, hx⟩)
      dsimp only at e0 e1 e2 k1 k2 ⊢
      rw [dite_eq_left e0, dite_eq_left e1, dite_eq_left e2, k1, k2, h2z, h2z]
      exact ⟨rfl, rfl⟩
    · have e1 := (hpq.ne H).2
      have e2 := ((hpq.symm H).ne H).2
      have hv : vt (Z := Z) (pt := pt) e2 = vt e1 := V_eq H (mem_vt _) (mem_cls.2 (Or.inr hpq))
      rw [dite_eq_left e1, dite_eq_left e2, hv]
      have h3 := hδ p q hpq
      generalize l (m (vt e1) / κ) = a at h3 ⊢
      generalize δ p = b at h3 ⊢
      generalize δ q = c at h3 ⊢
      revert a b c; decide
  refine ⟨hκ, ?_⟩
  have hcl := conn_all (toSysS H S (P₀ := P₀) (by omega)) hn hne
  have hsubs := (Nat.card_eq_one_iff_unique.1 hcl).1
  have hle : joinS (tv (Z := Z) (pt := pt) (P₀ := P₀)) Set.univ ≤ Setoid.ker m := by
    refine Setoid.eqvGen_le ?_
    rintro A B ⟨t, -, hA, hB⟩
    have e1 : m (vt (h1 t)) = m (vt (h0 t)) := by
      have := ha t; rw [hκ, mul_zero, add_zero] at this; exact (sub_eq_zero.1 this).symm
    have e2 : m (vt (h2 t)) = m (vt (h0 t)) := by
      have := hb t; rw [hκ, mul_zero, add_zero] at this; exact (sub_eq_zero.1 this).symm
    have e3 : ∀ C ∈ tv t, m C = m (vt (h0 t)) := by
      intro C hC
      rw [htv, mem_insert, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      exacts [rfl, e1, e2]
    exact (e3 A hA).trans (e3 B hB).symm
  exact fun v w => hle (Quotient.exact (Subsingleton.elim (Quotient.mk _ v) (Quotient.mk _ w)))

end

lemma finrank_prod_le {F U : Type*} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (p : Submodule F U) : Module.finrank F (p.prod (⊤ : Submodule F F)) ≤ Module.finrank F p + 1 := by
  have e : p.prod (⊤ : Submodule F F) ≤
      p.map (LinearMap.inl F U F) ⊔ Submodule.span F {((0, 1) : U × F)} := by
    rintro ⟨u, c⟩ ⟨hu, -⟩
    refine Submodule.mem_sup.2 ⟨(u, 0), ⟨u, hu, rfl⟩, c • (0, 1),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    simp
  refine (Submodule.finrank_mono e).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_)
  refine Nat.add_le_add (Submodule.finrank_map_le _ _) ?_
  have := finrank_span_le_card (R := F) ({((0, 1) : U × F)} : Set (U × F))
  simpa using this

/-- Half as many independent signed triples as vertices connect all vertices. -/
lemma conn_of_signed {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {x y z : T → V}
    (hτ : ∀ t, τ t = {x t, y t, z t}) {F : Type*} [Field F] (s s' : T → F) {A : Finset T}
    (hA : Parity.IsMatching F (fun t => ((Graphic.edF F (x t) (y t), s t) : (V → F) × F))
      (fun t => ((Graphic.edF F (x t) (z t), s' t) : (V → F) × F)) A)
    (hcard : 2 * A.card = Fintype.card V) (hne : Nonempty V) : classes (joinS τ (A : Set T)) = 1 := by
  have h1 := (Parity.isMatching_iff _ _ _).1 hA
  have h2 := Graphic.dim_Z (𝕜 := F) (joinS τ (A : Set T))
  have hmem : ∀ t ∈ A, ∀ v ∈ τ t, ∀ w ∈ τ t, Graphic.edF F v w ∈ Graphic.ZF F (joinS τ (A : Set T)) :=
    fun t ht v hv w hw => Graphic.ed_mem (Relation.EqvGen.rel _ _ ⟨t, ht, hv, hw⟩)
  have h3 : Parity.pairSpan F (fun t => ((Graphic.edF F (x t) (y t), s t) : (V → F) × F))
      (fun t => ((Graphic.edF F (x t) (z t), s' t) : (V → F) × F)) (A : Set T) ≤
      (Graphic.ZF F (joinS τ (A : Set T))).prod ⊤ := by
    refine Parity.pairSpan_le fun t ht => ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
    · exact hmem t ht _ (by simp [hτ]) _ (by simp [hτ])
    · exact hmem t ht _ (by simp [hτ]) _ (by simp [hτ])
  have h4 := (Submodule.finrank_mono h3).trans (finrank_prod_le _)
  rw [h1, hcard] at h4
  have h5 : 1 ≤ classes (joinS τ (A : Set T)) := by
    have : Nonempty (Quotient (joinS τ (A : Set T))) := hne.map (Quotient.mk _)
    exact Nat.card_pos
  unfold classes at h5 ⊢
  omega

section
variable (H : PS Z pt n) (S : Symm Z pt (fun _ => True) n Γ)
include H S

/-- **An odd number `n ≥ 27` of hexagons at every point, in a bipartite graph.** The links of one
point are left out; some matchings of the free hexagons leave one circle. -/
theorem PS.oc_signed (hn : 27 ≤ n) (hodd : Odd n) (hv : Even (Fintype.card Q)) {χ : E → ZMod 2}
    (χτ : ∀ x, χ (Z.τ x) = χ x + 1) (χα : ∀ x, χ (Z.α x) = χ x + 1) (χβ : ∀ x, χ (Z.β x) = χ x + 1)
    (P₀ : Q) : ∃ st, (H.good (cr := fun _ => True) S.crα S.crβ P₀).sys.Inv st ∧
      (H.good (cr := fun _ => True) S.crα S.crβ P₀).sys.OC (fun x => pt x = P₀) st ∧
      ∀ x, Z.Free (fun x => pt x = P₀) x → st x ≠ 2 := by
  have W := H.good (cr := fun _ => True) S.crα S.crβ P₀
  obtain ⟨δ, hδ0, hδ⟩ := exists_sign H P₀
  choose h0 h1 h2 htv using fun t => H.tv_eq (P₀ := P₀) t
  have sys := toSysS H S (P₀ := P₀) (by omega)
  have hcardV := card_V H (P₀ := P₀)
  have hN : Even (Fintype.card (VV Z pt P₀)) := by
    rw [Nat.even_iff] at hv ⊢; rw [Nat.odd_iff] at hodd; omega
  have hne : Nonempty (VV Z pt P₀) := by
    have h3 := sum_two H (P₀ := P₀)
    obtain ⟨A, -⟩ := card_pos.1 (by rw [h3]; omega :
      0 < (univ.filter fun A : VV Z pt P₀ => ww A = 2).card)
    exact ⟨A⟩
  obtain ⟨T, hT, hcard⟩ := signed_matching htv (tv_card H) hN
    (fun N => normal_two sys hn (hsym H S) N) (fun p hp => colour_one sys (by omega) p hp)
    (F := 𝔽₂) _ _ (signed_span H S (by omega) hne hδ htv)
  refine H.oc_of_indep W (χ := χ) (S := T) (conn_of_signed htv _ _ hT hcard hne) fun R hR => ?_
  have z2 : ∀ a b : ZMod 2, a + b = 1 → b = a + 1 := by decide
  have z3 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
  have hsub : ∀ a b : 𝔽₂, a - b = a + b := fun a b => CharTwo.sub_eq_add a b
  -- the signs are a test function
  have htest : W.sys.Test χ 1 fun x => δ (pt x) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x _ => ?_⟩
    · change δ (pt (Z.τ x)) + 1 * χ (Z.τ x) = _
      rw [H.pτ, χτ]; ring
    · change δ (pt (Z.base (fun x => pt x = P₀) (fun _ => True) x)) +
        1 * χ (Z.base (fun x => pt x = P₀) (fun _ => True) x) = _
      have ho : δ (pt (Z.o x)) + 1 * χ (Z.o x) = δ (pt x) + 1 * χ x + 1 := by
        have : χ (Z.o x) = χ x + 1 := by rw [Hexes.o, χα, χβ, χα, z3]
        rw [H.po, this]; ring
      by_cases k1 : pt x = P₀
      · rw [Hexes.base_P (P := fun x => pt x = P₀) k1]; exact ho
      by_cases k2 : pt (Z.α x) = P₀
      · have k3 := hδ _ _ (H.base_pr W (x := x) (Or.inl k2))
        rw [z2 _ _ k3, W.base_α k2 trivial, χβ, χα, z3]; ring
      by_cases k3 : pt (Z.β x) = P₀
      · have k4 := hδ _ _ (H.base_pr W (x := x) (Or.inr k3))
        rw [z2 _ _ k4, W.base_β k3 trivial, χα, χβ, z3]; ring
      · rw [Hexes.base_free (P := fun x => pt x = P₀) k1 k2 k3]; exact ho
    · change 1 * χ (Z.α x) = _ ∧ 1 * χ (Z.β x) = _
      rw [χα, χβ]; constructor <;> ring
  have hind : ∀ (A : VV Z pt P₀) (p : Q) (hp : p ≠ P₀),
      (Pi.single (vt (Z := Z) (pt := pt) hp) 1 : VV Z pt P₀ → 𝔽₂) A =
        algebraMap (ZMod 2) 𝔽₂ (if p ∈ A.1 then 1 else 0) := by
    intro A p hp
    rw [single_vt H]; split_ifs <;> simp
  refine indep_of_matching (algebraMap (ZMod 2) 𝔽₂) hT (fun _ _ _ _ h => TT.ext h)
    (K := Option (VV Z pt P₀))
    (fun k => k.elim (LinearMap.snd 𝔽₂ (VV Z pt P₀ → 𝔽₂) 𝔽₂) fun A =>
      (LinearMap.proj A : (VV Z pt P₀ → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) ∘ₗ LinearMap.fst 𝔽₂ (VV Z pt P₀ → 𝔽₂) 𝔽₂)
    (fun u hu => Prod.ext (funext fun A => hu (some A)) (hu none))
    (fun k x => k.elim (δ (pt x)) fun A => if pt x ∈ A.1 then 1 else 0)
    (fun k => k.elim 1 fun _ => 0) ?_ ?_ ?_ hR
  · rintro (_ | A)
    exacts [htest, H.test_V W χ A]
  · rintro t - (_ | A)
    · rfl
    · change Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h1 t)) A = _
      rw [Graphic.edF, Pi.sub_apply, hind, hind, hsub, ← map_add]; rfl
  · rintro t - (_ | A)
    · rfl
    · change Graphic.edF 𝔽₂ (vt (Z := Z) (pt := pt) (h0 t)) (vt (h2 t)) A = _
      rw [Graphic.edF, Pi.sub_apply, hind, hind, hsub, ← map_add]; rfl

/-- **Hamilton cycles in a bipartite cubic graph with a symmetric system of points**, if every point
is on an odd number `n ≥ 27` of hexagons, and two points are on at most one hexagon. -/
theorem PS.cycle_odd (hn : 27 ≤ n) (hodd : Odd n) {χ : E → ZMod 2}
    (χτ : ∀ x, χ (Z.τ x) = χ x + 1) (χα : ∀ x, χ (Z.α x) = χ x + 1) (χβ : ∀ x, χ (Z.β x) = χ x + 1)
    (X : SimpleGraph E) (hτ : ∀ x, X.Adj x (Z.τ x)) (hα : ∀ x, X.Adj x (Z.α x))
    (hβ : ∀ x, X.Adj x (Z.β x)) (v : E) : ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  by_cases hv : Odd (Fintype.card Q)
  · exact H.toCircles.cycle S hv X hτ hα hβ v
  · obtain ⟨st, h1, h2, h3⟩ :=
      H.oc_signed S hn hodd (Nat.not_odd_iff_even.1 hv) χτ χα χβ (pt v)
    exact Hexes.Good.ham _ h1 h3 h2 X hτ hα hβ v

end

/-- The two sides of a bipartite graph. -/
lemma exists_chi {V : Type*} {X : SimpleGraph V} (h : X.IsBipartite) :
    ∃ χ : V → ZMod 2, ∀ x y, X.Adj x y → χ y = χ x + 1 := by
  obtain ⟨C⟩ := h
  have key : ∀ a b : Fin 2, a ≠ b → (b : ZMod 2) = (a : ZMod 2) + 1 := by decide
  exact ⟨fun x => C x, fun x y hxy => key _ _ (C.valid hxy)⟩

end Straight
