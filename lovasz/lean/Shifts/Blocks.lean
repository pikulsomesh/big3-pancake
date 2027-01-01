import Shifts.Lift
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Tours and maps between actions

* `lift_fiber`: if `V` maps onto `Q`, compatibly with the group, a tour of `Q` and a tour of one fibre
  (with at least two points) give a tour of `V`.
* `tour_of_block`: if some element of `S` maps a block `B ≠ V` to itself and moves a point of `B`,
  then `V` has a tour, provided that all smaller actions have one.
* `hasTour_of_quotient`: elements that fix every point can be divided out.
-/

open Equiv
open scoped Pointwise

namespace Shifts

universe u v w

section fiber
variable {G : Type u} {V : Type v} {Q : Type w} [Group G] [MulAction G V] [MulAction G Q] {S : Set G}

/-- **Lifting from a quotient.** `q` maps `V` onto `Q` and commutes with the action of `G`. `Q` has a
tour `τ`, and the fibre of `q a` has a tour `κ₀` that moves `a`. The step of `τ` at `q a` is made by
`s₀`. Then `V` has a tour that follows `κ₀` on this fibre, except that `a` is followed by `s₀ • a`. -/
theorem lift_fiber_edge [Finite V] [Finite Q] (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (q : V → Q) (hq : ∀ (g : G) x, q (g • x) = g • q x)
    {τ : Perm Q} (hτ : Tour S ⊤ (Set.univ : Set Q) τ) {a : V} {κ₀ : Perm V}
    (h₀ : Tour S ⊤ {x | q x = q a} κ₀) (ha : κ₀ a ≠ a) {s₀ : G} (hs₀ : s₀ ∈ S)
    (hτa : τ (q a) = s₀ • q a) (hne : τ (q a) ≠ q a) :
    ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ ∧ σ a = s₀ • a ∧
      ∀ z, q z = q a → z ≠ a → σ z = κ₀ z := by
  classical
  have hone : ∀ b c : Q, τ.SameCycle b c := fun b c => (hτ.one b trivial c).1 trivial
  let β := q a
  let m := Function.minimalPeriod τ β
  have hper : β ∈ Function.periodicPts τ := by
    refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
    show τ^[orderOf τ] β = β
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hm0 : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hm : 1 < m := by
    by_contra h
    have h1 : m = 1 := by omega
    exact hne (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1)
  let D : ℕ → Set V := fun i => {x | q x = τ^[i] β}
  have himg : ∀ i, ∀ s ∈ S, τ (τ^[i] β) = s • τ^[i] β → (fun x => s • x) '' D i = D (i + 1) := by
    intro i s hs h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show q (s • y) = τ^[i + 1] β
      rw [hq, show q y = _ from hy, Function.iterate_succ_apply', h]
    · intro hx
      refine ⟨s⁻¹ • x, ?_, smul_inv_smul s x⟩
      show q (s⁻¹ • x) = _
      rw [hq, show q x = _ from hx, Function.iterate_succ_apply', h, inv_smul_smul]
  have hstep : ∀ i, ∃ s ∈ S, (fun x => s • x) '' D i = D (i + 1) := by
    intro i
    obtain ⟨s, hs, -, h⟩ := hτ.arc (τ^[i] β) trivial
    exact ⟨s, hs, himg i s hs h⟩
  have two : ∀ i, ∃ y z, y ∈ D i ∧ z ∈ D i ∧ y ≠ z := by
    intro i
    induction i with
    | zero => exact ⟨κ₀ a, a, h₀.mem rfl, rfl, ha⟩
    | succ i ih =>
      obtain ⟨y, z, hy, hz, hne⟩ := ih
      obtain ⟨s, -, h⟩ := hstep i
      exact ⟨s • y, s • z, h ▸ ⟨y, hy, rfl⟩, h ▸ ⟨z, hz, rfl⟩,
        fun e => hne (MulAction.injective s e)⟩
  -- putting in the next fibre at a step of the last one
  have grow : ∀ k, k + 1 < m → ∀ (σ κ : Perm V), Tour S ⊤ {x | ∃ i ≤ k, x ∈ D i} σ →
      Tour S ⊤ (D k) κ → ∀ w ∈ D k, σ w = κ w → ∀ s ∈ S, (fun x => s • x) '' D k = D (k + 1) →
      ∃ σ' ν : Perm V, Tour S ⊤ {x | ∃ i ≤ k + 1, x ∈ D i} σ' ∧ Tour S ⊤ (D (k + 1)) ν ∧
        (∃ w' ∈ D (k + 1), σ' w' = ν w') ∧ σ' w = s • w ∧
        ∀ z, (∃ i ≤ k, z ∈ D i) → z ≠ w → σ' z = σ z := by
    intro k hk σ κ h1 h2 w hw hwe s hs hB
    have hν := (h2.inv hS).conj hconj s
    rw [hB] at hν
    set ν : Perm V := MulAction.toPerm s * κ⁻¹ * (MulAction.toPerm s)⁻¹ with hνd
    have hap : ∀ x, ν (s • x) = s • κ⁻¹ x := fun x => by
      have : (MulAction.toPerm s : Perm V)⁻¹ (s • x) = x := inv_smul_smul s x
      simp only [hνd, Perm.mul_apply, this, MulAction.toPerm_apply]
    have hd : ∀ z ∈ D (k + 1), z ∉ {x | ∃ i ≤ k, x ∈ D i} := by
      rintro z hz ⟨i, hi, hz'⟩
      have h3 : τ^[i] β = τ^[k + 1] β := (show q z = _ from hz').symm.trans hz
      exact absurd (Function.iterate_injOn_Iio_minimalPeriod
        (show i < m by omega) (show k + 1 < m from hk) h3) (by omega)
    have hκw : κ w ∈ D k := h2.mem hw
    have hkk : κ⁻¹ (κ w) = w := κ.symm_apply_apply w
    have hb : s • κ w ∈ D (k + 1) := hB ▸ ⟨_, hκw, rfl⟩
    obtain ⟨σ', g1, g2, -, g4, g5⟩ := h1.insert hν hd (e := w) (b := s • κ w)
      ⟨k, le_rfl, hw⟩ hb ⟨s, hs, trivial, by rw [hap, hkk]⟩
      ⟨s⁻¹, hS s hs, trivial, by rw [inv_smul_smul, hwe]⟩
    refine ⟨σ', ν, ?_, hν, ?_, by rw [g2, hap, hkk], g4⟩
    · have : {x | ∃ i ≤ k, x ∈ D i} ∪ D (k + 1) = {x | ∃ i ≤ k + 1, x ∈ D i} := by
        ext x
        constructor
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, by omega, hx⟩
          · exact ⟨k + 1, le_rfl, hx⟩
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_or_ge k i with h | h
          · obtain rfl : i = k + 1 := by omega
            exact Or.inr hx
          · exact Or.inl ⟨i, h, hx⟩
      rw [← this]; exact g1
    · obtain ⟨y, z, hy, hz, hne⟩ := two (k + 1)
      by_cases h : y = s • κ w
      · exact ⟨z, hz, g5 z hz fun e => hne (h.trans e.symm)⟩
      · exact ⟨y, hy, g5 y hy h⟩
  have key : ∀ k, k + 1 < m → ∃ σ κ : Perm V, Tour S ⊤ {x | ∃ i ≤ k + 1, x ∈ D i} σ ∧
      Tour S ⊤ (D (k + 1)) κ ∧ (∃ w ∈ D (k + 1), σ w = κ w) ∧ σ a = s₀ • a ∧
      ∀ z, q z = q a → z ≠ a → σ z = κ₀ z := by
    intro k
    induction k with
    | zero =>
      intro hk
      have e : {x | ∃ i ≤ 0, x ∈ D i} = D 0 := by ext x; simp
      obtain ⟨σ', ν, t1, t2, t3, t4, t5⟩ := grow 0 hk κ₀ κ₀ (by rw [e]; exact h₀) h₀ a rfl rfl s₀ hs₀
        (himg 0 s₀ hs₀ hτa)
      exact ⟨σ', ν, t1, t2, t3, t4, fun z hz hza => t5 z ⟨0, le_rfl, hz⟩ hza⟩
    | succ k ih =>
      intro hk
      obtain ⟨σ, κ, h1, h2, ⟨w, hw, hwe⟩, h4, h5⟩ := ih (by omega)
      obtain ⟨s, hs, hB⟩ := hstep (k + 1)
      obtain ⟨σ', ν, t1, t2, t3, -, t5⟩ := grow (k + 1) hk σ κ h1 h2 w hw hwe s hs hB
      have hw0 : ∀ z, q z = q a → z ≠ w := by
        rintro z hz rfl
        have h3 : τ^[k + 1] β = τ^[0] β := (show q z = _ from hw).symm.trans hz
        exact absurd (Function.iterate_injOn_Iio_minimalPeriod
          (show k + 1 < m by omega) (show 0 < m from hm0) h3) (by omega)
      refine ⟨σ', ν, t1, t2, t3, ?_, fun z hz hza => ?_⟩
      · rw [t5 a ⟨0, by omega, rfl⟩ (hw0 a rfl), h4]
      · rw [t5 z ⟨0, by omega, hz⟩ (hw0 z hz), h5 z hz hza]
  obtain ⟨σ, -, h1, -, -, h4, h5⟩ := key (m - 2) (by omega)
  have : {x | ∃ i ≤ m - 2 + 1, x ∈ D i} = Set.univ := by
    ext x
    obtain ⟨i, hi⟩ := (hone β (q x)).exists_nat_pow_eq
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨i % m, by have := Nat.mod_lt i hm0; omega, ?_⟩
    show q x = τ^[i % m] β
    rw [Function.iterate_mod_minimalPeriod_eq, ← hi, Perm.coe_pow]
  rw [this] at h1
  exact ⟨σ, h1, h4, h5⟩

/-- If `Q` has a tour and one fibre, with at least two points, has a tour, then `V` has a tour. -/
theorem lift_fiber [Finite V] [Finite Q] (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (q : V → Q) (hq : ∀ (g : G) x, q (g • x) = g • q x)
    (hQ : HasTour S Q) {β : Q} {κ₀ : Perm V} (h₀ : Tour S ⊤ {x | q x = β} κ₀)
    (htwo : ∃ y z, q y = β ∧ q z = β ∧ y ≠ z) : HasTour S V := by
  obtain ⟨τ, hτ⟩ := hQ
  obtain ⟨y, z, rfl, hz, hyz⟩ := htwo
  by_cases h : τ (q y) = q y
  · refine ⟨κ₀, ?_⟩
    have : {x | q x = q y} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := (hτ.one (q y) trivial (q x)).1 trivial
      rw [← hi, Function.IsFixedPt.perm_zpow h i]
    rw [← this]; exact h₀
  · have hy : κ₀ y ≠ y := by
      intro e
      obtain ⟨i, hi⟩ := (h₀.one y rfl z).1 hz
      rw [Function.IsFixedPt.perm_zpow e i] at hi
      exact hyz hi
    obtain ⟨s, hs, -, hsy⟩ := hτ.arc (q y) trivial
    obtain ⟨σ, h1, -⟩ := lift_fiber_edge hS hconj q hq hτ h₀ hy hs hsy h
    exact ⟨σ, h1⟩

end fiber

/-- **Blocks.** Suppose that all smaller actions have tours. If some `s ∈ S` maps a block `B ≠ V` to
itself and moves a point of `B`, then `V` has a tour. -/
theorem tour_of_block {C : ∀ (G : Type u) [Group G], Prop}
    (hsub : ∀ (G : Type u) [Group G] (H : Subgroup G), C G → C H)
    {G : Type u} {V : Type v} [Group G] [Finite G] [Finite V] [MulAction G V]
    [MulAction.IsPretransitive G V] {S : Set G} (hC : C G) (hSt : Steps S)
    (ih : Below.{u, v} C (Nat.card G + Nat.card V)) {B : Set V} (hB : MulAction.IsBlock G B)
    (hBne : B ≠ Set.univ) {s : G} (hs : s ∈ S) (hsB : s • B = B) {y : V} (hy : y ∈ B)
    (hsy : s • y ≠ y) : HasTour S V := by
  classical
  set L := MulAction.stabilizer G B with hL
  set H := Subgroup.closure (S ∩ L) with hH
  have hHL : H ≤ L := (Subgroup.closure_le _).2 Set.inter_subset_right
  have hsH : s ∈ H := Subgroup.subset_closure ⟨hs, hsB⟩
  have hnorm : ∀ g ∈ L, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g hg h hh
    have : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
      conv_lhs => rw [hH]
      refine (Subgroup.closure_le _).2 fun x hx => ?_
      exact Subgroup.subset_closure ⟨hSt.conj g x hx.1, L.mul_mem (L.mul_mem hg hx.2) (L.inv_mem hg)⟩
    exact this hh
  set D : Set V := MulAction.orbit H y with hD
  have hyD : y ∈ D := MulAction.mem_orbit_self y
  have hDB : D ⊆ B := by
    rintro _ ⟨⟨h, hh⟩, rfl⟩
    have : h • B = B := hHL hh
    rw [← this]; exact Set.smul_mem_smul_set hy
  have hDblock : MulAction.IsBlock G D := by
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
    rintro g ⟨z, ⟨x, hx, rfl⟩, hz⟩
    have hgL : g ∈ L := by
      show g • B = B
      exact MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB
        ⟨g • x, Set.smul_mem_smul_set (hDB hx), hDB hz⟩
    have h1 : ∀ d, d ∈ D → g • d ∈ D := by
      intro d hd
      have hdx : d ∈ MulAction.orbit H x := by rw [MulAction.orbit_eq_iff.2 hx]; exact hd
      obtain ⟨⟨h, hh⟩, rfl⟩ := hdx
      rw [hD, ← MulAction.orbit_eq_iff.2 hz]
      exact ⟨⟨g * h * g⁻¹, hnorm g hgL h hh⟩, by simp [Subgroup.mk_smul, mul_smul]⟩
    apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
    · rintro _ ⟨d, hd, rfl⟩; exact h1 d hd
    · rw [Set.ncard_smul_set]
  -- the translates of `D`
  let Q := MulAction.orbit G D
  have hrep : ∀ v : V, ∃ d : Q, v ∈ (d : Set V) := by
    intro v
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y v
    exact ⟨⟨g • D, g, rfl⟩, Set.smul_mem_smul_set hyD⟩
  choose q hq using hrep
  have huniq : ∀ (v : V) (d : Q), v ∈ (d : Set V) → d = q v := by
    rintro v ⟨_, g, rfl⟩ hv
    have h2 := hq v
    obtain ⟨g', hg'⟩ := (q v).2
    apply Subtype.ext
    rw [← hg'] at h2 ⊢
    by_contra hne
    exact Set.disjoint_left.1 (hDblock hne) hv h2
  have hqs : ∀ (g : G) x, q (g • x) = g • q x := fun g x =>
    (huniq _ _ (Set.smul_mem_smul_set (hq x))).symm
  have hsurj : Function.Surjective q := by
    rintro ⟨_, g, rfl⟩
    exact ⟨g • y, (huniq _ _ (Set.smul_mem_smul_set hyD)).symm⟩
  have hfib : {x | q x = q y} = D := by
    have e : q y = ⟨D, 1, one_smul _ _⟩ := (huniq y ⟨D, 1, one_smul _ _⟩ hyD).symm
    ext x
    constructor
    · intro hx
      have := hq x
      rw [show q x = q y from hx, e] at this
      exact this
    · intro hx
      show q x = q y
      rw [e]; exact (huniq x ⟨D, 1, one_smul _ _⟩ hx).symm
  have hsyD : s • y ∈ D := ⟨⟨s, hsH⟩, rfl⟩
  have : Finite Q := Finite.of_surjective q hsurj
  have : Nonempty Q := ⟨q y⟩
  have hcardQ : Nat.card Q < Nat.card V := by
    by_contra hle
    have hb := (Nat.bijective_iff_surjective_and_card q).2
      ⟨hsurj, le_antisymm (not_lt.1 hle) (Nat.card_le_card_of_surjective q hsurj)⟩
    have : s • y ∈ {x | q x = q y} := by rw [hfib]; exact hsyD
    exact hsy (hb.1 this)
  have hcardH : Nat.card H < Nat.card G := by
    have hne : H ≠ ⊤ := by
      intro h
      apply hBne
      ext x
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y x
      have hg : g • B = B := hHL (h ▸ Subgroup.mem_top g)
      simp only [Set.mem_univ, iff_true]
      rw [← hg]; exact Set.smul_mem_smul_set hy
    rw [← Subgroup.card_top (G := G)]
    exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 (lt_top_iff_ne_top.2 hne)) (Set.toFinite _)
  have hcardD : Nat.card (MulAction.orbit H y) ≤ Nat.card V :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hne : Nonempty (MulAction.orbit H y) := ⟨⟨y, hyD⟩⟩
  obtain ⟨κ, hκ⟩ := tour_of_hasTour (ih H (MulAction.orbit H y) {x | (x : G) ∈ S} (by omega)
    (hsub G H hC) ⟨hSt.one, fun s hs => hSt.inv _ hs, fun g s hs => hSt.conj g s hs,
      closure_subtype (Subgroup.closure_mono fun x hx => ⟨hx.1, Subgroup.subset_closure hx⟩)⟩)
  have hQ : HasTour S Q := ih G Q S (by omega) hC hSt
  refine lift_fiber hSt.inv hSt.conj q hqs hQ (β := q y) (κ₀ := κ) (by rw [hfib]; exact hκ.mono le_top)
    ⟨s • y, y, ?_, rfl, hsy⟩
  have : s • y ∈ {x | q x = q y} := by rw [hfib]; exact hsyD
  exact this

/-- **Dividing out the elements that fix every point.** -/
theorem hasTour_of_quotient {C : ∀ (G : Type u) [Group G], Prop}
    (hquot : ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], C G → C (G ⧸ N))
    {G : Type u} {V : Type v} [Group G] [Finite G] [Finite V] [Nonempty V] [MulAction G V]
    [MulAction.IsPretransitive G V] {S : Set G} (hC : C G) (hSt : Steps S)
    (ih : Below.{u, v} C (Nat.card G + Nat.card V)) (hf : ¬ FaithfulSMul G V) : HasTour S V := by
  classical
  let N := (MulAction.toPermHom G V).ker
  let _ : MulAction (G ⧸ N) V :=
    MulAction.compHom V (QuotientGroup.kerLift (MulAction.toPermHom G V))
  have hact : ∀ (g : G) (x : V), (g : G ⧸ N) • x = g • x := fun g x => rfl
  have hN : N ≠ ⊥ := by
    intro h
    apply hf
    refine ⟨fun {g g'} hg => ?_⟩
    have : g⁻¹ * g' ∈ N := by
      rw [MonoidHom.mem_ker]
      ext x
      show (g⁻¹ * g') • x = x
      rw [mul_smul, ← hg x, inv_smul_smul]
    rw [h, Subgroup.mem_bot, inv_mul_eq_one] at this
    exact this
  have hcard : Nat.card (G ⧸ N) < Nat.card G := by
    have h1 := N.card_eq_card_quotient_mul_card_subgroup
    have h2 : 1 < Nat.card N := by
      rw [Subgroup.one_lt_card_iff_ne_bot]; exact hN
    have h3 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    nlinarith
  have : MulAction.IsPretransitive (G ⧸ N) V := ⟨fun x y => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    exact ⟨g, hg⟩⟩
  obtain ⟨σ, h⟩ := ih (G ⧸ N) V ((QuotientGroup.mk' N) '' S) (by omega) (hquot G N hC)
    { one := ⟨1, hSt.one, map_one _⟩
      inv := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s⁻¹, hSt.inv s hs, map_inv _ _⟩
      conj := by
        rintro g _ ⟨s, hs, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N g
        exact ⟨g * s * g⁻¹, hSt.conj g s hs, by simp only [map_mul, map_inv]⟩
      gen := by
        rw [← MonoidHom.map_closure, hSt.gen,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] }
  refine ⟨σ, h.out, fun x hx => ?_, h.one⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, -, h3⟩ := h.arc x hx
  exact ⟨s, hs, trivial, h3⟩

end Shifts

#print axioms Shifts.tour_of_block
#print axioms Shifts.hasTour_of_quotient
