import Shifts.Blocks
import Shifts.AbelianLift
import NormalCayley.Main

/-!
# Symmetries that may fix vertices: solvable groups, and what a smallest counterexample looks like

* `hasTour_of_core`: tours exist for all transitive actions as soon as they exist for a short list of
  remaining ones (`Core`), in which every solvable normal subgroup is central.
* `hasTour_of_solvable`: tours exist for all transitive actions of solvable groups.
* `isHamiltonian_of_solvable`: the statement for graphs.
-/

open Equiv Relation
open scoped Pointwise commutatorElement

namespace Shifts

universe u v

section general
variable {G : Type u} {V : Type v} [Group G] [MulAction G V] {S : Set G}

lemma hasTour_of_cyc {T : V → V → Prop} (h : NormalCayley.Cyc T)
    (hT : ∀ x y, T x y → ∃ s ∈ S, y = s • x) : HasTour S V := by
  obtain ⟨σ, h1, h2⟩ := h
  refine ⟨σ, fun x hx => absurd trivial hx, fun x _ => ?_,
    fun x _ y => ⟨fun _ => h2 x y, fun _ => trivial⟩⟩
  obtain ⟨s, hs, h⟩ := hT _ _ (h1 x)
  exact ⟨s, hs, trivial, h⟩

/-- In a faithful transitive action, a central element that fixes a point is trivial. -/
lemma eq_one_of_center [MulAction.IsPretransitive G V] [FaithfulSMul G V] {c : G}
    (hc : c ∈ Subgroup.center G) {x : V} (h : c • x = x) : c = 1 := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
  intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  rw [one_smul, ← mul_smul, ← Subgroup.mem_center_iff.1 hc g, mul_smul, h]

/-- A tour of the set of orbits of a normal subgroup `N` that moves some point. -/
lemma exists_quotient_tour {C : ∀ (G : Type u) [Group G], Prop} [Finite G] [Finite V] [Nonempty V]
    [MulAction.IsPretransitive G V] (hC : C G) (hSt : Steps S)
    (ih : Below.{u, v} C (Nat.card G + Nat.card V)) (N : Subgroup G) [N.Normal]
    (hmove : ∃ n ∈ N, ∃ x : V, n • x ≠ x) :
    ∃ (Q : Type v) (_ : Finite Q) (q : V → Q) (τ : Perm Q), Function.Surjective q ∧
      (∀ x y, q x = q y ↔ ∃ a ∈ N, a • x = y) ∧
      (∀ β, ∃ s ∈ S, ∀ x, q x = β → q (s • x) = τ β) ∧ ∀ β γ, τ.SameCycle β γ := by
  let _ := quotientAction V N
  let Q := MulAction.orbitRel.Quotient N V
  let q : V → Q := Quotient.mk''
  have hq : ∀ x y, q x = q y ↔ x ∈ MulAction.orbit N y := fun x y => Quotient.eq''
  have hqs : ∀ (g : G) x, g • q x = q (g • x) := fun _ _ => rfl
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  have : Finite Q := Finite.of_surjective q hsurj
  obtain ⟨n, hn, x, hx⟩ := hmove
  have : Nonempty Q := ⟨q x⟩
  have : MulAction.IsPretransitive G Q := ⟨by
    intro a b
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact ⟨g, rfl⟩⟩
  have hcardQ : Nat.card Q < Nat.card V := by
    by_contra hle
    have hb := (Nat.bijective_iff_surjective_and_card q).2
      ⟨hsurj, le_antisymm (not_lt.1 hle) (Nat.card_le_card_of_surjective q hsurj)⟩
    exact hx (hb.1 ((hq _ _).2 ⟨⟨n, hn⟩, rfl⟩))
  obtain ⟨τ, hτ⟩ := ih G Q S (by omega) hC hSt
  refine ⟨Q, ‹_›, q, τ, hsurj, fun x y => ?_, fun β => ?_, fun a b => (hτ.one a trivial b).1 trivial⟩
  · rw [eq_comm, hq]
    exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · obtain ⟨s, hs, -, h⟩ := hτ.arc β trivial
    exact ⟨s, hs, fun x hx => by rw [← hqs, hx, h]⟩

/-- **A transitive normal p-subgroup** `A` that is commutative up to central elements. -/
theorem tour_of_pgroup {C : ∀ (G : Type u) [Group G], Prop} [Finite G] [Finite V] [Nonempty V]
    [MulAction.IsPretransitive G V] [FaithfulSMul G V] (hC : C G) (hSt : Steps S)
    (ih : Below.{u, v} C (Nat.card G + Nat.card V)) {p : ℕ} (hp : p.Prime) (A : Subgroup G)
    [A.Normal] (hA : IsPGroup p A) (hAA : ⁅A, A⁆ ≤ Subgroup.center G)
    (htr : ∀ x y : V, ∃ a ∈ A, a • x = y) : HasTour S V := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_cases hfree : ∀ w ∈ A, ∀ x : V, w • x = x → w = 1
  · -- `A` acts freely: one layer
    let T : V → V → Prop := fun x y => ∃ s ∈ S, y = s • x
    have hTs : ∀ x y, T x y → T y x := by
      rintro x _ ⟨s, hs, rfl⟩
      exact ⟨s⁻¹, hSt.inv s hs, (inv_smul_smul s x).symm⟩
    have hRs : ∀ x y, ReflTransGen T x y → ReflTransGen T y x := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact (ReflTransGen.single (hTs _ _ h)).trans ih
    have hconn : ∀ g : G, ∀ x : V, ReflTransGen T x (g • x) := by
      intro g
      have hg : g ∈ Subgroup.closure S := hSt.gen ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem s hs => exact fun x => .single ⟨s, hs, rfl⟩
      | one => intro x; rw [one_smul]
      | mul a b _ _ ha hb => intro x; rw [mul_smul]; exact (hb x).trans (ha _)
      | inv a _ ha =>
        intro x
        have := ha (a⁻¹ • x)
        rw [smul_inv_smul] at this
        exact hRs _ _ this
    refine hasTour_of_cyc (T := T) (NormalCayley.Layered.cyc (p := p) (M := A)
      (l := fun _ : V => PUnit.unit.{v + 1}) (ρ := id) hA ?_) fun x y h => h
    refine ⟨?_, ?_, fun _ _ _ => rfl, fun x => ⟨x, 1, hSt.one, (one_smul _ _).symm⟩,
      fun _ => ⟨Classical.arbitrary V, rfl⟩, ?_, ?_⟩
    · rintro ⟨a, ha⟩ x _ ⟨s, hs, rfl⟩
      exact ⟨a * s * a⁻¹, hSt.conj a s hs, by simp [Subgroup.mk_smul, mul_smul]⟩
    · intro x y
      obtain ⟨a, ha, h⟩ := htr x y
      exact ⟨fun _ => ⟨⟨a, ha⟩, h⟩, fun _ => rfl⟩
    · intro x y
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
      exact hconn g x
    · rintro ⟨a, ha⟩ x h
      exact Subtype.ext (hfree a ha x h)
  · push Not at hfree
    obtain ⟨w, hwA, x₁, hwx, hw1⟩ := hfree
    let N := Subgroup.closure {c : G | ∃ a ∈ A, c = ⁅w, a⁆}
    have hcA : ∀ a ∈ A, ⁅w, a⁆ ∈ ⁅A, A⁆ := fun a ha => Subgroup.commutator_mem_commutator hwA ha
    have hNc : N ≤ Subgroup.center G := (Subgroup.closure_le _).2 (by
      rintro _ ⟨a, ha, rfl⟩; exact hAA (hcA a ha))
    have hNA : N ≤ A := (Subgroup.closure_le _).2 (by
      rintro _ ⟨a, ha, rfl⟩; exact Subgroup.commutator_le_right A A (hcA a ha))
    have hNn : N.Normal := ⟨fun n hn g => by
      rw [Subgroup.mem_center_iff.1 (hNc hn) g, mul_inv_cancel_right]; exact hn⟩
    have hmove : ∃ n ∈ N, ∃ x : V, n • x ≠ x := by
      by_contra hc
      push Not at hc
      apply hw1
      apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
      intro y
      obtain ⟨a, ha, rfl⟩ := htr x₁ y
      have h1 := hc ⁅w, a⁆ (Subgroup.subset_closure ⟨a, ha, rfl⟩) (a • x₁)
      have h2 : ⁅w, a⁆ • a • x₁ = w • a • x₁ := by
        rw [commutatorElement_def, ← mul_smul, inv_mul_cancel_right, mul_smul, mul_smul,
          inv_smul_eq_iff.2 hwx.symm]
      rw [one_smul, ← h2, h1]
    obtain ⟨Q, hQfin, q, τ, hsurj, hq, hτ, hone⟩ := exists_quotient_tour hC hSt ih N hmove
    let T : V → V → Prop := fun x y => q y = τ (q x) ∧ ∃ s ∈ S, y = s • x
    have hqN : ∀ a ∈ N, ∀ x, q (a • x) = q x := fun a ha x => ((hq x _).2 ⟨a, ha, rfl⟩).symm
    have W : NormalCayley.Weak N T q τ := by
      refine ⟨?_, ?_, fun _ _ h => h.1, ?_, ?_⟩
      · rintro ⟨a, ha⟩ x _ ⟨h1, s, hs, rfl⟩
        refine ⟨?_, s, hs, ?_⟩
        · show q (a • s • x) = τ (q (a • x))
          rw [hqN a ha, hqN a ha, h1]
        · show a • s • x = s • a • x
          rw [← mul_smul, ← mul_smul, Subgroup.mem_center_iff.1 (hNc ha) s]
      · intro x y
        rw [hq]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩⟩
      · intro x
        obtain ⟨s, hs, h⟩ := hτ (q x)
        exact ⟨s • x, h x rfl, s, hs, rfl⟩
      · intro x y
        obtain ⟨n, hn⟩ := (hone (q x) (q y)).exists_nat_pow_eq
        exact ⟨n, by rw [← hn, Perm.iterate_eq_pow]⟩
    -- `w` maps every orbit of `N` to itself and preserves `T`
    have hwy : ∀ y : V, ∃ a ∈ A, y = a • x₁ ∧ w • y = ⁅w, a⁆ • y := by
      intro y
      obtain ⟨a, ha, rfl⟩ := htr x₁ y
      refine ⟨a, ha, rfl, ?_⟩
      rw [commutatorElement_def, ← mul_smul (w * a * w⁻¹ * a⁻¹), inv_mul_cancel_right, mul_smul,
        mul_smul, inv_smul_eq_iff.2 hwx.symm]
    have hwq : ∀ y, q (w • y) = q y := by
      intro y
      obtain ⟨a, ha, -, h⟩ := hwy y
      rw [h]; exact hqN _ (Subgroup.subset_closure ⟨a, ha, rfl⟩) y
    have hwT : ∀ x y, ReflTransGen T x y → ReflTransGen T (w • x) (w • y) := by
      intro x y h
      induction h with
      | refl => exact .refl
      | @tail b c _ h ih =>
        obtain ⟨h1, s, hs, rfl⟩ := h
        exact ih.tail ⟨by rw [hwq, hwq, h1], w * s * w⁻¹, hSt.conj w s hs, by
          simp only [mul_smul, inv_smul_smul]⟩
    let K : Subgroup N :=
      { carrier := {a | ReflTransGen T x₁ (a • x₁)}
        one_mem' := by simp only [Set.mem_ofPred_eq, one_smul]; exact .refl
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [mul_smul]; exact ha.trans (W.reach_smul a hb)
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have := W.reach_smul a⁻¹ (W.symm ha)
          rwa [inv_smul_smul] at this }
    have hK : ∀ n (hn : n ∈ N), (⟨n, hn⟩ : N) ∈ K := by
      have : N ≤ K.map N.subtype := by
        refine (Subgroup.closure_le _).2 ?_
        rintro _ ⟨a, ha, rfl⟩
        have hcN : ⁅w, a⁆ ∈ N := Subgroup.subset_closure ⟨a, ha, rfl⟩
        refine ⟨⟨⁅w, a⁆, hcN⟩, ?_, rfl⟩
        show ReflTransGen T x₁ ((⟨⁅w, a⁆, hcN⟩ : N) • x₁)
        obtain ⟨n, hn⟩ := W.meets x₁ (a • x₁)
        have h1 := hwT _ _ hn
        have h2 : w • n • a • x₁ = (⟨⁅w, a⁆, hcN⟩ : N) • n • a • x₁ := by
          show w • (n : G) • a • x₁ = ⁅w, a⁆ • (n : G) • a • x₁
          have e1 : w • a • x₁ = ⁅w, a⁆ • a • x₁ := by
            rw [commutatorElement_def, ← mul_smul (w * a * w⁻¹ * a⁻¹), inv_mul_cancel_right,
              mul_smul, mul_smul, inv_smul_eq_iff.2 hwx.symm]
          have e2 : ∀ g : G, ∀ z : V, g • (n : G) • z = (n : G) • g • z := fun g z => by
            rw [← mul_smul, ← mul_smul, Subgroup.mem_center_iff.1 (hNc n.2) g]
          rw [e2, e1, e2]
        rw [hwx, h2] at h1
        exact h1.trans (W.symm (W.reach_smul _ hn))
      intro n hn
      obtain ⟨⟨m, hm⟩, hmK, rfl⟩ := this hn
      exact hmK
    have hall : ∀ y, ReflTransGen T x₁ y := by
      intro y
      obtain ⟨a, ha⟩ := W.meets x₁ y
      have h1 := W.reach_smul a⁻¹ ha
      rw [inv_smul_smul] at h1
      exact ReflTransGen.trans (hK _ (a⁻¹).2) h1
    refine hasTour_of_cyc (T := T) (NormalCayley.Layered.cyc (p := p) (M := N) (l := q) (ρ := τ)
      (hA.to_le hNA) ⟨W.inv, W.fib, W.step, W.out, hsurj, fun x y => (W.symm (hall x)).trans (hall y),
        ?_⟩) fun x y h => h.2
    rintro ⟨a, ha⟩ x h
    exact Subtype.ext (eq_one_of_center (hNc ha) h)

/-- **An intransitive normal subgroup** `A`, commutative up to central elements, and an element `r`
that fixes every point of one orbit of `A` but does not commute with all of `A`. -/
theorem tour_of_intransitive {C : ∀ (G : Type u) [Group G], Prop} [Finite G] [Finite V] [Nonempty V]
    [MulAction.IsPretransitive G V] [FaithfulSMul G V] (hC : C G) (hSt : Steps S)
    (ih : Below.{u, v} C (Nat.card G + Nat.card V)) (A : Subgroup G) [A.Normal]
    (hAA : ⁅A, A⁆ ≤ Subgroup.center G) {r : G} {x₀ : V} (hfix : ∀ a ∈ A, r • a • x₀ = a • x₀)
    {a : G} (ha : a ∈ A) (hra : r * a ≠ a * r) : HasTour S V := by
  classical
  have hfix' : ∀ a ∈ A, r⁻¹ • a • x₀ = a • x₀ := fun a ha => inv_smul_eq_iff.2 (hfix a ha).symm
  let X : Set G := {m | m ∈ A ∧ (∀ c ∈ A, m * c = c * m) ∧ ∃ y : V, m • y = y}
  let M := Subgroup.closure X
  have hMA : M ≤ A := (Subgroup.closure_le _).2 fun m hm => hm.1
  have hMc : ∀ m ∈ M, ∀ c ∈ A, m * c = c * m := by
    intro m hm c hc
    have : M ≤ Subgroup.centralizer {c} := (Subgroup.closure_le _).2 fun m hm => by
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]; exact hm.2.1 c hc
    exact Subgroup.mem_centralizer_singleton_iff.1 (this hm)
  have hMn : M.Normal := by
    refine ⟨fun m hm g => ?_⟩
    have : M ≤ M.comap (MulAut.conj g).toMonoidHom := by
      refine (Subgroup.closure_le _).2 fun x hx => Subgroup.subset_closure ⟨?_, ?_, ?_⟩
      · exact ‹A.Normal›.conj_mem x hx.1 g
      · intro c hc
        have h1 := hx.2.1 (g⁻¹ * c * g) (by simpa using ‹A.Normal›.conj_mem c hc g⁻¹)
        show g * x * g⁻¹ * c = c * (g * x * g⁻¹)
        calc g * x * g⁻¹ * c = g * (x * (g⁻¹ * c * g)) * g⁻¹ := by group
          _ = _ := by rw [h1]; group
      · obtain ⟨y, hy⟩ := hx.2.2
        refine ⟨g • y, ?_⟩
        show (g * x * g⁻¹) • g • y = g • y
        rw [mul_smul, inv_smul_smul, mul_smul, hy]
    exact this hm
  -- the commutator of `r` and `a`
  set k := r * a * r⁻¹ * a⁻¹ with hk
  have hk1 : k ≠ 1 := by
    intro h
    apply hra
    calc r * a = k * (a * r) := by rw [hk]; group
      _ = a * r := by rw [h, one_mul]
  have hkA : k ∈ A := A.mul_mem (‹A.Normal›.conj_mem a ha r) (A.inv_mem ha)
  have hkfix : ∀ c ∈ A, k • c • x₀ = c • x₀ := by
    intro c hc
    have h1 := hfix' (a⁻¹ * c) (A.mul_mem (A.inv_mem ha) hc)
    have h2 := hfix c hc
    calc k • c • x₀ = r • a • r⁻¹ • (a⁻¹ * c) • x₀ := by simp only [hk, mul_smul]
      _ = c • x₀ := by rw [h1, ← mul_smul a, mul_inv_cancel_left, h2]
  have hkx : k • x₀ = x₀ := by simpa using hkfix 1 A.one_mem
  have hkc : ∀ c ∈ A, k * c = c * k := by
    intro c hc
    have h1 : ⁅k, c⁆ ∈ Subgroup.center G := hAA (Subgroup.commutator_mem_commutator hkA hc)
    have h2 : ⁅k, c⁆ • x₀ = x₀ := by
      have h3 := hkfix c⁻¹ (A.inv_mem hc)
      rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h3.symm,
        smul_inv_smul, hkx]
    exact commutatorElement_eq_one_iff_mul_comm.1 (eq_one_of_center h1 h2)
  have hkM : k ∈ M := Subgroup.subset_closure ⟨hkA, hkc, x₀, hkx⟩
  have hmove : ∃ n ∈ M, ∃ x : V, n • x ≠ x := by
    refine ⟨k, hkM, ?_⟩
    by_contra hc
    push Not at hc
    exact hk1 (FaithfulSMul.eq_of_smul_eq_smul (α := V) fun x => by rw [hc x, one_smul])
  obtain ⟨Q, hQfin, q, τ, hsurj, hq, hτ, hone⟩ := exists_quotient_tour hC hSt ih M hmove
  refine abelian_lift hSt.conj M (fun a ha b hb => hMc a ha b (hMA hb)) (fun P hP => ?_) q hq τ hτ
    hone
  refine (Subgroup.closure_le _).2 fun m hm => ?_
  obtain ⟨y, hy⟩ := hm.2.2
  exact hP y m (Subgroup.subset_closure hm) hy

end general

/-- **The remaining actions.** `G` acts faithfully, the conjugates of `r` generate `G`, and `r` moves
some points and fixes others. If a conjugate of `r` or `r⁻¹` maps a block other than the whole set to
itself, it fixes each of its points. Every solvable normal subgroup is central. -/
structure Core {G : Type u} [Group G] (r : G) (V : Type v) [MulAction G V] : Prop where
  faithful : FaithfulSMul G V
  gen : Subgroup.normalClosure {r} = ⊤
  move : ∃ x : V, r • x ≠ x
  fix : ∃ x : V, r • x = x
  block : ∀ B : Set V, MulAction.IsBlock G B → B ≠ Set.univ → ∀ s : G, (IsConj r s ∨ IsConj r s⁻¹) →
    s • B = B → ∀ y ∈ B, s • y = y
  center : ∀ L : Subgroup G, L.Normal → Group.IsSolvable L → L ≤ Subgroup.center G

/-- **Reduction to the remaining actions.** Let `C` be a property of groups that passes to subgroups
and quotients. If tours exist for the remaining actions (`Core`) of groups with property `C`, they
exist for all transitive actions of groups with property `C`. -/
theorem hasTour_of_core (C : ∀ (G : Type u) [Group G], Prop)
    (hsub : ∀ (G : Type u) [Group G] (H : Subgroup G), C G → C H)
    (hquot : ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], C G → C (G ⧸ N))
    (hcore : ∀ (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [Nonempty V]
      [MulAction G V] [MulAction.IsPretransitive G V] (r : G), C G → Core r V →
      HasTour {s : G | IsConj r s ∨ IsConj r s⁻¹} V)
    (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [Nonempty V] [MulAction G V]
    [MulAction.IsPretransitive G V] (S : Set G) (hC : C G) (hSt : Steps S) : HasTour S V := by
  refine hasTour_induct C (fun G _ N _ h => hsub G N h) ?_ _ G V S (Nat.lt_succ_self _) hC hSt
  intro G V _ _ _ _ _ _ S hC hSt ih r hr htop z hz
  have hsubS : {s : G | IsConj r s ∨ IsConj r s⁻¹} ⊆ S := by
    rintro s (h | h)
    · obtain ⟨g, rfl⟩ := isConj_iff.1 h
      exact hSt.conj g r hr
    · obtain ⟨g, hg⟩ := isConj_iff.1 h
      have := hSt.inv _ (hSt.conj g r hr)
      rwa [hg, inv_inv] at this
  by_cases hf : FaithfulSMul G V
  swap
  · exact hasTour_of_quotient hquot hC hSt ih hf
  by_cases hfix : ∃ x : V, r • x = x
  swap
  · -- no conjugate of `r` fixes a point
    push Not at hfix
    obtain ⟨σ, h⟩ := hasTour_of_shift htop hfix
    exact ⟨σ, h.out, fun x hx => by
      obtain ⟨t, h2, h3⟩ := h.arc x hx; exact ⟨t, hsubS h2, h3⟩, h.one⟩
  by_cases hbl : ∀ B : Set V, MulAction.IsBlock G B → B ≠ Set.univ → ∀ s ∈ S, s • B = B →
      ∀ y ∈ B, s • y = y
  swap
  · push Not at hbl
    obtain ⟨B, hB, hBne, s, hs, hsB, y, hy, hsy⟩ := hbl
    exact tour_of_block hsub hC hSt ih hB hBne hs hsB hy hsy
  by_cases hsol : ∀ L : Subgroup G, L.Normal → Group.IsSolvable L → L ≤ Subgroup.center G
  · obtain ⟨σ, h⟩ := hcore G V r hC
      ⟨hf, htop, ⟨z, hz⟩, hfix, fun B hB hne s hs => hbl B hB hne s (hsubS hs), hsol⟩
    exact ⟨σ, h.out, fun x hx => by
      obtain ⟨t, h2, h3⟩ := h.arc x hx; exact ⟨t, hsubS h2, h3⟩, h.one⟩
  -- a solvable normal subgroup that is not central
  push Not at hsol
  obtain ⟨L, hLn, hL, hLc⟩ := hsol
  have hne : ⁅L, (⊤ : Subgroup G)⁆ ≠ ⊥ := fun h =>
    hLc (Subgroup.commutator_top_right_eq_bot_iff_le_center.1 h)
  obtain ⟨A, hAn, -, hAne, ⟨p, hp, hAp⟩, hAmin⟩ := NormalCayley.exists_small L hL hne
  have : Fact p.Prime := ⟨hp⟩
  have hAA : ⁅A, A⁆ ≤ Subgroup.center G := by
    rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center]
    refine hAmin _ inferInstance (Subgroup.commutator_le_right A A) fun h => hAne ?_
    have hnil : Group.IsNilpotent A := hAp.isNilpotent
    have : A = ⊥ := by
      by_contra hbot
      have hnt : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).2 hbot
      have h1 : commutator A = ⊤ := by
        rw [eq_top_iff]
        have h2 : (commutator A).map A.subtype = A := by
          rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
            Subgroup.range_subtype, h]
        intro x _
        have hx : (x : G) ∈ (commutator A).map A.subtype := by rw [h2]; exact x.2
        obtain ⟨y, hy, hyx⟩ := hx
        rwa [← Subtype.ext (show (y : G) = x from hyx)]
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial A).ne h1
    rw [this, Subgroup.commutator_bot_left]
  by_cases htr : ∀ x y : V, ∃ a ∈ A, a • x = y
  · exact tour_of_pgroup hC hSt ih hp A hAp hAA htr
  obtain ⟨x₀, hx₀⟩ := hfix
  have hBne : MulAction.orbit A x₀ ≠ Set.univ := by
    intro h
    apply htr
    intro x y
    have hx : x ∈ MulAction.orbit A x₀ := h ▸ Set.mem_univ x
    have hy : y ∈ MulAction.orbit A x₀ := h ▸ Set.mem_univ y
    rw [← MulAction.orbit_eq_iff.2 hx] at hy
    obtain ⟨⟨a, ha⟩, h⟩ := hy
    exact ⟨a, ha, h⟩
  have hB : MulAction.IsBlock G (MulAction.orbit A x₀) := MulAction.IsBlock.orbit_of_normal x₀
  have hrB : r • MulAction.orbit A x₀ = MulAction.orbit A x₀ :=
    MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB
      ⟨x₀, ⟨x₀, MulAction.mem_orbit_self _, hx₀⟩, MulAction.mem_orbit_self _⟩
  have hfixB : ∀ a ∈ A, r • a • x₀ = a • x₀ := fun a ha =>
    hbl _ hB hBne r hr hrB _ ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨a, ha, hra⟩ : ∃ a ∈ A, r * a ≠ a * r := by
    by_contra hc
    push Not at hc
    apply hAne
    have h1 : Subgroup.normalClosure {r} ≤ Subgroup.centralizer (A : Set G) :=
      Subgroup.normalClosure_le_normal (by
        rw [Set.singleton_subset_iff, SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        exact fun a ha => (hc a ha).symm)
    rw [htop] at h1
    rw [Subgroup.commutator_top_right_eq_bot_iff_le_center]
    intro a ha
    rw [Subgroup.mem_center_iff]
    intro g
    exact (Subgroup.mem_centralizer_iff.1 (h1 (Subgroup.mem_top g)) a ha).symm
  exact tour_of_intransitive hC hSt ih A hAA hfixB ha hra

/-- **Theorem.** A finite solvable group acts transitively on `V`. The set `S` contains `1`, is closed
under inverses and conjugation, and generates the group. Then `V` has a tour. -/
theorem hasTour_of_solvable (G : Type u) (V : Type v) [Group G] [Finite G] [hG : Group.IsSolvable G]
    [Finite V] [Nonempty V] [MulAction G V] [MulAction.IsPretransitive G V] (S : Set G)
    (hSt : Steps S) : HasTour S V := by
  refine hasTour_of_core (fun G _ => Group.IsSolvable G)
    (fun G _ H h => by have := h; infer_instance) (fun G _ N _ h => by have := h; infer_instance)
    ?_ G V S hG hSt
  intro G V _ _ _ _ _ _ r hC h
  exfalso
  have := h.faithful
  have h1 : (⊤ : Subgroup G) ≤ Subgroup.center G := h.center ⊤ inferInstance (by
    have := hC; infer_instance)
  obtain ⟨x, hx⟩ := h.fix
  obtain ⟨y, hy⟩ := h.move
  have hr : r = 1 := eq_one_of_center (h1 (Subgroup.mem_top r)) hx
  rw [hr, one_smul] at hy
  exact hy rfl

/-- **Theorem.** Let a finite solvable group act on a graph with at least three vertices. Suppose it
is generated by a set `S`, closed under conjugation, whose elements move each vertex to a neighbour
or leave it where it is, and that it is transitive. Then the graph has a Hamilton cycle. -/
theorem isHamiltonian_of_solvable {G : Type u} {V : Type v} [Group G] [Finite G]
    [Group.IsSolvable G] [Fintype V] [DecidableEq V] [MulAction G V]
    [MulAction.IsPretransitive G V] (h3 : 3 ≤ Fintype.card V) {X : SimpleGraph V} (S : Set G)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hgen : Subgroup.closure S = ⊤)
    (hadj : ∀ s ∈ S, ∀ x : V, s • x = x ∨ X.Adj x (s • x)) : X.IsHamiltonian := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact isHamiltonian_of_hasTour h3 S hconj hgen hadj fun T hT => hasTour_of_solvable G V T hT

end Shifts

#print axioms Shifts.hasTour_of_core
#print axioms Shifts.hasTour_of_solvable
#print axioms Shifts.isHamiltonian_of_solvable
