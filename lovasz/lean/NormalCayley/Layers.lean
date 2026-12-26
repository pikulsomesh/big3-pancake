import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# Directed Hamilton cycles in layered digraphs with a free action of a p-group

A finite p-group `M` acts freely on the vertices `X` of a digraph `T`. The orbits are the layers,
and every arc goes from a layer `i` to the layer `ρ i`. If `T` is strongly connected, it has a
directed Hamilton cycle (`Layered.cyc`). A directed Hamilton cycle is given as a permutation of the
vertices with a single orbit.
-/

open Relation Equiv

namespace NormalCayley

/-- `T` has a directed Hamilton cycle: a permutation along arcs, with a single orbit.
(On one point this asks for a loop, on two points for two opposite arcs.) -/
def Cyc {X : Type*} (T : X → X → Prop) : Prop :=
  ∃ σ : Perm X, (∀ x, T x (σ x)) ∧ ∀ x y, σ.SameCycle x y

/-- `T` is invariant under `M`, its arcs go from layer `i` to layer `ρ i`, the layers are the orbits
of `M`, every vertex has an outgoing arc, and every layer can be reached from every other. -/
structure Weak (M : Type*) {X Y : Type*} [Group M] [MulAction M X] (T : X → X → Prop) (l : X → Y)
    (ρ : Y → Y) : Prop where
  inv : ∀ (a : M) x y, T x y → T (a • x) (a • y)
  fib : ∀ x y, l x = l y ↔ ∃ a : M, a • x = y
  step : ∀ x y, T x y → l y = ρ (l x)
  out : ∀ x, ∃ y, T x y
  trans : ∀ x y, ∃ n : ℕ, ρ^[n] (l x) = l y

section weak
variable {M X Y : Type*} [Group M] [MulAction M X] {T : X → X → Prop} {l : X → Y} {ρ : Y → Y}

lemma Weak.reach_smul (H : Weak M T l ρ) (a : M) {x y : X} (h : ReflTransGen T x y) :
    ReflTransGen T (a • x) (a • y) := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail (H.inv a _ _ h2)

lemma Weak.walk (H : Weak M T l ρ) (x : X) (n : ℕ) : ∃ y, ReflTransGen T x y ∧ l y = ρ^[n] (l x) := by
  induction n with
  | zero => exact ⟨x, .refl, rfl⟩
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := ih
    obtain ⟨z, hz⟩ := H.out y
    exact ⟨z, h1.tail hz, by rw [H.step _ _ hz, h2, Function.iterate_succ_apply']⟩

/-- From every vertex one can reach every orbit. -/
lemma Weak.meets (H : Weak M T l ρ) (x z : X) : ∃ a : M, ReflTransGen T x (a • z) := by
  obtain ⟨n, hn⟩ := H.trans x z
  obtain ⟨y, h1, h2⟩ := H.walk x n
  obtain ⟨a, rfl⟩ := (H.fib z y).1 (by rw [h2, hn])
  exact ⟨a, h1⟩

/-- Reachability is symmetric, by finiteness. -/
lemma Weak.symm [Finite X] (H : Weak M T l ρ) {x y : X} (h : ReflTransGen T x y) :
    ReflTransGen T y x := by
  obtain ⟨a, ha⟩ := H.meets y x
  have hsub : {z | ReflTransGen T (a • x) z} ⊆ {z | ReflTransGen T x z} :=
    fun z hz => (h.trans ha).trans hz
  have hcard : {z | ReflTransGen T x z}.ncard ≤ {z | ReflTransGen T (a • x) z}.ncard := by
    rw [← Set.ncard_image_of_injective _ (MulAction.injective a)]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro _ ⟨z, hz, rfl⟩
    exact H.reach_smul a hz
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  have : x ∈ {z | ReflTransGen T (a • x) z} := by rw [heq]; exact ReflTransGen.refl
  exact ha.trans this

/-- A proper subgroup of a finite p-group lies in the kernel of a nonzero map to `ZMod p`. -/
lemma exists_hom [Finite M] {p : ℕ} [hp : Fact p.Prime] (hM : IsPGroup p M) (K : Subgroup M)
    (hK : K ≠ ⊤) : ∃ φ : Additive M →+ ZMod p, φ ≠ 0 ∧ ∀ k ∈ K, φ (.ofMul k) = 0 := by
  have := hM.isNilpotent
  obtain ⟨H, hH, hKH⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  have : H.Normal := Subgroup.NormalizerCondition.normal_of_coatom H Group.normalizerCondition_of_isNilpotent hH
  have hc : Nat.card (M ⧸ H) = p := by
    rw [← Subgroup.index_eq_card]; exact hM.isCoatom_iff_index_eq_prime.1 hH
  have hcy : IsCyclic (M ⧸ H) := isCyclic_of_prime_card hc
  let e : Multiplicative (ZMod (Nat.card (M ⧸ H))) ≃* M ⧸ H := zmodCyclicMulEquiv hcy
  subst hc
  let ψ : M →* Multiplicative (ZMod (Nat.card (M ⧸ H))) :=
    e.symm.toMonoidHom.comp (QuotientGroup.mk' H)
  refine ⟨MonoidHom.toAdditiveLeft ψ, ?_, ?_⟩
  · intro h
    apply hH.1
    rw [eq_top_iff]
    intro m _
    have h1 : MonoidHom.toAdditiveLeft ψ (.ofMul m) = 0 := by rw [h]; rfl
    have h2 : ψ m = 1 := h1
    have h3 : (QuotientGroup.mk' H m) = 1 := by simpa [ψ] using h2
    simpa using h3
  · intro k hk
    have h3 : (QuotientGroup.mk' H k) = 1 := by simpa using hKH hk
    have : ψ k = 1 := by simp only [ψ, MonoidHom.comp_apply, h3, map_one]
    exact this

/-- If not everything is reachable, there is a nonconstant potential. -/
lemma Weak.potential [Finite X] [Finite M] {p : ℕ} [hp : Fact p.Prime] (hM : IsPGroup p M)
    (H : Weak M T l ρ) (hn : ¬ ∀ x y, ReflTransGen T x y) :
    ∃ φ : Additive M →+ ZMod p, ∃ h : X → ZMod p, φ ≠ 0 ∧
      (∀ (a : M) x, h (a • x) = φ (.ofMul a) + h x) ∧ ∀ x y, T x y → h y = h x := by
  push Not at hn
  obtain ⟨u, v, huv⟩ := hn
  let K : Subgroup M :=
    { carrier := {a | ReflTransGen T u (a • u)}
      one_mem' := by simp only [Set.mem_ofPred_eq, one_smul]; exact .refl
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [mul_smul]; exact ha.trans (H.reach_smul a hb)
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := H.reach_smul a⁻¹ (H.symm ha)
        rwa [inv_smul_smul] at this }
  have hK : K ≠ ⊤ := by
    intro h
    obtain ⟨a, ha⟩ := H.meets u v
    have h1 : a⁻¹ ∈ K := h ▸ Subgroup.mem_top _
    have h2 := H.reach_smul a⁻¹ ha
    rw [inv_smul_smul] at h2
    exact huv (ReflTransGen.trans h1 h2)
  obtain ⟨φ, h0, hφ⟩ := exists_hom hM K hK
  have key : ∀ y, ∃ a : M, ReflTransGen T (a • u) y := by
    intro y
    obtain ⟨a, ha⟩ := H.meets u y
    exact ⟨a⁻¹, by simpa using H.reach_smul a⁻¹ ha⟩
  choose c hc using key
  have huniq : ∀ a y, ReflTransGen T (a • u) y → φ (.ofMul (c y)) = φ (.ofMul a) := by
    intro a y hy
    have h1 := H.reach_smul a⁻¹ (hy.trans (H.symm (hc y)))
    rw [inv_smul_smul, ← mul_smul] at h1
    have h2 := hφ (a⁻¹ * c y) h1
    rw [ofMul_mul, ofMul_inv, map_add, map_neg] at h2
    linear_combination h2
  refine ⟨φ, fun y => φ (.ofMul (c y)), h0, ?_, ?_⟩
  · intro a x
    have := huniq (a * c x) (a • x) (by rw [mul_smul]; exact H.reach_smul a (hc x))
    simp only [this, ofMul_mul, map_add]
  · intro x y hxy
    exact huniq _ _ ((hc x).tail hxy)

end weak

/-- The full setting: the action is free and `T` is strongly connected. -/
structure Layered (M : Type*) {X Y : Type*} [Group M] [MulAction M X] (T : X → X → Prop) (l : X → Y)
    (ρ : Y → Y) : Prop where
  inv : ∀ (a : M) x y, T x y → T (a • x) (a • y)
  fib : ∀ x y, l x = l y ↔ ∃ a : M, a • x = y
  step : ∀ x y, T x y → l y = ρ (l x)
  out : ∀ x, ∃ y, T x y
  surj : Function.Surjective l
  conn : ∀ x y, ReflTransGen T x y
  free : ∀ (a : M) (x : X), a • x = x → a = 1

lemma Layered.weak {M X Y : Type*} [Group M] [MulAction M X] {T : X → X → Prop} {l : X → Y}
    {ρ : Y → Y} (H : Layered M T l ρ) : Weak M T l ρ where
  inv := H.inv
  fib := H.fib
  step := H.step
  out := H.out
  trans := by
    intro x y
    induction H.conn x y with
    | refl => exact ⟨0, rfl⟩
    | tail _ h ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn, H.step _ _ h]⟩

/-- Every vertex has an incoming arc. -/
lemma Layered.into {M X Y : Type*} [Group M] [MulAction M X] {T : X → X → Prop} {l : X → Y}
    {ρ : Y → Y} (H : Layered M T l ρ) (y : X) : ∃ x, T x y := by
  obtain ⟨z, hz⟩ := H.out y
  rcases (H.conn z y).cases_tail with h | ⟨w, _, h⟩
  · exact ⟨y, h ▸ hz⟩
  · exact ⟨w, h⟩

/-- If every vertex has only one outgoing arc, the arcs form the Hamilton cycle. -/
lemma Layered.cyc_of_unique {M X Y : Type*} [Group M] [MulAction M X] [Finite X]
    {T : X → X → Prop} {l : X → Y} {ρ : Y → Y} (H : Layered M T l ρ)
    (hu : ∀ x y y', T x y → T x y' → y = y') : Cyc T := by
  choose f hf using H.out
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := H.into y
    exact ⟨x, hu x _ _ (hf x) hx⟩
  let σ : Perm X := Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hs)
  refine ⟨σ, hf, fun x y => ?_⟩
  induction H.conn x y with
  | refl => exact .refl _ _
  | @tail b c _ h ih =>
    have : c = σ b := hu b _ _ h (hf b)
    rw [this, Perm.sameCycle_apply_right]; exact ih

universe u v

theorem Layered.cyc_aux {p : ℕ} [hp : Fact p.Prime] {X : Type u} [Finite X] (n : ℕ) :
    ∀ (M : Type v) [Group M] [Finite M] [MulAction M X] (Y : Type u) [Finite Y]
      (T : X → X → Prop) (l : X → Y) (ρ : Y → Y), IsPGroup p M → Layered M T l ρ →
      Nat.card M + Nat.card {e : X × X // T e.1 e.2} = n → Cyc T := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ _ _ Y _ T l ρ hM H hn
  by_cases hu : ∀ x y y', T x y → T x y' → y = y'
  · exact H.cyc_of_unique hu
  push Not at hu
  obtain ⟨x₀, y₁, y₂, h1, h2, h12⟩ := hu
  -- remove the orbit of the arc from `x₀` to `t`
  let R : X → X → X → Prop := fun t x y => T x y ∧ ¬ ∃ a : M, x = a • x₀ ∧ y = a • t
  have hRinv : ∀ t (a : M) x y, R t x y → R t (a • x) (a • y) := by
    rintro t a x y ⟨h, h'⟩
    refine ⟨H.inv a _ _ h, ?_⟩
    rintro ⟨b, hb1, hb2⟩
    exact h' ⟨a⁻¹ * b, by rw [mul_smul, ← hb1, inv_smul_smul],
      by rw [mul_smul, ← hb2, inv_smul_smul]⟩
  have hinj : ∀ a b : M, a • x₀ = b • x₀ → a = b := by
    intro a b h
    have := H.free (b⁻¹ * a) x₀ (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  have hRout : ∀ t x, ∃ y, R t x y := by
    intro t x
    by_cases hx : ∃ a : M, x = a • x₀
    · obtain ⟨a, rfl⟩ := hx
      have : ∃ y, T x₀ y ∧ y ≠ t := by
        by_cases h : y₁ = t
        · exact ⟨y₂, h2, fun h' => h12 (h.trans h'.symm)⟩
        · exact ⟨y₁, h1, h⟩
      obtain ⟨y, hy, hne⟩ := this
      refine ⟨a • y, H.inv a _ _ hy, ?_⟩
      rintro ⟨b, hb1, hb2⟩
      have := hinj a b hb1
      subst this
      exact hne (MulAction.injective a hb2)
    · obtain ⟨y, hy⟩ := H.out x
      exact ⟨y, hy, fun ⟨a, ha, _⟩ => hx ⟨a, ha⟩⟩
  have hRW : ∀ t, Weak M (R t) l ρ := fun t =>
    ⟨hRinv t, H.fib, fun x y h => H.step x y h.1, hRout t, H.weak.trans⟩
  by_cases hdel : ∃ t, T x₀ t ∧ ∀ x y, ReflTransGen (R t) x y
  · obtain ⟨t, ht, hconn⟩ := hdel
    have hL : Layered M (R t) l ρ :=
      ⟨hRinv t, H.fib, fun x y h => H.step x y h.1, hRout t, H.surj, hconn, H.free⟩
    have hlt : Nat.card {e : X × X // R t e.1 e.2} < Nat.card {e : X × X // T e.1 e.2} := by
      have : {e : X × X | R t e.1 e.2} ⊂ {e : X × X | T e.1 e.2} := by
        refine ⟨fun e he => he.1, fun h => ?_⟩
        have : (x₀, t) ∈ {e : X × X | R t e.1 e.2} := h ht
        exact this.2 ⟨1, by simp, by simp⟩
      exact Set.ncard_lt_ncard this (Set.toFinite _)
    obtain ⟨σ, hσ, hs⟩ := ih _ (by omega) M Y (R t) l ρ hM hL rfl
    exact ⟨σ, fun x => (hσ x).1, hs⟩
  push Not at hdel
  -- the potentials
  have hpot : ∀ t, ∃ φ : Additive M →+ ZMod p, ∃ h : X → ZMod p, T x₀ t →
      ((∀ (a : M) x, h (a • x) = φ (.ofMul a) + h x) ∧ (∀ x y, R t x y → h y = h x) ∧
        h t = h x₀ + 1) := by
    intro t
    by_cases ht : T x₀ t
    swap
    · exact ⟨0, 0, fun h => absurd h ht⟩
    obtain ⟨u, v, huv⟩ := hdel t ht
    obtain ⟨φ, h, h0, heq, hR⟩ := (hRW t).potential hM (fun h => huv (h u v))
    have he : h t - h x₀ ≠ 0 := by
      intro he
      have hconst : ∀ x y, T x y → h y = h x := by
        intro x y hxy
        by_cases hr : R t x y
        · exact hR x y hr
        · have : ∃ a : M, x = a • x₀ ∧ y = a • t := by
            by_contra hc; exact hr ⟨hxy, hc⟩
          obtain ⟨a, rfl, rfl⟩ := this
          rw [heq, heq]; linear_combination he
      have hall : ∀ x y, h y = h x := by
        intro x y
        induction H.conn x y with
        | refl => rfl
        | tail _ h2 ih => rw [hconst _ _ h2, ih]
      apply h0
      ext a
      have := heq a x₀
      rw [hall x₀ (a • x₀)] at this
      simpa using this
    refine ⟨(AddMonoidHom.mulLeft (h t - h x₀)⁻¹).comp φ, fun x => (h t - h x₀)⁻¹ * h x, fun _ => ⟨?_, ?_, ?_⟩⟩
    · intro a x
      simp only [heq, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]; ring
    · intro x y hxy
      simp only [hR x y hxy]
    · field_simp; ring
  choose φ h hφ using hpot
  have := Fintype.ofFinite X
  let F : Finset X := Finset.univ.filter (T x₀)
  have hF : ∀ t, t ∈ F ↔ T x₀ t := fun t => by simp [F]
  let ψ : Additive M →+ ZMod p := ∑ t ∈ F, φ t
  let g : X → ZMod p := fun x => ∑ t ∈ F, h t x
  have hg : ∀ (a : M) x, g (a • x) = ψ (.ofMul a) + g x := by
    intro a x
    simp only [g, ψ, AddMonoidHom.finsetSum_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => (hφ t ((hF t).1 ht)).1 a x
  have hstep : ∀ x y, T x y → g y = g x + if l x = l x₀ then 1 else 0 := by
    intro x y hxy
    by_cases hx : l x = l x₀
    · rw [ite_eq_left hx]
      obtain ⟨a, rfl⟩ := (H.fib x₀ x).1 hx.symm
      have ht₀ : T x₀ (a⁻¹ • y) := by simpa using H.inv a⁻¹ _ _ hxy
      have hy : a • a⁻¹ • y = y := smul_inv_smul a y
      set t₀ := a⁻¹ • y with ht0
      have : ∀ t ∈ F, h t y = h t (a • x₀) + if t = t₀ then 1 else 0 := by
        intro t ht
        obtain ⟨e1, e2, e3⟩ := hφ t ((hF t).1 ht)
        by_cases htt : t = t₀
        · rw [ite_eq_left htt]
          have e4 := e1 a t
          rw [htt, hy] at e4
          rw [htt] at e3
          have e5 := e1 a x₀
          rw [htt] at e5
          rw [htt, e4, e5, e3]; ring
        · rw [ite_eq_right htt, add_zero]
          refine e2 _ _ ⟨hxy, ?_⟩
          rintro ⟨b, hb1, hb2⟩
          have := hinj a b hb1
          subst this
          apply htt
          rw [ht0, hb2, inv_smul_smul]
      simp only [g]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' F t₀,
        ite_eq_left ((hF _).2 ht₀)]
    · rw [ite_eq_right hx, add_zero]
      refine Finset.sum_congr rfl fun t ht => (hφ t ((hF t).1 ht)).2.1 _ _ ⟨hxy, ?_⟩
      rintro ⟨a, ha, _⟩
      exact hx ((H.fib x₀ x).2 ⟨a, ha.symm⟩).symm
  -- the sum of the potentials is not constant on orbits
  have hψ : ψ ≠ 0 := by
    intro h0
    have hgl : ∀ x y, l x = l y → g x = g y := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := (H.fib x y).1 hxy
      rw [hg, h0]; simp
    choose s hs using H.surj
    have hρs : Function.Surjective ρ := by
      intro j
      obtain ⟨x, hx⟩ := H.into (s j)
      exact ⟨l x, by rw [← H.step _ _ hx, hs]⟩
    have hρ : Function.Bijective ρ := Finite.surjective_iff_bijective.1 hρs
    have := Fintype.ofFinite Y
    have e1 : ∀ j, g (s (ρ j)) = g (s j) + if j = l x₀ then 1 else 0 := by
      intro j
      obtain ⟨y, hy⟩ := H.out (s j)
      rw [← hs j, ← H.step _ _ hy, hs j, hgl (s (l y)) y (hs _), hstep _ _ hy, hs]
    have e2 : ∑ j, g (s (ρ j)) = ∑ j, g (s j) :=
      Function.Bijective.sum_comp hρ (fun j => g (s j))
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_add_distrib, Finset.sum_ite_eq'] at e2
    simp at e2
  obtain ⟨b, hb⟩ : ∃ b : M, ψ (.ofMul b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hψ (by ext a; exact hc a)
  -- go down to the kernel
  let N : Subgroup M :=
    { carrier := {a | ψ (.ofMul a) = 0}
      one_mem' := by simp
      mul_mem' := by
        intro a c ha hc
        simp only [Set.mem_ofPred_eq] at ha hc ⊢
        rw [ofMul_mul, map_add, ha, hc, add_zero]
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [ofMul_inv, map_neg, ha, neg_zero] }
  have hNlt : Nat.card N < Nat.card M := by
    have : (N : Set M) ⊂ Set.univ := by
      refine ⟨Set.subset_univ _, fun hc => hb (hc (Set.mem_univ b))⟩
    have := Set.ncard_lt_ncard this (Set.toFinite _)
    rwa [Set.ncard_univ] at this
  have hL : Layered N T (fun x => (l x, g x)) (Y := Y × ZMod p)
      (fun q => (ρ q.1, q.2 + if q.1 = l x₀ then 1 else 0)) := by
    refine ⟨fun a x y hxy => H.inv a x y hxy, ?_, ?_, H.out, ?_, H.conn, ?_⟩
    · intro x y
      constructor
      · intro hxy
        obtain ⟨h3, h4⟩ := Prod.mk.inj hxy
        obtain ⟨a, rfl⟩ := (H.fib x y).1 h3
        rw [hg] at h4
        exact ⟨⟨a, show ψ (.ofMul a) = 0 by simpa using h4.symm⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        have h4 : ψ (.ofMul (a : M)) = 0 := a.2
        have h5 : g ((a : M) • x) = g x := by rw [hg, h4, zero_add]
        exact Prod.ext ((H.fib x _).2 ⟨a, rfl⟩) h5.symm
    · intro x y hxy
      exact Prod.ext (H.step x y hxy) (hstep x y hxy)
    · rintro ⟨j, c⟩
      obtain ⟨x, rfl⟩ := H.surj j
      refine ⟨(b ^ ((c - g x) / ψ (.ofMul b)).val) • x, Prod.ext ((H.fib x _).2 ⟨_, rfl⟩).symm ?_⟩
      simp only
      rw [hg, ofMul_pow, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      field_simp; ring
    · intro a x hx
      exact Subtype.ext (H.free a x hx)
  exact ih _ (by omega) N (Y × ZMod p) T _ _ (hM.to_subgroup N) hL rfl

/-- **Layer lemma.** A strongly connected layered digraph with a free action of a finite p-group,
whose orbits are the layers, has a directed Hamilton cycle. -/
theorem Layered.cyc {p : ℕ} [Fact p.Prime] {X : Type u} {Y : Type u} {M : Type v} [Finite X]
    [Finite Y] [Group M] [Finite M] [MulAction M X] {T : X → X → Prop} {l : X → Y} {ρ : Y → Y}
    (hM : IsPGroup p M) (H : Layered M T l ρ) : Cyc T :=
  Layered.cyc_aux _ M Y T l ρ hM H rfl

end NormalCayley
