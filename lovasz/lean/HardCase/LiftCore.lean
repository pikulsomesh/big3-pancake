import NormalCayley.Layers
import NormalCayley.Abelian
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Tools for `lovasz/QUOTIENT_LIFTS.md`: Hamilton cycles as permutations with one orbit, layers of
a graph along a Hamilton cycle of a quotient, and the merging argument of Theorem 1. -/

open Relation Equiv
open NormalCayley (Cyc)

namespace HardCase.Lift

universe u

/-- `X` has a Hamilton cycle. -/
def HasCycle {V : Type*} (X : SimpleGraph V) : Prop :=
  ∃ _ : DecidableEq V, ∃ a, ∃ p : X.Walk a a, p.IsHamiltonianCycle

/-- A permutation along edges with one orbit is a Hamilton cycle. -/
lemma hasCycle_of_cyc {V : Type*} [Fintype V] {X : SimpleGraph V} {T : V → V → Prop}
    (hT : ∀ x y, T x y → X.Adj x y) (h3 : 3 ≤ Fintype.card V) (h : Cyc T) : HasCycle X := by
  classical
  obtain ⟨σ, h1, h2⟩ := h
  have key : X.IsHamiltonian := by
    rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3]
    obtain ⟨o⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hadj : ∀ x, X.Adj x (σ x) := fun x => hT _ _ (h1 x)
    have hmove : ∀ x, σ x ≠ x := fun x => (hadj x).ne'
    have hcyc : σ.IsCycle := ⟨o, hmove o, fun y _ => h2 o y⟩
    have hord : orderOf σ = Fintype.card V := by
      rw [hcyc.orderOf]
      have : σ.support = Finset.univ := by
        ext x; simp [hmove x]
      rw [this, Finset.card_univ]
    have hinj : ∀ i j : ℕ, i < Fintype.card V → j < Fintype.card V → (σ ^ i) o = (σ ^ j) o →
        i = j := by
      intro i j hi hj hij
      have : σ ^ i = σ ^ j := by
        ext x
        obtain ⟨n, rfl⟩ := h2 o x
        rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast, ← zpow_natCast,
          zpow_mul_comm, zpow_mul_comm σ j, Perm.mul_apply, Perm.mul_apply, zpow_natCast,
          zpow_natCast, hij]
      exact pow_injOn_Iio_orderOf (by simpa [hord] using hi) (by simpa [hord] using hj) this
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
    rw [hm] at hinj hord ⊢
    have hsucc : ∀ i : Fin (m + 2), (σ ^ ((i + 1 : Fin (m + 2)) : ℕ)) o = σ ((σ ^ (i : ℕ)) o) := by
      intro i
      have := pow_mod_orderOf σ (i + 1)
      rw [hord] at this
      rw [← Perm.mul_apply, ← pow_succ', Fin.val_add, Fin.val_one, this]
    refine ⟨⟨⟨fun i => (σ ^ (i : ℕ)) o, ?_⟩, fun i j hij => Fin.ext (hinj _ _ i.2 j.2 hij)⟩⟩
    intro i j hij
    rw [SimpleGraph.cycleGraph_adj] at hij
    rcases hij with h | h
    · obtain rfl : i = j + 1 := by rw [← h]; abel
      simp only [hsucc]; exact (hadj _).symm
    · obtain rfl : j = i + 1 := by rw [← h]; abel
      simp only [hsucc]; exact hadj _
  exact ⟨inferInstance, key (by omega)⟩

/-- A Hamilton cycle gives a permutation along edges with one orbit. -/
lemma cyc_of_hasCycle {V : Type*} [Finite V] {X : SimpleGraph V} (h3 : 3 ≤ Nat.card V)
    (h : HasCycle X) : ∃ ρ : Perm V, (∀ x, X.Adj x (ρ x)) ∧ ∀ x y, ρ.SameCycle x y := by
  have := Fintype.ofFinite V
  obtain ⟨_, a, p, hp⟩ := h
  rw [Nat.card_eq_fintype_card] at h3
  have key : X.IsHamiltonian := fun _ => ⟨a, p, hp⟩
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3] at key
  obtain ⟨f⟩ := key
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨f.injective, by simp⟩
  revert f
  rw [hm]
  intro f hb
  let e := Equiv.ofBijective f hb
  refine ⟨(e.symm.trans (Equiv.addRight 1)).trans e, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective x
    have : (SimpleGraph.cycleGraph (m + 2)).Adj i (i + 1) := by
      rw [SimpleGraph.cycleGraph_adj]; right; abel
    simpa [e] using f.toHom.map_adj this
  · set σ : Perm V := (e.symm.trans (Equiv.addRight 1)).trans e with hσ
    have step : ∀ i, σ (e i) = e (i + 1) := fun i => by simp [hσ]
    have all : ∀ i, σ.SameCycle (e 0) (e i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact .refl _ _
      | succ i ih =>
        rw [← Fin.coeSucc_eq_succ, ← step]
        exact Perm.sameCycle_apply_right.2 ih
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    exact (all i).symm.trans (all j)

/-- The graph on the classes of `l : V → Y`: two different classes are joined when `X` has an edge
between them. -/
def classGraph {V Y : Type*} (X : SimpleGraph V) (l : V → Y) : SimpleGraph Y where
  Adj p q := p ≠ q ∧ ∃ x y, l x = p ∧ l y = q ∧ X.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨_, x, y, hx, hy, h⟩ := h; exact ⟨y, x, hy, hx, h.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A cyclic order of the classes along edges. -/
lemma exists_order {V Y : Type*} [Finite V] [Finite Y] {X : SimpleGraph V} {l : V → Y}
    (hX : X.Connected) (h3 : 3 ≤ Nat.card V) (hl : Function.Surjective l)
    (h : 3 ≤ Nat.card Y → HasCycle (classGraph X l)) :
    ∃ ρ : Perm Y, (∀ y, ∃ x x', l x = y ∧ l x' = ρ y ∧ X.Adj x x') ∧ ∀ x y, ρ.SameCycle x y := by
  classical
  by_cases hY : 3 ≤ Nat.card Y
  · obtain ⟨ρ, h1, h2⟩ := cyc_of_hasCycle hY (h hY)
    refine ⟨ρ, fun y => ?_, h2⟩
    obtain ⟨_, x, x', a, b, c⟩ := h1 y
    exact ⟨x, x', a, b, c⟩
  obtain ⟨o⟩ := hX.nonempty
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  by_cases h1 : ∀ y, y = l o
  · refine ⟨1, fun y => ?_, fun x y => by rw [h1 x, h1 y]⟩
    obtain ⟨x, hx⟩ := hX.preconnected.exists_adj_of_nontrivial o
    exact ⟨o, x, (h1 y).symm, (h1 _).trans (h1 _).symm, hx⟩
  push Not at h1
  obtain ⟨q, hq⟩ := h1
  obtain ⟨z, rfl⟩ := hl q
  have two : ∀ y, y = l o ∨ y = l z := by
    intro y
    by_contra hy
    push Not at hy
    have := Fintype.ofFinite Y
    have h5 : ({y, l o, l z} : Finset Y).card = 3 := by
      rw [Finset.card_eq_three]; exact ⟨_, _, _, hy.1, hy.2, hq.symm, rfl⟩
    have := Finset.card_le_univ ({y, l o, l z} : Finset Y)
    rw [h5, ← Nat.card_eq_fintype_card] at this
    exact hY this
  obtain ⟨w⟩ := hX.preconnected o z
  obtain ⟨d, _, hd1, hd2⟩ := w.exists_boundary_dart {x | l x = l o} rfl hq
  have hd2' : l d.snd = l z := (two _).resolve_left hd2
  have hd1' : l d.fst = l o := hd1
  refine ⟨swap (l o) (l z), fun y => ?_, fun x y => ?_⟩
  · rcases two y with rfl | rfl
    · exact ⟨d.fst, d.snd, hd1', by rw [swap_apply_left, hd2'], d.adj⟩
    · exact ⟨d.snd, d.fst, hd2', by rw [swap_apply_right, hd1'], d.adj.symm⟩
  · have e : (swap (l o) (l z)).SameCycle (l o) (l z) := ⟨1, by simp⟩
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl
    exacts [.refl _ _, e, e.symm, .refl _ _]

section merge
variable {V : Type*} [Finite V] {R : V → V → Prop}

lemma sameCycle_of_step {f g : Perm V} (h : ∀ x, g.SameCycle x (f x)) {x y : V}
    (hxy : f.SameCycle x y) : g.SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (ih ⟨n, by simp⟩).trans (h _)

/-- **Merging.** If the arcs of `R` form disjoint complete bipartite blocks whose union is connected,
and some permutation follows `R`, then some permutation with one orbit follows `R`. -/
lemma merge (hbi : ∀ x x' y y', R x y → R x' y → R x y' → R x' y')
    (hconn : ∀ x y, EqvGen R x y) (σ₀ : Perm V) (h0 : ∀ x, R x (σ₀ x)) : Cyc R := by
  classical
  have : Nonempty {σ : Perm V // ∀ x, R x (σ x)} := ⟨⟨σ₀, h0⟩⟩
  obtain ⟨⟨σ, hσ⟩, hmax⟩ := Finite.exists_max
    fun σ : {σ : Perm V // ∀ x, R x (σ x)} => {q : V × V | σ.1.SameCycle q.1 q.2}.ncard
  have key : ∀ x z, R x z → σ.SameCycle x z := by
    intro x z hxz
    obtain ⟨w, rfl⟩ := σ.surjective z
    refine Perm.sameCycle_apply_right.2 ?_
    by_contra hne
    set g := σ * swap x w with hg
    have gx : g x = σ w := by simp [hg]
    have gw : g w = σ x := by simp [hg]
    have go : ∀ y, y ≠ x → y ≠ w → g y = σ y := fun y h1 h2 => by
      simp [hg, swap_apply_of_ne_of_ne h1 h2]
    have hgR : ∀ y, R y (g y) := by
      intro y
      by_cases h1 : y = x
      · rw [h1, gx]; exact hxz
      by_cases h2 : y = w
      · rw [h2, gw]; exact hbi _ _ _ _ hxz (hσ w) (hσ x)
      rw [go y h1 h2]; exact hσ y
    have hxw : g.SameCycle x w :=
      NormalCayley.sameCycle_mul_swap σ x w hne w (Or.inr (.refl _ _))
    have hstep : ∀ y, g.SameCycle y (σ y) := by
      intro y
      by_cases h1 : y = x
      · rw [h1, ← gw]; exact Perm.sameCycle_apply_right.2 hxw
      by_cases h2 : y = w
      · rw [h2, ← gx]; exact Perm.sameCycle_apply_right.2 hxw.symm
      rw [← go y h1 h2]; exact Perm.sameCycle_apply_right.2 (.refl _ _)
    have hlt : {q : V × V | σ.SameCycle q.1 q.2} ⊂ {q : V × V | g.SameCycle q.1 q.2} := by
      refine ⟨fun q hq => sameCycle_of_step hstep hq, fun hsub => hne ?_⟩
      exact hsub (show (x, w) ∈ {q : V × V | g.SameCycle q.1 q.2} from hxw)
    exact absurd (hmax ⟨g, hgR⟩) (not_le.2 (Set.ncard_lt_ncard hlt (Set.toFinite _)))
  refine ⟨σ, hσ, fun x y => ?_⟩
  induction hconn x y with
  | rel _ _ h => exact key _ _ h
  | refl _ => exact .refl _ _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

/-- Hall's theorem for a relation in which the two ends of every arc have equal degree. -/
lemma exists_perm (hout : ∀ x, ∃ y, R x y)
    (hdeg : ∀ x y, R x y → {z | R x z}.ncard = {z | R z y}.ncard) :
    ∃ σ : Perm V, ∀ x, R x (σ x) := by
  classical
  have := Fintype.ofFinite V
  let t : V → Finset V := fun x => Finset.univ.filter (R x)
  have hall : ∀ A : Finset V, A.card ≤ (A.biUnion t).card := by
    intro A
    have hd : ∀ x, 0 < (t x).card := fun x => by
      obtain ⟨y, hy⟩ := hout x
      exact Finset.card_pos.2 ⟨y, by simpa [t] using hy⟩
    have he : ∀ x y, R x y → (t x).card = (Finset.univ.filter fun z => R z y).card := by
      intro x y h
      have := hdeg x y h
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
      simpa [t] using this
    have h1 : (A.card : ℚ) = ∑ x ∈ A, ∑ y ∈ A.biUnion t,
        if R x y then ((Finset.univ.filter fun z => R z y).card : ℚ)⁻¹ else 0 := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_filter]
      have : (A.biUnion t).filter (R x) = t x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_biUnion, t, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨⟨x, hx, h⟩, h⟩⟩
      rw [this, Finset.sum_congr rfl fun y hy => by
        rw [← he x y (by simpa [t] using hy)]]
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast (hd x).ne')]
      simp
    have h2 : (A.card : ℚ) ≤ (A.biUnion t).card := by
      rw [h1, Finset.sum_comm, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hle : (A.filter fun x => R x y).card ≤ (Finset.univ.filter fun z => R z y).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have : (0 : ℚ) ≤ ((Finset.univ.filter fun z => R z y).card : ℚ)⁻¹ := by positivity
      calc _ ≤ ((Finset.univ.filter fun z => R z y).card : ℚ) *
            ((Finset.univ.filter fun z => R z y).card : ℚ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) this
        _ ≤ _ := by simpa using mul_inv_le_one
    exact_mod_cast h2
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun x => by
    simpa [t] using hft x⟩

end merge

section blocks
variable {V Y M : Type*} [Finite V] [Group M] [MulAction M V] [Finite M]

open MulAction

omit [Finite V] [Finite M] in
lemma ncard_orbit_stab (x y : V) :
    {z | ∃ k ∈ stabilizer M x, k • y = z}.ncard *
      Nat.card (stabilizer M y ⊓ stabilizer M x : Subgroup M) = Nat.card (stabilizer M x) := by
  have h1 := MulAction.index_stabilizer (stabilizer M x) y
  have h2 : stabilizer (stabilizer M x) y = (stabilizer M y).subgroupOf (stabilizer M x) := by
    ext k; simp [Subgroup.smul_def]
  have h3 : {z | ∃ k ∈ stabilizer M x, k • y = z} = orbit (stabilizer M x) y := by
    ext z
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, k.2, rfl⟩
  rw [h3, ← h1, h2]
  change (stabilizer M y).relIndex (stabilizer M x) * _ = _
  exact Subgroup.relIndex_mul_card _ _

/-- The argument of **Theorem 1**: `M` preserves the graph, its orbits are the layers, its point
stabilisers are normal, equal in size and generate `M`. -/
theorem cyc_of_normal_stabilizers {X : SimpleGraph V} {l : V → Y} {ρ : Perm Y}
    (hadj : ∀ (m : M) x y, X.Adj x y → X.Adj (m • x) (m • y))
    (fib : ∀ x y, l x = l y ↔ ∃ m : M, m • x = y)
    (hρ : ∀ y, ∃ x x', l x = y ∧ l x' = ρ y ∧ X.Adj x x')
    (hone : ∀ x y, ρ.SameCycle x y) [Finite Y]
    (hn : ∀ x : V, (stabilizer M x).Normal)
    (hc : ∀ x y : V, Nat.card (stabilizer M x) = Nat.card (stabilizer M y))
    (hgen : Subgroup.closure (⋃ x : V, (stabilizer M x : Set M)) = ⊤) : Cyc X.Adj := by
  choose a b ha hb hab using hρ
  let R : V → V → Prop := fun x y => ∃ m : M, m • a (l x) = x ∧ m • b (l x) = y
  have lsm : ∀ (m : M) x, l (m • x) = l x := fun m x => ((fib _ _).2 ⟨m, rfl⟩).symm
  have hRl : ∀ x y, R x y → l y = ρ (l x) := by
    rintro x y ⟨m, _, h⟩; rw [← h, lsm, hb]
  have hRa : ∀ x y, R x y → X.Adj x y := by
    rintro x y ⟨m, h1, h2⟩
    have := hadj m _ _ (hab (l x))
    rwa [h1, h2] at this
  have hinv : ∀ (m : M) x y, R x y → R (m • x) (m • y) := by
    rintro m x y ⟨k, h1, h2⟩
    exact ⟨m * k, by rw [lsm, mul_smul, h1], by rw [lsm, mul_smul, h2]⟩
  have hout : ∀ x, ∃ y, R x y := fun x => by
    obtain ⟨m, hm⟩ := (fib (a (l x)) x).1 (ha _)
    exact ⟨_, m, hm, rfl⟩
  have hsame : ∀ x x' y, R x y → R x' y → l x = l x' := fun x x' y h h' =>
    ρ.injective ((hRl _ _ h).symm.trans (hRl _ _ h'))
  -- out- and in-neighbours are orbits of stabilisers
  have hO : ∀ x y, R x y → {z | R x z} = {z | ∃ k ∈ stabilizer M x, k • y = z} := by
    intro x y hxy
    ext z
    constructor
    · rintro ⟨m, h1, h2⟩
      obtain ⟨k, h3, h4⟩ := hxy
      refine ⟨m * k⁻¹, ?_, by rw [← h4, mul_smul, inv_smul_smul, h2]⟩
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 h3.symm, h1]
    · rintro ⟨k, hk, rfl⟩
      have := hinv k _ _ hxy
      rwa [mem_stabilizer_iff.1 hk] at this
  have hI : ∀ x y, R x y → {z | R z y} = {z | ∃ k ∈ stabilizer M y, k • x = z} := by
    intro x y hxy
    ext z
    constructor
    · intro hz
      have e := hsame _ _ _ hxy hz
      obtain ⟨m, h1, h2⟩ := hz
      obtain ⟨k, h3, h4⟩ := hxy
      rw [← e] at h1 h2
      refine ⟨m * k⁻¹, ?_, ?_⟩
      · rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 h4.symm, h2]
      · rw [mul_smul, inv_smul_eq_iff.2 h3.symm, h1]
    · rintro ⟨k, hk, rfl⟩
      have := hinv k _ _ hxy
      rwa [mem_stabilizer_iff.1 hk] at this
  have hdeg : ∀ x y, R x y → {z | R x z}.ncard = {z | R z y}.ncard := by
    intro x y hxy
    rw [hO x y hxy, hI x y hxy]
    have h1 := ncard_orbit_stab (M := M) x y
    have h2 := ncard_orbit_stab (M := M) y x
    rw [inf_comm, ← hc x y, ← h1] at h2
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h2).symm
  have hbi : ∀ x x' y y', R x y → R x' y → R x y' → R x' y' := by
    intro x x' y y' h1 h2 h3
    have h2' : x' ∈ {z | R z y} := h2
    have h3' : y' ∈ {z | R x z} := h3
    rw [hI x y h1] at h2'
    rw [hO x y h1] at h3'
    obtain ⟨k, hk, rfl⟩ := h2'
    obtain ⟨k', hk', rfl⟩ := h3'
    have h4 := hinv (k * k') _ _ h1
    have e1 : (k * k') • x = k • x := by rw [mul_smul, mem_stabilizer_iff.1 hk']
    have e2 : (k * k') • y = k' • y := by
      have h5 := (hn y).conj_mem k hk k'⁻¹
      rw [inv_inv] at h5
      calc (k * k') • y = k' • (k'⁻¹ * k * k') • y := by
            rw [← mul_smul]; congr 1; group
        _ = _ := by rw [mem_stabilizer_iff.1 h5]
    rwa [e1, e2] at h4
  obtain ⟨σ₀, h0⟩ := exists_perm hout hdeg
  -- connectivity
  have hEinv : ∀ (m : M) x y, EqvGen R x y → EqvGen R (m • x) (m • y) := by
    intro m x y h
    induction h with
    | rel _ _ h => exact .rel _ _ (hinv m _ _ h)
    | refl _ => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h1 h2 => exact .trans _ _ _ h1 h2
  have hmeet : ∀ x z, ∃ x', l x' = l z ∧ EqvGen R x x' := by
    intro x z
    obtain ⟨n, hn⟩ := (hone (l x) (l z)).exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => exact ⟨x, rfl, .refl _⟩
    | succ n ih =>
      obtain ⟨x', h1, h2⟩ := ih
      obtain ⟨y, hy⟩ := hout x'
      exact ⟨y, by rw [hRl _ _ hy, h1, pow_succ', Perm.mul_apply], .trans _ _ _ h2 (.rel _ _ hy)⟩
  have hfix : ∀ (z : V) (k : M), k ∈ stabilizer M z → ∀ x, EqvGen R (k • x) x := by
    intro z k hk x
    obtain ⟨x', h1, h2⟩ := hmeet x z
    obtain ⟨m, rfl⟩ := (fib z x').1 h1.symm
    have h3 : k • m • z = m • z := by
      have h5 := (hn z).conj_mem k hk m⁻¹
      rw [inv_inv, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at h5
      exact h5
    have h4 := hEinv k _ _ h2
    rw [h3] at h4
    exact .trans _ _ _ h4 (.symm _ _ h2)
  have hall : ∀ (m : M) x, EqvGen R (m • x) x := by
    intro m
    have hm : m ∈ Subgroup.closure (⋃ x : V, (stabilizer M x : Set M)) := hgen ▸ Subgroup.mem_top m
    induction hm using Subgroup.closure_induction with
    | mem k hk =>
      obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hk
      exact hfix z k hz
    | one => intro x; rw [one_smul]; exact .refl _
    | mul g h _ _ h1 h2 => intro x; rw [mul_smul]; exact .trans _ _ _ (h1 _) (h2 x)
    | inv g _ h => intro x; have := h (g⁻¹ • x); rw [smul_inv_smul] at this; exact .symm _ _ this
  have hconn : ∀ x y, EqvGen R x y := by
    intro x y
    obtain ⟨x', h1, h2⟩ := hmeet x y
    obtain ⟨m, rfl⟩ := (fib x' y).1 h1
    exact .trans _ _ _ h2 (.symm _ _ (hall m x'))
  obtain ⟨σ, h1, h2⟩ := merge hbi hconn σ₀ h0
  exact ⟨σ, fun x => hRa _ _ (h1 x), h2⟩

end blocks

end HardCase.Lift
