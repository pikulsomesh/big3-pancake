import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm
import Peeling.Cosets
import Peeling.Symmetric

/-!
# Three starting sets on four points, checked by Lean's kernel, and the resulting families

The lists of numbers are Hamilton paths: from the identity, multiply by the generators with these
numbers.
-/

namespace Peeling

open Equiv SimpleGraph

/-- The vertices visited from `1` by the word `w`. -/
def visit {G : Type*} [Group G] (gens : List G) (w : List ℕ) : List G :=
  w.scanl (fun x i => x * gens.getD i 1) 1

/-- `w` is a Hamilton path from `1` to `v` through the elements satisfying `A`. -/
def Check {G : Type*} [Group G] (gens : List G) (A : G → Prop) (v : G) (w : List ℕ) : Prop :=
  (visit gens w).Nodup ∧ (visit gens w).IsChain (fun x y => x⁻¹ * y ∈ gens) ∧
    (visit gens w).head? = some 1 ∧ (visit gens w).getLast? = some v ∧ ∀ x, x ∈ visit gens w ↔ A x

instance {G : Type*} [Group G] [DecidableEq G] [Fintype G] (gens : List G) (A : G → Prop)
    [DecidablePred A] (v : G) (w : List ℕ) : Decidable (Check gens A v w) := by
  unfold Check; infer_instance

/-- Paths from `1` give paths from every vertex. -/
lemma from_one {G : Type*} [Group G] {S : Set G} {K : Subgroup G} {OK : G → G → Prop}
    (hmul : ∀ g u v, OK u v → OK (g * u) (g * v))
    (h : ∀ v ∈ K, OK 1 v → HamPath (Arc S) K 1 v) :
    ∀ u ∈ K, ∀ v ∈ K, OK u v → HamPath (Arc S) K u v := by
  intro u hu v hv ho
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := h (u⁻¹ * v) (K.mul_mem (K.inv_mem hu) hv)
    (by simpa using hmul u⁻¹ u v ho)
  refine ⟨l.map (u * ·), h1.map (mul_right_injective u), ?_, by simp [h3], by simp [h4], ?_⟩
  · refine (List.isChain_map _).2 (h2.imp fun x y hxy => ?_)
    simpa [Arc, mul_assoc] using hxy
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact K.mul_mem hu ((h5 a).1 ha)
    · intro hx; exact ⟨u⁻¹ * x, (h5 _).2 (K.mul_mem (K.inv_mem hu) hx), by simp⟩

/-- `(0 1), (1 2), (2 3)`. -/
def pathGens : List (Perm (Fin 4)) := [swap 0 1, swap 1 2, swap 2 3]

/-- `(0 1), (1 2 3)` and the inverse. -/
def mixedGens : List (Perm (Fin 4)) := [swap 0 1, swap 1 2 * swap 2 3, swap 2 3 * swap 1 2]

/-- `(0 1)(2 3), (0 1 2)` and the inverse. -/
def evenGens : List (Perm (Fin 4)) :=
  [swap 0 1 * swap 2 3, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1]

def pathWords : List (List ℕ) :=
  [[0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 0, 1, 2, 1, 0],
   [0, 1, 0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 1, 2],
   [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2],
   [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 0, 1, 2, 1, 0, 2],
   [0, 1, 0, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 2, 1],
   [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1],
   [0, 1, 0, 1, 0, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1, 2, 1],
   [0, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0, 1, 0, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2],
   [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 1],
   [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 1, 0, 1, 2, 1],
   [0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2],
   [0, 1, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 1, 2]]

def mixedWords : List (List ℕ) :=
  [[0, 1, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 0, 2, 2, 0],
   [0, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 2, 2, 0],
   [0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2],
   [0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1],
   [0, 2, 2, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 2, 0, 1, 1, 0],
   [1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2],
   [0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 0, 2, 2],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1],
   [0, 2, 0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0],
   [0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 2, 0, 2, 2, 0],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 2, 2],
   [0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 2, 2],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 0],
   [0, 1, 1, 0, 1, 1, 0, 2, 0, 1, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 2, 2],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 0, 1, 1],
   [0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0],
   [0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 2, 0, 2, 2, 0, 1, 0],
   [0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 2, 0, 1, 1],
   [0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 0, 2, 0, 2, 2, 0, 2, 2],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0],
   [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
   [0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 0, 1, 1, 0, 2, 2, 0, 2, 2, 0, 2, 2]]

def evenWords : List (List ℕ) :=
  [[0, 2, 2, 0, 2, 0, 2, 2, 0, 1, 0],
   [0, 2, 0, 1, 1, 0, 1, 0, 1, 1, 0],
   [1, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2],
   [0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 2],
   [0, 2, 2, 0, 2, 2, 0, 2, 0, 2, 2],
   [0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1],
   [0, 1, 1, 0, 1, 0, 1, 1, 0, 2, 0],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2],
   [0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1],
   [0, 1, 0, 2, 2, 0, 2, 0, 2, 2, 0],
   [0, 1, 1, 0, 2, 0, 1, 0, 2, 2, 0]]

set_option maxRecDepth 100000 in
lemma path_check : ∀ v : Perm (Fin 4), Perm.sign v = -1 →
    ∃ w ∈ pathWords, Check pathGens (fun _ => True) v w := by decide +kernel

set_option maxRecDepth 100000 in
lemma mixed_check : ∀ v : Perm (Fin 4), v ≠ 1 →
    ∃ w ∈ mixedWords, Check mixedGens (fun _ => True) v w := by decide +kernel

set_option maxRecDepth 100000 in
lemma even_check : ∀ v : Perm (Fin 4), Perm.sign v = 1 → v ≠ 1 →
    ∃ w ∈ evenWords, Check evenGens (fun x => Perm.sign x = 1) v w := by decide +kernel

theorem path_base : Laceable {g | g ∈ pathGens} Perm.sign (⊤ : Subgroup (Perm (Fin 4))) := by
  refine from_one (OK := fun u v => Perm.sign u ≠ Perm.sign v)
    (fun g u v h => by simpa using h) ?_
  intro v _ hv
  have : Perm.sign v = -1 := by rw [units_ne hv, map_one]
  obtain ⟨w, _, h1, h2, h3, h4, h5⟩ := path_check v this
  exact ⟨_, h1, h2, h3, h4, fun x => by simpa using h5 x⟩

theorem mixed_base : Connected {g | g ∈ mixedGens} (⊤ : Subgroup (Perm (Fin 4))) := by
  refine from_one (OK := fun u v => u ≠ v) (fun g u v h => by simpa using h) ?_
  intro v _ hv
  obtain ⟨w, _, h1, h2, h3, h4, h5⟩ := mixed_check v hv.symm
  exact ⟨_, h1, h2, h3, h4, fun x => by simpa using h5 x⟩

theorem even_base : Connected {g | g ∈ evenGens} (alternatingGroup (Fin 4)) := by
  refine from_one (OK := fun u v => u ≠ v) (fun g u v h => by simpa using h) ?_
  intro v hv hv1
  obtain ⟨w, _, h1, h2, h3, h4, h5⟩ := even_check v (Perm.mem_alternatingGroup.1 hv) hv1.symm
  exact ⟨_, h1, h2, h3, h4, fun x => (h5 x).trans Perm.mem_alternatingGroup.symm⟩

variable {n : ℕ} {S : Set (Perm (Fin n))}

lemma card_perm (hn : 4 ≤ n) : 3 ≤ Fintype.card (Perm (Fin n)) := by
  rw [Fintype.card_perm, Fintype.card_fin]
  exact (by decide : 3 ≤ Nat.factorial 4).trans (Nat.factorial_le hn)

/-- **Family 1.** `S` consists of odd permutations of `n ≥ 4` points, contains `(0 1), (1 2), (2 3)`,
and has for each `j ≥ 4` an element that moves `j` and fixes all larger points. Then its Cayley
graph on the symmetric group has a Hamilton cycle. -/
theorem symmetric_odd (hn : 4 ≤ n) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hodd : ∀ s ∈ S, Perm.sign s = -1)
    (hT : ∀ t ∈ pathGens, incl hn t ∈ S) (hS : Climbs S 4) : (mulCayley S).IsHamiltonian := by
  refine (symmetric_laceable hinv hodd (by norm_num) hn (T := {g | g ∈ pathGens}) hT path_base
    hS).isHamiltonian (card_perm hn) ?_
  have := hT (swap 0 1) (by simp [pathGens])
  exact ⟨_, this, hodd _ this⟩

/-- **Family 2.** `S` contains `(0 1)`, `(1 2 3)` and has for each `j ≥ 4` an element that moves `j`
and fixes all larger points. Then its Cayley graph on the symmetric group has a Hamilton cycle. -/
theorem symmetric_mixed (hn : 4 ≤ n) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hT : ∀ t ∈ mixedGens, incl hn t ∈ S) (hS : Climbs S 4) : (mulCayley S).IsHamiltonian := by
  refine (symmetric_connected hinv le_rfl hn (T := {g | g ∈ mixedGens}) hT mixed_base
    hS).isHamiltonian (card_perm hn) ⟨_, hT (swap 0 1) (by simp [mixedGens]), ?_⟩
  intro e
  have := congrArg Perm.sign e
  rw [sign_incl, map_one] at this
  exact absurd this (by decide)

/-- A Hamilton-connected part on a subgroup `K` gives a Hamilton cycle of the Cayley graph of `K`. -/
theorem Connected.isHamiltonian_subgroup {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} {K : Subgroup G} [Fintype K] (h3 : 3 ≤ Fintype.card K)
    (hS : ∃ s ∈ S, s ∈ K ∧ s ≠ 1) (h : Connected S K) :
    (mulCayley ((↑) ⁻¹' S : Set K)).IsHamiltonian := by
  obtain ⟨s, hs, hsK, h1⟩ := hS
  obtain ⟨l, a1, a2, a3, a4, a5⟩ := h s hsK 1 K.one_mem h1
  lift l to List K using fun x hx => (a5 x).1 hx
  have hinj : Function.Injective ((↑) : K → G) := Subtype.val_injective
  refine isHamiltonian_of_hamPath (S := ((↑) ⁻¹' S : Set K)) (u := ⟨s, hsK⟩) (v := 1) h3
    ⟨l, (List.nodup_map_iff hinj).1 a1, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · exact ((List.isChain_map _).1 a2).imp fun x y hxy => hxy
  · rw [List.head?_map] at a3
    exact Option.map_injective hinj (a3.trans rfl)
  · rw [List.getLast?_map] at a4
    exact Option.map_injective hinj (a4.trans rfl)
  · intro x
    have := (a5 x).2 x.2
    simpa using this
  · intro e; exact h1 (congrArg Subtype.val e)
  · change (((1 : K)⁻¹ * ⟨s, hsK⟩ : K) : G) ∈ S
    simpa using hs

/-- **Family 3.** `S` consists of even permutations, contains `(0 1)(2 3)`, `(0 1 2)` and has for each
`j ≥ 4` an element that moves `j` and fixes all larger points. Then its Cayley graph on the
alternating group has a Hamilton cycle. -/
theorem alternating_family (hn : 4 ≤ n) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hev : ∀ s ∈ S, Perm.sign s = 1) (hT : ∀ t ∈ evenGens, incl hn t ∈ S) (hS : Climbs S 4) :
    (mulCayley ((↑) ⁻¹' S : Set (alternatingGroup (Fin n)))).IsHamiltonian := by
  have mem : ∀ t ∈ evenGens, incl hn t ∈ alternatingGroup (Fin n) := fun t ht =>
    Perm.mem_alternatingGroup.2 (hev _ (hT t ht))
  have m0 : swap 0 1 * swap 2 3 ∈ evenGens := by simp [evenGens]
  have m1 : swap 0 1 * swap 1 2 ∈ evenGens := by simp [evenGens]
  have i0 : incl hn (swap 0 1 * swap 2 3) ≠ 1 := fun e =>
    absurd (incl_injective hn (e.trans (map_one _).symm)) (by decide)
  have i1 : incl hn (swap 0 1 * swap 1 2) ≠ 1 := fun e =>
    absurd (incl_injective hn (e.trans (map_one _).symm)) (by decide)
  have i2 : incl hn (swap 0 1 * swap 2 3) ≠ incl hn (swap 0 1 * swap 1 2) := fun e =>
    absurd (incl_injective hn e) (by decide)
  have hcard := three_le_card (A := (alternatingGroup (Fin n) : Set (Perm (Fin n))))
    (Subgroup.one_mem _) (mem _ m0) (mem _ m1) i0.symm i1.symm i2
  refine (alternating_connected hinv hev le_rfl hn (T := {g | g ∈ evenGens}) hT even_base
    hS).isHamiltonian_subgroup ?_ ⟨_, hT _ m0, mem _ m0, i0⟩
  rwa [← Nat.card_eq_fintype_card]

end Peeling

#print axioms Peeling.counterexample
#print axioms Peeling.counterexample_path
#print axioms Peeling.counterexample_involution
#print axioms Peeling.Connected.lift
#print axioms Peeling.Laceable.lift
#print axioms Peeling.symmetric_connected
#print axioms Peeling.symmetric_laceable
#print axioms Peeling.alternating_connected
#print axioms Peeling.symmetric_odd
#print axioms Peeling.symmetric_mixed
#print axioms Peeling.alternating_family
