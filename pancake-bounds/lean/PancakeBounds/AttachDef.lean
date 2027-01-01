import PancakeBounds.LayoutRestart
import PancakeBounds.ScatterSched

/-!
# A game on the target side: definitions

`P` is the start and `Q` the target. The start side is a family of flexible plans: it makes the pairs `E` (links of `Q`) and keeps any chosen set of
arrows `F ⊆ A` (links of `P`). The target side is a game. The cuts of `Q` are divided among `N` *agents*. Every agent belongs to one of `H` phases.
The phases come one after another; inside a phase the agents move in a uniformly random order. When it is the turn of an agent, a policy
that sees everything done so far cuts all links of the agent by a few rows. The rows must work, and their contacts must be arrows.

`AttachJoin.lean` proves: about `2 n - |E| - M` flips lead from `P` to `Q`, where `M` is the mean number of contacts.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart

variable {α : Type}

/-- `j` moves before `i`: its phase is earlier, or the phase is the same and `σ` puts `j` first -/
def Bef {N H : ℕ} (h : Fin N → Fin H) (σ : Equiv.Perm (Fin N)) (j i : Fin N) : Prop :=
  h j < h i ∨ (h j = h i ∧ σ j < σ i)

/-- the links after the rows of the agents in `W` and the first `k` rows of agent `i` -/
def now (G : Links α) {N : ℕ} (R : Fin N → List (Row α)) (W : Set (Fin N)) (i : Fin N) (k : ℕ) : Links α :=
  st G ({r | ∃ j ∈ W, r ∈ R j} ∪ {r | ∃ k' < k, (R i)[k']? = some r})

/-- A policy: `R σ i` are the rows of agent `i` when the order is `σ`. -/
structure Policy (GQ E A : Links α) (B : ℕ) {N H : ℕ} (h : Fin N → Fin H) (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) : Prop where
  keep : E ⊆ GQ
  /-- the agents together cut every link outside `E` once -/
  all : ∀ σ l, l ∈ GQ \ E ↔ ∃ i, ∃ r ∈ R σ i, l ∈ cuts r
  once : ∀ σ, ((List.ofFn (R σ)).flatten.flatten.map cut).Nodup
  /-- the links of an agent do not depend on the order -/
  own : ∀ σ σ' i l, (∃ r ∈ R σ i, l ∈ cuts r) → ∃ r ∈ R σ' i, l ∈ cuts r
  size : ∀ σ i, (R σ i).flatten.length ≤ B
  act : ∀ σ i, R σ i ≠ []
  nonempty : ∀ σ i, ∀ r ∈ R σ i, r ≠ []
  /-- contacts are arrows -/
  arrow : ∀ σ i, ∀ r ∈ R σ i, ∀ l ∈ contacts r, l ∈ A
  /-- every row works when it is run -/
  works : ∀ σ i k r, (R σ i)[k]? = Option.some r → Works (now GQ (R σ) {j | Bef h σ j i} i k) r
  /-- the policy sees only the past: the agents before `i` and their order -/
  causal : ∀ σ σ' i, (∀ j, Bef h σ j i ↔ Bef h σ' j i) →
    (∀ j j', Bef h σ j i → Bef h σ j' i → (Bef h σ j j' ↔ Bef h σ' j j')) → R σ i = R σ' i

/-- the number of contacts made in the order `σ` -/
noncomputable def made {N : ℕ} (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) (σ : Equiv.Perm (Fin N)) : ℕ :=
  {l | ∃ i, ∃ r ∈ R σ i, l ∈ contacts r}.ncard

/-- the mean number of contacts -/
noncomputable def mean {N : ℕ} (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) : ℚ :=
  (∑ σ, (made R σ : ℚ)) / Fintype.card (Equiv.Perm (Fin N))

/-- The start side: for every `F ⊆ A` a flexible plan that makes `E` and keeps `F`. The rows with two or more cuts do not depend on `F` as far as
their first input `u` and their last output `v` are concerned: `UV` is the set of these pairs `(u, v)`. -/
structure Start (GP E A : Links α) (B D : ℕ) (UV : Finset (End α × End α)) (ops : Links α → List (List (Row α))) : Prop where
  arrow : A ⊆ GP
  plan : ∀ F ⊆ A, IsPlan GP F E (ops F)
  flex : ∀ F ⊆ A, Flexible GP (ops F) B D
  ends : ∀ F ⊆ A, ∀ x : End α × End α, x ∈ UV ↔ ∃ r ∈ (ops F).flatten, 2 ≤ r.length ∧
    ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ x = (v.1, w.2)

/-- the end `e` lies at a cut of an agent of phase `p` -/
def InPhase {N H : ℕ} (h : Fin N → Fin H) (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) (p : Fin H) (e : End α) : Prop :=
  ∃ i, h i = p ∧ ∃ r ∈ R 1 i, ∃ v ∈ r, IsEnd e v

/-- how unevenly the first inputs and the last outputs of the long start rows are divided among the phases -/
noncomputable def defect {N H : ℕ} (h : Fin N → Fin H) (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) (UV : Finset (End α × End α)) : ℚ :=
  ∑ p : Fin H, |(({x | x ∈ UV ∧ InPhase h R p x.2}.ncard : ℚ) - {x | x ∈ UV ∧ InPhase h R p x.1}.ncard)|

/-- **Statement (J′), with phases.** -/
def JStatement : Prop := ∃ c : ℚ, 0 ≤ c ∧ ∀ (B D H : ℕ) (ε : ℚ), 0 < ε → ∃ C : ℚ, 0 ≤ C ∧
  ∀ (α : Type) [Fintype α] [DecidableEq α] (P Q : Stack α) (GP GQ E A : Links α) (L : ℕ) (UV : Finset (End α × End α))
    (ops : Links α → List (List (Row α))) (N : ℕ) (h : Fin N → Fin H) (R : Equiv.Perm (Fin N) → Fin N → List (Row α)),
    Full P → Full Q → GP ⊆ links P → GQ ⊆ links Q → (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L → Disjoint E A →
    Start GP E A B D UV ops → Policy GQ E A B h R →
    ∃ k : ℕ, SReach k P Q ∧
      (k : ℚ) ≤ 2 * Fintype.card α - E.ncard - mean R + c * (L + 1) + c * defect h R UV + ε * Fintype.card α + C

end Pancake.FT.Att
