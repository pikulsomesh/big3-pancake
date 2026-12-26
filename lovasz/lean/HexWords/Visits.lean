import Obstructions.CliqueBlocks
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-! Closed words that visit every element of a group give Hamilton cycles of Cayley graphs. -/

namespace HexWords

variable {G : Type*} [Group G]

/-- The elements met while reading the word `L` from `g`, without the end point. -/
def visits (g : G) : List G → Set G
  | [] => ∅
  | s :: L => insert g (visits (g * s) L)

@[simp] lemma visits_nil (g : G) : visits g [] = ∅ := rfl
@[simp] lemma visits_cons (g s : G) (L : List G) :
    visits g (s :: L) = insert g (visits (g * s) L) := rfl

lemma visits_append (g : G) (L M : List G) :
    visits g (L ++ M) = visits g L ∪ visits (g * L.prod) M := by
  induction L generalizing g with
  | nil => simp
  | cons s L ih => simp [ih, Set.insert_union, mul_assoc]

lemma mem_visits {g u : G} {L : List G} :
    u ∈ visits g L ↔ ∃ i < L.length, u = g * (L.take i).prod := by
  induction L generalizing g with
  | nil => simp
  | cons s L ih =>
    rw [visits_cons, Set.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨i + 1, by simpa using hi, by simp [mul_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases i with _ | i
      · left; simp
      · right; exact ⟨i, by simpa using hi, by simp [mul_assoc]⟩

lemma visits_replicate {g u : G} {L : List G} {m r : ℕ} (hr : r < m)
    (hu : u ∈ visits (g * L.prod ^ r) L) : u ∈ visits g (List.replicate m L).flatten := by
  induction r generalizing g m with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, visits_append]
    left; simpa using hu
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons, visits_append]
    right
    refine ih (by omega) ?_
    rwa [mul_assoc, ← pow_succ']

/-- A closed word of length `|G|` that visits every element is a Hamilton cycle. -/
theorem ham_of_word [Fintype G] [DecidableEq G] (S : Set G) (h1 : (1 : G) ∉ S) (L : List G)
    (hL : ∀ s ∈ L, s ∈ S) (hlen : L.length = Fintype.card G) (h3 : 3 ≤ Fintype.card G)
    (hprod : L.prod = 1) (hall : ∀ u, u ∈ visits 1 L) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley S).Walk g g, w.IsHamiltonianCycle := by
  set N := L.length with hN
  have hpos : 0 < N := by omega
  let f : ℕ → G := fun i => (L.take (i % N)).prod
  have hsurj : Function.Surjective (fun i : Fin N => f i) := by
    intro u
    obtain ⟨i, hi, rfl⟩ := mem_visits.1 (hall u)
    exact ⟨⟨i, hi⟩, by simp only [f]; rw [Nat.mod_eq_of_lt (show i < N from hi), one_mul]⟩
  have hinj : Function.Injective (fun i : Fin N => f i) :=
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp [hlen]⟩).1
  have hstep : ∀ i, f (i + 1) = f i * L[i % N]'(Nat.mod_lt _ hpos) := by
    intro i
    have hi : i % N < N := Nat.mod_lt _ hpos
    have e : (L.take (i % N + 1)).prod = f i * L[i % N] := by
      rw [List.prod_take_succ L _ hi]
    rw [← e]
    by_cases h : i % N + 1 = N
    · have h0 : (i + 1) % N = 0 := by
        rw [← Nat.mod_add_mod, h, Nat.mod_self]
      have e1 : L.take N = L := List.take_length
      simp only [f, h0]; rw [h, e1, hprod]; simp
    · have h0 : (i + 1) % N = i % N + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [f, h0]
  refine ⟨_, CliqueBlocks.ham_of_seq f N (by omega) hlen.symm ?_ (by simp [f]) ?_⟩
  · intro i
    rw [SimpleGraph.mulCayley_adj']
    have hs : L[i % N]'(Nat.mod_lt _ hpos) ∈ S := hL _ (List.getElem_mem _)
    refine ⟨fun h => h1 ?_, _, hs, Or.inl (hstep i).symm⟩
    rw [hstep, left_eq_mul] at h
    rwa [h] at hs
  · intro i j hi hj h
    have := @hinj ⟨i, hi⟩ ⟨j, hj⟩ h
    simpa using this

end HexWords
