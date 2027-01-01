import PancakeBounds.SparseOwn

/-!
# Long rows along the alternating cycles

`mp` and `mq` are the partners in `P` and `Q`, both closed up to rings; `nxt mp mq` goes from a cut to the next cut on the alternating cycle. A row
(`arc`) starts at a marked end and goes on until the next mark, a bad end, or `B` visits. Different rows have different cuts (`arc_rs`), and the cuts of
a row that has not been carried out lie on different pieces, if its pieces are short and its pancakes are far from short cycles (`arc_own`).
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset

variable {α : Type}

/-- from a cut to the next one -/
abbrev nxt (mp mq : End α → End α) : End α → End α := fun x => mq (mp x)

/-- the two sides of the ends -/
structure Side (mp mq : End α → End α) (σ : End α → Bool) : Prop where
  pp : ∀ x, mp (mp x) = x
  qq : ∀ x, mq (mq x) = x
  sp : ∀ x, σ (mp x) = !σ x
  sq : ∀ x, σ (mq x) = !σ x

section
variable (mp mq : End α → End α) (Mk Ok : End α → Prop) (B : ℕ)

open Classical in
/-- the number of visits of the row that starts at `z` -/
noncomputable def len (z : End α) : ℕ :=
  Nat.findGreatest (fun L => ∀ i < L, Ok ((nxt mp mq)^[i] z) ∧ (0 < i → ¬ Mk ((nxt mp mq)^[i] z))) B

/-- the row that starts at `z` -/
noncomputable def arc (z : End α) : Row α := (List.range (len mp mq Mk Ok B z)).map fun i => ((nxt mp mq)^[i] z, mp ((nxt mp mq)^[i] z))

/-- the places where a row starts -/
abbrev Start (σ : End α → Bool) := {z : End α // σ z = true ∧ Mk z ∧ Ok z}

/-- all cuts of the rows -/
def arcs (σ : End α → Bool) : Links α := {l | ∃ z : Start Mk Ok σ, ∃ v ∈ arc mp mq Mk Ok B z.1, l = Pancake.FT.cut v}
end

section
variable {mp mq : End α → End α} {Mk Ok : End α → Prop} {B : ℕ} {σ : End α → Bool}

theorem len_spec (z : End α) : ∀ i < len mp mq Mk Ok B z, Ok ((nxt mp mq)^[i] z) ∧ (0 < i → ¬ Mk ((nxt mp mq)^[i] z)) := by
  classical
  exact Nat.findGreatest_spec (P := fun L => ∀ i < L, Ok ((nxt mp mq)^[i] z) ∧ (0 < i → ¬ Mk ((nxt mp mq)^[i] z))) (Nat.zero_le B)
    fun i hi => absurd hi (Nat.not_lt_zero i)

theorem len_le (z : End α) : len mp mq Mk Ok B z ≤ B := by
  classical
  exact Nat.findGreatest_le _

theorem le_len {z : End α} {L : ℕ} (hL : L ≤ B) (h : ∀ i < L, Ok ((nxt mp mq)^[i] z) ∧ (0 < i → ¬ Mk ((nxt mp mq)^[i] z))) :
    L ≤ len mp mq Mk Ok B z := by
  classical
  exact Nat.le_findGreatest hL h

theorem mem_arc {z : End α} {v : Visit α} : v ∈ arc mp mq Mk Ok B z ↔
    ∃ i < len mp mq Mk Ok B z, v = ((nxt mp mq)^[i] z, mp ((nxt mp mq)^[i] z)) := by
  simp only [arc, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨i, h, rfl⟩

theorem arc_contact {z : End α} {l : Sym2 (End α)} (h : l ∈ contacts (arc mp mq Mk Ok B z)) :
    ∃ i, i + 1 < len mp mq Mk Ok B z ∧ l = s(mp ((nxt mp mq)^[i] z), (nxt mp mq)^[i + 1] z) := by
  obtain ⟨A, v, v', D, h1, rfl⟩ := contacts_mem h
  have hl : (arc mp mq Mk Ok B z).length = len mp mq Mk Ok B z := by simp [arc]
  have h2 : A.length + 1 < len mp mq Mk Ok B z := by rw [← hl, h1]; simp
  have a1 : (arc mp mq Mk Ok B z)[A.length]? = some v := by rw [h1]; simp
  have a2 : (arc mp mq Mk Ok B z)[A.length + 1]? = some v' := by rw [h1]; simp
  refine ⟨A.length, h2, ?_⟩
  rw [arc, List.getElem?_map, List.getElem?_range (by omega)] at a1 a2
  simp only [Option.map_some, Option.some.injEq] at a1 a2
  rw [← a1, ← a2]

theorem Side.inj (H : Side mp mq σ) : Function.Injective (nxt mp mq) := by
  intro x y h
  have := congrArg mq h
  simp only [nxt, H.qq] at this
  rw [← H.pp x, this, H.pp]

theorem Side.iter (H : Side mp mq σ) (z : End α) (i : ℕ) : σ ((nxt mp mq)^[i] z) = σ z := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ← ih]; simp only [nxt, H.sq, H.sp, Bool.not_not]

/-- the cut at an end determines the end, if its side is known -/
theorem Side.cut (H : Side mp mq σ) {x y : End α} (hx : σ x = true) (hy : σ y = true) (h : s(x, mp x) = s(y, mp y)) : x = y := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · rw [h, H.sp, hy] at hx; exact absurd hx (by simp)

/-- a cut belongs to one row, at one place -/
theorem arc_inj (H : Side mp mq σ) {z z' : End α} (hz : Mk z) (hz' : Mk z') {i j : ℕ} (hi : i < len mp mq Mk Ok B z)
    (hj : j < len mp mq Mk Ok B z') (h : (nxt mp mq)^[i] z = (nxt mp mq)^[j] z') : z = z' ∧ i = j := by
  have key : ∀ {z z' : End α}, Mk z → ∀ {i j : ℕ}, j < len mp mq Mk Ok B z' → (nxt mp mq)^[i] z = (nxt mp mq)^[j] z' → i ≤ j → z = z' ∧ i = j := by
    intro z z' hz i j hj h hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Function.iterate_add_apply] at h
    have h1 := H.inj.iterate i h
    cases k with
    | zero => exact ⟨h1, rfl⟩
    | succ k => exact absurd hz (by rw [h1]; exact (len_spec (mp := mp) (mq := mq) (Mk := Mk) (Ok := Ok) (B := B) z' (k + 1) (by omega)).2 (by omega))
  rcases Nat.le_total i j with h1 | h1
  · exact key hz hj h h1
  · have := key hz' hi h.symm h1; exact ⟨this.1.symm, this.2.symm⟩

theorem arc_rs {P : Stack α} (hP : Full P) (H : Side mp mq σ) (hOk : ∀ x, Ok x → s(x, mp x) ∈ links P) (hB : 0 < B) :
    arcs mp mq Mk Ok B σ ⊆ links P ∧ RS (arcs mp mq Mk Ok B σ) (fun z : Start Mk Ok σ => arc mp mq Mk Ok B z.1) B := by
  have hG : arcs mp mq Mk Ok B σ ⊆ links P := by
    rintro _ ⟨z, v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_arc.1 hv
    exact hOk _ (len_spec z.1 i hi).1
  refine ⟨hG, ⟨P, hP, hG⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨z, z1, z2, z3⟩ ⟨z', z1', z2', z3'⟩ v hv v' hv' h
    obtain ⟨i, hi, rfl⟩ := mem_arc.1 hv
    obtain ⟨j, hj, rfl⟩ := mem_arc.1 hv'
    have := H.cut (by rw [H.iter]; exact z1) (by rw [H.iter]; exact z1') h
    exact Subtype.ext (arc_inj H z2 z2' hi hj this).1
  · rintro ⟨z, z1, z2, z3⟩
    rw [arc, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    have := H.cut (by rw [H.iter]; exact z1) (by rw [H.iter]; exact z1) h
    exact (arc_inj H z2 z2 hi hj this).2
  · intro z v hv; exact ⟨z, v, hv, rfl⟩
  · rintro ⟨z, z1, z2, z3⟩ h
    have h1 : 1 ≤ len mp mq Mk Ok B z := le_len hB fun i hi => by
      obtain rfl : i = 0 := by omega
      exact ⟨z3, fun h => absurd h (lt_irrefl _)⟩
    have : (arc mp mq Mk Ok B z).length = 0 := by rw [show arc mp mq Mk Ok B z = [] from h]; rfl
    simp [arc] at this; omega
  · intro z; simp only [arc, List.length_map, List.length_range]; exact len_le _

theorem arc_own [Finite α] {P Q : Stack α} (hP : Full P) (hQ : Full Q) (H : Side mp mq σ) (hOk : ∀ x, Ok x → s(x, mp x) ∈ links P)
    (hOk' : ∀ x, Ok x → s(mp x, mq (mp x)) ∈ links Q) {R R₀ : ℕ} (hcl : ∀ x, Ok x → Clear P Q R x.1) (hR : 2 * B + R₀ ≤ R) (hB : 0 < B)
    (W : Set (Start Mk Ok σ)) (X : Links α) (z : Start Mk Ok σ) (hz : z ∉ W)
    (hL : ¬ Long (Y (arcs mp mq Mk Ok B σ) (fun z : Start Mk Ok σ => arc mp mq Mk Ok B z.1) W \ X) (arc mp mq Mk Ok B z.1) R₀) :
    (arc mp mq Mk Ok B z.1).Pairwise fun v v' =>
      ¬ SamePiece (Y (arcs mp mq Mk Ok B σ) (fun z : Start Mk Ok σ => arc mp mq Mk Ok B z.1) W \ X) v.1.1 v'.1.1 := by
  obtain ⟨hG, O⟩ := arc_rs (B := B) (Mk := Mk) hP H hOk hB
  set Z := Y (arcs mp mq Mk Ok B σ) (fun z : Start Mk Ok σ => arc mp mq Mk Ok B z.1) W \ X with hZ
  have hlen := len_spec (mp := mp) (mq := mq) (Mk := Mk) (Ok := Ok) (B := B) z.1
  have hcon : ∀ z' : Start Mk Ok σ, ∀ l ∈ contacts (arc mp mq Mk Ok B z'.1), l ∈ links Q := by
    intro z' l hl
    obtain ⟨i, hi, rfl⟩ := arc_contact hl
    rw [Function.iterate_succ_apply']
    exact hOk' _ (len_spec (mp := mp) (mq := mq) (Mk := Mk) (Ok := Ok) (B := B) z'.1 i (by omega)).1
  unfold arc
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j hi hj hij h
  rw [List.mem_range] at hi hj
  change SamePiece Z ((nxt mp mq)^[i] z.1).1 ((nxt mp mq)^[j] z.1).1 at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  set u := (nxt mp mq)^[i] z.1 with hu
  have it : ∀ m, (nxt mp mq)^[m] u = (nxt mp mq)^[i + m] z.1 := fun m => by
    rw [hu, ← Function.iterate_add_apply, Nat.add_comm]
  rw [show i + k + 1 = i + (k + 1) by omega, ← it] at h
  obtain ⟨w, w1, w2, w3, w4⟩ := row_word hP hQ (mp := mp) (mq := mq) u k fun m hm => by
    have h1 : Ok ((nxt mp mq)^[m] u) := by rw [it]; exact (hlen _ (by omega)).1
    refine ⟨hOk _ h1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hOk' _ h1
  obtain ⟨w', q1, q2, q3, q4⟩ := own_walk hP hQ (Z := Z) (E := {l | ∃ z' ∈ W, l ∈ contacts (arc mp mq Mk Ok B z'.1)}) (by
      rintro l ⟨⟨h1, -⟩ | ⟨_, ⟨z', hz', rfl⟩, h1⟩, -⟩
      · exact .inl (hG h1)
      · exact .inr ⟨⟨z', hz', h1⟩, hcon z' l h1⟩) (R₀ := R₀) h.symm' (by
      by_contra h1
      refine hL ⟨((nxt mp mq)^[k + 1] u, mp ((nxt mp mq)^[k + 1] u)), mem_arc.2 ⟨i + (k + 1), by omega, by rw [it]⟩, by simpa using h1⟩)
    (by rintro rfl; simp at w1) w2 w3 w4 (by
      rintro e f ⟨z', hz', h1⟩ h2 h3
      have h4 : s((nxt mp mq)^[k + 1] u, mp ((nxt mp mq)^[k] u)) ∈ links Q := by
        rw [Sym2.eq_swap, Function.iterate_succ_apply']
        exact hOk' _ (by rw [it]; exact (hlen _ (by omega)).1)
      have h5 := Pancake.FT.Game.no_ring hQ (hcon z' _ h1) h4 h2 h3
      obtain ⟨⟨v, hv, h6⟩, -⟩ := contact_ends h1
      have h7 : ((nxt mp mq)^[k + 1] u, mp ((nxt mp mq)^[k + 1] u)) ∈ arc mp mq Mk Ok B z.1 := mem_arc.2 ⟨i + (k + 1), by omega, by rw [it]⟩
      have h8 := cut_eq_of_end (.of_real O.real) (O.sub z' v hv) (O.sub z _ h7) h6 (.inl h5)
      exact hz (O.once z' z v hv _ h7 h8 ▸ hz'))
  refine hcl u (hlen i (by omega)).1 w' q1 ?_ q3 q4
  have := len_le (mp := mp) (mq := mq) (Mk := Mk) (Ok := Ok) (B := B) z.1
  omega
end

end Pancake.FT.Scat
