import OrderFiveNine.Cases

/-! Lists of certificates in several files, and words that are powers of `abac` for `b, a, c`. -/

namespace OrderFiveNine

universe u

open Tits HardCase Tiling OrderSix PathTheorem OrderFive

lemma runS_append {l m : ℕ} {R : List (List ℕ)} {A B : List (List (List ℕ))} (hA : ∃ cs, runS l m R A cs = true)
    (hB : ∃ cs, runS l m R B cs = true) : ∃ cs, runS l m R (A ++ B) cs = true := by
  induction A with
  | nil => exact hB
  | cons w A ih =>
    obtain ⟨cs, h⟩ := hA
    cases cs with
    | nil => simp [runS] at h
    | cons C cs =>
      rw [runS, Bool.and_eq_true] at h
      obtain ⟨ds, hd⟩ := ih ⟨cs, h.2⟩
      exact ⟨C :: ds, by rw [List.cons_append, runS, h.1, hd]; rfl⟩

lemma runS_map_append {α : Type*} {l m : ℕ} {R : List (List ℕ)} {f : α → List (List ℕ)} {A B : List α}
    (hA : ∃ cs, runS l m R (A.map f) cs = true) (hB : ∃ cs, runS l m R (B.map f) cs = true) :
    ∃ cs, runS l m R ((A ++ B).map f) cs = true := by
  rw [List.map_append]; exact runS_append hA hB

/-- the word number `q` of side 2, in the letters of side 1 -/
def opp (q : ℕ) (P : List (List ℕ)) : List ℕ := swapW (P.getD q [])

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

lemma opp_mem (O : OkS a b c l m) {P : List (List ℕ)} {q : ℕ} (h : Holds P b a c q) :
    ∀ w ∈ [opp q P], ev a b c w ∈ Subgroup.zpowers (turn a b c) := by
  intro w hw
  rw [List.mem_singleton.1 hw, opp, ev_swapW, ← turn_swap O.I O.h3]
  exact holds_mem h

end OrderFiveNine
