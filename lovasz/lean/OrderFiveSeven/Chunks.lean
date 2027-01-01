import OrderFiveSeven.LoopPts

/-! A long list of certificates in several parts. -/

namespace OrderFiveSeven

lemma runL_append {l m : ℕ} {R : List (List ℕ)} : ∀ {A B : List (List (List ℕ))}, (∃ cs, runL l m R A cs = true) →
    (∃ cs, runL l m R B cs = true) → ∃ cs, runL l m R (A ++ B) cs = true
  | [], _, _, h => h
  | _ :: _, _, ⟨[], h⟩, _ => by simp [runL] at h
  | w :: A, B, ⟨C :: cs, h⟩, h' => by
    rw [runL, Bool.and_eq_true] at h
    obtain ⟨ds, h1⟩ := runL_append (A := A) ⟨cs, h.2⟩ h'
    exact ⟨C :: ds, by rw [List.cons_append, runL, h.1, h1]; rfl⟩

/-- the part number `j` of a list, in parts of length `n` -/
def part {α : Type} (n : ℕ) (L : List α) (j : ℕ) : List α := (L.drop (j * n)).take n

lemma runL_parts {l m n q : ℕ} {R : List (List ℕ)} {A : List (List (List ℕ))} (hq : Nat.ble A.length (q * n) = true)
    (h : ∀ j < q, ∃ cs, runL l m R (part n A j) cs = true) : ∃ cs, runL l m R A cs = true := by
  have key : ∀ k ≤ q, ∃ cs, runL l m R (A.take (k * n)) cs = true := by
    intro k hk
    induction k with
    | zero => exact ⟨[], by simp [runL]⟩
    | succ k ih =>
      have e : A.take ((k + 1) * n) = A.take (k * n) ++ part n A k := by
        rw [part, Nat.succ_mul, List.take_add]
      rw [e]
      exact runL_append (ih (by omega)) (h k (by omega))
  have h1 := key q le_rfl
  rwa [List.take_of_length_le (Nat.le_of_ble_eq_true hq)] at h1

end OrderFiveSeven
