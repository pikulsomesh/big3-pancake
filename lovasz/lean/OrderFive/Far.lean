import OrderFive.Power

/-! Words for the case that `p = abcbacabca` is a power of `t = abac` (section 9b of `lovasz/order5/ORDER5.md`). -/

namespace OrderFive

open OrderSix

/-- `q₁ = p⁻¹` and `q₂ = t⁻¹` for the word `p` number 14, and two points `u D` that are not on the loop -/
def q1W : List ℕ := [0, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 2, 1, 2] ++ places.getD 14 []
def q2W : List ℕ :=
  [0, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 0, 1, 2, 1] ++ tw
def uW (i : ℕ) : List ℕ :=
  [0, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 1, 0] ++ bif Nat.beq i 0 then [] else [2, 1, 2, 1, 2, 0]
def farW (i e : ℕ) : List ℕ := uW i ++ (dw e ++ bif Nat.beq (Nat.mod e 2) 0 then [0] else [])
def relW (i e : ℕ) : List (List ℕ) := invRel (places.getD 14 []) ++ invRel (farW i e)

/-! Words for the exchange of `a` and `b`, and for the order of `t`. -/

/-- the check of a list of relations, each together with the relations `R` -/
def runW (R : List (List ℕ)) : List (List ℕ) → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, C :: cs => (bad 5 5 C.t && check (base 5 5 ++ (R ++ [w])) (target C.t) C) && runW R ws cs

universe u
variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

lemma runW_spec {R ws : List (List ℕ)} (hR : ∀ v ∈ R, ev a b c v = 1) (h : ∃ cs, runW R ws cs = true) {w : List ℕ}
    (hw : w ∈ ws) : ev a b c w ≠ 1 := by
  obtain ⟨cs, h⟩ := h
  induction ws generalizing cs with
  | nil => simp at hw
  | cons v ws ih =>
    cases cs with
    | nil => simp [runW] at h
    | cons C cs =>
      rw [runW, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · intro h1
        refine O.check (R := R ++ [w]) (fun v hv => ?_) h.1
        rcases List.mem_append.1 hv with hv | hv
        · exact hR v hv
        · rw [List.mem_singleton.1 hv]; exact h1
      · exact ih hw cs h.2

end OrderFive
