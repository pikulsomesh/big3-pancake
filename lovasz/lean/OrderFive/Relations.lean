import OrderFive.Words

/-! Lists of relations `a y₁ a y₂ …` given by the decimal digits `y₁ y₂ …` of one number, and the check that each of them
is excluded by a certificate. -/

namespace OrderFive

universe u

open OrderSix

/-- the digits of a number with 3 or 4 digits -/
def dig (n : ℕ) : List ℕ :=
  bif Nat.blt n 1000 then [Nat.div n 100, Nat.mod (Nat.div n 10) 10, Nat.mod n 10]
  else [Nat.div n 1000, Nat.mod (Nat.div n 100) 10, Nat.mod (Nat.div n 10) 10, Nat.mod n 10]

def runN : List ℕ → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | n :: ns, C :: cs => (bad 5 5 C.t && check (base 5 5 ++ [cyc (dig n)]) (target C.t) C) && runN ns cs

def runP : List (ℕ × ℕ) → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ns, C :: cs => (bad 5 5 C.t && check (base 5 5 ++ [cyc (dig p.1), cyc (dig p.2)]) (target C.t) C) && runP ns cs

variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

lemma excluded {R : List (List ℕ)} (hR : ∀ w ∈ R, ev a b c w = 1) {C : Cert}
    (h : (bad 5 5 C.t && check (base 5 5 ++ R) (target C.t) C) = true) : False :=
  O.check hR h

lemma runN_spec {ns : List ℕ} (h : ∃ cs, runN ns cs = true) {n : ℕ} (hn : n ∈ ns) : ev a b c (cyc (dig n)) ≠ 1 := by
  obtain ⟨cs, h⟩ := h
  induction ns generalizing cs with
  | nil => simp at hn
  | cons m ns ih =>
    cases cs with
    | nil => simp [runN] at h
    | cons C cs =>
      rw [runN, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hn with rfl | hn
      · exact fun h1 => excluded O (by simpa using h1) h.1
      · exact ih hn cs h.2

lemma runP_spec {ns : List (ℕ × ℕ)} (h : ∃ cs, runP ns cs = true) {p : ℕ × ℕ} (hn : p ∈ ns)
    (h1 : ev a b c (cyc (dig p.1)) = 1) (h2 : ev a b c (cyc (dig p.2)) = 1) : False := by
  obtain ⟨cs, h⟩ := h
  induction ns generalizing cs with
  | nil => simp at hn
  | cons m ns ih =>
    cases cs with
    | nil => simp [runP] at h
    | cons C cs =>
      rw [runP, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hn with rfl | hn
      · exact excluded O (by simpa using ⟨h1, h2⟩) h.1
      · exact ih hn cs h.2

end OrderFive
