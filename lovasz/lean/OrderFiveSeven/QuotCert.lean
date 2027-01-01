import OrderFiveSeven.NormalHam

/-! Certificates that a closed walk generates a normal subgroup. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase
open OrderFive (HC)

/-- the letter `x` fixes (`s = true`) or inverts the element `w` -/
noncomputable def conOk (R : List (List ℕ)) (w : List ℕ) (x : ℕ) (s : Bool) (E : ED) : Bool :=
  E.ok 7 7 R (x :: (w ++ x :: bif s then w.reverse else w))

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}

theorem normal_cert (O : OkS a b c 7 7) (hgen : Subgroup.closure {a, b, c} = ⊤) {R : List (List ℕ)} {w : List ℕ}
    (h0 : ∃ s E, conOk R w 0 s E = true) (h1 : ∃ s E, conOk R w 1 s E = true) (h2 : ∃ s E, conOk R w 2 s E = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) : (Subgroup.zpowers (ev a b c w)).Normal := by
  have I := O.I
  have key : ∀ x < 3, (∃ s E, conOk R w x s E = true) → let3 a b c x * ev a b c w * let3 a b c x * ev a b c w = 1 ∨
      let3 a b c x * ev a b c w * let3 a b c x = ev a b c w := by
    rintro x - ⟨s, E, h⟩
    have h1 := big_elem O.toOk h hR
    cases s
    · left
      simpa [ev_cons, ev_append, mul_assoc] using h1
    · right
      simp only [show ∀ x y : List ℕ, (bif true then x else y) = x from fun _ _ => rfl, ev_cons, ev_append, OrderFive.ev_rev I] at h1
      rw [← mul_assoc, ← mul_assoc] at h1
      exact mul_inv_eq_one.1 h1
  refine normal_of_conj hgen ?_
  rintro x (rfl | rfl | rfl)
  · exact ⟨I.a2, key 0 (by norm_num) h0⟩
  · exact ⟨I.b2, key 1 (by norm_num) h1⟩
  · exact ⟨I.c2, key 2 (by norm_num) h2⟩

end OrderFiveSeven

#print axioms OrderFiveSeven.normal_cert
