import OrderFiveNine.Checked.Free
import OrderFiveNine.Checked.Place95
import OrderFiveNine.Checked.Short95
import OrderFiveNine.Checked.Pairs95
import OrderFiveNine.Checked.Link95_0
import OrderFiveNine.Checked.Link95_2
import OrderFiveNine.Checked.Link95_3
import OrderFiveNine.Checked.Link95_6
import OrderFiveNine.Checked.Link95_8
import OrderFiveNine.Checked.Link95_13
import OrderFiveNine.Checked.Link95_15
import OrderFiveNine.Checked.Link95_16
import OrderFiveNine.Checked.Link95_17
import OrderFiveNine.Checked.Link95_19
import OrderFiveNine.Checked.Link95_3_15
import OrderFiveNine.Checked.Link95_3_19

/-! The side with |ac| = 9, |bc| = 5: the loop `(abac)ᵏ` gives a Hamilton cycle unless one of seven words is a power of `abac`. -/

namespace OrderFiveNine

universe u

open Tits HardCase Tiling OrderSix PathTheorem
open OrderFive (HC)

theorem tags95_lt : TagsLt words95.length tags95 := tagsLt_of 4 (fun _ => by funext u v; cases u <;> cases v <;> rfl) (by decide +kernel)
theorem data95 : Data 9 5 words95 tags95 := ⟨tags95_ok, tags95_lt, ord95_ok⟩

/-- the numbers of the seven words that are left -/
def left95 : List ℕ := [4, 7, 9, 10, 11, 12, 14]

/-- |ac| = 9, |bc| = 5: a Hamilton cycle, or one of seven words is a power of `abac` -/
theorem side95 {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}
    (O : OkS a b c 9 5) (L : Loop a b c χ) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) (h0 : ∀ r ∈ left95, ¬ Holds words95 a b c r) : HC a b c := by
  have add : ∀ {no : List ℕ} {q : ℕ}, (∀ r ∈ no, ¬ Holds words95 a b c r) → ¬ Holds words95 a b c q → ∀ r ∈ q :: no, ¬ Holds words95 a b c r :=
    fun {no q} h h' r hr => by rcases List.mem_cons.1 hr with rfl | hr; exacts [h', h r hr]
  have fin : ∀ {no Hs : List ℕ} {q : ℕ} {Q : List (List ℕ)}, (∀ r ∈ no, ¬ Holds words95 a b c r) → Holds words95 a b c q →
      hsOk words95.length no pairs95 q Hs = true → noHex tags95 Hs = true → (∀ w ∈ Q, ev a b c w ∈ Subgroup.zpowers (turn a b c)) →
      Joined 9 5 tags95 Hs Q → HC a b c := fun h h1 hk hx hQ hJ =>
    side_joined O L hgen hbip data95 (tab95_ok O) hQ hJ hx (hs_spec O pairs95_ok h h1 hk)
  by_cases h3 : Holds words95 a b c 3
  · by_cases h15 : Holds words95 a b c 15
    · exact fin h0 h3 (by decide +kernel) (by decide +kernel) (holds_mem2 h3 h15) joined95_3_15
    by_cases h19 : Holds words95 a b c 19
    · exact fin h0 h3 (by decide +kernel) (by decide +kernel) (holds_mem2 h3 h19) joined95_3_19
    exact fin (add (add h0 h15) h19) h3 (by decide +kernel) (by decide +kernel) (holds_mem1 h3) joined95_3
  by_cases h13 : Holds words95 a b c 13
  · exact fin (add h0 h3) h13 (by decide +kernel) (by decide +kernel) (holds_mem1 h13) joined95_13
  by_cases h17 : Holds words95 a b c 17
  · exact fin (add h0 h3) h17 (by decide +kernel) (by decide +kernel) (holds_mem1 h17) joined95_17
  have h1 := add (add (add h0 h3) h13) h17
  by_cases h2 : Holds words95 a b c 2
  · exact fin h1 h2 (by decide +kernel) (by decide +kernel) (holds_mem1 h2) joined95_2
  by_cases h8 : Holds words95 a b c 8
  · exact fin h1 h8 (by decide +kernel) (by decide +kernel) (holds_mem1 h8) joined95_8
  by_cases h15 : Holds words95 a b c 15
  · exact fin h1 h15 (by decide +kernel) (by decide +kernel) (holds_mem1 h15) joined95_15
  by_cases h16 : Holds words95 a b c 16
  · exact fin h1 h16 (by decide +kernel) (by decide +kernel) (holds_mem1 h16) joined95_16
  by_cases h19 : Holds words95 a b c 19
  · exact fin h1 h19 (by decide +kernel) (by decide +kernel) (holds_mem1 h19) joined95_19
  have h1 := add (add (add (add (add h1 h2) h8) h15) h16) h19
  by_cases h6 : Holds words95 a b c 6
  · exact fin h1 h6 (by decide +kernel) (by decide +kernel) (holds_mem1 h6) joined95_6
  have h1 := add h1 h6
  refine side_joined O L hgen hbip data95 (tab95_ok O) (Q := []) (by simp) (Hs := [0, 1, 5, 18]) joined95_0 (by decide +kernel) fun r hr h => ?_
  have : (List.range words95.length).all fun r => [0, 1, 5, 18].any (Nat.beq r) || [6, 19, 16, 15, 8, 2, 17, 13, 3, 4, 7, 9, 10, 11, 12, 14].any (Nat.beq r) := by
    decide +kernel
  have h4 := List.all_eq_true.1 this r (List.mem_range.2 hr)
  have mem : ∀ {L : List ℕ}, L.any (Nat.beq r) = true → r ∈ L := fun {L} h => by
    obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
    rw [Nat.eq_of_beq_eq_true h]; exact hx
  rcases Bool.or_eq_true _ _ |>.mp h4 with h4 | h4
  · exact mem h4
  · exact (h1 r (mem h4) h).elim

end OrderFiveNine
