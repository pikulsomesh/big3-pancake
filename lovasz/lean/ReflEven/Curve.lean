import ReflEven.Lift

/-! The curve through two adjacent points: its turns are the smaller of `n` and `|cb| - n`. -/

namespace ReflEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H E xb xc xa

/-- The curve of `Reflection.exists_ring`, with the number of its bands. -/
theorem exists_ring_small [Finite G] : ∃ (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop),
    Ring a b c D χ g i neg ∧ ∀ k, i k + 1 ≤ min n (orderOf (c * b) - n) := by
  have hn := E.nm
  have h0 := E.n0
  have h2 := E.n2
  have e1 : a * r * (a * r) = 1 := by
    rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]
  let g : ZMod 2 → G := fun k => if k = 0 then 1 else a * r
  have g0 : g 0 = 1 := rfl
  have g1 : g 1 = a * r := rfl
  have hs : ∀ k, a * r * g k = g (k + 1) := by
    intro k
    rcases t2 0 k with rfl | rfl
    · rw [g0, mul_one]; rfl
    · exact e1
  have two : 2 ≤ orderOf (c * b) := by omega
  have hB : Bas a b c D χ 2 g (fun _ => n - 1) (fun _ => False) := by
    refine ⟨by norm_num, fun k => ?_, fun _ => by omega, fun k _ => ?_, fun _ h => h.elim,
      fun k l h => ?_⟩
    · rcases t2 0 k with rfl | rfl
      · exact map_one χ
      · change χ (a * r) = 1
        rw [map_mul, xa, E.sg]; decide
    · rw [← hs, nxt, show n - 1 + 1 = n by omega, mul_assoc (g k), ← E.eq]
      rcases t2 0 k with rfl | rfl
      · rw [g0, one_mul, mul_one, E.com]
      · change a * r * (a * r) = a * r * r * a
        rw [e1, mul_assoc a, E.sq, mul_one, H.a2]
    · have key : (g 0 : G ⧸ D) ≠ g 1 := by
        rw [g0, g1, QuotientGroup.mk_mul_of_mem _ E.mem]
        have := H.ne1 1
        rwa [one_mul] at this
      rcases t2 k l with rfl | rfl
      · rfl
      · rcases t2 0 k with rfl | rfl
        · exact absurd h key
        · exact absurd h.symm key
  rcases Nat.lt_or_ge (2 * n) (orderOf (c * b)) with h3 | h3
  · refine ⟨g, _, _, ⟨hB, fun _ => by omega, fun k j j' hj hj' h => ?_, ⟨_, hs⟩, fun _ => rfl,
      fun _ => Iff.rfl⟩, fun _ => by omega⟩
    have := E.flip H xb xc (by omega) (by omega) h
    exact Or.inr ⟨id, by omega, by omega⟩
  · refine ⟨_, _, _, ⟨hB.rev H xb xc, fun _ => by omega, fun k j j' hj hj' h => ?_,
      ⟨a * r, fun k => ?_⟩, fun _ => rfl, fun _ => Iff.rfl⟩, fun _ => by omega⟩
    · have := E.flip H xb xc (by omega) (by omega) h
      exact Or.inl ⟨id, by omega, by omega⟩
    · rw [← mul_assoc, hs]
      congr 2
      revert k; decide

end

end ReflEven
