import ThreeLift.State
import ThreeRefl.Final
import ReflEvenCore.Quot

/-! Hamilton cycles if `⟨aba, c⟩ ∩ a⟨aba, c⟩a` contains a reflection and an odd number of rotations
(`THREE_ORDERS.md`, section 7). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes Sys adj3)
open ReflMap (Ch bagC)
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ}

/-- The letters `a`, `aba`, `c` are distinct involutions. -/
lemma invs_aba {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (H : Pts a b c D) (I : Invs a b c) :
    Invs a (a * b * a) c where
  a2 := I.a2
  b2 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  c2 := I.c2
  a1 := I.a1
  b1 h := I.b1 (by
    have h1 : a * (a * b * a) * a = b := by
      rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
    rw [← h1, h, mul_one, I.a2])
  c1 := I.c1
  ab h := I.ab (by
    have h1 : a * (a * b * a) * a = b := by
      rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
    rw [← h1, ← h, I.a2, one_mul])
  ac := I.ac
  bc h := H.a_notMem (by
    have h1 : b * (b * a * b) * b = a := by
      rw [show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], I.b2, one_mul, mul_one]
    rw [← h1, ← H.braid, h]
    exact D.mul_mem (D.mul_mem H.b_mem H.c_mem) H.b_mem)

/-- The relation between the letters `a` and `aba`. -/
lemma braid_aba {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (H : Pts a b c D) :
    a * (a * b * a) * a = a * b * a * a * (a * b * a) := by
  rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], H.a2, one_mul, mul_one,
    show a * b * a * a * (a * b * a) = a * b * (a * a) * (a * b * a) by simp only [mul_assoc], H.a2, mul_one,
    H.braid, show a * b * (b * a * b) = a * (b * b) * a * b by simp only [mul_assoc], H.b2, mul_one, H.a2, one_mul]

lemma four_lt {m L : ℕ} (h : ReflTiny.Nice m L) : 4 * L < m := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

/-- **From the quotient to the group.** `π` divides out the rotations of the overlap, an odd number, and in the
quotient the overlap is `{1, r}`. -/
theorem cycle_up [Fintype G] [Fintype Q] (S : Down a b c D χ π D' χ') (E : Fl (π a) (π b) (π c) D' χ' r n)
    (ho : Odd (Nat.card π.ker)) (h2n : 2 * n < orderOf (π c * π b)) {L : ℕ} (hL : ColCommon (π a) D' L)
    (hD : Nat.card D' = 2 * orderOf (π c * π b)) (hN : ReflTiny.Nice (orderOf (π c * π b)) L)
    (hv : Even (Nat.card (Q ⧸ D'))) (v : G) :
    ∃ p : (SimpleGraph.mulCayley ({a, a * b * a, c} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have J := invs_aba S.H S.I
  have h := braid_aba S.H
  have J' := invs_aba S.H' S.I'
  have h' := braid_aba S.H'
  obtain ⟨g, i, neg, R, hn, hst⟩ := state_of_fl S.H' S.I' S.xa' S.xb' S.xc' E h2n hL hD hN hv
  obtain ⟨st, h3, h4, -⟩ := hst J' h'
  obtain ⟨st', h5, h6, h7⟩ := lift_pattern (F := AlgebraicClosure (ZMod 2)) (π := π) (ζ := fun x => nu b c π * x)
    (pat S.H' S.xb' S.xc' E R hn J' h') (cov J h J' h') (fun x => by rw [map_mul, π_nu, one_mul])
    (fun _ => (mul_assoc _ _ _).symm) (fun _ => (mul_assoc _ _ _).symm) (fun _ => (mul_assoc _ _ _).symm)
    S.fib S.surj ho nu_card (fun x : Q => bagC (π a) (π b) (π c) D' g i neg (x : Q ⧸ D')) ⟨st, h3, h4⟩
    fun k hk hk1 => good_state S E R hn J h J' h' ho hL (four_lt hN)
      (fun h0 => by
        rw [h0, zero_pow (by rintro h8; rw [h8] at ho; exact absurd ho (by decide))] at hk
        exact zero_ne_one hk) hk1 fun h8 => hk1 (by
          obtain ⟨t, ht⟩ := ho
          rwa [ht, pow_succ, pow_mul, pow_two, h8, one_pow, one_mul] at hk)
  exact (Pat.pull (cov J h J' h') (pat S.H' S.xb' S.xc' E R hn J' h')).ham h5 h7 h6 _
    (fun x => adj3 J x c (by simp)) (fun x => adj3 J x a (by simp)) (fun x => adj3 J x (a * b * a) (by simp)) v

end ThreeRefl
