import ReflEvenCore.Ring
import Reflection.Assemble
import EvenRefl.Cycle

/-! The curve as an explicit expression in `a`, `b` and a reflection `r` that commutes with `a`, and
the transfer of the conditions on the points between a group and its quotients. -/

namespace ReflEvenCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection (BK Bd Cm t2 u1 mem_of_map)
open EvenRefl (exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {N : ℕ} {neg : Prop}

/-- The entries of the curve. -/
noncomputable def dat (a b r : G) (neg : Prop) (k : ZMod 2) : G :=
  (if k = 0 then 1 else a * r) * if neg then r * b else 1

lemma dat_map {Q : Type u} [Group Q] (π : G →* Q) (k : ZMod 2) :
    π (dat a b r neg k) = dat (π a) (π b) (π r) neg k := by
  unfold dat; split_ifs <;> simp

/-- `r` is a reflection that commutes with `a`; it is `(cb)^N b`, or `(cb)^(-N) b` if `neg`. -/
structure Rf (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (r : G) (N : ℕ) (neg : Prop) : Prop where
  mem : r ∈ D
  sg : χ r = -1
  com : a * r = r * a
  sq : r * r = 1
  pos : ¬ neg → r = (c * b) ^ N * b
  ne : neg → r * b * (c * b) ^ N = 1
  n0 : 0 < N
  nm : N + 1 ≤ orderOf (c * b)

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (E : Rf a b c D χ r N neg)
include H E

lemma dat_xx : a * r * (a * r) = 1 := by
  rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]

lemma dat_sym (k : ZMod 2) : a * r * dat a b r neg k = dat a b r neg (k + 1) := by
  rcases t2 0 k with rfl | rfl
  · simp only [dat, ite_true, one_mul, show (0 + 1 : ZMod 2) ≠ 0 by decide, ite_false, mul_assoc]
  · simp only [dat, ite_true, one_mul, show (0 + 1 : ZMod 2) ≠ 0 by decide,
      show (0 + 1 + 1 : ZMod 2) = 0 by decide, ite_false]
    rw [← mul_assoc (a * r), dat_xx H E, one_mul]

lemma dat_pt (k : ZMod 2) : ((dat a b r neg k : G) : G ⧸ D) = ((if k = 0 then 1 else a : G) : G ⧸ D) := by
  have h : ∀ x : G, ((x * (if neg then r * b else 1) : G) : G ⧸ D) = x := fun x => by
    split_ifs
    · exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem E.mem H.b_mem)
    · rw [mul_one]
  rw [dat, h]
  split_ifs
  · rfl
  · exact QuotientGroup.mk_mul_of_mem _ E.mem

include xa xb

lemma bas_dat : Bas a b c D χ 2 (dat a b r neg) (fun _ => N - 1) (fun _ => neg) := by
  have hn := E.n0
  have hm := E.nm
  have hr : ∀ x : G, x * r * r = x := fun x => by rw [mul_assoc, E.sq, mul_one]
  refine ⟨by norm_num, fun k => ?_, fun _ => by omega, fun k hk => ?_, fun k hk => ?_,
    fun k l h => ?_⟩
  · unfold dat; split_ifs <;> simp [xa, xb, E.sg]
  · rw [← dat_sym H E, nxt, show N - 1 + 1 = N by omega]
    have hd : ∀ k, dat a b r neg k = if k = 0 then 1 else a * r := fun k => by
      rw [dat, ite_eq_right hk, mul_one]
    rw [mul_assoc (dat a b r neg k), ← E.pos hk, hd]
    split_ifs
    · rw [mul_one, one_mul, E.com]
    · rw [dat_xx H E, mul_assoc a, E.sq, mul_one, H.a2]
  · rw [← dat_sym H E, nxt, show N - 1 + 1 = N by omega]
    have hd : ∀ k, dat a b r neg k = (if k = 0 then 1 else a * r) * (r * b) := fun k => by
      rw [dat, ite_eq_left hk]
    have h1 : dat a b r neg k * (c * b) ^ N = if k = 0 then 1 else a * r := by
      rw [hd, mul_assoc, E.ne hk, mul_one]
    rw [h1, hd]
    split_ifs
    · rw [one_mul, one_mul, ← mul_assoc, hr, H.aba, H.b2, one_mul]
    · rw [← mul_assoc, dat_xx H E, one_mul]
      have e1 : a * r * b * a * b * a = a * r * a * b := by rw [← H.aba, H.aa]
      rw [e1, E.com, mul_assoc r a a, H.a2, mul_one]
  · rw [dat_pt H E, dat_pt H E] at h
    have key : ((1 : G) : G ⧸ D) ≠ a := by have := H.ne1 1; rwa [one_mul] at this
    rcases t2 0 k with rfl | rfl <;> rcases t2 0 l with rfl | rfl
    · rfl
    · exact absurd h key
    · exact absurd h.symm key
    · rfl

lemma wk_dat (P : Pl a b c D (dat a b r neg) (fun _ => N - 1) fun _ => neg) :
    Wk a b c D χ (dat a b r neg) (fun _ => N - 1) fun _ => neg :=
  ⟨bas_dat H xa xb E, P, ⟨a * r, dat_sym H E⟩, fun _ => rfl, fun _ => Iff.rfl⟩

/-- The conditions on the points if `D ∩ aDa` has only two elements. -/
lemma pl_dat [Finite G] (I : Invs a b c) (xc : χ c = -1) {n : ℕ} (F : Reflection.Fl a b c D χ r n)
    (h2 : 2 * N < orderOf (c * b)) : Pl a b c D (dat a b r neg) (fun _ => N - 1) fun _ => neg := by
  have hn := E.n0
  have hm := F.nm
  have hnN : (¬ neg → n = N) ∧ (neg → n + N = orderOf (c * b)) := by
    constructor
    · intro h
      have := E.pos h
      rw [F.eq] at this
      exact pow_injOn_Iio_orderOf (Set.mem_Iio.2 hm) (Set.mem_Iio.2 (by omega)) (mul_right_cancel this)
    · intro h
      have := E.ne h
      rw [F.eq, mul_assoc _ b b, H.b2, mul_one, ← pow_add] at this
      obtain ⟨t, ht⟩ := orderOf_dvd_of_pow_eq_one this
      have t0 : t ≠ 0 := by rintro rfl; omega
      have t2 : t < 2 := by
        by_contra hcon
        have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 hcon)
        omega
      obtain rfl : t = 1 := by omega
      omega
  have R : Reflection.Ring a b c D χ (dat a b r neg) (fun _ => N - 1) (fun _ => neg) := by
    refine ⟨bas_dat H xa xb E, fun _ => by omega, fun k j j' hj hj' h => ?_, ⟨a * r, dat_sym H E⟩,
      fun _ => rfl, fun _ => Iff.rfl⟩
    have h3 := F.flip H xb xc (by omega) (by omega) h
    by_cases h4 : neg
    · have := hnN.2 h4
      exact Or.inl ⟨h4, by omega, by omega⟩
    · have := hnN.1 h4
      exact Or.inr ⟨h4, by omega, by omega⟩
  exact ⟨R.far, fun k j j' s hj hj' h => F.num H xb xc (by omega) (by omega) s h,
    fun k j h0 hj h => Reflection.no_rings H xa xb xc F R h0 hj h⟩

end

/-! ### Transfer -/

section
variable {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

lemma cm_iff {p : G ⧸ D} : Cm a b c D g i p ↔
    ∀ k, ∃ j s, 0 < j ∧ j ≤ i k ∧ p = (nb a b (g k * (c * b) ^ j) s : G) :=
  forall_congr' fun _ => ⟨fun ⟨_, j, s, h0, h1, h2, _⟩ => ⟨j, s, h0, h1, h2⟩,
    fun ⟨j, s, h0, h1, h2⟩ => ⟨_, j, s, h0, h1, h2, rfl⟩⟩

variable {Q : Type u} [Group Q] {π : G →* Q}

/-- The conditions on the points are the same in a quotient by a subgroup of `D`. -/
theorem pl_map (hK : π.ker ≤ D) :
    Pl (π a) (π b) (π c) (D.map π) (fun k => π (g k)) i neg ↔ Pl a b c D g i neg := by
  have hiff : ∀ x y : G, (π x : Q ⧸ D.map π) = π y ↔ (x : G ⧸ D) = y := fun x y => by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨mem_of_map hK, Subgroup.mem_map_of_mem π⟩
  have hnb : ∀ k (j : ℕ) s, nb (π a) (π b) (π (g k) * (π c * π b) ^ j) s =
      π (nb a b (g k * (c * b) ^ j) s) := fun k j s => by
    cases s <;> simp [nb]
  have hcm : ∀ x : G, Cm (π a) (π b) (π c) (D.map π) (fun k => π (g k)) i (π x : Q ⧸ D.map π) ↔
      Cm a b c D g i (x : G ⧸ D) := fun x => by
    rw [cm_iff, cm_iff]; simp only [hnb, hiff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [hnb, hiff, hcm] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hnb, hiff, hcm] <;> assumption

end

end ReflEvenCore
