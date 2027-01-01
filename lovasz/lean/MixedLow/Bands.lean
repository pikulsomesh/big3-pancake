import MixedAll.Bags
import MixedLarge.Main
import Dense.AlgCommon

/-! The points in two bands of a mixed 3-chain with the least pair value: every one of them gives a
pure value below the least pair value `x`, or a pair value of a mixed chain whose third turn is below
`x`. -/

namespace MixedLow

set_option linter.unusedSectionVars false

open Dense HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns DenseSharp
open ChainsQ.Mix hiding almost
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {e : ZMod 3 → Bool}

/-- The pure values between `0` and `x`. -/
noncomputable def US (a b c : G) (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun p => TC a b c p p p true true true

/-- The pair values of the mixed chains with two signs `δ` and a third turn below `x`. -/
noncomputable def VS (a b c : G) (δ : Bool) (x : ℕ) : Finset ℕ :=
  (Finset.range (orderOf (c * b))).filter fun p => ∃ y, y < x ∧ TC a b c p p y (!δ) δ δ

section
variable (H : Pts a b c D)
include H

lemma pure_of_ttt {p : ℕ} (h : TC a b c p p p true true true) : Dense.Pure a b c p := by
  have h1 := h.rel
  unfold Dense.Pure
  rw [zpow_natCast]
  simp only [W, ite_true] at h1
  rw [← h1]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma card_US (x : ℕ) : (US a b c x).card ≤ pureCount a b c := by
  unfold pureCount
  refine Finset.card_le_card fun p hp => ?_
  have h := (Finset.mem_filter.1 hp).2
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h.p1, pure_of_ttt H h⟩

lemma card_VS (δ : Bool) (x : ℕ) : (VS a b c δ x).card ≤ mixedCount a b c := by
  unfold mixedCount
  cases δ
  · refine Finset.card_le_card_of_injOn (fun p => orderOf (c * b) - p) (fun p hp => ?_)
      fun p hp q hq h => ?_
    · obtain ⟨y, -, h1⟩ := (Finset.mem_filter.1 hp).2
      have := h1.p0
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := h1.p1; show _ - _ < _; omega),
        MixedLarge.mixed_of_tc_ftt H (by simpa using (h1.rev H).rot)⟩
    · obtain ⟨_, -, h1⟩ := (Finset.mem_filter.1 hp).2
      obtain ⟨_, -, h2⟩ := (Finset.mem_filter.1 hq).2
      have := h1.p1
      have := h2.p1
      simp only at h; omega
  · refine Finset.card_le_card fun p hp => ?_
    obtain ⟨h1, y, -, h2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨h1, MixedLarge.mixed_of_tc_ftt H h2⟩

end

/-- The points in bands at `P_t` and `P_{t+1}`. -/
def E2 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (t : ZMod 3) : Set (G ⧸ D) :=
  {p | (∃ q, BK3 a b c D g i t p q) ∧ ∃ q, BK3 a b c D g i (t + 1) p q}

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false) [Finite G]
include H xa xb xc T B hE

/-- The chain of a point in two bands. -/
lemma tc_two {t : ZMod 3} {p : G ⧸ D} (h : p ∈ E2 a b c D g i t) :
    ∃ j j' n s s', 0 < j ∧ j ≤ i t ∧ 0 < j' ∧ j' ≤ i (t + 1) ∧
      p = (g t * (c * b) ^ j * W a b s : G) ∧ p = (g (t + 1) * (c * b) ^ j' * W a b s' : G) ∧
      TC a b c (i t + 1 - j) j' n (e t) s' (!s) := by
  obtain ⟨⟨q, j, s, h0, hj, e1, -⟩, r, j', s', h0', hj', e1', -⟩ := h
  have t' := B.turn (t + 1)
  have t0 := B.turn t
  rw [← pt_W H] at e1 e1'
  have hh : hx a b (g (t + 1) * (c * b) ^ j' * W a b s') ≠ hx a b (g t * (c * b) ^ j * W a b s) := by
    rw [hx_W H, hx_W H]
    intro h
    exact (t1 _).1 (ex_inj H xb xc T B h0' hj' (by omega) h).1
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc (e1.symm.trans e1') (by
    rw [chi_W xa xb, chi_W xa xb, chi_pow xb xc, chi_pow xb xc, B.sign, B.sign]) hh
  exact ⟨j, j', n, s, s', h0, hj, h0', hj', e1, e1',
    tc_band H xa xb xc B hE rfl hj h0' (by omega) n0 n1 hn⟩

/-- The points of `E2 t` that come from a mixed chain. -/
def Rst (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (e : ZMod 3 → Bool)
    (t : ZMod 3) : Set (G ⧸ D) :=
  E2 a b c D g i t \ (fun j => ((g (t + 1) * (c * b) ^ j * W a b (e t) : G) : G ⧸ D)) ''
    ({p | TC a b c p p p (e t) (e t) (e t) ∧ p ≤ i t ∧ p ≤ i (t + 1)} : Set ℕ)

include hF
variable {x : ℕ} (x0 : i 0 + 1 = x) (x1 : i 1 + 1 = x)
  (hmin : ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p)

/-- The chain of a point of `Rst`. -/
lemma rst_cases {t : ZMod 3} {p : G ⧸ D} (hp : p ∈ Rst a b c D g i e t) :
    ∃ j j', 0 < j ∧ j ≤ i t ∧ 0 < j' ∧ j' ≤ i (t + 1) ∧
      ((p = (g t * (c * b) ^ j * W a b (e t) : G) ∧ p = (g (t + 1) * (c * b) ^ j' * W a b (e t) : G) ∧
        TC a b c (i t + 1 - j) (i t + 1 - j) j' (!e t) (e t) (e t)) ∨
      (p = (g t * (c * b) ^ j * W a b (!e t) : G) ∧
        p = (g (t + 1) * (c * b) ^ j' * W a b (!e t) : G) ∧
        TC a b c j' j' (i t + 1 - j) (!e t) (e t) (e t)) ∨
      (i t + 1 - j = j' ∧ ∃ y δ, TC a b c j' j' y (!δ) δ δ)) := by
  obtain ⟨hp, hn⟩ := hp
  obtain ⟨j, j', n, s, s', h0, hj, h0', hj', e1, e1', tB⟩ := tc_two H xa xb xc T B hE hp
  have ⟨r1, r2, r3⟩ := tB.all H hF
  refine ⟨j, j', h0, hj, h0', hj', ?_⟩
  by_cases hall : s' = e t ∧ s = !e t
  · exfalso
    obtain ⟨rfl, rfl⟩ := hall
    rw [Bool.not_not] at tB r2
    have a1 := r1 rfl
    have a2 := r2 rfl
    rw [← a1, ← a2] at tB
    exact hn ⟨j', ⟨tB, by omega, hj'⟩, e1'.symm⟩
  generalize e t = z at *
  cases z <;> cases s' <;> cases s <;> simp at hall r1 r2 r3 <;>
    first
      | (left; rw [← r1] at tB; exact ⟨e1, e1', tB.rot.rot⟩)
      | (right; left; rw [r3] at tB; exact ⟨e1, e1', tB.rot⟩)
      | (right; right; rw [← r2] at tB; exact ⟨r2.symm, _, true, tB⟩)
      | (right; right; rw [← r2] at tB; exact ⟨r2.symm, _, false, tB⟩)

lemma ncard_img {A : Set (G ⧸ D)} {S : Finset ℕ} {f : ℕ → G ⧸ D} (h : A ⊆ f '' (S : Set ℕ)) :
    A.ncard ≤ S.card := by
  refine (Set.ncard_le_ncard h (Set.toFinite _)).trans
    ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [Set.ncard_coe_finset]

include x0 x1 hmin

/-- The points of `E2 t` that come from mixed chains; there are none for `t = 0`. -/
lemma card_rst (he : e 2 = e 1) (t : ZMod 3) : (Rst a b c D g i e t).ncard ≤
    if t = 0 then 0 else (VS a b c (e 1) x).card := by
  have mem : ∀ {q y δ}, TC a b c q q y (!δ) δ δ → y < x → q ∈ (VS a b c δ x : Set ℕ) := fun h hy =>
    Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h.p1, _, hy, h⟩)
  rcases z3b t with rfl | rfl | rfl
  · rw [ite_eq_left rfl]
    rw [show Rst a b c D g i e 0 = ∅ from ?_, Set.ncard_empty]
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨j, j', h0, hj, h0', hj', h⟩ := rst_cases H hF xa xb xc T B hE hp
    rw [show (0 : ZMod 3) + 1 = 1 by decide] at hj'
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, y, δ, h⟩ <;> have := hmin _ _ _ h <;> omega
  · rw [ite_eq_right (by decide)]
    refine ncard_img H hF xa xb xc T B hE
      (f := fun j => ((g (1 + 1) * (c * b) ^ j * W a b (!e 1) : G) : G ⧸ D)) fun p hp => ?_
    obtain ⟨j, j', h0, hj, h0', hj', h⟩ := rst_cases H hF xa xb xc T B hE hp
    rcases h with ⟨-, -, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, y, δ, h⟩
    · have := hmin _ _ _ h; omega
    · exact ⟨j', mem h (by omega), h2.symm⟩
    · have := hmin _ _ _ h; omega
  · rw [ite_eq_right (by decide), ← he]
    refine ncard_img H hF xa xb xc T B hE
      (f := fun j => ((g 2 * (c * b) ^ (i 2 + 1 - j) * W a b (e 2) : G) : G ⧸ D)) fun p hp => ?_
    obtain ⟨j, j', h0, hj, h0', hj', h⟩ := rst_cases H hF xa xb xc T B hE hp
    rw [show (2 : ZMod 3) + 1 = 0 by decide] at hj'
    rcases h with ⟨h1, h2, h⟩ | ⟨-, -, h⟩ | ⟨-, y, δ, h⟩
    · refine ⟨_, mem h (by omega), ?_⟩
      simp only
      rw [show i 2 + 1 - (i 2 + 1 - j) = j by omega, ← h1]
    · have := hmin _ _ _ h; omega
    · have := hmin _ _ _ h; omega

variable (hpure : ∀ p, TC a b c p p p false false false → x ≤ p)
include hpure

/-- The points in bands at `P_t` and `P_{t+1}`, if no pure chain with signs `-` has a turn below `x`. -/
lemma card_E2 (he : e 2 = e 1) (t : ZMod 3) : (E2 a b c D g i t).ncard ≤
    (if e t = true then (US a b c x).card else 0) +
      if t = 0 then 0 else (VS a b c (e 1) x).card := by
  have h1 : E2 a b c D g i t ⊆ (fun j => ((g (t + 1) * (c * b) ^ j * W a b (e t) : G) : G ⧸ D)) ''
    ({p | TC a b c p p p (e t) (e t) (e t) ∧ p ≤ i t ∧ p ≤ i (t + 1)} : Set ℕ) ∪
      Rst a b c D g i e t := by
    unfold Rst; rw [Set.union_diff_self]; exact Set.subset_union_right
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ?_ (card_rst H hF xa xb xc T B hE x0 x1 hmin he t)))
  have lt : ∀ {p}, p ≤ i t → p ≤ i (t + 1) → p < x := by
    intro p h3 h4
    rcases z3b t with rfl | rfl | rfl
    · omega
    · omega
    · rw [show (2 : ZMod 3) + 1 = 0 by decide] at h4; omega
  by_cases ht : e t = true
  · rw [ite_eq_left ht]
    refine ncard_img H hF xa xb xc T B hE (Set.image_mono fun p hp => ?_)
    obtain ⟨h2, h3, h4⟩ := hp
    rw [ht] at h2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt h3 h4), h2⟩)
  · rw [ite_eq_right ht]
    have ht : e t = false := by simpa using ht
    rw [show ({p | TC a b c p p p (e t) (e t) (e t) ∧ p ≤ i t ∧ p ≤ i (t + 1)} : Set ℕ) = ∅ from ?_]
    · simp
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨h5, h3, h4⟩ := hp
    rw [ht] at h5
    have h6 := hpure p h5
    have := lt h3 h4
    omega

variable (e0 : e 0 = !e 1) (e2 : e 2 = e 1)
include e0 e2

/-- **Few points in two and in three bands**, for a chain with the signs `!δ, δ, δ`. -/
theorem card_dbl_tri :
    ({p | Tri (oth a b c D g i) p}.ncard ≤ (US a b c x).card ∧
      (Dbl a b c D g i).ncard ≤ (US a b c x).card + 2 * (VS a b c (e 1) x).card) ∨
    ({p | Tri (oth a b c D g i) p}.ncard ≤ 0 ∧
      (Dbl a b c D g i).ncard ≤ 2 * (US a b c x).card + 2 * (VS a b c (e 1) x).card) := by
  have h : Dbl a b c D g i ⊆ (E2 a b c D g i 0 ∪ E2 a b c D g i 1) ∪ E2 a b c D g i 2 := by
    rintro p ⟨q, r, ⟨k, h1⟩, ⟨k', h2⟩, hne⟩
    have hk : k ≠ k' := by
      rintro rfl
      exact hne (BK3.uniq H xb xc T B h2 h1)
    have h3 : ∃ t, p ∈ E2 a b c D g i t := by
      obtain ⟨t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := z3_pair k k' hk
      · exact ⟨_, ⟨_, h1⟩, _, h2⟩
      · exact ⟨_, ⟨_, h2⟩, _, h1⟩
    obtain ⟨t, h3⟩ := h3
    rcases z3b t with rfl | rfl | rfl
    · exact Or.inl (Or.inl h3)
    · exact Or.inl (Or.inr h3)
    · exact Or.inr h3
  have h1 := Set.ncard_le_ncard h (Set.toFinite _)
  have h2 := Set.ncard_union_le (E2 a b c D g i 0 ∪ E2 a b c D g i 1) (E2 a b c D g i 2)
  have h3 := Set.ncard_union_le (E2 a b c D g i 0) (E2 a b c D g i 1)
  have k0 := card_E2 H hF xa xb xc T B hE x0 x1 hmin hpure e2 0
  have k1 := card_E2 H hF xa xb xc T B hE x0 x1 hmin hpure e2 1
  have k2 := card_E2 H hF xa xb xc T B hE x0 x1 hmin hpure e2 2
  have h4 : {p | Tri (oth a b c D g i) p}.ncard ≤ (E2 a b c D g i 0).ncard :=
    Set.ncard_le_ncard (fun p hp => ⟨⟨_, oth_ne H xb xc T B (hp 0)⟩, _, oth_ne H xb xc T B (hp 1)⟩)
      (Set.toFinite _)
  rw [ite_eq_left (rfl : (0 : ZMod 3) = 0), e0] at k0
  rw [ite_eq_right (by decide : ¬ (1 : ZMod 3) = 0)] at k1
  rw [ite_eq_right (by decide : ¬ (2 : ZMod 3) = 0), e2] at k2
  cases h5 : e 1 <;> rw [h5] at k0 k1 k2 <;> simp only [Bool.not_false, Bool.not_true, ite_true,
    Bool.false_eq_true, ite_false] at k0 k1 k2
  · left; constructor <;> omega
  · right; constructor <;> omega

end

end MixedLow
