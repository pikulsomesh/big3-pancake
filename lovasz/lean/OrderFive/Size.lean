import Explicit.Cut

/-! Section 6 of `lovasz/order5/ORDER5.md`: a set of points that few edges leave is small. The average
is taken over the elements of the points nearest to `D`, twice as many as there are in the set.
Only words with at most four letters `a` are compared with `Δ`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

/-- blocks of five equal terms -/
lemma sum_blocks (N β : ℤ) (n : ℕ) :
    8 * β * ∑ j ∈ range n, (N - β * (1 + (j / 5 : ℕ))) ≤ 5 * (2 * N - β) ^ 2 := by
  have h1 : ∀ I : ℕ, 2 * ∑ j ∈ range (5 * I), (N - β * (1 + (j / 5 : ℕ))) = 5 * I * (2 * N - β * (I + 1)) := by
    intro I
    induction I with
    | zero => simp
    | succ I ih =>
      rw [show 5 * (I + 1) = 5 * I + 5 by ring, sum_range_add, mul_add, ih]
      have : ∀ j ∈ range 5, (N - β * (1 + ((5 * I + j) / 5 : ℕ))) = N - β * (1 + I) := by
        intro j hj; rw [mem_range] at hj; rw [show (5 * I + j) / 5 = I by omega]
      rw [sum_congr rfl this]; simp; ring
  obtain ⟨I, s, hs, rfl⟩ : ∃ I s, s < 5 ∧ n = 5 * I + s := ⟨n / 5, n % 5, by omega, by omega⟩
  have h2 : ∑ j ∈ range s, (N - β * (1 + ((5 * I + j) / 5 : ℕ))) = s * (N - β * (1 + I)) := by
    have : ∀ j ∈ range s, (N - β * (1 + ((5 * I + j) / 5 : ℕ))) = N - β * (1 + I) := by
      intro j hj; rw [mem_range] at hj; rw [show (5 * I + j) / 5 = I by omega]
    rw [sum_congr rfl this]; simp; ring
  rw [sum_range_add, h2]
  have h3 := h1 I
  have h4 : (0 : ℤ) ≤ s := by positivity
  have h5 : (s : ℤ) ≤ 5 := by exact_mod_cast hs.le
  rw [show 8 * β * (∑ j ∈ range (5 * I), (N - β * (1 + (j / 5 : ℕ))) + s * (N - β * (1 + I))) =
    4 * β * (5 * I * (2 * N - β * (I + 1))) + 8 * β * (s * (N - β * (1 + I))) by rw [← h3]; ring]
  nlinarith [mul_nonneg h4 (sq_nonneg (2 * N - β - 2 * β * (I + 1))),
    mul_nonneg (sub_nonneg.2 h5) (sq_nonneg (2 * N - β - 2 * β * I))]

lemma size_arith {β n' x T U : ℤ} (hx : 4 ≤ x) (h7 : β < 2 * n') (h8 : 21 * x ^ 2 < (x + 1) * β)
    (h4 : 2 * (x + 1) * n' ^ 2 ≤ 4 * x ^ 2 * T) (h5 : T ≤ 4 * n' + U)
    (h6 : 8 * β * U ≤ 5 * (2 * (2 * n') - β) ^ 2) : False := by
  have hβ0 : 0 < β := by
    by_contra h
    nlinarith [mul_nonneg (show 0 ≤ x + 1 by linarith) (sub_nonneg.2 (not_lt.1 h)), sq_nonneg x]
  -- `2 (x + 1) β n² ≤ x² (16 β n + 5 (4 n - β)² / 2)`
  have h9 : 8 * β * T ≤ 32 * β * n' + 5 * (4 * n' - β) ^ 2 := by nlinarith
  have h10 : 8 * β * (2 * (x + 1) * n' ^ 2) ≤ 4 * x ^ 2 * (32 * β * n' + 5 * (4 * n' - β) ^ 2) := by
    calc _ ≤ 8 * β * (4 * x ^ 2 * T) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * x ^ 2 * (8 * β * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
  have h11 : 32 * β * n' + 5 * (4 * n' - β) ^ 2 ≤ 84 * n' ^ 2 := by nlinarith
  have h12 := h10.trans (mul_le_mul_of_nonneg_left h11 (by positivity))
  have h13 : 0 < n' ^ 2 := by nlinarith
  have h14 : 16 * β * (x + 1) ≤ 336 * x ^ 2 := by
    refine le_of_mul_le_mul_right ?_ h13; linarith
  linarith

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

namespace Qu
open Ps
variable (S : Qu cs a b c π)
include S

/-- Averaging over the `2|B|` points nearest to `D`. -/
lemma average_near (hN : Nat.card 𝔻 = 2 * m) (B : Finset (G ⧸ 𝔻)) {r : ℕ}
    (hr : 2 * B.card ≤ (Ball cs b c π r).card) (hr' : ∀ j < r, (Ball cs b c π j).card < 2 * B.card) :
    (2 * m * B.card ^ 2 : ℤ) ≤ esc 𝔻 B a * ∑ j ∈ range r, (2 * B.card - (Ball cs b c π j).card : ℤ) := by
  -- the nearest points
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ : ∃ Q ⊆ Ball cs b c π r, (∀ j < r, Ball cs b c π j ⊆ Q) ∧ Q.card = 2 * B.card := by
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · obtain ⟨Q, h1, h2⟩ := exists_subset_card_eq hr
      exact ⟨Q, h1, fun j hj => absurd hj (Nat.not_lt_zero _), h2⟩
    · obtain ⟨Q, h1, h2, h3⟩ := exists_subsuperset_card_eq (S.ball_mono (Nat.sub_le r 1))
        (hr' (r - 1) (by omega)).le hr
      exact ⟨Q, h2, fun j hj => (S.ball_mono (by omega)).trans h1, h3⟩
  set s := univ.filter fun h : G => (h : G ⧸ 𝔻) ∈ Q with hs
  set A := univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ B with hA
  have cs' : s.card = 2 * m * (2 * B.card) := by rw [hs, card_pts, hN, hQ3]
  have cA : A.card = 2 * m * B.card := by rw [hA, card_pts, hN]
  have h1 : ∑ h ∈ s, esc 𝔻 B h ≤ ∑ h ∈ s, ((range r).filter fun j => (h : G ⧸ 𝔻) ∉ Ball cs b c π j).card * esc 𝔻 B a := by
    refine sum_le_sum fun h hh => ?_
    have hex : ∃ j, (h : G ⧸ 𝔻) ∈ Ball cs b c π j := ⟨r, hQ1 (mem_filter.1 hh).2⟩
    obtain ⟨w, hw, hw'⟩ := S.mem_ball.1 (Nat.find_spec hex)
    rw [← hw']
    refine (S.esc_few B hw).trans (Nat.mul_le_mul_right _ ?_)
    rw [hw']
    have h2 : Nat.find hex ≤ r := Nat.find_min' hex (hQ1 (mem_filter.1 hh).2)
    calc Nat.find hex = (range (Nat.find hex)).card := (card_range _).symm
      _ ≤ _ := card_le_card fun j hj => by
        rw [mem_range] at hj
        exact mem_filter.2 ⟨mem_range.2 (by omega), Nat.find_min hex hj⟩
  have h2 : A.card * (s.card - A.card) ≤ ∑ h ∈ s, esc 𝔻 B h := by
    have e : ∑ h ∈ s, esc 𝔻 B h = ∑ g ∈ A, (s.filter fun h => ((g * h : G) : G ⧸ 𝔻) ∉ B).card := by
      simp only [esc, card_filter, hA, sum_filter]
      rw [sum_comm]
      · refine sum_congr rfl fun g _ => ?_
        split_ifs with h
        · refine sum_congr rfl fun x _ => ?_
          simp [h]
        · exact sum_eq_zero fun x _ => by simp [h]
    rw [e, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun g _ => ?_
    have h3 : (s.filter fun h => ((g * h : G) : G ⧸ 𝔻) ∈ B).card ≤ A.card := by
      refine card_le_card_of_injOn (fun h => g * h) (fun h hh => ?_) fun _ _ _ _ h => mul_left_cancel h
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hh).2⟩)
    have h4 := card_filter_add_card_filter_not (s := s) (fun h => ((g * h : G) : G ⧸ 𝔻) ∈ B)
    omega
  have h3 : ∑ h ∈ s, ((range r).filter fun j => (h : G ⧸ 𝔻) ∉ Ball cs b c π j).card =
      ∑ j ∈ range r, 2 * m * (2 * B.card - (Ball cs b c π j).card) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← card_filter]
    have : (s.filter fun h : G => (h : G ⧸ 𝔻) ∉ Ball cs b c π j) = univ.filter fun h : G => (h : G ⧸ 𝔻) ∈ Q \ Ball cs b c π j := by
      ext h; simp [hs]
    rw [this, card_pts, hN, card_sdiff_of_subset (hQ2 j (mem_range.1 hj)), hQ3]
  rw [← sum_mul, h3] at h1
  have h4 := h2.trans h1
  rw [cs', cA, show 2 * m * (2 * B.card) - 2 * m * B.card = 2 * m * B.card by
    rw [show 2 * m * (2 * B.card) = 2 * m * B.card + 2 * m * B.card by ring, Nat.add_sub_cancel], ← mul_sum] at h4
  have h5 : (2 * m : ℕ) * (2 * m * B.card ^ 2) ≤ (2 * m) * (esc 𝔻 B a * ∑ j ∈ range r, (2 * B.card - (Ball cs b c π j).card)) := by
    calc _ = 2 * m * B.card * (2 * m * B.card) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
  have h7 : ((∑ j ∈ range r, (2 * B.card - (Ball cs b c π j).card) : ℕ) : ℤ) =
      ∑ j ∈ range r, (2 * B.card - (Ball cs b c π j).card : ℤ) := by
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (hr' j (mem_range.1 hj)).le]; push_cast; ring
  rw [← h7]; exact_mod_cast h6

/-- Far away there is room for another ball of radius 2. -/
lemma ball_add2 (H : Pts a b c 𝔻) {r : ℕ} (h : Ball cs b c π (r + 5) ≠ univ) :
    (Ball cs b c π r).card + (Ball cs b c π 2).card ≤ (Ball cs b c π (r + 5)).card := by
  have h' : Ball cs b c π (r + 2) ≠ univ := fun h' =>
    h (eq_univ_iff_forall.2 fun q => S.ball_mono (by omega) (h' ▸ mem_univ q))
  obtain ⟨p, hp, hp'⟩ := S.ball_grow H h'
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨w, hw, rfl⟩ := S.mem_ball.1 hp
  rw [← card_image_of_injective (Ball cs b c π 2) (MulAction.injective (π w)), ← card_union_of_disjoint]
  · refine card_le_card (union_subset (S.ball_mono (by omega)) fun q hq => ?_)
    obtain ⟨q, hq1, rfl⟩ := mem_image.1 hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, hv, rfl⟩ := S.mem_ball.1 hq1
    exact S.mem_ball.2 ⟨w * v, (hw.mul hv).mono (by omega), map_mul _ _ _⟩
  · rw [disjoint_left]
    intro q hq hq'
    obtain ⟨q, hq2, rfl⟩ := mem_image.1 hq'
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, hv, rfl⟩ := S.mem_ball.1 hq2
    obtain ⟨u, hu, hu'⟩ := S.mem_ball.1 hq
    exact hp' (S.mem_ball.2 ⟨u * v⁻¹, hu.mul hv.inv, by
      rw [map_mul, hu', map_inv]; exact mul_inv_cancel_right _ _⟩)

lemma ball_far2 (H : Pts a b c 𝔻) (j : ℕ) (h : Ball cs b c π (2 + j) ≠ univ) :
    (Ball cs b c π 2).card * (1 + j / 5) ≤ (Ball cs b c π (2 + j)).card := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h5 : j < 5
    · rw [Nat.div_eq_of_lt h5, add_zero, mul_one]; exact card_le_card (S.ball_mono (by omega))
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 5 := ⟨j - 5, by omega⟩
      have h1 : Ball cs b c π (2 + i) ≠ univ := fun h' =>
        h (eq_univ_iff_forall.2 fun q => S.ball_mono (by omega) (h' ▸ mem_univ q))
      have h2 := S.ball_add2 H (r := 2 + i) h
      have h3 := ih i (by omega) h1
      rw [show 2 + (i + 5) = 2 + i + 5 by ring, show (i + 5) / 5 = i / 5 + 1 by omega]
      calc _ = (Ball cs b c π 2).card * (1 + i / 5) + (Ball cs b c π 2).card := by ring
        _ ≤ _ := by omega

/-- `D` and its neighbours -/
lemma ball_one (H : Pts a b c 𝔻) (nb : ∀ {d d' : G}, d ∈ 𝔻 → d' ∈ 𝔻 → ((d * a : G) : G ⧸ 𝔻) = (d' * a : G) → d = d') : Nat.card 𝔻 + 1 ≤ (Ball cs b c π 1).card := by
  set DD : Finset G := univ.filter fun g => g ∈ 𝔻 with hDD
  have cD' : DD.card = Nat.card 𝔻 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let g : G → G ⧸ 𝔻 := fun x => ((x * a : G) : G ⧸ 𝔻)
  have h1 : ((1 : G) : G ⧸ 𝔻) ∉ DD.image g := by
    intro h
    obtain ⟨x, hx, h2⟩ := mem_image.1 h
    have h3 := QuotientGroup.eq.1 h2.symm
    rw [inv_one, one_mul] at h3
    exact H.a_notMem ((Subgroup.mul_mem_cancel_left _ (mem_filter.1 hx).2).1 h3)
  have h2 : Set.InjOn g DD := fun x hx y hy h =>
    nb (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 h
  rw [← cD', ← card_image_of_injOn h2, ← card_insert_of_notMem h1]
  refine card_le_card fun p hp => ?_
  rcases mem_insert.1 hp with rfl | hp
  · exact S.one_ball 1
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨x, hxD, rfl⟩ := S.liftD (mem_filter.1 hx).2
    exact S.mem_ball.2 ⟨x * cs.simple 0, ((Few.ofD hxD).mul Few.s0').mono (by omega), by simp [S.πa]⟩

/-- **Inequality (5)**, if the ball of radius 2 is large. -/
theorem few_points2 (H : Pts a b c 𝔻) (nb : ∀ {d d' : G}, d ∈ 𝔻 → d' ∈ 𝔻 → ((d * a : G) : G ⧸ 𝔻) = (d' * a : G) → d = d') (b2 : 21 * (m - 1) ^ 2 < m * (Ball cs b c π 2).card)
    (hN : Nat.card 𝔻 = 2 * m) (B : Finset (G ⧸ 𝔻))
    (hB : 2 * B.card ≤ Fintype.card (G ⧸ 𝔻)) (hX : esc 𝔻 B a ≤ 4 * (m - 1) ^ 2) :
    B.card ≤ m ∨ (m * B.card ^ 2 : ℤ) ≤ 4 * (m - 1) ^ 2 * (2 * B.card - m - 1) := by
  by_cases hBm : B.card ≤ m
  · exact Or.inl hBm
  right
  have hex : ∃ r, 2 * B.card ≤ (Ball cs b c π r).card := by
    by_contra hcon
    push Not at hcon
    have : ∀ r, r ≤ (Ball cs b c π r).card := by
      intro r; induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        obtain ⟨p, hp, hp'⟩ := S.ball_grow H (r := r) fun h => by
          have := hcon r; rw [h, card_univ] at this; omega
        have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨S.ball_mono (show r ≤ r + 1 by omega), fun h => hp' (h ▸ hp)⟩)
        omega
    exact absurd (hcon (2 * B.card)) (not_lt.2 (this _))
  have h1 := Nat.find_spec hex
  have h2 : ∀ n < Nat.find hex, (Ball cs b c π n).card < 2 * B.card := fun n hn => not_le.1 (Nat.find_min hex hn)
  generalize Nat.find hex = r at h1 h2
  have h3 := S.average_near hN B h1 h2
  set T : ℤ := ∑ j ∈ range r, (2 * B.card - (Ball cs b c π j).card : ℤ) with hT
  have T0 : 0 ≤ T := sum_nonneg fun j hj => by have := h2 j (mem_range.1 hj); omega
  have b1 := S.ball_one H nb
  have b0 : 1 ≤ (Ball cs b c π 0).card := card_pos.2 ⟨_, S.one_ball 0⟩
  rw [hN] at b1
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hX
  rw [Nat.add_sub_cancel] at b2
  have hX' : (esc 𝔻 B a : ℤ) ≤ 4 * x ^ 2 := by exact_mod_cast hX
  have h4 := h3.trans (mul_le_mul_of_nonneg_right hX' T0)
  push_cast at h4 ⊢
  have hx : (4 : ℤ) ≤ x := by omega
  have hBm' : (x + 2 : ℤ) ≤ B.card := by omega
  by_cases hr : r ≤ 2
  · have h5 : T ≤ 4 * B.card - 2 * x - 4 := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
      · simp only [hT, range_zero, sum_empty]; omega
      · simp only [hT, sum_range_one]; omega
      · simp only [hT, sum_range_succ, range_zero, sum_empty]; omega
    have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (show (0 : ℤ) ≤ 4 * x ^ 2 by positivity))
    linarith
  · exfalso
    obtain ⟨n, rfl⟩ : ∃ n, r = 2 + n := ⟨r - 2, by omega⟩
    set β := (Ball cs b c π 2).card with hβ
    have h5 : T ≤ 4 * B.card + ∑ j ∈ range n, ((2 * B.card : ℤ) - β * (1 + (j / 5 : ℕ))) := by
      rw [hT, sum_range_add]
      refine add_le_add ?_ (sum_le_sum fun j hj => ?_)
      · simp only [sum_range_succ, range_zero, sum_empty]; omega
      · have h6 := h2 (2 + j) (by have := mem_range.1 hj; omega)
        have h7 := S.ball_far2 H j fun h => by rw [h, card_univ] at h6; omega
        have h8 : (β * (1 + (j / 5 : ℕ)) : ℤ) ≤ (Ball cs b c π (2 + j)).card := by exact_mod_cast h7
        linarith
    have h6 := sum_blocks (2 * B.card) β n
    have h7 : (β : ℤ) < 2 * B.card := by have := h2 2 (by omega); exact_mod_cast this
    have h8 : (21 * x ^ 2 : ℤ) < (x + 1) * β := by exact_mod_cast b2
    exact size_arith hx h7 h8 h4 h5 h6

end Qu

/-- **Inequality (5)** in the setting of the loop `(abac)ᵏ`. -/
theorem Ps.few_points2 (S : Ps cs a b c χ π) (H : Pts a b c 𝔻) (b2 : 21 * (m - 1) ^ 2 < m * (Ball cs b c π 2).card)
    (hN : Nat.card 𝔻 = 2 * m) (B : Finset (G ⧸ 𝔻))
    (hB : 2 * B.card ≤ Fintype.card (G ⧸ 𝔻)) (hX : esc 𝔻 B a ≤ 4 * (m - 1) ^ 2) :
    B.card ≤ m ∨ (m * B.card ^ 2 : ℤ) ≤ 4 * (m - 1) ^ 2 * (2 * B.card - m - 1) :=
  Qu.few_points2 S.toQu H S.nb_inj b2 hN B hB hX

end Tiling
