import Explicit.Ball

/-! Section 3 of `EXPLICIT_LENGTH.md`, second half: a set of points with few outgoing edges is
small. Average over the elements of a ball. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- elements of the points of `B` that `h` moves out of `B` -/
noncomputable def esc (D : Subgroup G) (B : Finset (G ⧸ D)) (h : G) : ℕ :=
  (univ.filter fun g : G => (g : G ⧸ D) ∈ B ∧ ((g * h : G) : G ⧸ D) ∉ B).card

lemma esc_mul {D : Subgroup G} (B : Finset (G ⧸ D)) (h h' : G) : esc D B (h * h') ≤ esc D B h + esc D B h' := by
  have e : esc D B h' = (univ.filter fun g : G => ((g * h : G) : G ⧸ D) ∈ B ∧ ((g * h * h' : G) : G ⧸ D) ∉ B).card := by
    unfold esc
    refine (card_bij (fun g _ => g * h) (fun g hg => by simpa using hg) (fun _ _ _ _ h => mul_right_cancel h)
      fun g hg => ⟨g * h⁻¹, by simpa using hg, by simp⟩).symm
  rw [e]
  unfold esc
  refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, ← mul_assoc] at hg ⊢
  tauto

lemma card_pts {D : Subgroup G} (B : Finset (G ⧸ D)) :
    (univ.filter fun g : G => (g : G ⧸ D) ∈ B).card = Nat.card D * B.card := by
  have h0 : ∀ g ∈ (univ.filter fun g : G => (g : G ⧸ D) ∈ B), (g : G ⧸ D) ∈ B := fun g hg => (mem_filter.1 hg).2
  refine (card_eq_sum_card_fiberwise h0).trans ?_
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  have := Pts.card_fibre (D := D) (1 : G) p
  simp only [mul_one] at this
  rw [← this]; congr 1; ext g
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl; exact hp

namespace Qu
open Ps
variable (S : Qu cs a b c π)
include S

lemma esc_few (B : Finset (G ⧸ 𝔻)) {r : ℕ} {w : W} (hw : Few cs r w) : esc 𝔻 B (π w) ≤ r * esc 𝔻 B a := by
  obtain ⟨ω, h1, rfl⟩ := hw
  refine le_trans ?_ (Nat.mul_le_mul_right _ h1)
  have hz : ∀ d ∈ 𝔻, esc 𝔻 B d = 0 := fun d hd => by
    unfold esc
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ h => ?_)
    rw [QuotientGroup.mk_mul_of_mem _ hd] at h
    exact h.2 h.1
  clear h1
  induction ω with
  | nil => rw [cs.wordProd_nil, map_one, hz 1 (one_mem _)]; exact Nat.zero_le _
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul]
    refine (esc_mul B _ _).trans ?_
    fin_cases i
    · change esc 𝔻 B (π (cs.simple 0)) + _ ≤ ((0 : Fin 3) :: ω).count 0 * _
      rw [S.πa, List.count_cons_self, add_mul, one_mul]; omega
    · change esc 𝔻 B (π (cs.simple 1)) + _ ≤ ((1 : Fin 3) :: ω).count 0 * _
      rw [S.πb, hz b (Subgroup.subset_closure (by simp)), List.count_cons_of_ne (by decide)]; omega
    · change esc 𝔻 B (π (cs.simple 2)) + _ ≤ ((2 : Fin 3) :: ω).count 0 * _
      rw [S.πc, hz c (Subgroup.subset_closure (by simp)), List.count_cons_of_ne (by decide)]; omega

lemma ball_grow (H : Pts a b c 𝔻) {r : ℕ} (h : Ball cs b c π r ≠ univ) :
    ∃ p ∈ Ball cs b c π (r + 1), p ∉ Ball cs b c π r := by
  by_contra hcon
  push Not at hcon
  refine h (eq_univ_iff_forall.2 fun q => ?_)
  refine H.all_of_closed (fun p => p ∈ Ball cs b c π r) (fun g hg => ?_) (S.one_ball r) q
  obtain ⟨w, hw, rfl⟩ := S.mem_ball.1 hg
  exact hcon _ (S.mem_ball.2 ⟨w * cs.simple 0, hw.mul Few.s0', by rw [map_mul, S.πa]⟩)

end Qu

namespace Ps
variable (S : Ps cs a b c χ π)
include S

/-- Averaging over a ball with at least `2|B|` points. -/
lemma average (hN : Nat.card 𝔻 = 2 * m) (B : Finset (G ⧸ 𝔻)) {r : ℕ} (hr : 2 * B.card ≤ (Ball cs b c π r).card) :
    m * B.card ≤ r * esc 𝔻 B a := by
  set s := univ.filter fun h : G => (h : G ⧸ 𝔻) ∈ Ball cs b c π r with hs
  set A := univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ B with hA
  have cs' : s.card = 2 * m * (Ball cs b c π r).card := by rw [hs, card_pts, hN]
  have cA : A.card = 2 * m * B.card := by rw [hA, card_pts, hN]
  have h1 : ∑ h ∈ s, esc 𝔻 B h ≤ s.card * (r * esc 𝔻 B a) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨w, hw, rfl⟩ := S.mem_ball.1 (mem_filter.1 hh).2
    exact S.esc_few B hw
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
  have hc : 0 < (Ball cs b c π r).card := card_pos.2 ⟨_, S.one_ball r⟩
  have hm0 : 0 < m := by omega
  rw [cs', cA] at h2
  rw [cs'] at h1
  have h5 : m * (Ball cs b c π r).card ≤ 2 * m * (Ball cs b c π r).card - 2 * m * B.card := by
    have := Nat.mul_le_mul_left m hr
    have e1 : m * (2 * B.card) = 2 * m * B.card := by ring
    have e2 : 2 * m * (Ball cs b c π r).card = m * (Ball cs b c π r).card + m * (Ball cs b c π r).card := by ring
    omega
  have h6 := (Nat.mul_le_mul_left (2 * m * B.card) h5).trans (h2.trans h1)
  have h7 : (2 * m * (Ball cs b c π r).card) * (m * B.card) ≤ (2 * m * (Ball cs b c π r).card) * (r * esc 𝔻 B a) := by
    calc _ = 2 * m * B.card * (m * (Ball cs b c π r).card) := by ring
      _ ≤ _ := h6
  exact Nat.le_of_mul_le_mul_left h7 (by positivity)

/-- Far away there is room for another ball. -/
lemma ball_add (H : Pts a b c 𝔻) {r : ℕ} (h : Ball cs b c π (r + 9) ≠ univ) :
    (Ball cs b c π r).card + (Ball cs b c π 4).card ≤ (Ball cs b c π (r + 9)).card := by
  have h' : Ball cs b c π (r + 4) ≠ univ := fun h' =>
    h (eq_univ_iff_forall.2 fun q => S.ball_mono (by omega) (h' ▸ mem_univ q))
  obtain ⟨p, hp, hp'⟩ := S.ball_grow H h'
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨w, hw, rfl⟩ := S.mem_ball.1 hp
  rw [← card_image_of_injective (Ball cs b c π 4) (MulAction.injective (π w)), ← card_union_of_disjoint]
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

lemma ball_far (H : Pts a b c 𝔻) (j : ℕ) (h : Ball cs b c π (4 + 9 * j) ≠ univ) :
    (j + 1) * (Ball cs b c π 4).card ≤ (Ball cs b c π (4 + 9 * j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : Ball cs b c π (4 + 9 * j) ≠ univ := fun h' =>
      h (eq_univ_iff_forall.2 fun q => S.ball_mono (by omega) (h' ▸ mem_univ q))
    have h2 := S.ball_add H (r := 4 + 9 * j) h
    have h3 := ih h1
    rw [show 4 + 9 * (j + 1) = 4 + 9 * j + 9 by ring, add_mul (j + 1), one_mul]
    omega

end Ps

namespace Sh
open Ps
variable (S : Sh cs a b c χ π R)
include S

/-- **Inequality (4)**: at most `8(m - 1)²/m` points. -/
theorem few_points (hR8 : l + 8 ≤ R) (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m) (B : Finset (G ⧸ 𝔻))
    (hB : 2 * B.card ≤ Fintype.card (G ⧸ 𝔻)) (hX : esc 𝔻 B a ≤ 4 * (m - 1) ^ 2) :
    m * B.card ≤ 8 * (m - 1) ^ 2 := by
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
  have h3 := S.average hN B h1
  have h4 := h3.trans (Nat.mul_le_mul_left r hX)
  by_cases hr : r ≤ 2
  · refine h4.trans ?_
    calc r * (4 * (m - 1) ^ 2) ≤ 2 * (4 * (m - 1) ^ 2) := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  exfalso
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h5 := h2 n (by omega)
  have hne : Ball cs b c π n ≠ univ := fun h => by rw [h, card_univ] at h5; omega
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h4
  have g2 := S.ball_two H S.hR (by omega)
  have g3 := S.growth H (r := 2) (by omega)
  have g4 := S.growth H (r := 3) (by omega)
  rw [hN] at g2 g3 g4
  simp only [Nat.reduceAdd] at g3 g4
  rw [show 2 * (x + 1) - 1 = 2 * x + 1 by omega] at g2
  -- `(x + 1) |Bₙ| < 8 (n + 1) x²`
  have h6 : (x + 1) * (Ball cs b c π n).card < 8 * (n + 1) * x ^ 2 := by
    calc (x + 1) * (Ball cs b c π n).card < (x + 1) * (2 * B.card) := Nat.mul_lt_mul_of_pos_left h5 (by omega)
      _ = 2 * ((x + 1) * B.card) := by ring
      _ ≤ 2 * ((n + 1) * (4 * x ^ 2)) := Nat.mul_le_mul_left 2 h4
      _ = _ := by ring
  have hx : 4 ≤ x := by omega
  have q2 : 4 * x ^ 2 ≤ (Ball cs b c π 2).card := le_trans (by nlinarith) g2
  have q3 : 3 * (Ball cs b c π 2).card ≤ (Ball cs b c π 3).card := by
    have := Nat.mul_le_mul_right (Ball cs b c π 2).card (show 10 ≤ 2 * (x + 1) by omega); omega
  have q4 : 3 * (Ball cs b c π 3).card ≤ (Ball cs b c π 4).card := by
    have := Nat.mul_le_mul_right (Ball cs b c π 3).card (show 10 ≤ 2 * (x + 1) by omega); omega
  have q5 := Nat.mul_le_mul_right (Ball cs b c π n).card (show 5 ≤ x + 1 by omega)
  have hx2 : 16 ≤ x ^ 2 := by nlinarith
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn
  · have h7 := (Nat.mul_le_mul_left (x + 1) g2).trans_lt h6
    rcases (by omega : x = 4 ∨ 5 ≤ x) with rfl | h8
    · norm_num at h7
    · nlinarith
  · omega
  · obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 9 ∧ n = 4 + 9 * j + i := ⟨(n - 4) / 9, (n - 4) % 9, by omega, by omega⟩
    have h7 := S.ball_far H j fun h' =>
      hne (eq_univ_iff_forall.2 fun q => S.ball_mono (by omega) (h' ▸ mem_univ q))
    have h8 := card_le_card (S.ball_mono (show 4 + 9 * j ≤ 4 + 9 * j + i by omega))
    have h9 := Nat.mul_le_mul_left (j + 1) (show 36 * x ^ 2 ≤ (Ball cs b c π 4).card by omega)
    have h10 : 8 * (4 + 9 * j + i + 1) * x ^ 2 ≤ 8 * (13 + 9 * j) * x ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have h11 : 5 * ((j + 1) * (36 * x ^ 2)) < 8 * (13 + 9 * j) * x ^ 2 := by omega
    nlinarith [Nat.zero_le (j * x ^ 2)]

end Sh

end Tiling
