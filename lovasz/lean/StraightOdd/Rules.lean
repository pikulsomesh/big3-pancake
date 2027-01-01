import StraightOdd.Zero

/-! From the arithmetic of blocks to blocks. `Rules` collects the inequalities between numbers that say
that no block lacks anything; `block_paid` applies them (`SHORT_ABAC.md`, sections 4 and 6). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (two_q_le ct_le_sz' split_parts' kk pp tt gX pp_le cT_zero tt_eq sing sz_one_inj
  pair_sum erase_sum)
open ExplodeSharp (pw)
open Classical

/-- The single vertices of a block: `s` light and `p` heavy ones, with `cl` and `ch` triples outside the
block. `j` is the weight of all other vertices but the light ones, and `tO` the number of triples of the
block at the other parts. -/
structure Sg (n s p j : ℕ) (σ : Scheme n) (cl ch tO P : ℚ) : Prop where
  l0 : 0 ≤ cl
  h0 : 0 ≤ ch
  pz : p = 0 → ch = 0
  sz : s = 0 → cl = 0
  hT : ch ≤ (2 * n - 2) * p
  pay : cl + σ.γ * p + σ.μ * ch ≤ P
  light : ∃ c : ℚ, CF n s 0 j n c ∧ c ≤ cl + ((2 * n - 2) * p - ch) + tO

/-- The pointwise bound. -/
def Pt (n s p δ : ℕ) (cl ch : ℚ) : Prop :=
  (s : ℚ) * (n + 1 - (s + 2 * p) - δ) ≤ cl ∧ 2 * (p : ℚ) * (n + 1 - (s + 2 * p) - δ) ≤ ch

/-- The number of triples with two vertices in a part of two vertices. -/
def qm (p : ℕ) : ℚ := if p = 0 then 1 else if p = 1 then 2 else 4

/-- What a part with two vertices pays. -/
def pairPay (n : ℕ) (σ : Scheme n) (pY : ℕ) (Q t : ℚ) : ℚ :=
  n - max 0 (Q - σ.pr pY) + max 0 (σ.pr pY - Q) * (t / (n * (2 + pY) - 2 * pY - 2 * Q))

/-- What a part with three or more vertices pays, if it is not big. -/
def manyPay (n : ℕ) (σ : Scheme n) (sY pY : ℕ) (t : ℚ) : ℚ :=
  n + max 0 (t / 2 - max 0 (capA n sY pY - σ.ls sY pY))

/-- No block lacks anything. `G` says that there is a big part. -/
structure Rules (n : ℕ) (σ : Scheme n) (G : Prop) : Prop where
  γ1 : 1 ≤ σ.γ
  γ5 : n = 5 → 19 / 10 ≤ σ.γ ∨ G
  pair : ∀ pY Q t, pY ≤ 2 → 0 ≤ Q → Q ≤ qm pY → 0 ≤ t → (2 * n : ℚ) ≤ 3 * pairPay n σ pY Q t
  one_two : ∀ s p pY r q : ℕ, ∀ cl ch P Q t c₁ c₂ : ℚ, pY ≤ 2 → 2 ≤ s + p → 2 * q ≤ r → p + pY + q = n →
    (s + p + 2 + r + q) % 2 = 0 → 2 * n + 1 ≤ s + 2 * p + (2 + pY) + r → (G → n < 2 * q) →
    Sg n s p (2 * p + (2 + pY) + r) σ cl ch t P → Pt n s p 0 cl ch →
    0 ≤ Q → Q ≤ qm pY → 0 ≤ t → t + 2 * Q ≤ n * (2 + pY) - 2 * pY →
    CF n (s + 2 * p) p (2 + pY + r) (pY + q) c₁ → c₁ ≤ cl + ch + t →
    CF n (s + 2 * p + (2 + pY)) (p + pY) r q c₂ → c₂ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q) →
    (if (s + p) % 2 = 1 then (2 * n : ℚ) else n) ≤ P + pairPay n σ pY Q t
  one_many : ∀ s p sY pY r q : ℕ, ∀ cl ch P t c₁ c₂ : ℚ, 3 ≤ sY + pY → 2 * pY ≤ n → 3 ≤ s + p →
    (s + p) % 2 = 1 → 2 * q ≤ r → p + pY + q = n →
    (s + p + (sY + pY) + r + q) % 2 = 0 → 2 * n + 1 ≤ s + 2 * p + (sY + 2 * pY) + r → (G → n < 2 * q) →
    Sg n s p (2 * p + (sY + 2 * pY) + r) σ cl ch t P → Pt n s p 0 cl ch →
    0 ≤ t → t ≤ n * (sY + 2 * pY) - 2 * pY →
    CF n (s + 2 * p) p (sY + 2 * pY + r) (pY + q) c₁ → c₁ ≤ cl + ch + t →
    CF n (s + 2 * p + (sY + 2 * pY)) (p + pY) r q c₂ → c₂ ≤ cl + ch + (n * (sY + 2 * pY) - 2 * pY - t) →
    (2 * n : ℚ) ≤ P + manyPay n σ sY pY t
  one_big : G → ∀ s p sY pY r q : ℕ, ∀ cl ch P t c₁ c₂ : ℚ, 3 ≤ sY + pY → n < 2 * pY → 3 ≤ s + p →
    (s + p) % 2 = 1 → 2 * q ≤ r → p + pY + q = n →
    (s + p + (sY + pY) + r + q) % 2 = 0 → 2 * n + 1 ≤ s + 2 * p + (sY + 2 * pY) + r →
    Sg n s p (2 * p + (sY + 2 * pY) + r) σ cl ch t P → Pt n s p 0 cl ch →
    0 ≤ t → t ≤ n * (sY + 2 * pY) - 2 * pY →
    CF n (s + 2 * p) p (sY + 2 * pY + r) (pY + q) c₁ → c₁ ≤ cl + ch + t →
    CF n (s + 2 * p + (sY + 2 * pY)) (p + pY) r q c₂ → c₂ ≤ cl + ch + (n * (sY + 2 * pY) - 2 * pY - t) →
    (2 * n : ℚ) ≤ P + (n + σ.θ * t)
  two_two : ∀ s p pY pZ r q : ℕ, ∀ cl ch P Q Q' t t' c₁ c₂ c₃ c₄ : ℚ, pY ≤ 2 → pZ ≤ 2 → 2 ≤ s + p →
    (s + p) % 2 = 0 → 2 * q ≤ r → p + pY + pZ + q = n → (s + p + 2 + 2 + r + q) % 2 = 0 →
    2 * n + 1 ≤ s + 2 * p + (2 + pY) + (2 + pZ) + r → (G → n < 2 * q) →
    Sg n s p (2 * p + (2 + pY) + (2 + pZ) + r) σ cl ch (t + t') P →
    Pt n s p (2 + pY) cl ch → Pt n s p (2 + pZ) cl ch →
    0 ≤ Q → Q ≤ qm pY → 0 ≤ t → t + 2 * Q ≤ n * (2 + pY) - 2 * pY →
    0 ≤ Q' → Q' ≤ qm pZ → 0 ≤ t' → t' + 2 * Q' ≤ n * (2 + pZ) - 2 * pZ →
    CF n (s + 2 * p) p (2 + pY + (2 + pZ) + r) (pY + pZ + q) c₁ → c₁ ≤ cl + ch + (t + t') →
    CF n (s + 2 * p + (2 + pY + (2 + pZ))) (p + pY + pZ) r q c₂ →
      c₂ ≤ cl + ch + ((n * (2 + pY) - 2 * pY - t - Q) + (n * (2 + pZ) - 2 * pZ - t' - Q')) →
    CF n (s + 2 * p + (2 + pY)) (p + pY) (2 + pZ + r) (pZ + q) c₃ →
      c₃ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q) + t' →
    CF n (s + 2 * p + (2 + pZ)) (p + pZ) (2 + pY + r) (pY + q) c₄ →
      c₄ ≤ cl + ch + (n * (2 + pZ) - 2 * pZ - t' - Q') + t →
    (2 * n : ℚ) ≤ P + (pairPay n σ pY Q t + pairPay n σ pZ Q' t')
  two_many : ∀ s p pY sZ pZ r q : ℕ, ∀ cl ch P Q t t' c₁ c₂ c₃ c₄ : ℚ, pY ≤ 2 → 3 ≤ sZ + pZ → 2 * pZ ≤ n →
    2 ≤ s + p → (s + p) % 2 = 0 → 2 * q ≤ r → p + pY + pZ + q = n →
    (s + p + 2 + (sZ + pZ) + r + q) % 2 = 0 →
    2 * n + 1 ≤ s + 2 * p + (2 + pY) + (sZ + 2 * pZ) + r → (G → n < 2 * q) →
    Sg n s p (2 * p + (2 + pY) + (sZ + 2 * pZ) + r) σ cl ch (t + t') P →
    Pt n s p (2 + pY) cl ch → Pt n s p (sZ + 2 * pZ) cl ch →
    0 ≤ Q → Q ≤ qm pY → 0 ≤ t → t + 2 * Q ≤ n * (2 + pY) - 2 * pY →
    0 ≤ t' → t' ≤ n * (sZ + 2 * pZ) - 2 * pZ →
    CF n (s + 2 * p) p (2 + pY + (sZ + 2 * pZ) + r) (pY + pZ + q) c₁ → c₁ ≤ cl + ch + (t + t') →
    CF n (s + 2 * p + (2 + pY + (sZ + 2 * pZ))) (p + pY + pZ) r q c₂ →
      c₂ ≤ cl + ch + ((n * (2 + pY) - 2 * pY - t - Q) + (n * (sZ + 2 * pZ) - 2 * pZ - t')) →
    CF n (s + 2 * p + (2 + pY)) (p + pY) (sZ + 2 * pZ + r) (pZ + q) c₃ →
      c₃ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q) + t' →
    CF n (s + 2 * p + (sZ + 2 * pZ)) (p + pZ) (2 + pY + r) (pY + q) c₄ →
      c₄ ≤ cl + ch + (n * (sZ + 2 * pZ) - 2 * pZ - t') + t →
    (2 * n : ℚ) ≤ P + (pairPay n σ pY Q t + manyPay n σ sZ pZ t')
  two_big : G → ∀ s p pY sZ pZ r q : ℕ, ∀ cl ch P Q t t' c₁ c₂ c₃ c₄ : ℚ, pY ≤ 2 → 3 ≤ sZ + pZ → n < 2 * pZ →
    2 ≤ s + p → (s + p) % 2 = 0 → 2 * q ≤ r → p + pY + pZ + q = n →
    (s + p + 2 + (sZ + pZ) + r + q) % 2 = 0 →
    2 * n + 1 ≤ s + 2 * p + (2 + pY) + (sZ + 2 * pZ) + r →
    Sg n s p (2 * p + (2 + pY) + (sZ + 2 * pZ) + r) σ cl ch (t + t') P →
    Pt n s p (2 + pY) cl ch → Pt n s p (sZ + 2 * pZ) cl ch →
    0 ≤ Q → Q ≤ qm pY → 0 ≤ t → t + 2 * Q ≤ n * (2 + pY) - 2 * pY →
    0 ≤ t' → t' ≤ n * (sZ + 2 * pZ) - 2 * pZ →
    CF n (s + 2 * p) p (2 + pY + (sZ + 2 * pZ) + r) (pY + pZ + q) c₁ → c₁ ≤ cl + ch + (t + t') →
    CF n (s + 2 * p + (2 + pY + (sZ + 2 * pZ))) (p + pY + pZ) r q c₂ →
      c₂ ≤ cl + ch + ((n * (2 + pY) - 2 * pY - t - Q) + (n * (sZ + 2 * pZ) - 2 * pZ - t')) →
    CF n (s + 2 * p + (2 + pY)) (p + pY) (sZ + 2 * pZ + r) (pZ + q) c₃ →
      c₃ ≤ cl + ch + (n * (2 + pY) - 2 * pY - t - Q) + t' →
    CF n (s + 2 * p + (sZ + 2 * pZ)) (p + pZ) (2 + pY + r) (pY + q) c₄ →
      c₄ ≤ cl + ch + (n * (sZ + 2 * pZ) - 2 * pZ - t') + t →
    (2 * n : ℚ) ≤ P + (pairPay n σ pY Q t + (n + σ.θ * t'))

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysO τ w n u) {e : ℕ} (N : Normal τ e) (σ : Scheme n)

/-- The weight of a part. -/
noncomputable def wk (w : V → ℕ) (Y : N.P) : ℕ := ss N w Y + 2 * pp N w Y

include H

/-- The cut around some parts, in numbers. -/
lemma cf_fb (Q : Finset N.P) {i pi j pj : ℕ} (h1 : ∑ Y ∈ Q, wk N w Y = i)
    (h2 : ∑ Y ∈ Q, pp N w Y = pi) (h3 : ∑ Y ∈ Qᶜ, wk N w Y = j)
    (h4 : ∑ Y ∈ Qᶜ, pp N w Y = pj) : CF n i pi j pj (cf τ (fb N Q) / u) := by
  have := H.cf (fb N Q)
  rw [fb_compl, wt_fb H, wt_fb H, pw_fb, pw_fb, h2, h4] at this
  change CF n (∑ Y ∈ Q, wk N w Y) _ (∑ Y ∈ Qᶜ, wk N w Y) _ _ at this
  rwa [h1, h3] at this

/-- The numbers of a part with two vertices. -/
lemma two_nums (B : Finset N.P) {Y : N.P} (h : sz N Y = 2) : pp N w Y ≤ 2 ∧ ss N w Y + 2 * pp N w Y = 2 + pp N w Y ∧
    (0 : ℚ) ≤ cQ N Y / u ∧ (cQ N Y / u : ℚ) ≤ qm (pp N w Y) ∧
    dg N u Y = n * (2 + pp N w Y) - 2 * pp N w Y ∧
    (cT N B Y / u + 2 * (cQ N Y / u) : ℚ) ≤ n * (2 + pp N w Y) - 2 * pp N w Y := by
  have hp := pp_le (w := w) N Y
  rw [h] at hp
  obtain ⟨h1, h2, h3⟩ := T_bd H N B Y
  have h4 := dg_eq H N Y
  have h5 := ss_eq H N Y
  have h6 := (part_X H N Y).2.2
  rw [h] at h5 h6
  have h7 : ss N w Y + 2 * pp N w Y = 2 + pp N w Y := by unfold ss; omega
  have h8 : (ss N w Y + 2 * pp N w Y : ℚ) = 2 + pp N w Y := by exact_mod_cast h7
  rw [h8] at h4
  refine ⟨hp, h7, h2, ?_, h4, by rw [← h4]; exact h3⟩
  interval_cases pp N w Y <;> norm_num [qm] at h6 ⊢ <;> linarith

set_option maxHeartbeats 2000000 in
/-- **Every block is paid**, unless it consists of all vertices. -/
theorem block_paid (R : Rules n σ (∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y)) {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Sh N σ w u B Y (x Y)) (hall : ¬ ∀ v, N.π v ∈ B ∧ sz N (N.π v) = 1) :
    (n : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hB3 := (mem_filter.1 hB).2
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast H.hn
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hneed : (n : ℚ) * (B.card - wt B.card) = if B.card % 2 = 1 then (n : ℚ) else 2 * n := by
    split_ifs with h
    · have : (B.card : ℚ) = wt B.card + 1 := by exact_mod_cast (by unfold wt; omega : B.card = wt B.card + 1)
      rw [this]; ring
    · have : (B.card : ℚ) = wt B.card + 2 := by exact_mod_cast (by unfold wt; omega : B.card = wt B.card + 2)
      rw [this]; ring
  have hneed2 : (if B.card % 2 = 1 then (n : ℚ) else 2 * n) ≤ 2 * n := by split_ifs <;> linarith
  rw [hneed, hsum]
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  -- parts with two vertices
  have pY2 : ∀ Y ∈ O, sz N Y = 2 → pairPay n σ (pp N w Y) (cQ N Y / u) (cT N B Y / u) ≤ x Y := by
    intro Y hY h
    have h1 := (hx Y (hOB hY)).two h
    rw [(two_nums H N B h).2.2.2.2.1] at h1
    exact h1
  have pYm : ∀ Y ∈ O, 3 ≤ sz N Y → 2 * pp N w Y ≤ n →
      manyPay n σ (ss N w Y) (pp N w Y) (cT N B Y / u) ≤ x Y := by
    intro Y hY h h'
    obtain ⟨h1, h2⟩ := (hx Y (hOB hY)).many h h'
    rw [manyPay, ← max_add_add_left]
    exact max_le (by linarith) (by linarith)
  have hO3 : ∀ Y ∈ O, (2 * n : ℚ) / 3 ≤ x Y := by
    intro Y hY
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := two_nums H N B h
      have := R.pair _ _ _ h1 h3 h4 (hT0 Y)
      have := pY2 Y hY h
      linarith
    · by_cases h' : 2 * pp N w Y ≤ n
      · have := ((hx Y (hOB hY)).many h h').1; linarith
      · have := (hx Y (hOB hY)).big h (by omega)
        have := mul_nonneg σ.θ0 (hT0 Y); linarith
  have hμ0 : 0 ≤ σ.μ := by
    have := σ.hμ; have := σ.γn
    by_contra h; push Not at h; nlinarith
  have hSn : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => by
    have h1 := hS Y hY
    have h2 := (T_bd H N B Y)
    have h3 := dg_eq H N Y
    have hp := pp_le (w := w) N Y
    rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1) with h | h
    · have h4 := (hx Y (hSB hY)).light h1 h
      have h5 : ss N w Y = 1 := by unfold ss; omega
      rw [h, h5] at h3; push_cast at h3; linarith
    · have h4 := (hx Y (hSB hY)).heavy h1 h
      have h5 : ss N w Y = 0 := by unfold ss; omega
      rw [h, h5] at h3; push_cast at h3
      have := mul_nonneg hμ0 (show (0 : ℚ) ≤ 2 * n - 2 - cT N B Y / u by linarith)
      have := σ.γ0; linarith
  have hOs : (O.card : ℚ) * (2 * n / 3) ≤ ∑ Y ∈ O, x Y := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO3
  by_cases hO2 : 3 ≤ O.card
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hO2
    nlinarith
  by_cases hO0 : O = ∅
  · -- only single vertices
    subst hO0
    rw [sum_empty, add_zero]
    have hSB' : S = B := by rw [← hSO, union_empty]
    subst hSB'
    have hsp := set_pay H (fb N S) (fun t => In3 N S t)
      (fun t ht y hy => mem_filter.2 ⟨mem_univ _, ht.2 ((mem_im N).2 ⟨y, hy, rfl⟩)⟩) ?_ ?_ R.γ1 (fun h5 => (R.γ5 h5).imp id ?_) σ.hμ
    have e0 : ∀ Y ∈ S, ∀ y ∈ univ.filter (fun y => N.π y = Y), univ.filter (fun z => N.π z = Y) = {y} := by
      intro Y hY y hy
      obtain rfl := (mem_filter.1 hy).2
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => sz_one_inj N (hS _ hY) h, fun h => h ▸ rfl⟩
    have ecard : (fb N S).card = S.card := by
      have h1 := Wt_eq H (fb N S)
      rw [wt_fb H, pw_fb] at h1
      have h2 : ∑ Y ∈ S, (ss N w Y + 2 * pp N w Y) = S.card + ∑ Y ∈ S, pp N w Y := by
        rw [card_eq_sum_ones, ← sum_add_distrib]
        refine sum_congr rfl fun Y hY => ?_
        have := hS Y hY
        have := pp_le (w := w) N Y
        unfold ss; omega
      omega
    rotate_right
    · rintro ⟨Y, h1, h2⟩
      have h3 : Y ∈ Sᶜ := mem_compl.2 fun h => by have := hS Y h; omega
      have h4 := single_le_sum (f := pp N w) (fun _ _ => Nat.zero_le _) h3
      have h6 := pw_compl (w := w) (fb N S)
      rw [H.two, fb_compl, pw_fb, pw_fb] at h6
      rw [pw_fb]; omega
    · rw [ecard] at hsp
      refine hsp.trans ?_
      rw [fb, ← sum_fiberwise_of_maps_to (s := univ.filter fun y => N.π y ∈ S) (t := S) (g := N.π)
        fun y hy => (mem_filter.1 hy).2]
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨y, rfl⟩ := N.surj Y
      have e1 : ((univ.filter fun z => N.π z ∈ S).filter fun z => N.π z = N.π y) = {y} := by
        rw [← e0 _ hY y (by simp), filter_filter]
        refine filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
      rw [e1, sum_singleton]
      have h1 := hS _ hY
      have hct : ∀ t, ct N (N.π y) t = if y ∈ τ t then 1 else 0 := by
        intro t
        have : ((τ t).filter fun x => N.π x = N.π y) = if y ∈ τ t then {y} else ∅ := by
          ext z
          simp only [mem_filter]
          split_ifs with h3
          · rw [mem_singleton]
            exact ⟨fun h => sz_one_inj N h1 h.2, fun h => by rw [h]; exact ⟨h3, rfl⟩⟩
          · simp only [notMem_empty, iff_false, not_and]
            exact fun h h' => h3 (sz_one_inj N h1 h' ▸ h)
        rw [ct, this]
        split_ifs <;> simp
      have e2 : ((univ.filter fun t => y ∈ τ t ∧ ¬ In3 N S t).card : ℚ) / u = dg N u (N.π y) - cT N S (N.π y) / u := by
        rw [dg, ← sub_div]
        congr 1
        rw [eq_sub_iff_add_eq]
        have : (univ.filter fun t => y ∈ τ t ∧ ¬ In3 N S t).card + cT N S (N.π y) = ∑ t, ct N (N.π y) t := by
          rw [cT, card_filter, ← sum_add_distrib]
          refine sum_congr rfl fun t _ => ?_
          rw [hct]
          by_cases h2 : y ∈ τ t <;> by_cases h3 : In3 N S t <;> simp [h2, h3]
        exact_mod_cast this
      have h3 := dg_eq H N (N.π y)
      have hw : w y = ss N w (N.π y) + 2 * pp N w (N.π y) := by
        have h5 := wt_fb H N {N.π y}
        rw [sum_singleton] at h5
        rw [← h5, Wt]
        have h6 : fb N {N.π y} = {y} := by
          ext z
          simp only [fb, mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => sz_one_inj N h1 h, fun h => h ▸ rfl⟩
        rw [h6, sum_singleton]
      have hp := pp_le (w := w) N (N.π y)
      rw [py, e2, h3]
      rcases (by omega : pp N w (N.π y) = 0 ∨ pp N w (N.π y) = 1) with h | h
      · have h4 := (hx _ hY).light h1 h
        have h5 : ss N w (N.π y) = 1 := by unfold ss; omega
        rw [hw, h, h5, ite_eq_left (by norm_num)]; push_cast; linarith
      · have h4 := (hx _ hY).heavy h1 h
        have h5 : ss N w (N.π y) = 0 := by unfold ss; omega
        rw [hw, h, h5, ite_eq_right (by norm_num)]; push_cast
        refine le_trans (le_of_eq ?_) h4; ring
    · have : S.card ≤ (fb N S).card := by
        rw [fb]
        choose v hv using N.surj
        refine card_le_card_of_injOn v (fun Y hY => ?_) fun Y _ Z _ h => by rw [← hv Y, h, hv]
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [hv]; exact hY⟩)
      omega
    · intro h
      refine hall fun v => ?_
      have : N.π v ∈ S := (mem_filter.1 (by rw [← fb, h]; exact mem_univ _ : v ∈ univ.filter fun x => N.π x ∈ S)).2
      exact ⟨this, hS _ this⟩
  -- single vertices and one or two other parts
  obtain ⟨s, p, cl, ch, a1, a2, a3, a4, a5, a6, a7, hμch, a8, a9, a10, c, a11, a12⟩ :=
    singles H N σ hSO hdis hS hO (by omega) x fun Y hY => hx Y (hSB hY)
  rw [wt_fb H] at a2
  change ∑ Y ∈ S, wk N w Y = _ at a2
  rw [pw_fb] at a3
  have totF : ∀ f : N.P → ℕ, ∑ Y ∈ S, f Y + ∑ Y ∈ O, f Y + ∑ Y ∈ Bᶜ, f Y = ∑ Y, f Y := fun f => by
    rw [← sum_union hdis, hSO]; exact sum_add_sum_compl B f
  have comF : ∀ (f : N.P → ℕ) (Q : Finset N.P), ∑ Y ∈ Q, f Y + ∑ Y ∈ Qᶜ, f Y = ∑ Y, f Y :=
    fun f Q => sum_add_sum_compl Q f
  have hWF : Wt w univ = ∑ Y, wk N w Y := by
    have := wt_fb H N univ; change _ = ∑ Y, wk N w Y at this; rw [← this]; congr 1; ext; simp [fb]
  have hpF : n = ∑ Y, pp N w Y := by
    have := pw_fb (w := w) N univ; rw [← this, ← H.two]; congr 1; ext; simp [fb]
  have hcV : Fintype.card V + n = ∑ Y, wk N w Y := by
    have := Wt_eq H univ; rw [H.two, card_univ] at this; omega
  have htot := H.tot
  have hpar := Nat.even_iff.1 H.par
  have t1 := totF (wk N w)
  have t2 := totF (pp N w)
  set r := ∑ Y ∈ Bᶜ, wk N w Y with hr
  set q := ∑ Y ∈ Bᶜ, pp N w Y with hq
  have hqr : 2 * q ≤ r := by
    rw [hr, hq, mul_sum]; exact sum_le_sum fun Y _ => Nat.le_add_left _ _
  have hbigq : ∀ Y, n < 2 * pp N w Y → Y ∉ S → Y ∉ O → n < 2 * q := by
    intro Y h h1 h2
    have h3 : Y ∈ Bᶜ := by rw [mem_compl, ← hSO, mem_union]; tauto
    have := single_le_sum (f := pp N w) (fun _ _ => Nat.zero_le _) h3
    omega
  rcases (by have := card_pos.2 (nonempty_iff_ne_empty.2 hO0); omega : O.card = 1 ∨ O.card = 2) with hc | hc
  · obtain ⟨Y, rfl⟩ := card_eq_one.1 hc
    have hYS : Y ∉ S := fun h => disjoint_left.1 hdis h (mem_singleton_self _)
    have hY : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    simp only [sum_singleton] at t1 t2 a12 ⊢
    have hP := a10 0 (by omega)
    have hwY : wk N w Y = ss N w Y + 2 * pp N w Y := rfl
    have k1 := comF (wk N w) S; have k2 := comF (pp N w) S
    have k3 := comF (wk N w) (insert Y S); have k4 := comF (pp N w) (insert Y S)
    rw [sum_insert hYS] at k3 k4
    have C₁ := cf_fb H N S a2 a3 (j := wk N w Y + r) (pj := pp N w Y + q) (by omega) (by omega)
    have C₂ := cf_fb H N (insert Y S) (i := s + 2 * p + wk N w Y) (pi := p + pp N w Y) (j := r) (pj := q)
      (by rw [sum_insert hYS]; omega) (by rw [sum_insert hYS]; omega) (by omega) (by omega)
    have e1 := cut_gen H N (u := u) (B := B) hSO
    have e2 := cut_gen H N (u := u) (B := B) (Q := insert Y S) (R := ∅) (by
      rw [union_empty, ← hSO, union_comm]; rfl)
    rw [sum_insert hYS, sum_empty, add_zero, a8] at e2
    rw [sum_singleton, a8] at e1
    obtain ⟨b1, b2, b3⟩ := T_bd H N B Y
    have hSg : Sg n s p (2 * p + wk N w Y + r) σ cl ch (cT N B Y / u) (∑ Y ∈ S, x Y) := by
      refine ⟨a4, a5, a6, a7, hμch, a9, c, ?_, a12⟩
      rwa [show Wt w univ - s = 2 * p + wk N w Y + r by omega] at a11
    have hBc : B.card = s + p + 1 := by rw [← hcard, hc, a1]
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := two_nums H N B h
      have m2' : wk N w Y = 2 + pp N w Y := m2
      rw [m2'] at C₁ C₂ hSg t1
      rw [m5] at e2
      have hG : (∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y) → n < 2 * q := by
        rintro ⟨Z, h1, h2⟩
        refine hbigq Z h2 (fun h3 => by have := hS Z h3; omega) fun h3 => ?_
        rw [mem_singleton.1 h3] at h1; omega
      have := R.one_two s p (pp N w Y) r q cl ch _ (cQ N Y / u) (cT N B Y / u) _ _ m1 (by omega) hqr (by omega)
        (by omega) (by omega) hG hSg hP m3 m4 b1 m6 C₁ e1 C₂ (by linarith)
      have h5 := pY2 Y hY h
      rw [hBc]
      split_ifs at this ⊢ with h6 h7 h7 <;> first | omega | linarith
    · rcases Nat.even_or_odd (s + p) with he | he
      · have : (n : ℚ) ≤ x Y := by
          by_cases h' : 2 * pp N w Y ≤ n
          · exact ((hx Y (hOB hY)).many h h').1
          · have := (hx Y (hOB hY)).big h (by omega)
            have := mul_nonneg σ.θ0 (hT0 Y); linarith
        rw [Nat.even_iff] at he
        rw [hBc, ite_eq_left (by omega)]; linarith
      · rw [Nat.odd_iff] at he
        rw [hBc, ite_eq_right (by omega)]
        have hq0 : (0 : ℚ) ≤ cQ N Y / u := b2
        have hszY := ss_eq H N Y
        have hsz' : sz N Y = ss N w Y + pp N w Y := by exact_mod_cast hszY
        have hdY := dg_eq H N Y
        rw [hdY] at e2 b3
        by_cases h' : 2 * pp N w Y ≤ n
        · have hG : (∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y) → n < 2 * q := by
            rintro ⟨Z, h1, h2⟩
            refine hbigq Z h2 (fun h3 => by have := hS Z h3; omega) fun h3 => ?_
            rw [mem_singleton.1 h3] at h2; omega
          have := R.one_many s p (ss N w Y) (pp N w Y) r q cl ch _ (cT N B Y / u) _ _ (by omega) h' (by omega) he hqr
            (by omega) (by omega) (by omega) hG hSg hP b1 (by linarith) C₁ e1 C₂ (by linarith)
          have := pYm Y hY h h'
          linarith
        · have := R.one_big ⟨Y, h, by omega⟩ s p (ss N w Y) (pp N w Y) r q cl ch _ (cT N B Y / u) _ _ (by omega)
            (by omega) (by omega) he hqr
            (by omega) (by omega) (by omega) hSg hP b1 (by linarith) C₁ e1 C₂ (by linarith)
          have := (hx Y (hOB hY)).big h (by omega)
          linarith
  · have hBc : B.card = s + p + 2 := by rw [← hcard, hc, a1]
    rcases Nat.even_or_odd (s + p) with he | he
    swap
    · rw [Nat.odd_iff] at he
      rw [hBc, ite_eq_left (by omega)]
      rw [hc] at hOs; push_cast at hOs; linarith
    rw [Nat.even_iff] at he
    rw [hBc, ite_eq_right (by omega)]
    have key : ∀ Y Z, Y ≠ Z → O = {Y, Z} → sz N Y = 2 → (2 * n : ℚ) ≤ ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
      rintro Y Z hYZ rfl h
      have hYO : Y ∈ ({Y, Z} : Finset N.P) := by simp
      have hZO : Z ∈ ({Y, Z} : Finset N.P) := by simp
      have hYS : Y ∉ S := fun h => disjoint_left.1 hdis h hYO
      have hZS : Z ∉ S := fun h => disjoint_left.1 hdis h hZO
      have hYI : Y ∉ insert Z S := by rw [mem_insert]; tauto
      have hwY : wk N w Y = ss N w Y + 2 * pp N w Y := rfl
      have hwZ : wk N w Z = ss N w Z + 2 * pp N w Z := rfl
      simp only [sum_pair hYZ] at t1 t2 a12 ⊢
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := two_nums H N B h
      have m2' : wk N w Y = 2 + pp N w Y := m2
      have hP1 := a10 (wk N w Y) fun _ => ⟨Y, hYO, le_rfl⟩
      have hP2 := a10 (wk N w Z) fun _ => ⟨Z, hZO, le_rfl⟩
      have k1 := comF (wk N w) S; have k2 := comF (pp N w) S
      have k3 := comF (wk N w) (insert Y S); have k4 := comF (pp N w) (insert Y S)
      have k5 := comF (wk N w) (insert Z S); have k6 := comF (pp N w) (insert Z S)
      have k7 := comF (wk N w) (insert Y (insert Z S)); have k8 := comF (pp N w) (insert Y (insert Z S))
      rw [sum_insert hYS] at k3 k4
      rw [sum_insert hZS] at k5 k6
      rw [sum_insert hYI, sum_insert hZS] at k7 k8
      have C₁ := cf_fb H N S a2 a3 (j := wk N w Y + wk N w Z + r) (pj := pp N w Y + pp N w Z + q) (by omega) (by omega)
      have C₂ := cf_fb H N (insert Y (insert Z S)) (i := s + 2 * p + (wk N w Y + wk N w Z))
        (pi := p + pp N w Y + pp N w Z) (j := r) (pj := q)
        (by rw [sum_insert hYI, sum_insert hZS]; omega) (by rw [sum_insert hYI, sum_insert hZS]; omega)
        (by omega) (by omega)
      have C₃ := cf_fb H N (insert Y S) (i := s + 2 * p + wk N w Y)
        (pi := p + pp N w Y) (j := wk N w Z + r) (pj := pp N w Z + q)
        (by rw [sum_insert hYS]; omega) (by rw [sum_insert hYS]; omega) (by omega) (by omega)
      have C₄ := cf_fb H N (insert Z S) (i := s + 2 * p + wk N w Z)
        (pi := p + pp N w Z) (j := wk N w Y + r) (pj := pp N w Y + q)
        (by rw [sum_insert hZS]; omega) (by rw [sum_insert hZS]; omega) (by omega) (by omega)
      have e1 := cut_gen H N (u := u) (B := B) hSO
      have e2 := cut_gen H N (u := u) (B := B) (Q := insert Y (insert Z S)) (R := ∅) (by
        rw [union_empty, ← hSO]; ext W; simp only [mem_insert, mem_union, mem_singleton]; tauto)
      have e3 := cut_gen H N (u := u) (B := B) (Q := insert Y S) (R := {Z}) (by
        rw [← hSO]; ext W; simp only [mem_insert, mem_union, mem_singleton]; tauto)
      have e4 := cut_gen H N (u := u) (B := B) (Q := insert Z S) (R := {Y}) (by
        rw [← hSO]; ext W; simp only [mem_insert, mem_union, mem_singleton]; tauto)
      rw [sum_pair hYZ, a8] at e1
      rw [sum_insert hYI, sum_insert hZS, sum_empty, add_zero, a8] at e2
      rw [sum_insert hYS, sum_singleton, a8] at e3
      rw [sum_insert hZS, sum_singleton, a8] at e4
      obtain ⟨b1, b2, b3⟩ := T_bd H N B Y
      obtain ⟨b1', b2', b3'⟩ := T_bd H N B Z
      have hSg : Sg n s p (2 * p + wk N w Y + wk N w Z + r) σ cl ch (cT N B Y / u + cT N B Z / u) (∑ Y ∈ S, x Y) := by
        refine ⟨a4, a5, a6, a7, hμch, a9, c, ?_, a12⟩
        rwa [show Wt w univ - s = 2 * p + wk N w Y + wk N w Z + r by omega] at a11
      have hyp := pY2 Y hYO h
      rw [m5] at e2 e3
      rcases (by have := hO Z hZO; omega : sz N Z = 2 ∨ 3 ≤ sz N Z) with h' | h'
      · obtain ⟨m1', m2z, m3', m4', m5', m6'⟩ := two_nums H N B h'
        have m2z' : wk N w Z = 2 + pp N w Z := m2z
        rw [m2', m2z'] at C₁ C₂ hSg
        rw [m2'] at C₃ hP1; rw [m2z'] at C₃ hP2; rw [m2', m2z'] at C₄
        rw [m5'] at e2 e4
        have hG : (∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y) → n < 2 * q := by
          rintro ⟨W, h1, h2⟩
          refine hbigq W h2 (fun h3 => by have := hS W h3; omega) fun h3 => ?_
          rw [mem_insert, mem_singleton] at h3
          rcases h3 with rfl | rfl <;> omega
        have := R.two_two s p (pp N w Y) (pp N w Z) r q cl ch _ (cQ N Y / u) (cQ N Z / u) (cT N B Y / u) (cT N B Z / u)
          _ _ _ _ m1 m1' (by omega) he hqr (by omega) (by omega) (by omega) hG hSg hP1 hP2 m3 m4 b1 m6 m3' m4' b1' m6'
          C₁ e1 C₂ (by linarith) C₃ (by linarith) C₄ (by linarith)
        have := pY2 Z hZO h'
        linarith
      · have hszZ := ss_eq H N Z
        have hsz' : sz N Z = ss N w Z + pp N w Z := by exact_mod_cast hszZ
        rw [m2'] at C₁ C₂ C₃ C₄ hSg hP1
        rw [dg_eq H N Z] at e2 e4 b3'
        by_cases h'' : 2 * pp N w Z ≤ n
        · have hG : (∃ Y : N.P, 3 ≤ sz N Y ∧ n < 2 * pp N w Y) → n < 2 * q := by
            rintro ⟨W, h1, h2⟩
            refine hbigq W h2 (fun h3 => by have := hS W h3; omega) fun h3 => ?_
            rw [mem_insert, mem_singleton] at h3
            rcases h3 with rfl | rfl <;> omega
          have := R.two_many s p (pp N w Y) (ss N w Z) (pp N w Z) r q cl ch _ (cQ N Y / u) (cT N B Y / u) (cT N B Z / u)
            _ _ _ _ m1 (by omega) h'' (by omega) he hqr (by omega) (by omega) (by omega) hG hSg hP1 hP2 m3 m4 b1 m6 b1'
            (by linarith) C₁ e1 C₂ (by linarith) C₃ (by linarith) C₄ (by linarith)
          have := pYm Z hZO h' h''
          linarith
        · have := R.two_big ⟨Z, h', by omega⟩ s p (pp N w Y) (ss N w Z) (pp N w Z) r q cl ch _ (cQ N Y / u) (cT N B Y / u)
            (cT N B Z / u) _ _ _ _ m1 (by omega) (by omega) (by omega) he hqr (by omega) (by omega) (by omega) hSg hP1 hP2
            m3 m4 b1 m6 b1' (by linarith) C₁ e1 C₂ (by linarith) C₃ (by linarith) C₄ (by linarith)
          have := (hx Z (hOB hZO)).big h' (by omega)
          linarith
    obtain ⟨Y, Z, hYZ, hO2⟩ := card_eq_two.1 hc
    by_cases h1 : sz N Y = 2
    · exact key Y Z hYZ hO2 h1
    by_cases h2 : sz N Z = 2
    · exact key Z Y hYZ.symm (by rw [hO2, pair_comm]) h2
    have hmany : ∀ Y ∈ O, sz N Y ≠ 2 → (n : ℚ) ≤ x Y := fun Y hY h => by
      have h3 := hO Y hY
      by_cases h' : 2 * pp N w Y ≤ n
      · exact ((hx Y (hOB hY)).many (by omega) h').1
      · have := (hx Y (hOB hY)).big (by omega) (by omega)
        have := mul_nonneg σ.θ0 (hT0 Y); linarith
    have h3 := hmany Y (by rw [hO2]; simp) h1
    have h4 := hmany Z (by rw [hO2]; simp) h2
    rw [hO2, sum_pair hYZ]; linarith

end

end StraightOdd
