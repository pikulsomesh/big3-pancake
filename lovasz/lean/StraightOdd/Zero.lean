import StraightOdd.Block

/-! Sets of single vertices: a set of at least three vertices that is not everything gets what it needs
(`SHORT_ABAC.md`, section 6, `|O| = 0`, and section 8). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ExplodeSharp (pw)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

lemma cutOk_seven (h : 9 ≤ n) : CutOk n 7 (7 * n - 21) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨by omega, ?_, fun i h1 h2 => ?_⟩
  · have : 7 * (9 + m) - 21 = 42 + 7 * m := by omega
    rw [this]; nlinarith
  · have h3 : i ≤ 12 := by omega
    interval_cases i <;> omega

lemma cutOk_five : CutOk 7 5 25 :=
  ⟨by norm_num, by norm_num, fun i h1 h2 => by have h3 : i ≤ 8 := by omega
                                               interval_cases i <;> omega⟩

lemma cutOk_four : CutOk 5 4 14 :=
  ⟨by norm_num, by norm_num, fun i h1 h2 => by have h3 : i ≤ 6 := by omega
                                               interval_cases i <;> omega⟩

/-- The arithmetic of a set of single vertices. -/
lemma zero_arith {n s p r q : ℕ} {cl ch c c' g m : ℚ} (hn : n = 5 ∨ n = 7 ∨ 9 ≤ n)
    (hg : 1 ≤ g) (hg5 : n = 5 → 19 / 10 ≤ g ∨ p ≤ 2) (hm : m * (2 * n - 2) = n - g)
    (hT : ch ≤ (2 * n - 2) * p) (h3 : 3 ≤ s + p)
    (hr : 1 ≤ r) (hq : 2 * q ≤ r) (hp : p + q = n) (ht : 2 * n + 1 ≤ s + 2 * p + r)
    (hl : 0 ≤ cl) (hh : 0 ≤ ch)
    (A1 : (s : ℚ) * (2 * n + 1 - (s + 2 * p)) ≤ 2 * cl) (A2 : (p : ℚ) * (2 * n - (s + 2 * p)) ≤ ch)
    (D : 2 * (r * n) - q - 3 / 2 * (r * (r - 1)) ≤ cl + ch)
    (C : CF n (s + 2 * p) p r q c) (hc : c ≤ cl + ch)
    (L : CF n s 0 (2 * p + r) n c') (hc' : c' ≤ cl + ((2 * n - 2) * p - ch)) :
    (if (s + p) % 2 = 1 then (n : ℚ) else 2 * n) ≤ cl + g * p + m * ch := by
  have hpQ : (p : ℚ) + q = n := by exact_mod_cast hp
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hs0 : (0 : ℚ) ≤ s := by positivity
  have hn5 : (5 : ℚ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
  have need : (if (s + p) % 2 = 1 then (n : ℚ) else 2 * n) ≤ 2 * n := by split_ifs <;> linarith
  -- a larger loss pays more
  have mono : ∀ g' m' : ℚ, g' ≤ g → m' * (2 * n - 2) = n - g' → g' * p + m' * ch ≤ g * p + m * ch := by
    intro g' m' h1 h2
    have h3 : (0 : ℚ) < 2 * n - 2 := by linarith
    refine le_of_mul_le_mul_right ?_ h3
    have h4 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hT)
    have e1 : (g * p + m * ch) * (2 * n - 2) = g * p * (2 * n - 2) + ch * (n - g) := by rw [← hm]; ring
    have e2 : (g' * p + m' * ch) * (2 * n - 2) = g' * p * (2 * n - 2) + ch * (n - g') := by rw [← h2]; ring
    rw [e1, e2]; linarith
  have mono1 := mono 1 (1 / 2) hg (by ring)
  suffices (if (s + p) % 2 = 1 then (n : ℚ) else 2 * n) ≤ cl + p + ch / 2 ∨
      (if (s + p) % 2 = 1 then (n : ℚ) else 2 * n) ≤ cl + g * p + m * ch by
    rcases this with h | h <;> linarith
  by_cases h6 : r ≤ 5
  · left
    refine need.trans ?_
    have hqr : q ≤ 2 := by omega
    interval_cases r <;> interval_cases q <;> first | omega | (push_cast at D hpQ; linarith)
  by_cases h7 : s + 2 * p ≤ 6
  · left
    have hpt : ((s + p : ℕ) : ℚ) * (2 * n + 1 - (s + 2 * p)) ≤ 2 * (cl + p + ch / 2) := by
      push_cast; nlinarith
    have hα : ((s : ℚ) + 2 * p) ≤ 6 := by exact_mod_cast h7
    have h8 : (0 : ℚ) ≤ 2 * n + 1 - (s + 2 * p) := by linarith
    rcases (by omega : s + p = 3 ∨ 4 ≤ s + p) with h | h
    · rw [h] at hpt ⊢; norm_num at hpt ⊢; linarith
    · refine need.trans ?_
      have := mul_le_mul_of_nonneg_right (show (4 : ℚ) ≤ (s + p : ℕ) by exact_mod_cast h) h8
      linarith
  push Not at h6 h7
  rcases hn with rfl | rfl | h9
  · -- n = 5
    have k1 := C.kl 4 14 cutOk_four (by omega) (by omega)
    have k2 := C.kr 4 14 cutOk_four (by omega) (by omega)
    rcases hg5 rfl with hg5 | hg5
    · right
      have mono2 := mono (19 / 10) (31 / 80) hg5 (by norm_num)
      clear mono mono1 A1 A2 D
      rw [add_assoc]
      refine le_trans ?_ (add_le_add_right mono2 cl)
      refine need.trans ?_
      have hp5 : p ≤ 5 := by omega
      obtain rfl : q = 5 - p := by omega
      by_cases hs : 4 ≤ s
      · have k3 := L.kl 4 14 cutOk_four hs (by omega)
        clear C L
        interval_cases p <;> norm_num at k1 k2 k3 hc hc' ⊢ <;> linarith
      · have k3 := L.sl
        clear C L
        interval_cases p <;> first | omega | skip
        all_goals interval_cases s <;> first | omega | (norm_num at k1 k2 k3 hc hc' ⊢; linarith)
    · left
      clear mono mono1 A1 A2 D
      refine need.trans ?_
      obtain rfl : q = 5 - p := by omega
      by_cases hs : 4 ≤ s
      · have k3 := L.kl 4 14 cutOk_four hs (by omega)
        clear C L
        interval_cases p <;> norm_num at k1 k2 k3 hc hc' ⊢ <;> linarith
      · have k3 := L.sl
        clear C L
        interval_cases p <;> first | omega | skip
        all_goals interval_cases s <;> first | omega | (norm_num at k1 k2 k3 hc hc' ⊢; linarith)
  · left
    have k1 := C.kl 5 25 cutOk_five (by omega) (by omega)
    have k2 := C.kr 5 25 cutOk_five (by omega) (by omega)
    clear mono mono1 A1 A2 D
    have hp5 : p ≤ 7 := by omega
    obtain rfl : q = 7 - p := by omega
    refine need.trans ?_
    by_cases hs : 5 ≤ s
    · have k3 := L.kl 5 25 cutOk_five hs (by omega)
      clear C L
      interval_cases p <;> norm_num at k1 k2 k3 hc hc' ⊢ <;> linarith
    · have k3 := L.sl
      clear C L
      interval_cases p <;> first | omega | skip
      all_goals interval_cases s <;> first | omega | (norm_num at k1 k2 k3 hc hc' ⊢; linarith)
  · left
    have k1 := C.kl 7 (7 * n - 21) (cutOk_seven h9) (by omega) (by omega)
    have h9' : (9 : ℚ) ≤ n := by exact_mod_cast h9
    rw [Nat.cast_sub (by omega)] at k1
    push_cast at k1
    refine need.trans ?_
    linarith

section
variable (H : SysO τ w n u)
include H

/-- What a single vertex pays to the set, when `I` are the triples of the set. -/
noncomputable def py (τ : T → Finset V) (w : V → ℕ) (u : ℕ) (g m : ℚ) (I : T → Prop) (x : V) : ℚ :=
  if w x = 1 then ((univ.filter fun t => x ∈ τ t ∧ ¬ I t).card : ℚ) / u
  else g + m * (((univ.filter fun t => x ∈ τ t ∧ ¬ I t).card : ℚ) / u)

/-- **Sets of single vertices are paid.** -/
lemma set_pay (A : Finset V) (I : T → Prop) (hI : ∀ t, I t → τ t ⊆ A) (h3 : 3 ≤ A.card) (hA : A ≠ univ)
    {g m : ℚ} (hg : 1 ≤ g) (hg5 : n = 5 → 19 / 10 ≤ g ∨ pw w A ≤ 2) (hm : m * (2 * n - 2) = n - g) :
    (if A.card % 2 = 1 then (n : ℚ) else 2 * n) ≤ ∑ x ∈ A, py τ w u g m I x := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn5 := H.hn
  set c : V → ℚ := fun x => ((univ.filter fun t => x ∈ τ t ∧ ¬ I t).card : ℚ) / u with hcdef
  have c0 : ∀ x, 0 ≤ c x := fun x => by positivity
  set A0 := A.filter fun x => ¬ w x = 2 with hA0
  set A1 := A.filter fun x => w x = 2 with hA1
  have m0 : ∀ x ∈ A0, x ∈ A ∧ w x = 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact ⟨h1, (H.w12 x).resolve_right h2⟩
  have split : ∀ f : V → ℚ, ∑ x ∈ A, f x = ∑ x ∈ A0, f x + ∑ x ∈ A1, f x := fun f => by
    rw [add_comm]; exact (sum_filter_add_sum_filter_not A _ f).symm
  have hcard : A0.card + A1.card = A.card := by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hp : pw w A = A1.card := rfl
  have hWt : Wt w A = A0.card + 2 * A1.card := by rw [Wt_eq H, hp]; omega
  have hpc := pw_compl (w := w) A
  have hWc := Wt_compl (w := w) A
  have htot := H.tot
  rw [H.two] at hpc
  have hAc : 0 < Aᶜ.card := card_pos.2 (by
    rw [nonempty_iff_ne_empty]; intro h; exact hA (by rw [← compl_compl A, h, compl_empty]))
  have hWc1 := Wt_eq H Aᶜ
  have hpl := pw_le H Aᶜ
  -- triples at a vertex
  have hdeg : ∀ x, c x + ((univ.filter fun t => x ∈ τ t ∧ I t).card : ℚ) / u = n * w x - 2 * (w x - 1) := by
    intro x
    have h1 := card_filter_add_card_filter_not (s := univ.filter fun t => x ∈ τ t) I
    rw [filter_filter, filter_filter] at h1
    have h2 := H.deg x
    have hw1 : 1 ≤ w x := by rcases H.w12 x with h | h <;> omega
    rw [← h1] at h2
    have h2' : (((univ.filter fun t => x ∈ τ t ∧ I t).card : ℚ) + (univ.filter fun t => x ∈ τ t ∧ ¬ I t).card) +
        2 * u * (w x - 1) = u * (n * w x) := by
      have := congrArg (Nat.cast : ℕ → ℚ) h2
      push_cast [Nat.cast_sub hw1] at this; exact this
    simp only [hcdef]
    rw [← add_div, div_eq_iff hu.ne']; linarith
  -- few triples in the set
  have hin : ∀ x ∈ A, 2 * (((univ.filter fun t => x ∈ τ t ∧ I t).card : ℚ) / u) ≤
      w x * (A0.card + 2 * A1.card) - w x * w x := by
    intro x hx
    have h1 : 2 * (univ.filter fun t => x ∈ τ t ∧ I t).card ≤
        ∑ y ∈ A.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
      simp only [card_filter]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun t _ => ?_
      by_cases ht : x ∈ τ t ∧ I t
      swap
      · rw [ite_eq_right ht]; exact Nat.zero_le _
      rw [ite_eq_left ht]
      simp only [ht.1, true_and]
      rw [← card_filter]
      have : (τ t).erase x ⊆ (A.erase x).filter fun y => y ∈ τ t := fun y hy => by
        obtain ⟨h1, h2⟩ := mem_erase.1 hy
        exact mem_filter.2 ⟨mem_erase.2 ⟨h1, hI t ht.2 h2⟩, h2⟩
      have := card_le_card this
      rw [card_erase_of_mem ht.1, H.card3] at this
      omega
    have h2 : 2 * (univ.filter fun t => x ∈ τ t ∧ I t).card + u * (w x * w x) ≤ u * (w x * Wt w A) := by
      rw [Wt, ← add_sum_erase A w hx, mul_add, mul_add, add_comm, mul_sum, mul_sum]
      exact Nat.add_le_add_left (h1.trans (sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm)) _
    rw [hWt] at h2
    have h2' : (2 * (univ.filter fun t => x ∈ τ t ∧ I t).card + u * (w x * w x) : ℚ) ≤
        u * (w x * (A0.card + 2 * A1.card)) := by exact_mod_cast h2
    rw [← mul_div_assoc, div_le_iff₀ hu]; linarith
  have hpay : ∑ x ∈ A, py τ w u g m I x = ∑ x ∈ A0, c x + g * A1.card + m * ∑ x ∈ A1, c x := by
    rw [split, sum_congr rfl fun x hx => (by rw [py, ite_eq_left (m0 x hx).2] : py τ w u g m I x = c x),
      sum_congr (s₁ := A1) rfl fun x hx => (by
        rw [py, ite_eq_right (by rw [(mem_filter.1 hx).2]; norm_num)] : py τ w u g m I x = g + m * c x),
      sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul, add_assoc, mul_comm g]
  rw [hpay, ← hcard]
  -- the sum of all `c`
  have hsum : ∀ B : Finset V, ∑ x ∈ B, c x = (∑ t, if I t then 0 else (B ∩ τ t).card : ℕ) / u := by
    intro B
    simp only [hcdef]
    rw [← sum_div]
    congr 1
    have : ∑ x ∈ B, (univ.filter fun t => x ∈ τ t ∧ ¬ I t).card = ∑ t, if I t then 0 else (B ∩ τ t).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : I t
      · simp [h]
      · simp only [h, not_false_eq_true, and_true, ite_false]
        rw [← card_filter, filter_mem_eq_inter]
    exact_mod_cast this
  have cutB : ∀ B ⊆ A, (cf τ B : ℚ) / u ≤ ∑ x ∈ B, c x + ∑ x ∈ A \ B, (n * w x - 2 * (w x - 1) - c x) := by
    intro B hB
    have e1 : ∑ x ∈ A \ B, (n * w x - 2 * (w x - 1) - c x : ℚ) =
        ((∑ t, if I t then ((A \ B) ∩ τ t).card else 0 : ℕ) : ℚ) / u := by
      rw [sum_congr rfl fun x _ => by rw [← hdeg x, add_sub_cancel_left], ← sum_div]
      congr 1
      have : ∑ x ∈ A \ B, (univ.filter fun t => x ∈ τ t ∧ I t).card =
          ∑ t, if I t then ((A \ B) ∩ τ t).card else 0 := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        by_cases h : I t
        · simp only [h, and_true, ite_true]
          rw [← card_filter, filter_mem_eq_inter]
        · simp [h]
      exact_mod_cast this
    rw [e1, hsum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hu.le
    norm_cast
    rw [cf, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    split_ifs with h h2
    · obtain ⟨-, y, hy, hyB⟩ := h
      rw [zero_add]
      exact card_pos.2 ⟨y, mem_inter.2 ⟨mem_sdiff.2 ⟨hI t h2 hy, hyB⟩, hy⟩⟩
    · obtain ⟨⟨y, hy, hyB⟩, -⟩ := h
      rw [add_zero]
      exact card_pos.2 ⟨y, mem_inter.2 ⟨hyB, hy⟩⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have a0 : ∀ B : Finset V, 0 ≤ ∑ x ∈ B, c x := fun B => sum_nonneg fun x _ => c0 x
  refine zero_arith (n := n) (s := A0.card) (p := A1.card) (r := Wt w Aᶜ) (q := pw w Aᶜ)
    (c := cf τ A / u) (c' := cf τ A0 / u) (by obtain ⟨j, hj⟩ := H.odd; omega) hg hg5 hm ?_ (by omega) (by omega) (by omega)
    (by omega) (by omega) (a0 _) (a0 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have k1 := hdeg x
    rw [(mem_filter.1 hx).2] at k1; push_cast at k1
    have : (0 : ℚ) ≤ ((univ.filter fun t => x ∈ τ t ∧ I t).card : ℚ) / u := by positivity
    linarith
  · have := card_nsmul_le_sum A0 c ((2 * n + 1 - (A0.card + 2 * A1.card)) / 2) fun x hx => by
      obtain ⟨h1, h2⟩ := m0 x hx
      have k1 := hdeg x; have k2 := hin x h1
      rw [h2] at k1 k2; push_cast at k1 k2; linarith
    rw [nsmul_eq_mul] at this; linarith
  · have := card_nsmul_le_sum A1 c (2 * n - (A0.card + 2 * A1.card)) fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      have k1 := hdeg x; have k2 := hin x h1
      rw [h2] at k1 k2; push_cast at k1 k2; linarith
    rwa [nsmul_eq_mul] at this
  · rw [← split, hsum]
    obtain ⟨h1, h2⟩ := counts H Aᶜ
    have h5 : 4 * ∑ t, (Aᶜ ∩ τ t).card ≤ 2 * (∑ t, if I t then 0 else (A ∩ τ t).card) +
        3 * ∑ t, ((Aᶜ ∩ τ t).card * (Aᶜ ∩ τ t).card - (Aᶜ ∩ τ t).card) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      have h6 : (A ∩ τ t).card + (Aᶜ ∩ τ t).card = 3 := by
        rw [← H.card3 t, ← card_union_of_disjoint]
        · congr 1; rw [← union_inter_distrib_right, union_compl, univ_inter]
        · exact disjoint_left.2 fun x h h' => mem_compl.1 (mem_inter.1 h').1 (mem_inter.1 h).1
      split_ifs with h
      · have : Aᶜ ∩ τ t = ∅ := by
          ext x; simp only [mem_inter, mem_compl, notMem_empty, iff_false, not_and]
          exact fun h1 h2 => h1 (hI t h h2)
        rw [this]; simp
      · generalize (Aᶜ ∩ τ t).card = m at *
        have : m ≤ 3 := by omega
        have h7 : (A ∩ τ t).card = 3 - m := by omega
        rw [h7]
        interval_cases m <;> omega
    generalize ∑ t, (Aᶜ ∩ τ t).card = a at *
    generalize ∑ t, ((Aᶜ ∩ τ t).card * (Aᶜ ∩ τ t).card - (Aᶜ ∩ τ t).card) = b at *
    generalize (∑ t, if I t then 0 else (A ∩ τ t).card) = d at *
    have h1' : (a + 2 * u * pw w Aᶜ : ℚ) = u * (n * Wt w Aᶜ) := by exact_mod_cast h1
    have h2' : (b + u * (Wt w Aᶜ + 2 * pw w Aᶜ) : ℚ) ≤ u * (Wt w Aᶜ * Wt w Aᶜ) := by exact_mod_cast h2
    have h3' : (4 * a : ℚ) ≤ 2 * d + 3 * b := by exact_mod_cast h5
    rw [le_div_iff₀ hu]
    nlinarith
  · have := H.cf A
    rwa [hWt] at this
  · have := cutB A Subset.rfl
    rw [Finset.sdiff_self, sum_empty, add_zero, split] at this; exact this
  · have h1 := H.cf A0
    have h2 : pw w A0 = 0 := by
      rw [pw, card_eq_zero, filter_eq_empty_iff]; intro x hx h; have := (m0 x hx).2; omega
    have h3 := Wt_compl (w := w) A0
    have h4 := pw_compl (w := w) A0
    have h5 := Wt_eq H A0
    rw [H.two] at h4
    rw [h5, h2, add_zero, show pw w A0ᶜ = n by omega,
      show Wt w A0ᶜ = 2 * A1.card + Wt w Aᶜ by omega] at h1
    exact_mod_cast h1
  · have h1 := cutB A0 (filter_subset _ _)
    have h2 : A \ A0 = A1 := by
      ext x; simp only [hA0, hA1, mem_sdiff, mem_filter]; tauto
    rw [h2] at h1
    have h3 : ∑ x ∈ A1, (n * w x - 2 * (w x - 1) - c x : ℚ) = (2 * n - 2) * A1.card - ∑ x ∈ A1, c x := by
      rw [sum_sub_distrib]
      congr 1
      rw [sum_congr rfl fun x hx => (by rw [(mem_filter.1 hx).2]; push_cast; ring :
        (n * w x - 2 * (w x - 1) : ℚ) = 2 * n - 2), sum_const, nsmul_eq_mul, mul_comm]
    rwa [h3] at h1

end

end StraightOdd
