import StraightOdd.Pay

/-! The facts about a block that are used to show that it is paid (`SHORT_ABAC.md`, section 4,
(A) to (D)). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (two_q_le ct_le_sz' split_parts' kk pp tt gX pp_le cT_zero tt_eq sing sz_one_inj
  pair_sum erase_sum)
open ExplodeSharp (pw)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

/-- The bounds for a cut with weight `i` and `pi` heavy vertices on one side and `j`, `pj` on the other. -/
structure CF (n i pi j pj : ℕ) (c : ℚ) : Prop where
  sl : (i : ℚ) * (2 * n + 1 - i) / 2 - pi ≤ c
  sr : (j : ℚ) * (2 * n + 1 - j) / 2 - pj ≤ c
  kl : ∀ k C : ℕ, CutOk n k C → k ≤ i → k ≤ j + 1 → (C : ℚ) - pi ≤ c
  kr : ∀ k C : ℕ, CutOk n k C → k ≤ j → k ≤ i + 1 → (C : ℚ) - pj ≤ c

lemma CF.symm {n i pi j pj : ℕ} {c : ℚ} (h : CF n i pi j pj c) : CF n j pj i pi c :=
  ⟨h.sr, h.sl, h.kr, h.kl⟩

lemma SysO.cf (H : SysO τ w n u) (A : Finset V) :
    CF n (Wt w A) (pw w A) (Wt w Aᶜ) (pw w Aᶜ) (cf τ A / u) := by
  refine ⟨cut_small H A, ?_, fun k C h h1 h2 => cut_k H h h1 h2, fun k C h h1 h2 => ?_⟩
  · have := cut_small H Aᶜ; rwa [cf_compl] at this
  · have := cut_k H h (A := Aᶜ) h1 (by rwa [compl_compl]); rwa [cf_compl] at this

section
variable (H : SysO τ w n u) {e : ℕ} (N : Normal τ e) (σ : Scheme n)

/-- The vertices of some parts. -/
noncomputable def fb (Q : Finset N.P) : Finset V := univ.filter fun x => N.π x ∈ Q

omit [Fintype T] in
lemma fb_compl (Q : Finset N.P) : (fb N Q)ᶜ = fb N Qᶜ := by ext x; simp [fb]

lemma pw_fb (Q : Finset N.P) : pw w (fb N Q) = ∑ Y ∈ Q, pp N w Y := by
  simp only [pw, pp, fb]
  rw [← card_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
    hYZ ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨Y, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩⟩

include H

lemma wt_fb (Q : Finset N.P) : Wt w (fb N Q) = ∑ Y ∈ Q, (ss N w Y + 2 * pp N w Y) := by
  have h : ∀ Y, ss N w Y + 2 * pp N w Y = kk N w Y := fun Y => by
    have := pp_le (w := w) N Y
    rw [kk_eq H]; unfold ss; omega
  simp only [h, kk, Wt, fb]
  rw [← sum_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
    hYZ ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨Y, h1, h2⟩ => h2 ▸ h1⟩

lemma dg_eq (Y : N.P) : dg N u Y = n * (ss N w Y + 2 * pp N w Y) - 2 * pp N w Y := by
  rw [dg, (part_X H N Y).2.1, ss_eq H N Y]; ring

/-- Triples of a part in a block. -/
lemma T_bd (B : Finset N.P) (Y : N.P) : (0 : ℚ) ≤ cT N B Y / u ∧ (0 : ℚ) ≤ cQ N Y / u ∧
    (cT N B Y / u + 2 * (cQ N Y / u) : ℚ) ≤ dg N u Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  refine ⟨by positivity, by positivity, ?_⟩
  have h6 : cT N B Y + 2 * cQ N Y ≤ ∑ t, ct N Y t := by
    rw [cT, cQ, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h1 : Y ∈ im N t
    · by_cases h3 : In3 N B t
      · have := ct_one H.card3 N h1 h3.1
        simp [h3, this]
      · simp only [h3, ite_false]
        split_ifs <;> omega
    · simp [ct_zero N h1]
  rw [dg, mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h6) hu.le

/-- **(C).** The cut around some parts `Q` of a block. -/
lemma cut_gen {B Q R : Finset N.P} (hQR : Q ∪ R = B) :
    (cf τ (fb N Q) / u : ℚ) ≤ ∑ Y ∈ Q, (dg N u Y - cT N B Y / u - cQ N Y / u) + ∑ Y ∈ R, (cT N B Y / u : ℚ) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have key : cf τ (fb N Q) + ∑ Y ∈ Q, (cT N B Y + cQ N Y) ≤ ∑ Y ∈ Q, ∑ t, ct N Y t + ∑ Y ∈ R, cT N B Y := by
    have e1 : ∑ Y ∈ Q, (cT N B Y + cQ N Y) =
        ∑ t, ∑ Y ∈ Q, ((if In3 N B t then ct N Y t else 0) + if ct N Y t = 2 then 1 else 0) := by
      rw [sum_comm]; exact sum_congr rfl fun Y _ => by rw [cT, cQ, sum_add_distrib]
    have e2 : ∑ Y ∈ R, cT N B Y = ∑ t, ∑ Y ∈ R, if In3 N B t then ct N Y t else 0 := sum_comm
    rw [e1, e2, sum_comm (s := Q), cf, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h3 : In3 N B t
    · simp only [h3, ite_true]
      have h4 : ∑ Y ∈ Q, (ct N Y t + if ct N Y t = 2 then 1 else 0) = ∑ Y ∈ Q, ct N Y t := by
        refine sum_congr rfl fun Y _ => ?_
        by_cases h1 : Y ∈ im N t
        · rw [ct_one H.card3 N h1 h3.1]; simp
        · simp [ct_zero N h1]
      rw [h4, add_comm]
      refine Nat.add_le_add_left ?_ _
      split_ifs with h
      · obtain ⟨-, y, hy, hyQ⟩ := h
        simp only [fb, mem_filter, mem_univ, true_and] at hyQ
        have hyB := h3.2 ((mem_im N).2 ⟨y, hy, rfl⟩)
        rw [← hQR, mem_union] at hyB
        exact one_le_sum N hy (hyB.resolve_left hyQ)
      · exact Nat.zero_le _
    · simp only [h3, ite_false, zero_add, sum_const_zero, add_zero]
      have h4 : ∀ Y, (if ct N Y t = 2 then 1 else 0) ≤ ct N Y t := fun Y => by split_ifs <;> omega
      split_ifs with h
      · obtain ⟨⟨x, hx, hxQ⟩, -⟩ := h
        simp only [fb, mem_filter, mem_univ, true_and] at hxQ
        rw [← add_sum_erase _ _ hxQ, ← add_sum_erase _ (fun Y => ct N Y t) hxQ]
        have h5 := sum_le_sum fun Y (_ : Y ∈ Q.erase (N.π x)) => h4 Y
        have h6 := (ct_pos N).2 ((mem_im N).2 ⟨x, hx, rfl⟩)
        have h7 : 1 + (if ct N (N.π x) t = 2 then 1 else 0) ≤ ct N (N.π x) t := by split_ifs <;> omega
        omega
      · rw [zero_add]; exact sum_le_sum fun Y _ => h4 Y
  have key' : (cf τ (fb N Q) + ∑ Y ∈ Q, ((cT N B Y : ℚ) + cQ N Y) : ℚ) ≤
      ∑ Y ∈ Q, ((∑ t, ct N Y t : ℕ) : ℚ) + ∑ Y ∈ R, (cT N B Y : ℚ) := by exact_mod_cast key
  have h1 := div_le_div_of_nonneg_right key' hu.le
  rw [add_div, add_div, sum_div, sum_div, sum_div] at h1
  simp only [add_div] at h1
  rw [sum_add_distrib] at h1
  simp only [dg, sum_sub_distrib]
  linarith

/-- The triples of a block at a single vertex that meet both other parts. -/
lemma few_both {B S O : Finset N.P} (hS : ∀ Y ∈ S, sz N Y = 1) (hO2 : ∀ Y ∈ O, 2 ≤ sz N Y) {y : V}
    (hy : N.π y ∈ S) {Z : N.P} (hZ : Z ∈ O) :
    ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u ≤
      w y * (ss N w Z + 2 * pp N w Z : ℕ) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set F := univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t with hF
  have h6 : F.card ≤ ∑ z ∈ univ.filter fun z => N.π z = Z,
      (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card := by
    refine (card_le_card fun t ht => ?_).trans card_biUnion_le
    obtain ⟨-, -, h7, -, h8⟩ := mem_filter.1 ht
    obtain ⟨z, hz, hzZ⟩ := (mem_im N).1 (h8 hZ)
    exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, hzZ⟩, mem_filter.2 ⟨mem_univ _, h7, hz⟩⟩
  have h7 : ∑ z ∈ univ.filter fun z => N.π z = Z,
      (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card ≤ u * (w y * kk N w Z) := by
    rw [kk, mul_sum, mul_sum]
    refine sum_le_sum fun z hz => H.cod y z ?_
    rintro rfl
    have h1 := hS _ hy
    have h2 := hO2 _ hZ
    rw [(mem_filter.1 hz).2] at h1
    omega
  have h8 : kk N w Z = ss N w Z + 2 * pp N w Z := by
    have := pp_le (w := w) N Z
    rw [kk_eq H]; unfold ss; omega
  rw [h8] at h7
  have h9 : (F.card : ℚ) ≤ u * (w y * (ss N w Z + 2 * pp N w Z : ℕ)) := by exact_mod_cast h6.trans h7
  rw [div_le_iff₀ hu]; linarith

/-- **The single vertices of a block.** `s` and `p` are the numbers of light and heavy ones, `cl` and
`ch` the numbers of triples that are not in the block. -/
lemma singles {B S O : Finset N.P} (hSO : S ∪ O = B) (hdis : Disjoint S O) (hS : ∀ Y ∈ S, sz N Y = 1)
    (hO2 : ∀ Y ∈ O, 2 ≤ sz N Y) (hO : O.card ≤ 2)
    (x : N.P → ℚ) (hx : ∀ Y ∈ S, Sh N σ w u B Y (x Y)) : ∃ s p : ℕ, ∃ cl ch : ℚ,
      s + p = S.card ∧ Wt w (fb N S) = s + 2 * p ∧ pw w (fb N S) = p ∧ 0 ≤ cl ∧ 0 ≤ ch ∧
      (p = 0 → ch = 0) ∧ (s = 0 → cl = 0) ∧ ch ≤ (2 * n - 2) * p ∧
      ∑ Y ∈ S, (dg N u Y - cT N B Y / u - cQ N Y / u) = cl + ch ∧
      cl + σ.γ * p + σ.μ * ch ≤ ∑ Y ∈ S, x Y ∧
      (∀ δ : ℕ, (O.card = 2 → ∃ Z ∈ O, ss N w Z + 2 * pp N w Z ≤ δ) →
        (s : ℚ) * (n + 1 - (s + 2 * p) - δ) ≤ cl ∧ 2 * (p : ℚ) * (n + 1 - (s + 2 * p) - δ) ≤ ch) ∧
      ∃ c : ℚ, CF n s 0 (Wt w univ - s) n c ∧
        c ≤ cl + ((2 * n - 2) * p - ch) + ∑ Y ∈ O, (cT N B Y / u : ℚ) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set S0 := S.filter fun Y => pp N w Y = 0 with hS0
  set S1 := S.filter fun Y => ¬ pp N w Y = 0 with hS1
  have m0 : ∀ Y ∈ S0, Y ∈ S ∧ sz N Y = 1 ∧ pp N w Y = 0 ∧ ss N w Y = 1 := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    have := hS Y h1
    exact ⟨h1, this, h2, by unfold ss; omega⟩
  have m1 : ∀ Y ∈ S1, Y ∈ S ∧ sz N Y = 1 ∧ pp N w Y = 1 ∧ ss N w Y = 0 := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    have := hS Y h1
    have := pp_le (w := w) N Y
    exact ⟨h1, by omega, by omega, by unfold ss; omega⟩
  have hq : ∀ Y ∈ S, (cQ N Y / u : ℚ) = 0 := fun Y hY => by
    have : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; have := hS Y hY; omega)
    rw [this]; simp
  have split : ∀ f : N.P → ℚ, ∑ Y ∈ S, f Y = ∑ Y ∈ S0, f Y + ∑ Y ∈ S1, f Y := fun f =>
    (sum_filter_add_sum_filter_not S _ f).symm
  have splitN : ∀ f : N.P → ℕ, ∑ Y ∈ S, f Y = ∑ Y ∈ S0, f Y + ∑ Y ∈ S1, f Y := fun f =>
    (sum_filter_add_sum_filter_not S _ f).symm
  let C : N.P → ℚ := fun Y => dg N u Y - cT N B Y / u - cQ N Y / u
  have C0 : ∀ Y ∈ S, 0 ≤ C Y := fun Y hY => by
    obtain ⟨h1, h2, h3⟩ := T_bd H N B Y
    have := hq Y hY
    simp only [C]; linarith
  have hW : Wt w (fb N S) = S0.card + 2 * S1.card := by
    rw [wt_fb H, splitN, sum_congr rfl fun Y hY => by rw [(m0 Y hY).2.2.1, (m0 Y hY).2.2.2],
      sum_congr (s₁ := S1) rfl fun Y hY => by rw [(m1 Y hY).2.2.1, (m1 Y hY).2.2.2], sum_const, sum_const]
    simp [mul_comm]
  have hsh : ∀ Y ∈ S0, C Y ≤ x Y := fun Y hY => by
    obtain ⟨h1, h2, h3, h4⟩ := m0 Y hY
    have := (hx Y h1).light h2 h3
    simp only [C, hq Y h1, dg_eq H N, h3, h4]; push_cast; linarith
  have hsh1 : ∀ Y ∈ S1, σ.γ + σ.μ * C Y ≤ x Y := fun Y hY => by
    obtain ⟨h1, h2, h3, h4⟩ := m1 Y hY
    have := (hx Y h1).heavy h2 h3
    simp only [C, hq Y h1, dg_eq H N, h3, h4]; push_cast
    refine le_trans (le_of_eq ?_) this; ring
  refine ⟨S0.card, S1.card, ∑ Y ∈ S0, C Y, ∑ Y ∈ S1, C Y, ?_, hW, ?_, sum_nonneg fun Y hY => C0 Y (m0 Y hY).1,
    sum_nonneg fun Y hY => C0 Y (m1 Y hY).1, fun h => by rw [card_eq_zero.1 h, sum_empty],
    fun h => by rw [card_eq_zero.1 h, sum_empty], ?_, split C, ?_, ?_, ?_⟩
  · exact card_filter_add_card_filter_not _
  · rw [pw_fb, splitN, sum_congr rfl fun Y hY => (m0 Y hY).2.2.1,
      sum_congr (s₁ := S1) rfl fun Y hY => (m1 Y hY).2.2.1]
    simp
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun Y hY => ?_
    obtain ⟨h1, h2, h3, h4⟩ := m1 Y hY
    have h5 := (T_bd H N B Y).1
    simp only [C, hq Y h1, dg_eq H N, h3, h4]; push_cast; linarith
  · rw [split x, add_assoc]
    refine add_le_add (sum_le_sum hsh) ?_
    have := sum_le_sum hsh1
    rw [sum_add_distrib, sum_const, ← mul_sum, nsmul_eq_mul] at this
    linarith
  · intro δ hδ
    have key : ∀ Y ∈ S, (ss N w Y + 2 * pp N w Y : ℚ) * (n + 1 - (S0.card + 2 * S1.card) - δ) ≤ C Y := by
      intro Y hY
      obtain ⟨y, rfl⟩ := N.surj Y
      have h1 := T_le H N hSO hS hO hY
      have h2 : ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u ≤
          w y * δ := by
        by_cases h3 : O.card = 2
        · obtain ⟨Z, hZ, hZδ⟩ := hδ h3
          refine (few_both H N hS hO2 hY hZ).trans ?_
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hZδ) (by positivity)
        · have : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t) = ∅ :=
            filter_eq_empty_iff.2 fun t _ h => h3 h.2.2.1
          rw [this, card_empty]; simp; positivity
      have h3 : w y = ss N w (N.π y) + 2 * pp N w (N.π y) := by
        have h5 := wt_fb H N {N.π y}
        rw [sum_singleton] at h5
        rw [← h5, Wt]
        have h6 : fb N {N.π y} = {y} := by
          ext z
          simp only [fb, mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => sz_one_inj N (hS _ hY) h, fun h => h ▸ rfl⟩
        rw [h6, sum_singleton]
      have h4 : ((∑ x ∈ univ.filter fun x => N.π x ∈ S, w x : ℕ) : ℚ) = S0.card + 2 * S1.card := by
        have : (∑ x ∈ univ.filter fun x => N.π x ∈ S, w x) = S0.card + 2 * S1.card := hW
        rw [this]; push_cast; ring
      rw [h4] at h1
      have h7 := dg_eq H N (N.π y)
      have h8 := hq _ hY
      simp only [C]
      rw [h7, h8]
      by_cases h9 : pp N w (N.π y) = 0
      · obtain ⟨-, -, -, h10⟩ := m0 _ (mem_filter.2 ⟨hY, h9⟩)
        rw [h3, h9, h10] at h1 h2
        rw [h9, h10]
        push_cast at h1 h2 ⊢; linarith
      · obtain ⟨-, -, h9, h10⟩ := m1 _ (mem_filter.2 ⟨hY, h9⟩)
        rw [h3, h9, h10] at h1 h2
        rw [h9, h10]
        push_cast at h1 h2 ⊢; linarith
    constructor
    · have := card_nsmul_le_sum S0 C _ fun Y hY => by
        have := key Y (m0 Y hY).1
        rwa [(m0 Y hY).2.2.1, (m0 Y hY).2.2.2] at this
      rw [nsmul_eq_mul] at this
      refine le_trans (le_of_eq ?_) this; push_cast; ring
    · have := card_nsmul_le_sum S1 C _ fun Y hY => by
        have := key Y (m1 Y hY).1
        rwa [(m1 Y hY).2.2.1, (m1 Y hY).2.2.2] at this
      rw [nsmul_eq_mul] at this
      refine le_trans (le_of_eq ?_) this; push_cast; ring
  · refine ⟨cf τ (fb N S0) / u, ?_, ?_⟩
    · have h1 := H.cf (fb N S0)
      have h2 : Wt w (fb N S0) = S0.card := by
        rw [wt_fb H, sum_congr rfl fun Y hY => by rw [(m0 Y hY).2.2.1, (m0 Y hY).2.2.2]]; simp
      have h3 : pw w (fb N S0) = 0 := by
        rw [pw_fb, sum_congr rfl fun Y hY => (m0 Y hY).2.2.1]; simp
      have h4 := Wt_compl (w := w) (fb N S0)
      have h5 := pw_compl (w := w) (fb N S0)
      rw [H.two] at h5
      rw [h2, h3, show Wt w (fb N S0)ᶜ = Wt w univ - S0.card by omega,
        show pw w (fb N S0)ᶜ = n by omega] at h1
      exact h1
    · have h1 := cut_gen H N (B := B) (Q := S0) (R := S1 ∪ O) (by
        rw [← union_assoc, ← hSO]; congr 1; exact filter_union_filter_not_eq _ _)
      have h2 : Disjoint S1 O := disjoint_of_subset_left (filter_subset _ _) hdis
      rw [sum_union h2] at h1
      have h3 : ∑ Y ∈ S1, (cT N B Y / u : ℚ) = (2 * n - 2) * S1.card - ∑ Y ∈ S1, C Y := by
        rw [eq_sub_iff_add_eq, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun Y hY => ?_
        obtain ⟨h1, h2, h3, h4⟩ := m1 Y hY
        simp only [C, hq Y h1, dg_eq H N, h3, h4]; push_cast; ring
      rw [h3] at h1
      linarith

end

end StraightOdd
