import OrderFive.Checked.PowerA
import OrderFive.Checked.PowerB
import OrderFive.Checked.PowerC
import OrderFive.Checked.PowerD

/-! 14 of the 16 words of `Place.lean` are never a power of `abac`, unless there is a Hamilton cycle
(sections 9a and 11 of `lovasz/order5/ORDER5.md`). -/

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase

section
variable {G : Type u} [Group G] {a b c : G}

lemma tpow_false (k : ℕ) : ev a b c (tpow false k) = turn a b c ^ k := by
  induction k with
  | zero => simp [tpow]
  | succ k ih =>
    rw [pow_succ', ← ih, tpow, List.replicate_succ, List.flatten_cons, ev_append]
    simp [ev_cons, turn, tpow, mul_assoc]

lemma tpow_true (I : TheoremD.Invs a b c) (k : ℕ) : ev a b c (tpow true k) = (turn a b c ^ k)⁻¹ := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  induction k with
  | zero => simp [tpow]
  | succ k ih =>
    rw [pow_succ, mul_inv_rev, ← ih, tpow, List.replicate_succ, List.flatten_cons, ev_append]
    simp [ev_cons, turn, tpow, mul_assoc, ia, ib, ic]

lemma ev_commW (I : TheoremD.Invs a b c) (u v : List ℕ) :
    ev a b c (commW u v) = ev a b c u * ev a b c v * (ev a b c u)⁻¹ * (ev a b c v)⁻¹ := by
  rw [commW, ev_append, ev_append, ev_append, ev_rev I, ev_rev I]; simp only [mul_assoc]

lemma ev_tw : ev a b c tw = turn a b c := by simp [tw, ev_cons, turn, mul_assoc]

variable [Fintype G] [DecidableEq G] (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
include O X

/-- the relators `rel1` hold -/
lemma six_ok {v : List ℕ} {i j : ℤ} (h : Act (turn a b c) (ev a b c v) j) (h' : Act (turn a b c) (ev a b c v)⁻¹ i)
    (hx : Act (turn a b c) (ev a b c x0) (-1)) : ∀ w ∈ six v, ev a b c w = 1 := by
  have I := O.I
  have hc : Act (turn a b c) (ev a b c [2]) (-1) := by
    have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
    have := cc_t I 1
    rw [zpow_one] at this
    simpa [Act, ev_cons, ic] using this
  have hs : Act (turn a b c) (ev a b c [0, 1, 0]) (-1) := by
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
    have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
    have := ss_t I 1
    rw [zpow_one] at this
    simpa [Act, ev_cons, ia, ib, mul_assoc] using this
  have h1 : Act (turn a b c) (ev a b c []) 1 := by simp [Act]
  have hxc : Act (turn a b c) (ev a b c (x0 ++ [2])) 1 := by rw [ev_append]; exact hx.mul hc
  intro w hw
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at hw
  have e : ∀ y y' : List ℕ, ev a b c (conW v y y') = (ev a b c v * (ev a b c y * ((ev a b c v)⁻¹ * ev a b c y'))) * turn a b c *
      (ev a b c v * (ev a b c y * ((ev a b c v)⁻¹ * ev a b c y')))⁻¹ * (turn a b c)⁻¹ := fun y y' => by
    rw [conW, ev_commW I, ev_tw]; simp only [ev_append, ev_rev I]
  rcases hw with rfl | rfl | rfl <;> rw [e]
  · exact Act.con (by norm_num) h h' hxc h1
  · exact Act.con (by norm_num) h h' hc hc
  · exact Act.con (by norm_num) h h' hs hs

/-- **W1 and W2 never hold.** -/
theorem no_W {r : ℕ} (hr : r = 12 ∨ r = 13) : ¬ Holds a b c r := by
  rintro ⟨n, hn⟩
  have I := O.I
  have hR := invRel_spec I hn
  have hx : ev a b c xtW = 1 := by
    rcases hr with rfl | rfl
    exacts [xt12 O hR, xt13 O hR]
  have hg : ev a b c (gpW r) = 1 := by
    rcases hr with rfl | rfl
    exacts [gp12 O hR, gp13 O hR]
  rw [xtW, ev_append, ev_append, ev_append, ev_rev I, ev_tw] at hx
  rw [gpW, ev_append, ev_append, ev_append, ev_rev I, ev_tw, hn] at hg
  have ax : Act (turn a b c) (ev a b c x0) (-1) := by
    rw [Act, zpow_neg, zpow_one]; refine eq_inv_of_mul_eq_one_left ?_; rw [← hx]; simp only [mul_assoc]
  obtain ⟨⟨j, hj⟩, i, hi⟩ := Act.of_pow (g := ev a b c (gW r)) (t := turn a b c) (n := n) (by
    refine eq_inv_of_mul_eq_one_left ?_; rw [← hg]; simp only [mul_assoc])
  have hs : ev a b c (sW r) = turn a b c ^ (n - 1) := by
    rw [sW, ev_append, hn, show ([2, 0, 1, 0] : List ℕ) = tpow true 1 by rfl, tpow_true I, pow_one, zpow_sub_one]
  have hz : ev a b c (zW r) = turn a b c ^ (2 * (n - 1)) := by rw [zW, ev_append, hs, ← zpow_add]; ring_nf
  have R1 : ∀ v ∈ rel1 r, ev a b c v = 1 := by
    intro v hv
    rw [rel1, List.mem_append, List.mem_append] at hv
    rcases hv with hv | hv | hv
    · exact hR v hv
    · exact six_ok O X hj hi ax v hv
    · rcases hr with rfl | rfl
      · refine six_ok O X (v := (gW 12).reverse) (i := j) (j := i) ?_ ?_ ax v hv
        · rw [ev_rev I]; exact hi
        · rw [ev_rev I, inv_inv]; exact hj
      · simp at hv
  have h4 : ev a b c (zW r) * ev a b c (zW r) = 1 := by
    have : ev a b c (zW r ++ zW r) ∈ Subgroup.closure {b, c} := by
      rcases hr with rfl | rfl
      exacts [fourth12 O R1, fourth13 O R1]
    rw [ev_append, hz, ← zpow_add] at this
    rw [hz, ← zpow_add]; exact pow_mem_D O X this
  have R2' : ∀ v ∈ rel2 r, ev a b c v = 1 := by
    intro v hv
    rw [rel2, List.mem_append] at hv
    rcases hv with hv | hv
    · exact R1 v hv
    · rw [hz] at h4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> rw [ev_commW I, hz]
      exacts [hj.invol h4, ax.invol h4]
  have h2 : ev a b c (zW r) = 1 := by
    have : ev a b c (zW r) ∈ Subgroup.closure {b, c} := by
      rcases hr with rfl | rfl
      exacts [second12 O R2', second13 O R2']
    rw [hz] at this ⊢; exact pow_mem_D O X this
  have R3 : ∀ v ∈ rel3 r, ev a b c v = 1 := by
    intro v hv
    rw [rel3, List.mem_append] at hv
    rcases hv with hv | hv
    · exact hR v hv
    · have h3 := h2
      rw [zW, ev_append, hs] at h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact h2
      · rw [ev_commW I, hs]; exact hj.invol h3
      · rw [ev_commW I, hs]; exact ax.invol h3
  rcases hr with rfl | rfl
  exacts [last12 O R3, last13 O R3]

lemma ten {r : ℕ} (ht : ev a b c (tpow false 10) ∈ Subgroup.closure {b, c}) (h : Holds a b c r) :
    ∃ s k, ((s = true ∧ k < 5) ∨ (s = false ∧ 1 ≤ k ∧ k < 6)) ∧ ∀ v ∈ powW r s k, ev a b c v = 1 := by
  obtain ⟨n, hn⟩ := h
  have h10 : turn a b c ^ (10 : ℤ) = 1 := by
    rw [tpow_false, ← zpow_natCast] at ht
    exact pow_mem_D O X ht
  have e : turn a b c ^ n = turn a b c ^ ((n + 5) % 10 - 5) := by
    conv_lhs => rw [show n = ((n + 5) % 10 - 5) + 10 * ((n + 5) / 10) by omega, zpow_add, zpow_mul, h10, one_zpow, mul_one]
  rw [e] at hn
  generalize hk : (n + 5) % 10 - 5 = k at hn
  rcases lt_or_ge k 0 with h0 | h0
  · refine ⟨false, (-k).toNat, Or.inr ⟨rfl, by omega, by omega⟩, fun v hv => ?_⟩
    rw [List.mem_singleton.1 hv, ev_append, hn, tpow_false, ← zpow_natCast, ← zpow_add,
      show k + ((-k).toNat : ℤ) = 0 by omega, zpow_zero]
  · refine ⟨true, k.toNat, Or.inl ⟨rfl, by omega⟩, fun v hv => ?_⟩
    rw [List.mem_singleton.1 hv, ev_append, hn, tpow_true O.I, ← zpow_natCast, Int.toNat_of_nonneg h0, mul_inv_cancel]

include hgen hne

lemma no_9 : ev a b c (R9.getD 0 []) ≠ 1 := fun h => hne (cycle_9 O X hgen fun v hv => by
  rw [R9, List.mem_singleton] at hv; rw [hv]; exact h)

theorem no_10 : ¬ Holds a b c 10 := fun h => by
  obtain ⟨s, k, hk, hR⟩ := ten O X (tenth10 O (invRel_spec O.I h.choose_spec)) h
  have h9 := no_9 O X hgen hne
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, h1, hk⟩ <;> interval_cases k
  exacts [pow10_true0 O hR, pow10_true1 O hR, pow10_true2 O hR, pow10_true3 O hR, h9 (pow10_true4 O hR),
    h9 (pow10_false1 O hR), pow10_false2 O hR, pow10_false3 O hR, pow10_false4 O hR, pow10_false5 O hR]

theorem no_11 : ¬ Holds a b c 11 := fun h => by
  obtain ⟨s, k, hk, hR⟩ := ten O X (tenth11 O (invRel_spec O.I h.choose_spec)) h
  have h9 := no_9 O X hgen hne
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, h1, hk⟩ <;> interval_cases k
  exacts [pow11_true0 O hR, pow11_true1 O hR, h9 (pow11_true2 O hR), pow11_true3 O hR, pow11_true4 O hR,
    pow11_false1 O hR, pow11_false2 O hR, h9 (pow11_false3 O hR), pow11_false4 O hR, pow11_false5 O hR]

theorem no_place {r : ℕ} (hr : r < 14) : ¬ Holds a b c r := by
  have h2 : ev a b c (R2.getD 0 []) ≠ 1 := fun h => hne (cycle_2 O X hgen fun v hv => by
    rw [R2, List.mem_singleton] at hv; rw [hv]; exact h)
  have h5 : ev a b c (R5.getD 0 []) ≠ 1 := fun h => hne (cycle_5 O X hgen fun v hv => by
    rw [R5, List.mem_singleton] at hv; rw [hv]; exact h)
  intro h
  have hR := invRel_spec O.I h.choose_spec
  interval_cases r
  exacts [h2 (place0 O hR), h2 (place1 O hR), h2 (place2 O hR), h2 (place3 O hR), h2 (place4 O hR), h2 (place5 O hR),
    h5 (place6 O hR), h5 (place7 O hR), h5 (place8 O hR), h5 (place9 O hR), no_10 O X hgen hne h, no_11 O X hgen hne h,
    no_W O X (Or.inl rfl) h, no_W O X (Or.inr rfl) h]
end

end OrderFive

#print axioms OrderFive.no_place
