import ReflAbel.WBands
import ReflAbel.Tree

/-! The explicit tree of hexagons in the general case: all lifts of the star, two or three hexagons for each height, and
two hexagons that touch the two cycles through the bands. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns Finset
open ReflAbel (X Z gg JJ dv red)
open ReflAbel.Tor (star_num mem_JJ card_JJ)
open Tor (P Q R el)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {v t o : ℕ}

/-- A hexagon that is neither exploded nor on the chain is untouched. -/
lemma untouched {L : ℕ} {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} (H : Pts a b c D)
    (B : Bas a b c D χ L g i neg) {e : G} (h1 : ∀ k, hx a b e ≠ hk a b c g i k)
    (h2 : ∀ k j, 0 < j → j ≤ i k → hx a b e ≠ hx a b (g k * (c * b) ^ j)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  intro x hx0
  rw [hx_iff H] at hx0
  refine ShortChains.col_a ?_ ?_
  · rintro ⟨k, j, hj, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h0
      · have h3 := hk_next H B (k - 1)
        rw [sub_add_cancel] at h3
        rw [pow_zero, mul_one, h3] at hx0
        exact h1 _ hx0.symm
      · exact h2 k j h0 hj hx0.symm
    · rw [← pow_b H, hx_b H] at hx0
      rcases Nat.lt_or_ge j (i k) with h3 | h3
      · exact h2 k (j + 1) (by omega) h3 hx0.symm
      · obtain rfl : j = i k := le_antisymm hj h3
        rw [← hk_eq H] at hx0
        exact h1 _ hx0.symm
  · rintro ⟨u, hu, h⟩
    have h3 : hx a b u = hx a b e := by
      rcases h with rfl | rfl
      · exact hx0
      · rwa [hx_b H] at hx0
    rcases cut_W.1 hu with ⟨k, j, s, h0, hj, h4⟩ | ⟨k, -, rfl⟩
    · exact h2 k j h0 hj (h3.symm.trans (by rw [h4, hx_W H]))
    · exact h1 k h3.symm

/-- The star. -/
noncomputable def star (a b c : G) (v t o : ℕ) : Finset G :=
  ((JJ v t ×ˢ range o).image fun p : ℕ × ℕ => el a b c (2 * p.1) (1 - 2 * p.1) p.2) ∪
  ((JJ v t ×ˢ range o).image fun p : ℕ × ℕ => el a b c (1 - 2 * p.1) 0 p.2) ∪
  ((JJ v t ×ˢ range o).image fun p : ℕ × ℕ => el a b c 0 (2 * p.1) p.2)

/-- The other hexagons. -/
noncomputable def rest (a b c : G) (v o : ℕ) : Finset G :=
  ((range o).image fun h : ℕ => if v = 2 then el a b c (-1) 3 h else el a b c (1 - v) 1 h) ∪
  ((range o).image fun h : ℕ => if v = 2 then el a b c 1 1 h else el a b c 1 (v - 1) h) ∪
  (((range o).erase 0).image fun h : ℕ => el a b c (v - 1) (1 - v) h) ∪
  {el a b c v (1 - v) 0, el a b c v (-v) 1}

lemma card_star : (star a b c v t o).card ≤ 3 * ((JJ v t).card * o) := by
  unfold star
  have e : (JJ v t ×ˢ range o).card = (JJ v t).card * o := by rw [card_product, card_range]
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le ((JJ v t ×ˢ range o).image fun p : ℕ × ℕ => el a b c (2 * p.1) (1 - 2 * p.1) p.2)
    ((JJ v t ×ˢ range o).image fun p : ℕ × ℕ => el a b c (1 - 2 * p.1) 0 p.2)
  have h2 := card_image_le (s := JJ v t ×ˢ range o) (f := fun p : ℕ × ℕ => el a b c (2 * p.1) (1 - 2 * p.1) p.2)
  have h3 := card_image_le (s := JJ v t ×ˢ range o) (f := fun p : ℕ × ℕ => el a b c (1 - 2 * p.1) 0 p.2)
  have h4 := card_image_le (s := JJ v t ×ˢ range o) (f := fun p : ℕ × ℕ => el a b c 0 (2 * p.1) p.2)
  omega

lemma card_rest (h0 : 0 < o) : (rest a b c v o).card ≤ 3 * o + 1 := by
  unfold rest
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le (((range o).image fun h : ℕ => if v = 2 then el a b c (-1) 3 h else el a b c (1 - v) 1 h) ∪
    ((range o).image fun h : ℕ => if v = 2 then el a b c 1 1 h else el a b c 1 (v - 1) h))
    (((range o).erase 0).image fun h : ℕ => el a b c (v - 1) (1 - v) h)
  have h2 := card_union_le ((range o).image fun h : ℕ => if v = 2 then el a b c (-1) 3 h else el a b c (1 - v) 1 h)
    ((range o).image fun h : ℕ => if v = 2 then el a b c 1 1 h else el a b c 1 (v - 1) h)
  have h3 := card_image_le (s := range o) (f := fun h : ℕ => if v = 2 then el a b c (-1) 3 h else el a b c (1 - v) 1 h)
  have h4 := card_image_le (s := range o) (f := fun h : ℕ => if v = 2 then el a b c 1 1 h else el a b c 1 (v - 1) h)
  have h5 := card_image_le (s := (range o).erase 0) (f := fun h : ℕ => el a b c (v - 1) (1 - v) h)
  have h6 : ((range o).erase 0).card = o - 1 := by rw [card_erase_of_mem (mem_range.2 h0), card_range]
  have h7 := card_le_two (a := el a b c v (1 - v) 0) (b := el a b c v (-v) 1)
  rw [card_range] at h3 h4
  omega

namespace Tor
variable (T : Tor a b c r D χ v t o)
include T

/-- The special values do not occur if `ω ≠ 1`. -/
lemma generic (ho : o ≠ 1) (ht : Even t) (vt : v < t) :
    2 ≤ v ∧ 2 * v ≠ t ∧ 2 * v ≠ t + 2 ∧ 6 ≤ t := by
  have h1 := T.ou
  have h2 := T.ot
  have h3 := T.odd
  have o3 : 3 ≤ o := by obtain ⟨n, hn⟩ := h3; omega
  have no : ¬ (o : ℤ) ∣ 1 := fun h => by have := Int.le_of_dvd one_pos h; omega
  have h2' : (o : ℤ) ∣ t := by exact_mod_cast h2
  refine ⟨?_, fun h => ?_, fun h => ?_, ?_⟩
  · by_contra h
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · refine no ?_
      rw [← dvd_neg]; simpa using h1
    · exact no (by norm_num at h1; exact h1)
  · refine no ?_
    have := dvd_sub h2' h1
    rwa [show (t : ℤ) - (2 * v - 1) = 1 by have : (2 * v : ℤ) = t := by exact_mod_cast h
                                           linarith] at this
  · refine no ?_
    have := dvd_sub h1 h2'
    rwa [show (2 * v - 1 : ℤ) - t = 1 by have : (2 * v : ℤ) = t + 2 := by exact_mod_cast h
                                         linarith] at this
  · have t2 := T.t2
    obtain ⟨n, rfl⟩ := ht
    have : o ∣ n := by
      have h5 : Nat.Coprime o 2 := Nat.coprime_two_right.2 h3
      refine h5.dvd_of_dvd_mul_left ?_
      rwa [← two_mul] at h2
    have := Nat.le_of_dvd (by omega) this
    omega

lemma triP (i j h : ℤ) : P a b c D i h ∈ tri a b D (el a b c i j h) := by unfold tri; rw [T.p0]; simp
lemma triQ (i j h : ℤ) : Q a b c D j h ∈ tri a b D (el a b c i j h) := by unfold tri; rw [T.q0]; simp

variable [NeZero (3 * o)]

/-- A hexagon is untouched if its points are not those of one of the six types of hexagons of the curve. -/
lemma free_of (hv : ¬ (t : ℤ) ∣ (v : ℤ)) {i j h : ℤ}
    (h1 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - 0)) (h2 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - 1))
    (h3 : ¬ ((t : ℤ) ∣ i - 1 ∧ (t : ℤ) ∣ j - 0)) (h4 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - v))
    (h5 : ¬ ((t : ℤ) ∣ i - v ∧ (t : ℤ) ∣ j - v)) (h6 : ¬ ((t : ℤ) ∣ i - v ∧ (t : ℤ) ∣ j - 0)) :
    ∀ x ∈ hexagon a b (el a b c i j h), col0 a b c (cu a b c o) (fun _ => 2 - 1) (fun _ => False) x = a := by
  have Rr := T.rg hv
  have tr : ∀ {e' : G}, hx a b (el a b c i j h) = hx a b e' → P a b c D i h ∈ tri a b D e' ∧ Q a b c D j h ∈ tri a b D e' :=
    fun e => by
      have t1 := T.triP i j h
      have t2 := T.triQ i j h
      rw [mem_tri_hx T.H] at t1 t2 ⊢
      rw [mem_tri_hx T.H, ← e]; exact ⟨t1, t2⟩
  -- the hexagon of `el i' j' h'`
  have hel : ∀ {i' j' h' : ℤ}, hx a b (el a b c i j h) = hx a b (el a b c i' j' h') → (t : ℤ) ∣ i - i' ∧ (t : ℤ) ∣ j - j' := by
    intro i' j' h' e
    obtain ⟨t1, t2⟩ := tr e
    unfold tri at t1 t2
    rw [T.p0, T.q0, T.r0] at t1 t2
    simp only [mem_insert, mem_singleton] at t1 t2
    constructor
    · rcases t1 with t1 | t1 | t1
      exacts [(T.P_eq.1 t1).1, (T.P_ne_Q _ _ _ _ t1).elim, (T.P_ne_R _ _ _ _ t1).elim]
    · rcases t2 with t2 | t2 | t2
      exacts [(T.P_ne_Q _ _ _ _ t2.symm).elim, (T.Q_eq.1 t2).1, (T.Q_ne_R _ _ _ _ t2).elim]
  refine untouched T.H Rr.B (fun k e => ?_) fun k m m0 hm e => ?_
  · rw [hk, ← Rr.B.next k (by simp)] at e
    obtain ⟨l, e' | e' | e'⟩ := zz o (k + 1) <;> rw [e'] at e
    · have : cu a b c o ((3 * l : ℤ) : ZMod (3 * o)) = el a b c 0 0 l := by
        have h := T.cu3 l 0
        rw [add_zero] at h
        rw [h]; simp only [el, zpow_zero, mul_one]
      rw [this] at e; exact h1 (hel e)
    · have : cu a b c o ((3 * l + 1 : ℤ) : ZMod (3 * o)) = el a b c 0 1 l * b * a := by
        rw [T.cu3, el, zpow_zero, zpow_one, zpow_one, one_mul, gg]; simp only [mul_assoc]
      rw [this, hx_a T.H, hx_b T.H] at e; exact h2 (hel e)
    · have : cu a b c o ((3 * l + 2 : ℤ) : ZMod (3 * o)) = el a b c 1 0 (l + 1) * a * b := by
        have e2 : gg a b c ^ (2 : ℤ) = om a b c * Z a b c * a * b := by rw [← T.gg_sq]; norm_cast
        rw [T.cu3, e2, el, zpow_zero, zpow_one, mul_one, zpow_add, zpow_one]; simp only [mul_assoc]
      rw [this, hx_b T.H, hx_a T.H] at e; exact h3 (hel e)
  · obtain rfl : m = 1 := by have : m ≤ 1 := hm; omega
    obtain ⟨t1, t2⟩ := tr e
    have et : tri a b D (cu a b c o k * (c * b) ^ 1) =
        {((cu a b c o k : G) : G ⧸ D), ((ct a b c o k false : G) : G ⧸ D), ((ct a b c o k true : G) : G ⧸ D)} := by
      have h1 : ((ct a b c o k false : G) : G ⧸ D) = (cu a b c o k * (c * b) ^ 1 * a : G) := by
        unfold ct Uc W; simp only [Bool.false_eq_true, ite_false, ← mul_assoc]; exact T.H.pb _
      have h2 : ct a b c o k true = cu a b c o k * (c * b) ^ 1 * b * a := by
        unfold ct Uc W; simp only [ite_true, ← mul_assoc]
      unfold tri
      rw [p_pow T.H, h1, h2]
      ext; simp only [mem_insert, mem_singleton]
    rw [et] at t1 t2
    simp only [mem_insert, mem_singleton] at t1 t2
    unfold ct at t1 t2
    obtain ⟨l, rfl | rfl | rfl⟩ := zz o k
    · rw [T.cP0, T.U0t, T.U0f] at t1 t2
      refine h4 ⟨?_, ?_⟩
      · rcases t1 with t1 | t1 | t1
        exacts [(T.P_eq.1 t1).1, (T.P_ne_R _ _ _ _ t1).elim, (T.P_ne_Q _ _ _ _ t1).elim]
      · rcases t2 with t2 | t2 | t2
        exacts [(T.P_ne_Q _ _ _ _ t2.symm).elim, (T.Q_ne_R _ _ _ _ t2).elim, (T.Q_eq.1 t2).1]
    · rw [T.cP1, T.U1t, T.U1f] at t1 t2
      refine h5 ⟨?_, ?_⟩
      · rcases t1 with t1 | t1 | t1
        exacts [(T.P_ne_R _ _ _ _ t1).elim, (T.P_ne_Q _ _ _ _ t1).elim, (T.P_eq.1 t1).1]
      · rcases t2 with t2 | t2 | t2
        exacts [(T.Q_ne_R _ _ _ _ t2).elim, (T.Q_eq.1 t2).1, (T.P_ne_Q _ _ _ _ t2.symm).elim]
    · rw [T.cP2, T.U2t, T.U2f] at t1 t2
      refine h6 ⟨?_, ?_⟩
      · rcases t1 with t1 | t1 | t1
        exacts [(T.P_ne_Q _ _ _ _ t1).elim, (T.P_eq.1 t1).1, (T.P_ne_R _ _ _ _ t1).elim]
      · rcases t2 with t2 | t2 | t2
        exacts [(T.Q_eq.1 t2).1, (T.P_ne_Q _ _ _ _ t2.symm).elim, (T.Q_ne_R _ _ _ _ t2).elim]

/-- All hexagons of the tree are untouched. -/
lemma tree_free (v2 : 2 ≤ v) (vt : v < t) (ht : Even t) (n1 : 2 * v ≠ t) (n2 : 2 * v ≠ t + 2) (t6 : 6 ≤ t) :
    ∀ e ∈ star a b c v t o ∪ rest a b c v o, ∀ x ∈ hexagon a b e,
    col0 a b c (cu a b c o) (fun _ => 2 - 1) (fun _ => False) x = a := by
  have hnd : ¬ (t : ℤ) ∣ (v : ℤ) := fun h => by have := Int.le_of_dvd (by omega) h; omega
  have ht' := ht
  obtain ⟨n, hn⟩ := ht'
  have small : ∀ {x : ℤ}, (t : ℤ) ∣ x → -(3 * t : ℤ) < x → x < 3 * t →
      x = -(2 * t : ℤ) ∨ x = -t ∨ x = 0 ∨ x = t ∨ x = 2 * t := fun h => dv h
  intro e he
  rcases mem_union.1 he with he | he
  · unfold star at he
    simp only [mem_union, mem_image, mem_product] at he
    rcases he with (⟨⟨j, h⟩, ⟨hj, -⟩, rfl⟩ | ⟨⟨j, h⟩, ⟨hj, -⟩, rfl⟩) | ⟨⟨j, h⟩, ⟨hj, -⟩, rfl⟩ <;>
      obtain ⟨j0, j1, j2, j3⟩ := mem_JJ v2 vt ht hj <;>
      refine T.free_of hnd ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩ <;> dsimp only at h1 h2
    all_goals
      have k1 := small h1 (by omega) (by omega)
      have k2 := small h2 (by omega) (by omega)
      omega
  · unfold rest at he
    simp only [mem_union, mem_image, mem_insert, mem_singleton] at he
    rcases he with ((⟨h, -, rfl⟩ | ⟨h, -, rfl⟩) | ⟨h, -, rfl⟩) | rfl | rfl
    · split_ifs with v2' <;> refine T.free_of hnd ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
      all_goals
        have k1 := small h1 (by omega) (by omega)
        have k2 := small h2 (by omega) (by omega)
        omega
    · split_ifs with v2' <;> refine T.free_of hnd ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
      all_goals
        have k1 := small h1 (by omega) (by omega)
        have k2 := small h2 (by omega) (by omega)
        omega
    all_goals
      refine T.free_of hnd ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
      all_goals
        have k1 := small h1 (by omega) (by omega)
        have k2 := small h2 (by omega) (by omega)
        omega

end Tor
end ReflAbelW
