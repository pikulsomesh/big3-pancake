import ReflAbel.Bands
import OverlapDense.Strong

/-! The explicit tree of hexagons and the Hamilton cycle. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns Finset
open Dense (Uc Rx Ord cy Cy cy_iff)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {v t : ℕ}

/-- The element with the points `P i`, `Q j`, `R (i + j)`. -/
def el (a b c : G) (i j : ℤ) : G := Z a b c ^ i * X b c ^ j

/-- The hexagons for the numbers `2, 4, …`. -/
noncomputable def star (a b c : G) (J : Finset ℕ) : Finset G :=
  J.image (fun j : ℕ => el a b c (2 * j) (1 - 2 * j)) ∪ J.image (fun j : ℕ => el a b c (1 - 2 * j) 0) ∪
    J.image (fun j : ℕ => el a b c 0 (2 * j))

/-- The four other hexagons. -/
noncomputable def four (a b c : G) (v t : ℕ) : Finset G :=
  if 2 * v = t then {el a b c v 0, el a b c v 1 * (c * b), el a b c (1 - v) 1, el a b c 1 (-1)}
  else {el a b c v (1 - v), el a b c v (-v), el a b c (1 - v) 1, el a b c 1 (v - 1)}

/-- The even one of `v` and `1 - v`, halved. -/
def jv (v t : ℕ) : ℕ := if Even v then v / 2 else (t + 1 - v) / 2

def JJ (v t : ℕ) : Finset ℕ := ((range (t / 2)).erase 0).erase (jv v t)

lemma card_star (J : Finset ℕ) : (star a b c J).card ≤ 3 * J.card := by
  unfold star
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le (J.image fun j : ℕ => el a b c (2 * j) (1 - 2 * j))
    (J.image fun j : ℕ => el a b c (1 - 2 * j) 0)
  have h2 := card_image_le (s := J) (f := fun j : ℕ => el a b c (2 * j) (1 - 2 * j))
  have h3 := card_image_le (s := J) (f := fun j : ℕ => el a b c (1 - 2 * j) 0)
  have h4 := card_image_le (s := J) (f := fun j : ℕ => el a b c 0 (2 * j))
  omega

lemma card_four : (four a b c v t).card ≤ 4 := by
  unfold four; split_ifs <;> exact card_le_four

/-- A number modulo `t` has a small representative. -/
lemma red {t : ℕ} (t0 : 0 < t) (n : ℤ) : ∃ m : ℕ, m < t ∧ (t : ℤ) ∣ n - m :=
  ⟨(n % t).toNat, by have := Int.emod_lt_of_pos n (show (0 : ℤ) < t by omega); have := Int.emod_nonneg n (show (t : ℤ) ≠ 0 by omega); omega,
    by rw [Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]; exact Int.dvd_self_sub_emod⟩

lemma dvd_of_eq {t : ℕ} {x y : ℤ} (h : (t : ℤ) ∣ x - y) {z : ℤ} : (t : ℤ) ∣ x - z ↔ (t : ℤ) ∣ y - z := by
  constructor <;> intro h'
  · have := dvd_sub h' h; rwa [show x - z - (x - y) = y - z by ring] at this
  · have := dvd_add h' h; rwa [show y - z + (x - y) = x - z by ring] at this

namespace Tor
variable (T : Tor a b c r D χ v t)
include T

lemma tri0 (i j : ℤ) : tri a b D (el a b c i j) = {P a b c D i, Q a b c D j, R a b c D (i + j)} := by
  unfold tri el; rw [T.p0, T.q0, T.r0]; ext; simp only [mem_insert, mem_singleton]

lemma tri1 (i j : ℤ) : tri a b D (el a b c i j * (c * b)) =
    {P a b c D i, R a b c D (i + j + 1 - v), Q a b c D (j + v)} := by
  unfold tri el; rw [T.p1, T.r1, T.q1]; ext; simp only [mem_insert, mem_singleton]

/-- The hexagons of the curve. -/
lemma tri_cu (k : ZMod 3) : tri a b D (cu a b c k) = {P a b c D 0, Q a b c D 0, R a b c D 0} ∨
    tri a b D (cu a b c k) = {P a b c D 0, Q a b c D 1, R a b c D 1} ∨
    tri a b D (cu a b c k) = {P a b c D 1, Q a b c D 0, R a b c D 1} := by
  rcases z3 k with rfl | rfl | rfl
  · left
    have := T.tri0 0 0
    rwa [el, zpow_zero, zpow_zero, one_mul, add_zero, ← cu0 (a := a) (b := b) (c := c)] at this
  · right; left
    have h := T.tri0 0 1
    rw [el, zpow_zero, one_mul, zpow_one, zero_add] at h
    rw [← h, cu1, gg, mul_assoc]
    ext p
    rw [mem_tri_hx T.H, mem_tri_hx T.H]
    rw [show hx a b (X b c * (b * a)) = hx a b (X b c) by rw [← mul_assoc, hx_a T.H, hx_b T.H]]
  · right; right
    have h := T.tri0 1 0
    rw [el, zpow_zero, mul_one, zpow_one, add_zero] at h
    rw [← h, T.cu2]
    ext p
    rw [mem_tri_hx T.H, mem_tri_hx T.H, hx_b T.H, hx_a T.H]

/-- The exploded hexagons. -/
lemma tri_ex (k : ZMod 3) : tri a b D (cu a b c k * (c * b) ^ 1) = {P a b c D 0, Q a b c D v, R a b c D (1 - v)} ∨
    tri a b D (cu a b c k * (c * b) ^ 1) = {P a b c D v, Q a b c D v, R a b c D 1} ∨
    tri a b D (cu a b c k * (c * b) ^ 1) = {P a b c D v, Q a b c D 0, R a b c D (1 - v)} := by
  have e : tri a b D (cu a b c k * (c * b) ^ 1) =
      {((cu a b c k : G) : G ⧸ D), ((ct a b c k false : G) : G ⧸ D), ((ct a b c k true : G) : G ⧸ D)} := by
    have h1 : ((ct a b c k false : G) : G ⧸ D) = (cu a b c k * (c * b) ^ 1 * a : G) := by
      unfold ct Dense.Uc W; simp only [Bool.false_eq_true, ite_false, ← mul_assoc]; exact T.H.pb _
    have h2 : ct a b c k true = cu a b c k * (c * b) ^ 1 * b * a := by
      unfold ct Dense.Uc W; simp only [ite_true, ← mul_assoc]
    unfold tri
    rw [p_pow T.H, h1, h2]
    ext; simp only [mem_insert, mem_singleton]
  rw [e]
  rcases z3 k with rfl | rfl | rfl
  · left; unfold ct; rw [T.cP0, T.Uc0t, T.Uc0f]; ext; simp only [mem_insert, mem_singleton]; tauto
  · right; left; unfold ct; rw [T.cP1, T.Uc1t, T.Uc1f]; ext; simp only [mem_insert, mem_singleton]; tauto
  · right; right; unfold ct; rw [T.cP2, T.Uc2t, T.Uc2f]; ext; simp only [mem_insert, mem_singleton]; tauto

lemma memP {i i' j' l' : ℤ} (h : P a b c D i ∈ ({P a b c D i', Q a b c D j', R a b c D l'} : Finset (G ⧸ D))) :
    (t : ℤ) ∣ i - i' := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h
  exacts [T.P_eq.1 h, (T.P_ne_Q _ _ h).elim, (T.P_ne_R _ _ h).elim]

lemma memQ {j i' j' l' : ℤ} (h : Q a b c D j ∈ ({P a b c D i', Q a b c D j', R a b c D l'} : Finset (G ⧸ D))) :
    (t : ℤ) ∣ j - j' := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h
  exacts [(T.P_ne_Q _ _ h.symm).elim, T.Q_eq.1 h, (T.Q_ne_R _ _ h).elim]

lemma memR {l i' j' l' : ℤ} (h : R a b c D l ∈ ({P a b c D i', Q a b c D j', R a b c D l'} : Finset (G ⧸ D))) :
    (t : ℤ) ∣ l - l' := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h
  exacts [(T.P_ne_R _ _ h.symm).elim, (T.Q_ne_R _ _ h.symm).elim, T.R_eq.1 h]

/-- A hexagon is untouched if its points are not those of one of the six hexagons of the curve. -/
lemma free_of (hv : ¬ (t : ℤ) ∣ (v : ℤ)) {e : G} {i j l : ℤ} (hP : P a b c D i ∈ tri a b D e) (hQ : Q a b c D j ∈ tri a b D e)
    (hR : R a b c D l ∈ tri a b D e)
    (h1 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - 0)) (h2 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - 1))
    (h3 : ¬ ((t : ℤ) ∣ i - 1 ∧ (t : ℤ) ∣ j - 0)) (h4 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - v))
    (h5 : ¬ ((t : ℤ) ∣ i - v ∧ (t : ℤ) ∣ j - v)) (h6 : ¬ ((t : ℤ) ∣ i - v ∧ (t : ℤ) ∣ j - 0 ∧ (t : ℤ) ∣ l - (1 - v))) :
    ∀ x ∈ hexagon a b e, col0 a b c (cu a b c) (fun _ => 2 - 1) (fun _ => False) x = a := by
  have Rr := T.rg hv
  have tr : ∀ {e' : G}, hx a b e = hx a b e' → ∀ p, p ∈ tri a b D e → p ∈ tri a b D e' := fun h p hp => by
    rw [mem_tri_hx T.H] at hp ⊢
    rwa [← h]
  refine untouched3 T.H Rr.B (fun k h => ?_) fun k m m0 hm h => ?_
  · rw [hk, ← Rr.B.next k (by simp)] at h
    have t1 := tr h _ hP
    have t2 := tr h _ hQ
    rcases T.tri_cu (k + 1) with e' | e' | e' <;> rw [e'] at t1 t2
    exacts [h1 ⟨T.memP t1, T.memQ t2⟩, h2 ⟨T.memP t1, T.memQ t2⟩, h3 ⟨T.memP t1, T.memQ t2⟩]
  · obtain rfl : m = 1 := by have : m ≤ 1 := hm; omega
    have t1 := tr h _ hP
    have t2 := tr h _ hQ
    have t3 := tr h _ hR
    rcases T.tri_ex k with e' | e' | e' <;> rw [e'] at t1 t2 t3
    exacts [h4 ⟨T.memP t1, T.memQ t2⟩, h5 ⟨T.memP t1, T.memQ t2⟩, h6 ⟨T.memP t1, T.memQ t2, T.memR t3⟩]

lemma free_of' (hv : ¬ (t : ℤ) ∣ (v : ℤ)) {e : G} {i j l : ℤ} (hP : P a b c D i ∈ tri a b D e)
    (hQ : Q a b c D j ∈ tri a b D e) (hR : R a b c D l ∈ tri a b D e)
    (h1 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - 0)) (h2 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - 1))
    (h3 : ¬ ((t : ℤ) ∣ i - 1 ∧ (t : ℤ) ∣ j - 0)) (h4 : ¬ ((t : ℤ) ∣ i - 0 ∧ (t : ℤ) ∣ j - v))
    (h5 : ¬ ((t : ℤ) ∣ i - v ∧ (t : ℤ) ∣ j - v)) (h6 : ¬ ((t : ℤ) ∣ i - v ∧ (t : ℤ) ∣ j - 0)) :
    ∀ x ∈ hexagon a b e, col0 a b c (cu a b c) (fun _ => 2 - 1) (fun _ => False) x = a :=
  T.free_of hv hP hQ hR h1 h2 h3 h4 h5 fun h => h6 ⟨h.1, h.2.1⟩

section
variable (v2 : 2 ≤ v) (vt : v < t) (ht : Even t)
include v2 vt ht

omit T in
lemma jv_spec : 0 < jv v t ∧ jv v t < t / 2 ∧ (2 * jv v t = v ∨ 2 * jv v t + v = t + 1) := by
  unfold jv
  obtain ⟨n, hn⟩ := ht
  split_ifs with h
  · obtain ⟨w, hw⟩ := h; omega
  · obtain ⟨w, hw⟩ := Nat.not_even_iff_odd.1 h; omega

omit T in
lemma card_JJ : (JJ v t).card + 2 = t / 2 := by
  obtain ⟨h1, h2, -⟩ := jv_spec v2 vt ht
  unfold JJ
  rw [card_erase_of_mem (mem_erase.2 ⟨by omega, mem_range.2 h2⟩), card_erase_of_mem (mem_range.2 (by omega)), card_range]
  omega

omit T in
lemma mem_JJ {j : ℕ} (h : j ∈ JJ v t) : 0 < j ∧ 2 * j < t ∧ 2 * j ≠ v ∧ 2 * j + v ≠ t + 1 := by
  obtain ⟨h1, h2, h3⟩ := jv_spec v2 vt ht
  unfold JJ at h
  simp only [mem_erase, mem_range] at h
  obtain ⟨n, hn⟩ := ht
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rintro h4
    rcases h3 with h3 | h3 <;> omega
  · rintro h4
    rcases h3 with h3 | h3 <;> omega

omit T in
/-- A number different from `0, 1, v, 1 - v` is `2j` or `1 - 2j` for some `j` in the list. -/
lemma star_num {m : ℕ} (hm : m < t) (h0 : m ≠ 0) (h1 : m ≠ 1) (hv : m ≠ v) (hv' : m + v ≠ t + 1) :
    ∃ j ∈ JJ v t, (t : ℤ) ∣ m - 2 * j ∨ (t : ℤ) ∣ m - (1 - 2 * j) := by
  obtain ⟨h2, h3, h4⟩ := jv_spec v2 vt ht
  have ht' := ht
  obtain ⟨n, hn⟩ := ht'
  rcases Nat.even_or_odd m with ⟨w, hw⟩ | ⟨w, hw⟩
  · refine ⟨w, ?_, Or.inl ⟨0, by omega⟩⟩
    unfold JJ
    rw [mem_erase, mem_erase, mem_range]
    exact ⟨by omega, by omega, by omega⟩
  · refine ⟨n - w, ?_, Or.inr ⟨1, by omega⟩⟩
    unfold JJ
    rw [mem_erase, mem_erase, mem_range]
    exact ⟨by omega, by omega, by omega⟩

/-- All hexagons of the tree are untouched. -/
lemma tree_free : ∀ e ∈ star a b c (JJ v t) ∪ four a b c v t, ∀ x ∈ hexagon a b e,
    col0 a b c (cu a b c) (fun _ => 2 - 1) (fun _ => False) x = a := by
  have hnd := T.ndvd (by omega) vt
  have ht' := ht
  obtain ⟨n, hn⟩ := ht'
  have mk : ∀ i j : ℤ, P a b c D i ∈ tri a b D (el a b c i j) ∧ Q a b c D j ∈ tri a b D (el a b c i j) ∧
      R a b c D (i + j) ∈ tri a b D (el a b c i j) := fun i j => by rw [T.tri0]; simp
  have small : ∀ {x : ℤ}, (t : ℤ) ∣ x → -(3 * t : ℤ) < x → x < 3 * t →
      x = -(2 * t : ℤ) ∨ x = -t ∨ x = 0 ∨ x = t ∨ x = 2 * t := fun h => dv h
  intro e he
  rcases mem_union.1 he with he | he
  · unfold star at he
    simp only [mem_union, mem_image] at he
    rcases he with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;> obtain ⟨j0, j1, j2, j3⟩ := mem_JJ v2 vt ht hj <;>
      refine T.free_of' hnd (mk _ _).1 (mk _ _).2.1 (mk _ _).2.2 ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
    all_goals
      have k1 := small h1 (by omega) (by omega)
      have k2 := small h2 (by omega) (by omega)
      omega
  · unfold four at he
    split_ifs at he with h2v
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · refine T.free_of hnd (mk _ _).1 (mk _ _).2.1 (mk _ _).2.2 ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
        rotate_right
        · obtain ⟨h2, h3⟩ := h2
          have k3 := small h3 (by omega) (by omega)
          omega
        all_goals
          have k1 := small h1 (by omega) (by omega)
          have k2 := small h2 (by omega) (by omega)
          omega
      · have h := T.tri1 v 1
        refine T.free_of' hnd (i := v) (j := 1 + v) (l := v + 1 + 1 - v) (by rw [h]; simp) (by rw [h]; simp) (by rw [h]; simp)
          ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
        all_goals
          have k1 := small h1 (by omega) (by omega)
          have k2 := small h2 (by omega) (by omega)
          omega
      all_goals
        refine T.free_of' hnd (mk _ _).1 (mk _ _).2.1 (mk _ _).2.2 ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
      all_goals
        have k1 := small h1 (by omega) (by omega)
        have k2 := small h2 (by omega) (by omega)
        omega
    · simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        refine T.free_of' hnd (mk _ _).1 (mk _ _).2.1 (mk _ _).2.2 ?_ ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨h1, h2⟩
      all_goals
        have k1 := small h1 (by omega) (by omega)
        have k2 := small h2 (by omega) (by omega)
        omega

end
end Tor
end ReflAbel
