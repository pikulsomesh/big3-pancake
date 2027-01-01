import ReflAbel.WTree
import OverlapDense.Strong

/-! The tree joins all cycles; one cycle in the general case. -/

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

namespace Tor

lemma f3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

/-- The number of points. -/
lemma card_points {u : ℤ} (T : Tor a b c r D χ u t o) : Nat.card (G ⧸ D) = 3 * (t * o) := by
  have t2 := T.t2
  have o0 : 0 < o := T.odd.pos
  let f : Fin 3 × Fin t × Fin o → G ⧸ D := fun q =>
    if q.1 = 0 then P a b c D (q.2.1 : ℕ) (q.2.2 : ℕ) else if q.1 = 1 then Q a b c D (q.2.1 : ℕ) (q.2.2 : ℕ)
      else R a b c D (q.2.1 : ℕ) (q.2.2 : ℕ)
  have small : ∀ (n : ℕ) (i j : Fin n), (n : ℤ) ∣ ((i : ℕ) : ℤ) - (j : ℕ) → i = j := fun n i j h => by
    have h1 := i.2
    have h2 := j.2
    have := dv h (by omega) (by omega)
    exact Fin.ext (by omega)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, i, k⟩ ⟨y, j, l⟩ h
      have hx := f3 x
      have hy := f3 y
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [f] at h
      · rw [small _ _ _ (T.P_eq.1 h).1, small _ _ _ (T.P_eq.1 h).2]
      · exact (T.P_ne_Q _ _ _ _ h).elim
      · exact (T.P_ne_R _ _ _ _ h).elim
      · exact (T.P_ne_Q _ _ _ _ h.symm).elim
      · rw [small _ _ _ (T.Q_eq.1 h).1, small _ _ _ (T.Q_eq.1 h).2]
      · exact (T.Q_ne_R _ _ _ _ h).elim
      · exact (T.P_ne_R _ _ _ _ h.symm).elim
      · exact (T.Q_ne_R _ _ _ _ h.symm).elim
      · rw [small _ _ _ (T.R_eq.1 h).1, small _ _ _ (T.R_eq.1 h).2]
    · intro p
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨i, k, h⟩ := T.cover g
      obtain ⟨m, hm, h1⟩ := red (t := t) (by omega) i
      obtain ⟨l, hl, h2⟩ := red (t := o) (by omega) k
      rcases h with h | h | h
      · exact ⟨(0, ⟨m, hm⟩, ⟨l, hl⟩), by simp only [f]; rw [h]; simpa using (T.P_eq.2 ⟨h1, h2⟩).symm⟩
      · exact ⟨(1, ⟨m, hm⟩, ⟨l, hl⟩), by simp only [f]; rw [h]; simpa using (T.Q_eq.2 ⟨h1, h2⟩).symm⟩
      · exact ⟨(2, ⟨m, hm⟩, ⟨l, hl⟩), by simp only [f]; rw [h]; simpa using (T.R_eq.2 ⟨h1, h2⟩).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]

variable (T : Tor a b c r D χ v t o) (I : Invs a b c) [NeZero (3 * o)] [Fintype G] (v2 : 2 ≤ v) (vt : v < t) (ht : Even t)
include T I v2 vt ht

/-- The points of the cut edges. -/
lemma ct_cases (k : ZMod (3 * o)) (s : Bool) : ∃ h : ℤ, ((ct a b c o k s : G) : G ⧸ D) = P a b c D v h ∨
    ((ct a b c o k s : G) : G ⧸ D) = Q a b c D v h ∨ ((ct a b c o k s : G) : G ⧸ D) = R a b c D (1 - v) h := by
  unfold ct
  obtain ⟨l, rfl | rfl | rfl⟩ := zz o k <;> cases s
  exacts [⟨_, Or.inr (Or.inr (T.U0f l))⟩, ⟨_, Or.inr (Or.inl (T.U0t l))⟩, ⟨_, Or.inr (Or.inl (T.U1f l))⟩, ⟨_, Or.inl (T.U1t l)⟩,
    ⟨_, Or.inl (T.U2f l)⟩, ⟨_, Or.inr (Or.inr (T.U2t l))⟩]

lemma cu_cases (k : ZMod (3 * o)) : ∃ h : ℤ, ((cu a b c o k : G) : G ⧸ D) = P a b c D 0 h ∨
    ((cu a b c o k : G) : G ⧸ D) = Q a b c D 0 h ∨ ((cu a b c o k : G) : G ⧸ D) = R a b c D 1 h := by
  obtain ⟨l, rfl | rfl | rfl⟩ := zz o k
  exacts [⟨_, Or.inl (T.cP0 l)⟩, ⟨_, Or.inr (Or.inr (T.cP1 l))⟩, ⟨_, Or.inr (Or.inl (T.cP2 l))⟩]

/-- Points that are not special are single cycles. -/
lemma ord_P {n h : ℤ} (h1 : ¬ (t : ℤ) ∣ n - 0) (h2 : ¬ (t : ℤ) ∣ n - v) : Ord a b c D (cu a b c o) 2 (P a b c D n h) := by
  refine ⟨fun k e => ?_, fun k j s h0 hj e => ?_⟩
  · obtain ⟨l, e' | e' | e'⟩ := T.cu_cases I v2 vt ht k <;> rw [e'] at e
    exacts [h1 (T.P_eq.1 e).1, T.P_ne_Q _ _ _ _ e, T.P_ne_R _ _ _ _ e]
  · obtain rfl : j = 1 := by omega
    obtain ⟨l, e' | e' | e'⟩ := T.ct_cases I v2 vt ht k s <;> have e := e.trans e'
    exacts [h2 (T.P_eq.1 e).1, T.P_ne_Q _ _ _ _ e, T.P_ne_R _ _ _ _ e]

lemma ord_Q {n h : ℤ} (h1 : ¬ (t : ℤ) ∣ n - 0) (h2 : ¬ (t : ℤ) ∣ n - v) : Ord a b c D (cu a b c o) 2 (Q a b c D n h) := by
  refine ⟨fun k e => ?_, fun k j s h0 hj e => ?_⟩
  · obtain ⟨l, e' | e' | e'⟩ := T.cu_cases I v2 vt ht k <;> rw [e'] at e
    exacts [T.P_ne_Q _ _ _ _ e.symm, h1 (T.Q_eq.1 e).1, T.Q_ne_R _ _ _ _ e]
  · obtain rfl : j = 1 := by omega
    obtain ⟨l, e' | e' | e'⟩ := T.ct_cases I v2 vt ht k s <;> have e := e.trans e'
    exacts [T.P_ne_Q _ _ _ _ e.symm, h2 (T.Q_eq.1 e).1, T.Q_ne_R _ _ _ _ e]

lemma ord_R {n h : ℤ} (h1 : ¬ (t : ℤ) ∣ n - 1) (h2 : ¬ (t : ℤ) ∣ n - (1 - v)) : Ord a b c D (cu a b c o) 2 (R a b c D n h) := by
  refine ⟨fun k e => ?_, fun k j s h0 hj e => ?_⟩
  · obtain ⟨l, e' | e' | e'⟩ := T.cu_cases I v2 vt ht k <;> rw [e'] at e
    exacts [T.P_ne_R _ _ _ _ e.symm, T.Q_ne_R _ _ _ _ e.symm, h1 (T.R_eq.1 e).1]
  · obtain rfl : j = 1 := by omega
    obtain ⟨l, e' | e' | e'⟩ := T.ct_cases I v2 vt ht k s <;> have e := e.trans e'
    exacts [T.P_ne_R _ _ _ _ e.symm, T.Q_ne_R _ _ _ _ e.symm, h2 (T.R_eq.1 e).1]

/-- At special points off the list there is nothing but the three large cycles. -/
lemma big_P {x : G} {n h : ℤ} (e : (x : G ⧸ D) = P a b c D n h) (h1 : (t : ℤ) ∣ n - 0 ∨ (t : ℤ) ∣ n - v) :
    ¬ Ord a b c D (cu a b c o) 2 (x : G ⧸ D) := by
  rintro ⟨q1, q2⟩
  rcases h1 with h1 | h1
  · exact q1 ((3 * h : ℤ) : ZMod (3 * o)) (by rw [e, T.cP0]; exact T.P_eq.2 ⟨h1, by simp⟩)
  · refine q2 ((3 * (h - v) + 1 : ℤ) : ZMod (3 * o)) 1 true one_pos one_lt_two ?_
    rw [e, T.U1t, sub_add_cancel]; exact T.P_eq.2 ⟨h1, by simp⟩

lemma big_Q {x : G} {n h : ℤ} (e : (x : G ⧸ D) = Q a b c D n h) (h1 : (t : ℤ) ∣ n - 0 ∨ (t : ℤ) ∣ n - v) :
    ¬ Ord a b c D (cu a b c o) 2 (x : G ⧸ D) := by
  rintro ⟨q1, q2⟩
  rcases h1 with h1 | h1
  · exact q1 ((3 * (h - 1) + 2 : ℤ) : ZMod (3 * o)) (by rw [e, T.cP2, sub_add_cancel]; exact T.Q_eq.2 ⟨h1, by simp⟩)
  · refine q2 ((3 * h : ℤ) : ZMod (3 * o)) 1 true one_pos one_lt_two ?_
    rw [e, T.U0t]; exact T.Q_eq.2 ⟨h1, by simp⟩

lemma big_R {x : G} {n h : ℤ} (e : (x : G ⧸ D) = R a b c D n h) (h1 : (t : ℤ) ∣ n - 1 ∨ (t : ℤ) ∣ n - (1 - v)) :
    ¬ Ord a b c D (cu a b c o) 2 (x : G ⧸ D) := by
  rintro ⟨q1, q2⟩
  rcases h1 with h1 | h1
  · exact q1 ((3 * h + 1 : ℤ) : ZMod (3 * o)) (by rw [e, T.cP1]; exact T.R_eq.2 ⟨h1, by simp⟩)
  · refine q2 ((3 * h : ℤ) : ZMod (3 * o)) 1 false one_pos one_lt_two ?_
    rw [e, T.U0f]; exact T.R_eq.2 ⟨h1, by simp⟩

/-- The number of cycles of the 2-factor. -/
theorem many : 3 * (t * o) - 6 * o + 3 ≤ Nat.card (Cy a b c (cu a b c o) 2) := by
  have v0 : 0 < v := by omega
  have o0 : 0 < o := T.odd.pos
  have hnd := T.ndvd v0 vt
  have Rr := T.rg hnd
  have hP := T.card_points
  let F : Finset (G ⧸ D) := (range o).image (fun h : ℕ => P a b c D 0 h) ∪ (range o).image (fun h : ℕ => P a b c D v h) ∪
    (range o).image (fun h : ℕ => Q a b c D 0 h) ∪ (range o).image (fun h : ℕ => Q a b c D v h) ∪
    (range o).image (fun h : ℕ => R a b c D 1 h) ∪ (range o).image (fun h : ℕ => R a b c D (1 - v) h)
  have hF : F.card ≤ 6 * o := by
    have k : ∀ f : ℕ → G ⧸ D, ((range o).image f).card ≤ o := fun f => by
      have := card_image_le (s := range o) (f := f); rwa [card_range] at this
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _).trans ?_
    have k1 := k (fun h : ℕ => P a b c D 0 h)
    have k2 := k (fun h : ℕ => P a b c D v h)
    have k3 := k (fun h : ℕ => Q a b c D 0 h)
    have k4 := k (fun h : ℕ => Q a b c D v h)
    have k5 := k (fun h : ℕ => R a b c D 1 h)
    have k6 := k (fun h : ℕ => R a b c D (1 - v) h)
    omega
  have hO : ∀ p, p ∉ F → Ord a b c D (cu a b c o) 2 p := by
    intro p hp
    simp only [F, mem_union, mem_image, mem_range, not_or, not_exists, not_and] at hp
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨i, k, h⟩ := T.cover g
    obtain ⟨l, hl, hk⟩ := red (t := o) o0 k
    rcases h with h | h | h <;> rw [h] at h1 h2 h3 h4 h5 h6 ⊢
    · exact T.ord_P I v2 vt ht (fun h => h1 l hl (T.P_eq.2 ⟨h, hk⟩).symm) (fun h => h2 l hl (T.P_eq.2 ⟨h, hk⟩).symm)
    · exact T.ord_Q I v2 vt ht (fun h => h3 l hl (T.Q_eq.2 ⟨h, hk⟩).symm) (fun h => h4 l hl (T.Q_eq.2 ⟨h, hk⟩).symm)
    · exact T.ord_R I v2 vt ht (fun h => h5 l hl (T.R_eq.2 ⟨h, hk⟩).symm) (fun h => h6 l hl (T.R_eq.2 ⟨h, hk⟩).symm)
  have h1 : 3 * (t * o) ≤ Fintype.card {p : G ⧸ D // p ∉ F} + 6 * o := by
    have := Fintype.card_subtype_compl (fun p : G ⧸ D => p ∈ F)
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := G ⧸ D), hP] at this
    have e : Fintype.card {p : G ⧸ D // p ∉ F} = 3 * (t * o) - F.card := by convert this
    omega
  let f : {p : G ⧸ D // p ∉ F} ⊕ Bool → Cy a b c (cu a b c o) 2 := fun z => match z with
    | .inl p => cy a b c (cu a b c o) 2 p.1.out
    | .inr true => cy a b c (cu a b c o) 2 (ct a b c o 0 true)
    | .inr false => cy a b c (cu a b c o) 2 1
  have out : ∀ p : G ⧸ D, ((p.out : G) : G ⧸ D) = p := fun p => QuotientGroup.out_eq' p
  have q1 : ∀ p : {p : G ⧸ D // p ∉ F}, ∀ x : G, Rx a b c (cu a b c o) 2 p.1.out x → (x : G ⧸ D) = p.1 := fun p x h => by
    have := ord_eq T.H T.xa T.xb T.xc Rr (by rw [out]; exact hO _ p.2) h
    rwa [out] at this
  have q2 : ¬ Rx a b c (cu a b c o) 2 1 (ct a b c o 0 true) := fun h => by
    have h0 := T.curve_out v0 vt I 0 0
    rw [zpow_zero, mul_one, T.cu0] at h0
    obtain ⟨⟨k, hk⟩, -⟩ := curve_stay T.H I T.xa T.xb T.xc Rr ⟨⟨0, by rw [T.cu0]⟩, h0⟩ h
    exact T.Uc_ne hnd 0 k true hk
  have q3 : ∀ p : {p : G ⧸ D // p ∉ F}, ¬ Rx a b c (cu a b c o) 2 p.1.out 1 := fun p h =>
    (hO _ p.2).1 0 (by rw [T.cu0]; exact (q1 p _ h).symm)
  have q4 : ∀ p : {p : G ⧸ D // p ∉ F}, ¬ Rx a b c (cu a b c o) 2 p.1.out (ct a b c o 0 true) := fun p h =>
    (hO _ p.2).2 0 1 true one_pos one_lt_two (q1 p _ h).symm
  have hf : Function.Injective f := by
    rintro (p | _ | _) (q | _ | _) h <;> simp only [f, cy_iff] at h
    · have := q1 p _ h
      rw [out] at this
      rw [Subtype.ext this]
    · exact (q3 p h).elim
    · exact (q4 p h).elim
    · exact (q3 q h.symm).elim
    · rfl
    · exact (q2 h).elim
    · exact (q4 q h.symm).elim
    · exact (q2 h.symm).elim
    · rfl
  have h2 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool] at h2
  have e3 : Even (t * o) := ht.mul_right o
  have h3 := odd_cycles T.H I T.xa T.xb T.xc Rr (by rw [hP]; exact e3.mul_left 3)
  obtain ⟨k, hk⟩ := h3
  have hk' : Nat.card (Cy a b c (cu a b c o) 2) = 2 * k + 1 := hk
  obtain ⟨n, hn⟩ := e3
  omega

/-- **The tree joins all cycles.** -/
theorem joins (n1 : 2 * v ≠ t) (n2 : 2 * v ≠ t + 2) (t6 : 6 ≤ t) :
    JoinsV a b (cy a b c (cu a b c o) 2) (star a b c v t o ∪ rest a b c v o) := by
  have v0 : 0 < v := by omega
  have o0 : 0 < o := T.odd.pos
  have Rr := T.rg (T.ndvd v0 vt)
  have ht' := ht
  obtain ⟨n, hn⟩ := ht'
  intro S hS
  -- the class of the curve
  let Gd : G → Prop := fun x => S (cy a b c (cu a b c o) 2 x) (cy a b c (cu a b c o) 2 1)
  have re : ∀ {x y : G}, Rx a b c (cu a b c o) 2 x y → Gd y → Gd x := fun h h' => by
    simp only [Gd]; rw [cy_iff.2 h]; exact h'
  have one : ∀ {x : G}, Rx a b c (cu a b c o) 2 x 1 → Gd x := fun h => re h (S.refl _)
  have hx1 : ∀ e ∈ star a b c v t o ∪ rest a b c v o, Gd e ∨ Gd (e * a) ∨ Gd (e * b * a) →
      Gd e ∧ Gd (e * a) ∧ Gd (e * b * a) := by
    intro e he h
    obtain ⟨h1, h2⟩ := hS e he
    have h3 : Gd e := by
      rcases h with h | h | h
      exacts [h, S.trans h1 h, S.trans h2 h]
    exact ⟨h3, S.trans (S.symm h1) h3, S.trans (S.symm h2) h3⟩
  let Gp : G ⧸ D → Prop := fun p => ∀ x : G, (x : G ⧸ D) = p → Gd x
  have sp : ∀ {x : G}, Ord a b c D (cu a b c o) 2 (x : G ⧸ D) → Gd x → Gp (x : G ⧸ D) := fun {x} h h' y hy =>
    re (ord_full T.H I T.xa T.xb T.xc Rr h hy).symm h'
  have small : ∀ {x : ℤ}, (t : ℤ) ∣ x → -(3 * t : ℤ) < x → x < 3 * t →
      x = -(2 * t : ℤ) ∨ x = -t ∨ x = 0 ∨ x = t ∨ x = 2 * t := fun h => dv h
  have gP : ∀ i j h : ℤ, ¬ (t : ℤ) ∣ i - 0 → ¬ (t : ℤ) ∣ i - v → Gd (el a b c i j h) → Gp (P a b c D i h) := fun i j h h1 h2 h3 => by
    have e := T.p0 i j h
    rw [← e]; exact sp (by rw [e]; exact T.ord_P I v2 vt ht h1 h2) h3
  have gQ : ∀ i j h : ℤ, ¬ (t : ℤ) ∣ j - 0 → ¬ (t : ℤ) ∣ j - v → Gd (el a b c i j h * a) → Gp (Q a b c D j h) := fun i j h h1 h2 h3 => by
    have e := T.q0 i j h
    rw [← e]; exact sp (by rw [e]; exact T.ord_Q I v2 vt ht h1 h2) h3
  have gR : ∀ i j h l m : ℤ, l = i + j → m = h - i → ¬ (t : ℤ) ∣ l - 1 → ¬ (t : ℤ) ∣ l - (1 - v) → Gd (el a b c i j h * b * a) →
      Gp (R a b c D l m) := by
    rintro i j h l m rfl rfl h1 h2 h3
    have e := T.r0 i j h
    rw [← e]; exact sp (by rw [e]; exact T.ord_R I v2 vt ht h1 h2) h3
  have nd' : ∀ x : ℤ, -(2 * t : ℤ) < x → x < 2 * t → x ≠ 0 → x ≠ t → x ≠ -t → ¬ (t : ℤ) ∣ x := fun x h1 h2 h3 h4 h5 h => by
    have := small h (by omega) (by omega); omega
  have inS : ∀ j ∈ JJ v t, ∀ h < o, el a b c (2 * j) (1 - 2 * j) h ∈ star a b c v t o ∪ rest a b c v o ∧
      el a b c (1 - 2 * j) 0 h ∈ star a b c v t o ∪ rest a b c v o ∧
      el a b c 0 (2 * j) h ∈ star a b c v t o ∪ rest a b c v o := by
    intro j hj h hh
    have hm : (j, h) ∈ JJ v t ×ˢ range o := mem_product.2 ⟨hj, mem_range.2 hh⟩
    unfold star
    exact ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨(j, h), hm, rfl⟩))),
      mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(j, h), hm, rfl⟩))),
      mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(j, h), hm, rfl⟩))⟩
  -- a statement for the heights below `o` holds for all heights
  have hP : ∀ i : ℤ, (∀ h : ℕ, h < o → Gp (P a b c D i h)) → ∀ h : ℤ, Gp (P a b c D i h) := fun i hh h => by
    obtain ⟨l, hl, e⟩ := red o0 h
    rw [T.P_eq.2 ⟨(by simp : (t : ℤ) ∣ i - i), e⟩]; exact hh l hl
  have hQ : ∀ i : ℤ, (∀ h : ℕ, h < o → Gp (Q a b c D i h)) → ∀ h : ℤ, Gp (Q a b c D i h) := fun i hh h => by
    obtain ⟨l, hl, e⟩ := red o0 h
    rw [T.Q_eq.2 ⟨(by simp : (t : ℤ) ∣ i - i), e⟩]; exact hh l hl
  have hR : ∀ i m : ℤ, (∀ h : ℕ, h < o → Gp (R a b c D i (h - m))) → ∀ h : ℤ, Gp (R a b c D i h) := fun i m hh h => by
    obtain ⟨l, hl, e⟩ := red o0 (h + m)
    rw [(T.R_eq (i := i) (j := i) (h := h) (h' := l - m)).2 ⟨by simp, by rwa [show h - (l - m) = h + m - l by ring]⟩]; exact hh l hl
  -- the points of the star
  have st : ∀ m : ℕ, m < t → m ≠ 0 → m ≠ 1 → m ≠ v → m + v ≠ t + 1 →
      (∀ h, Gp (P a b c D m h)) ∧ (∀ h, Gp (Q a b c D m h)) ∧ ∀ h, Gp (R a b c D m h) := by
    intro m hm h0 h1 hv hv'
    obtain ⟨j, hj, h⟩ := star_num v2 vt ht hm h0 h1 hv hv'
    obtain ⟨j0, j1, j2, j3⟩ := mem_JJ v2 vt ht hj
    have e1 := fun h hh => hx1 _ (inS j hj h hh).1 (Or.inr (Or.inr (one (T.curve_e1 v0 vt I _ _))))
    have e2 := fun h hh => hx1 _ (inS j hj h hh).2.1 (Or.inr (Or.inl (one (T.curve_e2 v0 vt I _ _))))
    have e3 := fun h hh => hx1 _ (inS j hj h hh).2.2 (Or.inl (one (T.curve_e3 v0 vt I _ _)))
    have z : ∀ h : ℤ, (o : ℤ) ∣ h - h := by simp
    rcases h with h | h
    · refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
      · rw [T.P_eq.2 ⟨h, z l⟩]
        refine hP _ (fun l hl => gP _ _ _ ?_ ?_ (e1 l hl).1) l <;> exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [T.Q_eq.2 ⟨h, z l⟩]
        refine hQ _ (fun l hl => gQ _ _ _ ?_ ?_ (e3 l hl).2.1) l <;> exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [T.R_eq.2 ⟨h, z l⟩]
        refine hR _ 0 (fun l hl => gR _ _ _ _ _ (by ring) rfl ?_ ?_ (e3 l hl).2.2) l <;>
          exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
      · rw [T.P_eq.2 ⟨h, z l⟩]
        refine hP _ (fun l hl => gP _ _ _ ?_ ?_ (e2 l hl).1) l <;> exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [T.Q_eq.2 ⟨h, z l⟩]
        refine hQ _ (fun l hl => gQ _ _ _ ?_ ?_ (e1 l hl).2.1) l <;> exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [T.R_eq.2 ⟨h, z l⟩]
        refine hR _ (1 - 2 * j) (fun l hl => gR _ _ _ _ _ (by ring) rfl ?_ ?_ (e2 l hl).2.2) l <;>
          exact nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have st' : ∀ x : ℤ, ∀ m : ℕ, m < t → x - m = 0 ∨ x - m = t ∨ x - m = -t → m ≠ 0 → m ≠ 1 → m ≠ v → m + v ≠ t + 1 →
      (∀ h, Gp (P a b c D x h)) ∧ (∀ h, Gp (Q a b c D x h)) ∧ ∀ h, Gp (R a b c D x h) := by
    intro x m hm hx h0 h1 hv hv'
    have h : (t : ℤ) ∣ x - m := by
      rcases hx with hx | hx | hx <;> rw [hx]
      exacts [dvd_zero _, Dvd.intro _ (mul_neg_one _)]
    have z : ∀ h : ℤ, (o : ℤ) ∣ h - h := by simp
    obtain ⟨s1, s2, s3⟩ := st m hm h0 h1 hv hv'
    exact ⟨fun l => by rw [T.P_eq.2 ⟨h, z l⟩]; exact s1 l, fun l => by rw [T.Q_eq.2 ⟨h, z l⟩]; exact s2 l,
      fun l => by rw [T.R_eq.2 ⟨h, z l⟩]; exact s3 l⟩
  -- the other hexagons
  have f1 : ∀ h < o, (if v = 2 then el a b c (-1) 3 h else el a b c (1 - v) 1 h) ∈ star a b c v t o ∪ rest a b c v o := fun h hh => by
    refine mem_union_right _ ?_; unfold rest
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨h, mem_range.2 hh, rfl⟩)))
  have f2 : ∀ h < o, (if v = 2 then el a b c 1 1 h else el a b c 1 (v - 1) h) ∈ star a b c v t o ∪ rest a b c v o := fun h hh => by
    refine mem_union_right _ ?_; unfold rest
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨h, mem_range.2 hh, rfl⟩)))
  have f3 : ∀ h < o, h ≠ 0 → el a b c (v - 1) (1 - v) h ∈ star a b c v t o ∪ rest a b c v o := fun h hh h0 => by
    refine mem_union_right _ ?_; unfold rest
    exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨h, mem_erase.2 ⟨h0, mem_range.2 hh⟩, rfl⟩))
  have f4 : el a b c v (1 - v) 0 ∈ star a b c v t o ∪ rest a b c v o := by
    refine mem_union_right _ ?_; unfold rest; exact mem_union_right _ (by simp)
  have f5 : el a b c v (-v) 1 ∈ star a b c v t o ∪ rest a b c v o := by
    refine mem_union_right _ ?_; unfold rest; exact mem_union_right _ (by simp)
  have four : (∀ h, Gp (P a b c D 1 h)) ∧ (∀ h, Gp (P a b c D (1 - v) h)) ∧ (∀ h, Gp (Q a b c D 1 h)) ∧ ∀ h, Gp (R a b c D v h) := by
    by_cases h2 : v = 2
    · have g1 := fun h hh => f1 h hh
      have g2 := fun h hh => f2 h hh
      simp only [h2, ite_true] at g1 g2
      have s3 := (st' 3 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
      have e1 := fun (h : ℕ) hh => hx1 _ (by rw [← h2] at g1; exact g1 h hh) (Or.inr (Or.inl (s3 h _ (T.q0 (-1) 3 h))))
      have r2 : ∀ h, Gp (R a b c D v h) := hR _ (-1) fun h hh => gR _ _ _ _ _ (by rw [h2]; norm_num) rfl
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
        (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e1 h hh).2.2
      have p1 : ∀ h, Gp (P a b c D (1 - v) h) := by
        rw [show (1 - v : ℤ) = -1 by omega]
        exact hP _ fun h hh => gP _ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e1 h hh).1
      have e2 := fun (h : ℕ) hh => hx1 _ (by rw [← h2] at g2; exact g2 h hh)
        (Or.inr (Or.inr (r2 (h - 1) _ ((T.r0 1 1 h).trans (by rw [h2]; norm_num)))))
      exact ⟨hP _ fun h hh => gP _ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e2 h hh).1, p1,
        hQ _ fun h hh => gQ _ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e2 h hh).2.1, r2⟩
    · simp only [h2, ite_false] at f1 f2
      have s1 := (st' (1 - v + 1) (t + 2 - v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2
      have s2 := (st' (v - 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
      have e1 := fun h hh => hx1 _ (f1 h hh) (Or.inr (Or.inr (s1 _ _ (T.r0 (1 - v) 1 h))))
      have e2 := fun h hh => hx1 _ (f2 h hh) (Or.inr (Or.inl (s2 _ _ (T.q0 1 (v - 1) h))))
      exact ⟨hP _ fun h hh => gP _ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e2 h hh).1,
        hP _ fun h hh => gP _ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e1 h hh).1,
        hQ _ fun h hh => gQ _ _ _ (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e1 h hh).2.1,
        hR _ 1 fun h hh => gR _ _ _ _ _ (by ring) rfl (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega))
          (nd' _ (by omega) (by omega) (by omega) (by omega) (by omega)) (e2 h hh).2.2⟩
  obtain ⟨p1, p2, p3, p4⟩ := four
  have bT : Gd (el a b c v (-v) 1) → Gd (ct a b c o 0 true) := re (by
    have := T.band_T v0 vt I (j := t - v - 1) (by omega) 1
    have e : el a b c (v : ℤ) (((t - v - 1 : ℕ) : ℤ) + 1) 1 = el a b c v (-v) 1 := by
      unfold el
      rw [show ((t - v - 1 : ℕ) : ℤ) + 1 = -v + t by omega, zpow_add _ (-v : ℤ), T.X_one.2 dvd_rfl, mul_one]
    rwa [e] at this)
  have d1 := hx1 _ f4 (Or.inr (Or.inr (one (T.curve_e1 v0 vt I _ _))))
  have gF : Gd (ct a b c o 0 false) := re (by
    have := T.band_F v0 vt I (j := 0) (by omega) 0
    rwa [show (-v + (0 : ℕ) + 1 : ℤ) = 1 - v by omega] at this) d1.1
  have qv : ∀ h, Gp (Q a b c D (-v) h) := by
    by_cases h' : v + 1 = t
    · intro h
      rw [(T.Q_eq (i := -v) (j := 1) (h := h) (h' := h)).2 ⟨⟨-1, by rw [← h']; push_cast; ring⟩, by simp⟩]; exact p3 h
    · exact (st' (-v) (t - v) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
  have d2 := hx1 _ f5 (Or.inr (Or.inl (qv _ _ (T.q0 v (-v) 1))))
  have gT := bT d2.1
  have pv : ∀ h, Gp (P a b c D (v - 1) h) := by
    by_cases h2 : v = 2
    · rw [show (v - 1 : ℤ) = 1 by omega]; exact p1
    · exact (st' (v - 1) (v - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  have e3 := fun h hh h0 => hx1 _ (f3 h hh h0) (Or.inl (pv _ _ (T.p0 (v - 1) (1 - v) h)))
  have p5 : ∀ h, Gp (Q a b c D (1 - v) h) := hQ _ fun h hh => by
    have n1 := nd' (1 - v - 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    have n2 := nd' (1 - v - v) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h0 : h = 0
    · subst h0; exact gQ _ _ _ n1 n2 d1.2.1
    · exact gQ _ _ _ n1 n2 (e3 h hh h0).2.1
  have p6 : ∀ h, Gp (R a b c D 0 h) := hR _ (v - 1) fun h hh => by
    have n1 := nd' (0 - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have n2 := nd' (0 - (1 - v)) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h0 : h = 0
    · subst h0; exact gR _ _ _ _ _ (by ring) (by push_cast; ring) n1 n2 d2.2.2
    · exact gR _ _ _ _ _ (by ring) rfl n1 n2 (e3 h hh h0).2.2
  -- all elements
  have all : ∀ x : G, Gd x := by
    intro x
    rcases T.cases v0 vt I x with h | h | h | h
    · obtain ⟨i, k, hi⟩ := T.cover x
      obtain ⟨m, hm, h1⟩ := red (t := t) (by omega) i
      have z : (o : ℤ) ∣ k - k := by simp
      have dv0 : ∀ {z : ℤ}, (m : ℤ) - z = 0 ∨ (m : ℤ) - z = t ∨ (m : ℤ) - z = -t → (t : ℤ) ∣ m - z := fun hz => by
        rcases hz with hz | hz | hz <;> rw [hz]
        exacts [dvd_zero _, Dvd.intro _ (mul_neg_one _)]
      rcases hi with hi | hi | hi
      · rw [T.P_eq.2 ⟨h1, z⟩] at hi
        have h0 : m ≠ 0 := fun h' => T.big_P I v2 vt ht hi (Or.inl (dv0 (by omega))) h
        have hv : m ≠ v := fun h' => T.big_P I v2 vt ht hi (Or.inr (dv0 (by omega))) h
        by_cases hm1 : m = 1
        · rw [hm1] at hi; exact p1 k x hi
        by_cases hm2 : m + v = t + 1
        · exact p2 k x (hi.trans (T.P_eq.2 ⟨dv0 (by omega), z⟩))
        · exact (st m hm h0 hm1 hv hm2).1 k x hi
      · rw [T.Q_eq.2 ⟨h1, z⟩] at hi
        have h0 : m ≠ 0 := fun h' => T.big_Q I v2 vt ht hi (Or.inl (dv0 (by omega))) h
        have hv : m ≠ v := fun h' => T.big_Q I v2 vt ht hi (Or.inr (dv0 (by omega))) h
        by_cases hm1 : m = 1
        · rw [hm1] at hi; exact p3 k x hi
        by_cases hm2 : m + v = t + 1
        · exact p5 k x (hi.trans (T.Q_eq.2 ⟨dv0 (by omega), z⟩))
        · exact (st m hm h0 hm1 hv hm2).2.1 k x hi
      · rw [T.R_eq.2 ⟨h1, z⟩] at hi
        have h0 : m ≠ 1 := fun h' => T.big_R I v2 vt ht hi (Or.inl (dv0 (by omega))) h
        have hv : m + v ≠ t + 1 := fun h' => T.big_R I v2 vt ht hi (Or.inr (dv0 (by omega))) h
        by_cases hm1 : m = 0
        · rw [hm1] at hi; exact p6 k x hi
        by_cases hm2 : m = v
        · rw [hm2] at hi; exact p4 k x hi
        · exact (st m hm hm1 h0 hm2 hv).2.2 k x hi
    · exact one h
    · exact re h gT
    · exact re h gF
  intro x y
  induction x using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
  induction y using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
  exact S.trans (all x) (S.symm (all y))

/-- **One cycle.** -/
theorem one_cycle (n1 : 2 * v ≠ t) (n2 : 2 * v ≠ t + 2) (t6 : 6 ≤ t) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have v0 : 0 < v := by omega
  have o0 : 0 < o := T.odd.pos
  have Rr := T.rg (T.ndvd v0 vt)
  have : Fintype (Cy a b c (cu a b c o) 2) := Fintype.ofFinite _
  obtain ⟨col, h⟩ := OverlapDense.done_of_tree (v := cy a b c (cu a b c o) 2)
    (S := star a b c v t o ∪ rest a b c v o) T.H.toHex I (ShortChains.col0_valid T.H (Rr.cv T.H T.xb T.xc))
    (fun z => z.exists_rep) (fun x y => cy_iff) (T.tree_free v2 vt ht n1 n2 t6) (T.joins I v2 vt ht n1 n2 t6) (by
      have h1 := T.many I v2 vt ht
      rw [Nat.card_eq_fintype_card] at h1
      have h2 := card_union_le (star a b c v t o) (rest a b c v o)
      have h3 := card_star (a := a) (b := b) (c := c) (v := v) (t := t) (o := o)
      have h4 := card_rest (a := a) (b := b) (c := c) (v := v) o0
      have h5 := card_JJ (v := v) (t := t) v2 vt ht
      obtain ⟨n, hn⟩ := ht
      have e0 : t = 2 * (JJ v t).card + 4 := by omega
      have e1 : t * o = 2 * ((JJ v t).card * o) + 4 * o :=
        (congrArg (· * o) e0).trans (by ring)
      omega)
  exact ⟨col, h.valid, h.one⟩

end Tor
end ReflAbelW
