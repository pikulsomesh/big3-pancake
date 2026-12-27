import EvenRefl.Paired
import EvenRefl.Sols
import EvenOverlap.Parity

/-! The cycles of the exploded 2-factor through `D` and its neighbours, if `D ∩ aDa = {1, r}`. Such a
cycle contains a whole interval between two cut edges at some neighbour `(cb)ⁱaD` of `D`. The interval
is short (`n` steps, from `(cb)ⁱa`) or long (`|cb| - n` steps, from `(cb)ⁱa(cb)ⁿ`). -/

namespace EvenRefl

open HardCase PathTheorem CoreLoop OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open ReflDense (Sol)
open ShortChains (Common)
open Explode (ex ex_valid one_mem_tri mk_iff)
open EvenOverlap (Meets bs D_form ib ia ic s_mem)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- `x` and `y` are on one cycle of the exploded 2-factor. -/
abbrev Re (a b c : G) (D : Subgroup G) (x y : G) : Prop := (fac a b c (ex a b c D)).Reachable x y

/-- Where an interval starts: the short one for `t = false`, the long one for `t = true`. -/
def base (a b c : G) (n : ℕ) (t : Bool) (i : ℤ) : G :=
  if t then (c * b) ^ i * a * (c * b) ^ (n : ℤ) else (c * b) ^ i * a

/-- The `j`-th free place, from the same end of both intervals. -/
def place (a b c : G) (t : Bool) (i : ℤ) (j : ℤ) : G :=
  (c * b) ^ i * a * (c * b) ^ (if t then -j else j)

/-- The number of steps of an interval. -/
noncomputable def len (b c : G) (n : ℕ) (t : Bool) : ℕ := if t then orderOf (c * b) - n else n

section
variable [Finite G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H xa xb xc E

lemma zpow_s (j : ℤ) : (c * b) ^ (j + orderOf (c * b)) = (c * b) ^ j := by
  rw [zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]

lemma zpow_ne {j : ℤ} (h0 : 0 < j) (h1 : j < orderOf (c * b)) : (c * b) ^ j ≠ 1 := fun h => by
  have := Int.le_of_dvd h0 (orderOf_dvd_iff_zpow_eq_one.2 h); omega

lemma zpow_ne' {j j' : ℤ} (h0 : 0 ≤ j) (h1 : j < orderOf (c * b)) (h0' : 0 ≤ j')
    (h1' : j' < orderOf (c * b)) (h : (c * b) ^ j = (c * b) ^ j') : j = j' := by
  have h2 := orderOf_dvd_sub_iff_zpow_eq_zpow.2 h
  obtain ⟨k, hk⟩ := h2
  have h3 : (0 : ℤ) < orderOf (c * b) := by omega
  have h4 : k < 1 := by
    by_contra h; push Not at h; nlinarith
  have h5 : -1 < k := by
    by_contra h; push Not at h; nlinarith
  obtain rfl : k = 0 := by omega
  omega

lemma s_form {d : G} (hd : d ∈ D) : ∃ i : ℤ, d = (c * b) ^ i ∨ d = (c * b) ^ i * r := E.form H hd

lemma ref_eq (i : ℤ) : (c * b) ^ i * b = (c * b) ^ (i - n) * r := by
  rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, sub_add_cancel]

/-- The elements `d a (cb)ʲ` on hexagons that meet `D`. -/
lemma meets_iff {d : G} (hd : d ∈ D) (j : ℤ) :
    Meets a b D (d * a * (c * b) ^ j) ↔ (c * b) ^ j = 1 ∨ (c * b) ^ j = (c * b) ^ (n : ℤ) := by
  unfold Meets
  rw [one_mem_tri H]
  have h1 : d * a * (c * b) ^ j ∉ D := fun h => by
    rw [D.mul_mem_cancel_right (s_mem H j), D.mul_mem_cancel_left hd] at h
    exact H.a_notMem h
  have h2 : d * a * (c * b) ^ j * a ∈ D ↔ (c * b) ^ j = 1 := by
    rw [mul_assoc, mul_assoc, D.mul_mem_cancel_left hd, ← mul_assoc]
    exact ⟨E.rot H xa xb xc j, fun h => by rw [h, mul_one, H.a2]; exact D.one_mem⟩
  have h3 : d * a * (c * b) ^ j * b * a ∈ D ↔ (c * b) ^ j = (c * b) ^ (n : ℤ) := by
    rw [mul_assoc _ _ b, ref_eq H xa xb xc E, show d * a * ((c * b) ^ (j - n) * r) * a =
      d * (a * (c * b) ^ (j - n) * a) * r by simp only [mul_assoc]; rw [E.com],
      D.mul_mem_cancel_right E.mem, D.mul_mem_cancel_left hd]
    constructor
    · intro h
      have := E.rot H xa xb xc _ h
      rwa [zpow_sub, mul_inv_eq_one] at this
    · intro h
      rw [zpow_sub, h, mul_inv_cancel, mul_one, H.a2]; exact D.one_mem
  simp only [h1, h2, h3, false_or]

/-- The points `u(cb)ᶻaD` are different. -/
lemma pa_inj {u : G} {z z' : ℤ} (h : ((u * (c * b) ^ z * a : G) : G ⧸ D) = (u * (c * b) ^ z' * a : G)) :
    (c * b) ^ z = (c * b) ^ z' := by
  have h1 := QuotientGroup.eq.1 h
  rw [show (u * (c * b) ^ z * a)⁻¹ * (u * (c * b) ^ z' * a) = a * (c * b) ^ (z' - z) * a by
    rw [mul_inv_rev, ia H, zpow_sub, mul_inv_rev, ((Commute.refl (c * b)).zpow_zpow z' z).inv_right.eq]
    group] at h1
  have := E.rot H xa xb xc _ h1
  rw [zpow_sub, mul_inv_eq_one] at this
  exact this.symm

lemma outer_T {i z : ℤ} (h0 : (c * b) ^ z ≠ 1) (h : ¬ Sol (c * b) (a * r) z) :
    Outer a D (((c * b) ^ i * a * (c * b) ^ z * a : G) : G ⧸ D) := by
  refine ⟨fun h1 => h0 ?_, fun h1 => h ?_⟩
  · have h2 := QuotientGroup.eq.1 h1
    rw [mul_one, D.inv_mem_iff, mul_assoc, mul_assoc, D.mul_mem_cancel_left (s_mem H i),
      ← mul_assoc] at h2
    exact E.rot H xa xb xc z h2
  · obtain ⟨x, h2, h3⟩ := h1
    refine E.tri H xa xb xc (u := a) (e := z) ⟨(c * b) ^ (-i) * x, ?_, ?_⟩
    · rw [H.a2, QuotientGroup.eq, mul_one]
      have h4 : x ∈ D := by simpa using QuotientGroup.eq.1 h2.symm
      exact D.inv_mem (D.mul_mem (s_mem H _) h4)
    · have h4 := QuotientGroup.eq.1 h3
      rw [QuotientGroup.eq]
      rwa [show ((c * b) ^ (-i) * x * a)⁻¹ * (a * (c * b) ^ z * a) =
        (x * a)⁻¹ * ((c * b) ^ i * a * (c * b) ^ z * a) by rw [zpow_neg]; group]

/-- A solution gives a common neighbour of `D` and `aD`. -/
lemma sol_nb {z : ℤ} (h : Sol (c * b) (a * r) z) :
    ShortChains.Nb a D ((1 : G) : G ⧸ D) (a * (c * b) ^ z * a : G) ∧
      ShortChains.Nb a D (a : G ⧸ D) (a * (c * b) ^ z * a : G) := by
  refine ⟨⟨(c * b) ^ z, ?_, ?_⟩, ⟨a * (c * b) ^ z, ?_, rfl⟩⟩
  · exact QuotientGroup.eq.2 (by rw [mul_one]; exact D.inv_mem (s_mem H z))
  · have h1 : a * r * (c * b) ^ (-z) * (a * r) = _ := h.neg (E.xx H)
    rw [E.conj_a H, neg_neg] at h1
    rw [h1, show (c * b) ^ z * (a * r) * (c * b) ^ z = (c * b) ^ z * a * (r * (c * b) ^ z) by
      simp only [mul_assoc]]
    exact (QuotientGroup.mk_mul_of_mem _ (D.mul_mem E.mem (s_mem H z))).symm
  · exact QuotientGroup.mk_mul_of_mem _ (s_mem H z)

/-- The solutions among distinct powers are at most `J`. -/
lemma card_sols {J : ℕ} (hJ : Common a D J) (S : Finset ℤ)
    (h1 : ∀ z ∈ S, Sol (c * b) (a * r) z)
    (h2 : ∀ z ∈ S, ∀ z' ∈ S, (c * b) ^ z = (c * b) ^ z' → z = z') : S.card ≤ J := by
  have hne : ((1 : G) : G ⧸ D) ≠ (a : G) := by have := H.ne1 1; rwa [one_mul] at this
  refine le_trans ?_ (hJ _ _ hne)
  rw [← card_image_of_injOn (s := S) (f := fun z => ((a * (c * b) ^ z * a : G) : G ⧸ D))
    fun z hz z' hz' h => h2 z hz z' hz' (pa_inj H xa xb xc E h), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)
  obtain ⟨z, hz, rfl⟩ := mem_image.1 (mem_coe.1 hp)
  exact sol_nb H xa xb xc E (h1 z hz)

lemma nm_len (t : Bool) : ((len b c n t : ℕ) : ℤ) = if t then (orderOf (c * b) : ℤ) - n else n := by
  have := E.nm
  cases t
  · rfl
  · simp only [len, ite_true]; omega

lemma sol_len (t : Bool) : Sol (c * b) (a * r) (len b c n t) := by
  rw [nm_len H xa xb xc E]
  have h : Sol (c * b) (a * r) n := E.tri_n H
  cases t
  · exact h
  · refine sol_congr ?_ (h.neg (E.xx H))
    simp only [ite_true]
    rw [show (orderOf (c * b) : ℤ) - n = -n + orderOf (c * b) by ring, zpow_s H xa xb xc E]

/-- The two other points of the hexagon at a place. -/
lemma nb_place (t : Bool) (i j : ℤ) (σ : Bool) :
    ((nb a b (place a b c t i j) σ : G) : G ⧸ D) =
      ((c * b) ^ i * a * (c * b) ^ ((if t then -j else j) - if σ then (n : ℤ) else 0) * a : G) := by
  cases σ
  · simp only [nb, place, Bool.false_eq_true, ite_false, sub_zero]
  · simp only [nb, place, ite_true]
    rw [mul_assoc _ _ b, ref_eq H xa xb xc E,
      show ∀ y w : G, y * (w * r) * a = y * w * a * r by intro y w; simp only [mul_assoc]; rw [E.com]]
    exact QuotientGroup.mk_mul_of_mem _ E.mem

lemma place_outer {t : Bool} {i j : ℤ} (h0 : 0 < j) (h1 : j < len b c n t)
    (h2 : ¬ Sol (c * b) (a * r) j) (h3 : ¬ Sol (c * b) (a * r) (len b c n t - j)) (σ : Bool) :
    Outer a D (nb a b (place a b c t i j) σ : G) := by
  have hn := E.nm
  have h4 := E.n0
  have xx := E.xx H
  rw [nb_place H xa xb xc E]
  rw [nm_len H xa xb xc E] at h1 h3
  have ne := fun j => zpow_ne H xa xb xc E (j := j)
  have neg : ∀ z : ℤ, (c * b) ^ z ≠ 1 → (c * b) ^ (-z) ≠ 1 := fun z h h' => h (by
    rwa [zpow_neg, inv_eq_one] at h')
  have sneg : ∀ z, ¬ Sol (c * b) (a * r) z → ¬ Sol (c * b) (a * r) (-z) := fun z h h' => h (by
    have := h'.neg xx; rwa [neg_neg] at this)
  cases t <;> cases σ <;> simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero] at *
  · exact outer_T H xa xb xc E (ne _ h0 (by omega)) h2
  · rw [show j - (n : ℤ) = -(n - j) by ring]
    exact outer_T H xa xb xc E (neg _ (ne _ (by omega) (by omega))) (sneg _ h3)
  · exact outer_T H xa xb xc E (neg _ (ne _ h0 (by omega))) (sneg _ h2)
  · have e : (c * b) ^ (-j - (n : ℤ)) = (c * b) ^ ((orderOf (c * b) : ℤ) - n - j) := by
      rw [← zpow_s H xa xb xc E]; congr 1; ring
    exact outer_T H xa xb xc E (by rw [e]; exact ne _ (by omega) (by omega))
      fun h => h3 (sol_congr e h)

lemma place_point (t : Bool) (i j : ℤ) :
    ((place a b c t i j : G) : G ⧸ D) = ((c * b) ^ i * a : G) :=
  QuotientGroup.mk_mul_of_mem _ (s_mem H _)

lemma nb_nb (e : G) (σ : Bool) : ShortChains.Nb a D (e : G ⧸ D) (nb a b e σ : G) := by
  cases σ
  · exact ⟨e, rfl, rfl⟩
  · exact ⟨e * b, H.pb _, rfl⟩

/-- `(cb)ⁱaD` is a neighbour of `D`. -/
lemma nb_S (i : ℤ) : ShortChains.Nb a D ((1 : G) : G ⧸ D) ((c * b) ^ i * a : G) :=
  ⟨(c * b) ^ i, QuotientGroup.eq.2 (by rw [mul_one]; exact D.inv_mem (s_mem H i)), rfl⟩

/-- A hexagon away from `D` is untouched. -/
lemma untouched {e : G} (h : ¬ Meets a b D e) : ∀ x ∈ hexagon a b e, ex a b c D x = a := by
  intro y hy
  have h1 : ((1 : G) : G ⧸ D) ∉ tri a b D y := by rw [CoreLoop.tri_hexagon H hy]; exact h
  rw [ex, ite_eq_right fun h => h1 ((one_mem_tri H).2 (Or.inl h)), ite_eq_right h1]

lemma place_untouched {t : Bool} {i j : ℤ} (h0 : 0 < j) (h1 : j < len b c n t) :
    ∀ x ∈ hexagon a b (place a b c t i j), ex a b c D x = a := by
  have hn := E.nm
  have h4 := E.n0
  rw [nm_len H xa xb xc E] at h1
  refine untouched H xa xb xc E fun h => ?_
  rw [place, meets_iff H xa xb xc E (s_mem H i)] at h
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
  · rcases h with h | h
    · exact zpow_ne H xa xb xc E h0 (by omega) h
    · have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) h
      omega
  · rw [← zpow_s H xa xb xc E] at h
    rcases h with h | h
    · exact zpow_ne H xa xb xc E (by omega) (by omega) h
    · have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) h
      omega

include I

lemma da_notMem {d : G} (hd : d ∈ D) (j : ℤ) : d * a * (c * b) ^ j ∉ D := fun h => by
  rw [D.mul_mem_cancel_right (s_mem H j), D.mul_mem_cancel_left hd] at h
  exact H.a_notMem h

lemma edge_c {y : G} (hy : y ∉ D) : Re a b c D y (y * c) := by
  refine (I.adj (ex_valid H) (by simp) y ?_).reachable
  unfold ex
  rw [ite_eq_right hy]
  split_ifs
  exacts [I.bc.symm, I.ac.symm]

lemma edge_D {y : G} (hy : y ∈ D) : Re a b c D y (y * a) ∧ Re a b c D y (y * b) := by
  have h : ex a b c D y = c := by unfold ex; rw [ite_eq_left hy]
  exact ⟨(I.adj (ex_valid H) (by simp) y (by rw [h]; exact I.ac)).reachable,
    (I.adj (ex_valid H) (by simp) y (by rw [h]; exact I.bc)).reachable⟩

/-- One step along an interval. -/
lemma step_arc {d : G} (hd : d ∈ D) {j : ℤ}
    (h : ¬ ((c * b) ^ (j + 1) = 1 ∨ (c * b) ^ (j + 1) = (c * b) ^ (n : ℤ))) :
    Re a b c D (d * a * (c * b) ^ j) (d * a * (c * b) ^ (j + 1)) := by
  have h1 := da_notMem H I xa xb xc E hd j
  refine (edge_c H I xa xb xc E h1).trans ?_
  have e : d * a * (c * b) ^ (j + 1) = d * a * (c * b) ^ j * c * b := by
    rw [zpow_add_one]; simp only [mul_assoc]
  rw [← meets_iff H xa xb xc E hd, e, EvenOverlap.meets_b H] at h
  rw [e]
  refine (I.adj (ex_valid H) (by simp) _ ?_).reachable
  unfold ex
  rw [ite_eq_right fun h' => h1 ((D.mul_mem_cancel_right H.c_mem).1 h'),
    ite_eq_right (show ((1 : G) : G ⧸ D) ∉ tri a b D _ from h)]
  exact I.ab.symm

lemma run_arc {d : G} (hd : d ∈ D) (j : ℤ) (k : ℕ)
    (h : ∀ i : ℕ, i < k → ¬ ((c * b) ^ (j + i + 1) = 1 ∨ (c * b) ^ (j + i + 1) = (c * b) ^ (n : ℤ))) :
    Re a b c D (d * a * (c * b) ^ j) (d * a * (c * b) ^ (j + k)) := by
  induction k with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ k ih =>
    refine (ih fun i hi => h i (by omega)).trans ?_
    have := step_arc H I xa xb xc E hd (h k (by omega))
    rwa [show j + ((k + 1 : ℕ) : ℤ) = j + k + 1 by push_cast; ring]

lemma run_short {d : G} (hd : d ∈ D) {k : ℕ} (hk : k < n) :
    Re a b c D (d * a) (d * a * (c * b) ^ (k : ℤ)) := by
  have hn := E.nm
  have := run_arc H I xa xb xc E hd 0 k fun i hi => by
    rintro (h | h)
    · exact zpow_ne H xa xb xc E (by omega) (by omega) h
    · have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) h
      omega
  rwa [zpow_zero, mul_one, zero_add] at this

lemma run_long {d : G} (hd : d ∈ D) {k : ℕ} (hk : n ≤ k) (hk' : k < orderOf (c * b)) :
    Re a b c D (d * a * (c * b) ^ (n : ℤ)) (d * a * (c * b) ^ (k : ℤ)) := by
  have hn := E.n0
  have := run_arc H I xa xb xc E hd n (k - n) fun i hi => by
    rintro (h | h)
    · exact zpow_ne H xa xb xc E (by omega) (by omega) h
    · have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) h
      omega
  rwa [show (n : ℤ) + ((k - n : ℕ) : ℤ) = k by omega] at this

lemma shift_base (t : Bool) (i : ℤ) :
    Re a b c D (base a b c n t i) (base a b c n t (if t then i - n else i + n)) := by
  have hn := E.n0
  have hm := E.nm
  have hi := s_mem H i
  cases t
  · simp only [base, Bool.false_eq_true, ite_false]
    refine (run_short H I xa xb xc E hi (k := n - 1) (by omega)).trans
      ((edge_c H I xa xb xc E (da_notMem H I xa xb xc E hi _)).trans ?_)
    have e : (c * b) ^ i * a * (c * b) ^ (((n - 1 : ℕ) : ℤ)) * c = (c * b) ^ i * r * a := by
      rw [mul_assoc _ _ c, show ((n - 1 : ℕ) : ℤ) = n - 1 by omega, ← EvenOverlap.sc H, zpow_natCast,
        ← E.eq, mul_assoc, E.com, ← mul_assoc]
    rw [e]
    have hr := D.mul_mem hi E.mem
    refine (edge_D H I xa xb xc E hr).1.symm.trans ((edge_D H I xa xb xc E hr).2.trans ?_)
    have e2 : (c * b) ^ i * r * b = (c * b) ^ (i + n) := by
      rw [mul_assoc, E.eq, mul_assoc, H.b2, mul_one, ← zpow_natCast, ← zpow_add]
    rw [e2]
    exact (edge_D H I xa xb xc E (s_mem H _)).1
  · simp only [base, ite_true]
    refine (run_long H I xa xb xc E hi (k := orderOf (c * b) - 1) (by omega) (by omega)).trans
      ((edge_c H I xa xb xc E (da_notMem H I xa xb xc E hi _)).trans ?_)
    have e : (c * b) ^ i * a * (c * b) ^ (((orderOf (c * b) - 1 : ℕ) : ℤ)) * c = (c * b) ^ i * a * b := by
      rw [mul_assoc _ _ c, show ((orderOf (c * b) - 1 : ℕ) : ℤ) = orderOf (c * b) - 1 by omega,
        ← EvenOverlap.sc H, zpow_natCast, pow_orderOf_eq_one, one_mul]
    rw [e]
    have h1 : (c * b) ^ i * a * b ∉ D := fun h => by
      have := da_notMem H I xa xb xc E hi 0
      rw [zpow_zero, mul_one] at this
      exact this ((D.mul_mem_cancel_right H.b_mem).1 h)
    have h2 : Meets a b D ((c * b) ^ i * a * b) := by
      rw [EvenOverlap.meets_b H]
      have := (meets_iff H xa xb xc E hi 0).2 (Or.inl (zpow_zero _))
      rwa [zpow_zero, mul_one] at this
    have h3 : ex a b c D ((c * b) ^ i * a * b) = b := by
      unfold ex; rw [ite_eq_right h1, ite_eq_left (show ((1 : G) : G ⧸ D) ∈ tri a b D _ from h2)]
    have h4 := (I.adj (ex_valid H) (s := a) (by simp) ((c * b) ^ i * a * b)
      (by rw [h3]; exact I.ab)).reachable
    have e3 : (c * b) ^ i * a * b * a = (c * b) ^ (i - n) * a * (c * b) ^ (n : ℤ) := by
      calc (c * b) ^ i * a * b * a = (c * b) ^ i * (a * b * a) := by simp only [mul_assoc]
        _ = (c * b) ^ i * b * a * b := by rw [H.braid]; simp only [mul_assoc]
        _ = (c * b) ^ (i - n) * r * a * b := by rw [ref_eq H xa xb xc E]
        _ = (c * b) ^ (i - n) * a * (r * b) := by rw [mul_assoc _ r a, ← E.com]; simp only [mul_assoc]
        _ = _ := by rw [E.eq, mul_assoc _ b b, H.b2, mul_one, zpow_natCast]
    rwa [e3] at h4

/-- The starting points of one kind lie on at most `min(n, |cb| - n)` cycles. -/
lemma base_mod (t : Bool) {N : ℕ} (hN : N = n ∨ N = orderOf (c * b) - n) (i k : ℤ) :
    Re a b c D (base a b c n t i) (base a b c n t (i + N * k)) := by
  have hm := E.nm
  have per : ∀ i, base a b c n t (i + orderOf (c * b)) = base a b c n t i := fun i => by
    unfold base; rw [zpow_s H xa xb xc E]
  have h1 : ∀ i, Re a b c D (base a b c n t i) (base a b c n t (i + n)) := fun i => by
    have h2 := shift_base H I xa xb xc E t i
    cases t
    · exact h2
    · have h3 := shift_base H I xa xb xc E true (i + n)
      simp only [ite_true, add_sub_cancel_right] at h3
      exact h3.symm
  have h2 : ∀ i, Re a b c D (base a b c n t i) (base a b c n t (i + N)) := fun i => by
    rcases hN with rfl | rfl
    · exact h1 i
    · have h3 := h1 (i + (orderOf (c * b) - n : ℕ))
      rw [show i + ((orderOf (c * b) - n : ℕ) : ℤ) + n = i + orderOf (c * b) by omega, per] at h3
      exact h3.symm
  induction k using Int.induction_on with
  | zero => rw [mul_zero, add_zero]
  | succ k ih => exact ih.trans (by have := h2 (i + N * k); rwa [show i + N * k + N = i + N * ((k : ℤ) + 1) by ring] at this)
  | pred k ih => exact ih.trans (by
      have := h2 (i + N * (-(k : ℤ) - 1))
      rw [show i + N * (-(k : ℤ) - 1) + N = i + N * (-(k : ℤ)) by ring] at this
      exact this.symm)

lemma place_base {t : Bool} {i j : ℤ} (h0 : 0 < j) (h1 : j < len b c n t) :
    Re a b c D (base a b c n t i) (place a b c t i j) := by
  have hn := E.nm
  rw [nm_len H xa xb xc E] at h1
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true, base, place] at *
  · exact run_short H I xa xb xc E (s_mem H i) (by omega)
  · rw [← zpow_s H xa xb xc E (-(k : ℤ)), show -(k : ℤ) + orderOf (c * b) = ((orderOf (c * b) - k : ℕ) : ℤ) by omega]
    exact run_long H I xa xb xc E (s_mem H i) (by omega) (by omega)

/-- Every element at `D` or a neighbour of `D` is on the cycle of a starting point. -/
lemma cover {x : G} (hx : ¬ Outer a D (x : G ⧸ D)) :
    ∃ t i, Re a b c D (base a b c n t i) x := by
  by_cases hD : x ∈ D
  · obtain ⟨i, rfl | rfl⟩ := s_form H xa xb xc E hD
    · exact ⟨false, i, (edge_D H I xa xb xc E hD).1.symm⟩
    · refine ⟨false, i + n, ((edge_D H I xa xb xc E hD).2.trans ?_).symm⟩
      have e2 : (c * b) ^ i * r * b = (c * b) ^ (i + n) := by
        rw [mul_assoc, E.eq, mul_assoc, H.b2, mul_one, ← zpow_natCast, ← zpow_add]
      rw [e2]
      exact (edge_D H I xa xb xc E (s_mem H _)).1
  · have h1 : BagTree.Nb a D ((1 : G) : G ⧸ D) x := by
      by_contra h
      refine hx ⟨fun h2 => hD ?_, h⟩
      exact mk_iff.1 h2.symm
    obtain ⟨z, h2, h3⟩ := h1
    have hz : z ∈ D := mk_iff.1 h2.symm
    obtain ⟨i, h4⟩ : ∃ i : ℤ, (((c * b) ^ i * a : G) : G ⧸ D) = x := by
      obtain ⟨i, rfl | rfl⟩ := s_form H xa xb xc E hz
      · exact ⟨i, h3⟩
      · refine ⟨i, ?_⟩
        rw [← h3, mul_assoc _ r a, ← E.com, ← mul_assoc]
        exact (QuotientGroup.mk_mul_of_mem _ E.mem).symm
    obtain ⟨e, he, rfl⟩ : ∃ e ∈ D, x = (c * b) ^ i * a * e :=
      ⟨_, QuotientGroup.eq.1 h4, (mul_inv_cancel_left _ _).symm⟩
    have key : ∀ j : ℤ, ∃ t i', Re a b c D (base a b c n t i') ((c * b) ^ i * a * (c * b) ^ j) := by
      intro j
      have m0 : (0 : ℤ) < orderOf (c * b) := by exact_mod_cast orderOf_pos (c * b)
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j m0.ne')
      have hk' := Int.emod_lt_of_pos j m0
      rw [← zpow_mod_orderOf _ j, hk]
      rcases Nat.lt_or_ge k n with h | h
      · exact ⟨false, i, run_short H I xa xb xc E (s_mem H i) h⟩
      · exact ⟨true, i, run_long H I xa xb xc E (s_mem H i) h (by omega)⟩
    obtain ⟨j, rfl | rfl⟩ := D_form H he
    · exact key j
    · obtain ⟨t, i', h5⟩ := key j
      refine ⟨t, i', h5.trans ?_⟩
      rw [← mul_assoc]
      exact edge_c H I xa xb xc E (da_notMem H I xa xb xc E (s_mem H i) j)

end

end EvenRefl
