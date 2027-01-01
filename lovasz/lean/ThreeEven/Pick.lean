import ThreeEven.Strand
import StraightThree.Rainbow

/-! The other points of the hexagons at the neighbours of `D`, and one hexagon for every pair of neighbours
(`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase Explode EvenOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℤ}

/-- The neighbours of the point `sⁱaD`. -/
def pt (a b c : G) (D : Subgroup G) (i q : ℤ) : G ⧸ D := (((c * b) ^ i * a * (c * b) ^ q * a : G) : G ⧸ D)

/-- Some hexagon away from `D` has two neighbours of `D`. -/
def Special (a b c : G) (D : Subgroup G) (n : ℤ) : Prop :=
  ∃ p j : ℤ, ¬ n ∣ p ∧ a * (c * b) ^ p * a * (c * b) ^ j * a ∈ D

lemma small {N d t : ℤ} (h : d = 2 * N * t) (h1 : -(2 * N) < d) (h2 : d < 2 * N) : t = 0 := by
  have hN : 0 < N := by omega
  rcases lt_trichotomy t 0 with h3 | h3 | h3
  · have h4 : 2 * N * t ≤ 2 * N * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact h3
  · have h4 : 2 * N * 1 ≤ 2 * N * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

section
variable (H : Pts a b c D) (R : Ref a b c D n)
include H

lemma inv_pt (i q i' q' : ℤ) : ((c * b) ^ i * a * (c * b) ^ q * a)⁻¹ * ((c * b) ^ i' * a * (c * b) ^ q' * a) =
    a * ((c * b) ^ (-q) * (a * (c * b) ^ (i' - i) * a) * (c * b) ^ q') * a := by
  rw [show i' - i = -i + i' by ring, zpow_add, zpow_neg, zpow_neg]
  simp only [mul_inv_rev, ia H, mul_assoc]

/-- A vertex of a hexagon at `D` is in `D` or at a neighbour of `D`. -/
lemma tri_cases {x : G} (h : ((1 : G) : G ⧸ D) ∈ tri a b D x) :
    x ∈ D ∨ ∃ d ∈ D, x = d * a ∨ x = d * a * b := by
  rcases (one_mem_tri H).1 h with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, h, Or.inl (by rw [H.aa])⟩
  · exact Or.inr ⟨_, h, Or.inr (by rw [H.aa, H.bb])⟩

include R

/-- The rotation `sⁿ` between two edges `a`. -/
lemma asa : a * (c * b) ^ n * a = (c * b) ^ (-n) * a * b := by
  have h1 : a * (c * b) ^ n * a = a * ((c * b) ^ n * b) * a * (a * b * a) := by
    simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b, H.b2]
  rw [h1, R.cen, H.braid, bs H, mul_assoc _ b, ← mul_assoc b (b * a), ← mul_assoc b b, H.b2, one_mul, mul_assoc]

lemma pt_eq {i q q' : ℤ} : pt a b c D i q = pt a b c D i q' ↔ 2 * n ∣ q' - q := by
  rw [pt, pt, QuotientGroup.eq, inv_pt H, sub_self, zpow_zero, mul_one, H.a2, mul_one, ← zpow_add, R.rot,
    neg_add_eq_sub]

lemma pt_mod (i q m : ℤ) : pt a b c D (i + 2 * n * m) q = pt a b c D i q := by
  have h1 : pt a b c D (i + 2 * n * m) q = pt a b c D i (q - 2 * n * m) := by
    have h2 := as H R (j := -(2 * n * m)) (dvd_neg.2 (Dvd.intro m rfl))
    rw [neg_neg] at h2
    rw [pt, pt, zpow_add, mul_assoc ((c * b) ^ i) _ a, ← h2, sub_eq_add_neg, add_comm q, zpow_add _ _ q]
    simp only [mul_assoc]
  rw [h1, pt_eq H R]
  exact ⟨m, by ring⟩

/-- A point that is a neighbour of two partner points gives a special hexagon. -/
lemma special_of_partner {i i' q q' : ℤ} (hi : i' = i + n) (hq : ¬ n ∣ q) (h : pt a b c D i q = pt a b c D i' q') :
    Special a b c D n := by
  rw [pt, pt, QuotientGroup.eq, inv_pt H, hi, add_sub_cancel_left, asa H R] at h
  have e : a * ((c * b) ^ (-q) * ((c * b) ^ (-n) * a * b) * (c * b) ^ q') * a =
      a * (c * b) ^ (-q + -n) * a * (c * b) ^ (-q' + -n) * a * ((c * b) ^ (-n) * b) := by
    rw [zpow_add, zpow_add]
    have h1 : b * (c * b) ^ q' * a = (c * b) ^ (-q') * ((c * b) ^ (-n) * a * (c * b) ^ (-n) * b) := by
      rw [bs H, mul_assoc, ba H R]
    calc _ = a * (c * b) ^ (-q) * (c * b) ^ (-n) * a * (b * (c * b) ^ q' * a) := by simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc]
  rw [e, D.mul_mem_cancel_right (D.mul_mem (s_mem H _) H.b_mem)] at h
  exact ⟨_, _, fun h1 => hq (by
    have h2 := dvd_add (dvd_neg.2 h1) (dvd_neg.2 (dvd_refl n))
    rwa [show -(-q + -n) + -n = q by ring] at h2), h⟩

/-- The neighbours of `D` are `sᵉaD`. -/
lemma nbr_form {d : G} (hd : d ∈ D) : ∃ e : ℤ, ((d * a : G) : G ⧸ D) = ((c * b) ^ e * a : G) := by
  obtain ⟨j, rfl | rfl⟩ := D_form H hd
  · exact ⟨j, rfl⟩
  · refine ⟨j + 1 - n, ?_⟩
    have e : (c * b) ^ j * c * a = (c * b) ^ (j + 1 - n) * a * ((c * b) ^ (-n) * b) := by
      have h1 := sc H (j + 1)
      rw [add_sub_cancel_right] at h1
      rw [← h1, ba' H R, ← zpow_add, ← sub_eq_add_neg, mul_assoc _ _ b]
    rw [e]
    exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (s_mem H _) H.b_mem)

/-- If no hexagon away from `D` has two neighbours of `D`, the point `sⁱa s^q aD` is not a neighbour of `D`. -/
lemma pt_ne (hS : ¬ Special a b c D n) {i q e : ℤ} (hq : ¬ n ∣ q) :
    pt a b c D i q ≠ ((c * b) ^ e * a : G) := fun h => by
  have h1 := QuotientGroup.eq.1 h.symm
  refine hS ⟨-q, e - i, fun h2 => hq (dvd_neg.1 h2), ?_⟩
  have h2 := D.inv_mem h1
  have e1 : (((c * b) ^ e * a)⁻¹ * ((c * b) ^ i * a * (c * b) ^ q * a))⁻¹ =
      a * (c * b) ^ (-q) * a * (c * b) ^ (e - i) * a := by
    rw [show e - i = -i + e by ring, zpow_add, zpow_neg, zpow_neg]
    simp only [mul_inv_rev, ia H, inv_inv, mul_assoc]
  rwa [e1] at h2

lemma pt_ne_one {i q : ℤ} (hq : ¬ n ∣ q) : pt a b c D i q ≠ ((1 : G) : G ⧸ D) := fun h => by
  have h1 : (c * b) ^ i * a * (c * b) ^ q * a ∈ D := by
    have := QuotientGroup.eq.1 h.symm; rwa [inv_one, one_mul] at this
  have h2 : (c * b) ^ i * (a * (c * b) ^ q * a) ∈ D := by simpa only [mul_assoc] using h1
  exact hq ((Dvd.intro_left 2 rfl).trans ((R.rot q).1 ((D.mul_mem_cancel_left (s_mem H i)).1 h2)))

/-- From a neighbour `x` of the neighbour `sⁱaD` of `D`, the step towards it and the opposite step. -/
lemma opp {x : G} {i q : ℤ} (h : (x : G ⧸ D) = pt a b c D i q) : ∃ u : ℤ,
    ((x * (c * b) ^ u * a : G) : G ⧸ D) = ((c * b) ^ i * a : G) ∧
    ((x * (c * b) ^ (u + n) * a : G) : G ⧸ D) = pt a b c D i (q - n) := by
  have h1 := QuotientGroup.eq.1 h
  have key : ∀ (d : G) (e : ℤ), x * d = (c * b) ^ i * a * (c * b) ^ q * a → d = (c * b) ^ e →
      ((x * (c * b) ^ e * a : G) : G ⧸ D) = ((c * b) ^ i * a : G) ∧
      ((x * (c * b) ^ (e + n) * a : G) : G ⧸ D) = pt a b c D i (q - n) := by
    rintro d e h2 rfl
    constructor
    · rw [h2, mul_assoc _ a a, H.a2, mul_one]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H q)
    · have e1 : x * (c * b) ^ (e + n) * a = (c * b) ^ i * a * (c * b) ^ (q - n) * a * b := by
        rw [zpow_add, ← mul_assoc, h2, mul_assoc _ _ a, mul_assoc _ a, ← mul_assoc a, asa H R, sub_eq_add_neg, zpow_add]
        simp only [mul_assoc]
      rw [e1]; exact QuotientGroup.mk_mul_of_mem _ H.b_mem
  obtain ⟨e, h2 | h2⟩ := D_form H h1
  · exact ⟨e, key _ e (by rw [mul_inv_cancel_left]) h2⟩
  · have h3 : x * (c * b) ^ (e + 1) * b = (c * b) ^ i * a * (c * b) ^ q * a := by
      have h4 := sc H (e + 1)
      rw [add_sub_cancel_right] at h4
      rw [mul_assoc, h4, ← h2, mul_inv_cancel_left]
    have h5 : ∀ j : ℤ, (c * b) ^ j * b ∈ D := fun j => D.mul_mem (s_mem H j) H.b_mem
    refine ⟨e + 1 - n, ?_, ?_⟩
    · have h4 : x * (c * b) ^ (e + 1 - n) * a * ((c * b) ^ (-n) * b) = (c * b) ^ i * a * (c * b) ^ q := by
        calc _ = x * (c * b) ^ (e + 1) * b * a := by
              rw [ba' H R, sub_eq_add_neg (e + 1), zpow_add _ (e + 1)]; simp only [mul_assoc]
          _ = _ := by rw [h3, mul_assoc _ a a, H.a2, mul_one]
      rw [← QuotientGroup.mk_mul_of_mem _ (h5 (-n)), h4]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H q)
    · rw [sub_add_cancel]
      have h6 : x * (c * b) ^ (e + 1) = (c * b) ^ i * a * (c * b) ^ q * a * b := by
        rw [← h3, mul_assoc _ b b, H.b2, mul_one]
      have h7 : x * (c * b) ^ (e + 1) * a = (c * b) ^ i * a * (c * b) ^ (q - n) * a * (c * b) ^ (-n) := by
        calc _ = (c * b) ^ i * a * (c * b) ^ q * (a * b * a) := by rw [h6]; simp only [mul_assoc]
          _ = (c * b) ^ i * a * (c * b) ^ q * b * a * b := by rw [H.braid]; simp only [mul_assoc]
          _ = _ := by rw [bab' H R, sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
      rw [h7]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H _)

/-- Moving along a rotation of the overlap. -/
lemma shift (x : G) (u m : ℤ) : ((x * (c * b) ^ (u + 2 * n * m) * a : G) : G ⧸ D) = (x * (c * b) ^ u * a : G) := by
  have e : x * (c * b) ^ (u + 2 * n * m) * a = x * (c * b) ^ u * a * (a * (c * b) ^ (2 * n * m) * a) := by
    rw [zpow_add]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
  rw [e]; exact QuotientGroup.mk_mul_of_mem _ ((R.rot _).2 (Dvd.intro m rfl))

/-- **No more points.** If the other points of the hexagons at `sʲaD`, `sʲ⁺ⁿaD` are the same for all `j`, every point is `D`,
a neighbour of `D` or one of them. -/
lemma all_pts (hS : ¬ Special a b c D n) {N : Set (G ⧸ D)} (h1 : ∀ i q : ℤ, ¬ n ∣ q → pt a b c D i q ∈ N)
    (h2 : ∀ p ∈ N, ∀ j : Fin n.toNat, ∃ i q : ℤ, (i = ((j : ℕ) : ℤ) ∨ i = ((j : ℕ) : ℤ) + n) ∧ ¬ n ∣ q ∧ p = pt a b c D i q)
    (p : G ⧸ D) : p = ((1 : G) : G ⧸ D) ∨ p ∈ nbrs a D ∨ p ∈ N := by
  have hn := R.pos
  have nb : ∀ e : ℤ, (((c * b) ^ e * a : G) : G ⧸ D) ∈ nbrs a D := fun e => ⟨_, s_mem H e, rfl⟩
  have step : ∀ x : G, ((x : G ⧸ D) = ((1 : G) : G ⧸ D) ∨ (x : G ⧸ D) ∈ nbrs a D ∨ (x : G ⧸ D) ∈ N) →
      (((x * a : G) : G ⧸ D) = ((1 : G) : G ⧸ D) ∨ ((x * a : G) : G ⧸ D) ∈ nbrs a D ∨ ((x * a : G) : G ⧸ D) ∈ N) := by
    intro x hx
    by_cases hF : ((1 : G) : G ⧸ D) ∈ tri a b D x
    · rcases tri_cases H hF with h | ⟨d, hd, rfl | rfl⟩
      · exact Or.inr (Or.inl ⟨x, h, rfl⟩)
      · left; rw [H.aa]; exact mk_one H hd
      · right; left
        refine ⟨d * b, D.mul_mem hd H.b_mem, ?_⟩
        have e : d * a * b * a = d * b * a * b := by
          calc _ = d * (a * b * a) := by simp only [mul_assoc]
            _ = _ := by rw [H.braid]; simp only [mul_assoc]
        rw [e]; exact QuotientGroup.mk_mul_of_mem _ H.b_mem
    · rcases hx with h | ⟨d, hd, h⟩ | h
      · exact absurd ((one_mem_tri H).2 (Or.inl (by simpa using QuotientGroup.eq.1 h.symm))) hF
      · obtain ⟨e, he⟩ := nbr_form H R hd
        have h3 := QuotientGroup.eq.1 (h.trans he).symm
        right; right
        obtain ⟨q, h4 | h4⟩ := D_form H h3
        · have h5 : x = (c * b) ^ e * a * (c * b) ^ q := by rw [← h4, mul_inv_cancel_left]
          rw [h5] at hF ⊢
          exact h1 e q fun h6 => hF ((tog H R (s_mem H e) q).2 h6)
        · have h5 : x = (c * b) ^ e * a * (c * b) ^ (q + 1) * b := by
            have h6 := sc H (q + 1)
            rw [add_sub_cancel_right] at h6
            rw [mul_assoc _ _ b, h6, ← h4, mul_inv_cancel_left]
          rw [h5] at hF ⊢
          rw [H.tri_b] at hF
          have h6 : ¬ n ∣ q + 1 - n := fun h7 => hF ((tog H R (s_mem H e) _).2 (by
            have := dvd_add h7 (dvd_refl n); rwa [sub_add_cancel] at this))
          have h7 : (((c * b) ^ e * a * (c * b) ^ (q + 1) * b * a : G) : G ⧸ D) = pt a b c D e (q + 1 - n) := by
            have e1 : (c * b) ^ e * a * (c * b) ^ (q + 1) * b * a =
                (c * b) ^ e * a * (c * b) ^ (q + 1 - n) * a * ((c * b) ^ (-n) * b) := by
              rw [ba' H R, sub_eq_add_neg, zpow_add _ (q + 1)]; simp only [mul_assoc]
            rw [e1]; exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (s_mem H _) H.b_mem)
          rw [h7]; exact h1 _ _ h6
      · choose i q hi hq hp using fun j => h2 _ h j
        choose u hu hu' using fun j => opp H R (hp j)
        have hqn : ∀ j, ¬ n ∣ q j - n := fun j h3 => hq j (by
          have := dvd_add h3 (dvd_refl n); rwa [sub_add_cancel] at this)
        have hN : 0 < n.toNat := by omega
        have hNn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn.le
        -- the positions of the steps towards the neighbours are different modulo `n`
        let φ : Fin n.toNat → Fin n.toNat := fun j => ⟨(u j % n).toNat, by
          have := Int.emod_lt_of_pos (u j) hn; omega⟩
        have hφ : Function.Injective φ := fun j l hjl => by
          have e1 : u j % n = u l % n := by
            have h3 := congrArg Fin.val hjl
            have h4 := Int.emod_nonneg (u j) hn.ne'
            have h5 := Int.emod_nonneg (u l) hn.ne'
            simp only [φ] at h3; omega
          obtain ⟨t, ht⟩ := Int.ModEq.dvd e1
          rcases Int.even_or_odd' t with ⟨m, rfl | rfl⟩
          · have h3 := shift H R x (u j) m
            rw [show u j + 2 * n * m = u l by linear_combination -ht, hu, hu] at h3
            have h4 := QuotientGroup.eq.1 h3
            have e2 : ((c * b) ^ i l * a)⁻¹ * ((c * b) ^ i j * a) = a * (c * b) ^ (i j - i l) * a := by
              rw [show i j - i l = -i l + i j by ring, zpow_add, zpow_neg]; simp only [mul_inv_rev, ia H, mul_assoc]
            rw [e2, R.rot] at h4
            obtain ⟨t', ht'⟩ := h4
            have hj := j.2
            have hl := l.2
            have h5 : t' = 0 := by
              rcases hi j with h6 | h6 <;> rcases hi l with h7 | h7 <;> exact small ht' (by omega) (by omega)
            rw [h5] at ht'
            refine Fin.ext ?_
            rcases hi j with h6 | h6 <;> rcases hi l with h7 | h7 <;> omega
          · exfalso
            have h3 := shift H R x (u j + n) m
            rw [show u j + n + 2 * n * m = u l by linear_combination -ht, hu, hu'] at h3
            exact pt_ne H R hS (hqn j) h3.symm
        obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hφ) ⟨0, hN⟩
        have h3 : n ∣ u j := by
          have h4 := congrArg Fin.val hj
          have h5 := Int.emod_nonneg (u j) hn.ne'
          simp only [φ] at h4
          exact Int.dvd_of_emod_eq_zero (by omega)
        obtain ⟨t, ht⟩ := h3
        rcases Int.even_or_odd' t with ⟨m, rfl | rfl⟩
        · have h4 := shift H R x 0 m
          rw [show 0 + 2 * n * m = u j by linear_combination -ht, hu, zpow_zero, mul_one] at h4
          rw [← h4]; exact Or.inr (Or.inl (nb _))
        · have h4 := shift H R x 0 (m + 1)
          rw [show 0 + 2 * n * (m + 1) = u j + n by linear_combination -ht, hu', zpow_zero, mul_one] at h4
          rw [← h4]; exact Or.inr (Or.inr (h1 _ _ (hqn j)))
  have key : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G), (x : G ⧸ D) = ((1 : G) : G ⧸ D) ∨ (x : G ⧸ D) ∈ nbrs a D ∨
      (x : G ⧸ D) ∈ N := by
    intro x hx
    have st : ∀ x : G, ((x : G ⧸ D) = ((1 : G) : G ⧸ D) ∨ (x : G ⧸ D) ∈ nbrs a D ∨ (x : G ⧸ D) ∈ N) → ∀ y ∈ ({a, b, c} : Set G),
        (((x * y : G) : G ⧸ D) = ((1 : G) : G ⧸ D) ∨ ((x * y : G) : G ⧸ D) ∈ nbrs a D ∨ ((x * y : G) : G ⧸ D) ∈ N) := by
      rintro x hx y (h | h | h)
      · rw [h]; exact step x hx
      · rw [h, QuotientGroup.mk_mul_of_mem _ H.b_mem]; exact hx
      · rw [h, QuotientGroup.mk_mul_of_mem _ H.c_mem]; exact hx
    induction hx using Subgroup.closure_induction_right with
    | one => exact Or.inl rfl
    | mul_right x _ y hy ih => exact st x ih y hy
    | mul_inv_cancel x _ y hy ih =>
      have h3 : y⁻¹ = y := by
        rcases hy with rfl | rfl | rfl
        exacts [ia H, ib H, ic H]
      rw [h3]; exact st x ih y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  exact key x (by rw [H.gen]; trivial)

/-- The number of points is then odd. -/
lemma card_pts [Fintype G] {N : Finset (G ⧸ D)} (h : ∀ p : G ⧸ D, p = ((1 : G) : G ⧸ D) ∨ p ∈ nbrs a D ∨ p ∈ N)
    (h1 : ∀ p ∈ N, p ≠ ((1 : G) : G ⧸ D) ∧ p ∉ nbrs a D) (hN : N.card + 4 = 4 * n.toNat) :
    Nat.card (G ⧸ D) + 3 = 6 * n.toNat := by
  have h2 : ((1 : G) : G ⧸ D) ∉ nbrs a D := by
    rintro ⟨x, hx, h⟩
    exact H.ne1 x (by rw [← h]; exact mk_one H hx)
  have h3 : (Set.univ : Set (G ⧸ D)) = insert ((1 : G) : G ⧸ D) (nbrs a D ∪ (N : Set (G ⧸ D))) := by
    refine (Set.eq_univ_of_forall fun p => ?_).symm
    rcases h p with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  rw [← Set.ncard_univ, h3, Set.ncard_insert_of_notMem, Set.ncard_union_eq, Set.ncard_coe_finset, R.degree H]
  · omega
  · exact Set.disjoint_left.2 fun p hp hp' => (h1 p hp').2 hp
  · rintro (h4 | h4)
    exacts [h2 h4, (h1 _ h4).1 rfl]

/-- **One hexagon for every pair of neighbours.** If no hexagon away from `D` has two neighbours of `D`, `n ≥ 2` and the
number of points is even, one hexagon can be chosen at one of the two neighbours `sʲaD`, `sʲ⁺ⁿaD` for every `j < n` such
that the other points of the chosen hexagons are all distinct. -/
theorem exists_pick [Fintype G] (h4 : 2 ≤ n) (hv : Even (Nat.card (G ⧸ D))) (hS : ¬ Special a b c D n) : ∃ i p : Fin n.toNat → ℤ,
      (∀ j, (i j = ((j : ℕ) : ℤ) ∨ i j = ((j : ℕ) : ℤ) + n) ∧ 0 < p j ∧ p j < n) ∧
      ∀ j l, j ≠ l → ∀ q q' : ℤ, n ∣ q - p j → n ∣ q' - p l → pt a b c D (i j) q ≠ pt a b c D (i l) q' := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [Int.toNat_natCast]
  have hN : 2 ≤ N := by omega
  let K := Bool × Fin (N - 1)
  let ix : Fin N → K → ℤ := fun j k => if k.1 then ((j : ℕ) : ℤ) + N else ((j : ℕ) : ℤ)
  let qx : K × Bool → ℤ := fun k => if k.2 then ((k.1.2 : ℕ) : ℤ) + 1 + N else ((k.1.2 : ℕ) : ℤ) + 1
  let P : Fin N → K × Bool → G ⧸ D := fun j k => pt a b c D (ix j k.1) (qx k)
  have hqx : ∀ k, ¬ (N : ℤ) ∣ qx k := by
    rintro ⟨⟨β, p⟩, β'⟩
    have h0 : ¬ (N : ℤ) ∣ ((p : ℕ) : ℤ) + 1 := fun h => by
      have := Int.le_of_dvd (by omega) h
      have := p.2; omega
    cases β' <;> simp only [qx, Bool.false_eq_true, ite_true, ite_false]
    · exact h0
    · exact fun h => h0 (by have := dvd_sub h (dvd_refl (N : ℤ)); rwa [add_sub_cancel_right] at this)
  -- the partner
  have hpart : ∀ j k, P j (k.1, !k.2) = pt a b c D (ix j k.1) (qx k + N) := by
    rintro j ⟨k, β'⟩
    cases β' <;> simp only [P, qx, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    exact (pt_eq H R).2 ⟨1, by ring⟩
  have hinj : ∀ j, Function.Injective (P j) := by
    rintro j ⟨⟨β, p⟩, β'⟩ ⟨⟨β₁, p₁⟩, β₁'⟩ he
    have hp := p.2
    have hp₁ := p₁.2
    have hβ : β = β₁ := by
      by_contra hne
      refine hS ?_
      cases β <;> cases β₁
      · exact absurd rfl hne
      · exact special_of_partner H R (by simp [ix]) (hqx _) he
      · exact special_of_partner H R (by simp [ix]) (hqx _) he.symm
      · exact absurd rfl hne
    subst hβ
    have h1 := (pt_eq H R).1 (show pt a b c D (ix j (β, p)) _ = pt a b c D (ix j (β, p)) _ from he)
    obtain ⟨t, ht⟩ := h1
    have ht0 : t = 0 := by
      cases β' <;> cases β₁' <;> simp only [qx, Bool.false_eq_true, ite_true, ite_false] at ht <;>
        exact small ht (by omega) (by omega)
    subst ht0
    cases β' <;> cases β₁' <;> simp only [qx, Bool.false_eq_true, ite_true, ite_false] at ht
    · obtain rfl : p = p₁ := Fin.ext (by omega)
      rfl
    · omega
    · omega
    · obtain rfl : p = p₁ := Fin.ext (by omega)
      rfl
  let Ns : Fin N → Finset (G ⧸ D) := fun j => univ.image (P j)
  let μ : Fin N → G ⧸ D → G ⧸ D := fun j q => if h : ∃ k, P j k = q then P j (h.choose.1, !h.choose.2) else q
  have hμ : ∀ j k, μ j (P j k) = P j (k.1, !k.2) := fun j k => by
    have h' : ∃ k', P j k' = P j k := ⟨k, rfl⟩
    have h1 := hinj j h'.choose_spec
    simp only [μ, h', dite_true]
    rw [h1]
  have hmem : ∀ j q, q ∈ Ns j ↔ ∃ k, P j k = q := fun j q => by simp [Ns]
  have hcard : ∀ j, (Ns j).card + 4 = 4 * Fintype.card (Fin N) := fun j => by
    rw [card_image_of_injective _ (hinj j), card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hd⟩ := (Straight.rainbow_or (N := Ns) (μ := μ)
    (fun j q hq => by
      obtain ⟨k, rfl⟩ := (hmem j q).1 hq
      rw [hμ]; exact (hmem _ _).2 ⟨_, rfl⟩)
    (fun j q hq => by
      obtain ⟨k, rfl⟩ := (hmem j q).1 hq
      rw [hμ, hμ, Bool.not_not])
    (fun j q hq => by
      obtain ⟨k, rfl⟩ := (hmem j q).1 hq
      rw [hμ]; intro he
      have := congrArg Prod.snd (hinj j he)
      simp at this)
    hcard (by rw [Fintype.card_fin]; exact hN)).resolve_right fun hall => by
      -- there are no more points, and their number is odd
      have j₀ : Fin N := ⟨0, by omega⟩
      have hform : ∀ (j : Fin N) (k : K × Bool), P j k ∈ Ns j₀ := fun j k => by
        rw [hall j₀ j]; exact (hmem _ _).2 ⟨k, rfl⟩
      have h1 : ∀ i q : ℤ, ¬ (N : ℤ) ∣ q → pt a b c D i q ∈ (Ns j₀ : Set (G ⧸ D)) := fun i q hq => by
        have hN0 : (0 : ℤ) < N := by omega
        have half : ∀ z : ℤ, ∃ (r : ℕ) (β : Bool) (m : ℤ), r < N ∧ (r : ℤ) = z % N ∧
            z = (if β then (r : ℤ) + N else r) + 2 * N * m := fun z => by
          have h1 := Int.emod_nonneg z hN0.ne'
          have h2 := Int.emod_lt_of_pos z hN0
          have h3 := Int.mul_ediv_add_emod z N
          rcases Int.even_or_odd' (z / N) with ⟨m, hm | hm⟩ <;> rw [hm] at h3
          · exact ⟨(z % N).toNat, false, m, by omega, by omega, by
              simp only [Bool.false_eq_true, ite_false, Int.toNat_of_nonneg h1]; linear_combination -h3⟩
          · exact ⟨(z % N).toNat, true, m, by omega, by omega, by
              simp only [ite_true, Int.toNat_of_nonneg h1]; linear_combination -h3⟩
        obtain ⟨r, β, m, hr, -, hi⟩ := half i
        obtain ⟨r', β', m', hr', hr0, hq'⟩ := half q
        have h0 : r' ≠ 0 := fun h => hq (Int.dvd_of_emod_eq_zero (by rw [← hr0, h]; rfl))
        have e1 : pt a b c D i q = P ⟨r, hr⟩ ((β, ⟨r' - 1, by omega⟩), β') := by
          rw [hi, pt_mod H R]
          change _ = pt a b c D (ix ⟨r, hr⟩ (β, _)) (qx ((β, _), β'))
          rw [show ix ⟨r, hr⟩ (β, (⟨r' - 1, by omega⟩ : Fin (N - 1))) = if β then (r : ℤ) + N else r from rfl, pt_eq H R]
          refine ⟨-m', ?_⟩
          have h5 : (((r' - 1 : ℕ) : ℕ) : ℤ) + 1 = r' := by omega
          cases β' <;> simp only [qx, Bool.false_eq_true, ite_true, ite_false] at hq' ⊢ <;> linear_combination h5 - hq'
        rw [e1]; exact hform _ _
      have h2 : ∀ p ∈ (Ns j₀ : Set (G ⧸ D)), ∀ j : Fin (N : ℤ).toNat, ∃ i q : ℤ,
          (i = ((j : ℕ) : ℤ) ∨ i = ((j : ℕ) : ℤ) + N) ∧ ¬ (N : ℤ) ∣ q ∧ p = pt a b c D i q := fun p hp j => by
        have hj : (j : ℕ) < N := by have := j.2; omega
        have hp' : p ∈ Ns ⟨j, hj⟩ := by rw [hall ⟨j, hj⟩ j₀]; exact hp
        obtain ⟨k, rfl⟩ := (hmem _ _).1 hp'
        refine ⟨ix ⟨j, hj⟩ k.1, qx k, ?_, hqx k, rfl⟩
        by_cases h : k.1.1 = true
        · right; simp only [ix, h, ite_true]
        · left; simp only [ix, h]; simp
      have h3 := card_pts H R (N := Ns j₀) (all_pts H R hS h1 h2) (fun p hp => by
        obtain ⟨k, rfl⟩ := (hmem _ _).1 hp
        refine ⟨pt_ne_one H R (hqx k), ?_⟩
        rintro ⟨d, hd, h⟩
        obtain ⟨e, he⟩ := nbr_form H R hd
        exact pt_ne H R hS (hqx k) (h.trans he)) (by rw [hcard, Fintype.card_fin, Int.toNat_natCast])
      rw [Int.toNat_natCast] at h3
      obtain ⟨t, ht⟩ := hv
      omega
  choose k hk using fun j => (hmem j (x j)).1 (hx j)
  refine ⟨fun j => ix j (k j).1, fun j => (((k j).1.2 : ℕ) : ℤ) + 1, fun j => ⟨?_, by beta_reduce; omega, by
    beta_reduce; have := (k j).1.2.2; omega⟩, fun j l hjl q q' hq hq' he => ?_⟩
  · by_cases h : (k j).1.1 = true
    · right; simp only [ix, h, ite_true]
    · left; simp only [ix, h]; simp
  · -- a point of a line is one of its two points
    have key : ∀ j q, (N : ℤ) ∣ q - ((((k j).1.2 : ℕ) : ℤ) + 1) →
        pt a b c D (ix j (k j).1) q ∈ ({x j, μ j (x j)} : Finset (G ⧸ D)) := by
      intro j q hq
      rw [mem_insert, mem_singleton, ← hk j, hμ]
      have h1 : ∀ β', P j ((k j).1, β') = pt a b c D (ix j (k j).1) (qx ((k j).1, β')) := fun _ => rfl
      obtain ⟨t, ht⟩ := hq
      have h2 : ∃ β', pt a b c D (ix j (k j).1) q = P j ((k j).1, β') := by
        rcases Int.even_or_odd' t with ⟨t, rfl | rfl⟩
        · refine ⟨false, ?_⟩
          rw [h1, pt_eq H R]
          exact ⟨-t, by simp only [qx, Bool.false_eq_true, ite_false]; linear_combination -ht⟩
        · refine ⟨true, ?_⟩
          rw [h1, pt_eq H R]
          exact ⟨-t, by simp only [qx, ite_true]; linear_combination -ht⟩
      obtain ⟨β', h2⟩ := h2
      by_cases h3 : β' = (k j).2
      · left; rw [h2, h3]
      · right; rw [h2, Bool.eq_not_of_ne h3]
    have h1 := key j q hq
    have h2 := key l q' hq'
    rw [he] at h1
    exact disjoint_left.1 (hd j l hjl) h1 h2

end

end ThreeEven
