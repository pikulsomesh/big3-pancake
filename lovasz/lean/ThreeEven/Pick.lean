import ThreeEven.Strand
import StraightRot.Rainbow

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

include R

/-- The rotation `sⁿ` between two edges `a`. -/
lemma asa : a * (c * b) ^ n * a = (c * b) ^ (-n) * a * b := by
  have h1 : a * (c * b) ^ n * a = a * ((c * b) ^ n * b) * a * (a * b * a) := by
    simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b, H.b2]
  rw [h1, R.cen, H.braid, bs H, mul_assoc _ b, ← mul_assoc b (b * a), ← mul_assoc b b, H.b2, one_mul, mul_assoc]

lemma pt_eq {i q q' : ℤ} : pt a b c D i q = pt a b c D i q' ↔ 2 * n ∣ q' - q := by
  rw [pt, pt, QuotientGroup.eq, inv_pt H, sub_self, zpow_zero, mul_one, H.a2, mul_one, ← zpow_add, R.rot,
    neg_add_eq_sub]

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

/-- Two hexagons with the same two points away from `D` are at the same neighbour of `D`. -/
lemma same_line {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) {i l q q' : ℤ}
    (h1 : pt a b c D i q = pt a b c D l q') (h2 : pt a b c D i (q + n) = pt a b c D l (q' + n)) :
    2 * n ∣ l - i := by
  rw [pt, pt, QuotientGroup.eq, inv_pt H] at h1 h2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (c * b) ^ (-q) * (a * (c * b) ^ (l - i) * a) * (c * b) ^ q' := ⟨_, rfl⟩
  rw [← hδ] at h1
  have h2' : a * ((c * b) ^ (-n) * δ * (c * b) ^ n) * a ∈ D := by
    rw [hδ]
    have e : (c * b) ^ (-n) * ((c * b) ^ (-q) * (a * (c * b) ^ (l - i) * a) * (c * b) ^ q') * (c * b) ^ n =
        (c * b) ^ (-(q + n)) * (a * (c * b) ^ (l - i) * a) * (c * b) ^ (q' + n) := by
      rw [show -(q + n) = -n + -q by ring, zpow_add, zpow_add _ q']; simp only [mul_assoc]
    rw [e]; exact h2
  have hχ : χ (a * δ * a) = 1 := by
    rw [hδ]; simp [xa, xb, xc]
  obtain ⟨j, hj | hj⟩ := D_form H h1
  swap
  · rw [hj] at hχ; simp [xb, xc] at hχ
  have hδ' : δ = a * (c * b) ^ j * a := by
    rw [← hj]; simp only [mul_assoc, H.a2, mul_one, ← mul_assoc a a, one_mul]
  have h3 : a * (c * b) ^ j * a ∈ D := by
    have e1 : a * (c * b) ^ (-n) * a = (a * (c * b) ^ n * a)⁻¹ := by
      simp only [mul_inv_rev, ia H, zpow_neg, mul_assoc]
    have e2 : a * ((c * b) ^ (-n) * δ * (c * b) ^ n) * a = b * (a * (c * b) ^ j * a) * b := by
      calc _ = a * (c * b) ^ (-n) * (a * (c * b) ^ j * a) * (c * b) ^ n * a := by rw [hδ']; simp only [mul_assoc]
        _ = a * (c * b) ^ (-n) * a * (c * b) ^ j * (a * (c * b) ^ n * a) := by simp only [mul_assoc]
        _ = _ := by
          rw [e1, asa H R, mul_inv_rev, mul_inv_rev, ia H, ib H, zpow_neg, inv_inv]
          have h4 : (c * b) ^ n * (c * b) ^ j * ((c * b) ^ n)⁻¹ = (c * b) ^ j := by
            rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
          calc _ = b * a * ((c * b) ^ n * (c * b) ^ j * ((c * b) ^ n)⁻¹) * a * b := by simp only [mul_assoc]
            _ = _ := by rw [h4]; simp only [mul_assoc]
    rw [e2, D.mul_mem_cancel_right H.b_mem, D.mul_mem_cancel_left H.b_mem] at h2'
    exact h2'
  have h4 := a_rot H R ((R.rot j).1 h3)
  rw [h4, hδ] at hδ'
  refine (R.rot _).1 ?_
  have e : a * (c * b) ^ (l - i) * a = (c * b) ^ q * (c * b) ^ (-j) * (c * b) ^ (-q') := by
    rw [← hδ', zpow_neg, zpow_neg]; group
  rw [e]
  exact D.mul_mem (D.mul_mem (s_mem H _) (s_mem H _)) (s_mem H _)

/-- **One hexagon for every pair of neighbours.** If no hexagon away from `D` has two neighbours of `D` and `n ≥ 4`, one
hexagon can be chosen at one of the two neighbours `sʲaD`, `sʲ⁺ⁿaD` for every `j < n` such that the other points of the
chosen hexagons are all distinct. -/
theorem exists_pick {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (h4 : 4 ≤ n)
    (hS : ¬ Special a b c D n) : ∃ i p : Fin n.toNat → ℤ,
      (∀ j, (i j = ((j : ℕ) : ℤ) ∨ i j = ((j : ℕ) : ℤ) + n) ∧ 0 < p j ∧ p j < n) ∧
      ∀ j l, j ≠ l → ∀ q q' : ℤ, n ∣ q - p j → n ∣ q' - p l → pt a b c D (i j) q ≠ pt a b c D (i l) q' := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [Int.toNat_natCast]
  have hN : 4 ≤ N := by omega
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
  have hcard : ∀ j, 4 * Fintype.card (Fin N) ≤ (Ns j).card + 4 := fun j => by
    rw [card_image_of_injective _ (hinj j), card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hd⟩ := Straight.rainbow (N := Ns) (μ := μ)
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
    hcard (by rw [Fintype.card_fin]; exact hN) (by
      intro i j hij q hq hq' he
      obtain ⟨k, rfl⟩ := (hmem i q).1 hq
      obtain ⟨k', hk'⟩ := (hmem j _).1 hq'
      rw [hμ, ← hk', hμ, hpart, hpart] at he
      have h1 := same_line H R xa xb xc hk'.symm he
      refine hij (Fin.ext ?_)
      have hi := i.2
      have hj := j.2
      obtain ⟨t, ht⟩ := h1
      have ht0 : t = 0 := by
        rcases k with ⟨⟨β, p⟩, β'⟩
        rcases k' with ⟨⟨β₁, p₁⟩, β₁'⟩
        cases β <;> cases β₁ <;> simp only [ix, Bool.false_eq_true, ite_true, ite_false] at ht <;>
          exact small ht (by omega) (by omega)
      subst ht0
      rcases k with ⟨⟨β, p⟩, β'⟩
      rcases k' with ⟨⟨β₁, p₁⟩, β₁'⟩
      cases β <;> cases β₁ <;> simp only [ix, Bool.false_eq_true, ite_true, ite_false] at ht <;> omega)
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
