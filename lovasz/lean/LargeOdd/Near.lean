import HardCase.LoopGroup
import FaceAny.Group

/-! Theorem N of `lovasz/large_odd/LARGE_ODD.md`: a point has few neighbours on the loop `(abac)ᵏ`. -/

namespace LargeOdd

universe u

open Finset HardCase FaceAny
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- `c_p`: the number of powers of `bc` that commute with `a (bc)^(m/p) a`, where `m = |bc|` -/
noncomputable def cp (a b c : G) (p : ℕ) : ℕ :=
  ((range (orderOf (b * c))).filter fun i => Commute ((b * c) ^ i) (a * (b * c) ^ (orderOf (b * c) / p) * a)).card

/-- the sum of the numbers `c_p` over the primes `p` that divide `|bc|` -/
noncomputable def cSum (a b c : G) : ℕ := ∑ p ∈ (orderOf (b * c)).primeFactors, cp a b c p

/-- A power of `u` other than `1` has a power that is `u^(m/p)`, for a prime `p` dividing `m = |u|`. -/
lemma exists_prime {u x : G} (hm : 0 < orderOf u) (hx : x ∈ Subgroup.zpowers u) (h1 : x ≠ 1) :
    ∃ p ∈ (orderOf u).primeFactors, u ^ (orderOf u / p) ∈ Subgroup.zpowers x := by
  have hu : IsOfFinOrder u := orderOf_pos_iff.1 hm
  obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (hu.mem_powers_iff_mem_zpowers.2 hx)
  set m := orderOf u with hmd
  -- a prime that divides `m / gcd(m, j)`
  have hg : Nat.gcd m j ∣ m := Nat.gcd_dvd_left _ _
  obtain ⟨n, hn⟩ := hg
  have hg0 : 0 < Nat.gcd m j := Nat.gcd_pos_of_pos_left _ hm
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [mul_one] at hn
    exact h1 (orderOf_dvd_iff_pow_eq_one.1 (by rw [← hmd, hn]; exact Nat.gcd_dvd_right _ _))
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hn1
  have hpm : m = p * (Nat.gcd m j * k) := by
    calc m = Nat.gcd m j * n := hn
      _ = _ := by rw [hk]; ring
  refine ⟨p, Nat.mem_primeFactors.2 ⟨hp, ⟨_, hpm⟩, hm.ne'⟩, ?_⟩
  have hd : m / p = Nat.gcd m j * k := by
    conv_lhs => rw [hpm]
    exact Nat.mul_div_cancel_left _ hp.pos
  rw [hd, pow_mul]
  refine Subgroup.pow_mem _ ?_ _
  -- Bezout
  refine Subgroup.mem_zpowers_iff.2 ⟨Nat.gcdB m j, ?_⟩
  have e := Nat.gcd_eq_gcd_ab m j
  rw [← zpow_natCast u (Nat.gcd m j), e, zpow_add, zpow_mul, zpow_natCast, hmd, pow_orderOf_eq_one, one_zpow,
    one_mul, zpow_mul, zpow_natCast]

section
variable [Fintype G] (P : Par a b c χ)
include P

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- the reflections that invert `a (bc)^(m/p) a` -/
noncomputable def Refl (a b c : G) (χ : G →* ℤˣ) (p : ℕ) : Finset G :=
  univ.filter fun q => q ∈ Subgroup.closure ({b, c} : Set G) ∧ χ q = -1 ∧
    q * (a * (b * c) ^ (orderOf (b * c) / p) * a) * q⁻¹ = (a * (b * c) ^ (orderOf (b * c) / p) * a)⁻¹

lemma card_Refl (p : ℕ) : (Refl a b c χ p).card ≤ cp a b c p := by
  rcases (Refl a b c χ p).eq_empty_or_nonempty with h | ⟨q₀, h0⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨-, d0, x0, i0⟩ := mem_filter.1 h0
  have hu : IsOfFinOrder (b * c) := isOfFinOrder_of_finite _
  set w := a * (b * c) ^ (orderOf (b * c) / p) * a
  have key : ∀ q ∈ Refl a b c χ p, ∃ i ∈ range (orderOf (b * c)), (b * c) ^ i = q₀⁻¹ * q ∧ Commute (q₀⁻¹ * q) w := by
    intro q hq
    obtain ⟨-, d1, x1, i1⟩ := mem_filter.1 hq
    have h1 : q₀⁻¹ * q ∈ Subgroup.zpowers (b * c) := by
      rw [← P.even_D]
      exact ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ d0) d1, by
        change χ (q₀⁻¹ * q) = 1
        rw [map_mul, map_inv, x0, x1]; simp⟩
    obtain ⟨i, hi, h2⟩ := (hu.mem_powers_iff_mem_range_orderOf.1 (hu.mem_powers_iff_mem_zpowers.2 h1) |> mem_image.1)
    refine ⟨i, hi, h2, ?_⟩
    have e1 : q * w = w⁻¹ * q := by
      have : q * w * q⁻¹ = w⁻¹ := i1
      rw [← this]; group
    have e0 : q₀⁻¹ * w⁻¹ = w * q₀⁻¹ := by
      have : q₀ * w * q₀⁻¹ = w⁻¹ := i0
      rw [← this]; group
    change q₀⁻¹ * q * w = w * (q₀⁻¹ * q)
    rw [mul_assoc, e1, ← mul_assoc, e0, mul_assoc]
  choose! f hf using key
  refine card_le_card_of_injOn f (fun q hq => mem_coe.2 (mem_filter.2 ⟨(hf q hq).1, ?_⟩)) fun q hq q' hq' h => ?_
  · rw [(hf q hq).2.1]; exact (hf q hq).2.2
  · have h1 := (hf q hq).2.1
    rw [h, (hf q' hq').2.1] at h1
    exact (mul_left_cancel h1).symm

lemma refl_sq {q : G} (hq : q ∈ 𝔻) (hx : χ q = -1) : q * q = 1 := by
  have h1 : q * b ∈ Subgroup.zpowers (b * c) := by
    rw [← P.even_D]
    exact ⟨Subgroup.mul_mem _ hq (Subgroup.subset_closure (by simp)), by
      change χ (q * b) = 1
      rw [map_mul, hx, P.xb]; simp⟩
  have h2 := P.D_b_inv h1
  rw [mul_inv_rev, P.ib, mul_assoc, mul_assoc, P.I.b2, mul_one] at h2
  exact eq_inv_iff_mul_eq_one.1 (mul_left_cancel h2)

/-- An involution that inverts a nontrivial power of `x` lies in one of the sets `Refl`. -/
lemma mem_Refl {q δ : G} (hq : q ∈ 𝔻) (hx : χ q = -1) (hδ : δ ∈ Subgroup.zpowers (b * c)) (h1 : δ ≠ 1)
    (h : q * (a * δ * a) * q⁻¹ = (a * δ * a)⁻¹) :
    ∃ p ∈ (orderOf (b * c)).primeFactors, q ∈ Refl a b c χ p := by
  obtain ⟨p, hp, h2⟩ := exists_prime (orderOf_pos _) hδ h1
  refine ⟨p, hp, mem_filter.2 ⟨mem_univ _, hq, hx, ?_⟩⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h2
  have e : a * (b * c) ^ (orderOf (b * c) / p) * a = (a * δ * a) ^ n := by
    rw [← hn]
    have := (map_zpow (MulAut.conj a) δ n)
    simpa only [MulAut.conj_apply, P.ia] using this
  rw [e, ← conj_zpow, h, inv_zpow]

/-- A cyclic group `⟨s⟩` of even elements that is inverted by a reflection `e ∈ D` and meets `D` only
in `1`: few of the points `rD`, `r ∈ ⟨s⟩`, are neighbours of the point `yaD`. -/
lemma few_base {s e y : G} (he : e ∈ 𝔻) (hee : e * e = 1) (hxe : χ e = -1) (hxs : χ s = 1)
    (hinv : ∀ r ∈ Subgroup.zpowers s, e * r * e = r⁻¹)
    (h1 : ∀ r ∈ Subgroup.zpowers s, r ∈ 𝔻 → r = 1)
    (hfree : ∀ x ∈ 𝔻, a * x * a ∈ 𝔻 → x = 1) (hy : y ∈ 𝔻) {h : ℕ}
    (hh : (univ.filter fun r => r ∈ Subgroup.zpowers s ∧ (y * a)⁻¹ * r * (y * a) ∈ 𝔻).card ≤ h) :
    (univ.filter fun r => r ∈ Subgroup.zpowers s ∧ ∃ η ∈ 𝔻, ∃ δ ∈ 𝔻, r = η * (a * δ * a) * y⁻¹).card ≤
      h * (2 + 2 * cSum a b c) := by
  set R := univ.filter fun r => r ∈ Subgroup.zpowers s ∧ ∃ η ∈ 𝔻, ∃ δ ∈ 𝔻, r = η * (a * δ * a) * y⁻¹ with hR
  have xS : ∀ r ∈ Subgroup.zpowers s, χ r = 1 := fun r hr => by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr; rw [map_zpow, hxs, one_zpow]
  have key : ∀ r ∈ R, ∃ η δ, η ∈ 𝔻 ∧ δ ∈ 𝔻 ∧ r = η * (a * δ * a) * y⁻¹ := fun r hr => by
    obtain ⟨-, -, η, h2, δ, h3, h4⟩ := mem_filter.1 hr; exact ⟨η, δ, h2, h3, h4⟩
  choose! η δ hη hδ hr using key
  have hS : ∀ r ∈ R, r ∈ Subgroup.zpowers s := fun r h => (mem_filter.1 h).2.1
  let q : G → G := fun r => y⁻¹ * e * η r
  have hq : ∀ r ∈ R, q r ∈ 𝔻 := fun r h =>
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) he) (hη r h)
  have hqe : ∀ r ∈ R, q r * (a * δ r * a) = y⁻¹ * e * r * y := fun r h => by
    calc q r * (a * δ r * a) = y⁻¹ * e * (η r * (a * δ r * a) * y⁻¹) * y := by simp only [q]; group
      _ = _ := by rw [← hr r h]
  have hsq : ∀ r ∈ R, (q r * (a * δ r * a)) * (q r * (a * δ r * a)) = 1 := fun r h => by
    rw [hqe r h]
    calc _ = y⁻¹ * (e * r * e) * r * y := by group
      _ = 1 := by rw [hinv r (hS r h)]; group
  have hxq : ∀ r ∈ R, χ (q r) * χ (δ r) = -1 := fun r h => by
    have e1 := congrArg χ (hqe r h)
    simp only [map_mul, P.xa, map_inv, xS r (hS r h), hxe] at e1
    have : χ (q r) * χ (δ r) = χ (q r) * (-1 * χ (δ r) * -1) := by simp
    rw [this, e1]; simp
  have sg : ∀ x : ℤˣ, x = 1 ∨ x = -1 := Int.units_eq_one_or
  have hu : ∀ x ∈ 𝔻, χ x = 1 → x ∈ Subgroup.zpowers (b * c) := fun x h2 h3 => by
    rw [← P.even_D]; exact ⟨h2, h3⟩
  have aa := P.I.a2
  -- the number of values of `q`
  have hQ : (R.image q).card ≤ 2 + 2 * cSum a b c := by
    have hcov : (R.image q) ⊆ (insert (y⁻¹ * e * y) ((orderOf (b * c)).primeFactors.biUnion (Refl a b c χ))) ∪
        insert 1 (((R.filter fun r => χ (q r) = 1 ∧ q r ≠ 1).image q)) := by
      intro x hx
      obtain ⟨r, hrR, rfl⟩ := mem_image.1 hx
      rw [mem_union, mem_insert, mem_insert]
      rcases sg (χ (q r)) with h2 | h2
      · by_cases h3 : q r = 1
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_filter.2 ⟨hrR, h2, h3⟩)))
      · left
        have h3 : χ (δ r) = 1 := by
          have := hxq r hrR; rw [h2] at this; simpa using this
        by_cases h4 : δ r = 1
        · left
          have h5 := hr r hrR
          rw [h4, mul_one, aa, mul_one] at h5
          have h6 := h1 r (hS r hrR) (by rw [h5]; exact Subgroup.mul_mem _ (hη r hrR) (Subgroup.inv_mem _ hy))
          rw [h6] at h5
          simp only [q]
          rw [← mul_inv_eq_one.1 h5.symm, ← h6]
        · right
          refine mem_biUnion.2 ?_
          refine mem_Refl P (hq r hrR) h2 (hu _ (hδ r hrR) h3) h4 ?_
          have h5 := hsq r hrR
          have h6 := inv_eq_of_mul_eq_one_left (refl_sq P (hq r hrR) h2)
          rw [h6]
          refine eq_inv_of_mul_eq_one_left ?_
          rw [← h5]; group
    have hB : ((orderOf (b * c)).primeFactors.biUnion (Refl a b c χ)).card ≤ cSum a b c :=
      card_biUnion_le.trans (sum_le_sum fun p _ => card_Refl P p)
    have hodd : ((R.filter fun r => χ (q r) = 1 ∧ q r ≠ 1).image q).card ≤ cSum a b c := by
      refine le_trans ?_ hB
      have : ∀ x ∈ (R.filter fun r => χ (q r) = 1 ∧ q r ≠ 1).image q, ∃ r ∈ R, q r = x ∧ χ (q r) = 1 ∧ q r ≠ 1 :=
        fun x hx => by
          obtain ⟨r, h2, h3⟩ := mem_image.1 hx
          exact ⟨r, (mem_filter.1 h2).1, h3, (mem_filter.1 h2).2⟩
      choose! g hgR hgq hg1 hg2 using this
      refine card_le_card_of_injOn (fun x => δ (g x)) (fun x hx => ?_) fun x hx x' hx' h => ?_
      · have hrR := hgR x hx
        have h2 := hg1 x hx
        have h3 : χ (δ (g x)) = -1 := by
          have := hxq _ hrR; rwa [h2, one_mul] at this
        refine mem_coe.2 (mem_biUnion.2 (mem_Refl P (hδ _ hrR) h3 (hu _ (hq _ hrR) h2) (hg2 x hx) ?_))
        have h5 := hsq _ hrR
        have h6 := refl_sq P (hδ _ hrR) h3
        rw [inv_eq_of_mul_eq_one_left h6]
        refine eq_inv_of_mul_eq_one_right ?_
        have e : a * q (g x) * a * (δ (g x) * (a * q (g x) * a) * δ (g x)) =
            a * ((q (g x) * (a * δ (g x) * a)) * (q (g x) * (a * δ (g x) * a))) * a := by
          simp only [mul_assoc, aa, mul_one]
        rw [e, h5, mul_one, aa]
      · have h2 := hr _ (hgR x hx)
        have h3 := hr _ (hgR x' hx')
        have h4 : g x * (g x')⁻¹ = η (g x) * (η (g x'))⁻¹ := by
          have h : δ (g x) = δ (g x') := h
          rw [h] at h2
          calc _ = (η (g x) * (a * δ (g x') * a) * y⁻¹) * (η (g x') * (a * δ (g x') * a) * y⁻¹)⁻¹ := by
                rw [← h2, ← h3]
            _ = _ := by group
        have h5 := h1 _ (Subgroup.mul_mem _ (hS _ (hgR x hx)) (Subgroup.inv_mem _ (hS _ (hgR x' hx'))))
          (by rw [h4]; exact Subgroup.mul_mem _ (hη _ (hgR x hx)) (Subgroup.inv_mem _ (hη _ (hgR x' hx'))))
        rw [← hgq x hx, ← hgq x' hx', mul_inv_eq_one.1 h5]
    refine (card_le_card hcov).trans ((card_union_le _ _).trans ?_)
    have := card_insert_le (y⁻¹ * e * y) ((orderOf (b * c)).primeFactors.biUnion (Refl a b c χ))
    have := card_insert_le 1 ((R.filter fun r => χ (q r) = 1 ∧ q r ≠ 1).image q)
    omega
  -- the elements with the same value of `q`
  refine (card_le_mul_card_image R h fun x hx => ?_).trans (Nat.mul_le_mul_left _ hQ)
  obtain ⟨r₀, h2, rfl⟩ := mem_image.1 hx
  refine le_trans (card_le_card_of_injOn (fun r => r₀⁻¹ * r) (fun r hrr => ?_) fun _ _ _ _ h => mul_left_cancel h) hh
  obtain ⟨hrR, h3⟩ := mem_filter.1 hrr
  refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Subgroup.mul_mem _ (Subgroup.inv_mem _ (hS _ h2)) (hS _ hrR), ?_⟩)
  have h4 : η r = η r₀ := mul_left_cancel h3
  have e : (y * a)⁻¹ * (r₀⁻¹ * r) * (y * a) = (δ r₀)⁻¹ * δ r := by
    calc _ = (y * a)⁻¹ * ((η r₀ * (a * δ r₀ * a) * y⁻¹)⁻¹ * (η r * (a * δ r * a) * y⁻¹)) * (y * a) := by
          rw [← hr r₀ h2, ← hr r hrR]
      _ = (a⁻¹ * a⁻¹) * (δ r₀)⁻¹ * (a⁻¹ * a) * δ r * (a * a) := by rw [h4]; group
      _ = _ := by rw [← mul_inv_rev, aa]; simp
  change (y * a)⁻¹ * (r₀⁻¹ * r) * (y * a) ∈ 𝔻
  rw [e]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hδ _ h2)) (hδ _ hrR)

/-- The same for any point `gD`. -/
lemma few {s e g : G} (he : e ∈ 𝔻) (hee : e * e = 1) (hxe : χ e = -1) (hxs : χ s = 1)
    (hinv : ∀ r ∈ Subgroup.zpowers s, e * r * e = r⁻¹)
    (h1 : ∀ r ∈ Subgroup.zpowers s, r ∈ 𝔻 → r = 1)
    (hfree : ∀ x ∈ 𝔻, a * x * a ∈ 𝔻 → x = 1) {h : ℕ}
    (hh : (univ.filter fun r => r ∈ Subgroup.zpowers s ∧ g⁻¹ * r * g ∈ 𝔻).card ≤ h) :
    (univ.filter fun r => r ∈ Subgroup.zpowers s ∧ ∃ d ∈ 𝔻, ∃ d' ∈ 𝔻, r = g * d * a * d').card ≤
      h * (2 + 2 * cSum a b c) := by
  rcases (univ.filter fun r => r ∈ Subgroup.zpowers s ∧ ∃ d ∈ 𝔻, ∃ d' ∈ 𝔻, r = g * d * a * d').eq_empty_or_nonempty
    with h0 | ⟨r₀, h0⟩
  · rw [h0]; exact Nat.zero_le _
  obtain ⟨-, hr0, d, hd, d', hd', e0⟩ := mem_filter.1 h0
  refine le_trans ?_ (few_base P he hee hxe hxs hinv h1 hfree (Subgroup.inv_mem _ hd') (h := h) ?_)
  · refine card_le_card_of_injOn (fun r => r⁻¹ * r₀) (fun r hr => ?_) fun _ _ _ _ h => inv_injective (mul_right_cancel h)
    obtain ⟨-, hr, x, hx, x', hx', e1⟩ := mem_filter.1 hr
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Subgroup.mul_mem _ (Subgroup.inv_mem _ hr) hr0, x'⁻¹,
      Subgroup.inv_mem _ hx', x⁻¹ * d, Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hd, ?_⟩)
    change r⁻¹ * r₀ = _
    calc r⁻¹ * r₀ = (g * x * a * x')⁻¹ * (g * d * a * d') := by rw [← e1, ← e0]
      _ = x'⁻¹ * (a⁻¹ * (x⁻¹ * d) * a) * d'⁻¹⁻¹ := by group
      _ = _ := by rw [P.ia]
  · refine (card_le_card fun r hr => ?_).trans hh
    obtain ⟨-, hr, h2⟩ := mem_filter.1 hr
    refine mem_filter.2 ⟨mem_univ _, hr, ?_⟩
    have hcomm : r₀ * r * r₀⁻¹ = r := by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr0
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr
      group
    have e2 : g⁻¹ * r * g = d * ((d'⁻¹ * a)⁻¹ * r * (d'⁻¹ * a)) * d⁻¹ := by
      calc g⁻¹ * r * g = g⁻¹ * (r₀ * r * r₀⁻¹) * g := by rw [hcomm]
        _ = d * ((a * d') * r * (a * d')⁻¹) * d⁻¹ := by rw [e0]; group
        _ = _ := by rw [mul_inv_rev, mul_inv_rev, inv_inv, P.ia]
    rw [e2]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hd h2) (Subgroup.inv_mem _ hd)

/-- **Theorem N** of `LARGE_ODD.md`. `Z` is the set of the points `tⁱD` and `tⁱaD`, `t = abac`, and these
are different points. If `D ∩ aDa = 1` and no point next to `Z` is fixed by more than `h` powers of `t`,
then every point has at most `4h(1 + Σ c_p)` neighbours in `Z`. -/
theorem near_le (h1 : ∀ r ∈ Subgroup.zpowers (turn a b c), r ∈ 𝔻 → r = 1)
    (h2 : ∀ r ∈ Subgroup.zpowers (turn a b c), a * r * a ∈ 𝔻 → r = 1)
    (hfree : ∀ x ∈ 𝔻, a * x * a ∈ 𝔻 → x = 1) {Z : Finset (G ⧸ 𝔻)}
    (hZ : ∀ p, p ∈ Z → ∃ r ∈ Subgroup.zpowers (turn a b c), p = (r : G) ∨ p = (r * a : G)) {h : ℕ}
    (hh : ∀ g : G, (∃ q ∈ Z, Arc a 𝔻 (g : G ⧸ 𝔻) q) →
      (univ.filter fun r => r ∈ Subgroup.zpowers (turn a b c) ∧ g⁻¹ * r * g ∈ 𝔻).card ≤ h) (p : G ⧸ 𝔻) :
    (Z.filter fun q => Arc a 𝔻 p q).card ≤ 4 * h * (1 + cSum a b c) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rcases (Z.filter fun q => Arc a 𝔻 (g : G ⧸ 𝔻) q).eq_empty_or_nonempty with h0 | ⟨q₀, h0⟩
  · change (Z.filter fun q => Arc a 𝔻 (g : G ⧸ 𝔻) q).card ≤ _
    rw [h0]; exact Nat.zero_le _
  have hh := hh g ⟨q₀, (mem_filter.1 h0).1, (mem_filter.1 h0).2⟩
  have aa := P.I.a2
  have hbD : b ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have hcD : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have conj : ∀ r, a * (a * r * a) * a = r := fun r => by
    calc _ = (a * a) * r * (a * a) := by group
      _ = r := by rw [aa]; group
  have hconj : ∀ r, r ∈ Subgroup.zpowers (a * turn a b c * a) ↔ a * r * a ∈ Subgroup.zpowers (turn a b c) := by
    have h3 : ∀ x r : G, r ∈ Subgroup.zpowers x → a * r * a ∈ Subgroup.zpowers (a * x * a) := fun x r hr => by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hr
      refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
      have := (map_zpow (MulAut.conj a) x n).symm
      simpa only [MulAut.conj_apply, P.ia] using this
    refine fun r => ⟨fun hr => ?_, fun hr => ?_⟩
    · have := h3 _ _ hr; rwa [conj] at this
    · have := h3 _ _ hr; rwa [conj] at this
  have f1 := few P (g := g) (s := turn a b c) hcD P.I.c2 P.xc P.xt (fun r hr => P.c_inv hr) h1 hfree hh
  have f2 := few P (g := a * g) (s := a * turn a b c * a) (h := h) hbD P.I.b2 P.xb
    (by simp [P.xt, P.xa]) (fun r hr => by
      have h3 := P.s_inv ((hconj r).1 hr)
      have e : b * r * b = a * ((a * b * a) * (a * r * a) * (a * b * a)) * a := by
        simp only [mul_assoc, aa, mul_one, P.aa]
      rw [e, h3, mul_inv_rev, mul_inv_rev, P.ia]
      simp only [mul_assoc, aa, mul_one, P.aa])
    (fun r hr h3 => by
      have := h2 _ ((hconj r).1 hr) (by rwa [conj])
      rw [← conj r, this, mul_one, aa]) hfree (by
      refine (card_le_card_of_injOn (fun r => a * r * a) (fun r hr => ?_) fun x _ y _ h => by
        rw [← conj x, ← conj y]; exact congrArg (fun z => a * z * a) h).trans hh
      obtain ⟨-, hr, h3⟩ := mem_filter.1 hr
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hconj r).1 hr, ?_⟩)
      change g⁻¹ * (a * r * a) * g ∈ 𝔻
      rw [mul_inv_rev, P.ia] at h3
      simpa only [mul_assoc] using h3)
  set R1 := univ.filter fun r => r ∈ Subgroup.zpowers (turn a b c) ∧ ∃ d ∈ 𝔻, ∃ d' ∈ 𝔻, r = g * d * a * d'
  set R2 := univ.filter fun r => r ∈ Subgroup.zpowers (a * turn a b c * a) ∧ ∃ d ∈ 𝔻, ∃ d' ∈ 𝔻, r = a * g * d * a * d'
  have hsub : (Z.filter fun q => Arc a 𝔻 (g : G ⧸ 𝔻) q) ⊆
      R1.image (fun r : G => (r : G ⧸ 𝔻)) ∪ R2.image (fun r : G => ((a * r : G) : G ⧸ 𝔻)) := by
    intro q hq
    obtain ⟨hqZ, x, hx, hxq⟩ := mem_filter.1 hq
    have hd := QuotientGroup.eq.1 hx.symm
    obtain ⟨r, hr, e | e⟩ := hZ q hqZ
    · refine mem_union_left _ (mem_image.2 ⟨r, mem_filter.2 ⟨mem_univ _, hr, g⁻¹ * x, hd, (x * a)⁻¹ * r,
        QuotientGroup.eq.1 (hxq.trans e), by group⟩, e.symm⟩)
    · refine mem_union_right _ (mem_image.2 ⟨a * r * a, mem_filter.2 ⟨mem_univ _, (hconj _).2 (by rwa [conj]),
        g⁻¹ * x, hd, (x * a)⁻¹ * (r * a), QuotientGroup.eq.1 (hxq.trans e), by group⟩, ?_⟩)
      rw [e]; congr 1
      simp only [mul_assoc, P.aa]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have k1 := card_image_le (s := R1) (f := fun r : G => (r : G ⧸ 𝔻))
  have k2 := card_image_le (s := R2) (f := fun r : G => ((a * r : G) : G ⧸ 𝔻))
  calc _ ≤ h * (2 + 2 * cSum a b c) + h * (2 + 2 * cSum a b c) := Nat.add_le_add (k1.trans f1) (k2.trans f2)
    _ = _ := by ring
end

end LargeOdd
