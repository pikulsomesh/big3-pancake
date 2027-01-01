import SquareNormal.Single
import Mathlib.Data.ZMod.QuotientGroup

/-! The one family of groups that the balanced tree leaves out: `c` commutes with `t = (a * b) ^ 2`, the number
`n` of lines is odd, `a ∉ ⟨b, c, t⟩` and `a * c * b * c * a ∈ ⟨b, c, t⟩`. We find the relations of these groups.
With `ρ = b * c` and the odd number `A`, the order of `ρ ^ 2`, we get `a * ρ ^ 2 * a = ρ ^ 2 * t ^ j` and
`(c * a) ^ n = c * ρ ^ A * t ^ q`, the order `k` of `t` is odd, and the group has `4 * A * n * k` elements. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open scoped Classical

universe u
variable {G : Type u} [Group G]

theorem inv_even {x s : G} (h : x * s * x⁻¹ = s⁻¹) (i : ℤ) : Commute (x ^ (2 * i)) s := by
  have h1 : Commute (x ^ (2 : ℤ)) s := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    rw [aux1, h, aux2, h, inv_inv]
  rw [zpow_mul]; exact h1.zpow_left i

theorem inv_odd {x s : G} (h : x * s * x⁻¹ = s⁻¹) (i : ℤ) :
    x ^ (2 * i + 1) * s * (x ^ (2 * i + 1))⁻¹ = s⁻¹ := by
  have e : x ^ (2 * i + 1) * s * (x ^ (2 * i + 1))⁻¹ = x ^ (2 * i) * (x * s * x⁻¹) * (x ^ (2 * i))⁻¹ := by
    rw [zpow_add_one]; group
  rw [e, h, ((inv_even h i).inv_right).eq, mul_inv_cancel_right]

theorem odd_sq {G : Type*} [Group G] {x : G} (h : Odd (orderOf x)) {i : ℤ} (e : x ^ (2 * i) = 1) : x ^ i = 1 := by
  refine orderOf_dvd_iff_zpow_eq_one.1 (Int.dvd_of_dvd_mul_right_of_gcd_one (orderOf_dvd_iff_zpow_eq_one.2 e) ?_)
  rw [Int.gcd_eq_natAbs]; simpa using Nat.coprime_two_right.2 h

/-- The computation behind the family, in a general form: `α = (b * c) ^ 2`, `s = (a * b) ^ 2`. -/
theorem rel_aux {G : Type*} [Group G] {a b c α s y : G} {i j r q : ℤ} (bb : b * b = 1)
    (cc : c * c = 1) (as : a * s * a⁻¹ = s⁻¹) (bs : b * s * b⁻¹ = s⁻¹) (cs : c * s * c⁻¹ = s)
    (bα : b * α * b⁻¹ = α⁻¹) (cα : c * α * c⁻¹ = α⁻¹) (hc : Commute α s) (ab : a * b * a⁻¹ = s * b)
    (cb : c * b * c⁻¹ = b * α) (hα : a * α * a⁻¹ = α ^ i * s ^ j) (hy : y = b * α ^ r * s ^ q)
    (y1 : c * y * c⁻¹ = y⁻¹) (y2 : a * y * a⁻¹ = y⁻¹) [Finite G] :
    Odd (orderOf α) ∧ (orderOf α : ℤ) ∣ 2 * r - 1 ∧ (∀ u v : ℤ, α ^ u = s ^ v → α ^ u = 1 ∧ s ^ v = 1) ∧
      a * α * a⁻¹ = α * s ^ j ∧ (orderOf s : ℤ) ∣ j * orderOf α ∧ (orderOf s : ℤ) ∣ j - 4 * q - 2 ∧
      Odd (orderOf s) := by
  have hc' : ∀ u v : ℤ, α ^ u * s ^ v = s ^ v * α ^ u := fun u v => (hc.zpow_zpow u v).eq
  have cc' : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
  have bb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
  have bsz : ∀ v : ℤ, s ^ v * b = b * s ^ (-v) := by
    intro v
    have : b * s ^ v * b⁻¹ = s ^ (-v) := by rw [← conj_zpow, bs, inv_zpow, zpow_neg]
    rw [← this, bb', ← mul_assoc, ← mul_assoc, bb, one_mul]
  have bαz : ∀ v : ℤ, α ^ v * b = b * α ^ (-v) := by
    intro v
    have : b * α ^ v * b⁻¹ = α ^ (-v) := by rw [← conj_zpow, bα, inv_zpow, zpow_neg]
    rw [← this, bb', ← mul_assoc, ← mul_assoc, bb, one_mul]
  have cαz : ∀ v : ℤ, c * α ^ v * c⁻¹ = α ^ (-v) := by
    intro v; rw [← conj_zpow, cα, inv_zpow, zpow_neg]
  have csz : ∀ v : ℤ, c * s ^ v * c⁻¹ = s ^ v := by
    intro v; rw [← conj_zpow, cs]
  have yi : y⁻¹ = y := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [hy]
    calc b * α ^ r * s ^ q * (b * α ^ r * s ^ q) = b * α ^ r * (s ^ q * b) * α ^ r * s ^ q := by
          simp only [mul_assoc]
      _ = b * (α ^ r * b) * s ^ (-q) * α ^ r * s ^ q := by rw [bsz]; simp only [mul_assoc]
      _ = (b * b) * α ^ (-r) * (s ^ (-q) * α ^ r) * s ^ q := by rw [bαz]; simp only [mul_assoc]
      _ = 1 := by
          rw [bb, one_mul, ← hc', ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← zpow_add,
            neg_add_cancel, zpow_zero]
  have h1 : α ^ (2 * r - 1) = 1 := by
    have e : c * y * c⁻¹ = b * α ^ (1 - r) * s ^ q := by
      rw [hy, show c * (b * α ^ r * s ^ q) * c⁻¹ = (c * b * c⁻¹) * (c * α ^ r * c⁻¹) * (c * s ^ q * c⁻¹) by group,
        cb, cαz, csz, sub_eq_add_neg, zpow_add, zpow_one]
      simp only [mul_assoc]
    rw [y1, yi, hy] at e
    have e2 := mul_left_cancel (mul_right_cancel e)
    rw [show 2 * r - 1 = r - (1 - r) by ring, zpow_sub, e2, mul_inv_cancel]
  have hA : (orderOf α : ℤ) ∣ 2 * r - 1 := orderOf_dvd_iff_zpow_eq_one.2 h1
  have hAo : Odd (orderOf α) := by
    rcases Nat.even_or_odd (orderOf α) with h | h
    · obtain ⟨w, hw⟩ := h
      obtain ⟨v, hv⟩ := hA
      exfalso; rw [hw] at hv; push_cast at hv
      have : 2 * (r - w * v) = 1 := by linear_combination hv
      omega
    · exact h
  have hI : ∀ u v : ℤ, α ^ u = s ^ v → α ^ u = 1 ∧ s ^ v = 1 := by
    intro u v h
    have e1 : α ^ (-u) = s ^ v := by rw [← cαz, h, csz]
    have e2 : α ^ (2 * u) = 1 := by
      rw [two_mul, zpow_add]; nth_rw 1 [h]; rw [← e1, ← zpow_add, neg_add_cancel, zpow_zero]
    have e5 : α ^ u = 1 := odd_sq hAo e2
    exact ⟨e5, by rw [← h, e5]⟩
  have h2 : a * y * a⁻¹ = b * (α ^ (i * r) * s ^ (j * r - q - 1)) := by
    have asz : ∀ v : ℤ, a * s ^ v * a⁻¹ = s ^ (-v) := by
      intro v; rw [← conj_zpow, as, inv_zpow, zpow_neg]
    have aαz : a * α ^ r * a⁻¹ = α ^ (i * r) * s ^ (j * r) := by
      rw [← conj_zpow, hα, (hc.zpow_zpow i j).mul_zpow, zpow_mul, zpow_mul]
    rw [hy, show a * (b * α ^ r * s ^ q) * a⁻¹ = (a * b * a⁻¹) * (a * α ^ r * a⁻¹) * (a * s ^ q * a⁻¹) by group,
      ab, aαz, asz, ← zpow_one s, bsz, zpow_one]
    calc b * s ^ (-1 : ℤ) * (α ^ (i * r) * s ^ (j * r)) * s ^ (-q)
        = b * ((s ^ (-1 : ℤ) * α ^ (i * r)) * s ^ (j * r) * s ^ (-q)) := by simp only [mul_assoc]
      _ = b * (α ^ (i * r) * (s ^ (-1 : ℤ) * s ^ (j * r) * s ^ (-q))) := by rw [← hc']; simp only [mul_assoc]
      _ = _ := by rw [← zpow_add, ← zpow_add, show -1 + j * r + -q = j * r - q - 1 by ring]
  rw [y2, yi, hy, mul_assoc] at h2
  have h3 := mul_left_cancel h2
  have h4 : α ^ (i * r - r) = s ^ (2 * q + 1 - j * r) := by
    calc α ^ (i * r - r) = α ^ (-r) * (α ^ (i * r) * s ^ (j * r - q - 1)) * s ^ (-(j * r - q - 1)) := by
          rw [← mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          congr 1; ring
      _ = s ^ (2 * q + 1 - j * r) := by
          rw [← h3, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← zpow_add]
          congr 1; ring
  obtain ⟨h5, h6⟩ := hI _ _ h4
  obtain ⟨w, hw⟩ := hA
  obtain ⟨x, hx⟩ : (orderOf α : ℤ) ∣ i * r - r := orderOf_dvd_iff_zpow_eq_one.2 h5
  obtain ⟨z, hz⟩ : (orderOf s : ℤ) ∣ 2 * q + 1 - j * r := orderOf_dvd_iff_zpow_eq_one.2 h6
  have h7 : α ^ (i - 1) = 1 := orderOf_dvd_iff_zpow_eq_one.1 ⟨2 * x - (i - 1) * w, by linear_combination 2 * hx - (i - 1) * hw⟩
  have h8 : α ^ i = α := by
    rw [show i = (i - 1) + 1 by ring, zpow_add, h7, one_mul, zpow_one]
  have h9 : a * α * a⁻¹ = α * s ^ j := by rw [hα, h8]
  have h10 : (orderOf s : ℤ) ∣ j * orderOf α := by
    refine orderOf_dvd_iff_zpow_eq_one.2 ?_
    have e1 : (a * α * a⁻¹) ^ (orderOf α : ℤ) = 1 := by
      rw [conj_zpow, zpow_natCast, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
    rwa [h9, (hc.zpow_right j).mul_zpow, zpow_natCast, pow_orderOf_eq_one, one_mul, ← zpow_mul] at e1
  obtain ⟨v, hv⟩ := h10
  have h11 : j - 4 * q - 2 = orderOf s * (-(v * w) - 2 * z) := by
    linear_combination (-j) * hw - w * hv - 2 * hz
  refine ⟨hAo, ⟨w, hw⟩, hI, h9, ⟨v, hv⟩, ⟨_, h11⟩, ?_⟩
  rcases Nat.even_or_odd (orderOf s) with h | h
  · exfalso
    obtain ⟨m, hm⟩ := h
    rw [hm] at hz h11
    push_cast at hz h11
    have e1 : Even j := ⟨2 * q + 1 + m * (-(v * w) - 2 * z), by linear_combination h11⟩
    obtain ⟨j', hj'⟩ := e1
    rw [hj'] at hz
    have : 2 * (m * z - q + j' * r) = 1 := by linear_combination -hz
    omega
  · exact h

/-- The relations of the family. -/
structure Fam [Fintype G] (a b c : G) (A n : ℕ) (j q : ℤ) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  a1 : a ≠ 1
  b1 : b ≠ 1
  c1 : c ≠ 1
  ct : c * (a * b * a * b) * c⁻¹ = a * b * a * b
  aρ : a * (b * c) ^ (2 : ℤ) * a = (b * c) ^ (2 : ℤ) * (a * b * a * b) ^ j
  ρA : (b * c) ^ (2 * A : ℤ) = 1
  y : (c * a) ^ n = c * (b * c) ^ (A : ℤ) * (a * b * a * b) ^ q
  cov : ∀ g : G, ∃ r m l : ℤ, g = (c * a) ^ r * ((b * c) ^ m * (a * b * a * b) ^ l) ∨
    g = (c * a) ^ r * ((b * c) ^ m * b * (a * b * a * b) ^ l)
  card : Fintype.card G = 4 * A * n * orderOf (a * b * a * b)
  nrm : ∀ g : G, ∃ i : ℤ, g * (a * b * a * b) * g⁻¹ = (a * b * a * b) ^ i
  Ao : Odd A
  no : Odd n
  ko : Odd (orderOf (a * b * a * b))
  jA : (orderOf (a * b * a * b) : ℤ) ∣ j * A
  Aρ : A = orderOf ((b * c) ^ (2 : ℤ))
  jq : (orderOf (a * b * a * b) : ℤ) ∣ j - 4 * q - 2

namespace Setup
variable {a b c : G} (H : Setup a b c) (X : Cen a b c)
include H X

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma hρt : ρ * t * ρ⁻¹ = t⁻¹ := by
  have e : ρ * t * ρ⁻¹ = b * (c * t * c⁻¹) * b⁻¹ := by group
  rw [e, X.ct, H.btb]

lemma ρ2 (i : ℤ) : Commute (ρ ^ (2 * i)) t := inv_even (H.hρt X) i

lemma ρodd (i : ℤ) : ρ ^ (2 * i + 1) * t * (ρ ^ (2 * i + 1))⁻¹ = t⁻¹ := inv_odd (H.hρt X) i

lemma tz_comm {x : G} (h : Commute x t) {z : G} (hz : z ∈ Subgroup.zpowers t) : Commute x z := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact h.zpow_right i

lemma t_z {z : G} (hz : z ∈ Subgroup.zpowers t) : Commute z t := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  exact (Commute.refl _).zpow_left i

/-- A rotation that inverts `t` is an odd power of `b * c`. -/
lemma odd_of {m : ℤ} {z : G} (hz : z ∈ Subgroup.zpowers t) (h : ρ ^ m * z * t * (ρ ^ m * z)⁻¹ = t⁻¹) :
    ∃ i, m = 2 * i + 1 := by
  rcases Int.even_or_odd' m with ⟨i, hi | hi⟩
  · exfalso
    have h1 : Commute (ρ ^ m * z) t := by rw [hi]; exact (H.ρ2 X i).mul_left (H.t_z X hz)
    rw [h1.eq, mul_inv_cancel_right] at h
    exact H.ne_inv X h
  · exact ⟨i, hi⟩

lemma even_of {m : ℤ} {z : G} (hz : z ∈ Subgroup.zpowers t) (h : b * ρ ^ m * z * t * (b * ρ ^ m * z)⁻¹ = t⁻¹) :
    ∃ i, m = 2 * i := by
  rcases Int.even_or_odd' m with ⟨i, hi | hi⟩
  · exact ⟨i, hi⟩
  · exfalso
    have e : b * ρ ^ m * z * t * (b * ρ ^ m * z)⁻¹ = b * (ρ ^ m * (z * t * z⁻¹) * (ρ ^ m)⁻¹) * b⁻¹ := by group
    rw [e, (H.t_z X hz).eq, mul_inv_cancel_right, hi, H.ρodd X] at h
    have e2 : b * t⁻¹ * b⁻¹ = (b * t * b⁻¹)⁻¹ := by group
    rw [e2, H.btb, inv_inv] at h
    exact H.ne_inv X h

/-- If `a * c * a ∈ ⟨b, c, t⟩` there are two lines. -/
lemma two_lines [Fintype G] (haD : a ∉ D a b c) (h : a * c * a ∈ D a b c) :
    Even (Fintype.card (Line a b c)) := by
  have hn : ∀ d ∈ D a b c, a * d * a ∈ D a b c := by
    intro d hd
    induction hd using Subgroup.closure_induction with
    | mem d hd =>
      rcases hd with h' | h' | h' <;> rw [h']
      · exact H.abaD
      · exact h
      · rw [show a * (a * b * a) * a = b by rw [← mul_assoc, ← mul_assoc, H.aa, one_mul, H.raa]]
        exact H.bD
    | one => rw [mul_one, H.aa]; exact Subgroup.one_mem _
    | mul x y _ _ hx hy =>
      have : a * (x * y) * a = (a * x * a) * (a * y * a) := by simp only [← mul_assoc, H.raa]
      rw [this]; exact Subgroup.mul_mem _ hx hy
    | inv x _ hx =>
      have : a * x⁻¹ * a = (a * x * a)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, H.ai, mul_assoc]
      rw [this]; exact Subgroup.inv_mem _ hx
  have key : ∀ g : G, g ∈ D a b c ∨ a * g ∈ D a b c := by
    intro g
    have : g ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top g
    have st : ∀ x : G, ∀ s ∈ ({a, b, c} : Set G), (x ∈ D a b c ∨ a * x ∈ D a b c) →
        (x * s ∈ D a b c ∨ a * (x * s) ∈ D a b c) := by
      intro x s hs hx
      rcases hs with h' | h' | h' <;> rw [h']
      · rcases hx with hx | hx
        · right; rw [← mul_assoc]; exact hn x hx
        · left
          have := hn _ hx
          rwa [← mul_assoc, H.aa, one_mul] at this
      · rcases hx with hx | hx
        · left; exact Subgroup.mul_mem _ hx H.bD
        · right; rw [← mul_assoc]; exact Subgroup.mul_mem _ hx H.bD
      · rcases hx with hx | hx
        · left; exact Subgroup.mul_mem _ hx H.cD
        · right; rw [← mul_assoc]; exact Subgroup.mul_mem _ hx H.cD
    induction this using Subgroup.closure_induction_right with
    | one => left; exact Subgroup.one_mem _
    | mul_right x _ s hs ih => exact st x s hs ih
    | mul_inv_cancel x _ s hs ih =>
      have : s⁻¹ = s := by rcases hs with h | h | h <;> rw [h]; exacts [H.ai, H.bi, H.ci]
      rw [this]; exact st x s hs ih
  have hu : (Finset.univ : Finset (Line a b c)) = {((1 : G) : Line a b c), ((a : G) : Line a b c)} := by
    symm
    refine Finset.eq_univ_iff_forall.2 fun v => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases key g with h1 | h1
    · left; rw [eq_comm]; refine QuotientGroup.eq.2 ?_; rwa [inv_one, one_mul]
    · right; rw [eq_comm]; refine QuotientGroup.eq.2 ?_; rwa [H.ai]
  have h2 : Fintype.card (Line a b c) = 2 := by
    rw [← Finset.card_univ, hu]
    refine Finset.card_pair fun h3 => haD ?_
    have := QuotientGroup.eq.1 h3
    rwa [inv_one, one_mul] at this
  rw [h2]; exact even_two

/-- The elements of `⟨b, c, t⟩`, sorted by the parity of the power of `b * c`. -/
lemma form4 {d : G} (hd : d ∈ D a b c) : ∃ i l : ℤ, d = ρ ^ (2 * i) * t ^ l ∨ d = b * ρ ^ (2 * i) * t ^ l ∨
    d = c * (ρ ^ (2 * i) * t ^ l) ∨ d = c * (b * ρ ^ (2 * i) * t ^ l) := by
  obtain ⟨m, z, hz, h⟩ := H.D_form hd
  obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  have hb' : ∀ g, b * (b * g) = g := fun g => by rw [← mul_assoc, H.bb, one_mul]
  have hc' : ∀ g, c * (c * g) = g := fun g => by rw [← mul_assoc, H.cc, one_mul]
  rcases Int.even_or_odd' m with ⟨i, hi | hi⟩
  · rcases h with h | h
    · exact ⟨i, l, .inl (by rw [h, hi])⟩
    · exact ⟨i, l, .inr (.inl (by rw [h, hi]))⟩
  · rcases h with h | h
    · refine ⟨i + 1, l, .inr (.inr (.inr ?_))⟩
      rw [h, hi, show 2 * (i + 1) = 1 + (2 * i + 1) by ring, zpow_add ρ 1, zpow_one]
      generalize ρ ^ (2 * i + 1) = x; generalize t ^ l = w
      simp only [mul_assoc, hb', hc']
    · refine ⟨i, l, .inr (.inr (.inl ?_))⟩
      rw [h, hi, add_comm, zpow_add, zpow_one]
      generalize ρ ^ (2 * i) = x; generalize t ^ l = w
      simp only [mul_assoc, hb']

lemma card_D [Fintype G] (hI : ∀ u v : ℤ, (ρ ^ (2 : ℤ)) ^ u = t ^ v → (ρ ^ (2 : ℤ)) ^ u = 1 ∧ t ^ v = 1)
    (hA : Odd (orderOf (ρ ^ (2 : ℤ)))) (hk : Odd (orderOf t)) (hc1 : c ≠ 1) :
    Nat.card (D a b c) = 4 * orderOf (ρ ^ (2 : ℤ)) * orderOf t := by
  have hc2 : Commute (ρ ^ (2 : ℤ)) t := by simpa using H.ρ2 X 1
  have bα : b * ρ ^ (2 : ℤ) * b⁻¹ = (ρ ^ (2 : ℤ))⁻¹ := by
    rw [zpow_ofNat, pow_two]
    simp only [mul_inv_rev, H.bi, H.ci, mul_assoc]; rw [← mul_assoc b b, H.bb, one_mul]
  have hne := H.ne_inv X
  have hbt := H.btb
  have hct := X.ct
  have hform : ∀ d ∈ D a b c, ∃ i l : ℤ, d = (ρ ^ (2 : ℤ)) ^ i * t ^ l ∨ d = b * (ρ ^ (2 : ℤ)) ^ i * t ^ l ∨
      d = c * ((ρ ^ (2 : ℤ)) ^ i * t ^ l) ∨ d = c * (b * (ρ ^ (2 : ℤ)) ^ i * t ^ l) := by
    intro d hd
    obtain ⟨i, l, h⟩ := H.form4 X hd
    exact ⟨i, l, by rwa [← zpow_mul]⟩
  have hαD : ρ ^ (2 : ℤ) ∈ D a b c := H.ρD 2
  have htD := H.tD
  have hbD := H.bD
  have hcD := H.cD
  have hcc := H.cc
  have hbb := H.bb
  have hbi := H.bi
  have hci := H.ci
  generalize ρ ^ (2 : ℤ) = α at *
  generalize t = s at *
  have hww : ∀ i l : ℤ, Commute (α ^ i * s ^ l) s := fun i l =>
    (hc2.zpow_left i).mul_left ((Commute.refl s).zpow_left l)
  have K3 : ∀ i l i' l' : ℤ, α ^ i * s ^ l = α ^ i' * s ^ l' → α ^ i = α ^ i' ∧ s ^ l = s ^ l' := by
    intro i l i' l' h
    have e : α ^ (i - i') = s ^ (l' - l) := by
      calc α ^ (i - i') = α ^ (-i') * (α ^ i * s ^ l) * s ^ (-l) := by
            rw [← mul_assoc, ← zpow_add, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
            congr 1; ring
        _ = s ^ (l' - l) := by
            rw [h, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← zpow_add]; rfl
    obtain ⟨e1, e2⟩ := hI _ _ e
    rw [zpow_sub, mul_inv_eq_one] at e1 e2
    exact ⟨e1, e2.symm⟩
  have K1 : ∀ i l : ℤ, c ≠ α ^ i * s ^ l := by
    intro i l h
    have e : α ^ (2 * i) * s ^ (2 * l) = α ^ (0 : ℤ) * s ^ (0 : ℤ) := by
      rw [zpow_zero, zpow_zero, one_mul, ← hcc, h, mul_assoc, ← mul_assoc (s ^ l), (hc2.zpow_zpow i l).symm.eq,
        two_mul, two_mul, zpow_add, zpow_add]
      simp only [mul_assoc]
    obtain ⟨e1, e2⟩ := K3 _ _ _ _ e
    rw [zpow_zero] at e1 e2
    exact hc1 (by rw [h, odd_sq hA e1, odd_sq hk e2, one_mul])
  have K2 : ∀ i l i' l' : ℤ, ∀ v : Bool, c * ((bif v then b else 1) * (α ^ i * s ^ l)) ≠
      (bif v then b else 1) * (α ^ i' * s ^ l') := by
    intro i l i' l' v h
    have hw : ∀ i l i' l' : ℤ, α ^ i' * s ^ l' * (α ^ i * s ^ l)⁻¹ = α ^ (i' - i) * s ^ (l' - l) := by
      intro i l i' l'
      rw [mul_inv_rev, zpow_sub, zpow_sub, ← zpow_neg, ← zpow_neg]
      calc α ^ i' * s ^ l' * (s ^ (-l) * α ^ (-i)) = α ^ i' * (s ^ l' * s ^ (-l) * α ^ (-i)) := by
            simp only [mul_assoc]
        _ = _ := by rw [← zpow_add, (hc2.zpow_zpow (-i) (l' + -l)).symm.eq, zpow_add, mul_assoc]
    cases v
    · rw [Bool.cond_false, one_mul, one_mul, ← eq_mul_inv_iff_mul_eq, hw] at h
      exact K1 _ _ h
    · rw [Bool.cond_true, ← mul_assoc, ← eq_mul_inv_iff_mul_eq, mul_assoc, hw] at h
      have hbαz : ∀ i l : ℤ, b * (α ^ i * s ^ l) * b⁻¹ = α ^ (-i) * s ^ (-l) := by
        intro i l
        rw [show b * (α ^ i * s ^ l) * b⁻¹ = (b * α ^ i * b⁻¹) * (b * s ^ l * b⁻¹) by group, ← conj_zpow,
          ← conj_zpow, bα, hbt, inv_zpow, inv_zpow, zpow_neg, zpow_neg]
      have := hbαz (i' - i) (l' - l)
      rw [← h, hbi, mul_assoc, hbb, mul_one] at this
      exact K1 _ _ this
  let f : Bool × Bool × Subgroup.zpowers α × Subgroup.zpowers s → D a b c := fun p =>
    ⟨(bif p.1 then c else 1) * ((bif p.2.1 then b else 1) * ((p.2.2.1 : G) * (p.2.2.2 : G))), by
      refine Subgroup.mul_mem _ ?_ (Subgroup.mul_mem _ ?_ (Subgroup.mul_mem _ ?_ ?_))
      · cases p.1; exacts [Subgroup.one_mem _, hcD]
      · cases p.2.1; exacts [Subgroup.one_mem _, hbD]
      · exact (Subgroup.zpowers_le.2 hαD) p.2.2.1.2
      · exact (Subgroup.zpowers_le.2 htD) p.2.2.2.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u, v, ⟨x, hx⟩, ⟨z, hz⟩⟩ ⟨u', v', ⟨x', hx'⟩, ⟨z', hz'⟩⟩ h
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      obtain ⟨i', rfl⟩ := Subgroup.mem_zpowers_iff.1 hx'
      obtain ⟨l', rfl⟩ := Subgroup.mem_zpowers_iff.1 hz'
      have h0 : (bif u then c else 1) * ((bif v then b else 1) * (α ^ i * s ^ l)) =
        (bif u' then c else 1) * ((bif v' then b else 1) * (α ^ i' * s ^ l')) := congrArg Subtype.val h
      have hact : ∀ (u v : Bool) (i l : ℤ),
          ((bif u then c else 1) * ((bif v then b else 1) * (α ^ i * s ^ l))) * s *
            ((bif u then c else 1) * ((bif v then b else 1) * (α ^ i * s ^ l)))⁻¹ = bif v then s⁻¹ else s := by
        intro u v i l
        have e1 : ∀ x y : G, (x * (y * (α ^ i * s ^ l))) * s * (x * (y * (α ^ i * s ^ l)))⁻¹ =
            x * (y * s * y⁻¹) * x⁻¹ := by
          intro x y
          rw [show (x * (y * (α ^ i * s ^ l))) * s * (x * (y * (α ^ i * s ^ l)))⁻¹ =
            x * (y * ((α ^ i * s ^ l) * s * (α ^ i * s ^ l)⁻¹) * y⁻¹) * x⁻¹ by group, (hww i l).eq,
            mul_inv_cancel_right]
        have hct' : c * s⁻¹ * c⁻¹ = s⁻¹ := by
          rw [show c * s⁻¹ * c⁻¹ = (c * s * c⁻¹)⁻¹ by group, hct]
        rw [e1]
        cases u <;> cases v <;> simp only [Bool.cond_true, Bool.cond_false, one_mul, inv_one, mul_one, hbt, hct, hct']
      have hv : v = v' := by
        have e1 := hact u v i l
        rw [h0, hact] at e1
        cases v <;> cases v' <;> simp only [Bool.cond_true, Bool.cond_false] at e1
        · rfl
        · exact absurd e1.symm hne
        · exact absurd e1 hne
        · rfl
      subst hv
      have hu : u = u' := by
        cases u <;> cases u'
        · rfl
        · rw [Bool.cond_true, Bool.cond_false, one_mul] at h0; exact absurd h0.symm (K2 _ _ _ _ _)
        · rw [Bool.cond_true, Bool.cond_false, one_mul] at h0; exact absurd h0 (K2 _ _ _ _ _)
        · rfl
      subst hu
      obtain ⟨e1, e2⟩ := K3 _ _ _ _ (mul_left_cancel (mul_left_cancel h0))
      simp only [e1, e2]
    · rintro ⟨d, hd⟩
      obtain ⟨i, l, h | h | h | h⟩ := hform d hd
      · exact ⟨⟨false, false, ⟨α ^ i, i, rfl⟩, ⟨s ^ l, l, rfl⟩⟩, Subtype.ext (by
          change (1 : G) * (1 * (α ^ i * s ^ l)) = d
          rw [h, one_mul, one_mul])⟩
      · exact ⟨⟨false, true, ⟨α ^ i, i, rfl⟩, ⟨s ^ l, l, rfl⟩⟩, Subtype.ext (by
          change (1 : G) * (b * (α ^ i * s ^ l)) = d
          rw [h, one_mul, mul_assoc])⟩
      · exact ⟨⟨true, false, ⟨α ^ i, i, rfl⟩, ⟨s ^ l, l, rfl⟩⟩, Subtype.ext (by
          change c * (1 * (α ^ i * s ^ l)) = d
          rw [h, one_mul])⟩
      · exact ⟨⟨true, true, ⟨α ^ i, i, rfl⟩, ⟨s ^ l, l, rfl⟩⟩, Subtype.ext (by
          change c * (b * (α ^ i * s ^ l)) = d
          rw [h, mul_assoc])⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zpowers,
    Nat.card_zpowers, Nat.card_eq_fintype_card, Fintype.card_bool]
  ring

/-- The relations of the groups that are left. -/
theorem fam_of [Fintype G] (haD : a ∉ D a b c) (hodd : ¬ Even (Fintype.card (Line a b c)))
    (hx : a * c * b * c * a ∈ D a b c) :
    ∃ A : ℕ, ∃ j q : ℤ, Fam a b c A (Fintype.card (Line a b c)) j q := by
  have hb' : ∀ g, b * (b * g) = g := fun g => by rw [← mul_assoc, H.bb, one_mul]
  have hc' : ∀ g, c * (c * g) = g := fun g => by rw [← mul_assoc, H.cc, one_mul]
  have ha' : ∀ g, a * (a * g) = g := fun g => by rw [← mul_assoc, H.aa, one_mul]
  have haca : a * c * a ∉ D a b c := fun h => hodd (H.two_lines X haD h)
  have hinv : ∀ x y : G, a * (x * y) * a = (a * x * a) * (a * y * a) := by
    intro x y; simp only [mul_assoc, ha']
  have hat : ∀ l : ℤ, a * t ^ l * a = t ^ (-l) := by
    intro l
    have := H.ata
    calc a * t ^ l * a = a * t ^ l * a⁻¹ := by rw [H.ai]
      _ = _ := by rw [← conj_zpow, this, inv_zpow, zpow_neg]
  have hρa : a * ρ * a ∉ D a b c := by
    intro h; refine haca ?_
    have := Subgroup.mul_mem _ H.abaD h
    have e : (a * b * a) * (a * ρ * a) = a * c * a := by simp only [mul_assoc, ha', hb']
    rwa [e] at this
  have hρ2 : a * ρ ^ (2 : ℤ) * a ∈ D a b c := by
    have := Subgroup.mul_mem _ H.abaD hx
    have e : (a * b * a) * (a * c * b * c * a) = a * ρ ^ (2 : ℤ) * a := by
      rw [zpow_ofNat, pow_two]; simp only [mul_assoc, ha']
    rwa [e] at this
  have hev : ∀ i : ℤ, a * ρ ^ (2 * i) * a ∈ D a b c := by
    intro i
    have e : a * ρ ^ (2 * i) * a = (a * ρ ^ (2 : ℤ) * a) ^ i := by
      have h := (conj_zpow : (a * ρ ^ (2 : ℤ) * a⁻¹) ^ i = a * (ρ ^ (2 : ℤ)) ^ i * a⁻¹)
      rw [H.ai] at h
      rw [h, zpow_mul]
    rw [e]; exact Subgroup.zpow_mem _ hρ2 i
  have hod : ∀ i : ℤ, a * ρ ^ (2 * i + 1) * a ∉ D a b c := by
    intro i h
    refine hρa ?_
    have e : a * ρ * a = (a * ρ ^ (2 * i) * a)⁻¹ * (a * ρ ^ (2 * i + 1) * a) := by
      rw [zpow_add_one]
      generalize ρ ^ (2 * i) = x
      simp only [mul_inv_rev, H.ai, mul_assoc, ha', inv_mul_cancel_left]
    rw [e]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hev i)) h
  have hodz : ∀ i l : ℤ, a * (ρ ^ (2 * i + 1) * t ^ l) * a ∉ D a b c := by
    intro i l h
    rw [hinv, hat] at h
    exact hod i ((Subgroup.mul_mem_cancel_right _ (Subgroup.zpow_mem _ H.tD _)).1 h)
  have P1 : ∀ i l : ℤ, a * (ρ ^ (2 * i) * t ^ l) * a ∈ D a b c := by
    intro i l
    rw [hinv, hat]; exact Subgroup.mul_mem _ (hev i) (Subgroup.zpow_mem _ H.tD _)
  have P2 : ∀ i l : ℤ, a * (b * ρ ^ (2 * i) * t ^ l) * a ∈ D a b c := by
    intro i l
    rw [mul_assoc b, hinv]; exact Subgroup.mul_mem _ H.abaD (P1 i l)
  have hct' : c * t⁻¹ * c⁻¹ = t⁻¹ := by
    calc c * t⁻¹ * c⁻¹ = (c * t * c⁻¹)⁻¹ := by group
      _ = _ := by rw [X.ct]
  have hat' : a * t⁻¹ * a⁻¹ = t := by
    calc a * t⁻¹ * a⁻¹ = (a * t * a⁻¹)⁻¹ := by group
      _ = _ := by rw [H.ata, inv_inv]
  have hbt' : b * t⁻¹ * b⁻¹ = t := by
    calc b * t⁻¹ * b⁻¹ = (b * t * b⁻¹)⁻¹ := by group
      _ = _ := by rw [H.btb, inv_inv]
  -- the image of `b * c * b * c`
  obtain ⟨i, j, hα⟩ : ∃ i j : ℤ, a * ρ ^ (2 : ℤ) * a⁻¹ = (ρ ^ (2 : ℤ)) ^ i * t ^ j := by
    obtain ⟨m, z, hz, h⟩ := H.D_form hx
    have hi : (a * c * b * c * a) * t * (a * c * b * c * a)⁻¹ = t⁻¹ := by
      calc (a * c * b * c * a) * t * (a * c * b * c * a)⁻¹
          = a * (c * (b * (c * (a * t * a⁻¹) * c⁻¹) * b⁻¹) * c⁻¹) * a⁻¹ := by
            generalize t = s; simp only [mul_inv_rev, mul_assoc]
        _ = t⁻¹ := by rw [H.ata, hct', hbt', X.ct, H.ata]
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rcases h with h | h
    · exfalso
      rw [h] at hi
      obtain ⟨i, rfl⟩ := H.odd_of X hz hi
      refine hodz i l ?_
      rw [← h]
      have e : a * (a * c * b * c * a) * a = c * b * c := by simp only [mul_assoc, ha', H.aa, mul_one]
      rw [e]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ H.cD H.bD) H.cD
    · rw [h] at hi
      obtain ⟨i, rfl⟩ := H.even_of X hz hi
      refine ⟨i, l + 1, ?_⟩
      have e : a * ρ ^ (2 : ℤ) * a⁻¹ = (a * b * a) * (a * c * b * c * a) := by
        rw [zpow_ofNat, pow_two, H.ai]; simp only [mul_assoc, ha']
      rw [e, h, ← zpow_mul, zpow_add_one, ← mul_assoc _ (t ^ l) t]
      have e2 : (a * b * a) * (b * ρ ^ (2 * i) * t ^ l) = t * ρ ^ (2 * i) * t ^ l := by
        generalize ρ ^ (2 * i) = x; generalize t ^ l = w; simp only [mul_assoc]
      rw [e2, ← (H.ρ2 X i).eq, mul_assoc (ρ ^ (2 * i)) t, ((Commute.refl t).zpow_right l).eq, ← mul_assoc]
  -- the lines are the cosets of the powers of `c * a`
  have hcov : ∀ g : G, ∃ r : ℤ, ∃ d ∈ D a b c, g = (c * a) ^ r * d := by
    intro g
    have : g ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top g
    have sa : ∀ r : ℤ, ∀ d ∈ D a b c, ∃ r' : ℤ, ∃ d' ∈ D a b c, (c * a) ^ r * d * a = (c * a) ^ r' * d' := by
      intro r d hd
      have h1 : a * d * a ∈ D a b c → ∃ r' : ℤ, ∃ d' ∈ D a b c, (c * a) ^ r * d * a = (c * a) ^ r' * d' := by
        intro h
        refine ⟨r - 1, c * (a * d * a), Subgroup.mul_mem _ H.cD h, ?_⟩
        rw [zpow_sub_one]
        simp only [mul_inv_rev, H.ai, H.ci, mul_assoc, hc', ha']
      have h2 : ∀ d', a * d' * a ∈ D a b c →
          ∃ r' : ℤ, ∃ d'' ∈ D a b c, (c * a) ^ r * (c * d') * a = (c * a) ^ r' * d'' := by
        intro d' h
        refine ⟨r + 1, a * d' * a, h, ?_⟩
        rw [zpow_add_one]
        simp only [mul_assoc, ha']
      obtain ⟨i, l, h | h | h | h⟩ := H.form4 X hd
      · exact h1 (h ▸ P1 i l)
      · exact h1 (h ▸ P2 i l)
      · rw [h]; exact h2 _ (P1 i l)
      · rw [h]; exact h2 _ (P2 i l)
    have st : ∀ x : G, ∀ s ∈ ({a, b, c} : Set G), (∃ r : ℤ, ∃ d ∈ D a b c, x = (c * a) ^ r * d) →
        ∃ r : ℤ, ∃ d ∈ D a b c, x * s = (c * a) ^ r * d := by
      rintro x s hs ⟨r, d, hd, rfl⟩
      rcases hs with h' | h' | h' <;> rw [h']
      · exact sa r d hd
      · exact ⟨r, d * b, Subgroup.mul_mem _ hd H.bD, by rw [mul_assoc]⟩
      · exact ⟨r, d * c, Subgroup.mul_mem _ hd H.cD, by rw [mul_assoc]⟩
    induction this using Subgroup.closure_induction_right with
    | one => exact ⟨0, 1, Subgroup.one_mem _, by rw [zpow_zero, one_mul]⟩
    | mul_right x _ s hs ih => exact st x s hs ih
    | mul_inv_cancel x _ s hs ih =>
      have : s⁻¹ = s := by rcases hs with h | h | h <;> rw [h]; exacts [H.ai, H.bi, H.ci]
      rw [this]; exact st x s hs ih
  have hper : ∀ r : ℤ, (c * a) ^ r ∈ D a b c ↔ ((Fintype.card (Line a b c) : ℕ) : ℤ) ∣ r := by
    intro r
    have e0 : MulAction.orbit (Subgroup.zpowers (c * a)) ((1 : G) : Line a b c) = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun v => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
      obtain ⟨r, d, hd, rfl⟩ := hcov g
      refine ⟨⟨(c * a) ^ r, Subgroup.zpow_mem_zpowers _ r⟩, ?_⟩
      change (((c * a) ^ r * 1 : G) : Line a b c) = _
      refine QuotientGroup.eq.2 ?_
      rwa [mul_one, inv_mul_cancel_left]
    have e1 : Function.minimalPeriod ((c * a) • ·) ((1 : G) : Line a b c) = Fintype.card (Line a b c) := by
      rw [MulAction.minimalPeriod_eq_card]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => e0 ▸ Set.mem_univ x)
    rw [← e1, ← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd]
    change _ ↔ (((c * a) ^ r * 1 : G) : Line a b c) = ((1 : G) : Line a b c)
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mul_one]
  have hy := (hper _).2 (dvd_refl _)
  have hn : Odd (Fintype.card (Line a b c)) := Nat.not_even_iff_odd.1 hodd
  generalize hN : Fintype.card (Line a b c) = n at hy hn hper ⊢
  obtain ⟨n', hn'⟩ := hn
  have hyi : (c * a) ^ (n : ℤ) * t * ((c * a) ^ (n : ℤ))⁻¹ = t⁻¹ := by
    have h0 : c * a * t * (c * a)⁻¹ = t⁻¹ := by
      calc c * a * t * (c * a)⁻¹ = c * (a * t * a⁻¹) * c⁻¹ := by group
        _ = _ := by rw [H.ata, hct']
    have := inv_odd h0 n'
    rw [hn']; push_cast; exact this
  have y1 : c * (c * a) ^ (n : ℤ) * c⁻¹ = ((c * a) ^ (n : ℤ))⁻¹ := by
    rw [← conj_zpow, ← inv_zpow]; congr 1
    rw [mul_inv_rev, H.ai, H.ci, mul_assoc, mul_assoc, hc']
  have y2 : a * (c * a) ^ (n : ℤ) * a⁻¹ = ((c * a) ^ (n : ℤ))⁻¹ := by
    rw [← conj_zpow, ← inv_zpow]; congr 1
    rw [mul_inv_rev, H.ai, H.ci, mul_assoc, mul_assoc, H.aa, mul_one]
  obtain ⟨r, q, hyf⟩ : ∃ r q : ℤ, (c * a) ^ (n : ℤ) = b * (ρ ^ (2 : ℤ)) ^ r * t ^ q := by
    obtain ⟨m, z, hz, h⟩ := H.D_form hy
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rcases h with h | h
    · exfalso
      rw [h] at hyi
      obtain ⟨i, rfl⟩ := H.odd_of X hz hyi
      refine hodz i l ?_
      rw [← h]
      have := Subgroup.inv_mem _ hy
      rw [← y2, H.ai] at this
      exact this
    · rw [h] at hyi
      obtain ⟨i, rfl⟩ := H.even_of X hz hyi
      exact ⟨i, l, by rw [h, zpow_mul]⟩
  have bα : b * ρ ^ (2 : ℤ) * b⁻¹ = (ρ ^ (2 : ℤ))⁻¹ := by
    rw [zpow_ofNat, pow_two]
    simp only [mul_inv_rev, H.bi, H.ci, mul_assoc, hb']
  have cα : c * ρ ^ (2 : ℤ) * c⁻¹ = (ρ ^ (2 : ℤ))⁻¹ := by
    rw [zpow_ofNat, pow_two]
    simp only [mul_inv_rev, H.bi, H.ci, mul_assoc, H.cc, mul_one]
  have cb : c * b * c⁻¹ = b * ρ ^ (2 : ℤ) := by
    rw [zpow_ofNat, pow_two]
    simp only [H.ci, mul_assoc, hb']
  have ab : a * b * a⁻¹ = t * b := by
    rw [H.ai, H.rbb]
  have hc2 : Commute (ρ ^ (2 : ℤ)) t := by simpa using H.ρ2 X 1
  obtain ⟨hAo, ⟨w, hw⟩, hI, hα', hjA, hjq, hko⟩ := rel_aux H.bb H.cc H.ata H.btb X.ct bα cα hc2 ab cb hα hyf y1 y2
  have hρA : ρ ^ (2 * (orderOf (ρ ^ (2 : ℤ)) : ℤ)) = 1 := by
    rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one]
  refine ⟨orderOf (ρ ^ (2 : ℤ)), j, q, ⟨H.aa, H.bb, H.cc, H.a1, H.b1, H.c1, X.ct, ?_, hρA, ?_, ?_, ?_, H.t_conj, hAo, ⟨n', hn'⟩,
    hko, hjA, rfl, hjq⟩⟩
  · rw [← hα', H.ai]
  · rw [← zpow_natCast, hyf]
    obtain ⟨v, hv⟩ := hAo
    generalize orderOf (ρ ^ (2 : ℤ)) = A at *
    have h1 : ρ ^ (2 * r) = ρ ^ (1 + A : ℤ) := by
      have hw2 : ∃ w', w = 2 * w' + 1 := by
        rcases Int.even_or_odd' w with ⟨w', h | h⟩
        · exfalso; rw [h] at hw
          have : 2 * (r - A * w') = 1 := by linear_combination hw
          omega
        · exact ⟨w', h⟩
      obtain ⟨w', rfl⟩ := hw2
      rw [show 2 * r = (2 * A) * w' + (1 + A) by linear_combination hw, zpow_add, zpow_mul, hρA, one_zpow, one_mul]
    rw [← zpow_mul, h1, zpow_add, zpow_one]
    generalize ρ ^ (A : ℤ) = x; generalize t ^ q = z
    simp only [mul_assoc, hb']
  · intro g
    obtain ⟨r, d, hd, rfl⟩ := hcov g
    obtain ⟨m, z, hz, h⟩ := H.D_form hd
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rcases h with h | h
    · exact ⟨r, m, l, .inl (by rw [h])⟩
    · refine ⟨r, -m, l, .inr ?_⟩
      have : b * ρ ^ m * b⁻¹ = ρ ^ (-m) := by
        rw [← conj_zpow, zpow_neg, ← inv_zpow]; congr 1
        rw [mul_inv_rev, H.bi, H.ci, mul_assoc, mul_assoc, hb']
      rw [h, ← this, inv_mul_cancel_right]
  · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (D a b c)
    rw [H.card_D X hI hAo hko H.c1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hN] at h1
    rw [h1]; ring

end Setup
end SquareNormal
