import TwoPower.Core
import SquareNormal.Split

/-! Switching `ab`-cycles when the powers of `t = (a * b) ^ 2` form a normal subgroup.

`a, b, c` are involutions, `t = (a * b) ^ 2` and `c * t * c` is a power of `t`. A *line* is a left coset of
`D = ⟨b, c, t⟩`. An `ab`-cycle meets one or two lines. We take some `ab`-cycles, use their `a`-edges
in place of their `b`-edges, keep all `c`-edges, and count the cycles of this 2-factor by means of
functions that are constant on them. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- The subgroup `⟨b, c, (a * b) ^ 2⟩`. -/
abbrev D (a b c : G) : Subgroup G := Subgroup.closure ({b, c, a * b * a} : Set G)

/-- Its left cosets are the lines. -/
abbrev Line (a b c : G) := G ⧸ D a b c

structure Setup (a b c : G) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  b1 : b ≠ 1
  nc : c * (a * b * a * b) * c ∈ Subgroup.zpowers (a * b * a * b)
  aE : a ∉ E a b
  cE : c ∉ E a b
  ac : a ≠ c
  gen : Subgroup.closure ({a, b, c} : Set G) = ⊤

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.aa
lemma bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.bb
lemma ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.cc
lemma raa (g : G) : g * a * a = g := by rw [mul_assoc, H.aa, mul_one]
lemma rbb (g : G) : g * b * b = g := by rw [mul_assoc, H.bb, mul_one]
lemma rcc (g : G) : g * c * c = g := by rw [mul_assoc, H.cc, mul_one]

lemma btb : b * t * b⁻¹ = t⁻¹ := by
  simp only [mul_inv_rev, H.ai, H.bi, ← mul_assoc]
  rw [H.rbb]

lemma ata : a * t * a⁻¹ = t⁻¹ := by
  simp only [mul_inv_rev, H.ai, H.bi, ← mul_assoc, H.aa, one_mul]

lemma tb (k : ℤ) : t ^ k * b = b * t ^ (-k) := by
  have h2 : b * t ^ (-k) * b⁻¹ = t ^ k := by rw [← conj_zpow, H.btb, inv_zpow, zpow_neg, inv_inv]
  rw [← h2, inv_mul_cancel_right]

lemma aba_eq : a * b * a = b * t ^ (-1 : ℤ) := by
  rw [← H.tb, zpow_one, H.rbb]

/-- Every conjugate of `t` is a power of `t`. -/
lemma t_conj (y : G) : ∃ j : ℤ, y * t * y⁻¹ = t ^ j := by
  have : y ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top y
  have key : ∀ s ∈ ({a, b, c} : Set G), ∃ j : ℤ, s * t * s⁻¹ = t ^ j := by
    rintro s (h | h | h) <;> rw [h]
    · exact ⟨-1, by rw [H.ata, zpow_neg_one]⟩
    · exact ⟨-1, by rw [H.btb, zpow_neg_one]⟩
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 H.nc
      exact ⟨j, by rw [H.ci, hj]⟩
  have key2 : ∀ s, (∃ j : ℤ, s * t * s⁻¹ = t ^ j) → ∀ y, (∃ j : ℤ, y * t * y⁻¹ = t ^ j) →
      ∃ j : ℤ, y * s * t * (y * s)⁻¹ = t ^ j := by
    rintro s ⟨j, hs⟩ y ⟨k, hy⟩
    refine ⟨k * j, ?_⟩
    calc y * s * t * (y * s)⁻¹ = y * (s * t * s⁻¹) * y⁻¹ := by group
      _ = (y * t * y⁻¹) ^ j := by rw [hs, conj_zpow]
      _ = _ := by rw [hy, zpow_mul]
  induction this using Subgroup.closure_induction_right with
  | one => exact ⟨1, by simp⟩
  | mul_right x _ s hs ih => exact key2 s (key s hs) x ih
  | mul_inv_cancel x _ s hs ih =>
    have : s⁻¹ = s := by rcases hs with rfl | rfl | rfl; exacts [H.ai, H.bi, H.ci]
    rw [this]; exact key2 s (key s hs) x ih

lemma z_conj {z : G} (hz : z ∈ Subgroup.zpowers t) (y : G) : y * z * y⁻¹ ∈ Subgroup.zpowers t := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  obtain ⟨j, hj⟩ := H.t_conj y
  rw [← conj_zpow, hj]
  exact Subgroup.zpow_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) _

/-- Move a power of `t` from the left to the right. -/
lemma z_swap {z : G} (hz : z ∈ Subgroup.zpowers t) (y : G) :
    ∃ z' ∈ Subgroup.zpowers t, z * y = y * z' :=
  ⟨y⁻¹ * z * y, by simpa using H.z_conj hz y⁻¹, by group⟩

lemma bE : b ∈ E a b := Subgroup.subset_closure (by simp)
lemma abaE : a * b * a ∈ E a b := Subgroup.subset_closure (by simp)
lemma tE : t ∈ E a b := Subgroup.mul_mem _ H.abaE H.bE
lemma zE {z : G} (hz : z ∈ Subgroup.zpowers t) : z ∈ E a b :=
  (Subgroup.zpowers_le.2 H.tE) hz

lemma bD : b ∈ D a b c := Subgroup.subset_closure (by simp)
lemma cD : c ∈ D a b c := Subgroup.subset_closure (by simp)
lemma abaD : a * b * a ∈ D a b c := Subgroup.subset_closure (by simp)
lemma tD : t ∈ D a b c := Subgroup.mul_mem _ H.abaD H.bD
lemma ρD (k : ℤ) : ρ ^ k ∈ D a b c := Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.bD H.cD) k
lemma zD {z : G} (hz : z ∈ Subgroup.zpowers t) : z ∈ D a b c := (Subgroup.zpowers_le.2 H.tD) hz

lemma E_le {v : G} (h : v ∈ E a b) : v ∈ D a b c := by
  refine (Subgroup.closure_le _).2 ?_ h
  rintro x (rfl | rfl)
  exacts [H.bD, H.abaD]

lemma E_form {v : G} (h : v ∈ E a b) : ∃ z ∈ Subgroup.zpowers t, v = z ∨ v = b * z := by
  obtain ⟨k, hk⟩ := form H.bb H.tb H.aba_eq h
  exact ⟨t ^ k, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, hk⟩

lemma E_conj {v : G} (h : v ∈ E a b) : a * v * a ∈ E a b := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact H.abaE
    · rw [show a * (a * b * a) * a = b by rw [← mul_assoc, ← mul_assoc, H.aa, one_mul, H.raa]]
      exact H.bE
  | one => rw [mul_one, H.aa]; exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    have : a * (x * y) * a = (a * x * a) * (a * y * a) := by
      simp only [← mul_assoc, H.raa]
    rw [this]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : a * x⁻¹ * a = (a * x * a)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, H.ai, mul_assoc]
    rw [this]; exact Subgroup.inv_mem _ hx

lemma E_a (g u : G) : (g * a)⁻¹ * (u * a) ∈ E a b ↔ g⁻¹ * u ∈ E a b := by
  have e : (g * a)⁻¹ * (u * a) = a * (g⁻¹ * u) * a := by rw [mul_inv_rev, H.ai]; group
  rw [e]
  refine ⟨fun h => ?_, H.E_conj⟩
  have := H.E_conj h
  rwa [show a * (a * (g⁻¹ * u) * a) * a = (a * a) * (g⁻¹ * u) * (a * a) by group, H.aa, one_mul,
    mul_one] at this

lemma E_r {v e : G} (he : e ∈ E a b) : v * e ∈ E a b ↔ v ∈ E a b := Subgroup.mul_mem_cancel_right _ he

lemma E_t (g u : G) : g⁻¹ * (t * u) ∈ E a b ↔ g⁻¹ * u ∈ E a b := by
  have e : g⁻¹ * (t * u) = (g⁻¹ * t * g⁻¹⁻¹) * (g⁻¹ * u) := by group
  rw [e]
  exact Subgroup.mul_mem_cancel_left _ (H.zE (H.z_conj (Subgroup.mem_zpowers _) _))

/-- A point cannot lie on both sides of an `ab`-cycle. -/
lemma E_side {g u : G} (h : g⁻¹ * u ∈ E a b) : ¬ (g * a)⁻¹ * u ∈ E a b := by
  intro h'
  have h1 := Subgroup.mul_mem _ h' (Subgroup.inv_mem _ h)
  rw [show (g * a)⁻¹ * u * (g⁻¹ * u)⁻¹ = a⁻¹ by group, H.ai] at h1
  exact H.aE h1

/-- The elements of `⟨b, c, w⟩` for a power `w` of `t`. -/
lemma closure_form {w : G} (hw : w ∈ Subgroup.zpowers t) {d : G}
    (hd : d ∈ Subgroup.closure ({b, c, w} : Set G)) :
    ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, d = ρ ^ m * z ∨ d = b * ρ ^ m * z := by
  have hcb : ∀ (m : ℤ) (z : G), c * (ρ ^ m * z) = b * ρ ^ (m + 1) * z := by
    intro m z
    have : c = b * ρ := by rw [← mul_assoc, H.bb, one_mul]
    nth_rw 1 [this]
    rw [add_comm, zpow_add, zpow_one]; simp only [mul_assoc]
  have hcb' : ∀ (m : ℤ) (z : G), c * (b * ρ ^ m * z) = ρ ^ (m - 1) * z := by
    intro m z
    have : c * b = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci]
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, ← this]; simp only [mul_assoc]
  have hws : ∀ y, ∃ z' ∈ Subgroup.zpowers w, ∀ x, w⁻¹ * (y * x) = y * (z' * x) := by
    intro y
    obtain ⟨q, rfl⟩ := Subgroup.mem_zpowers_iff.1 hw
    obtain ⟨j, hj⟩ := H.t_conj y⁻¹
    refine ⟨(t ^ q) ^ (-j), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, fun x => ?_⟩
    have : y⁻¹ * (t ^ q)⁻¹ * y⁻¹⁻¹ = (t ^ q) ^ (-j) := by
      rw [← zpow_neg, ← conj_zpow, hj, ← zpow_mul, ← zpow_mul]; congr 1; ring
    rw [← this]; group
  have hwt : ∀ y, ∃ z' ∈ Subgroup.zpowers w, ∀ x, w * (y * x) = y * (z' * x) := by
    intro y
    obtain ⟨z', hz', h⟩ := hws y
    refine ⟨z'⁻¹, Subgroup.inv_mem _ hz', fun x => ?_⟩
    have := h (z'⁻¹ * x)
    rw [mul_inv_cancel_left] at this
    rw [← this, mul_inv_cancel_left]
  have step : ∀ y, (∀ u, ∃ z' ∈ Subgroup.zpowers w, ∀ x, y * (u * x) = u * (z' * x)) → ∀ d,
      (∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, d = ρ ^ m * z ∨ d = b * ρ ^ m * z) →
      ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, y * d = ρ ^ m * z ∨ y * d = b * ρ ^ m * z := by
    rintro y hy d ⟨m, z, hz, rfl | rfl⟩
    · obtain ⟨z', hz', e⟩ := hy (ρ ^ m)
      exact ⟨m, z' * z, Subgroup.mul_mem _ hz' hz, Or.inl (e z)⟩
    · obtain ⟨z', hz', e⟩ := hy (b * ρ ^ m)
      exact ⟨m, z' * z, Subgroup.mul_mem _ hz' hz, Or.inr (e z)⟩
  have stepb : ∀ d, (∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, d = ρ ^ m * z ∨ d = b * ρ ^ m * z) →
      ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, b * d = ρ ^ m * z ∨ b * d = b * ρ ^ m * z := by
    rintro d ⟨m, z, hz, rfl | rfl⟩
    · exact ⟨m, z, hz, Or.inr (by rw [mul_assoc b])⟩
    · exact ⟨m, z, hz, Or.inl (by rw [← mul_assoc, ← mul_assoc, H.bb, one_mul])⟩
  have stepc : ∀ d, (∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, d = ρ ^ m * z ∨ d = b * ρ ^ m * z) →
      ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers w, c * d = ρ ^ m * z ∨ c * d = b * ρ ^ m * z := by
    rintro d ⟨m, z, hz, rfl | rfl⟩
    · exact ⟨m + 1, z, hz, Or.inr (hcb m z)⟩
    · exact ⟨m - 1, z, hz, Or.inl (hcb' m z)⟩
  induction hd using Subgroup.closure_induction_left with
  | one => exact ⟨0, 1, Subgroup.one_mem _, Or.inl (by simp)⟩
  | mul_left s hs x _ ih =>
    rcases hs with h | h | h <;> rw [h]
    exacts [stepb _ ih, stepc _ ih, step w hwt _ ih]
  | inv_mul_cancel s hs x _ ih =>
    rcases hs with h | h | h <;> rw [h]
    · rw [H.bi]; exact stepb _ ih
    · rw [H.ci]; exact stepc _ ih
    · exact step w⁻¹ hws _ ih

/-- The elements of `D`. -/
lemma D_form {d : G} (hd : d ∈ D a b c) :
    ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers t, d = ρ ^ m * z ∨ d = b * ρ ^ m * z := by
  refine H.closure_form (Subgroup.mem_zpowers _) ((Subgroup.closure_le _).2 ?_ hd)
  rintro x (rfl | rfl | rfl)
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · have h1 : t ∈ Subgroup.closure ({b, c, t} : Set G) := Subgroup.subset_closure (by simp)
    have h2 : b ∈ Subgroup.closure ({b, c, t} : Set G) := Subgroup.subset_closure (by simp)
    have := Subgroup.mul_mem _ h1 h2
    rwa [H.rbb] at this

/-- The rotations of a line that lie in `E` are the powers of one of them. -/
lemma exists_s [Finite G] : ∃ s : ℕ, 0 < s ∧ ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k := by
  have hex : ∃ s : ℕ, 0 < s ∧ ρ ^ (s : ℤ) ∈ E a b := ⟨orderOf ρ, orderOf_pos _, by
    rw [zpow_natCast, pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  obtain ⟨h0, h1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h0, fun k => ⟨fun h => ?_, ?_⟩⟩
  · set s := Nat.find hex
    have hs : (0 : ℤ) < s := by exact_mod_cast h0
    have h2 : ρ ^ (k % s) ∈ E a b := by
      have e : ρ ^ (k % s) = ρ ^ k * ((ρ ^ (s : ℤ)) ^ (k / s))⁻¹ := by
        rw [← zpow_mul, ← zpow_neg, ← zpow_add]; congr 1
        have := Int.emod_add_mul_ediv k s; omega
      rw [e]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (Subgroup.zpow_mem _ h1 _))
    have h3 := Int.emod_nonneg k hs.ne'
    have h4 := Int.emod_lt_of_pos k hs
    refine Int.dvd_of_emod_eq_zero ?_
    by_contra h5
    refine Nat.find_min hex (m := (k % s).toNat) (by omega) ⟨by omega, ?_⟩
    rwa [Int.toNat_of_nonneg h3]
  · rintro ⟨m, rfl⟩
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h1 _

/-- No power of `bc` is `b` times a power of `t`. -/
lemma ρ_ne_b (m : ℤ) {z : G} (hz : z ∈ Subgroup.zpowers t) : ρ ^ m ≠ b * z := by
  intro h
  -- otherwise `b` and `c` commute modulo the powers of `t`
  have hN : (Subgroup.zpowers t).Normal := ⟨fun z hz y => H.z_conj hz y⟩
  let π := QuotientGroup.mk' (Subgroup.zpowers t)
  have πz : π z = 1 := (QuotientGroup.eq_one_iff z).2 hz
  have h1 : (π ρ) ^ m = π b := by rw [← map_zpow, h, map_mul, πz, mul_one]
  have h2 : Commute (π b) (π ρ) := by rw [← h1]; exact (Commute.refl _).zpow_left _
  have h3 : Commute (π b) (π c) := by
    have : π c = π b * π ρ := by rw [← map_mul, ← mul_assoc, H.bb, one_mul]
    rw [this]; exact (Commute.refl _).mul_right h2
  have h4 : π ρ * π ρ = 1 := by
    rw [map_mul, show π b * π c * (π b * π c) = π b * (π c * π b) * π c by simp only [mul_assoc],
      ← h3.eq, ← mul_assoc, ← map_mul, H.bb, map_one, one_mul, ← map_mul, H.cc, map_one]
  have h5 : π ρ = π b ∨ π b = 1 := by
    rcases Int.even_or_odd' m with ⟨k, hm | hm⟩ <;> rw [hm] at h1
    · rw [zpow_mul, zpow_two, h4, one_zpow] at h1; exact Or.inr h1.symm
    · rw [zpow_add, zpow_mul, zpow_two, h4, one_zpow, one_mul, zpow_one] at h1; exact Or.inl h1
  rcases h5 with h5 | h5
  · rw [map_mul, mul_eq_left] at h5
    exact H.cE (H.zE ((QuotientGroup.eq_one_iff c).1 h5))
  · -- `b` is a power of `t`, and `a` inverts `t`, so `a b a = b`
    have hb : b ∈ Subgroup.zpowers t := (QuotientGroup.eq_one_iff b).1 h5
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hb
    have e2 : a * b * a = b := by
      have : a * (t ^ k) * a⁻¹ = (t ^ k)⁻¹ := by rw [← conj_zpow, H.ata, inv_zpow]
      rw [hk, H.ai, H.bi] at this; exact this
    have e3 : t = 1 := by rw [e2, H.bb]
    rw [e3, one_zpow] at hk
    exact H.b1 hk.symm

/-- `bc` to the power `s` is a power of `t`. -/
lemma ρs_form {s : ℕ} (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) : ∃ i : ℤ, ρ ^ (s : ℤ) = t ^ i := by
  obtain ⟨z, hz, h | h⟩ := H.E_form ((hs s).2 (dvd_refl _))
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    exact ⟨i, h⟩
  · exact absurd h (H.ρ_ne_b _ hz)

end Setup
end SquareNormal
