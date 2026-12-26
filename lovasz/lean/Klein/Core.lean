import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement

set_option linter.unusedSectionVars false

/-! The 2-factor obtained by switching the octagons of a tree, and why it is one cycle.

`a, b, c` are involutions, `ρ = b * c` has order `2 * r` and `a * b * a = ρ ^ r`.
A *line* is a left coset of `D = ⟨b, c⟩`. -/

namespace Klein

universe u
variable {G : Type u} [Group G]

structure Setup (a b c : G) (r : ℕ) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  c1 : c ≠ 1
  r0 : 0 < r
  ord : orderOf (b * c) = 2 * r
  rel : a * b * a = (b * c) ^ r
  aD : a ∉ Subgroup.closure ({b, c} : Set G)

/-- Membership in the four-group `{1, b, z, bz}`. -/
def InV (b z v : G) : Prop := v = 1 ∨ v = b ∨ v = z ∨ v = b * z

lemma two (x : ZMod 2) : x + x = 0 := by revert x; decide

namespace Setup
variable {a b c : G} {r : ℕ} (H : Setup a b c r)
include H

local notation "ρ" => b * c
local notation "z" => (b * c) ^ r

lemma zz : z * z = 1 := by
  rw [← pow_add, ← two_mul, ← H.ord, pow_orderOf_eq_one]

lemma bρ (k : ℕ) : b * ρ ^ k * b = (ρ ^ k)⁻¹ := by
  have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.bb
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.cc
  have h1 : b * ρ * b⁻¹ = ρ⁻¹ := by
    rw [mul_inv_rev, hb, hc, ← mul_assoc, H.bb, one_mul]
  calc b * ρ ^ k * b = b * ρ ^ k * b⁻¹ := by rw [hb]
    _ = (b * ρ * b⁻¹) ^ k := by rw [conj_pow]
    _ = _ := by rw [h1, inv_pow]

lemma bz : b * z = z * b := by
  have h := H.bρ r
  rw [inv_eq_of_mul_eq_one_left H.zz] at h
  calc b * z = b * z * b * b := by rw [mul_assoc (b * z), H.bb, mul_one]
    _ = _ := by rw [h]

lemma cz : c * z = z * c := by
  have h1 : c = b * ρ := by rw [← mul_assoc, H.bb, one_mul]
  have h2 : ρ * z = z * ρ := by rw [← pow_succ', pow_succ]
  calc c * z = b * (ρ * z) := by rw [← mul_assoc, ← h1]
    _ = z * (b * ρ) := by rw [h2, ← mul_assoc, H.bz, mul_assoc]
    _ = _ := by rw [← h1]

lemma ab : a * b = z * a := by rw [← H.rel, mul_assoc _ a a, H.aa, mul_one]
lemma ba : b * a = a * z := by
  rw [← H.rel, ← mul_assoc, ← mul_assoc, H.aa, one_mul]

lemma raa (g : G) : g * a * a = g := by rw [mul_assoc, H.aa, mul_one]
lemma rbb (g : G) : g * b * b = g := by rw [mul_assoc, H.bb, mul_one]
lemma rcc (g : G) : g * c * c = g := by rw [mul_assoc, H.cc, mul_one]
lemma rzz (g : G) : g * z * z = g := by rw [mul_assoc, H.zz, mul_one]
lemma rbz (g : G) : g * b * z = g * z * b := by rw [mul_assoc, H.bz, mul_assoc]
lemma rcz (g : G) : g * c * z = g * z * c := by rw [mul_assoc, H.cz, mul_assoc]
lemma rab (g : G) : g * a * b = g * z * a := by rw [mul_assoc, H.ab, mul_assoc]
lemma rba (g : G) : g * b * a = g * a * z := by rw [mul_assoc, H.ba, mul_assoc]

lemma pow_ne_b (k : ℕ) : ρ ^ k ≠ b := by
  intro h
  have h1 := H.bρ 1
  have h2 : b * ρ = ρ * b := by
    have := ((Commute.refl ρ).pow_left k).eq
    rwa [h] at this
  rw [pow_one, h2, H.rbb] at h1
  have h3 : ρ ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [h1]; simp
  have h4 := orderOf_dvd_of_pow_eq_one h3
  rw [H.ord] at h4
  have h5 := Nat.le_of_dvd (by norm_num) h4
  have h6 := H.r0
  have hb1 : b ≠ 1 := by
    intro hb
    have h7 := H.ord
    have h8 := H.rel
    have h9 : r = 1 := by omega
    rw [hb, h9, mul_one, H.aa, pow_one, one_mul] at h8
    exact H.c1 h8.symm
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [pow_mul, h3, one_pow] at h; exact hb1 h.symm
  · rw [pow_succ, pow_mul, h3, one_pow, one_mul] at h
    exact H.c1 (by simpa using h)

lemma inV_pow (k : ℕ) : InV b z (ρ ^ k) ↔ r ∣ k := by
  constructor
  · rintro (h | h | h | h)
    · have := orderOf_dvd_of_pow_eq_one h
      rw [H.ord] at this
      exact (Dvd.intro_left 2 rfl).trans this
    · exact absurd h (H.pow_ne_b k)
    · have h1 : ρ ^ (k + r) = 1 := by rw [pow_add, h, H.zz]
      have := orderOf_dvd_of_pow_eq_one h1
      rw [H.ord] at this
      exact (Nat.dvd_add_left (dvd_refl r)).1 ((Dvd.intro_left 2 rfl).trans this)
    · exact absurd (by rw [pow_add, h, H.rzz]) (H.pow_ne_b (k + r))
  · rintro ⟨m, rfl⟩
    rw [pow_mul]
    rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
    · left; rw [pow_mul, pow_two, H.zz, one_pow]
    · right; right; left; rw [pow_succ, pow_mul, pow_two, H.zz, one_pow, one_mul]

lemma inV_b (v : G) : InV b z (b * v) ↔ InV b z v := by
  have key : ∀ v, InV b z v → InV b z (b * v) := by
    rintro v (rfl | rfl | rfl | rfl)
    · right; left; simp
    · left; exact H.bb
    · right; right; right; rfl
    · right; right; left; rw [← mul_assoc, H.bb, one_mul]
  exact ⟨fun h => by simpa [← mul_assoc, H.bb] using key _ h, key v⟩

lemma inV_rb (v : G) : InV b z (v * b) ↔ InV b z v := by
  have key : ∀ v, InV b z v → InV b z (v * b) := by
    rintro v (rfl | rfl | rfl | rfl)
    · right; left; simp
    · left; exact H.bb
    · right; right; right; exact H.bz.symm
    · right; right; left; rw [H.bz, H.rbb]
  exact ⟨fun h => by simpa [H.rbb] using key _ h, key v⟩

lemma inV_rz (v : G) : InV b z (v * z) ↔ InV b z v := by
  have key : ∀ v, InV b z v → InV b z (v * z) := by
    rintro v (rfl | rfl | rfl | rfl)
    · right; right; left; simp
    · right; right; right; rfl
    · left; exact H.zz
    · right; left; rw [H.rzz]
  exact ⟨fun h => by simpa [H.rzz] using key _ h, key v⟩

/-- `a` normalises the four-group. -/
lemma inV_a (g u : G) : InV b z ((g * a)⁻¹ * (u * a)) ↔ InV b z (g⁻¹ * u) := by
  have key : ∀ v, InV b z v → InV b z (a * v * a) := by
    rintro v (rfl | rfl | rfl | rfl)
    · left; simp [H.aa]
    · right; right; left; exact H.rel
    · right; left; rw [mul_assoc, ← H.ab, ← mul_assoc, H.aa, one_mul]
    · right; right; right
      rw [← mul_assoc, H.ab, mul_assoc (z * a), mul_assoc z, ← mul_assoc a, mul_assoc a z a, ← H.ab,
        ← mul_assoc a, H.aa, one_mul, H.bz]
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.aa
  have e : (g * a)⁻¹ * (u * a) = a * (g⁻¹ * u) * a := by rw [mul_inv_rev, hai]; group
  rw [e]
  refine ⟨fun h => ?_, key _⟩
  have := key _ h
  rwa [show a * (a * (g⁻¹ * u) * a) * a = (a * a) * (g⁻¹ * u) * (a * a) by group, H.aa, one_mul,
    mul_one] at this

lemma b_mem : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
lemma c_mem : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
lemma ρ_mem (k : ℕ) : ρ ^ k ∈ Subgroup.closure ({b, c} : Set G) :=
  Subgroup.pow_mem _ (Subgroup.mul_mem _ H.b_mem H.c_mem) k

lemma inV_mem {v : G} (h : InV b z v) : v ∈ Subgroup.closure ({b, c} : Set G) := by
  rcases h with rfl | rfl | rfl | rfl
  exacts [Subgroup.one_mem _, H.b_mem, H.ρ_mem r, Subgroup.mul_mem _ H.b_mem (H.ρ_mem r)]

lemma D_form {d : G} (hd : d ∈ Subgroup.closure ({b, c} : Set G)) :
    ∃ k : ℕ, d = ρ ^ k ∨ d = b * ρ ^ k := by
  have hinv : ∀ k : ℕ, ∃ l : ℕ, (ρ ^ k)⁻¹ = ρ ^ l := fun k =>
    ⟨k * (2 * r - 1), by
      rw [inv_eq_iff_mul_eq_one, ← pow_add, show k + k * (2 * r - 1) = 2 * r * k by
        have := H.r0
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega]; ring, pow_mul, ← H.ord,
        pow_orderOf_eq_one, one_pow]⟩
  have hbk : ∀ k : ℕ, ∃ l : ℕ, ρ ^ k * b = b * ρ ^ l := fun k => by
    obtain ⟨l, hl⟩ := hinv k
    refine ⟨l, ?_⟩
    rw [← hl, ← H.bρ, ← mul_assoc, ← mul_assoc, H.bb, one_mul]
  have hmulb : ∀ d, (∃ k : ℕ, d = ρ ^ k ∨ d = b * ρ ^ k) → ∃ k : ℕ, d * b = ρ ^ k ∨ d * b = b * ρ ^ k := by
    rintro d ⟨k, rfl | rfl⟩ <;> obtain ⟨l, hl⟩ := hbk k
    · exact ⟨l, Or.inr hl⟩
    · exact ⟨l, Or.inl (by rw [mul_assoc, hl, ← mul_assoc, H.bb, one_mul])⟩
  have hmulρ : ∀ d, (∃ k : ℕ, d = ρ ^ k ∨ d = b * ρ ^ k) → ∃ k : ℕ, d * ρ = ρ ^ k ∨ d * ρ = b * ρ ^ k := by
    rintro d ⟨k, rfl | rfl⟩
    · exact ⟨k + 1, Or.inl (pow_succ _ _).symm⟩
    · exact ⟨k + 1, Or.inr (by rw [mul_assoc, ← pow_succ])⟩
  have hmulc : ∀ d, (∃ k : ℕ, d = ρ ^ k ∨ d = b * ρ ^ k) → ∃ k : ℕ, d * c = ρ ^ k ∨ d * c = b * ρ ^ k := by
    intro d hd
    have := hmulρ _ (hmulb d hd)
    rwa [← mul_assoc, H.rbb] at this
  induction hd using Subgroup.closure_induction_right with
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul_right x y hy hx ih =>
    rcases hx with rfl | rfl
    exacts [hmulb _ ih, hmulc _ ih]
  | mul_inv_cancel x y hy hx ih =>
    rcases hx with rfl | rfl
    · rw [inv_eq_of_mul_eq_one_left H.bb]; exact hmulb _ ih
    · rw [inv_eq_of_mul_eq_one_left H.cc]; exact hmulc _ ih

/-- Half a turn along a line meets each four-group coset on it exactly once. -/
lemma count_one {d : G} (hd : d ∈ Subgroup.closure ({b, c} : Set G)) (t : ZMod 2) [DecidablePred (InV b z)] :
    ∑ k ∈ Finset.range r, (if InV b z (d * ρ ^ k) then t else 0) = t := by
  obtain ⟨m, hm⟩ := H.D_form hd
  have e : ∀ k, InV b z (d * ρ ^ k) ↔ r ∣ m + k := by
    intro k
    rcases hm with rfl | rfl
    · rw [← pow_add, H.inV_pow]
    · rw [mul_assoc, H.inV_b, ← pow_add, H.inV_pow]
  have hr := H.r0
  have hlt := Nat.mod_lt m hr
  have hdm := Nat.div_add_mod m r
  have key : ∀ k ∈ Finset.range r, (r ∣ m + k ↔ k = (r - m % r) % r) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hk]
    rcases Nat.eq_zero_or_pos (m % r) with h0 | h0
    · rw [h0, zero_add, Nat.mod_eq_of_lt hk, Nat.sub_zero, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (show r - m % r < r by omega)]
      constructor
      · intro h
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
        have : q = 1 := by
          have h1 : r * q < r * 2 := by omega
          have h2 := Nat.lt_of_mul_lt_mul_left h1
          rcases q with _ | q
          · omega
          · omega
        subst this; omega
      · rintro rfl
        rw [show m % r + (r - m % r) = r by omega, Nat.mod_self]
  rw [Finset.sum_congr rfl fun k hk => by rw [if_congr ((e k).trans (key k hk)) rfl rfl],
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (Nat.mod_lt _ hr))]

end Setup

/-- Lines. -/
abbrev Line (b c : G) := G ⧸ Subgroup.closure ({b, c} : Set G)

/-- A family of octagons `g i * ⟨a, b⟩`, `i ∈ I`, with ends the lines `s i` and `t i`, that
behaves like a spanning tree with `1 + adjacency` nonsingular mod 2. -/
structure Tree (a b c : G) (I : Finset ℕ) (g : ℕ → G) [DecidableEq (Line b c)] : Prop where
  simple : ∀ i ∈ I, ∀ j ∈ I, ((g i : Line b c) = g j ∧ ((g i * a : G) : Line b c) = (g j * a : G)) ∨
    ((g i : Line b c) = (g j * a : G) ∧ ((g i * a : G) : Line b c) = g j) → i = j
  acyclic : ∀ δ : ℕ → ZMod 2, (∀ p : Line b c, ∑ i ∈ I, ((if (g i : Line b c) = p then δ i else 0) +
    if ((g i * a : G) : Line b c) = p then δ i else 0) = 0) → ∀ i ∈ I, δ i = 0
  nonsing : ∀ x : Line b c → ZMod 2, (∀ p, x p = ∑ i ∈ I, ((if (g i : Line b c) = p then
    x (g i * a : G) else 0) + if ((g i * a : G) : Line b c) = p then x (g i) else 0)) → ∀ p, x p = 0
  conn : ∀ x : Line b c → ZMod 2, (∀ i ∈ I, x (g i) = x (g i * a : G)) → ∀ p q, x p = x q

/-- `u` lies on a switched octagon. -/
def Tog (a b z : G) (I : Finset ℕ) (g : ℕ → G) (u : G) : Prop :=
  ∃ i ∈ I, InV b z ((g i)⁻¹ * u) ∨ InV b z ((g i * a)⁻¹ * u)

namespace Setup
variable {a b c : G} {r : ℕ} (H : Setup a b c r) {I : Finset ℕ} {g : ℕ → G}
include H

local notation "ρ" => b * c
local notation "z" => (b * c) ^ r

lemma tog_b (u : G) : Tog a b z I g (u * b) ↔ Tog a b z I g u := by
  simp only [Tog, ← mul_assoc, H.inV_rb]
lemma tog_z (u : G) : Tog a b z I g (u * z) ↔ Tog a b z I g u := by
  simp only [Tog, ← mul_assoc, H.inV_rz]
lemma tog_a (u : G) : Tog a b z I g (u * a) ↔ Tog a b z I g u := by
  have h1 : ∀ i, InV b z ((g i)⁻¹ * (u * a)) ↔ InV b z ((g i * a)⁻¹ * u) := by
    intro i
    have := H.inV_a (g i * a) u
    rwa [H.raa] at this
  simp only [Tog, h1, H.inV_a, or_comm]

lemma line_eq {g u : G} (h : InV b z (g⁻¹ * u)) : (g : Line b c) = u :=
  QuotientGroup.eq.2 (H.inV_mem h)

lemma line_ne (g : G) : (g : Line b c) ≠ (g * a : G) := by
  intro h
  have := QuotientGroup.eq.1 h
  rw [← mul_assoc, inv_mul_cancel, one_mul] at this
  exact H.aD this

variable [DecidableEq (Line b c)] (T : Tree a b c I g)
include T

open Classical in
/-- Sum over the switched octagons met in half a turn along the line of `y`. -/
lemma count (y : G) (φ : G → ZMod 2) (hb : ∀ u, φ (u * b) = φ u) (hz : ∀ u, φ (u * z) = φ u) :
    ∑ k ∈ Finset.range r, (if Tog a b z I g (y * ρ ^ k) then φ (y * ρ ^ k) else 0) =
    ∑ i ∈ I, ((if (g i : Line b c) = (y : Line b c) then φ (g i) else 0) +
      if ((g i * a : G) : Line b c) = (y : Line b c) then φ (g i * a) else 0) := by
  have hφ : ∀ h u, InV b z (h⁻¹ * u) → φ u = φ h := by
    intro h u hv
    have e : u = h * (h⁻¹ * u) := by group
    rw [e]
    rcases hv with h | h | h | h <;> rw [h]
    · rw [mul_one]
    · rw [hb]
    · rw [hz]
    · rw [← mul_assoc, hz, hb]
  have hpt : ∀ u, (if Tog a b z I g u then φ u else 0) =
      ∑ i ∈ I, ((if InV b z ((g i)⁻¹ * u) then φ (g i) else 0) +
        if InV b z ((g i * a)⁻¹ * u) then φ (g i * a) else 0) := by
    intro u
    by_cases hu : Tog a b z I g u
    · rw [ite_eq_left hu]
      obtain ⟨i, hi, hiu⟩ := hu
      rw [Finset.sum_eq_single_of_mem i hi]
      · rcases hiu with h | h
        · have h' : ¬ InV b z ((g i * a)⁻¹ * u) := fun h' =>
            H.line_ne (g i) ((H.line_eq h).trans (H.line_eq h').symm)
          rw [ite_eq_left h, ite_eq_right h', add_zero, hφ _ _ h]
        · have h' : ¬ InV b z ((g i)⁻¹ * u) := fun h' =>
            H.line_ne (g i) ((H.line_eq h').trans (H.line_eq h).symm)
          rw [ite_eq_right h', ite_eq_left h, zero_add, hφ _ _ h]
      · intro j hj hji
        have ea : ∀ h, InV b z ((h * a)⁻¹ * u) → InV b z (h⁻¹ * (u * a)) := fun h hh => by
          have := (H.inV_a (h * a) u).2 hh
          rwa [H.raa] at this
        have h1 : ¬ InV b z ((g j)⁻¹ * u) := by
          intro h
          refine hji (T.simple j hj i hi ?_)
          have h2 := H.line_eq ((H.inV_a _ _).2 h)
          rcases hiu with h3 | h3
          · exact Or.inl ⟨(H.line_eq h).trans (H.line_eq h3).symm,
              h2.trans (H.line_eq ((H.inV_a _ _).2 h3)).symm⟩
          · exact Or.inr ⟨(H.line_eq h).trans (H.line_eq h3).symm,
              h2.trans (H.line_eq (ea _ h3)).symm⟩
        have h1' : ¬ InV b z ((g j * a)⁻¹ * u) := by
          intro h
          refine hji (T.simple j hj i hi ?_)
          have h2 := H.line_eq (ea _ h)
          rcases hiu with h3 | h3
          · exact Or.inr ⟨h2.trans (H.line_eq ((H.inV_a _ _).2 h3)).symm,
              (H.line_eq h).trans (H.line_eq h3).symm⟩
          · exact Or.inl ⟨h2.trans (H.line_eq (ea _ h3)).symm,
              (H.line_eq h).trans (H.line_eq h3).symm⟩
        rw [ite_eq_right h1, ite_eq_right h1', add_zero]
    · rw [ite_eq_right hu]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right fun h => hu ⟨i, hi, Or.inl h⟩, ite_eq_right fun h => hu ⟨i, hi, Or.inr h⟩, add_zero]
  have hline : ∀ h, ∑ k ∈ Finset.range r, (if InV b z (h⁻¹ * (y * ρ ^ k)) then φ h else 0) =
      if (h : Line b c) = (y : Line b c) then φ h else 0 := by
    intro h
    simp only [← mul_assoc h⁻¹ y]
    split_ifs with hl
    · exact H.count_one (QuotientGroup.eq.1 hl) _
    · refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hv => hl (QuotientGroup.eq.2 ?_)
      have := Subgroup.mul_mem _ (H.inV_mem hv) (Subgroup.inv_mem _ (H.ρ_mem k))
      rwa [mul_inv_cancel_right] at this
  simp only [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, hline, hline]

/-- A function that is constant along the 2-factor is constant. -/
theorem const (f : G → ZMod 2) (hc : ∀ u, f (u * c) = f u)
    (ha : ∀ u, Tog a b z I g u → f (u * a) = f u)
    (hb : ∀ u, ¬ Tog a b z I g u → f (u * b) = f u) (u v : G) : f u = f v := by
  classical
  set h : G → ZMod 2 := fun y => f y + f (y * z) with hh
  have hhc : ∀ u, h (u * c) = h u := fun u => by simp only [hh, H.rcz, hc]
  have hhz : ∀ u, h (u * z) = h u := fun u => by simp only [hh, H.rzz, add_comm]
  set J : G → ZMod 2 := fun y => h y + h (y * b) with hJ
  have J0 : ∀ u, ¬ Tog a b z I g u → J u = 0 := by
    intro u hu
    have hu' : ¬ Tog a b z I g (u * z) := by rwa [H.tog_z]
    simp only [hJ, hh, H.rbz, hb _ hu, hb _ hu']
    exact two _
  have Jb : ∀ u, J (u * b) = J u := fun u => by simp only [hJ, H.rbb, add_comm]
  have Jz : ∀ u, J (u * z) = J u := fun u => by
    simp only [hJ, hhz]; rw [← H.rbz, hhz]
  have Ja : ∀ u, Tog a b z I g u → J (u * a) = J u := by
    intro u hu
    have e0 := ha u hu
    have e1 : f (u * a * z) = f (u * b) := by rw [← H.rba, ha _ ((H.tog_b u).2 hu)]
    have e2 : f (u * a * b) = f (u * z) := by rw [H.rab, ha _ ((H.tog_z u).2 hu)]
    have e3 : f (u * a * b * z) = f (u * b * z) := by
      rw [H.rab, ← H.rba, ha _ ((H.tog_b _).2 ((H.tog_z u).2 hu)), ← H.rbz]
    simp only [hJ, hh, e0, e1, e2, e3]; ring
  have step : ∀ (F : G → ZMod 2), (∀ u, F (u * c) = F u) → ∀ y n,
      F (y * ρ ^ n) = F y + ∑ k ∈ Finset.range n, (F (y * ρ ^ k) + F (y * ρ ^ k * b)) := by
    intro F hF y n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : F (y * ρ ^ (n + 1)) = F (y * ρ ^ n * b) := by
        rw [pow_succ, ← mul_assoc, ← mul_assoc, hF]
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, e, ← add_assoc, two, zero_add]
  have tsum : ∀ (K φ : G → ZMod 2), (∀ u, ¬ Tog a b z I g u → K u = 0) →
      (∀ u, Tog a b z I g u → K u = φ u) → ∀ y, ∑ k ∈ Finset.range r, K (y * ρ ^ k) =
      ∑ k ∈ Finset.range r, (if Tog a b z I g (y * ρ ^ k) then φ (y * ρ ^ k) else 0) := by
    intro K φ h0 h1 y
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with ht
    exacts [h1 _ ht, h0 _ ht]
  have tg : ∀ i ∈ I, Tog a b z I g (g i) := fun i hi =>
    ⟨i, hi, Or.inl (Or.inl (inv_mul_cancel _))⟩
  -- the jumps of `h` vanish
  have Jg : ∀ i ∈ I, J (g i) = 0 := by
    refine T.acyclic (fun i => J (g i)) fun p => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    have h1 := step h hhc y r
    rw [hhz] at h1
    have h2 : ∑ k ∈ Finset.range r, J (y * ρ ^ k) = 0 := by
      simpa using h1.symm
    rw [tsum J J J0 (fun _ _ => rfl) y, H.count T y J Jb Jz] at h2
    refine (Finset.sum_congr rfl fun i hi => ?_).trans h2
    rw [Ja _ (tg i hi)]
  have Jall : ∀ u, J u = 0 := by
    intro u
    by_cases hu : Tog a b z I g u
    · obtain ⟨i, hi, hv⟩ := hu
      have inv : ∀ h u, InV b z (h⁻¹ * u) → J u = J h := by
        intro h u hv
        have e : u = h * (h⁻¹ * u) := by group
        rw [e]
        rcases hv with h | h | h | h <;> rw [h]
        · rw [mul_one]
        · rw [Jb]
        · rw [Jz]
        · rw [← mul_assoc, Jz, Jb]
      rcases hv with hv | hv
      · rw [inv _ _ hv, Jg i hi]
      · rw [inv _ _ hv, Ja _ (tg i hi), Jg i hi]
    · exact J0 u hu
  have hhb : ∀ u, h (u * b) = h u := by
    intro u
    have h1 : h u + h (u * b) = 0 := Jall u
    calc h (u * b) = (h u + h u) + h (u * b) := by rw [two, zero_add]
      _ = h u := by rw [add_assoc, h1, add_zero]
  -- functions constant on lines
  have lift : ∀ F : G → ZMod 2, (∀ u, F (u * b) = F u) → (∀ u, F (u * c) = F u) →
      ∃ x : Line b c → ZMod 2, ∀ u : G, x u = F u := by
    intro F h1 h2
    have h3 : ∀ d ∈ Subgroup.closure ({b, c} : Set G), ∀ u, F (u * d) = F u := by
      intro d hd
      induction hd using Subgroup.closure_induction with
      | mem x hx => rcases hx with rfl | rfl; exacts [h1, h2]
      | one => simp
      | mul x y _ _ hx hy => intro u; rw [← mul_assoc, hy, hx]
      | inv x _ hx => intro u; rw [← hx (u * x⁻¹), inv_mul_cancel_right]
    refine ⟨Quotient.lift F fun u v huv => ?_, fun u => rfl⟩
    have := h3 _ (QuotientGroup.leftRel_apply.1 huv) u
    rw [← this, mul_inv_cancel_left]
  obtain ⟨x, hx⟩ := lift h hhb hhc
  have Kt : ∀ u, Tog a b z I g u → f u + f (u * b) = h (u * a) := by
    intro u hu
    simp only [hh]
    rw [ha u hu, ← H.rba, ha _ ((H.tog_b u).2 hu)]
  have K0 : ∀ u, ¬ Tog a b z I g u → f u + f (u * b) = 0 := fun u hu => by rw [hb u hu, two]
  have x0 : ∀ p, x p = 0 := by
    refine T.nonsing x fun p => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    have h1 := step f hc y r
    have h2 := tsum (fun u => f u + f (u * b)) (fun u => h (u * a)) K0 Kt y
    have h3 := H.count T y (fun u => h (u * a)) (fun u => by rw [H.rba, hhz])
      (fun u => by rw [← H.rab, hhb])
    have h4 : h y = ∑ k ∈ Finset.range r, (f (y * ρ ^ k) + f (y * ρ ^ k * b)) := by
      simp only [hh]; rw [h1, ← add_assoc, two, zero_add]
    rw [show x (y : Line b c) = h y from hx y, h4]
    refine (h2.trans h3).trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [H.raa, hx]
  have h0 : ∀ u, h u = 0 := fun u => by rw [← hx, x0]
  have hfb : ∀ u, f (u * b) = f u := by
    intro u
    by_cases hu : Tog a b z I g u
    · have h1 := Kt u hu
      rw [h0] at h1
      calc f (u * b) = (f u + f u) + f (u * b) := by rw [two, zero_add]
        _ = f u := by rw [add_assoc, h1, add_zero]
    · exact hb u hu
  obtain ⟨w, hw⟩ := lift f hfb hc
  rw [← hw, ← hw]
  exact T.conn w (fun i hi => by rw [hw, hw, ha _ (tg i hi)]) _ _

end Setup
end Klein
