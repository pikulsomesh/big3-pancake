import Dense.AlgCommon
import Dense.AlgCount

/-! The size of the sets of pure and mixed values, with an explicit
polynomial bound `10^24 K⁴ / ε²⁰`. -/

namespace Dense

open scoped Classical
open Finset

variable {G : Type*} [Group G]

section arith
variable {m : ℕ} [NeZero m] {r : G} (hm : orderOf r = m)

lemma gcd_cast (z : ℤ) : Nat.gcd ((z : ZMod m)).val m = Int.gcd z m := by
  have h := ZMod.val_intCast (n := m) z
  rw [← Int.gcd_natCast_natCast, h]
  have e := Int.emod_add_mul_ediv z m
  refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) (Int.natCast_dvd_natCast.1 ?_)
  · refine Int.dvd_coe_gcd ?_ (Int.gcd_dvd_right _ _)
    conv_rhs => rw [← e]
    exact dvd_add (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right _ _).mul_right _)
  · refine Int.dvd_coe_gcd ?_ (Int.gcd_dvd_right _ _)
    rw [Int.emod_def]
    exact dvd_sub (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right _ _).mul_right _)

include hm

omit [NeZero m] in
lemma zpow_eq_iff {i j : ℤ} : r ^ i = r ^ j ↔ (i : ZMod m) = j := by
  rw [zpow_eq_zpow_iff_modEq, hm, ZMod.intCast_eq_intCast_iff]

omit [NeZero m] in
lemma zpow_one_iff {i : ℤ} : r ^ i = 1 ↔ (m : ℤ) ∣ i := by
  rw [← hm]; exact orderOf_dvd_iff_zpow_eq_one.symm

omit [NeZero m] in
lemma bez {e t : ℤ} (h : (Int.gcd e m : ℤ) ∣ t) : ∃ k : ℤ, r ^ t = r ^ (e * k) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨Int.gcdA e m * n, ?_⟩
  rw [Int.gcd_eq_gcd_ab, zpow_eq_iff hm]
  push_cast; ring_nf; simp

/-- If `r^(e n) = 1` for `n = m / gcd(t,m)` then `gcd(t,m)` divides `e`. -/
lemma gcd_dvd_of {e t : ℤ} (h : r ^ (e * ((m / Int.gcd t m : ℕ) : ℤ)) = 1) :
    (Int.gcd t m : ℤ) ∣ e := by
  rw [zpow_one_iff hm] at h
  have d : Int.gcd t m ∣ m := by exact_mod_cast Int.gcd_dvd_right t (m : ℤ)
  obtain ⟨n, hn⟩ := d
  have g0 : 0 < Int.gcd t m := Nat.pos_of_ne_zero fun h0 => NeZero.ne m (by rw [hn, h0, zero_mul])
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h0 => NeZero.ne m (by rw [hn, h0, mul_zero])
  have e1 : m / Int.gcd t m = n := by
    exact Nat.div_eq_of_eq_mul_right g0 hn
  rw [e1] at h
  have h2 : ((Int.gcd t m * n : ℕ) : ℤ) ∣ e * n := hn ▸ h
  push_cast at h2
  exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast n0.ne') h2

lemma one_of_gcd (t : ℤ) : r ^ (t * ((m / Int.gcd t m : ℕ) : ℤ)) = 1 := by
  rw [zpow_one_iff hm]
  obtain ⟨n, hn⟩ : Int.gcd t m ∣ m := by exact_mod_cast Int.gcd_dvd_right t (m : ℤ)
  obtain ⟨k, hk⟩ := Int.gcd_dvd_left t (m : ℤ)
  have g0 : 0 < Int.gcd t m := Nat.pos_of_ne_zero fun h0 => NeZero.ne m (by rw [hn, h0, zero_mul])
  have e1 : m / Int.gcd t m = n := by
    exact Nat.div_eq_of_eq_mul_right g0 hn
  rw [e1]
  refine ⟨k, ?_⟩
  conv_lhs => rw [hk]
  conv_rhs => rw [hn]
  push_cast; ring

end arith

namespace Sys
variable {a b r s u w : G} (H : Sys a b r s u w) {m : ℕ} [NeZero m] (hm : orderOf r = m)
include H

lemma s_congr {i j : ℤ} (h : r ^ i = r ^ j) : s ^ i = s ^ j := by
  have h1 := H.rw_ i
  rw [h, H.rw_ j] at h1
  exact (mul_left_cancel h1).symm

lemma u_congr {i j : ℤ} (h : r ^ i = r ^ j) : u ^ i = u ^ j := by
  have h1 := H.uw i
  rw [h, ← H.uw j] at h1
  exact mul_right_cancel h1

lemma pr_congr {i j : ℤ} (h : r ^ i = r ^ j) :
    r ^ i * u ^ i * s ^ i = 1 ↔ r ^ j * u ^ j * s ^ j = 1 := by
  rw [h, H.s_congr h, H.u_congr h]

lemma mx_congr {i j : ℤ} (h : r ^ i = r ^ j) (y : ℤ) :
    r ^ i * s ^ i * (r ^ y * w) = 1 ↔ r ^ j * s ^ j * (r ^ y * w) = 1 := by
  rw [h, H.s_congr h]

omit H in
/-- The commuting exponents. -/
noncomputable def cset (r s : G) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun t => Commute (r ^ (t.val : ℤ)) (s ^ (t.val : ℤ))

omit H in
/-- The pure values. -/
noncomputable def pset (r s u : G) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun x => r ^ (x.val : ℤ) * u ^ (x.val : ℤ) * s ^ (x.val : ℤ) = 1

omit H in
/-- The mixed values. -/
noncomputable def mset (r s w : G) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun x => ∃ y : ℤ, r ^ (x.val : ℤ) * s ^ (x.val : ℤ) * (r ^ y * w) = 1

include hm

lemma mem_cset (z : ℤ) : (z : ZMod m) ∈ cset r s m ↔ Commute (r ^ z) (s ^ z) := by
  have h : r ^ (((z : ZMod m)).val : ℤ) = r ^ z := (zpow_eq_iff hm).2 (by simp)
  simp only [cset, mem_filter, mem_univ, true_and, h, H.s_congr h]

lemma mem_pset (z : ℤ) : (z : ZMod m) ∈ pset r s u m ↔ r ^ z * u ^ z * s ^ z = 1 := by
  have h : r ^ (((z : ZMod m)).val : ℤ) = r ^ z := (zpow_eq_iff hm).2 (by simp)
  simp only [pset, mem_filter, mem_univ, true_and, H.pr_congr h]

lemma mem_mset (z : ℤ) : (z : ZMod m) ∈ mset r s w m ↔ ∃ y : ℤ, r ^ z * s ^ z * (r ^ y * w) = 1 := by
  have h : r ^ (((z : ZMod m)).val : ℤ) = r ^ z := (zpow_eq_iff hm).2 (by simp)
  simp only [mset, mem_filter, mem_univ, true_and, H.mx_congr h]

/-- A coset of a large subgroup consists of pure values, or there are few. -/
theorem pure_count (W : ℕ) :
    (∃ g : ℕ, g ∣ m ∧ g * W < m ∧ ∃ x : ℤ, ∀ k : ℤ,
      r ^ (x + g * k) * u ^ (x + g * k) * s ^ (x + g * k) = 1) ∨
    (pset r s u m).card ^ 5 ≤ 16 * m ^ 2 * m.divisors.card * (W ^ 2 * m ^ 2) := by
  by_cases hc : ∃ t ∈ cset r s m, (overlap (pset r s u m) t).Nonempty ∧ Nat.gcd t.val m * W < m
  · left
    obtain ⟨t, ht, ⟨x, hx⟩, hW⟩ := hc
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    rw [mem_shift, ← Int.cast_add, H.mem_pset hm, H.mem_pset hm] at hx
    rw [H.mem_cset hm] at ht
    rw [gcd_cast] at hW
    refine ⟨_, by exact_mod_cast Int.gcd_dvd_right t (m : ℤ), hW, x, fun k => ?_⟩
    obtain ⟨j, hj⟩ := bez (r := r) (m := m) hm (e := t) (t := Int.gcd t m * k) (dvd_mul_right _ _)
    refine (H.pr_congr ?_).2 (H.coset ht hx.1 hx.2 j)
    rw [zpow_add, zpow_add, hj]
  · right
    push Not at hc
    have h0 := main_count (pset r s u m) (cset r s m) (fun d => Nat.gcd d.val m)
      (fun d => Nat.gcd_pos_of_pos_right _ (NeZero.pos m)) ?_
      (fun x _ => ⟨id, fun _ _ _ _ h => h, fun _ _ => rfl⟩)
    · refine h0.trans (Nat.mul_le_mul_left _ ?_)
      have h1 : ∑ t ∈ cset r s m, (overlap (pset r s u m) t).card ^ 2 ≤
          ∑ t ∈ univ.filter (fun e : ZMod m => m ≤ Nat.gcd e.val m * W), m ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (cset r s m)
          (fun e : ZMod m => m ≤ Nat.gcd e.val m * W)]
        have z : ∑ t ∈ (cset r s m).filter (fun e : ZMod m => ¬ m ≤ Nat.gcd e.val m * W),
            (overlap (pset r s u m) t).card ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          obtain ⟨h1, h2⟩ := mem_filter.1 ht
          rcases Finset.eq_empty_or_nonempty (overlap (pset r s u m) t) with h | h
          · rw [h]; simp
          · exact absurd (hc t h1 h) h2
        rw [z, add_zero]
        refine (Finset.sum_le_sum fun t _ => ?_).trans
          (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ (subset_univ _)))
        exact Nat.pow_le_pow_left (shift_card_le _ _) 2
      refine h1.trans ?_
      rw [sum_const, smul_eq_mul, pow_two W]
      exact Nat.mul_le_mul_right _ (card_big_gcd W)
    · intro d x hx x' hx' hg
      obtain ⟨d, rfl⟩ := ZMod.intCast_surjective d
      obtain ⟨X, hX⟩ : ∃ X : ℤ, X = x.val := ⟨_, rfl⟩
      obtain ⟨X', hX'⟩ : ∃ X : ℤ, X = x'.val := ⟨_, rfl⟩
      have eX : x = (X : ZMod m) := by rw [hX]; simp
      have eX' : x' = (X' : ZMod m) := by rw [hX']; simp
      rw [← hX, ← hX', gcd_cast] at hg
      rw [mem_shift, eX, ← Int.cast_add, H.mem_pset hm, H.mem_pset hm] at hx
      rw [mem_shift, eX', ← Int.cast_add, H.mem_pset hm, H.mem_pset hm] at hx'
      rw [eX, eX', ← Int.cast_sub, H.mem_cset hm]
      obtain ⟨k, hk⟩ := bez (r := r) hm hg
      rw [hk, zpow_mul]
      exact ((H.p2 hx.1 hx'.1 hx.2 hx'.2).zpow_right k).symm

/-- Few mixed `x` with `x + t` mixed, for a commuting `t`. -/
lemma card_shift_mset (hodd : Odd m) {t : ZMod m} (ht : t ∈ cset r s m) :
    (overlap (mset r s w m) t).card ≤ Nat.gcd t.val m := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
  rw [H.mem_cset hm] at ht
  rw [gcd_cast]
  obtain ⟨N, hN⟩ := hodd
  have hN' : r ^ (2 * (N : ℤ) + 1) = 1 := by
    rw [zpow_one_iff hm, hN]; push_cast; exact dvd_refl _
  -- conjugation by `s^t`
  have key : ∀ x : ℤ, (x : ZMod m) ∈ overlap (mset r s w m) t →
      (s ^ t)⁻¹ * r ^ x * s ^ t = r ^ (x - t) := by
    intro x hx
    rw [mem_shift, ← Int.cast_add, H.mem_mset hm, H.mem_mset hm] at hx
    obtain ⟨⟨y, hy⟩, y', hy'⟩ := hx
    obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, r ^ (y - y') = r ^ (t * κ) := by
      refine bez hm (gcd_dvd_of hm ?_)
      set n : ℤ := ((m / Int.gcd t m : ℕ) : ℤ)
      have h1 : r ^ (t * n) = 1 := one_of_gcd hm t
      have h2 := congrArg (· ^ n) (H.m1 hy hy')
      simp only [ht.mul_zpow, ← zpow_mul, conj_zpow] at h2
      rw [h1, H.s_one.2 h1, one_mul, eq_comm, mul_inv_eq_one] at h2
      simpa using h2
    have h := H.shear ht hN' hy hy' hκ
    rw [mul_inv_eq_iff_eq_mul] at h
    have h2 : r ^ (x - t) = (r ^ t)⁻¹ * r ^ x := by rw [sub_eq_neg_add, zpow_add, zpow_neg]
    rw [h2, mul_assoc, h]; group
  rcases Finset.eq_empty_or_nonempty (overlap (mset r s w m) t) with he | ⟨x0, hx0⟩
  · rw [he]; simp
  obtain ⟨x0, rfl⟩ := ZMod.intCast_surjective x0
  have k0 := key x0 hx0
  obtain ⟨n, hn⟩ : ∃ n, n = m / Int.gcd t m := ⟨_, rfl⟩
  have gd : Int.gcd t m ∣ m := by exact_mod_cast Int.gcd_dvd_right t (m : ℤ)
  have gn : Int.gcd t m * n = m := by rw [hn]; exact Nat.mul_div_cancel' gd
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h0 => NeZero.ne m (by rw [← gn, h0, mul_zero])
  have inj : ((overlap (mset r s w m) t) ×ˢ (range n)).card ≤ (univ : Finset (ZMod m)).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1 + (p.2 : ZMod m) * x0) (fun _ _ => by simp) ?_
    rintro ⟨x, j⟩ hx ⟨x', j'⟩ hx' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hx' e
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨x', rfl⟩ := ZMod.intCast_surjective x'
    have cj : ∀ x : ℤ, (x : ZMod m) ∈ overlap (mset r s w m) t → ∀ j : ℕ,
        (s ^ t)⁻¹ * r ^ (x + j * x0) * s ^ t = r ^ (x + j * x0 - (1 + j) * t) := by
      intro x hx j
      have h1 := conj_zpow (a := (s ^ t)⁻¹) (b := r ^ x0) (i := (j : ℤ))
      rw [inv_inv, k0, ← zpow_mul, ← zpow_mul] at h1
      have h2 : (s ^ t)⁻¹ * r ^ (x + j * x0) * s ^ t =
          ((s ^ t)⁻¹ * r ^ x * s ^ t) * ((s ^ t)⁻¹ * r ^ (x0 * j) * s ^ t) := by
        rw [zpow_add, mul_comm (j : ℤ)]; group
      rw [h2, ← h1, key x hx, ← zpow_add]; congr 1; ring
    have e1 : r ^ (x + j * x0) = r ^ (x' + j' * x0) := (zpow_eq_iff hm).2 (by push_cast; exact e)
    have e2 := cj x hx.1 j
    rw [e1, cj x' hx'.1 j', zpow_sub, zpow_sub, e1, mul_right_inj, inv_inj] at e2
    have e3 : r ^ (((j' : ℤ) - j) * t) = 1 := by
      have : ((j' : ℤ) - j) * t = (1 + j') * t - (1 + j) * t := by ring
      rw [this, zpow_sub, e2, mul_inv_cancel]
    have e4 : j' = j := by
      have h1 : r ^ (((j' : ℤ) - j) * Int.gcd t m) = 1 := by
        obtain ⟨k, hk⟩ := bez (r := r) (m := m) hm (e := t) (dvd_refl _)
        rw [mul_comm, zpow_mul, hk, ← zpow_mul, show t * k * ((j' : ℤ) - j) = (j' - j) * t * k by ring,
          zpow_mul, e3, one_zpow]
      rw [zpow_one_iff hm] at h1
      have h1 : (Int.gcd t m : ℤ) * n ∣ Int.gcd t m * ((j' : ℤ) - j) := by
        have e : (Int.gcd t m : ℤ) * n = m := by exact_mod_cast gn
        rw [e, mul_comm]; exact h1
      have g0 : (Int.gcd t m : ℤ) ≠ 0 := by
        intro h0; exact NeZero.ne m (by rw [← gn]; simp [Int.natCast_eq_zero.1 h0])
      have h2 := Int.dvd_of_mul_dvd_mul_left g0 h1
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
      omega
    subst e4
    simpa using e
  rw [card_product, card_range, card_univ, ZMod.card] at inj
  exact le_of_mul_le_mul_right (inj.trans gn.ge) n0

/-- Few mixed values. -/
theorem mixed_count (hodd : Odd m) :
    (mset r s w m).card ^ 5 ≤ 16 * m ^ 2 * m.divisors.card * (m * ∑ g ∈ m.divisors, g) := by
  choose! Y hY using fun (x : ZMod m) (hx : x ∈ mset r s w m) => (mem_filter.1 hx).2
  -- integer form
  have hY' : ∀ x : ZMod m, x ∈ mset r s w m → ∀ X : ℤ, x = (X : ZMod m) →
      r ^ X * s ^ X * (r ^ Y x * w) = 1 := by
    intro x hx X e
    have h : r ^ (x.val : ℤ) = r ^ X := (zpow_eq_iff hm).2 (by rw [← e]; simp)
    exact (H.mx_congr h _).1 (hY x hx)
  let φ : ZMod m → ZMod m → ZMod m := fun x d => ((Y x - Y (x + d) : ℤ) : ZMod m)
  let g : ZMod m → ℕ := fun d => if h : (overlap (mset r s w m) d).Nonempty then
    Nat.gcd (φ h.choose d).val m else m
  -- independence of `x`
  have ind : ∀ d x x', x ∈ overlap (mset r s w m) d → x' ∈ overlap (mset r s w m) d →
      Nat.gcd (φ x d).val m ∣ Nat.gcd (φ x' d).val m := by
    intro d x x' hx hx'
    rw [mem_shift] at hx hx'
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨X', rfl⟩ := ZMod.intCast_surjective x'
    simp only [φ, gcd_cast]
    have h := H.mixed_order (hY' _ hx.1 X rfl) (hY' _ hx.2 (X + D) (by push_cast; rfl))
      (hY' _ hx'.1 X' rfl) (hY' _ hx'.2 (X' + D) (by push_cast; rfl))
      ((m / Int.gcd (Y (X : ZMod m) - Y ((X : ZMod m) + (D : ZMod m))) m : ℕ) : ℤ)
    have h2 := gcd_dvd_of hm (h.1 (one_of_gcd hm _))
    have h3 : ((Int.gcd (Y (X : ZMod m) - Y ((X : ZMod m) + (D : ZMod m))) m : ℕ) : ℤ) ∣ (m : ℤ) :=
      Int.gcd_dvd_right _ _
    exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h2 h3)
  have ge : ∀ d x, x ∈ overlap (mset r s w m) d → g d = Nat.gcd (φ x d).val m := by
    intro d x hx
    have hne : (overlap (mset r s w m) d).Nonempty := ⟨x, hx⟩
    simp only [g, dite_eq_left hne]
    exact Nat.dvd_antisymm (ind d _ _ hne.choose_spec hx) (ind d _ _ hx hne.choose_spec)
  refine (main_count (mset r s w m) (cset r s m) g ?_ ?_ ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro d
    by_cases h : (overlap (mset r s w m) d).Nonempty
    · simp only [g, dite_eq_left h]; exact Nat.gcd_pos_of_pos_right _ (NeZero.pos m)
    · simp only [g, dite_eq_right h]; exact NeZero.pos m
  · intro d x hx x' hx' hg
    have g1 := ge d x hx
    have g2 := ge d x' hx'
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨X, hX⟩ : ∃ X : ℤ, X = x.val := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X : ℤ, X = x'.val := ⟨_, rfl⟩
    have eX : x = (X : ZMod m) := by rw [hX]; simp
    have eX' : x' = (X' : ZMod m) := by rw [hX']; simp
    rw [← hX, ← hX'] at hg
    rw [mem_shift] at hx hx'
    simp only [φ, gcd_cast] at g1 g2
    obtain ⟨k, hk⟩ := bez (r := r) hm (g1 ▸ hg)
    obtain ⟨l, hl⟩ := bez (r := r) hm (g2 ▸ hg)
    have := H.mixed_comm (hY' _ hx.1 X eX) (hY' _ hx.2 (X + D) (by rw [eX]; push_cast; rfl))
      (hY' _ hx'.1 X' eX') (hY' _ hx'.2 (X' + D) (by rw [eX']; push_cast; rfl)) hk hl
    rw [eX, eX', ← Int.cast_sub, H.mem_cset hm]
    exact this
  · intro x hx
    refine ⟨φ x, fun d d' hd hd' e => ?_, fun d hd => ge d x (mem_shift.2 ⟨hx, hd⟩)⟩
    have e1 : r ^ (Y (x + d) - Y (x + d')) = 1 := by
      have := (zpow_eq_iff (r := r) hm).2 e
      rw [zpow_sub, zpow_sub, mul_right_inj, inv_inj] at this
      rw [zpow_sub, this, mul_inv_cancel]
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨D', rfl⟩ := ZMod.intCast_surjective d'
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    have h := H.inj_y (d := D' - D) (hY' _ hd (X + D) (by push_cast; rfl))
      (hY' _ hd' (X + D + (D' - D)) (by push_cast; ring)) e1
    have h2 : r ^ D' = r ^ D := by rwa [zpow_sub, mul_inv_eq_one] at h
    exact ((zpow_eq_iff hm).1 h2).symm
  · refine le_trans ?_ (sum_gcd_sq (m := m))
    refine (Finset.sum_le_sum fun t ht => ?_).trans (Finset.sum_le_sum_of_subset (subset_univ _))
    exact Nat.pow_le_pow_left (H.card_shift_mset hm hodd ht) 2

/-- If more than `2/3` of the values are pure, then `1` is pure. -/
theorem all_pure (h : 2 * m < 3 * (pset r s u m).card) (z : ℤ) :
    r ^ z * u ^ z * s ^ z = 1 := by
  obtain ⟨x, h0, h1, h2⟩ : ∃ x : ZMod m, x ∈ pset r s u m ∧ x + 1 ∈ pset r s u m ∧
      x + 2 ∈ pset r s u m := by
    by_contra hc
    push Not at hc
    set B := (pset r s u m)ᶜ
    have hB : B.card + (pset r s u m).card = m := by
      have := Finset.card_compl_add_card (pset r s u m)
      rwa [ZMod.card] at this
    have cov : (univ : Finset (ZMod m)) ⊆
        B ∪ (B.image (fun x => x - 1) ∪ B.image (fun x => x - 2)) := by
      intro x _
      by_cases h0 : x ∈ pset r s u m
      · refine mem_union_right _ ?_
        by_cases h1 : x + 1 ∈ pset r s u m
        · exact mem_union_right _ (mem_image.2 ⟨x + 2, mem_compl.2 (hc x h0 h1), by ring⟩)
        · exact mem_union_left _ (mem_image.2 ⟨x + 1, mem_compl.2 h1, by ring⟩)
      · exact mem_union_left _ (mem_compl.2 h0)
    have c1 := card_le_card cov
    rw [card_univ, ZMod.card] at c1
    have c2 := card_union_le B (B.image (fun x => x - 1) ∪ B.image (fun x => x - 2))
    have c3 := card_union_le (B.image (fun x => x - 1)) (B.image (fun x => x - 2))
    have c4 : (B.image (fun x => x - 1)).card ≤ B.card := card_image_le
    have c5 : (B.image (fun x => x - 2)).card ≤ B.card := card_image_le
    omega
  obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
  rw [H.mem_pset hm] at h0
  rw [show (X : ZMod m) + 1 = ((X + 1 : ℤ) : ZMod m) by push_cast; rfl, H.mem_pset hm] at h1
  rw [show (X : ZMod m) + 2 = ((X + 1 + 1 : ℤ) : ZMod m) by push_cast; ring, H.mem_pset hm] at h2
  have c := H.p2 h0 h1 h1 h2
  rw [add_sub_cancel_left] at c
  have := H.coset c.symm h0 h1 (z - X)
  rwa [show X + 1 * (z - X) = z by ring] at this

end Sys

section final
variable {a b c : G} (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1) (h3 : (a * b) ^ 3 = 1)
  (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)

lemma card_range_zmod {m : ℕ} [NeZero m] (p : ℕ → Prop) :
    ((range m).filter p).card = (univ.filter fun x : ZMod m => p x.val).card := by
  refine Finset.card_bij' (fun x _ => (x : ZMod m)) (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, by rwa [ZMod.val_cast_of_lt (mem_range.1 h1)]⟩
  · intro x hx
    exact mem_filter.2 ⟨mem_range.2 (ZMod.val_lt x), (mem_filter.1 hx).2⟩
  · intro x hx; exact ZMod.val_cast_of_lt (mem_range.1 (mem_filter.1 hx).1)
  · intro x _; exact ZMod.natCast_zmod_val x

include a2 b2 c2 h3 hF

/-- If more than `3/4` of the values are pure, then `1` is pure, that is `(ca)³ = 1`. -/
theorem pure_one_of_many (h0 : 0 < orderOf (c * b))
    (h : 3 * orderOf (c * b) < 4 * pureCount a b c) : Pure a b c 1 := by
  have H := sys_of a2 b2 c2 h3 hF
  have : NeZero (orderOf (c * b)) := ⟨h0.ne'⟩
  have e : pureCount a b c = (Sys.pset (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
      ((b * a) * (c * b) * (b * a)⁻¹) (orderOf (c * b))).card := by
    rw [pureCount, card_range_zmod fun x : ℕ => Pure a b c x]
    simp only [Pure, H.pure_iff, Sys.pset]
  exact (H.pure_iff 1).2 (H.all_pure rfl (by rw [← e]; omega) 1)

/-- Many closed 3-chains, `|bc|` odd and large: few mixed values, and a small even pure value. -/
theorem few_mixed_and_even_pure (hodd : Odd (orderOf (c * b))) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    {K : ℕ} (hK : 0 < K) (hm : 10 ^ 24 * (K : ℝ) ^ 4 / ε ^ 20 ≤ orderOf (c * b))
    (h : ε * orderOf (c * b) ≤ pureCount a b c + 3 * mixedCount a b c) :
    6 * (mixedCount a b c : ℝ) < ε * orderOf (c * b) ∧
      ∃ y : ℕ, Even y ∧ 0 < y ∧ K * y ≤ orderOf (c * b) ∧ Pure a b c y := by
  have H := sys_of a2 b2 c2 h3 hF
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  rw [em] at hodd hm h ⊢
  have m0 : 0 < m := hodd.pos
  have : NeZero m := ⟨m0.ne'⟩
  have eP : pureCount a b c = (Sys.pset (c * b) ((b * a)⁻¹ * (c * b) * (b * a))
      ((b * a) * (c * b) * (b * a)⁻¹) m).card := by
    rw [pureCount, em, card_range_zmod fun x : ℕ => Pure a b c x]
    simp only [Pure, H.pure_iff, Sys.pset]
  have eM : mixedCount a b c = (Sys.mset (c * b) ((b * a)⁻¹ * (c * b) * (b * a)) (b * a) m).card := by
    rw [mixedCount, em, card_range_zmod fun x : ℕ => Mixed a b c x]
    simp only [Mixed, MixedWith, H.mixed_iff, Sys.mset]
  -- `q = m^(1/4)`
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 4 = m := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast m0
    refine ⟨Real.sqrt (Real.sqrt m), Real.sqrt_pos.2 (Real.sqrt_pos.2 hmR), ?_⟩
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hmR.le]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have dv : (m.divisors.card : ℝ) ≤ 2 * q ^ 2 :=
    card_divisors_le (by positivity) (by rw [← hq]; ring) m0.ne'
  have sg : ((∑ g ∈ m.divisors, g : ℕ) : ℝ) ≤ m * (4 * q) := sum_divisors_le q0.le hq m0.ne'
  -- `q ≥ 10^6 K / ε^5`
  have big : 10 ^ 6 * K ≤ q * ε ^ 5 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [div_le_iff₀ (by positivity), ← hq] at hm
    calc (10 ^ 6 * (K : ℝ)) ^ 4 = 10 ^ 24 * K ^ 4 := by ring
      _ ≤ _ := hm
      _ = _ := by ring
  have hM : 6 * (mixedCount a b c : ℝ) < ε * m := by
    by_contra hc
    rw [not_lt] at hc
    have h1 := H.mixed_count em hodd
    rw [← eM] at h1
    have h2 : (mixedCount a b c : ℝ) ^ 5 ≤ 16 * m ^ 2 * (2 * q ^ 2) * (m * (m * (4 * q))) := by
      calc (mixedCount a b c : ℝ) ^ 5 ≤ 16 * m ^ 2 * m.divisors.card *
            (m * ((∑ g ∈ m.divisors, g : ℕ) : ℝ)) := by exact_mod_cast h1
        _ ≤ _ := by gcongr
    have h3 : (ε * m) ^ 5 ≤ (6 * (mixedCount a b c : ℝ)) ^ 5 := by gcongr
    have h4 : (q ^ 19) * (q * ε ^ 5) ≤ q ^ 19 * 995328 := by
      calc (q ^ 19) * (q * ε ^ 5) = (ε * q ^ 4) ^ 5 := by ring
        _ ≤ 7776 * (mixedCount a b c : ℝ) ^ 5 := by rw [hq]; refine h3.trans (le_of_eq ?_); ring
        _ ≤ 7776 * (16 * m ^ 2 * (2 * q ^ 2) * (m * (m * (4 * q)))) := by gcongr
        _ = _ := by rw [← hq]; ring
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    linarith
  refine ⟨hM, ?_⟩
  have hP : ε * m ≤ 2 * (pureCount a b c : ℝ) := by linarith
  rcases H.pure_count em (2 * K) with ⟨g, gm, gW, x, hx⟩ | h1
  · -- the even value
    have go : Odd g := Odd.of_dvd_nat hodd gm
    have g0 : 0 < g := go.pos
    have r0 := Int.emod_nonneg x (by exact_mod_cast g0.ne' : (g : ℤ) ≠ 0)
    have r1 := Int.emod_lt_of_pos x (by exact_mod_cast g0 : (0 : ℤ) < g)
    have dv := Int.emod_add_mul_ediv x g
    have val : ∀ j : ℤ, ∀ y : ℕ, (y : ℤ) = x % g + g * j → Pure a b c y := by
      intro j y hy
      refine (H.pure_iff _).2 ?_
      have := hx (j - x / g)
      rwa [show x + g * (j - x / g) = (y : ℤ) by rw [hy]; linarith [mul_sub (g : ℤ) j (x / g)]]
        at this
    have fin : ∀ y : ℕ, y ≤ 2 * g → K * y ≤ m := fun y hy => by
      calc K * y ≤ K * (2 * g) := by gcongr
        _ = g * (2 * K) := by ring
        _ ≤ m := gW.le
    obtain ⟨z, hz⟩ : ∃ z : ℕ, (z : ℤ) = x % g := ⟨_, Int.toNat_of_nonneg r0⟩
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · exact ⟨2 * g, even_two_mul g, by omega, fin _ le_rfl, val 2 _ (by rw [← hz, h0]; push_cast; ring)⟩
    · rcases Nat.even_or_odd z with h2 | h2
      · exact ⟨z, h2, h0, fin _ (by omega), val 0 _ (by rw [hz]; ring)⟩
      · exact ⟨z + g, h2.add_odd go, by omega, fin _ (by omega),
          val 1 _ (by rw [← hz]; push_cast; ring)⟩
  · exfalso
    rw [← eP] at h1
    have h2 : (pureCount a b c : ℝ) ^ 5 ≤ 16 * m ^ 2 * (2 * q ^ 2) * ((2 * K) ^ 2 * m ^ 2) := by
      calc (pureCount a b c : ℝ) ^ 5 ≤ 16 * m ^ 2 * m.divisors.card * ((2 * K) ^ 2 * m ^ 2) := by
            exact_mod_cast h1
        _ ≤ _ := by gcongr
    have h3 : (ε * m) ^ 5 ≤ (2 * (pureCount a b c : ℝ)) ^ 5 := by gcongr
    have h4 : q ^ 18 * (q ^ 2 * ε ^ 5) ≤ q ^ 18 * (4096 * K ^ 2) := by
      calc q ^ 18 * (q ^ 2 * ε ^ 5) = (ε * q ^ 4) ^ 5 := by ring
        _ ≤ 32 * (pureCount a b c : ℝ) ^ 5 := by rw [hq]; refine h3.trans (le_of_eq ?_); ring
        _ ≤ 32 * (16 * m ^ 2 * (2 * q ^ 2) * ((2 * K) ^ 2 * m ^ 2)) := by gcongr
        _ = _ := by rw [← hq]; ring
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    have h6 : (10 ^ 6 * (K : ℝ)) ^ 2 ≤ (q * ε ^ 5) ^ 2 := by gcongr
    have h7 : (q * ε ^ 5) ^ 2 ≤ q ^ 2 * ε ^ 5 := by
      have : ε ^ 5 ≤ 1 := pow_le_one₀ ε0.le ε1
      calc (q * ε ^ 5) ^ 2 = q ^ 2 * ε ^ 5 * ε ^ 5 := by ring
        _ ≤ q ^ 2 * ε ^ 5 * 1 := by gcongr
        _ = _ := mul_one _
    have h8 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK1
    nlinarith

/-- The same from the failure of `ColCommon`, for `L ≥ ε|bc|`, with `M ≤ |bc|/20`. -/
theorem even_pure_of_not_colCommon (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hodd : Odd (orderOf (c * b))) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 3 / 10) {K : ℕ} (hK : 0 < K)
    (hm : 10 ^ 24 * (K : ℝ) ^ 4 / ε ^ 20 ≤ orderOf (c * b)) {L : ℕ}
    (hL : ε * orderOf (c * b) ≤ L + 1) (h : ¬ ColCommon a (Subgroup.closure {b, c}) L) :
    20 * mixedCount a b c ≤ orderOf (c * b) ∧
      L < pureCount a b c + 3 * mixedCount a b c ∧
      ∃ y : ℕ, Even y ∧ 0 < y ∧ K * y ≤ orderOf (c * b) ∧ Pure a b c y := by
  have h1 := lt_of_not_colCommon a2 b2 c2 h3 rfl hF χ xa xb xc hodd.pos h
  have h2 : (L : ℝ) + 1 ≤ pureCount a b c + 3 * mixedCount a b c := by exact_mod_cast h1
  obtain ⟨h4, h5⟩ := few_mixed_and_even_pure a2 b2 c2 h3 hF hodd ε0 (by linarith) hK hm
    (hL.trans h2)
  refine ⟨?_, h1, h5⟩
  have h6 : ε * orderOf (c * b) ≤ 3 / 10 * orderOf (c * b) := by gcongr
  have h7 : 20 * (mixedCount a b c : ℝ) ≤ orderOf (c * b) := by linarith
  exact_mod_cast h7

end final
end Dense
