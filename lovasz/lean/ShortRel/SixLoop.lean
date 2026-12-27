import ShortRel.SixWords

/-! The six points of the walk `(cabaca)²` in the quotient by `(abac)⁴`, if a point there has at least
six neighbours (`lovasz/SIX_POINTS.md`, sections 2 and 3). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected

universe u

variable {H : Type u} [Group H] {a b c : H}

/-- If `a (bc)ᵏ a ∈ ⟨b, c⟩` then a point has at most `k` neighbours. -/
lemma few_nbrs (I : Invs a b c) (hr : b * c * b * c * b * a = a * (b * c * b * c * b)) {k : ℕ}
    (hk : 0 < k) (h : a * (b * c) ^ k * a ∈ Subgroup.closure {b, c}) :
    (nbrs a (Subgroup.closure {b, c})).ncard ≤ k := by
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have hrD : b * c * b * c * b ∈ D := by
    have := D.mul_mem hbD hcD
    exact D.mul_mem (D.mul_mem (D.mul_mem this hbD) hcD) hbD
  have rot : ∀ e : ℤ, ∃ i < k, (((b * c) ^ e * a : H) : H ⧸ D) = ((b * c) ^ i * a : H) := by
    intro e
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    refine ⟨(e % k).toNat, by have := Int.emod_lt_of_pos e hk'; omega, ?_⟩
    have h1 : ((e % k).toNat : ℤ) = e % k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')
    rw [eq_comm, QuotientGroup.eq]
    have h2 : ((b * c) ^ (e % k).toNat * a)⁻¹ * ((b * c) ^ e * a) = (a * (b * c) ^ k * a) ^ (e / k) := by
      have e1 : (b * c) ^ e = (b * c) ^ (e % k).toNat * ((b * c) ^ k) ^ (e / k) := by
        rw [← zpow_natCast, ← zpow_natCast (b * c) k, ← zpow_mul, ← zpow_add, h1,
          Int.emod_add_mul_ediv]
      have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
      have e2 : a * (b * c) ^ k * a = a * (b * c) ^ k * a⁻¹ := by rw [ia]
      rw [e1, e2, conj_zpow, ia, mul_inv_rev, ia]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [h2]; exact D.zpow_mem h _
  have hsub : nbrs a D ⊆ (fun i : ℕ => (((b * c) ^ i * a : H) : H ⧸ D)) '' (Finset.range k : Set ℕ) := by
    rintro _ ⟨x, hx, rfl⟩
    have key : ∃ e : ℤ, ((x * a : H) : H ⧸ D) = ((b * c) ^ e * a : H) := by
      obtain ⟨e, rfl | rfl⟩ := (mem_dihedral I.b2 I.c2).1 hx
      · exact ⟨e, rfl⟩
      · refine ⟨e - 3, ?_⟩
        have e1 : (b * c) ^ e * c = (b * c) ^ (e - 3) * (b * c * b * c * b) := by
          have h3 : (b * c) ^ (3 : ℤ) = b * c * b * c * b * c := by
            rw [zpow_ofNat]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          have h4 : b * c * b * c * b = (b * c) ^ (3 : ℤ) * c := by
            rw [h3, mul_assoc _ c c, I.c2, mul_one]
          rw [h4, ← mul_assoc, ← zpow_add, sub_add_cancel]
        rw [e1, mul_assoc, hr, ← mul_assoc]
        exact QuotientGroup.mk_mul_of_mem _ hrD
    obtain ⟨e, he⟩ := key
    obtain ⟨i, hi, h1⟩ := rot e
    exact ⟨i, by simpa using hi, by rw [he, h1]⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
  rw [Set.ncard_coe_finset, Finset.card_range]

/-- `(ac)³` is not in `⟨b, c⟩`. -/
lemma not_three {χ : H →* ℤˣ} (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) : a * c * a * c * a ∉ Subgroup.closure {b, c} := by
  intro h
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  set w := a * c * a * c * a * c with hw
  have hwD : w ∈ D := D.mul_mem h hcD
  have hwr : w ∈ Subgroup.zpowers (b * c) := by
    rw [← even_dihedral P.I.b2 P.I.c2 P.xb P.xc]
    refine ⟨hwD, ?_⟩
    change χ w = 1
    simp [hw, P.xa, P.xc]
  have wa : a * w = w⁻¹ * a := by
    simp only [hw, mul_inv_rev, R.ia, R.ic, mul_assoc, R.aa, R.a2, mul_one]
  have wc : c * w = w⁻¹ * c := by
    simp only [hw, mul_inv_rev, R.ia, R.ic, mul_assoc]
  have wbc : (b * c) * w⁻¹ = w⁻¹ * (b * c) := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hwr
    rw [← hi, ← zpow_neg]; exact ((Commute.refl (b * c)).zpow_right _).eq
  have wb : b * w = w⁻¹ * b := by
    calc b * w = b * c * (c * w) := by simp only [mul_assoc, R.cc]
      _ = w⁻¹ * b := by rw [wc, ← mul_assoc, wbc]; simp only [mul_assoc, R.c2, mul_one]
  have hn : (Subgroup.zpowers w).Normal := by
    have key : ∀ y : H, y⁻¹ = y → y * w = w⁻¹ * y → ∀ n ∈ Subgroup.zpowers w,
        y * n * y⁻¹ ∈ Subgroup.zpowers w := by
      rintro y hy h _ ⟨i, rfl⟩
      have : y * w ^ i * y⁻¹ = (w⁻¹) ^ i := by
        rw [← conj_zpow, h, mul_inv_cancel_right]
      change y * w ^ i * y⁻¹ ∈ _
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers w)) i
    constructor
    intro n hn g
    have st : ∀ x y : H, y⁻¹ = y → y * w = w⁻¹ * y → x * n * x⁻¹ ∈ Subgroup.zpowers w →
        y * x * n * (y * x)⁻¹ ∈ Subgroup.zpowers w := by
      intro x y hy h hx
      have := key y hy h _ hx
      rwa [show y * (x * n * x⁻¹) * y⁻¹ = y * x * n * (y * x)⁻¹ by group] at this
    exact P.left_ind (fun g => g * n * g⁻¹ ∈ Subgroup.zpowers w) (by simpa using hn)
      (fun x => st x a R.ia wa) (fun x => st x b R.ib wb) (fun x => st x c R.ic wc) g
  let π := QuotientGroup.mk' (Subgroup.zpowers w)
  have R' : Rel (π a) (π b) (π c) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← map_mul]
    · rw [R.a2, map_one]
    · rw [R.b2, map_one]
    · rw [R.c2, map_one]
    · rw [R.braid]
    · rw [R.sa]
    · rw [R.sb]
  have h1 : π w = 1 := (QuotientGroup.eq_one_iff w).2 (Subgroup.mem_zpowers w)
  have h2 := R'.eq_of_three (by simp only [← map_mul]; exact h1)
  have h3 : a⁻¹ * b ∈ Subgroup.zpowers w := QuotientGroup.eq.1 h2
  have h4 := (Subgroup.zpowers_le.2 hwD) h3
  rw [R.ia] at h4
  exact haD ((D.mul_mem_cancel_right hbD).1 h4)

/-- What we use about the six points. -/
structure SixPts (a b c : H) : Prop where
  rot : ∀ k : ℕ, 0 < k → k < 6 → a * (b * c) ^ k * a ∉ Subgroup.closure {b, c}
  dist : ∀ k < 6, ∀ l < 6,
    (start a (six b c) k)⁻¹ * start a (six b c) l ∈ Subgroup.closure {b, c} → k = l
  third : ∀ k < 6, (start a (six b c) k)⁻¹ * (b * c * b * c * a) ∉ Subgroup.closure {b, c}

theorem six_pts {χ : H →* ℤˣ} (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) (hd : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    SixPts a b c := by
  have hr := comm_r P.I R.braid R.sb
  have rot : ∀ k : ℕ, 0 < k → k < 6 → a * (b * c) ^ k * a ∉ Subgroup.closure {b, c} :=
    fun k h1 h2 h => by have := few_nbrs P.I hr h1 h; omega
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have hrD : b * c * b * c * b ∈ D :=
    D.mul_mem (D.mul_mem (D.mul_mem (D.mul_mem hbD hcD) hbD) hcD) hbD
  have hra : ∀ x, b * (c * (b * (c * (b * (a * x))))) = a * (b * (c * (b * (c * (b * x))))) :=
    fun x => by simpa only [mul_assoc] using congrArg (· * x) hr
  have h2 : a * c * a ∉ D := fun h => by
    refine rot 3 (by omega) (by omega) ?_
    have := D.mul_mem hrD h
    have e : b * c * b * c * b * (a * c * a) = a * (b * c) ^ 3 * a := by
      simp only [mul_assoc, hra, pow_succ, pow_zero, one_mul]
    rwa [e] at this
  have dist := R.distinct hbD hcD haD h2 (not_three P R haD)
  refine ⟨rot, dist, fun k hk h => ?_⟩
  have sa' : ∀ x, c * (a * (b * (a * (c * (a * x))))) = a * (c * (a * (b * (a * (c * x))))) :=
    fun x => by simpa only [mul_assoc] using congrArg (· * x) R.sa
  have tail : a * (b * (c * (b * (c * (a * b))))) = b * (c * (b * (c * a))) := by
    have h1 := hra (b * (a * b))
    have h3 : a * (b * (a * b)) = b * a := by
      have := R.br b
      rw [this, R.b2, mul_one]
    rw [h3] at h1
    simp only [R.bb] at h1
    exact h1.symm
  have hP : ∀ k, start a (six b c) (k + 1) = start a (six b c) k * six b c k * a := fun _ => rfl
  have p0 : start a (six b c) 0 = 1 := rfl
  have p1 : start a (six b c) 1 = c * a := by simp [hP, p0, six]
  have p2 : start a (six b c) 2 = c * a * b * a := by rw [hP, p1]; simp [six]
  have p3 : start a (six b c) 3 = c * a * b * a * c * a := by rw [hP, p2]; simp [six]
  have p4 : start a (six b c) 4 = c * a * b * a * c * a * c * a := by rw [hP, p3]; simp [six]
  have p5 : start a (six b c) 5 = c * a * b * a * c * a * c * a * b * a := by
    rw [hP, p4]; simp [six]
  have fin : ∀ x l r y : H, x ∈ D → l ∈ D → r ∈ D → l * x * r = y → y ∈ D :=
    fun x l r y hx hl hr e => e ▸ D.mul_mem (D.mul_mem hl hx) hr
  have bcm := D.mul_mem hbD hcD
  have o := D.one_mem
  interval_cases k
  · -- `D`
    rw [p0] at h
    refine haD (fin _ (b * c * b * c)⁻¹ 1 _ h (D.inv_mem (D.mul_mem (D.mul_mem bcm hbD) hcD)) o ?_)
    group
  · -- `caD`
    rw [p1] at h
    refine rot 5 (by omega) (by omega) (fin _ (b * c * b * c * b) 1 _ h hrD o ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev, R.ia, R.ic, hra, mul_one]
  · rw [p2] at h
    refine rot 3 (by omega) (by omega) (fin _ b 1 _ h hbD o ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, mul_one, R.br,
      R.bb]
  · have e : c * a * b * a * c * a = a * c * a * b * a * c := by
      simpa only [mul_assoc] using R.sa
    rw [p3, e] at h
    refine rot 3 (by omega) (by omega) (fin _ (b * c) b _ h bcm hbD ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.cc, tail]
    simp only [R.br, R.bb]
  · have e : c * a * b * a * c * a * c * a = a * c * a * b := by
      simp only [mul_assoc, sa', R.cc, R.a2, mul_one]
    rw [p4, e] at h
    refine rot 5 (by omega) (by omega) (fin _ (b * c * b * c * b * b) b _ h (D.mul_mem hrD hbD) hbD ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.bb, tail, hra]
  · have e : c * a * b * a * c * a * c * a * b * a = a * c := by
      simp only [mul_assoc, sa', R.cc, R.aa, R.bb, R.a2, mul_one]
    rw [p5, e] at h
    refine haD (fin _ (c * (b * c * b * c))⁻¹ b _ h
      (D.inv_mem (D.mul_mem hcD (D.mul_mem (D.mul_mem bcm hbD) hcD))) hbD ?_)
    simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, tail, R.cc, R.bb]

end ShortRel
