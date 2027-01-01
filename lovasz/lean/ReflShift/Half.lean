import ReflShift.Alg

/-! The half period. Let `g` be a period of the solutions `E` of `(sᵉx)³ = 1`, `s^g ≠ 1`. The `j` for which `sʲ` commutes with
`xs^gx` are the multiples of an even number `2h`, and `E` consists of odd multiples of `h`. -/

namespace ReflShift

open ReflDense (Sol conj_pow)

section
variable {G : Type*} [Group G] {s x : G}

/-- **The half period.** -/
theorem exists_half (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) {g n : ℤ} (hn : Sol s x n)
    (hp : Per s x g) (h1 : s ^ g ≠ 1) : ∃ h : ℕ, 0 < h ∧ (2 * h : ℤ) ∣ g ∧ (∀ e, Sol s x e → ∃ i, e = h * (2 * i + 1)) ∧
      ∀ j : ℤ, Commute (s ^ j) ((x * s * x) ^ g) ↔ (2 * h : ℤ) ∣ j := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have hc := hp.commute hx hn
  have cz : ∀ z : ℤ, x * (x * s * x) ^ z * x = s ^ z := fun z => by
    rw [← conj_pow hx]; simp only [← mul_assoc]; rw [hx, one_mul, mul_assoc, hx, mul_one]
  let A : AddSubgroup ℤ :=
    { carrier := {j | Commute (s ^ j) ((x * s * x) ^ g)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change Commute (s ^ (a + b)) _
        rw [zpow_add]; exact Commute.mul_left ha hb
      neg_mem' := fun {a} ha => by
        change Commute (s ^ (-a)) _
        rw [zpow_neg]; exact Commute.inv_left ha }
  obtain ⟨y, hy⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).1 (AddSubgroup.isAddCyclic A)
  have key : ∀ j : ℤ, Commute (s ^ j) ((x * s * x) ^ g) ↔ (y.natAbs : ℤ) ∣ j := fun j => by
    have : Commute (s ^ j) ((x * s * x) ^ g) ↔ j ∈ A := Iff.rfl
    rw [this, ← hy, AddSubgroup.mem_zmultiples_iff, Int.natAbs_dvd]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have y0 : y.natAbs ≠ 0 := fun h => by
    have := (key g).1 hc
    rw [h, Nat.cast_zero, zero_dvd_iff] at this
    exact h1 (by rw [this, zpow_zero])
  -- a solution `e`: `2e` is in the group, `e` is not
  have sol : ∀ e, Sol s x e → (y.natAbs : ℤ) ∣ 2 * e ∧ ¬ (y.natAbs : ℤ) ∣ e := by
    intro e he
    have sh : s ^ e * (x * s * x) ^ g * (s ^ e)⁻¹ = (s ^ g)⁻¹ * ((x * s * x) ^ g)⁻¹ := by
      have h2 := congrArg (fun w => x * w * x) ((he.neg hx).shift hx (d := g) (hp _ (he.neg hx)))
      have h3 : x * (((x * s * x) ^ (-e))⁻¹ * s ^ g * (x * s * x) ^ (-e)) * x =
          x * (x * s * x) ^ e * x * (x * s ^ g * x) * (x * (x * s * x) ^ (-e) * x) := by
        rw [zpow_neg, inv_inv]
        calc _ = x * (x * s * x) ^ e * 1 * s ^ g * 1 * ((x * s * x) ^ e)⁻¹ * x := by group
          _ = _ := by rw [← hx]; group
      have h4 : x * ((s ^ g)⁻¹ * ((x * s * x) ^ g)⁻¹) * x = (x * s ^ g * x)⁻¹ * (x * (x * s * x) ^ g * x)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, ix]
        calc _ = x * (s ^ g)⁻¹ * 1 * ((x * s * x) ^ g)⁻¹ * x := by group
          _ = _ := by rw [← hx]; group
      rw [h3, h4, cz, cz, cz, conj_pow hx, zpow_neg] at h2
      rw [h2, ← mul_inv_rev, ← mul_inv_rev, hc.eq]
    constructor
    · rw [← key, two_mul, zpow_add]
      generalize (x * s * x) ^ g = V at *
      have ce : Commute (s ^ e) (s ^ g) := (Commute.refl s).zpow_zpow e g
      have : s ^ e * (s ^ e * V * (s ^ e)⁻¹) * (s ^ e)⁻¹ = V := by
        rw [sh]
        calc _ = (s ^ e * (s ^ g)⁻¹ * (s ^ e)⁻¹) * (s ^ e * V * (s ^ e)⁻¹)⁻¹ := by group
          _ = _ := by rw [sh, ce.inv_right.eq, mul_inv_cancel_right, mul_inv_rev, inv_inv, inv_inv, hc.symm.eq, inv_mul_cancel_left]
      calc s ^ e * s ^ e * V = s ^ e * (s ^ e * V * (s ^ e)⁻¹) * (s ^ e)⁻¹ * (s ^ e * s ^ e) := by group
        _ = _ := by rw [this]
    · rw [← key]
      intro c
      rw [c.eq, mul_inv_cancel_right] at sh
      have e2 : (x * s * x) ^ g * (x * s * x) ^ g = (s ^ g)⁻¹ := by
        nth_rewrite 1 [sh]; rw [inv_mul_cancel_right]
      have h4 : x * s ^ (g + g) * x = s ^ (-g) := by rw [conj_pow hx, zpow_add, e2, zpow_neg]
      have h5 := hr _ _ h4
      rw [h5, mul_one, hx, zpow_neg] at h4
      exact h1 (inv_eq_one.1 h4.symm)
  -- it is even
  obtain ⟨h, hh⟩ : 2 ∣ y.natAbs := by
    by_contra h2
    obtain ⟨a1, a2⟩ := sol n hn
    have co : IsCoprime (y.natAbs : ℤ) 2 := by
      exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 fun h => h2 h.two_dvd))
    exact a2 (co.dvd_of_dvd_mul_left a1)
  rw [hh] at key sol y0
  push_cast at key sol
  refine ⟨h, by omega, (key g).1 hc, fun e he => ?_, key⟩
  obtain ⟨⟨i, hi⟩, a2⟩ := sol e he
  have e1 : e = h * i := by linarith
  rcases Int.even_or_odd' i with ⟨j, hj | hj⟩
  · exact absurd ⟨j, by rw [e1, hj]; ring⟩ a2
  · exact ⟨j, by rw [e1, hj]⟩

end
end ReflShift
