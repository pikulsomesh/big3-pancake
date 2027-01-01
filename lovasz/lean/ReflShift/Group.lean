import ReflShift.Half
import ReflFinal.Main

/-! The least period of the solutions for the group: `D = ⟨b, c⟩`, `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of
rotations. `Prog a b c K₀ g` says that `x = (cb)^g` commutes with `axa` and `(xba)³ = 1`, both modulo `K₀`. -/

namespace ReflShift

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon Pure)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- `x = (cb)^g` commutes with `axa`, and `(xba)³ = 1`, modulo `K₀`. -/
def Prog {G : Type u} [Group G] (a b c : G) (K₀ : Subgroup G) (g : ℕ) : Prop :=
  a * (c * b) ^ g * a * (c * b) ^ g * (a * (c * b) ^ g * a)⁻¹ * ((c * b) ^ g)⁻¹ ∈ K₀ ∧ ((c * b) ^ g * (b * a)) ^ 3 ∈ K₀

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- Commuting conjugates by `a` and by `ar`. -/
lemma com_iff (H : Pts a b c D) (E : EvenRefl.Fl a b c D χ r n) (d : ℤ) :
    Commute ((c * b) ^ d) ((a * r * (c * b) * (a * r)) ^ d) ↔ Commute ((c * b) ^ d) (a * (c * b) ^ d * a) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  rw [← ReflDense.conj_pow (E.xx H), E.conj_a H]
  have : a * (c * b) ^ (-d) * a = (a * (c * b) ^ d * a)⁻¹ := by
    rw [zpow_neg, mul_inv_rev, mul_inv_rev, ia, mul_assoc]
  rw [this, Commute.inv_right_iff]

/-- `n` and `-n` are solutions. -/
lemma sol_n (H : Pts a b c D) (E : EvenRefl.Fl a b c D χ r n) : Sol (c * b) (a * r) (-n) ∧ Sol (c * b) (a * r) n := by
  have := EvenFull.sol_pure H E (EvenFull.pure_zero H E)
  rw [zero_sub] at this
  exact ⟨this, by have := this.neg (E.xx H); rwa [neg_neg] at this⟩

/-- **A period** is a `d` such that `x = (cb)ᵈ` commutes with `axa` and `(xba)³ = 1`. -/
theorem per_iff (H : Pts a b c D) (E : EvenRefl.Fl a b c D χ r n) (d : ℤ) :
    Per (c * b) (a * r) d ↔ Commute ((c * b) ^ d) (a * (c * b) ^ d * a) ∧ Pure a b c d := by
  have xx := E.xx H
  obtain ⟨n1, n2⟩ := sol_n H E
  constructor
  · intro h
    refine ⟨(com_iff H E d).1 (h.commute xx n2), ?_⟩
    have := ReflFinal.pure_sol H E _ (h _ n1)
    rwa [neg_add_cancel_comm] at this
  · rintro ⟨h1, h2⟩ f hf
    refine shift_all xx n1 ?_ ((com_iff H E d).2 h1) hf
    have := EvenFull.sol_pure H E h2
    rwa [show d - (n : ℤ) = -n + d by ring] at this

/-- **The least period and the common neighbours**, for `K₀ = 1`. -/
theorem exists_least [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : EvenRefl.Fl a b c D χ r n) : ∃ g : ℕ, 0 < g ∧ g ∣ orderOf (c * b) ∧
      (∀ d : ℤ, Per (c * b) (a * r) d ↔ (g : ℤ) ∣ d) ∧
      ColCommon a D (2 ^ kinds g * (orderOf (c * b) / g)) := by
  have xx := E.xx H
  have hne : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  obtain ⟨g, g0, gm, hg⟩ := exists_period xx (orderOf_pos (c * b)).ne' (pow_orderOf_eq_one (c * b))
  refine ⟨g, g0, gm, hg, ReflLift.col_mono (EvenFull.col_sol H xa xb xc E) ?_⟩
  have := card_sol xx (orderOf_pos (c * b)).ne' (pow_orderOf_eq_one (c * b)) (sol_n H E).2 g0 gm hg
    ((solZ (c * b) (a * r) (orderOf (c * b))).image ZMod.val) fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
  rwa [Finset.card_image_of_injective _ (ZMod.val_injective _)] at this

/-- **Solutions are odd multiples of the half period** `h`: at most `m/(2h)` common neighbours. -/
theorem exists_half_group [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : EvenRefl.Fl a b c D χ r n) {g : ℕ} (gm : g ∣ orderOf (c * b)) (hg : Per (c * b) (a * r) g)
    (h1 : (c * b) ^ g ≠ 1) :
    ∃ h : ℕ, 0 < h ∧ 2 * h ∣ g ∧ (∃ i : ℤ, (n : ℤ) = h * (2 * i + 1)) ∧
      (∀ e, Sol (c * b) (a * r) e → ∃ i, e = h * (2 * i + 1)) ∧
      (∀ j : ℤ, Commute ((c * b) ^ j) (a * (c * b) ^ g * a) ↔ (2 * h : ℤ) ∣ j) ∧
      ColCommon a D (orderOf (c * b) / (2 * h)) := by
  have xx := E.xx H
  have hne : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  obtain ⟨h, h0, hd, hs, hc⟩ := exists_half xx (EvenFull.free_rel H xa xb xc E) (sol_n H E).2 hg
    (by rwa [zpow_natCast])
  have hd' : 2 * h ∣ g := by exact_mod_cast hd
  refine ⟨h, h0, hd', hs _ (sol_n H E).2, hs, fun j => ?_, ReflLift.col_mono (EvenFull.col_sol H xa xb xc E) ?_⟩
  · rw [← hc j, ← ReflDense.conj_pow xx, E.conj_a H]
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    have : a * (c * b) ^ (-(g : ℤ)) * a = (a * (c * b) ^ g * a)⁻¹ := by
      rw [zpow_neg, zpow_natCast, mul_inv_rev, mul_inv_rev, ia, mul_assoc]
    rw [this, Commute.inv_right_iff]
  · rw [← Finset.card_range (orderOf (c * b) / (2 * h))]
    refine Finset.card_le_card_of_injOn (fun z => z.val / (2 * h)) (fun z _ => ?_) fun z hz z' hz' h3 => ?_
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.div_lt_div_of_lt_of_dvd (hd'.trans gm) (ZMod.val_lt z)))
    · obtain ⟨i, hi⟩ := hs _ (Finset.mem_filter.1 hz).2
      obtain ⟨i', hi'⟩ := hs _ (Finset.mem_filter.1 hz').2
      have key : ∀ (y : ℕ) (i : ℤ), (y : ℤ) = h * (2 * i + 1) → ((y / (2 * h) : ℕ) : ℤ) = i := fun y i hy => by
        rw [Int.natCast_div, hy]
        rw [show (h : ℤ) * (2 * i + 1) = h + ((2 * h : ℕ) : ℤ) * i by push_cast; ring,
          Int.add_mul_ediv_left _ _ (by push_cast; positivity), Int.ediv_eq_zero_of_lt (by omega) (by push_cast; omega),
          zero_add]
      have a1 := key _ _ hi
      have a2 := key _ _ hi'
      have h3 : z.val / (2 * h) = z'.val / (2 * h) := h3
      rw [h3] at a1
      refine ZMod.val_injective _ ?_
      have : (z.val : ℤ) = z'.val := by rw [hi, hi', ← a1, ← a2]
      exact_mod_cast this

end

end ReflShift
