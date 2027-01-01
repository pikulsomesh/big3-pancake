import ThreeLift.Pull
import ThreeLift.Circle
import ReflEvenCore.Quot

/-! Going around a point of the quotient once multiplies a function by `k` or `k⁻¹` (`THREE_ORDERS.md`,
section 7). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes)
open ReflMap (Ch bagC)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {K₀ : Subgroup G}
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H I xa xb xc

/-- A normal subgroup of `⟨bc⟩` is centralised by the even elements and inverted by the odd ones. -/
lemma conj_sign [Finite G] [hN : K₀.Normal] (hK : K₀ ≤ Subgroup.zpowers (b * c)) (x : G) :
    (χ x = 1 → ∀ k ∈ K₀, x * k = k * x) ∧ (χ x = -1 → ∀ k ∈ K₀, x * k = k⁻¹ * x) := by
  have hb : ∀ k ∈ K₀, b * k = k⁻¹ * b := fun k hk => by
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hK hk)
    have := CoreWalk.conj_b (n := j) I
    calc b * (b * c) ^ j = b * (b * c) ^ j * b * b := by rw [mul_assoc _ b b, H.b2, mul_one]
      _ = _ := by rw [this]
  have hc : ∀ k ∈ K₀, c * k = k⁻¹ * c := fun k hk => by
    obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hK hk)
    have := CoreWalk.conj_c (n := j) I
    calc c * (b * c) ^ j = c * (b * c) ^ j * c * c := by rw [mul_assoc _ c c, H.c2, mul_one]
      _ = _ := by rw [this]
  have ha : ∀ k ∈ K₀, a * k = k⁻¹ * a := fun k hk => by
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
    have e : b * a * b * a * b = a := by
      rw [show b * a * b * a * b = b * (a * b * a) * b by simp only [mul_assoc], H.braid,
        show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], H.b2, one_mul, mul_one]
    have hm : a * b * k * b * a ∈ K₀ := by
      have := hN.conj_mem k hk (a * b)
      rwa [mul_inv_rev, ia, ib, ← mul_assoc] at this
    have h1 : b * (a * b * k * b * a) * b = (a * b * k * b * a)⁻¹ := by rw [hb _ hm, mul_assoc, H.b2, mul_one]
    have h2 : a * k * a = k⁻¹ := by
      calc a * k * a = (b * a * b * a * b) * k * (b * a * b * a * b) := by rw [e]
        _ = b * a * (b * (a * b * k * b * a) * b) * a * b := by simp only [mul_assoc]
        _ = b * (a * a) * b * k⁻¹ * b * (a * a) * b := by
          rw [h1]; simp only [mul_inv_rev, ia, ib, mul_assoc]
        _ = k⁻¹ := by rw [H.a2, mul_one, mul_one, H.b2, one_mul, mul_assoc, H.b2, mul_one]
    rw [← h2, mul_assoc, H.a2, mul_one]
  have hs : ∀ s ∈ ({a, b, c} : Set G), (∀ k ∈ K₀, s * k = k⁻¹ * s) ∧ χ s = -1 ∧ s⁻¹ = s := by
    rintro s (rfl | rfl | rfl)
    exacts [⟨ha, xa, inv_eq_of_mul_eq_one_left H.a2⟩, ⟨hb, xb, inv_eq_of_mul_eq_one_left H.b2⟩,
      ⟨hc, xc, inv_eq_of_mul_eq_one_left H.c2⟩]
  have key : (χ x = 1 ∧ ∀ k ∈ K₀, x * k = k * x) ∨ (χ x = -1 ∧ ∀ k ∈ K₀, x * k = k⁻¹ * x) := by
    have step : ∀ x s, s ∈ ({a, b, c} : Set G) →
        ((χ x = 1 ∧ ∀ k ∈ K₀, x * k = k * x) ∨ (χ x = -1 ∧ ∀ k ∈ K₀, x * k = k⁻¹ * x)) →
        ((χ (x * s) = 1 ∧ ∀ k ∈ K₀, x * s * k = k * (x * s)) ∨
          (χ (x * s) = -1 ∧ ∀ k ∈ K₀, x * s * k = k⁻¹ * (x * s))) := by
      rintro x s hs' (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨k1, k2, -⟩ := hs s hs'
        right
        refine ⟨by rw [map_mul, h1, k2, one_mul], fun k hk => ?_⟩
        rw [mul_assoc, k1 k hk, ← mul_assoc, h2 _ (K₀.inv_mem hk), mul_assoc]
      · obtain ⟨k1, k2, -⟩ := hs s hs'
        left
        refine ⟨by rw [map_mul, h1, k2]; decide, fun k hk => ?_⟩
        rw [mul_assoc, k1 k hk, ← mul_assoc, h2 _ (K₀.inv_mem hk), inv_inv, mul_assoc]
    have hx : x ∈ Subgroup.closure {a, b, c} := by rw [H.gen]; trivial
    induction hx using Subgroup.closure_induction_right with
    | one => exact Or.inl ⟨map_one χ, fun k _ => by rw [one_mul, mul_one]⟩
    | mul_right y _ s hs' ih => exact step y s hs' ih
    | mul_inv_cancel y _ s hs' ih => rw [(hs s hs').2.2]; exact step y s hs' ih
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rcases key with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2
    · rw [h1] at h2; exact absurd h2 (by decide)
  · rcases key with ⟨h2, -⟩ | ⟨-, h2⟩
    · rw [h1] at h2; exact absurd h2 (by decide)
    · exact h2

/-- **One turn.** Let `f` be constant along `c` and multiplied by `k` under left multiplication by `(cb)^m ∈ K₀`. Going
around the point of `x` in the quotient, `f` is multiplied by `μ j` at the pair number `j` along `b`. -/
lemma turn [Finite G] [hN : K₀.Normal] (hK : K₀ ≤ Subgroup.zpowers (b * c)) {m : ℕ} (hm : 0 < m)
    (hmK : (c * b) ^ m ∈ K₀) {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) {f : G → F} (fc : ∀ x, f (x * c) = f x)
    (ft : ∀ x, f ((c * b) ^ m * x) = k * f x) {x : G} {μ : ℕ → F}
    (h : ∀ j, j + 1 < m → f (x * (c * b) ^ (j + 1)) = μ j * f (x * (c * b) ^ j * c)) :
    (∏ j ∈ Finset.range (m - 1), μ j) * f x = (if χ x = 1 then k else k⁻¹) * f (x * b) := by
  have key : ∀ l, l + 1 ≤ m → f (x * (c * b) ^ l) = (∏ j ∈ Finset.range l, μ j) * f x := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      rw [h l (by omega), fc, ih (by omega), Finset.prod_range_succ]; ring
  rw [← key (m - 1) (by omega), ← fc, ← pow_b H, Nat.sub_add_cancel hm]
  rcases Int.units_eq_one_or (χ x) with h1 | h1
  · rw [(conj_sign H I xa xb xc hK x).1 h1 _ hmK, mul_assoc, ft]; simp [h1]
  · rw [(conj_sign H I xa xb xc hK x).2 h1 _ hmK, mul_assoc]
    have h2 := ft (((c * b) ^ m)⁻¹ * (x * b))
    rw [mul_inv_cancel_left] at h2
    have h3 : ¬ ((-1 : ℤˣ) = 1) := by decide
    simp only [h1, h3, ite_false]
    rw [h2, inv_mul_cancel_left₀ k0]

/-- The pairs along `b` at the point of `u`, in order, and the place of another vertex among them. -/
lemma strand [Finite G] {u v : G} (hv : (v : G ⧸ D) = u) (h1 : v ≠ u) (h2 : v ≠ u * b) :
    ∃ j₁, j₁ + 1 < orderOf (c * b) ∧ ∀ j, j + 1 < orderOf (c * b) →
      ((u * (c * b) ^ j * c = v ∨ u * (c * b) ^ j * c = v * b) ↔ j = j₁) := by
  have M0 : 0 < orderOf (c * b) := orderOf_pos _
  have key : ∀ j₁, j₁ + 1 < orderOf (c * b) → (v = u * (c * b) ^ j₁ * c ∨ v * b = u * (c * b) ^ j₁ * c) →
      ∀ j, j + 1 < orderOf (c * b) → ((u * (c * b) ^ j * c = v ∨ u * (c * b) ^ j * c = v * b) ↔ j = j₁) := by
    intro j₁ hj₁ h j hj
    constructor
    · intro h3
      have h4 : u * (c * b) ^ j * c = u * (c * b) ^ j₁ * c := by
        have sg : ∀ j, χ (u * (c * b) ^ j * c) = - χ u := fun j => by
          rw [map_mul _ _ c, chi_pow xb xc, xc]; simp
        have hne : χ v ≠ χ (v * b) := by
          rw [chi_b xb]; rcases Int.units_eq_one_or (χ v) with h | h <;> rw [h] <;> decide
        rcases h with h | h <;> rcases h3 with h3 | h3
        · rw [h3, h]
        · exact absurd (((congrArg χ h).trans (sg _)).trans ((congrArg χ h3).symm.trans (sg _)).symm) hne
        · exact absurd (((congrArg χ h3).symm.trans (sg _)).trans ((congrArg χ h).trans (sg _)).symm) hne
        · rw [h3, h]
      exact pow_inj (b := b) (c := c) (by omega) (by omega) (mul_right_cancel h4)
    · rintro rfl
      rcases h with h | h
      exacts [Or.inl h.symm, Or.inr h.symm]
  obtain ⟨j, hj, h3 | h3⟩ := mem_coset H hv
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := Nat.exists_eq_succ_of_ne_zero fun h => h1 (by rw [h3, h, pow_zero, mul_one])
    exact ⟨l, by omega, key l (by omega) (Or.inr (by rw [h3, pow_b H]))⟩
  · have h4 : j + 1 ≠ orderOf (c * b) := fun h => h2 (by rw [h3, ← pow_b H, h, pow_orderOf_eq_one, mul_one])
    exact ⟨j, by omega, key j (by omega) (Or.inl h3)⟩

end

/-! ### The factor of a turn -/

/-- The factor for a turn at a vertex of sign `s`. -/
noncomputable def kap {F : Type*} [Field F] (k : F) (s : ℤˣ) : F := if s = 1 then k else k⁻¹

section
variable {F : Type*} [Field F] {k : F}

lemma kap_ne (k0 : k ≠ 0) (s : ℤˣ) : kap k s ≠ 0 := by
  unfold kap; split_ifs
  exacts [k0, inv_ne_zero k0]

lemma kap_one (k1 : k ≠ 1) (s : ℤˣ) : kap k s ≠ 1 := by
  unfold kap; split_ifs
  exacts [k1, fun h => k1 (inv_eq_one.1 h)]

lemma kap_sq (k2 : k * k ≠ 1) (s : ℤˣ) : kap k s * kap k s ≠ 1 := by
  unfold kap; split_ifs
  · exact k2
  · rw [← mul_inv]; exact fun h => k2 (inv_eq_one.1 h)

lemma kap_neg (k0 : k ≠ 0) (s : ℤˣ) : kap k (-s) * kap k s = 1 := by
  have h3 : ¬ ((-1 : ℤˣ) = 1) := by decide
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [kap, h3, k0]
  · simp [kap, h3, k0]

end

/-! ### The letters `a`, `aba`, `c` -/

/-- The letters `a`, `aba`, `c` are distinct involutions. -/
lemma invs_aba {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (H : Pts a b c D) (I : Invs a b c) :
    Invs a (a * b * a) c where
  a2 := I.a2
  b2 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  c2 := I.c2
  a1 := I.a1
  b1 h := I.b1 (by
    have h1 : a * (a * b * a) * a = b := by
      rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
    rw [← h1, h, mul_one, I.a2])
  c1 := I.c1
  ab h := I.ab (by
    have h1 : a * (a * b * a) * a = b := by
      rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
    rw [← h1, ← h, I.a2, one_mul])
  ac := I.ac
  bc h := H.a_notMem (by
    have h1 : b * (b * a * b) * b = a := by
      rw [show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], I.b2, one_mul, mul_one]
    rw [← h1, ← H.braid, h]
    exact D.mul_mem (D.mul_mem H.b_mem H.c_mem) H.b_mem)

/-- The relation between the letters `a` and `aba`. -/
lemma braid_aba {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (H : Pts a b c D) :
    a * (a * b * a) * a = a * b * a * a * (a * b * a) := by
  rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], H.a2, one_mul, mul_one,
    show a * b * a * a * (a * b * a) = a * b * (a * a) * (a * b * a) by simp only [mul_assoc], H.a2, mul_one,
    H.braid, show a * b * (b * a * b) = a * (b * b) * a * b by simp only [mul_assoc], H.b2, mul_one, H.a2, one_mul]

/-! ### The group over the quotient -/

/-- `π` divides out a normal subgroup of `⟨bc⟩`. -/
structure Down {G Q : Type u} [Group G] [Group Q] (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (π : G →* Q)
    (D' : Subgroup Q) (χ' : Q →* ℤˣ) : Prop where
  H : Pts a b c D
  I : Invs a b c
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  H' : Pts (π a) (π b) (π c) D'
  I' : Invs (π a) (π b) (π c)
  χπ : ∀ x, χ' (π x) = χ x
  ker : π.ker ≤ Subgroup.zpowers (b * c)
  surj : Function.Surjective π

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (S : Down a b c D χ π D' χ')
include S

lemma Down.xa' : χ' (π a) = -1 := by rw [S.χπ, S.xa]
lemma Down.xb' : χ' (π b) = -1 := by rw [S.χπ, S.xb]
lemma Down.xc' : χ' (π c) = -1 := by rw [S.χπ, S.xc]

/-- The rotation that goes once around the points of the quotient. -/
noncomputable def nu (b c : G) (π : G →* Q) : G := (c * b) ^ orderOf (π c * π b)

omit S in
lemma π_nu : π (nu b c π) = 1 := by rw [nu, map_pow, map_mul, pow_orderOf_eq_one]

lemma Down.ord_pos [Finite Q] : 0 < orderOf (π c * π b) := orderOf_pos _

/-- `turn` for the quotient map. -/
lemma Down.turn [Finite G] [Finite Q] {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) {f : G → F}
    (fc : ∀ x, f (x * c) = f x) (ft : ∀ x, f (nu b c π * x) = k * f x) {x : G} {μ : ℕ → F}
    (h : ∀ j, j + 1 < orderOf (π c * π b) → f (x * (c * b) ^ j * c * b) = μ j * f (x * (c * b) ^ j * c)) :
    (∏ j ∈ Finset.range (orderOf (π c * π b) - 1), μ j) * f x = kap k (χ x) * f (x * b) :=
  ThreeRefl.turn (K₀ := π.ker) S.H S.I S.xa S.xb S.xc S.ker S.ord_pos (π.mem_ker.2 π_nu) k0 fc ft fun j hj => by
    rw [← h j hj, pow_c_b]

/-- **One pair left out.** All pairs at the point of `x` in the quotient are along `b`, except that of `x`. -/
lemma Down.one [Finite G] [Finite Q] {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) {f : G → F}
    (fc : ∀ x, f (x * c) = f x) (ft : ∀ x, f (nu b c π * x) = k * f x) {x : G}
    (h : ∀ z, (π z : Q ⧸ D') = π x → π z ≠ π x → π z ≠ π x * π b → f (z * b) = f z) :
    f x = kap k (χ x) * f (x * b) := by
  have h1 := S.turn k0 fc ft (x := x) (μ := fun _ => 1) fun j hj => by
    have e : π (x * (c * b) ^ j * c) = π x * (π c * π b) ^ j * π c := by simp only [map_mul, map_pow]
    rw [one_mul]
    refine h _ ?_ ?_ ?_
    · rw [e, pc S.H', p_pow S.H']
    · intro h2
      have h3 := congrArg χ' h2
      rw [S.χπ, S.χπ, map_mul _ _ c, chi_pow S.xb S.xc, S.xc] at h3
      rcases Int.units_eq_one_or (χ x) with h4 | h4 <;> rw [h4] at h3 <;> exact absurd h3 (by decide)
    · intro h2
      rw [e, ← pow_b S.H'] at h2
      have h3 : (π c * π b) ^ (j + 1) = 1 := by
        have h4 := mul_right_cancel h2
        exact mul_left_cancel (h4.trans (mul_one _).symm)
      have := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h3)
      omega
  rwa [Finset.prod_const_one, one_mul] at h1

end

end ThreeRefl
