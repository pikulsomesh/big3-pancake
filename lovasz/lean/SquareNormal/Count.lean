import SquareNormal.Core

/-! Counting along the lines.

`f` is a function with values in a commutative ring `R` that is constant along the 2-factor and satisfies
`f (y * t) = f y + e y * ω`. Its jump at the `b`-edge of `y` is `f (y * b) - f y`. An orientation `o` of the
lines turns the jumps into a flow on the graph of lines. The sum over all lines gives the key equation. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open scoped Classical

universe u
variable {G : Type u} [Group G] {R : Type*} [CommRing R]

/-- Different indices belong to different `ab`-cycles. -/
def Simple (a b : G) (I : Finset ℕ) (g : ℕ → G) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ((g i)⁻¹ * g j ∈ E a b ∨ (g i * a)⁻¹ * g j ∈ E a b) → i = j

/-- `f` is constant along the 2-factor. -/
structure Good (a b c : G) (I : Finset ℕ) (g : ℕ → G) (f : G → R) : Prop where
  kc : ∀ u, f (u * c) = f u
  ka : ∀ u, Tog a b I g u → f (u * a) = f u
  kb : ∀ u, ¬ Tog a b I g u → f (u * b) = f u

/-- `o` orients the lines, consistently along the switched `ab`-cycles. -/
structure Orient (a b c : G) (I : Finset ℕ) (g : ℕ → G) (o : G → R) : Prop where
  ob : ∀ u, o (u * b) = - o u
  oc : ∀ u, o (u * c) = - o u
  ot : ∀ u, o (u * (a * b * a * b)) = o u
  oa : ∀ u, Tog a b I g u → o (u * a) = - o u

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

/-- One stretch of a line meets each coset of `E` on it exactly once. -/
lemma count_one {s : ℕ} (s0 : 0 < s) (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) {d : G}
    (hd : d ∈ D a b c) (x : R) :
    ∑ k ∈ Finset.range s, (if d * ρ ^ (k : ℤ) ∈ E a b then x else 0) = x := by
  obtain ⟨m, z, hz, hm⟩ := H.D_form hd
  have e : ∀ k : ℕ, d * ρ ^ (k : ℤ) ∈ E a b ↔ (s : ℤ) ∣ m + k := by
    intro k
    obtain ⟨z', hz', e⟩ := H.z_swap hz (ρ ^ (k : ℤ))
    rcases hm with rfl | rfl
    · rw [mul_assoc, e, ← mul_assoc, ← zpow_add, H.E_r (H.zE hz'), hs]
    · rw [mul_assoc, e, ← mul_assoc, H.E_r (H.zE hz'), mul_assoc, ← zpow_add,
        Subgroup.mul_mem_cancel_left _ H.bE, hs]
  have hs' : (0 : ℤ) < s := by exact_mod_cast s0
  have h3 := Int.emod_nonneg (-m) hs'.ne'
  have h4 := Int.emod_lt_of_pos (-m) hs'
  have key : ∀ k ∈ Finset.range s, ((s : ℤ) ∣ m + k ↔ k = ((-m) % s).toNat) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h5 : (k : ℤ) % s = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [show m + k = (k : ℤ) - (-m) by ring, ← Int.modEq_iff_dvd, Int.ModEq]
    omega
  rw [Finset.sum_congr rfl fun k hk => by rw [if_congr ((e k).trans (key k hk)) rfl rfl],
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

variable {I : Finset ℕ} {g : ℕ → G}

lemma tog_E {e : G} (he : e ∈ E a b) (u : G) : Tog a b I g (u * e) ↔ Tog a b I g u := by
  simp only [Tog, ← mul_assoc, H.E_r he]
lemma tog_t (u : G) : Tog a b I g (t * u) ↔ Tog a b I g u := by simp only [Tog, H.E_t]
lemma tog_a (u : G) : Tog a b I g (u * a) ↔ Tog a b I g u := by
  have h1 : ∀ i, (g i)⁻¹ * (u * a) ∈ E a b ↔ (g i * a)⁻¹ * u ∈ E a b := by
    intro i
    have := H.E_a (g i * a) u
    rwa [H.raa] at this
  simp only [Tog, h1, H.E_a, or_comm]
lemma tog_g {i : ℕ} (hi : i ∈ I) : Tog a b I g (g i) :=
  ⟨i, hi, Or.inl (by rw [inv_mul_cancel]; exact Subgroup.one_mem _)⟩

lemma line_eq {g u : G} (h : g⁻¹ * u ∈ E a b) : (g : Line a b c) = u :=
  QuotientGroup.eq.2 (H.E_le h)

/-- Sum over the switched cycles met in one stretch of the line of `y`. -/
lemma count (S : Simple a b I g) {s : ℕ} (s0 : 0 < s) (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k)
    (y : G) (φ : G → R) (hφ' : ∀ e ∈ E a b, ∀ u, φ (u * e) = φ u) :
    ∑ k ∈ Finset.range s, (if Tog a b I g (y * ρ ^ (k : ℤ)) then φ (y * ρ ^ (k : ℤ)) else 0) =
    ∑ i ∈ I, ((if (g i : Line a b c) = (y : Line a b c) then φ (g i) else 0) +
      if ((g i * a : G) : Line a b c) = (y : Line a b c) then φ (g i * a) else 0) := by
  have hφ : ∀ h u, h⁻¹ * u ∈ E a b → φ u = φ h := by
    intro h u hv
    rw [← hφ' _ hv h, mul_inv_cancel_left]
  have ea : ∀ h u, (h * a)⁻¹ * u ∈ E a b → h⁻¹ * (u * a) ∈ E a b := fun h u hh => by
    have := (H.E_a (h * a) u).2 hh
    rwa [H.raa] at this
  have hpt : ∀ u, (if Tog a b I g u then φ u else 0) =
      ∑ i ∈ I, ((if (g i)⁻¹ * u ∈ E a b then φ (g i) else 0) +
        if (g i * a)⁻¹ * u ∈ E a b then φ (g i * a) else 0) := by
    intro u
    by_cases hu : Tog a b I g u
    · rw [ite_eq_left hu]
      obtain ⟨i, hi, hiu⟩ := hu
      rw [Finset.sum_eq_single_of_mem i hi]
      · rcases hiu with h | h
        · rw [ite_eq_left h, ite_eq_right (H.E_side h), add_zero, hφ _ _ h]
        · have h' : ¬ (g i)⁻¹ * u ∈ E a b := fun h' => H.E_side h' h
          rw [ite_eq_right h', ite_eq_left h, zero_add, hφ _ _ h]
      · intro j hj hji
        have inv : ∀ {x y : G}, x⁻¹ * u ∈ E a b → y⁻¹ * u ∈ E a b → x⁻¹ * y ∈ E a b := by
          intro x y h1 h2
          have := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
          rwa [show x⁻¹ * u * (y⁻¹ * u)⁻¹ = x⁻¹ * y by group] at this
        have h1 : ¬ (g j)⁻¹ * u ∈ E a b := by
          intro h
          refine hji (S j hj i hi ?_)
          rcases hiu with h3 | h3
          · exact Or.inl (inv h h3)
          · refine Or.inr ?_
            have := inv h h3
            have := (H.E_a _ _).2 this
            rwa [H.raa] at this
        have h1' : ¬ (g j * a)⁻¹ * u ∈ E a b := by
          intro h
          refine hji (S j hj i hi ?_)
          rcases hiu with h3 | h3
          · exact Or.inr (inv h h3)
          · exact Or.inl ((H.E_a _ _).1 (inv h h3))
        rw [ite_eq_right h1, ite_eq_right h1', add_zero]
    · rw [ite_eq_right hu]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right fun h => hu ⟨i, hi, Or.inl h⟩, ite_eq_right fun h => hu ⟨i, hi, Or.inr h⟩, add_zero]
  have hline : ∀ h, ∑ k ∈ Finset.range s, (if h⁻¹ * (y * ρ ^ (k : ℤ)) ∈ E a b then φ h else 0) =
      if (h : Line a b c) = (y : Line a b c) then φ h else 0 := by
    intro h
    simp only [← mul_assoc h⁻¹ y]
    split_ifs with hl
    · exact H.count_one s0 hs (QuotientGroup.eq.1 hl) _
    · refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hv => hl (QuotientGroup.eq.2 ?_)
      have := Subgroup.mul_mem _ (H.E_le hv) (Subgroup.inv_mem _ (H.ρD k))
      rwa [mul_inv_cancel_right] at this
  simp only [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, hline, hline]

section jump
variable {f o e : G → R} {ω : R} (hf : Good a b c I g f) (ho : Orient a b c I g o)
  (he : ∀ x y, e (x * y) = e x * e y) (ea : e a = -1) (eb : e b = -1)
  (ft : ∀ y, f (y * (a * b * a * b)) = f y + e y * ω)
include ea eb he ft

lemma ft_inv (y : G) : f (y * t⁻¹) = f y - e y * ω := by
  have h1 := ft (y * t⁻¹)
  have et : ∀ y, e (y * t⁻¹) = e y := by
    intro y
    have : e (y * t⁻¹ * t) = e (y * t⁻¹) := by
      rw [he _ t, he _ b, he _ a, he a b, ea, eb]; ring
    rw [← this, inv_mul_cancel_right]
  rw [inv_mul_cancel_right, et] at h1
  rw [h1]; ring

lemma ft_zpow (i : ℤ) (y : G) : f (y * t ^ i) = f y + i * (e y * ω) := by
  have et : ∀ y, e (y * t) = e y := by
    intro y
    rw [he _ t, he _ b, he _ a, he a b, ea, eb]; ring
  have et' : ∀ (i : ℤ) y, e (y * t ^ i) = e y := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => intro y; rw [zpow_add_one, ← mul_assoc, et, ih]
    | pred i ih =>
      intro y
      have := et (y * t ^ (-(i : ℤ) - 1))
      rwa [mul_assoc, ← zpow_add_one, sub_add_cancel, ih, eq_comm] at this
  induction i using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, ← mul_assoc, ft, ih, et']; push_cast; ring
  | pred i ih =>
    rw [zpow_sub_one, ← mul_assoc, H.ft_inv he ea eb ft, ih, et']; push_cast; ring

include hf ho

/-- The key equation, one line at a time. -/
lemma line_sum (S : Simple a b I g) {s : ℕ} (s0 : 0 < s) (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k)
    {i₀ : ℤ} (hi₀ : ρ ^ (s : ℤ) = t ^ i₀) :
    (∀ u, Tog a b I g u → o (u * a) * (f (u * a * b) - f (u * a)) = - (o u * (f (u * b) - f u)) - o u * e u * ω) ∧
    (∀ x ∈ E a b, ∀ u, o (u * x) * (f (u * x * b) - f (u * x)) = o u * (f (u * b) - f u)) ∧
    ∀ y : G, ∑ i ∈ I, ((if (g i : Line a b c) = (y : Line a b c) then o (g i) * (f (g i * b) - f (g i)) else 0) +
      if ((g i * a : G) : Line a b c) = (y : Line a b c) then o (g i * a) * (f (g i * a * b) - f (g i * a)) else 0) =
      i₀ * (o y * e y * ω) := by
  have et : ∀ y, e (y * t) = e y := by
    intro y
    rw [he _ t, he _ b, he _ a, he a b, ea, eb]; ring
  set J : G → R := fun u => o u * (f (u * b) - f u) with hJ
  have Jb : ∀ u, J (u * b) = J u := fun u => by simp only [hJ, H.rbb, ho.ob]; ring
  have Jt : ∀ u, J (u * t) = J u := fun u => by
    have h1 : u * t * b = u * b * t⁻¹ := by
      have := H.tb 1
      rw [zpow_one, zpow_neg, zpow_one] at this
      rw [mul_assoc u t b, this, ← mul_assoc]
    simp only [hJ]
    rw [h1, H.ft_inv he ea eb ft, ft, ho.ot, he u b, eb]; ring
  have JE : ∀ x ∈ E a b, ∀ u, J (u * x) = J u := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Jb
      · intro u
        have h1 : u * (a * b * a) * b = u * t := by simp only [mul_assoc]
        rw [← Jb, h1, Jt]
    | one => intro u; rw [mul_one]
    | mul x y _ _ hx hy => intro u; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro u; rw [← hx, inv_mul_cancel_right]
  have J0 : ∀ u, ¬ Tog a b I g u → J u = 0 := fun u hu => by
    simp only [hJ, hf.kb u hu, sub_self, mul_zero]
  refine ⟨?_, JE, ?_⟩
  · intro u hu
    have h1 : Tog a b I g (u * a * b) := (H.tog_E H.bE _).2 ((H.tog_a u).2 hu)
    have h2 : u * a * b * a = u * b * t⁻¹ := by
      have h3 := H.aba_eq
      rw [zpow_neg_one] at h3
      rw [mul_assoc u b, ← h3]; simp only [mul_assoc]
    rw [← hf.ka _ h1, h2, H.ft_inv he ea eb ft, hf.ka u hu, ho.oa u hu, he u b, eb]; ring
  · intro y
    have oρ : ∀ n : ℕ, o (y * ρ ^ (n : ℤ)) = o y := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        rw [zpow_add_one, ← mul_assoc, ← mul_assoc, ho.oc, ho.ob, neg_neg, ih]
    have step : ∀ n : ℕ, o y * (f (y * ρ ^ (n : ℤ)) - f y) = ∑ k ∈ Finset.range n, J (y * ρ ^ (k : ℤ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : f (y * ρ ^ ((n + 1 : ℕ) : ℤ)) = f (y * ρ ^ (n : ℤ) * b) := by
          push_cast
          rw [zpow_add_one, ← mul_assoc, ← mul_assoc, hf.kc]
        rw [Finset.sum_range_succ, ← ih, h1]
        simp only [hJ, oρ]; ring
    rw [← H.count S s0 hs y J JE]
    have h1 := step s
    rw [hi₀, H.ft_zpow he ea eb ft] at h1
    rw [show (i₀ : R) * (o y * e y * ω) = o y * (f y + i₀ * (e y * ω) - f y) by ring, h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · exact (J0 _ hk).symm

/-- The key equation, summed over all lines. -/
lemma total [Fintype G] (S : Simple a b I g) {s : ℕ} (s0 : 0 < s)
    (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) {i₀ : ℤ} (hi₀ : ρ ^ (s : ℤ) = t ^ i₀) :
    (∑ i ∈ I, o (g i) * e (g i) + i₀ * ∑ p : Line a b c, o p.out * e p.out) * ω = 0 := by
  obtain ⟨h1, -, h3⟩ := H.line_sum hf ho he ea eb ft S s0 hs hi₀
  have h4 : ∑ p : Line a b c, ∑ i ∈ I,
      ((if (g i : Line a b c) = p then o (g i) * (f (g i * b) - f (g i)) else 0) +
      if ((g i * a : G) : Line a b c) = p then o (g i * a) * (f (g i * a * b) - f (g i * a)) else 0) =
      ∑ p : Line a b c, i₀ * (o p.out * e p.out * ω) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have := h3 p.out
    rwa [QuotientGroup.out_eq'] at this
  rw [Finset.sum_comm] at h4
  have h5 : ∀ i ∈ I, ∑ p : Line a b c,
      ((if (g i : Line a b c) = p then o (g i) * (f (g i * b) - f (g i)) else 0) +
      if ((g i * a : G) : Line a b c) = p then o (g i * a) * (f (g i * a * b) - f (g i * a)) else 0) =
      - (o (g i) * e (g i) * ω) := by
    intro i hi
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      ite_eq_left (Finset.mem_univ _), h1 _ (H.tog_g hi)]
    ring
  rw [Finset.sum_congr rfl h5, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_mul] at h4
  rw [add_mul, mul_assoc, ← h4]; ring

end jump

end Setup
end SquareNormal
