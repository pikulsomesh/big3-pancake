import SquareNormal.Balance

/-! From a balanced spanning tree of lines to a Hamilton cycle, if `c` commutes with `t = (a * b) ^ 2`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Setup
variable {a b c : G} (H : Setup a b c) (X : Cen a b c) [Fintype G]
include H X

local notation "ρ" => b * c
local notation "t" => a * b * a * b

variable {p : Line a b c → G} {rk : Line a b c → ℕ} {ω : Line a b c → ℤ}
  (T : Signed.On (fun g : G => (g : Line a b c)) (fun g => g * a) (s₀ a b c) ((1 : G) : Line a b c) univ p rk ω)
  {φ : Line a b c → ℕ} (hφ : Function.Injective φ) {g : ℕ → G} (hg : ∀ v, g (φ v) = p v)
include T hφ hg

/-- The family of `ab`-cycles of a rooted tree is a spanning tree in the sense of `Tree`. -/
lemma tree_of_on : Tree a b c ((univ.erase ((1 : G) : Line a b c)).image φ) g := by
  have st : ∀ v, v ≠ ((1 : G) : Line a b c) → (p v : Line a b c) = v := fun v hv => T.st v (mem_univ _) hv
  have lt : ∀ v, v ≠ ((1 : G) : Line a b c) → rk ((p v * a : G) : Line a b c) < rk v := fun v hv =>
    T.lt v (mem_univ _) hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hj
    have hv := ne_of_mem_erase hv
    have hw := ne_of_mem_erase hw
    rw [hg, hg] at h
    rcases h with h | h
    · rw [← st v hv, ← st w hw, H.line_eq h]
    · exfalso
      have h1 := H.line_eq h
      have h2 := (H.E_a _ _).2 h
      rw [H.raa] at h2
      have h2 := H.line_eq h2
      have h3 := lt v hv
      have h4 := lt w hw
      rw [h1, st w hw] at h3
      rw [← h2, st v hv] at h4
      omega
  · intro δ hδ
    by_contra hno
    push Not at hno
    obtain ⟨i, hi, hne⟩ := hno
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    obtain ⟨w, hw, hm⟩ := exists_max_image ((univ.erase ((1 : G) : Line a b c)).filter fun v => δ (φ v) ≠ 0) rk
      ⟨v, mem_filter.2 ⟨hv, hne⟩⟩
    obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
    have h1 := hδ w
    rw [sum_image fun _ _ _ _ h => hφ h] at h1
    rw [sum_eq_single_of_mem w hw1] at h1
    · rw [hg, st w (ne_of_mem_erase hw1), ite_eq_left rfl, ite_eq_right, add_zero] at h1
      · exact hw2 h1
      · intro h
        have := lt w (ne_of_mem_erase hw1)
        rw [h] at this; omega
    · intro u hu huw
      rw [hg, st u (ne_of_mem_erase hu), ite_eq_right huw, zero_add]
      split_ifs with h
      · by_contra h3
        have h4 := hm u (mem_filter.2 ⟨hu, h3⟩)
        have h5 := lt u (ne_of_mem_erase hu)
        rw [h] at h5; omega
      · rfl
  · intro x hx
    have key : ∀ n, ∀ v, rk v = n → x v = x ((1 : G) : Line a b c) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv
        by_cases h : v = ((1 : G) : Line a b c)
        · rw [h]
        · have h1 := hx (φ v) (mem_image_of_mem _ (mem_erase.2 ⟨h, mem_univ _⟩))
          rw [hg, st v h] at h1
          rw [h1]; exact ih _ (hv ▸ lt v h) _ rfl
    intro p q
    rw [key _ p rfl, key _ q rfl]
  · rw [card_image_of_injective _ hφ, card_erase_of_mem (mem_univ _), card_univ]
    have : 0 < Fintype.card (Line a b c) := Fintype.card_pos_iff.2 ⟨((1 : G) : Line a b c)⟩
    omega

/-- The signs of the tree orient the lines along the switched `ab`-cycles. -/
lemma orient_of_on (R : Type*) [CommRing R] :
    Orient a b c ((univ.erase ((1 : G) : Line a b c)).image φ) g
      (fun u => ((ω (u : Line a b c) * o₀ a b c u : ℤ) : R)) := by
  have hE : ∀ x u : G, x⁻¹ * u ∈ E a b →
      ω (u : Line a b c) * s₀ a b c u = ω (x : Line a b c) * s₀ a b c x := by
    intro x u h
    have := H.s_E X h x
    rw [mul_inv_cancel_left] at this
    rw [this, H.line_eq h]
  refine ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun u hu => ?_⟩
  · rw [H.mk_D X H.bD, H.o_b X]; push_cast; ring
  · rw [H.mk_D X H.cD, H.o_c X]; push_cast; ring
  · rw [H.mk_D X H.tD, H.o_t X]
  · obtain ⟨i, hi, h⟩ := hu
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    have hv := ne_of_mem_erase hv
    rw [hg] at h
    have h0 : ω (p v : Line a b c) * s₀ a b c (p v) =
        ω ((p v * a : G) : Line a b c) * s₀ a b c (p v * a) := by
      have h1 := T.sg v (mem_univ _) hv
      have h2 : (p v : Line a b c) = v := T.st v (mem_univ _) hv
      rw [h2]; exact h1
    have h1 : ω ((u * a : G) : Line a b c) * s₀ a b c (u * a) = ω (u : Line a b c) * s₀ a b c u := by
      rcases h with h | h
      · rw [hE _ _ h, hE _ _ ((H.E_a _ _).2 h), h0]
      · have h2 := (H.E_a _ _).2 h
        rw [H.raa] at h2
        rw [hE _ _ h, hE _ _ h2, h0]
    have h2 : ω ((u * a : G) : Line a b c) * o₀ a b c (u * a) = - (ω (u : Line a b c) * o₀ a b c u) := by
      unfold s₀ at h1
      rw [H.e_flip X u H.ata] at h1
      rcases H.e_pm X u with h | h <;> rw [h] at h1 <;> linarith
    rw [h2]; push_cast; ring

omit T hφ hg

/-- The key equation if `c` commutes with `t`. -/
lemma sum_zero {I : Finset ℕ} {g : ℕ → G} (S : Simple a b I g) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqo : q ∣ orderOf t) (f : G → ZMod q) (hf : Good a b c I g f) (ft : ∀ u, f (t * u) = f u + 1) {o : G → ℤ}
    (ho : Orient a b c I g fun u => ((o u : ℤ) : ZMod q)) :
    (q : ℤ) ∣ ∑ i ∈ I, o (g i) * e₀ a b (g i) := by
  have := Fact.mk hq
  obtain ⟨e, he, ea, eb, -, hj⟩ := H.exists_e hqo
  obtain ⟨s, s0, hs⟩ := H.exists_s
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
  have hz : ∀ (k : ℤ) u, f (t ^ k * u) = f u + k := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ k ih => intro u; rw [zpow_add_one, mul_assoc, ih, ft]; push_cast; ring
    | pred k ih =>
      intro u
      have := ft (t ^ (-(k : ℤ) - 1) * u)
      rw [← mul_assoc, ← zpow_one_add, add_sub_cancel, ih] at this
      rw [eq_sub_of_add_eq this.symm]; push_cast; ring
  have ft' : ∀ u, f (u * t) = f u + e u * 1 := by
    intro u
    obtain ⟨j, hj'⟩ := H.t_conj u
    have e1 : u * t = t ^ j * u := by rw [← hj']; group
    rw [e1, hz, hj u j hj', mul_one]
  have key := H.total hf ho he ea eb ft' S s0 hs hi₀
  -- `i₀` is zero modulo `q`
  have hi0 : ((i₀ : ℤ) : ZMod q) = 0 := by
    have h1 : c * ρ * c⁻¹ = ρ⁻¹ := by
      rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.rcc]
    have h2 : c * t ^ i₀ * c⁻¹ = t ^ i₀ := by rw [← conj_zpow, X.ct]
    rw [← hi₀, ← conj_zpow, h1, inv_zpow, hi₀, ← zpow_neg] at h2
    have h3 := (Int.natCast_dvd_natCast.2 hqo).trans (orderOf_dvd_sub_iff_zpow_eq_zpow.2 h2)
    have h4 : (q : ℤ) ∣ 2 * i₀ := by
      have := (dvd_neg.2 h3); rwa [show -(-i₀ - i₀) = 2 * i₀ by ring] at this
    rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd h4 with h5 | h5
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (by exact_mod_cast h5)) hq2
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h5
  rw [hi0, zero_mul, add_zero, mul_one] at key
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← key]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have e1 : e (g i) = ((e₀ a b (g i) : ℤ) : ZMod q) := by
    unfold e₀
    rcases H.conj_or X (g i) with h | h
    · rw [ite_eq_left h, hj _ 1 (by rw [h, zpow_one])]
    · rw [ite_eq_right (by rw [h]; exact fun h' => H.ne_inv X h'.symm), hj _ (-1) (by rw [h, zpow_neg_one])]
  rw [e1]

/-- **At least two lines.** -/
theorem ham_of_lines (haD : a ∉ D a b c)
    (h : Even (Fintype.card (Line a b c)) ∨ a * c * b * c * a ∉ D a b c) : Ham a b c := by
  obtain ⟨p, rk, ω, T, z, hz, hsum⟩ := H.exists_balanced X haD h
  have : Nonempty (Line a b c) := ⟨((1 : G) : Line a b c)⟩
  let φ : Line a b c → ℕ := fun v => (Fintype.equivFin (Line a b c) v : ℕ)
  have hφ : Function.Injective φ := fun v w h => (Fintype.equivFin _).injective (Fin.val_injective h)
  let g : ℕ → G := fun i => p (Function.invFun φ i)
  have hg : ∀ v, g (φ v) = p v := fun v => by
    change p (Function.invFun φ (φ v)) = p v
    rw [Function.leftInverse_invFun hφ v]
  have T' := H.tree_of_on X T hφ hg
  refine H.ham_of_tree T' fun q hq h2 hqo f hf ft => ?_
  have h1 := H.sum_zero X T'.simple hq h2 hqo f hf ft (H.orient_of_on X T hφ hg (ZMod q))
  rw [sum_image fun _ _ _ _ h => hφ h] at h1
  have h3 : ∑ v ∈ univ.erase ((1 : G) : Line a b c),
      ω (g (φ v) : Line a b c) * o₀ a b c (g (φ v)) * e₀ a b (g (φ v)) = z := by
    rw [← hsum]
    refine sum_congr rfl fun v hv => ?_
    have h4 : (p v : Line a b c) = v := T.st v (mem_univ _) (ne_of_mem_erase hv)
    rw [hg, h4, mul_assoc]; rfl
  rw [h3] at h1
  have h4 := hq.two_le
  rcases hz with h | h | h | h <;> rw [h] at h1
  · have := Int.le_of_dvd (by norm_num) h1; omega
  · have := Int.le_of_dvd (by norm_num) ((dvd_neg (b := (1 : ℤ))).1 h1); omega
  · have := Int.le_of_dvd (by norm_num) h1; omega
  · have := Int.le_of_dvd (by norm_num) ((dvd_neg (b := (2 : ℤ))).1 h1); omega

end Setup
end SquareNormal
