import Order3.Component

/-! Theorem U: a component with sites of both kinds has the right size. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Comp'
variable {T : Trio G} {K : Finset G} (C : Comp T.zig K)
include C

/-- If `K` has sites of both kinds, its translates cover `V`. -/
lemma translate {i₀ j₀ : ℤ} (h0 : T.t ^ i₀ * T.zig.ψ 1 ∈ K) (h1 : T.t ^ j₀ * T.zig.ψ T.b ∈ K)
    {g : G} (hg : g ∈ T.zig.V) : ∃ i : ℤ, T.t ^ i * g ∈ K := by
  by_contra hn
  have h2 := T.zig.univ (A := {g | g ∈ T.zig.V ∧ ¬ ∃ i : ℤ, T.t ^ i * g ∈ K}) ⟨g, hg, hn⟩ (by
    rintro g ⟨hg, hn⟩
    have hv : T.zig.α g ∈ T.zig.V := by
      rw [Zig.mem_V]
      intro h
      obtain ⟨i, ⟨e, -⟩ | ⟨e, -⟩⟩ := T.site_kind (T.zig.mem_V.1 hg) h
      · exact hn ⟨i₀ - i, by rw [e, T.ttL, sub_add_cancel]; exact h0⟩
      · exact hn ⟨j₀ - i, by rw [e, T.ttL, sub_add_cancel]; exact h1⟩
    refine ⟨hv, fun ⟨i, h⟩ => hn ⟨i, ?_⟩⟩
    have e : T.t ^ i * T.zig.α g = T.zig.α (T.t ^ i * g) := (mul_assoc _ _ _).symm
    rw [e] at h
    exact (cl_iff C (T.V_t.2 hg) (by rw [← e]; exact T.V_t.2 hv)).1 h) (by
    rintro g ⟨hg, hn⟩
    refine ⟨T.zig.TC_V g hg, fun ⟨i, h⟩ => hn ⟨i, ?_⟩⟩
    rw [Trio.zτ, ← T.tau_t, ← Trio.zτ, T.zig.TC_iff C.tc] at h
    exact h) 1
  exact T.zig.mem_V.1 h2.1 T.base_C

/-- Counting a translation-invariant set by its part in `K`. -/
lemma count {e : ℕ} (he : 0 < e)
    (hS : ∀ i : ℤ, ∀ g ∈ K, T.t ^ i * g ∈ K ↔ (e : ℤ) ∣ i)
    (hcov : ∀ g ∈ T.zig.V, ∃ i : ℤ, T.t ^ i * g ∈ K) (X : Finset G) (hX : X ⊆ T.zig.V)
    (ht : ∀ i : ℤ, ∀ g, T.t ^ i * g ∈ X ↔ g ∈ X) : X.card = e * (K ∩ X).card := by
  have : X = (Finset.range e ×ˢ (K ∩ X)).image fun q => T.t ^ (q.1 : ℤ) * q.2 := by
    ext g
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
      Finset.mem_inter]
    constructor
    · intro hg
      obtain ⟨i, hi⟩ := hcov g (hX hg)
      have e0 : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
      have h1 := Int.emod_nonneg (-i) e0
      have h2 := Int.emod_lt_of_pos (-i) (show (0 : ℤ) < e by exact_mod_cast he)
      refine ⟨((-i) % e).toNat, T.t ^ (-((-i) % e)) * g, ⟨by omega, ?_, (ht _ _).2 hg⟩, ?_⟩
      · have h3 := (hS (-((-i) % e) - i) _ hi).2 (by
          have := Int.emod_add_mul_ediv (-i) e
          exact ⟨(-i) / e, by linarith⟩)
        rw [T.ttL, sub_add_cancel] at h3; exact h3
      · rw [Int.toNat_of_nonneg h1, T.ttL, add_neg_cancel, zpow_zero, one_mul]
    · rintro ⟨n, y, ⟨-, -, hy⟩, rfl⟩
      exact (ht _ _).2 hy
  nth_rw 1 [this]
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨n, y⟩ h1 ⟨m, z⟩ h2 h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_coe,
    Finset.mem_inter] at h1 h2 h
  have h3 : z = T.t ^ ((n : ℤ) - m) * y := by
    rw [sub_eq_neg_add, ← T.ttL, h, T.ttL, neg_add_cancel, zpow_zero, one_mul]
  have h4 := (hS ((n : ℤ) - m) y h1.2.1).1 (h3 ▸ h2.2.1)
  have h5 : n = m := by
    have h6 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; omega)
    omega
  subst h5
  simpa using h3.symm

lemma mixed {e : ℕ} (he : e % 2 = 1)
    (hS : ∀ i : ℤ, ∀ g ∈ K, T.t ^ i * g ∈ K ↔ (e : ℤ) ∣ i) {i₀ j₀ : ℤ}
    (h0 : T.t ^ i₀ * T.zig.ψ 1 ∈ K) (h1 : T.t ^ j₀ * T.zig.ψ T.b ∈ K) :
    (K.card + 3 * (T.zig.sites K).card) % 4 = 0 := by
  have hcov := fun g hg => translate C h0 h1 (g := g) hg
  have c1 := count C (by omega) hS hcov T.zig.V subset_rfl (fun i g => T.V_t)
  have c2 := count C (by omega) hS hcov (out T.zig T.zig.V T.zig.V) (Finset.filter_subset _ _) (by
    intro i g
    have e : T.zig.α (T.t ^ i * g) = T.t ^ i * T.zig.α g := mul_assoc _ _ _
    simp only [out, Finset.mem_filter, e, T.V_t])
  rw [Finset.inter_eq_left.2 C.sub] at c1
  have c3 : K ∩ out T.zig T.zig.V T.zig.V = T.zig.sites K := by
    ext g
    simp only [out, Zig.sites, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, C.sub h.1, h.2⟩⟩
  rw [c3, T.zig.sites_card] at c2
  have c4 := T.cards
  have c5 := T.cuts.card4
  rw [← c4, c1, c2] at c5
  have c6 : 4 ∣ e * (K.card + 3 * (T.zig.sites K).card) := by
    rw [mul_add]; convert c5 using 2; ring
  exact Nat.mod_eq_zero_of_dvd ((Nat.Coprime.dvd_of_dvd_mul_left (by
    rw [show 4 = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))) c6))

end Comp'
end Order3
