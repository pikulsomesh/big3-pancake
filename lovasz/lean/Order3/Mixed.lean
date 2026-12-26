import Order3.Component

/-! A component with sites of both kinds has the right size, for every order of `ac`. The number of
its translates is odd, because of the reflection `g ↦ c g b`. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable (T : Trio G)

/-- The reflection `g ↦ c g b`. It keeps edges and hexagons and reverses the rotation. -/
def rho : Equiv.Perm G :=
  ⟨fun g => T.c * g * T.b, fun g => T.c * g * T.b, fun g => by word T, fun g => by word T⟩

lemma rho_apply (g : G) : T.rho g = T.c * g * T.b := rfl
lemma rho_symm : T.rho.symm = T.rho := rfl
lemma rho_rho (g : G) : T.rho (T.rho g) = g := T.rho.symm_apply_apply g

lemma rho_α (g : G) : T.rho (T.zig.α g) = T.zig.α (T.rho g) := by
  simp only [rho_apply, zα, mul_assoc]

lemma x_rho (g : G) : T.χ (T.rho g) = T.χ g := by
  rw [rho_apply, map_mul, map_mul, T.xb, T.xc]; simp

lemma rho_τ (g : G) : T.zig.τ (T.rho (T.zig.τ g)) = T.rho g := by
  have hx : T.χ (T.rho (T.tau g)) = T.χ g := by rw [T.x_rho, T.x_tau]
  rcases T.x1 g with h | h
  · rw [zτ, zτ, tau_e (by rw [hx, h]), tau_e h, rho_apply, rho_apply]
    simp only [mul_assoc, T.bL, T.a2, mul_one]
  · rw [zτ, zτ, tau_o (by rw [hx, h]), tau_o h, rho_apply, rho_apply]
    simp only [mul_assoc, T.bL, T.c2, mul_one]

lemma rho_t (i : ℤ) (g : G) : T.rho (T.t ^ i * g) = T.t ^ (-i) * T.rho g := by
  rw [rho_apply, rho_apply, ← mul_assoc, T.c_t]; simp only [mul_assoc]

/-- It fixes the site `ψ b` and moves the site `ψ 1` to the previous one of its kind. -/
lemma rho_ψb : T.rho (T.zig.ψ T.b) = T.zig.ψ T.b := by
  rw [T.ψ_o T.xb, rho_apply]; word T

lemma rho_ψ1 : T.rho (T.zig.ψ 1) = T.t ^ (-1 : ℤ) * T.zig.ψ 1 := by
  rw [T.ψ_e (map_one _), rho_apply, zpow_neg_one, T.ti]; word T

lemma rho_C {g : G} : T.rho g ∈ T.zig.C ↔ g ∈ T.zig.C := by
  have hD : ∀ d ∈ T.zig.D, T.rho d ∈ T.zig.C := by
    intro d hd
    obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hd
    · refine ⟨T.t ^ (-i - 1) * T.b, T.mem_D.2 ⟨_, Or.inr rfl⟩, Or.inr (Or.inl ?_)⟩
      rw [Zig.φ, zτ, zα, T.tau_b_o (T.x_tb _)]
      nth_rw 1 [← mul_one (T.t ^ i)]
      rw [T.rho_t, zpow_sub_one, T.ti, rho_apply]; word T
    · refine ⟨T.t ^ (-i), T.mem_D.2 ⟨_, Or.inl rfl⟩, Or.inr (Or.inl ?_)⟩
      rw [Zig.φ, zτ, zα, T.tau_b_e (T.xti _), T.rho_t, rho_apply]; word T
  have hφ : ∀ x, T.rho (T.zig.φ x) ∈ T.zig.C ↔ T.rho (T.zig.α x) ∈ T.zig.C := by
    intro x
    rw [← T.zig.C_t_iff, Zig.φ, T.rho_τ]
  have key : ∀ g, g ∈ T.zig.C → T.rho g ∈ T.zig.C := by
    rintro _ ⟨d, hd, rfl | rfl | rfl⟩
    · exact hD _ hd
    · exact (hφ _).2 (hD _ (T.zig.Da hd))
    · rw [hφ, T.zig.φp hd]
      exact (hφ _).2 (hD _ (T.zig.Da (T.zig.Dp hd)))
  exact ⟨fun h => by have := key _ h; rwa [T.rho_rho] at this, key g⟩

lemma rho_V {g : G} : T.rho g ∈ T.zig.V ↔ g ∈ T.zig.V := by
  rw [Zig.mem_V, Zig.mem_V, T.rho_C]

lemma mem_rho {g : G} {A : Finset G} : g ∈ HexMap.tr T.rho A ↔ T.rho g ∈ A := by
  rw [mem_tr, rho_symm]

lemma rho_TC {A : Finset G} (h : TC T.zig A) : TC T.zig (HexMap.tr T.rho A) := by
  intro g hg
  rw [mem_rho] at hg ⊢
  rwa [← T.zig.TC_iff h, T.rho_τ]

end Trio

namespace Comp'
variable {T : Trio G} {K : Finset G} (C : Comp T.zig K)
include C

lemma refl : Comp T.zig (HexMap.tr T.rho K) := by
  have h1 : ∀ A : Finset G, (∀ g ∈ A, g ∈ T.zig.V → T.zig.α g ∈ T.zig.V → T.zig.α g ∈ A) →
      ∀ g ∈ HexMap.tr T.rho A, g ∈ T.zig.V → T.zig.α g ∈ T.zig.V →
        T.zig.α g ∈ HexMap.tr T.rho A := by
    intro A hA' g hg h1 h2
    rw [T.mem_rho] at hg ⊢
    rw [T.rho_α]
    exact hA' _ hg (T.rho_V.2 h1) (by rw [← T.rho_α]; exact T.rho_V.2 h2)
  refine ⟨C.ne.image _, fun g hg => ?_, T.rho_TC C.tc, fun g hg hv => ?_, ?_⟩
  · rw [T.mem_rho] at hg; exact T.rho_V.1 (C.sub hg)
  · exact h1 K (fun g hg _ hv => C.cl g hg hv) g hg
      (by rw [T.mem_rho] at hg; exact T.rho_V.1 (C.sub hg)) hv
  · rintro A hA hA' ⟨g, hg⟩
    rw [Finset.mem_inter, T.mem_rho] at hg
    have := C.conn (HexMap.tr T.rho A) (T.rho_TC hA) (h1 A hA')
      ⟨T.rho g, Finset.mem_inter.2 ⟨by rw [T.mem_rho, T.rho_rho]; exact hg.1, hg.2⟩⟩
    intro h hh
    rw [T.mem_rho] at hh
    have := this hh
    rwa [T.mem_rho, T.rho_rho] at this

/-- A component with sites of both kinds has an odd number of translates. -/
lemma gen_odd {e : ℕ} (hS : ∀ i : ℤ, ∀ g ∈ K, T.t ^ i * g ∈ K ↔ (e : ℤ) ∣ i) {i j : ℤ}
    (h0 : T.t ^ i * T.zig.ψ 1 ∈ K) (h1 : T.t ^ j * T.zig.ψ T.b ∈ K) : e % 2 = 1 := by
  -- the reflection takes `K` to a translate of `K`, since it does so with a site
  have h2 : HexMap.tr (T.tl (-(2 * j))) K = HexMap.tr T.rho K := by
    refine eq (tr C _) (refl C) ⟨T.t ^ (-j) * T.zig.ψ T.b, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
    · rw [T.mem_trt, T.ttL]; convert h1 using 3; ring
    · rw [T.mem_rho, T.rho_t, T.rho_ψb, neg_neg]; exact h1
  have h3 : T.t ^ (-i - 1) * T.zig.ψ 1 ∈ HexMap.tr T.rho K := by
    rw [T.mem_rho, T.rho_t, T.rho_ψ1, T.ttL]; convert h0 using 3; ring
  rw [← h2, T.mem_trt, T.ttL] at h3
  have h4 := (hS (2 * (j - i) - 1) _ h0).1 (by rw [T.ttL]; convert h3 using 3; ring)
  by_contra he
  obtain ⟨q, hq⟩ := h4
  obtain ⟨p, hp⟩ : ∃ p, e = 2 * p := ⟨e / 2, by omega⟩
  rw [hp] at hq
  push_cast at hq
  have : 2 * ((j - i) - p * q) = 1 := by linarith
  omega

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

/-- A component with sites of both kinds has the right size. -/
theorem mixed {i₀ j₀ : ℤ} (h0 : T.t ^ i₀ * T.zig.ψ 1 ∈ K) (h1 : T.t ^ j₀ * T.zig.ψ T.b ∈ K) :
    (K.card + 3 * (T.zig.sites K).card) % 4 = 0 := by
  obtain ⟨e, he0, -, hS⟩ := exists_gen C
  have he := gen_odd C hS h0 h1
  have hcov := fun g hg => translate C h0 h1 (g := g) hg
  have c1 := count C he0 hS hcov T.zig.V subset_rfl (fun i g => T.V_t)
  have c2 := count C he0 hS hcov (out T.zig T.zig.V T.zig.V) (Finset.filter_subset _ _) (by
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
