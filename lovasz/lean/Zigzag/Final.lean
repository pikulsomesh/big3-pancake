import Zigzag.Classes
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Quotient

/-! A component of odd dimension must be all of `V` (Section 7). -/

set_option linter.unusedSectionVars false

open Module

namespace Zigzag

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a x : G}

/-- Right multiplication by `u` on `A`, the identity elsewhere. -/
noncomputable def rp (A : Finset G) (u : G) (h : ∀ g ∈ A, g * u ∈ A) : Equiv.Perm G :=
  Equiv.ofBijective (fun g => if g ∈ A then g * u else g) (Finite.injective_iff_bijective.1 (by
    intro g g' e
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact mul_right_cancel e
    · exact absurd (e ▸ h g h1) h2
    · exact absurd (e ▸ h g' h2) h1
    · exact e))

lemma rp_in {A : Finset G} {u : G} (h : ∀ g ∈ A, g * u ∈ A) {g : G} (hg : g ∈ A) :
    rp A u h g = g * u := ite_eq_left hg

lemma rp_out {A : Finset G} {u : G} (h : ∀ g ∈ A, g * u ∈ A) {g : G} (hg : g ∉ A) :
    rp A u h g = g := ite_eq_right hg

lemma rp_pow {A : Finset G} {u : G} (h : ∀ g ∈ A, g * u ∈ A) (n : ℕ) :
    (∀ g ∈ A, (rp A u h ^ n) g = g * u ^ n ∧ g * u ^ n ∈ A) ∧ ∀ g ∉ A, (rp A u h ^ n) g = g := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨h1, h2⟩ := ih.1 g hg
      rw [pow_succ', Equiv.Perm.mul_apply, h1, rp_in h h2, pow_succ, ← mul_assoc]
      exact ⟨rfl, h _ h2⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, ih.2 g hg, rp_out h hg]

lemma sign_invol {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α} (h : σ ^ 2 = 1) :
    Equiv.Perm.sign σ = (-1) ^ (σ.support.card / 2) := by
  have h1 := Equiv.Perm.card_fixedPoints σ
  rw [Equiv.Perm.sign_of_pow_two_eq_one h, h1, Equiv.Perm.sum_cycleType,
    Nat.sub_sub_self (Finset.card_le_univ _)]

/-- The sign of right multiplication by an element of even order `2n`, `n` odd. -/
lemma rp_sign {A : Finset G} {u : G} (h : ∀ g ∈ A, g * u ∈ A) (n : ℕ) (hn : n % 2 = 1)
    (h1 : u ^ n ≠ 1) (h2 : u ^ (2 * n) = 1) :
    2 ∣ A.card ∧ Equiv.Perm.sign (rp A u h) = (-1) ^ (A.card / 2) := by
  have hs : (rp A u h ^ n).support = A := by
    ext g
    rw [Equiv.Perm.mem_support]
    by_cases hg : g ∈ A
    · rw [((rp_pow h n).1 g hg).1]; simp [hg, h1]
    · rw [(rp_pow h n).2 g hg]; simp [hg]
  have hsq : (rp A u h ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    ext g
    by_cases hg : g ∈ A
    · rw [((rp_pow h _).1 g hg).1, h2]; simp
    · rw [(rp_pow h _).2 g hg]; simp
  refine ⟨hs ▸ Equiv.Perm.two_dvd_card_support hsq, ?_⟩
  have h3 := sign_invol hsq
  rw [hs, map_pow, Int.units_pow_eq_pow_mod_two, hn, pow_one] at h3
  exact h3

lemma cube_one {e : ℤˣ} (h : e ^ 3 = 1) : e = 1 := by
  rw [Int.units_pow_eq_pow_mod_two] at h; simpa using h

lemma card_right (T : Subgroup G) {A : Finset G} (h : ∀ g ∈ A, ∀ t ∈ T, g * t ∈ A) :
    Nat.card T ∣ A.card := by
  classical
  let π : G → G ⧸ T := fun g => (g : G ⧸ T)
  have hc : A.card = ∑ q ∈ A.image π, Nat.card T := by
    rw [Finset.card_eq_sum_card_image π A]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq
    have h1 : ((A.filter fun g' => π g' = π g : Finset G) : Set G) = (fun t => g * t) '' (T : Set G) := by
      ext g'
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨-, h2⟩
        exact ⟨g⁻¹ * g', QuotientGroup.eq.1 h2.symm, by simp⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨h g hg t ht, QuotientGroup.mk_mul_of_mem _ ht⟩
    rw [← Set.ncard_coe_finset, h1, Set.ncard_image_of_injective _ (mul_right_injective g)]
    rfl
  rw [hc, Finset.sum_const, smul_eq_mul]
  exact Dvd.intro_left _ rfl

namespace Setup
variable (H : Setup a x)
include H

lemma V_D {d g : G} (hd : d ∈ H.D) : d * g ∈ H.V ↔ g ∈ H.V := by
  rw [H.mem_V, H.mem_V, H.D_C_iff hd]

/-- An element centralised by `x` and inverted by `a` has square one. -/
lemma invol {p : G} (hx : p * x = x * p) (ha : a * p * a = p⁻¹) : p * p = 1 := by
  have h1 : a * p = p⁻¹ * a := by rw [← ha, H.aa]
  have h1' : a * p⁻¹ = p * a := by
    rw [← ha]; simp only [← mul_assoc, H.a2, one_mul]
  have hx' : p⁻¹ * x = x * p⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_assoc, mul_inv_cancel, mul_one]
  have h2 : a * x * p = p⁻¹ * (a * x) := by rw [mul_assoc, ← hx, ← mul_assoc, h1, mul_assoc]
  have h3 : a * x * p⁻¹ = p * (a * x) := by rw [mul_assoc, ← hx', ← mul_assoc, h1', mul_assoc]
  have h4 : a * x * (a * x) * (a * x) * p = p⁻¹ * (a * x * (a * x) * (a * x)) := by
    generalize a * x = u at h2 h3
    calc u * u * u * p = u * u * (u * p) := by group
      _ = u * (u * p⁻¹) * u := by rw [h2]; group
      _ = u * p * u * u := by rw [h3]; group
      _ = _ := by rw [h2]; group
  rw [H.t3, one_mul, mul_one] at h4
  nth_rw 1 [h4]; simp

/-- Every edge set closed in `V` that contains all sites is `V`. -/
lemma full {A : Finset G} (hA : TC a x A)
    (hcl : ∀ g ∈ A, g ∈ H.V → g * a ∈ H.V → g * a ∈ A)
    (hs : ∀ d ∈ H.D, d * x⁻¹ ∈ A) : H.V ⊆ A := by
  intro g hg
  by_contra hn
  have h1 := H.univ (A := {g | g ∈ H.V ∧ g ∉ A}) ⟨g, hg, hn⟩ (by
    rintro g ⟨hg, hn⟩
    have hv : g * a ∈ H.V := by
      rw [H.mem_V]
      intro h
      obtain ⟨d, hd, rfl⟩ := (H.site_iff (H.mem_V.1 hg)).1 h
      exact hn (hs d hd)
    exact ⟨hv, fun h => hn (by
      have := hcl _ h hv (by rwa [H.aa]); rwa [H.aa] at this)⟩) (by
    rintro g ⟨hg, hn⟩
    exact ⟨H.TC_V g hg, fun h => hn ((H.TC_iff hA).1 h)⟩) 1
  exact H.one_notMem_V h1.1

end Setup

namespace Comp
variable {H : Setup a x} {K : Finset G} (C : Comp H K)
include C

lemma cl_iff {g : G} (hg : g ∈ H.V) (hga : g * a ∈ H.V) : g * a ∈ K ↔ g ∈ K :=
  ⟨fun h => by have := C.cl _ h (by rwa [H.aa]); rwa [H.aa] at this, fun h => C.cl g h hga⟩

lemma step {g : G} (hg : g ∈ H.V) (hgx : g * x ∈ H.V) : g * x ∈ K ↔ g ∈ K := by
  rw [← H.aat g] at hgx ⊢
  rw [H.TC_iff H.TC_V] at hgx
  rw [H.TC_iff C.tc, C.cl_iff hg hgx]

lemma tr {d : G} (hd : d ∈ H.D) : Comp H (tr d K) := by
  have hd' := H.D.inv_mem hd
  have h1 : ∀ e ∈ H.D, ∀ A : Finset G, TC a x A →
      (∀ g ∈ A, g ∈ H.V → g * a ∈ H.V → g * a ∈ A) →
      ∀ g ∈ Zigzag.tr e A, g ∈ H.V → g * a ∈ H.V → g * a ∈ Zigzag.tr e A := by
    intro e he A _ hA' g hg h1 h2
    rw [mem_tr] at hg ⊢
    rw [← mul_assoc]
    exact hA' _ hg ((H.V_D (H.D.inv_mem he)).2 h1) (by
      rw [mul_assoc]; exact (H.V_D (H.D.inv_mem he)).2 h2)
  refine ⟨C.ne.image _, fun g hg => ?_, tr_TC C.tc, fun g hg hv => ?_, ?_⟩
  · rw [mem_tr] at hg; exact (H.V_D hd').1 (C.sub hg)
  · rw [mem_tr] at hg ⊢
    rw [← mul_assoc]
    exact C.cl _ hg (by rw [mul_assoc]; exact (H.V_D hd').2 hv)
  · rintro A hA hA' ⟨g, hg⟩
    rw [Finset.mem_inter, mem_tr] at hg
    have := C.conn (Zigzag.tr d⁻¹ A) (tr_TC hA) (h1 _ hd' A hA hA')
      ⟨d⁻¹ * g, Finset.mem_inter.2 ⟨by rw [mem_tr]; simpa using hg.1, hg.2⟩⟩
    intro h hh
    rw [mem_tr] at hh
    have := this hh
    rw [mem_tr] at this; simpa using this

lemma eq {K' : Finset G} (C' : Comp H K') (h : (K ∩ K').Nonempty) : K = K' :=
  Finset.Subset.antisymm
    (C.conn K' C'.tc (fun g hg _ hv => C'.cl g hg hv) (by rwa [Finset.inter_comm]))
    (C'.conn K C.tc (fun g hg _ hv => C.cl g hg hv) h)

/-- An element of `D` that sends one point of `K` into `K` preserves `K`. -/
lemma stab {d g : G} (hd : d ∈ H.D) (hg : g ∈ K) (hdg : d * g ∈ K) (h : G) :
    d * h ∈ K ↔ h ∈ K := by
  have := C.eq (C.tr hd) ⟨d * g, Finset.mem_inter.2 ⟨hdg, mem_tr.2 (by simpa using hg)⟩⟩
  nth_rw 1 [this]
  rw [mem_tr]; simp

variable (hx1 : x⁻¹ ∈ K)
include hx1

/-- The powers of `x` just after a site. -/
lemma pow_mem {r : ℕ} (hr : ∀ i, 0 < i → i < r → x ^ i ∉ H.D) {j : ℕ} (h1 : 1 ≤ j)
    (h3 : j + 3 ≤ r) : (x ^ j)⁻¹ ∈ K := by
  have hV : ∀ j, 1 ≤ j → j + 3 ≤ r → (x ^ j)⁻¹ ∈ H.V := by
    intro j h1 h3
    rw [H.mem_V]
    rintro ⟨d, hd, h | h | h⟩
    · exact hr j (by omega) (by omega) (mem_eq (H.D.inv_mem hd) (by rw [← h]; group))
    · exact hr (j + 1) (by omega) (by omega) (mem_eq (H.D.inv_mem hd) (by
        rw [pow_succ', ← inv_inv (x ^ j), h]; group))
    · exact hr (j + 2) (by omega) (by omega) (mem_eq (H.D.inv_mem hd) (by
        rw [pow_succ', pow_succ', ← inv_inv (x ^ j), h]; group))
  induction j, h1 using Nat.le_induction with
  | base => simpa using hx1
  | succ j hj ih =>
    have e : (x ^ (j + 1))⁻¹ * x = (x ^ j)⁻¹ := by rw [pow_succ']; group
    rw [← C.step (hV _ (by omega) h3) (by rw [e]; exact hV _ hj (by omega)), e]
    exact ih (by omega)

/-- The site at the end of the run of powers of `x`. -/
lemma last_site {r : ℕ} (hr : ∀ i, 0 < i → i < r → x ^ i ∉ H.D) (h4 : 4 ≤ r) :
    (x ^ r)⁻¹ * (zz a x)⁻¹ * x⁻¹ ∈ K := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r by omega)
  have h1 := C.pow_mem hx1 hr (j := q) (by omega) (by omega)
  have e : (x ^ (q + 3))⁻¹ * (x * x * a) * (a * x) = (x ^ q)⁻¹ := by
    rw [← mul_assoc _ (x * x) a, H.aat, pow_add]; group
  rwa [← H.TC_iff C.tc, mul_assoc (x ^ (q + 3))⁻¹, ← H.xx_a, e]

lemma exists_off (hKV : K ≠ H.V) : ∃ d ∈ H.D, d * x⁻¹ ∉ K := by
  by_contra h
  push Not at h
  exact hKV (Finset.Subset.antisymm C.sub (H.full C.tc (fun g hg _ hv => C.cl g hg hv) h))

/-- Every point of `V` lies in a translate of `K`. -/
lemma translate {g : G} (hg : g ∈ H.V) : ∃ d ∈ H.D, d * g ∈ K := by
  classical
  have := H.full (A := Finset.univ.filter fun g => ∃ d ∈ H.D, d * g ∈ K) (by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨d, hd, h⟩ := hg
    exact ⟨d, hd, by rw [← mul_assoc]; exact C.tc _ h⟩) (by
    intro g hg _ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨d, hd, h⟩ := hg
    exact ⟨d, hd, by
      rw [← mul_assoc]; exact C.cl _ h (by rw [mul_assoc]; exact (H.V_D hd).2 hv)⟩) (by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨d⁻¹, H.D.inv_mem hd, by simpa using hx1⟩) hg
  simpa using this

end Comp

namespace Setup
variable (H : Setup a x)
include H

omit [DecidableEq G] in
/-- A central involution among the powers of `x`: the number of elements is divisible by 8. -/
lemma eight {p : G} {r : ℕ} (hp : p = x ^ r) (hr : r % 2 = 1) (hp1 : p ≠ 1) (hp2 : p * p = 1)
    (hc : ∀ g, p * g = g * p) : 8 ∣ Fintype.card G := by
  classical
  let P := Subgroup.zpowers p
  have hP2 : Nat.card P = 2 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by rw [pow_two]; exact hp2) hp1
  let f : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G (G ⧸ P))
  have hfp : f p = 1 := by
    have : MulAction.toPermHom G (G ⧸ P) p = 1 := by
      ext q
      induction q using QuotientGroup.induction_on with
      | H g =>
        change ((p * g : G) : G ⧸ P) = g
        rw [hc]; exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers p)
    simp only [f, MonoidHom.comp_apply, this, map_one]
  have hfx : f x = 1 := by
    rw [hp, map_pow, Int.units_pow_eq_pow_mod_two, hr, pow_one] at hfp; exact hfp
  have hft : f (a * x) = 1 := cube_one (by
    rw [← map_pow, pow_succ, pow_two, H.t3, map_one])
  have hfa : f a = 1 := by rwa [map_mul, hfx, mul_one] at hft
  let σ := MulAction.toPermHom G (G ⧸ P) a
  have hσ : σ ^ 2 = 1 := by rw [← map_pow, pow_two, H.a2, map_one]
  have hsup : σ.support = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro q
    rw [Equiv.Perm.mem_support]
    induction q using QuotientGroup.induction_on with
    | H g =>
      intro h
      have h : ((a * g : G) : G ⧸ P) = g := h
      have h1 := QuotientGroup.eq.1 h
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h1
      have h2 : p ^ n * g⁻¹ = g⁻¹ * p ^ n :=
        ((show Commute p g⁻¹ from hc g⁻¹).zpow_left n)
      have h3 : a = p ^ n := by
        rw [← H.ai]
        calc a⁻¹ = g * ((a * g)⁻¹ * g) * g⁻¹ := by group
          _ = _ := by rw [← hn, mul_assoc, h2]; group
      exact H.a_notMem_x (by
        rw [h3, hp]; exact Subgroup.zpow_mem _ (Subgroup.npow_mem_zpowers _ _) _)
  have h1 : Equiv.Perm.sign σ = (-1) ^ (σ.support.card / 2) :=
    sign_invol hσ
  rw [show Equiv.Perm.sign σ = 1 from hfa, hsup, Finset.card_univ] at h1
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup P
  rw [hP2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2
  have h3 := H.card4
  rw [Nat.card_eq_fintype_card] at h3
  rcases Nat.even_or_odd (Fintype.card (G ⧸ P) / 2) with h | h
  · rw [Nat.even_iff] at h; omega
  · rw [h.neg_one_pow] at h1; exact absurd h1 (by decide)

end Setup

namespace Comp
variable {H : Setup a x} {K : Finset G} (C : Comp H K) (hx1 : x⁻¹ ∈ K)
include C hx1

/-- Some nontrivial power of `x` lies in `D`. -/
lemma caseB {r : ℕ} (hr : ∀ i, 0 < i → i < r → x ^ i ∉ H.D) (h4 : 4 ≤ r) (hrs : r < orderOf x)
    (hD : x ^ r ∈ H.D) (h6 : (K.card + 3 * (H.sites K).card) % 12 = 6) : False := by
  classical
  have hs := H.s4
  obtain ⟨p, hp⟩ : ∃ p, p = x ^ r := ⟨_, rfl⟩
  have hpD : p ∈ H.D := hp ▸ hD
  have hpx : p * x = x * p := by rw [hp, ← pow_succ, ← pow_succ']
  have hp1 : p ≠ 1 := fun h => by
    rw [hp] at h
    exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)) (by omega)
  have hp2 : p * p = 1 := by
    obtain ⟨i, h | h⟩ := hpD
    · exact H.invol hpx (H.a_inv_rot h)
    · rw [h, ← mul_assoc, mul_assoc _ a, H.a_zpow, ← mul_assoc, H.aa, ← zpow_add]; simp
  have h2r : 2 * r = orderOf x := by
    have h1 : orderOf x ∣ 2 * r := orderOf_dvd_of_pow_eq_one (by
      rw [two_mul, pow_add, ← hp, hp2])
    obtain ⟨m, hm⟩ := h1
    have : m < 2 := by
      by_contra hcon
      have := Nat.mul_le_mul_left (orderOf x) (not_lt.1 hcon)
      omega
    interval_cases m <;> omega
  have hrodd : r % 2 = 1 := by omega
  obtain ⟨i, h | h⟩ := hpD
  swap
  · -- a reflection: then `x ^ 12 = 1`
    have h1 : p * zz a x * p = (zz a x)⁻¹ := by
      have : p * zz a x = (zz a x)⁻¹ * p := by
        have c : zz a x ^ i * (zz a x)⁻¹ = (zz a x)⁻¹ * zz a x ^ i := by group
        rw [h, mul_assoc, show a * zz a x = (zz a x)⁻¹ * a by rw [← H.a_z, H.aa], ← mul_assoc,
          c, mul_assoc]
      rw [this, mul_assoc, hp2, mul_one]
    have hpx' : p * x⁻¹ = x⁻¹ * p := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hpx]; simp
    have h2 : p * a * p = x * x * x * a * (x * x * x) := by
      have h3 : p * zz a x * p = x⁻¹ * (p * a * p) * x⁻¹ * x⁻¹ := by
        rw [H.z_eq]
        calc p * (x⁻¹ * a * x⁻¹ * x⁻¹) * p = (p * x⁻¹) * a * x⁻¹ * (x⁻¹ * p) := by group
          _ = x⁻¹ * p * a * (x⁻¹ * p) * x⁻¹ := by rw [← hpx', hpx']; simp only [mul_assoc, hpx']
          _ = x⁻¹ * p * a * (p * x⁻¹) * x⁻¹ := by rw [hpx']
          _ = _ := by group
      rw [h1, ← H.xx_ax] at h3
      calc p * a * p = x * (x⁻¹ * (p * a * p) * x⁻¹ * x⁻¹) * x * x := by group
        _ = _ := by rw [← h3]; group
    have h3 : (x * x * x * a * (x * x * x)) * (x * x * x * a * (x * x * x)) = 1 := by
      rw [← h2]
      calc p * a * p * (p * a * p) = p * a * (p * p) * a * p := by group
        _ = 1 := by rw [hp2, mul_one, mul_assoc p, H.a2, mul_one, hp2]
    have h5 : a * x ^ 6 * a = (x ^ 6)⁻¹ := by
      have h4 : x ^ 6 = x * x * x * (x * x * x) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [h4]
      generalize x * x * x = y at h3
      calc a * (y * y) * a = y⁻¹ * ((y * a * y) * (y * a * y)) * y⁻¹ := by group
        _ = _ := by rw [h3]; group
    have h7 := H.invol (by rw [← pow_succ, ← pow_succ']) h5
    rw [← pow_add] at h7
    have h8 := orderOf_dvd_of_pow_eq_one h7
    have h9 := Nat.le_of_dvd (by norm_num) h8
    have h10 : orderOf x = 10 := by omega
    rw [h10] at h8; omega
  -- `p` is central
  have hpa : p * a = a * p := by
    have h1 := H.a_inv_rot h
    rw [inv_eq_of_mul_eq_one_left hp2] at h1
    nth_rw 1 [← h1]; rw [H.aa]
  have hc : ∀ g, p * g = g * p := by
    have : Subgroup.centralizer {p} = ⊤ := by
      rw [eq_top_iff, ← H.gen, Subgroup.closure_le]
      rintro g (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exacts [hpa.symm, hpx.symm]
    intro g
    have h1 : g ∈ Subgroup.centralizer {p} := this ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_singleton_iff.1 h1).symm
  have hpa1 : p ≠ a := fun h => H.a_notMem_x (by
    rw [← h, hp]; exact Subgroup.npow_mem_zpowers _ _)
  have hpinv : p⁻¹ = p := inv_eq_of_mul_eq_one_left hp2
  have hlast := C.last_site hx1 hr h4
  rw [← hp, hpinv] at hlast
  have hpzD : p * (zz a x)⁻¹ ∈ H.D := H.D.mul_mem (hp ▸ hD) (H.D.inv_mem H.z_mem)
  have h8 := H.eight hp hrodd hp1 hp2 hc
  -- `p` preserves `K`
  have hpK : ∀ g, p * g ∈ K ↔ g ∈ K := by
    by_contra hpK
    have hno : ∀ g ∈ K, p * g ∉ K := fun g hg hpg => hpK (C.stab (hp ▸ hD) hg hpg)
    have hcov : ∀ g : G, ∃ d ∈ H.D, ∃ n : ℕ, g * x ^ n = d := by
      intro g
      by_contra hcon
      push Not at hcon
      have hV : ∀ n : ℕ, g * x ^ n ∈ H.V := by
        intro n
        rw [H.mem_V]
        have hback : ∀ e j : ℕ, g * x ^ (n + (orderOf x * j - e)) * x ^ e
            = g * x ^ (n + (orderOf x * j - e) + e) := fun e j => by rw [mul_assoc, ← pow_add]
        rintro ⟨d, hd, h | h | h⟩
        · exact hcon d hd n h
        · refine hcon d hd (n + (orderOf x - 1)) ?_
          have : x ^ (orderOf x - 1) = x⁻¹ := by
            rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
          rw [pow_add, ← mul_assoc, h, this]; group
        · refine hcon d hd (n + (orderOf x - 2)) ?_
          have : x ^ (orderOf x - 2) = (x * x)⁻¹ := by
            rw [eq_inv_iff_mul_eq_one, ← pow_two, ← pow_add, Nat.sub_add_cancel (by omega),
              pow_orderOf_eq_one]
          rw [pow_add, ← mul_assoc, h, this]; group
      obtain ⟨d, hd, hdg⟩ := C.translate hx1 (g := g) (by simpa using hV 0)
      have hall : ∀ n : ℕ, d * (g * x ^ n) ∈ K := by
        intro n
        induction n with
        | zero => simpa using hdg
        | succ n ih =>
          have h1 := (H.V_D hd).2 (hV n)
          have h2 := (H.V_D hd).2 (hV (n + 1))
          rw [pow_succ, ← mul_assoc, ← mul_assoc] at h2 ⊢
          rw [← mul_assoc] at ih h1
          exact (C.step h1 h2).2 ih
      have := hall r
      rw [← hp, ← hc g, ← mul_assoc, ← hc d, mul_assoc] at this
      exact hno _ hdg this
    -- so `D` is transitive on the cosets of `x`
    let X := Subgroup.zpowers x
    let b : G ⧸ X := ((1 : G) : G ⧸ X)
    have horb : MulAction.orbit H.D b = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨d, hd, n, hn⟩ := hcov g
        refine ⟨⟨d, hd⟩, ?_⟩
        change ((d * 1 : G) : G ⧸ X) = g
        rw [mul_one, ← hn]
        exact QuotientGroup.mk_mul_of_mem _ (Subgroup.npow_mem_zpowers _ _)
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H.D b
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, horb,
      Nat.card_univ, H.card_D] at h1
    have h2 : 2 ∣ Nat.card (MulAction.stabilizer H.D b) := by
      let q : MulAction.stabilizer H.D b := ⟨⟨p, hp ▸ hD⟩, by
        rw [MulAction.mem_stabilizer_iff]
        change ((p * 1 : G) : G ⧸ X) = ((1 : G) : G ⧸ X)
        rw [hc]; exact QuotientGroup.mk_mul_of_mem _ (hp ▸ Subgroup.npow_mem_zpowers _ _)⟩
      have hq : orderOf q = 2 := orderOf_eq_prime
        (by rw [pow_two]; exact Subtype.ext (Subtype.ext hp2))
        (fun h => hp1 (congrArg (fun q => (q.1.1 : G)) h))
      rw [← hq]; exact orderOf_dvd_natCard q
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup X
    rw [Nat.card_eq_fintype_card, Nat.card_zpowers] at h3
    have h5 : 4 ∣ Nat.card (G ⧸ X) := by
      rw [h3, ← h2r] at h8
      have h9 : 4 ∣ Nat.card (G ⧸ X) * r := by
        obtain ⟨c, hc⟩ := h8
        exact ⟨c, by nlinarith⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_right (by
        rw [show 4 = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))) h9)
    obtain ⟨k, hk⟩ : ∃ k, orderOf (zz a x) = 4 * k := by
      obtain ⟨c, hc⟩ := h5
      obtain ⟨e, he⟩ := h2
      rw [hc, he] at h1
      exact ⟨c * e, by nlinarith⟩
    have hk0 : 0 < orderOf (zz a x) := orderOf_pos _
    have hz2 : p = zz a x ^ (2 * k) := by
      have e1 : ((orderOf (zz a x) : ℕ) : ℤ) ∣ 2 * i := by
        rw [orderOf_dvd_iff_zpow_eq_one, two_mul, zpow_add, ← h, hp2]
      have e2 : ¬ ((orderOf (zz a x) : ℕ) : ℤ) ∣ i := by
        rw [orderOf_dvd_iff_zpow_eq_one, ← h]; exact hp1
      rw [hk] at e1 e2
      obtain ⟨m, hm⟩ := e1
      have e3 : i = 2 * k * m := by push_cast at hm; linarith
      have e4 : m % 2 = 1 := by
        by_contra h0
        apply e2
        refine ⟨m / 2, ?_⟩
        rw [e3]; push_cast
        have : m = 2 * (m / 2) := by omega
        nth_rw 1 [this]; ring
      have e5 : ((orderOf (zz a x) : ℕ) : ℤ) ∣ i - 2 * k := by
        rw [hk, e3]
        refine ⟨m / 2, ?_⟩
        have : m = 2 * (m / 2) + 1 := by omega
        nth_rw 1 [this]; push_cast; ring
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, ← h, mul_inv_eq_one] at e5
      rw [e5]; exact_mod_cast rfl
    have hq : ∀ n : ℕ, ∀ g ∈ K, (p * (zz a x)⁻¹) ^ n * g ∈ K := by
      intro n
      induction n with
      | zero => intro g hg; simpa using hg
      | succ n ih =>
        intro g hg
        rw [pow_succ, mul_assoc]
        exact ih _ ((C.stab hpzD hx1 hlast g).2 hg)
    have h9 := hq (2 * k) _ hx1
    rw [(show Commute p (zz a x)⁻¹ from hc _).mul_pow, pow_mul, pow_two, hp2, one_pow, one_mul,
      inv_pow, ← hz2, hpinv] at h9
    exact hno _ hx1 h9
  -- the inner edges come in fours
  let I := K.filter fun g => g * a ∈ K
  have hap : a * p ≠ 1 := fun h => hpa1 (by
    rw [mul_eq_one_iff_eq_inv, hpinv] at h; exact h.symm)
  let T : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = a ∨ g = p ∨ g = a * p}
      one_mem' := Or.inl rfl
      mul_mem' := by
        have e1 : a * (a * p) = p := by rw [← mul_assoc, H.a2, one_mul]
        have e2 : p * (a * p) = a := by rw [← mul_assoc, hpa, mul_assoc, hp2, mul_one]
        have e3 : a * p * a = p := by rw [mul_assoc, hpa, e1]
        have e4 : a * p * p = a := by rw [mul_assoc, hp2, mul_one]
        have e5 : a * p * (a * p) = 1 := by rw [← mul_assoc, e3, hp2]
        rintro g h (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, one_mul, mul_one, H.a2, hp2, hpa, e1, e2, e3, e4, e5,
            true_or, or_true]
      inv_mem' := by
        rintro g (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq, inv_one, H.ai, hpinv, mul_inv_rev, hpa, true_or, or_true] }
  have hT : Nat.card T = 4 := by
    have : ((T : Set G)) = (({1, a, p, a * p} : Finset G) : Set G) := by
      ext g; simp [T]
    change (T : Set G).ncard = 4
    rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · rw [Finset.mem_singleton]; intro h; exact H.a1 (by simpa using h.symm)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpa1.symm, fun h => hp1 (by simpa using h.symm)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨H.a1.symm, hp1.symm, hap.symm⟩
  have hIa : ∀ g ∈ I, g * a ∈ I := fun g hg => by
    simp only [I, Finset.mem_filter, H.aa] at hg ⊢; exact hg.symm
  have hIp : ∀ g ∈ I, g * p ∈ I := fun g hg => by
    simp only [I, Finset.mem_filter] at hg ⊢
    rw [← hc, hpK, mul_assoc, hpK]; exact hg
  have h4I : 4 ∣ I.card := by
    rw [← hT]
    refine card_right T fun g hg t ht => ?_
    rcases ht with rfl | rfl | rfl | rfl
    · simpa using hg
    · exact hIa g hg
    · exact hIp g hg
    · rw [← mul_assoc]; exact hIp _ (hIa g hg)
  have hIs : I.card + (H.sites K).card = K.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := K) (fun g => g * a ∈ K)]
    congr 2
    ext g
    simp only [Setup.sites, Finset.mem_filter]
    exact and_congr_right fun hg => ⟨fun h h' => h (C.sub h'), fun h h' => h (C.cl g hg h')⟩
  omega

/-- No nontrivial power of `x` lies in `D`. -/
lemma caseA (hr : ∀ i, 0 < i → i < orderOf x → x ^ i ∉ H.D) (hKV : K ≠ H.V) : False := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = orderOf x := ⟨_, rfl⟩
  rw [← hs] at hr
  have hs4 := H.s4
  have hs6 := H.order_ge
  rw [← hs] at hs4 hs6
  have hxs : x ^ s = 1 := by rw [hs, pow_orderOf_eq_one]
  obtain ⟨z, hz⟩ : ∃ z, z = zz a x := ⟨_, rfl⟩
  have hzD : ∀ i : ℤ, z ^ i ∈ H.D := fun i => hz ▸ H.zpow_mem i
  -- `z` preserves `K`
  have hzK : ∀ (i : ℤ) (g : G), z ^ i * g ∈ K ↔ g ∈ K := by
    have h1 := C.last_site hx1 hr (by omega)
    rw [hxs, inv_one, one_mul, ← hz] at h1
    have h2 : ∀ g, z⁻¹ * g ∈ K ↔ g ∈ K :=
      C.stab (by simpa using hzD (-1)) hx1 h1
    have h3 : ∀ g, z * g ∈ K ↔ g ∈ K := fun g => by rw [← h2 (z * g)]; simp
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => intro g; rw [zpow_add_one, mul_assoc, ih, h3]
    | pred i ih => intro g; rw [zpow_sub_one, mul_assoc, ih, h2]
  have hrot : ∀ d ∈ H.D, d * x⁻¹ ∈ K → ∃ i : ℤ, d = z ^ i := by
    rintro d ⟨i, h | h⟩ hd
    · exact ⟨i, by rw [h, hz]⟩
    · exfalso
      rw [h, ← hz, mul_assoc, hzK] at hd
      obtain ⟨e, ⟨j, he | he⟩, hn⟩ := C.exists_off hx1 hKV
      · rw [he, ← hz, hzK] at hn; exact hn hx1
      · rw [he, ← hz, mul_assoc, hzK] at hn; exact hn hd
  have hsite : ∀ g ∈ K, g * a ∉ H.V ↔ ∃ i : ℤ, g = z ^ i * x⁻¹ := by
    intro g hg
    rw [H.mem_V, not_not, H.site_iff (H.mem_V.1 (C.sub hg))]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, rfl⟩ := hrot d hd hg
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, hzD i, rfl⟩
  -- the long cycle and the rest
  let lo : G → Prop := fun g => ∃ i : ℤ, ∃ j : ℕ, 1 ≤ j ∧ j + 3 ≤ s ∧ g = z ^ i * (x ^ j)⁻¹
  have hloK : ∀ g, lo g → g ∈ K := by
    rintro _ ⟨i, j, h1, h2, rfl⟩
    rw [hzK]; exact C.pow_mem hx1 hr h1 h2
  let L := K.filter lo
  let F := K.filter fun g => ¬ lo g
  have mL : ∀ g, g ∈ L ↔ lo g := fun g => by
    simp only [L, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hloK g h, h⟩⟩
  have hFa : ∀ g ∈ F, g * a ∈ K := by
    intro g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    refine C.cl g hg ?_
    by_contra h
    obtain ⟨i, rfl⟩ := (hsite g hg).1 h
    exact hl ⟨i, 1, le_rfl, by omega, by simp⟩
  have hFx : ∀ g ∈ F, g * x ∈ F := by
    intro g hg
    have h1 := hFa g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    refine Finset.mem_filter.2 ⟨by rw [← H.aat]; exact C.tc _ h1, ?_⟩
    rintro ⟨i, j, h2, h3, h4⟩
    have h5 : g = z ^ i * (x ^ (j + 1))⁻¹ := by
      rw [pow_succ', mul_inv_rev, ← mul_assoc, ← h4]; simp
    by_cases h6 : j + 4 ≤ s
    · exact hl ⟨i, j + 1, by omega, by omega, h5⟩
    · have h7 : (x ^ (j + 1))⁻¹ = x * x := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_add, show j + 1 + 2 = s by omega, hxs]
      rw [h7] at h5
      exact H.mem_V.1 (C.sub hg) ⟨_, hzD i, Or.inr (Or.inr h5)⟩
  let I := K.filter fun g => g * a ∈ K
  have hIa : ∀ g ∈ I, g * a ∈ I := fun g hg => by
    simp only [I, Finset.mem_filter, H.aa] at hg ⊢; exact hg.symm
  let τ := rp K (a * x) C.tc
  let α := rp I a hIa
  let φ := rp F x hFx
  have sτ : Equiv.Perm.sign τ = 1 := cube_one (by
    rw [← map_pow]
    have : τ ^ 3 = 1 := by
      ext g
      by_cases hg : g ∈ K
      · rw [((rp_pow C.tc 3).1 g hg).1, pow_succ, pow_two, H.t3]; simp
      · rw [(rp_pow C.tc 3).2 g hg]; simp
    rw [this, map_one])
  obtain ⟨hI2, sα⟩ := rp_sign hIa 1 rfl (by simpa using H.a1) (by simpa [pow_two] using H.a2)
  obtain ⟨hF2, sφ⟩ := rp_sign hFx (s / 2) (by omega)
    (fun h => absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)) (by omega))
    (by rw [show 2 * (s / 2) = s by omega, hxs])
  let ψ := τ * α * φ⁻¹
  have hψF : ∀ g ∈ L, φ⁻¹ g = g := by
    intro g hg
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (rp_out hFx fun h => (Finset.mem_filter.1 h).2 ((mL g).1 hg)).symm
  have p1 : ∀ (i : ℤ) (j : ℕ), 1 ≤ j → j + 4 ≤ s →
      ψ (z ^ i * (x ^ (j + 1))⁻¹) = z ^ i * (x ^ j)⁻¹ := by
    intro i j h1 h2
    have e : z ^ i * (x ^ (j + 1))⁻¹ * x = z ^ i * (x ^ j)⁻¹ := by rw [pow_succ']; group
    have hl : lo (z ^ i * (x ^ (j + 1))⁻¹) := ⟨i, j + 1, by omega, by omega, rfl⟩
    have hk := hloK _ hl
    have hk' := hloK (z ^ i * (x ^ j)⁻¹) ⟨i, j, h1, by omega, rfl⟩
    have hga : z ^ i * (x ^ (j + 1))⁻¹ * a ∈ K := by
      rw [← e, ← H.aat, H.TC_iff C.tc] at hk'; exact hk'
    change τ (α (φ⁻¹ _)) = _
    rw [hψF _ ((mL _).2 hl), rp_in hIa (Finset.mem_filter.2 ⟨hk, hga⟩), rp_in C.tc hga, H.aat, e]
  have p2 : ∀ i : ℤ, ψ (z ^ i * x⁻¹) = z ^ i * x⁻¹ * (a * x) := by
    intro i
    have hl : lo (z ^ i * x⁻¹) := ⟨i, 1, le_rfl, by omega, by simp⟩
    have hk := hloK _ hl
    have hga : z ^ i * x⁻¹ ∉ I := fun h =>
      (hsite _ hk).2 ⟨i, rfl⟩ (C.sub (Finset.mem_filter.1 h).2)
    change τ (α (φ⁻¹ _)) = _
    rw [hψF _ ((mL _).2 hl), rp_out hIa hga, rp_in C.tc hk]
  have p2' : ∀ i : ℤ, z ^ i * x⁻¹ * (a * x) = z ^ (i + 1) * (x ^ (s - 3))⁻¹ := by
    intro i
    have e1 : (x ^ (s - 3))⁻¹ = x * x * x := by
      rw [inv_eq_iff_mul_eq_one, ← pow_two, ← pow_succ, ← pow_add, show s - 3 + (2 + 1) = s by omega,
        hxs]
    have e2 : x⁻¹ * (a * x) = z * (x * x * x) := by
      rw [← mul_assoc, ← H.z_xx, ← hz]; simp only [mul_assoc]
    rw [e1, mul_assoc, e2, zpow_add_one]; simp only [mul_assoc]
  have p3 : ∀ g, g ∉ L → ψ g = g := by
    intro g hg
    change τ (α (φ⁻¹ g)) = g
    by_cases hF : g ∈ F
    · obtain ⟨h, hh⟩ : ∃ h, h = φ⁻¹ g := ⟨_, rfl⟩
      have h1 : φ h = g := by rw [hh]; simp
      have h2 : h ∈ F := by
        by_contra hn
        rw [show φ h = h from rp_out hFx hn] at h1
        exact hn (h1 ▸ hF)
      rw [show φ h = h * x from rp_in hFx h2] at h1
      have h3 := hFa h h2
      rw [← hh, rp_in hIa (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h2).1, h3⟩), rp_in C.tc h3,
        H.aat, h1]
    · have hK : g ∉ K := fun h => by
        by_cases hl : lo g
        · exact hg ((mL g).2 hl)
        · exact hF (Finset.mem_filter.2 ⟨h, hl⟩)
      have h1 : φ⁻¹ g = g := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (rp_out hFx hF).symm
      rw [h1, rp_out hIa fun h => hK (Finset.mem_filter.1 h).1, rp_out C.tc hK]
  have pne : ∀ g, lo g → ψ g ≠ g := by
    rintro _ ⟨i, j, h1, h2, rfl⟩
    rcases Nat.lt_or_ge 1 j with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [p1 i j (by omega) (by omega)]
      intro h
      have := mul_left_cancel h
      rw [inv_inj, pow_succ] at this
      exact H.x1 (by simpa using this.symm)
    · obtain rfl : j = 1 := by omega
      rw [pow_one, p2]; exact (H.gt_ne _).1
  have hsup : ψ.support = L := by
    ext g
    rw [Equiv.Perm.mem_support, mL]
    exact ⟨fun h => by by_contra hn; exact h (p3 g fun hl => hn ((mL g).1 hl)), pne g⟩
  have c1 : ∀ (i : ℤ) (j : ℕ), 1 ≤ j → j + 3 ≤ s →
      ψ.SameCycle (z ^ i * x⁻¹) (z ^ i * (x ^ j)⁻¹) := by
    intro i j h1
    induction j, h1 using Nat.le_induction with
    | base => intro _; rw [pow_one]
    | succ j hj ih =>
      intro h3
      rw [← Equiv.Perm.sameCycle_apply_right, p1 i j hj (by omega)]
      exact ih (by omega)
  have c2 : ∀ i : ℤ, ψ.SameCycle (z ^ i * x⁻¹) (z ^ (i + 1) * x⁻¹) := by
    intro i
    have h1 := c1 (i + 1) (s - 3) (by omega) (by omega)
    rw [← p2', ← p2, Equiv.Perm.sameCycle_apply_right] at h1
    exact h1.symm
  have c3 : ∀ i : ℤ, ψ.SameCycle x⁻¹ (z ^ i * x⁻¹) := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa using Equiv.Perm.SameCycle.refl ψ x⁻¹
    | succ i ih => exact ih.trans (c2 _)
    | pred i ih =>
      have := c2 (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      exact ih.trans this.symm
  have hcyc : ψ.IsCycle := by
    refine ⟨x⁻¹, pne _ ⟨0, 1, le_rfl, by omega, by simp⟩, fun g hg => ?_⟩
    have hg' : lo g := by by_contra hn; exact hg (p3 g fun hl => hn ((mL g).1 hl))
    obtain ⟨i, j, h1, h2, rfl⟩ := hg'
    exact (c3 i).trans (c1 i j h1 h2)
  have sψ := hcyc.sign
  rw [hsup] at sψ
  -- the numbers
  obtain ⟨k, hk⟩ : ∃ k, k = orderOf z := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ orderOf_pos z
  have hzi : ∀ i : ℤ, ∃ n < k, z ^ i = z ^ n := by
    intro i
    refine ⟨(i % k).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos i (by exact_mod_cast hk0 : (0 : ℤ) < k); omega
    · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), hk, zpow_mod_orderOf]
  have hzinj : ∀ n < k, ∀ m < k, z ^ n = z ^ m → n = m := fun n hn m hm h =>
    pow_injOn_Iio_orderOf (by rw [← hk]; exact hn) (by rw [← hk]; exact hm) h
  have hγ : (H.sites K).card = k := by
    have : H.sites K = (Finset.range k).image fun n => z ^ n * x⁻¹ := by
      ext g
      simp only [Setup.sites, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, rfl⟩ := (hsite g h1).1 h2
        obtain ⟨n, hn, e⟩ := hzi i
        exact ⟨n, hn, by rw [e]⟩
      · rintro ⟨n, hn, rfl⟩
        have h1 : z ^ n * x⁻¹ ∈ K := by
          have := hzK n x⁻¹; rw [zpow_natCast] at this; exact this.2 hx1
        exact ⟨h1, (hsite _ h1).2 ⟨n, by rw [zpow_natCast]⟩⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_range]
    intro n hn m hm h
    exact hzinj n (by simpa using hn) m (by simpa using hm) (mul_right_cancel h)
  have hL : L.card = k * (s - 3) := by
    have : L = (Finset.range k ×ˢ Finset.range (s - 3)).image
        fun q => z ^ q.1 * (x ^ (q.2 + 1))⁻¹ := by
      ext g
      rw [mL]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨i, j, h1, h2, rfl⟩
        obtain ⟨n, hn, e⟩ := hzi i
        exact ⟨n, j - 1, ⟨hn, by omega⟩, by rw [e, Nat.sub_add_cancel h1]⟩
      · rintro ⟨n, j, ⟨h1, h2⟩, rfl⟩
        exact ⟨n, j + 1, by omega, by omega, by rw [zpow_natCast]⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    have key : ∀ n j m l : ℕ, j < s - 3 → l < s - 3 → j ≤ l →
        z ^ n * (x ^ (j + 1))⁻¹ = z ^ m * (x ^ (l + 1))⁻¹ → j = l := by
      intro n j m l h1 h2 h3 e
      by_contra hne
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h3
      refine hr c (by omega) (by omega) (mem_eq (h := (z ^ n)⁻¹ * z ^ m)
        (H.D.mul_mem (H.D.inv_mem (by simpa using hzD n)) (by simpa using hzD m)) ?_)
      have e2 : z ^ m = z ^ n * (x ^ (j + 1))⁻¹ * x ^ (j + c + 1) := by rw [e]; group
      rw [e2]; group
    rintro ⟨n, j⟩ h1 ⟨m, l⟩ h2 e
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at h1 h2 e
    have hjl : j = l := by
      rcases le_total j l with h | h
      · exact key n j m l h1.2 h2.2 h e
      · exact (key m l n j h2.2 h1.2 h e.symm).symm
    subst hjl
    rw [hzinj n h1.1 m h2.1 (mul_right_cancel e)]
  have hLF : L.card + F.card = K.card := Finset.card_filter_add_card_filter_not _
  have hIs : I.card + (H.sites K).card = K.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := K) (fun g => g * a ∈ K)]
    congr 2
    ext g
    simp only [Setup.sites, Finset.mem_filter]
    exact and_congr_right fun hg => ⟨fun h h' => h (C.sub h'), fun h h' => h (C.cl g hg h')⟩
  have hsign : Equiv.Perm.sign ψ * Equiv.Perm.sign φ = Equiv.Perm.sign α := by
    have : ψ * φ = τ * α := by simp [ψ]
    rw [← map_mul, this, map_mul, sτ, one_mul]
  rw [sψ, show Equiv.Perm.sign φ = _ from sφ, show Equiv.Perm.sign α = _ from sα] at hsign
  obtain ⟨q, hq⟩ : ∃ q, s = 4 * q + 2 := ⟨s / 4, by omega⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  have hLk : L.card + k = 4 * (k * (q + 1)) := by
    rw [hL, hq, show 4 * (q + 1) + 2 - 3 = 4 * q + 3 by omega]; ring
  have par : ∀ n : ℕ, ((-1 : ℤˣ)) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, ite_eq_left (Nat.even_iff.1 h)]
    · rw [h.neg_one_pow, ite_eq_right (by rw [Nat.odd_iff.1 h]; norm_num)]
  rw [par, par, par] at hsign
  split_ifs at hsign <;> first | omega | exact absurd hsign (by decide)

end Comp

namespace Setup
variable (H : Setup a x)
include H

theorem no_comp {Q : Finset G} (C : Comp H Q) (hQ : Q ≠ H.V) (hs : (H.sites Q).Nonempty)
    (h6 : (Q.card + 3 * (H.sites Q).card) % 12 = 6) : False := by
  obtain ⟨g, hg⟩ := hs
  obtain ⟨hgQ, hga⟩ := Finset.mem_filter.1 hg
  rw [H.mem_V, not_not] at hga
  obtain ⟨d, hd, rfl⟩ := (H.site_iff (H.mem_V.1 (C.sub hgQ))).1 hga
  have hd' := H.D.inv_mem hd
  have C' := C.tr hd'
  have hx1 : x⁻¹ ∈ tr d⁻¹ Q := by rw [mem_tr, inv_inv]; exact hgQ
  have hKV : tr d⁻¹ Q ≠ H.V := by
    intro h
    apply hQ
    have h1 : Q.card = H.V.card := by rw [← h, card_tr]
    exact Finset.eq_of_subset_of_card_le C.sub h1.ge
  have hsit : H.sites (tr d⁻¹ Q) = tr d⁻¹ (H.sites Q) := by
    ext g
    simp only [sites, Finset.mem_filter, mem_tr, inv_inv]
    rw [mul_assoc, H.V_D hd]
  have h6' : ((tr d⁻¹ Q).card + 3 * (H.sites (tr d⁻¹ Q)).card) % 12 = 6 := by
    rw [hsit, card_tr, card_tr]; exact h6
  classical
  have hex : ∃ r, 0 < r ∧ x ^ r ∈ H.D :=
    ⟨orderOf x, orderOf_pos x, by rw [pow_orderOf_eq_one]; exact H.D.one_mem⟩
  obtain ⟨h0, hD⟩ := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < Nat.find hex → x ^ i ∉ H.D := fun i h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  have hle : Nat.find hex ≤ orderOf x := Nat.find_min' hex
    ⟨orderOf_pos x, by rw [pow_orderOf_eq_one]; exact H.D.one_mem⟩
  generalize Nat.find hex = r at h0 hD hmin hle
  rcases hle.lt_or_eq with h | rfl
  · refine C'.caseB hx1 hmin ?_ h hD h6'
    by_contra hlt
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact H.x_notMem (by simpa using hD)
    · exact H.xx_notMem (by simpa [pow_two] using hD)
    · exact H.xxx_notMem (by simpa [pow_succ] using hD)
  · exact C'.caseA hx1 hmin hKV

/-- The Hamilton cycle. -/
theorem hamilton :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, x} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h : ∃ J, Tree H J
  · obtain ⟨J, T⟩ := h; exact H.hamilton_of_tree T
  · obtain ⟨Q, C, h1, h2, h3⟩ := H.exists_comp h
    exact (H.no_comp C h1 h2 h3).elim

end Setup
end Zigzag
