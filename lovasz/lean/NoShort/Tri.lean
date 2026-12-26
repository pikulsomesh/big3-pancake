import NoShort.Rep
import HardCase.LoopGroup

/-! The triangle group `Δ(3, m, l)`, given by generators and relations, and the facts about it that
the proof of Theorem I needs. -/

open Real

namespace NoShort

/-- The relations `a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1`. -/
def rels (m l : ℕ) : Set (FreeGroup (Fin 3)) :=
  let a := FreeGroup.of (0 : Fin 3)
  let b := FreeGroup.of (1 : Fin 3)
  let c := FreeGroup.of (2 : Fin 3)
  {a ^ 2, b ^ 2, c ^ 2, (a * b) ^ 3, (b * c) ^ m, (a * c) ^ l}

/-- The group `Δ` with generators `a`, `b`, `c` and these relations. -/
abbrev Tri (m l : ℕ) := PresentedGroup (rels m l)

/-- The generator `a`. -/
def ta (m l : ℕ) : Tri m l := PresentedGroup.of 0
/-- The generator `b`. -/
def tb (m l : ℕ) : Tri m l := PresentedGroup.of 1
/-- The generator `c`. -/
def tc (m l : ℕ) : Tri m l := PresentedGroup.of 2

/-- What we use of the triangle group. `h` is the height. -/
structure Geo {Δ : Type*} [Group Δ] (a b c : Δ) (m l : ℕ) (h : Δ → ℝ) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  ab3 : (a * b) ^ 3 = 1
  bcm : (b * c) ^ m = 1
  acl : (a * c) ^ l = 1
  gen : Subgroup.closure {a, b, c} = ⊤
  hb : ∀ g, h (g * b) = h g
  hc : ∀ g, h (g * c) = h g
  /-- the counting lemma -/
  near : ∀ g, ∀ i < m, ∀ j < m, h (g * (b * c) ^ i * a) ≤ h g → h (g * (b * c) ^ j * a) ≤ h g → i = j
  /-- the elements of `⟨a, c⟩` have the same height -/
  hE : ∀ e ∈ Subgroup.closure {a, c}, h e = h 1
  bc_ord : ∀ i, (b * c) ^ i = 1 → m ∣ i
  bc_c : ∀ i, (b * c) ^ i * c ≠ 1
  ac_ord : ∀ i, (a * c) ^ i ∈ Subgroup.closure {b, c} → l ∣ i
  aDa : ∀ δ ∈ Subgroup.closure {b, c}, a * δ * a ∈ Subgroup.closure {b, c} → δ = 1

section Dihedral
variable {G : Type*} [Group G] {x y : G}

/-- The elements of a dihedral group of order at most `2m`. -/
lemma mem_dih (hx : x * x = 1) (hy : y * y = 1) {m : ℕ} (hm : 0 < m) (h : (x * y) ^ m = 1) {g : G} :
    g ∈ Subgroup.closure {x, y} ↔ ∃ i < m, g = (x * y) ^ i ∨ g = (x * y) ^ i * y := by
  rw [HardCase.mem_dihedral hx hy]
  constructor
  · rintro ⟨n, hn⟩
    have hz : (0 : ℤ) < m := by exact_mod_cast hm
    refine ⟨(n % m).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos n hz
      have := Int.emod_nonneg n hz.ne'
      omega
    · have e : (x * y) ^ (n % m).toNat = (x * y) ^ n := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n hz.ne'), Int.emod_def, zpow_sub,
          zpow_mul, zpow_natCast, h, one_zpow, inv_one, mul_one]
      rw [e]; exact hn
  · rintro ⟨i, -, h⟩
    exact ⟨i, by rw [zpow_natCast]; exact h⟩

end Dihedral

section
variable {m l : ℕ} (d : Data m l)

/-- The images of the generators. -/
def genP (i : Fin 3) : Equiv.Perm W := ![d.pa, d.pb, Data.pc] i

lemma rels_ok (hm : 3 ≤ m) (hl : 4 ≤ l) : ∀ r ∈ rels m l, FreeGroup.lift (genP d) r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
  · rw [pow_two]; exact d.pa2
  · rw [pow_two]; exact d.pb2
  · rw [pow_two]; exact Data.pc2
  · exact d.pab
  · exact d.pbc hm
  · exact d.pac hl

/-- The representation. -/
def rho (hm : 3 ≤ m) (hl : 4 ≤ l) : Tri m l →* Equiv.Perm W := PresentedGroup.toGroup (rels_ok d hm hl)

variable (hm : 3 ≤ m) (hl : 4 ≤ l)

lemma rho_a : rho d hm hl (ta m l) = d.pa := PresentedGroup.toGroup.of _
lemma rho_b : rho d hm hl (tb m l) = d.pb := PresentedGroup.toGroup.of _
lemma rho_c : rho d hm hl (tc m l) = Data.pc := PresentedGroup.toGroup.of _

/-- The height of a group element. -/
noncomputable def ht (g : Tri m l) : ℝ := (rho d hm hl g⁻¹ d.ξ).1

lemma tri_rel {r : FreeGroup (Fin 3)} (h : r ∈ rels m l) : PresentedGroup.mk (rels m l) r = 1 :=
  PresentedGroup.one_of_mem h

lemma ta2 : ta m l * ta m l = 1 := by
  have := tri_rel (m := m) (l := l) (r := FreeGroup.of 0 ^ 2) (by simp [rels])
  rwa [map_pow, pow_two] at this
lemma tb2 : tb m l * tb m l = 1 := by
  have := tri_rel (m := m) (l := l) (r := FreeGroup.of 1 ^ 2) (by simp [rels])
  rwa [map_pow, pow_two] at this
lemma tc2 : tc m l * tc m l = 1 := by
  have := tri_rel (m := m) (l := l) (r := FreeGroup.of 2 ^ 2) (by simp [rels])
  rwa [map_pow, pow_two] at this
lemma tab : (ta m l * tb m l) ^ 3 = 1 := by
  have := tri_rel (m := m) (l := l) (r := (FreeGroup.of 0 * FreeGroup.of 1) ^ 3) (by simp [rels])
  rwa [map_pow, map_mul] at this
lemma tbc : (tb m l * tc m l) ^ m = 1 := by
  have := tri_rel (m := m) (l := l) (r := (FreeGroup.of 1 * FreeGroup.of 2) ^ m) (by simp [rels])
  rwa [map_pow, map_mul] at this
lemma tac : (ta m l * tc m l) ^ l = 1 := by
  have := tri_rel (m := m) (l := l) (r := (FreeGroup.of 0 * FreeGroup.of 2) ^ l) (by simp [rels])
  rwa [map_pow, map_mul] at this

lemma tgen : Subgroup.closure {ta m l, tb m l, tc m l} = ⊤ := by
  rw [← PresentedGroup.closure_range_of (rels m l)]
  congr 1
  ext g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨i, rfl⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases this with rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

lemma cone_rho (g : Tri m l) : Data.InCone (rho d hm hl g⁻¹ d.ξ) := by
  have key : ∀ g : Tri m l, ∀ w, Data.InCone w → Data.InCone (rho d hm hl g w) := by
    intro g
    have hg : g ∈ Subgroup.closure {ta m l, tb m l, tc m l} := by rw [tgen]; trivial
    have hs : ∀ s ∈ ({ta m l, tb m l, tc m l} : Set (Tri m l)), s⁻¹ = s ∧
        ∀ w, Data.InCone w → Data.InCone (rho d hm hl s w) := by
      rintro s (rfl | rfl | rfl)
      · exact ⟨inv_eq_of_mul_eq_one_left ta2, fun w h => by rw [rho_a]; exact d.cone_a h⟩
      · exact ⟨inv_eq_of_mul_eq_one_left tb2, fun w h => by rw [rho_b]; exact d.cone_b h⟩
      · exact ⟨inv_eq_of_mul_eq_one_left tc2, fun w h => by rw [rho_c]; exact Data.cone_c h⟩
    induction hg using Subgroup.closure_induction with
    | mem s h => exact (hs s h).2
    | one => intro w h; simpa using h
    | mul x y _ _ hx hy => intro w h; rw [map_mul]; exact hx _ (hy _ h)
    | inv x hx ih =>
      -- the inverse of a product of the generators is a product of the generators
      have : ∀ x ∈ Subgroup.closure {ta m l, tb m l, tc m l},
          ∀ w, Data.InCone w → Data.InCone (rho d hm hl x⁻¹ w) := by
        intro x hx
        induction hx using Subgroup.closure_induction_right with
        | one => intro w h; simpa using h
        | mul_right x _ s hs' ih =>
          intro w h
          rw [mul_inv_rev, (hs s hs').1, map_mul]; exact (hs s hs').2 _ (ih _ h)
        | mul_inv_cancel x _ s hs' ih =>
          intro w h
          rw [mul_inv_rev, inv_inv, map_mul]; exact (hs s hs').2 _ (ih _ h)
      exact this x hx
  exact key _ _ d.cone_ξ

lemma ht_mul (g s : Tri m l) (hs : s * s = 1) :
    rho d hm hl (g * s)⁻¹ d.ξ = rho d hm hl s (rho d hm hl g⁻¹ d.ξ) := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hs, map_mul]; rfl

/-- The point `v`, fixed by `b` and `c`. -/
def v₀ : W := (1, 0, 0)

lemma fix_v {δ : Tri m l} (h : δ ∈ Subgroup.closure {tb m l, tc m l}) :
    rho d hm hl δ v₀ = v₀ := by
  induction h using Subgroup.closure_induction with
  | mem s hs =>
    rcases hs with rfl | hs
    · rw [rho_b]; show R d.nb v₀ = v₀; simp [R, B, v₀, Data.nb]
    · rw [show s = tc m l from hs, rho_c]; show R Data.nc v₀ = v₀; simp [R, B, v₀, Data.nc]
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x _ hx => rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

lemma fix_ξ {e : Tri m l} (h : e ∈ Subgroup.closure {ta m l, tc m l}) :
    rho d hm hl e d.ξ = d.ξ := by
  induction h using Subgroup.closure_induction with
  | mem s hs =>
    rcases hs with rfl | hs
    · rw [rho_a]; exact d.ξ_a
    · rw [show s = tc m l from hs, rho_c]; exact d.ξ_c
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
  | inv x _ hx => rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]

lemma rho_bc (i : ℕ) (w : W) : Data.u (rho d hm hl ((tb m l * tc m l) ^ i) w) = d.ζ ^ i * Data.u w ∧
    (rho d hm hl ((tb m l * tc m l) ^ i) w).1 = w.1 := by
  rw [map_pow, map_mul, rho_b, rho_c]
  exact ⟨(d.pbc_pow i w).2.2, (d.pbc_pow i w).2.1⟩

/-- The facts hold for the triangle group. -/
theorem tri_geo : Geo (ta m l) (tb m l) (tc m l) m l (ht d hm hl) where
  a2 := ta2
  b2 := tb2
  c2 := tc2
  ab3 := tab
  bcm := tbc
  acl := tac
  gen := tgen
  hb g := by unfold ht; rw [ht_mul d hm hl g _ tb2, rho_b]; exact d.h_b _
  hc g := by unfold ht; rw [ht_mul d hm hl g _ tc2, rho_c]; exact Data.h_c _
  near g i hi j hj h1 h2 := by
    set w := rho d hm hl g⁻¹ d.ξ with hw
    let y : ℕ → W := fun i => rho d hm hl ((tb m l * tc m l) ^ i)⁻¹ w
    have hy : ∀ i, rho d hm hl ((tb m l * tc m l) ^ i) (y i) = w := fun i => by
      simp only [y]; rw [map_inv]; exact Equiv.apply_symm_apply _ _
    have hy1 : ∀ i, (y i).1 = w.1 := fun i => by rw [← (rho_bc d hm hl i (y i)).2, hy]
    have hy2 : ∀ i, d.ζ ^ i * Data.u (y i) = Data.u w := fun i => by
      rw [← (rho_bc d hm hl i (y i)).1, hy]
    have hy3 : ∀ i, ht d hm hl (g * (tb m l * tc m l) ^ i * ta m l) = (R d.na (y i)).1 := fun i => by
      unfold ht
      rw [ht_mul d hm hl _ _ ta2, rho_a, mul_inv_rev, map_mul]; rfl
    rw [hy3] at h1 h2
    exact d.near_core hm (cone_rho d hm hl g) hi hj (hy1 i) (hy1 j) (hy2 i) (hy2 j) h1 h2
  hE e he := by
    unfold ht
    rw [fix_ξ d hm hl (Subgroup.inv_mem _ he), inv_one, map_one]; rfl
  bc_ord i h := by
    have h1 := (rho_bc d hm hl i (0, 1, 0)).1
    rw [h, map_one] at h1
    have h2 : Data.u (0, 1, 0) = 1 := rfl
    rw [Equiv.Perm.one_apply, h2, mul_one] at h1
    exact (d.ζ_prim hm).dvd_of_pow_eq_one i h1.symm
  bc_c i h := by
    have key : ∀ w, d.ζ ^ i * (starRingEnd ℂ) (Data.u w) = Data.u w := fun w => by
      have h1 := (rho_bc d hm hl i (rho d hm hl (tc m l) w)).1
      rw [← Equiv.Perm.mul_apply, ← map_mul, h, map_one, rho_c] at h1
      rw [Equiv.Perm.one_apply] at h1
      conv_rhs => rw [h1]
      congr 1; exact (Data.u_c w).symm
    have h1 := key (0, 1, 0)
    have h2 := key (0, 0, 1)
    have e1 : Data.u (0, 1, 0) = 1 := rfl
    have e2 : Data.u (0, 0, 1) = Complex.I := rfl
    rw [e1, map_one, mul_one] at h1
    rw [h1, e2, one_mul, Complex.conj_I] at h2
    have := congrArg Complex.im h2
    simp at this
    norm_num at this
  ac_ord i h := by
    have h1 := fix_v d hm hl h
    have h2 := (d.pac_pow i v₀).2
    rw [map_pow, map_mul, rho_a, rho_c] at h1
    rw [h1] at h2
    have h3 : d.U v₀ ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp [Data.U, v₀] at this
      rcases this with h | h
      · exact d.n0.ne' h
      · exact d.σ0.ne' h
    have h4 : d.ω ^ i = 1 := mul_right_cancel₀ h3 (by rw [← h2, one_mul])
    exact (d.ω_prim hl).dvd_of_pow_eq_one i h4
  aDa δ hδ h := by
    have hS := d.S0
    -- `δ` fixes `a v`
    have h1 := fix_v d hm hl h
    have h2 : rho d hm hl δ (R d.na v₀) = R d.na v₀ := by
      rw [map_mul, map_mul, rho_a] at h1
      have h3 : R d.na (rho d hm hl δ (R d.na v₀)) = v₀ := h1
      rw [← R_R d.naa (rho d hm hl δ (R d.na v₀)), h3]
    have hu : Data.u (R d.na v₀) = ((2 * d.n₀ : ℝ) : ℂ) * ⟨d.x, d.q⟩ := by
      apply Complex.ext <;> simp [Data.u, R, B, v₀, Data.na]
    have hn : ((2 * d.n₀ : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; have := d.n0; positivity
    have hN : (⟨d.x, d.q⟩ : ℂ) ≠ 0 := fun h => d.x0.ne' (congrArg Complex.re h)
    obtain ⟨i, hi, rfl | rfl⟩ := (mem_dih tb2 tc2 (by omega) tbc).1 hδ
    · have h3 := (rho_bc d hm hl i (R d.na v₀)).1
      rw [h2] at h3
      have h4 : d.ζ ^ i = 1 := by
        apply mul_right_cancel₀ (show Data.u (R d.na v₀) ≠ 0 by rw [hu]; exact mul_ne_zero hn hN)
        rw [← h3, one_mul]
      have h5 := (d.ζ_prim hm).dvd_of_pow_eq_one i h4
      have : i = 0 := Nat.eq_zero_of_dvd_of_lt h5 hi
      rw [this, pow_zero]
    · exfalso
      have h3 := (rho_bc d hm hl i (rho d hm hl (tc m l) (R d.na v₀))).1
      rw [← Equiv.Perm.mul_apply, ← map_mul, h2, rho_c] at h3
      have h4 : Data.u (Data.pc (R d.na v₀)) = (starRingEnd ℂ) (Data.u (R d.na v₀)) := Data.u_c _
      rw [h4, hu, map_mul, Complex.conj_ofReal, mul_left_comm] at h3
      have h5 := mul_left_cancel₀ hn h3
      have h6 : (⟨d.x, d.q⟩ : ℂ) ^ 2 = d.ζ ^ i * ((d.x ^ 2 + d.q ^ 2 : ℝ) : ℂ) := by
        rw [pow_two]; nth_rewrite 1 [h5]
        rw [mul_assoc]; congr 1
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
      have h7 := congrArg Complex.re h6
      rw [Complex.re_mul_ofReal, pow_two, Complex.mul_re] at h7
      simp only at h7
      have hq := d.q0
      have hx := d.x0
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp at h7; nlinarith
      · have h8 := d.re_ζ_pow hm h0 hi
        have h9 : d.x * d.x - d.q * d.q ≤ (d.C ^ 2 - d.S ^ 2) * (d.x ^ 2 + d.q ^ 2) := by
          rw [h7]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
        have h10 := d.hSC
        have h11 := d.hx
        have h12 : (d.x * d.S) ^ 2 ≤ (d.q * d.C) ^ 2 := by
          have : d.C ^ 2 = 1 - d.S ^ 2 := by linarith
          rw [mul_pow, mul_pow]
          nlinarith
        have h13 := abs_le_of_sq_le_sq h12 (by have := d.C0; positivity)
        linarith [(abs_le.1 h13).2]

end

/-- For `m ≥ 3`, `l ≥ 4` the triangle group has a height function. -/
theorem exists_geo {m l : ℕ} (hm : 3 ≤ m) (hl : 4 ≤ l) :
    ∃ h, Geo (ta m l) (tb m l) (tc m l) m l h := by
  obtain ⟨d⟩ := exists_data hm hl
  exact ⟨_, tri_geo d hm hl⟩

end NoShort
