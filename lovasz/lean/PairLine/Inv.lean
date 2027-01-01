import PairLine.Loop

/-! Groups in which `(a * b) ^ 2` inverts `(b * c) ^ 2`. The 16-cycle of `Loop.lean` works when the index
is odd. -/

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z σ : G} {E : Subgroup G}

/-- The element of order 2 among the powers of `x`. -/
lemma invol {x : G} {i : ℤ} (h : x ^ i * x ^ i = 1) (h1 : x ^ i ≠ 1) (h0 : 0 < orderOf x) :
    ∃ g : ℕ, orderOf x = 2 * g ∧ x ^ i = x ^ g := by
  have d : (orderOf x : ℤ) ∣ i + i := by rwa [orderOf_dvd_iff_zpow_eq_one, zpow_add]
  have d' : ¬ (orderOf x : ℤ) ∣ i := fun h => h1 (orderOf_dvd_iff_zpow_eq_one.1 h)
  obtain ⟨q, hq⟩ := d
  have qo : q % 2 = 1 := by
    by_contra h
    obtain ⟨r, rfl⟩ := Int.dvd_of_emod_eq_zero (show q % 2 = 0 by omega)
    exact d' ⟨r, by linarith⟩
  have me : (orderOf x : ℤ) % 2 = 0 := by
    have h2 : ((orderOf x : ℤ) * q) % 2 = 0 := by rw [← hq]; omega
    rw [Int.mul_emod, qo] at h2; omega
  obtain ⟨g, hg⟩ := Int.dvd_of_emod_eq_zero me
  have hg0 : 0 ≤ g := by omega
  refine ⟨g.toNat, by omega, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
  have e : i = orderOf x * r + g := by
    have : i + i = 2 * (orderOf x * r + g) := by rw [hq, hr]; linarith
    omega
  rw [← zpow_natCast x g.toNat, Int.toNat_of_nonneg hg0, e, zpow_add, zpow_mul, zpow_natCast,
    pow_orderOf_eq_one, one_zpow, one_mul]

/-- An element of order dividing 4 of a group `C` has a conjugate in each subgroup of odd index. -/
lemma conj_mem [Finite G] (C E' : Subgroup G) (hE : E' ≤ C) (hodd : ¬ Even E'.index) {y : G} (hy : y ∈ C)
    (h4 : y ^ 4 = 1) : ∃ h ∈ C, h⁻¹ * y * h ∈ E' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Subgroup.zpowers (⟨y, hy⟩ : C)) := by
    rintro ⟨w, n, rfl⟩
    refine ⟨2, ?_⟩
    ext
    simp only [SubmonoidClass.mk_pow, OneMemClass.coe_one, SubgroupClass.coe_zpow]
    change (y ^ n) ^ 4 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h4, one_zpow]
  have hi : ¬ 2 ∣ Nat.card (C ⧸ E'.subgroupOf C) := fun h => hodd (even_iff_two_dvd.2 (by
    have := Subgroup.relIndex_mul_index hE
    rw [← this]; exact Dvd.dvd.mul_right h _))
  obtain ⟨v, hv⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (C ⧸ E'.subgroupOf C) hi
  induction v using QuotientGroup.induction_on with | _ g =>
  have h1 := hv ⟨⟨y, hy⟩, Subgroup.mem_zpowers _⟩
  have h2 : ((g : C) : C ⧸ E'.subgroupOf C) = ((⟨y, hy⟩ * g : C) : C ⧸ E'.subgroupOf C) := h1.symm
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h2
  exact ⟨g, g.2, by simpa [mul_assoc] using h2⟩

/-- If the index is odd, `z` does not commute with the element of order 4 among the powers of `bc`. -/
lemma not_comm_four [Finite G] (H : Base a b c z E) (hodd : ¬ Even E.index) {g₀ y : G} (hyE : y ∈ E)
    (h4 : y ^ 4 = 1) (hyz : z * y = y * z) (hσ : g₀⁻¹ * z * g₀ = y * y)
    (hcen : ∀ x ∈ E, x * (y * y) = y * y * x)
    (huni : ∀ x ∈ E, x * x = 1 ∨ ∃ i : ℤ, x * x = (b * c) ^ i)
    (hun2 : ∀ i : ℤ, (b * c) ^ i * (b * c) ^ i = 1 → (b * c) ^ i = 1 ∨ (b * c) ^ i = y * y)
    (hne : y * y ≠ 1) : z = y * y := by
  set σ := y * y with hs
  set C := Subgroup.centralizer ({z} : Set G) with hC
  have memC : ∀ x, x ∈ C ↔ z * x = x * z := fun x => by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, eq_comm]
  have zg : z = g₀ * σ * g₀⁻¹ := by rw [← hσ]; group
  let E' : Subgroup G := E.map (MulAut.conj g₀).toMonoidHom
  have hle : E' ≤ C := by
    rintro _ ⟨x, hx, rfl⟩
    rw [memC, zg]
    have := hcen x hx
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have e1 : g₀ * σ * g₀⁻¹ * (g₀ * x * g₀⁻¹) = g₀ * (σ * x) * g₀⁻¹ := by group
    have e2 : g₀ * x * g₀⁻¹ * (g₀ * σ * g₀⁻¹) = g₀ * (x * σ) * g₀⁻¹ := by group
    rw [e1, e2, this]
  have hodd' : ¬ Even E'.index := by
    rwa [Subgroup.index_map_of_bijective (MulAut.conj g₀).bijective]
  obtain ⟨h, hh, x, hx, e⟩ := conj_mem C E' hle hodd' ((memC y).2 hyz) h4
  have e : g₀ * x * g₀⁻¹ = h⁻¹ * y * h := e
  have hzh := (memC h).1 hh
  -- the square of `x`
  have e2 : x * x = g₀⁻¹ * h⁻¹ * σ * h * g₀ := by
    have : x = g₀⁻¹ * (h⁻¹ * y * h) * g₀ := by rw [← e]; group
    rw [this, hs]; group
  have σσ : σ * σ = 1 := by rw [← h4, hs]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have n1 : x * x ≠ 1 := fun h' => hne (by
    rw [e2] at h'
    have : σ = h * g₀ * (g₀⁻¹ * h⁻¹ * σ * h * g₀) * (h * g₀)⁻¹ := by group
    rw [this, h', mul_one, mul_inv_cancel])
  obtain ⟨i, hi⟩ := (huni x hx).resolve_left n1
  have n2 : (b * c) ^ i = σ := (hun2 i (by
    rw [← hi, e2]
    have : g₀⁻¹ * h⁻¹ * σ * h * g₀ * (g₀⁻¹ * h⁻¹ * σ * h * g₀) = g₀⁻¹ * h⁻¹ * (σ * σ) * h * g₀ := by group
    rw [this, σσ]; group)).resolve_left (by rw [← hi]; exact n1)
  rw [hi, n2] at e2
  -- `σ = g₀⁻¹ h⁻¹ σ h g₀`, so `h⁻¹ σ h = z`
  have e3 : h⁻¹ * σ * h = z := by
    rw [zg]; nth_rewrite 2 [e2]; group
  have : σ = h * z * h⁻¹ := by rw [← e3]; group
  rw [this, ← hzh, mul_inv_cancel_right]

section
variable (H : Base a b c z E)
include H

/-- `a` does not map `c` into `E` if there is a matching that misses only one block. -/
lemma aca_not_mem (M : G ⧸ E → G ⧸ E) (hM : ∀ v, M (M v) = v)
    (hadj : ∀ v, M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v))
    (hfix : ∀ v, M v = v ↔ v = ((1 : G) : G ⧸ E)) : a * c * a ∉ E := by
  intro h
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have one : ∀ y ∈ E, ((y : G) : G ⧸ E) = ((1 : G) : G ⧸ E) := fun y hy => by
    rw [QuotientGroup.eq, mul_one]; exact E.inv_mem hy
  have ne : ((a : G) : G ⧸ E) ≠ ((1 : G) : G ⧸ E) := by have := H.ne_a 1; rwa [one_mul] at this
  obtain ⟨w, hw1, hw2⟩ := hadj (a : G ⧸ E) fun h => ne ((hfix _).1 h)
  have eE : a * w ∈ E := by
    have := QuotientGroup.eq.1 hw1.symm
    rwa [ai] at this
  have wa : w = a * (a * w) := by rw [← mul_assoc, H.aa, one_mul]
  have all : ∀ x ∈ E, a * x * a ∈ E := by
    intro x hx
    obtain ⟨i, t, ht, rfl⟩ := H.form x hx
    have k1 : a * (b * c) * a ∈ E := by
      have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
      simp only [← mul_assoc] at this; rwa [H.ra, mul_assoc a b c] at this
    have k2 := conj_zpow (i := i) (a := a) (b := b * c)
    rw [ai] at k2
    have := E.mul_mem (E.zpow_mem k1 i) (conj_v4 H ht)
    rw [k2] at this
    simp only [← mul_assoc] at this ⊢; rwa [H.ra] at this
  apply ne
  rw [← hM (a : G ⧸ E), ← hw2, wa, one _ (all _ eE), (hfix _).2 rfl]

variable {g : ℕ} (T : Tw b c z σ g)
include T

/-- Two neighbours `ρ^n a`, `ρ^n σ a` of the block 1 are not adjacent, unless they are equal. -/
lemma not_adj_sigma (hinv : z * (b * c) ^ (2 : ℤ) * z = (b * c) ^ (-2 : ℤ)) (hz1 : z ≠ 1)
    (h3 : a * σ * a ∉ E) {e : G} (he : e ∈ E) : a * σ * a * e * a ∉ E := by
  intro h
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have zi := inv_eq_of_mul_eq_one_left H.zz
  have ci := inv_eq_of_mul_eq_one_left H.cc
  have hv : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
  have cb : ∀ i : ℤ, b * (b * c) ^ i = (b * c) ^ (-i) * b := by
    intro i
    have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
      rw [mul_inv_rev, bi, ci, ← mul_assoc, H.bb, one_mul]
    have : b * (b * c) ^ i * b⁻¹ = (b * c) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← this, inv_mul_cancel_right]
  -- `a σ a = ρ^i a ρ^j t`
  obtain ⟨i, s, hs, e1⟩ := H.form _ h
  obtain ⟨j, t, ht, e2⟩ := H.form _ (E.mul_mem (conj_v4 H hs) (E.inv_mem he))
  have X : a * σ * a = (b * c) ^ i * a * ((b * c) ^ j * t) := by
    rw [← e2]
    have : a * σ * a = a * σ * a * e * a * a * e⁻¹ := by rw [H.ra, mul_inv_cancel_right]
    rw [this, e1]; simp only [← mul_assoc]; rw [H.ra]
  have tb : t * b = b * t := by
    rcases ht with h | h | h | h <;> rw [h]
    · rw [one_mul, mul_one]
    · exact H.bz
    · rw [← mul_assoc, H.bz]
  -- conjugation by `b`
  have Xb : b * (a * σ * a) = a * σ * a * b := by
    have e3 : b * a = a * (z * b) := by rw [← hv]; simp only [← mul_assoc]; rw [H.aa, one_mul]
    have e4 : z * b * a = a * b := by rw [← hv, H.ra]
    simp only [← mul_assoc]
    rw [e3, mul_assoc a (z * b) σ, ← T.sv H, mul_assoc a, mul_assoc σ, e4]
    simp only [← mul_assoc]
  have e5 : a * (b * c) ^ (2 * i) * a = z * (b * c) ^ (-(2 * j)) := by
    rw [X] at Xb
    have baz : ∀ x : G, x * b * a = x * a * z * b := fun x => by
      rw [mul_assoc _ z b, ← hv]; simp only [← mul_assoc]; rw [H.ra]
    have k : (b * c) ^ (-i) * a * z * (b * c) ^ (-j) = (b * c) ^ i * a * (b * c) ^ j := by
      refine mul_right_cancel (b := b * t) ?_
      have l : b * ((b * c) ^ i * a * ((b * c) ^ j * t)) =
          (b * c) ^ (-i) * a * z * (b * c) ^ (-j) * (b * t) := by
        simp only [← mul_assoc]; rw [cb, baz, mul_assoc _ b ((b * c) ^ j), cb]
        simp only [← mul_assoc]
      rw [← l, Xb, ← tb]; simp only [← mul_assoc]
    calc a * (b * c) ^ (2 * i) * a = a * (b * c) ^ i * ((b * c) ^ i * a * (b * c) ^ j) * (b * c) ^ (-j) := by
          rw [two_mul, zpow_add, zpow_neg]; simp only [← mul_assoc]; rw [mul_inv_cancel_right]
      _ = z * (b * c) ^ (-(2 * j)) := by
          rw [← k, zpow_neg, zpow_neg, zpow_neg, two_mul, zpow_add, mul_inv_rev]
          simp only [← mul_assoc]; rw [mul_inv_cancel_right, H.aa, one_mul]
  have e6 : (b * c) ^ (2 * i) * (b * c) ^ (2 * i) = 1 := by
    have h1 : a * ((b * c) ^ (2 * i) * (b * c) ^ (2 * i)) * a =
        (a * (b * c) ^ (2 * i) * a) * (a * (b * c) ^ (2 * i) * a) := by
      simp only [← mul_assoc]; rw [H.ra]
    have h2 : z * (b * c) ^ (-(2 * j)) * z = (b * c) ^ (2 * j) := by
      have := conj_zpow (i := -j) (a := z) (b := (b * c) ^ (2 : ℤ))
      rw [zi, hinv, ← zpow_mul, ← zpow_mul] at this
      rw [show -(2 * j) = 2 * -j by ring, ← this]; congr 1; ring
    rw [e5] at h1
    have h3 : z * (b * c) ^ (-(2 * j)) * (z * (b * c) ^ (-(2 * j))) = 1 := by
      rw [← mul_assoc, h2, ← zpow_add, add_neg_cancel, zpow_zero]
    rw [h3] at h1
    have := congrArg (fun y => a * y * a) h1
    simp only [← mul_assoc] at this
    rw [H.aa, one_mul, H.ra, mul_one, H.aa] at this
    exact this
  by_cases h1 : (b * c) ^ (2 * i) = 1
  · rw [h1, mul_one, H.aa] at e5
    have : (b * c) ^ (2 * j) = z := by
      have := congrArg (· * (b * c) ^ (2 * j)) e5
      simpa [mul_assoc, ← zpow_add] using this
    exact hz1 (this ▸ H.ind _ (by rw [this]; simp [V4]))
  · obtain ⟨g', g1, g2⟩ := invol e6 h1 (by have := T.gm; have := T.g1; omega)
    have : g' = g := by have := T.gm; omega
    rw [g2, this, ← T.eq] at e5
    exact h3 (by rw [e5]; exact E.mul_mem H.zE (E.zpow_mem H.rE _))

omit H T in
/-- The powers of `bc` that `a` maps into `E`. -/
lemma pow_a (H : Base a b c z E) {i j : ℤ} (hi : a * (b * c) ^ i * a ∈ E) (hj : a * (b * c) ^ j * a ∈ E) :
    a * (b * c) ^ (i + j) * a ∈ E ∧ a * (b * c) ^ (i - j) * a ∈ E ∧
      ∀ l : ℤ, a * (b * c) ^ (i * l) * a ∈ E := by
  have ai := inv_eq_of_mul_eq_one_left H.aa
  refine ⟨?_, ?_, fun l => ?_⟩
  · have := E.mul_mem hi hj
    rwa [show a * (b * c) ^ i * a * (a * (b * c) ^ j * a) = a * (b * c) ^ (i + j) * a by
      rw [zpow_add]; simp only [← mul_assoc]; rw [H.ra]] at this
  · have := E.mul_mem hi (E.inv_mem hj)
    rwa [show a * (b * c) ^ i * a * (a * (b * c) ^ j * a)⁻¹ = a * (b * c) ^ (i - j) * a by
      rw [mul_inv_rev, mul_inv_rev, ai, zpow_sub]; simp only [← mul_assoc]; rw [H.ra]] at this
  · have := E.zpow_mem hi l
    have k := conj_zpow (i := l) (a := a) (b := (b * c) ^ i)
    rw [ai, ← zpow_mul] at k
    rwa [k] at this

/-- The neighbours of the block 1 on the 16-cycle through `x`. -/
lemma classes (x : G) {s : G} (hs : s ∈ Lp b c z) : ∃ u, (u = 1 ∨ u = c ∨ u = σ ∨ u = σ * c) ∧
    ((x * s * a : G) : G ⧸ E) = ((x * u * a : G) : G ⧸ E) := by
  obtain ⟨u, hu, rfl | rfl⟩ := T.mem_or H hs
  · exact ⟨_, hu, rfl⟩
  · exact ⟨u, hu, by rw [← mul_assoc x, Plan.mk_ta H (by simp [V4])]⟩

/-- First case: the 16-cycle meets two neighbours only. -/
lemma pick_two (M : G ⧸ E → G ⧸ E) (hM : ∀ v, M (M v) = v)
    (hfix : ∀ v, M v = v ↔ v = ((1 : G) : G ⧸ E)) (h1 : a * c * a ∉ E) (h3 : a * σ * a = σ * z)
    (hg : 4 ≤ g) (hv : ∀ j : ℤ, z * b * (b * c) ^ (2 * j) = (b * c) ^ (2 * j) * (z * b)) :
    ∃ x ∈ E, ∀ s ∈ Lp b c z, ∀ t ∈ Lp b c z,
      M ((x * s * a : G) : G ⧸ E) ≠ ((x * t * a : G) : G ⧸ E) := by
  by_contra hno
  push Not at hno
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have ci := inv_eq_of_mul_eq_one_left H.cc
  have sσ : ∀ x : G, ((x * σ * a : G) : G ⧸ E) = ((x * a : G) : G ⧸ E) := fun x => by
    have : x * σ * a = x * a * (σ * z) := by
      rw [← h3]; simp only [← mul_assoc]; rw [H.ra]
    rw [this, H.mk_mul (E.mul_mem (T.sE H) H.zE)]
  have cE : c ∈ E := T.LE H (T.cL H)
  have nf : ∀ y ∈ E, M ((y * a : G) : G ⧸ E) ≠ ((y * a : G) : G ⧸ E) := fun y hy h => by
    have := (hfix _).1 h
    rw [QuotientGroup.eq, mul_one] at this
    have := E.mul_mem (E.inv_mem hy) (E.inv_mem this)
    rw [inv_inv, inv_mul_cancel_left] at this
    exact H.aE this
  have two : ∀ x : G, ∀ s ∈ Lp b c z, ((x * s * a : G) : G ⧸ E) = ((x * a : G) : G ⧸ E) ∨
      ((x * s * a : G) : G ⧸ E) = ((x * c * a : G) : G ⧸ E) := by
    intro x s hs
    obtain ⟨u, hu, e⟩ := classes H T x hs
    rw [e]
    rcases hu with rfl | rfl | rfl | rfl
    · left; rw [mul_one]
    · right; rfl
    · left; exact sσ x
    · right; rw [T.sc, ← mul_assoc, sσ]
  have key : ∀ x ∈ E, M ((x * a : G) : G ⧸ E) = ((x * c * a : G) : G ⧸ E) := by
    intro x hx
    obtain ⟨s, hs, t, ht, h⟩ := hno x hx
    rcases two x s hs with e | e <;> rcases two x t ht with e' | e' <;> rw [e, e'] at h
    · exact absurd h (nf x hx)
    · exact h
    · rw [← h, hM]
    · exact absurd h (nf _ (E.mul_mem hx cE))
  have eqa : ∀ x y : G, ((x * a : G) : G ⧸ E) = ((y * a : G) : G ⧸ E) ↔ a * (x⁻¹ * y) * a ∈ E := by
    intro x y
    rw [QuotientGroup.eq, mul_inv_rev, ai]; simp only [mul_assoc]
  have h2 : a * (c * b * c) * a ∈ E := by
    have k1 := key 1 E.one_mem
    have k2 := key b H.bE
    have : ((b * a : G) : G ⧸ E) = ((1 * a : G) : G ⧸ E) := by
      rw [eqa, mul_one, bi]; exact conj_v4 H (by simp [V4])
    rw [this, k1, one_mul, eqa, ci] at k2
    simp only [← mul_assoc] at k2 ⊢
    exact k2
  -- so `a ρ² a` lies in `E` and commutes with `v`
  have h4 := conj_even H h2 1
  obtain ⟨i, t, ht, e⟩ := H.form _ h4
  have hvb : a * (z * b) * a = b := by
    have hv : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
    rw [← hv]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
  have vt : z * b * t = t * (z * b) := by
    rcases ht with h | h | h | h <;> rw [h]
    · rw [mul_one, one_mul]
    · rw [H.rb, H.bz, ← mul_assoc, H.bb, one_mul]
    · rw [H.zbz, ← mul_assoc, H.zz, one_mul]
  have ei : ∃ j, i = 2 * j := by
    rcases Int.even_or_odd' i with ⟨j, h | h⟩
    · exact ⟨j, h⟩
    · exfalso
      have k1 : a * (b * c) ^ i * a ∈ E := by
        have h5 : a * ((b * c) ^ i * t) * a ∈ E := by
          rw [← e]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]; exact E.zpow_mem H.rE _
        have := E.mul_mem h5 (E.inv_mem (conj_v4 H ht))
        rwa [show a * ((b * c) ^ i * t) * a * (a * t * a)⁻¹ = a * (b * c) ^ i * a by
          rw [mul_inv_rev, mul_inv_rev, ai]; simp only [← mul_assoc]
          rw [H.ra, mul_inv_cancel_right]] at this
      have k2 := (pow_a H k1 (conj_even H h2 j)).2.1
      rw [show i - 2 * j = 1 by omega, zpow_one] at k2
      have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) k2
      rw [show a * b * a * (a * (b * c) * a) = a * c * a by
        simp only [← mul_assoc]; rw [H.ra, H.rb]] at this
      exact h1 this
  obtain ⟨j, rfl⟩ := ei
  have k : z * b * (a * (b * c) ^ (2 * (1 : ℤ)) * a) = a * (b * c) ^ (2 * (1 : ℤ)) * a * (z * b) := by
    rw [e, ← mul_assoc, hv, mul_assoc, vt, ← mul_assoc]
  have k2 : b * (b * c) ^ (2 : ℤ) = (b * c) ^ (2 : ℤ) * b := by
    have := congrArg (fun y => a * y * a) k
    have l1 : a * (z * b * (a * (b * c) ^ (2 : ℤ) * a)) * a = a * (z * b) * a * (b * c) ^ (2 : ℤ) := by
      simp only [← mul_assoc]; rw [H.ra]
    have l2 : a * (a * (b * c) ^ (2 : ℤ) * a * (z * b)) * a = (b * c) ^ (2 : ℤ) * (a * (z * b) * a) := by
      simp only [← mul_assoc]; rw [H.aa, one_mul]
    simp only [mul_one] at this
    rwa [l1, l2, hvb] at this
  have k3 : (b * c) ^ 4 = 1 := by
    have h5 : b * (b * c) ^ (2 : ℤ) * b = ((b * c) ^ (2 : ℤ))⁻¹ := by
      have := (conj_zpow (i := 2) (a := b) (b := b * c)).symm
      rw [bi] at this
      rw [this, ← mul_assoc, H.bb, one_mul, ← inv_zpow, mul_inv_rev, bi, ci]
    rw [k2, H.rb] at h5
    have : (b * c) ^ (2 : ℤ) * (b * c) ^ (2 : ℤ) = 1 := by
      nth_rewrite 1 [h5]; rw [inv_mul_cancel]
    rw [← zpow_add] at this
    exact_mod_cast this
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one k3)
  have := T.gm
  omega

/-- Second case: the 16-cycle meets four neighbours. If the matching joins two of them for each choice,
it can be changed. -/
lemma pick_four (M : G ⧸ E → G ⧸ E) (hM : ∀ v, M (M v) = v)
    (hadj : ∀ v, M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v))
    (hfix : ∀ v, M v = v ↔ v = ((1 : G) : G ⧸ E)) (h3 : a * σ * a ∉ E) (hz1 : z ≠ 1)
    (hinv : z * (b * c) ^ (2 : ℤ) * z = (b * c) ^ (-2 : ℤ))
    (hk : z * (b * c) ^ (1 + g : ℤ) * z = (b * c) ^ (-1 : ℤ)) (h4 : 4 ∣ g) :
    ∃ x ∈ E, ∃ M : G ⧸ E → G ⧸ E, (∀ v, M (M v) = v) ∧
      (∀ v, M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v)) ∧
      (∀ v, M v = v ↔ v = ((1 : G) : G ⧸ E)) ∧ ∀ s ∈ Lp b c z, ∀ t ∈ Lp b c z,
      M ((x * s * a : G) : G ⧸ E) ≠ ((x * t * a : G) : G ⧸ E) := by
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have ci := inv_eq_of_mul_eq_one_left H.cc
  have gm := T.gm
  have g1 := T.g1
  obtain ⟨g', hg'⟩ := h4
  let q : ℤ → G ⧸ E := fun n => (((b * c) ^ n * a : G) : G ⧸ E)
  let I : ℤ → Prop := fun n => a * (b * c) ^ n * a ∈ E
  have qeq : ∀ i j, q i = q j ↔ I (j - i) := fun i j => by
    change (((b * c) ^ i * a : G) : G ⧸ E) = (((b * c) ^ j * a : G) : G ⧸ E) ↔ a * (b * c) ^ (j - i) * a ∈ E
    rw [QuotientGroup.eq, mul_inv_rev, ai, sub_eq_neg_add, zpow_add, zpow_neg]; simp only [mul_assoc]
  have Iadd : ∀ i j, I i → I j → I (i + j) := fun i j h h' => (pow_a H h h').1
  have Isub : ∀ i j, I i → I j → I (i - j) := fun i j h h' => (pow_a H h h').2.1
  have Imul : ∀ i l, I i → I (i * l) := fun i l h => (pow_a H h h).2.2 l
  have I2 : I (2 * g) := by
    have : (b * c) ^ (2 * g : ℤ) = 1 := orderOf_dvd_iff_zpow_eq_one.1 (by rw [gm]; push_cast; exact dvd_rfl)
    change a * _ * a ∈ E
    rw [this, mul_one, H.aa]; exact E.one_mem
  have Ig : ¬ I g := fun h => h3 (by
    have h : a * (b * c) ^ (g : ℤ) * a ∈ E := h
    rwa [zpow_natCast, ← T.eq] at h)
  have Iev : ∀ i, I i → i % 2 = 0 := fun i h => by
    by_contra h0
    obtain ⟨l, hl⟩ : ∃ l, i = 2 * l + 1 := ⟨i / 2, by omega⟩
    apply Ig
    have := Isub _ _ (Imul i g h) (Imul _ l I2)
    rwa [show i * g - 2 * g * l = (g : ℤ) by rw [hl]; ring] at this
  have hgz : (g : ℤ) = 4 * g' := by rw [hg']; push_cast; ring
  have I4 : ¬ I 4 := fun h => Ig (by rw [hgz]; exact Imul 4 g' h)
  have In2 : ¬ I 2 := fun h => I4 (Imul 2 2 h)
  have Ig2 : ¬ I (g + 2) := fun h => I4 (by
    have := Isub _ _ (Imul _ 2 h) I2
    rwa [show ((g : ℤ) + 2) * 2 - 2 * g = 4 by ring] at this)
  have Ineg : ∀ i, I i → I (-i) := fun i h => by have := Imul i (-1) h; rwa [mul_neg_one] at this
  have Ig2' : ¬ I (g - 2) := fun h => I4 (by
    have := Isub _ _ I2 (Imul _ 2 h)
    rwa [show 2 * (g : ℤ) - ((g : ℤ) - 2) * 2 = 4 by ring] at this)
  -- the graph of the blocks
  set Γ := blocks a E H.aa H.aE with hΓ
  have adj : ∀ y : G, ∀ u w : G, Γ.Adj (u : G ⧸ E) (w : G ⧸ E) →
      Γ.Adj ((y * u : G) : G ⧸ E) ((y * w : G) : G ⧸ E) := by
    rintro y u w ⟨x, e1, e2⟩
    refine ⟨y * x, ?_, ?_⟩
    · rw [QuotientGroup.eq] at e1 ⊢; rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · rw [QuotientGroup.eq] at e2 ⊢
      rwa [mul_assoc y, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have rot : ∀ n i j, Γ.Adj (q i) (q j) → Γ.Adj (q (n + i)) (q (n + j)) := fun n i j h => by
    have := adj ((b * c) ^ n) _ _ h
    simpa only [← mul_assoc, ← zpow_add] using this
  -- a reflection
  have refl : ∀ (t : G) (i j : ℤ), t = b ∨ t = z → t * (b * c) ^ i * t = (b * c) ^ j →
      ((t * ((b * c) ^ i * a) : G) : G ⧸ E) = q j := by
    intro t i j ht h
    have tt : t * t = 1 := by rcases ht with h | h <;> rw [h]; exacts [H.bb, H.zz]
    have : t * ((b * c) ^ i * a) = (b * c) ^ j * t * a := by
      rw [← h]; simp only [mul_assoc]; rw [← mul_assoc t t, tt, one_mul]
    rw [this, Plan.mk_ta H (by rcases ht with h | h <;> simp [h, V4])]
  have cb : ∀ i : ℤ, b * (b * c) ^ i * b = (b * c) ^ (-i) := by
    intro i
    have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
      rw [mul_inv_rev, bi, ci, ← mul_assoc, H.bb, one_mul]
    have : b * (b * c) ^ i * b⁻¹ = (b * c) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rwa [bi] at this
  have neg : ∀ i j, Γ.Adj (q i) (q j) → Γ.Adj (q (-i)) (q (-j)) := fun i j h => by
    have := adj b _ _ h
    rwa [refl b i (-i) (Or.inl rfl) (cb i), refl b j (-j) (Or.inl rfl) (cb j)] at this
  have adj0 : ¬ Γ.Adj (q 0) (q g) := by
    rintro ⟨w, e1, e2⟩
    have e1 := QuotientGroup.eq.1 e1.symm
    have e2 := QuotientGroup.eq.1 e2.symm
    rw [zpow_zero, one_mul, ai] at e1
    rw [zpow_natCast, ← T.eq, mul_inv_rev, ai, inv_eq_of_mul_eq_one_left T.ss] at e2
    refine not_adj_sigma H T hinv hz1 h3 e1 ?_
    have : a * σ * a * (a * w) * a = a * σ * (w * a) := by
      simp only [← mul_assoc]; rw [H.ra]
    rwa [this]
  have adjg : ∀ i j, I (j - i - g) → ¬ Γ.Adj (q i) (q j) := fun i j h h' => adj0 (by
    have := rot (-i) i j h'
    rwa [neg_add_cancel, (qeq (-i + j) g).2 (by
      have := Ineg _ h
      rwa [show -(j - i - (g : ℤ)) = g - (-i + j) by ring] at this)] at this)
  have qr : ∀ i, q i ≠ ((1 : G) : G ⧸ E) := fun i h => by
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul] at h
    exact H.aE (by
      have := E.mul_mem (E.inv_mem (E.zpow_mem H.rE i)) h
      rwa [inv_mul_cancel_left] at this)
  -- the four neighbours for `x = ρ^n`
  have four : ∀ n : ℤ, ∀ s ∈ Lp b c z, ∃ i, (i = n ∨ i = n + g ∨ i = n - 1 ∨ i = n - 1 + g) ∧
      (((b * c) ^ n * s * a : G) : G ⧸ E) = q i := by
    intro n s hs
    obtain ⟨u, hu, e⟩ := classes H T ((b * c) ^ n) hs
    have cc' : ∀ n : ℤ, (((b * c) ^ n * c * a : G) : G ⧸ E) = q (n - 1) := fun n => by
      have : (b * c) ^ n * c = (b * c) ^ (n - 1) * b := by
        rw [zpow_sub_one, mul_inv_rev, bi, ci]; simp only [← mul_assoc]; rw [H.rb]
      rw [this, Plan.mk_ta H (by simp [V4])]
    rw [e]
    rcases hu with h | h | h | h <;> rw [h]
    · exact ⟨n, by simp, by rw [mul_one]⟩
    · exact ⟨n - 1, by simp, cc' n⟩
    · exact ⟨n + g, by simp, by rw [T.eq, ← zpow_natCast, ← zpow_add]⟩
    · refine ⟨n - 1 + g, by simp, ?_⟩
      rw [← mul_assoc, T.eq, ← zpow_natCast, ← zpow_add, cc']; congr 1; ring
  by_cases good : ∃ n : ℤ, ∀ s ∈ Lp b c z, ∀ t ∈ Lp b c z,
      M (((b * c) ^ n * s * a : G) : G ⧸ E) ≠ (((b * c) ^ n * t * a : G) : G ⧸ E)
  · obtain ⟨n, hn⟩ := good
    exact ⟨_, E.zpow_mem H.rE n, M, hM, hadj, hfix, hn⟩
  push Not at good
  have mq : ∀ i j, M (q i) = q j → Γ.Adj (q i) (q j) ∧ ¬ I (j - i) := fun i j h => by
    have : M (q i) ≠ q i := fun h => qr i ((hfix _).1 h)
    exact ⟨h ▸ hadj _ this, fun h' => this (by rw [h, (qeq i j).2 h'])⟩
  have edge : ∀ n : ℤ, ∃ i j, (i = n ∨ i = n + g) ∧ (j = n - 1 ∨ j = n - 1 + g) ∧ M (q i) = q j := by
    intro n
    obtain ⟨s, hs, t, ht, h⟩ := good n
    obtain ⟨i, hi, e⟩ := four n s hs
    obtain ⟨j, hj, e'⟩ := four n t ht
    rw [e, e'] at h
    obtain ⟨k1, k2⟩ := mq i j h
    have k3 : ¬ I (j - i - g) := fun h => adjg i j h k1
    have z0 : I 0 := by have := Imul _ 0 I2; rwa [mul_zero] at this
    have k4 : j - i ≠ 0 := fun h => k2 (h ▸ z0)
    have k5 : j - i ≠ g := fun h => k3 (by rw [h, sub_self]; exact z0)
    have k6 : j - i ≠ -g := fun h => k3 (by
      rw [h, show -(g : ℤ) - g = -(2 * g) by ring]; exact Ineg _ I2)
    have h' : M (q j) = q i := by rw [← h, hM]
    rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
      first
      | (exfalso; omega)
      | (refine ⟨i, j, ?_, ?_, h⟩ <;> omega)
      | (refine ⟨j, i, ?_, ?_, h'⟩ <;> omega)
  -- the matching maps the neighbours of the block 1 to themselves
  have inN : ∀ i, ∃ j, M (q i) = q j := by
    intro i
    obtain ⟨i1, j1, h1, h2, e1⟩ := edge i
    obtain ⟨i2, j2, h3, h4, e2⟩ := edge (i + 1)
    rcases h1 with h1 | h1
    · exact ⟨j1, h1 ▸ e1⟩
    rw [add_sub_cancel_right] at h4
    have e2' : M (q j2) = q i2 := by rw [← e2, hM]
    rcases h4 with h4 | h4
    · exact ⟨i2, h4 ▸ e2'⟩
    exfalso
    rw [h1] at e1; rw [h4, e1, qeq] at e2'
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h2, h3] at e2'
    · exact In2 (by convert e2' using 1; ring)
    · exact Ig2 (by convert e2' using 1; ring)
    · exact Ig2' (by have := Ineg _ e2'; convert this using 1; ring)
    · exact In2 (by convert e2' using 1; ring)
  have step : Γ.Adj (q 0) (q 1) := by
    obtain ⟨i, j, hi, hj, e⟩ := edge 0
    have h := rot (-i) _ _ (mq i j e).1
    rw [neg_add_cancel] at h
    have h' := neg _ _ h
    rw [neg_zero] at h'
    -- `1` or `1 + g`
    have : q (-(-i + j)) = q 1 ∨ q (-(-i + j)) = q (1 + g) := by
      have z0 : I 0 := by have := Imul _ 0 I2; rwa [mul_zero] at this
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> rw [hi, hj]
      · left; congr 1
      · right; rw [qeq]; convert I2 using 1; ring
      · right; congr 1; ring
      · left; congr 1; ring
    rcases this with h1 | h1 <;> rw [h1] at h'
    · exact h'
    · have h2 := adj z _ _ h'
      rw [refl z 0 0 (Or.inr rfl) (by rw [zpow_zero, mul_one, H.zz]), refl z _ _ (Or.inr rfl) hk] at h2
      have := neg _ _ h2
      rwa [neg_zero, neg_neg] at this
  -- the new matching
  let N : ℤ → ℤ := fun i => if i % 2 = 0 then i + 1 else i - 1
  have NN : ∀ i, N (N i) = i := fun i => by simp only [N]; split_ifs <;> omega
  have Nq : ∀ i j, q i = q j → q (N i) = q (N j) := fun i j h => by
    rw [qeq] at h ⊢
    have := Iev _ h
    have : N j - N i = j - i := by simp only [N]; split_ifs <;> omega
    rwa [this]
  have Nadj : ∀ i, Γ.Adj (q i) (q (N i)) := fun i => by
    simp only [N]; split_ifs
    · have := rot i _ _ step; rwa [add_zero] at this
    · have := (rot (i - 1) _ _ step).symm
      rwa [add_zero, sub_add_cancel] at this
  let M' : G ⧸ E → G ⧸ E := fun v => if h : ∃ i, v = q i then q (N h.choose) else M v
  have M1 : ∀ i, M' (q i) = q (N i) := fun i => by
    have h : ∃ j, q i = q j := ⟨i, rfl⟩
    simp only [M', dite_eq_left h]
    exact Nq _ _ h.choose_spec.symm
  have M2 : ∀ v, (¬ ∃ i, v = q i) → M' v = M v := fun v h => by simp only [M', dite_eq_right h]
  have out : ∀ v, (¬ ∃ i, v = q i) → ¬ ∃ i, M v = q i := fun v h ⟨i, hi⟩ => h (by
    obtain ⟨j, hj⟩ := inN i
    exact ⟨j, by rw [← hj, ← hi, hM]⟩)
  refine ⟨1, E.one_mem, M', fun v => ?_, fun v hv => ?_, fun v => ?_, fun s hs t ht => ?_⟩
  · by_cases h : ∃ i, v = q i
    · obtain ⟨i, rfl⟩ := h; rw [M1, M1, NN]
    · rw [M2 v h, M2 _ (out v h), hM]
  · by_cases h : ∃ i, v = q i
    · obtain ⟨i, rfl⟩ := h; rw [M1]; exact Nadj i
    · rw [M2 v h] at hv ⊢; exact hadj v hv
  · by_cases h : ∃ i, v = q i
    · obtain ⟨i, rfl⟩ := h
      rw [M1]
      exact ⟨fun h => absurd h (Nadj i).ne', fun h => absurd h (qr i)⟩
    · rw [M2 v h]; exact hfix v
  · obtain ⟨i, hi, e⟩ := four 0 s hs
    obtain ⟨j, hj, e'⟩ := four 0 t ht
    rw [zpow_zero] at e e'
    rw [e, e', M1, Ne, qeq]
    intro h
    have h0 := Iev _ h
    have hN : N i = i + 1 ∨ N i = i - 1 := by simp only [N]; split_ifs <;> simp
    have h' := Ineg _ h
    have gg : (g : ℤ) % 2 = 0 := by omega
    have x1 := Iadd _ _ h I2
    have x2 := Isub _ _ h I2
    have hNi : N i = if i % 2 = 0 then i + 1 else i - 1 := rfl
    have bad : ∀ l, I l → l ≠ 2 ∧ l ≠ -2 ∧ l ≠ g + 2 ∧ l ≠ g - 2 ∧ l ≠ -(g + 2) ∧ l ≠ -(g - 2) :=
      fun l hl => ⟨fun e => In2 (e ▸ hl), fun e => In2 (by have := Ineg _ hl; rwa [e, neg_neg] at this),
        fun e => Ig2 (e ▸ hl), fun e => Ig2' (e ▸ hl),
        fun e => Ig2 (by have := Ineg _ hl; rwa [e, neg_neg] at this),
        fun e => Ig2' (by have := Ineg _ hl; rwa [e, neg_neg] at this)⟩
    have := bad _ h
    rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
      split_ifs at hNi <;> omega

end
/-- **Theorem 6.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4` and
`|bc| ≥ 3`, let `z = (ab)²` map `⟨b, c⟩` to itself, and let `z (bc)² z` be the inverse of `(bc)²`. Then the
Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_inv [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (hinv : (a * b) ^ 2 * (b * c) ^ 2 * (a * b) ^ 2 = ((b * c) ^ 2)⁻¹) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hdiv : 4 ∣ orderOf (b * c)
  swap
  · exact hamilton_not_four a b c ha hb hc hg hab hbc hdiv hn
  by_cases hconj : ∀ g : G, g⁻¹ * (a * b) ^ 2 * g ∉ Subgroup.zpowers (b * c)
  · exact hamilton_not_conj a b c ha hb hc hg hab hbc hn hconj
  by_cases hev : Even (Subgroup.closure ({b, c, (a * b) ^ 2} : Set G)).index
  · exact hamilton_even a b c ha hb hc hg hab hbc hn hev
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have hbc' : b ≠ c := fun h => by
    rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hab' : a ≠ b := fun h => hD (by rw [h]; exact mul_mem (mul_mem bD bD) bD)
  have hac' : a ≠ c := fun h => hD (by rw [h]; exact mul_mem (mul_mem cD bD) cD)
  have hz1 : (a * b) ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  have hzv : (a * b) ^ 2 * b = a * b * a := by
    rw [pow_two]; simp only [← mul_assoc]; rw [H.rb]
  have hzb : (a * b) ^ 2 ≠ b := fun h => ne1 b hb (by
    have h1 := hzv
    rw [h, H.bb] at h1
    have := congrArg (fun y => a * y * a) h1
    simp only [← mul_assoc] at this
    rw [mul_one, H.aa, one_mul, H.ra] at this
    exact this.symm)
  set z := (a * b) ^ 2 with hz
  set E := Blk a b c with hE
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have ci := inv_eq_of_mul_eq_one_left H.cc
  have zi := inv_eq_of_mul_eq_one_left H.zz
  -- `σ = z ρ z ρ` is a power of `ρ`, and its square is 1
  obtain ⟨k, hk, -⟩ := exists_k H
  have com : z * (b * c) * z * (b * c) = b * c * (z * (b * c) * z) := by
    rw [hk]; exact ((Commute.refl (b * c)).zpow_left k).eq
  have hσk : z * (b * c) * z * (b * c) = (b * c) ^ (k + 1) := by rw [hk, zpow_add_one]
  have hsq : (b * c) ^ (k + 1) * (b * c) ^ (k + 1) = 1 := by
    rw [← hσk]
    have e1 : z * (b * c) * z * (b * c) * (z * (b * c) * z * (b * c)) =
        z * (b * c) * z * (z * (b * c) * z) * ((b * c) * (b * c)) := by
      nth_rewrite 2 [com]
      rw [mul_assoc (z * (b * c) * z) (b * c), ← mul_assoc (b * c) (b * c)]
      rw [mul_assoc (z * (b * c) * z) (z * (b * c) * z)]
      congr 1
      rw [hk]
      exact (((Commute.refl (b * c)).mul_left (Commute.refl (b * c))).zpow_right k).eq
    have e2 : z * (b * c) * z * (z * (b * c) * z) = z * (b * c) ^ 2 * z := by
      rw [pow_two]; simp only [← mul_assoc]; rw [H.rz]
    rw [e1, e2, hinv, pow_two, inv_mul_cancel]
  by_cases h1 : (b * c) ^ (k + 1) = 1
  · refine hamilton_comm a b c ha hb hc hg hab hbc ?_
    rw [h1] at hσk
    rw [← hzv]
    -- `z b c z = c b`
    have e1 : z * (b * c) * z = c * b := by
      have := eq_inv_of_mul_eq_one_left hσk; rwa [mul_inv_rev, bi, ci] at this
    have e2 : z * b * c = c * b * z := by rw [← e1, H.rz, mul_assoc]
    rw [e2, mul_assoc, ← H.bz]
  obtain ⟨g, gm, hσg⟩ := invol hsq h1 (orderOf_pos _)
  set σ := (b * c) ^ (k + 1) with hσ
  have T : Tw b c z σ g := by
    have cen : ∀ t : G, t * t = 1 → t * (b * c) * t = (b * c)⁻¹ → σ * t = t * σ := fun t tt h => by
      have ti := inv_eq_of_mul_eq_one_left tt
      have := (conj_zpow (i := k + 1) (a := t) (b := b * c)).symm
      rw [ti, h, inv_zpow, ← hσ, inv_eq_of_mul_eq_one_left hsq] at this
      have h2 := congrArg (t * ·) this
      simp only [← mul_assoc] at h2
      rw [tt, one_mul] at h2
      exact h2
    have sb := cen b H.bb (by rw [mul_inv_rev, bi, ci, ← mul_assoc, H.bb, one_mul])
    have sc := cen c H.cc (by rw [mul_inv_rev, bi, ci]; simp only [← mul_assoc]; rw [H.rc])
    refine ⟨hσg, by omega, gm, hsq, sb, sc, ?_, ?_⟩
    · have : z * σ * z = σ := by
        rw [← hσk]
        have : z * (z * (b * c) * z * (b * c)) * z = b * c * (z * (b * c) * z) := by
          simp only [← mul_assoc]; rw [H.zz, one_mul]
        rw [this, com]
      have h2 := congrArg (z * ·) this
      simp only [← mul_assoc] at h2
      rw [H.zz, one_mul] at h2
      exact h2
    · -- `b c z b c z = σ`
      have e1 : b * c * (z * (b * c) * z) = σ := by rw [← com, hσk]
      have e2 : c * z * b * c * z * b = σ := by
        have := congrArg (fun y => b * y * b) e1
        simp only [← mul_assoc] at this
        rw [H.bb, one_mul, ← sb, H.rb] at this
        exact this
      have e3 : c * (z * b) = c * z * b * c * z * b * (z * b * c) := by
        have : ∀ x : G, x * z * b * z * b = x := fun x => by rw [H.zb x, H.rz, H.rb]
        simp only [← mul_assoc]; rw [this, H.rc]
      rw [e3, e2]
      have sz' : σ * z = z * σ := by
        have : z * σ * z = σ := by
          rw [← hσk]
          have : z * (z * (b * c) * z * (b * c)) * z = b * c * (z * (b * c) * z) := by
            simp only [← mul_assoc]; rw [H.zz, one_mul]
          rw [this, com]
        have h2 := congrArg (z * ·) this
        simp only [← mul_assoc] at h2
        rw [H.zz, one_mul] at h2
        exact h2
      rw [← mul_assoc, ← mul_assoc, sz', mul_assoc z, sb, ← mul_assoc, mul_assoc _ σ c, sc, ← mul_assoc]
  have g2 : g % 2 = 0 := by omega
  -- `σ` is conjugate to `z`
  push Not at hconj
  obtain ⟨g₀, i, hi⟩ := hconj
  have hi : (b * c) ^ i = g₀⁻¹ * z * g₀ := hi
  have z2 : g₀⁻¹ * z * g₀ * (g₀⁻¹ * z * g₀) = 1 := by
    have : g₀⁻¹ * z * g₀ * (g₀⁻¹ * z * g₀) = g₀⁻¹ * (z * z) * g₀ := by group
    rw [this, H.zz]; group
  have uniq : ∀ i : ℤ, (b * c) ^ i * (b * c) ^ i = 1 → (b * c) ^ i = 1 ∨ (b * c) ^ i = σ := fun i h => by
    by_cases h1 : (b * c) ^ i = 1
    · exact Or.inl h1
    · obtain ⟨g', gm', e⟩ := invol h h1 (orderOf_pos _)
      right; rw [e, hσg, show g' = g by omega]
  have hzσ : g₀⁻¹ * z * g₀ = σ := by
    rw [← hi]
    refine (uniq i (by rw [hi]; exact z2)).resolve_left fun h => hz1 ?_
    rw [hi] at h
    have : z = g₀ * (g₀⁻¹ * z * g₀) * g₀⁻¹ := by group
    rw [this, h]; group
  have s1 := T.s1 H
  have zσ : z ≠ σ := fun h => hz1 (by
    have := H.ind g (by rw [zpow_natCast, ← hσg, ← h]; simp [V4])
    rw [zpow_natCast, ← hσg] at this; exact absurd this s1)
  have cenE : ∀ x ∈ E, x * σ = σ * x := by
    intro x hx
    obtain ⟨i, t, ht, rfl⟩ := H.form x hx
    have c1 : (b * c) ^ i * σ = σ * (b * c) ^ i := by
      rw [hσ, ← zpow_add, ← zpow_add, add_comm]
    have c2 : t * σ = σ * t := by
      rcases ht with h | h | h | h <;> rw [h]
      · rw [one_mul, mul_one]
      · exact T.sb.symm
      · exact T.sz.symm
      · exact (T.sv H).symm
    rw [mul_assoc, c2, ← mul_assoc, c1, mul_assoc]
  have h3 : a * σ * a ∉ E ∨ a * σ * a = σ * z := by
    by_contra hno
    push Not at hno
    obtain ⟨hE', hne⟩ := hno
    obtain ⟨i, t, ht, e⟩ := H.form _ hE'
    have hv : a * b * a = z * b := by rw [hzv]
    -- `a σ a` commutes with `b`
    have cbX : b * (a * σ * a) * b = a * σ * a := by
      have : b * (a * σ * a) * b = a * ((a * b * a) * σ * (a * b * a)) * a := by
        simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
      rw [this, hv, ← T.sv H, mul_assoc σ]
      have vv := T.vv H 1
      rw [one_mul] at vv
      rw [← mul_assoc (z * b), vv, mul_one]
    have tb : b * t * b = t := by
      rcases ht with h | h | h | h <;> rw [h]
      · rw [mul_one, H.bb]
      · rw [H.bb, one_mul]
      · rw [← H.bz, H.rb]
      · rw [← mul_assoc, ← H.bz, H.rb, H.bz]
    have brb : b * (b * c) ^ i * b = ((b * c) ^ i)⁻¹ := by
      have := (conj_zpow (i := i) (a := b) (b := b * c)).symm
      rw [bi] at this
      rw [this, ← mul_assoc, H.bb, one_mul, ← inv_zpow, mul_inv_rev, bi, ci]
    have r2 : (b * c) ^ i * (b * c) ^ i = 1 := by
      have : b * ((b * c) ^ i * t) * b = b * (b * c) ^ i * b * (b * t * b) := by
        simp only [← mul_assoc]; rw [H.rb]
      rw [e, this, brb, tb] at cbX
      have := mul_right_cancel cbX
      nth_rewrite 1 [← this]; rw [inv_mul_cancel]
    have σa : ∀ t : G, V4 b z t → a * σ * a ≠ t := fun t ht e => by
      have h5 : σ ∈ ({1, b, z, z * b} : Set G) := by
        have e6 : σ = a * t * a := by
          rw [← e]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
        rcases ht with h | h | h | h <;> rw [h] at e6
        · left; rw [e6, mul_one, H.aa]
        · right; right; right; rw [e6, hv]; rfl
        · right; right; left; rw [e6, H.za, H.aa, one_mul]
        · right; left; rw [e6, ← hv]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
      have := H.ind g (by rw [zpow_natCast, ← hσg]; exact h5)
      rw [zpow_natCast, ← hσg] at this; exact s1 this
    rcases uniq i r2 with h | h
    · exact σa t ht (by rw [e, h, one_mul])
    · rw [h] at e
      -- `t (a t a) = 1`
      have e2 : σ * t * (a * t * a) = σ := by
        have : a * (a * σ * a) * a = σ := by simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
        rw [e] at this
        rw [← e]; nth_rewrite 2 [← this]; simp only [← mul_assoc]; rw [H.ra]
      rw [mul_assoc] at e2
      have e2 : t * (a * t * a) = 1 := by simpa using e2
      have aza : a * z * a = z := by rw [H.za, H.aa, one_mul]
      rcases ht with h | h | h | h <;> rw [h] at e e2
      · -- `σ` is central
        rw [mul_one] at e
        have sa : a * σ = σ * a := by
          have := congrArg (· * a) e
          simp only [H.ra] at this; exact this
        have cen : ∀ x : G, x * σ = σ * x := by
          intro x
          have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := hg ▸ Subgroup.mem_top x
          induction hx using Subgroup.closure_induction with
          | mem y hy =>
            rcases hy with h | h | h <;> rw [h]
            exacts [sa, T.sb.symm, T.sc.symm]
          | one => rw [one_mul, mul_one]
          | mul x y _ _ h h' => rw [mul_assoc, h', ← mul_assoc, h, mul_assoc]
          | inv x _ h =>
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
        apply zσ
        have : z = g₀ * (g₀⁻¹ * z * g₀) * g₀⁻¹ := by group
        rw [this, hzσ, cen, mul_inv_cancel_right]
      · rw [hv, ← mul_assoc, ← H.bz, H.rb] at e2; exact hz1 e2
      · exact hne e
      · have : a * (z * b) * a = b := by
          rw [← hv]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
        rw [this, H.rb] at e2; exact hz1 e2
  have cE : c ∈ E := Subgroup.subset_closure (by simp)
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hodd : ¬ Even (Fintype.card (G ⧸ E)) := by
    rw [← Nat.card_eq_fintype_card]; exact hev
  -- `4` divides `g`
  have h4g : 4 ∣ g := by
    by_contra h4
    have hzz : z * (b * c) ^ (g / 2) = (b * c) ^ (g / 2) * z := by
      -- `z ρ z = σ ρ⁻¹`, and `g / 2` is odd
      obtain ⟨l, hl⟩ : ∃ l : ℕ, g = 4 * l + 2 := ⟨g / 4, by omega⟩
      have e0 : z * (b * c) ^ (g / 2) * z = (z * (b * c) * z) ^ (g / 2) := by
        have := (conj_pow (i := g / 2) (a := z) (b := b * c)).symm
        rwa [zi] at this
      have e1 : z * (b * c) * z = (b * c) ^ ((g : ℤ) - 1) := by
        rw [zpow_sub_one, zpow_natCast, ← hσg, ← hσk, mul_inv_cancel_right]
      have e2 : (z * (b * c) * z) ^ (g / 2) = (b * c) ^ (g / 2) := by
        rw [e1, ← zpow_natCast, ← zpow_mul, ← zpow_natCast (b * c) (g / 2)]
        have hl2 : g / 2 = 2 * l + 1 := by omega
        have : ((g : ℤ) - 1) * ((g / 2 : ℕ) : ℤ) = ((g / 2 : ℕ) : ℤ) + (orderOf (b * c) : ℤ) * l := by
          rw [gm, hl2, hl]; push_cast; ring
        rw [this, zpow_add, zpow_mul, zpow_natCast _ (orderOf (b * c)), pow_orderOf_eq_one, one_zpow,
          mul_one]
      rw [e2] at e0
      have := congrArg (· * z) e0
      simp only [H.rz] at this; exact this
    have yy : (b * c) ^ (g / 2) * (b * c) ^ (g / 2) = σ := by
      rw [← pow_add, hσg]; congr 1; omega
    refine zσ ((not_comm_four H hev (g₀ := g₀) (E.pow_mem H.rE (g / 2)) ?_ hzz (by rw [yy, hzσ])
      (by rw [yy]; exact cenE) (fun x hx => ?_) (by rw [yy]; exact uniq) (by rw [yy]; exact s1)).trans yy)
    · rw [show 4 = 2 * 2 from rfl, pow_mul, pow_two, pow_two, yy, hsq]
    · obtain ⟨i, h | h | h | h⟩ := sq_mem H hk hx <;> rw [pow_two] at h
      exacts [Or.inr ⟨_, h⟩, Or.inl h, Or.inr ⟨_, h⟩, Or.inr ⟨_, h⟩]
  have hg4 : 4 ≤ g := Nat.le_of_dvd (by have := T.g1; omega) h4g
  obtain ⟨M, hM⟩ := exists_near (blocks_conn H hg) (blocks_trans H) hodd ((1 : G) : G ⧸ E)
  have haca := aca_not_mem H M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2)
  have aρ : a * (b * c) * a ∉ E := fun h => haca (by
    have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
    rwa [show a * b * a * (a * (b * c) * a) = a * c * a by
      simp only [← mul_assoc]; rw [H.ra, H.rb]] at this)
  have hσca : a * (σ * c) * a ∉ E := fun h => aρ (by
    have h5 : a * (b * c) ^ (1 + g : ℤ) * a ∈ E := by
      have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
      rwa [show a * b * a * (a * (σ * c) * a) = a * (b * c) ^ (1 + g : ℤ) * a by
        rw [zpow_add, zpow_one, zpow_natCast, ← hσg, mul_assoc b c, ← T.sc]
        simp only [← mul_assoc]; rw [H.ra]] at this
    have := (pow_a H h5 h5).2.2 (1 + g)
    obtain ⟨l, hl⟩ := h4g
    have e : ((1 : ℤ) + g) * (1 + g) = 1 + (orderOf (b * c) : ℤ) * (2 * l + 1) := by
      rw [gm, hl]; push_cast; ring
    rwa [e, zpow_add, zpow_mul, zpow_natCast _ (orderOf (b * c)), pow_orderOf_eq_one, one_zpow, mul_one,
      zpow_one] at this)
  have hinv' : z * (b * c) ^ (2 : ℤ) * z = (b * c) ^ (-2 : ℤ) := by
    rw [zpow_neg]; exact_mod_cast hinv
  obtain ⟨x, hx, M, m1, m2, m3, hno⟩ : ∃ x ∈ E, ∃ M : G ⧸ E → G ⧸ E, (∀ v, M (M v) = v) ∧
      (∀ v, M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v)) ∧
      (∀ v, M v = v ↔ v = ((1 : G) : G ⧸ E)) ∧ ∀ s ∈ Lp b c z, ∀ t ∈ Lp b c z,
      M ((x * s * a : G) : G ⧸ E) ≠ ((x * t * a : G) : G ⧸ E) := by
    rcases h3 with h3 | h3
    · refine pick_four H T M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2) h3 hz1 hinv'
        ?_ h4g
      have : z * (b * c) ^ (1 + g : ℤ) * z = z * (b * c) * z * σ := by
        rw [zpow_add, zpow_one, zpow_natCast, ← hσg]
        rw [mul_assoc z, mul_assoc (b * c), T.sz]; simp only [← mul_assoc]
      rw [this, zpow_neg_one]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_assoc, ← cenE _ H.rE, ← mul_assoc, hσk, hsq]
    · obtain ⟨x, hx, h⟩ := pick_two H T M (fun v => (hM v).1) (fun v => (hM v).2.2) haca h3 hg4 fun j => by
        have e1 : z * (b * c) ^ (2 * j) * z = (b * c) ^ (-(2 * j)) := by
          have := (conj_zpow (i := j) (a := z) (b := (b * c) ^ (2 : ℤ))).symm
          rw [zi, hinv', ← zpow_mul, ← zpow_mul] at this
          rw [this]; congr 1; ring
        have e2 : b * (b * c) ^ (2 * j) = (b * c) ^ (-(2 * j)) * b := by
          have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
            rw [mul_inv_rev, bi, ci, ← mul_assoc, H.bb, one_mul]
          have : b * (b * c) ^ (2 * j) * b⁻¹ = (b * c) ^ (-(2 * j)) := by
            rw [← conj_zpow, h1, inv_zpow, zpow_neg]
          rw [← this, inv_mul_cancel_right]
        have e3 : z * (b * c) ^ (-(2 * j)) = (b * c) ^ (2 * j) * z := by
          rw [← e1]; simp only [← mul_assoc]; rw [H.zz, one_mul]
        rw [mul_assoc, e2, ← mul_assoc, e3, mul_assoc]
      exact ⟨x, hx, M, fun v => (hM v).1, fun v => (hM v).2.1, fun v => (hM v).2.2, h⟩
  refine ham_of_loop H T (blocks_conn H hg) x M m1 m2 (fun v => ?_) haca hσca h3 hno (ne1 a ha) (ne1 b hb)
    (ne1 c hc) hab' hac' hbc' hz1 hzb
  rw [m3]
  have : ((x : G) : G ⧸ E) = ((1 : G) : G ⧸ E) := by
    rw [QuotientGroup.eq, mul_one]; exact E.inv_mem hx
  rw [this]

end PairLine
