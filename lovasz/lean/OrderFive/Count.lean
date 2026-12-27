import OrderFive.Size

/-! Section 7 of `lovasz/order5/ORDER5.md`, case (a): a small set of points does not violate the cut
condition. The paths with two steps inside the set lead to different points. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

/-- one point: `d` neighbours, `z / 2` triples without another point, `β / 2` full triples -/
lemma point_arith {m d z β : ℤ} (hd : 2 * d = 2 * m - z + β) (h1 : z + β ≤ 2 * m) (hz : z = 0 ∨ 2 ≤ z)
    (hβ : β = 0 ∨ 2 ≤ β) : 2 * (m ^ 2 + 1) ≤ 2 * (1 + d ^ 2 - β) + (2 * m - 1) * z := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * m - z := ⟨_, rfl⟩
  have h2 : r ^ 2 ≤ 4 * d ^ 2 - 4 * β := by
    have h3 : 4 * d ^ 2 = (r + β) ^ 2 := by rw [hr, ← hd]; ring
    rw [h3]
    rcases hβ with rfl | hβ
    · simp
    · nlinarith
  have h4 : 4 * m ^ 2 ≤ r ^ 2 + 2 * (2 * m - 1) * z := by
    rw [hr]
    rcases hz with rfl | hz
    · simp; nlinarith
    · nlinarith
  linarith

/-- **Inequality (8)** has no solution. -/
lemma count_arith {m n : ℤ} (hm : 5 ≤ m) (h2 : 2 ≤ n)
    (h : n ≤ m ∨ m * n ^ 2 ≤ 4 * (m - 1) ^ 2 * (2 * n - m - 1))
    (h8 : n * (m ^ 2 + 1) ≤ n ^ 2 + (2 * m - 1) * (m - 1)) : False := by
  by_cases hnm : n ≤ m
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hnm), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (m - 1))]
  · replace h := h.resolve_left hnm
    push Not at hnm
    by_cases h9 : m ≤ 8
    · have hn : n ≤ 8 * m := by
        by_contra hcon; push Not at hcon
        nlinarith [mul_pos (show 0 < m by linarith) (show 0 < n by linarith), mul_nonneg (show 0 ≤ n by linarith) (sq_nonneg (m - 1))]
      interval_cases m <;> nlinarith
    · push Not at h9
      have h10 : m * n < 8 * (m - 1) ^ 2 := by
        by_contra hcon; push Not at hcon
        nlinarith [mul_le_mul_of_nonneg_right hcon (show 0 ≤ n by linarith), sq_nonneg (m - 1), mul_pos (show 0 < m + 1 by linarith) (show 0 < (m - 1) ^ 2 by nlinarith)]
      have h11 : n ≤ 8 * m - 16 := by nlinarith
      have h12 : 0 ≤ (n - m) * (8 * m - 16 - n) := mul_nonneg (by linarith) (by linarith)
      have h13 : 0 ≤ (m - 9) * (m - 1) := mul_nonneg (by linarith) (by linarith)
      have h14 : (m - 4) ^ 2 + 1 ≤ m ^ 2 + 1 - n := by nlinarith
      nlinarith [mul_le_mul hnm.le h14 (by positivity) (by linarith)]

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- the elements of `D` that lead from `gD` to a point of `C` -/
noncomputable def ex (a : G) (D : Subgroup G) (C : Finset (G ⧸ D)) (g : G) : Finset G :=
  univ.filter fun x => x ∈ D ∧ ((g * x * a : G) : G ⧸ D) ∈ C

lemma mem_ex {D : Subgroup G} {C : Finset (G ⧸ D)} {g x : G} :
    x ∈ ex a D C g ↔ x ∈ D ∧ ((g * x * a : G) : G ⧸ D) ∈ C := by
  unfold ex; simp only [mem_filter, mem_univ, true_and]

namespace Sh
variable (S : Sh cs a b c χ π R)
include S

/-- Two paths with two steps and the same ends are equal. -/
lemma paths (h5 : 5 ≤ l) {d d' δ δ' : G} (hd : d ∈ 𝔻) (hd' : d' ∈ 𝔻) (hδ : δ ∈ 𝔻) (hδ' : δ' ∈ 𝔻)
    (h1 : δ ≠ 1) (h2 : δ ≠ b) (h : (d * a * δ * a)⁻¹ * (d' * a * δ' * a) ∈ 𝔻) : d' = d ∧ δ' = δ := by
  have hR := S.hR
  obtain ⟨d, kd, rfl⟩ := S.liftD hd
  obtain ⟨d', kd', rfl⟩ := S.liftD hd'
  obtain ⟨δ, kδ, rfl⟩ := S.liftD hδ
  obtain ⟨δ', kδ', rfl⟩ := S.liftD hδ'
  obtain ⟨z, hz, hz'⟩ := S.liftD h
  have f : ∀ {x y : W}, x ∈ D cs → y ∈ D cs → Few cs 2 (x * cs.simple 0 * y * cs.simple 0) := fun hx hy =>
    (((Few.ofD hx).mul Few.s0').mul (Few.ofD hy)).mul Few.s0'
  have e := S.inj' (n := 4) ((f kd kδ).inv.mul (f kd' kδ')) (Few.ofD hz) (by omega)
    (by rw [hz']; simp only [map_mul, map_inv, S.πa])
  obtain ⟨rfl, rfl⟩ := two_steps' cs h5 kd kd' kδ kδ' (fun h => h1 (by rw [h, map_one]))
    (fun h => h2 (by rw [h, S.πb])) (by rw [e]; exact hz)
  exact ⟨rfl, rfl⟩

/-- A path with two steps does not end at a neighbour. -/
lemma paths' {d d' δ' : G} (hd : d ∈ 𝔻) (hd' : d' ∈ 𝔻) (hδ' : δ' ∈ 𝔻)
    (h1 : δ' ≠ 1) (h2 : δ' ≠ b) (h : (d * a)⁻¹ * (d' * a * δ' * a) ∈ 𝔻) : False := by
  have hR := S.hR
  obtain ⟨d, kd, rfl⟩ := S.liftD hd
  obtain ⟨d', kd', rfl⟩ := S.liftD hd'
  obtain ⟨δ', kδ', rfl⟩ := S.liftD hδ'
  obtain ⟨z, hz, hz'⟩ := S.liftD h
  have e := S.inj' (n := 3) (((Few.ofD kd).mul Few.s0').inv.mul
    ((((Few.ofD kd').mul Few.s0').mul (Few.ofD kδ')).mul Few.s0')) (Few.ofD hz) (by omega)
    (by rw [hz']; simp only [map_mul, map_inv, S.πa])
  have hk := kap_pos hl hm
  have e1 : ht cs (d' * cs.simple 0 * δ' * cs.simple 0) = 1 + 4 * kap l m * val cs δ' := by
    rw [← ht_ada cs δ' kδ', show d' * cs.simple 0 * δ' * cs.simple 0 = d' * (cs.simple 0 * δ' * cs.simple 0) by group]
    unfold ht; rw [ρ_mul, D0 cs kd']
  have e2 : ht cs (d * cs.simple 0) = 1 + 2 * kap l m := by
    unfold ht; rw [ρ_mul, D0 cs kd, aq]; simp [q, Tits.e]
  have e3 : d' * cs.simple 0 * δ' * cs.simple 0 = d * cs.simple 0 * z := by rw [← e]; group
  rw [e3, ht_mul_D cs _ hz, e2] at e1
  have e4 : val cs δ' = 1 / 2 := by
    refine mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hk).ne' ?_; linarith
  rcases val_cases cs kδ' with h' | h' | h' | h'
  · exact h1 (by rw [h', map_one])
  · exact h2 (by rw [h', S.πb])
  · rw [h', val_c] at e4; linarith [(lam_ge hl).2]
  · linarith

/-- **Inequality (7)**: the points at distance at most 2 inside a set. -/
lemma path_count (h5 : 5 ≤ l) (H : Pts a b c 𝔻) (C : Finset (G ⧸ 𝔻)) :
    ∑ p ∈ C, (1 + ((ex a 𝔻 C p.out).card : ℤ) ^ 2 - ((ex a 𝔻 C p.out).filter fun x => x * b ∈ ex a 𝔻 C p.out).card)
      ≤ (C.card : ℤ) ^ 2 := by
  have hout : ∀ p : G ⧸ 𝔻, ((p.out : G) : G ⧸ 𝔻) = p := fun p => QuotientGroup.out_eq' p
  have a2 : a⁻¹ = a := S.L.toPar.ia
  set E : G ⧸ 𝔻 → Finset G := fun p => ex a 𝔻 C p.out with hE
  let P : G ⧸ 𝔻 → Finset (G × G) := fun p => (E p ×ˢ E p).filter fun x => ¬ (x.2 = x.1 ∨ x.2 = x.1 * b)
  let f1 : (Σ _ : G ⧸ 𝔻, G × G) → (G ⧸ 𝔻) × (G ⧸ 𝔻) := fun x =>
    (((x.1.out * x.2.1 * a : G) : G ⧸ 𝔻), ((x.1.out * x.2.2 * a : G) : G ⧸ 𝔻))
  let f2 : (Σ _ : G ⧸ 𝔻, G) → (G ⧸ 𝔻) × (G ⧸ 𝔻) := fun x => (x.1, ((x.1.out * x.2 * a : G) : G ⧸ 𝔻))
  let f3 : G ⧸ 𝔻 → (G ⧸ 𝔻) × (G ⧸ 𝔻) := fun p => (p, p)
  have hP : ∀ {p x}, x ∈ P p ↔ (x.1 ∈ E p ∧ x.2 ∈ E p) ∧ x.2 ≠ x.1 ∧ x.2 ≠ x.1 * b := by
    intro p x; simp only [P, mem_filter, mem_product, not_or, ne_eq]
  have dne : ∀ {x x' : G}, x' ≠ x → x' ≠ x * b → x⁻¹ * x' ≠ 1 ∧ x⁻¹ * x' ≠ b := fun h1 h2 =>
    ⟨fun h => h1 (inv_mul_eq_one.1 h).symm, fun h => h2 (by rw [← h, mul_inv_cancel_left])⟩
  have i1 : Set.InjOn f1 (C.sigma P : Finset _) := by
    rintro ⟨p, x, x'⟩ h1 ⟨q, y, y'⟩ h2 h
    obtain ⟨-, h1⟩ := mem_sigma.1 (mem_coe.1 h1)
    obtain ⟨-, h2⟩ := mem_sigma.1 (mem_coe.1 h2)
    obtain ⟨⟨hx, hx'⟩, n1, n2⟩ := hP.1 h1
    obtain ⟨⟨hy, hy'⟩, n3, n4⟩ := hP.1 h2
    simp only at hx hx' hy hy' n1 n2 n3 n4
    replace hx := (mem_ex.1 hx).1
    replace hx' := (mem_ex.1 hx').1
    replace hy := (mem_ex.1 hy).1
    replace hy' := (mem_ex.1 hy').1
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    simp only at e1 e2
    have h3 := QuotientGroup.eq.1 e1
    have h4 := QuotientGroup.eq.1 e2
    obtain ⟨m1, m2⟩ := dne n1 n2
    obtain ⟨k1, k2⟩ := S.paths h5 (one_mem _) h3 (mul_mem (inv_mem hx) hx') (mul_mem (inv_mem hy) hy') m1 m2 (by
      convert h4 using 1
      simp only [mul_inv_rev, a2, inv_inv, inv_one, mul_one, one_mul, mul_assoc]
      simp only [← mul_assoc, H.aa, inv_mul_cancel_right, mul_inv_cancel_right])
    have k3 : p.out * x = q.out * y := mul_right_cancel (inv_mul_eq_one.1 k1)
    have k4 : p = q := by
      rw [← hout p, ← hout q, ← QuotientGroup.mk_mul_of_mem _ hx, k3, QuotientGroup.mk_mul_of_mem _ hy]
    subst k4
    obtain rfl := mul_left_cancel k3
    obtain rfl := mul_left_cancel k2
    rfl
  have i2 : Set.InjOn f2 (C.sigma E : Finset _) := by
    rintro ⟨p, x⟩ h1 ⟨q, y⟩ h2 h
    obtain ⟨-, h1⟩ := mem_sigma.1 (mem_coe.1 h1)
    obtain ⟨-, h2⟩ := mem_sigma.1 (mem_coe.1 h2)
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    simp only at e1 e2 h1 h2
    subst e1
    have := S.nb_inj (mem_ex.1 h1).1 (mem_ex.1 h2).1 (by
      have := congrArg (fun q => (p.out)⁻¹ • q) e2
      simpa only [Pts.smul_mk, mul_assoc, inv_mul_cancel_left] using this)
    rw [this]
  have i3 : Set.InjOn f3 C := fun p _ q _ h => (Prod.mk.inj h).1
  have d12 : Disjoint ((C.sigma P).image f1) ((C.sigma E).image f2) := by
    rw [disjoint_left]
    intro t t1 t2
    obtain ⟨⟨p, x, x'⟩, h1, rfl⟩ := mem_image.1 t1
    obtain ⟨⟨q, y⟩, h2, h⟩ := mem_image.1 t2
    obtain ⟨-, h1⟩ := mem_sigma.1 h1
    obtain ⟨-, h2⟩ := mem_sigma.1 h2
    obtain ⟨⟨hx, hx'⟩, n1, n2⟩ := hP.1 h1
    simp only at hx hx' n1 n2 h2
    replace hx := (mem_ex.1 hx).1
    replace hx' := (mem_ex.1 hx').1
    replace h2 := (mem_ex.1 h2).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    simp only at e1 e2
    rw [← hout q] at e1
    have h3 := QuotientGroup.eq.1 e1.symm
    have h4 := QuotientGroup.eq.1 e2
    obtain ⟨m1, m2⟩ := dne n1 n2
    refine S.paths' (mul_mem h3 h2) (one_mem _) (mul_mem (inv_mem hx) hx') m1 m2 ?_
    convert h4 using 1
    simp only [mul_inv_rev, a2, inv_inv, inv_one, mul_one, one_mul, mul_assoc]
    simp only [← mul_assoc, H.aa, inv_mul_cancel_right, mul_inv_cancel_right]
  have d3 : Disjoint ((C.sigma P).image f1 ∪ (C.sigma E).image f2) (C.image f3) := by
    rw [disjoint_left]
    intro t t1 t2
    obtain ⟨q, -, rfl⟩ := mem_image.1 t2
    rcases mem_union.1 t1 with h1 | h1
    · obtain ⟨⟨p, x, x'⟩, h1, h⟩ := mem_image.1 h1
      obtain ⟨-, h1⟩ := mem_sigma.1 h1
      obtain ⟨⟨hx, hx'⟩, n1, n2⟩ := hP.1 h1
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      simp only at e1 e2 hx hx' n1
      refine n1 (S.nb_inj (mem_ex.1 hx').1 (mem_ex.1 hx).1 ?_)
      have := congrArg (fun q => (p.out)⁻¹ • q) (e2.trans e1.symm)
      simpa only [Pts.smul_mk, mul_assoc, inv_mul_cancel_left] using this
    · obtain ⟨⟨p, x⟩, h1, h⟩ := mem_image.1 h1
      obtain ⟨-, h1⟩ := mem_sigma.1 h1
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      simp only at e1 e2 h1
      have hx := (mem_ex.1 h1).1
      rw [← e1, ← hout p] at e2
      have h3 := QuotientGroup.eq.1 e2.symm
      rw [hout, mul_assoc, inv_mul_cancel_left] at h3
      exact H.a_notMem ((Subgroup.mul_mem_cancel_left _ hx).1 h3)
  have sub : ((C.sigma P).image f1 ∪ (C.sigma E).image f2) ∪ C.image f3 ⊆ C ×ˢ C := by
    intro t ht
    rcases mem_union.1 ht with ht | ht
    · rcases mem_union.1 ht with ht | ht
      · obtain ⟨⟨p, x, x'⟩, h1, rfl⟩ := mem_image.1 ht
        obtain ⟨⟨hx, hx'⟩, -⟩ := hP.1 (mem_sigma.1 h1).2
        exact mem_product.2 ⟨(mem_ex.1 hx).2, (mem_ex.1 hx').2⟩
      · obtain ⟨⟨p, x⟩, h1, rfl⟩ := mem_image.1 ht
        exact mem_product.2 ⟨(mem_sigma.1 h1).1, (mem_ex.1 (mem_sigma.1 h1).2).2⟩
    · obtain ⟨p, h1, rfl⟩ := mem_image.1 ht
      exact mem_product.2 ⟨h1, h1⟩
  have hc := card_le_card sub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d12, card_image_of_injOn i1, card_image_of_injOn i2,
    card_image_of_injOn i3, card_sigma, card_sigma, card_product] at hc
  have hP' : ∀ p, ((P p).card : ℤ) = (E p).card ^ 2 - (E p).card - ((E p).filter fun x => x * b ∈ E p).card := by
    intro p
    have h1 := card_filter_add_card_filter_not (s := E p ×ˢ E p) (fun x => x.2 = x.1 ∨ x.2 = x.1 * b)
    have h2 : ((E p ×ˢ E p).filter fun x => x.2 = x.1 ∨ x.2 = x.1 * b).card =
        (E p).card + ((E p).filter fun x => x * b ∈ E p).card := by
      rw [filter_or, card_union_of_disjoint]
      · congr 1
        · refine card_bij' (fun x _ => x.1) (fun x _ => (x, x)) ?_ ?_ ?_ ?_
          · intro x hx; exact (mem_product.1 (mem_filter.1 hx).1).1
          · intro x hx; exact mem_filter.2 ⟨mem_product.2 ⟨hx, hx⟩, rfl⟩
          · intro x hx; exact Prod.ext rfl (mem_filter.1 hx).2.symm
          · intro x hx; rfl
        · refine card_bij' (fun x _ => x.1) (fun x _ => (x, x * b)) ?_ ?_ ?_ ?_
          · intro x hx
            obtain ⟨h1, h2⟩ := mem_filter.1 hx
            obtain ⟨h1, h3⟩ := mem_product.1 h1
            exact mem_filter.2 ⟨h1, h2 ▸ h3⟩
          · intro x hx
            obtain ⟨h1, h2⟩ := mem_filter.1 hx
            exact mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩, rfl⟩
          · intro x hx; exact Prod.ext rfl (mem_filter.1 hx).2.symm
          · intro x hx; rfl
      · rw [disjoint_left]
        intro x h1 h2
        have h3 := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2
        have h4 : b = 1 := (mul_eq_left.1 h3.symm)
        have h5 := S.L.xb
        rw [h4, map_one] at h5; exact absurd h5 (by decide)
    rw [card_product, h2] at h1
    have h3 : (P p).card = ((E p ×ˢ E p).filter fun x => ¬ (x.2 = x.1 ∨ x.2 = x.1 * b)).card := rfl
    rw [← h3] at h1
    have h4 : ((E p).card + ((E p).filter fun x => x * b ∈ E p).card + (P p).card : ℤ) = (E p).card * (E p).card := by
      exact_mod_cast h1
    linarith
  have hc' : (∑ p ∈ C, ((P p).card : ℤ) + ∑ p ∈ C, ((E p).card : ℤ) + C.card : ℤ) ≤ C.card * C.card := by
    exact_mod_cast hc
  rw [sum_congr rfl fun p _ => hP' p] at hc'
  have h6 : (C.card : ℤ) = ∑ p ∈ C, 1 := by simp
  rw [pow_two]
  refine le_trans (le_of_eq ?_) hc'
  conv_rhs => rw [h6]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

end Sh

namespace Ps
variable (S : Ps cs a b c χ π)
include S

variable {Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))}
  (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
include hZ

/-- Triples with only one point in the set. -/
lemma lonely (H : Pts a b c 𝔻) {C : Finset (G ⧸ 𝔻)} (hC : ∀ p ∈ C, p ∉ Z) :
    3 * (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C).card
      ≤ (flS a b 𝔻 Z C).card := by
  set Ω := flS a b 𝔻 Z C with hΩ
  have h1 : ∀ g ∈ Ω, g * a ∈ Ω := fun g hg => by rw [hΩ, mem_flS, H.tri_a] at *; exact hg
  have h2 : ∀ g ∈ Ω, g * b ∈ Ω := fun g hg => by rw [hΩ, mem_flS, H.tri_b] at *; exact hg
  let Q : Finset (G ⧸ 𝔻) → G ⧸ 𝔻 → Prop := fun s p => p ∈ C ∧ ∀ q ∈ s, q ∈ C → q = p
  have h3 : ∑ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => Q (tri a b 𝔻 g) p).card =
      3 * (Ω.filter fun g => Q (tri a b 𝔻 g) (g : G ⧸ 𝔻)).card := by convert sum_flags H h1 h2 Q
  have h4 : ∑ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => Q (tri a b 𝔻 g) p).card ≤ Ω.card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun g _ => card_le_one.2 fun p hp q hq => ?_
    obtain ⟨p1, p2, p3⟩ := mem_filter.1 hp
    obtain ⟨q1, q2, q3⟩ := mem_filter.1 hq
    exact q3 p p1 p2
  rw [h3] at h4
  refine le_trans (Nat.mul_le_mul_left 3 (card_le_card fun g hg => ?_)) h4
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hg
  refine mem_filter.2 ⟨mem_flS.2 ⟨⟨_, by simp [tri], k1⟩, ?_⟩, k1, fun q hq hq' => ?_⟩
  · by_contra hcon
    push Not at hcon
    have z2 := hcon _ (by simp [tri]) k2
    have z3 := hcon _ (by simp [tri]) k3
    refine S.z1 hZ H g ?_
    have : ((tri a b 𝔻 g).filter fun p => p ∈ Z) = {((g * a : G) : G ⧸ 𝔻), ((g * b * a : G) : G ⧸ 𝔻)} := by
      ext p
      simp only [tri, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        exacts [absurd h (hC _ k1), Or.inl rfl, Or.inr rfl]
      · rintro (rfl | rfl)
        exacts [⟨Or.inr (Or.inl rfl), z2⟩, ⟨Or.inr (Or.inr rfl), z3⟩]
    rw [this, card_pair (H.ne3 g)]
  · simp only [tri, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    exacts [rfl, absurd hq' k2, absurd hq' k3]

end Ps

namespace Sh
open Ps
variable (S : Sh cs a b c χ π R)
include S

variable {Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))}
  (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
include hZ

/-- **Lemma 2 (a)** -/
theorem no_small (h5 : 5 ≤ l) (H : Pts a b c 𝔻) (hN : Nat.card 𝔻 = 2 * m) (C : Finset (G ⧸ 𝔻)) (h2 : 2 ≤ C.card)
    (h3 : 2 * C.card ≤ Fintype.card (G ⧸ 𝔻)) (he : esc 𝔻 C a ≤ 4 * (m - 1) ^ 2) (hC : ∀ p ∈ C, p ∉ Z)
    (hf : (flS a b 𝔻 Z C).card + 6 ≤ 6 * m) : False := by
  have hout : ∀ p : G ⧸ 𝔻, ((p.out : G) : G ⧸ 𝔻) = p := fun p => QuotientGroup.out_eq' p
  have b1 : b ≠ 1 := fun h => by
    have h5 := S.L.xb
    rw [h, map_one] at h5; exact absurd h5 (by decide)
  set DD : Finset G := univ.filter fun g => g ∈ 𝔻 with hDD
  have cD' : DD.card = 2 * m := by rw [← hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hE : ∀ p : G ⧸ 𝔻, ex a 𝔻 C p.out = DD.filter fun x => ((p.out * x * a : G) : G ⧸ 𝔻) ∈ C := fun p => by
    ext x; simp only [mem_ex, hDD, mem_filter, mem_univ, true_and]
  -- triples at `p` without another point
  let z : G ⧸ 𝔻 → Finset G := fun p => DD.filter fun x =>
    ((p.out * x * a : G) : G ⧸ 𝔻) ∉ C ∧ ((p.out * x * b * a : G) : G ⧸ 𝔻) ∉ C
  let β : G ⧸ 𝔻 → Finset G := fun p => (ex a 𝔻 C p.out).filter fun x => x * b ∈ ex a 𝔻 C p.out
  have hmb : ∀ x ∈ DD, x * b ∈ DD := fun x hx =>
    mem_filter.2 ⟨mem_univ _, mul_mem (mem_filter.1 hx).2 H.b_mem⟩
  have two : ∀ s : Finset G, (∀ x ∈ s, x * b ∈ s) → s.card = 0 ∨ 2 ≤ s.card := by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · left; rfl
    · right
      exact one_lt_card.2 ⟨x, hx, x * b, hs x hx, fun h => b1 (mul_eq_left.1 h.symm)⟩
  have hpt : ∀ p ∈ C, (2 * ((m : ℤ) ^ 2 + 1)) ≤ 2 * (1 + ((ex a 𝔻 C p.out).card : ℤ) ^ 2 - (β p).card) + (2 * m - 1) * (z p).card := by
    intro p _
    have e1 : (β p).card = (DD.filter fun x => ((p.out * x * a : G) : G ⧸ 𝔻) ∈ C ∧ ((p.out * x * b * a : G) : G ⧸ 𝔻) ∈ C).card := by
      congr 1; ext x
      simp only [β, hE, mem_filter, ← mul_assoc]
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, hmb x h.1, h.2.2⟩⟩
    have e2 : (DD.filter fun x => ((p.out * x * b * a : G) : G ⧸ 𝔻) ∈ C).card = (ex a 𝔻 C p.out).card := by
      rw [hE]
      refine card_bij' (fun x _ => x * b) (fun x _ => x * b) ?_ ?_ ?_ ?_
      · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hmb x hx.1, by simpa only [← mul_assoc] using hx.2⟩
      · intro x hx; rw [mem_filter] at hx ⊢; refine ⟨hmb x hx.1, by simpa only [← mul_assoc, H.bb] using hx.2⟩
      · intro x _; exact H.bb x
      · intro x _; exact H.bb x
    have key : 2 * (ex a 𝔻 C p.out).card + (z p).card = 2 * m + (β p).card := by
      rw [e1, two_mul]
      nth_rewrite 2 [← e2]
      rw [hE, ← cD', card_eq_sum_ones DD]
      simp only [z, card_filter]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases h1 : ((p.out * x * a : G) : G ⧸ 𝔻) ∈ C <;> by_cases h2 : ((p.out * x * b * a : G) : G ⧸ 𝔻) ∈ C <;> simp [h1, h2]
    have le : (z p).card + (β p).card ≤ 2 * m := by
      rw [e1, ← cD', ← card_union_of_disjoint]
      · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      · rw [disjoint_left]; intro x h1 h2; exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.1
    have tz := two (z p) fun x hx => by
      simp only [z, mem_filter, ← mul_assoc, H.bb] at hx ⊢; exact ⟨hmb x hx.1, hx.2.2, hx.2.1⟩
    have tβ := two (β p) fun x hx => by
      simp only [β, mem_filter, H.bb] at hx ⊢; exact ⟨hx.2, hx.1⟩
    exact point_arith (by omega) (by omega) (by omega) (by omega)
  have h7 := S.path_count h5 H C
  have hz : 3 * ∑ p ∈ C, (z p).card ≤ (flS a b 𝔻 Z C).card := by
    refine le_trans (Nat.mul_le_mul_left 3 ?_) (S.lonely hZ H hC)
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun x : (Σ _ : G ⧸ 𝔻, G) => x.1.out * x.2) ?_ ?_
    · rintro ⟨p, x⟩ hx
      obtain ⟨hp, hx⟩ := mem_sigma.1 (mem_coe.1 hx)
      obtain ⟨hx, h1, h2⟩ := mem_filter.1 hx
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, h1, h2⟩)
      rw [QuotientGroup.mk_mul_of_mem _ (mem_filter.1 hx).2, hout]; exact hp
    · rintro ⟨p, x⟩ hx ⟨q, y⟩ hy h
      have hx := (mem_filter.1 (mem_filter.1 (mem_sigma.1 (mem_coe.1 hx)).2).1).2
      have hy := (mem_filter.1 (mem_filter.1 (mem_sigma.1 (mem_coe.1 hy)).2).1).2
      simp only at h hx hy
      have k4 : p = q := by
        rw [← hout p, ← hout q, ← QuotientGroup.mk_mul_of_mem _ hx, h, QuotientGroup.mk_mul_of_mem _ hy]
      subst k4
      rw [mul_left_cancel h]
  have h8 := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at h8
  have h9 : (∑ p ∈ C, ((z p).card : ℤ)) ≤ 2 * (m - 1) := by
    have : ((∑ p ∈ C, (z p).card : ℕ) : ℤ) ≤ 2 * (m - 1) := by omega
    exact_mod_cast this
  have hm' : (5 : ℤ) ≤ m := by exact_mod_cast hm
  have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℤ) ≤ 2 * m - 1 by linarith)
  have h7' : ∑ p ∈ C, (1 + ((ex a 𝔻 C p.out).card : ℤ) ^ 2 - (β p).card) ≤ (C.card : ℤ) ^ 2 := h7
  refine count_arith hm' (by exact_mod_cast h2) ?_ (n := C.card) (by linarith)
  have h11 : 21 * (m - 1) ^ 2 < m * (Ball cs b c π 2).card := by
    have h := S.ball_two H S.hR (by omega)
    rw [hN] at h
    obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (x + 1) - 1 = 2 * x + 1 by omega] at h
    rw [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_left (x + 1) h, Nat.mul_le_mul_left (x ^ 2) (show 4 ≤ x by omega)]
  exact (S.few_points2 H h11 hN C h3 he).imp (fun h => by exact_mod_cast h) id

end Sh

end Tiling
