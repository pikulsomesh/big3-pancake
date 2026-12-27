import Explicit.Small
import Explicit.Average

/-! Counting flags at the loop and at a cut, for section 3 of `EXPLICIT_LENGTH.md`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-- the flags of the triples that meet `B` and the other points outside `Z` -/
noncomputable def flS (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z

/-- the flags that leave `B` to a point outside `Z` -/
noncomputable def fuS (a : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => (g : G ⧸ D) ∈ B ∧ ((g * a : G) : G ⧸ D) ∉ B ∧ ((g * a : G) : G ⧸ D) ∉ Z

/-- the flags that leave `B` to a point of `Z` -/
noncomputable def fzS (a : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => (g : G ⧸ D) ∈ B ∧ ((g * a : G) : G ⧸ D) ∈ Z

lemma mem_flS {D : Subgroup G} {Z B : Finset (G ⧸ D)} {g : G} : g ∈ flS a b D Z B ↔
    (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z := by
  unfold flS; simp only [mem_filter, mem_univ, true_and]
lemma mem_fuS {D : Subgroup G} {Z B : Finset (G ⧸ D)} {g : G} : g ∈ fuS a D Z B ↔
    (g : G ⧸ D) ∈ B ∧ ((g * a : G) : G ⧸ D) ∉ B ∧ ((g * a : G) : G ⧸ D) ∉ Z := by
  unfold fuS; simp only [mem_filter, mem_univ, true_and]
lemma mem_fzS {D : Subgroup G} {Z B : Finset (G ⧸ D)} {g : G} : g ∈ fzS a D Z B ↔
    (g : G ⧸ D) ∈ B ∧ ((g * a : G) : G ⧸ D) ∈ Z := by
  unfold fzS; simp only [mem_filter, mem_univ, true_and]

lemma esc_le {D : Subgroup G} (Z B : Finset (G ⧸ D)) :
    esc D B a ≤ (fuS a D Z B).card + (fzS a D Z B).card := by
  unfold esc
  refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
  rw [mem_union, mem_fuS, mem_fzS]
  simp only [mem_filter, mem_univ, true_and] at hg
  tauto

/-- `3 FU ≤ fl` -/
lemma fu_le {D : Subgroup G} (H : Pts a b c D) (Z B : Finset (G ⧸ D)) :
    3 * (fuS a D Z B).card ≤ (flS a b D Z B).card := by
  set Ω := flS a b D Z B with hΩ
  have h1 : ∀ g ∈ Ω, g * a ∈ Ω := fun g hg => by rw [hΩ, mem_flS, H.tri_a] at *; exact hg
  have h2 : ∀ g ∈ Ω, g * b ∈ Ω := fun g hg => by rw [hΩ, mem_flS, H.tri_b] at *; exact hg
  have ra : ∀ f : G → ℕ, ∑ g ∈ Ω, f (g * a) = ∑ g ∈ Ω, f g := fun f =>
    sum_nbij' (· * a) (· * a) h1 h1 (fun g _ => H.aa g) (fun g _ => H.aa g) fun g _ => rfl
  have rb : ∀ f : G → ℕ, ∑ g ∈ Ω, f (g * b) = ∑ g ∈ Ω, f g := fun f =>
    sum_nbij' (· * b) (· * b) h2 h2 (fun g _ => H.bb g) (fun g _ => H.bb g) fun g _ => rfl
  let f : G → ℕ := fun g => if (g : G ⧸ D) ∈ B ∧ ((g * a : G) : G ⧸ D) ∉ B ∧ ((g * a : G) : G ⧸ D) ∉ Z then 1 else 0
  have e0 : (fuS a D Z B).card = ∑ g ∈ Ω, f g := by
    have : fuS a D Z B = Ω.filter fun g : G => (g : G ⧸ D) ∈ B ∧ ((g * a : G) : G ⧸ D) ∉ B ∧ ((g * a : G) : G ⧸ D) ∉ Z := by
      ext g
      rw [mem_filter, mem_fuS, hΩ, mem_flS]
      exact ⟨fun h => ⟨⟨⟨_, by simp [tri], h.1⟩, _, by simp [tri], h.2⟩, h⟩, fun h => h.2⟩
    rw [this, card_filter]
  have e1 := ra f
  have e2 := rb f
  have e3 := ra fun g => f (g * b)
  have e4 := rb fun g => f (g * a)
  have e5 := ra fun g => f (g * b * a)
  beta_reduce at e3 e4 e5
  have key : ∀ g ∈ Ω, f g + f (g * a) + f (g * b) + f (g * a * b) + f (g * b * a) + f (g * a * b * a) ≤ 2 := by
    intro g _
    have p1 : ((g * a * a : G) : G ⧸ D) = g := by rw [H.aa]
    have p2 : ((g * b * a * a : G) : G ⧸ D) = g := by rw [H.aa, H.pb]
    have p3 : ((g * a * b * a * a : G) : G ⧸ D) = (g * a : G) := by rw [H.aa, H.pb]
    simp only [f, p1, p2, p3, H.pb, H.paba]
    generalize ((g : G) : G ⧸ D) = p
    generalize ((g * a : G) : G ⧸ D) = q
    generalize ((g * b * a : G) : G ⧸ D) = r
    by_cases a1 : p ∈ B <;> by_cases a2 : q ∈ B <;> by_cases a3 : r ∈ B <;> by_cases a4 : p ∈ Z <;>
      by_cases a5 : q ∈ Z <;> by_cases a6 : r ∈ Z <;> simp [a1, a2, a3, a4, a5, a6]
  have h6 := sum_le_sum key
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h6
  omega

/-- sets closed under `⟨a, b⟩` on the right -/
lemma six_dvd (T : Subgroup G) {Ω : Finset G} (h : ∀ g ∈ Ω, ∀ y ∈ T, g * y ∈ Ω) :
    Nat.card T ∣ Ω.card := by
  have : Ω = univ.filter fun g : G => (g : G ⧸ T) ∈ Ω.image fun g : G => (g : G ⧸ T) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨x, hx, hxg⟩ => ?_⟩
    have := h x hx _ (QuotientGroup.eq.1 hxg)
    rwa [mul_inv_cancel_left] at this
  rw [this, card_pts]
  exact dvd_mul_right _ _

namespace Sh
variable (S : Sh cs a b c χ π R)
include S

lemma cardT : Nat.card (Subgroup.closure {a, b} : Subgroup G) = 6 := by
  have I := S.L.I
  rw [PathTheorem.card_dihedral (a := c) ⟨I.c2, I.a2, I.b2, I.c1, I.a1, I.b1, I.ac.symm, I.bc.symm, I.ab⟩]
  have h1 : (a * b) ^ 3 = 1 := by
    have h := S.L.braid
    calc (a * b) ^ 3 = a * b * a * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = b * a * (b * b) * a * b := by rw [h]; simp only [mul_assoc]
      _ = 1 := by rw [I.b2, mul_one, mul_assoc b, I.a2, mul_one, I.b2]
  have h2 : a * b ≠ 1 := fun h => I.ab (by rw [mul_eq_one_iff_eq_inv.1 h]; exact inv_eq_of_mul_eq_one_left I.b2)
  rw [orderOf_eq_prime (p := 3) h1 h2]

/-- only the trivial power of `t` is in `⟨a, b⟩` -/
lemma tT {n : ℤ} (h : turn a b c ^ n ∈ Subgroup.closure {a, b}) : turn a b c ^ n = 1 := by
  obtain ⟨y, hy, hy'⟩ := S.liftT h
  obtain ⟨k, hk⟩ := S.pw 1 1 1 1 y n (Or.inl rfl) (Or.inl rfl) (one_mem _) (one_mem _) (Or.inl hy) (by simpa using hy')
  simp only [one_mul, inv_one, mul_one] at hk
  have h6 : y ^ 6 = 1 := by
    have ha : cs.simple 0 * cs.simple 0 = 1 := cs.simple_mul_simple_self 0
    have hb : cs.simple 1 * cs.simple 1 = 1 := cs.simple_mul_simple_self 1
    have h3 : (cs.simple 0 * cs.simple 1) ^ 3 = 1 := by simpa [triM] using cs.simple_mul_simple_pow 0 1
    rw [T, mem_dihedral ha hb] at hy
    obtain ⟨n, rfl | rfl⟩ := hy
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        show ((cs.simple 0 * cs.simple 1) ^ ((6 : ℕ) : ℤ)) = 1 by rw [zpow_natCast, show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow], one_zpow]
    · have h2 : ((cs.simple 0 * cs.simple 1) ^ n * cs.simple 1) ^ 2 = 1 := by
        have := conj_zpow_right ha hb n
        rw [pow_two]
        calc _ = (cs.simple 0 * cs.simple 1) ^ n * (cs.simple 1 * (cs.simple 0 * cs.simple 1) ^ n * cs.simple 1) := by
              simp only [mul_assoc]
          _ = 1 := by rw [this, zpow_neg, mul_inv_cancel]
      rw [show 6 = 2 * 3 by rfl, pow_mul, h2, one_pow]
  have h7 : tau cs ^ (6 * k) = 1 := by
    rw [mul_comm, zpow_mul, ← hk]; exact_mod_cast h6
  have h8 := loop_inj cs (z := 1) (z' := tau cs ^ (6 * k)) (d := 1) (lp1 cs) (Or.inl ⟨6 * k, rfl, rfl⟩) (one_mem _) (by
    rw [h7]; simp)
  obtain rfl : k = 0 := by omega
  rw [← hy', hk, zpow_zero, map_one]

variable {Z : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))}
  (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
include hZ

lemma hbD : b ∈ 𝔻 := Subgroup.subset_closure (by simp)

lemma Z_iff {p : G ⧸ 𝔻} : p ∈ Z ↔ ∃ e ∈ loopGroup a b c, p = (e : G) ∨ p = (e * a : G) := by
  rw [hZ, S.L.mem_loopPoints (Subgroup.subset_closure (by simp))]

lemma Z_smul {x : G} (hx : x ∈ loopGroup a b c) (p : G ⧸ 𝔻) : x • p ∈ Z ↔ p ∈ Z := by
  have key : ∀ y ∈ loopGroup a b c, ∀ p : G ⧸ 𝔻, p ∈ Z → y • p ∈ Z := by
    intro y hy p hp
    rw [S.Z_iff hZ] at hp ⊢
    obtain ⟨e, he, rfl | rfl⟩ := hp
    · exact ⟨y * e, mul_mem hy he, Or.inl rfl⟩
    · exact ⟨y * e, mul_mem hy he, Or.inr (by rw [Pts.smul_mk, mul_assoc])⟩
  refine ⟨fun h => ?_, key x hx p⟩
  have := key _ (inv_mem hx) _ h
  rwa [inv_smul_smul] at this

lemma ring_Z {e y : G} (he : e ∈ loopGroup a b c) (hy : y ∈ Subgroup.closure {a, b}) :
    ((e * y : G) : G ⧸ 𝔻) ∈ Z := by
  have hb : b ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have hs : a * b * a ∈ loopGroup a b c := Par.s_mem
  rw [S.Z_iff hZ]
  have P := S.L.toPar
  have six : y = 1 ∨ y = a ∨ y = b ∨ y = a * b ∨ y = b * a ∨ y = a * b * a := by
    obtain ⟨n, hn⟩ := (mem_dihedral S.L.I.a2 S.L.I.b2).1 hy
    have h3 : (a * b) ^ (3 : ℤ) = 1 := by
      have := pow_card_eq_one' (x := (⟨a * b, mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))⟩ :
        (Subgroup.closure {a, b} : Subgroup G)))
      have h := S.L.braid
      have : (a * b) ^ 3 = 1 := by
        calc (a * b) ^ 3 = a * b * a * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = b * a * (b * b) * a * b := by rw [h]; simp only [mul_assoc]
          _ = 1 := by rw [S.L.I.b2, mul_one, mul_assoc b, S.L.I.a2, mul_one, S.L.I.b2]
      exact_mod_cast this
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k - 1 := ⟨(n + 1) / 3, by omega⟩
    have e2 : (a * b)⁻¹ = b * a := by rw [mul_inv_rev, P.ia, P.ib]
    have e3 : b * a * b = a * b * a := S.L.braid.symm
    have e4 : a * b * b = a := by rw [mul_assoc, S.L.I.b2, mul_one]
    rcases hk with rfl | rfl | rfl <;> rcases hn with rfl | rfl
    · rw [zpow_mul, h3, one_zpow]; simp
    · rw [zpow_mul, h3, one_zpow]; simp
    · rw [zpow_add, zpow_mul, h3, one_zpow]; simp
    · rw [zpow_add, zpow_mul, h3, one_zpow, one_mul, zpow_one, e4]; simp
    · rw [zpow_sub, zpow_mul, h3, one_zpow, one_mul, zpow_one, e2]; simp
    · rw [zpow_sub, zpow_mul, h3, one_zpow, one_mul, zpow_one, e2, e3]; simp
  rcases six with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨e, he, Or.inl (by rw [mul_one])⟩
  · exact ⟨e, he, Or.inr rfl⟩
  · exact ⟨e, he, Or.inl (QuotientGroup.mk_mul_of_mem _ hb)⟩
  · exact ⟨e, he, Or.inr (by rw [← mul_assoc, QuotientGroup.mk_mul_of_mem _ hb])⟩
  · refine ⟨e * (a * b * a), mul_mem he hs, Or.inl ?_⟩
    rw [S.L.braid, ← mul_assoc e (b * a) b, QuotientGroup.mk_mul_of_mem _ hb]
  · exact ⟨e * (a * b * a), mul_mem he hs, Or.inl rfl⟩

lemma z1 (H : Pts a b c 𝔻) : Z1 a b 𝔻 Z := by
  intro g h
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by rw [h]; omega : 1 < ((tri a b 𝔻 g).filter fun p => p ∈ Z).card)
  obtain ⟨i, hi⟩ := S.hring g ⟨p, (mem_filter.1 hp).1, q, (mem_filter.1 hq).1, hpq,
    (hZ p).1 (mem_filter.1 hp).2, (hZ q).1 (mem_filter.1 hq).2⟩
  have : ((tri a b 𝔻 g).filter fun p => p ∈ Z) = tri a b 𝔻 g := by
    refine filter_true_of_mem fun p hp => ?_
    obtain ⟨y, hy, rfl⟩ := S.tri_y H hp
    have := S.ring_Z hZ (pow_mem Par.turn_mem i) (mul_mem hi hy)
    rwa [← mul_assoc, mul_inv_cancel_left] at this
  rw [this, H.tri_card] at h
  omega

/-- flags from outside `Z` into `Z` -/
lemma wz (hN : Nat.card 𝔻 = 2 * m) :
    (univ.filter fun g : G => (g : G ⧸ 𝔻) ∉ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z).card + 6 * orderOf (turn a b c) ≤
      4 * m * orderOf (turn a b c) := by
  have a2 : ∀ g : G, g * a * a = g := fun g => by rw [mul_assoc, S.L.I.a2, mul_one]
  have hc : Z.card = 2 * orderOf (turn a b c) := by
    rw [← S.h2k, ← Set.ncard_coe_finset]; congr 1; ext p; exact hZ p
  have h1 : (univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z).card = 4 * m * orderOf (turn a b c) := by
    have : (univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z).card = (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z).card :=
      card_bij (fun g _ => g * a) (fun g hg => by simpa using hg) (fun _ _ _ _ h => mul_right_cancel h)
        fun g hg => ⟨g * a, by simpa [a2] using hg, a2 g⟩
    rw [this, card_pts, hN, hc]; ring
  have h2 : 6 * orderOf (turn a b c) ≤ (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z).card := by
    have ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    have e : 6 * orderOf (turn a b c) = ((univ.filter fun g => g ∈ Subgroup.zpowers (turn a b c)) ×ˢ
        (univ.filter fun g => g ∈ Subgroup.closure {a, b})).card := by
      rw [card_product, mul_comm, ← Nat.card_zpowers, ← S.cardT, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Fintype.card_subtype]
    rw [e]
    refine card_le_card_of_injOn (fun x => x.1 * x.2) (fun x hx => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hx)
      have h3 : x.1 ∈ loopGroup a b c := by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (mem_filter.1 h1).2
        rw [← hn]; exact zpow_mem Par.turn_mem n
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, S.ring_Z hZ h3 (mem_filter.1 h2).2, ?_⟩)
      simp only [mul_assoc]
      exact S.ring_Z hZ h3 (mul_mem (mem_filter.1 h2).2 ma)
    · rintro ⟨x, y⟩ h1 ⟨x', y'⟩ h2 h
      obtain ⟨hx, hy⟩ := mem_product.1 (mem_coe.1 h1)
      obtain ⟨hx', hy'⟩ := mem_product.1 (mem_coe.1 h2)
      have h : x * y = x' * y' := h
      replace hx := (mem_filter.1 hx).2
      replace hx' := (mem_filter.1 hx').2
      replace hy := (mem_filter.1 hy).2
      replace hy' := (mem_filter.1 hy').2
      simp only at hx hx' hy hy'
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (mul_mem (inv_mem hx') hx)
      have h3 : x'⁻¹ * x = y' * y⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
      have h4 := S.tT (n := n) (by rw [hn, h3]; exact mul_mem hy' (inv_mem hy))
      rw [hn] at h4
      obtain rfl := inv_mul_eq_one.1 h4
      rw [mul_left_cancel h]
  have h3 : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∉ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z).card +
      (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ Z ∧ ((g * a : G) : G ⧸ 𝔻) ∈ Z).card =
      (univ.filter fun g : G => ((g * a : G) : G ⧸ 𝔻) ∈ Z).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext g; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro g h h'
      exact (mem_filter.1 h).2.1 (mem_filter.1 h').2.1
  omega

omit hZ in
lemma E_ge : 2 * orderOf (turn a b c) ≤ Nat.card (loopGroup a b c) := by
  have h1 : Subgroup.zpowers (turn a b c) ≤ loopGroup a b c := by
    rw [Subgroup.zpowers_le]; exact Par.turn_mem
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h1
  rw [Nat.card_zpowers] at hj
  have h0 : 0 < Nat.card (loopGroup a b c) := Nat.card_pos
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h
  · omega
  · exfalso
    have h2 := Subgroup.eq_of_le_of_card_ge h1 (by rw [Nat.card_zpowers, hj, mul_one])
    have h3 : c ∈ Subgroup.zpowers (turn a b c) := h2 ▸ Par.c_mem
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h3
    have := congrArg χ hn
    rw [map_zpow, S.L.toPar.xt, one_zpow, S.L.xc] at this
    exact absurd this (by decide)
  · rw [hj, mul_comm 2]; exact Nat.mul_le_mul_left _ h

end Sh

end Tiling
