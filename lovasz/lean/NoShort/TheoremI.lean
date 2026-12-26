import NoShort.Transfer
import HardCase.ShortWords

/-! **Theorem I** of `lovasz/EVEN.md`: a Hamilton cycle in every finite quotient of the triangle
group `Δ(3, m, l)`, `m ≥ 21`, `l ≥ 4` even, in which no element of a certain finite set becomes
trivial. -/

open Finset
open Classical

namespace NoShort

universe u
variable {Δ : Type*} [Group Δ] {a b c : Δ} {m l : ℕ} {h : Δ → ℝ}

/-- The elements `(ac)ⁱ` are short words, up to an element of `⟨b, c⟩`. -/
lemma pow_ac (i : ℕ) : ∃ w ∈ M a b c i, ∃ δ ∈ Subgroup.closure {b, c}, (a * c) ^ i = w * δ := by
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  induction i with
  | zero => exact ⟨1, rfl, 1, Subgroup.one_mem _, by simp⟩
  | succ i ih =>
    obtain ⟨w, hw, δ, hδ, h1⟩ := ih
    exact ⟨w * δ * a, step_mem_M hw hδ, c, hc, by rw [pow_succ, h1]; simp only [mul_assoc]⟩

namespace Geo
variable (E : Geo a b c m l h) {G : Type u} [Group G] [Fintype G] {f : Δ →* G} {N : ℕ}
  (hS : NoShortRel f a b c N) (hf : Function.Surjective f)
include E hS

/-- The points of the polygon. -/
noncomputable def poly (f : Δ →* G) (a b c : Δ) (l : ℕ) : Finset (G ⧸ DD f b c) :=
  HardCase.walkPoints (f a) (DD f b c) l fun _ => f c

omit [Fintype G] E hS in
lemma mem_poly {p : G ⧸ DD f b c} : p ∈ poly f a b c l ↔ ∃ i < l, p = (f ((a * c) ^ i) : G) := by
  rw [poly, HardCase.mem_walkPoints]
  simp only [HardCase.walk_const, map_pow, map_mul]

omit [Fintype G] in
lemma polygon_walk (hl : 0 < l) (hN : l ≤ N) :
    HardCase.ShortWalk (f a) (f b) (f c) (DD f b c) l fun _ => f c := by
  refine ⟨fun _ => Or.inr rfl, ?_, ?_⟩
  · rw [HardCase.walk_const, ← map_mul, ← map_pow, E.acl, map_one]
  · have key : ∀ i j, i ≤ j → j < l → ((f ((a * c) ^ i) : G) : G ⧸ DD f b c) =
        (f ((a * c) ^ j) : G) → i = j := by
      intro i j hij hj h1
      obtain ⟨w, hw, δ, hδ, e1⟩ := pow_ac (a := a) (b := b) (c := c) i
      obtain ⟨w', hw', δ', hδ', e2⟩ := pow_ac (a := a) (b := b) (c := c) j
      rw [e1, e2] at h1
      obtain ⟨ε, hε, h2⟩ := transfer hS (M_mono (by omega) hw) (M_mono (by omega) hw') hδ hδ' h1
      rw [← e1, ← e2] at h2
      have h3 : (a * c) ^ (j - i) = ε := by
        have : (a * c) ^ i * (a * c) ^ (j - i) = (a * c) ^ i * ε := by
          rw [← pow_add, Nat.add_sub_cancel' hij, h2]
        exact mul_left_cancel this
      have := Nat.eq_zero_of_dvd_of_lt (E.ac_ord (j - i) (by rw [h3]; exact hε)) (by omega)
      omega
    intro i hi j hj h1
    simp only [HardCase.walk_const, ← map_mul, ← map_pow] at h1
    rcases le_total i j with h2 | h2
    · exact key i j h2 hj h1
    · exact (key j i h2 hi h1.symm).symm

omit [Fintype G] in
/-- A neighbour of the polygon that is not higher than the polygon lies on it. -/
lemma low_in_poly (hm : 0 < m) (hl : 0 < l) {i : ℕ} (hi : i < l) {δ : Δ}
    (hδ : δ ∈ Subgroup.closure {b, c}) (hle : h ((a * c) ^ i * δ * a) ≤ h 1) :
    (δ = 1 ∨ δ = c) ∧ ((f ((a * c) ^ i * δ * a) : G) : G ⧸ DD f b c) ∈ poly f a b c l := by
  have ha : a ∈ Subgroup.closure {a, c} := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure {a, c} := Subgroup.subset_closure (by simp)
  have hc' : f c ∈ DD f b c := f_mem f (Subgroup.subset_closure (by simp))
  have h1 := E.nearE hm (Subgroup.pow_mem _ (Subgroup.mul_mem _ ha hc) i) hδ hle
  refine ⟨h1, mem_poly.2 ?_⟩
  have red : ∀ n, ∃ j < l, (a * c) ^ n = (a * c) ^ j := fun n =>
    ⟨n % l, Nat.mod_lt _ hl, pow_eq_pow_mod n E.acl⟩
  rcases h1 with rfl | rfl
  · obtain ⟨j, hj, h2⟩ := red (i + 1)
    refine ⟨j, hj, ?_⟩
    rw [← h2, pow_succ, ← mul_assoc, map_mul f _ c, QuotientGroup.mk_mul_of_mem _ hc', mul_one]
  · obtain ⟨j, hj, h2⟩ := red (i + (l - 1))
    refine ⟨j, hj, ?_⟩
    rw [← h2]
    congr 2
    have h3 : (a * δ) ^ (l - 1) * (a * δ) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hl, E.acl]
    have h4 : (a * δ) ^ (l - 1) = δ * a := by
      rw [eq_inv_of_mul_eq_one_left h3, mul_inv_rev, inv_eq_of_mul_eq_one_left E.a2,
        inv_eq_of_mul_eq_one_left E.c2]
    rw [pow_add, h4, mul_assoc]

include hf

/-- A point outside the polygon has at most two edges to it. -/
lemma edges_poly (hm : 0 < m) (hl : 0 < l) (hN : l + 1 ≤ N) {p : G ⧸ DD f b c}
    (hp : p ∉ poly f a b c l) : (univ.filter fun x : G => (x : G ⧸ DD f b c) = p ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ poly f a b c l).card ≤ 2 := by
  by_cases h0 : ∃ x : G, (x : G ⧸ DD f b c) = p ∧ ((x * f a : G) : G ⧸ DD f b c) ∈ poly f a b c l
  swap
  · push Not at h0
    rw [filter_eq_empty_iff.2 fun x _ hx => h0 x hx.1 hx.2]; simp
  obtain ⟨x, rfl, hx⟩ := h0
  obtain ⟨i, hi, h1⟩ := mem_poly.1 hx
  -- `x` is a short word
  have h1' : ((x * f a : G) : G ⧸ DD f b c) = (1 * f ((a * c) ^ i) : G) := by rw [one_mul]; exact h1
  obtain ⟨δ, hδ, h2⟩ := overP E hS hf h1'
  rw [one_mul] at h2
  have hxe : x = f ((a * c) ^ i * δ * a) := by
    rw [map_mul f _ a, ← h2, mul_assoc, ← map_mul, E.a2, map_one, mul_one]
  obtain ⟨w₀, hw₀, δ₀, hδ₀, e1⟩ := pow_ac (a := a) (b := b) (c := c) i
  have hw : (a * c) ^ i * δ * a ∈ M a b c l := by
    rw [e1, mul_assoc w₀]
    exact M_mono hi (step_mem_M hw₀ (Subgroup.mul_mem _ hδ₀ hδ))
  have hhigh : h 1 < h ((a * c) ^ i * δ * a) := by
    by_contra hle
    push Not at hle
    exact hp (by rw [hxe]; exact (E.low_in_poly hS hm hl hi hδ hle).2)
  set w := (a * c) ^ i * δ * a with hwdef
  obtain ⟨δ₁, δ₂, h12⟩ := E.near2 hm w
  refine (card_le_card (t := {f (w * δ₁), f (w * δ₂)}) fun y hy => ?_).trans card_le_two
  obtain ⟨-, hy1, hy2⟩ := mem_filter.1 hy
  obtain ⟨δ', hδ', rfl⟩ := overP E hS hf (w := w) (x₀ := 1) (x := y) (by rw [hy1, hxe, one_mul])
  rw [one_mul] at hy2 ⊢
  obtain ⟨j, hj, h3⟩ := mem_poly.1 hy2
  obtain ⟨w₁, hw₁, δ₃, hδ₃, e2⟩ := pow_ac (a := a) (b := b) (c := c) j
  obtain ⟨ε, hε, h4⟩ := transfer hS (M_mono hN (step_mem_M hw hδ')) (M_mono (by omega) hw₁)
    (Subgroup.one_mem _) hδ₃ (by rw [mul_one, map_mul f _ a, h3, e2])
  rw [← e2, mul_one] at h4
  have h5 : h (w * δ' * a) = h 1 := by
    rw [← E.hD hε, ← h4]
    exact E.hE _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) j)
  rcases h12 δ' hδ' (by rw [h5]; exact hhigh.le) with rfl | rfl <;> simp

/-- A point of the polygon has at most two edges to the polygon. -/
lemma edges_in_poly (hm : 0 < m) (hl : 0 < l) (hN : l + 1 ≤ N) {p : G ⧸ DD f b c}
    (hp : p ∈ poly f a b c l) : (univ.filter fun x : G => (x : G ⧸ DD f b c) = p ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ poly f a b c l).card ≤ 2 := by
  obtain ⟨i, hi, rfl⟩ := mem_poly.1 hp
  obtain ⟨w₀, hw₀, δ₀, hδ₀, e1⟩ := pow_ac (a := a) (b := b) (c := c) i
  refine (card_le_card (t := {f ((a * c) ^ i * 1), f ((a * c) ^ i * c)}) fun y hy => ?_).trans
    card_le_two
  obtain ⟨-, hy1, hy2⟩ := mem_filter.1 hy
  obtain ⟨δ, hδ, rfl⟩ := overP E hS hf (w := (a * c) ^ i) (x₀ := 1) (x := y) (by rw [hy1, one_mul])
  rw [one_mul] at hy2 ⊢
  obtain ⟨j, hj, h3⟩ := mem_poly.1 hy2
  obtain ⟨w₁, hw₁, δ₃, hδ₃, e2⟩ := pow_ac (a := a) (b := b) (c := c) j
  have hw : (a * c) ^ i * δ * a ∈ M a b c l := by
    rw [e1, mul_assoc w₀]
    exact M_mono hi (step_mem_M hw₀ (Subgroup.mul_mem _ hδ₀ hδ))
  obtain ⟨ε, hε, h4⟩ := transfer hS (M_mono (by omega) hw) (M_mono (by omega) hw₁)
    (Subgroup.one_mem _) hδ₃ (by rw [mul_one, map_mul f _ a, h3, e2])
  rw [← e2, mul_one] at h4
  have h5 : h ((a * c) ^ i * δ * a) = h 1 := by
    rw [← E.hD hε, ← h4]
    exact E.hE _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp))) j)
  rcases (E.low_in_poly (f := f) hS hm hl hi hδ h5.le).1 with rfl | rfl <;> simp

/-- **Theorem I, for one quotient.** -/
theorem hamilton_of_noShort [DecidableEq G] (hm : 21 ≤ m) (hl : 4 ≤ l) (hle : Even l) (hN : 4 * l + 9 ≤ N) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({f a, f b, f c} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
  have hm0 : 0 < m := by omega
  have H := E.pts hS hf (by omega)
  have ho : ∀ x : G, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 =>
    orderOf_eq_prime (by rw [pow_two, h1]) h2
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hb1 : f b ≠ 1 := fun h1 => by
    have h2 := inj_D hS hbD (Subgroup.one_mem _) (by rw [h1, map_one])
    have h3 := E.bc_c 1
    rw [h2, pow_one, one_mul, E.c2] at h3
    exact h3 rfl
  have hc1 : f c ≠ 1 := fun h1 => by
    have h2 := inj_D hS hcD (Subgroup.one_mem _) (by rw [h1, map_one])
    have h3 := E.bc_c 0
    rw [h2] at h3; simp at h3
  have hbc : f b ≠ f c := fun h1 => by
    have h2 := inj_D hS hbD hcD h1
    have h3 := Nat.le_of_dvd one_pos (E.bc_ord 1 (by rw [h2, pow_one, E.c2]))
    omega
  have ha1 : f a ≠ 1 := fun h1 => H.a_notMem (by rw [h1]; exact Subgroup.one_mem _)
  have hab : f a ≠ f b := fun h1 => H.a_notMem (by rw [h1]; exact f_mem f hbD)
  have hac : f a ≠ f c := fun h1 => H.a_notMem (by rw [h1]; exact f_mem f hcD)
  have I : TheoremD.Invs (f a) (f b) (f c) := ⟨H.a2, H.b2, H.c2, ha1, hb1, hc1, hab, hac, hbc⟩
  by_cases hv : Even (Nat.card (G ⧸ DD f b c))
  swap
  · exact HardCase.cycle_of_odd I (ho _ H.a2 ha1) (ho _ H.b2 hb1) (ho _ H.c2 hc1) H.gen
      (by rw [← map_mul, ← map_pow, E.ab3, map_one]) hv
  have W := E.polygon_walk hS (by omega) (show l ≤ N by omega)
  have hcard : (poly f a b c l).card = l := W.card_points
  obtain ⟨hD1, hD2⟩ := E.degree hS hf hm0 (by omega)
  have hD : 42 ≤ Nat.card (DD f b c) := by omega
  -- triples that meet the polygon
  have hT : ∀ p, p ∉ poly f a b c l → (univ.filter fun g => p ∈ HardCase.tri (f a) (f b) (DD f b c) g ∧
      ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ poly f a b c l).card ≤ 12 := fun p hp => by
    have h1 := six H p (fun q => q ∈ poly f a b c l) hp
    have h2 := E.edges_poly hS hf hm0 (by omega) (by omega) hp
    exact le_trans (by convert h1) (Nat.mul_le_mul_left 6 h2)
  -- small sets
  have small : ∀ B : Finset (G ⧸ DD f b c), Disjoint B (poly f a b c l) → 3 ≤ B.card →
      B.card + 1 ≤ N → 23 * (3 * Nat.card (DD f b c)) ≤ 10 * (univ.filter fun g =>
        (∀ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∉ poly f a b c l) ∧
        (∃ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∈ B) ∧
        ∃ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∉ B).card := by
    intro B hB h3 hBN
    have h1 := E.small_cut hS hf hm0 (by omega) B hBN
    have h2 : HardCase.Pts.cr (f a) (f b) (DD f b c) B ≤ (univ.filter fun g =>
        (∀ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∉ poly f a b c l) ∧
        (∃ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∈ B) ∧
        ∃ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∉ B).card +
        ∑ p ∈ B, (univ.filter fun g => p ∈ HardCase.tri (f a) (f b) (DD f b c) g ∧
          ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ poly f a b c l).card := by
      refine le_trans (card_le_card (t := _ ∪ B.biUnion fun p => univ.filter fun g =>
        p ∈ HardCase.tri (f a) (f b) (DD f b c) g ∧
          ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ poly f a b c l) fun g hg => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      obtain ⟨-, ⟨p, hp, hpB⟩, h5⟩ := mem_filter.1 hg
      by_cases h4 : ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ poly f a b c l
      · exact mem_union_right _ (mem_biUnion.2 ⟨p, hpB, mem_filter.2 ⟨mem_univ _, hp, h4⟩⟩)
      · push Not at h4
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, ⟨p, hp, hpB⟩, h5⟩)
    have h4 : ∑ p ∈ B, (univ.filter fun g => p ∈ HardCase.tri (f a) (f b) (DD f b c) g ∧
          ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ poly f a b c l).card ≤ B.card * 12 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun p hp => hT p (disjoint_left.1 hB hp)
    have h5 := Nat.mul_le_mul h3 (show 102 ≤ 3 * Nat.card (DD f b c) - 24 by omega)
    have h6 : B.card * (3 * Nat.card (DD f b c)) =
        B.card * (3 * Nat.card (DD f b c) - 24) + B.card * 24 := by
      rw [← Nat.mul_add]; congr 1; omega
    have h7 := Nat.mul_le_mul_right (3 * Nat.card (DD f b c) - 24) h3
    omega
  have hK : HardCase.CondK (f a) (f b) (DD f b c) (poly f a b c l) := by
    intro B hB h3 h3'
    by_cases h1 : B.card + 1 ≤ N
    · exact small B hB h3 h1
    set B' := univ.filter fun p => p ∉ B ∧ p ∉ poly f a b c l with hB'
    by_cases h2 : B'.card + 1 ≤ N
    · have := small B' (disjoint_left.2 fun p hp => (mem_filter.1 hp).2.2) h3' h2
      refine this.trans (Nat.mul_le_mul_left _ (card_le_card fun g hg => ?_))
      obtain ⟨-, k1, ⟨p, hp, hpB⟩, q, hq, hqB⟩ := mem_filter.1 hg
      refine mem_filter.2 ⟨mem_univ _, k1, ⟨q, hq, ?_⟩, p, hp, (mem_filter.1 hpB).2.1⟩
      by_contra h
      exact hqB (mem_filter.2 ⟨mem_univ _, h, k1 q hq⟩)
    · push Not at h1 h2
      have h4 := E.large_cut hS hf hm0 (k := 2 * l + 4) (by omega) (by omega) B (by omega) (by
        have : B'.card ≤ Bᶜ.card := card_le_card fun p hp => mem_compl.2 (mem_filter.1 hp).2.1
        omega)
      have h5 : HardCase.Pts.cr (f a) (f b) (DD f b c) B ≤ (univ.filter fun g =>
          (∀ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∉ poly f a b c l) ∧
          (∃ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∈ B) ∧
          ∃ p ∈ HardCase.tri (f a) (f b) (DD f b c) g, p ∉ B).card +
          ∑ p ∈ poly f a b c l, (univ.filter fun g =>
            p ∈ HardCase.tri (f a) (f b) (DD f b c) g).card := by
        refine le_trans (card_le_card (t := _ ∪ (poly f a b c l).biUnion fun p => univ.filter fun g =>
          p ∈ HardCase.tri (f a) (f b) (DD f b c) g) fun g hg => ?_) ((card_union_le _ _).trans
            (Nat.add_le_add_left card_biUnion_le _))
        obtain ⟨-, h5⟩ := mem_filter.1 hg
        by_cases h4 : ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ poly f a b c l
        · obtain ⟨q, hq, hqZ⟩ := h4
          exact mem_union_right _ (mem_biUnion.2 ⟨q, hqZ, mem_filter.2 ⟨mem_univ _, hq⟩⟩)
        · push Not at h4
          exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, h5⟩)
      rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul, hcard] at h5
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 126 ≤ 3 * Nat.card (DD f b c) by omega)
      rw [hy] at h4 h5 ⊢
      rw [show 126 + y - 12 = 114 + y by omega] at h4
      nlinarith [Nat.zero_le (l * y)]
  have hM : HardCase.CondM (f a) (f b) (DD f b c) (poly f a b c l) := by
    have hz : ∀ p ∈ poly f a b c l, (univ.filter fun g => p ∈ HardCase.tri (f a) (f b) (DD f b c) g ∧
        ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ (poly f a b c l).erase p).card ≤ 12 := by
      intro p hp
      have h1 := six H p (fun q => q ∈ (poly f a b c l).erase p) (notMem_erase p _)
      have h2 := E.edges_in_poly hS hf hm0 (by omega) (by omega) hp
      have h3 : (univ.filter fun x : G => (x : G ⧸ DD f b c) = p ∧
          ((x * f a : G) : G ⧸ DD f b c) ∈ (poly f a b c l).erase p).card ≤ 2 :=
        (card_le_card fun x hx => by
          obtain ⟨-, h4, h5⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨mem_univ _, h4, mem_of_mem_erase h5⟩).trans h2
      exact le_trans (by convert h1) (Nat.mul_le_mul_left 6 h3)
    have h1 : ∑ p ∈ poly f a b c l, (univ.filter fun g => p ∈ HardCase.tri (f a) (f b) (DD f b c) g).card ≤
        (univ.filter fun g => ((HardCase.tri (f a) (f b) (DD f b c) g).filter
          fun p => p ∈ poly f a b c l).card = 1).card +
        ∑ p ∈ poly f a b c l, (univ.filter fun g => p ∈ HardCase.tri (f a) (f b) (DD f b c) g ∧
          ∃ q ∈ HardCase.tri (f a) (f b) (DD f b c) g, q ∈ (poly f a b c l).erase p).card := by
      simp only [card_filter]
      rw [sum_comm, sum_comm (s := poly f a b c l), ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      rw [← card_filter, ← card_filter, ← card_filter]
      have e : (poly f a b c l).filter (fun p => p ∈ HardCase.tri (f a) (f b) (DD f b c) g) =
          (HardCase.tri (f a) (f b) (DD f b c) g).filter fun p => p ∈ poly f a b c l := by
        ext p; simp [and_comm]
      by_cases h : ((HardCase.tri (f a) (f b) (DD f b c) g).filter
          fun p => p ∈ poly f a b c l).card = 1
      · rw [e, if_pos h, h]; exact Nat.le_add_right _ _
      · refine le_trans (card_le_card fun p hp => ?_) (Nat.le_add_left _ _)
        have hp' := hp
        rw [e] at hp'
        have : 1 < ((HardCase.tri (f a) (f b) (DD f b c) g).filter
            fun p => p ∈ poly f a b c l).card := by
          have := card_pos.2 ⟨p, hp'⟩; omega
        obtain ⟨q, hq, hqp⟩ := exists_mem_ne this p
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
        exact mem_filter.2 ⟨hp1, hp2, q, hq1, mem_erase.2 ⟨hqp, hq2⟩⟩
    rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul, hcard] at h1
    have h2 := sum_le_sum hz
    rw [sum_const, smul_eq_mul, hcard] at h2
    unfold HardCase.CondM
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 126 ≤ 3 * Nat.card (DD f b c) by omega)
    rw [hy] at h1 ⊢
    nlinarith [Nat.mul_le_mul_right y hl]
  obtain ⟨S, hS1, hS2⟩ := HardCase.even_criterion H (by rw [hD2]; exact hD) hv
    (by rw [hcard]; exact hle) (card_pos.1 (by omega)) (fun p hp => by
      have h1 := hT p hp
      refine le_trans (Nat.mul_le_mul_left 6 ?_) (show 6 * 12 ≤ 3 * Nat.card (DD f b c) by omega)
      exact h1) hK hM
  exact W.hamiltonian (by omega) I H.braid hS1 hS2

end Geo

/-- **Theorem I** of `EVEN.md`. Let `m ≥ 21` and let `l ≥ 4` be even. There is a finite set `S` of
elements `≠ 1` of `Δ = ⟨a, b, c | a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1⟩` such that for every
normal subgroup `N` of finite index that contains no element of `S`, the Cayley graph of `Δ / N`
has a Hamilton cycle. -/
theorem theoremI (m l : ℕ) (hm : 21 ≤ m) (hl : 4 ≤ l) (hle : Even l) :
    ∃ S : Finset (Tri m l), 1 ∉ S ∧ ∀ (N : Subgroup (Tri m l)) [N.Normal] [N.FiniteIndex],
      (∀ s ∈ S, s ∉ N) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley
        ({(ta m l : Tri m l ⧸ N), (tb m l : Tri m l ⧸ N), (tc m l : Tri m l ⧸ N)} :
          Set (Tri m l ⧸ N))).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨h, E⟩ := exists_geo (m := m) (l := l) (by omega) hl
  have hfin := E.fin_Short (by omega) (4 * l + 9)
  refine ⟨hfin.toFinset, fun h1 => ((hfin.mem_toFinset).1 h1).1 rfl, fun N _ _ hN => ?_⟩
  haveI : Fintype (Tri m l ⧸ N) := Fintype.ofFinite _
  refine E.hamilton_of_noShort (f := QuotientGroup.mk' N) (N := 4 * l + 9) (fun g hg h1 => ?_)
    (QuotientGroup.mk'_surjective N) hm hl hle le_rfl
  exact hN g ((hfin.mem_toFinset).2 hg) ((QuotientGroup.eq_one_iff g).1 h1)

/-! ### The same with words -/

/-- The value of a word in three letters. -/
def val {G : Type*} [Group G] (a b c : G) (L : List (Fin 3)) : G := (L.map ![a, b, c]).prod

section Words
variable {G : Type*} [Group G] {a b c : G}

lemma val_append (L L' : List (Fin 3)) : val a b c (L ++ L') = val a b c L * val a b c L' := by
  simp [val]

lemma val_reverse (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (L : List (Fin 3)) :
    val a b c L.reverse = (val a b c L)⁻¹ := by
  induction L with
  | nil => simp [val]
  | cons i L ih =>
    have h : val a b c [i] * val a b c [i] = 1 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
      rcases this with rfl | rfl | rfl <;> simp [val, ha, hb, hc]
    have e : val a b c (i :: L) = val a b c [i] * val a b c L := by
      rw [← val_append, List.singleton_append]
    rw [List.reverse_cons, val_append, ih, e, mul_inv_rev, inv_eq_of_mul_eq_one_left h]

lemma val_pow (L : List (Fin 3)) (n : ℕ) :
    val a b c (List.replicate n L).flatten = val a b c L ^ n := by
  induction n with
  | zero => simp [val]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, val_append, ih, pow_succ']

lemma val_map {H : Type*} [Group H] (f : G →* H) (L : List (Fin 3)) :
    f (val a b c L) = val (f a) (f b) (f c) L := by
  induction L with
  | nil => simp [val]
  | cons i L ih =>
    rw [← List.singleton_append, val_append, val_append, map_mul, ih]
    congr 1
    have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases this with rfl | rfl | rfl <;> simp [val]

end Words

lemma Geo.word_D (E : Geo a b c m l h) (hm : 0 < m) {δ : Δ} (hδ : δ ∈ Subgroup.closure {b, c}) :
    ∃ L : List (Fin 3), L.length + 1 ≤ 2 * m ∧ val a b c L = δ := by
  have e : val a b c [1, 2] = b * c := by simp [val]
  obtain ⟨i, hi, rfl | rfl⟩ := (E.dih hm).1 hδ
  · refine ⟨(List.replicate i [1, 2]).flatten, ?_, by rw [val_pow, e]⟩
    simp; omega
  · refine ⟨[2] ++ (List.replicate i [1, 2]).flatten, ?_, by rw [val_append, val_pow, e]; simp [val]⟩
    simp; omega

lemma Geo.word_M (E : Geo a b c m l h) (hm : 0 < m) (n : ℕ) {w : Δ} (hw : w ∈ M a b c n) :
    ∃ L : List (Fin 3), L.length ≤ n * (2 * m) ∧ val a b c L = w := by
  induction n generalizing w with
  | zero => exact ⟨[], by simp, by rw [show w = 1 from hw]; simp [val]⟩
  | succ n ih =>
    rcases hw with hw | ⟨w', hw', δ, hδ, rfl⟩
    · obtain ⟨L, h1, h2⟩ := ih hw
      exact ⟨L, by rw [Nat.succ_mul]; omega, h2⟩
    · obtain ⟨L, h1, rfl⟩ := ih hw'
      obtain ⟨L', h2, rfl⟩ := E.word_D hm hδ
      refine ⟨L ++ L' ++ [0], ?_, by rw [val_append, val_append]; simp [val]⟩
      rw [Nat.succ_mul]; simp; omega

/-- **Theorem I with an explicit bound.** Let `m ≥ 21`, let `l ≥ 4` be even, and let `G` be a finite
group generated by `a`, `b`, `c` with `a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1`. If every word of
length at most `2m (8l + 19)` that is 1 in `G` is a consequence of these relations, then the Cayley
graph of `G` has a Hamilton cycle. -/
theorem theoremI_words (m l : ℕ) (hm : 21 ≤ m) (hl : 4 ≤ l) (hle : Even l)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1)
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * m * (8 * l + 19) → val a b c L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨h, E⟩ := exists_geo (m := m) (l := l) (by omega) hl
  have hr : ∀ r ∈ rels m l, FreeGroup.lift ![a, b, c] r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    exacts [ha, hb, hc, hab, hbc, hac]
  let f : Tri m l →* G := PresentedGroup.toGroup hr
  have fa : f (ta m l) = a := PresentedGroup.toGroup.of hr
  have fb : f (tb m l) = b := PresentedGroup.toGroup.of hr
  have fc : f (tc m l) = c := PresentedGroup.toGroup.of hr
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← tgen, MonoidHom.map_closure,
      Set.image_insert_eq, Set.image_pair, fa, fb, fc, hgen]
  have main := E.hamilton_of_noShort (f := f) (N := 4 * l + 9) (fun g hg h1 => ?_) hf hm hl hle le_rfl
  · rw [fa, fb, fc] at main; exact main
  · obtain ⟨h0, w, hw, w', hw', δ, hδ, rfl⟩ := hg
    obtain ⟨L, l1, rfl⟩ := E.word_M (by omega) _ hw
    obtain ⟨L', l2, rfl⟩ := E.word_M (by omega) _ hw'
    obtain ⟨L'', l3, rfl⟩ := E.word_D (by omega) hδ
    have e : ∀ {H : Type _} [Group H] (a b c : H), a * a = 1 → b * b = 1 → c * c = 1 →
        val a b c (L.reverse ++ L' ++ L'') = (val a b c L)⁻¹ * val a b c L' * val a b c L'' :=
      fun a b c h1 h2 h3 => by rw [val_append, val_append, val_reverse h1 h2 h3]
    apply h0
    rw [← e _ _ _ E.a2 E.b2 E.c2]
    refine hshort _ ?_ ?_
    · simp only [List.length_append, List.length_reverse]
      calc L.length + L'.length + L''.length
          ≤ (4 * l + 9) * (2 * m) + (4 * l + 9) * (2 * m) + 2 * m := by omega
        _ = 2 * m * (8 * l + 19) := by ring
    · rw [← h1, ← e _ _ _ E.a2 E.b2 E.c2, val_map, fa, fb, fc]

end NoShort

