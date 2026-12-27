import LargeOdd.Blocks
import Explicit.Average
import FaceAny.Group
import PathTheorem.ContractGroup

/-! The count for a group with `D ∩ aDa = 1`: sets of points that expand, and the average distance. -/

namespace LargeOdd

universe u

open Finset HardCase FaceAny PathTheorem
open Tiling (esc esc_mul card_pts)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {m ν : ℕ}

lemma esc_eq [Fintype G] (B : Finset (G ⧸ D)) (h : G) : esc D B h =
    ∑ g : G, if (g : G ⧸ D) ∈ B ∧ ((g * h : G) : G ⧸ D) ∉ B then 1 else 0 := by
  rw [esc, card_filter]
  exact sum_congr rfl fun g _ => by congr

/-- the number of edges from the points of `A` to the points of `B` -/
noncomputable def out [Fintype G] (a : G) (D : Subgroup G) (A B : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g : G => (g : G ⧸ D) ∈ A ∧ ((g * a : G) : G ⧸ D) ∈ B).card

section
variable [Fintype G] (H : Free2 a b c D m)
include H

/-- the edges between two disjoint sets, counted at the elements of the group and at the triples -/
lemma cross₂ {A A' : Finset (G ⧸ D)} (hd : Disjoint A A') :
    ∑ g, np (tri a b D) A g * np (tri a b D) A' g = 6 * out a D A A' := by
  let f : G → ℕ := fun h => if (h : G ⧸ D) ∈ A ∧ ((h * a : G) : G ⧸ D) ∈ A' then 1 else 0
  have hf : out a D A A' = ∑ g, f g := card_filter _ _
  have hr : ∀ r : G, ∑ g, f (g * r) = out a D A A' := fun r => by
    rw [hf]; exact Fintype.sum_equiv (Equiv.mulRight r) _ _ fun g => rfl
  have key : ∀ g, np (tri a b D) A g * np (tri a b D) A' g =
      f (g * 1) + f (g * a) + f (g * b) + f (g * (b * a)) + f (g * (a * b)) + f (g * (a * b * a)) := by
    intro g
    have n1 := H.ne1 g
    have n2 := H.ne2 g
    have n3 := H.ne3 g
    have e1 : ((g * b : G) : G ⧸ D) = g := H.pb g
    have e2 : ((g * a * b : G) : G ⧸ D) = (g * a : G) := H.pb _
    have e3 : ((g * a * b * a : G) : G ⧸ D) = (g * b * a : G) := H.paba g
    have e4 : g * b * a * a = g * b := H.aa _
    have e5 : g * a * b * a * a = g * a * b := H.aa _
    have e6 : g * a * a = g := H.aa _
    have hn : ∀ B : Finset (G ⧸ D), np (tri a b D) B g = (if (g : G ⧸ D) ∈ B then 1 else 0) +
        (if ((g * a : G) : G ⧸ D) ∈ B then 1 else 0) + if ((g * b * a : G) : G ⧸ D) ∈ B then 1 else 0 := by
      intro B
      have : (tri a b D g) = ({(g : G ⧸ D), ((g * a : G) : G ⧸ D), ((g * b * a : G) : G ⧸ D)} : Finset _) := by
        ext p; simp [tri]
      rw [np, card_filter, this, sum_insert (by simp [n1, n2]), sum_pair n3, add_assoc]
    rw [hn, hn]
    simp only [f, ← mul_assoc, e4, e5, e6, e1, e2, e3, mul_one]
    have d : ∀ p, p ∈ A → p ∉ A' := fun p hp => disjoint_left.1 hd hp
    have d1 := d (g : G ⧸ D)
    have d2 := d ((g * a : G) : G ⧸ D)
    have d3 := d ((g * b * a : G) : G ⧸ D)
    by_cases h1 : (g : G ⧸ D) ∈ A <;> by_cases h2 : ((g * a : G) : G ⧸ D) ∈ A <;>
      by_cases h3 : ((g * b * a : G) : G ⧸ D) ∈ A <;> simp_all <;> split_ifs <;> rfl
  rw [sum_congr rfl fun g _ => key g]
  simp only [sum_add_distrib, hr]
  ring

/-- the edges that leave a set, counted at the elements of the group and at the triples -/
lemma cross (A : Finset (G ⧸ D)) :
    ∑ g, np (tri a b D) A g * np (tri a b D) Aᶜ g = 6 * esc D A a := by
  rw [cross₂ H disjoint_compl_right, out, esc_eq, card_filter]
  simp only [mem_compl]

/-- The conditions of the count. -/
lemma toSysB {Z : Finset (G ⧸ D)} {s : G ⧸ D} (hs : s ∈ Z) (hm : 8 ≤ m) (hν : 3 * ν ≤ m) (h2 : 2 ≤ Z.card)
    (hv : Even (Nat.card (G ⧸ D))) (hn : ∀ p, (Z.filter fun q => Arc a D p q).card ≤ ν) :
    SysB (tri a b D) s (1 / 6 : ℚ) m ν Z := by
  have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcod : ∀ x y, x ≠ y → (1 / 6 : ℚ) * (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤ 1 := by
    intro x y h
    have h1 : 2 * m * (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤ 2 * (3 * (2 * m)) := by
      have := H.codeg_le x y h
      unfold Pts.cod at this
      rw [H.deg_two_m, H.cardD] at this
      convert this
    have h1 : (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤ 6 := by
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * m)
      calc _ ≤ _ := h1
        _ = _ := by ring
    have : ((univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card : ℚ) ≤ 6 := by exact_mod_cast h1
    linarith
  exact
    { card3 := H.tri_card
      wpos := by norm_num
      hn := by exact_mod_cast hm
      hν := by exact_mod_cast hν
      deg := fun x => by
        have h : (univ.filter fun g => x ∈ tri a b D g).card = 3 * (2 * m) := by
          rw [← H.cardD]; convert H.deg_eq x
        rw [h]; push_cast; ring
      cod := hcod
      mem := hs
      two := h2
      even := by rwa [← Nat.card_eq_fintype_card]
      nb := fun x => by
        have h1 : μ (1 / 6 : ℚ) (fun t => if x ∈ tri a b D t then np (tri a b D) (Z.erase x) t else 0) =
            ∑ z ∈ Z.erase x, (1 / 6 : ℚ) * (univ.filter fun g => x ∈ tri a b D g ∧ z ∈ tri a b D g).card := by
          rw [inc (fun t => x ∈ tri a b D t)]
          exact sum_congr rfl fun z _ => μ_card _
        rw [h1]
        have h3 : ∀ z ∈ Z.erase x, z ∉ Z.filter (fun q => Arc a D x q) →
            (1 / 6 : ℚ) * (univ.filter fun g => x ∈ tri a b D g ∧ z ∈ tri a b D g).card = 0 := by
          intro z hz hz'
          have hzx := ne_of_mem_erase hz
          rw [card_eq_zero.2, Nat.cast_zero, mul_zero]
          refine filter_eq_empty_iff.2 fun g _ h => hz' (mem_filter.2 ⟨mem_of_mem_erase hz, ?_⟩)
          obtain ⟨g1, g2, g3⟩ : ((g * b : G) : G ⧸ D) = g ∧ ((g * a * b : G) : G ⧸ D) = (g * a : G) ∧
            ((g * a * b * a : G) : G ⧸ D) = (g * b * a : G) := ⟨H.pb g, H.pb _, H.paba g⟩
          have a1 : Arc a D (g : G ⧸ D) (g * a : G) := ⟨g, rfl, rfl⟩
          have a2 : Arc a D (g : G ⧸ D) (g * b * a : G) := ⟨g * b, g1, rfl⟩
          have a3 : Arc a D ((g * a : G) : G ⧸ D) (g * b * a : G) := ⟨g * a * b, g2, g3⟩
          have hx := h.1; have hy := h.2
          simp only [tri, mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first
            | exact absurd rfl hzx
            | assumption
            | exact arc_symm H.toPts (by assumption)
        rw [← sum_subset (s₁ := (Z.erase x).filter fun q => Arc a D x q) (filter_subset _ _) fun z hz hz' =>
          h3 z hz fun h => hz' (mem_filter.2 ⟨hz, (mem_filter.1 h).2⟩)]
        refine (sum_le_card_nsmul _ _ 1 fun z hz =>
          hcod x z (ne_of_mem_erase (mem_filter.1 hz).1).symm).trans ?_
        rw [nsmul_one]
        exact_mod_cast (card_le_card (filter_subset_filter _ (erase_subset x Z))).trans (hn x) }

lemma toSysE {Z : Finset (G ⧸ D)} {s : G ⧸ D} (hs : s ∈ Z) (hm : 8 ≤ m) (hν : 3 * ν ≤ m) (h2 : 2 ≤ Z.card)
    (hv : Even (Nat.card (G ⧸ D))) (hn : ∀ p, (Z.filter fun q => Arc a D p q).card ≤ ν)
    (hE : ∀ B : Finset (G ⧸ D), B.Nonempty → 2 * B.card ≤ Nat.card (G ⧸ D) → (ν + 4) * B.card ≤ esc D B a) :
    SysE (tri a b D) s (1 / 6 : ℚ) m ν Z :=
  { toSysB H hs hm hν h2 hv hn with
    ex := fun A h0 h => by
      rw [μ, cross H A]
      have := hE A h0 (by rwa [Nat.card_eq_fintype_card])
      have : ((ν + 4) * A.card : ℚ) ≤ esc D A a := by exact_mod_cast this
      push_cast; linarith }

/-- **Theorem A′** of `lovasz/two_letter/EXPANSION.md`: if every point has at most `ν ≤ m/3` neighbours in
the even set `Z`, and at least `(ν + 4)|B|` edges leave every set `B` of at most half of the points, then
there is a forest of triples that joins all points to `Z`, when `Z` is merged. -/
theorem forest_of_expansion {Z : Finset (G ⧸ D)} (hm : 8 ≤ m) (hν : 3 * ν ≤ m) (h2 : 2 ≤ Z.card)
    (hZ : Even Z.card) (hv : Even (Nat.card (G ⧸ D))) (hn : ∀ p, (Z.filter fun q => Arc a D p q).card ≤ ν)
    (hE : ∀ B : Finset (G ⧸ D), B.Nonempty → 2 * B.card ≤ Nat.card (G ⧸ D) → (ν + 4) * B.card ≤ esc D B a) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  rcases Order4.forest_or_part H.toPts hv hZ hs with h | ⟨N, hN⟩
  · exact h
  · exact (no_normal (toSysE H hs hm hν h2 hv hn hE) N hN).elim
end

/-! ### The average distance -/

/-- The graph on the points `gD`: two points are joined if they are `gD` and `gaD`. -/
def pointGraph (a : G) (D : Subgroup G) : SimpleGraph (G ⧸ D) :=
  SimpleGraph.fromRel fun p q => ∃ g : G, (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) = q

section
variable [Fintype G]

omit [Fintype G] in
lemma adj_iff (ha : a * a = 1) {p q : G ⧸ D} : (pointGraph a D).Adj p q ↔ p ≠ q ∧ Arc a D p q := by
  rw [pointGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨fun h => h.elim id fun ⟨g, h1, h2⟩ => ⟨g * a, h2, ?_⟩, Or.inl⟩
  rw [mul_assoc, ha, mul_one]; exact h1

lemma esc_D (B : Finset (G ⧸ D)) {d : G} (hd : d ∈ D) : esc D B d = 0 := by
  rw [esc_eq]
  refine sum_eq_zero fun g _ => ite_eq_right fun h => ?_
  rw [QuotientGroup.mk_mul_of_mem _ hd] at h
  exact h.2 h.1

/-- An element that moves `D` along a walk of length `r` moves at most `r` times as many elements out of
a set as `a`. -/
lemma esc_walk (ha : a * a = 1) (B : Finset (G ⧸ D)) {p q : G ⧸ D} (w : (pointGraph a D).Walk p q) :
    ∀ x y : G, (x : G ⧸ D) = p → (y : G ⧸ D) = q → esc D B (x⁻¹ * y) ≤ w.length * esc D B a := by
  induction w with
  | nil =>
    intro x y hx hy
    rw [esc_D B (QuotientGroup.eq.1 (hx.trans hy.symm))]; exact Nat.zero_le _
  | @cons p r q h w ih =>
    intro x y hx hy
    obtain ⟨g, h1, h2⟩ := ((adj_iff ha).1 h).2
    have h3 := ih (g * a) y h2 hy
    rw [SimpleGraph.Walk.length_cons, add_mul, one_mul]
    calc esc D B (x⁻¹ * y) = esc D B (x⁻¹ * g * a * ((g * a)⁻¹ * y)) := by congr 1; group
      _ ≤ esc D B (x⁻¹ * g) + esc D B a + esc D B ((g * a)⁻¹ * y) :=
        (esc_mul B _ _).trans (Nat.add_le_add_right (esc_mul B _ _) _)
      _ ≤ _ := by
        rw [esc_D B (QuotientGroup.eq.1 (hx.trans h1.symm))]; omega

lemma connected (H : Pts a b c D) : (pointGraph a D).Connected := by
  have : Nonempty (G ⧸ D) := ⟨((1 : G) : G ⧸ D)⟩
  refine ⟨fun p q => ?_⟩
  refine H.all_of_closed (fun q => (pointGraph a D).Reachable p q) (fun g hg => ?_) (.refl p) q
  exact hg.trans (SimpleGraph.Adj.reachable ((adj_iff H.a2).2 ⟨H.ne1 g, g, rfl, rfl⟩))

/-- Isoperimetry by the average distance (`EXPANSION.md`, section 8). -/
lemma iso (H : Pts a b c D) (B : Finset (G ⧸ D)) :
    Nat.card D * (B.card * Bᶜ.card) ≤ esc D B a * ∑ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p := by
  have hD : 0 < Nat.card D := Nat.card_pos
  -- the sum over all elements
  have h1 : ∑ h : G, esc D B h = (Nat.card D * B.card) * (Nat.card D * Bᶜ.card) := by
    simp only [esc_eq]
    rw [sum_comm, ← card_pts B, ← card_pts Bᶜ, card_filter, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : (g : G ⧸ D) ∈ B
    · simp only [hg, true_and, ite_true, one_mul, mem_compl, card_filter]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => rfl
    · simp [hg]
  have h2 : ∑ h : G, esc D B h ≤ ∑ h : G, (pointGraph a D).dist ((1 : G) : G ⧸ D) (h : G ⧸ D) * esc D B a := by
    refine sum_le_sum fun h _ => ?_
    obtain ⟨w, hw⟩ := (connected H).exists_walk_length_eq_dist ((1 : G) : G ⧸ D) (h : G ⧸ D)
    rw [← hw]
    simpa using esc_walk H.a2 B w 1 h rfl rfl
  have h3 : ∑ h : G, (pointGraph a D).dist ((1 : G) : G ⧸ D) (h : G ⧸ D) =
      Nat.card D * ∑ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p := by
    rw [← sum_fiberwise_of_maps_to (g := fun h : G => (h : G ⧸ D)) (t := univ) fun _ _ => mem_univ _, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl fun h hh => by rw [(mem_filter.1 hh).2], sum_const, smul_eq_mul]
    congr 1
    have := Pts.card_fibre (D := D) (1 : G) p
    simpa only [mul_one] using this
  rw [← sum_mul, h1, h3] at h2
  refine Nat.le_of_mul_le_mul_left ?_ hD
  calc _ = Nat.card D * B.card * (Nat.card D * Bᶜ.card) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- **Corollary B** of `EXPANSION.md`: the condition on sets follows from a small average distance. -/
lemma expansion_of_dist (H : Free2 a b c D m) (hm : 0 < m)
    (h : (ν + 4) * ∑ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p ≤ m * Nat.card (G ⧸ D))
    (B : Finset (G ⧸ D)) (h0 : B.Nonempty) (hB : 2 * B.card ≤ Nat.card (G ⧸ D)) :
    (ν + 4) * B.card ≤ esc D B a := by
  have h1 := iso H.toPts B
  rw [H.cardD] at h1
  have h2 := card_add_card_compl B
  rw [← Nat.card_eq_fintype_card] at h2
  have hb := card_pos.2 h0
  set Δ := ∑ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p
  have h3 : m * B.card * Nat.card (G ⧸ D) ≤ esc D B a * Δ := by
    refine le_trans ?_ h1
    calc _ ≤ m * B.card * (2 * Bᶜ.card) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hΔ : 0 < Δ := by
    rcases Nat.eq_zero_or_pos Δ with h4 | h4
    · rw [h4, mul_zero] at h3
      have : 0 < m * B.card * Nat.card (G ⧸ D) := by have : 0 < Nat.card (G ⧸ D) := by omega
                                                     positivity
      omega
    · exact h4
  refine Nat.le_of_mul_le_mul_right ?_ hΔ
  calc _ = B.card * ((ν + 4) * Δ) := by ring
    _ ≤ B.card * (m * Nat.card (G ⧸ D)) := Nat.mul_le_mul_left _ h
    _ = m * B.card * Nat.card (G ⧸ D) := by ring
    _ ≤ _ := h3
end

end LargeOdd
