import FaceOverlap.Fibre

/-! Lemma 6 of `lovasz/FACE_OVERLAP.md`: triples that cross between two sets of points of `G`. -/

namespace FaceOverlap

universe u

open Finset HardCase
open FaceAny (Arc)
open FaceSmall (unit unit_mul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (N : Subgroup G) [N.Normal] [Fintype G]

/-- A set over at most six points has many neighbours outside. -/
lemma few (H : Pts a b c D) {Y T : Finset ((G ⧸ N) ⧸ im N D)}
    (HQ : Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (im N D))
    (h40 : 40 ≤ (nbrs (a : G ⧸ N) (im N D)).ncard) (hd : (nbrs (a : G ⧸ N) (im N D)).ncard ≤ (nbrs a D).ncard)
    (hl : 9 * Y.card + 40 ≤ 4 * (nbrs (a : G ⧸ N) (im N D)).ncard) (hT : T.card ≤ 6)
    {W W' : Finset (G ⧸ D)} (hW : ∀ p ∈ W, below N p ∈ T) (hdis : Disjoint W W')
    (hW' : ∀ p, p ∉ W → below N p ∉ Y → p ∈ W') (hc : (nbrs a D).ncard ≤ 3 * W.card) :
    11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W W' := by
  have h1 := arcs_le H hdis
  have h2 : ∀ p ∈ W, (nbrs a D).ncard * ((nbrs (a : G ⧸ N) (im N D)).ncard - 5 - Y.card) ≤
      (nbrs (a : G ⧸ N) (im N D)).ncard * (W'.filter fun y => Arc a D p y).card := by
    intro p hp
    have e := zeta_above' N (a := a) HQ (T ∪ Y) (mem_union_left _ (hW p hp))
    have e2 : (nbrs a D).ncard ≤ zeta a (above N (T ∪ Y)) p + (W'.filter fun y => Arc a D p y).card := by
      rw [← FaceAny.arc_out p, zeta]
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      have hx := (mem_filter.1 hx).2
      by_cases h : below N x ∈ T ∪ Y
      · exact mem_union_left _ (mem_filter.2 ⟨(mem_above N).2 h, hx⟩)
      · rw [mem_union, not_or] at h
        exact mem_union_right _ (mem_filter.2 ⟨hW' x (fun h' => h.1 (hW x h')) h.2, hx⟩)
    have e3 := card_union_le T Y
    have e4 := Nat.mul_le_mul_left (nbrs a D).ncard (e3.trans (Nat.add_le_add_right hT _))
    have e5 := Nat.mul_le_mul_left (nbrs (a : G ⧸ N) (im N D)).ncard e2
    obtain ⟨r, hr⟩ : ∃ r, (nbrs (a : G ⧸ N) (im N D)).ncard = 5 + Y.card + r :=
      ⟨(nbrs (a : G ⧸ N) (im N D)).ncard - 5 - Y.card, by omega⟩
    rw [show (nbrs (a : G ⧸ N) (im N D)).ncard - 5 - Y.card = r by omega]
    generalize (nbrs (a : G ⧸ N) (im N D)).ncard = d' at *
    subst hr
    nlinarith
  have h3 := card_nsmul_le_sum W _ _ h2
  rw [smul_eq_mul, ← mul_sum] at h3
  obtain ⟨r, hr⟩ : ∃ r, (nbrs (a : G ⧸ N) (im N D)).ncard = 5 + Y.card + r :=
    ⟨(nbrs (a : G ⧸ N) (im N D)).ncard - 5 - Y.card, by omega⟩
  rw [show (nbrs (a : G ⧸ N) (im N D)).ncard - 5 - Y.card = r by omega] at h3
  generalize ∑ p ∈ W, (W'.filter fun y => Arc a D p y).card = s at *
  generalize meets a b D W W' = f at *
  generalize (nbrs (a : G ⧸ N) (im N D)).ncard = d' at *
  generalize (nbrs a D).ncard = d at *
  generalize unit a D = w at *
  generalize W.card = x at *
  -- `d * d * r ≤ 3 * d' * s` and `w * s ≤ 2 * f`
  have h4 : d * (d * r) ≤ 3 * (d' * s) := (Nat.mul_le_mul_right _ hc).trans (by nlinarith)
  have h5 : 66 * d' ≤ 10 * (d * r) := by
    have : 200 * d' ≤ 10 * (d' * r) := by nlinarith
    have : d' * r ≤ d * r := Nat.mul_le_mul_right _ hd
    omega
  have h6 : 11 * d * d' ≤ 5 * (d' * s) := by
    have := Nat.mul_le_mul_left d h5
    nlinarith
  have h7 : 11 * d ≤ 5 * s := Nat.le_of_mul_le_mul_left (by nlinarith : d' * (11 * d) ≤ d' * (5 * s)) (by omega)
  nlinarith

omit [N.Normal] N in
/-- The two ends of an `a`-edge: each triple that crosses has at least three flags with a crossing edge for
two in each direction. -/
lemma edges_le (H : Pts a b c D) {W W' : Finset (G ⧸ D)} (h : Disjoint W W') :
    3 * (univ.filter fun g : G => (g : G ⧸ D) ∈ W ∧ ((g * a : G) : G ⧸ D) ∈ W').card ≤ meets a b D W W' := by
  set f : G → ℕ := fun g => if (g : G ⧸ D) ∈ W ∧ ((g * a : G) : G ⧸ D) ∈ W' then 1 else 0 with hf
  have h1 : (univ.filter fun g : G => (g : G ⧸ D) ∈ W ∧ ((g * a : G) : G ⧸ D) ∈ W').card = ∑ g, f g := card_filter _ _
  have tr : ∀ h : G, ∑ g, f (g * h) = ∑ g, f g := fun h =>
    Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl
  have h2 : 6 * ∑ g, f g = ∑ g, (f g + f (g * a) + f (g * b) + f (g * b * a) + f (g * a * b) + f (g * a * b * a)) := by
    simp only [sum_add_distrib]
    have e1 := tr (b * a); have e2 := tr (a * b); have e3 := tr (a * b * a)
    simp only [← mul_assoc] at e1 e2 e3
    rw [tr a, tr b, e1, e2, e3]; ring
  have h3 : ∀ g, f g + f (g * a) + f (g * b) + f (g * b * a) + f (g * a * b) + f (g * a * b * a) ≤
      2 * if (∃ p ∈ tri a b D g, p ∈ W) ∧ ∃ p ∈ tri a b D g, p ∈ W' then 1 else 0 := by
    intro g
    have n : ∀ p, (p ∈ W ∧ p ∉ W') ∨ (p ∉ W ∧ p ∈ W') ∨ (p ∉ W ∧ p ∉ W') := fun p => by
      have : p ∈ W → p ∉ W' := fun h1 h2 => disjoint_left.1 h h1 h2
      tauto
    simp only [hf, H.pb, H.aa, H.paba, tri, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    rcases n g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases n (g * a : G) with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rcases n (g * b * a : G) with ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
      simp only [h1, h2, h3, h4, h5, h6, and_true, and_false, or_true, or_false,
        ite_true, ite_false] <;> norm_num
  have h4 := sum_le_sum fun g (_ : g ∈ univ) => h3 g
  rw [← h2, ← mul_sum] at h4
  have h5 : meets a b D W W' = ∑ g : G,
      if (∃ p ∈ tri a b D g, p ∈ W) ∧ ∃ p ∈ tri a b D g, p ∈ W' then 1 else 0 := by
    rw [meets, card_filter]
  rw [h1, h5]
  refine Nat.le_of_mul_le_mul_left (le_trans (le_of_eq (by ring)) h4) two_pos

/-- A periodic sequence that takes both values changes in both directions. -/
lemma change {s : ℤ → Prop} {l : ℕ} (hl : 0 < l) (hs : ∀ i, s (i + l) ↔ s i) {i j : ℤ} (hi : s i) (hj : ¬ s j) :
    ∃ n, s n ∧ ¬ s (n + 1) := by
  by_contra h
  push Not at h
  have h1 : ∀ t : ℕ, s (i + t) := by
    intro t
    induction t with
    | zero => simpa using hi
    | succ t ih => have := h _ ih; push_cast; rwa [← add_assoc]
  have h2 : ∀ t : ℕ, s (j + t * l) ↔ s j := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => have h := hs (j + t * l); rw [← ih, ← h]; push_cast; ring_nf
  have h3 : i ≤ j + (i - j).natAbs * l := by
    have : ((i - j).natAbs : ℤ) ≤ (i - j).natAbs * l := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hl)
    omega
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h3)
  exact hj ((h2 (i - j).natAbs).1 (by
    have := h1 t
    rwa [← ht, add_sub_cancel] at this))

end FaceOverlap
