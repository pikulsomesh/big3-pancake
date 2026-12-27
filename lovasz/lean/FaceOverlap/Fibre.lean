import FaceOverlap.Ample
import FaceOverlap.Lift

/-! Counting over a quotient `G/N`: neighbours of a point and crossing triples. -/

namespace FaceOverlap

universe u

open Finset HardCase
open FaceAny (Arc)
open FaceSmall (unit unit_mul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (N : Subgroup G) [N.Normal]

/-- the points over a set of points of `G/N` -/
noncomputable def above [Fintype G] (Y : Finset ((G ⧸ N) ⧸ im N D)) : Finset (G ⧸ D) :=
  univ.filter fun p => below N p ∈ Y

lemma below_smul (x : G) (p : G ⧸ D) : below N (x • p) = (x : G ⧸ N) • below N p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  change below N ((x * g : G) : G ⧸ D) = _
  rw [below_mk, below_mk]; rfl

lemma below_n {n : G} (hn : n ∈ N) (p : G ⧸ D) : below N (n • p) = below N p := by
  rw [below_smul, (QuotientGroup.eq_one_iff n).2 hn, one_smul]

lemma below_ex {p q : G ⧸ D} (e : below N p = below N q) : ∃ n ∈ N, q = n • p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  exact below_eq N e

lemma below_surj (q : (G ⧸ N) ⧸ im N D) : ∃ p : G ⧸ D, below N p = q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨g, below_mk N g⟩

lemma arc_below {p q : G ⧸ D} (h : Arc a D p q) : Arc (a : G ⧸ N) (im N D) (below N p) (below N q) := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨g, (below_mk N g).symm, by rw [below_mk]; rfl⟩

/-- a neighbour below comes from a neighbour -/
lemma arc_above {p : G ⧸ D} {q : (G ⧸ N) ⧸ im N D} (h : Arc (a : G ⧸ N) (im N D) (below N p) q) :
    ∃ g : G, (g : G ⧸ D) = p ∧ below N ((g * a : G) : G ⧸ D) = q := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨n, hn, e⟩ := below_ex N ((below_mk N g).trans h1)
  refine ⟨n * g, e.symm, ?_⟩
  rw [← h2, below_mk]
  congr 1
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul]

lemma tri_below {g : G} {q : (G ⧸ N) ⧸ im N D} :
    q ∈ tri (a : G ⧸ N) (b : G ⧸ N) (im N D) (g : G ⧸ N) ↔ ∃ p ∈ tri a b D g, below N p = q := by
  simp only [tri, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, below_mk]
  simp only [eq_comm (a := q)]
  rfl

variable [Fintype G]

lemma mem_above {Y : Finset ((G ⧸ N) ⧸ im N D)} {p : G ⧸ D} : p ∈ above N Y ↔ below N p ∈ Y := by
  simp [above]

/-- the neighbours of `p` over `q` -/
noncomputable def fib (a : G) (p : G ⧸ D) (q : (G ⧸ N) ⧸ im N D) : ℕ :=
  (univ.filter fun x => Arc a D p x ∧ below N x = q).card

lemma fib_const {p : G ⧸ D} {q r : (G ⧸ N) ⧸ im N D} (hq : Arc (a : G ⧸ N) (im N D) (below N p) q)
    (hr : Arc (a : G ⧸ N) (im N D) (below N p) r) : fib N a p q ≤ fib N a p r := by
  obtain ⟨g, h1, h2⟩ := arc_above N hq
  obtain ⟨h, h3, h4⟩ := arc_above N hr
  refine card_le_card_of_injOn (fun x => (h * g⁻¹) • x) (fun x hx => ?_)
    fun _ _ _ _ e => MulAction.injective _ e
  obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
  have e1 : (h * g⁻¹) • p = p := by
    rw [← h1]; change ((h * g⁻¹ * g : G) : G ⧸ D) = _
    rw [inv_mul_cancel_right, h3, h1]
  refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
  · have := FaceAny.arc_smul (h * g⁻¹) hx1; rwa [e1] at this
  · rw [below_smul, hx2, ← h2, ← below_smul, ← h4]
    change below N ((h * g⁻¹ * (g * a) : G) : G ⧸ D) = _
    congr 2; group

lemma fib_zero {p : G ⧸ D} {q : (G ⧸ N) ⧸ im N D} (hq : ¬ Arc (a : G ⧸ N) (im N D) (below N p) q) :
    fib N a p q = 0 := by
  rw [fib, card_eq_zero, filter_eq_empty_iff]
  rintro x - ⟨h, rfl⟩
  exact hq (arc_below N h)

lemma sum_fib (p : G ⧸ D) (T : Finset ((G ⧸ N) ⧸ im N D)) :
    (univ.filter fun x => Arc a D p x ∧ below N x ∈ T).card = ∑ q ∈ T, fib N a p q := by
  rw [card_eq_sum_card_fiberwise (f := below N) (t := T) fun x hx => (mem_filter.1 hx).2.2]
  refine sum_congr rfl fun q hq => ?_
  rw [fib, filter_filter]
  congr 1
  exact filter_congr fun x _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hq⟩, h.2⟩⟩

/-- Over each neighbour there are `d/d'` neighbours. -/
lemma fib_mul {p : G ⧸ D} {q : (G ⧸ N) ⧸ im N D} (hq : Arc (a : G ⧸ N) (im N D) (below N p) q) :
    (nbrs (a : G ⧸ N) (im N D)).ncard * fib N a p q = (nbrs a D).ncard := by
  have h1 := sum_fib N (a := a) p univ
  simp only [mem_univ, and_true] at h1
  rw [FaceAny.arc_out p, ← sum_filter_add_sum_filter_not univ fun q => Arc (a : G ⧸ N) (im N D) (below N p) q,
    sum_eq_zero (s := univ.filter fun q => ¬ Arc (a : G ⧸ N) (im N D) (below N p) q) fun q hq =>
      fib_zero N (mem_filter.1 hq).2, add_zero,
    sum_congr rfl fun r hr => le_antisymm (fib_const N (mem_filter.1 hr).2 hq) (fib_const N hq (mem_filter.1 hr).2),
    sum_const, smul_eq_mul, FaceAny.arc_out] at h1
  exact h1.symm

/-- neighbours over a set -/
lemma nbr_mul (p : G ⧸ D) (T : Finset ((G ⧸ N) ⧸ im N D)) :
    (nbrs (a : G ⧸ N) (im N D)).ncard * (univ.filter fun x => Arc a D p x ∧ below N x ∈ T).card =
      (nbrs a D).ncard * (T.filter fun q => Arc (a : G ⧸ N) (im N D) (below N p) q).card := by
  rw [sum_fib, mul_sum, mul_comm (nbrs a D).ncard, ← smul_eq_mul (_ : ℕ) (nbrs a D).ncard, ← sum_const, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with h
  · exact fib_mul N h
  · rw [fib_zero N h, mul_zero]

/-- (H1) for the points over `Y` -/
lemma zeta_above (Y : Finset ((G ⧸ N) ⧸ im N D)) (p : G ⧸ D) :
    (nbrs (a : G ⧸ N) (im N D)).ncard * zeta a (above N Y) p ≤ (nbrs a D).ncard * Y.card := by
  have h := nbr_mul N (a := a) p Y
  have e : zeta a (above N Y) p = (univ.filter fun x => Arc a D p x ∧ below N x ∈ Y).card := by
    rw [zeta]; congr 1; ext x; simp only [mem_filter, mem_above, mem_univ, true_and]; exact and_comm
  rw [e, h]
  exact Nat.mul_le_mul_left _ (card_filter_le _ _)

/-- the same at a point over `Y` -/
lemma zeta_above' (HQ : Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (im N D)) (Y : Finset ((G ⧸ N) ⧸ im N D))
    {p : G ⧸ D} (hp : below N p ∈ Y) :
    (nbrs (a : G ⧸ N) (im N D)).ncard * zeta a (above N Y) p + (nbrs a D).ncard ≤ (nbrs a D).ncard * Y.card := by
  have h := nbr_mul N (a := a) p Y
  have e : zeta a (above N Y) p = (univ.filter fun x => Arc a D p x ∧ below N x ∈ Y).card := by
    rw [zeta]; congr 1; ext x; simp only [mem_filter, mem_above, mem_univ, true_and]; exact and_comm
  rw [e, h, ← Nat.mul_succ]
  refine Nat.mul_le_mul_left _ (card_lt_card (filter_ssubset.2 ⟨_, hp, arc_irr HQ _⟩))

/-! ### Flags -/

omit [Fintype G] in
/-- `|D| = |N ∩ D| · |DN/N|` -/
lemma card_im [Finite G] : Nat.card (N ⊓ D : Subgroup G) * Nat.card (im N D) = Nat.card D := by
  let f : D →* G ⧸ N := (QuotientGroup.mk' N).comp D.subtype
  have h1 : f.range = im N D := by rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have h2 : Nat.card f.ker = Nat.card (N ⊓ D : Subgroup G) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, (QuotientGroup.eq_one_iff _).1 x.2, x.1.2⟩,
      fun x => ⟨⟨x.1, x.2.2⟩, (QuotientGroup.eq_one_iff x.1).2 x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← h1, ← h2, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

/-- the units of `G` and of `G/N` -/
lemma unit_im : Nat.card (N ⊓ D : Subgroup G) * ((nbrs (a : G ⧸ N) (im N D)).ncard * unit (a : G ⧸ N) (im N D)) =
    (nbrs a D).ncard * unit a D := by
  rw [← unit_mul, ← unit_mul, ← card_im N (D := D)]; ring

/-- Each flag of `A` has at least `|N ∩ D|` lifts in `C`. -/
lemma lifts_ge {A : Finset (G ⧸ N)} {C : Finset G}
    (hC : ∀ k ∈ N, k ∈ D → ∀ g ∈ C, k * g ∈ C) (h : ∀ x ∈ A, ∃ g ∈ C, ((g : G) : G ⧸ N) = x) :
    Nat.card (N ⊓ D : Subgroup G) * A.card ≤ C.card := by
  have h1 : ∀ x ∈ A, Nat.card (N ⊓ D : Subgroup G) ≤ (C.filter fun g => ((g : G) : G ⧸ N) = x).card := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := h x hx
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine card_le_card_of_injOn (fun k => k.1 * g) (fun k _ => ?_) fun k _ k' _ e => Subtype.ext (mul_right_cancel e)
    refine mem_filter.2 ⟨hC _ k.2.1 k.2.2 _ hg, ?_⟩
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k.1).2 k.2.1, one_mul]
  have h2 := card_nsmul_le_sum A _ _ h1
  rw [smul_eq_mul, mul_comm] at h2
  have h3 := sum_card_fiberwise_eq_card_filter C A fun g : G => (g : G ⧸ N)
  exact h2.trans ((le_of_eq (by convert h3)).trans (card_filter_le _ _))

omit [Fintype G] [N.Normal] in
lemma fix_smul (hK : Fixes N D) {k : G} (h : k ∈ N) (h' : k ∈ D) (p : G ⧸ D) : k • p = p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  refine (QuotientGroup.eq.2 ?_).symm
  have := hK k h h' g
  rwa [mul_assoc] at this

/-- Crossing triples below lift to crossing triples. -/
lemma lift_meets (hK : Fixes N D) {X X' : Finset ((G ⧸ N) ⧸ im N D)} {W W' : Finset (G ⧸ D)}
    (h : ∀ p q : G ⧸ D, below N p ∈ X → below N q ∈ X' →
      ∃ n ∈ N, (n • p ∈ W ∧ n • q ∈ W') ∨ (n • p ∈ W' ∧ n • q ∈ W)) :
    Nat.card (N ⊓ D : Subgroup G) * meets (a : G ⧸ N) (b : G ⧸ N) (im N D) X X' ≤ meets a b D W W' := by
  refine lifts_ge N (fun k h1 h2 g hg => ?_) fun x hx => ?_
  · obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, ⟨p, ?_, p2⟩, q, ?_, q2⟩
    · have := (Pts.mem_tri_smul (a := a) (b := b) k g p).2 p1; rwa [fix_smul N hK h1 h2] at this
    · have := (Pts.mem_tri_smul (a := a) (b := b) k g q).2 q1; rwa [fix_smul N hK h1 h2] at this
  · obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨p, p3, rfl⟩ := (tri_below N).1 p1
    obtain ⟨q, q3, rfl⟩ := (tri_below N).1 q1
    obtain ⟨n, hn, h⟩ := h p q p2 q2
    have h1 := (Pts.mem_tri_smul (a := a) (b := b) n g p).2 p3
    have h2 := (Pts.mem_tri_smul (a := a) (b := b) n g q).2 q3
    refine ⟨n * g, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      exacts [⟨⟨_, h1, h3⟩, _, h2, h4⟩, ⟨⟨_, h2, h4⟩, _, h1, h3⟩]
    · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul]

lemma cut_lift (hK : Fixes N D) {X X' : Finset ((G ⧸ N) ⧸ im N D)} {W W' : Finset (G ⧸ D)}
    (h : ∀ p q : G ⧸ D, below N p ∈ X → below N q ∈ X' →
      ∃ n ∈ N, (n • p ∈ W ∧ n • q ∈ W') ∨ (n • p ∈ W' ∧ n • q ∈ W))
    (h' : 11 * (nbrs (a : G ⧸ N) (im N D)).ncard * unit (a : G ⧸ N) (im N D) ≤
      10 * meets (a : G ⧸ N) (b : G ⧸ N) (im N D) X X') :
    11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W W' := by
  have h1 := lift_meets (a := a) (b := b) N hK h
  have h2 := Nat.mul_le_mul_left (Nat.card (N ⊓ D : Subgroup G)) h'
  have h3 := unit_im (a := a) (D := D) N
  generalize meets (a : G ⧸ N) (b : G ⧸ N) (im N D) X X' = f at *
  nlinarith

end FaceOverlap
