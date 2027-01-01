import Straight.Explode

/-! Points of a system of hexagons: the circles of links and diagonals. Counts of hexagons, and the
bound for cuts (`STRAIGHT.md`, section 3). A hexagon is counted by its six vertices. -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q]

/-- The three points of the hexagon of `x`. -/
noncomputable def tri (Z : Hexes E) (pt : E → Q) (x : E) : Finset Q :=
  {pt x, pt (Z.α x), pt (Z.β x)}

/-- Points: `pt x` is the circle of links and diagonals through `x`. Every point is on `n` hexagons,
and the three points of a hexagon differ. -/
structure Circles (Z : Hexes E) (pt : E → Q) (n : ℕ) : Prop where
  pτ : ∀ x, pt (Z.τ x) = pt x
  po : ∀ x, pt (Z.o x) = pt x
  pα : ∀ x, pt (Z.α x) ≠ pt x
  pβ : ∀ x, pt (Z.β x) ≠ pt x
  pαβ : ∀ x, pt (Z.α x) ≠ pt (Z.β x)
  fib : ∀ q, (univ.filter fun x => pt x = q).card = 2 * n
  circ : ∀ (f : E → ZMod 2) (q : Q), (∀ x, pt x = q → f (Z.τ x) = f x) →
    (∀ x, pt x = q → f (Z.o x) = f x) → ∀ x y, pt x = q → pt y = q → f x = f y
  con : ∀ R : Q → Prop, (∀ x, R (pt x) → R (pt (Z.α x))) → ∀ p q, R p → R q

/-- Points such that two of them are on at most one hexagon. -/
structure PS (Z : Hexes E) (pt : E → Q) (n : ℕ) : Prop extends Circles Z pt n where
  one : ∀ x y, pt x = pt y → pt (Z.α x) = pt (Z.α y) → x = y

/-- A group of symmetries: it maps triples to triples, and it is transitive on the vertices of
hexagons of the same kind `cr`, where the two sides at a vertex may be exchanged. All hexagons are
of one kind, or every point has equally many of both kinds. -/
structure Symm (Z : Hexes E) (pt : E → Q) (cr : E → Prop) (n : ℕ) (Γ : Type*) [Group Γ]
    [MulAction Γ Q] : Prop where
  act : ∀ γ : Γ, ∃ σ : Equiv.Perm E, ∀ x, tri Z pt (σ x) = (tri Z pt x).image (γ • ·)
  trans : ∀ x y, (cr x ↔ cr y) → ∃ γ : Γ, γ • pt x = pt y ∧
    (γ • pt (Z.α x) = pt (Z.α y) ∧ γ • pt (Z.β x) = pt (Z.β y) ∨
      γ • pt (Z.α x) = pt (Z.β y) ∧ γ • pt (Z.β x) = pt (Z.α y))
  crα : ∀ x, cr (Z.α x) ↔ cr x
  crβ : ∀ x, cr (Z.β x) ↔ cr x
  kind : (∀ x, cr x) ∨ ∀ q, (univ.filter fun x => pt x = q ∧ cr x).card = n

/-- All hexagons as free hexagons. -/
noncomputable def Hexes.full (Z : Hexes E) : Sys E :=
  Hexes.Good.sys (Z := Z) (P := fun _ => False) (cr := fun _ => True)
    ⟨fun _ h => h, fun _ h => h, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩

lemma Hexes.full_Fr (Z : Hexes E) (x : E) : Z.full.Fr x := ⟨id, id, id⟩

lemma Hexes.full_b (Z : Hexes E) (x : E) : Z.full.b x = Z.o x := by
  change Z.base (fun _ => False) (fun _ => True) x = Z.o x
  exact Hexes.base_free not_false not_false not_false

/-- The six vertices of the hexagon of `x`. -/
noncomputable def Hexes.hex (Z : Hexes E) (x : E) : Finset E := Z.full.hex x

lemma Hexes.mem_hex (Z : Hexes E) {t x : E} : x ∈ Z.hex t ↔ x = t ∨ x = Z.α t ∨ x = Z.β t ∨
    x = Z.α (Z.β t) ∨ x = Z.β (Z.α t) ∨ x = Z.o t := by
  rw [← Z.full_b]; exact Z.full.mem_hex

lemma Hexes.card_hex (Z : Hexes E) (t : E) : (Z.hex t).card = 6 := by
  rw [card_eq_sum_ones]
  exact (Sys.sum_hex (Y := Z.full) (Z.full_Fr t) fun _ => 1).trans rfl

/-- The triples that meet a set and its complement, counted by vertices of hexagons. -/
noncomputable def cut (Z : Hexes E) (pt : E → Q) (A : Finset Q) : ℕ :=
  (univ.filter fun x => (∃ p ∈ tri Z pt x, p ∈ A) ∧ ∃ p ∈ tri Z pt x, p ∉ A).card

/-- The common hexagons of two points, counted by their vertices. -/
noncomputable def cod (Z : Hexes E) (pt : E → Q) (p q : Q) : ℕ :=
  (univ.filter fun x => p ∈ tri Z pt x ∧ q ∈ tri Z pt x).card

variable {Z : Hexes E} {pt : E → Q} {n : ℕ}

lemma cut_compl (A : Finset Q) : cut Z pt Aᶜ = cut Z pt A := by
  unfold cut
  congr 1; ext g
  simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
  exact and_comm

lemma cut_union (A B : Finset Q) :
    cut Z pt (A ∩ B) + cut Z pt (A ∪ B) ≤ cut Z pt A + cut Z pt B := by
  unfold cut
  simp only [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  generalize tri Z pt g = s
  by_cases h1 : (∃ p ∈ s, p ∈ A ∩ B) ∧ ∃ p ∈ s, p ∉ A ∩ B
  · obtain ⟨p, hp, hpA⟩ := h1.1
    obtain ⟨q, hq, hqA⟩ := h1.2
    rw [mem_inter] at hpA hqA
    rw [ite_eq_left h1]
    by_cases h2 : (∃ p ∈ s, p ∈ A ∪ B) ∧ ∃ p ∈ s, p ∉ A ∪ B
    · obtain ⟨u, hu, huA⟩ := h2.2
      rw [mem_union, not_or] at huA
      have a1 : (∃ p ∈ s, p ∈ A) ∧ ∃ p ∈ s, p ∉ A := ⟨⟨p, hp, hpA.1⟩, u, hu, huA.1⟩
      have a2 : (∃ p ∈ s, p ∈ B) ∧ ∃ p ∈ s, p ∉ B := ⟨⟨p, hp, hpA.2⟩, u, hu, huA.2⟩
      rw [ite_eq_left a1, ite_eq_left a2]
      split_ifs; omega
    · rw [ite_eq_right h2]
      by_cases h3 : q ∈ A
      · rw [ite_eq_left (c := (∃ p ∈ s, p ∈ B) ∧ _) ⟨⟨p, hp, hpA.2⟩, q, hq, fun h => hqA ⟨h3, h⟩⟩]
        omega
      · rw [ite_eq_left (c := (∃ p ∈ s, p ∈ A) ∧ _) ⟨⟨p, hp, hpA.1⟩, q, hq, h3⟩]
        omega
  · rw [ite_eq_right h1]
    by_cases h2 : (∃ p ∈ s, p ∈ A ∪ B) ∧ ∃ p ∈ s, p ∉ A ∪ B
    · obtain ⟨⟨r, hr, hrA⟩, u, hu, huA⟩ := h2
      rw [mem_union, not_or] at huA
      rcases mem_union.1 hrA with h | h
      · rw [ite_eq_left (c := (∃ p ∈ s, p ∈ A) ∧ _) ⟨⟨r, hr, h⟩, u, hu, huA.1⟩]
        split_ifs <;> omega
      · rw [ite_eq_left (c := (∃ p ∈ s, p ∈ B) ∧ _) ⟨⟨r, hr, h⟩, u, hu, huA.2⟩]
        split_ifs <;> omega
    · rw [ite_eq_right h2]; exact Nat.zero_le _

lemma cut_sdiff (A B : Finset Q) :
    cut Z pt (A \ B) + cut Z pt (B \ A) ≤ cut Z pt A + cut Z pt B := by
  have h := cut_union (Z := Z) (pt := pt) A Bᶜ
  rw [cut_compl, ← sdiff_eq_inter_compl] at h
  have : (A ∪ Bᶜ) = (B \ A)ᶜ := by
    ext p; rw [mem_union, mem_compl, mem_compl, mem_sdiff, not_and, not_not]
    exact ⟨fun h hB => h.resolve_right fun h' => h' hB, fun h => (_root_.em (p ∈ B)).imp h id⟩
  rwa [this, cut_compl] at h

lemma cut_smul {cr : E → Prop} {Γ : Type*} [Group Γ] [MulAction Γ Q] (S : Symm Z pt cr n Γ) (γ : Γ)
    (A : Finset Q) : cut Z pt (A.image fun p => γ • p) = cut Z pt A := by
  obtain ⟨σ, hσ⟩ := S.act γ
  have h3 : ∀ p : Q, γ • p ∈ A.image (fun p => γ • p) ↔ p ∈ A := fun p => by
    simp [smul_left_cancel_iff]
  have h1 : ∀ x, ((∃ p ∈ tri Z pt (σ x), p ∈ A.image fun p => γ • p) ∧
      ∃ p ∈ tri Z pt (σ x), p ∉ A.image fun p => γ • p) ↔
      (∃ p ∈ tri Z pt x, p ∈ A) ∧ ∃ p ∈ tri Z pt x, p ∉ A := by
    intro x
    rw [hσ]
    simp only [exists_mem_image, h3]
  unfold cut
  refine (card_bij (fun x _ => σ x) (fun x hx => ?_) (fun _ _ _ _ h => σ.injective h)
    fun y hy => ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩).symm
  · rw [mem_filter] at hx ⊢; exact ⟨mem_univ _, (h1 x).2 hx.2⟩
  · rw [mem_filter] at hy ⊢; refine ⟨mem_univ _, (h1 _).1 ?_⟩; rw [σ.apply_symm_apply]; exact hy.2

namespace Circles
variable (H : Circles Z pt n)
include H

lemma pβα (x : E) : pt (Z.β (Z.α x)) = pt (Z.β x) := by rw [← Z.oβ, H.po]

lemma pαβ' (x : E) : pt (Z.α (Z.β x)) = pt (Z.α x) := by rw [← Z.oα, H.po]

lemma pαo (x : E) : pt (Z.α (Z.o x)) = pt (Z.β x) := by rw [Z.αo, H.pβα]

lemma pβo (x : E) : pt (Z.β (Z.o x)) = pt (Z.α x) := by rw [Z.βo, H.pαβ']

lemma tri_card (x : E) : (tri Z pt x).card = 3 :=
  card_eq_three.2 ⟨_, _, _, (H.pα x).symm, (H.pβ x).symm, H.pαβ x, rfl⟩

lemma tri_α (x : E) : tri Z pt (Z.α x) = tri Z pt x := by
  rw [tri, tri, Z.αα, H.pβα, insert_comm]

lemma tri_β (x : E) : tri Z pt (Z.β x) = tri Z pt x := by
  rw [tri, tri, Z.ββ, H.pαβ']
  ext q; simp only [mem_insert, mem_singleton]; tauto

lemma tri_o (x : E) : tri Z pt (Z.o x) = tri Z pt x := by
  rw [Hexes.o, H.tri_α, H.tri_β, H.tri_α]

lemma tri_hex {x y : E} (h : y ∈ Z.hex x) : tri Z pt y = tri Z pt x := by
  rcases (Z.mem_hex).1 h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [H.tri_α, H.tri_β, H.tri_o]

end Circles

namespace PS
variable (H : PS Z pt n)
include H

/-- A vertex of the hexagon for two of its points. -/
lemma flag2 {x : E} {p q : Q} (hp : p ∈ tri Z pt x) (hq : q ∈ tri Z pt x) (h : p ≠ q) :
    ∃ y, x ∈ Z.hex y ∧ pt y = p ∧ pt (Z.α y) = q ∧ tri Z pt y = tri Z pt x := by
  simp only [tri, mem_insert, mem_singleton] at hp hq
  have key : ∀ y, x ∈ Z.hex y → pt y = p → pt (Z.α y) = q →
      ∃ y, x ∈ Z.hex y ∧ pt y = p ∧ pt (Z.α y) = q ∧ tri Z pt y = tri Z pt x :=
    fun y h1 h2 h3 => ⟨y, h1, h2, h3, (H.tri_hex h1).symm⟩
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact absurd rfl h
  · exact key x (by simp [Z.mem_hex]) rfl rfl
  · exact key (Z.o x) (by simp [Z.mem_hex, Z.oo]) (H.po x) (H.pαo x)
  · exact key (Z.α x) (by simp [Z.mem_hex, Z.αα]) rfl (by rw [Z.αα])
  · exact absurd rfl h
  · refine key (Z.α (Z.β x)) ?_ (H.pαβ' x) (by rw [Z.αα])
    rw [Z.mem_hex, Z.αα, Z.ββ]; simp
  · refine key (Z.β (Z.α x)) ?_ (H.pβα x) (by rw [← Z.αo, Z.αα, H.po])
    rw [Z.mem_hex, Z.ββ, Z.αα]; simp
  · exact key (Z.β x) (by simp [Z.mem_hex, Z.ββ]) rfl (H.pαβ' x)
  · exact absurd rfl h

/-- Two points are on at most one hexagon. -/
lemma tri_unique {x y : E} {p q : Q} (h : p ≠ q) (hp : p ∈ tri Z pt x) (hq : q ∈ tri Z pt x)
    (hp' : p ∈ tri Z pt y) (hq' : q ∈ tri Z pt y) : tri Z pt x = tri Z pt y := by
  obtain ⟨e, -, h1, h2, h3⟩ := H.flag2 hp hq h
  obtain ⟨e', -, h1', h2', h3'⟩ := H.flag2 hp' hq' h
  obtain rfl := H.one e e' (h1.trans h1'.symm) (h2.trans h2'.symm)
  rw [← h3, h3']

lemma cod_le {p q : Q} (h : p ≠ q) : cod Z pt p q ≤ 6 := by
  by_cases h0 : ∃ x, p ∈ tri Z pt x ∧ q ∈ tri Z pt x
  · obtain ⟨x, hp, hq⟩ := h0
    obtain ⟨e, -, h1, h2, h3⟩ := H.flag2 hp hq h
    rw [← Z.card_hex e, cod]
    refine card_le_card fun y hy => ?_
    obtain ⟨-, hp', hq'⟩ := mem_filter.1 hy
    obtain ⟨e', h4, h1', h2', h3'⟩ := H.flag2 hp' hq' h
    rwa [H.one e e' (h1.trans h1'.symm) (h2.trans h2'.symm)]
  · push Not at h0
    rw [cod, card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => h0 x h.1 h.2)]
    exact Nat.zero_le _

lemma cod_eq {x : E} {p q : Q} (h : p ≠ q) (hp : p ∈ tri Z pt x) (hq : q ∈ tri Z pt x) :
    cod Z pt p q = 6 := by
  refine le_antisymm (H.cod_le h) ?_
  rw [← Z.card_hex x, cod]
  refine card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [H.tri_hex hy]; exact ⟨hp, hq⟩

/-- Every point is on `n` hexagons, that is on `6 n` vertices of hexagons, for every kind. -/
lemma deg_kind (K : E → Prop) (hα : ∀ x, K (Z.α x) ↔ K x) (hβ : ∀ x, K (Z.β x) ↔ K x) (q : Q) :
    (univ.filter fun x => q ∈ tri Z pt x ∧ K x).card =
      3 * (univ.filter fun x => pt x = q ∧ K x).card := by
  have e1 : (univ.filter fun x => pt (Z.α x) = q ∧ K x).card =
      (univ.filter fun x => pt x = q ∧ K x).card := by
    refine card_nbij' Z.α Z.α ?_ ?_ (fun x _ => Z.αα x) (fun x _ => Z.αα x)
    · intro x hx; simpa [hα] using hx
    · intro x hx; simpa [hα, Z.αα] using hx
  have e2 : (univ.filter fun x => pt (Z.β x) = q ∧ K x).card =
      (univ.filter fun x => pt x = q ∧ K x).card := by
    refine card_nbij' Z.β Z.β ?_ ?_ (fun x _ => Z.ββ x) (fun x _ => Z.ββ x)
    · intro x hx; simpa [hβ] using hx
    · intro x hx; simpa [hβ, Z.ββ] using hx
  have e3 : (univ.filter fun x => q ∈ tri Z pt x ∧ K x) =
      (univ.filter fun x => pt x = q ∧ K x) ∪ ((univ.filter fun x => pt (Z.α x) = q ∧ K x) ∪
        univ.filter fun x => pt (Z.β x) = q ∧ K x) := by
    ext x
    simp only [tri, mem_filter, mem_univ, true_and, mem_union, mem_insert, mem_singleton,
      eq_comm (a := q)]
    tauto
  rw [e3, card_union_of_disjoint, card_union_of_disjoint, e1, e2]
  · ring
  · refine disjoint_left.2 fun x h1 h2 => ?_
    exact H.pαβ x ((mem_filter.1 h1).2.1.trans (mem_filter.1 h2).2.1.symm)
  · refine disjoint_left.2 fun x h1 h2 => ?_
    have h1 := (mem_filter.1 h1).2.1
    rcases mem_union.1 h2 with h2 | h2
    · exact H.pα x ((mem_filter.1 h2).2.1.trans h1.symm)
    · exact H.pβ x ((mem_filter.1 h2).2.1.trans h1.symm)

lemma deg_eq (q : Q) : (univ.filter fun x => q ∈ tri Z pt x).card = 6 * n := by
  have := H.deg_kind (fun _ => True) (fun _ => Iff.rfl) (fun _ => Iff.rfl) q
  simp only [and_true] at this
  rw [this, H.fib]; ring

/-- Counting the triples at a set by the pairs inside it. -/
lemma cut_pairs (A : Finset Q) :
    2 * cut Z pt A + ∑ p ∈ A, ∑ q ∈ A.erase p, cod Z pt p q = 2 * (A.card * (6 * n)) := by
  have h1 : A.card * (6 * n) = ∑ g : E, ((tri Z pt g).filter fun p => p ∈ A).card := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun p _ => H.deg_eq p]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext p; simp [and_comm]
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod Z pt p q =
      ∑ g : E, ((tri Z pt g).filter fun p => p ∈ A).offDiag.card := by
    have : ∑ p ∈ A, ∑ q ∈ A.erase p, cod Z pt p q = ∑ x ∈ A.offDiag, cod Z pt x.1 x.2 := by
      rw [← sum_finset_product' A.offDiag A (fun p => A.erase p)]
      rintro ⟨p, q⟩
      simp only [mem_offDiag, mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩
    rw [this]
    simp only [cod, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter]
    congr 1; ext ⟨p, q⟩
    simp only [mem_filter, mem_offDiag]; tauto
  rw [h1, h2, cut, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [offDiag_card]
  have h3 := H.tri_card g
  have h4 : ((tri Z pt g).filter fun p => p ∈ A).card +
      ((tri Z pt g).filter fun p => ¬ p ∈ A).card = 3 := by
    rw [card_filter_add_card_filter_not, h3]
  have h5 : (∃ p ∈ tri Z pt g, p ∈ A) ↔ 0 < ((tri Z pt g).filter fun p => p ∈ A).card := by
    rw [card_pos, filter_nonempty_iff]
  have h6 : (∃ p ∈ tri Z pt g, p ∉ A) ↔ 0 < ((tri Z pt g).filter fun p => ¬ p ∈ A).card := by
    rw [card_pos, filter_nonempty_iff]
  simp only [h5, h6]
  generalize ((tri Z pt g).filter fun p => p ∈ A).card = i at *
  generalize ((tri Z pt g).filter fun p => ¬ p ∈ A).card = i' at *
  have : i ≤ 3 := by omega
  obtain rfl : i' = 3 - i := by omega
  interval_cases i <;> simp

/-- A lower bound that depends only on the size of `A`. -/
lemma cut_ge (A : Finset Q) : A.card * (6 * n) ≤ cut Z pt A + 3 * (A.card * (A.card - 1)) := by
  have h1 := H.cut_pairs A
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod Z pt p q ≤ A.card * ((A.card - 1) * 6) := by
    rw [← smul_eq_mul (a := A.card), ← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [← card_erase_of_mem hp, ← smul_eq_mul (a := (A.erase p).card), ← sum_const]
    exact sum_le_sum fun q hq => H.cod_le (ne_of_mem_erase hq).symm
  have h3 : A.card * ((A.card - 1) * 6) = 6 * (A.card * (A.card - 1)) := by ring
  omega

end PS

end Straight
