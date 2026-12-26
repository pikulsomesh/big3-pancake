import HardCase.Switch

/-! The triples `gD, gaD, gbaD` of points of the Cayley graph: counting and the cut bound
(`lovasz/PROOF.md`, section 3). A triple is counted once for each of the six elements `g` of its
hexagon, so all counts are six times those of the written proof. -/

namespace HardCase

universe u

open Finset
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- The triple of `g`. -/
noncomputable def tri (a b : G) (D : Subgroup G) (g : G) : Finset (G ⧸ D) :=
  {(g : G ⧸ D), ((g * a : G) : G ⧸ D), ((g * b * a : G) : G ⧸ D)}

/-- The points other than `D` that share a triple with the point `D`; their number is the degree
of the point graph. -/
def nbrs (a : G) (D : Subgroup G) : Set (G ⧸ D) := {p | ∃ x ∈ D, p = (x * a : G)}

/-- The setting: `a ∉ D = ⟨b, c⟩`. -/
structure Pts (a b c : G) (D : Subgroup G) : Prop extends Hex a b D where
  c2 : c * c = 1
  D_eq : D = Subgroup.closure {b, c}
  gen : Subgroup.closure {a, b, c} = ⊤
  a_notMem : a ∉ D

namespace Pts
variable (H : Pts a b c D)
include H

omit [Fintype G] in
lemma c_mem : c ∈ D := by rw [H.D_eq]; exact Subgroup.subset_closure (by simp)

omit [Fintype G] in
lemma ne1 (g : G) : (g : G ⧸ D) ≠ (g * a : G) := fun h => by
  have := QuotientGroup.eq.1 h
  exact H.a_notMem (by simpa using this)
omit [Fintype G] in
lemma ne2 (g : G) : (g : G ⧸ D) ≠ (g * b * a : G) := by
  have := H.ne1 (g * b)
  rwa [H.pb] at this
omit [Fintype G] in
lemma ne3 (g : G) : ((g * a : G) : G ⧸ D) ≠ (g * b * a : G) := by
  have := H.ne2 (g * a)
  rwa [H.paba] at this

omit [Fintype G] in
lemma tri_card (g : G) : (tri a b D g).card = 3 :=
  card_eq_three.2 ⟨_, _, _, H.ne1 g, H.ne2 g, H.ne3 g, rfl⟩

omit [Fintype G] in
lemma tri_a (g : G) : tri a b D (g * a) = tri a b D g := by
  rw [tri, tri, H.aa, H.paba, insert_comm]

omit [Fintype G] in
lemma tri_b (g : G) : tri a b D (g * b) = tri a b D g := by
  rw [tri, tri, H.pb, H.bb, pair_comm]

omit [Fintype G] H in
lemma smul_mk (x g : G) : x • ((g : G) : G ⧸ D) = ((x * g : G) : G ⧸ D) := rfl

omit [Fintype G] H in
lemma mem_tri_smul (x g : G) (p : G ⧸ D) : x • p ∈ tri a b D (x * g) ↔ p ∈ tri a b D g := by
  simp only [tri, mem_insert, mem_singleton, mul_assoc, ← smul_mk x, smul_left_cancel_iff]

omit [Fintype G] in
/-- An element whose class is a given point of the triple, on the same triple. -/
lemma exists_flag {g : G} {p : G ⧸ D} (hp : p ∈ tri a b D g) :
    ∃ h : G, (h : G ⧸ D) = p ∧ tri a b D h = tri a b D g := by
  simp only [tri, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨g, rfl, rfl⟩
  · exact ⟨g * a, rfl, H.tri_a g⟩
  · exact ⟨g * b * a, rfl, by rw [H.tri_a, H.tri_b]⟩

omit [Fintype G] in
/-- Connectedness, for sets of points. -/
lemma all_of_closed (Q : G ⧸ D → Prop) (h : ∀ g : G, Q g → Q (g * a : G)) {p : G ⧸ D} (hp : Q p)
    (q : G ⧸ D) : Q q := by
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have key : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G), Q (g₀ * x : G) := by
    intro x hx
    have hs : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ ∀ g : G, Q g → Q (g * y : G) := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨inv_eq_of_mul_eq_one_left H.a2, h⟩
      · exact ⟨inv_eq_of_mul_eq_one_left H.b2, fun g hg => by rwa [H.pb]⟩
      · exact ⟨inv_eq_of_mul_eq_one_left H.c2, fun g hg => by
          rwa [QuotientGroup.mk_mul_of_mem _ H.c_mem]⟩
    induction hx using Subgroup.closure_induction_right with
    | one => simpa using hp
    | mul_right x _ y hy h => rw [← mul_assoc]; exact (hs y hy).2 _ h
    | mul_inv_cancel x _ y hy h => rw [(hs y hy).1, ← mul_assoc]; exact (hs y hy).2 _ h
  have := key (g₀⁻¹ * g) (by rw [H.gen]; trivial)
  rwa [mul_inv_cancel_left] at this

omit H in
/-- The number of flags whose triple contains given points does not change under `G`. -/
lemma count_smul (x : G) (Q : Finset (G ⧸ D) → Prop) :
    (univ.filter fun g => Q (tri a b D (x * g))).card = (univ.filter fun g => Q (tri a b D g)).card :=
  card_bij (fun g _ => x * g) (fun g hg => by simpa using hg) (fun _ _ _ _ h => mul_left_cancel h)
    (fun g hg => ⟨x⁻¹ * g, by simpa using hg, by simp⟩)

omit H in
lemma card_fibre (y : G) (p : G ⧸ D) :
    (univ.filter fun g : G => ((g * y : G) : G ⧸ D) = p).card = Nat.card D := by
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective p
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine (card_bij (fun (x : D) _ => p * x * y⁻¹) (fun x _ => ?_) (fun x _ z _ h => ?_)
    (fun g hg => ?_)).symm
  · simp only [mem_filter, mem_univ, true_and, inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem p x.2
  · exact Subtype.ext (mul_left_cancel (mul_right_cancel h))
  · have := QuotientGroup.eq.1 (mem_filter.1 hg).2.symm
    exact ⟨⟨_, this⟩, mem_univ _, by group⟩

/-- Every point is on `m = 3|D|` flags of triples. -/
lemma deg_eq (p : G ⧸ D) : (univ.filter fun g => p ∈ tri a b D g).card = 3 * Nat.card D := by
  have h1 : (univ.filter fun g => p ∈ tri a b D g).card = ∑ g : G,
      ((if ((g * 1 : G) : G ⧸ D) = p then 1 else 0) + (if ((g * a : G) : G ⧸ D) = p then 1 else 0) +
        if ((g * (b * a) : G) : G ⧸ D) = p then 1 else 0) := by
    rw [card_filter]
    refine sum_congr rfl fun g _ => ?_
    have n1 := H.ne1 g
    have n2 := H.ne2 g
    have n3 := H.ne3 g
    rw [← mul_assoc, mul_one]
    simp only [tri, mem_insert, mem_singleton, eq_comm (a := p)]
    by_cases h1 : (g : G ⧸ D) = p
    · subst h1; simp [n1.symm, n2.symm]
    by_cases h2 : ((g * a : G) : G ⧸ D) = p
    · subst h2; simp [n1, n3.symm]
    · simp [h1, h2]
  rw [h1, sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter,
    card_fibre, card_fibre, card_fibre]
  ring

/-- the number of common flags of two points -/
noncomputable def cod (a b : G) (D : Subgroup G) (p q : G ⧸ D) : ℕ :=
  (univ.filter fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g).card

omit H in
lemma cod_smul (x : G) (p q : G ⧸ D) : cod a b D (x • p) (x • q) = cod a b D p q := by
  have := count_smul (a := a) (b := b) (D := D) x (fun s => x • p ∈ s ∧ x • q ∈ s)
  simp only [mem_tri_smul] at this
  unfold cod
  convert this.symm

/-- Two different points have at most `2m/d` common flags. -/
lemma codeg_le (p q : G ⧸ D) (hpq : p ≠ q) :
    (nbrs a D).ncard * cod a b D p q ≤ 2 * (3 * Nat.card D) := by
  let o : G ⧸ D := ((1 : G) : G ⧸ D)
  have ho : ∀ x ∈ D, x • o = o := fun x hx => by
    change ((x * 1 : G) : G ⧸ D) = _
    rw [mul_one]
    exact (QuotientGroup.eq.2 (by simpa using hx)).symm
  have hnb : ∀ q ∈ nbrs a D, cod a b D o q = cod a b D o (a : G) := by
    rintro q ⟨x, hx, rfl⟩
    have := cod_smul (a := a) (b := b) (D := D) x o (a : G)
    rwa [ho x hx] at this
  have hon : o ∉ nbrs a D := by
    rintro ⟨x, hx, h⟩
    have h1 := QuotientGroup.eq.1 h
    rw [inv_one, one_mul] at h1
    exact H.a_notMem ((D.mul_mem_cancel_left hx).1 h1)
  have hsum : ∑ q ∈ (nbrs a D).toFinset, cod a b D o q ≤ 2 * (3 * Nat.card D) := by
    calc ∑ q ∈ (nbrs a D).toFinset, cod a b D o q
        = ∑ g : G, ∑ q ∈ (nbrs a D).toFinset,
            if o ∈ tri a b D g ∧ q ∈ tri a b D g then 1 else 0 := by
          simp only [cod, card_filter]; exact sum_comm
      _ ≤ ∑ g : G, if o ∈ tri a b D g then 2 else 0 := by
          refine sum_le_sum fun g _ => ?_
          rw [← card_filter]
          split_ifs with h
          · refine (card_le_card (t := (tri a b D g).erase o) fun q hq => ?_).trans
              (by rw [card_erase_of_mem h, H.tri_card])
            rw [mem_filter, Set.mem_toFinset] at hq
            exact mem_erase.2 ⟨fun h' => hon (h' ▸ hq.1), hq.2.2⟩
          · simp [h]
      _ = 2 * (3 * Nat.card D) := by
          rw [← H.deg_eq o, card_filter, mul_sum]
          exact sum_congr rfl fun g _ => by split_ifs <;> rfl
  rw [sum_congr rfl (fun q hq => hnb q (Set.mem_toFinset.1 hq)), sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card'] at hsum
  by_cases h0 : cod a b D p q = 0
  · rw [h0]; omega
  obtain ⟨g, hg⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
  obtain ⟨-, hp, hq⟩ := mem_filter.1 hg
  obtain ⟨h, rfl, ht⟩ := H.exists_flag hp
  rw [← ht] at hq
  have key : ∀ x ∈ D, q = ((h * x * a : G) : G ⧸ D) →
      cod a b D (h : G) q = cod a b D o (a : G) := by
    rintro x hx rfl
    have h1 := cod_smul (a := a) (b := b) (D := D) h o ((x * a : G) : G ⧸ D)
    rw [smul_mk, mul_one] at h1
    rw [mul_assoc, ← smul_mk, h1]
    exact hnb _ ⟨x, hx, rfl⟩
  simp only [tri, mem_insert, mem_singleton] at hq
  rcases hq with hq | hq | hq
  · exact absurd hq.symm hpq
  · rw [key 1 D.one_mem (by rw [mul_one]; exact hq)]; exact hsum
  · rw [key b H.b_mem hq]; exact hsum

/-- the number of flags whose triple meets `A` and its complement -/
noncomputable def cr (a b : G) (D : Subgroup G) (A : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ A) ∧ ∃ p ∈ tri a b D g, p ∉ A).card

omit H in
lemma cr_smul (x : G) (A : Finset (G ⧸ D)) :
    cr a b D (A.image fun p => x • p) = cr a b D A := by
  have h1 := count_smul (a := a) (b := b) (D := D) x (fun s =>
    (∃ p ∈ s, p ∈ A.image fun p => x • p) ∧ ∃ p ∈ s, p ∉ A.image fun p => x • p)
  have h2 : ∀ (g : G) (Q : G ⧸ D → Prop),
      (∃ p ∈ tri a b D (x * g), Q p) ↔ ∃ p ∈ tri a b D g, Q (x • p) := by
    intro g Q
    constructor
    · rintro ⟨p, hp, hq⟩
      refine ⟨x⁻¹ • p, ?_, by simpa using hq⟩
      rw [← mem_tri_smul x]; simpa using hp
    · rintro ⟨p, hp, hq⟩; exact ⟨x • p, (mem_tri_smul x g p).2 hp, hq⟩
  have h3 : ∀ p : G ⧸ D, x • p ∈ A.image (fun p => x • p) ↔ p ∈ A := fun p => by
    simp [smul_left_cancel_iff]
  simp only [h2, h3] at h1
  unfold cr
  convert h1.symm

omit H in
lemma cr_compl (A : Finset (G ⧸ D)) : cr a b D Aᶜ = cr a b D A := by
  unfold cr
  congr 1; ext g
  simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
  exact and_comm

omit H in
lemma cr_union (A B : Finset (G ⧸ D)) :
    cr a b D (A ∩ B) + cr a b D (A ∪ B) ≤ cr a b D A + cr a b D B := by
  unfold cr
  simp only [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  generalize tri a b D g = s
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
      split_ifs <;> omega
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

omit H in
lemma cr_sdiff (A B : Finset (G ⧸ D)) :
    cr a b D (A \ B) + cr a b D (B \ A) ≤ cr a b D A + cr a b D B := by
  have h := cr_union (a := a) (b := b) A Bᶜ
  rw [cr_compl, ← sdiff_eq_inter_compl] at h
  have : (A ∪ Bᶜ) = (B \ A)ᶜ := by
    ext p; rw [mem_union, mem_compl, mem_compl, mem_sdiff, not_and, not_not]
    exact ⟨fun h hB => h.resolve_right fun h' => h' hB, fun h => (_root_.em (p ∈ B)).imp h id⟩
  rwa [this, cr_compl] at h

/-- Counting the triples at a set by the pairs inside it. -/
lemma cr_pairs (A : Finset (G ⧸ D)) :
    2 * cr a b D A + ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = 2 * (A.card * (3 * Nat.card D)) := by
  have h1 : A.card * (3 * Nat.card D) = ∑ g : G, ((tri a b D g).filter fun p => p ∈ A).card := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun p _ => H.deg_eq p]
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext p; simp [and_comm]
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q =
      ∑ g : G, ((tri a b D g).filter fun p => p ∈ A).offDiag.card := by
    have : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = ∑ x ∈ A.offDiag, cod a b D x.1 x.2 := by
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
  rw [h1, h2, cr, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [offDiag_card]
  have h3 := H.tri_card g
  have h4 : ((tri a b D g).filter fun p => p ∈ A).card +
      ((tri a b D g).filter fun p => ¬ p ∈ A).card = 3 := by
    rw [card_filter_add_card_filter_not, h3]
  have h5 : (∃ p ∈ tri a b D g, p ∈ A) ↔ 0 < ((tri a b D g).filter fun p => p ∈ A).card := by
    rw [card_pos, filter_nonempty_iff]
  have h6 : (∃ p ∈ tri a b D g, p ∉ A) ↔ 0 < ((tri a b D g).filter fun p => ¬ p ∈ A).card := by
    rw [card_pos, filter_nonempty_iff]
  simp only [h5, h6]
  generalize ((tri a b D g).filter fun p => p ∈ A).card = i at *
  generalize ((tri a b D g).filter fun p => ¬ p ∈ A).card = i' at *
  have : i ≤ 3 := by omega
  obtain rfl : i' = 3 - i := by omega
  interval_cases i <;> simp

/-- A lower bound that depends only on the size of `A`. -/
lemma cr_ge (A : Finset (G ⧸ D)) :
    A.card * (3 * Nat.card D) * (nbrs a D).ncard ≤
      cr a b D A * (nbrs a D).ncard + A.card * (A.card - 1) * (3 * Nat.card D) := by
  have h1 := H.cr_pairs A
  have h2 : (nbrs a D).ncard * ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q ≤
      A.card * ((A.card - 1) * (2 * (3 * Nat.card D))) := by
    rw [mul_sum, ← smul_eq_mul (a := A.card), ← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [mul_sum, ← card_erase_of_mem hp, ← smul_eq_mul (a := (A.erase p).card), ← sum_const]
    exact sum_le_sum fun q hq => H.codeg_le p q (ne_of_mem_erase hq).symm
  generalize ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = s at *
  generalize 3 * Nat.card D = m at *
  generalize (nbrs a D).ncard = d at *
  have h3 : 2 * (A.card * m * d) = 2 * (cr a b D A * d) + d * s := by
    calc 2 * (A.card * m * d) = (2 * (A.card * m)) * d := by ring
      _ = _ := by rw [← h1]; ring
  have h4 : A.card * ((A.card - 1) * (2 * m)) = 2 * (A.card * (A.card - 1) * m) := by ring
  omega

/-- **Lemma 1** of `PROOF.md`: the cut bound. -/
theorem cut_bound (hd : 6 ≤ (nbrs a D).ncard) (A : Finset (G ⧸ D)) (hA : 3 ≤ A.card)
    (hA' : 3 ≤ Aᶜ.card) : 2 * (3 * Nat.card D) ≤ cr a b D A := by
  by_contra hcon
  push Not at hcon
  set m := 3 * Nat.card D with hm
  have hmpos : 0 < m := by have : 0 < Nat.card D := Nat.card_pos; omega
  let 𝓕 : Finset (Finset (G ⧸ D)) := univ.filter fun A =>
    3 ≤ A.card ∧ 3 ≤ Aᶜ.card ∧ cr a b D A < 2 * m
  let M := Fintype.card (G ⧸ D) + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => cr a b D A * M + A.card)
    ⟨A, mem_filter.2 ⟨mem_univ _, hA, hA', hcon⟩⟩
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset (G ⧸ D), B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset (G ⧸ D), 3 ≤ B.card → 3 ≤ Bᶜ.card → cr a b D A ≤ cr a b D B ∧
      (B.card < A.card → cr a b D A < cr a b D B) := by
    intro B h1 h2
    by_cases h3 : cr a b D B < 2 * m
    · have h4 := hmin B (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
      have h5 := hlt B
      have h6 := hlt A
      constructor
      · by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        rw [Nat.succ_mul] at this
        omega
      · intro h8
        by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        omega
    · exact ⟨by omega, fun _ => by omega⟩
  have hcc := card_add_card_compl A
  have hAc : A.card ≤ Aᶜ.card := by
    by_contra h
    have := (hle Aᶜ k2 (by rwa [compl_compl])).2 (by omega)
    rw [cr_compl] at this
    omega
  -- translates are equal or disjoint
  have hsize : 5 ≤ A.card := by
    by_contra h
    have h1 := H.cr_ge A
    rw [← hm] at h1
    generalize (nbrs a D).ncard = d at *
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
    have h2 := Nat.mul_le_mul_right (6 + e) (Nat.succ_le_of_lt k3)
    rcases (by omega : A.card = 3 ∨ A.card = 4) with h3 | h3 <;> rw [h3] at h1 <;> nlinarith
  have htr : ∀ x : G, (∃ p, p ∈ A ∧ p ∈ A.image fun p => x • p) →
      (A.image fun p => x • p) = A := by
    rintro x ⟨p, hp, hp'⟩
    by_contra hne
    set B := A.image fun p => x • p with hB
    have hBc : B.card = A.card := card_image_of_injective _ (MulAction.injective x)
    have hBcr : cr a b D B = cr a b D A := cr_smul x A
    have c1 := card_union_add_card_inter A B
    have c2 := card_sdiff_add_card_inter A B
    have c3 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at c3
    have c4 : 0 < (A ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
    have c5 : (A ∩ B).card < A.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hBc.le).symm
    have comp : ∀ C : Finset (G ⧸ D), C ⊆ A → 3 ≤ Cᶜ.card := fun C hC =>
      k2.trans (card_le_card (compl_subset_compl.2 hC))
    by_cases h3 : 3 ≤ (A ∩ B).card
    · have s1 := cr_union (a := a) (b := b) A B
      have s2 := (hle (A ∩ B) h3 (comp _ inter_subset_left)).2 c5
      have c6 := card_add_card_compl (A ∪ B)
      have s3 := (hle (A ∪ B) (by omega) (by omega)).1
      omega
    · have s1 := cr_sdiff (a := a) (b := b) A B
      have s2 := (hle (A \ B) (by omega) (comp _ sdiff_subset)).2 (by omega)
      have s3 := (hle (B \ A) (by omega) (by
        refine k1.trans (card_le_card fun q hq => ?_)
        rw [mem_compl, mem_sdiff]; tauto)).2 (by omega)
      omega
  have htr' : ∀ x : G, (∃ p, p ∈ A ∧ x • p ∈ A) → ∀ q ∈ A, x • q ∈ A := by
    rintro x ⟨p, hp, hp'⟩ q hq
    have := htr x ⟨x • p, hp', mem_image_of_mem _ hp⟩
    rw [← this]; exact mem_image_of_mem _ hq
  by_cases hin : ∃ g : G, (g : G ⧸ D) ∈ A ∧ ((g * a : G) : G ⧸ D) ∈ A
  · -- then `A` is everything
    obtain ⟨g₀, h1, h2⟩ := hin
    have hall := H.all_of_closed (fun p => p ∈ A) (fun g hg => by
      have e1 : (g * g₀⁻¹) • ((g₀ : G) : G ⧸ D) = (g : G) := by
        rw [smul_mk, inv_mul_cancel_right]
      have e2 : (g * g₀⁻¹) • ((g₀ * a : G) : G ⧸ D) = (g * a : G) := by
        rw [smul_mk, mul_assoc g, inv_mul_cancel_left]
      have := htr' (g * g₀⁻¹) ⟨_, h1, by rw [e1]; exact hg⟩ _ h2
      rwa [e2] at this) h1
    have : Aᶜ = ∅ := by ext p; simp [hall p]
    rw [this] at k2; simp at k2
  · -- `A` is independent
    push Not at hin
    have h0 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = 0 := by
      refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
      rw [cod, card_eq_zero, filter_eq_empty_iff]
      rintro g - ⟨hp', hq'⟩
      obtain ⟨h, rfl, ht⟩ := H.exists_flag hp'
      rw [← ht] at hq'
      simp only [tri, mem_insert, mem_singleton] at hq'
      rcases hq' with e | e | e
      · exact ne_of_mem_erase hq e
      · exact hin h hp (e ▸ mem_of_mem_erase hq)
      · refine hin (h * b) (by rwa [H.pb]) (e ▸ mem_of_mem_erase hq)
    have h1 := H.cr_pairs A
    rw [h0, ← hm, add_zero] at h1
    have := Nat.mul_le_mul_right m k1
    omega

end Pts

end HardCase
