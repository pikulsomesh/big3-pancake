import HardCase.TheoremH

/-! Existence of the tree for many cycles (`w11/REDUCTION.md`, Theorem 5), by weights. The vertices
are the points outside `Z` and a finite set `J` of new vertices, each with a point `pt j ∈ Z`. The
new vertex `j` may use the triples whose only point in `Z` is `pt j`. All new vertices may sit at the
same point of `Z`. -/

namespace CoreLoop

universe u

open Finset HardCase
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {Z : Finset (G ⧸ D)}
variable {J : Type u} [Fintype J] {j₀ : J} {pt : J → G ⧸ D}

/-- A point as a vertex: itself, or `j` for the points in `Z`. -/
noncomputable def ver (Z : Finset (G ⧸ D)) (j : J) (p : G ⧸ D) : {p // p ∉ Z} ⊕ J :=
  if h : p ∈ Z then Sum.inr j else Sum.inl ⟨p, h⟩

/-- The slots: one for each new vertex and two more for `j₀`. `none` stands for the outer
triples. -/
def slot (j₀ : J) : Option (J ⊕ Bool) → J
  | some (.inl j) => j
  | _ => j₀

/-- `g` is a triple for the slot `k`. -/
def Ok (a b : G) (Z : Finset (G ⧸ D)) (j₀ : J) (pt : J → G ⧸ D) :
    Option (J ⊕ Bool) → G → Prop
  | none, g => ∀ p ∈ tri a b D g, p ∉ Z
  | some k, g => pt (slot j₀ (some k)) ∈ tri a b D g ∧
      ∀ p ∈ tri a b D g, p ∈ Z → p = pt (slot j₀ (some k))

/-- The triples of the new system. -/
abbrev TT (a b : G) (Z : Finset (G ⧸ D)) (j₀ : J) (pt : J → G ⧸ D) : Type u :=
  {t : Option (J ⊕ Bool) × G // Ok a b Z j₀ pt t.1 t.2}

noncomputable def ttri (a b : G) (Z : Finset (G ⧸ D)) (j₀ : J) (pt : J → G ⧸ D)
    (t : TT a b Z j₀ pt) : Finset ({p // p ∉ Z} ⊕ J) :=
  (tri a b D t.1.2).image (ver Z (slot j₀ t.1.1))

omit [Group G] [Fintype G] [Fintype J] in
lemma ver_inl {G : Type u} [Group G] {D : Subgroup G} {Z : Finset (G ⧸ D)}
    {j : J} {p : G ⧸ D} {q : {p // p ∉ Z}} : ver Z j p = Sum.inl q ↔ p = q.1 := by
  unfold ver
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]; rintro rfl; exact q.2 h
  · rw [Sum.inl.injEq, Subtype.ext_iff]

omit [Fintype G] [Fintype J] in
lemma ver_inr {j i : J} {p : G ⧸ D} : ver Z j p = Sum.inr i ↔ p ∈ Z ∧ j = i := by
  unfold ver; split_ifs with h <;> simp [h]

omit [Fintype G] [Fintype J] in
lemma inl_mem {t : TT a b Z j₀ pt} {q : {p // p ∉ Z}} :
    Sum.inl q ∈ ttri a b Z j₀ pt t ↔ q.1 ∈ tri a b D t.1.2 := by
  simp only [ttri, mem_image, ver_inl]
  exact ⟨fun ⟨p, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

omit [Fintype G] [Fintype J] in
lemma inr_mem (hpt : ∀ j, pt j ∈ Z) {t : TT a b Z j₀ pt} {i : J} :
    Sum.inr i ∈ ttri a b Z j₀ pt t ↔ t.1.1 ≠ none ∧ slot j₀ t.1.1 = i := by
  obtain ⟨⟨k, g⟩, h⟩ := t
  simp only [ttri, mem_image, ver_inr]
  cases k with
  | none => simp only [ne_eq, not_true, false_and, iff_false]; rintro ⟨p, h1, h2, -⟩; exact h p h1 h2
  | some k =>
    simp only [ne_eq, reduceCtorEq, not_false_iff, true_and]
    exact ⟨fun ⟨p, _, _, h⟩ => h, fun e => ⟨_, h.1, hpt _, e⟩⟩

/-- The number of elements with a property. -/
noncomputable def cnt {α : Type*} (p : α → Prop) : ℕ := Nat.card {x // p x}

omit [Group G] [Fintype G] [Fintype J] in
lemma cnt_eq {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] :
    (univ.filter p).card = cnt p := by
  rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma cnt_le {α : Type*} [Finite α] {p q : α → Prop} (h : ∀ x, p x → q x) : cnt p ≤ cnt q :=
  Nat.card_le_card_of_injective (fun x => ⟨x.1, h _ x.2⟩) fun _ _ h => Subtype.ext
    (congrArg (fun x => x.1) h)

/-- Counting triples slot by slot. -/
lemma card_TT (Φ : Option (J ⊕ Bool) → G → Prop) :
    cnt (fun t : TT a b Z j₀ pt => Φ t.1.1 t.1.2) =
      cnt (fun g => Ok a b Z j₀ pt none g ∧ Φ none g) +
      ∑ k, cnt fun g => Ok a b Z j₀ pt (some k) g ∧ Φ (some k) g := by
  have h1 : cnt (fun t : TT a b Z j₀ pt => Φ t.1.1 t.1.2) =
      cnt fun t : Option (J ⊕ Bool) × G => Ok a b Z j₀ pt t.1 t.2 ∧ Φ t.1 t.2 := by
    refine Nat.card_congr ⟨fun t => ⟨t.1.1, t.1.2, t.2⟩, fun t => ⟨⟨t.1, t.2.1⟩, t.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h1]
  simp only [← cnt_eq, card_filter]
  rw [Fintype.sum_prod_type, Fintype.sum_option]

section
variable {m d r N : ℕ}

lemma le_sixteenth {k x : ℕ} (hd : 0 < d) (hk : 32 * k ≤ d) (h : d * x ≤ k * (2 * m)) :
    16 * x ≤ m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : x = 0 := by
      by_contra hx
      have := Nat.mul_pos hd (Nat.pos_of_ne_zero hx)
      omega
    omega
  · have h1 := Nat.mul_le_mul_right x hk
    refine le_of_mul_le_mul_left (?_ : 2 * k * (16 * x) ≤ 2 * k * m) (by omega)
    calc _ = 32 * k * x := by ring
      _ ≤ _ := h1.trans h
      _ = _ := by ring

end

section
variable (H : Pts a b c D)
include H

/-- The cut bound for sets of 4 to `d/2` points, as in Lemma S of `EVEN.md`. -/
lemma lemmaS25 (hd : 32 ≤ (nbrs a D).ncard)
    (hT : ∀ p, p ∉ Z → 16 * (univ.filter fun g => p ∈ tri a b D g ∧
      ∃ q ∈ tri a b D g, q ∈ Z).card ≤ 3 * Nat.card D)
    {B : Finset (G ⧸ D)} (hB : Disjoint B Z) (h3 : 4 ≤ B.card)
    (hle : 2 * B.card ≤ (nbrs a D).ncard) :
    25 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card := by
  have h1 := H.cr_ge B
  have h2 : Pts.cr a b D B ≤ (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card +
      ∑ p ∈ B, (univ.filter fun g => p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card := by
    refine le_trans (card_le_card (t := _ ∪ B.biUnion fun p => univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z) fun g hg => ?_) ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    obtain ⟨-, ⟨p, hp, hpB⟩, h5⟩ := mem_filter.1 hg
    by_cases h4 : ∃ q ∈ tri a b D g, q ∈ Z
    · exact mem_union_right _ (mem_biUnion.2 ⟨p, hpB, mem_filter.2 ⟨mem_univ _, hp, h4⟩⟩)
    · push Not at h4
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, ⟨p, hp, hpB⟩, h5⟩)
  have h4 : 16 * ∑ p ∈ B, (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card ≤ B.card * (3 * Nat.card D) := by
    rw [mul_sum, ← smul_eq_mul (a := B.card), ← sum_const]
    exact sum_le_sum fun p hp => hT p (disjoint_left.1 hB hp)
  have hm : 0 < 3 * Nat.card D := by have : 0 < Nat.card D := Nat.card_pos; omega
  generalize 3 * Nat.card D = m at *
  generalize (nbrs a D).ncard = d at *
  generalize (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card = y at *
  generalize ∑ p ∈ B, (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card = z at *
  generalize Pts.cr a b D B = x at *
  generalize B.card = k at *
  have h1' : (k : ℚ) * m * d ≤ x * d + k * (k - 1) * m := by
    have : ((k - 1 : ℕ) : ℚ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast h1
  have h2' : (x : ℚ) ≤ y + z := by exact_mod_cast h2
  have h4' : (16 : ℚ) * z ≤ k * m := by exact_mod_cast h4
  have hd' : (32 : ℚ) ≤ d := by exact_mod_cast hd
  have h3' : (4 : ℚ) ≤ k := by exact_mod_cast h3
  have hle' : (2 : ℚ) * k ≤ d := by exact_mod_cast hle
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have g1 : (k * m * (15 / 16 * d - (k - 1)) : ℚ) ≤ y * d := by nlinarith
  have g2 : (25 / 10 * d : ℚ) ≤ k * (15 / 16 * d - (k - 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 hle')]
  have g3 : (25 / 10 * d * m : ℚ) ≤ y * d := by
    calc _ ≤ k * (15 / 16 * d - (k - 1)) * (m : ℚ) := mul_le_mul_of_nonneg_right g2 hm'.le
      _ = k * m * (15 / 16 * d - (k - 1)) := by ring
      _ ≤ _ := g1
  have g4 : (25 / 10 * m : ℚ) ≤ y := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < d by linarith)
    linarith
  have : (25 * m : ℚ) ≤ 10 * y := by linarith
  exact_mod_cast this

/-- The cut bound for all sets with at least 4 points outside `Z` on both sides. -/
lemma cut25 (hd : 128 ≤ (nbrs a D).ncard) (hZd : 32 * Z.card ≤ (nbrs a D).ncard)
    (hT : ∀ p, p ∉ Z → 16 * (univ.filter fun g => p ∈ tri a b D g ∧
      ∃ q ∈ tri a b D g, q ∈ Z).card ≤ 3 * Nat.card D)
    {B : Finset (G ⧸ D)} (hB : Disjoint B Z) (h3 : 4 ≤ B.card)
    (h3' : 4 ≤ (univ.filter fun p => p ∉ B ∧ p ∉ Z).card) :
    25 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card := by
  by_cases h1 : 2 * B.card ≤ (nbrs a D).ncard
  · exact lemmaS25 H (by omega) hT hB h3 h1
  set B' := univ.filter fun p => p ∉ B ∧ p ∉ Z with hB'
  by_cases h2 : 2 * B'.card ≤ (nbrs a D).ncard
  · have := lemmaS25 H (by omega) hT (B := B')
      (disjoint_left.2 fun p hp => (mem_filter.1 hp).2.2) h3' h2
    refine this.trans (Nat.mul_le_mul_left _ (card_le_card fun g hg => ?_))
    obtain ⟨-, k1, ⟨p, hp, hpB⟩, q, hq, hqB⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, k1, ⟨q, hq, ?_⟩, p, hp, (mem_filter.1 hpB).2.1⟩
    by_contra h
    exact hqB (mem_filter.2 ⟨mem_univ _, h, k1 q hq⟩)
  · push Not at h1 h2
    have h4 := H.cut_ninth (by omega) B (by omega) (by
      have : B'.card ≤ Bᶜ.card := card_le_card fun p hp => mem_compl.2 (mem_filter.1 hp).2.1
      omega)
    have h5 : Pts.cr a b D B ≤ (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
        (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card +
        ∑ p ∈ Z, (univ.filter fun g => p ∈ tri a b D g).card := by
      refine le_trans (card_le_card (t := _ ∪ Z.biUnion fun p => univ.filter fun g =>
        p ∈ tri a b D g) fun g hg => ?_) ((card_union_le _ _).trans
          (Nat.add_le_add_left card_biUnion_le _))
      obtain ⟨-, h5⟩ := mem_filter.1 hg
      by_cases h4 : ∃ q ∈ tri a b D g, q ∈ Z
      · obtain ⟨q, hq, hqZ⟩ := h4
        exact mem_union_right _ (mem_biUnion.2 ⟨q, hqZ, mem_filter.2 ⟨mem_univ _, hq⟩⟩)
      · push Not at h4
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, h5⟩)
    rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul] at h5
    have h6 := Nat.mul_le_mul_right (3 * Nat.card D) hZd
    have h7 := Nat.mul_le_mul_right (3 * Nat.card D) hd
    nlinarith

variable (hpt : ∀ j, pt j ∈ Z)
  (hd : 32 * (Z.card + Fintype.card J + 2) ≤ (nbrs a D).ncard)

omit H in
include hpt hd in
lemma d128 : 128 ≤ (nbrs a D).ncard ∧ 1 ≤ Z.card ∧ 1 ≤ Fintype.card J ∨ IsEmpty J := by
  by_cases h : Nonempty J
  · obtain ⟨j⟩ := h
    have h1 : 1 ≤ Z.card := card_pos.2 ⟨_, hpt j⟩
    have h2 : 1 ≤ Fintype.card J := Fintype.card_pos_iff.2 ⟨j⟩
    exact Or.inl ⟨by omega, h1, h2⟩
  · exact Or.inr (not_nonempty_iff.1 h)

/-- The outer triples at an outer point. -/
lemma outer_deg (h32 : 32 * Z.card ≤ (nbrs a D).ncard) (h0 : 0 < (nbrs a D).ncard) {p : G ⧸ D}
    (hp : p ∉ Z) : 15 * (3 * Nat.card D) ≤
      16 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧ p ∈ tri a b D g).card := by
  have h1 := le_sixteenth h0 h32 (H.meet_le hp)
  have h2 := H.deg_eq p
  rw [← card_filter_add_card_filter_not (fun g => ∃ q ∈ tri a b D g, q ∈ Z), filter_filter,
    filter_filter] at h2
  have h3 : (univ.filter fun g => p ∈ tri a b D g ∧ ¬ ∃ q ∈ tri a b D g, q ∈ Z) =
      univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧ p ∈ tri a b D g := by
    ext g; simp only [mem_filter, mem_univ, true_and, not_exists, not_and]; exact and_comm
  rw [h3] at h2
  omega

/-- The triples of a slot. -/
lemma slot_deg (h32 : 32 * Z.card ≤ (nbrs a D).ncard) (h0 : 0 < (nbrs a D).ncard) (P : G ⧸ D) :
    15 * (3 * Nat.card D) ≤ 16 * (univ.filter fun g => P ∈ tri a b D g ∧
      ∀ p ∈ tri a b D g, p ∈ Z → p = P).card := by
  have h1 := le_sixteenth h0 ((Nat.mul_le_mul_left 32 (card_le_card (erase_subset P Z))).trans h32)
    (H.meet_le (notMem_erase P Z))
  have h2 := H.deg_eq P
  rw [← card_filter_add_card_filter_not (fun g => ∃ q ∈ tri a b D g, q ∈ Z.erase P), filter_filter,
    filter_filter] at h2
  have h3 : (univ.filter fun g => P ∈ tri a b D g ∧ ¬ ∃ q ∈ tri a b D g, q ∈ Z.erase P) =
      univ.filter fun g => P ∈ tri a b D g ∧ ∀ p ∈ tri a b D g, p ∈ Z → p = P := by
    ext g
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and, mem_erase]
    refine and_congr_right fun _ => forall₂_congr fun q _ => ?_
    tauto
  rw [h3] at h2
  omega

/-- The bound for sets `A` of vertices with at most three outer points `A'`. -/
lemma cut_small (h128 : 128 ≤ (nbrs a D).ncard) (hpt : ∀ j, pt j ∈ Z)
    (h32 : 32 * Z.card ≤ (nbrs a D).ncard) (A' : Finset (G ⧸ D)) (hA'Z : ∀ p ∈ A', p ∉ Z)
    (AJ : Finset J) (h3 : A'.card ≤ 3) (h4 : 4 ≤ A'.card + AJ.card) :
    25 * (3 * Nat.card D) ≤ 10 * ((univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ A') ∧ ∃ p ∈ tri a b D g, p ∉ A').card +
      ∑ j ∈ AJ, (univ.filter fun g => (pt j ∈ tri a b D g ∧
        ∀ p ∈ tri a b D g, p ∈ Z → p = pt j) ∧ ∃ p ∈ tri a b D g, p ∉ Z ∧ p ∉ A').card) := by
  have h0 : 0 < (nbrs a D).ncard := by omega
  set m := 3 * Nat.card D with hm
  set C := (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ A') ∧ ∃ p ∈ tri a b D g, p ∉ A').card with hC
  -- the outer triples
  have e1 : ∑ p ∈ A', (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧ p ∈ tri a b D g).card ≤
      C + ∑ p ∈ A', ∑ q ∈ A'.erase p, Pts.cod a b D p q := by
    have h2 : ∑ p ∈ A', ∑ q ∈ A'.erase p, Pts.cod a b D p q =
        ∑ g : G, ((tri a b D g).filter fun p => p ∈ A').offDiag.card := by
      have : ∑ p ∈ A', ∑ q ∈ A'.erase p, Pts.cod a b D p q =
          ∑ x ∈ A'.offDiag, Pts.cod a b D x.1 x.2 := by
        rw [← sum_finset_product' A'.offDiag A' (fun p => A'.erase p)]
        rintro ⟨p, q⟩
        simp only [mem_offDiag, mem_erase]
        exact ⟨fun h => ⟨h.1, h.2.2.symm, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1.symm⟩⟩
      rw [this]
      simp only [Pts.cod, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [← card_filter]
      congr 1; ext ⟨p, q⟩
      simp only [mem_filter, mem_offDiag]; tauto
    rw [h2, hC]
    simp only [card_filter _ (univ : Finset G)]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    rw [← card_filter]
    by_cases hg : ∀ p ∈ tri a b D g, p ∉ Z
    swap
    · rw [filter_false_of_mem fun p _ h => hg h.1]; simp
    have e : (A'.filter fun p => (∀ p ∈ tri a b D g, p ∉ Z) ∧ p ∈ tri a b D g) =
        (tri a b D g).filter fun p => p ∈ A' := by
      ext p; simp only [mem_filter]; tauto
    rw [e, offDiag_card]
    have k1 := H.tri_card g
    have k2 := card_filter_add_card_filter_not (s := tri a b D g) (fun p => p ∈ A')
    by_cases k3 : ((tri a b D g).filter fun p => p ∈ A').card = 1 ∨
        ((tri a b D g).filter fun p => p ∈ A').card = 2
    · have k4 : ∃ p ∈ tri a b D g, p ∈ A' := by
        obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < ((tri a b D g).filter fun p => p ∈ A').card)
        exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
      have k5 : ∃ p ∈ tri a b D g, p ∉ A' := by
        obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < ((tri a b D g).filter fun p => p ∉ A').card)
        exact ⟨p, (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩
      rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨hg, k4, k5⟩)]
      rcases k3 with k3 | k3 <;> rw [k3]; omega
    · have : ((tri a b D g).filter fun p => p ∈ A').card = 0 ∨
          ((tri a b D g).filter fun p => p ∈ A').card = 3 := by omega
      rcases this with h | h <;> rw [h] <;> omega
  have e2 : 128 * ∑ p ∈ A', ∑ q ∈ A'.erase p, Pts.cod a b D p q ≤ 12 * m := by
    refine (Nat.mul_le_mul_right _ h128).trans ?_
    have h2 : (nbrs a D).ncard * ∑ p ∈ A', ∑ q ∈ A'.erase p, Pts.cod a b D p q ≤
        A'.card * ((A'.card - 1) * (2 * m)) := by
      rw [mul_sum, ← smul_eq_mul (a := A'.card), ← sum_const]
      refine sum_le_sum fun x hx => ?_
      rw [mul_sum, ← card_erase_of_mem hx, ← smul_eq_mul (a := (A'.erase x).card), ← sum_const]
      exact sum_le_sum fun y hy => H.codeg_le x y (ne_of_mem_erase hy).symm
    refine h2.trans ?_
    calc _ = A'.card * (A'.card - 1) * (2 * m) := by ring
      _ ≤ 6 * (2 * m) := Nat.mul_le_mul_right _ (by interval_cases A'.card <;> omega)
      _ = _ := by ring
  have e3 : A'.card * (15 * m) ≤ 16 * ∑ p ∈ A',
      (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧ p ∈ tri a b D g).card := by
    rw [mul_sum, ← smul_eq_mul (a := A'.card), ← sum_const]
    exact sum_le_sum fun p hp => outer_deg H h32 h0 (hA'Z p hp)
  -- the slots
  have e4 : AJ.card * (57 * m) ≤ 64 * ∑ j ∈ AJ, (univ.filter fun g => (pt j ∈ tri a b D g ∧
        ∀ p ∈ tri a b D g, p ∈ Z → p = pt j) ∧ ∃ p ∈ tri a b D g, p ∉ Z ∧ p ∉ A').card := by
    rw [mul_sum, ← smul_eq_mul (a := AJ.card), ← sum_const]
    refine sum_le_sum fun j _ => ?_
    have k1 := slot_deg H h32 h0 (pt j)
    have k2 := H.meet_le (p := pt j) (Z := A') fun h => hA'Z _ h (hpt j)
    have k3 : (univ.filter fun g => pt j ∈ tri a b D g ∧
        ∀ p ∈ tri a b D g, p ∈ Z → p = pt j).card ≤
        (univ.filter fun g => (pt j ∈ tri a b D g ∧ ∀ p ∈ tri a b D g, p ∈ Z → p = pt j) ∧
          ∃ p ∈ tri a b D g, p ∉ Z ∧ p ∉ A').card +
        (univ.filter fun g => pt j ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ A').card := by
      refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
      obtain ⟨-, h5, h6⟩ := mem_filter.1 hg
      obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by rw [H.tri_card g]; omega : 1 < (tri a b D g).card)
        (pt j)
      by_cases h7 : q ∈ A'
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h5, q, hq, h7⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨h5, h6⟩, q, hq,
          fun h => hqp (h6 q hq h), h7⟩)
    have k4 := (Nat.mul_le_mul_right _ h128).trans (k2.trans (Nat.mul_le_mul_right _ h3))
    omega
  have h5 : (4 - A'.card) * (57 * m) ≤ AJ.card * (57 * m) := Nat.mul_le_mul_right _ (by omega)
  interval_cases A'.card <;> omega

/-- The triples that cross a cut, from below. -/
lemma cross_ge (hpt : ∀ j, pt j ∈ Z) (A : Finset ({p // p ∉ Z} ⊕ J)) (hA : Sum.inr j₀ ∉ A)
    (A' : Finset (G ⧸ D)) (hA' : ∀ p, p ∈ A' ↔ ∃ h : p ∉ Z, Sum.inl ⟨p, h⟩ ∈ A) (AJ : Finset J)
    (hAJ : ∀ j, j ∈ AJ ↔ Sum.inr j ∈ A) :
    cnt (fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ A') ∧ ∃ p ∈ tri a b D g, p ∉ A') +
      ∑ j ∈ AJ, cnt (fun g => (pt j ∈ tri a b D g ∧
        ∀ p ∈ tri a b D g, p ∈ Z → p = pt j) ∧ ∃ p ∈ tri a b D g, p ∉ Z ∧ p ∉ A') ≤
    cnt fun t => Sum.inr j₀ ∉ ttri a b Z j₀ pt t ∧
          (∃ x ∈ ttri a b Z j₀ pt t, x ∈ A) ∧ ∃ x ∈ ttri a b Z j₀ pt t, x ∉ A := by
  have h1 := card_TT (a := a) (b := b) (Z := Z) (j₀ := j₀) (pt := pt) fun k g =>
    Sum.inr j₀ ∉ (tri a b D g).image (ver Z (slot j₀ k)) ∧
    (∃ x ∈ (tri a b D g).image (ver Z (slot j₀ k)), x ∈ A) ∧
      ∃ x ∈ (tri a b D g).image (ver Z (slot j₀ k)), x ∉ A
  refine le_trans ?_ (le_of_eq h1.symm)
  have hv : ∀ (j : J) (p : G ⧸ D) (h : p ∉ Z), ver Z j p = Sum.inl ⟨p, h⟩ := fun j p h =>
    ver_inl.2 rfl
  refine Nat.add_le_add ?_ ?_
  · refine cnt_le fun g => ?_
    rintro ⟨h2, ⟨p, hp, hpA⟩, q, hq, hqA⟩
    refine ⟨h2, ?_, ⟨_, mem_image_of_mem _ hp, ?_⟩, ⟨_, mem_image_of_mem _ hq, ?_⟩⟩
    · intro h
      obtain ⟨u, hu, h⟩ := mem_image.1 h
      exact h2 u hu (ver_inr.1 h).1
    · obtain ⟨h, h'⟩ := (hA' p).1 hpA
      rw [hv _ p h]; exact h'
    · rw [hv _ q (h2 q hq)]; exact fun h => hqA ((hA' q).2 ⟨_, h⟩)
  · rw [Fintype.sum_sum_type]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset (subset_univ AJ))
    refine cnt_le fun g => ?_
    rintro ⟨⟨h2, h3⟩, q, hq, hqZ, hqA⟩
    refine ⟨⟨h2, h3⟩, ?_, ⟨_, mem_image_of_mem _ h2, ?_⟩, ⟨_, mem_image_of_mem _ hq, ?_⟩⟩
    · intro h
      obtain ⟨u, hu, h⟩ := mem_image.1 h
      have : j = j₀ := (ver_inr.1 h).2
      exact hA (this ▸ (hAJ j).1 hj)
    · rw [ver_inr.2 ⟨hpt j, rfl⟩]; exact (hAJ j).1 hj
    · rw [hv _ q hqZ]; exact fun h => hqA ((hA' q).2 ⟨_, h⟩)

/-- The cut condition. -/
lemma cutK_many (h128 : 128 ≤ (nbrs a D).ncard) (hpt : ∀ j, pt j ∈ Z)
    (h32 : 32 * Z.card ≤ (nbrs a D).ncard) (A : Finset ({p // p ∉ Z} ⊕ J)) (hA : Sum.inr j₀ ∉ A)
    (h4 : 4 ≤ A.card) (h4' : 4 ≤ (univ.filter fun x => x ∉ A ∧ x ≠ Sum.inr j₀).card) :
    25 * (3 * Nat.card D) ≤ 10 * cnt fun t => Sum.inr j₀ ∉ ttri a b Z j₀ pt t ∧
          (∃ x ∈ ttri a b Z j₀ pt t, x ∈ A) ∧ ∃ x ∈ ttri a b Z j₀ pt t, x ∉ A := by
  have h0 : 0 < (nbrs a D).ncard := by omega
  let out : Finset ({p // p ∉ Z} ⊕ J) → Finset (G ⧸ D) := fun A =>
    univ.filter fun p => ∃ h : p ∉ Z, Sum.inl ⟨p, h⟩ ∈ A
  have hout : ∀ A p, p ∈ out A ↔ ∃ h : p ∉ Z, Sum.inl ⟨p, h⟩ ∈ A := fun A p => by simp [out]
  have hsmall : ∀ A : Finset ({p // p ∉ Z} ⊕ J), Sum.inr j₀ ∉ A → 4 ≤ A.card → (out A).card ≤ 3 →
      25 * (3 * Nat.card D) ≤ 10 * cnt fun t => Sum.inr j₀ ∉ ttri a b Z j₀ pt t ∧
          (∃ x ∈ ttri a b Z j₀ pt t, x ∈ A) ∧ ∃ x ∈ ttri a b Z j₀ pt t, x ∉ A := by
    intro A hA h4 h3
    let AJ : Finset J := univ.filter fun j => Sum.inr j ∈ A
    have hAJ : ∀ j, j ∈ AJ ↔ Sum.inr j ∈ A := fun j => by simp [AJ]
    have h5 : A.card ≤ (out A).card + AJ.card := by
      refine (card_le_card (t := (out A).image (ver Z j₀) ∪ AJ.image Sum.inr) fun x hx => ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      rcases x with p | j
      · exact mem_union_left _ (mem_image.2 ⟨p.1, (hout _ _).2 ⟨p.2, hx⟩, ver_inl.2 rfl⟩)
      · exact mem_union_right _ (mem_image.2 ⟨j, (hAJ j).2 hx, rfl⟩)
    have h6 := cut_small H h128 hpt h32 (out A) (fun p hp => ((hout _ _).1 hp).1) AJ h3 (by omega)
    simp only [cnt_eq] at h6
    exact h6.trans (Nat.mul_le_mul_left _ (cross_ge H hpt A hA _ (hout A) AJ hAJ))
  by_cases h3 : (out A).card ≤ 3
  · exact hsmall A hA h4 h3
  set B := univ.filter fun x => x ∉ A ∧ x ≠ Sum.inr j₀ with hB
  by_cases h3' : (out B).card ≤ 3
  · refine (hsmall B (fun h => (mem_filter.1 h).2.2 rfl) h4' h3').trans
      (Nat.mul_le_mul_left _ (cnt_le fun t => ?_))
    rintro ⟨h5, ⟨x, hx, hxB⟩, y, hy, hyB⟩
    refine ⟨h5, ⟨y, hy, ?_⟩, x, hx, (mem_filter.1 hxB).2.1⟩
    by_contra h
    exact hyB (mem_filter.2 ⟨mem_univ _, h, fun e => h5 (e ▸ hy)⟩)
  · have h5 := cut25 H (Z := Z) h128 h32 (fun p hp => le_sixteenth h0 h32 (H.meet_le hp))
      (B := out A) (disjoint_left.2 fun p hp => ((hout _ _).1 hp).1) (by omega) (by
        refine le_trans (by omega : 4 ≤ (out B).card) (card_le_card fun p hp => ?_)
        obtain ⟨h, h'⟩ := (hout _ _).1 hp
        refine mem_filter.2 ⟨mem_univ _, fun h6 => ?_, h⟩
        exact (mem_filter.1 h').2.1 ((hout _ _).1 h6).2)
    simp only [cnt_eq] at h5
    exact h5.trans (Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans
      (cross_ge H hpt A hA _ (hout A) (univ.filter fun j => Sum.inr j ∈ A) fun j => by simp)))

variable (j₀) in
include hpt hd in
/-- The conditions of the abstract min-max theorem. -/
lemma sysE_many (hodd : Odd (Fintype.card ({p // p ∉ Z} ⊕ J))) :
    SysE (ttri a b Z j₀ pt) (Sum.inr j₀) (3 * Nat.card D + 3 * Nat.card D / 16) 32 := by
  obtain ⟨h128, hZ1, hJ1⟩ := (d128 hpt hd).resolve_right fun h => h.elim j₀
  have h0 : 0 < (nbrs a D).ncard := by omega
  have h32 : 32 * Z.card ≤ (nbrs a D).ncard := by omega
  have hm : 0 < 3 * Nat.card D := by have : 0 < Nat.card D := Nat.card_pos; omega
  have hN : Fintype.card (J ⊕ Bool) = Fintype.card J + 2 := by simp
  have hdeg : ∀ p : G ⧸ D, cnt (fun g => p ∈ tri a b D g) = 3 * Nat.card D := fun p => by
    rw [← H.deg_eq p, cnt_eq]
  have hout := fun (p : G ⧸ D) (hp : p ∉ Z) => outer_deg H h32 h0 hp
  have hslot := slot_deg H h32 h0
  have hcod : ∀ p q : G ⧸ D, p ≠ q → (nbrs a D).ncard *
      cnt (fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g) ≤ 2 * (3 * Nat.card D) := fun p q h => by
    have := H.codeg_le p q h
    rwa [Pts.cod, cnt_eq] at this
  simp only [cnt_eq] at hout hslot
  set m := 3 * Nat.card D with hmdef
  -- the slot triples at an outer point
  have hsl : ∀ p, p ∉ Z → 16 * ∑ k : J ⊕ Bool,
      cnt (fun g => Ok a b Z j₀ pt (some k) g ∧ p ∈ tri a b D g) ≤ m := by
    intro p hp
    refine le_sixteenth (k := Fintype.card J + 2) h0 (by omega) ?_
    rw [mul_sum, ← hN, ← card_univ, ← smul_eq_mul (a := (univ : Finset (J ⊕ Bool)).card),
      ← sum_const]
    exact sum_le_sum fun k _ => (Nat.mul_le_mul_left _ (cnt_le fun g hg => ⟨hg.2, hg.1.1⟩)).trans
      (hcod p (pt (slot j₀ (some k))) fun h => hp (h ▸ hpt _))
  -- the slot triples of a new vertex other than `j₀`
  have hnew : ∀ (j : J), j ≠ j₀ → ∀ Φ : G → Prop,
      cnt (fun t : TT a b Z j₀ pt => Φ t.1.2 ∧ t.1.1 ≠ none ∧ slot j₀ t.1.1 = j) =
      cnt fun g => (pt j ∈ tri a b D g ∧ ∀ p ∈ tri a b D g, p ∈ Z → p = pt j) ∧ Φ g := by
    intro j hj Φ
    have h0 : ∀ q : G → Prop, (∀ g, ¬ q g) → cnt q = 0 := fun q h => by
      have : IsEmpty {g // q g} := ⟨fun g => h _ g.2⟩
      exact Nat.card_of_isEmpty
    rw [card_TT (Φ := fun k g => Φ g ∧ k ≠ none ∧ slot j₀ k = j), sum_eq_single (Sum.inl j),
      h0 _ (by simp), zero_add]
    · simp [Ok, slot]
    · intro k _ hk
      refine h0 _ ?_
      rintro g ⟨-, -, -, h⟩
      rcases k with i | i
      · exact hk (congrArg _ h)
      · exact hj h.symm
    · simp
  have hmemr : ∀ (t : TT a b Z j₀ pt) (j : J), Sum.inr j ∈ ttri a b Z j₀ pt t ↔
      t.1.1 ≠ none ∧ slot j₀ t.1.1 = j := fun t j => inr_mem hpt
  have hinr : ∀ (j : J), j ≠ j₀ → cnt (fun t => Sum.inr j ∈ ttri a b Z j₀ pt t) =
      cnt fun g => pt j ∈ tri a b D g ∧ ∀ p ∈ tri a b D g, p ∈ Z → p = pt j := by
    intro j hj
    simp only [hmemr]
    have := hnew j hj fun _ => True
    simpa only [and_true, true_and] using this
  refine ⟨?_, by omega, le_rfl, hodd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- three vertices
    rintro ⟨⟨k, g⟩, h⟩
    rw [ttri, card_image_of_injOn, H.tri_card]
    have key : ∀ p ∈ tri a b D g, p ∈ Z → ∀ q ∈ tri a b D g, q ∈ Z → p = q := by
      intro p hp hpZ q hq hqZ
      cases k with
      | none => exact absurd hpZ (h p hp)
      | some k => exact (h.2 p hp hpZ).trans (h.2 q hq hqZ).symm
    intro p hp q hq hpq
    beta_reduce at hpq
    by_cases hpZ : p ∈ Z
    · have h1 : ver Z (slot j₀ k) p = Sum.inr (slot j₀ k) := ver_inr.2 ⟨hpZ, rfl⟩
      exact key p hp hpZ q hq (ver_inr.1 (hpq.symm.trans h1)).1
    · have h1 : ver Z (slot j₀ k) p = Sum.inl ⟨p, hpZ⟩ := ver_inl.2 rfl
      exact (ver_inl.1 (hpq.symm.trans h1)).symm
  · -- the weight at a vertex is at most one
    rintro (p | j) hx <;> simp only [cnt_eq]
    · simp only [inl_mem]
      rw [card_TT (Φ := fun _ g => p.1 ∈ tri a b D g)]
      have h1 := hsl p.1 p.2
      have h2 : cnt (fun g => Ok a b Z j₀ pt none g ∧ p.1 ∈ tri a b D g) ≤ m := by
        rw [← hdeg p.1]; exact cnt_le fun g hg => hg.2
      omega
    · rw [hinr j fun h => hx (by rw [h])]
      refine le_trans ?_ (Nat.le_add_right _ _)
      rw [← hdeg (pt j)]
      exact cnt_le fun g hg => hg.1
  · rintro (p | j) hx <;> simp only [cnt_eq]
    · simp only [inl_mem]
      rw [card_TT (Φ := fun _ g => p.1 ∈ tri a b D g)]
      have h2 := hout p.1 p.2
      simp only [Ok]
      omega
    · rw [hinr j fun h => hx (by rw [h])]
      have := hslot (pt j)
      omega
  · -- the weight that avoids the special vertex
    rintro (p | j) hx <;> simp only [cnt_eq]
    · have h2 := hout p.1 p.2
      have h3 : cnt (fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧ p.1 ∈ tri a b D g) ≤
          cnt fun t => Sum.inl p ∈ ttri a b Z j₀ pt t ∧ Sum.inr j₀ ∉ ttri a b Z j₀ pt t := by
        simp only [inl_mem, hmemr]
        rw [card_TT (Φ := fun k g => p.1 ∈ tri a b D g ∧ ¬ (k ≠ none ∧ slot j₀ k = j₀))]
        exact le_trans (cnt_le fun g hg => ⟨hg.1, hg.2, by simp⟩) (Nat.le_add_right _ _)
      omega
    · have hj : j ≠ j₀ := fun h => hx (by rw [h])
      have h2 := hslot (pt j)
      have h3 : cnt (fun t => Sum.inr j ∈ ttri a b Z j₀ pt t) ≤
          cnt (fun t => Sum.inr j ∈ ttri a b Z j₀ pt t ∧ Sum.inr j₀ ∉ ttri a b Z j₀ pt t) :=
        cnt_le fun t h => ⟨h, fun h' => hj
          (((hmemr t j).1 h).2.symm.trans ((hmemr t j₀).1 h').2)⟩
      rw [hinr j hj] at h3
      omega
  · -- two vertices
    have hpj : ∀ (p : {p // p ∉ Z}) (j : J), j ≠ j₀ → 32 * cnt (fun t =>
        Sum.inl p ∈ ttri a b Z j₀ pt t ∧ Sum.inr j ∈ ttri a b Z j₀ pt t) ≤ 2 * (m + m / 16) := by
      intro p j hj
      simp only [inl_mem, hmemr]
      rw [hnew j hj fun g => p.1 ∈ tri a b D g]
      have h3 := hcod p.1 (pt j) fun h => p.2 (h ▸ hpt _)
      have h4 : cnt (fun g => (pt j ∈ tri a b D g ∧
          ∀ p ∈ tri a b D g, p ∈ Z → p = pt j) ∧ p.1 ∈ tri a b D g) ≤
          cnt (fun g => p.1 ∈ tri a b D g ∧ pt j ∈ tri a b D g) := cnt_le fun g hg =>
        ⟨hg.2, hg.1.1⟩
      have h5 := le_sixteenth (k := 1) h0 (by omega) (by rw [one_mul]; exact h3)
      omega
    rintro (p | i) (q | j) hx hy hxy <;> simp only [cnt_eq]
    · simp only [inl_mem]
      rw [card_TT (Φ := fun _ g => p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g)]
      have h1 := hcod p.1 q.1 fun h => hxy (by rw [Subtype.ext h])
      set C := cnt fun g => p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g
      have h2 : ∀ k, cnt (fun g => Ok a b Z j₀ pt k g ∧
          p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g) ≤ C := fun k => cnt_le fun g hg => hg.2
      have h3 := sum_le_sum fun (k : J ⊕ Bool) (_ : k ∈ univ) => h2 (some k)
      rw [sum_const, card_univ, hN, smul_eq_mul] at h3
      have h4 := h2 none
      have h5 : 16 * ((Fintype.card J + 3) * C) ≤ m := by
        refine le_sixteenth (k := Fintype.card J + 3) h0 (by omega) ?_
        calc _ = (Fintype.card J + 3) * ((nbrs a D).ncard * C) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      have h6 : (Fintype.card J + 3) * C = C + (Fintype.card J + 2) * C := by ring
      omega
    · exact hpj p j fun h => hy (by rw [h])
    · have := hpj q i fun h => hx (by rw [h])
      simp only [and_comm (a := Sum.inr i ∈ _)]
      exact this
    · have : IsEmpty {t // Sum.inr i ∈ ttri a b Z j₀ pt t ∧ Sum.inr j ∈ ttri a b Z j₀ pt t} :=
        ⟨fun t => hxy (congrArg Sum.inr
          (((hmemr t.1 i).1 t.2.1).2.symm.trans ((hmemr t.1 j).1 t.2.2).2))⟩
      rw [cnt, Nat.card_of_isEmpty]; exact Nat.zero_le _
  · -- cuts
    intro A hA h4 h4'
    have := cutK_many H (pt := pt) h128 hpt h32 A hA h4 (by convert h4')
    simp only [cnt_eq]
    omega
  · -- the special vertex
    simp only [cnt_eq, hmemr]
    rw [card_TT (Φ := fun k _ => k ≠ none ∧ slot j₀ k = j₀), Fintype.sum_sum_type,
      Fintype.sum_bool]
    have h1 := hslot (pt j₀)
    have h2 := single_le_sum (f := fun j => cnt fun g => Ok a b Z j₀ pt (some (Sum.inl j)) g ∧
      (some (Sum.inl j : J ⊕ Bool) ≠ none ∧ slot j₀ (some (Sum.inl j)) = j₀))
      (fun _ _ => Nat.zero_le _) (mem_univ j₀)
    simp only [Ok, slot, ne_eq, reduceCtorEq, not_false_iff, true_and, and_true] at h2 ⊢
    omega

variable (j₀) in
include hpt hd in
/-- **Part C.** Let the number of vertices (points outside `Z` and elements of `J`) be odd and
`32 (|Z| + |J| + 2) ≤ d`. There are outer triples `O`, and triples `L` that join a new vertex `j` to
two outer points by a triple whose only point in `Z` is `pt j`, that together form a tree on all
vertices. -/
theorem exists_tree (hodd : Odd (Fintype.card ({p // p ∉ Z} ⊕ J))) :
    ∃ (O : Finset G) (L : Finset (J × G)),
      (∀ g ∈ O, ∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∀ t ∈ L, pt t.1 ∈ tri a b D t.2 ∧ ∀ p ∈ tri a b D t.2, p ∈ Z → p = pt t.1) ∧
      2 * (O.card + L.card) + 1 ≤ Fintype.card ({p // p ∉ Z} ⊕ J) ∧
      ∀ R : Setoid ({p // p ∉ Z} ⊕ J),
        (∀ g ∈ O, ∀ p ∈ tri a b D g, ∀ q ∈ tri a b D g, R (ver Z j₀ p) (ver Z j₀ q)) →
        (∀ t ∈ L, ∀ p ∈ tri a b D t.2, ∀ q ∈ tri a b D t.2, R (ver Z t.1 p) (ver Z t.1 q)) →
        ∀ x y, R x y := by
  obtain ⟨S, hS, hcard⟩ := (sysE_many (j₀ := j₀) H hpt hd hodd).exists_forest
  let O : Finset G := (S.filter fun t => t.1.1 = none).image fun t => t.1.2
  let L : Finset (J × G) := (S.filter fun t => ¬ t.1.1 = none).image fun t => (slot j₀ t.1.1, t.1.2)
  refine ⟨O, L, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨⟨k, g⟩, h⟩, ht, rfl⟩ := mem_image.1 hg
    obtain rfl : k = none := (mem_filter.1 ht).2
    exact h
  · intro t ht
    obtain ⟨⟨⟨k, g⟩, h⟩, ht', rfl⟩ := mem_image.1 ht
    have hk : ¬ k = none := (mem_filter.1 ht').2
    cases k with
    | none => exact absurd rfl hk
    | some k => exact h
  · have h1 : O.card ≤ _ := card_image_le
    have h2 : L.card ≤ _ := card_image_le
    have h3 := card_filter_add_card_filter_not (s := S) (fun t => t.1.1 = none)
    omega
  · intro R hO hL
    have h1 : classes (joinS (ttri a b Z j₀ pt) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (ttri a b Z j₀ pt) (S : Set _) ≤ R := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, ht, hx, hy⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      by_cases hk : t.1.1 = none
      · have := hO t.1.2 (mem_image.2 ⟨t, mem_filter.2 ⟨ht, hk⟩, rfl⟩) p hp q hq
        rw [hk]; exact this
      · exact hL _ (mem_image.2 ⟨t, mem_filter.2 ⟨ht, hk⟩, rfl⟩) p hp q hq
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))

end

end CoreLoop
