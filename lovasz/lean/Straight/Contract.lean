import Straight.Cut
import HardCase.TheoremL
import HardCase.EvenCriterion

/-! A spanning tree of hexagons after a set `B` of points is merged to one point (`STRAIGHT.md`,
section 6). The count is that of `HardCase/EvenCriterion.lean`, for a system with one vertex of any
degree. -/

namespace Straight

universe u

open Finset HardCase
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ} {Γ : Type*}
  [Group Γ] [MulAction Γ Q] {B : Finset Q}

/-- The hexagon of `x` has at most one point in `B`. -/
def KeptB (Z : Hexes E) (pt : E → Q) (B : Finset Q) (x : E) : Prop :=
  ((tri Z pt x).filter fun p => p ∈ B).card ≤ 1

/-- The points of such a hexagon after `B` is merged to one point. -/
noncomputable def ctriB (Z : Hexes E) (pt : E → Q) (B : Finset Q)
    (t : {x : E // KeptB Z pt B x}) : Finset (Option {p // p ∉ B}) :=
  (tri Z pt t.1).image (proj B)

lemma mem_ctriB {t : {x : E // KeptB Z pt B x}} {q : {p // p ∉ B}} :
    some q ∈ ctriB Z pt B t ↔ q.1 ∈ tri Z pt t.1 := by
  simp only [ctriB, mem_image, proj_some]
  exact ⟨fun ⟨p, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

lemma none_ctriB {t : {x : E // KeptB Z pt B x}} :
    none ∈ ctriB Z pt B t ↔ ∃ p ∈ tri Z pt t.1, p ∈ B := by
  simp only [ctriB, mem_image, proj_none]

lemma kept_of {x : E} {q : Q} (h : ∀ p ∈ tri Z pt x, p ∉ B.erase q) : KeptB Z pt B x := by
  have key : ∀ p ∈ (tri Z pt x).filter (fun p => p ∈ B), p = q := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    by_contra h3; exact h p h1 (mem_erase.2 ⟨h3, h2⟩)
  exact card_le_one.2 fun p hp p' hp' => (key p hp).trans (key p' hp').symm

lemma kept_of_none {x : E} (h : ¬ ∃ p ∈ tri Z pt x, p ∈ B) : KeptB Z pt B x := by
  unfold KeptB
  rw [filter_eq_empty_iff.2 fun p hp hpB => h ⟨p, hp, hpB⟩]
  exact Nat.zero_le _

lemma cardK {R : E → Prop} [DecidablePred R]
    [DecidablePred fun t : {x : E // KeptB Z pt B x} => R t.1] (h : ∀ x, R x → KeptB Z pt B x) :
    (univ.filter fun t : {x : E // KeptB Z pt B x} => R t.1).card = (univ.filter R).card := by
  refine card_bij (fun t _ => t.1) (fun t ht => by simpa using ht)
    (fun _ _ _ _ h => Subtype.ext h) (fun g hg => ?_)
  have := (mem_filter.1 hg).2
  exact ⟨⟨g, h g this⟩, by simpa using this, rfl⟩

lemma cardK_le {R : E → Prop} [DecidablePred R]
    [DecidablePred fun t : {x : E // KeptB Z pt B x} => R t.1] :
    (univ.filter fun t : {x : E // KeptB Z pt B x} => R t.1).card ≤ (univ.filter R).card :=
  card_le_card_of_injOn (fun t => t.1) (fun t ht => by simpa using ht)
    fun _ _ _ _ h => Subtype.ext h

/-- The hexagons without a point in `B` that meet `A` and its complement. -/
noncomputable def cutB (Z : Hexes E) (pt : E → Q) (B A : Finset Q) : ℕ :=
  (univ.filter fun x => (¬ ∃ p ∈ tri Z pt x, p ∈ B) ∧ (∃ p ∈ tri Z pt x, p ∈ A) ∧
    ∃ p ∈ tri Z pt x, p ∉ A).card

namespace PS
variable (H : PS Z pt n)
include H

/-- The hexagons at `q` with another point in `B`. -/
lemma meet_le (q : Q) : (univ.filter fun x => q ∈ tri Z pt x ∧
    ∃ p ∈ tri Z pt x, p ∈ B.erase q).card ≤ 6 * (B.erase q).card := by
  have h1 : (univ.filter fun x => q ∈ tri Z pt x ∧ ∃ p ∈ tri Z pt x, p ∈ B.erase q) ⊆
      (B.erase q).biUnion fun p => univ.filter fun x => q ∈ tri Z pt x ∧ p ∈ tri Z pt x := by
    intro x hx
    obtain ⟨-, h1, p, h2, h3⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨p, h3, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp => H.cod_le (ne_of_mem_erase hp).symm

/-- The hexagons at a point `q` outside `B` with two points in `B`. -/
lemma blocked_le {q : Q} (hq : q ∉ B) :
    (univ.filter fun x => q ∈ tri Z pt x ∧ ¬ KeptB Z pt B x).card ≤ 3 * B.card := by
  have h1 : 2 * (univ.filter fun x => q ∈ tri Z pt x ∧ ¬ KeptB Z pt B x).card ≤
      ∑ p ∈ B, cod Z pt q p := by
    simp only [cod, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · obtain ⟨h2, h3⟩ := h
      have h4 : 2 ≤ ((tri Z pt x).filter fun p => p ∈ B).card := by unfold KeptB at h3; omega
      have h5 : ((tri Z pt x).filter fun p => p ∈ B) =
          B.filter fun p => q ∈ tri Z pt x ∧ p ∈ tri Z pt x := by
        ext p; simp only [mem_filter, h2, true_and]; exact and_comm
      rw [h5, card_filter] at h4
      simpa using h4
    · simp
  have h2 : ∑ p ∈ B, cod Z pt q p ≤ B.card * 6 := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => H.cod_le fun h => hq (h ▸ hp)
  omega

/-- The hexagons at `q` without another point in `B`. -/
lemma free_at (q : Q) : 6 * n ≤ (univ.filter fun x => q ∈ tri Z pt x ∧
    ¬ ∃ p ∈ tri Z pt x, p ∈ B.erase q).card + 6 * (B.erase q).card := by
  have h1 := H.meet_le (B := B) q
  have h2 := H.deg_eq q
  rw [← card_filter_add_card_filter_not (fun x => ∃ p ∈ tri Z pt x, p ∈ B.erase q), filter_filter,
    filter_filter] at h2
  omega

/-- Few hexagons at a small set meet `B`. -/
lemma cut_small {A : Finset Q} (hA : Disjoint A B) :
    cut Z pt A ≤ cutB Z pt B A + A.card * (6 * B.card) := by
  have h1 : (univ.filter fun x => (∃ p ∈ tri Z pt x, p ∈ A) ∧ ∃ p ∈ tri Z pt x, p ∉ A) ⊆
      (univ.filter fun x => (¬ ∃ p ∈ tri Z pt x, p ∈ B) ∧ (∃ p ∈ tri Z pt x, p ∈ A) ∧
        ∃ p ∈ tri Z pt x, p ∉ A) ∪
      A.biUnion fun q => univ.filter fun x => q ∈ tri Z pt x ∧ ∃ p ∈ tri Z pt x, p ∈ B.erase q := by
    intro x hx
    obtain ⟨-, ⟨q, hq, hqA⟩, h2⟩ := mem_filter.1 hx
    by_cases h3 : ∃ p ∈ tri Z pt x, p ∈ B
    · obtain ⟨p, hp, hpB⟩ := h3
      refine mem_union_right _ (mem_biUnion.2 ⟨q, hqA, mem_filter.2 ⟨mem_univ _, hq, p, hp,
        mem_erase.2 ⟨?_, hpB⟩⟩⟩)
      rintro rfl; exact disjoint_left.1 hA hqA hpB
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, ⟨q, hq, hqA⟩, h2⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  rw [← smul_eq_mul (a := A.card), ← sum_const]
  exact sum_le_sum fun q hq => (H.meet_le q).trans
    (Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _)))

/-- At most `n |B|` hexagons meet `B`. -/
lemma cut_large (A : Finset Q) : cut Z pt A ≤ cutB Z pt B A + B.card * (6 * n) := by
  have h1 : (univ.filter fun x => (∃ p ∈ tri Z pt x, p ∈ A) ∧ ∃ p ∈ tri Z pt x, p ∉ A) ⊆
      (univ.filter fun x => (¬ ∃ p ∈ tri Z pt x, p ∈ B) ∧ (∃ p ∈ tri Z pt x, p ∈ A) ∧
        ∃ p ∈ tri Z pt x, p ∉ A) ∪ B.biUnion fun q => univ.filter fun x => q ∈ tri Z pt x := by
    intro x hx
    obtain ⟨-, h2⟩ := mem_filter.1 hx
    by_cases h3 : ∃ p ∈ tri Z pt x, p ∈ B
    · obtain ⟨p, hp, hpB⟩ := h3
      exact mem_union_right _ (mem_biUnion.2 ⟨p, hpB, mem_filter.2 ⟨mem_univ _, hp⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3, h2⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans ?_) _))
  rw [← smul_eq_mul (a := B.card), ← sum_const]
  exact sum_le_sum fun q _ => (H.deg_eq q).le

lemma cutB_small {A : Finset Q} (hA : Disjoint A B) (hn : 4 * B.card ≤ n) (h16 : 16 ≤ n)
    (h4 : 4 ≤ A.card) (h3 : 3 * A.card ≤ 2 * n) : 23 * (6 * n) ≤ 10 * cutB Z pt B A := by
  have h1 := H.cut_ge A
  have h2 := H.cut_small hA
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A.card by omega)
  rw [hi] at h1 h2 h3 h4
  rw [Nat.add_sub_cancel_left] at h1
  have h5 : (1 + i) * (6 * B.card) * 2 ≤ (1 + i) * (3 * n) := by
    have := Nat.mul_le_mul_left (3 * (1 + i)) hn
    calc _ = 3 * (1 + i) * (4 * B.card) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  zify at h1 h2 h3 h4 h5 h16 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h3)]

variable (S : Symm Z pt (fun _ => True) n Γ)
include S

/-- The cuts of the hexagons that do not meet `B`. -/
lemma cutB_ge {A : Finset Q} (hA : Disjoint A B) (hn : 4 * B.card ≤ n) (h16 : 16 ≤ n)
    (h4 : 4 ≤ A.card) (h4' : 4 ≤ (A ∪ B)ᶜ.card) : 23 * (6 * n) ≤ 10 * cutB Z pt B A := by
  by_cases h3 : 3 * A.card ≤ 2 * n
  · exact H.cutB_small hA hn h16 h4 h3
  by_cases h3' : 3 * (A ∪ B)ᶜ.card ≤ 2 * n
  · have h5 := H.cutB_small (A := (A ∪ B)ᶜ) (B := B)
      (disjoint_left.2 fun p hp hpB => (mem_compl.1 hp) (mem_union_right _ hpB)) hn h16 h4' h3'
    have e : cutB Z pt B A = cutB Z pt B (A ∪ B)ᶜ := by
      unfold cutB
      congr 1; ext x
      rw [mem_filter, mem_filter]
      refine and_congr_right fun _ => and_congr_right fun h6 => ?_
      have h7 : ∀ p ∈ tri Z pt x, p ∈ (A ∪ B)ᶜ ↔ p ∉ A := fun p hp => by
        rw [mem_compl, mem_union, not_or]
        exact and_iff_left fun hpB => h6 ⟨p, hp, hpB⟩
      constructor
      · rintro ⟨⟨p, hp, hpA⟩, q, hq, hqA⟩
        exact ⟨⟨q, hq, (h7 q hq).2 hqA⟩, p, hp, fun h => (h7 p hp).1 h hpA⟩
      · rintro ⟨⟨q, hq, hqA⟩, p, hp, h8⟩
        exact ⟨⟨p, hp, by by_contra h9; exact h8 ((h7 p hp).2 h9)⟩, q, hq, (h7 q hq).1 hqA⟩
    rw [e]; exact h5
  · have h5 := H.cut_ninth S (by omega) A (by omega) (by
      have : (A ∪ B)ᶜ.card ≤ Aᶜ.card := card_le_card (compl_subset_compl.2 subset_union_left)
      omega)
    have h6 := H.cut_large (B := B) A
    have h7 : B.card * (6 * n) * 4 ≤ n * (6 * n) := by
      calc _ = 4 * B.card * (6 * n) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hn
    have h8 : 16 * n ≤ n * n := Nat.mul_le_mul_right _ h16
    have h9 : 6 * (4 * n * n) = 24 * (n * n) := by ring
    have h10 : n * (6 * n) = 6 * (n * n) := by ring
    omega

/-- The system of hexagons after `B` is merged to one point. -/
lemma toSysE (h4 : 4 ≤ B.card) (hn : 4 * B.card ≤ n)
    (hodd : Odd (Fintype.card (Option {p // p ∉ B}))) :
    SysE (ctriB Z pt B) none (6 * n) (2 * n) := by
  have hB0 : B.Nonempty := card_pos.1 (by omega)
  have h16 : 16 ≤ n := by omega
  have her : ∀ {q}, q ∉ B → B.erase q = B := fun h => erase_eq_of_notMem h
  refine ⟨fun t => ?_, by omega, by omega, hodd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ctriB, card_image_of_injOn, H.tri_card]
    intro p hp q hq h
    by_contra hne
    refine hne ((proj_inj h).resolve_right fun ⟨hp', hq'⟩ => ?_)
    have : 1 < ((tri Z pt t.1).filter fun p => p ∈ B).card :=
      one_lt_card.2 ⟨p, mem_filter.2 ⟨hp, hp'⟩, q, mem_filter.2 ⟨hq, hq'⟩, hne⟩
    exact absurd t.2 (by unfold KeptB; omega)
  · intro x hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctriB]
    rw [← H.deg_eq q.1]
    exact cardK_le (R := fun x => q.1 ∈ tri Z pt x)
  · intro x hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctriB]
    have h1 := H.blocked_le q.2
    have h2 := H.deg_eq q.1
    rw [← card_filter_add_card_filter_not (fun x => KeptB Z pt B x), filter_filter, filter_filter,
      ← cardK (B := B) (R := fun x => q.1 ∈ tri Z pt x ∧ KeptB Z pt B x) fun x h => h.2] at h2
    have h3 : (univ.filter fun t : {x : E // KeptB Z pt B x} => q.1 ∈ tri Z pt t.1 ∧
        KeptB Z pt B t.1).card ≤
        (univ.filter fun t : {x : E // KeptB Z pt B x} => q.1 ∈ tri Z pt t.1).card :=
      card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩
    omega
  · intro x hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctriB, none_ctriB]
    have h1 := H.free_at (B := B) q.1
    rw [her q.2] at h1
    rw [cardK (B := B) (R := fun x => q.1 ∈ tri Z pt x ∧ ¬ ∃ p ∈ tri Z pt x, p ∈ B)
      fun x h => kept_of_none h.2]
    omega
  · intro x y hx hy hxy
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [mem_ctriB]
    have h1 := cardK_le (Z := Z) (pt := pt) (B := B) (R := fun x => p.1 ∈ tri Z pt x ∧ q.1 ∈ tri Z pt x)
    have h2 : (univ.filter fun x => p.1 ∈ tri Z pt x ∧ q.1 ∈ tri Z pt x).card ≤ 6 :=
      H.cod_le fun h => hxy (by rw [Subtype.ext h])
    have h3 := Nat.mul_le_mul_left (2 * n) (h1.trans h2)
    refine h3.trans (le_of_eq (by ring))
  · intro A hA h1 h2
    set A' := univ.filter fun p => proj B p ∈ A with hA'
    have m1 : ∀ p, p ∈ A' ↔ proj B p ∈ A := fun p => by simp [A']
    have hd : Disjoint A' B := disjoint_left.2 fun p hp hpB => hA (by
      rw [← proj_none.2 hpB]; exact (m1 p).1 hp)
    have c1 : A.card ≤ A'.card := by
      refine (card_le_card (t := A'.image (proj B)) fun x hx => ?_).trans card_image_le
      obtain ⟨p, rfl⟩ := proj_surj hB0 x
      exact mem_image_of_mem _ ((m1 p).2 hx)
    have c2 : (univ.filter fun x => x ∉ A ∧ x ≠ none).card ≤ (A' ∪ B)ᶜ.card := by
      refine (card_le_card (t := (A' ∪ B)ᶜ.image (proj B)) fun x hx => ?_).trans card_image_le
      obtain ⟨p, rfl⟩ := proj_surj hB0 x
      obtain ⟨-, h3, h4⟩ := mf.1 hx
      refine mem_image_of_mem _ (mem_compl.2 fun h5 => ?_)
      rcases mem_union.1 h5 with h5 | h5
      exacts [h3 ((m1 p).1 h5), h4 (proj_none.2 h5)]
    refine (H.cutB_ge S hd hn h16 (h1.trans c1) ((by convert h2 : 4 ≤ _).trans c2)).trans
      (Nat.mul_le_mul_left _ ?_)
    rw [cutB, ← cardK (B := B) (R := fun x => (¬ ∃ p ∈ tri Z pt x, p ∈ B) ∧
      (∃ p ∈ tri Z pt x, p ∈ A') ∧ ∃ p ∈ tri Z pt x, p ∉ A') fun x h => kept_of_none h.1]
    refine card_le_card fun t ht => ?_
    obtain ⟨-, h5, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 ht
    exact mf.2 ⟨mem_univ _, fun h => h5 (none_ctriB.1 h), ⟨proj _ p, mem_image_of_mem _ hp, (m1 p).1 hpA⟩,
      proj _ q, mem_image_of_mem _ hq, fun h => hqA ((m1 q).2 h)⟩
  · let F : Q → Finset E := fun q => univ.filter fun x => q ∈ tri Z pt x ∧
      ¬ ∃ p ∈ tri Z pt x, p ∈ B.erase q
    have h1 : (B.biUnion F).card = ∑ q ∈ B, (F q).card := by
      refine card_biUnion fun p hp q hq hpq => disjoint_left.2 fun g hg hg' => ?_
      exact (mem_filter.1 hg').2.2 ⟨p, (mem_filter.1 hg).2.1, mem_erase.2 ⟨hpq, hp⟩⟩
    have h2 : B.card * (6 * n) ≤ (B.biUnion F).card + B.card * (6 * B.card) := by
      rw [h1, ← smul_eq_mul (a := B.card), ← sum_const, ← smul_eq_mul (a := B.card), ← sum_const,
        ← sum_add_distrib]
      refine sum_le_sum fun q _ => (H.free_at (B := B) q).trans (Nat.add_le_add_left ?_ _)
      exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
    have h3 : (B.biUnion F).card ≤
        (univ.filter fun t : {x : E // KeptB Z pt B x} => none ∈ ctriB Z pt B t).card := by
      simp only [none_ctriB]
      have h5 : ∀ x ∈ B.biUnion F, KeptB Z pt B x ∧ ∃ p ∈ tri Z pt x, p ∈ B := fun x hx => by
        obtain ⟨q, hq, hx⟩ := mem_biUnion.1 hx
        obtain ⟨-, h6, h7⟩ := mem_filter.1 hx
        exact ⟨kept_of (q := q) fun p hp hpB => h7 ⟨p, hp, hpB⟩, q, h6, hq⟩
      refine (card_le_card (t := univ.filter fun x => KeptB Z pt B x ∧ ∃ p ∈ tri Z pt x, p ∈ B)
        fun x hx => mem_filter.2 ⟨mem_univ _, h5 x hx⟩).trans ?_
      rw [← cardK (B := B) (R := fun x => KeptB Z pt B x ∧ ∃ p ∈ tri Z pt x, p ∈ B) fun x h => h.1]
      exact card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩
    have h5 : 5 * (6 * n) ≤ 2 * (B.biUnion F).card := by
      zify at h2 h4 hn h16 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 hn)]
    refine h5.trans (Nat.mul_le_mul_left _ ?_)
    convert h3

/-- **A tree of hexagons after a set `B` of points is merged to one.** Every point is on `n ≥ 4 |B|`
hexagons, two points are on at most one, and there are symmetries. If an odd number of points is left,
there are hexagons with at most one point in `B` that form a spanning tree. -/
theorem exists_tree_contract (h4 : 4 ≤ B.card) (hn : 4 * B.card ≤ n)
    (hodd : Odd (Fintype.card (Option {p // p ∉ B}))) :
    ∃ T : Finset {x : E // KeptB Z pt B x}, IsForest (ctriB Z pt B) T ∧
      2 * T.card + 1 = Fintype.card (Option {p // p ∉ B}) :=
  (H.toSysE S h4 hn hodd).exists_forest

end PS

end Straight
