import FaceCycles.Umbrella

/-! The parts and blocks of a failure, and the charges, for Theorem C' of `lovasz/FACE_CYCLES.md`. -/

namespace FaceCycles

open Finset HardCase
open Classical

/-- A normal form of the parity formula, without its count: a partition of the points with the set `S` in one part `o`, and blocks of
parts. -/
structure Bad {V : Type*} [Fintype V] {d : ℕ} (U : Umb V d) (S : Finset V) (P : Type*) [Fintype P] where
  π : V → P
  o : P
  surj : Function.Surjective π
  hS : ∀ s ∈ S, π s = o
  𝓑 : Finset (Finset P)
  cover : ∀ {x y z}, U.L x y z → π x ≠ π y → ∃ B ∈ 𝓑, π x ∈ B ∧ π y ∈ B ∧ π z ∈ B
  inter : ∀ {B C}, B ∈ 𝓑 → C ∈ 𝓑 → ∀ {X Y}, X ≠ Y → X ∈ B → Y ∈ B → X ∈ C → Y ∈ C → B = C

namespace Bad
variable {V : Type*} [Fintype V] {d : ℕ} {U : Umb V d} {S : Finset V} {P : Type*} [Fintype P] (N : Bad U S P)
open Umb

/-- the count: `e = 4` for a failure when `S` is merged to one point -/
def Cnt (e : ℕ) : Prop := Fintype.card V + e + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card P + S.card

/-- the size of a part -/
noncomputable def sz (X : P) : ℕ := (univ.filter fun v => N.π v = X).card

/-- `v` is a part of its own -/
def Sg (v : V) : Prop := N.sz (N.π v) = 1

variable {N}
lemma sg_eq {v w : V} (h : N.Sg w) (e : N.π v = N.π w) : v = w :=
  card_le_one.1 (le_of_eq h) v (by simp [e]) w (by simp)

lemma not_sg {v w : V} (h : v ≠ w) (e : N.π v = N.π w) : ¬ N.Sg w := fun h' => h (sg_eq h' e)

variable (N) in
/-- the single points of a block that lie on a triple with three parts in the block -/
noncomputable def act (B : Finset P) : Finset V := univ.filter fun w => N.Sg w ∧ ∃ y z, U.L w y z ∧
  N.π w ∈ B ∧ N.π y ∈ B ∧ N.π z ∈ B ∧ N.π y ≠ N.π z

lemma mem_act {B : Finset P} {w : V} : w ∈ N.act B ↔ N.Sg w ∧ ∃ y z, U.L w y z ∧
  N.π w ∈ B ∧ N.π y ∈ B ∧ N.π z ∈ B ∧ N.π y ≠ N.π z := by simp [act]

lemma act_sg {B : Finset P} {w : V} (h : w ∈ N.act B) : N.Sg w := (mem_act.1 h).1
lemma act_B {B : Finset P} {w : V} (h : w ∈ N.act B) : N.π w ∈ B := by
  obtain ⟨-, y, z, -, h, -⟩ := mem_act.1 h; exact h

lemma third {B : Finset P} (hB : B ∈ N.𝓑) {x y z : V} (h : U.L x y z) (hne : N.π x ≠ N.π y) (h1 : N.π x ∈ B)
    (h2 : N.π y ∈ B) : N.π z ∈ B := by
  obtain ⟨C, hC, a1, a2, a3⟩ := N.cover h hne
  exact N.inter hB hC hne h1 h2 a1 a2 ▸ a3

/-- the umbrella of a single point stays in a block -/
lemma stay {B : Finset P} (hB : B ∈ N.𝓑) {w y : V} (hw : N.Sg w) (hy : y ∈ U.nb w) (h1 : N.π w ∈ B)
    (h2 : N.π y ∈ B) {y' : V} (hy' : y' ∈ U.um w (U.u w y)) : N.π y' ∈ B := by
  have := um_conn (U := U) (univ.filter fun v => N.π v ∈ B) (mem_um.2 ⟨hy, rfl⟩) (by simpa using h2)
    (fun y _ z hl h => by
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      exact third hB hl (fun e => U.ne hl (sg_eq hw e.symm).symm) h1 h) hy'
  simpa using this

variable (N) in
/-- the number of blocks in which `w` is active -/
noncomputable def β (w : V) : ℕ := (N.𝓑.filter fun B => w ∈ N.act B).card

lemma beta_one {w : V} (h : N.β w = 1) {B C : Finset P} (hB : B ∈ N.𝓑) (hC : C ∈ N.𝓑) (h1 : w ∈ N.act B)
    (h2 : w ∈ N.act C) : B = C :=
  card_le_one.1 (le_of_eq h) _ (mem_filter.2 ⟨hB, h1⟩) _ (mem_filter.2 ⟨hC, h2⟩)

lemma beta_pos {w : V} {B : Finset P} (hB : B ∈ N.𝓑) (h : w ∈ N.act B) : 0 < N.β w :=
  card_pos.2 ⟨B, mem_filter.2 ⟨hB, h⟩⟩

lemma beta_le (w : V) : N.β w ≤ 2 := by
  have : ∀ B ∈ N.𝓑.filter fun B => w ∈ N.act B, ∃ y ∈ U.nb w, N.π y ∈ B := fun B hB => by
    obtain ⟨-, y, z, h, -, h2, -⟩ := mem_act.1 (mem_filter.1 hB).2
    exact ⟨y, nb_left h, h2⟩
  have : Nonempty V := ⟨w⟩
  choose! f hf hf' using ‹∀ B ∈ _, ∃ y ∈ U.nb w, N.π y ∈ B›
  refine (card_le_card_of_injOn (fun B => U.u w (f B)) (t := univ) (fun _ _ => mem_univ _) ?_).trans (by simp)
  intro B hB C hC e
  have hB := mem_coe.1 hB
  have hC := mem_coe.1 hC
  obtain ⟨b1, b2⟩ := mem_filter.1 hB
  obtain ⟨c1, c2⟩ := mem_filter.1 hC
  have := stay c1 (act_sg c2) (hf C hC) (act_B c2) (hf' C hC) (mem_um.2 ⟨hf B hB, e⟩)
  exact N.inter b1 c1 (fun h => nb_ne (hf B hB) (sg_eq (act_sg b2) h.symm).symm) (act_B b2) (hf' B hB) (act_B c2) this

variable (N) in
/-- the umbrella of `y` at `w` lies in one part -/
def Flat (w y : V) : Prop := ∀ y' ∈ U.um w (U.u w y), N.π y' = N.π y

lemma act_of {w y : V} (hw : N.Sg w) (hy : y ∈ U.nb w) (h : ¬ N.Flat w y) : ∃ B ∈ N.𝓑, w ∈ N.act B ∧ N.π y ∈ B := by
  have : ∃ y' z, U.L w y' z ∧ y' ∈ U.um w (U.u w y) ∧ N.π y' = N.π y ∧ N.π z ≠ N.π y := by
    by_contra hn
    push Not at hn
    refine h fun y' hy' => ?_
    have := um_conn (U := U) (univ.filter fun v => N.π v = N.π y) (mem_um.2 ⟨hy, rfl⟩) (by simp)
      (fun y' h1 z hl h => by
        simp only [mem_filter, mem_univ, true_and] at h ⊢
        exact hn y' z hl h1 h) hy'
    simpa using this
  obtain ⟨y', z, hl, -, h1, h2⟩ := this
  obtain ⟨B, hB, a1, a2, a3⟩ := N.cover hl fun e => U.ne hl (sg_eq hw e.symm).symm
  exact ⟨B, hB, mem_act.2 ⟨hw, y', z, hl, a1, a2, a3, by rw [h1]; exact h2.symm⟩, h1 ▸ a2⟩

/-- a single point next to an active point is active, if it lies in the block -/
lemma act_next {B : Finset P} (hB : B ∈ N.𝓑) {w x : V} (hw : N.Sg w) (hx : N.Sg x) (h : x ∈ U.nb w) (h1 : N.π w ∈ B)
    (h2 : N.π x ∈ B) : x ∈ N.act B := by
  obtain ⟨z, hz⟩ := mem_nb.1 h
  have e1 : N.π w ≠ N.π x := fun e => nb_ne h (sg_eq hx e)
  exact mem_act.2 ⟨hx, w, z, U.rot (U.rot (U.sym hz)), h2, h1, third hB hz e1 h1 h2,
    fun e => ne'' hz (sg_eq hw e.symm).symm⟩

/-- two adjacent single points are active in the same block -/
lemma act_both {w x : V} (hw : N.Sg w) (hx : N.Sg x) (h : x ∈ U.nb w) :
    ∃ B ∈ N.𝓑, w ∈ N.act B ∧ x ∈ N.act B := by
  obtain ⟨z, hz⟩ := mem_nb.1 h
  obtain ⟨B, hB, a1, a2, a3⟩ := N.cover hz fun e => nb_ne h (sg_eq hx e)
  exact ⟨B, hB, act_next hB hx hw (nb_symm h) a2 a1, act_next hB hw hx h a1 a2⟩

variable (N) in
/-- active points with one block -/
noncomputable def I0 (B : Finset P) : Finset V := (N.act B).filter fun w => N.β w = 1
variable (N) in
/-- active points with two blocks -/
noncomputable def W (B : Finset P) : Finset V := (N.act B).filter fun w => N.β w = 2
variable (N) in
/-- active points of one block with an umbrella in one part -/
noncomputable def Fl (B : Finset P) : Finset V := (N.I0 B).filter fun w => ∃ y ∈ U.nb w, N.Flat w y

lemma I0_W {B : Finset P} (hB : B ∈ N.𝓑) : (N.I0 B).card + (N.W B).card = (N.act B).card := by
  rw [I0, W, ← card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' => by omega), ← filter_or, filter_true_of_mem]
  intro w hw
  have := beta_pos hB hw
  have := beta_le (N := N) w
  omega

/-! ### Charges -/

variable (N) in
/-- a point of the special part or of a part with at least four points -/
def Pay (x : V) : Prop := N.π x = N.o ∨ 4 ≤ N.sz (N.π x)

variable (N) in
/-- the pairs `w`, `y` of neighbours of `x`, `w` single and `y` in the part of `x` -/
noncomputable def pr (x : V) : Finset (V × V) := univ.filter fun p => U.L x p.1 p.2 ∧ N.Sg p.1 ∧ N.π p.2 = N.π x
variable (N) in
/-- those that belong to the block `B` -/
noncomputable def prB (B : Finset P) (x : V) : Finset (V × V) :=
  (N.pr x).filter fun p => p.1 ∈ N.act B ∧ (N.β p.1 = 1 ∨ N.π x ∈ B)
variable (N) in
/-- the umbrellas at `x` that consist of single points -/
noncomputable def en (x : V) : Finset Bool := univ.filter fun i => (U.um x i).Nonempty ∧ ∀ y ∈ U.um x i, N.Sg y
variable (N) in
/-- those that belong to the block `B` -/
noncomputable def enB (B : Finset P) (x : V) : Finset Bool := (N.en x).filter fun i => U.um x i ⊆ N.act B

variable (N) in
/-- the charge for `B` at `x` -/
noncomputable def ch (B : Finset P) (x : V) : ℕ := (N.prB B x).card + 2 * (N.enB B x).card
variable (N) in
/-- the charge for a single point `w` at `x` -/
noncomputable def ch0 (w x : V) : ℕ := ((N.pr x).filter fun p => p.1 = w).card

lemma mem_pr {x : V} {p : V × V} : p ∈ N.pr x ↔ U.L x p.1 p.2 ∧ N.Sg p.1 ∧ N.π p.2 = N.π x := by simp [pr]

lemma prB_disj {x : V} {B C : Finset P} (hB : B ∈ N.𝓑) (hC : C ∈ N.𝓑) (hne : B ≠ C) : Disjoint (N.prB B x) (N.prB C x) := by
  refine disjoint_left.2 fun p h h' => hne ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
  obtain ⟨-, h4, h5⟩ := mem_filter.1 h'
  obtain ⟨a1, a2, -⟩ := mem_pr.1 h1
  by_cases hb : N.β p.1 = 1
  · exact beta_one hb hB hC h2 h4
  · exact N.inter hB hC (fun e => U.ne a1 (sg_eq a2 e)) (h3.resolve_left hb) (act_B h2) (h5.resolve_left hb) (act_B h4)

/-- **Every pair and every umbrella belongs to at most one item.** -/
lemma ch_sum (x : V) : ∑ B ∈ N.𝓑, N.ch B x + ∑ w ∈ univ.filter (fun w => N.β w = 0), N.ch0 w x ≤
    (N.pr x).card + 2 * (N.en x).card := by
  simp only [ch, ch0]
  rw [sum_add_distrib, ← mul_sum]
  have h1 : ∑ B ∈ N.𝓑, (N.enB B x).card ≤ (N.en x).card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun B _ => filter_subset _ _)
    · intro B hB C hC hne
      refine disjoint_left.2 fun i h h' => hne ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 h
      obtain ⟨-, h3⟩ := mem_filter.1 h'
      obtain ⟨-, ⟨y, hy⟩, h4⟩ := mem_filter.1 h1
      obtain ⟨z, hz⟩ := mem_nb.1 (mem_um.1 hy).1
      have hz' := um_step hz hy
      exact N.inter hB hC (fun e => ne' hz (sg_eq (h4 _ hz') e)) (act_B (h2 hy)) (act_B (h2 hz')) (act_B (h3 hy))
        (act_B (h3 hz'))
  have h2 : ∑ B ∈ N.𝓑, (N.prB B x).card + ∑ w ∈ univ.filter (fun w => N.β w = 0), ((N.pr x).filter fun p => p.1 = w).card ≤
      (N.pr x).card := by
    rw [← card_biUnion, ← card_biUnion, ← card_union_of_disjoint]
    · exact card_le_card (union_subset (biUnion_subset.2 fun B _ => filter_subset _ _)
        (biUnion_subset.2 fun B _ => filter_subset _ _))
    · refine disjoint_left.2 fun p h h' => ?_
      obtain ⟨B, hB, h⟩ := mem_biUnion.1 h
      obtain ⟨w, hw, h'⟩ := mem_biUnion.1 h'
      have := beta_pos hB (mem_filter.1 h).2.1
      rw [(mem_filter.1 h').2, (mem_filter.1 hw).2] at this
      omega
    · intro w _ w' _ hne
      exact disjoint_left.2 fun p h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)
    · exact fun B hB C hC hne => prB_disj hB hC hne
  omega

/-! ### What a point pays -/

lemma um_sum (x : V) : ∑ i, (U.um x i).card = d := by
  refine Eq.trans ?_ (U.deg x)
  exact (card_eq_sum_card_fiberwise (s := U.nb x) (f := U.u x) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)).symm

/-- the charge in one umbrella -/
lemma pay_um (hd : 8 ≤ d) {x : V} (hx : ¬ N.Sg x) (i : Bool) :
    ((N.pr x).filter fun p => U.u x p.1 = i).card + (if i ∈ N.en x then 2 else 0) ≤
      min (U.um x i).card (2 * ((U.um x i).filter fun y => N.Sg y).card) := by
  have e : (N.pr x).filter (fun p => U.u x p.1 = i) =
      U.lv x ((U.um x i).filter fun y => N.Sg y) ((U.um x i).filter fun y => N.π y = N.π x) := by
    ext p
    simp only [mem_filter, mem_pr, lv, mem_univ, true_and, mem_um]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, ⟨⟨nb_left h1, h4⟩, h2⟩, ⟨nb_right h1, (U.cls h1).symm.trans h4⟩, h3⟩
    · rintro ⟨h1, ⟨⟨-, h4⟩, h2⟩, -, h3⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
  rw [e]
  have l1 := lv_le (U := U) x ((U.um x i).filter fun y => N.Sg y) ((U.um x i).filter fun y => N.π y = N.π x)
  have l2 := lv_le (U := U) x ((U.um x i).filter fun y => N.π y = N.π x) ((U.um x i).filter fun y => N.Sg y)
  rw [lv_swap] at l2
  have l1 := l1.trans (Nat.mul_le_mul_left 2 (card_le_card inter_subset_left))
  have l2 := l2.trans (Nat.mul_le_mul_left 2 (card_le_card inter_subset_left))
  have l3 : ((U.um x i).filter fun y => N.Sg y).card + ((U.um x i).filter fun y => N.π y = N.π x).card ≤ (U.um x i).card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · refine disjoint_left.2 fun y h1 h2 => hx ?_
      have := (mem_filter.1 h1).2
      unfold Sg at this ⊢
      rwa [(mem_filter.1 h2).2] at this
  split_ifs with h
  · obtain ⟨-, ⟨y, hy⟩, h⟩ := mem_filter.1 h
    have h1 := congrArg card (filter_true_of_mem h : (U.um x i).filter (fun y => N.Sg y) = U.um x i)
    have h2 := um_card (mem_um.1 hy).1
    rw [(mem_um.1 hy).2] at h2
    omega
  · omega

lemma pay_split (x : V) : (N.pr x).card + 2 * (N.en x).card =
    ∑ i, (((N.pr x).filter fun p => U.u x p.1 = i).card + (if i ∈ N.en x then 2 else 0)) := by
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (s := N.pr x) (f := fun p => U.u x p.1) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _), ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 3; ext i; simp

lemma pay_le (hd : 8 ≤ d) {x : V} (hx : ¬ N.Sg x) : (N.pr x).card + 2 * (N.en x).card ≤ d := by
  rw [pay_split]
  refine le_trans ?_ (um_sum (U := U) x).le
  exact sum_le_sum fun i _ => (pay_um hd hx i).trans (min_le_left _ _)

lemma pay_le' (hd : 8 ≤ d) {x : V} (hx : ¬ N.Sg x) :
    (N.pr x).card + 2 * (N.en x).card ≤ 2 * ((U.nb x).filter fun y => N.Sg y).card := by
  rw [pay_split, card_eq_sum_card_fiberwise (s := (U.nb x).filter fun y => N.Sg y) (f := U.u x) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _), mul_sum]
  refine sum_le_sum fun i _ => ((pay_um hd hx i).trans (min_le_right _ _)).trans (le_of_eq ?_)
  congr 2
  ext y; simp only [um, mem_filter]; tauto

lemma pr_le (x : V) : (N.pr x).card ≤ 2 * ((U.nb x).filter fun y => N.π y = N.π x).card := by
  have : N.pr x ⊆ U.lv x (univ.filter fun y => N.Sg y) (univ.filter fun y => N.π y = N.π x) := fun p hp => by
    simpa [lv, mem_pr] using hp
  refine (card_le_card this).trans ?_
  rw [lv_swap]
  refine (lv_le x _ _).trans (le_of_eq ?_)
  congr 2
  ext y; simp [and_comm]

end Bad
end FaceCycles
