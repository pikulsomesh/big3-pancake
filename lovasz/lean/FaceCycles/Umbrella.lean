import HardCase.Blocks

/-! Theorem C' of `lovasz/FACE_CYCLES.md`, for a system of triples without a group: around each point the
neighbours lie on one or two cycles (umbrellas). -/

namespace FaceCycles

open Finset HardCase
open Classical

/-- Triples on the points `V`: every point has `d` neighbours, and they lie on at most two cycles, the umbrellas,
so that the triples at `x` are `x` with two consecutive points of an umbrella. -/
structure Umb (V : Type*) [Fintype V] (d : ℕ) where
  /-- `x`, `y`, `z` form a triple -/
  L : V → V → V → Prop
  /-- the umbrella of the neighbour `y` at `x` -/
  u : V → V → Bool
  rot : ∀ {x y z}, L x y z → L y z x
  sym : ∀ {x y z}, L x y z → L x z y
  ne : ∀ {x y z}, L x y z → x ≠ y
  two : ∀ {x y z}, L x y z → (univ.filter fun z => L x y z).card = 2
  deg : ∀ x, (univ.filter fun y => ∃ z, L x y z).card = d
  cls : ∀ {x y z}, L x y z → u x y = u x z
  /-- an umbrella is connected -/
  conn : ∀ {x y : V} (R : Finset V), (∃ z, L x y z) → (∀ y z, L x y z → y ∈ R → z ∈ R) → y ∈ R →
    ∀ y', (∃ z, L x y' z) → u x y' = u x y → y' ∈ R
  /-- there are at most two umbrellas, of the same size -/
  half : ∀ {x y : V}, (∃ z, L x y z) → d ≤ 2 * (univ.filter fun y' => (∃ z, L x y' z) ∧ u x y' = u x y).card
  /-- fewer than `d` points do not separate the points -/
  sep : ∀ (T : Finset V) (p : V), T.Nonempty → p ∉ T → (∀ t ∈ T, ¬ ∃ z, L t p z) →
    d ≤ (univ.filter fun x => x ∉ T ∧ ∃ t ∈ T, ∃ z, L t x z).card

namespace Umb
variable {V : Type*} [Fintype V] {d : ℕ} (U : Umb V d)

/-- the neighbours of `x` -/
noncomputable def nb (x : V) : Finset V := univ.filter fun y => ∃ z, U.L x y z

variable {U}
lemma mem_nb {x y : V} : y ∈ U.nb x ↔ ∃ z, U.L x y z := by simp [nb]
lemma nb_symm {x y : V} (h : y ∈ U.nb x) : x ∈ U.nb y := by
  obtain ⟨z, h⟩ := mem_nb.1 h; exact mem_nb.2 ⟨z, U.sym (U.rot h)⟩
lemma nb_right {x y z : V} (h : U.L x y z) : z ∈ U.nb x := mem_nb.2 ⟨y, U.sym h⟩
lemma nb_left {x y z : V} (h : U.L x y z) : y ∈ U.nb x := mem_nb.2 ⟨z, h⟩
lemma ne' {x y z : V} (h : U.L x y z) : y ≠ z := U.ne (U.rot h)
lemma ne'' {x y z : V} (h : U.L x y z) : x ≠ z := U.ne (U.sym h)
lemma nb_ne {x y : V} (h : y ∈ U.nb x) : x ≠ y := by obtain ⟨z, h⟩ := mem_nb.1 h; exact U.ne h

variable (U) in
/-- the umbrella at `x` with the number `i` -/
noncomputable def um (x : V) (i : Bool) : Finset V := (U.nb x).filter fun y => U.u x y = i

lemma mem_um {x y : V} {i : Bool} : y ∈ U.um x i ↔ y ∈ U.nb x ∧ U.u x y = i := by simp [um]

lemma um_card {x y : V} (h : y ∈ U.nb x) : d ≤ 2 * (U.um x (U.u x y)).card := by
  convert U.half (mem_nb.1 h) using 3
  ext z; simp [um, nb]

lemma um_step {x y z : V} {i : Bool} (h : U.L x y z) (hy : y ∈ U.um x i) : z ∈ U.um x i :=
  mem_um.2 ⟨nb_right h, (U.cls h).symm.trans (mem_um.1 hy).2⟩

lemma um_conn {x y : V} {i : Bool} (R : Finset V) (hy : y ∈ U.um x i) (hR : y ∈ R)
    (h : ∀ y ∈ U.um x i, ∀ z, U.L x y z → y ∈ R → z ∈ R) : U.um x i ⊆ R := fun y' hy' => by
  have := U.conn (x := x) (y := y) (R ∩ U.um x i) (mem_nb.1 (mem_um.1 hy).1) (fun y z hl hm => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hm
    exact mem_inter.2 ⟨h y h2 z hl h1, um_step hl h2⟩) (mem_inter.2 ⟨hR, hy⟩) y' (mem_nb.1 (mem_um.1 hy').1)
    ((mem_um.1 hy').2.trans (mem_um.1 hy).2.symm)
  exact (mem_inter.1 this).1

variable (U) in
/-- the pairs of consecutive neighbours of `x` that lead from `R` to `R'` -/
noncomputable def lv (x : V) (R R' : Finset V) : Finset (V × V) :=
  univ.filter fun p => U.L x p.1 p.2 ∧ p.1 ∈ R ∧ p.2 ∈ R'

lemma lv_card (x : V) (R R' : Finset V) :
    (U.lv x R R').card = ∑ y ∈ R, (univ.filter fun z => U.L x y z ∧ z ∈ R').card := by
  rw [lv, card_filter, ← univ_product_univ, sum_product, ← sum_filter_add_sum_filter_not univ (fun y => y ∈ R)]
  rw [show (univ.filter fun y => y ∈ R) = R by ext; simp, sum_eq_zero (s := univ.filter fun y => y ∉ R), add_zero]
  · refine sum_congr rfl fun y hy => ?_
    rw [card_filter]
    refine sum_congr rfl fun z _ => ?_
    simp [hy]
  · intro y hy
    refine sum_eq_zero fun z _ => ite_eq_right fun h => (mem_filter.1 hy).2 h.2.1

lemma lv_le (x : V) (R R' : Finset V) : (U.lv x R R').card ≤ 2 * (R ∩ U.nb x).card := by
  rw [lv_card, ← sum_filter_add_sum_filter_not R (fun y => y ∈ U.nb x), sum_eq_zero (s := R.filter fun y => y ∉ U.nb x),
    add_zero, filter_mem_eq_inter, mul_comm, ← smul_eq_mul, ← sum_const]
  · refine sum_le_sum fun y hy => ?_
    obtain ⟨z, hz⟩ := mem_nb.1 (mem_inter.1 hy).2
    rw [← U.two hz]
    exact card_le_card (monotone_filter_right _ fun z _ h => h.1)
  · intro y hy
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z _ h => (mem_filter.1 hy).2 (nb_left h.1)

lemma lv_swap (x : V) (R R' : Finset V) : (U.lv x R R').card = (U.lv x R' R).card :=
  card_bij (fun p _ => (p.2, p.1)) (fun p hp => by
    simp only [lv, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨U.sym hp.1, hp.2.2, hp.2.1⟩) (fun p _ q _ h => by
      rw [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1) fun p hp => ⟨(p.2, p.1), by
    simp only [lv, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨U.sym hp.1, hp.2.2, hp.2.1⟩, rfl⟩

/-- the number of pairs that lead inside a set is even -/
lemma lv_even (x : V) (R : Finset V) : Even (U.lv x R R).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution (fun p _ => (p.2, p.1)) (fun _ _ => by decide) (fun p hp _ h => ?_) (fun p hp => ?_) fun _ _ => rfl
  · exact ne' (mem_filter.1 hp).2.1 (Prod.mk.inj h).2
  · simp only [lv, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨U.sym hp.1, hp.2.2, hp.2.1⟩

/-- a part of an umbrella that is not the whole umbrella is left at least twice -/
lemma lv_two {x y : V} {i : Bool} {R : Finset V} (hR : R ⊆ U.um x i) (hy : y ∈ R) (h : ¬ U.um x i ⊆ R) :
    2 ≤ (U.lv x R Rᶜ).card := by
  have h1 : (U.lv x R R).card + (U.lv x R Rᶜ).card = 2 * R.card := by
    rw [lv_card, lv_card, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨z, hz⟩ := mem_nb.1 (mem_um.1 (hR hy)).1
    rw [← U.two hz, ← card_union_of_disjoint]
    · congr 1; ext z; simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl]; tauto
    · exact disjoint_left.2 fun z h1 h2 => mem_compl.1 (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2
  have h2 := lv_even (U := U) x R
  have h3 : 0 < (U.lv x R Rᶜ).card := by
    by_contra h0
    refine h (um_conn R (hR hy) hy fun y hy z hl hyR => ?_)
    by_contra hz
    exact h0 (card_pos.2 ⟨(y, z), by simp [lv, hl, hyR, hz]⟩)
  obtain ⟨k, hk⟩ := h2
  omega

end Umb
end FaceCycles
