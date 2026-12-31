import Sparse.Parts

/-! The count of `SMALL_M.md`, sections 4 to 6, for an abstract system of triples: the conditions, and the
numbers of a set of bags. Here a triple is one hexagon (in `Sparse` a hexagon is counted six times). -/

namespace SmallM

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Sparse
open Classical

/-- The number of points of a set of bags. -/
def ww {V : Type u} (w : V → ℕ) (B : Finset V) : ℕ := ∑ x ∈ B, w x

/-- The bags of `A` with one point on the triple `t`. -/
noncomputable def sg {V T : Type u} (τ : T → Finset V) (w : V → ℕ) (A : Finset V) (t : T) : ℕ :=
  (A.filter fun x => x ∈ τ t ∧ w x = 1).card
/-- The bags of `A` with two points on the triple `t`. -/
noncomputable def pg {V T : Type u} (τ : T → Finset V) (w : V → ℕ) (A : Finset V) (t : T) : ℕ :=
  (A.filter fun x => x ∈ τ t ∧ w x = 2).card
/-- 1 if the triple has a special bag. -/
noncomputable def zt {V T : Type u} (τ : T → Finset V) (Z : Finset V) (t : T) : ℕ :=
  if ∃ z ∈ τ t, z ∈ Z then 1 else 0

/-- Neighbours of `x` in bags with two points. -/
noncomputable def fp {V T : Type u} [Fintype T] (τ : T → Finset V) (w : V → ℕ) (Z : Finset V) (x : V) : ℕ :=
  ∑ t, if x ∈ τ t then ((τ t).filter fun y => y ≠ x ∧ y ∉ Z ∧ w y = 2).card else 0

/-- `x(B)`: points of `B` on a triple, minus one, summed over the triples. -/
noncomputable def xx {V T : Type u} [Fintype T] (τ : T → Finset V) (B : Finset V) : ℕ :=
  ∑ t, ((B.filter fun x => x ∈ τ t).card - 1)

/-- The triples with a bag in `B` and one that is neither in `B` nor special. -/
noncomputable def cr {V T : Type u} [Fintype T] (τ : T → Finset V) (Z B : Finset V) : ℕ :=
  (univ.filter fun t => (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z).card

/-- The largest `x` with `4 x² ≤ n² (n - 1)`. -/
def X (n : ℕ) : ℕ := Nat.sqrt (n * n * (n - 1) / 4)

lemma le_X {x n : ℕ} (h : 4 * (x * x) ≤ n * n * (n - 1)) : x ≤ X n :=
  Nat.le_sqrt.2 ((Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith))

lemma X_mono {n k : ℕ} (h : n ≤ k) : X n ≤ X k :=
  Nat.sqrt_le_sqrt (Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul h h) (by omega)))

/-- For `|bc| = 5` and `6` the planar bound is used up to this number of points. -/
def bn (m : ℕ) : ℕ := if m ≤ 5 then 40 else 25

/-- The bound for `x(B)`, `|B| = n`. For `|bc| ≤ 6` it is `(5 n - 10) / 3` for small `n`. -/
def Xs (m n : ℕ) : ℕ := if m ≤ 6 ∧ 4 ≤ n ∧ n ≤ bn m then min (X n) ((5 * n - 10) / 3) else X n

lemma Xs_le (m n : ℕ) : Xs m n ≤ X n := by unfold Xs; split_ifs <;> omega

lemma Xs_mono {m n k : ℕ} (h : n ≤ k) : Xs m n ≤ Xs m k := by
  have h1 := X_mono h
  by_cases h2 : 4 ≤ n
  · unfold Xs; split_ifs <;> omega
  · have h3 : X n ≤ X 3 := X_mono (by omega)
    have h4 : X 3 = 2 := by decide +kernel
    unfold Xs; split_ifs <;> omega

/-- A bag with one point has at most this many neighbours in pairs, plus twice the number of those on the curve. -/
def lc (m : ℕ) : ℕ := if m ≤ 6 then 4 else 5
/-- The same for a pair (neighbours on the curve counted once). -/
def pc (m : ℕ) : ℕ := if m ≤ 6 then 2 else 4

/-- The bags (vertices) and free hexagons (triples). `Z` are the special bags, `w x` is the number of points
of a bag, `v` the number of all points. -/
structure SysM {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (Z : Finset V)
    (m v N : ℕ) : Prop where
  card3 : ∀ t, (τ t).card = 3
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg1 : ∀ x, x ∉ Z → w x = 1 → dg τ x = m ∨ dg τ x = m - 1
  deg2 : ∀ x, x ∉ Z → w x = 2 → dg τ x = 2 * (m - 1)
  bad1 : ∀ t, ∀ x ∈ τ t, ∀ y ∈ τ t, x ∉ Z → y ∉ Z → w x = 1 → w y = 1 → dg τ x = m - 1 → dg τ y = m - 1 → x = y
  bad2 : ∀ x, x ∉ Z → w x = 1 → dg τ x = m - 1 → cz τ Z x = 0
  cod : ∀ x y, x ∉ Z → y ∉ Z → x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 1
  cz2 : ∀ x, x ∉ Z → cz τ Z x ≤ 2
  czf1 : ∀ x, x ∉ Z → w x = 1 → 2 * cz τ Z x + fp τ w Z x ≤ lc m
  czf2 : ∀ x, x ∉ Z → w x = 2 → cz τ Z x + fp τ w Z x ≤ pc m
  dens : ∀ B : Finset V, (∀ x ∈ B, x ∉ Z) → xx τ B ≤ Xs m (ww w B)
  Z1 : ∀ t, ∀ z ∈ τ t, ∀ z' ∈ τ t, z ∈ Z → z' ∈ Z → z = z'
  Zpos : ∀ z ∈ Z, ∃ t, z ∈ τ t
  ZU : ∃ S : Finset T, S.card = m - 1 ∧ (∃ u ∈ Z, ∀ t ∈ S, u ∈ τ t) ∧
    (∀ x, x ∉ Z → (S.filter fun t => x ∈ τ t).card ≤ 1) ∧ ∃ t ∉ S, ∃ z ∈ τ t, z ∈ Z
  Z2 : Z.card ≤ 2
  key : ∀ B : Finset V, (∀ x ∈ B, x ∉ Z) → N < ww w B → 2 * ww w B ≤ v → 8 * (m - 1) ≤ cr τ Z B
  tot : ww w (univ.filter fun x => x ∉ Z) + 3 ≤ v

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v N : ℕ}

/-- The numbers of a set `A` of bags that are not special: `s` with one point, `d` with two. The sums are
over all triples; `σ`, `π` are the numbers of such bags on a triple. -/
structure Facts (τ : T → Finset V) (w : V → ℕ) (Z : Finset V) (m : ℕ) (A : Finset V) (s d : ℕ) : Prop where
  card : A.card = s + d
  ww : ww w A = s + 2 * d
  f1 : ∑ t, sg τ w A t ≤ m * s
  f1' : ∑ t, pg τ w A t = 2 * (m - 1) * d
  dg : ∑ x ∈ A, dg τ x = ∑ t, sg τ w A t + ∑ t, pg τ w A t
  f2 : ∑ t, sg τ w A t * zt τ Z t ≤ 2 * s
  f3 : 2 * ∑ t, sg τ w A t * zt τ Z t + ∑ t, sg τ w A t * pg τ w A t ≤ lc m * s
  f4 : ∑ t, pg τ w A t * zt τ Z t ≤ 2 * d
  f4' : ∑ t, pg τ w A t * zt τ Z t + ∑ t, pg τ w A t * (pg τ w A t - 1) ≤ pc m * d
  f5 : ∑ t, sg τ w A t * pg τ w A t ≤ s * d
  f6 : ∑ t, pg τ w A t * (pg τ w A t - 1) ≤ d * (d - 1)
  f7 : ∑ t, (sg τ w A t - 1) ≤ Xs m s
  f8 : ∑ t, (sg τ w A t + pg τ w A t - 1) ≤ Xs m (s + 2 * d)
  three : ∀ t, sg τ w A t + pg τ w A t + zt τ Z t ≤ 3

section
variable (H : SysM τ w Z m v N)
include H

lemma sg_pg (A : Finset V) (t : T) : (A.filter fun x => x ∈ τ t).card = sg τ w A t + pg τ w A t := by
  rw [sg, pg, ← card_filter_add_card_filter_not (s := A.filter fun x => x ∈ τ t) fun x => w x = 1,
    filter_filter, filter_filter]
  congr 2
  refine filter_congr fun x _ => and_congr_right fun _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

omit H in
/-- double counting -/
lemma swap (S : Finset V) (f : V → T → ℕ) :
    ∑ x ∈ S, ∑ t, (if x ∈ τ t then f x t else 0) = ∑ t, ∑ x ∈ S.filter fun x => x ∈ τ t, f x t := by
  rw [sum_comm]; simp only [sum_filter]

lemma facts (A : Finset V) (hA : ∀ x ∈ A, x ∉ Z) :
    ∃ s d, Facts τ w Z m A s d := by
  set S := A.filter fun x => w x = 1 with hS
  set P := A.filter fun x => w x = 2 with hP
  have mS : ∀ {x}, x ∈ S → x ∉ Z ∧ w x = 1 := fun h => ⟨hA _ (mem_filter.1 h).1, (mem_filter.1 h).2⟩
  have mP : ∀ {x}, x ∈ P → x ∉ Z ∧ w x = 2 := fun h => ⟨hA _ (mem_filter.1 h).1, (mem_filter.1 h).2⟩
  have hSP : Disjoint S P := disjoint_left.2 fun x h1 h2 => by have := (mS h1).2; have := (mP h2).2; omega
  have hU : A = S ∪ P := by
    ext x; simp only [hS, hP, mem_union, mem_filter]
    rcases H.w12 x with h | h <;> simp [h]
  have es : ∀ t, sg τ w A t = (S.filter fun x => x ∈ τ t).card := fun t => by
    rw [sg, hS, filter_filter]; congr 1; exact filter_congr fun x _ => and_comm
  have ep : ∀ t, pg τ w A t = (P.filter fun x => x ∈ τ t).card := fun t => by
    rw [pg, hP, filter_filter]; congr 1; exact filter_congr fun x _ => and_comm
  have three : ∀ t, sg τ w A t + pg τ w A t + zt τ Z t ≤ 3 := fun t => by
    rw [← sg_pg H, ← H.card3 t, zt]
    split_ifs with h
    · obtain ⟨z, hz, hzZ⟩ := h
      exact card_lt_card ((ssubset_iff_of_subset fun x hx => (mem_filter.1 hx).2).2
        ⟨z, hz, fun h => hA z (mem_filter.1 h).1 hzZ⟩)
    · exact card_le_card fun x hx => (mem_filter.1 hx).2
  have cc : ∀ (Q : Finset V) (x : V), (univ.filter fun t => x ∈ τ t).card = ∑ t, if x ∈ τ t then 1 else 0 :=
    fun Q x => card_filter _ _
  have sdg : ∀ Q : Finset V, ∑ x ∈ Q, dg τ x = ∑ t, (Q.filter fun x => x ∈ τ t).card := fun Q => sum_dg' Q
  have scz : ∀ Q : Finset V, ∑ x ∈ Q, cz τ Z x = ∑ t, (Q.filter fun x => x ∈ τ t).card * zt τ Z t := fun Q => by
    have : ∀ x, cz τ Z x = ∑ t, if x ∈ τ t then zt τ Z t else 0 := fun x => by
      rw [cz, card_filter]; refine sum_congr rfl fun t _ => ?_
      unfold zt; by_cases h1 : x ∈ τ t <;> simp [h1]
    simp only [this]; rw [swap]; simp only [sum_const, smul_eq_mul]
  have sfp : ∀ Q : Finset V, ∑ x ∈ Q, fp τ w Z x =
      ∑ t, ∑ x ∈ Q.filter (fun x => x ∈ τ t), ((τ t).filter fun y => y ≠ x ∧ y ∉ Z ∧ w y = 2).card := fun Q => by
    simp only [fp]; rw [swap]
  have sfpS : ∑ t, sg τ w A t * pg τ w A t ≤ ∑ x ∈ S, fp τ w Z x := by
    rw [sfp]
    refine sum_le_sum fun t _ => ?_
    rw [es, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    rw [ep]
    refine card_le_card fun y hy => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h2, fun h => disjoint_left.1 hSP (mem_filter.1 hx).1 (h ▸ h1), mP h1⟩
  have sfpP : ∑ t, pg τ w A t * (pg τ w A t - 1) ≤ ∑ x ∈ P, fp τ w Z x := by
    rw [sfp]
    refine sum_le_sum fun t _ => ?_
    nth_rw 1 [ep]
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    rw [ep, ← card_erase_of_mem hx]
    refine card_le_card fun y hy => ?_
    obtain ⟨h0, h3⟩ := mem_erase.1 hy
    obtain ⟨h1, h2⟩ := mem_filter.1 h3
    exact mem_filter.2 ⟨h2, h0, mP h1⟩
  have cod2 : ∀ Q R : Finset V, (∀ x ∈ Q, x ∉ Z) → (∀ x ∈ R, x ∉ Z) →
      ∑ t, ∑ x ∈ Q.filter (fun x => x ∈ τ t), ((R.erase x).filter fun y => y ∈ τ t).card ≤ ∑ x ∈ Q, (R.erase x).card := by
    intro Q R hQ hR
    rw [← swap]
    refine sum_le_sum fun x hx => ?_
    have : ∑ t, (if x ∈ τ t then ((R.erase x).filter fun y => y ∈ τ t).card else 0) =
        ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : x ∈ τ t <;> simp [h]
    rw [this, card_eq_sum_ones]
    refine sum_le_sum fun y hy => H.cod x y (hQ x hx) (hR y (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
  have bd : ∀ (Q : Finset V) (f : V → ℕ) (n : ℕ), (∀ x ∈ Q, f x ≤ n) → ∑ x ∈ Q, f x ≤ n * Q.card := fun Q f n h => by
    rw [mul_comm, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h
  have wS : ww w S = S.card := by rw [ww, card_eq_sum_ones]; exact sum_congr rfl fun x hx => (mS hx).2
  have wA : ww w A = S.card + 2 * P.card := by
    rw [ww, hU, sum_union hSP]
    congr 1
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_congr rfl fun x hx => (mP hx).2
  refine ⟨S.card, P.card, ⟨?_, wA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, three⟩⟩
  · rw [← card_union_of_disjoint hSP, ← hU]
  · simp only [es]; rw [← sdg]
    refine bd S _ _ fun x hx => ?_
    rcases H.deg1 x (mS hx).1 (mS hx).2 with h | h <;> omega
  · simp only [ep]; rw [← sdg, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => H.deg2 x (mP hx).1 (mP hx).2
  · rw [sdg, ← sum_add_distrib]; exact sum_congr rfl fun t _ => sg_pg H A t
  · simp only [es]; rw [← scz]; exact bd S _ _ fun x hx => H.cz2 x (mS hx).1
  · refine (Nat.add_le_add_left sfpS _).trans ?_
    simp only [es]; rw [← scz, mul_sum, ← sum_add_distrib]; exact bd S _ _ fun x hx => H.czf1 x (mS hx).1 (mS hx).2
  · simp only [ep]; rw [← scz]; exact bd P _ _ fun x hx => H.cz2 x (mP hx).1
  · refine (Nat.add_le_add_left sfpP _).trans ?_
    simp only [ep]; rw [← scz, ← sum_add_distrib]; exact bd P _ _ fun x hx => H.czf2 x (mP hx).1 (mP hx).2
  · refine le_trans (sum_le_sum fun t _ => ?_) ((cod2 S P (fun x hx => (mS hx).1) fun x hx => (mP hx).1).trans ?_)
    · rw [es, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      rw [ep, erase_eq_of_notMem fun h => disjoint_left.1 hSP (mem_filter.1 hx).1 h]
    · rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x hx => card_erase_le
  · refine le_trans (sum_le_sum fun t _ => ?_) ((cod2 P P (fun x hx => (mP hx).1) fun x hx => (mP hx).1).trans ?_)
    · nth_rw 1 [ep]
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      rw [ep, ← card_erase_of_mem hx, filter_erase]
    · rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x hx => (card_erase_of_mem hx).le
  · have := H.dens S fun x hx => (mS hx).1
    rw [wS, xx] at this
    simp only [es]; exact this
  · have := H.dens A hA
    rw [wA, xx] at this
    simp only [← sg_pg H]; exact this

end

end SmallM
