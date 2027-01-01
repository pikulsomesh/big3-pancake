import OrderFiveSeven.SixCut
import OrderFiveSeven.Short
import OrderFiveSeven.Group29

/-! The six points of the closed walk `(abacac)² = 1`, for |ac| = |bc| = 7. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem

/-- the walk `(abacac)²` -/
def sixW : List ℕ := [0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2]
/-- the six points, and the third points of the two triples with two points -/
def sixWs : List (List ℕ) := [[], [0, 1], [0, 1, 0, 2], [0, 1, 0, 2, 0, 2], [0, 1, 0, 2, 0, 2, 0, 1],
  [0, 1, 0, 2, 0, 2, 0, 1, 0, 2], [0, 1, 0, 2, 1, 0], [0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 1, 0]]
def sixPt (i : ℕ) : List ℕ := sixWs.getD i []
def evenL (w : List ℕ) : Bool := Nat.beq (Nat.mod w.length 2) 0
def pairW (i j y : ℕ) : List ℕ := sixPt i ++ (dw y ++ (sixPt j).reverse)
def edgeW (i j y z : ℕ) : List ℕ := sixPt i ++ (dw y ++ 0 :: ((dw z).reverse ++ (sixPt j).reverse))
/-- the edges between the six points -/
def sixE : List (ℕ × ℕ × ℕ) := [(0, 1, 0), (1, 2, 0), (2, 3, 0), (3, 4, 0), (4, 5, 0), (0, 2, 1), (0, 5, 13), (3, 5, 1)]
def pairsN (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun i => ((List.range n).filter fun j => Nat.blt i j).map fun j => (i, j)
def pairL : List (List ℕ) := (pairsN 8).flatMap fun p => ((List.range 14).map fun y => pairW p.1 p.2 y).filter evenL
def memE (i j y : ℕ) : Bool := sixE.any fun e => Nat.beq e.1 i && (Nat.beq e.2.1 j && Nat.beq e.2.2 y)
def edgeL (i : ℕ) : List (List ℕ) := (((List.range 6).filter fun j => Nat.blt i j)).flatMap fun j =>
  ((List.range 14).filter fun y => !memE i j y).flatMap fun y => ((List.range 14).map fun z => edgeW i j y z).filter evenL

/-- the certificates -/
structure SixC : Prop where
  pair : ∃ cs, runL 7 7 [sixW] (pairL.map fun w => [w]) cs = true
  edge : ∀ i < 5, ∃ cs, runL 7 7 [sixW] ((edgeL i).map fun w => [w]) cs = true

lemma blt_true {i j : ℕ} (h : i < j) : Nat.blt i j = true := by rw [Nat.blt_eq]; exact h
lemma mem_pairsN {n i j : ℕ} (hj : j < n) (h : i < j) : (i, j) ∈ pairsN n :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 (h.trans hj), List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, blt_true h⟩, rfl⟩⟩

section
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (X : Odd3 χ a b c)

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

lemma even_of_one (X : Odd3 χ a b c) {w : List ℕ} (hw : ∀ g ∈ w, g < 3) (h : ev a b c w = 1) : evenL w = true := by
  have := ev_parity X (n := 0) hw (by rw [h, zpow_zero])
  unfold evenL; rw [Nat.beq_eq]; exact this

lemma pt_lt : ∀ i < 8, ∀ g ∈ sixPt i, g < 3 := by
  intro i hi; interval_cases i <;> simp [sixPt, sixWs]
lemma dw_lt3 : ∀ y < 14, ∀ g ∈ dw y, g < 3 := by decide

include O X
variable (hw : ev a b c sixW = 1) (C : SixC)
include hw C

lemma six_ne {i j : ℕ} (hj : j < 8) (hij : i < j) : ((ev a b c (sixPt i) : G) : G ⧸ 𝔻) ≠ (ev a b c (sixPt j) : G) := by
  intro h
  obtain ⟨y, hy, e⟩ := exists_dw O.I (by rw [O.hm]; norm_num) (QuotientGroup.eq.1 h)
  rw [O.hm] at hy
  have e1 : ev a b c (pairW i j y) = 1 := by
    rw [pairW, ev_append, ev_append, OrderFive.ev_rev O.I, e]; group
  have hlt : ∀ g ∈ pairW i j y, g < 3 := by
    intro g hg
    simp only [pairW, List.mem_append, List.mem_reverse] at hg
    rcases hg with hg | hg | hg
    exacts [pt_lt i (hij.trans hj) g hg, dw_lt3 y hy g hg, pt_lt j hj g hg]
  refine runL_spec O.toOk C.pair (by simpa using hw) (w := [pairW i j y]) (List.mem_map.2 ⟨_, ?_, rfl⟩) (by simpa using e1)
  exact List.mem_flatMap.2 ⟨(i, j), mem_pairsN hj hij, List.mem_filter.2
    ⟨List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩, even_of_one X hlt e1⟩⟩

lemma six_edge {i j y : ℕ} (hj : j < 6) (hij : i < j) (hy : y < 14)
    (h : ((ev a b c (sixPt i) * ev a b c (dw y) * a : G) : G ⧸ 𝔻) = (ev a b c (sixPt j) : G)) : (i, j, y) ∈ sixE := by
  by_contra hE
  obtain ⟨z, hz, e⟩ := exists_dw O.I (by rw [O.hm]; norm_num) (QuotientGroup.eq.1 h.symm)
  rw [O.hm] at hz
  have e1 : ev a b c (edgeW i j y z) = 1 := by
    rw [edgeW, ev_append, ev_append, ev_cons, ev_append, OrderFive.ev_rev O.I, OrderFive.ev_rev O.I, e]
    change ev a b c (sixPt i) * (ev a b c (dw y) * (a * _)) = 1
    group
  have hlt : ∀ g ∈ edgeW i j y z, g < 3 := by
    intro g hg
    simp only [edgeW, List.mem_append, List.mem_reverse, List.mem_cons] at hg
    rcases hg with hg | hg | rfl | hg | hg
    exacts [pt_lt i (by omega) g hg, dw_lt3 y hy g hg, by norm_num, dw_lt3 z hz g hg, pt_lt j (by omega) g hg]
  have hm : memE i j y = false := by
    rw [← Bool.not_eq_true]
    intro h
    obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hE he
  refine runL_spec O.toOk (C.edge i (by omega)) (by simpa using hw) (w := [edgeW i j y z]) (List.mem_map.2 ⟨_, ?_, rfl⟩) (by simpa using e1)
  refine List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, blt_true hij⟩, List.mem_flatMap.2 ⟨y, List.mem_filter.2
    ⟨List.mem_range.2 hy, by rw [hm]; rfl⟩, List.mem_filter.2 ⟨List.mem_map.2 ⟨z, List.mem_range.2 hz, rfl⟩, even_of_one X hlt e1⟩⟩⟩

end

end OrderFiveSeven
