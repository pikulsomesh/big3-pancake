import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Disjoint pairs, one from each of several pairings (`STRAIGHT_OVERLAP.md`, section 4). -/

open Finset

set_option linter.unusedSectionVars false

namespace Straight

section
variable {J U : Type*} [Fintype J] [DecidableEq J] [DecidableEq U]

/-- The points in the chosen pairs. -/
def usedPts (μ : J → U → U) (I : Finset J) (x : J → U) : Finset U :=
  I.biUnion fun i => {x i, μ i (x i)}

/-- Pairs `{x i, μ i (x i)}`, one for each `i` in `I`, without common points. -/
def Sel (N : J → Finset U) (μ : J → U → U) (I : Finset J) (x : J → U) : Prop :=
  (∀ i ∈ I, x i ∈ N i) ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
    Disjoint ({x i, μ i (x i)} : Finset U) {x j, μ j (x j)}

variable {N : J → Finset U} {μ : J → U → U}

lemma mem_used {I : Finset J} {x : J → U} {y : U} :
    y ∈ usedPts μ I x ↔ ∃ i ∈ I, y = x i ∨ y = μ i (x i) := by
  simp [usedPts]

lemma used_congr {I : Finset J} {x x' : J → U} (h : ∀ i ∈ I, x i = x' i) :
    usedPts μ I x = usedPts μ I x' := by
  ext y; simp only [mem_used]
  exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

/-- Adding a pair. -/
lemma Sel.add {I : Finset J} {x : J → U} (h : Sel N μ I x) {j : J} (hj : j ∉ I) {y : U}
    (hy : y ∈ N j) (h1 : y ∉ usedPts μ I x) (h2 : μ j y ∉ usedPts μ I x) :
    Sel N μ (insert j I) (Function.update x j y) ∧
      usedPts μ (insert j I) (Function.update x j y) = {y, μ j y} ∪ usedPts μ I x := by
  have e : ∀ i ∈ I, Function.update x j y i = x i := fun i hi =>
    Function.update_of_ne (fun h => hj (by rw [← h]; exact hi)) _ _
  have hd : ∀ i ∈ I, Disjoint ({y, μ j y} : Finset U) {x i, μ i (x i)} := by
    intro i hi
    rw [disjoint_left]
    intro u hu hu'
    have : u ∈ usedPts μ I x := mem_used.2 ⟨i, hi, by simpa using hu'⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact h1 this
    · rw [mem_singleton] at hu; subst hu; exact h2 this
  refine ⟨⟨fun i hi => ?_, fun i hi l hl hne => ?_⟩, ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · simpa using hy
    · rw [e i hi]; exact h.1 i hi
  · rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hl with rfl | hl'
    · exact absurd rfl hne
    · rw [Function.update_self, e l hl']; exact hd l hl'
    · rw [Function.update_self, e i hi']; exact (hd i hi').symm
    · rw [e i hi', e l hl']; exact h.2 i hi' l hl' hne
  · rw [usedPts, biUnion_insert, Function.update_self]
    congr 1
    exact used_congr e

lemma Sel.mono {I I' : Finset J} {x : J → U} (h : Sel N μ I x) (hI : I' ⊆ I) : Sel N μ I' x :=
  ⟨fun i hi => h.1 i (hI hi), fun i hi j hj => h.2 i (hI hi) j (hI hj)⟩

lemma Sel.not_mem {I : Finset J} {x : J → U} (h : Sel N μ I x) {i : J} (hi : i ∈ I) {y : U}
    (hy : y = x i ∨ y = μ i (x i)) : y ∉ usedPts μ (I.erase i) x := by
  intro h'
  obtain ⟨l, hl, hl'⟩ := mem_used.1 h'
  obtain ⟨hne, hl⟩ := mem_erase.1 hl
  exact disjoint_left.1 (h.2 i hi l hl hne.symm) (by simpa using hy) (by simpa using hl')

variable (h1 : ∀ j, ∀ x ∈ N j, μ j x ∈ N j) (h2 : ∀ j, ∀ x ∈ N j, μ j (μ j x) = x)
  (h3 : ∀ j, ∀ x ∈ N j, μ j x ≠ x) (hcard : ∀ j, 4 * Fintype.card J ≤ (N j).card + 4)
include h1 h2 h3 hcard

/-- If no pair of class `j` can be added, then all chosen points are in `N j`, and every pair of class `j`
contains exactly one of them. -/
lemma Sel.star {I : Finset J} {x : J → U} (h : Sel N μ I x)
    (hmax : ∀ I' x', Sel N μ I' x' → I'.card ≤ I.card) {j : J} (hj : j ∉ I) :
    I.card + 1 = Fintype.card J ∧ (∀ y ∈ usedPts μ I x, y ∈ N j ∧ μ j y ∉ usedPts μ I x) ∧
      ∀ y ∈ N j, y ∉ usedPts μ I x → μ j y ∈ usedPts μ I x := by
  set V := usedPts μ I x with hV
  have k1 : ∀ y ∈ N j, y ∉ V → μ j y ∈ V := by
    intro y hy hyV
    by_contra hcon
    have := hmax _ _ (h.add hj hy hyV hcon).1
    rw [card_insert_of_notMem hj] at this
    omega
  have c1 : V.card = 2 * I.card := by
    rw [hV, usedPts, card_biUnion fun i hi l hl hne => h.2 i hi l hl hne]
    rw [sum_congr rfl fun i hi => card_pair (h3 i _ (h.1 i hi)).symm]
    simp [mul_comm]
  have c2 : I.card + 1 ≤ Fintype.card J := by
    rw [← card_insert_of_notMem hj]; exact card_le_univ _
  have hsub : N j ⊆ (V ∩ N j) ∪ (V ∩ N j).image (μ j) := by
    intro y hy
    by_cases hyV : y ∈ V
    · exact mem_union_left _ (mem_inter.2 ⟨hyV, hy⟩)
    · exact mem_union_right _ (mem_image.2 ⟨μ j y, mem_inter.2 ⟨k1 y hy hyV, h1 j y hy⟩, h2 j y hy⟩)
  have c3 := card_le_card hsub
  have c4 : ((V ∩ N j) ∪ (V ∩ N j).image (μ j)).card + ((V ∩ N j) ∩ (V ∩ N j).image (μ j)).card =
      (V ∩ N j).card + ((V ∩ N j).image (μ j)).card := card_union_add_card_inter _ _
  have c5 : ((V ∩ N j).image (μ j)).card ≤ (V ∩ N j).card := card_image_le
  have c6 : (V ∩ N j).card ≤ V.card := card_le_card inter_subset_left
  have c7 := hcard j
  have c8 : (V ∩ N j).card = V.card := by omega
  have c9 : ((V ∩ N j) ∩ (V ∩ N j).image (μ j)).card = 0 := by omega
  have e1 : V ∩ N j = V := eq_of_subset_of_card_le inter_subset_left c8.ge
  refine ⟨by omega, fun y hy => ?_, k1⟩
  have hyN : y ∈ N j := (mem_inter.1 (e1.symm ▸ hy)).2
  refine ⟨hyN, fun hy' => ?_⟩
  rw [card_eq_zero, e1] at c9
  have : y ∈ V ∩ V.image (μ j) := mem_inter.2 ⟨hy, mem_image.2 ⟨μ j y, hy', h2 j y hyN⟩⟩
  rw [c9] at this
  exact notMem_empty _ this

/-- Exchange: the class `j` that has no pair yet takes a point of the pair of class `l`, and class `l` is left
without a pair. -/
lemma Sel.exch {I : Finset J} {x : J → U} (h : Sel N μ I x)
    (hmax : ∀ I' x', Sel N μ I' x' → I'.card ≤ I.card) {j l : J} (hj : j ∉ I) (hl : l ∈ I) {v : U}
    (hv : v = x l ∨ v = μ l (x l)) :
    (∀ y ∈ {v, μ j v} ∪ usedPts μ (I.erase l) x,
      y ∈ N l ∧ μ l y ∉ {v, μ j v} ∪ usedPts μ (I.erase l) x) ∧
    ∀ y ∈ N l, y ∉ {v, μ j v} ∪ usedPts μ (I.erase l) x →
      μ l y ∈ {v, μ j v} ∪ usedPts μ (I.erase l) x := by
  obtain ⟨-, s1, -⟩ := h.star h1 h2 h3 hcard hmax hj
  have hvI : v ∈ usedPts μ I x := mem_used.2 ⟨l, hl, hv⟩
  have hsub : usedPts μ (I.erase l) x ⊆ usedPts μ I x := fun y hy => by
    obtain ⟨i, hi, hy⟩ := mem_used.1 hy
    exact mem_used.2 ⟨i, mem_of_mem_erase hi, hy⟩
  have hj' : j ∉ I.erase l := fun h => hj (mem_of_mem_erase h)
  obtain ⟨k1, k2⟩ := (h.mono (erase_subset l I)).add hj' (s1 v hvI).1 (h.not_mem hl hv)
    fun h => (s1 v hvI).2 (hsub h)
  have hc : (insert j (I.erase l)).card = I.card := by
    rw [card_insert_of_notMem hj', card_erase_add_one hl]
  obtain ⟨-, k3, k4⟩ := k1.star h1 h2 h3 hcard (fun I' x' h' => by rw [hc]; exact hmax I' x' h') (j := l)
    (fun h => by
      rcases mem_insert.1 h with rfl | h
      · exact hj hl
      · exact notMem_erase l I h)
  rw [k2] at k3 k4
  exact ⟨k3, k4⟩

/-- **Disjoint pairs.** For each of `m ≥ 4` classes a set `N j` of at least `4 m - 4` points is divided into
pairs, and no pair belongs to two classes. Then one pair can be chosen from each class such that the chosen
pairs are disjoint. -/
theorem rainbow (h4 : 4 ≤ Fintype.card J)
    (hdiff : ∀ i j, i ≠ j → ∀ x ∈ N i, x ∈ N j → μ i x ≠ μ j x) :
    ∃ x : J → U, (∀ j, x j ∈ N j) ∧ ∀ i j, i ≠ j →
      Disjoint ({x i, μ i (x i)} : Finset U) {x j, μ j (x j)} := by
  classical
  obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u₀, -⟩ : (N j₀).Nonempty := card_pos.1 (by have := hcard j₀; omega)
  -- a largest choice
  let Q : ℕ → Prop := fun k => ∃ I x, Sel N μ I x ∧ I.card = k
  have hQ0 : Q 0 := ⟨∅, fun _ => u₀, ⟨fun i hi => absurd hi (notMem_empty i),
    fun i hi => absurd hi (notMem_empty i)⟩, rfl⟩
  have hQ : ∀ I x, Sel N μ I x → I.card ≤ Nat.findGreatest Q (Fintype.card J) := fun I x h =>
    Nat.le_findGreatest (card_le_univ _) ⟨I, x, h, rfl⟩
  obtain ⟨I, x, hS, hk⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le (Fintype.card J)) hQ0
  rw [← hk] at hQ
  by_cases hI : I = univ
  · subst hI
    exact ⟨x, fun j => hS.1 j (mem_univ j), fun i j => hS.2 i (mem_univ i) j (mem_univ j)⟩
  exfalso
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_univ_iff_forall.2 hcon)
  obtain ⟨hc, s1, s2⟩ := hS.star h1 h2 h3 hcard hQ hj
  obtain ⟨i, hi⟩ : I.Nonempty := card_pos.1 (by omega)
  set u := x i with hu
  have huN : u ∈ N i := hS.1 i hi
  have hu1 : u ∈ usedPts μ I x := mem_used.2 ⟨i, hi, Or.inl rfl⟩
  have hu2 : μ i u ∈ usedPts μ I x := mem_used.2 ⟨i, hi, Or.inr rfl⟩
  have hsub : ∀ l, usedPts μ (I.erase l) x ⊆ usedPts μ I x := fun l y hy => by
    obtain ⟨i, hi, hy⟩ := mem_used.1 hy
    exact mem_used.2 ⟨i, mem_of_mem_erase hi, hy⟩
  set y := μ j u with hy
  set y' := μ j (μ i u) with hy'
  have hyu : y ∉ usedPts μ I x := (s1 u hu1).2
  have hyu' : y' ∉ usedPts μ I x := (s1 _ hu2).2
  have hyy : y ≠ y' := fun h => h3 i u huN (by
    have := congrArg (μ j) h
    rw [hy, hy', h2 j u (s1 u hu1).1, h2 j _ (s1 _ hu2).1] at this
    exact this.symm)
  -- the pairings `i` and `j` commute at `u`
  obtain ⟨p1, -⟩ := hS.exch h1 h2 h3 hcard hQ hj hi (Or.inl rfl)
  obtain ⟨-, p2⟩ := hS.exch h1 h2 h3 hcard hQ hj hi (Or.inr rfl)
  obtain ⟨hyN, hyi⟩ := p1 y (mem_union_left _ (by simp [hy, hu]))
  have hcomm : μ i y = y' := by
    have k := p2 y hyN (by
      rw [mem_union, mem_insert, mem_singleton]
      rintro ((h | h) | h)
      · exact hyu (by rw [h]; exact hu2)
      · exact hyy h
      · exact hyu (hsub i h))
    rw [mem_union, mem_insert, mem_singleton] at k hyi
    rcases k with (h | h) | h
    · exfalso
      have := congrArg (μ i) h
      rw [h2 i y hyN, h2 i _ huN] at this
      exact hyu (by rw [this]; exact hu1)
    · exact h
    · exact absurd (Or.inr h) hyi
  -- the pair of `i` can be replaced by `{y, y'}`
  have e1 : ∀ l ∈ I.erase i, Function.update x i y l = x l := fun l hl =>
    Function.update_of_ne (ne_of_mem_erase hl) _ _
  have hS' : Sel N μ I (Function.update x i y) := by
    have k := ((hS.mono (erase_subset i I)).add (notMem_erase i I) hyN (fun h => hyu (hsub i h))
      (by rw [hcomm]; exact fun h => hyu' (hsub i h))).1
    rwa [insert_erase hi] at k
  -- every other class pairs `u` with `y'`
  have key : ∀ l ∈ I, l ≠ i → u ∈ N l ∧ μ l u = y' := by
    intro l hl hli
    obtain ⟨q1, -⟩ := hS.exch h1 h2 h3 hcard hQ hj hl (Or.inl rfl)
    obtain ⟨-, q2⟩ := hS'.exch h1 h2 h3 hcard hQ hj hl (Or.inl rfl)
    rw [Function.update_of_ne hli] at q2
    have hil : i ∈ I.erase l := mem_erase.2 ⟨hli.symm, hi⟩
    have huR : u ∈ usedPts μ (I.erase l) x := mem_used.2 ⟨i, hil, Or.inl rfl⟩
    obtain ⟨huN', hul⟩ := q1 u (mem_union_right _ huR)
    have hlu : x l ∈ usedPts μ I x := mem_used.2 ⟨l, hl, Or.inl rfl⟩
    have k := q2 u huN' (by
      rw [mem_union, mem_insert, mem_singleton]
      rintro ((h | h) | h)
      · exact hS.not_mem hl (Or.inl h) huR
      · exact (s1 _ hlu).2 (by rw [← h]; exact hu1)
      · obtain ⟨r, hr, hr'⟩ := mem_used.1 h
        by_cases hri : r = i
        · subst hri
          rw [Function.update_self, hcomm] at hr'
          rcases hr' with h | h
          · exact hyu (by rw [← h]; exact hu1)
          · exact hyu' (by rw [← h]; exact hu1)
        · rw [Function.update_of_ne hri] at hr'
          exact hS.not_mem hi (Or.inl rfl) (mem_used.2 ⟨r, mem_erase.2 ⟨hri, mem_of_mem_erase hr⟩, hr'⟩))
    refine ⟨huN', ?_⟩
    rw [mem_union] at k hul
    rcases k with h | h
    · exact absurd (Or.inl h) hul
    obtain ⟨r, hr, hr'⟩ := mem_used.1 h
    by_cases hri : r = i
    · subst hri
      rw [Function.update_self, hcomm] at hr'
      refine hr'.resolve_left fun h => ?_
      exact hdiff l j (fun h => hj (by rw [← h]; exact hl)) u huN' (s1 u hu1).1 h
    · rw [Function.update_of_ne hri] at hr'
      exact absurd (Or.inr (mem_used.2 ⟨r, hr, hr'⟩)) hul
  obtain ⟨l, hl, l', hl', hne⟩ := one_lt_card.1 (show 1 < (I.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨n1, n2⟩ := key l (mem_of_mem_erase hl) (ne_of_mem_erase hl)
  obtain ⟨n3, n4⟩ := key l' (mem_of_mem_erase hl') (ne_of_mem_erase hl')
  exact hdiff l l' hne u n1 n3 (n2.trans n4.symm)

end

end Straight
