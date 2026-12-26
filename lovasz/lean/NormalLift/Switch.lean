import NormalLift.Tree
import PathTheorem.Main

/-! Switching hexagons that alternate with a 2-factor of the Cayley graph. The points are the cycles
of the 2-factor. -/

open TheoremD

namespace NormalLift

universe u
variable {G : Type u} [Group G] {a b c : G}

/-- The six vertices of the hexagon of `e`, written with the two letters `o` and `u`. -/
def hexa (o u e : G) : Set G := {e, e * u, e * o, e * o * u, e * u * o, e * u * o * u}

lemma mem_hexa {o u e g : G} : g ∈ hexa o u e ↔ g = e ∨ g = e * u ∨ g = e * o ∨ g = e * o * u ∨
    g = e * u * o ∨ g = e * u * o * u := by simp [hexa]

/-- `{o, u} = {a, b}`. -/
def Two (a b o u : G) : Prop := (o = a ∧ u = b) ∨ (o = b ∧ u = a)

/-- Around the hexagon of `e` the 2-factor leaves out exactly the edges of colour `o`. -/
structure Alt (a b : G) (col : G → G) (o u e : G) : Prop where
  two : Two a b o u
  col : ∀ g ∈ hexa o u e, col g = o

section Hexagon
variable {o u : G} (I : Invs a b c) (hbr : a * b * a = b * a * b) (h2 : Two a b o u)
include I hbr h2

lemma Two.facts : o * o = 1 ∧ u * u = 1 ∧ o * u * o = u * o * u ∧ o ≠ u ∧ o ≠ c ∧ u ≠ c := by
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨I.a2, I.b2, hbr, I.ab, I.ac, I.bc⟩
  · exact ⟨I.b2, I.a2, hbr.symm, I.ab.symm, I.bc, I.ac⟩

lemma hexa_right {e g : G} (hg : g ∈ hexa o u e) : g * o ∈ hexa o u e ∧ g * u ∈ hexa o u e := by
  obtain ⟨oo, uu, hou, -⟩ := Two.facts I hbr h2
  have e1 : ∀ g : G, g * o * o = g := fun g => by rw [mul_assoc, oo, mul_one]
  have e2 : ∀ g : G, g * u * u = g := fun g => by rw [mul_assoc, uu, mul_one]
  have e3 : ∀ g : G, g * o * u * o = g * u * o * u := fun g => by
    simpa only [mul_assoc] using congrArg (g * ·) hou
  rw [mem_hexa] at hg
  rw [mem_hexa, mem_hexa]
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e1, e2, e3, true_or, or_true, and_self]

end Hexagon

/-- The cycles of the 2-factor. -/
abbrev Pt (a b c : G) (col : G → G) : Type u := (fac a b c col).ConnectedComponent

/-- The cycle through `g`. -/
abbrev pt (a b c : G) (col : G → G) (g : G) : Pt a b c col :=
  (fac a b c col).connectedComponentMk g

lemma pt_eq {col : G → G} {g h : G} :
    pt a b c col g = pt a b c col h ↔ (fac a b c col).Reachable g h :=
  SimpleGraph.ConnectedComponent.eq

/-- A letter other than the one left out leads to a neighbour on the same cycle. -/
lemma pt_step (I : Invs a b c) {col : G → G} (hv : Valid a b c col) {s g : G}
    (hs : s = a ∨ s = b ∨ s = c) (h : s ≠ col g) : pt a b c col (g * s) = pt a b c col g :=
  (pt_eq.2 (I.adj hv hs g h).reachable).symm

/-- An index: a vertex with the two letters. -/
abbrev Idx (G : Type u) : Type u := G × G × G

/-- `R` joins the three cycles at every hexagon in `T`. -/
def Joined (a b c : G) (col : G → G) (T : Finset (Idx G)) (R : Setoid (Pt a b c col)) : Prop :=
  ∀ i ∈ T, R (pt a b c col i.1) (pt a b c col (i.1 * i.2.1)) ∧
    R (pt a b c col i.1) (pt a b c col (i.1 * i.2.2 * i.2.1))

/-- What we know after switching the hexagons in `T`. -/
structure Good (a b c : G) (col : G → G) (T : Finset (Idx G)) (col' : G → G) : Prop where
  valid : Valid a b c col'
  keep : ∀ g h, (fac a b c col).Reachable g h → (fac a b c col').Reachable g h
  joins : ∀ i ∈ T, (fac a b c col').Reachable i.1 (i.1 * i.2.1) ∧
    (fac a b c col').Reachable i.1 (i.1 * i.2.2 * i.2.1)
  /-- where a vertex was switched, the new edge joins points of the triples -/
  free : ∀ g, col' g = col g ∨ ∀ R, Joined a b c col T R →
    R (pt a b c col g) (pt a b c col (g * col g))
  hc : ∀ g, col' g = c ↔ col g = c

open Classical in
/-- Switching one more hexagon whose three cycles are different. -/
lemma Good.insert [Finite G] (I : Invs a b c) (hbr : a * b * a = b * a * b) {col : G → G}
    (hv : Valid a b c col) {T : Finset (Idx G)} {col' : G → G} (hG : Good a b c col T col')
    {o u e : G} (hA : Alt a b col o u e) {L : Type*} (f : Pt a b c col → L)
    (hf : Joined a b c col T (Setoid.ker f)) (h1 : f (pt a b c col e) ≠ f (pt a b c col (e * o)))
    (h2 : f (pt a b c col e) ≠ f (pt a b c col (e * u * o)))
    (h3 : f (pt a b c col (e * o)) ≠ f (pt a b c col (e * u * o))) :
    ∃ col'', Good a b c col (insert (e, o, u) T) col'' := by
  obtain ⟨oo, uu, hou, nou, noc, nuc⟩ := Two.facts I hbr hA.two
  have ho : o = a ∨ o = b ∨ o = c := by rcases hA.two with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hu : u = a ∨ u = b ∨ u = c := by rcases hA.two with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have e1 : ∀ g : G, g * o * o = g := fun g => by rw [mul_assoc, oo, mul_one]
  have e2 : ∀ g : G, g * u * u = g := fun g => by rw [mul_assoc, uu, mul_one]
  have e3 : ∀ g : G, g * o * u * o = g * u * o * u := fun g => by
    simpa only [mul_assoc] using congrArg (g * ·) hou
  set X := hexa o u e with hX
  have hXo : ∀ g ∈ X, g * o ∈ X := fun g hg => (hexa_right I hbr hA.two hg).1
  have hXu : ∀ g ∈ X, g * u ∈ X := fun g hg => (hexa_right I hbr hA.two hg).2
  have hpu : ∀ g ∈ X, pt a b c col (g * u) = pt a b c col g := fun g hg =>
    pt_step I hv hu (by rw [hA.col g hg]; exact nou.symm)
  have p1 : pt a b c col (e * u) = pt a b c col e := hpu _ (mem_hexa.2 (by simp))
  have p2 : pt a b c col (e * o * u) = pt a b c col (e * o) := hpu _ (mem_hexa.2 (by simp))
  have p3 : pt a b c col (e * u * o * u) = pt a b c col (e * u * o) := hpu _ (mem_hexa.2 (by simp))
  have hfX : ∀ g ∈ X, f (pt a b c col g) ≠ f (pt a b c col (g * o)) := by
    intro g hg
    rw [hX, mem_hexa] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · rw [p1]; exact h2
    · rw [e1]; exact h1.symm
    · rw [e3, p2, p3]; exact h3
    · rw [e1, p1]; exact h2.symm
    · rw [← e3, e1, p2, e3, p3]; exact h3.symm
  have hcol' : ∀ g ∈ X, col' g = o := by
    intro g hg
    rcases hG.free g with h | h
    · rw [h, hA.col g hg]
    · have := h _ hf
      rw [hA.col g hg] at this
      exact absurd this (hfX g hg)
  let col'' : G → G := fun g => if g ∈ X then u else col' g
  have hin : ∀ g ∈ X, col'' g = u := fun g hg => by simp only [col'', ite_eq_left hg]
  have hout : ∀ g, g ∉ X → col'' g = col' g := fun g hg => by simp only [col'', ite_eq_right hg]
  have hv'' : Valid a b c col'' := by
    intro g
    by_cases hg : g ∈ X
    · rw [hin g hg]; exact ⟨hu, hin _ (hXu g hg)⟩
    · rw [hout g hg]
      refine ⟨(hG.valid g).1, ?_⟩
      by_cases hg' : g * col' g ∈ X
      · exfalso
        have h4 := (hG.valid g).2
        rw [hcol' _ hg'] at h4
        have := hXo _ hg'
        rw [← h4, e1] at this
        exact hg this
      · rw [hout _ hg', (hG.valid g).2]
  have hlab : ∀ g h, (fac a b c col').Adj g h → f (pt a b c col g) = f (pt a b c col h) := by
    intro g h hadj
    obtain ⟨s, hs, rfl, hs1, -⟩ := Invs.adj_iff hadj
    by_cases hsc : s = col g
    · rcases hG.free g with h4 | h4
      · exact absurd (hsc.trans h4.symm) hs1
      · rw [hsc]; exact h4 _ hf
    · rw [pt_step I hv hs hsc]
  have hlost : ∀ g h, (fac a b c col').Adj g h → ¬ (fac a b c col'').Adj g h →
      g ∈ X ∧ h = g * u := by
    intro g h hadj hn
    obtain ⟨s, hs, rfl, hs1, -⟩ := Invs.adj_iff hadj
    have h4 : s = col'' g := by
      by_contra h
      exact hn (I.adj hv'' hs g h)
    by_cases hg : g ∈ X
    · rw [hin g hg] at h4; exact ⟨hg, by rw [h4]⟩
    · rw [hout g hg] at h4; exact absurd h4 hs1
  have hsame : ∀ g ∈ X, ∀ g' ∈ X, f (pt a b c col g) = f (pt a b c col g') →
      g' = g ∨ g' = g * u := by
    intro g hg g' hg' h
    rw [hX, mem_hexa] at hg hg'
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hg' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [p1, p2, p3] at h) <;>
      first
        | exact absurd h h1
        | exact absurd h h2
        | exact absurd h h3
        | exact absurd h.symm h1
        | exact absurd h.symm h2
        | exact absurd h.symm h3
        | simp [e2]
  have hkeep : ∀ g h, (fac a b c col').Reachable g h → (fac a b c col'').Reachable g h := by
    intro g h hgh
    refine reach_of_toggle (I.isCycles hG.valid) (fun g => f (pt a b c col g)) hlab ?_ hgh
    intro g h g' h' h4 h5 h6 h7 h8
    obtain ⟨hg, rfl⟩ := hlost g h h4 h5
    obtain ⟨hg', rfl⟩ := hlost g' h' h6 h7
    rcases hsame g hg g' hg' h8 with rfl | rfl
    · rfl
    · rw [e2]; exact Sym2.eq_swap
  have hnew : ∀ g ∈ X, (fac a b c col'').Reachable g (g * o) := fun g hg =>
    (I.adj hv'' ho g (by rw [hin g hg]; exact nou)).reachable
  have hold : ∀ g h, (fac a b c col).Reachable g h → (fac a b c col'').Reachable g h :=
    fun g h h4 => hkeep _ _ (hG.keep _ _ h4)
  refine ⟨col'', hv'', hold, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨hnew _ (mem_hexa.2 (by simp)),
        (hold _ _ (pt_eq.1 p1.symm)).trans (hnew _ (mem_hexa.2 (by simp)))⟩
    · exact ⟨hkeep _ _ (hG.joins i hi).1, hkeep _ _ (hG.joins i hi).2⟩
  · intro g
    by_cases hg : g ∈ X
    · right
      intro R hR
      obtain ⟨r1, r2⟩ := hR (e, o, u) (Finset.mem_insert_self _ _)
      have r1 : R (pt a b c col e) (pt a b c col (e * o)) := r1
      have r2 : R (pt a b c col e) (pt a b c col (e * u * o)) := r2
      rw [hA.col g hg]
      rw [hX, mem_hexa] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact r1
      · rw [p1]; exact r2
      · rw [e1]; exact R.symm r1
      · rw [e3, p2, p3]; exact R.trans (R.symm r1) r2
      · rw [e1, p1]; exact R.symm r2
      · rw [← e3, e1, p2, e3, p3]; exact R.trans (R.symm r2) r1
    · rw [hout g hg]
      exact (hG.free g).imp id fun h R hR => h R fun i hi => hR i (Finset.mem_insert_of_mem hi)
  · intro g
    by_cases hg : g ∈ X
    · rw [hin g hg, hA.col g hg]; exact ⟨fun h => absurd h nuc, fun h => absurd h noc⟩
    · rw [hout g hg]; exact hG.hc g

/-- **Switching a tree of alternating hexagons gives one cycle.** -/
lemma switch_tree [Finite G] (I : Invs a b c) (hbr : a * b * a = b * a * b) {col : G → G}
    (hv : Valid a b c col) [Fintype (Pt a b c col)] {ι : Type u} (v o u : ι → G)
    (hA : ∀ i, Alt a b col (o i) (u i) (v i)) (S : Finset ι)
    (hS : IsTree (fun i => pt a b c col (v i)) (fun i => pt a b c col (v i * o i))
      (fun i => pt a b c col (v i * u i * o i)) S) :
    ∃ col', Valid a b c col' ∧ (∀ g, col' g = c ↔ col g = c) ∧
      ∀ g h, (fac a b c col').Reachable g h := by
  classical
  -- a tree is independent: each triple is separated by a labelling that is constant on the others
  have hind : ∀ e ∈ S, ∃ f : Pt a b c col → ℚ,
      (f (pt a b c col (v e)) = 0 ∧ f (pt a b c col (v e * o e)) = 1 ∧
        f (pt a b c col (v e * u e * o e)) = 2) ∧
      ∀ i ∈ S, i ≠ e → f (pt a b c col (v i * o i)) = f (pt a b c col (v i)) ∧
        f (pt a b c col (v i * u i * o i)) = f (pt a b c col (v i)) := by
    intro e he
    have hr : Module.finrank ℚ (Parity.pairSpan ℚ
        (PathTheorem.dl (F := ℚ) (fun i => pt a b c col (v i)) fun i => pt a b c col (v i * o i))
        (PathTheorem.dl (fun i => pt a b c col (v i)) fun i => pt a b c col (v i * u i * o i)) S)
        = 2 * S.card := by
      have h1 := Parity.finrank_pairSpan_le (F := ℚ)
        (PathTheorem.dl (F := ℚ) (fun i => pt a b c col (v i)) fun i => pt a b c col (v i * o i))
        (PathTheorem.dl (fun i => pt a b c col (v i)) fun i => pt a b c col (v i * u i * o i)) S
      have h2 := dim_add (Parity.pairSpan ℚ
        (PathTheorem.dl (F := ℚ) (fun i => pt a b c col (v i)) fun i => pt a b c col (v i * o i))
        (PathTheorem.dl (fun i => pt a b c col (v i)) fun i => pt a b c col (v i * u i * o i)) S)
      have h3 := finrank_zeros_le hS.2
      have h4 := hS.1
      omega
    obtain ⟨f, ⟨h1, h2⟩, h3⟩ := PathTheorem.prescribe_one hr he 1 2
    simp only [PathTheorem.dl_apply] at h1 h2 h3
    refine ⟨fun p => f p - f (pt a b c col (v e)), ⟨sub_self _, h1, h2⟩, fun i hi hne => ?_⟩
    obtain ⟨h4, h5⟩ := h3 i hi hne
    exact ⟨by linear_combination h4, by linear_combination h5⟩
  have key : ∀ T : Finset ι, T ⊆ S → ∃ col',
      Good a b c col (T.image fun i => (v i, o i, u i)) col' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col, hv, fun _ _ h => h, by simp, fun _ => Or.inl rfl, fun _ => Iff.rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col', hG⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨f, ⟨h1, h2, h3⟩, h4⟩ := hind e (hT (Finset.mem_insert_self _ _))
      rw [Finset.image_insert]
      refine hG.insert I hbr hv (hA e) f ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        obtain ⟨h5, h6⟩ := h4 i (hT (Finset.mem_insert_of_mem hi)) fun h => he (h ▸ hi)
        exact ⟨h5.symm, h6.symm⟩
      · rw [h1, h2]; norm_num
      · rw [h1, h3]; norm_num
      · rw [h2, h3]; norm_num
  obtain ⟨col', hG⟩ := key S subset_rfl
  refine ⟨col', hG.valid, hG.hc, fun g h => ?_⟩
  let R : Setoid (Pt a b c col) :=
    { r := fun p q => ∀ g h, pt a b c col g = p → pt a b c col h = q → (fac a b c col').Reachable g h
      iseqv := ⟨fun p g h hg hh => hG.keep _ _ (pt_eq.1 (hg.trans hh.symm)),
        fun h g g' hg hg' => (h g' g hg' hg).symm, fun {p q r} h h' g g' hg hg' => by
          obtain ⟨k, hk⟩ := q.exists_rep
          exact (h g k hg hk).trans (h' k g' hk hg')⟩ }
  refine hS.2 R (fun i hi => ?_) (pt a b c col g) (pt a b c col h) g h rfl rfl
  obtain ⟨h1, h2⟩ := hG.joins (v i, o i, u i) (Finset.mem_image_of_mem _ hi)
  exact ⟨fun g h hg hh => (hG.keep _ _ (pt_eq.1 hg)).trans (h1.trans (hG.keep _ _ (pt_eq.1 hh.symm))),
    fun g h hg hh => (hG.keep _ _ (pt_eq.1 hg)).trans (h2.trans (hG.keep _ _ (pt_eq.1 hh.symm)))⟩

end NormalLift
