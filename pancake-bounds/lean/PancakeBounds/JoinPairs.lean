import PancakeBounds.JoinPlan
import PancakeBounds.JoinCount

/-!
# Choosing the joins

Towards `Batching → Joining` (Section 5 of Qin, Sun and Wang, arXiv 2612.29200). Free ends of the same cell
and of opposite signs are paired as long as possible, but only if they are far apart. Then no short cycle
contains a join, and few ends are left over.
-/

namespace Pancake.FT
open Finset

variable {α : Type}

/-- two pancakes with a link in `L` -/
def Adj (L : Links α) (a b : α) : Prop := ∃ s t, s((a, s), (b, t)) ∈ L

theorem Adj.symm {L : Links α} {a b : α} (h : Adj L a b) : Adj L b a := by
  obtain ⟨s, t, h⟩ := h; exact ⟨t, s, by rwa [Sym2.eq_swap]⟩
theorem Adj.of_mem {L : Links α} {e f : End α} (h : s(e, f) ∈ L) : Adj L e.1 f.1 := ⟨e.2, f.2, h⟩
theorem Adj.mono {L L' : Links α} (h : L ⊆ L') (a b : α) (hab : Adj L a b) : Adj L' a b := by
  obtain ⟨s, t, hab⟩ := hab; exact ⟨s, t, h hab⟩

theorem adj_card [Fintype α] {L : Links α} (h : Matching L) (a : α) : {b | Adj L a b}.ncard ≤ 2 := by
  classical
  let f : Bool → α := fun s => if h : ∃ f : End α, s((a, s), f) ∈ L then h.choose.1 else a
  have : {b | Adj L a b} ⊆ (↑(univ.image f) : Set α) := by
    rintro b ⟨s, t, hb⟩
    have hex : ∃ f : End α, s((a, s), f) ∈ L := ⟨_, hb⟩
    have e := h _ _ _ hex.choose_spec hb
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨s, by simp only [f, dif_pos hex, e]⟩
  refine (Set.ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_image_le.trans (by simp)

theorem adj_union_card [Fintype α] {L L' : Links α} {d d' : ℕ} (h : ∀ a, {b | Adj L a b}.ncard ≤ d)
    (h' : ∀ a, {b | Adj L' a b}.ncard ≤ d') (a : α) : {b | Adj (L ∪ L') a b}.ncard ≤ d + d' := by
  have : {b | Adj (L ∪ L') a b} ⊆ {b | Adj L a b} ∪ {b | Adj L' a b} := by
    rintro b ⟨s, t, hb | hb⟩
    · exact Or.inl ⟨s, t, hb⟩
    · exact Or.inr ⟨s, t, hb⟩
  exact (Set.ncard_le_ncard this (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (h a) (h' a)))

/-- where a new edge is used, take the walk up to its first and from its last use -/
theorem near_edge {A : α → α → Prop} {x y : α} {n : ℕ} {a b : α}
    (h : Near (fun u v => A u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) n a b) :
    Near A n a b ∨ ∃ u w n₁ n₂, (u = x ∨ u = y) ∧ (w = x ∨ w = y) ∧ n₁ + n₂ + 1 ≤ n ∧
      Near A n₁ a u ∧ Near A n₂ w b := by
  induction h with
  | refl n a => exact Or.inl (.refl n a)
  | @step n a u v _ h' ih =>
    rcases h' with h' | h'
    · rcases ih with ih | ⟨p, w, n₁, n₂, h1, h2, h3, h4, h5⟩
      · exact Or.inl (.step ih h')
      · exact Or.inr ⟨p, w, n₁, n₂ + 1, h1, h2, by omega, h4, .step h5 h'⟩
    · have hu : u = x ∨ u = y := h'.imp And.left And.left
      have hv : v = x ∨ v = y := (h'.imp And.right And.right).symm
      right
      rcases ih with ih | ⟨p, w, n₁, n₂, h1, h2, h3, h4, h5⟩
      · exact ⟨u, v, n, 0, hu, hv, by omega, ih, .refl 0 v⟩
      · exact ⟨p, v, n₁, 0, h1, hv, by omega, h4, .refl 0 v⟩

/-- no short cycle contains a link of `J` -/
def Far (Λ J : Links α) (g : ℕ) : Prop :=
  ∀ e f : End α, s(e, f) ∈ J → ¬ Near (Adj (Λ ∪ J \ {s(e, f)})) g e.1 f.1

theorem Far.insert {Λ J : Links α} {g : ℕ} (h : Far Λ J g) {e f : End α}
    (hef : ¬ Near (Adj (Λ ∪ J)) g e.1 f.1) : Far Λ (J ∪ {s(e, f)}) g := by
  have symm : ∀ L : Links α, ∀ x y, Adj L x y → Adj L y x := fun L x y h => h.symm
  intro a b hab hn
  by_cases hnew : s(a, b) = s(e, f)
  · have h1 : Near (Adj (Λ ∪ J)) g a.1 b.1 := by
      refine hn.mono' (Adj.mono ?_)
      rw [hnew]
      rintro l (hl | ⟨hl | hl, hl'⟩)
      · exact Or.inl hl
      · exact Or.inr hl
      · exact absurd hl hl'
    rcases Sym2.eq_iff.1 hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hef h1
    · exact hef (h1.symm (symm _))
  · have habJ : s(a, b) ∈ J := hab.resolve_right hnew
    have h1 : Near (fun u v => Adj (Λ ∪ J \ {s(a, b)}) u v ∨ (u = e.1 ∧ v = f.1) ∨ (u = f.1 ∧ v = e.1))
        g a.1 b.1 := by
      refine hn.mono' ?_
      rintro u v ⟨s, t, hl | ⟨hl | hl, hl'⟩⟩
      · exact Or.inl ⟨s, t, Or.inl hl⟩
      · exact Or.inl ⟨s, t, Or.inr ⟨hl, hl'⟩⟩
      · right
        have hl : s((u, s), (v, t)) = s(e, f) := hl
        rcases Sym2.eq_iff.1 hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hsub : Λ ∪ J \ {s(a, b)} ⊆ Λ ∪ J := by
      rintro l (hl | hl)
      · exact Or.inl hl
      · exact Or.inr hl.1
    have hedge : Adj (Λ ∪ J) a.1 b.1 := .of_mem (Or.inr habJ)
    -- the way round through the old join
    have around : ∀ u w n₁ n₂, n₁ + n₂ + 1 ≤ g → Near (Adj (Λ ∪ J \ {s(a, b)})) n₁ a.1 u →
        Near (Adj (Λ ∪ J \ {s(a, b)})) n₂ w b.1 → Near (Adj (Λ ∪ J)) g u w := by
      intro u w n₁ n₂ hn h2 h3
      have h4 := (h2.mono' (Adj.mono hsub)).symm (symm _)
      have h5 := (h3.mono' (Adj.mono hsub)).symm (symm _)
      exact ((h4.step hedge).trans h5).le (by omega)
    rcases near_edge h1 with h1 | ⟨u, w, n₁, n₂, hu, hw, hn, h2, h3⟩
    · exact h a b habJ h1
    · by_cases huw : u = w
      · subst huw
        exact h a b habJ ((h2.trans h3).le (by omega))
      · have h4 := around u w n₁ n₂ hn h2 h3
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · exact huw rfl
        · exact hef h4
        · exact hef (h4.symm (symm _))
        · exact huw rfl

/-- **The joins.** -/
theorem exists_joins [Fintype α] [DecidableEq α] {κ : Type} [Fintype κ] [DecidableEq κ] (Λ : Links α)
    (d g : ℕ) (hd : ∀ a, {b | Adj Λ a b}.ncard ≤ d) (Z : Finset (End α)) (cell : End α → κ)
    (sg : End α → Bool) (err : κ → ℕ)
    (herr : ∀ c, |((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card| ≤ err c) :
    ∃ J : Links α, (∀ l ∈ J, ∃ e f, l = s(e, f) ∧ e ∈ Z ∧ f ∈ Z ∧ cell e = cell f ∧ sg e = true ∧
        sg f = false) ∧ Matching J ∧ Far Λ J g ∧
      Z.card ≤ 2 * J.ncard + (Fintype.card κ * (4 * (d + 3) ^ g) + ∑ c, err c) := by
  classical
  let Inv : Links α → Finset (End α) → Prop := fun J U =>
    (∀ l ∈ J, ∃ e f, l = s(e, f) ∧ e ∈ Z ∧ f ∈ Z ∧ cell e = cell f ∧ sg e = true ∧ sg f = false) ∧
    Matching J ∧ Far Λ J g ∧ U ⊆ Z ∧ (∀ e ∈ U, ∀ f, s(e, f) ∉ J) ∧ Z.card = U.card + 2 * J.ncard ∧
    ∀ c, ((U.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (U.filter fun e => cell e = c ∧ sg e = false).card =
      ((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card
  have h0 : ∃ n, ∃ J U, Inv J U ∧ U.card = n :=
    ⟨Z.card, ∅, Z, ⟨by simp, by intro e f g h; exact absurd h (by simp), by
      intro e f h; exact absurd h (by simp), subset_rfl, by simp, by simp, fun c => rfl⟩, rfl⟩
  obtain ⟨J, U, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := Nat.find_spec h0
  have hmin : ∀ J' U', Inv J' U' → U.card ≤ U'.card := fun J' U' h =>
    h8 ▸ Nat.find_min' h0 ⟨J', U', h, rfl⟩
  -- free ends that fit are near each other
  have hnear : ∀ e ∈ U, ∀ f ∈ U, cell e = cell f → sg e = true → sg f = false →
      Near (Adj (Λ ∪ J)) g e.1 f.1 := by
    intro e he f hf hc hse hsf
    by_contra hfar
    have hne : e ≠ f := by rintro rfl; rw [hse] at hsf; cases hsf
    have hcard : (U \ {e, f}).card + 2 = U.card := by
      have : ({e, f} : Finset (End α)) ⊆ U := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← card_sdiff_add_card_eq_card this, card_pair hne]
    have hnew : s(e, f) ∉ J := h5 e he f
    have := hmin (J ∪ {s(e, f)}) (U \ {e, f}) ⟨?_, ?_, h3.insert hfar, sdiff_subset.trans h4, ?_, ?_, ?_⟩
    · omega
    · rintro l (hl | rfl)
      · exact h1 l hl
      · exact ⟨e, f, rfl, h4 he, h4 hf, hc, hse, hsf⟩
    · have key : ∀ x y z : End α, s(x, y) ∈ J → s(x, z) = s(e, f) → False := by
        intro x y z hxy hxz
        rcases Sym2.eq_iff.1 hxz with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h5 _ he _ hxy
        · exact h5 _ hf _ hxy
      rintro x y z (hy | hy) (hz | hz)
      · exact h2 x y z hy hz
      · exact (key x y z hy hz).elim
      · exact (key x z y hz hy).elim
      · have : s(x, y) = s(x, z) := hy.trans hz.symm
        rcases Sym2.eq_iff.1 this with ⟨-, h⟩ | ⟨h, h'⟩
        · exact h
        · rw [h', h]
    · intro x hx y hxy
      obtain ⟨hxU, hx2⟩ := mem_sdiff.1 hx
      rcases hxy with hxy | hxy
      · exact h5 x hxU y hxy
      · have hxy : s(x, y) = s(e, f) := hxy
        rcases Sym2.eq_iff.1 hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hx2
    · have : (J ∪ {s(e, f)}).ncard = J.ncard + 1 := by
        rw [Set.union_singleton, Set.ncard_insert_of_notMem hnew (Set.toFinite _)]
      rw [this]; omega
    · intro c
      rw [← h7 c]
      by_cases hcc : cell e = c
      · have e1 : U.filter (fun x => cell x = c ∧ sg x = true) =
            insert e ((U \ {e, f}).filter fun x => cell x = c ∧ sg x = true) := by
          ext x
          simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨a1, a2, a3⟩
            by_cases hx : x = e
            · exact Or.inl hx
            · refine Or.inr ⟨⟨a1, ?_⟩, a2, a3⟩
              rintro (h | rfl)
              · exact hx h
              · rw [hsf] at a3; cases a3
          · rintro (rfl | ⟨⟨a1, -⟩, a2⟩)
            · exact ⟨he, hcc, hse⟩
            · exact ⟨a1, a2⟩
        have e2 : U.filter (fun x => cell x = c ∧ sg x = false) =
            insert f ((U \ {e, f}).filter fun x => cell x = c ∧ sg x = false) := by
          ext x
          simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨a1, a2, a3⟩
            by_cases hx : x = f
            · exact Or.inl hx
            · refine Or.inr ⟨⟨a1, ?_⟩, a2, a3⟩
              rintro (rfl | h)
              · rw [hse] at a3; cases a3
              · exact hx h
          · rintro (rfl | ⟨⟨a1, -⟩, a2⟩)
            · exact ⟨hf, hc ▸ hcc, hsf⟩
            · exact ⟨a1, a2⟩
        rw [e1, e2, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp)]
        push_cast; ring
      · have e1 : ∀ b, (U \ {e, f}).filter (fun x => cell x = c ∧ sg x = b) =
            U.filter fun x => cell x = c ∧ sg x = b := by
          intro b
          ext x
          simp only [mem_filter, mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨a1, -⟩, a2⟩; exact ⟨a1, a2⟩
          · rintro ⟨a1, a2, a3⟩
            refine ⟨⟨a1, ?_⟩, a2, a3⟩
            rintro (rfl | rfl)
            · exact hcc a2
            · exact hcc (hc.trans a2)
        rw [e1, e1]
  have hball : ∀ a, {b | Near (Adj (Λ ∪ J)) g a b}.ncard ≤ (d + 3) ^ g :=
    ball_card (d + 2) (adj_union_card hd (adj_card h2)) g
  have hends : ∀ (V : Finset (End α)) (a : α), (∀ e ∈ V, Near (Adj (Λ ∪ J)) g a e.1) →
      V.card ≤ 2 * (d + 3) ^ g := by
    intro V a hV
    let W : Finset α := univ.filter fun b => Near (Adj (Λ ∪ J)) g a b
    have hW : W.card ≤ (d + 3) ^ g := by
      have := hball a
      rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
    have : V ⊆ W ×ˢ univ := fun e he => mem_product.2 ⟨by simpa [W] using hV e he, mem_univ _⟩
    refine (card_le_card this).trans ?_
    rw [card_product]; simp; omega
  have hcell : ∀ c, (U.filter fun e => cell e = c).card ≤ 4 * (d + 3) ^ g + err c := by
    intro c
    set Pc := U.filter fun e => cell e = c ∧ sg e = true
    set Nc := U.filter fun e => cell e = c ∧ sg e = false
    have hsum : (U.filter fun e => cell e = c).card = Pc.card + Nc.card := by
      rw [← card_filter_add_card_filter_not (s := U.filter fun e => cell e = c) (fun e => sg e = true),
        filter_filter, filter_filter]
      simp [Pc, Nc]
    have hd1 : |(Pc.card : ℤ) - Nc.card| ≤ err c := by rw [h7 c]; exact herr c
    rw [abs_le] at hd1
    by_cases hP : Pc.Nonempty
    · by_cases hN : Nc.Nonempty
      · obtain ⟨e, he⟩ := hP
        obtain ⟨f, hf⟩ := hN
        obtain ⟨a1, a2, a3⟩ := mem_filter.1 he
        obtain ⟨b1, b2, b3⟩ := mem_filter.1 hf
        have c1 := hends Nc e.1 fun x hx => by
          obtain ⟨x1, x2, x3⟩ := mem_filter.1 hx
          exact hnear e a1 x x1 (a2.trans x2.symm) a3 x3
        have c2 := hends Pc f.1 fun x hx => by
          obtain ⟨x1, x2, x3⟩ := mem_filter.1 hx
          exact (hnear x x1 f b1 (x2.trans b2.symm) x3 b3).symm (fun _ _ h => h.symm)
        omega
      · rw [not_nonempty_iff_eq_empty] at hN
        rw [hN] at hd1 hsum; simp at hd1 hsum; omega
    · rw [not_nonempty_iff_eq_empty] at hP
      rw [hP] at hd1 hsum; simp at hd1 hsum; omega
  refine ⟨J, h1, h2, h3, ?_⟩
  have hU : U.card ≤ Fintype.card κ * (4 * (d + 3) ^ g) + ∑ c, err c := by
    rw [card_eq_sum_card_fiberwise (f := cell) (t := univ) (fun _ _ => mem_univ _)]
    refine (sum_le_sum fun c _ => hcell c).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  omega

end Pancake.FT
