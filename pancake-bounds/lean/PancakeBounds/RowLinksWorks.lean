import PancakeBounds.RowLinks
import PancakeBounds.PlanWorks

/-!
# A row with several links on a real stack

`spaced_works`: if the cuts of a row that carry a link are pairwise at least three visits apart, and none
carries two, then the row works in both directions.
-/

namespace Pancake.FT
open Pancake.Rows
variable {α : Type}

/-- the slots `x` and `y` of the row are joined by an uncut piece -/
def Linked (G : Links α) (r : Row α) (x y : Slot (Fin r.length)) : Prop :=
  x.1 ≠ y.1 ∧ SamePiece (G \ cuts r) (slot r x).1 (slot r y).1

/-- the cuts with a link are at least three visits apart, and each has only one link -/
def Spaced (G : Links α) (r : Row α) : Prop :=
  (∀ x y x' y', Linked G r x y → Linked G r x' y' → x.1 < x'.1 → x.1.val + 3 ≤ x'.1.val) ∧
  ∀ x y x' y', Linked G r x y → Linked G r x' y' → x.1 = x'.1 → x = x'

theorem finRange_split {n : ℕ} {V W : List (Fin n)} {t : Fin n} (h : List.finRange n = V ++ t :: W) :
    ∀ i (hi : i < W.length), (W[i]).val = t.val + 1 + i := by
  intro i hi
  have h1 : V.length = t.val := by
    have : (List.finRange n)[V.length]'(by rw [h]; simp) = t := by simp [h]
    simpa using congrArg Fin.val this
  have h2 : (List.finRange n)[V.length + (i + 1)]'(by rw [h]; simp; omega) = W[i] := by
    simp [h, List.getElem_append_right]
  have := congrArg Fin.val h2
  simp at this; omega

theorem Linked.symm {G : Links α} {r : Row α} {x y : Slot (Fin r.length)} (h : Linked G r x y) :
    Linked G r y x := ⟨h.1.symm, h.2.symm⟩

theorem spaced_forward [DecidableEq α] {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G)
    {r : Row α} (hc : cuts r ⊆ G) (hn : (r.map cut).Nodup) (hs : Spaced G r) : Works G r := by
  classical
  have hM := matching_of_realizes hT hG
  have hv : ∀ i, i ∈ List.finRange r.length := fun i => List.mem_finRange i
  have hr := row_slot r
  have hcu := fun i b => (slot_link (slot r) hv i b).2
  rw [hr] at hcu
  have hi : Function.Injective (slot r) := slots_injective hM (slot r) hv (by rwa [hr]) (by rwa [hr])
  have hfr : ∀ z, Free (G \ cuts r) (slot r z) := by
    rintro ⟨i, b⟩ f ⟨h1, h2⟩
    exact h2 (by rw [hM.1 _ _ _ h1 (hc (hcu i b))]; exact hcu i b)
  have uniq : ∀ x y y', Linked G r x y → Linked G r x y' → y = y' := fun x y y' h h' =>
    hi (free_unique ⟨fun e f g h h' => hM.1 e f g h.1 h'.1, fun e h => hM.2 e h.1⟩ (hfr x) (hfr y) (hfr y')
      (fun e => h.1 (by rw [hi e])) (fun e => h'.1 (by rw [hi e])) h.2 h'.2)
  let P : Fin r.length → Bool × Slot (Fin r.length) → Prop := fun t p =>
    Linked G r (t, p.1) p.2 ∧ t < p.2.1
  let f : Fin r.length → Option (Bool × Slot (Fin r.length)) := fun t =>
    if h : ∃ p, P t p then some h.choose else none
  have f1 : ∀ t p, f t = some p → P t p := by
    intro t p h
    by_cases h' : ∃ p, P t p
    · have e : f t = some h'.choose := dite_eq_left h'
      rw [e] at h; cases h; exact h'.choose_spec
    · have e : f t = none := dite_eq_right h'
      rw [e] at h; cases h
  have f2 : ∀ x y, Linked G r x y → x.1 < y.1 → f x.1 = some (x.2, y) := by
    intro x y h hlt
    have h' : ∃ p, P x.1 p := ⟨(x.2, y), h, hlt⟩
    have h3 := h'.choose_spec
    have h4 : (x.1, h'.choose.1) = x := hs.2 _ _ _ _ h3.1 h rfl
    have h5 : h'.choose.1 = x.2 := congrArg Prod.snd h4
    have h6 : h'.choose.2 = y := uniq x _ _ (by have := h3.1; rwa [h4] at this) h
    have e : f x.1 = some h'.choose := dite_eq_left h'
    rw [e]; exact congrArg some (Prod.ext h5 h6)
  obtain ⟨L, h1, h2⟩ := far_links f
    (fun t t' b b' s h h' => congrArg Prod.fst (uniq s _ _ (f1 _ _ h).1.symm (f1 _ _ h').1.symm))
    (fun t b s b' s' h h' e => by
      have g1 := (f1 _ _ h); have g2 := (f1 _ _ h')
      have g3 : (s.1, b') = s := Prod.ext rfl e
      have g4 := uniq s _ _ g1.1.symm (by simpa [g3] using g2.1)
      have g5 := g1.2; have g6 := g2.2
      simp only at g5 g6
      rw [← g4] at g6
      exact absurd (g5.trans g6) (lt_irrefl _))
    (List.finRange r.length) (List.nodup_finRange _) (by
      intro V t W b s hV h
      have g := f1 _ _ h
      have g3 := hs.1 _ _ _ _ g.1 g.1.symm g.2
      simp only at g3
      have hW := finRange_split hV
      have hl : V.length + W.length + 1 = r.length := by
        have := congrArg List.length hV; simp at this; omega
      have hVl : V.length = t.val := by
        have : (List.finRange r.length)[V.length]'(by rw [hV]; simp) = t := by simp [hV]
        simpa using congrArg Fin.val this
      have hsl := s.1.isLt
      match W, hW, hl with
      | [], _, hl => simp at hl; omega
      | [_], _, hl => simp at hl; omega
      | u :: u' :: W', hW, hl =>
        have q1 : u.val = t.val + 1 := hW 0 (by simp)
        have q2 : u'.val = t.val + 2 := hW 1 (by simp)
        have quiet : ∀ w : Fin r.length, t.val < w.val → w.val < t.val + 3 → f w = none := by
          intro w w1 w2
          cases hw : f w with
          | none => rfl
          | some p =>
            have := hs.1 _ _ _ _ g.1 (f1 _ _ hw).1 w1
            simp only at this; omega
        refine ⟨u, u', W', rfl, quiet u (by omega) (by omega), quiet u' (by omega) (by omega), ?_⟩
        simp only [List.length_cons] at hl
        have q3 := hW (s.1.val - t.val - 1) (by simp; omega)
        have q4 : (u :: u' :: W')[s.1.val - t.val - 1]'(by simp; omega) = s.1 := Fin.ext (by omega)
        obtain ⟨k, hk⟩ : ∃ k, s.1.val - t.val - 1 = k + 2 := ⟨s.1.val - t.val - 3, by omega⟩
        simp only [hk, List.getElem_cons_succ] at q4
        rw [← q4]; exact List.getElem_mem _)
  refine works_of_arrangement hT hG hc hn L h1 fun x y hxy h => ?_
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact h2 x.1 (hv _) _ _ (f2 x y ⟨hxy, h⟩ hlt)
  · exact (h2 y.1 (hv _) _ _ (f2 y x ⟨hxy.symm, h.symm⟩ hlt)).symm

/-- the place of a slot in the row read backwards -/
def turnSlot (r : Row α) (x : Slot (Fin (back r).length)) : Slot (Fin r.length) :=
  (⟨r.length - 1 - x.1.val, by have := x.1.isLt; simp [back] at this; omega⟩, !x.2)

theorem back_get (r : Row α) (i : ℕ) (hi : i < (back r).length) :
    (back r)[i] = (r[r.length - 1 - i]'(by simp [back] at hi; omega)).swap := by
  simp [back, List.getElem_reverse]

theorem slot_turn (r : Row α) (x : Slot (Fin (back r).length)) : slot r (turnSlot r x) = slot (back r) x := by
  obtain ⟨i, b⟩ := x
  have h : (back r)[i] = (r[r.length - 1 - i.val]'(by have := i.isLt; simp [back] at this; omega)).swap :=
    back_get r i.val i.isLt
  cases b <;> simp only [slot, turnSlot, h] <;> rfl

theorem Spaced.back {G : Links α} {r : Row α} (h : Spaced G r) : Spaced G (back r) := by
  have hl : (FT.back r).length = r.length := by simp [FT.back]
  have key : ∀ x y, Linked G (FT.back r) x y → Linked G r (turnSlot r x) (turnSlot r y) := by
    rintro x y ⟨h1, h2⟩
    refine ⟨fun e => h1 (Fin.ext ?_), ?_⟩
    · have := congrArg Fin.val e
      have a := x.1.isLt; have b := y.1.isLt
      simp only [turnSlot] at this; omega
    · rw [slot_turn, slot_turn]; rwa [cuts_back] at h2
  constructor
  · intro x y x' y' g g' hlt
    have a := x.1.isLt; have b := x'.1.isLt
    have hlt' : x.1.val < x'.1.val := hlt
    have := h.1 _ _ _ _ (key _ _ g') (key _ _ g) (by
      show (turnSlot r x').1.val < (turnSlot r x).1.val
      simp only [turnSlot]; omega)
    simp only [turnSlot] at this; omega
  · intro x y x' y' g g' e
    have := h.2 _ _ _ _ (key _ _ g) (key _ _ g') (Fin.ext (by simp [turnSlot, e]))
    have h2 := congrArg Prod.snd this
    exact Prod.ext e (by simpa [turnSlot] using h2)

/-- **A row whose linked cuts are at least three visits apart works in both directions.** -/
theorem spaced_works [DecidableEq α] {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G)
    {r : Row α} (hc : cuts r ⊆ G) (hn : (r.map cut).Nodup) (hs : Spaced G r) :
    Works G r ∧ Works G (back r) := by
  refine ⟨spaced_forward hT hG hc hn hs, spaced_forward hT hG (by rwa [cuts_back]) ?_ hs.back⟩
  have : (back r).map cut = (r.map cut).reverse := by
    simp only [back, List.map_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => Sym2.eq_swap
  rw [this]; exact List.nodup_reverse.2 hn

end Pancake.FT
#print axioms Pancake.FT.spaced_works
