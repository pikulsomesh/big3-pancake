import PancakeBounds.ScatterGap
import PancakeBounds.LayoutThm

/-!
# Gluing disjoint pairs of a stack

`w r` is next to `r` for `r ∈ S`. The stack without the pancakes `w r` has the same links, when `r` stands for the pair.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game

variable {α : Type} [DecidableEq α]

/-- `r` stands for the pair `w r`, `r` (`s r`) or `r`, `w r` -/
def blk (S : Finset α) (w : α → α) (s : α → Bool) (r : α) : List α :=
  if r ∈ S then (if s r then [w r, r] else [r, w r]) else [r]

theorem mem_blk {S : Finset α} {w : α → α} {s : α → Bool} {r x : α} (h : x ∈ blk S w s r) : x = r ∨ r ∈ S ∧ x = w r := by
  unfold blk at h; split_ifs at h with h1 h2 <;> simp at h <;> tauto

theorem contract {S : Finset α} {w : α → α} (s : α → Bool) (hw : ∀ r ∈ S, w r ∉ S) (hi : ∀ r ∈ S, ∀ r' ∈ S, w r = w r' → r = r') : ∀ (n : ℕ) (C : List α),
    C.length ≤ n → C.Nodup → (∀ r ∈ S, (r ∈ C ∨ w r ∈ C) → ∃ A B, C = A ++ blk S w s r ++ B) →
    (C.filter fun a => a ∉ S.image w).flatMap (blk S w s) = C := by
  intro n
  induction n with
  | zero => intro C h _ _; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; rfl
  | succ n ih =>
    intro C hl hn hC
    -- a pair at the front
    have pair : ∀ r ∈ S, ∀ B, C = blk S w s r ++ B → (C.filter fun a => a ∉ S.image w).flatMap (blk S w s) = C := by
      intro r hr B hB
      have hl2 : (blk S w s r).length = 2 := by unfold blk; rw [ite_eq_left hr]; split_ifs <;> rfl
      have mr : r ∈ blk S w s r := by unfold blk; rw [ite_eq_left hr]; split_ifs <;> simp
      have mw : w r ∈ blk S w s r := by unfold blk; rw [ite_eq_left hr]; split_ifs <;> simp
      rw [hB, List.nodup_append] at hn
      have hB' := ih B (by rw [hB, List.length_append] at hl; omega) hn.2.1 (by
        intro r' hr' h
        have hne : r' ≠ r := by
          rintro rfl
          rcases h with h | h
          · exact hn.2.2 _ mr _ h rfl
          · exact hn.2.2 _ mw _ h rfl
        obtain ⟨A, B', h1⟩ := hC r' hr' (by rw [hB]; rcases h with h | h <;> simp [h])
        rw [hB, List.append_assoc] at h1
        by_contra no1
        rcases List.append_eq_append_iff.1 h1 with ⟨M, h2, h3⟩ | ⟨M, h2, h3⟩
        · exact no1 ⟨M, B', by rw [h3, List.append_assoc]⟩
        ·
          -- the two pairs would overlap
          have hl2' : (blk S w s r').length = 2 := by unfold blk; rw [ite_eq_left hr']; split_ifs <;> rfl
          cases M with
          | nil => exact no1 ⟨[], B', by simpa using h3.symm⟩
          | cons m M =>
            have m1 : m ∈ blk S w s r := by rw [h2]; simp
            have m2 : m ∈ blk S w s r' := by
              cases h4 : blk S w s r' with
              | nil => rw [h4] at hl2'; simp at hl2'
              | cons b L => rw [h4] at h3; simp at h3; rw [h3.1]; simp
            rcases mem_blk m1 with rfl | ⟨-, rfl⟩ <;> rcases mem_blk m2 with h5 | ⟨-, h5⟩
            · exact hne h5.symm
            · exact hw r' hr' (h5 ▸ hr)
            · exact hw r hr (h5 ▸ hr')
            · exact hne (hi _ hr' _ hr h5.symm))
      rw [hB, List.filter_append, List.flatMap_append, hB']
      congr 1
      have f1 : r ∉ S.image w := fun h => by obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h; exact hw x hx (h ▸ hr)
      have f2 : w r ∈ S.image w := Finset.mem_image_of_mem _ hr
      have : (blk S w s r).filter (fun a => a ∉ S.image w) = [r] := by
        conv_lhs => rw [blk, ite_eq_left hr]
        split_ifs <;> simp only [List.filter_cons, f1, f2, List.filter_nil] <;> simp
      rw [this]; simp
    cases C with
    | nil => rfl
    | cons a C =>
      by_cases ha : ∃ r ∈ S, a = r ∨ a = w r
      · obtain ⟨r, hr, ha⟩ := ha
        obtain ⟨A, B, h1⟩ := hC r hr (by rcases ha with rfl | rfl <;> simp)
        cases A with
        | nil => exact pair r hr B (by simpa using h1)
        | cons b A =>
          exfalso
          simp only [List.cons_append, List.cons.injEq] at h1
          rw [List.nodup_cons, h1.2] at hn
          refine hn.1 ?_
          rw [List.mem_append, List.mem_append]
          left; right
          unfold blk; rw [ite_eq_left hr]; rcases ha with rfl | rfl <;> split_ifs <;> simp
      · push Not at ha
        have f1 : a ∉ S := fun h => (ha a h).1 rfl
        have f2 : a ∉ S.image w := fun h => by obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h; exact (ha x hx).2 h.symm
        rw [List.nodup_cons] at hn
        rw [List.filter_cons_of_pos (by simpa using f2), List.flatMap_cons, ih C (by simpa using hl) hn.2]
        · unfold blk; rw [ite_eq_right f1]; rfl
        · intro r hr h
          obtain ⟨A, B, h1⟩ := hC r hr (by rcases h with h | h <;> simp [h])
          cases A with
          | nil =>
            exfalso
            have : a ∈ blk S w s r := by
              cases h2 : blk S w s r with
              | nil => unfold blk at h2; split_ifs at h2
              | cons b L => rw [h2] at h1; simp at h1; rw [h1.1]; simp
            rcases mem_blk this with h3 | ⟨-, h3⟩
            · exact (ha r hr).1 h3
            · exact (ha r hr).2 h3
          | cons b A => simp at h1; exact ⟨A, B, by rw [h1.2]; simp⟩


/-! ### The glued stack -/

variable (S : Finset α) (w : α → α)

abbrev Bt := {a : α // a ∉ S.image w}

/-- the stack without the pancakes `w r` -/
def cs (s : α → Bool) (l : List α) : Stack (Bt S w) := l.filterMap fun a => if h : a ∉ S.image w then some (⟨a, h⟩, s a) else none

/-- the pieces -/
def Yb (r : Bt S w) : Stack α := if r.1 ∈ S then [(w r.1, true), (r.1, true)] else [(r.1, true)]

variable {S w}

theorem sgn_Yb (s : α → Bool) (r : Bt S w) : (sgn (s r.1) (Yb S w r)).map Prod.fst = blk S w s r.1 := by
  unfold blk Yb
  split_ifs with h1 h2 <;> simp [sgn, *, rv]

theorem flat_cs (s : α → Bool) (l : List α) : (flat (Yb S w) (cs S w s l)).map Prod.fst =
    (l.filter fun a => a ∉ S.image w).flatMap (blk S w s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold cs at *
    by_cases h : a ∉ S.image w
    · rw [List.filterMap_cons_some (b := (⟨a, h⟩, s a)) (by simp only [h]; rfl), List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, ← ih,
        show ∀ (x : End (Bt S w)) (L : Stack (Bt S w)), flat (Yb S w) (x :: L) = sgn x.2 (Yb S w x.1) ++ flat (Yb S w) L from fun _ _ => rfl,
        List.map_append, sgn_Yb s ⟨a, h⟩]
    · rw [List.filterMap_cons_none (by simp only [h]; rfl), List.filter_cons_of_neg (by simpa using h), ih]

theorem cs_mem {s : α → Bool} {l : List α} {x : End (Bt S w)} : x ∈ cs S w s l ↔ x.1.1 ∈ l ∧ x.2 = s x.1.1 := by
  unfold cs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with h1
    obtain rfl := Option.some.inj h; exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x.1.1, h1, by rw [dite_eq_left x.1.2, ← h2]⟩

theorem cs_fst {s : α → Bool} {l : List α} : ((cs S w s l).map Prod.fst).map Subtype.val = l.filter fun a => a ∉ S.image w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold cs at *
    by_cases h : a ∉ S.image w
    · rw [List.filterMap_cons_some (b := (⟨a, h⟩, s a)) (by simp only [h]; rfl), List.filter_cons_of_pos (by simpa using h), List.map_cons, List.map_cons, ih]
    · rw [List.filterMap_cons_none (by simp only [h]; rfl), List.filter_cons_of_neg (by simpa using h), ih]

theorem cs_full {s : α → Bool} {l : List α} (h1 : l.Nodup) (h2 : ∀ a, a ∈ l) : Full (cs S w s l) := by
  refine ⟨List.Nodup.of_map Subtype.val (by rw [cs_fst]; exact h1.filter _), fun a => List.mem_map.2 ⟨(a, s a.1), cs_mem.2 ⟨h2 _, rfl⟩, rfl⟩⟩

/-- the ends of a block -/
def hd (S : Finset α) (w : α → α) (s : α → Bool) (r : α) : α := if r ∈ S ∧ s r = true then w r else r
def lt (S : Finset α) (w : α → α) (s : α → Bool) (r : α) : α := if r ∈ S ∧ s r = false then w r else r

theorem blk_hd (s : α → Bool) (r : α) : ∃ L, blk S w s r = hd S w s r :: L := by
  unfold blk hd; split_ifs <;> simp_all
theorem blk_lt (s : α → Bool) (r : α) : ∃ L, blk S w s r = L ++ [lt S w s r] := by
  unfold blk lt; split_ifs <;> simp_all <;> exact ⟨[_], rfl⟩

theorem below_cs {s : α → Bool} {l : List α} {T : Stack α} (hT : (flat (Yb S w) (cs S w s l)).map Prod.fst = T.map Prod.fst)
    {a b : Bt S w} (h : Below (cs S w s l) a b) : Below T (lt S w s a.1) (hd S w s b.1) := by
  obtain ⟨A, B, h⟩ := h
  have h1 := congrArg (List.map Subtype.val) h
  rw [cs_fst, List.map_append, List.map_cons, List.map_cons] at h1
  rw [flat_cs, h1, List.flatMap_append, List.flatMap_cons, List.flatMap_cons] at hT
  obtain ⟨L, e1⟩ := blk_lt (S := S) (w := w) s a.1
  obtain ⟨L', e2⟩ := blk_hd (S := S) (w := w) s b.1
  rw [e1, e2] at hT
  exact ⟨(A.map Subtype.val).flatMap (blk S w s) ++ L, L' ++ (B.map Subtype.val).flatMap (blk S w s), by rw [← hT]; simp only [List.append_assoc, List.cons_append, List.nil_append]⟩

theorem cs_below {s : α → Bool} {l : List α} {T : Stack α} (hT : (flat (Yb S w) (cs S w s l)).map Prod.fst = T.map Prod.fst) (hf : Full T)
    (hl : ∀ a, a ∈ l) {a b : Bt S w} (h : Below T (lt S w s a.1) (hd S w s b.1)) (hinj : ∀ b' : Bt S w, hd S w s b'.1 = hd S w s b.1 → b' = b) :
    Below (cs S w s l) a b := by
  obtain ⟨A, B, h⟩ := h
  have ha : a ∈ (cs S w s l).map Prod.fst := List.mem_map.2 ⟨(a, s a.1), cs_mem.2 ⟨hl _, rfl⟩, rfl⟩
  obtain ⟨X, Z, h1⟩ := List.append_of_mem ha
  have h2 := congrArg (List.map Subtype.val) h1
  rw [cs_fst, List.map_append, List.map_cons] at h2
  rw [flat_cs, h2, List.flatMap_append, List.flatMap_cons, h] at hT
  obtain ⟨L, e1⟩ := blk_lt (S := S) (w := w) s a.1
  have hn := hf.1
  rw [h] at hn
  rw [e1] at hT
  have h3 := (Pancake.FT.Game.split_unique hn (B' := (Z.map Subtype.val).flatMap (blk S w s)) (A' := (X.map Subtype.val).flatMap (blk S w s) ++ L) rfl (by
    rw [← hT]; simp only [List.append_assoc, List.cons_append, List.nil_append])).2
  cases Z with
  | nil => simp at h3
  | cons c Z =>
    obtain ⟨L', e2⟩ := blk_hd (S := S) (w := w) s c.1
    rw [List.map_cons, List.flatMap_cons, e2] at h3
    simp only [List.cons_append, List.cons.injEq] at h3
    exact ⟨X, Z, by rw [h1, hinj c h3.1.symm]⟩

end Pancake.FT.Scat
