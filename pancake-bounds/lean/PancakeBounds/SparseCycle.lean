import PancakeBounds.SparseOwn

/-!
# A closed walk contains a cycle with a fixed form

`p` and `q` are orders of the same pancakes, without signs. `extract`: if `a` is on a closed walk of at most `R` steps without a step back, then a walk of at most
`R` steps leads from `a` to some `c` with `Cyc p q c d w d'`: the first step from `c` is in `q`, then the walk `w` does not meet `c`, and the last step leads
back to `c` in `p`. `cyc_inj`: for given `q`, `c`, `d`, `w`, `d'` the order `p` is determined by `p` without `c`.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.FT.Game

variable {α : Type}

/-- `b` comes directly below `a` -/
def Blw (l : List α) (a b : α) : Prop := ∃ A B, l = A ++ a :: b :: B

/-- one step: down (`x.2 = true`) or up in the order `p` (`x.1 = true`) or `q` -/
def St (p q : List α) (x : Bool × Bool) (a b : α) : Prop :=
  if x.2 then Blw (if x.1 then p else q) a b else Blw (if x.1 then p else q) b a

/-- a closed walk from `c`, first in `q`, at the end in `p`, that does not meet `c` on the way -/
def Cyc (p q : List α) (c : α) (d : Bool) (w : List (Bool × Bool)) (d' : Bool) : Prop :=
  ∃ c₁ c₂, St p q (false, d) c c₁ ∧ Wk (fun x a b => St p q x a b ∧ a ≠ c ∧ b ≠ c) w c₁ c₂ ∧ St p q (true, d') c₂ c

theorem Wk.append {S : Bool × Bool → α → α → Prop} : ∀ {w w' : List (Bool × Bool)} {a b c : α}, Wk S w a b → Wk S w' b c → Wk S (w ++ w') a c
  | [], _, _, _, _, h, h' => by rw [show _ = _ from h]; exact h'
  | _ :: _, _, _, _, _, ⟨d, h1, h2⟩, h' => ⟨d, h1, Wk.append h2 h'⟩

theorem Wk.mono {S S' : Bool × Bool → α → α → Prop} (h : ∀ x a b, S x a b → S' x a b) : ∀ {w : List (Bool × Bool)} {a b : α}, Wk S w a b → Wk S' w a b
  | [], _, _, h' => h'
  | _ :: _, _, _, ⟨c, h1, h2⟩ => ⟨c, h _ _ _ h1, Wk.mono h h2⟩

theorem Wk.fn {S : Bool × Bool → α → α → Prop} : ∀ {w : List (Bool × Bool)} {a b : α}, Wk S w a b →
    ∃ f : ℕ → α, f 0 = a ∧ f w.length = b ∧ ∀ (i : ℕ) (h : i < w.length), S w[i] (f i) (f (i + 1))
  | [], a, b, h => ⟨fun _ => a, rfl, h, fun i h => absurd h (by simp)⟩
  | x :: w, a, b, ⟨c, h1, h2⟩ => by
    obtain ⟨f, f0, f1, f2⟩ := Wk.fn h2
    refine ⟨fun i => Nat.casesOn i a f, rfl, f1, ?_⟩
    rintro (_ | i) h
    · change S x a (f 0); rw [f0]; exact h1
    · exact f2 i (by simpa using h)

theorem seg {S : Bool × Bool → α → α → Prop} {f : ℕ → α} {g : ℕ → Bool × Bool} (s : ℕ) : ∀ (m : ℕ),
    (∀ i, s ≤ i → i < s + m → S (g i) (f i) (f (i + 1))) → ∃ w : List (Bool × Bool), w.length = m ∧ Wk S w (f s) (f (s + m))
  | 0, _ => ⟨[], rfl, rfl⟩
  | m + 1, h => by
    obtain ⟨w, w1, w2⟩ := seg s m fun i h1 h2 => h i h1 (by omega)
    exact ⟨w ++ [g (s + m)], by simp [w1], w2.append ⟨_, h (s + m) (by omega) (by omega), rfl⟩⟩

section
variable [DecidableEq α]

theorem blw_idx {l : List α} (hl : l.Nodup) {a b : α} (h : Blw l a b) : l.idxOf b = l.idxOf a + 1 ∧ a ∈ l ∧ b ∈ l := by
  obtain ⟨A, B, rfl⟩ := h
  rw [List.nodup_append] at hl
  have h1 : a ∉ A := fun h => hl.2.2 a h a (by simp) rfl
  have h2 : b ∉ A := fun h => hl.2.2 b h b (by simp) rfl
  have h3 : a ≠ b := fun h => (List.nodup_cons.1 hl.2.1).1 (by simp [h])
  rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_notMem h2]
  simp [h3]

theorem Blw.right {l : List α} (hl : l.Nodup) {a b c : α} (h : Blw l a b) (h' : Blw l a c) : b = c := by
  have h1 := blw_idx hl h
  have h2 := blw_idx hl h'
  exact (List.idxOf_inj h1.2.2).1 (by rw [h1.1, h2.1])

theorem Blw.left {l : List α} (hl : l.Nodup) {a b c : α} (h : Blw l a c) (h' : Blw l b c) : a = b := by
  have h1 := blw_idx hl h
  have h2 := blw_idx hl h'
  exact (List.idxOf_inj h1.2.1).1 (by omega)

/-- a step leads to one place -/
theorem St.right {p q : List α} (hp : p.Nodup) (hq : q.Nodup) {x : Bool × Bool} {a b c : α} (h : St p q x a b) (h' : St p q x a c) : b = c := by
  rcases x with ⟨_ | _, _ | _⟩
  exacts [Blw.left hq h h', Blw.right hq h h', Blw.left hp h h', Blw.right hp h h']

theorem St.left {p q : List α} (hp : p.Nodup) (hq : q.Nodup) {x : Bool × Bool} {a b c : α} (h : St p q x a c) (h' : St p q x b c) : a = b := by
  rcases x with ⟨_ | _, _ | _⟩
  exacts [Blw.right hq h h', Blw.left hq h h', Blw.right hp h h', Blw.left hp h h']

theorem Wk.right {p q : List α} (hp : p.Nodup) (hq : q.Nodup) : ∀ {w : List (Bool × Bool)} {a b c : α}, Wk (St p q) w a b → Wk (St p q) w a c → b = c
  | [], _, _, _, h, h' => h.symm.trans h'
  | _ :: _, _, _, _, ⟨_, h1, h2⟩, ⟨_, h1', h2'⟩ => by rw [St.right hp hq h1 h1'] at h2; exact Wk.right hp hq h2 h2'

theorem Wk.left {p q : List α} (hp : p.Nodup) (hq : q.Nodup) : ∀ {w : List (Bool × Bool)} {a b c : α}, Wk (St p q) w a c → Wk (St p q) w b c → a = b
  | [], _, _, _, h, h' => h.trans h'.symm
  | _ :: _, _, _, _, ⟨_, h1, h2⟩, ⟨_, h1', h2'⟩ => by rw [Wk.left hp hq h2 h2'] at h1; exact St.left hp hq h1 h1'

/-! ### An order is determined by the order without `c` -/

theorem Blw.erase {l : List α} {a b c : α} (h : Blw l a b) (ha : a ≠ c) (hb : b ≠ c) : Blw (l.erase c) a b := by
  obtain ⟨A, B, rfl⟩ := h
  by_cases h1 : c ∈ A
  · exact ⟨A.erase c, B, List.erase_append_left _ h1⟩
  · refine ⟨A, B.erase c, ?_⟩
    rw [List.erase_append_right _ h1, List.erase_cons_tail (by simpa using ha), List.erase_cons_tail (by simpa using hb)]

theorem erase_below {l l' : List α} (hl : l.Nodup) (hl' : l'.Nodup) {c y : α} (h : Blw l y c) (h' : Blw l' y c) (e : l.erase c = l'.erase c) :
    l = l' := by
  have key : ∀ {l : List α}, l.Nodup → ∀ A B, l = A ++ y :: c :: B → l.erase c = A ++ y :: B := by
    rintro l hl A B rfl
    rw [List.nodup_append] at hl
    have h1 : c ∉ A := fun h => hl.2.2 c h c (by simp) rfl
    have h2 : y ≠ c := fun h => (List.nodup_cons.1 hl.2.1).1 (by simp [h])
    rw [List.erase_append_right _ h1, List.erase_cons_tail (by simpa using h2), List.erase_cons_head]
  obtain ⟨A, B, h⟩ := h
  obtain ⟨A', B', h'⟩ := h'
  have h1 := key hl A B h
  have h2 := key hl' A' B' h'
  obtain ⟨rfl, rfl⟩ := Pancake.FT.Game.split_unique (hl.erase c) h1 (e.trans h2)
  rw [h, h']

theorem erase_above {l l' : List α} (hl : l.Nodup) (hl' : l'.Nodup) {c y : α} (h : Blw l c y) (h' : Blw l' c y) (e : l.erase c = l'.erase c) :
    l = l' := by
  have key : ∀ {l : List α}, l.Nodup → ∀ A B, l = A ++ c :: y :: B → l.erase c = A ++ y :: B := by
    rintro l hl A B rfl
    rw [List.nodup_append] at hl
    have h1 : c ∉ A := fun h => hl.2.2 c h c (by simp) rfl
    rw [List.erase_append_right _ h1, List.erase_cons_head]
  obtain ⟨A, B, h⟩ := h
  obtain ⟨A', B', h'⟩ := h'
  have h1 := key hl A B h
  have h2 := key hl' A' B' h'
  obtain ⟨rfl, rfl⟩ := Pancake.FT.Game.split_unique (hl.erase c) h1 (e.trans h2)
  rw [h, h']

theorem cyc_inj {p p' q : List α} (hp : p.Nodup) (hp' : p'.Nodup) (hq : q.Nodup) {c : α} {d d' : Bool} {w : List (Bool × Bool)}
    (h : Cyc p q c d w d') (h' : Cyc p' q c d w d') (e : p.erase c = p'.erase c) : p = p' := by
  have er : ∀ {p : List α}, ∀ x a b, St p q x a b ∧ a ≠ c ∧ b ≠ c → St (p.erase c) q x a b := by
    rintro p ⟨_ | _, _ | _⟩ a b ⟨h, ha, hb⟩
    · exact h
    · exact h
    · exact Blw.erase h hb ha
    · exact Blw.erase h ha hb
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := h
  obtain ⟨c₁', c₂', h1', h2', h3'⟩ := h'
  obtain rfl : c₁ = c₁' := by cases d <;> [exact Blw.left hq h1 h1'; exact Blw.right hq h1 h1']
  have h4 := h2.mono er
  have h4' := h2'.mono er
  rw [← e] at h4'
  obtain rfl := Wk.right (hp.erase c) hq h4 h4'
  cases d' with
  | true => exact erase_below hp hp' h3 h3' e
  | false => exact erase_above hp hp' h3 h3' e

/-! ### The cycle in a closed walk -/

/-- a walk in one stack does not come back -/
theorem no_mono {l : List α} (hl : l.Nodup) {f : ℕ → α} {δ : Bool} {i m : ℕ} (hm : 0 < m)
    (h : ∀ s, i ≤ s → s < i + m → if δ then Blw l (f s) (f (s + 1)) else Blw l (f (s + 1)) (f s)) : f i ≠ f (i + m) := by
  intro e
  cases δ with
  | true =>
    have key : ∀ t ≤ m, l.idxOf (f (i + t)) = l.idxOf (f i) + t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have h1 := (blw_idx hl (by simpa using h (i + t) (by omega) (by omega))).1
        rw [← Nat.add_assoc, h1, ih (by omega), Nat.add_assoc]
    have := key m le_rfl
    rw [← e] at this; omega
  | false =>
    have key : ∀ t ≤ m, l.idxOf (f i) = l.idxOf (f (i + t)) + t := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have h1 := (blw_idx hl (by simpa using h (i + t) (by omega) (by omega))).1
        rw [ih (by omega), h1, show i + (t + 1) = i + t + 1 by omega]; omega
    have := key m le_rfl
    rw [← e] at this; omega

theorem extract {p q : List α} (hp : p.Nodup) (hq : q.Nodup) {w : List (Bool × Bool)} {a : α} (hw : w ≠ []) (hnb : w.IsChain NB)
    (h : Wk (St p q) w a a) : ∃ (u : List (Bool × Bool)) (d : Bool) (w' : List (Bool × Bool)) (d' : Bool) (c : α),
      u.length ≤ w.length ∧ w'.length ≤ w.length ∧ Wk (St p q) u a c ∧ Cyc p q c d w' d' := by
  classical
  obtain ⟨f, f0, f1, f2⟩ := h.fn
  set k := w.length with hk
  have hk0 : 0 < k := List.length_pos_of_ne_nil hw
  set g : ℕ → Bool × Bool := fun i => w.getD i (true, true) with hg
  have g1 : ∀ i, i < k → St p q (g i) (f i) (f (i + 1)) := fun i hi => by
    have := f2 i hi
    simpa [hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  have g2 : ∀ i, i + 1 < k → NB (g i) (g (i + 1)) := fun i hi => by
    have := (List.isChain_iff_getElem.1 hnb) i hi
    simpa [hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show i < w.length by omega)] using this
  -- a shortest closed part
  have hex : ∃ ℓ, 0 < ℓ ∧ ∃ i, i + ℓ ≤ k ∧ f i = f (i + ℓ) := ⟨k, hk0, 0, by omega, by rw [Nat.zero_add, f0, f1]⟩
  set ℓ := Nat.find hex with hℓ
  obtain ⟨hℓ0, i, hi, hfi⟩ := Nat.find_spec hex
  rw [← hℓ] at hℓ0 hi hfi
  have simple : ∀ s t, i ≤ s → s < t → t ≤ i + ℓ → f s = f t → s = i ∧ t = i + ℓ := by
    intro s t h1 h2 h3 h4
    have := Nat.find_min' hex (m := t - s) ⟨by omega, s, by omega, by rw [show s + (t - s) = t by omega]; exact h4⟩
    rw [← hℓ] at this
    omega
  -- it has steps of both kinds
  have both : ∀ κ : Bool, ¬ ∀ s, i ≤ s → s < i + ℓ → (g s).1 = κ := by
    intro κ h1
    have h2 : ∀ s, i ≤ s → s < i + ℓ → (g s).2 = (g i).2 := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => intro _; rfl
      | succ s hs ih =>
        intro h3
        rw [← ih (by omega)]
        exact (g2 s (by omega) ((h1 s hs (by omega)).trans (h1 (s + 1) (by omega) h3).symm)).symm
    refine no_mono (l := if κ then p else q) (f := f) (δ := (g i).2) (i := i) (m := ℓ) (by cases κ <;> assumption) hℓ0 (fun s h3 h4 => ?_) hfi
    have h5 := g1 s (by omega)
    unfold St at h5
    rw [h1 s h3 h4, h2 s h3 h4] at h5
    exact h5
  by_cases hA : ∃ s, i ≤ s ∧ s + 1 < i + ℓ ∧ (g s).1 = true ∧ (g (s + 1)).1 = false
  · obtain ⟨s, s1, s2, s3, s4⟩ := hA
    have ne1 : ∀ t, s + 1 < t → t ≤ i + ℓ → f t ≠ f (s + 1) := fun t h1 h2 h3 => by
      have := simple (s + 1) t (by omega) h1 h2 h3.symm; omega
    have ne2 : ∀ t, i ≤ t → t < s + 1 → f t ≠ f (s + 1) := fun t h1 h2 h3 => by
      have := simple t (s + 1) h1 h2 (by omega) h3; omega
    obtain ⟨u, u1, u2⟩ := seg (S := St p q) (f := f) (g := g) 0 (s + 1) fun t _ h2 => g1 t (by omega)
    obtain ⟨v, v1, v2⟩ := seg (S := fun x a b => St p q x a b ∧ a ≠ f (s + 1) ∧ b ≠ f (s + 1)) (f := f) (g := g) (s + 2) (i + ℓ - (s + 2))
      fun t h1 h2 => ⟨g1 t (by omega), ne1 t (by omega) (by omega), ne1 (t + 1) (by omega) (by omega)⟩
    obtain ⟨v', v1', v2'⟩ := seg (S := fun x a b => St p q x a b ∧ a ≠ f (s + 1) ∧ b ≠ f (s + 1)) (f := f) (g := g) i (s - i)
      fun t h1 h2 => ⟨g1 t (by omega), ne2 t (by omega) (by omega), ne2 (t + 1) (by omega) (by omega)⟩
    rw [Nat.zero_add, f0] at u2
    rw [show s + 2 + (i + ℓ - (s + 2)) = i + ℓ by omega, ← hfi] at v2
    rw [show i + (s - i) = s by omega] at v2'
    refine ⟨u, (g (s + 1)).2, v ++ v', (g s).2, f (s + 1), by omega, by rw [List.length_append]; omega, u2, f (s + 2), f s, ?_, v2.append v2', ?_⟩
    · rw [← s4]; exact g1 (s + 1) (by omega)
    · rw [← s3]; exact g1 s (by omega)
  · push Not at hA
    have up : ∀ s, i ≤ s → s < i + ℓ → ∀ t, s ≤ t → t < i + ℓ → (g s).1 = true → (g t).1 = true := by
      intro s hs _ t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ h => h
      | succ t ht ih =>
        intro h1 h2
        have := hA t (by omega) h1 (ih (by omega) h2)
        simpa using this
    have b1 : (g i).1 = false := by
      by_contra h1
      exact both true fun s h2 h3 => up i le_rfl (by omega) s h2 h3 (by simpa using h1)
    have b2 : (g (i + ℓ - 1)).1 = true := by
      by_contra h1
      refine both false fun s h2 h3 => ?_
      by_contra h4
      exact h1 (up s h2 h3 (i + ℓ - 1) (by omega) (by omega) (by simpa using h4))
    have hℓ1 : ℓ ≠ 1 := by
      intro h1
      rw [h1, Nat.add_sub_cancel, b1] at b2; exact absurd b2 (by simp)
    have ne1 : ∀ t, i < t → t < i + ℓ → f t ≠ f i := fun t h1 h2 h3 => by
      have := simple i t le_rfl h1 h2.le h3.symm; omega
    obtain ⟨u, u1, u2⟩ := seg (S := St p q) (f := f) (g := g) 0 i fun t _ h2 => g1 t (by omega)
    obtain ⟨v, v1, v2⟩ := seg (S := fun x a b => St p q x a b ∧ a ≠ f i ∧ b ≠ f i) (f := f) (g := g) (i + 1) (ℓ - 2)
      fun t h1 h2 => ⟨g1 t (by omega), ne1 t (by omega) (by omega), ne1 (t + 1) (by omega) (by omega)⟩
    rw [Nat.zero_add, f0] at u2
    rw [show i + 1 + (ℓ - 2) = i + ℓ - 1 by omega] at v2
    refine ⟨u, (g i).2, v, (g (i + ℓ - 1)).2, f i, by omega, by omega, u2, f (i + 1), f (i + ℓ - 1), ?_, v2, ?_⟩
    · rw [← b1]; exact g1 i (by omega)
    · rw [← b2]
      have := g1 (i + ℓ - 1) (by omega)
      rwa [show i + ℓ - 1 + 1 = i + ℓ by omega, ← hfi] at this
end

end Pancake.FT.Scat
