import PancakeBounds.SparseRing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two cuts of a row on one short piece give a short closed walk

A row follows an alternating cycle of `P` and `Q`. If two of its cuts lie on a piece with few pancakes, a shortest path in the piece and the way back along
the row form a closed walk without a step back (`own_walk`).
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset

variable {α : Type}

/-- a walk with labelled steps -/
def Wk (S : Bool × Bool → α → α → Prop) : List (Bool × Bool) → α → α → Prop
  | [], a, b => a = b
  | x :: w, a, b => ∃ c, S x a c ∧ Wk S w c b

/-- `y` is not the step `x` back -/
def NB (x y : Bool × Bool) : Prop := x.1 = y.1 → x.2 = y.2

theorem Wk.walk {P Q : Stack α} {S : Bool × Bool → α → α → Prop} (h : ∀ x a b, S x a b → Step P Q x a b) :
    ∀ {w : List (Bool × Bool)} {a b : α}, Wk S w a b → Walk P Q w a b
  | [], _, _, h' => h'
  | _ :: _, _, _, ⟨c, h1, h2⟩ => ⟨c, h _ _ _ h1, Wk.walk h h2⟩

/-- a path is a walk without a step back -/
theorem path_word {S : Bool × Bool → α → α → Prop} {G : SimpleGraph α} (hG : ∀ a b, G.Adj a b → ∃ x, S x a b)
    (hu : ∀ x y a b c, S x a b → S y b c → x.1 = y.1 → x.2 ≠ y.2 → a = c) : ∀ {a b : α} (p : G.Walk a b), p.support.Nodup →
      ∃ w : List (Bool × Bool), w.length = p.length ∧ Wk S w a b ∧ w.IsChain NB ∧ ∀ y ∈ w.head?, ∃ d ∈ p.support, S y a d
  | _, _, .nil, _ => ⟨[], rfl, rfl, .nil, by simp⟩
  | a, b, .cons (v := c) h p, hn => by
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
    obtain ⟨w, h1, h2, h3, h4⟩ := path_word hG hu p hn.2
    obtain ⟨x, hx⟩ := hG _ _ h
    refine ⟨x :: w, by simp [h1], ⟨c, hx, h2⟩, ?_, ?_⟩
    · rw [List.isChain_cons]
      refine ⟨fun y hy e => ?_, h3⟩
      by_contra hne
      obtain ⟨d, h5, h6⟩ := h4 y hy
      exact hn.1 (hu x y a c d hx h6 e hne ▸ h5)
    · intro y hy
      obtain rfl : x = y := by simpa using hy
      exact ⟨c, by simp, hx⟩

theorem step_back {P Q : Stack α} (hP : Full P) (hQ : Full Q) {x y : Bool × Bool} {a b c : α} (h : Step P Q x a b) (h' : Step P Q y b c)
    (h1 : x.1 = y.1) (h2 : x.2 ≠ y.2) : a = c := by
  rcases x with ⟨u, _ | _⟩ <;> rcases y with ⟨v, _ | _⟩ <;> simp only [ne_eq, not_true_eq_false] at h1 h2 <;> subst h1
  · cases u
    · exact Below.right hQ h h'
    · exact Below.right hP h h'
  · cases u
    · exact Below.left hQ h h'
    · exact Below.left hP h h'

theorem step_link {P Q : Stack α} (hP : Full P) (hQ : Full Q) (u : Bool) {e f : End α} (h : s(e, f) ∈ links (if u then P else Q)) :
    ∃ d, Step P Q (u, d) e.1 f.1 := by
  have hF : Full (if u then P else Q) := by cases u <;> assumption
  rcases (mem_links_iff hF).1 h with h | h
  · exact ⟨true, h.1⟩
  · exact ⟨false, h.1⟩

/-- the way along a row -/
theorem row_word {P Q : Stack α} (hP : Full P) (hQ : Full Q) {mp mq : End α → End α} (z : End α) : ∀ k : ℕ,
    (∀ i ≤ k, s((fun x => mq (mp x))^[i] z, mp ((fun x => mq (mp x))^[i] z)) ∈ links P ∧
      s(mp ((fun x => mq (mp x))^[i] z), (fun x => mq (mp x))^[i + 1] z) ∈ links Q) →
    ∃ w : List (Bool × Bool), w.length = 2 * (k + 1) ∧ Walk P Q w z.1 ((fun x => mq (mp x))^[k + 1] z).1 ∧ w.IsChain NB ∧
      ∀ y ∈ w.getLast?, y.1 = false ∧ Step P Q y (mp ((fun x => mq (mp x))^[k] z)).1 ((fun x => mq (mp x))^[k + 1] z).1 := by
  intro k
  induction k with
  | zero =>
    intro h
    obtain ⟨h1, h2⟩ := h 0 le_rfl
    obtain ⟨d, h3⟩ := step_link (u := true) hP hQ h1
    obtain ⟨d', h4⟩ := step_link (u := false) hP hQ h2
    exact ⟨[(true, d), (false, d')], rfl, ⟨_, h3, _, h4, rfl⟩, by simp [NB], fun y hy => by
      obtain rfl : (false, d') = y := by simpa using hy
      exact ⟨rfl, h4⟩⟩
  | succ k ih =>
    intro h
    obtain ⟨w, w1, w2, w3, w4⟩ := ih fun i hi => h i (by omega)
    obtain ⟨h1, h2⟩ := h (k + 1) le_rfl
    obtain ⟨d, h3⟩ := step_link (u := true) hP hQ h1
    obtain ⟨d', h4⟩ := step_link (u := false) hP hQ h2
    refine ⟨w ++ [(true, d), (false, d')], by simp [w1]; ring, w2.append ⟨_, h3, _, h4, rfl⟩, ?_, fun y hy => ?_⟩
    · rw [List.isChain_append]
      refine ⟨w3, by simp [NB], fun x hx y hy e => ?_⟩
      obtain rfl : (true, d) = y := by simpa using hy
      have := (w4 x hx).1
      rw [e] at this; exact absurd this (by simp)
    · obtain rfl : (false, d') = y := by simpa using hy
      exact ⟨rfl, h4⟩

/-- **A short piece with two places of a row gives a short closed walk.** -/
theorem own_walk [Finite α] {P Q : Stack α} (hP : Full P) (hQ : Full Q) {Z E : Links α}
    (hZ : ∀ l ∈ Z, l ∈ links P ∨ l ∈ E ∧ l ∈ links Q) {a b m : α} (h : SamePiece Z b a) {R₀ : ℕ} (hR : {x | SamePiece Z b x}.ncard ≤ R₀)
    {w : List (Bool × Bool)} (h1 : w ≠ []) (h2 : Walk P Q w a b) (h3 : w.IsChain NB) (h4 : ∀ y ∈ w.getLast?, y.1 = false ∧ Step P Q y m b)
    (h5 : ∀ e f : End α, s(e, f) ∈ E → e.1 = b → f.1 = m → False) :
    ∃ w' : List (Bool × Bool), w' ≠ [] ∧ w'.length ≤ w.length + R₀ ∧ w'.IsChain NB ∧ Walk P Q w' a a := by
  classical
  let S : Bool × Bool → α → α → Prop := fun x c d => Step P Q x c d ∧ (x.1 = false → ∃ e f : End α, e.1 = c ∧ f.1 = d ∧ s(e, f) ∈ E)
  let G : SimpleGraph α := SimpleGraph.fromRel fun c d => ∃ u v, s((c, u), (d, v)) ∈ Z
  have hsym : ∀ c d, G.Adj c d → ∃ u v, s((c, u), (d, v)) ∈ Z := by
    rintro c d h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨u, v, h⟩ | ⟨u, v, h⟩
    · exact ⟨u, v, h⟩
    · exact ⟨v, u, by rw [Sym2.eq_swap]; exact h⟩
  have hG : ∀ c d, G.Adj c d → ∃ x, S x c d := by
    intro c d h
    obtain ⟨u, v, h⟩ := hsym c d h
    rcases hZ _ h with h6 | ⟨h6, h7⟩
    · obtain ⟨x, h8⟩ := step_link (u := true) hP hQ h6
      exact ⟨_, h8, fun h => absurd h (by simp)⟩
    · obtain ⟨x, h8⟩ := step_link (u := false) hP hQ h7
      exact ⟨_, h8, fun _ => ⟨_, _, rfl, rfl, h6⟩⟩
  have hreach : ∀ c d, SamePiece Z c d → G.Reachable c d := by
    intro c d h
    induction h with
    | rel c d h =>
      by_cases e : c = d
      · rw [e]
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, .inl h⟩)
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨p, hp⟩ := (hreach b a h).exists_isPath
  have hsup : ∀ {c d} (p : G.Walk c d), ∀ x ∈ p.support, SamePiece Z c x := by
    intro c d p
    induction p with
    | nil => intro x hx; obtain rfl : x = _ := by simpa using hx
             exact .refl' _
    | cons h p ih =>
      intro x hx
      rcases List.mem_cons.1 (by simpa using hx) with rfl | hx
      · exact .refl' _
      · obtain ⟨u, v, h⟩ := hsym _ _ h
        exact (SamePiece.link h).trans' (ih x hx)
  have hlen : p.length + 1 ≤ R₀ := by
    refine le_trans ?_ hR
    rw [← SimpleGraph.Walk.length_support, ← List.toFinset_card_of_nodup hp.support_nodup, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun x hx => hsup p x (by simpa using hx)) (Set.toFinite _)
  obtain ⟨w', q1, q2, q3, q4⟩ := path_word hG (fun x y a b c hx hy => step_back hP hQ hx.1 hy.1) p hp.support_nodup
  refine ⟨w ++ w', by simp [h1], by rw [List.length_append]; omega, ?_, h2.append (Wk.walk (fun x a b h => h.1) q2)⟩
  rw [List.isChain_append]
  refine ⟨h3, q3, fun x hx y hy e => ?_⟩
  by_contra hne
  obtain ⟨h6, h7⟩ := h4 x hx
  obtain ⟨d, -, h8, h9⟩ := q4 y hy
  obtain ⟨e', f', e1, e2, e3⟩ := h9 (e.symm.trans h6)
  exact h5 e' f' e3 e1 (e2.trans (step_back hP hQ h7 h8 e hne).symm)

end Pancake.FT.Scat
