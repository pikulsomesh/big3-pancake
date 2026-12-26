import PathTheorem.NonBipartite

/-! Words in three involutions, and a checker for equalities between them.

A word is a list of letters `0, 1, 2`. A *rule* `(l, r)` says that `l` may be replaced by `r`. It
is accepted if the word `l r⁻¹` is a rotation of a known relator or of its reverse. A chain is a
list of places and rules. Everything here is checked by evaluation in the kernel. -/

namespace Order4

universe u

/-- Words in the three letters. -/
abbrev Word := List (Fin 3)

/-- The value of a word. -/
def ev {M : Type u} [Monoid M] (x : Fin 3 → M) (w : Word) : M := (w.map x).prod

section Monoid
variable {M : Type u} [Monoid M] (x : Fin 3 → M)

@[simp] lemma ev_nil : ev x [] = 1 := rfl
@[simp] lemma ev_append (v w : Word) : ev x (v ++ w) = ev x v * ev x w := by simp [ev]
@[simp] lemma ev_cons (s : Fin 3) (w : Word) : ev x (s :: w) = x s * ev x w := by simp [ev]

end Monoid

/-- Apply the rule with number `p.2` at place `p.1`, if it fits. -/
def app (R : List (Word × Word)) (w : Word) (p : ℕ × ℕ) : Word :=
  match R[p.2]? with
  | none => w
  | some q => if (w.drop p.1).take q.1.length = q.1 then
      w.take p.1 ++ q.2 ++ (w.drop p.1).drop q.1.length else w

/-- Follow a chain. -/
def run (R : List (Word × Word)) (w : Word) (ch : List (ℕ × ℕ)) : Word := ch.foldl (app R) w

lemma ev_app {M : Type u} [Monoid M] {x : Fin 3 → M} {R : List (Word × Word)}
    (hR : ∀ q ∈ R, ev x q.1 = ev x q.2) (w : Word) (p : ℕ × ℕ) :
    ev x (app R w p) = ev x w := by
  unfold app
  split
  · rfl
  · next q hq =>
    split_ifs with h
    · have h1 := hR q (List.mem_of_getElem? hq)
      have h2 : w = w.take p.1 ++ (q.1 ++ (w.drop p.1).drop q.1.length) := by
        conv_lhs => rw [← List.take_append_drop p.1 w,
          ← List.take_append_drop q.1.length (w.drop p.1), h]
      conv_rhs => rw [h2]
      simp only [ev_append, h1, mul_assoc]
    · rfl

lemma ev_run {M : Type u} [Monoid M] {x : Fin 3 → M} {R : List (Word × Word)}
    (hR : ∀ q ∈ R, ev x q.1 = ev x q.2) (ch : List (ℕ × ℕ)) (w : Word) :
    ev x (run R w ch) = ev x w := by
  induction ch generalizing w with
  | nil => rfl
  | cons p ch ih => exact (ih _).trans (ev_app hR w p)

/-- The rule `(l, r)` follows from one of the relators in `B`. -/
def okRule (B : List Word) (q : Word × Word) : Bool :=
  B.any fun r => (List.range r.length).any fun i =>
    r.rotate i == q.1 ++ q.2.reverse || r.reverse.rotate i == q.1 ++ q.2.reverse

section Group
variable {M : Type u} [Group M] {x : Fin 3 → M}

lemma ev_reverse (h2 : ∀ s, x s * x s = 1) (w : Word) : ev x w.reverse = (ev x w)⁻¹ := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.reverse_cons, ev_append, ih, ev_cons, ev_cons, ev_nil, mul_one, mul_inv_rev,
      inv_eq_of_mul_eq_one_left (h2 s)]

lemma ev_rotate {w : Word} (h : ev x w = 1) (i : ℕ) : ev x (w.rotate i) = 1 := by
  unfold ev at *
  rw [List.map_rotate]
  exact List.prod_rotate_eq_one_of_prod_eq_one h i

/-- Accepted rules are correct. -/
lemma ev_rules (h2 : ∀ s, x s * x s = 1) {B : List Word} (hB : ∀ r ∈ B, ev x r = 1)
    {R : List (Word × Word)} (hR : R.all (okRule B) = true) (q) (hq : q ∈ R) :
    ev x q.1 = ev x q.2 := by
  have h := List.all_eq_true.1 hR q hq
  unfold okRule at h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  obtain ⟨i, -, h⟩ := List.any_eq_true.1 h
  have key : ev x (q.1 ++ q.2.reverse) = 1 := by
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · rw [← eq_of_beq h]; exact ev_rotate (hB r hr) i
    · rw [← eq_of_beq h]
      exact ev_rotate (by rw [ev_reverse h2, hB r hr, inv_one]) i
  rw [ev_append, ev_reverse h2] at key
  exact mul_inv_eq_one.1 key

end Group

end Order4
