import PancakeBounds.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The potential of Gates and Papadimitriou

Pancakes are numbers modulo `n`; neighbours differ by one modulo `n`. `S s` is five times the
number of places where neighbours touch, minus twice the number of maximal runs of such places.
-/

namespace Pancake.Upper

variable {n : ℕ}

/-- neighbours modulo `n` -/
def Ad (x y : ZMod n) : Prop := y = x + 1 ∨ y = x - 1

instance (x y : ZMod n) : Decidable (Ad x y) := by unfold Ad; infer_instance

theorem Ad.symm {x y : ZMod n} (h : Ad x y) : Ad y x := by
  rcases h with rfl | rfl
  · right; ring
  · left; ring
theorem ad_comm {x y : ZMod n} : Ad x y ↔ Ad y x := ⟨Ad.symm, Ad.symm⟩

/-- `1` if the first two entries touch in the right way, else `0` -/
def fp : List (ZMod n) → ℕ
  | a :: b :: _ => if Ad a b then 1 else 0
  | _ => 0

/-- the potential -/
def S : List (ZMod n) → ℕ
  | a :: b :: t => (if Ad a b then 3 + 2 * fp (b :: t) else 0) + S (b :: t)
  | _ => 0

/-- what is gained where `p` meets `q` -/
def J (p q : List (ZMod n)) : ℕ :=
  match p.reverse, q with
  | x :: _, y :: _ => if Ad x y then 3 + 2 * fp p.reverse + 2 * fp q else 0
  | _, _ => 0

@[simp] theorem S_nil : S ([] : List (ZMod n)) = 0 := rfl
@[simp] theorem S_one (a : ZMod n) : S [a] = 0 := rfl
@[simp] theorem fp_one (a : ZMod n) : fp [a] = 0 := rfl

theorem fp_le (l : List (ZMod n)) : fp l ≤ 1 := by
  unfold fp; split
  · split_ifs <;> omega
  · omega

theorem S_le : ∀ l : List (ZMod n), S l ≤ 5 * l.length
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    have := S_le (b :: t)
    have h := fp_le (b :: t)
    rw [S]; simp only [List.length_cons] at *
    split_ifs <;> omega

theorem J_concat (p q : List (ZMod n)) (x y : ZMod n) :
    J (p ++ [x]) (y :: q) =
      if Ad x y then 3 + 2 * fp (x :: p.reverse) + 2 * fp (y :: q) else 0 := by
  simp [J]

theorem fp_append {a b : ZMod n} (l q : List (ZMod n)) : fp (a :: b :: l ++ q) = fp (a :: b :: l) :=
  rfl

theorem S_append : ∀ p q : List (ZMod n), S (p ++ q) = S p + S q + J p q
  | [], q => by simp [J]
  | [a], [] => by simp [J]
  | [a], b :: t => by simp [J, S]; ring
  | [a, b], [] => by simp [J]
  | [a, b], c :: t => by
    simp only [List.cons_append, List.nil_append, S, J, List.reverse_cons, List.reverse_nil, fp,
      ad_comm (x := b) (y := a)]
    split_ifs <;> ring
  | a :: b :: c :: t, q => by
    have ih := S_append (b :: c :: t) q
    have h : J (a :: b :: c :: t) q = J (b :: c :: t) q := by
      rcases List.eq_nil_or_concat' (c :: t) with h | ⟨l, x, h⟩
      · simp at h
      · rw [h]
        cases q with
        | nil => simp [J]
        | cons y q =>
          have e1 : a :: b :: (l ++ [x]) = (a :: b :: l) ++ [x] := rfl
          have e2 : b :: (l ++ [x]) = (b :: l) ++ [x] := rfl
          rw [e1, e2, J_concat, J_concat]
          have : fp (x :: (a :: b :: l).reverse) = fp (x :: (b :: l).reverse) := by
            rcases List.eq_nil_or_concat' l with rfl | ⟨l', z, rfl⟩ <;> simp [fp]
          rw [this]
    rw [h]
    simp only [List.cons_append] at ih ⊢
    have e1 : S (a :: b :: c :: (t ++ q)) =
      (if Ad a b then 3 + 2 * fp (b :: c :: t) else 0) + S (b :: c :: (t ++ q)) := rfl
    have e2 : S (a :: b :: c :: t) =
      (if Ad a b then 3 + 2 * fp (b :: c :: t) else 0) + S (b :: c :: t) := rfl
    rw [e1, e2, ih]; ring

theorem S_reverse : ∀ p : List (ZMod n), S p.reverse = S p
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by
    have ih := S_reverse (b :: t)
    have e : (a :: b :: t).reverse = (t.reverse ++ [b]) ++ [a] := by simp
    rw [e, S_append, J_concat, S]
    have e' : t.reverse ++ [b] = (b :: t).reverse := by simp
    rw [e', ih]
    simp [ad_comm (x := b) (y := a)]; ring

/-- nothing is lost by cutting between pancakes that do not belong together -/
theorem S_cut {p q : List (ZMod n)} {x y : ZMod n} (h : ¬ Ad x y) :
    S (p ++ x :: y :: q) = S (p ++ [x]) + S (y :: q) := by
  have : p ++ x :: y :: q = (p ++ [x]) ++ y :: q := by simp
  rw [this, S_append, J_concat, ite_eq_right h, add_zero]

theorem S_ge (p q : List (ZMod n)) : S p + S q ≤ S (p ++ q) := by rw [S_append]; omega

theorem S_join {p q : List (ZMod n)} {x y : ZMod n} (h : Ad x y) :
    S (p ++ x :: y :: q) =
      S (p ++ [x]) + S (y :: q) + (3 + 2 * fp (x :: p.reverse) + 2 * fp (y :: q)) := by
  have : p ++ x :: y :: q = (p ++ [x]) ++ y :: q := by simp
  rw [this, S_append, J_concat, ite_eq_left h]

/-- `t, t + o, t + 2 o, …`, `k` terms -/
def ap (o t : ZMod n) : ℕ → List (ZMod n)
  | 0 => []
  | k + 1 => t :: ap o (t + o) k

@[simp] theorem ap_length (o t : ZMod n) (k : ℕ) : (ap o t k).length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp [ap, ih]

theorem ap_add (o t : ZMod n) (j k : ℕ) : ap o t (j + k) = ap o t j ++ ap o (t + j * o) k := by
  induction j generalizing t with
  | zero => simp [ap]
  | succ j ih =>
    rw [show j + 1 + k = (j + k) + 1 by omega, ap, ap, ih]
    simp only [List.cons_append]; congr 3; push_cast; ring

theorem ap_succ (o t : ZMod n) (k : ℕ) : ap o t (k + 1) = ap o t k ++ [t + k * o] := by
  rw [ap_add]; simp [ap]

theorem mem_ap {o t x : ZMod n} {k : ℕ} : x ∈ ap o t k ↔ ∃ i < k, x = t + i * o := by
  induction k with
  | zero => simp [ap]
  | succ k ih =>
    rw [ap_succ, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, h, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨k, by omega, e⟩
    · rintro ⟨i, h, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inl ⟨i, h, e⟩
      · exact Or.inr e

theorem ap_reverse (o t : ZMod n) (k : ℕ) :
    (ap o t (k + 1)).reverse = ap (-o) (t + k * o) (k + 1) := by
  induction k generalizing t with
  | zero => simp [ap]
  | succ k ih =>
    rw [ap, List.reverse_cons, ih, ap_succ (-o) _ (k + 1)]
    congr 2
    · push_cast; ring
    · push_cast; ring

/-- the longest run at the top -/
theorem top_run (o : ZMod n) : ∀ (t : ZMod n) (l : List (ZMod n)), ∃ k R,
    t :: l = ap o t (k + 1) ++ R ∧ ∀ x R', R = x :: R' → x ≠ t + (k + 1 : ℕ) * o
  | t, [] => ⟨0, [], rfl, by simp⟩
  | t, a :: l => by
    by_cases h : a = t + o
    · obtain ⟨k, R, e, g⟩ := top_run o a l
      refine ⟨k + 1, R, ?_, fun x R' hx => ?_⟩
      · rw [e, h, ap]; rfl
      · have := g x R' hx
        rw [h] at this
        intro hh; apply this; rw [hh]; push_cast; ring
    · refine ⟨0, a :: l, rfl, fun x R' hx => ?_⟩
      simp only [List.cons.injEq] at hx
      rw [← hx.1]; simpa using h

theorem S_ap_le (o t : ZMod n) : ∀ k, S (ap o t (k + 2)) ≤ 5 * k + 3
  | 0 => by simp only [ap, S, fp]; split_ifs <;> simp
  | k + 1 => by
    have := S_ap_le o (t + o) k
    have e : ap o t (k + 1 + 2) = t :: (t + o) :: ap o (t + o + o) (k + 1) := rfl
    have e' : ap o (t + o) (k + 2) = (t + o) :: ap o (t + o + o) (k + 1) := rfl
    rw [e'] at this
    rw [e, S]
    have h := fp_le ((t + o) :: ap o (t + o + o) (k + 1))
    split_ifs <;> omega

end Pancake.Upper
