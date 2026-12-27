import PancakeBounds.ScatterIn
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Set.Finite.List

/-!
# Pairs of stacks with a share of pancakes that are far from short cycles

`Clear P Q R a`: no walk of at most `R` steps in `P` and `Q`, without a step back, leads from `a` to `a`. This says that `P ∪ Q` has no cycle near `a`.
`theoremA` in `ScatterClear.lean`: if at least `θ n` pancakes are clear, the distance of `P` and `Q` is at most `(4/3 - δ) n + C`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset Equiv

/-! ### Walks -/

/-- one step: down (`x.2 = true`) or up in the stack `P` (`x.1 = true`) or `Q` -/
def Step {α : Type} (P Q : Stack α) (x : Bool × Bool) (a b : α) : Prop :=
  if x.2 then Below (if x.1 then P else Q) a b else Below (if x.1 then P else Q) b a

def Walk {α : Type} (P Q : Stack α) : List (Bool × Bool) → α → α → Prop
  | [], a, b => a = b
  | x :: w, a, b => ∃ c, Step P Q x a c ∧ Walk P Q w c b

/-- No closed walk of at most `R` steps starts at `a`. A step is not followed by the same step back. -/
def Clear {α : Type} (P Q : Stack α) (R : ℕ) (a : α) : Prop :=
  ∀ w : List (Bool × Bool), w ≠ [] → w.length ≤ R → (w.IsChain fun x y => x.1 = y.1 → x.2 = y.2) → ¬ Walk P Q w a a

theorem Walk.append {α : Type} {P Q : Stack α} {w w' : List (Bool × Bool)} {a b c : α} (h : Walk P Q w a b) (h' : Walk P Q w' b c) : Walk P Q (w ++ w') a c := by
  induction w generalizing a with
  | nil => rw [show a = b from h]; exact h'
  | cons x w ih => obtain ⟨d, h1, h2⟩ := h; exact ⟨d, h1, ih h2⟩

/-! ### The free group -/

abbrev FG := FreeGroup Bool
def lf {α : Type} (p q : Perm α) : FG →* Perm α := FreeGroup.lift fun b => if b then p else q

def gP : FG := FreeGroup.of true
def gQ : FG := FreeGroup.of false
def gW : List ℤ → FG
  | [] => 1
  | e :: u => gW u * (gP * gQ ^ e)

section
variable {α : Type} {p q : Perm α}

theorem lf_P : lf p q gP = p := by simp [lf, gP]
theorem lf_Q : lf p q gQ = q := by simp [lf, gQ]
theorem lf_W (u : List ℤ) (a : α) : lf p q (gW u) a = Wd p q u a := by
  induction u generalizing a with
  | nil => simp [gW, Wd]
  | cons e u ih => rw [gW, map_mul, Perm.mul_apply, map_mul, map_zpow, lf_P, lf_Q, Perm.mul_apply, ih]; rfl
theorem lf_QW (d : ℤ) (u : List ℤ) (a : α) : lf p q (gQ ^ d * gW u) a = (q ^ d) (Wd p q u a) := by
  rw [map_mul, Perm.mul_apply, map_zpow, lf_Q, lf_W]

theorem norm_W (u : List ℤ) {k : ℕ} (h : ∀ e ∈ u, |e| ≤ k) : (gW u).norm ≤ u.length * (k + 1) := by
  induction u with
  | nil => simp [gW]
  | cons e u ih =>
    have h1 := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have h2 : e.natAbs ≤ k := by have := h e List.mem_cons_self; rw [Int.abs_eq_natAbs] at this; omega
    have h3 := FreeGroup.norm_mul_le (gW u) (gP * gQ ^ e)
    have h4 := FreeGroup.norm_mul_le gP (gQ ^ e)
    have h5 : (gQ ^ e).norm = e.natAbs := FreeGroup.norm_of_zpow _ _
    have h6 : gP.norm = 1 := FreeGroup.norm_of _
    rw [gW, List.length_cons, Nat.add_mul, one_mul]
    omega
theorem norm_QW (d : ℤ) (u : List ℤ) {k : ℕ} (h : ∀ e ∈ u, |e| ≤ k) : (gQ ^ d * gW u).norm ≤ d.natAbs + u.length * (k + 1) := by
  have h1 := norm_W u h
  have h2 := FreeGroup.norm_mul_le (gQ ^ d) (gW u)
  have h3 : (gQ ^ d).norm = d.natAbs := FreeGroup.norm_of_zpow _ _
  omega

/-! Different words are different elements: `q` changes the number at the place where we are, `p` goes to the next place. -/

abbrev Tape := (ℤ → ℤ) × ℤ
def tp : Perm Tape := ⟨fun x => (x.1, x.2 + 1), fun x => (x.1, x.2 - 1), fun x => by simp, fun x => by simp⟩
def tq : Perm Tape := ⟨fun x => (Function.update x.1 x.2 (x.1 x.2 + 1), x.2), fun x => (Function.update x.1 x.2 (x.1 x.2 - 1), x.2),
  fun x => by simp, fun x => by simp⟩

theorem tq_nat (k : ℕ) (f : ℤ → ℤ) (x : ℤ) : (tq ^ k) (f, x) = (Function.update f x (f x + k), x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih]; simp [tq, add_assoc]
theorem tq_int (d : ℤ) (f : ℤ → ℤ) (x : ℤ) : (tq ^ d) (f, x) = (Function.update f x (f x + d), x) := by
  rcases Int.eq_nat_or_neg d with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, tq_nat]
  · rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, tq_nat]; simp

/-- what a word writes -/
theorem tape_W (u : List ℤ) (f : ℤ → ℤ) (x : ℤ) (hf : ∀ y, x ≤ y → f y = 0) : (Wd tp tq u (f, x)).2 = x + u.length ∧
    (∀ y < x, (Wd tp tq u (f, x)).1 y = f y) ∧ (∀ i : ℕ, (Wd tp tq u (f, x)).1 (x + i) = u.getD i 0) := by
  induction u generalizing f x with
  | nil => refine ⟨by simp [Wd], fun _ _ => rfl, fun i => ?_⟩; simp [Wd, hf]
  | cons e u ih =>
    have e1 : Wd tp tq (e :: u) (f, x) = Wd tp tq u (Function.update f x (f x + e), x + 1) := by rw [Wd, tq_int]; rfl
    obtain ⟨h1, h2, h3⟩ := ih (Function.update f x (f x + e)) (x + 1) fun y hy => by
      rw [Function.update_of_ne (by omega)]; exact hf y (by omega)
    rw [e1]
    refine ⟨by rw [h1]; push_cast [List.length_cons]; ring, fun y hy => by rw [h2 y (by omega), Function.update_of_ne (by omega)], fun i => ?_⟩
    cases i with
    | zero => rw [h2 _ (by simp)]; simp [hf]
    | succ i => rw [show x + ((i + 1 : ℕ) : ℤ) = x + 1 + i by push_cast; ring, h3]; simp

theorem word_inj {d d' : ℤ} {u u' : List ℤ} (h : gQ ^ d * gW u = gQ ^ d' * gW u') : d = d' ∧ u = u' := by
  have h1 : (tq ^ d) (Wd tp tq u (fun _ => 0, 0)) = (tq ^ d') (Wd tp tq u' (fun _ => 0, 0)) := by rw [← lf_QW, ← lf_QW, h]
  obtain ⟨a1, a2, a3⟩ := tape_W u (fun _ => 0) 0 fun _ _ => rfl
  obtain ⟨b1, b2, b3⟩ := tape_W u' (fun _ => 0) 0 fun _ _ => rfl
  generalize Wd tp tq u (fun _ => 0, 0) = X at *
  generalize Wd tp tq u' (fun _ => 0, 0) = X' at *
  rcases X with ⟨f, x⟩; rcases X' with ⟨f', x'⟩
  rw [tq_int, tq_int] at h1
  simp only [zero_add] at a1 b1 a3 b3
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have hl : u.length = u'.length := by omega
  obtain rfl := h3
  have h4 : ∀ i : ℕ, i ≠ u.length → u.getD i 0 = u'.getD i 0 := by
    intro i hi
    have := congrFun h2 (i : ℤ)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), a3, b3] at this; exact this
  have h5 : u = u' := by
    refine List.ext_getElem hl fun i hi hi' => ?_
    have := h4 i (by omega)
    simpa [List.getD_eq_getElem?_getD, hi, hi'] using this
  subst h5
  have := congrFun h2 x
  rw [Function.update_self, Function.update_self] at this
  have h6 := a3 u.length; have h7 := b3 u.length
  rw [← a1] at h6 h7
  exact ⟨by linarith, rfl⟩

/-- no short element fixes `a` -/
def Tr0 (p q : Perm α) (R : ℕ) (a : α) : Prop := ∀ g : FG, g ≠ 1 → g.norm ≤ R → lf p q g a ≠ a

theorem Tr0.fr {R L : ℕ} (hR : 2 * (L + L * (L + 1)) ≤ R) {a : α} (H : Tr0 p q R a) : Fr p q L a := by
  intro d d' u u' h1 h2 h3 h4 h5 h6 h
  refine word_inj ?_
  by_contra hne
  refine H ((gQ ^ d' * gW u')⁻¹ * (gQ ^ d * gW u)) (fun h7 => hne (inv_mul_eq_one.1 h7).symm) ?_ ?_
  · have n1 := norm_QW d u h5
    have n2 := norm_QW d' u' h6
    have n3 := FreeGroup.norm_mul_le (gQ ^ d' * gW u')⁻¹ (gQ ^ d * gW u)
    rw [FreeGroup.norm_inv_eq] at n3
    have k1 : d.natAbs ≤ L := by rw [Int.abs_eq_natAbs] at h1; omega
    have k2 : d'.natAbs ≤ L := by rw [Int.abs_eq_natAbs] at h2; omega
    have m1 := Nat.mul_le_mul_right (L + 1) h3
    have m2 := Nat.mul_le_mul_right (L + 1) h4
    omega
  · rw [map_mul, Perm.mul_apply, lf_QW, h, map_inv, Perm.inv_eq_iff_eq, lf_QW]

/-- the free places whose surroundings are inside -/
def Sg (p q : Perm α) (Nc : α → Prop) (R : ℕ) : Set α := {a | Tr0 p q R a ∧ ∀ g : FG, g.norm ≤ R → Nc (lf p q g a)}

theorem Sg.anti {Nc : α → Prop} {R R' : ℕ} (h : R' ≤ R) : Sg p q Nc R ⊆ Sg p q Nc R' :=
  fun a H => ⟨fun g h1 h2 => H.1 g h1 (h2.trans h), fun g h1 => H.2 g (h1.trans h)⟩

theorem Sg.move {Nc : α → Prop} {R R' : ℕ} {a : α} (H : a ∈ Sg p q Nc R) (h : FG) (hR : R' + 2 * h.norm ≤ R) : lf p q h a ∈ Sg p q Nc R' := by
  constructor
  · intro g hg hn e
    refine H.1 (h⁻¹ * (g * h)) (fun h1 => hg ?_) ?_ ?_
    · have := inv_mul_eq_one.1 h1
      simpa using this.symm
    · have n1 := FreeGroup.norm_mul_le h⁻¹ (g * h)
      have n2 := FreeGroup.norm_mul_le g h
      rw [FreeGroup.norm_inv_eq] at n1; omega
    · rw [map_mul, map_mul, Perm.mul_apply, Perm.mul_apply, e, map_inv, Perm.inv_eq_iff_eq]
  · intro g hn
    rw [← Perm.mul_apply, ← map_mul]
    exact H.2 _ ((FreeGroup.norm_mul_le g h).trans (by omega))
end

/-! ### The successors in a stack -/

theorem exists_suc {α : Type} [DecidableEq α] {P : Stack α} (hP : Full P) : ∃ p : Perm α, Suc P p := by
  refine ⟨(P.map Prod.fst).formPerm, ?_⟩
  rintro a b ⟨A, B, h⟩
  have h1 := hP.1
  have h2 : (P.map Prod.fst)[A.length]? = some a := by rw [h]; simp
  have h3 : (P.map Prod.fst)[A.length + 1]? = some b := by rw [h]; simp
  obtain ⟨h4, h2⟩ := List.getElem?_eq_some_iff.1 h2
  obtain ⟨h5, h3⟩ := List.getElem?_eq_some_iff.1 h3
  rw [← h2, List.formPerm_apply_lt_getElem _ h1 _ h5, h3]

section
variable {n : ℕ} {P : Stack (Fin n)} {p : Perm (Fin n)}

/-- a place inside both stacks -/
def Nc (P : Stack (Fin n)) (a : Fin n) : Prop := (∃ b, Below P b a) ∧ 3 ≤ a.val ∧ a.val + 3 < n

theorem step_of (hp : Suc P p) {x : Bool × Bool} {c : Fin n} (h : Nc P c) (h' : Nc P (lf p (finRotate n) (FreeGroup.mk [x]) c)) :
    Step P (sorted n) x c (lf p (finRotate n) (FreeGroup.mk [x]) c) := by
  have hq : ∀ c : Fin n, c.val + 1 < n → (finRotate n c).val = c.val + 1 := fun c h => rot_val h
  rcases x with ⟨_ | _, _ | _⟩
  · -- up in the sorted stack
    have e : lf p (finRotate n) (FreeGroup.mk [(false, false)]) c = (finRotate n)⁻¹ c := by simp [lf]
    rw [e] at h' ⊢
    show Below (sorted n) _ _
    rw [below_sorted]
    have := hq ((finRotate n)⁻¹ c) (by have := h'.2.2; omega)
    rw [← this, show finRotate n ((finRotate n)⁻¹ c) = c from Equiv.apply_symm_apply _ _]
  · have e : lf p (finRotate n) (FreeGroup.mk [(false, true)]) c = finRotate n c := by simp [lf]
    rw [e]
    show Below (sorted n) _ _
    rw [below_sorted, hq c (by have := h.2.2; omega)]
  · have e : lf p (finRotate n) (FreeGroup.mk [(true, false)]) c = p⁻¹ c := by simp [lf]
    rw [e]
    show Below P _ _
    obtain ⟨b, hb⟩ := h.1
    rw [show p⁻¹ c = b by rw [Perm.inv_eq_iff_eq, hp _ _ hb]]; exact hb
  · have e : lf p (finRotate n) (FreeGroup.mk [(true, true)]) c = p c := by simp [lf]
    rw [e] at h' ⊢
    show Below P _ _
    obtain ⟨b, hb⟩ := h'.1
    rwa [p.injective (hp _ _ hb)] at hb

theorem walk_of (hp : Suc P p) {R : ℕ} {a : Fin n} (H : ∀ g : FG, g.norm ≤ R → Nc P (lf p (finRotate n) g a)) : ∀ w : List (Bool × Bool), w.length ≤ R →
    Walk P (sorted n) w.reverse a (lf p (finRotate n) (FreeGroup.mk w) a)
  | [], _ => by
    show a = _
    rw [show (FreeGroup.mk [] : FG) = 1 from rfl, map_one]; rfl
  | x :: w, h => by
    have h0 : w.length ≤ R := by simp at h; omega
    have h1 := walk_of hp H w h0
    have e : (FreeGroup.mk (x :: w) : FG) = FreeGroup.mk [x] * FreeGroup.mk w := by rw [FreeGroup.mul_mk]; rfl
    have h2 := H (FreeGroup.mk (x :: w)) (FreeGroup.norm_mk_le.trans h)
    rw [e, map_mul, Perm.mul_apply] at h2 ⊢
    rw [List.reverse_cons]
    exact h1.append ⟨_, step_of hp (H _ (FreeGroup.norm_mk_le.trans h0)) h2, rfl⟩

theorem clear_free (hp : Suc P p) {R : ℕ} {a : Fin n} (H : ∀ g : FG, g.norm ≤ R → Nc P (lf p (finRotate n) g a)) (hc : Clear P (sorted n) R a) :
    a ∈ Sg p (finRotate n) (Nc P) R := by
  refine ⟨fun g hg hn e => ?_, H⟩
  have h1 := walk_of hp H g.toWord hn
  rw [FreeGroup.mk_toWord, e] at h1
  refine hc g.toWord.reverse ?_ (by rw [List.length_reverse]; exact hn) ?_ h1
  · intro h; exact hg (FreeGroup.toWord_eq_nil_iff.1 (List.reverse_eq_nil_iff.1 h))
  · rw [List.isChain_reverse]
    exact (FreeGroup.isReduced_toWord (x := g)).imp fun x y h h' => (h h'.symm).symm

theorem inside_card (hP : Full P) (R : ℕ) : {a | ¬ ∀ g : FG, g.norm ≤ R → Nc P (lf p (finRotate n) g a)}.ncard ≤ {w : List (Bool × Bool) | w.length ≤ R}.ncard * 7 := by
  classical
  have hf : {w : List (Bool × Bool) | w.length ≤ R}.Finite := List.finite_length_le _ _
  refine (card_rel (B := {w : List (Bool × Bool) | w.length ≤ R} ×ˢ {a : Fin n | ¬ Nc P a}) (hf.prod (Set.toFinite _))
    (fun a x => x.2 = lf p (finRotate n) (FreeGroup.mk x.1) a) ?_ ?_).trans ?_
  · intro a ha
    simp only [Set.mem_ofPred_eq, not_forall] at ha
    obtain ⟨g, h1, h2⟩ := ha
    exact ⟨(g.toWord, lf p (finRotate n) g a), ⟨h1, h2⟩, by rw [FreeGroup.mk_toWord]⟩
  · rintro a a' x - - h1 h2
    exact (lf p (finRotate n) (FreeGroup.mk x.1)).injective (h1.symm.trans h2)
  · rw [Set.ncard_prod]
    exact Nat.mul_le_mul_left _ (low_card n P hP)
end

end Pancake.FT.Scat
