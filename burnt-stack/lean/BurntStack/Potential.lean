import BurntStack.Change

/-!
# Lists: consecutive neighbours and how reversal changes them

`S e s` is three times the number of places where the next pancake is `e` more than the one above,
minus the number of maximal runs of such places.
-/

namespace BurntStack

/-- turn a pile upside down -/
def rn (p : List ℤ) : List ℤ := p.reverse.map (- ·)

/-- first, second, last and last but one entry, `0` if missing -/
def hd (l : List ℤ) : ℤ := l.headD 0
def sec (l : List ℤ) : ℤ := hd l.tail
def lst (l : List ℤ) : ℤ := hd l.reverse
def pen (l : List ℤ) : ℤ := sec l.reverse

/-- `1` if `y = x + e`, otherwise `0` -/
def ad (e x y : ℤ) : ℤ := if y = x + e then 1 else 0
/-- do the first two entries form a consecutive pair? -/
def fp (e : ℤ) (l : List ℤ) : ℤ := if 2 ≤ l.length then ad e (hd l) (sec l) else 0
/-- do the last two entries form a consecutive pair? -/
def lp (e : ℤ) (l : List ℤ) : ℤ := if 2 ≤ l.length then ad e (pen l) (lst l) else 0

def S (e : ℤ) : List ℤ → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: t => ad e a b * (2 + fp e (b :: t)) + S e (b :: t)

@[simp] theorem hd_cons (a : ℤ) (t : List ℤ) : hd (a :: t) = a := rfl
@[simp] theorem sec_cons (a : ℤ) (t : List ℤ) : sec (a :: t) = hd t := rfl
@[simp] theorem lst_concat (a : ℤ) (t : List ℤ) : lst (t ++ [a]) = a := by simp [lst]
@[simp] theorem pen_concat (a : ℤ) (t : List ℤ) : pen (t ++ [a]) = lst t := by simp [pen, lst]
theorem hd_neg (l : List ℤ) : hd (l.map (- ·)) = - hd l := by cases l <;> simp [hd]
theorem rn_rn (p : List ℤ) : rn (rn p) = p := by simp [rn, ← List.map_reverse]
theorem rn_append (p q : List ℤ) : rn (p ++ q) = rn q ++ rn p := by simp [rn]
@[simp] theorem rn_length (p : List ℤ) : (rn p).length = p.length := by simp [rn]
theorem rn_cons (a : ℤ) (p : List ℤ) : rn (a :: p) = rn p ++ [-a] := by simp [rn]
theorem hd_rn (p : List ℤ) : hd (rn p) = - lst p := hd_neg _
theorem sec_rn (p : List ℤ) : sec (rn p) = - pen p := by
  simp only [sec, rn, pen, ← List.map_tail, hd_neg]
theorem lst_rn (p : List ℤ) : lst (rn p) = - hd p := by
  have := hd_rn (rn p); rw [rn_rn] at this; omega
theorem pen_rn (p : List ℤ) : pen (rn p) = - sec p := by
  have := sec_rn (rn p); rw [rn_rn] at this; omega
theorem hd_append {p : List ℤ} (h : p ≠ []) (q : List ℤ) : hd (p ++ q) = hd p := by
  cases p <;> simp_all
theorem lst_append (p : List ℤ) {q : List ℤ} (h : q ≠ []) : lst (p ++ q) = lst q := by
  unfold lst; rw [List.reverse_append, hd_append (by simpa using h)]
theorem lst_cons (a : ℤ) {q : List ℤ} (h : q ≠ []) : lst (a :: q) = lst q := lst_append [a] h
theorem sec_append {p : List ℤ} (h : 2 ≤ p.length) (q : List ℤ) : sec (p ++ q) = sec p := by
  match p, h with
  | a :: b :: t, _ => simp
theorem pen_append (p : List ℤ) {q : List ℤ} (h : 2 ≤ q.length) : pen (p ++ q) = pen q := by
  unfold pen; rw [List.reverse_append, sec_append (by simpa using h)]
theorem ad_neg (e x y : ℤ) : ad e (-y) (-x) = ad e x y := by
  unfold ad; congr 1; simp only [eq_iff_iff]; omega
theorem fp_rn (e : ℤ) (p : List ℤ) : fp e (rn p) = lp e p := by
  unfold fp lp; rw [rn_length, hd_rn, sec_rn, ad_neg]
theorem lp_rn (e : ℤ) (p : List ℤ) : lp e (rn p) = fp e p := by
  unfold fp lp; rw [rn_length, lst_rn, pen_rn, ad_neg]
theorem rn_ne {p : List ℤ} (h : p ≠ []) : rn p ≠ [] := by simpa [rn] using h
theorem fp_append (e : ℤ) {p : List ℤ} (h : 2 ≤ p.length) (q : List ℤ) : fp e (p ++ q) = fp e p := by
  have : p ≠ [] := by rintro rfl; simp at h
  unfold fp; rw [hd_append this, sec_append h, ite_eq_left h, ite_eq_left (by simp; omega)]
theorem lp_append (e : ℤ) (p : List ℤ) {q : List ℤ} (h : 2 ≤ q.length) : lp e (p ++ q) = lp e q := by
  have : q ≠ [] := by rintro rfl; simp at h
  unfold lp; rw [lst_append p this, pen_append p h, ite_eq_left h, ite_eq_left (by simp; omega)]

theorem S_append (e : ℤ) : ∀ {p q : List ℤ}, p ≠ [] → q ≠ [] →
    S e (p ++ q) = S e p + S e q + ad e (lst p) (hd q) * (2 + lp e p + fp e q)
  | [a], b :: t, _, _ => by simp [S, lst, lp]; ring
  | a :: b :: [], c :: t, _, _ => by simp [S, lst, lp, fp, pen]; ring
  | a :: b :: c :: t, q, _, hq => by
    have ih := S_append e (p := b :: c :: t) (by simp) hq
    have h1 : lst (a :: b :: c :: t) = lst (b :: c :: t) := lst_cons _ (by simp)
    have h2 : lp e (a :: b :: c :: t) = lp e (b :: c :: t) := lp_append e [a] (by simp)
    rw [h1, h2]
    simp only [List.cons_append] at ih ⊢
    rw [S, ih, S.eq_def e (a :: b :: c :: t)]
    simp [fp]; ring

theorem S_rn (e : ℤ) : ∀ p : List ℤ, S e (rn p) = S e p
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => by
    rw [rn_cons, S_append e (rn_ne (by simp)) (by simp), S_rn e (b :: t), lst_rn, lp_rn, S]
    have : ad e (-hd (b :: t)) (hd [-a]) = ad e a b := ad_neg e a b
    rw [this]; simp [S, fp]; ring

/-- do pancakes 1 and 2 lie next to each other in the final way? -/
def Occ (e : ℤ) : List ℤ → Prop
  | [] => False
  | [_] => False
  | a :: b :: t => Pr e a b ∨ Occ e (b :: t)
theorem Pr_neg (e x y : ℤ) : Pr e (-y) (-x) ↔ Pr e x y := by unfold Pr; omega
theorem Occ_append (e : ℤ) : ∀ {p q : List ℤ}, p ≠ [] → q ≠ [] →
    (Occ e (p ++ q) ↔ Occ e p ∨ Occ e q ∨ Pr e (lst p) (hd q))
  | [a], b :: t, _, _ => by simp [Occ, lst]; tauto
  | a :: b :: t, q, _, hq => by
    have ih := Occ_append e (p := b :: t) (by simp) hq
    have h1 : lst (a :: b :: t) = lst (b :: t) := lst_cons _ (by simp)
    rw [h1]
    simp only [List.cons_append] at ih ⊢
    rw [Occ, ih, Occ]; tauto
theorem Occ_rn (e : ℤ) : ∀ p : List ℤ, Occ e (rn p) ↔ Occ e p
  | [] => Iff.rfl
  | [a] => Iff.rfl
  | a :: b :: t => by
    rw [rn_cons, Occ_append e (rn_ne (by simp)) (by simp), Occ_rn e (b :: t), lst_rn, Occ]
    have : Pr e (-hd (b :: t)) (hd [-a]) ↔ Pr e a b := Pr_neg e a b
    rw [this]; simp [Occ]; tauto

end BurntStack
