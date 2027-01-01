import PancakeBounds.RowLinks
import PancakeBounds.RowLossData

/-!
# Two long links never block a row

Here every cut has at most one linked slot, `in` for the first visits and `out` for the later ones: this is how
links lie when the sides are chosen by the "outward rule". `four_good`: if two such links join four different
cuts and have span three or more, the row works in one direction, whatever the position of the links and the
length of the row. Two more quiet visits side by side never do harm (`Good.pair`), so a finite check is enough
(`table_ok`, by the kernel). The result for a whole row is `split_third` in `RowSplit.lean`.
-/

namespace Pancake.Rows
variable {ι κ : Type*}

/-! ### Working rows -/

/-- the row `vs` can be carried out in the given order with all the links `l` respected -/
def Wk (l : List (Slot ι × Slot ι)) (vs : List ι) : Prop :=
  ∃ L, Run vs L ∧ ∀ p ∈ l, Facing L p.1 p.2
/-- the same, in the given order or in the opposite one -/
def Good (l : List (Slot ι × Slot ι)) (vs : List ι) : Prop :=
  Wk l vs ∨ Wk (l.map fun p => (sw p.1, sw p.2)) vs.reverse

theorem Wk.ext {l : List (Slot ι × Slot ι)} {vs : List ι} (h : Wk l vs) (P S : List ι) :
    Wk l (P ++ (vs ++ S)) := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨_, (h1.append (run_ups S)).push P, fun p hp => ((h2 p hp).left _).right _⟩

theorem Run.bottom {V ws ws' : List ι} {K : List (Cut ι)}
    (hb : ∀ L, Run ws L → Run ws' (L ++ K)) {L : List (Cut ι)} (h : Run (V ++ ws) L) :
    Run (V ++ ws') (L ++ K) := by
  induction V generalizing L with
  | nil => exact hb L h
  | cons v V ih =>
    cases h with
    | cons A B h =>
      have := ih h
      rw [List.append_assoc] at this
      simpa using Run.cons (t := v) A (B ++ K) this

/-- **Two more visits side by side, without links, do no harm**, wherever they are put in. -/
theorem Wk.pair {l : List (Slot ι × Slot ι)} {V ws : List ι} (h : Wk l (V ++ ws)) (u u' : ι) :
    Wk l (V ++ u :: u' :: ws) := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L ++ [(u, true), (u', true)], h1.bottom fun K hK => ?_, fun p hp => (h2 p hp).left _⟩
  have a : Run (u' :: ws) (rv K ++ [(u', true)]) := Run.insert (B := []) (by simpa using hK) u'
  simpa [rv_rv] using Run.insert a u

theorem Good.pair {l : List (Slot ι × Slot ι)} {V ws : List ι} (h : Good l (V ++ ws)) (u u' : ι) :
    Good l (V ++ u :: u' :: ws) := by
  rcases h with h | h
  · exact Or.inl (h.pair u u')
  · right
    rw [List.reverse_append] at h
    simpa using h.pair u' u

theorem Good.ext {l : List (Slot ι × Slot ι)} {vs : List ι} (h : Good l vs) (P S : List ι) :
    Good l (P ++ (vs ++ S)) := by
  rcases h with h | h
  · exact Or.inl (h.ext P S)
  · right; simpa using h.ext S.reverse P.reverse

/-! ### Two long links: a finite check -/

/-- a stack for the visits `vs`, each put in below as many cuts as the list says -/
def build : List ι → List ℕ → List (Cut ι)
  | [], _ => []
  | v :: vs, ps => rv ((build vs ps.tail).take (ps.headD 0)) ++ (v, true) :: (build vs ps.tail).drop (ps.headD 0)
theorem run_build : ∀ (vs : List ι) (ps : List ℕ), Run vs (build vs ps)
  | [], _ => .nil
  | v :: vs, ps => Run.insert (by rw [List.take_append_drop]; exact run_build vs ps.tail) v

def faceB (s t : Slot ℕ) : List (Cut ℕ) → Bool
  | x :: y :: L => (lower x == s && upper y == t) || (lower x == t && upper y == s) || faceB s t (y :: L)
  | _ => false
theorem facing_of_faceB {s t : Slot ℕ} : ∀ {L : List (Cut ℕ)}, faceB s t L = true → Facing L s t
  | [], h => by simp [faceB] at h
  | [_], h => by simp [faceB] at h
  | x :: y :: L, h => by
    simp only [faceB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨[], x, y, L, rfl, h⟩
    · exact (facing_of_faceB h).right [x]

/-- the four linked cuts: which one is joined to which -/
def ends : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (2, 3))
  | 1 => ((0, 2), (1, 3))
  | _ => ((0, 3), (1, 2))
/-- the place of the `i`-th linked cut, if `p`, `q`, `r` cuts lie between them -/
def place (p q r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => p + 1
  | 2 => p + q + 2
  | _ => p + q + r + 3
/-- both links have span three or more -/
def Long (m p q r : ℕ) : Prop :=
  place p q r (ends m).1.1 + 3 ≤ place p q r (ends m).1.2 ∧
  place p q r (ends m).2.1 + 3 ≤ place p q r (ends m).2.2
instance (m p q r : ℕ) : Decidable (Long m p q r) := inferInstanceAs (Decidable (_ ∧ _))

/-- the two links; the linked slots are `in` for the first `h` of the four cuts and `out` for the others -/
def links (g : ℕ → ι) (h m : ℕ) : List (Slot ι × Slot ι) :=
  [((g (ends m).1.1, decide (h ≤ (ends m).1.1)), (g (ends m).1.2, decide (h ≤ (ends m).1.2))),
   ((g (ends m).2.1, decide (h ≤ (ends m).2.1)), (g (ends m).2.2, decide (h ≤ (ends m).2.2)))]

def check (p q r m h : ℕ) (c : List ℕ) : Bool :=
  if c.headD 0 = 0 then
    (links (place p q r) h m).all fun x => faceB x.1 x.2 (build (List.range (p + q + r + 4)) c.tail)
  else
    (links (place p q r) h m).all fun x =>
      faceB (sw x.1) (sw x.2) (build (List.range (p + q + r + 4)).reverse c.tail)
theorem good_of_check {p q r m h : ℕ} {c : List ℕ} (hc : check p q r m h c = true) :
    Good (links (place p q r) h m) (List.range (p + q + r + 4)) := by
  unfold check at hc
  split at hc
  · exact Or.inl ⟨_, run_build _ _, fun x hx => facing_of_faceB (List.all_eq_true.1 hc x hx)⟩
  · refine Or.inr ⟨_, run_build _ c.tail, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact facing_of_faceB (List.all_eq_true.1 hc y hy)

theorem table_ok : ((List.range 5).all fun p => (List.range 5).all fun q => (List.range 5).all fun r =>
    (List.range 3).all fun m => (List.range 5).all fun h => !decide (Long m p q r) ||
      check p q r m h ((twoCert.getD p []).getD (75 * q + 15 * r + 5 * m + h) [])) = true := by
  decide +kernel

theorem small {p q r m h : ℕ} (hp : p < 5) (hq : q < 5) (hr : r < 5) (hm : m < 3) (hh : h < 5)
    (hl : Long m p q r) : Good (links (place p q r) h m) (List.range (p + q + r + 4)) := by
  have := table_ok
  simp only [List.all_eq_true, List.mem_range] at this
  have := this p hp q hq r hr m hm h hh
  simp only [hl, decide_true, Bool.not_true, Bool.false_or] at this
  exact good_of_check this

/-! ### Two long links in a row of any length -/

theorem Run.map (f : ι → κ) {vs : List ι} {L : List (Cut ι)} (h : Run vs L) :
    Run (vs.map f) (L.map fun x => (f x.1, x.2)) := by
  induction h with
  | nil => exact .nil
  | @cons t vs A B _ ih =>
    have := Run.cons (t := f t) (A.map fun x => (f x.1, x.2)) (B.map fun x => (f x.1, x.2)) (vs := vs.map f)
      (by simpa [rv, List.map_reverse, Function.comp_def] using ih)
    simpa using this
theorem Facing.map (f : ι → κ) {L : List (Cut ι)} {s t : Slot ι} (h : Facing L s t) :
    Facing (L.map fun x => (f x.1, x.2)) (f s.1, s.2) (f t.1, t.2) := by
  obtain ⟨A, x, y, B, rfl, h⟩ := h
  refine ⟨A.map fun x => (f x.1, x.2), (f x.1, x.2), (f y.1, y.2), B.map fun x => (f x.1, x.2), by simp, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
theorem Wk.map (f : ι → κ) {l : List (Slot ι × Slot ι)} {vs : List ι} (h : Wk l vs) :
    Wk (l.map fun p => ((f p.1.1, p.1.2), (f p.2.1, p.2.2))) (vs.map f) := by
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨_, h1.map f, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact (h2 q hq).map f
theorem Good.map (f : ι → κ) {l : List (Slot ι × Slot ι)} {vs : List ι} (h : Good l vs) :
    Good (l.map fun p => ((f p.1.1, p.1.2), (f p.2.1, p.2.2))) (vs.map f) := by
  rcases h with h | h
  · exact Or.inl (h.map f)
  · right
    have := h.map f
    simpa [sw, Function.comp_def, List.map_reverse] using this

/-- the four cuts by number -/
def four (a b c d : ι) : ℕ → ι
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

theorem shrink {n : ℕ} (M : List ι) (h : n + 2 ≤ M.length) : ∃ u u' M', M = u :: u' :: M' ∧ n ≤ M'.length := by
  match M, h with
  | [], h => simp at h
  | [_], h => simp at h
  | u :: u' :: M', h => exact ⟨u, u', M', rfl, by simpa using h⟩

theorem long_shrink {m p q r p' q' r' : ℕ} (hl : Long m p q r) (hm : m < 3) (hp : p' = p ∨ 3 ≤ p')
    (hq : q' = q ∨ 3 ≤ q') (hr : r' = r ∨ 3 ≤ r') : Long m p' q' r' := by
  have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [Long, ends, place] at hl ⊢ <;> omega

theorem four_good (a b c d : ι) (P Q R : List ι) {m h : ℕ} (hm : m < 3) (hh : h < 5)
    (hl : Long m P.length Q.length R.length) :
    Good (links (four a b c d) h m) (a :: (P ++ b :: (Q ++ c :: (R ++ [d])))) := by
  induction hk : P.length + Q.length + R.length using Nat.strong_induction_on generalizing P Q R with
  | _ k ih =>
  subst hk
  by_cases hP : 5 ≤ P.length
  · obtain ⟨u, u', P', rfl, h1⟩ := shrink (n := 3) P hP
    exact (ih _ (by simp) P' Q R (long_shrink hl hm (.inr h1) (.inl rfl) (.inl rfl)) rfl).pair
      (V := [a]) u u'
  by_cases hQ : 5 ≤ Q.length
  · obtain ⟨u, u', Q', rfl, h1⟩ := shrink (n := 3) Q hQ
    have := ih _ (by simp) P Q' R (long_shrink hl hm (.inl rfl) (.inr h1) (.inl rfl)) rfl
    have := Good.pair (V := a :: (P ++ [b])) (ws := Q' ++ c :: (R ++ [d])) (by simpa using this) u u'
    simpa using this
  by_cases hR : 5 ≤ R.length
  · obtain ⟨u, u', R', rfl, h1⟩ := shrink (n := 3) R hR
    have := ih _ (by simp) P Q R' (long_shrink hl hm (.inl rfl) (.inl rfl) (.inr h1)) rfl
    have := Good.pair (V := a :: (P ++ b :: (Q ++ [c]))) (ws := R' ++ [d]) (by simpa using this) u u'
    simpa using this
  have h0 := small (by omega) (by omega) (by omega) hm hh hl
  generalize hw : a :: (P ++ b :: (Q ++ c :: (R ++ [d]))) = w
  have hlen : w.length = P.length + Q.length + R.length + 4 := by subst hw; simp; omega
  have h1 := h0.map (fun i => w.getD i a)
  have e1 : (List.range (P.length + Q.length + R.length + 4)).map (fun i => w.getD i a) = w := by
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, h2]
  have g : ∀ i, w.getD (place P.length Q.length R.length i) a = four a b c d i := by
    intro i
    subst hw
    match i with
    | 0 => rfl
    | 1 => simp [place, four, List.getD_eq_getElem?_getD]
    | 2 =>
      have : P.length + Q.length + 2 = (P.length + (Q.length + 1)) + 1 := by omega
      simp only [place, four, this, List.getD_cons_succ]
      simp [List.getD_eq_getElem?_getD]
    | i + 3 =>
      have : P.length + Q.length + R.length + 3 = (P.length + ((Q.length + (R.length + 1)) + 1)) + 1 := by omega
      simp only [place, four, this, List.getD_cons_succ]
      simp [List.getD_eq_getElem?_getD]
  rw [e1] at h1
  simpa only [links, List.map_cons, List.map_nil, g] using h1

end Pancake.Rows
