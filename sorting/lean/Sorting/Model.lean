import Sorting.Sort
import Sorting.Lift

/-!
# Stacks and the walker

`ν` turns a pancake over: it is the identity for plain pancakes and `x ↦ -x` for burnt ones. A stack is
written on a line so that the place `x + n` holds the turned-over copy of place `x`. Flipping the stack is
then the same as moving the walker (`flip_read`).
-/

namespace Big3Sort
open Letter

/-- Flip the top `k` pancakes; `ν` turns one pancake over. -/
def gflip {α : Type*} (ν : α → α) (k : ℕ) (p : List α) : List α := (p.take k).reverse.map ν ++ p.drop k

/-- How many pancakes a letter flips. -/
def Letter.len (n : ℕ) : Letter → ℕ
  | A => n
  | B => n - 1
  | C => n - 2

/-- Do a whole sequence of flips. -/
def gflips {α : Type*} (ν : α → α) (n : ℕ) (p : List α) (w : List Letter) : List α :=
  w.foldl (fun q l => gflip ν (l.len n) q) p

variable {α : Type*} {ν : α → α} {n : ℕ}

/-- The place `x + n` holds the turned-over copy of place `x`. -/
def Tw (n : ℕ) (ν : α → α) (f : ℤ → α) : Prop := ∀ x, f (x + n) = ν (f x)

/-- The stack that the walker with active gap `a` reads. -/
def rd (n : ℕ) (s : St α) : List α :=
  (List.range n).map fun i : ℕ => if s.2.2 then s.1 (s.2.1 + 1 + i) else s.1 (s.2.1 - 2 - i)

theorem rd_length {s : St α} : (rd n s).length = n := by simp [rd]

theorem Tw.back {f : ℤ → α} (h : Tw n ν f) (hν : ∀ x, ν (ν x) = x) {x y : ℤ} (hxy : x = y + n) : ν (f x) = f y := by
  rw [hxy, h, hν]

theorem Tw.two {f : ℤ → α} (h : Tw n ν f) (hν : ∀ x, ν (ν x) = x) {x y : ℤ} (hxy : x = y + 2 * n) : f x = f y := by
  rw [hxy, show y + 2 * (n : ℤ) = y + n + n by ring, h, h, hν]

theorem Tw.sw {f : ℤ → α} (h : Tw n ν f) (hn : 3 ≤ n) (c : ℤ) : Tw n ν (sw n c f) := by
  intro x
  rw [sw_eq_comp (n := n) c f, (aff_sw_id (by omega) c).per, h, ← sw_eq_comp (n := n) c f]

/-- **The model.** Flipping the stack that the walker reads is one step of the walker. -/
theorem flip_read (hν : ∀ x, ν (ν x) = x) (hn : 3 ≤ n) {s : St α} (h : Tw n ν s.1) (l : Letter) :
    gflip ν (l.len n) (rd n s) = rd n (stp n s l) := by
  obtain ⟨f, a, d⟩ := s
  replace h : Tw n ν f := h
  have swr : ∀ x y : ℤ, (n : ℤ) ∣ x - a → y = x - 1 → sw n a f x = f y := by
    rintro x y h1 rfl; simp [sw, h1]
  have swl : ∀ x y : ℤ, (n : ℤ) ∣ x - (a - 1) → y = x + 1 → sw n a f x = f y := by
    rintro x y h1 rfl
    have : ¬ (n : ℤ) ∣ x - a := fun h' => by
      have := dvd_sub h1 h'
      rw [show x - (a - 1) - (x - a) = 1 by ring] at this
      exact not_dvd_small (by omega) (by omega) this
    simp [sw, h1, this]
  have swo : ∀ x y : ℤ, a < x → x < a - 1 + n → x = y → sw n a f x = f y := by
    rintro x y h1 h2 rfl
    exact sw_window (L := a - 1) f (by omega) (by omega) (by omega) (by omega)
  have swo' : ∀ x y : ℤ, a - n < x → x < a - 1 → x = y → sw n a f x = f y := by
    rintro x y h1 h2 rfl
    exact sw_other f (not_dvd_window (c := a - n + 1) (by omega) (by omega) (by omega))
      (not_dvd_window (c := a - n) (by omega) (by omega) (by omega))
  apply List.ext_getElem
  · cases l <;> simp [gflip, rd, Letter.len]
  intro i h1 h2
  rw [rd_length] at h2
  have key : ∀ k ≤ n, ∀ (h1 : i < (gflip ν k (rd n (f, a, d))).length), (gflip ν k (rd n (f, a, d)))[i] =
      if i < k then ν (if d then f (a + 1 + (k - 1 - i : ℕ)) else f (a - 2 - (k - 1 - i : ℕ)))
      else if d then f (a + 1 + i) else f (a - 2 - i) := by
    intro k hk h1
    by_cases q : i < k
    · simp [gflip, rd, q, Nat.min_eq_left hk]
    · have : k + (i - k) = i := by omega
      simp [gflip, List.getElem_append, rd, q, Nat.min_eq_left hk, this]
  rw [key _ (by cases l <;> simp [Letter.len])]
  cases l <;> cases d <;>
    simp only [Letter.len, rd, stp, sg, List.getElem_map, List.getElem_range, Bool.not_true, Bool.not_false,
      ite_true, Bool.false_eq_true, ite_false]
  · rw [ite_eq_left (by omega)]
    exact (h _).symm.trans (congrArg f (by omega))
  · rw [ite_eq_left (by omega)]
    exact h.back hν (by omega)
  · split_ifs with q
    · exact (h _).symm.trans (congrArg f (by omega))
    · exact (h.two hν (by omega)).symm
  · split_ifs with q
    · exact h.back hν (by omega)
    · exact h.two hν (by omega)
  · split_ifs with q
    · exact (h _).symm.trans (swo _ _ (by omega) (by omega) (by omega)).symm
    · by_cases q' : i = n - 2
      · rw [swl (a + 1 + i) (a + n) ⟨1, by omega⟩ (by omega)]
        exact (h.two hν (by omega)).symm
      · rw [swr (a + 1 + i) (a + n - 1) ⟨1, by omega⟩ (by omega)]
        exact (h.two hν (by omega)).symm
  · split_ifs with q
    · rw [swo' (a - 2 - i) (a - 2 - i) (by omega) (by omega) rfl]
      exact h.back hν (by omega)
    · by_cases q' : i = n - 2
      · rw [swr (a - 2 - i) (a - n - 1) ⟨-1, by omega⟩ (by omega)]
        exact h.two hν (by omega)
      · rw [swl (a - 2 - i) (a - n) ⟨-1, by omega⟩ (by omega)]
        exact h.two hν (by omega)

theorem tw_stp (hn : 3 ≤ n) {s : St α} (h : Tw n ν s.1) (l : Letter) : Tw n ν (stp n s l).1 := by
  cases l
  · exact h
  · exact h
  · exact h.sw hn _

theorem flips_read (hν : ∀ x, ν (ν x) = x) (hn : 3 ≤ n) (w : List Letter) {s : St α} (h : Tw n ν s.1) :
    gflips ν n (rd n s) w = rd n (run n s w) ∧ Tw n ν (run n s w).1 := by
  induction w generalizing s with
  | nil => exact ⟨rfl, h⟩
  | cons l w ih =>
    have := ih (tw_stp hn h l)
    simp only [gflips, run, List.foldl_cons, flip_read hν hn h l] at this ⊢
    exact this

/-! ## The sorted line and its mirror image -/

/-- `T` is the sorted circle, unrolled. `w = 1` for plain and `w = 2` for burnt pancakes. -/
structure Line (n : ℕ) (w : ℤ) (ν : α → α) (T : ℤ → α) : Prop where
  n3 : 3 ≤ n
  w12 : w = 1 ∨ w = 2
  invol : ∀ x, ν (ν x) = x
  tw : Tw n ν T
  inj : ∀ x y, T x = T y ↔ (n : ℤ) * w ∣ x - y

/-- The circle read the other way round. -/
def mir (T : ℤ → α) (x : ℤ) : α := T (-1 - x)

theorem Line.mir {w T} (h : Line n w ν T) : Line n w ν (mir T) := by
  refine ⟨h.n3, h.w12, h.invol, fun x => ?_, fun x y => ?_⟩
  · exact (h.tw.back h.invol (by ring)).symm
  · rw [Big3Sort.mir, Big3Sort.mir, h.inj, show -1 - x - (-1 - y) = -(x - y) by ring, dvd_neg]

/-- `T0` is the sorted line or its mirror image. -/
def Two (T T0 : ℤ → α) : Prop := T0 = T ∨ T0 = mir T

theorem Line.two {w T T0} (h : Line n w ν T) (h0 : Two T T0) : Line n w ν T0 := by
  rcases h0 with rfl | rfl
  · exact h
  · exact h.mir

/-- If a line has a lift towards `T`, it has one towards the mirror image. -/
theorem Line.lift_mir {w T} (h : Line n w ν T) {e : ℤ → ℤ} (he : Aff n e) :
    ∃ e', Aff n e' ∧ (fun x => T (e x)) = fun x => Big3Sort.mir T (e' x) := by
  have hn := h.n3
  have hper : ∀ x : ℤ, (x + n) / n = x / n + 1 := fun x => by
    have := fl_add_mul (n := n) (by omega) x 1; simpa using this
  refine ⟨fun x => -1 - e x + n * (2 * (x / n)), ⟨fun x => ?_, fun x y hxy => ?_⟩, ?_⟩
  · simp only [hper, he.per]; ring
  · refine he.inj x y ?_
    have h1 : (n : ℤ) ∣ n * (2 * (x / n) - 2 * (y / n)) := Dvd.intro _ rfl
    have := dvd_sub h1 hxy
    convert this using 1; ring
  · funext x
    rw [Big3Sort.mir, h.inj]
    rcases h.w12 with rfl | rfl
    · exact ⟨2 * (x / n), by ring⟩
    · exact ⟨x / n, by ring⟩

/-- Two lifts of the same line towards the same goal differ by multiples of `n w`. -/
theorem Line.lift_congr {w T} (h : Line n w ν T) {e e' : ℤ → ℤ}
    (he : (fun x => T (e x)) = fun x => T (e' x)) (x : ℤ) : (n : ℤ) * w ∣ e' x - e x :=
  (h.inj _ _).1 (congrFun he x).symm

theorem Tw.ext {f g : ℤ → α} (hf : Tw n ν f) (hg : Tw n ν g) (hν : ∀ x, ν (ν x) = x) (hn : 0 < n) (c : ℤ)
    (h : ∀ i : ℕ, i < n → f (c + i) = g (c + i)) : f = g := by
  have hs : ∀ (k : ℤ) x, f x = g x → f (x + n * k) = g (x + n * k) := by
    intro k x hx
    induction k using Int.induction_on with
    | zero => simpa using hx
    | succ i ih => rw [show x + n * ((i : ℤ) + 1) = (x + n * i) + n by ring, hf, hg, ih]
    | pred i ih =>
      rw [← hf.back hν (x := x + n * (-(i : ℤ))) (by ring), ← hg.back hν (x := x + n * (-(i : ℤ))) (by ring), ih]
  funext x
  have a := Int.emod_nonneg (x - c) (by omega : (n : ℤ) ≠ 0)
  have b := Int.emod_lt_of_pos (x - c) (by omega : (0 : ℤ) < n)
  have := hs ((x - c) / n) _ (h ((x - c) % n).toNat (by omega))
  rw [Int.toNat_of_nonneg a] at this
  have d := Int.mul_ediv_add_emod (x - c) n
  rwa [show c + (x - c) % n + n * ((x - c) / n) = x by linarith] at this

/-! ## Runs of labelled lines and runs of lifts -/

theorem run_lift (T : ℤ → α) (w : List Letter) : ∀ (e : ℤ → ℤ) (a : ℤ) (d : Bool),
    run n (fun x => T (e x), a, d) w =
      (fun x => T ((run n (e, a, d) w).1 x), (run n (e, a, d) w).2.1, (run n (e, a, d) w).2.2) := by
  induction w with
  | nil => intro e a d; rfl
  | cons l w ih =>
    intro e a d
    have : stp n ((fun x => T (e x), a, d) : St α) l =
        (fun x => T ((stp n (e, a, d) l).1 x), (stp n (e, a, d) l).2.1, (stp n (e, a, d) l).2.2) := by
      cases l
      · rfl
      · rfl
      · simp only [stp]
        congr 1
        funext x
        rw [sw_eq_comp (n := n) a (fun x => T (e x)), sw_eq_comp (n := n) a e]
    simp only [run, List.foldl_cons] at ih ⊢
    rw [this, ih]

/-- Going back from a sorted line, each `C` adds at most one crossing. -/
theorem run_back (hn : 3 ≤ n) (T : ℤ → α) (w : List Letter) : ∀ (s : St α) (e' : ℤ → ℤ), Aff n e' →
    (run n s w).1 = (fun x => T (e' x)) →
    ∃ e, Aff n e ∧ s.1 = (fun x => T (e x)) ∧ N n e ≤ N n e' + 2 * (w.count C : ℤ) := by
  induction w with
  | nil => intro s e' h h'; exact ⟨e', h, h', by simp⟩
  | cons l w ih =>
    intro s e' h h'
    obtain ⟨e, a, b, c⟩ := ih (stp n s l) e' h h'
    cases l
    · exact ⟨e, a, b, by simpa using c⟩
    · exact ⟨e, a, b, by simpa using c⟩
    · refine ⟨sw n s.2.1 e, a.sw (by omega) _, ?_, ?_⟩
      · have := congrArg (sw (n : ℤ) s.2.1) b
        simp only [stp] at this
        rw [sw_sw (by omega)] at this
        rw [this]; funext x
        rw [sw_eq_comp (n := n) _ (fun x => T (e x)), sw_eq_comp (n := n) _ e]
      · have := N_sw_le a (by omega) s.2.1
        simp only [List.count_cons_self]; push_cast; linarith

/-! ## Bounds for both kinds of pancakes -/

/-- The sorted stack. -/
def sortedOf (n : ℕ) (T : ℤ → α) : List α := (List.range n).map fun i : ℕ => T i

theorem sortedOf_eq {T : ℤ → α} : sortedOf n T = rd n (T, -1, true) := by
  simp [sortedOf, rd]

theorem rd_get {s s' : St α} (h : rd n s = rd n s') {i : ℕ} (hi : i < n) :
    (if s.2.2 then s.1 (s.2.1 + 1 + i) else s.1 (s.2.1 - 2 - i)) =
      if s'.2.2 then s'.1 (s'.2.1 + 1 + i) else s'.1 (s'.2.1 - 2 - i) := by
  have := List.map_inj_left.1 h i (List.mem_range.2 hi)
  exact this

/-- Every sort has at least `N / 2` letters `C`, for some lift. -/
theorem lift_of_sort {w T} (hT : Line n w ν T) {f : ℤ → α} (hf : Tw n ν f) (v : List Letter)
    (hv : gflips ν n (rd n (f, -1, true)) v = sortedOf n T) :
    ∃ T0 e, Two T T0 ∧ Aff n e ∧ f = (fun x => T0 (e x)) ∧ N n e ≤ 2 * (v.count C : ℤ) := by
  have hn := hT.n3
  obtain ⟨h1, h2⟩ := flips_read hT.invol hn v (s := (f, -1, true)) hf
  rw [hv, sortedOf_eq] at h1
  obtain ⟨⟨f', a, d⟩, hs⟩ : ∃ s, s = run (n : ℤ) (f, -1, true) v := ⟨_, rfl⟩
  rw [← hs] at h1 h2
  replace h2 : Tw n ν f' := h2
  have h3 := fun i hi => rd_get h1 (i := i) hi
  have shift : ∀ r : ℤ, Aff n (fun x => x + r) := fun r =>
    ⟨fun x => by ring, fun x y h => by simpa using h⟩
  cases d
  · have : f' = fun x => mir T (x + (1 - a)) := by
      refine h2.ext (g := fun x => mir T (x + (1 - a))) (fun x => ?_) hT.invol (by omega) (a - 1 - n) fun i hi => ?_
      · show mir T (x + n + (1 - a)) = _
        rw [show x + n + (1 - a) = x + (1 - a) + n by ring]; exact hT.mir.tw _
      · have := h3 (n - 1 - i) (by omega)
        simp only [ite_true, Bool.false_eq_true, ite_false] at this
        rw [show a - 1 - n + i = a - 2 - (n - 1 - i : ℕ) by omega, ← this, mir]
        congr 1; ring
    obtain ⟨e, h4, h5, h6⟩ := run_back hn (mir T) v (f, -1, true) _ (shift (1 - a)) (by rw [← hs]; exact this)
    exact ⟨_, e, .inr rfl, h4, h5, by rw [N_shift] at h6; simpa using h6⟩
  · have : f' = fun x => T (x + (-a - 1)) := by
      refine h2.ext (g := fun x => T (x + (-a - 1))) (fun x => ?_) hT.invol (by omega) (a + 1) fun i hi => ?_
      · show T (x + n + (-a - 1)) = _
        rw [show x + n + (-a - 1) = x + (-a - 1) + n by ring]; exact hT.tw _
      · have := h3 i hi
        simp only [ite_true] at this
        rw [← this]
        congr 1; ring
    obtain ⟨e, h4, h5, h6⟩ := run_back hn T v (f, -1, true) _ (shift (-a - 1)) (by rw [← hs]; exact this)
    exact ⟨_, e, .inl rfl, h4, h5, by rw [N_shift] at h6; simpa using h6⟩

/-- Walk to a given gap (up to whole turns), arriving with a given direction. -/
theorem go_finish {w : ℤ} (hn : 3 ≤ n) (hw : w = 1 ∨ w = 2) {e : ℤ → ℤ} (h : Aff n e) (a : ℤ) (d d0 : Bool)
    (t : ℤ) : ∃ a', Go n (e, a, d) (e, a', d0) (5 * n) ∧ (n : ℤ) * w ∣ a' - t := by
  have hP : (0 : ℤ) < n * w := by rcases hw with rfl | rfl <;> omega
  have hP' : (n : ℤ) * w ≤ 2 * n := by rcases hw with rfl | rfl <;> omega
  have base : ∀ a, ∃ a', Go n (e, a, d0) (e, a', d0) (4 * n) ∧ (n : ℤ) * w ∣ a' - t := by
    intro a
    refine ⟨a + (t - a) % (n * w), ((op_travel (L := 0) (R := 0) h a _ d0).go).le ?_, ?_⟩
    · have := Int.emod_nonneg (t - a) hP.ne'
      have := Int.emod_lt_of_pos (t - a) hP
      rw [add_sub_cancel_left, abs_of_nonneg (by omega)]; omega
    · refine ⟨-((t - a) / (n * w)), ?_⟩
      have := Int.mul_ediv_add_emod (t - a) (n * w)
      linarith
  by_cases q : d = d0
  · subst q
    obtain ⟨a', h1, h2⟩ := base a
    exact ⟨a', h1.le (by omega), h2⟩
  · have o := (op_B (L := 0) (R := 0) h a d).go
    rw [show (!d) = d0 by cases d <;> cases d0 <;> simp_all] at o
    obtain ⟨a', h1, h2⟩ := base (a + sg d)
    exact ⟨a', (o.trans h1).le (by omega), h2⟩

/-- A lift whose targets are not too far apart can be carried out with few flips. -/
theorem sort_of_lift {w T T0} (hT : Line n w ν T) (h0 : Two T T0) (k : ℕ) (hk : n ≤ 2 ^ k) {e : ℤ → ℤ}
    (h : Aff n e) (hs : ∀ x y : ℤ, -1 ≤ x → x < -1 + n → -1 ≤ y → y < -1 + (n : ℤ) → e x - e y ≤ 5 * n) :
    ∃ v, gflips ν n (rd n (fun x => T0 (e x), -1, true)) v = sortedOf n T ∧
      (v.length : ℤ) ≤ N n e + 172 * k ^ 2 * n ∧ 2 * (v.count C : ℤ) = N n e := by
  have hn := hT.n3
  obtain ⟨r, c, d, o⟩ := sort_circle (n := n) (by omega) k (by exact_mod_cast hk) h (-1) true hs
  have hk1 : 1 ≤ (k : ℤ) := by
    rcases k with _ | k
    · simp at hk; omega
    · push_cast; omega
  have hk2 : (n : ℤ) ≤ k ^ 2 * n := by nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ n) (by nlinarith : (0:ℤ) ≤ (k : ℤ) ^ 2 - 1)]
  have hTw : Tw n ν (fun x => T0 (e x)) := fun x => by simp only [h.per]; exact (hT.two h0).tw _
  have fin : ∀ a d0, Go n (fun x => x + r, c, d) (fun x => x + r, a, d0) (5 * n) →
      rd n (fun x => T0 (x + r), a, d0) = sortedOf n T → 
      ∃ v, gflips ν n (rd n (fun x => T0 (e x), -1, true)) v = sortedOf n T ∧
      (v.length : ℤ) ≤ N n e + 172 * k ^ 2 * n ∧ 2 * (v.count C : ℤ) = N n e := by
    intro a d0 o' hr
    obtain ⟨⟨v, h1, h2, h3⟩, _⟩ := o.trans o'
    simp only [N_shift, add_zero] at h2 h3
    refine ⟨v, ?_, by linarith, h3⟩
    rw [(flips_read hT.invol hn v (s := (fun x => T0 (e x), -1, true)) hTw).1, run_lift, h1]
    exact hr
  rcases h0 with rfl | rfl
  · obtain ⟨a, o', hd⟩ := go_finish hn hT.w12 o.aff c d true (-1 - r)
    refine fin a true o' (List.map_congr_left fun i _ => ?_)
    simp only [ite_true]
    rw [hT.inj]; convert hd using 1; ring
  · obtain ⟨a, o', hd⟩ := go_finish hn hT.w12 o.aff c d false (1 - r)
    refine fin a false o' (List.map_congr_left fun i _ => ?_)
    simp only [Bool.false_eq_true, ite_false, mir]
    rw [hT.inj, ← dvd_neg]; convert hd using 1; ring

/-- Two `C` flips in a row can be left out. -/
theorem drop_CC (hn : 3 ≤ n) (v : List Letter) :
    ∃ v', (∀ s : St α, Tw n ν s.1 → run n s v' = run n s v) ∧ v'.length ≤ v.length ∧
      2 * v'.count C ≤ v'.length + 1 ∧ (v'.head? ≠ some C → 2 * v'.count C ≤ v'.length) := by
  induction v with
  | nil => exact ⟨[], fun _ _ => rfl, le_rfl, by simp, by simp⟩
  | cons l v ih =>
    obtain ⟨v', h1, h2, h3, h4⟩ := ih
    have h1' : ∀ s : St α, Tw n ν s.1 → run n s (l :: v') = run n s (l :: v) := fun s hs =>
      h1 _ (tw_stp hn hs l)
    by_cases q : l = C
    · subst q
      by_cases q' : v'.head? = some C
      · obtain ⟨u, rfl⟩ : ∃ u, v' = C :: u := by
          cases v' with
          | nil => simp at q'
          | cons x u => simp at q'; exact ⟨u, by rw [q']⟩
        simp only [List.count_cons_self, List.length_cons] at h2 h3 ⊢
        refine ⟨u, fun s hs => ?_, by omega, by omega, fun _ => by omega⟩
        rw [← h1' s hs]
        have : stp (n : ℤ) (stp n s C) C = s := by
          obtain ⟨f, a, d⟩ := s
          simp only [stp, sw_sw (show (2 : ℤ) ≤ n by omega), Bool.not_not]
        simp only [run, List.foldl_cons, this]
      · have := h4 q'
        refine ⟨C :: v', h1', ?_, ?_, fun hh => absurd rfl hh⟩ <;>
          simp only [List.count_cons_self, List.length_cons] <;> omega
    · have : (l :: v').count C = v'.count C := List.count_cons_of_ne q
      refine ⟨l :: v', h1', ?_, ?_, fun _ => ?_⟩ <;> simp only [this, List.length_cons] <;> omega

/-- **The bounds, for plain and burnt stacks at once.** `m` is the least number of `C` flips in a sort. -/
theorem main_bounds {w T} (hT : Line n w ν T) (k : ℕ) (hk : n ≤ 2 ^ k) {f : ℤ → α} (hf : Tw n ν f)
    (hl : ∃ e, Aff n e ∧ f = fun x => T (e x)) :
    ∃ (m : ℕ) (T0 : ℤ → α) (e : ℤ → ℤ), Two T T0 ∧ Best n w e ∧ f = (fun x => T0 (e x)) ∧ N n e = 2 * m ∧
      (∀ T1 e1, Two T T1 → Aff n e1 → f = (fun x => T1 (e1 x)) → 2 * (m : ℤ) ≤ N n e1) ∧
      (∃ v, gflips ν n (rd n (f, -1, true)) v = sortedOf n T ∧ v.length ≤ 2 * m + 172 * k ^ 2 * n ∧
        v.count C = m) ∧
      ∀ v, gflips ν n (rd n (f, -1, true)) v = sortedOf n T → m ≤ v.count C ∧ 2 * m ≤ v.length + 1 := by
  have hn := hT.n3
  have hw : 0 < w := by rcases hT.w12 with rfl | rfl <;> omega
  -- the best lift in each direction
  have best : ∀ T0, Two T T0 → ∀ e, Aff n e → f = (fun x => T0 (e x)) →
      ∃ e', Best n w e' ∧ f = (fun x => T0 (e' x)) ∧
        ∀ e1, Aff n e1 → f = (fun x => T0 (e1 x)) → N n e' ≤ N n e1 := by
    intro T0 h0 e he hfe
    obtain ⟨e', b, c, _⟩ := exists_best (w := w) he
    have hfe' : f = fun x => T0 (e' x) := by
      rw [hfe]; funext x; rw [(hT.two h0).inj, dvd_sub_comm]; exact c x
    exact ⟨e', b, hfe', fun e1 h1 h2 => b.2 e1 h1 ((hT.two h0).lift_congr (hfe'.symm.trans h2))⟩
  obtain ⟨e, he, hfe⟩ := hl
  obtain ⟨e', he', hfe'⟩ := hT.lift_mir he
  obtain ⟨u, u1, u2, u3⟩ := best T (.inl rfl) e he hfe
  obtain ⟨u', u1', u2', u3'⟩ := best (mir T) (.inr rfl) e' he' (hfe.trans hfe')
  obtain ⟨T0, e0, h0, b0, f0, min0⟩ : ∃ T0 e0, Two T T0 ∧ Best n w e0 ∧ f = (fun x => T0 (e0 x)) ∧
      ∀ T1 e1, Two T T1 → Aff n e1 → f = (fun x => T1 (e1 x)) → N n e0 ≤ N n e1 := by
    rcases le_total (N n u) (N n u') with q | q
    · refine ⟨T, u, .inl rfl, u1, u2, ?_⟩
      rintro T1 e1 (rfl | rfl) h1 h2
      · exact u3 e1 h1 h2
      · exact q.trans (u3' e1 h1 h2)
    · refine ⟨mir T, u', .inr rfl, u1', u2', ?_⟩
      rintro T1 e1 (rfl | rfl) h1 h2
      · exact q.trans (u3 e1 h1 h2)
      · exact u3' e1 h1 h2
  obtain ⟨v, v1, v2, v3⟩ := sort_of_lift hT h0 k hk b0.1 (fun x y _ hx hy _ => by
    have := b0.span (by omega) hw hx hy
    have : 2 * w * n ≤ 5 * n := by rcases hT.w12 with rfl | rfl <;> omega
    omega)
  rw [← f0] at v1
  have low : ∀ v, gflips ν n (rd n (f, -1, true)) v = sortedOf n T → N n e0 ≤ 2 * (v.count C : ℤ) := by
    intro v hv
    obtain ⟨T1, e1, a, b, c, d⟩ := lift_of_sort hT hf v hv
    exact (min0 T1 e1 a b c).trans d
  refine ⟨v.count C, T0, e0, h0, b0, f0, v3.symm, fun T1 e1 a b c => v3 ▸ min0 T1 e1 a b c,
    ⟨v, v1, by rw [← v3] at v2; exact_mod_cast v2, rfl⟩, fun v' hv' => ⟨?_, ?_⟩⟩
  · have := low v' hv'; omega
  · obtain ⟨v'', a, b, c, _⟩ := drop_CC (ν := ν) hn v'
    have : gflips ν n (rd n (f, -1, true)) v'' = sortedOf n T := by
      rw [(flips_read hT.invol hn v'' (s := (f, -1, true)) hf).1, a _ hf,
        ← (flips_read hT.invol hn v' (s := (f, -1, true)) hf).1, hv']
    have := low v'' this; omega

end Big3Sort
