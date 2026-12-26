import Sorting.Affine

/-!
# The walker

A flip of the top `n`, `n - 1` or `n - 2` pancakes (letters `A`, `B`, `C`) is a move of a walker on the
line. The walker has an active gap `a` (between places `a - 1` and `a`) and a direction.

* `C` swaps the two pancakes beside the active gap,
* `B` moves the active gap by one, `A` moves it by two, in the current direction,
* every flip reverses the direction.
-/

namespace Big3Sort
open Finset

/-- The three flips: `A` flips all `n` pancakes, `B` the top `n - 1`, `C` the top `n - 2`. -/
inductive Letter | A | B | C
  deriving DecidableEq, Repr

open Letter

def sg : Bool → ℤ
  | true => 1
  | false => -1

/-- State of the walker: what lies on the line, active gap, direction. -/
abbrev St (β : Type*) := (ℤ → β) × ℤ × Bool

def stp (n : ℤ) {β : Type*} (s : St β) : Letter → St β
  | A => (s.1, s.2.1 + 2 * sg s.2.2, !s.2.2)
  | B => (s.1, s.2.1 + sg s.2.2, !s.2.2)
  | C => (sw n s.2.1 s.1, s.2.1, !s.2.2)

def run (n : ℤ) {β : Type*} (s : St β) (w : List Letter) : St β := w.foldl (stp n) s

theorem run_append {n : ℤ} {β} (s : St β) (w w') : run n s (w ++ w') = run n (run n s w) w' := by
  simp [run]

/-- `e'` arises from `e` by moving pancakes inside the window `[L, R)` only. -/
structure Loc (n L R : ℤ) (e e' : ℤ → ℤ) : Prop where
  out : ∀ x, (∀ y, L ≤ y → y < R → ¬ n ∣ x - y) → e' x = e x
  img : ∀ v, (∃ x, L ≤ x ∧ x < R ∧ e' x = v) ↔ (∃ x, L ≤ x ∧ x < R ∧ e x = v)

theorem Loc.refl {n L R e} : Loc n L R e e := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
theorem Loc.trans {n L R e e' e''} (h : Loc n L R e e') (h' : Loc n L R e' e'') : Loc n L R e e'' :=
  ⟨fun x hx => (h'.out x hx).trans (h.out x hx), fun v => (h'.img v).trans (h.img v)⟩

theorem Loc.same {n L R L' R' e e'} (h : Loc n L R e e') (h1 : L' ≤ L) (h2 : R ≤ R') (h3 : R' - L' ≤ n)
    {x : ℤ} (hx : L' ≤ x) (hx' : x < R') (hh : x < L ∨ R ≤ x) : e' x = e x :=
  h.out x fun y hy hy' => not_dvd_window (c := L') (by omega) (by omega) (by omega)

theorem Loc.mono {n L R L' R' e e'} (h : Loc n L R e e') (h1 : L' ≤ L) (h2 : R ≤ R') (h3 : R' - L' ≤ n) :
    Loc n L' R' e e' := by
  refine ⟨fun x hx => h.out x fun y hy hy' => hx y (by omega) (by omega), fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨x, a, b, hv⟩
    by_cases hh : x < L ∨ R ≤ x
    · exact ⟨x, a, b, by rw [← h.same h1 h2 h3 a b hh, hv]⟩
    · obtain ⟨y, c, d, hy⟩ := (h.img v).1 ⟨x, by omega, by omega, hv⟩
      exact ⟨y, by omega, by omega, hy⟩
  · rintro ⟨x, a, b, hv⟩
    by_cases hh : x < L ∨ R ≤ x
    · exact ⟨x, a, b, by rw [h.same h1 h2 h3 a b hh, hv]⟩
    · obtain ⟨y, c, d, hy⟩ := (h.img v).2 ⟨x, by omega, by omega, hv⟩
      exact ⟨y, by omega, by omega, hy⟩

/-- A property of values that holds in the window before holds there afterwards. -/
theorem Loc.all {n L R e e'} (h : Loc n L R e e') {P : ℤ → Prop} (hP : ∀ x, L ≤ x → x < R → P (e x)) :
    ∀ x, L ≤ x → x < R → P (e' x) := by
  intro x a b
  obtain ⟨y, c, d, hy⟩ := (h.img (e' x)).1 ⟨x, a, b, rfl⟩
  exact hy ▸ hP y c d

/-- The walker can go from `s` to `t`, only moving pancakes in `[L, R)`, with every swap removing one
crossing, and with at most `x` flips more than two per swap. -/
structure Op (n L R : ℤ) (s t : St ℤ) (x : ℤ) : Prop where
  word : ∃ w, run n s w = t ∧ (w.length : ℤ) + N n t.1 ≤ N n s.1 + x ∧
    2 * (w.count C : ℤ) + N n t.1 = N n s.1
  loc : Loc n L R s.1 t.1
  aff : Aff n t.1

theorem Op.refl {n L R} {s : St ℤ} (h : Aff n s.1) : Op n L R s s 0 :=
  ⟨⟨[], by simp [run]⟩, Loc.refl, h⟩

theorem Op.trans {n L R s t u x y} (h : Op n L R s t x) (h' : Op n L R t u y) : Op n L R s u (x + y) := by
  obtain ⟨⟨w, a, b, c⟩, l, _⟩ := h
  obtain ⟨⟨w', a', b', c'⟩, l', f'⟩ := h'
  refine ⟨⟨w ++ w', by rw [run_append, a, a'], ?_, ?_⟩, l.trans l', f'⟩
  · rw [List.length_append]; push_cast; linarith
  · rw [List.count_append]; push_cast; linarith

theorem Op.le {n L R s t x y} (h : Op n L R s t x) (hxy : x ≤ y) : Op n L R s t y := by
  obtain ⟨⟨w, a, b, c⟩, l, f⟩ := h
  exact ⟨⟨w, a, by linarith, c⟩, l, f⟩

theorem Op.mono {n L R L' R' s t x} (h : Op n L R s t x) (h1 : L' ≤ L) (h2 : R ≤ R') (h3 : R' - L' ≤ n) :
    Op n L' R' s t x := ⟨h.word, h.loc.mono h1 h2 h3, h.aff⟩

/-- One `A` flip. -/
theorem op_A {n L R} {e : ℤ → ℤ} (h : Aff n e) (a : ℤ) (b : Bool) :
    Op n L R (e, a, b) (e, a + 2 * sg b, !b) 1 :=
  ⟨⟨[A], rfl, by simp; omega, by simp⟩, Loc.refl, h⟩

theorem op_B {n L R} {e : ℤ → ℤ} (h : Aff n e) (a : ℤ) (b : Bool) :
    Op n L R (e, a, b) (e, a + sg b, !b) 1 :=
  ⟨⟨[B], rfl, by simp; omega, by simp⟩, Loc.refl, h⟩

/-- Moving the active gap by one, keeping the direction, takes two flips. -/
theorem op_one {n L R} {e : ℤ → ℤ} (h : Aff n e) (a : ℤ) (b : Bool) :
    Op n L R (e, a, b) (e, a + 1, b) 2 ∧ Op n L R (e, a, b) (e, a - 1, b) 2 := by
  have h1 := (op_A (L := L) (R := R) h a b).trans (op_B h _ _)
  have h2 := (op_B (L := L) (R := R) h a b).trans (op_A h _ _)
  cases b <;> simp only [sg, Bool.not_true, Bool.not_false] at h1 h2
  · exact ⟨by convert h2 using 3 <;> ring, by convert h1 using 3 <;> ring⟩
  · exact ⟨by convert h1 using 3 <;> ring, by convert h2 using 3 <;> ring⟩

theorem op_travel {n L R} {e : ℤ → ℤ} (h : Aff n e) (a a' : ℤ) (b : Bool) :
    Op n L R (e, a, b) (e, a', b) (2 * |a' - a|) := by
  have hr : ∀ k : ℕ, Op n L R (e, a, b) (e, a + k, b) (2 * k) := by
    intro k
    induction k with
    | zero => simpa using Op.refl (L := L) (R := R) (s := (e, a, b)) h
    | succ k ih => convert ih.trans (op_one h _ _).1 using 3 <;> push_cast <;> ring
  have hl : ∀ k : ℕ, Op n L R (e, a, b) (e, a - k, b) (2 * k) := by
    intro k
    induction k with
    | zero => simpa using Op.refl (L := L) (R := R) (s := (e, a, b)) h
    | succ k ih => convert ih.trans (op_one h _ _).2 using 3 <;> push_cast <;> ring
  rcases le_total a a' with hh | hh
  · have := hr (a' - a).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    rw [abs_of_nonneg (by omega)]; convert this using 3; ring
  · have := hl (a - a').toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    rw [abs_of_nonpos (by omega)]; convert this using 3 <;> ring

/-- One useful swap. -/
theorem op_C {n L R} {e : ℤ → ℤ} (h : Aff n e) (hn : 2 ≤ n) {a : ℤ} (b : Bool) (hL : L < a) (hR : a < R)
    (hw : R - L ≤ n) (hd : e a < e (a - 1)) : Op n L R (e, a, b) (sw n a e, a, !b) (-1) := by
  have hN := N_sw_desc h hn hd
  refine ⟨⟨[C], rfl, by simp; omega, by simp; omega⟩, ⟨fun x hx => ?_, fun v => ?_⟩, h.sw hn a⟩
  · exact sw_other e (hx a (by omega) hR) (hx (a - 1) (by omega) (by omega))
  · have key : ∀ f : ℤ → ℤ, (∃ x, L ≤ x ∧ x < R ∧ f x = v) → ∃ x, L ≤ x ∧ x < R ∧ sw n a f x = v := by
      rintro f ⟨x, hx, hx', rfl⟩
      by_cases h1 : x = a
      · exact ⟨a - 1, by omega, by omega, by rw [sw_left hn, h1]⟩
      by_cases h2 : x = a - 1
      · exact ⟨a, by omega, by omega, by rw [sw_right, h2]⟩
      · exact ⟨x, hx, hx', sw_window (L := L) f (by omega) (by omega) h1 h2⟩
    exact ⟨fun H => by simpa only [sw_sw hn] using key _ H, key e⟩

/-- Sweep to the right: swap the pairs `(b, b+1), (b+2, b+3), …`. -/
theorem sweepR {n : ℤ} (hn : 2 ≤ n) (m : ℕ) : ∀ {e : ℤ → ℤ} (b : ℤ), Aff n e → 2 * (m : ℤ) + 2 ≤ n →
    (∀ x, b ≤ x → x < b + 2 * m + 2 → 2 ∣ x - b → e (x + 1) < e x) →
    ∃ e', Op n b (b + 2 * m + 2) (e, b + 1, false) (e', b + 2 * m + 1, true) (-1) ∧
      ∀ x, b ≤ x → x < b + 2 * m + 2 →
        (2 ∣ x - b → e' x = e (x + 1)) ∧ (¬ 2 ∣ x - b → e' x = e (x - 1)) := by
  induction m with
  | zero =>
    intro e b h hm hd
    refine ⟨sw n (b + 1) e, ?_, ?_⟩
    · have := op_C (L := b) (R := b + 2) h hn (a := b + 1) false (by omega) (by omega) (by omega)
        (by simpa using hd b (by omega) (by omega) (by simp))
      simpa using this
    · intro x h1 h2
      simp only [Nat.cast_zero, mul_zero, add_zero] at h2
      obtain rfl | rfl : x = b ∨ x = b + 1 := by omega
      · have := sw_left hn (x + 1) e
        rw [add_sub_cancel_right] at this
        exact ⟨fun _ => this, fun hh => absurd (by simp) hh⟩
      · exact ⟨fun hh => by omega, fun _ => sw_right _ _⟩
  | succ m ih =>
    intro e b h hm hd
    push_cast at hm hd ⊢
    have h1 := op_C (L := b) (R := b + 2 * (m + 1) + 2) h hn (a := b + 1) false (by omega) (by omega)
      (by omega) (by simpa using hd b (by omega) (by omega) (by simp))
    have h2 := op_A (L := b) (R := b + 2 * (m + 1) + 2) h1.aff (b + 1) true
    have hs : ∀ x, b + 2 ≤ x → x < b + 2 * (m + 1) + 2 → sw n (b + 1) e x = e x := fun x hx hx' =>
      sw_window (L := b) e (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e', h3, h4⟩ := ih (e := sw n (b + 1) e) (b + 2) h1.aff (by omega) (fun x hx hx' hh => by
      rw [hs x hx (by omega), hs (x + 1) (by omega) (by omega)]
      exact hd x (by omega) (by omega) (by omega))
    have h5 := h3.mono (L' := b) (R' := b + 2 * (m + 1) + 2) (by omega) (by omega) (by omega)
    refine ⟨e', ?_, fun x hx hx' => ?_⟩
    · have h2' : Op n b (b + 2 * (m + 1) + 2) (sw n (b + 1) e, b + 1, true)
          (sw n (b + 1) e, b + 2 + 1, false) 1 := by
        convert h2 using 3
        · simp only [sg]; ring
        · rfl
      convert (h1.trans h2').trans h5 using 3 <;> ring
    · by_cases hc : x < b + 2
      · have e1 : e' x = sw n (b + 1) e x :=
          h3.loc.same (L' := b) (R' := b + 2 * (m + 1) + 2) (by omega) (by omega) (by omega) hx hx' (by omega)
        rw [e1]
        obtain rfl | rfl : x = b ∨ x = b + 1 := by omega
        · have := sw_left hn (x + 1) e
          rw [add_sub_cancel_right] at this
          exact ⟨fun _ => this, fun hh => absurd (by simp) hh⟩
        · exact ⟨fun hh => by omega, fun _ => sw_right _ _⟩
      · obtain ⟨a1, a2⟩ := h4 x (by omega) (by omega)
        exact ⟨fun hh => by rw [a1 (by omega), hs _ (by omega) (by omega)],
          fun hh => by rw [a2 (by omega), hs _ (by omega) (by omega)]⟩

/-- Sweep to the left over the same pairs. -/
theorem sweepL {n : ℤ} (hn : 2 ≤ n) (m : ℕ) : ∀ {e : ℤ → ℤ} (b : ℤ), Aff n e → 2 * (m : ℤ) + 2 ≤ n →
    (∀ x, b ≤ x → x < b + 2 * m + 2 → 2 ∣ x - b → e (x + 1) < e x) →
    ∃ e', Op n b (b + 2 * m + 2) (e, b + 2 * m + 1, true) (e', b + 1, false) (-1) ∧
      ∀ x, b ≤ x → x < b + 2 * m + 2 →
        (2 ∣ x - b → e' x = e (x + 1)) ∧ (¬ 2 ∣ x - b → e' x = e (x - 1)) := by
  induction m with
  | zero =>
    intro e b h hm hd
    refine ⟨sw n (b + 1) e, ?_, ?_⟩
    · have := op_C (L := b) (R := b + 2) h hn (a := b + 1) true (by omega) (by omega) (by omega)
        (by simpa using hd b (by omega) (by omega) (by simp))
      simpa using this
    · intro x h1 h2
      simp only [Nat.cast_zero, mul_zero, add_zero] at h2
      obtain rfl | rfl : x = b ∨ x = b + 1 := by omega
      · have := sw_left hn (x + 1) e
        rw [add_sub_cancel_right] at this
        exact ⟨fun _ => this, fun hh => absurd (by simp) hh⟩
      · exact ⟨fun hh => by omega, fun _ => sw_right _ _⟩
  | succ m ih =>
    intro e b h hm hd
    push_cast at hm hd ⊢
    set c := b + 2 * (m + 1) with hc
    have h1 := op_C (L := b) (R := c + 2) h hn (a := c + 1) true (by omega) (by omega)
      (by omega) (by simpa using hd c (by omega) (by omega) (by omega))
    have h2 := op_A (L := b) (R := c + 2) h1.aff (c + 1) false
    have hs : ∀ x, b ≤ x → x < c → sw n (c + 1) e x = e x := fun x hx hx' =>
      sw_window (L := b) e (by omega) (by omega) (by omega) (by omega)
    obtain ⟨e', h3, h4⟩ := ih (e := sw n (c + 1) e) b h1.aff (by omega) (fun x hx hx' hh => by
      rw [hs x hx (by omega), hs (x + 1) (by omega) (by omega)]
      exact hd x (by omega) (by omega) (by omega))
    have h5 := h3.mono (L' := b) (R' := c + 2) (by omega) (by omega) (by omega)
    refine ⟨e', ?_, fun x hx hx' => ?_⟩
    · have h2' : Op n b (c + 2) (sw n (c + 1) e, c + 1, false)
          (sw n (c + 1) e, b + 2 * m + 1, true) 1 := by
        convert h2 using 3
        · simp only [sg, hc]; ring
        · rfl
      convert (h1.trans h2').trans h5 using 3; ring
    · by_cases hc' : c ≤ x
      · have e1 : e' x = sw n (c + 1) e x :=
          h3.loc.same (L' := b) (R' := c + 2) (by omega) (by omega) (by omega) hx hx' (by omega)
        rw [e1]
        obtain hx0 | hx0 : x = c ∨ x = c + 1 := by omega
        · have := sw_left hn (c + 1) e
          rw [add_sub_cancel_right] at this
          rw [hx0]
          exact ⟨fun _ => this, fun hh => by omega⟩
        · rw [hx0]
          exact ⟨fun hh => by omega, fun _ => sw_right _ _⟩
      · obtain ⟨a1, a2⟩ := h4 x (by omega) (by omega)
        exact ⟨fun hh => by rw [a1 (by omega), hs _ (by omega) (by omega)],
          fun hh => by rw [a2 (by omega), hs _ (by omega) (by omega)]⟩

end Big3Sort
