import Sorting.Formula
import Sorting.Burnt

/-!
# Computing `S*(p)` by minimum cuts

Main results: `Big3Sort.fewestC_by_min_cuts` and `Big3Sort.net_small`. The number `S*(p)` of
`burnt_bounds` is found by `n (n - 1)` rounds in each of the two directions. One round solves a minimum cut
problem on `n + 2` nodes with capacities at most `4 n`, and turns the pancakes on one side of the cut once
round the circle.

That minimum cuts can be found in polynomial time is a classical published result. It enters the theorem
as a hypothesis: `solve` is any function that returns a minimum cut.
-/

namespace Big3Sort
open Finset

/-! ## Definitions -/

/-- A network on the nodes `0, …, n - 1` with a source and a sink, and capacities that are not negative. -/
structure Network where
  cap : ℤ → ℤ → ℤ
  src : ℤ → ℤ
  snk : ℤ → ℤ
  cap_nonneg : ∀ x y, 0 ≤ cap x y
  src_nonneg : ∀ x, 0 ≤ src x
  snk_nonneg : ∀ x, 0 ≤ snk x

/-- The capacity of the cut that has the nodes `X` on the source's side. -/
def Network.cut (G : Network) (n : ℕ) (X : Finset ℤ) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ Ico 0 (n : ℤ) \ X, G.cap x y + ∑ x ∈ Ico 0 (n : ℤ) \ X, G.src x + ∑ x ∈ X, G.snk x

/-- `solve` finds a minimum cut in every network on `n` nodes. -/
def IsMinCutSolver (n : ℕ) (solve : Network → Finset ℤ) : Prop :=
  ∀ G, solve G ⊆ Ico 0 (n : ℤ) ∧ ∀ X ⊆ Ico 0 (n : ℤ), G.cut n (solve G) ≤ G.cut n X

/-- Such a function exists, so the hypothesis `IsMinCutSolver n solve` below can be met. -/
theorem exists_solver (n : ℕ) : ∃ solve, IsMinCutSolver n solve := by
  have h : ∀ G : Network, ∃ X ⊆ Ico 0 (n : ℤ), ∀ Y ⊆ Ico 0 (n : ℤ), G.cut n X ≤ G.cut n Y := fun G => by
    obtain ⟨X, a, b⟩ := exists_min_image (Ico 0 (n : ℤ)).powerset (G.cut n) ⟨∅, by simp⟩
    exact ⟨X, mem_powerset.1 a, fun Y hY => b Y (mem_powerset.2 hY)⟩
  choose f h1 h2 using h
  exact ⟨f, fun G => ⟨h1 G, h2 G⟩⟩

/-- What it costs if `x` goes round once more and `y` does not. -/
def gain (n : ℕ) (e : ℤ → ℤ) (x y : ℤ) : ℤ := |F n e x y + 2| - |F n e x y|

def pull (n : ℕ) (e : ℤ → ℤ) (x : ℤ) : ℤ := ∑ y ∈ Ico 0 (n : ℤ), (gain n e x y - gain n e y x)

/-- The network of a lift. -/
def net (n : ℕ) (e : ℤ → ℤ) : Network where
  cap x y := max 0 (gain n e x y + gain n e y x)
  src x := max 0 (-pull n e x)
  snk x := max 0 (pull n e x)
  cap_nonneg _ _ := le_max_left _ _
  src_nonneg _ := le_max_left _ _
  snk_nonneg _ := le_max_left _ _

/-- Turn the pancakes in `X` once round the circle of `2 n` places. -/
def turn (n : ℕ) (e : ℤ → ℤ) (X : Finset ℤ) (x : ℤ) : ℤ := e x + n * (2 * if x % n ∈ X then 1 else 0)

/-- One round of the method. -/
def cutStep (n : ℕ) (solve : Network → Finset ℤ) (e : ℤ → ℤ) : ℤ → ℤ := turn n e (solve (net n e))

/-- The first lift towards the mirror image of the sorted circle. -/
def mirrorLift (n : ℕ) (p : List ℤ) (x : ℤ) : ℤ := -1 - burntLift n p x + n * (2 * (x / n))

/-! ## Lowering a sum of absolute values step by step -/

/-- `N` after pancake `x` has been turned `v x` times. -/
def Nv (n : ℕ) (e : ℤ → ℤ) (v : ℤ → ℤ) : ℤ :=
  ∑ x ∈ Ico 0 (n : ℤ), ∑ y ∈ Ico 0 (n : ℤ), |F n e x y + 2 * (v x - v y)|

theorem Nv_eq {n : ℕ} (hn : 0 < n) {e e' v : ℤ → ℤ} (h : ∀ x ∈ Ico 0 (n : ℤ), e' x = e x + n * (2 * v x)) :
    N n e' = Nv n e v := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [F, h x hx, h y hy]
  rw [show e x + n * (2 * v x) - (e y + n * (2 * v y)) = e x - e y + n * (2 * (v x - v y)) by ring,
    fl_add_mul (by omega)]
  congr 1; ring

def ind (X : Finset ℤ) (x : ℤ) : ℤ := if x ∈ X then 1 else 0

/-- If some choice of turns is better than none, then so is turning some set once. -/
theorem descent {n : ℕ} {e : ℤ → ℤ} (k : ℕ) : ∀ v : ℤ → ℤ,
    (∀ x ∈ Ico 0 (n : ℤ), ∀ y ∈ Ico 0 (n : ℤ), v x - v y ≤ k) → Nv n e v < N n e →
    ∃ X ⊆ Ico 0 (n : ℤ), Nv n e (ind X) < N n e := by
  induction k with
  | zero =>
    intro v hv h
    exfalso
    have : Nv n e v = N n e := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have := hv x hx y hy
      have := hv y hy x hx
      rw [show v x - v y = 0 by push_cast at *; omega]; simp
    omega
  | succ k ih =>
    intro v hv h
    obtain ⟨X, hXm⟩ : ∃ X : Finset ℤ, ∀ x, x ∈ X ↔ x ∈ Ico 0 (n : ℤ) ∧ ∀ y ∈ Ico 0 (n : ℤ), v y ≤ v x := by
      classical
      exact ⟨(Ico 0 (n : ℤ)).filter fun x => ∀ y ∈ Ico 0 (n : ℤ), v y ≤ v x, fun x => by simp⟩
    by_cases q : Nv n e (ind X) < N n e
    · exact ⟨X, fun x hx => ((hXm x).1 hx).1, q⟩
    have hX : ∀ x ∈ Ico 0 (n : ℤ), x ∉ X → ∃ y ∈ Ico 0 (n : ℤ), v x < v y := by
      intro x hx hx'
      by_contra q'
      push Not at q'
      exact hx' ((hXm x).2 ⟨hx, q'⟩)
    refine ih (fun x => v x - ind X x) (fun x hx y hy => ?_) ?_
    · push_cast at hv
      simp only [ind]
      split_ifs with q1 q2 q2
      · have := ((hXm _).1 q2).2 x hx; omega
      · have := hv x hx y hy; omega
      · obtain ⟨z, hz, hz'⟩ := hX x hx q1
        have := ((hXm _).1 q2).2 z hz; omega
      · obtain ⟨z, hz, hz'⟩ := hX x hx q1
        have := hv z hz y hy; omega
    · have : Nv n e (ind X) + Nv n e (fun x => v x - ind X x) ≤ N n e + Nv n e v := by
        unfold Nv N
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun x hx => ?_
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun y hy => ?_
        simp only [ind]
        generalize F n e x y = f
        have a : x ∈ X → y ∉ X → v y < v x := fun q1 q2 => by
          obtain ⟨z, hz, hz'⟩ := hX y hy q2
          have := ((hXm _).1 q1).2 z hz; omega
        have b : y ∈ X → x ∉ X → v x < v y := fun q1 q2 => by
          obtain ⟨z, hz, hz'⟩ := hX x hx q2
          have := ((hXm _).1 q1).2 z hz; omega
        by_cases q1 : x ∈ X <;> by_cases q2 : y ∈ X <;> simp only [q1, q2, ite_true, ite_false]
        · simp only [abs_eq_max_neg]; omega
        · have := a q1 q2; simp only [abs_eq_max_neg]; omega
        · have := b q2 q1; simp only [abs_eq_max_neg]; omega
        · simp only [abs_eq_max_neg]; omega
      omega

/-! ## The change of `N` is the capacity of a cut -/

theorem gain_nonneg {n : ℕ} {e} (h : Aff n e) (hn : 0 < n) (x y : ℤ) :
    0 ≤ gain n e x y + gain n e y x := by
  unfold gain
  by_cases hd : (n : ℤ) ∣ x - y
  · have h0 : ∀ x y : ℤ, (n : ℤ) ∣ x - y → F n e x y = 0 := by
      rintro x y ⟨k, hk⟩
      rw [show x = y + n * k by linarith, F_add_left h (by omega), F_self]
    rw [h0 x y hd, h0 y x ((dvd_sub_comm).1 hd)]; norm_num
  · rw [F_antisymm h (by omega) hd]
    simp only [abs_eq_max_neg]; omega

theorem N_turn {n : ℕ} (hn : 0 < n) {e} (h : Aff n e) {X : Finset ℤ} (hX : X ⊆ Ico 0 (n : ℤ)) :
    N n (turn n e X) = N n e + (net n e).cut n X - ∑ x ∈ Ico 0 (n : ℤ), (net n e).src x := by
  have h1 : N n (turn n e X) = Nv n e (ind X) := Nv_eq hn fun x hx => by
    rw [mem_Ico] at hx
    simp only [turn, ind, Int.emod_eq_of_lt hx.1 hx.2]
  have split (f : ℤ → ℤ) : ∑ x ∈ Ico 0 (n : ℤ), f x = ∑ x ∈ X, f x + ∑ x ∈ Ico 0 (n : ℤ) \ X, f x := by
    rw [add_comm, sum_sdiff hX]
  set Y := Ico 0 (n : ℤ) \ X with hY
  have iX : ∀ x ∈ X, ind X x = 1 := fun x hx => by simp [ind, hx]
  have iY : ∀ x ∈ Y, ind X x = 0 := fun x hx => by simp [ind, (mem_sdiff.1 hx).2]
  -- the four blocks
  have b1 : ∑ x ∈ X, ∑ y ∈ X, |F n e x y + 2 * (ind X x - ind X y)| = ∑ x ∈ X, ∑ y ∈ X, |F n e x y| :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [iX x hx, iX y hy]
  have b2 : ∑ x ∈ Y, ∑ y ∈ Y, |F n e x y + 2 * (ind X x - ind X y)| = ∑ x ∈ Y, ∑ y ∈ Y, |F n e x y| :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [iY x hx, iY y hy]
  have b3 : ∑ x ∈ X, ∑ y ∈ Y, |F n e x y + 2 * (ind X x - ind X y)| =
      ∑ x ∈ X, ∑ y ∈ Y, |F n e x y| + ∑ x ∈ X, ∑ y ∈ Y, gain n e x y := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [iX x hx, iY y hy, gain]
  have b4 : ∑ x ∈ Y, ∑ y ∈ X, |F n e x y + 2 * (ind X x - ind X y)| =
      ∑ x ∈ Y, ∑ y ∈ X, |F n e x y| + ∑ x ∈ X, ∑ y ∈ Y, gain n e x y := by
    rw [sum_comm (s := X) (t := Y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    have hxy : x ≠ y := by rintro rfl; exact (mem_sdiff.1 hx).2 hy
    have hd : ¬ (n : ℤ) ∣ x - y :=
      not_dvd_window (c := 0) (by have := mem_Ico.1 (mem_sdiff.1 hx).1; omega) (by have := mem_Ico.1 (hX hy); omega) hxy
    simp only [iY x hx, iX y hy, gain]
    rw [F_antisymm h (by omega) hd, abs_neg, ← abs_neg (-F n e x y + 2)]
    have : -(-F n e x y + 2) = F n e x y + 2 * (0 - 1) := by ring
    rw [this]; ring
  have a1 : N n (turn n e X) = N n e + 2 * ∑ x ∈ X, ∑ y ∈ Y, gain n e x y := by
    rw [h1]; unfold Nv N
    simp only [split, sum_add_distrib]
    rw [b1, b2, b3, b4]; ring
  -- symmetric and antisymmetric part
  have c1 : 2 * ∑ x ∈ X, ∑ y ∈ Y, gain n e x y =
      ∑ x ∈ X, ∑ y ∈ Y, (net n e).cap x y + ∑ x ∈ X, pull n e x := by
    have e1 : ∑ x ∈ X, pull n e x = ∑ x ∈ X, ∑ y ∈ Y, (gain n e x y - gain n e y x) := by
      unfold pull
      simp only [split, sum_add_distrib]
      have : ∑ x ∈ X, ∑ y ∈ X, (gain n e x y - gain n e y x) = 0 := by
        simp only [sum_sub_distrib]
        rw [sum_comm (f := fun x y => gain n e y x), sub_self]
      rw [this, zero_add]
    rw [e1, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [net, max_eq_right (gain_nonneg h hn x y)]; ring
  have c2 : ∑ x ∈ X, pull n e x = ∑ x ∈ X, (net n e).snk x - ∑ x ∈ X, (net n e).src x := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [net]; omega
  rw [a1, c1, c2, Network.cut, split (net n e).src]; ring

theorem aff_turn {n : ℕ} {e} (h : Aff n e) (X : Finset ℤ) : Aff n (turn n e X) :=
  aff_of_congr h (fun x => by simp only [turn, h.per, Int.add_emod_right]; ring)
    (fun x => by simp only [turn, add_sub_cancel_left]; exact Dvd.intro _ rfl)

theorem turn_dvd {n : ℕ} {e} (X : Finset ℤ) (x : ℤ) : (n : ℤ) * 2 ∣ turn n e X x - e x := by
  simp only [turn, add_sub_cancel_left, ← mul_assoc]; exact Dvd.intro _ rfl

/-- One round lowers `N` unless the lift is already the best one. -/
theorem cutStep_lt {n : ℕ} (hn : 0 < n) {solve} (hs : IsMinCutSolver n solve) {e} (h : Aff n e) :
    N n (cutStep n solve e) ≤ N n e ∧ (Best n 2 e ∨ N n (cutStep n solve e) < N n e) := by
  obtain ⟨h1, h2⟩ := hs (net n e)
  have h3 : ∀ X ⊆ Ico 0 (n : ℤ), N n (cutStep n solve e) ≤ N n (turn n e X) := fun X hX => by
    rw [cutStep, N_turn hn h h1, N_turn hn h hX]
    have := h2 X hX; omega
  have h0 : N n (turn n e ∅) = N n e := by congr 1; funext x; simp [turn]
  refine ⟨h0 ▸ h3 ∅ (empty_subset _), ?_⟩
  by_cases hb : Best n 2 e
  · exact .inl hb
  right
  obtain ⟨e', a1, a2, a3⟩ : ∃ e', Aff n e' ∧ (∀ x, (n : ℤ) * 2 ∣ e' x - e x) ∧ N n e' < N n e := by
    by_contra q
    push Not at q
    exact hb ⟨h, q⟩
  choose v hv using a2
  have hN : N n e' = Nv n e v := Nv_eq hn fun x _ => by have := hv x; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x ∈ Ico 0 (n : ℤ), |v x| ≤ M :=
    ⟨(∑ x ∈ Ico 0 (n : ℤ), |v x|).toNat, fun x hx => by
      have := single_le_sum (f := fun x => |v x|) (fun x _ => abs_nonneg _) hx
      omega⟩
  obtain ⟨X, hX, hX'⟩ := descent (n := n) (e := e) (2 * M) v (fun x hx y hy => by
    have a := abs_le.1 (hM x hx); have b := abs_le.1 (hM y hy); push_cast; omega) (hN ▸ a3)
  have : N n (turn n e X) = Nv n e (ind X) := Nv_eq hn fun x hx => by
    rw [mem_Ico] at hx
    simp only [turn, ind, Int.emod_eq_of_lt hx.1 hx.2]
  exact (h3 X hX).trans_lt (this ▸ hX')

theorem iterate_best {n : ℕ} (hn : 0 < n) {solve} (hs : IsMinCutSolver n solve) (T : ℕ) :
    ∀ {e}, Aff n e → N n e ≤ 2 * T →
      let e' := (cutStep n solve)^[T] e
      Aff n e' ∧ (∀ x, (n : ℤ) * 2 ∣ e' x - e x) ∧
        ∀ e1, Aff n e1 → (∀ x, (n : ℤ) * 2 ∣ e1 x - e x) → N n e' ≤ N n e1 := by
  induction T with
  | zero =>
    intro e h h0
    refine ⟨h, by simp, fun e1 _ _ => ?_⟩
    have := N_nonneg (n := n) (e := e1)
    simp at h0 ⊢; omega
  | succ T ih =>
    intro e h h0
    have ha : Aff n (cutStep n solve e) := aff_turn h _
    have hc : ∀ x, (n : ℤ) * 2 ∣ cutStep n solve e x - e x := turn_dvd _
    obtain ⟨s1, s2⟩ := cutStep_lt hn hs h
    have e1 := N_eq_shi hn h (t := e) fun _ _ => rfl
    have e2 := N_eq_shi hn ha (t := cutStep n solve e) fun _ _ => rfl
    have tr : ∀ {a b c : ℤ → ℤ}, (∀ x, (n : ℤ) * 2 ∣ a x - b x) → (∀ x, (n : ℤ) * 2 ∣ b x - c x) →
        ∀ x, (n : ℤ) * 2 ∣ a x - c x := fun h1 h2 x => by
      have := dvd_add (h1 x) (h2 x); rwa [sub_add_sub_cancel] at this
    have sy : ∀ {a b : ℤ → ℤ}, (∀ x, (n : ℤ) * 2 ∣ a x - b x) → ∀ x, (n : ℤ) * 2 ∣ b x - a x :=
      fun h1 x => (dvd_sub_comm).1 (h1 x)
    simp only [Function.iterate_succ, Function.comp_apply]
    rcases s2 with hb | hlt
    · -- already best: later rounds never go up
      have stay : ∀ (k : ℕ) {f}, Aff n f → N n ((cutStep n solve)^[k] f) ≤ N n f ∧
          Aff n ((cutStep n solve)^[k] f) ∧ ∀ x, (n : ℤ) * 2 ∣ (cutStep n solve)^[k] f x - f x := by
        intro k
        induction k with
        | zero => intro f hf; exact ⟨le_rfl, hf, by simp⟩
        | succ k ihk =>
          intro f hf
          obtain ⟨a, b, c⟩ := ihk (f := cutStep n solve f) (aff_turn hf _)
          simp only [Function.iterate_succ, Function.comp_apply]
          exact ⟨a.trans (cutStep_lt hn hs hf).1, b, tr c (turn_dvd _)⟩
      obtain ⟨a, b, c⟩ := stay T ha
      exact ⟨b, tr c hc, fun e1 h1 h2 => (a.trans s1).trans (hb.2 e1 h1 h2)⟩
    · obtain ⟨a, b, c⟩ := ih ha (by push_cast at h0; omega)
      exact ⟨a, tr b hc, fun e1 h1 h2 => c e1 h1 (tr h2 (sy hc))⟩

/-- The first lifts need at most `n (n - 1)` crossings. -/
theorem N_first {n : ℕ} (hn : 0 < n) {e : ℤ → ℤ} (h : Aff n e) (b : ℤ)
    (hb : ∀ x ∈ Ico 0 (n : ℤ), b ≤ e x ∧ e x < b + 2 * n) : N n e ≤ 2 * (n * (n - 1) : ℕ) := by
  have key : ∀ x ∈ Ico 0 (n : ℤ), ∀ y ∈ Ico 0 (n : ℤ), |F n e x y| ≤ if x = y then 0 else 2 := by
    intro x hx y hy
    split_ifs with q
    · rw [q, F_self]; simp
    · have a1 := hb x hx
      have a2 := hb y hy
      have lo : ∀ x ∈ Ico 0 (n : ℤ), ∀ y ∈ Ico 0 (n : ℤ), b ≤ e x ∧ e x < b + 2 * n → b ≤ e y ∧ e y < b + 2 * n →
          F n e x y ≤ 2 := by
        intro x hx y hy a1 a2
        rw [mem_Ico] at hx hy
        have c1 : (e x - e y) / n < 2 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
        have c2 : -1 ≤ (x - y) / n := Int.le_ediv_of_mul_le (by omega) (by omega)
        unfold F; omega
      have c1 := lo x hx y hy a1 a2
      have c2 := lo y hy x hx a2 a1
      rw [mem_Ico] at hx hy
      rw [F_antisymm h (by omega) (not_dvd_window (c := 0) (by omega) (by omega) q)] at c2
      exact abs_le.2 ⟨by omega, c1⟩
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => key x hx y hy).trans (le_of_eq ?_)
  have : ∀ x ∈ Ico 0 (n : ℤ), ∑ y ∈ Ico 0 (n : ℤ), (if x = y then (0 : ℤ) else 2) = 2 * (n - 1) := by
    intro x hx
    have a : ∀ y, (if x = y then (0 : ℤ) else 2) = 2 - if x = y then 2 else 0 := fun y => by split_ifs <;> ring
    simp only [a, sum_sub_distrib, sum_ite_eq, hx, ite_true, sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
      nsmul_eq_mul]
    ring
  rw [sum_congr rfl this, sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring

/-- **`S*(p)` by minimum cuts.** Given a function that finds minimum cuts, `n (n - 1)` rounds in each of the
two directions give `S*(p)`. -/
theorem fewestC_by_min_cuts {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : IsBurntStack n p)
    (solve : Network → Finset ℤ) (hs : IsMinCutSolver n solve) :
    (fewestC n p : ℤ) = min (shi n ((cutStep n solve)^[n * (n - 1)] (burntLift n p)))
      (shi n ((cutStep n solve)^[n * (n - 1)] (mirrorLift n p))) := by
  have hT := burntT_line hn
  have hn0 : 0 < n := by omega
  have A := burntLift_aff hn hp
  have E := burntLift_eq hn hp
  have hrange : ∀ x ∈ Ico 0 (n : ℤ), 0 ≤ burntLift n p x ∧ burntLift n p x < 2 * n := by
    intro x hx
    rw [mem_Ico] at hx
    have := burnt_abs hp hx.1 hx.2
    simp only [burntLift, burntTarget, Int.emod_eq_of_lt hx.1 hx.2, Int.ediv_eq_zero_of_lt hx.1 hx.2]
    split_ifs <;> omega
  -- the mirrored lift
  have A' : Aff n (mirrorLift n p) := by
    refine ⟨fun x => ?_, fun x y hxy => A.inj x y ?_⟩
    · simp only [mirrorLift, div_add_n hn, A.per]; ring
    · have h1 : (n : ℤ) ∣ n * (2 * (x / n) - 2 * (y / n)) := Dvd.intro _ rfl
      have := dvd_sub h1 hxy
      convert this using 1; simp only [mirrorLift]; ring
  have E' : burntF n p = fun x => mir (burntT n) (mirrorLift n p x) := by
    rw [E]; funext x
    rw [Big3Sort.mir, hT.inj]
    exact ⟨x / n, by simp only [mirrorLift]; ring⟩
  obtain ⟨m, hm, ⟨T0, e, h0, hb, hf, hN⟩, hmin, _, _⟩ := burnt_core hn hp
  obtain ⟨a1, a2, a3⟩ := iterate_best hn0 hs (n * (n - 1)) A (N_first hn0 A 0 (by simpa using hrange))
  obtain ⟨b1, b2, b3⟩ := iterate_best hn0 hs (n * (n - 1)) A' (N_first hn0 A' (-2 * n) (fun x hx => by
    have := hrange x hx
    rw [mem_Ico] at hx
    simp only [mirrorLift, Int.ediv_eq_zero_of_lt hx.1 hx.2]; omega))
  have s1 := N_eq_shi hn0 a1 fun _ _ => rfl
  have s2 := N_eq_shi hn0 b1 fun _ _ => rfl
  have l1 := hmin _ _ (.inl rfl) a1 (by rw [E]; funext x; rw [hT.inj, dvd_sub_comm]; exact a2 x)
  have l2 := hmin _ _ (.inr rfl) b1 (by rw [E']; funext x; rw [hT.mir.inj, dvd_sub_comm]; exact b2 x)
  rw [hm]
  refine le_antisymm (le_min (by omega) (by omega)) ?_
  rcases h0 with rfl | rfl
  · have := a3 e hb.1 (hT.lift_congr (E.symm.trans hf))
    exact (min_le_left _ _).trans (by omega)
  · have := b3 e hb.1 (hT.mir.lift_congr (E'.symm.trans hf))
    exact (min_le_right _ _).trans (by omega)

/-- The capacities are small: at most `4` between two nodes and at most `4 n` at the source and the sink. -/
theorem net_small (n : ℕ) (e : ℤ → ℤ) (x y : ℤ) :
    (net n e).cap x y ≤ 4 ∧ (net n e).src x ≤ 4 * n ∧ (net n e).snk x ≤ 4 * n := by
  have g : ∀ x y, |gain n e x y| ≤ 2 := by
    intro x y; unfold gain; simp only [abs_eq_max_neg]; omega
  have p : |pull n e x| ≤ 4 * n := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g := fun _ => (4 : ℤ)) fun y _ => ?_).trans (le_of_eq ?_)
    · have a := abs_le.1 (g x y); have b := abs_le.1 (g y x)
      exact abs_le.2 ⟨by omega, by omega⟩
    · rw [sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]; ring
  have a := abs_le.1 (g x y); have b := abs_le.1 (g y x); have c := abs_le.1 p
  simp only [net]
  exact ⟨by omega, by omega, by omega⟩

end Big3Sort

#print axioms Big3Sort.fewestC_by_min_cuts
#print axioms Big3Sort.net_small
