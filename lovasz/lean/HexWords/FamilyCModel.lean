import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! Lines and gadgets on `(ZMod n)²` for odd `n`: with a good choice of gadgets, everything is
joined. Points of the plane are written in the basis `d 0`, `d 1`, and `d 0 + d 1 + d 2 = 0`.

`U h v` is the class of the cycle that leaves the place `v` on its line of direction `d h`; `h` and
`h + 3` stand for the two halves of the line. Without a gadget at `v` the cycle that arrives at `v`
goes straight on, with a gadget it leaves on the next line. -/

namespace HexWords.Family.C

/-- The three directions. -/
def d (n : ℕ) (h : Fin 6) : ZMod n × ZMod n :=
  ![(1, 0), (0, 1), (-1, -1), (1, 0), (0, 1), (-1, -1)] h

/-- The rules for the classes `U`, when the gadgets of `S` are switched. -/
structure Flow {n : ℕ} (S : Set (ZMod n × ZMod n)) {Q : Type*}
    (U : Fin 6 → ZMod n × ZMod n → Q) : Prop where
  pass : ∀ h v, v ∉ S → U (h + 3) (v - d n h) = U h v
  turn : ∀ h v, v ∈ S → U (h + 3) (v - d n h) = U (h + 1) v

variable {n : ℕ}

lemma d3 (h : Fin 6) : d n (h + 3) = d n h := by fin_cases h <;> rfl

lemma f33 (h : Fin 6) : h + 3 + 3 = h := by revert h; decide

namespace Flow

variable {S : Set (ZMod n × ZMod n)} {Q : Type*} {U : Fin 6 → ZMod n × ZMod n → Q} (F : Flow S U)
include F

/-- The other half of the line after an odd number of steps. -/
def _root_.HexWords.Family.C.fl (h : Fin 6) (i : ℕ) : Fin 6 := if Even i then h else h + 3

omit F in
lemma _root_.HexWords.Family.C.fl_succ (h : Fin 6) (i : ℕ) : fl h (i + 1) = fl h i + 3 := by
  by_cases e : Even i
  · have : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.2 e
    simp [fl, e, this]
  · have : Even (i + 1) := by rw [Nat.even_add_one]; exact e
    simp [fl, e, this, f33]

omit F in
lemma _root_.HexWords.Family.C.d_fl (h : Fin 6) (i : ℕ) : d n (fl h i) = d n h := by
  unfold fl; split_ifs; · rfl
  exact d3 h

lemma pass' (h : Fin 6) (v) (hv : v + d n h ∉ S) : U (h + 3) (v + d n h) = U h v := by
  have := F.pass (h + 3) (v + d n h) hv
  rw [f33, d3, add_sub_cancel_right] at this
  exact this.symm

lemma turn' (h : Fin 6) (v) (hv : v + d n h ∈ S) : U h v = U (h + 4) (v + d n h) := by
  have := F.turn (h + 3) (v + d n h) hv
  rw [f33, d3, add_sub_cancel_right, add_assoc] at this
  exact this

/-- Running along empty places. -/
lemma run (h : Fin 6) (v) (m : ℕ) (hm : ∀ i : ℕ, 1 ≤ i → i ≤ m → v + (i : ZMod n) • d n h ∉ S) :
    U (fl h m) (v + (m : ZMod n) • d n h) = U h v := by
  induction m with
  | zero => simp [fl]
  | succ m ih =>
    rw [← ih fun i h1 h2 => hm i h1 (by omega), fl_succ]
    have e : v + ((m + 1 : ℕ) : ZMod n) • d n h = v + (m : ZMod n) • d n h + d n (fl h m) := by
      rw [d_fl]; push_cast; rw [add_smul, one_smul, add_assoc]
    rw [e]
    refine F.pass' _ _ ?_
    rw [← e]; exact hm _ (by omega) le_rfl

/-- Running to the next gadget. -/
lemma run_turn (h : Fin 6) (v u) (m : ℕ)
    (hm : ∀ i : ℕ, 1 ≤ i → i ≤ m → v + (i : ZMod n) • d n h ∉ S) (hu : u ∈ S)
    (e : v + ((m : ZMod n) + 1) • d n h = u) : U h v = U (fl h m + 4) u := by
  rw [← F.run h v m hm]
  have e' : v + (m : ZMod n) • d n h + d n (fl h m) = u := by
    rw [d_fl, ← e, add_smul, one_smul, add_assoc]
  rw [F.turn' _ _ (by rwa [e']), e']

/-- A line with only one gadget. -/
lemma alone (hn : Odd n) (h : Fin 6) (v) (hv : v ∈ S)
    (hm : ∀ i : ℕ, 1 ≤ i → i < n → v + (i : ZMod n) • d n h ∉ S) : U h v = U (h + 4) v := by
  obtain ⟨k, rfl⟩ := hn
  have := F.run_turn h v v (2 * k) (fun i h1 h2 => hm i h1 (by omega)) hv (by
    have : ((2 * k : ℕ) : ZMod (2 * k + 1)) + 1 = 0 := by
      have := ZMod.natCast_self (2 * k + 1); push_cast at this ⊢; exact this
    rw [this]; simp)
  simpa [fl] using this

/-- A gadget whose other two lines have no other gadget. -/
lemma leaf (hn : Odd n) (h : Fin 6) (v) (hv : v ∈ S)
    (hm : ∀ g, g ≠ h → g ≠ h + 3 → ∀ i : ℕ, 1 ≤ i → i < n → v + (i : ZMod n) • d n g ∉ S) :
    U (h + 1) v = U (h + 3) v ∧ U (h + 5) v = U (h + 3) v ∧ U (h + 2) v = U h v ∧
      U (h + 4) v = U h v ∧ U h (v - d n h) = U h v := by
  have A : ∀ g, g ≠ h → g ≠ h + 3 → U g v = U (g + 4) v := fun g h1 h2 =>
    F.alone hn g v hv (hm g h1 h2)
  have ne : ∀ h : Fin 6, h + 1 ≠ h ∧ h + 1 ≠ h + 3 ∧ h + 2 ≠ h ∧ h + 2 ≠ h + 3 ∧ h + 4 ≠ h ∧
    h + 4 ≠ h + 3 ∧ h + 5 ≠ h ∧ h + 5 ≠ h + 3 := by decide
  have co : ∀ h : Fin 6, h + 1 + 4 = h + 5 ∧ h + 2 + 4 = h ∧ h + 4 + 4 = h + 2 ∧
    h + 5 + 4 = h + 3 := by decide
  obtain ⟨n1, n1', n2, n2', n4, n4', n5, n5'⟩ := ne h
  obtain ⟨c1, c2, c4, c5⟩ := co h
  have e1 := A (h + 1) n1 n1'
  have e2 := A (h + 2) n2 n2'
  have e4 := A (h + 4) n4 n4'
  have e5 := A (h + 5) n5 n5'
  rw [c1] at e1; rw [c2] at e2; rw [c4] at e4; rw [c5] at e5
  have t := F.turn' h (v - d n h) (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at t
  exact ⟨e1.trans e5, e5, e2, e4.trans e2, t.trans (e4.trans e2)⟩

end Flow

/-- The gadgets that are switched: `0`, the points `-s d j` with `1 ≤ s ≤ k`, and one more point
if `k` is even. Here `n = 2k + 1`. -/
def S (n k : ℕ) : Set (ZMod n × ZMod n) :=
  {v | v = 0 ∨ (Even k ∧ v = (1, -1)) ∨ ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧
    (v = (-(s : ZMod n), 0) ∨ v = (0, -(s : ZMod n)) ∨ v = ((s : ZMod n), (s : ZMod n)))}

lemma small {n k : ℕ} (hk : n = 2 * k + 1) (a b : ℤ) (h : (a : ZMod n) = b) (h1 : -k ≤ a)
    (h2 : a ≤ k) (h3 : -k ≤ b) (h4 : b ≤ k) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

/-- The points of `S` in integers. -/
def D (k : ℕ) (a b : ℤ) : Prop :=
  -k ≤ a ∧ a ≤ k ∧ -k ≤ b ∧ b ≤ k ∧ (b = 0 ∧ a ≤ 0 ∨ a = 0 ∧ b ≤ 0 ∨ a = b ∧ 0 ≤ a ∨
    k % 2 = 0 ∧ 2 ≤ k ∧ a = 1 ∧ b = -1)

lemma mem_S {k : ℕ} {v : ZMod n × ZMod n} (hk : 1 ≤ k) (hv : v ∈ S n k) :
    ∃ a b : ℤ, D k a b ∧ v = ((a : ZMod n), (b : ZMod n)) := by
  rcases hv with rfl | ⟨h, rfl⟩ | ⟨s, h1, h2, rfl | rfl | rfl⟩
  · exact ⟨0, 0, by unfold D; omega, by simp; rfl⟩
  · rw [Nat.even_iff] at h
    exact ⟨1, -1, by unfold D; omega, by simp⟩
  · exact ⟨-s, 0, by unfold D; omega, by simp⟩
  · exact ⟨0, -s, by unfold D; omega, by simp⟩
  · exact ⟨s, s, by unfold D; omega, by simp⟩

lemma D.mem {k : ℕ} {a b : ℤ} (h : D k a b) : ((a : ZMod n), (b : ZMod n)) ∈ S n k := by
  unfold D at h
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, _, h6, h7⟩⟩ := h
  · rcases h6.eq_or_lt with h0 | h0
    · left; simp [h5, h0]
    · refine Or.inr (Or.inr ⟨(-a).toNat, by omega, by omega, Or.inl ?_⟩)
      have : (((-a).toNat : ℤ) : ZMod n) = ((-a : ℤ) : ZMod n) := by congr 1; omega
      rw [← Int.cast_natCast (-a).toNat, this, h5]; simp
  · rcases h6.eq_or_lt with h0 | h0
    · left; simp [h5, h0]
    · refine Or.inr (Or.inr ⟨(-b).toNat, by omega, by omega, Or.inr (Or.inl ?_)⟩)
      have : (((-b).toNat : ℤ) : ZMod n) = ((-b : ℤ) : ZMod n) := by congr 1; omega
      rw [← Int.cast_natCast (-b).toNat, this, h5]; simp
  · rcases h6.eq_or_lt with h0 | h0
    · left; simp [← h5, ← h0]
    · refine Or.inr (Or.inr ⟨a.toNat, by omega, by omega, Or.inr (Or.inr ?_)⟩)
      have : ((a.toNat : ℤ) : ZMod n) = (a : ZMod n) := by congr 1; omega
      rw [← Int.cast_natCast a.toNat, this, h5]
  · right; left
    exact ⟨Nat.even_iff.2 h5, by rw [h6, h7]; simp⟩

lemma wrap {k : ℕ} (hk : n = 2 * k + 1) {a b : ℤ} {i : ℕ} (h : (a : ZMod n) + i = b)
    (h0 : 1 ≤ i) (h0' : i < n) (h1 : -k ≤ a) (h2 : a ≤ k) (h3 : -k ≤ b) (h4 : b ≤ k) :
    i = b - a ∨ i = b - a + n := by
  have h' : ((a + i : ℤ) : ZMod n) = b := by push_cast; exact h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h'
  obtain ⟨c, hc⟩ := h'
  have c1 : -2 < c := by
    by_contra h5
    have : (n : ℤ) * c ≤ n * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have c2 : c < 1 := by
    by_contra h5
    have : (n : ℤ) * 1 ≤ n * c := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have : c = -1 ∨ c = 0 := by omega
  rcases this with rfl | rfl <;> omega

section lines
variable {k : ℕ} (hk : n = 2 * k + 1) (hk1 : 1 ≤ k) {a b : ℤ} {i : ℕ} (h0 : 1 ≤ i) (h0' : i < n)
include hk hk1 h0 h0'

lemma line0 (h1 : -k ≤ a) (h2 : a ≤ k) (h3 : -k ≤ b) (h4 : b ≤ k)
    (h : ((a : ZMod n), (b : ZMod n)) + (i : ZMod n) • ((1 : ZMod n), (0 : ZMod n)) ∈ S n k) :
    ∃ a', D k a' b ∧ (i = a' - a ∨ i = a' - a + n) := by
  obtain ⟨a', b', hD, e⟩ := mem_S hk1 h
  have hD' := hD
  obtain ⟨g1, g2, g3, g4, -⟩ := hD'
  have e1 : (a : ZMod n) + i = a' := by simpa using congrArg Prod.fst e
  have e2 : (b : ZMod n) = b' := by simpa using congrArg Prod.snd e
  obtain rfl := small hk _ _ e2 h3 h4 g3 g4
  exact ⟨a', hD, wrap hk e1 h0 h0' h1 h2 g1 g2⟩

lemma line1 (h1 : -k ≤ a) (h2 : a ≤ k) (h3 : -k ≤ b) (h4 : b ≤ k)
    (h : ((a : ZMod n), (b : ZMod n)) + (i : ZMod n) • ((0 : ZMod n), (1 : ZMod n)) ∈ S n k) :
    ∃ b', D k a b' ∧ (i = b' - b ∨ i = b' - b + n) := by
  obtain ⟨a', b', hD, e⟩ := mem_S hk1 h
  have hD' := hD
  obtain ⟨g1, g2, g3, g4, -⟩ := hD'
  have e1 : (b : ZMod n) + i = b' := by simpa using congrArg Prod.snd e
  have e2 : (a : ZMod n) = a' := by simpa using congrArg Prod.fst e
  obtain rfl := small hk _ _ e2 h1 h2 g1 g2
  exact ⟨b', hD, wrap hk e1 h0 h0' h3 h4 g3 g4⟩

lemma line2 (h1 : -k ≤ a) (h2 : a ≤ k) (h3 : -k ≤ a - b) (h4 : a - b ≤ k)
    (h : ((a : ZMod n), (b : ZMod n)) + (i : ZMod n) • ((-1 : ZMod n), (-1 : ZMod n)) ∈ S n k) :
    ∃ a' b', D k a' b' ∧ a - b = a' - b' ∧ (i = a - a' ∨ i = a - a' + n) := by
  obtain ⟨a', b', hD, e⟩ := mem_S hk1 h
  have hD' := hD
  obtain ⟨g1, g2, g3, g4, g5⟩ := hD'
  have e1 : (a : ZMod n) + -i = a' := by simpa using congrArg Prod.fst e
  have e2 : (b : ZMod n) + -i = b' := by simpa using congrArg Prod.snd e
  have e3 : ((a - b : ℤ) : ZMod n) = ((a' - b' : ℤ) : ZMod n) := by
    push_cast; rw [← e1, ← e2]; ring
  refine ⟨a', b', hD, small hk _ _ e3 h3 h4 (by omega) (by omega), ?_⟩
  refine wrap hk (a := a') (b := a) ?_ h0 h0' g1 g2 h1 h2
  rw [← e1]; ring

end lines

/-- `-s d h` in integers. -/
def pt (h : Fin 6) (s : ℤ) : ℤ × ℤ := ![(-s, 0), (0, -s), (s, s), (-s, 0), (0, -s), (s, s)] h

/-- The point `-s d h`. -/
def p (n : ℕ) (h : Fin 6) (s : ℤ) : ZMod n × ZMod n :=
  (((pt h s).1 : ZMod n), ((pt h s).2 : ZMod n))

lemma p_sub (h : Fin 6) (s : ℤ) : p n h s - d n h = p n h (s + 1) := by
  fin_cases h <;> ext <;> simp [p, pt, d] <;> ring

lemma p3 (h : Fin 6) (s : ℤ) : p n (h + 3) s = p n h s := by fin_cases h <;> rfl

lemma p_fl (h : Fin 6) (i : ℕ) (s : ℤ) : p n (fl h i) s = p n h s := by
  unfold fl; split_ifs; · rfl
  exact p3 h s

/-- No other gadget on the lines of `-s d h` of the two other directions. -/
def Plain (n k : ℕ) (h : Fin 6) (s : ℤ) : Prop :=
  ∀ g, g ≠ h → g ≠ h + 3 → ∀ i : ℕ, 1 ≤ i → i < n → p n h s + (i : ZMod n) • d n g ∉ S n k

lemma plain {k : ℕ} (hk : n = 2 * k + 1) (hk1 : 1 ≤ k) (h : Fin 6) (s : ℤ) (h1 : 1 ≤ s)
    (h2 : s ≤ k) (h3 : k % 2 = 1 ∨ h = 0 ∨ h = 3 ∨ ((h = 2 ∨ h = 5) ∧ 2 ≤ s) ∨ 3 ≤ s) :
    Plain n k h s := by
  intro g g1 g2 i i1 i2 hm
  fin_cases h <;> fin_cases g <;> first
    | exact absurd rfl g1
    | exact absurd rfl g2
    | (simp only [p, pt, d, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hm h3
       first
       | (obtain ⟨x, hD, hx⟩ := line0 hk hk1 i1 i2 (by omega) (by omega) (by omega) (by omega) hm
          simp [D] at hD h3; omega)
       | (obtain ⟨x, hD, hx⟩ := line1 hk hk1 i1 i2 (by omega) (by omega) (by omega) (by omega) hm
          simp [D] at hD h3; omega)
       | (obtain ⟨x, y, hD, hy, hx⟩ :=
            line2 hk hk1 i1 i2 (by omega) (by omega) (by omega) (by omega) hm
          simp [D] at hD h3; omega))

lemma p_mem {k : ℕ} (h : Fin 6) (s : ℤ) (h1 : 0 ≤ s) (h2 : s ≤ k) : p n h s ∈ S n k := by
  refine D.mem ?_
  fin_cases h <;> simp [pt, D] <;> omega

lemma p_zero (h : Fin 6) : p n h 0 = 0 := by fin_cases h <;> ext <;> simp [p, pt]

lemma add_p (h : Fin 6) (i : ℕ) : (0 : ZMod n × ZMod n) + (i : ZMod n) • d n h = p n h (-i) := by
  fin_cases h <;> ext <;> simp [p, pt, d]

lemma empty {k : ℕ} (hk : n = 2 * k + 1) (hk1 : 1 ≤ k) (h : Fin 6) (i : ℕ) (h1 : 1 ≤ i)
    (h2 : i ≤ k) : p n h (-i) ∉ S n k := by
  intro hm
  obtain ⟨a', b', hD, e⟩ := mem_S hk1 hm
  have hD' := hD
  obtain ⟨g1, g2, g3, g4, g5⟩ := hD'
  have b : -k ≤ (pt h (-i)).1 ∧ (pt h (-i)).1 ≤ k ∧ -k ≤ (pt h (-i)).2 ∧ (pt h (-i)).2 ≤ k := by
    fin_cases h <;> simp [pt] <;> omega
  have e1 := small hk _ _ (congrArg Prod.fst e) b.1 b.2.1 g1 g2
  have e2 := small hk _ _ (congrArg Prod.snd e) b.2.2.1 b.2.2.2 g3 g4
  rw [← e1, ← e2] at hD
  fin_cases h <;> simp [pt, D] at hD <;> omega

section flow
variable {k : ℕ} (hk : n = 2 * k + 1) (hk1 : 1 ≤ k) {Q : Type*}
  {U : Fin 6 → ZMod n × ZMod n → Q} (F : Flow (S n k) U)
include hk hk1 F

/-- From `0` along the free half of the line and past gadgets of which the other two lines have no
other gadget. -/
lemma trunk (h : Fin 6) (m : ℕ) (hm : ∀ s : ℕ, m < s → s ≤ k → Plain n k (fl h k) s) :
    ∀ r : ℕ, r ≤ k - m → U (fl h k) (p n h (k - r + 1 : ℤ)) = U h 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [← F.run h 0 k fun i i1 i2 => by rw [add_p]; exact empty hk hk1 h i i1 i2]
    congr 1
    have : ((k : ZMod n) + 1) = -k := by
      have := ZMod.natCast_self n
      rw [hk] at this ⊢; push_cast at this ⊢; linear_combination this
    fin_cases h <;> ext <;> simp [p, pt, d] <;> first | done | linear_combination this |
      linear_combination -this
  | succ r ih =>
    intro hr
    rw [← ih (by omega)]
    have hs : ((k - r : ℕ) : ℤ) = k - r := by omega
    have pl := hm (k - r) (by omega) (by omega)
    have := (F.leaf ⟨k, hk⟩ (fl h k) (p n (fl h k) (k - r : ℕ)) (p_mem _ _ (by omega) (by omega))
      pl).2.2.2.2
    rw [d_fl, p_fl, hs, p_sub] at this
    rw [this]; congr 2; push_cast; ring

/-- The state behind the last plain gadget before `0`. -/
lemma trunk' (h : Fin 6) (m : ℕ) (h0 : m ≤ k)
    (hm : ∀ s : ℕ, m < s → s ≤ k → Plain n k (fl h k) s) :
    U (fl h k) (p n h (m + 1 : ℤ)) = U h 0 := by
  rw [← trunk hk hk1 F h m hm (k - m) le_rfl]; congr 2; omega

/-- All classes at a plain gadget. -/
lemma trunk_all (h : Fin 6) (m : ℕ) (hm : ∀ s : ℕ, m < s → s ≤ k → Plain n k h s)
    (hm' : ∀ s : ℕ, m < s → s ≤ k → Plain n k (h + 3) s) {q : Q} (h1 : U h 0 = q)
    (h2 : U (h + 3) 0 = q) (s : ℕ) (hs : m < s) (hs' : s ≤ k) (g : Fin 6) : U g (p n h s) = q := by
  have hf : ∀ h : Fin 6, fl h k = h ∨ fl h k = h + 3 := fun h => by unfold fl; split_ifs <;> simp
  have pl : ∀ s : ℕ, m < s → s ≤ k → Plain n k (fl h k) s := fun s a b => by
    rcases hf h with e | e <;> rw [e]
    exacts [hm s a b, hm' s a b]
  have pl' : ∀ s : ℕ, m < s → s ≤ k → Plain n k (fl (h + 3) k) s := fun s a b => by
    rcases hf (h + 3) with e | e <;> rw [e]
    · exact hm' s a b
    · rw [f33]; exact hm s a b
  have st : ∀ h', (∀ s : ℕ, m < s → s ≤ k → Plain n k (fl h' k) s) →
      U (fl h' k) (p n h' s) = U h' 0 := fun h' pl => by
    have t := trunk hk hk1 F h' m pl (k - s) (by omega)
    have := (F.leaf ⟨k, hk⟩ (fl h' k) (p n (fl h' k) s) (p_mem _ _ (by omega) (by omega))
      (pl s hs hs')).2.2.2.2
    rw [d_fl, p_fl, p_sub] at this
    rw [← this, ← t]; congr 2; omega
  have a := (st h pl).trans h1
  have b := (st (h + 3) pl').trans h2
  rw [p3] at b
  have both : U h (p n h s) = q ∧ U (h + 3) (p n h s) = q := by
    have : fl (h + 3) k = fl h k + 3 := by
      unfold fl; split_ifs <;> rfl
    rw [this] at b
    rcases hf h with e | e <;> rw [e] at a b
    · exact ⟨a, b⟩
    · rw [f33] at b; exact ⟨b, a⟩
  obtain ⟨e1, e5, e2, e4, -⟩ := F.leaf ⟨k, hk⟩ h (p n h s) (p_mem _ _ (by omega) (by omega))
    (hm s hs hs')
  have : ∀ h g : Fin 6, g = h ∨ g = h + 1 ∨ g = h + 2 ∨ g = h + 3 ∨ g = h + 4 ∨ g = h + 5 := by
    decide
  rcases this h g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact both.1
  · exact e1.trans both.2
  · exact e2.trans both.1
  · exact both.2
  · exact e4.trans both.1
  · exact e5.trans both.2

/-- It is enough to compare the classes at gadgets. -/
lemma all_of_gadgets (q : Q) (hq : ∀ v ∈ S n k, ∀ h, U h v = q) (h v) : U h v = q := by
  have key : ∀ (h₀ : Fin 6) (u : ZMod n × ZMod n), u ∈ S n k → ∀ (m : ℕ) (h : Fin 6),
      d n h = d n h₀ → U h (u + (m : ZMod n) • d n h₀) = q := by
    intro h₀ u hu m
    induction m with
    | zero => intro h _; simpa using hq u hu h
    | succ m ih =>
      intro h hh
      by_cases hv : u + ((m + 1 : ℕ) : ZMod n) • d n h₀ ∈ S n k
      · exact hq _ hv h
      · rw [← F.pass _ _ hv]
        have : u + ((m + 1 : ℕ) : ZMod n) • d n h₀ - d n h = u + (m : ZMod n) • d n h₀ := by
          rw [hh]; push_cast; rw [add_smul, one_smul]; abel
        rw [this]; exact ih _ (by rw [d3, hh])
  haveI : NeZero n := ⟨by omega⟩
  -- representatives between `-k` and `k`
  have rep : ∀ x : ZMod n, ∃ a : ℤ, -k ≤ a ∧ a ≤ k ∧ x = a := by
    intro x
    have hx := ZMod.val_lt x
    by_cases hx' : x.val ≤ k
    · exact ⟨x.val, by omega, by omega, by simp⟩
    · exact ⟨x.val - n, by omega, by omega, by simp⟩
  have mul : ∀ x : ZMod n, ∃ m : ℕ, x = m := fun x => ⟨x.val, by simp⟩
  -- the gadget on the line
  have onl : ∃ u ∈ S n k, ∃ m : ℕ, v = u + (m : ZMod n) • d n h := by
    have pick : ∀ a b : ℤ, D k a b → (∃ x : ZMod n, v = ((a : ZMod n), (b : ZMod n)) + x • d n h) →
        ∃ u ∈ S n k, ∃ m : ℕ, v = u + (m : ZMod n) • d n h := by
      rintro a b hD ⟨x, hx⟩
      obtain ⟨m, rfl⟩ := mul x
      exact ⟨_, hD.mem, m, hx⟩
    obtain ⟨x, y⟩ := v
    have l0 : d n h = (1, 0) →
        ∃ u ∈ S n k, ∃ m : ℕ, (x, y) = u + (m : ZMod n) • d n h := fun hd => by
      obtain ⟨b, b1, b2, rfl⟩ := rep y
      by_cases hb : b ≤ 0
      · exact pick 0 b (by unfold D; omega) ⟨x, by rw [hd]; simp⟩
      · exact pick b b (by unfold D; omega) ⟨x - b, by rw [hd]; simp⟩
    have l1 : d n h = (0, 1) →
        ∃ u ∈ S n k, ∃ m : ℕ, (x, y) = u + (m : ZMod n) • d n h := fun hd => by
      obtain ⟨a, b1, b2, rfl⟩ := rep x
      by_cases hb : a ≤ 0
      · exact pick a 0 (by unfold D; omega) ⟨y, by rw [hd]; simp⟩
      · exact pick a a (by unfold D; omega) ⟨y - a, by rw [hd]; simp⟩
    have l2 : d n h = (-1, -1) →
        ∃ u ∈ S n k, ∃ m : ℕ, (x, y) = u + (m : ZMod n) • d n h := fun hd => by
      obtain ⟨a, b1, b2, ha⟩ := rep (x - y)
      by_cases hb : a ≤ 0
      · exact pick a 0 (by unfold D; omega) ⟨-y, by rw [hd]; ext <;> simp [← ha]⟩
      · exact pick 0 (-a) (by unfold D; omega) ⟨-x, by rw [hd]; ext <;> simp [← ha]⟩
    fin_cases h
    · exact l0 rfl
    · exact l1 rfl
    · exact l2 rfl
    · exact l0 rfl
    · exact l1 rfl
    · exact l2 rfl
  obtain ⟨u, hu, m, rfl⟩ := onl
  exact key h u hu m h rfl

end flow

/-- If `k` is odd, everything is joined. -/
theorem joined_odd {k : ℕ} (hk : n = 2 * k + 1) (hodd : k % 2 = 1) {Q : Type*}
    {U : Fin 6 → ZMod n × ZMod n → Q} (F : Flow (S n k) U) (h v) : U h v = U 0 0 := by
  have hk1 : 1 ≤ k := by omega
  have pl : ∀ (h : Fin 6) (s : ℕ), 0 < s → s ≤ k → Plain n k h s := fun h s h1 h2 =>
    plain hk hk1 h s (by omega) (by omega) (Or.inl hodd)
  have fk : ∀ h, fl h k = h + 3 := fun h => by
    have : ¬ Even k := by rw [Nat.even_iff]; omega
    simp [fl, this]
  -- at `0`
  have z : ∀ h, U (h + 1) 0 = U h 0 := by
    intro h
    have := trunk' hk hk1 F h 0 (by omega) fun s h1 h2 => pl _ s h1 h2
    rw [← this, ← F.turn h 0 (Or.inl rfl), fk, ← p_zero h, p_sub]; simp
  have z' : ∀ h, U h 0 = U 0 0 := by
    have e0 := z 0; have e1 := z 1; have e2 := z 2; have e3 := z 3; have e4 := z 4
    simp only [Fin.reduceAdd] at e0 e1 e2 e3 e4
    intro h
    fin_cases h
    · rfl
    · exact e0
    · exact e1.trans e0
    · exact e2.trans (e1.trans e0)
    · exact e3.trans (e2.trans (e1.trans e0))
    · exact e4.trans (e3.trans (e2.trans (e1.trans e0)))
  refine all_of_gadgets hk hk1 F _ ?_ h v
  rintro v (rfl | ⟨he, _⟩ | ⟨s, h1, h2, h3⟩) g
  · exact z' g
  · rw [Nat.even_iff] at he; omega
  · have key : ∀ h : Fin 6, U g (p n h s) = U 0 0 := fun h =>
      trunk_all hk hk1 F h 0 (fun s a b => pl h s a b) (fun s a b => pl _ s a b) (z' _) (z' _)
        s h1 h2 g
    rcases h3 with rfl | rfl | rfl
    · simpa [p, pt] using key 0
    · simpa [p, pt] using key 1
    · simpa [p, pt] using key 2

/-- The equations between the classes at five gadgets join them all. -/
lemma core_eq {Q : Type*} (z e x y w : Fin 6 → Q)
    (a1 : z 3 = z 1) (a2 : z 0 = z 4) (a3 : z 5 = w 3) (a4 : z 2 = w 0) (a5 : w 5 = z 3)
    (a6 : w 2 = z 0) (a7 : z 4 = y 2) (a8 : z 1 = y 5) (a9 : y 4 = x 2) (a10 : y 1 = x 5)
    (a11 : x 4 = z 2) (a12 : x 1 = z 5) (b1 : x 2 = x 0) (b2 : x 5 = x 3) (b3 : y 0 = y 4)
    (b4 : y 3 = y 1) (b5 : w 0 = w 4) (b6 : w 3 = w 1) (c1 : x 0 = e 4) (c2 : x 3 = e 1)
    (c3 : e 0 = x 1) (c4 : e 3 = x 4) (c5 : e 1 = w 2) (c6 : e 4 = w 5) (c7 : w 1 = e 5)
    (c8 : w 4 = e 2) (c9 : e 2 = y 0) (c10 : e 5 = y 3) (c11 : y 2 = e 3) (c12 : y 5 = e 0)
    (h : Fin 6) :
    z h = z 0 ∧ e h = z 0 ∧ x h = z 0 ∧ y h = z 0 ∧ w h = z 0 := by
  have Hz0 : z 0 = z 0 := rfl
  have Hz4 : z 4 = z 0 := a2.symm
  have Hw2 : w 2 = z 0 := a6
  have Hy2 : y 2 = z 0 := (a7.symm).trans Hz4
  have He1 : e 1 = z 0 := (c5).trans Hw2
  have He3 : e 3 = z 0 := (c11.symm).trans Hy2
  have Hx3 : x 3 = z 0 := (c2).trans He1
  have Hx4 : x 4 = z 0 := (c4.symm).trans He3
  have Hx5 : x 5 = z 0 := (b2).trans Hx3
  have Hz2 : z 2 = z 0 := (a11.symm).trans Hx4
  have Hy1 : y 1 = z 0 := (a10).trans Hx5
  have Hw0 : w 0 = z 0 := (a4.symm).trans Hz2
  have Hy3 : y 3 = z 0 := (b4).trans Hy1
  have Hw4 : w 4 = z 0 := (b5.symm).trans Hw0
  have He5 : e 5 = z 0 := (c10).trans Hy3
  have He2 : e 2 = z 0 := (c8.symm).trans Hw4
  have Hw1 : w 1 = z 0 := (c7).trans He5
  have Hy0 : y 0 = z 0 := (c9.symm).trans He2
  have Hw3 : w 3 = z 0 := (b6).trans Hw1
  have Hy4 : y 4 = z 0 := (b3.symm).trans Hy0
  have Hz5 : z 5 = z 0 := (a3).trans Hw3
  have Hx2 : x 2 = z 0 := (a9.symm).trans Hy4
  have Hx1 : x 1 = z 0 := (a12).trans Hz5
  have Hx0 : x 0 = z 0 := (b1.symm).trans Hx2
  have He0 : e 0 = z 0 := (c3).trans Hx1
  have He4 : e 4 = z 0 := (c1.symm).trans Hx0
  have Hy5 : y 5 = z 0 := (c12).trans He0
  have Hw5 : w 5 = z 0 := (c6.symm).trans He4
  have Hz1 : z 1 = z 0 := (a8).trans Hy5
  have Hz3 : z 3 = z 0 := (a5.symm).trans Hw5
  fin_cases h
  · exact ⟨Hz0, He0, Hx0, Hy0, Hw0⟩
  · exact ⟨Hz1, He1, Hx1, Hy1, Hw1⟩
  · exact ⟨Hz2, He2, Hx2, Hy2, Hw2⟩
  · exact ⟨Hz3, He3, Hx3, Hy3, Hw3⟩
  · exact ⟨Hz4, He4, Hx4, Hy4, Hw4⟩
  · exact ⟨Hz5, He5, Hx5, Hy5, Hw5⟩

/-- If `k` is even, everything is joined. -/
theorem joined_even {k : ℕ} (hk : n = 2 * k + 1) (heven : k % 2 = 0) (hk1 : 1 ≤ k) {Q : Type*}
    {U : Fin 6 → ZMod n × ZMod n → Q} (F : Flow (S n k) U) (h v) : U h v = U 0 0 := by
  have ek : Even k := Nat.even_iff.2 heven
  have on : Odd n := ⟨k, hk⟩
  have fk : ∀ h, fl h k = h := fun h => by simp [fl, ek]
  have nk : (2 * k : ZMod n) + 1 = 0 := by
    have := ZMod.natCast_self n
    rw [hk] at this ⊢; push_cast at this ⊢; exact this
  have pl : ∀ (h : Fin 6) (s : ℕ), 1 ≤ s → s ≤ k →
      (h = 0 ∨ h = 3 ∨ ((h = 2 ∨ h = 5) ∧ 2 ≤ s) ∨ 3 ≤ s) → Plain n k h s := fun h s h1 h2 h3 =>
    plain hk hk1 h s (by omega) (by omega) (Or.inr (by omega))
  set e : ZMod n × ZMod n := (1, -1) with he
  have me : e ∈ S n k := Or.inr (Or.inl ⟨ek, rfl⟩)
  have m0 : (0 : ZMod n × ZMod n) ∈ S n k := Or.inl rfl
  have m1 : p n 1 1 ∈ S n k := p_mem _ _ (by omega) (by omega)
  have m2 : p n 2 1 ∈ S n k := p_mem _ _ (by omega) (by omega)
  have m3 : p n 1 2 ∈ S n k := p_mem _ _ (by omega) (by omega)
  -- the three lines through `0`
  have t0 : ∀ h : Fin 6, h = 0 ∨ h = 3 → U (h + 3) 0 = U (h + 1) 0 := fun h hh => by
    have := trunk' hk hk1 F h 0 (by omega) fun s a b => by
      rw [fk]; exact pl _ s (by omega) b (by omega)
    rw [← F.turn h 0 m0, ← trunk' hk hk1 F (h + 3) 0 (by omega) fun s a b => by
      rw [fk]; exact pl _ s (by omega) b (by rcases hh with rfl | rfl <;> simp)]
    rw [fk, p3, ← p_zero h, p_sub]; simp
  have t2 : ∀ h : Fin 6, h = 2 ∨ h = 5 → U (h + 3) 0 = U (h + 1) (p n 2 1) := fun h hh => by
    have hp : p n h = p n 2 := by rcases hh with rfl | rfl <;> rfl
    rw [← trunk' hk hk1 F (h + 3) 1 (by omega) fun s a b => by
      rw [fk]; exact pl _ s (by omega) b (by rcases hh with rfl | rfl <;> simp <;> omega)]
    rw [fk, p3, ← F.turn h _ m2, ← hp, p_sub]; simp
  have t2' : ∀ h : Fin 6, h = 2 ∨ h = 5 → U (h + 3) (p n 2 1) = U (h + 1) 0 := fun h hh => by
    have hp : p n h = p n 2 := by rcases hh with rfl | rfl <;> rfl
    rw [← F.turn h 0 m0, ← hp, ← p_zero h, p_sub]; simp
  have t1 : ∀ h : Fin 6, h = 1 ∨ h = 4 → U (h + 3) 0 = U (h + 1) (p n 1 2) := fun h hh => by
    have hp : p n h = p n 1 := by rcases hh with rfl | rfl <;> rfl
    rw [← trunk' hk hk1 F (h + 3) 2 (by omega) fun s a b => by
      rw [fk]; exact pl _ s (by omega) b (by omega)]
    rw [fk, p3, ← F.turn h _ m3, ← hp, p_sub]; simp
  have t1' : ∀ h : Fin 6, h = 1 ∨ h = 4 → U (h + 3) (p n 1 2) = U (h + 1) (p n 1 1) :=
    fun h hh => by
      have hp : p n h = p n 1 := by rcases hh with rfl | rfl <;> rfl
      rw [← F.turn h _ m1, ← hp, p_sub]; norm_num
  have t1'' : ∀ h : Fin 6, h = 1 ∨ h = 4 → U (h + 3) (p n 1 1) = U (h + 1) 0 := fun h hh => by
    have hp : p n h = p n 1 := by rcases hh with rfl | rfl <;> rfl
    rw [← F.turn h 0 m0, ← hp, ← p_zero h, p_sub]; simp
  -- lines with one gadget
  have l1 : ∀ h : Fin 6, h = 2 ∨ h = 5 → U h (p n 1 1) = U (h + 4) (p n 1 1) := fun h hh => by
    refine F.alone on h _ m1 fun i i1 i2 hm => ?_
    rcases hh with rfl | rfl <;>
    · obtain ⟨x, y, hD, hy, hx⟩ :=
        line2 hk hk1 i1 i2 (by simp [pt]) (by simp [pt]) (by simp [pt] <;> omega)
          (by simp [pt] <;> omega) hm
      simp [D, pt] at hD hy hx; omega
  have l3 : ∀ h : Fin 6, h = 0 ∨ h = 3 → U h (p n 1 2) = U (h + 4) (p n 1 2) := fun h hh => by
    refine F.alone on h _ m3 fun i i1 i2 hm => ?_
    rcases hh with rfl | rfl <;>
    · obtain ⟨x, hD, hx⟩ :=
        line0 hk hk1 i1 i2 (by simp [pt]) (by simp [pt]) (by simp [pt] <;> omega)
          (by simp [pt] <;> omega) hm
      simp [D, pt] at hD hx; omega
  have l2 : ∀ h : Fin 6, h = 0 ∨ h = 3 → U h (p n 2 1) = U (h + 4) (p n 2 1) := fun h hh => by
    refine F.alone on h _ m2 fun i i1 i2 hm => ?_
    rcases hh with rfl | rfl <;>
    · obtain ⟨x, hD, hx⟩ :=
                line0 hk hk1 i1 i2 (by simp [pt] <;> omega) (by simp [pt] <;> omega) (by simp
          [pt] <;> omega)
          (by simp [pt] <;> omega) hm
      simp [D, pt] at hD hx; omega
  have ee : e = (((1 : ℤ) : ZMod n), ((-1 : ℤ) : ZMod n)) := by simp [he]
  -- lines through `e`
  have e0 : ∀ h : Fin 6, h = 0 ∨ h = 3 → U h (p n 1 1) = U (h + 4) e := fun h hh => by
    have : p n 1 1 + d n h = e := by rcases hh with rfl | rfl <;> ext <;> simp [p, pt, d, he]
    rw [F.turn' h _ (by rwa [this]), this]
  have e0' : ∀ h : Fin 6, h = 0 ∨ h = 3 → U h e = U (h + 1) (p n 1 1) := fun h hh => by
    have := F.run_turn h e (p n 1 1) (2 * k - 1) (fun i i1 i2 hm => by
      rw [ee] at hm
      rcases hh with rfl | rfl <;>
      · obtain ⟨x, hD, hx⟩ :=
          line0 hk hk1 i1 (by omega) (by omega) (by omega) (by omega) (by omega) hm
        simp [D] at hD hx; omega) m1 (by
        rw [Nat.cast_sub (by omega)]
        rcases hh with rfl | rfl <;> ext <;> simp [p, pt, d, he] <;> linear_combination nk)
    rw [this]
    have o : ¬ Even (2 * k - 1) := by rw [Nat.even_iff]; omega
    rcases hh with rfl | rfl <;> simp [fl, o]
  have e1 : ∀ h : Fin 6, h = 1 ∨ h = 4 → U h e = U (h + 1) (p n 2 1) := fun h hh => by
    have := F.run_turn h e (p n 2 1) 1 (fun i i1 i2 hm => by
      rw [ee] at hm
      rcases hh with rfl | rfl <;>
      · obtain ⟨x, hD, hx⟩ :=
          line1 hk hk1 i1 (by omega) (by omega) (by omega) (by omega) (by omega) hm
        simp [D] at hD hx; omega) m2 (by
        rcases hh with rfl | rfl <;> ext <;> simp [p, pt, d, he])
    rw [this]
    rcases hh with rfl | rfl <;> simp [fl]
  have e1' : ∀ h : Fin 6, h = 1 ∨ h = 4 → U h (p n 2 1) = U (h + 4) e := fun h hh => by
    have := F.run_turn h (p n 2 1) e (2 * k - 2) (fun i i1 i2 hm => by
      rcases hh with rfl | rfl <;>
      · obtain ⟨x, hD, hx⟩ :=
          line1 hk hk1 i1 (by omega) (by simp [pt] <;> omega) (by simp [pt] <;> omega)
            (by simp [pt] <;> omega) (by simp [pt] <;> omega) hm
        simp [D, pt] at hD hx; omega) me (by
        rw [Nat.cast_sub (by omega)]
        rcases hh with rfl | rfl <;> ext <;> simp [p, pt, d, he] <;> linear_combination nk)
    rw [this]
    have o : Even (2 * k - 2) := by rw [Nat.even_iff]; omega
    simp [fl, o]
  have e2 : ∀ h : Fin 6, h = 2 ∨ h = 5 → U h e = U (h + 4) (p n 1 2) := fun h hh => by
    have : e + d n h = p n 1 2 := by
      rcases hh with rfl | rfl <;> ext <;> simp [p, pt, d, he] <;> norm_num
    rw [F.turn' h _ (by rwa [this]), this]
  have e2' : ∀ h : Fin 6, h = 2 ∨ h = 5 → U h (p n 1 2) = U (h + 1) e := fun h hh => by
    have := F.run_turn h (p n 1 2) e (2 * k - 1) (fun i i1 i2 hm => by
      rcases hh with rfl | rfl <;>
      · obtain ⟨x, y, hD, hy, hx⟩ :=
          line2 hk hk1 i1 (by omega) (by simp [pt]) (by simp [pt])
            (by simp [pt] <;> omega) (by simp [pt] <;> omega) hm
        simp [D, pt] at hD hy hx; omega) me (by
        rw [Nat.cast_sub (by omega)]
        rcases hh with rfl | rfl <;> ext <;> simp [p, pt, d, he] <;> linear_combination -nk)
    rw [this]
    have o : ¬ Even (2 * k - 1) := by rw [Nat.even_iff]; omega
    rcases hh with rfl | rfl <;> simp [fl, o]
  -- all these classes are one
  have core : ∀ h, U h 0 = U 0 0 ∧ U h e = U 0 0 ∧ U h (p n 1 1) = U 0 0 ∧
      U h (p n 1 2) = U 0 0 ∧ U h (p n 2 1) = U 0 0 := by
    have a1 := t0 0 (by simp); have a2 := t0 3 (by simp)
    have a3 := t2 2 (by simp); have a4 := t2 5 (by simp)
    have a5 := t2' 2 (by simp); have a6 := t2' 5 (by simp)
    have a7 := t1 1 (by simp); have a8 := t1 4 (by simp)
    have a9 := t1' 1 (by simp); have a10 := t1' 4 (by simp)
    have a11 := t1'' 1 (by simp); have a12 := t1'' 4 (by simp)
    have b1 := l1 2 (by simp); have b2 := l1 5 (by simp)
    have b3 := l3 0 (by simp); have b4 := l3 3 (by simp)
    have b5 := l2 0 (by simp); have b6 := l2 3 (by simp)
    have c1 := e0 0 (by simp); have c2 := e0 3 (by simp)
    have c3 := e0' 0 (by simp); have c4 := e0' 3 (by simp)
    have c5 := e1 1 (by simp); have c6 := e1 4 (by simp)
    have c7 := e1' 1 (by simp); have c8 := e1' 4 (by simp)
    have c9 := e2 2 (by simp); have c10 := e2 5 (by simp)
    have c11 := e2' 2 (by simp); have c12 := e2' 5 (by simp)
    clear t0 t2 t2' t1 t1' t1'' l1 l3 l2 e0 e0' e1 e1' e2 e2'
    simp only [Fin.reduceAdd, zero_add] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    simp only [Fin.reduceAdd, zero_add] at b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6
    simp only [Fin.reduceAdd, zero_add] at c7 c8 c9 c10 c11 c12
    exact core_eq (fun h => U h 0) (fun h => U h e) (fun h => U h (p n 1 1))
      (fun h => U h (p n 1 2)) (fun h => U h (p n 2 1))
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
      b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6
      c7 c8 c9 c10 c11 c12
  refine all_of_gadgets hk hk1 F _ ?_ h v
  rintro v (rfl | ⟨_, rfl⟩ | ⟨s, h1, h2, h3⟩) g
  · exact (core g).1
  · exact (core g).2.1
  · rcases h3 with rfl | rfl | rfl
    · have := trunk_all hk hk1 F 0 0 (fun s a b => pl 0 s a b (by simp))
        (fun s a b => pl _ s a b (by simp)) rfl (core _).1 s h1 h2 g
      simpa [p, pt] using this
    · by_cases h4 : 2 < s
      · have := trunk_all hk hk1 F 1 2 (fun s a b => pl 1 s (by omega) b (by omega))
          (fun s a b => pl _ s (by omega) b (by omega)) (core _).1 (core _).1 s h4 h2 g
        simpa [p, pt] using this
      · have : s = 1 ∨ s = 2 := by omega
        rcases this with rfl | rfl
        · simpa [p, pt] using (core g).2.2.1
        · simpa [p, pt] using (core g).2.2.2.1
    · by_cases h4 : 1 < s
      · have := trunk_all hk hk1 F 2 1 (fun s a b => pl 2 s (by omega) b (by simp; omega))
          (fun s a b => pl _ s (by omega) b (by simp; omega)) (core _).1 (core _).1 s h4 h2 g
        simpa [p, pt] using this
      · obtain rfl : s = 1 := by omega
        simpa [p, pt] using (core g).2.2.2.2

/-- For every odd `n ≥ 3`, everything is joined. -/
theorem joined {k : ℕ} (hk : n = 2 * k + 1) (hk1 : 1 ≤ k) {Q : Type*}
    {U : Fin 6 → ZMod n × ZMod n → Q} (F : Flow (S n k) U) (h v) : U h v = U 0 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
  · exact joined_even hk h0 hk1 F h v
  · exact joined_odd hk h0 F h v

end HexWords.Family.C
