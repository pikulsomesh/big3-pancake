import OrderSix.Check
import PathTheorem.CyclesA

/-! The finite lists of relations of `lovasz/order6/ORDER6.md`, section 6, and what the certificates say
about a group. -/

namespace OrderSix

open PathTheorem
open TheoremD (Invs)

/-- the element number `x` of `⟨b, c⟩`: `(bc)^(x/2)`, followed by `b` if `x` is odd -/
def dw (x : ℕ) : List ℕ := (List.replicate (x / 2) [1, 2]).flatten ++ List.replicate (x % 2) 1
/-- the same for `⟨a, c⟩` -/
def ew (x : ℕ) : List ℕ := (List.replicate (x / 2) [0, 2]).flatten ++ List.replicate (x % 2) 0

/-- the relations that always hold -/
def base (l m : ℕ) : List (List ℕ) :=
  [[0, 0], [1, 1], [2, 2], [0, 1, 0, 1, 0, 1], (List.replicate m [1, 2]).flatten, (List.replicate l [0, 2]).flatten]

/-- the word that a certificate derives -/
def target (t : ℕ) : List ℕ :=
  if t % 4 = 0 then (List.replicate (t / 4) [0, 2]).flatten
  else if t % 4 = 1 then (List.replicate (t / 4) [1, 2]).flatten
  else 0 :: (dw (t / 4 / 64) ++ 0 :: dw (t / 4 % 64))

/-- The word is not 1 in the groups considered: `(ac)^j`, `(bc)^j`, or `a y a z` with `y, z ∈ ⟨b, c⟩`, `y ≠ 1`. -/
def bad (l m t : ℕ) : Bool :=
  if t % 4 = 0 then decide (0 < t / 4 ∧ t / 4 < l)
  else if t % 4 = 1 then decide (0 < t / 4 ∧ t / 4 < m)
  else decide (0 < t / 4 / 64 ∧ t / 4 / 64 < 2 * m)

/-- Every word in the list `ws` is excluded by its certificate or is in the list `surv`. -/
def run (l m : ℕ) (surv : List (List ℕ)) : List (List ℕ) → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, C :: cs =>
    (surv.elem w || (bad l m C.t && check (base l m ++ [w]) (target C.t) C)) && run l m surv ws cs

/-- The same for pairs of relations. -/
def run2 (l m : ℕ) : List (List ℕ × List ℕ) → List Cert → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, C :: cs =>
    (bad l m C.t && check (base l m ++ [w.1, w.2]) (target C.t) C) && run2 l m ws cs

/-! The lists -/

/-- `(ac)^i x a y = 1` -/
def jw (i x y : ℕ) : List ℕ := (List.replicate i [0, 2]).flatten ++ dw x ++ 0 :: dw y
def listJ (l m : ℕ) : List (List ℕ) :=
  (List.range' 2 (l / 2 - 1)).flatMap fun i => (List.range (2 * m)).flatMap fun x =>
    ((List.range (2 * m)).filter fun y => (x + y) % 2 == 1).map fun y => jw i x y
/-- the part of `listJ` for one `i` -/
def listI (i m : ℕ) : List (List ℕ) := (List.range (2 * m)).flatMap fun x =>
  ((List.range (2 * m)).filter fun y => (x + y) % 2 == 1).map fun y => jw i x y
/-- `a b (ac)^i b a y = 1` -/
def bw (i k : ℕ) : List ℕ := 0 :: 1 :: ((List.replicate i [0, 2]).flatten ++ 1 :: 0 :: dw (2 * k))
def listB (l m : ℕ) : List (List ℕ) :=
  (List.range' 1 (l - 1)).flatMap fun i => (List.range m).map fun k => bw i k
/-- `a y a z a w = 1` -/
def tw (y z w : ℕ) : List ℕ := 0 :: (dw y ++ 0 :: (dw z ++ 0 :: dw w))
def listT (m : ℕ) : List (List ℕ) :=
  (List.range' 1 (2 * m - 1)).flatMap fun y => (List.range' y (2 * m - y)).flatMap fun z =>
    ((List.range' y (2 * m - y)).filter fun w => (y + z + w) % 2 == 1).map fun w => tw y z w
/-- `b x b y = 1` with `x, y ∈ ⟨a, c⟩` -/
def ow (x y : ℕ) : List ℕ := 1 :: (ew x ++ 1 :: ew y)
def listO (l : ℕ) : List (List ℕ) :=
  (List.range' 1 (2 * l - 1)).flatMap fun x =>
    ((List.range' 1 (2 * l - 1)).filter fun y => (x + y) % 2 == 0).map fun y => ow x y

lemma mem_listJ {l m i x y : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ l / 2) (hx : x < 2 * m) (hy : y < 2 * m)
    (h : (x + y) % 2 = 1) : jw i x y ∈ listJ l m := by
  simp only [listJ, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, List.mem_range'_1]
  exact ⟨i, by omega, x, hx, y, ⟨hy, by simpa using h⟩, rfl⟩
lemma mem_listI {i m x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) (h : (x + y) % 2 = 1) :
    jw i x y ∈ listI i m := by
  simp only [listI, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨x, hx, y, ⟨hy, by simpa using h⟩, rfl⟩
lemma mem_listB {l m i k : ℕ} (h1 : 1 ≤ i) (h2 : i < l) (hk : k < m) : bw i k ∈ listB l m := by
  simp only [listB, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1]
  exact ⟨i, by omega, k, hk, rfl⟩
lemma mem_listT {m y z w : ℕ} (h1 : 1 ≤ y) (hz : z < 2 * m) (hw : w < 2 * m) (h2 : y ≤ z) (h3 : y ≤ w)
    (h : (y + z + w) % 2 = 1) : tw y z w ∈ listT m := by
  simp only [listT, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'_1]
  exact ⟨y, by omega, z, by omega, w, ⟨by omega, by simpa using h⟩, rfl⟩
lemma mem_listO {l x y : ℕ} (h1 : 1 ≤ x) (hx : x < 2 * l) (h2 : 1 ≤ y) (hy : y < 2 * l)
    (h : (x + y) % 2 = 0) : ow x y ∈ listO l := by
  simp only [listO, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range'_1]
  exact ⟨x, by omega, y, ⟨by omega, by simpa using h⟩, rfl⟩

section group
variable {G : Type*} [Group G] {a b c : G}

lemma ev_rep (v : List ℕ) (k : ℕ) : ev a b c (List.replicate k v).flatten = ev a b c v ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, ev_append, ih, pow_succ']

@[simp] lemma let0 : let3 a b c 0 = a := rfl
@[simp] lemma let1 : let3 a b c 1 = b := rfl
@[simp] lemma let2 : let3 a b c 2 = c := rfl

lemma ev_dw (x : ℕ) : ev a b c (dw x) = (b * c) ^ (x / 2) * b ^ (x % 2) := by
  rw [dw, ev_append, ev_rep]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp
lemma ev_ew (x : ℕ) : ev a b c (ew x) = (a * c) ^ (x / 2) * a ^ (x % 2) := by
  rw [ew, ev_append, ev_rep]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp

/-- The groups that are considered. -/
structure Ok (a b c : G) (l m : ℕ) : Prop where
  I : Invs a b c
  h3 : (a * b) ^ 3 = 1
  hl : orderOf (a * c) = l
  hm : orderOf (b * c) = m
  free : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1

variable {l m : ℕ}

lemma dw_mem (x : ℕ) : ev a b c (dw x) ∈ Subgroup.closure {b, c} := by
  have hb : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  rw [ev_dw]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ hb hc) _) (Subgroup.pow_mem _ hb _)

/-- `⟨b, c⟩` by numbers -/
lemma exists_dw (I : Invs a b c) (hm : 0 < orderOf (b * c)) {y : G} (hy : y ∈ Subgroup.closure {b, c}) :
    ∃ x < 2 * orderOf (b * c), ev a b c (dw x) = y := by
  classical
  have hfin : IsOfFinOrder (b * c) := orderOf_pos_iff.1 hm
  have key : ∀ y ∈ Subgroup.zpowers (b * c), ∃ k < orderOf (b * c), (b * c) ^ k = y := by
    intro y hy
    rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf] at hy
    obtain ⟨k, hk, h⟩ := Finset.mem_image.1 hy
    exact ⟨k, Finset.mem_range.1 hk, h⟩
  rcases ((dihedral I).2.2 y).1 hy with h | h
  · obtain ⟨k, hk, h⟩ := key y h
    refine ⟨2 * k, by omega, ?_⟩
    rw [ev_dw, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega, h]; simp
  · have h1 := (dihedral I).2.1 _ h
    rw [← mul_assoc b b, I.b2, one_mul] at h1
    obtain ⟨k, hk, h⟩ := key _ h1
    refine ⟨2 * k + 1, by omega, ?_⟩
    rw [ev_dw, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, h, pow_one,
      mul_assoc, I.b2, mul_one]

lemma dw_ne (I : Invs a b c) {x : ℕ} (h0 : 0 < x) (hx : x < 2 * orderOf (b * c)) : ev a b c (dw x) ≠ 1 := by
  rw [ev_dw]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · rw [pow_zero, mul_one]
    exact pow_ne_one_of_lt_orderOf (by omega) (by omega)
  · rw [pow_one]
    intro h1
    have h2 : b = ((b * c) ^ (x / 2))⁻¹ := eq_inv_of_mul_eq_one_right h1
    have h3 : ((b * c) ^ (x / 2))⁻¹ ∈ Subgroup.zpowers (b * c) :=
      Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
    rw [← h2] at h3
    exact (dihedral I).1 h3

variable (O : Ok a b c l m)
include O

lemma Ok.base {w : List ℕ} (hw : w ∈ base l m) : ev a b c w = 1 := by
  simp only [OrderSix.base, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [O.I.a2]
  · simp [O.I.b2]
  · simp [O.I.c2]
  · have := O.h3
    simp only [ev_cons, let0, let1, ev_nil, mul_one]
    rw [← this]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  · rw [ev_rep, ← O.hm]; simp [pow_orderOf_eq_one]
  · rw [ev_rep, ← O.hl]; simp [pow_orderOf_eq_one]

lemma Ok.not_bad {t : ℕ} (h : bad l m t = true) : ev a b c (target t) ≠ 1 := by
  unfold bad at h
  unfold target
  split_ifs at h ⊢
  · have h := of_decide_eq_true h
    rw [ev_rep]
    simp only [ev_cons, let0, let2, ev_nil, mul_one]
    exact pow_ne_one_of_lt_orderOf (by omega) (by rw [O.hl]; exact h.2)
  · have h := of_decide_eq_true h
    rw [ev_rep]
    simp only [ev_cons, let1, let2, ev_nil, mul_one]
    exact pow_ne_one_of_lt_orderOf (by omega) (by rw [O.hm]; exact h.2)
  · have h := of_decide_eq_true h
    intro h1
    rw [ev_cons, ev_append, ev_cons, let0, ← mul_assoc, ← mul_assoc] at h1
    refine dw_ne O.I h.1 (by rw [O.hm]; exact h.2) (O.free _ (dw_mem _) ?_)
    rw [eq_inv_of_mul_eq_one_left h1]
    exact Subgroup.inv_mem _ (dw_mem _)

lemma Ok.check {R : List (List ℕ)} (hR : ∀ w ∈ R, ev a b c w = 1) {C : Cert}
    (h : (bad l m C.t && OrderSix.check (OrderSix.base l m ++ R) (target C.t) C) = true) : False := by
  rw [Bool.and_eq_true] at h
  refine O.not_bad h.1 (check_spec O.I.a2 O.I.b2 O.I.c2 (fun w hw => ?_) h.2)
  rcases List.mem_append.1 hw with hw | hw
  · exact O.base hw
  · exact hR w hw

lemma Ok.run {surv ws : List (List ℕ)} {cs : List Cert} (h : run l m surv ws cs = true) {w : List ℕ}
    (hw : w ∈ ws) (h1 : ev a b c w = 1) : w ∈ surv := by
  induction ws generalizing cs with
  | nil => simp at hw
  | cons v ws ih =>
    cases cs with
    | nil => simp [OrderSix.run] at h
    | cons C cs =>
      rw [OrderSix.run, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · rcases h.1 with h | h
        · simpa using h
        · exact (O.check (fun v hv => by rw [List.mem_singleton.1 hv]; exact h1) h).elim
      · exact ih h.2 hw

lemma Ok.run2 {ws : List (List ℕ × List ℕ)} {cs : List Cert} (h : run2 l m ws cs = true)
    {w : List ℕ × List ℕ} (hw : w ∈ ws) (h1 : ev a b c w.1 = 1) (h2 : ev a b c w.2 = 1) : False := by
  induction ws generalizing cs with
  | nil => simp at hw
  | cons v ws ih =>
    cases cs with
    | nil => simp [OrderSix.run2] at h
    | cons C cs =>
      rw [OrderSix.run2, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · refine O.check (fun v hv => ?_) h.1
        rw [List.mem_cons, List.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      · exact ih h.2 hw

end group

end OrderSix
