import HexWords.Visits
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units

/-! Hamilton cycles that run through the hexagons `g⟨a, b⟩` one after another. -/

namespace HexWords

open Subgroup

variable {G : Type*} [Group G]

/-- One step in the group `A`: `(ac)²` for `true`, `(bc)²` for `false`. -/
def step (a b c : G) (t : Bool) : G := if t then (a * c) ^ 2 else (b * c) ^ 2

/-- Run through all six vertices of a hexagon, ending at `a` (or `b`), and leave it along `c`. -/
def half (a b c : G) (t : Bool) : List G := if t then [b, a, b, a, b, c] else [a, b, a, b, a, c]

/-- The word for one step: two hexagons. -/
def block (a b c : G) (t : Bool) : List G := half a b c t ++ half a b c t

section
variable {a b c : G}

lemma braid (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) : b * a * b = a * b * a := by
  have h : (b * a * b) * (a * b * a) = 1 := by
    have e : (b * a * b) * (a * b * a) = a⁻¹ * (a * b) ^ 3 * a := by
      simp [pow_succ, mul_assoc]
    rw [e, h3]; group
  have h' : (a * b * a) * (a * b * a) = 1 := by
    calc (a * b * a) * (a * b * a) = a * b * (a * a) * b * a := by group
      _ = a * (b * b) * a := by rw [ha]; group
      _ = 1 := by rw [hb, mul_one, ha]
  exact mul_right_cancel (h.trans h'.symm)

lemma braid4 (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) : b * a * b * a = a * b := by
  rw [braid ha hb h3, mul_assoc _ a a, ha, mul_one]

lemma braid5 (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) : b * a * b * a * b = a := by
  rw [braid4 ha hb h3, mul_assoc, hb, mul_one]

lemma flip3 (h3 : (a * b) ^ 3 = 1) : (b * a) ^ 3 = 1 := by
  have e : (b * a) ^ 3 = a⁻¹ * (a * b) ^ 3 * a := by simp [pow_succ, mul_assoc]
  rw [e, h3]; group

lemma half_prod (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) (t : Bool) :
    (half a b c t).prod = (if t then a else b) * c := by
  cases t
  · have := braid5 hb ha (flip3 h3)
    calc (half a b c false).prod = (a * b * a * b * a) * c := by simp [half, mul_assoc]
      _ = _ := by rw [this]; simp
  · have := braid5 ha hb h3
    calc (half a b c true).prod = (b * a * b * a * b) * c := by simp [half, mul_assoc]
      _ = _ := by rw [this]; simp

lemma block_prod (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) (t : Bool) :
    (block a b c t).prod = step a b c t := by
  rw [block, List.prod_append, half_prod ha hb h3]
  cases t <;> simp [step, pow_two]

lemma mem_six (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) {s : G}
    (hs : s ∈ closure {a, b}) :
    s = 1 ∨ s = a ∨ s = b ∨ s = a * b ∨ s = b * a ∨ s = a * b * a := by
  have h := braid ha hb h3
  have ra : ∀ s : G, (s = 1 ∨ s = a ∨ s = b ∨ s = a * b ∨ s = b * a ∨ s = a * b * a) →
      (s * a = 1 ∨ s * a = a ∨ s * a = b ∨ s * a = a * b ∨ s * a = b * a ∨ s * a = a * b * a) := by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [mul_assoc, ha]
  have rb : ∀ s : G, (s = 1 ∨ s = a ∨ s = b ∨ s = a * b ∨ s = b * a ∨ s = a * b * a) →
      (s * b = 1 ∨ s * b = a ∨ s * b = b ∨ s * b = a * b ∨ s * b = b * a ∨ s * b = a * b * a) := by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp [hb]
    · simp [mul_assoc, hb]
    · simp [h]
    · rw [← h, mul_assoc, hb]; simp
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  induction hs using closure_induction_right with
  | one => simp
  | mul_right x hx y hy ih =>
    rcases hy with rfl | rfl
    · exact ra _ ih
    · exact rb _ ih
  | mul_inv_cancel x hx y hy ih =>
    rcases hy with rfl | rfl
    · rw [ia]; exact ra _ ih
    · rw [ib]; exact rb _ ih

lemma half_covers (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) (t : Bool) (u : G)
    {s : G} (hs : s ∈ closure {a, b}) : u * s ∈ visits u (half a b c t) := by
  have e1 := braid ha hb h3
  have e2 := braid4 ha hb h3
  have e3 := braid5 ha hb h3
  have e4 := braid4 hb ha (flip3 h3)
  have e5 := braid5 hb ha (flip3 h3)
  rw [mem_visits]
  have n : (half a b c t).length = 6 := by cases t <;> rfl
  rw [n]
  rcases mem_six ha hb h3 hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases t
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨1, by omega, by simp [half]⟩
  · exact ⟨5, by omega, by simp [half, ← mul_assoc]; simpa [mul_assoc] using e3.symm⟩
  · exact ⟨5, by omega, by simp [half, ← mul_assoc]; simpa [mul_assoc] using e5.symm⟩
  · exact ⟨1, by omega, by simp [half]⟩
  · exact ⟨2, by omega, by simp [half]⟩
  · exact ⟨4, by omega, by simp [half, ← mul_assoc]; simpa [mul_assoc] using e2.symm⟩
  · exact ⟨4, by omega, by simp [half, ← mul_assoc]; simpa [mul_assoc] using e4.symm⟩
  · exact ⟨2, by omega, by simp [half]⟩
  · exact ⟨3, by omega, by simp [half, mul_assoc]⟩
  · exact ⟨3, by omega, by simp [half, ← mul_assoc]; simpa [mul_assoc] using e1.symm⟩

lemma block_first (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) (t : Bool) (u : G)
    {s : G} (hs : s ∈ closure {a, b}) : u * s ∈ visits u (block a b c t) := by
  rw [block, visits_append]; exact Or.inl (half_covers ha hb h3 t u hs)

lemma block_second (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (h3 : (a * b) ^ 3 = 1)
    (t : Bool) (u : G) {s : G} (hs : s ∈ closure {a, b}) :
    u * step a b c t * c * s ∈ visits u (block a b c t) := by
  rw [block, visits_append]; right
  rw [half_prod ha hb h3]
  have key : u * step a b c t * c * s =
      u * ((if t then a else b) * c) * ((if t then a else b) * s) := by
    cases t
    · simp only [step, pow_two, Bool.false_eq_true, ite_false]
      calc u * (b * c * (b * c)) * c * s = u * (b * c) * (b * (c * c) * s) := by group
        _ = _ := by rw [hc, mul_one]
    · simp only [step, pow_two, ite_true]
      calc u * (a * c * (a * c)) * c * s = u * (a * c) * (a * (c * c) * s) := by group
        _ = _ := by rw [hc, mul_one]
  rw [key]
  refine half_covers ha hb h3 t _ (mul_mem ?_ hs)
  cases t
  · exact subset_closure (by simp)
  · exact subset_closure (by simp)

lemma covers_first (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) (T : List Bool)
    {v u : G} (hu : u ∈ visits v (T.map (step a b c))) {s : G} (hs : s ∈ closure {a, b}) :
    u * s ∈ visits v (T.flatMap (block a b c)) := by
  induction T generalizing v with
  | nil => simp at hu
  | cons t T ih =>
    rw [List.flatMap_cons, visits_append, block_prod ha hb h3]
    rcases hu with rfl | hu
    · exact Or.inl (block_first ha hb h3 t _ hs)
    · exact Or.inr (ih hu)

lemma covers_second (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (h3 : (a * b) ^ 3 = 1)
    (T : List Bool) {v u : G} (hT : T ≠ [])
    (hu : (u ∈ visits v (T.map (step a b c)) ∧ u ≠ v) ∨ u = v * (T.map (step a b c)).prod)
    {s : G} (hs : s ∈ closure {a, b}) :
    u * c * s ∈ visits v (T.flatMap (block a b c)) := by
  induction T generalizing v with
  | nil => exact absurd rfl hT
  | cons t T ih =>
    rw [List.flatMap_cons, visits_append, block_prod ha hb h3]
    by_cases h : u = v * step a b c t
    · subst h; exact Or.inl (block_second ha hb hc h3 t v hs)
    right
    have hT' : T ≠ [] := by
      rintro rfl
      rcases hu with ⟨h1 | h1, h2⟩ | h1
      · exact h2 h1
      · simp at h1
      · exact h (by simpa using h1)
    refine ih hT' ?_
    rcases hu with ⟨h1 | h1, h2⟩ | h1
    · exact absurd h1 h2
    · exact Or.inl ⟨h1, h⟩
    · right; rw [h1]; simp [mul_assoc]

omit [Group G] in
lemma block_length (T : List Bool) : (T.flatMap (block a b c)).length = 12 * T.length := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    have : (block a b c t).length = 12 := by cases t <;> rfl
    simp [this]; ring

lemma flat_prod (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) (T : List Bool) :
    (T.flatMap (block a b c)).prod = (T.map (step a b c)).prod := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.flatMap_cons, List.prod_append, ih, block_prod ha hb h3]; simp

/-- `c s c s⁻¹` lies in a normal subgroup that contains `(ac)²` and `(bc)²`. -/
lemma comm_mem (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (N : Subgroup G) [N.Normal]
    (hx : (a * c) ^ 2 ∈ N) (hy : (b * c) ^ 2 ∈ N) {s : G} (hs : s ∈ closure {a, b}) :
    c * s * c * s⁻¹ ∈ N := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  induction hs using closure_induction with
  | mem x h =>
    rcases h with rfl | rfl
    · have e : c * x * c * x⁻¹ = ((x * c) ^ 2)⁻¹ := by
        simp [pow_two, mul_inv_rev, ia, ic, mul_assoc]
      rw [e]; exact inv_mem hx
    · have e : c * x * c * x⁻¹ = ((x * c) ^ 2)⁻¹ := by
        simp [pow_two, mul_inv_rev, ib, ic, mul_assoc]
      rw [e]; exact inv_mem hy
  | one => simp [hc]
  | mul x y _ _ h1 h2 =>
    have e : c * (x * y) * c * (x * y)⁻¹
        = (c * x * c * x⁻¹) * (x * (c⁻¹ * y * c * y⁻¹) * x⁻¹) := by group
    rw [e, ic]
    exact mul_mem h1 (Normal.conj_mem inferInstance _ h2 _)
  | inv x _ h =>
    have e : c * x⁻¹ * c * x⁻¹⁻¹ = (x⁻¹ * (c * x * c * x⁻¹) * x⁻¹⁻¹)⁻¹ := by
      simp [mul_inv_rev, ic, mul_assoc]
    rw [e]
    exact inv_mem (Normal.conj_mem inferInstance _ h _)

/-- Every element lies in a hexagon through `A` or through `Ac`. -/
lemma decompose (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hgen : closure {a, b, c} = ⊤) (N : Subgroup G) [N.Normal]
    (hx : (a * c) ^ 2 ∈ N) (hy : (b * c) ^ 2 ∈ N) (g : G) :
    ∃ u ∈ N, ∃ s ∈ closure {a, b}, g = u * s ∨ g = u * c * s := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc
  have R : ∀ g y : G, y ∈ ({a, b, c} : Set G) →
      (∃ u ∈ N, ∃ s ∈ closure {a, b}, g = u * s ∨ g = u * c * s) →
      ∃ u ∈ N, ∃ s ∈ closure {a, b}, g * y = u * s ∨ g * y = u * c * s := by
    rintro g y hy' ⟨u, hu, s, hs, h⟩
    by_cases hyc : y = c
    · subst hyc
      have hm := comm_mem ha hb hc N hx hy hs
      rcases h with rfl | rfl
      · refine ⟨u * (y⁻¹ * (y * s * y * s⁻¹) * y⁻¹⁻¹),
          mul_mem hu (Normal.conj_mem inferInstance _ hm _), s, hs, Or.inr ?_⟩
        rw [inv_inv]
        calc u * s * y = u * s * y * s⁻¹ * (y * y) * s * 1 := by rw [hc]; group
          _ = u * s * y * s⁻¹ * (y * y) * s := by rw [mul_one]
          _ = _ := by group
      · refine ⟨u * (y * s * y * s⁻¹), mul_mem hu hm, s, hs, Or.inl ?_⟩
        group
    · have hy2 : y ∈ closure ({a, b} : Set G) := by
        rcases hy' with rfl | rfl | h'
        · exact subset_closure (by simp)
        · exact subset_closure (by simp)
        · exact absurd h' hyc
      refine ⟨u, hu, s * y, mul_mem hs hy2, ?_⟩
      rcases h with rfl | rfl
      · left; group
      · right; group
  have hg : g ∈ closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  induction hg using closure_induction_right with
  | one => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  | mul_right x _ y hy' ih => exact R _ _ hy' ih
  | mul_inv_cancel x _ y hy' ih =>
    have : y⁻¹ = y := by rcases hy' with rfl | rfl | rfl <;> assumption
    rw [this]; exact R _ _ hy' ih

end

/-- **Lifting a directed cycle.** Let `N` be a normal subgroup with `12 |N| = |G|`, and let
`T` be a closed sequence of the steps `(ac)²` and `(bc)²` of length `|N|` that visits all of `N`.
Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_of_steps [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hgen : closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (N : Subgroup G) [N.Normal] (hx : (a * c) ^ 2 ∈ N) (hy : (b * c) ^ 2 ∈ N)
    (T : List Bool) (hT : 12 * T.length = Fintype.card G)
    (hprod : (T.map (step a b c)).prod = 1)
    (hall : ∀ u ∈ N, u ∈ visits 1 (T.map (step a b c))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ {x : G}, orderOf x = 2 → x * x = 1 := fun {x} h => by
    rw [← pow_two, ← h, pow_orderOf_eq_one]
  have ne : ∀ {x : G}, orderOf x = 2 → (1 : G) ≠ x := fun {x} h e => by
    rw [← e, orderOf_one] at h; omega
  have ha' := sq ha
  have hb' := sq hb
  have hc' := sq hc
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hT0 : T ≠ [] := by rintro rfl; simp at hT; omega
  refine ham_of_word _ (by simp [ne ha, ne hb, ne hc]) (T.flatMap (block a b c)) ?_
    (by rw [block_length, hT]) (by omega) (by rw [flat_prod ha' hb' h3, hprod]) ?_
  · intro s hs
    obtain ⟨t, _, ht⟩ := List.mem_flatMap.1 hs
    cases t <;> simp [block, half] at ht ⊢ <;> tauto
  · intro g
    obtain ⟨u, hu, s, hs, rfl | rfl⟩ := decompose ha' hb' hc' hgen N hx hy g
    · exact covers_first ha' hb' h3 T (hall u hu) hs
    · refine covers_second ha' hb' hc' h3 T hT0 ?_ hs
      by_cases h : u = 1
      · right; rw [h, hprod, mul_one]
      · exact Or.inl ⟨hall u hu, h⟩

/-- **Theorem 1.** Put `x = (ac)²`, `y = (bc)²`, `z = x y⁻¹`. Suppose `x` and `y` commute and
generate a normal subgroup, `z ^ m = 1`, `y ^ k = z ^ e`, `|G| = 12 k m`, and `s ≤ k` with
`gcd(s + e, m) = 1`. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_of_commuting_squares [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hgen : closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hcomm : Commute ((a * c) ^ 2) ((b * c) ^ 2))
    (hN : (closure {(a * c) ^ 2, (b * c) ^ 2}).Normal)
    (k m e s : ℕ) (hz : ((a * c) ^ 2 * ((b * c) ^ 2)⁻¹) ^ m = 1)
    (hy : ((b * c) ^ 2) ^ k = ((a * c) ^ 2 * ((b * c) ^ 2)⁻¹) ^ e)
    (hcard : Fintype.card G = 12 * (k * m)) (hs : s ≤ k) (hco : Nat.Coprime (s + e) m) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set x := (a * c) ^ 2 with hxdef
  set y := (b * c) ^ 2 with hydef
  set z := x * y⁻¹ with hzdef
  have hxz : x = z * y := by simp [hzdef]
  have czy : Commute z y := (hcomm.mul_left (Commute.refl y).inv_left)
  have hpos : 0 < k * m := by have := Fintype.card_pos (α := G); omega
  have hk : 0 < k := Nat.pos_of_mul_pos_right hpos
  have hm : 0 < m := Nat.pos_of_mul_pos_left hpos
  have hstep1 : step a b c true = x := by simp [step, hxdef]
  have hstep2 : step a b c false = y := by simp [step, hydef]
  let T₀ : List Bool := List.replicate s true ++ List.replicate (k - s) false
  have hprod₀ : (T₀.map (step a b c)).prod = z ^ (s + e) := by
    simp only [T₀, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
      hstep1, hstep2]
    rw [hxz, czy.mul_pow, mul_assoc, ← pow_add, show s + (k - s) = k by omega, hy, ← pow_add]
  -- the elements met in one round
  have hround : ∀ g : G, ∀ j < k, g * (z ^ min j s * y ^ j) ∈ visits g (T₀.map (step a b c)) := by
    intro g j hj
    rw [mem_visits]
    refine ⟨j, by simp [T₀]; omega, ?_⟩
    congr 1
    simp only [T₀, List.map_append, List.map_replicate, List.take_append, List.take_replicate,
      List.prod_append, List.prod_replicate, List.length_replicate, hstep1, hstep2]
    rw [hxz, czy.mul_pow, mul_assoc, ← pow_add]
    congr 2
    omega
  have := hN
  refine hamilton_of_steps a b c ha hb hc hgen h3 (closure {x, y})
    (subset_closure (by simp [hxdef])) (subset_closure (by simp [hydef]))
    (List.replicate m T₀).flatten ?_ ?_ ?_
  · rw [hcard]; simp [T₀]
    rw [show s + (k - s) = k by omega, mul_comm]
  · rw [List.map_flatten, List.map_replicate, List.prod_flatten, List.map_replicate,
      List.prod_replicate, hprod₀, ← pow_mul, mul_comm, pow_mul, hz, one_pow]
  · intro u hu
    rw [List.map_flatten, List.map_replicate]
    obtain ⟨p, q, rfl⟩ : ∃ p q : ℤ, u = z ^ p * y ^ q := by
      have hzy : ∀ p q : ℤ, Commute (z ^ p) (y ^ q) := fun p q => czy.zpow_zpow p q
      induction hu using closure_induction with
      | mem w h =>
        rcases h with rfl | rfl
        · exact ⟨1, 1, by simpa using hxz⟩
        · exact ⟨0, 1, by simp⟩
      | one => exact ⟨0, 0, by simp⟩
      | mul u v _ _ h1 h2 =>
        obtain ⟨p, q, rfl⟩ := h1
        obtain ⟨p', q', rfl⟩ := h2
        refine ⟨p + p', q + q', ?_⟩
        rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (y ^ q), ← (hzy p' q).eq]
        group
      | inv u _ h1 =>
        obtain ⟨p, q, rfl⟩ := h1
        refine ⟨-p, -q, ?_⟩
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, (hzy (-p) (-q)).eq]
    -- reduce the exponent of `y` below `k`
    obtain ⟨j, hj, i, hi⟩ : ∃ j < k, ∃ i : ℤ, z ^ p * y ^ q = z ^ i * y ^ j := by
      have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
      refine ⟨(q % k).toNat, ?_, p + e * (q / k), ?_⟩
      · have := Int.emod_lt_of_pos q (by exact_mod_cast hk : (0 : ℤ) < k)
        have := Int.emod_nonneg q hk'
        omega
      · have h0 : (((q % k).toNat : ℕ) : ℤ) = q % k := Int.toNat_of_nonneg (Int.emod_nonneg q hk')
        have h1 : y ^ q = y ^ ((k : ℤ) * (q / k)) * y ^ (q % k) := by
          rw [← zpow_add, Int.mul_ediv_add_emod]
        rw [h1, zpow_mul, zpow_natCast, hy, ← zpow_natCast z e, ← zpow_mul, ← mul_assoc,
          ← zpow_add, ← zpow_natCast y, h0]
    rw [hi]
    -- choose the round
    obtain ⟨r, hr, hr'⟩ : ∃ r < m, z ^ ((s + e) * r) * z ^ min j s = z ^ i := by
      haveI : NeZero m := ⟨hm.ne'⟩
      let v := ZMod.unitOfCoprime (s + e) hco
      let r : ZMod m := (v⁻¹ : (ZMod m)ˣ) * ((i : ZMod m) - (min j s : ℕ))
      refine ⟨r.val, ZMod.val_lt r, ?_⟩
      rw [← pow_add, ← zpow_natCast]
      have hmod : ((((s + e) * r.val + min j s : ℕ) : ℤ) : ZMod m) = (i : ZMod m) := by
        have hv : ((s + e : ℕ) : ZMod m) = (v : ZMod m) := (ZMod.coe_unitOfCoprime _ hco).symm
        rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, hv, ZMod.natCast_zmod_val]
        simp [r]
      obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hmod
      have : i = ((s + e) * r.val + min j s : ℕ) + m * t := by linarith
      rw [this, zpow_add, zpow_mul, zpow_natCast z m, hz, one_zpow, mul_one]
    refine visits_replicate hr ?_
    have := hround (1 * z ^ ((s + e) * r)) j hj
    rw [hprod₀, ← pow_mul]
    convert this using 1
    rw [one_mul, ← mul_assoc, hr']

/-- **Corollary 2.** If `(ac)²` and `(bc)²` commute, have `n`-th power 1, generate a normal
subgroup, and `|G| = 12 n²`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_of_square [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hgen : closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hcomm : Commute ((a * c) ^ 2) ((b * c) ^ 2))
    (hN : (closure {(a * c) ^ 2, (b * c) ^ 2}).Normal)
    (n : ℕ) (hx : ((a * c) ^ 2) ^ n = 1) (hy : ((b * c) ^ 2) ^ n = 1)
    (hcard : Fintype.card G = 12 * n ^ 2) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.card_pos (α := G); omega
    · exact h
  refine hamilton_of_commuting_squares a b c ha hb hc hgen h3 hcomm hN n n 0 1 ?_ (by simp [hy])
    (by rw [hcard, pow_two]) hn (by simp)
  rw [hcomm.inv_right.mul_pow, hx, inv_pow, hy]; simp

end HexWords
