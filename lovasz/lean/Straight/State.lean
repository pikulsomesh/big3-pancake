import Straight.Hex
import Mathlib.Tactic.LinearCombination

/-! States of the free hexagons, and the two lemmas about the number of circles
(`STRAIGHT.md`, section 2). -/

open Finset

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E : Type*} [Fintype E] [DecidableEq E] (Y : Sys E)

open Classical in
/-- The pairing of a state: `0` takes `α`, `1` takes `β`, `2` keeps the diagonals. -/
noncomputable def pair (st : E → Fin 3) (x : E) : E :=
  if Y.Fr x ∧ st x = 0 then Y.α x else if Y.Fr x ∧ st x = 1 then Y.β x else Y.b x

/-- A state is constant on every free hexagon. -/
def Inv (st : E → Fin 3) : Prop := ∀ x, Y.Fr x → st (Y.α x) = st x ∧ st (Y.β x) = st x

variable {Y} {st : E → Fin 3}

lemma pair_zero {x : E} (h : Y.Fr x) (h0 : st x = 0) : Y.pair st x = Y.α x := by
  simp [pair, h, h0]

lemma pair_one {x : E} (h : Y.Fr x) (h0 : st x = 1) : Y.pair st x = Y.β x := by
  simp [pair, h, h0]

lemma pair_two {x : E} (h0 : st x = 2) : Y.pair st x = Y.b x := by
  simp [pair, h0]

lemma pair_out {x : E} (h : ¬ Y.Fr x) : Y.pair st x = Y.b x := by
  simp [pair, h]

lemma fin3 (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by revert z; decide

lemma Inv.b (hs : Y.Inv st) {x : E} (h : Y.Fr x) : st (Y.b x) = st x := by
  rw [Y.b_eq _ h, (hs _ (Y.Frβ _ (Y.Frα _ h))).1, (hs _ (Y.Frα _ h)).2, (hs _ h).1]

lemma Inv.hex (hs : Y.Inv st) {t x : E} (h : Y.Fr t) (hx : x ∈ Y.hex t) : st x = st t := by
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (hs _ h).1
  · exact (hs _ h).2
  · rw [(hs _ (Y.Frβ _ h)).1, (hs _ h).2]
  · rw [(hs _ (Y.Frα _ h)).2, (hs _ h).1]
  · exact hs.b h

lemma pair_pair (hs : Y.Inv st) (x : E) : Y.pair st (Y.pair st x) = x := by
  by_cases h : Y.Fr x
  · rcases fin3 (st x) with h0 | h0 | h0
    · rw [pair_zero h h0, pair_zero (Y.Frα _ h) ((hs _ h).1.trans h0), Y.αα _ h]
    · rw [pair_one h h0, pair_one (Y.Frβ _ h) ((hs _ h).2.trans h0), Y.ββ _ h]
    · rw [pair_two h0, pair_two ((hs.b h).trans h0), Y.bb]
  · rw [pair_out h, pair_out (Y.not_Frb h), Y.bb]

lemma pair_ne (x : E) : Y.pair st x ≠ x := by
  by_cases h : Y.Fr x
  · rcases fin3 (st x) with h0 | h0 | h0
    · rw [pair_zero h h0]; exact Y.α_ne _ h
    · rw [pair_one h h0]; exact Y.β_ne _ h
    · rw [pair_two h0]; exact Y.b_ne _
  · rw [pair_out h]; exact Y.b_ne _

/-- A test function: `d` is constant on links, and on the pairs of `b` up to the change `c` of a
colouring `χ` that alternates on links, on `b` and on the free hexagons. -/
def Test (Y : Sys E) (χ : E → ZMod 2) (c : ZMod 2) (d : E → ZMod 2) : Prop :=
  (∀ x, d (Y.τ x) + c * χ (Y.τ x) = d x + c * χ x + c) ∧
  (∀ x, d (Y.b x) + c * χ (Y.b x) = d x + c * χ x + c) ∧
  ∀ x, Y.Fr x → c * χ (Y.α x) = c * χ x + c ∧ c * χ (Y.β x) = c * χ x + c

lemma Test.b_eq {χ : E → ZMod 2} {c : ZMod 2} {d : E → ZMod 2} (h : Y.Test χ c d) {x : E}
    (hx : Y.Fr x) : d (Y.b x) = d x := by
  have h1 := h.2.1 x
  have h2 : c * χ (Y.b x) = c * χ x + c := by
    have h3 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
    rw [Y.b_eq _ hx, (h.2.2 _ (Y.Frβ _ (Y.Frα _ hx))).1, (h.2.2 _ (Y.Frα _ hx)).2,
      (h.2.2 _ hx).1]
    linear_combination h3 c
  rw [h2] at h1
  linear_combination h1

open Classical in
/-- The linear relation that a function, constant on links and on the pairs of a state, gives
against every test function `d`. -/
lemma relation (hs : Y.Inv st) {f : E → ZMod 2} (hτ : ∀ x, f (Y.τ x) = f x)
    (hp : ∀ x, f (Y.pair st x) = f x) {χ : E → ZMod 2} {c : ZMod 2}
    {d : E → ZMod 2} (hd : Y.Test χ c d) :
    ∑ x, (if Y.Fr x ∧ st x ≠ 2 then f x * d x else 0) = 0 := by
  obtain ⟨hdτ, hdb, hχ⟩ := hd
  have h2 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
  have key := sum_eq (σ := Y.τ) (σ' := Y.pair st) Y.ττ Y.τ_ne (pair_pair hs) pair_ne hτ hp
    (g := fun x => d x + c * χ x)
    (g' := fun x => if Y.Fr x ∧ st x ≠ 2 then c * χ x else d x + c * χ x) (c := c) hdτ ?_
  · have e : ∀ x, (if Y.Fr x ∧ st x ≠ 2 then f x * d x else 0) = f x * (d x + c * χ x) +
        f x * (if Y.Fr x ∧ st x ≠ 2 then c * χ x else d x + c * χ x) := by
      intro x
      split_ifs with h
      · have := h2 (f x * (c * χ x)); linear_combination -this
      · exact (h2 _).symm
    rw [sum_congr rfl fun x _ => e x, sum_add_distrib, key]
    exact h2 _
  · intro x
    by_cases h : Y.Fr x
    · rcases fin3 (st x) with h0 | h0 | h0
      · have h1 : Y.Fr (Y.α x) ∧ st (Y.α x) ≠ 2 := ⟨Y.Frα _ h, by rw [(hs _ h).1, h0]; decide⟩
        have h1' : Y.Fr x ∧ st x ≠ 2 := ⟨h, by rw [h0]; decide⟩
        simp only [pair_zero h h0, h1, h1', and_self, ne_eq, not_false_eq_true, ite_true]
        exact (hχ x h).1
      · have h1 : Y.Fr (Y.β x) ∧ st (Y.β x) ≠ 2 := ⟨Y.Frβ _ h, by rw [(hs _ h).2, h0]; decide⟩
        have h1' : Y.Fr x ∧ st x ≠ 2 := ⟨h, by rw [h0]; decide⟩
        simp only [pair_one h h0, h1, h1', and_self, ne_eq, not_false_eq_true, ite_true]
        exact (hχ x h).2
      · have h1 : st (Y.b x) = 2 := (hs.b h).trans h0
        simp only [pair_two h0, h1, h0, ne_eq, not_true_eq_false, and_false, ite_false]
        exact hdb x
    · have h1 := Y.not_Frb h
      simp only [pair_out h, h1, h, false_and, ite_false]
      exact hdb x

/-- Every function that is constant on links and on the pairs of the state is constant off `P`. -/
def OC (Y : Sys E) (P : E → Prop) (st : E → Fin 3) : Prop :=
  ∀ f : E → ZMod 2, (∀ x, f (Y.τ x) = f x) → (∀ x, f (Y.pair st x) = f x) →
    ∀ x y, ¬ P x → ¬ P y → f x = f y

/-- Another state on one hexagon. -/
def upd (Y : Sys E) (st : E → Fin 3) (t : E) (i : Fin 3) (x : E) : Fin 3 :=
  if x ∈ Y.hex t then i else st x

lemma upd_in {t x : E} {i : Fin 3} (h : x ∈ Y.hex t) : Y.upd st t i x = i := by simp [upd, h]

lemma upd_out {t x : E} {i : Fin 3} (h : x ∉ Y.hex t) : Y.upd st t i x = st x := by simp [upd, h]

lemma hex_α_iff {t x : E} (h : Y.Fr t) (hx : Y.Fr x) : Y.α x ∈ Y.hex t ↔ x ∈ Y.hex t :=
  ⟨fun h' => by have := hex_α h h'; rwa [Y.αα _ hx] at this, hex_α h⟩

lemma hex_β_iff {t x : E} (h : Y.Fr t) (hx : Y.Fr x) : Y.β x ∈ Y.hex t ↔ x ∈ Y.hex t :=
  ⟨fun h' => by have := hex_β h h'; rwa [Y.ββ _ hx] at this, hex_β h⟩

lemma inv_upd (hs : Y.Inv st) {t : E} (h : Y.Fr t) (i : Fin 3) : Y.Inv (Y.upd st t i) := by
  intro x hx
  constructor
  · simp only [upd, hex_α_iff h hx, (hs x hx).1]
  · simp only [upd, hex_β_iff h hx, (hs x hx).2]

lemma pair_upd {t x : E} {i : Fin 3} (h : x ∉ Y.hex t) : Y.pair (Y.upd st t i) x = Y.pair st x := by
  have h1 : Y.upd st t i x = st x := upd_out h
  unfold pair; rw [h1]

lemma pair_mem {t x : E} (h : Y.Fr t) (hx : x ∉ Y.hex t) : Y.pair st x ∉ Y.hex t := by
  intro h'
  have h1 := hex_Fr h h'
  have h2 : Y.Fr x := by
    by_contra h3
    rw [pair_out h3] at h1
    exact Y.not_Frb h3 h1
  apply hx
  rcases fin3 (st x) with h0 | h0 | h0
  · rw [pair_zero h2 h0] at h'; exact (hex_α_iff h h2).1 h'
  · rw [pair_one h2 h0] at h'; exact (hex_β_iff h h2).1 h'
  · rw [pair_two h0, Y.b_eq _ h2] at h'
    exact (hex_α_iff h h2).1 ((hex_β_iff h (Y.Frα _ h2)).1 ((hex_α_iff h (Y.Frβ _ (Y.Frα _ h2))).1 h'))

/-- If one circle is left with the diagonals at a hexagon, then also with one of its two
matchings. -/
lemma replace (hs : Y.Inv st) {P : E → Prop} (hP : ∀ x, Y.Fr x → ¬ P x) {t : E} (ht : Y.Fr t)
    (h2 : st t = 2) (h : Y.OC P st) : Y.OC P (Y.upd st t 0) ∨ Y.OC P (Y.upd st t 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  unfold OC at hA hB
  push Not at hA hB
  obtain ⟨f, fτ, fp, x1, y1, hx1, hy1, hf⟩ := hA
  obtain ⟨g, gτ, gp, x2, y2, hx2, hy2, hg⟩ := hB
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  have mα := hex_α ht (Y.self_mem t)
  have mβ := hex_β ht (Y.self_mem t)
  have mαβ := hex_α ht mβ
  have mβα := hex_β ht mα
  have mb : Y.b t ∈ Y.hex t := by rw [Y.b_eq _ ht]; exact hex_α ht mβα
  -- the values of `f` and `g`
  have f1 : f (Y.α t) = f t := by
    have := fp t; rwa [pair_zero ht (upd_in (Y.self_mem t))] at this
  have f2 : f (Y.α (Y.β t)) = f (Y.β t) := by
    have := fp (Y.β t); rwa [pair_zero hβ (upd_in mβ)] at this
  have f3 : f (Y.β (Y.α t)) = f (Y.b t) := by
    have := fp (Y.b t); rwa [pair_zero (Frb ht) (upd_in mb), αb ht] at this
  have g1 : g (Y.β t) = g t := by
    have := gp t; rwa [pair_one ht (upd_in (Y.self_mem t))] at this
  have g2 : g (Y.β (Y.α t)) = g (Y.α t) := by
    have := gp (Y.α t); rwa [pair_one hα (upd_in mα)] at this
  have g3 : g (Y.α (Y.β t)) = g (Y.b t) := by
    have := gp (Y.b t); rwa [pair_one (Frb ht) (upd_in mb), βb ht] at this
  have fo : ∀ x, x ∉ Y.hex t → f (Y.pair st x) = f x := fun x hx => by
    have := fp x; rwa [pair_upd hx] at this
  have go : ∀ x, x ∉ Y.hex t → g (Y.pair st x) = g x := fun x hx => by
    have := gp x; rwa [pair_upd hx] at this
  -- a function that respects the diagonals at the hexagon is constant
  have ext : ∀ u : E → ZMod 2, (∀ x, u (Y.τ x) = u x) → (∀ x, x ∉ Y.hex t → u (Y.pair st x) = u x) →
      u (Y.b t) = u t → u (Y.α (Y.β t)) = u (Y.α t) → u (Y.β (Y.α t)) = u (Y.β t) →
      ∀ x y, ¬ P x → ¬ P y → u x = u y := by
    intro u uτ uo u1 u2 u3
    refine h u uτ fun x => ?_
    by_cases hx : x ∈ Y.hex t
    · rw [pair_two ((hs.hex ht hx).trans h2)]
      rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact u1
      · rw [bα ht]; exact u2
      · rw [bβ ht]; exact u3
      · rw [bαβ ht]; exact u2.symm
      · rw [bβα ht]; exact u3.symm
      · rw [Y.bb]; exact u1.symm
    · exact uo x hx
  -- the pairing of `f` and `g`
  have hsum : ∑ x ∈ Y.hex t, f x * g x = 0 := by
    have h3 : ∑ x, f x * g x = 0 := by
      rw [half (L := univ) (σ := Y.τ) (c := 0) (fun x _ => mem_univ _) (fun x _ => Y.ττ x)
        (fun x _ => Y.τ_ne x) fun x _ => by rw [fτ, gτ, add_zero], zero_mul]
    have h4 : ∑ x ∈ univ \ Y.hex t, f x * g x = 0 := by
      rw [half (L := univ \ Y.hex t) (σ := Y.pair st) (c := 0) (fun x hx => ?_)
        (fun x _ => pair_pair hs x) (fun x _ => pair_ne x) fun x hx => ?_, zero_mul]
      · rw [mem_sdiff] at hx ⊢; exact ⟨mem_univ _, pair_mem ht hx.2⟩
      · rw [mem_sdiff] at hx; rw [fo x hx.2, go x hx.2, add_zero]
    rwa [← sum_sdiff (subset_univ (Y.hex t)), h4, zero_add] at h3
  rw [sum_hex ht, f1, f2, f3, g1, g2, g3] at hsum
  have hP' : ∀ {x}, x ∈ Y.hex t → ¬ P x := fun hx => hP _ (hex_Fr ht hx)
  -- `f` or `g` constant at the hexagon is impossible
  have hf' : ¬ (f (Y.b t) = f t ∧ f (Y.β t) = f t) := fun ⟨e1, e2⟩ =>
    hf (ext f fτ fo e1 (by rw [f1, f2, e2]) (by rw [f3, e1, e2]) x1 y1 hx1 hy1)
  have hg' : ¬ (g (Y.α t) = g t ∧ g (Y.b t) = g t) := fun ⟨e1, e2⟩ =>
    hg (ext g gτ go e2 (by rw [g3, e1, e2]) (by rw [g1, g2, e1]) x2 y2 hx2 hy2)
  have hdec : ∀ p0 p1 p2 q0 q1 q2 : ZMod 2,
      p0 * q0 + (p0 * q1 + (p2 * q0 + (p2 * q2 + (p1 * q1 + p1 * q2)))) = 0 →
      ¬ (p1 = p0 ∧ p2 = p0) → ¬ (q1 = q0 ∧ q2 = q0) →
      p1 + q2 = p0 + q0 ∧ p2 + q2 = p0 + q1 ∧ p1 + q1 = p2 + q0 ∧
        ¬ (p0 + q0 = p0 + q1 ∧ p0 + q0 = p2 + q0) := by decide
  obtain ⟨k1, k2, k3, k4⟩ := hdec _ _ _ _ _ _ hsum hf' hg'
  have key := ext (fun x => f x + g x) (fun x => by simp only [fτ, gτ])
    (fun x hx => by simp only [fo x hx, go x hx]) (by simpa using k1)
    (by simp only [f1, f2, g3]; exact k2) (by simp only [f3, g1, g2]; exact k3)
  apply k4
  have h5 := key t (Y.α t) (hP' (Y.self_mem t)) (hP' mα)
  have h6 := key t (Y.β t) (hP' (Y.self_mem t)) (hP' mβ)
  simp only [f1, g1] at h5 h6
  exact ⟨h5, h6⟩

/-- All diagonals can be replaced by matchings of the free hexagons. -/
theorem exists_state {P : E → Prop} (hP : ∀ x, Y.Fr x → ¬ P x) (hs : Y.Inv st) (h : Y.OC P st) :
    ∃ st', Y.Inv st' ∧ Y.OC P st' ∧ ∀ x, Y.Fr x → st' x ≠ 2 := by
  classical
  induction hn : (univ.filter fun x => Y.Fr x ∧ st x = 2).card using Nat.strong_induction_on
    generalizing st with
  | _ n ih =>
  by_cases h0 : ∃ t, Y.Fr t ∧ st t = 2
  · obtain ⟨t, ht, h2⟩ := h0
    have key : ∀ i : Fin 3, i ≠ 2 → Y.OC P (Y.upd st t i) →
        ∃ st', Y.Inv st' ∧ Y.OC P st' ∧ ∀ x, Y.Fr x → st' x ≠ 2 := fun i hi hO => by
      refine ih _ ?_ (inv_upd hs ht i) hO rfl
      rw [← hn]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩)
      · obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨mem_univ _, h3, ?_⟩
        by_cases hx' : x ∈ Y.hex t
        · rw [upd_in hx'] at h4; exact absurd h4 hi
        · rwa [upd_out hx'] at h4
      · have h3 : t ∈ univ.filter fun x => Y.Fr x ∧ st x = 2 :=
          mem_filter.2 ⟨mem_univ _, ht, h2⟩
        rw [← he] at h3
        have h4 := (mem_filter.1 h3).2.2
        rw [upd_in (Y.self_mem t)] at h4
        exact hi h4
    rcases replace hs hP ht h2 h with h3 | h3
    · exact key 0 (by decide) h3
    · exact key 1 (by decide) h3
  · push Not at h0
    exact ⟨st, hs, h, h0⟩

/-! ### Independent hexagons -/

/-- From a set of hexagons, given by one vertex each, one vertex for every hexagon. -/
lemma exists_reps (S : Finset E) (hS : ∀ t ∈ S, Y.Fr t) : ∃ R ⊆ S,
    (∀ t ∈ S, ∃ r ∈ R, t ∈ Y.hex r) ∧ ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → Disjoint (Y.hex r) (Y.hex r') := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | insert t S ht ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih fun t ht => hS t (mem_insert_of_mem ht)
    by_cases h : ∃ r ∈ R, t ∈ Y.hex r
    · refine ⟨R, h1.trans (subset_insert _ _), fun t' ht' => ?_, h3⟩
      rcases mem_insert.1 ht' with rfl | ht'
      · exact h
      · exact h2 t' ht'
    · push Not at h
      have hd : ∀ r ∈ R, Disjoint (Y.hex t) (Y.hex r) := fun r hr => by
        refine disjoint_left.2 fun x hx hx' => h r hr ?_
        have hrF := hS r (mem_insert_of_mem (h1 hr))
        rw [← hex_eq hrF hx', hex_eq (hS t (mem_insert_self _ _)) hx]
        exact Y.self_mem t
      refine ⟨insert t R, insert_subset_insert _ h1, fun t' ht' => ?_, fun r hr r' hr' hne => ?_⟩
      · rcases mem_insert.1 ht' with rfl | ht'
        · exact ⟨t', mem_insert_self _ _, Y.self_mem _⟩
        · obtain ⟨r, hr, h4⟩ := h2 t' ht'
          exact ⟨r, mem_insert_of_mem hr, h4⟩
      · rcases mem_insert.1 hr with rfl | hr1 <;> rcases mem_insert.1 hr' with rfl | hr1'
        · exact absurd rfl hne
        · exact hd _ hr1'
        · exact (hd _ hr1).symm
        · exact h3 _ hr1 _ hr1' hne

/-- The state that takes `α` on the hexagons of `S` and the diagonals elsewhere. -/
def on (Y : Sys E) (S : Finset E) (x : E) : Fin 3 := if x ∈ S.biUnion Y.hex then 0 else 2

lemma on_eq {S : Finset E} {x : E} : Y.on S x ≠ 2 ↔ x ∈ S.biUnion Y.hex := by
  unfold on; split_ifs with h <;> simp [h]

lemma inv_on {S : Finset E} (hS : ∀ t ∈ S, Y.Fr t) : Y.Inv (Y.on S) := by
  intro x hx
  have h1 : Y.α x ∈ S.biUnion Y.hex ↔ x ∈ S.biUnion Y.hex := by
    simp only [mem_biUnion]
    exact exists_congr fun t => and_congr_right fun ht => hex_α_iff (hS t ht) hx
  have h2 : Y.β x ∈ S.biUnion Y.hex ↔ x ∈ S.biUnion Y.hex := by
    simp only [mem_biUnion]
    exact exists_congr fun t => and_congr_right fun ht => hex_β_iff (hS t ht) hx
  simp only [on, h1, h2, and_self]

/-- The hexagons of `R` are independent: no linear relation holds against all test functions. -/
def Indep (Y : Sys E) (χ : E → ZMod 2) (R : Finset E) : Prop :=
  ∀ J J' : E → ZMod 2, (∀ c d, Y.Test χ c d →
    ∑ t ∈ R, (J t * (d t + d (Y.α t)) + J' t * (d t + d (Y.β t))) = 0) → ∀ t ∈ R, J t = 0 ∧ J' t = 0

/-- **Lemma 1.** With `α` on independent hexagons and diagonals elsewhere, a function that is
constant on links and on the pairs of the state is constant on the pairs of `b` and on each of the
chosen hexagons. -/
theorem flat {χ : E → ZMod 2} {R : Finset E} (hR : ∀ t ∈ R, Y.Fr t)
    (hd : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → Disjoint (Y.hex r) (Y.hex r')) (hind : Y.Indep χ R)
    {f : E → ZMod 2} (hτ : ∀ x, f (Y.τ x) = f x) (hp : ∀ x, f (Y.pair (Y.on R) x) = f x) :
    (∀ x, f (Y.b x) = f x) ∧ ∀ t ∈ R, ∀ x ∈ Y.hex t, f x = f t := by
  classical
  have h2 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
  have hin : ∀ {x}, x ∈ R.biUnion Y.hex → f (Y.α x) = f x := fun {x} hx => by
    have h1 := hp x
    obtain ⟨t, ht, hxt⟩ := mem_biUnion.1 hx
    rwa [pair_zero (hex_Fr (hR t ht) hxt) (by simp [on, hx])] at h1
  have hmem : ∀ {t x}, t ∈ R → x ∈ Y.hex t → x ∈ R.biUnion Y.hex := fun ht hx =>
    mem_biUnion.2 ⟨_, ht, hx⟩
  -- the values at a chosen hexagon
  have hv : ∀ t ∈ R, f (Y.α t) = f t ∧ f (Y.α (Y.β t)) = f (Y.β t) ∧
      f (Y.β (Y.α t)) = f (Y.b t) := by
    intro t ht
    have hF := hR t ht
    have mβ := hex_β hF (Y.self_mem t)
    have mb : Y.b t ∈ Y.hex t := by rw [Y.mem_hex]; simp
    refine ⟨hin (hmem ht (Y.self_mem t)), hin (hmem ht mβ), ?_⟩
    rw [← αb hF]; exact hin (hmem ht mb)
  have hJ := hind (fun t => f (Y.α t) + f (Y.α (Y.β t))) (fun t => f (Y.β t) + f (Y.β (Y.α t)))
    fun c d hcd => by
      have h3 := Y.relation (inv_on hR) hτ hp hcd
      have h4 : ∀ x, (if Y.Fr x ∧ Y.on R x ≠ 2 then f x * d x else 0) =
          if x ∈ R.biUnion Y.hex then f x * d x else 0 := fun x => by
        have h5 : (Y.Fr x ∧ Y.on R x ≠ 2) ↔ x ∈ R.biUnion Y.hex := by
          rw [on_eq]
          refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
          obtain ⟨t, ht, hx⟩ := mem_biUnion.1 h
          exact hex_Fr (hR t ht) hx
        simp only [h5]
      rw [sum_congr rfl fun x _ => h4 x, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_biUnion fun r hr r' hr' hne => hd r hr r' hr' hne] at h3
      rw [← h3]
      refine sum_congr rfl fun t ht => ?_
      have hF := hR t ht
      obtain ⟨e1, e2, e3⟩ := hv t ht
      have d1 := hcd.b_eq hF
      have d2 := hcd.b_eq (Y.Frα _ hF)
      have d3 := hcd.b_eq (Y.Frβ _ hF)
      rw [bα hF] at d2
      rw [bβ hF] at d3
      rw [sum_hex hF, d1, d2, d3, e1, e2, e3]
      linear_combination h2 (f (Y.β t) * d t)
  have hc : ∀ t ∈ R, f (Y.β t) = f t ∧ f (Y.b t) = f t := by
    intro t ht
    obtain ⟨e1, e2, e3⟩ := hv t ht
    obtain ⟨k1, k2⟩ := hJ t ht
    simp only [e1, e2, e3] at k1 k2
    have k3 : f (Y.β t) = f t := by linear_combination k1 - h2 (f t)
    exact ⟨k3, by linear_combination k2 - h2 (f (Y.β t)) + k3⟩
  have hall : ∀ t ∈ R, ∀ x ∈ Y.hex t, f x = f t := by
    intro t ht x hx
    obtain ⟨e1, e2, e3⟩ := hv t ht
    obtain ⟨k1, k2⟩ := hc t ht
    rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact e1
    · exact k1
    · rw [e2, k1]
    · rw [e3, k2]
    · exact k2
  refine ⟨fun x => ?_, hall⟩
  by_cases hx : x ∈ R.biUnion Y.hex
  · obtain ⟨t, ht, hxt⟩ := mem_biUnion.1 hx
    have hF := hR t ht
    have hxb : Y.b x ∈ Y.hex t := by
      rw [Y.b_eq _ (hex_Fr hF hxt)]; exact hex_α hF (hex_β hF (hex_α hF hxt))
    rw [hall t ht _ hxb, hall t ht _ hxt]
  · have h1 := hp x
    rwa [pair_two (by simp [on, hx])] at h1

/-- Independent hexagons that connect the circles of `b` leave one circle. -/
theorem oc_on {χ : E → ZMod 2} {R : Finset E} (hR : ∀ t ∈ R, Y.Fr t)
    (hd : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → Disjoint (Y.hex r) (Y.hex r')) (hind : Y.Indep χ R)
    {P : E → Prop} (hcon : ∀ f : E → ZMod 2, (∀ x, f (Y.τ x) = f x) → (∀ x, f (Y.b x) = f x) →
      (∀ t ∈ R, f (Y.α t) = f t ∧ f (Y.β t) = f t) → ∀ x y, ¬ P x → ¬ P y → f x = f y) :
    Y.OC P (Y.on R) := by
  intro f hτ hp
  obtain ⟨h1, h2⟩ := flat hR hd hind hτ hp
  exact hcon f hτ h1 fun t ht => ⟨h2 t ht _ (hex_α (hR t ht) (Y.self_mem t)),
    h2 t ht _ (hex_β (hR t ht) (Y.self_mem t))⟩

end Sys

end Straight
