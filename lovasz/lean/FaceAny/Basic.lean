import Face.Count

/-! Merging any set of points (`lovasz/FACE_ALL.md`, `d ≥ 12`): an abstract system of
triples with a set `Z` of points. `Z` is not merged. It lies in one part of the normal form. A triple
is *blocked* if it has two points in `Z`. Every triple has the weight `w`, so that two points have at
most `1` in common and each point has `n`. -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V}

/-- the number of points of a triple in `A` -/
noncomputable def np (τ : T → Finset V) (A : Finset V) (t : T) : ℕ := ((τ t).filter fun x => x ∈ A).card

/-- the total weight of a function on the triples -/
noncomputable def μ (w : ℚ) (f : T → ℕ) : ℚ := w * ((∑ t, f t : ℕ) : ℚ)

/-- weight of the blocked triples at `x` -/
noncomputable def bl (τ : T → Finset V) (w : ℚ) (Z : Finset V) (x : V) : ℚ :=
  μ w fun t => if 2 ≤ nZ τ Z t ∧ x ∈ τ t then 1 else 0

/-- weight of the triples that meet both `A` and `B` -/
noncomputable def K (τ : T → Finset V) (w : ℚ) (A B : Finset V) : ℚ :=
  μ w fun t => if 0 < np τ A t ∧ 0 < np τ B t then 1 else 0

/-- `2n ≤ 3|A|`, where `2n` is the degree: the set is large enough for the cut bound -/
def Lg (n : ℚ) (A : Finset V) : Prop := 2 * n ≤ 3 * A.card

/-- The conditions of the theorem. The degree is `2n`. -/
structure Sys (τ : T → Finset V) (s : V) (w n : ℚ) (Z : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  wpos : 0 < w
  hn : 6 ≤ n
  int : ∃ d : ℕ, (d : ℚ) = 2 * n
  deg : ∀ x, w * (univ.filter fun t => x ∈ τ t).card = n
  cod : ∀ x y, x ≠ y → w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 1
  cut : ∀ A : Finset V, Lg n A → Lg n Aᶜ → 4 * n ^ 2 + 3 * n ≤ 9 * K τ w A Aᶜ
  mem : s ∈ Z
  two : 2 ≤ Z.card
  four : 4 ≤ Z.card ∨ 20 ≤ n
  hl : (Z.card : ℚ) ≤ n
  /-- the points outside `Z` stay connected -/
  conn : ∀ A : Finset V, Disjoint A Z → A.Nonempty → (∃ x, x ∉ A ∧ x ∉ Z) → 0 < K τ w A (A ∪ Z)ᶜ

/-! ### Weights -/

section
variable {f g : T → ℕ}

lemma μ_add : μ w (fun t => f t + g t) = μ w f + μ w g := by
  simp only [μ, sum_add_distrib]; push_cast; ring

lemma μ_mul (k : ℕ) : μ w (fun t => k * f t) = k * μ w f := by
  simp only [μ, ← mul_sum]; push_cast; ring

lemma μ_sum {ι : Type*} (S : Finset ι) (f : ι → T → ℕ) :
    μ w (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, μ w (f i) := by
  simp only [μ, ← mul_sum]; rw [sum_comm]; push_cast; rfl

lemma μ_le (hw : 0 < w) (h : ∀ t, f t ≤ g t) : μ w f ≤ μ w g := by
  unfold μ
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  exact_mod_cast sum_le_sum fun t _ => h t

lemma μ_nonneg (hw : 0 < w) : 0 ≤ μ w f := by unfold μ; positivity

lemma μ_congr (h : ∀ t, f t = g t) : μ w f = μ w g := by rw [show f = g from funext h]

lemma μ_card (P : T → Prop) [DecidablePred P] : μ w (fun t => if P t then 1 else 0) = w * (univ.filter P).card := by
  rw [μ, card_filter]

lemma μ_pos (hw : 0 < w) {t : T} (h : 0 < f t) : 0 < μ w f := by
  unfold μ
  refine mul_pos hw ?_
  exact_mod_cast lt_of_lt_of_le h (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ t))

lemma exists_of_μ_pos (h : 0 < μ w f) : ∃ t, 0 < f t := by
  by_contra hn
  push Not at hn
  rw [μ, sum_eq_zero fun t _ => Nat.le_zero.1 (hn t)] at h
  simp at h
end

/-! ### Points of a triple in a set -/

lemma np_Z (t : T) : np τ Z t = nZ τ Z t := rfl

lemma np_pos {A : Finset V} {t : T} : 0 < np τ A t ↔ ∃ x ∈ τ t, x ∈ A := by
  rw [np, card_pos]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, mem_filter.1 hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_filter.2 hx⟩⟩

lemma np_add {A B : Finset V} (h : Disjoint A B) (t : T) : np τ (A ∪ B) t = np τ A t + np τ B t := by
  rw [np, np, np, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_filter, mem_union]; tauto
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 h (mem_filter.1 hx).2 (mem_filter.1 hx').2

lemma np_mono {A B : Finset V} (h : A ⊆ B) (t : T) : np τ A t ≤ np τ B t :=
  card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, h (mem_filter.1 hx).2⟩

lemma np_sum (A : Finset V) (t : T) : np τ A t = ∑ x ∈ A, if x ∈ τ t then 1 else 0 := by
  rw [← card_filter, np]; congr 1; ext x; simp only [mem_filter]; tauto

lemma np_biUnion {ι : Type*} (R : Finset ι) (A : ι → Finset V)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (A i) (A j)) (t : T) :
    np τ (R.biUnion A) t = ∑ i ∈ R, np τ (A i) t := by
  simp only [np_sum]
  exact sum_biUnion fun i hi j hj h => hdis i hi j hj h

/-- incidences of `A` with the triples that satisfy `P` -/
lemma inc (P : T → Prop) [DecidablePred P] (A : Finset V) :
    μ w (fun t => if P t then np τ A t else 0) = ∑ x ∈ A, μ w fun t => if P t ∧ x ∈ τ t then 1 else 0 := by
  rw [← μ_sum]
  refine μ_congr fun t => ?_
  by_cases h : P t
  · simp [np_sum, h]
  · simp [h]

/-- pairs of points of two sets on common triples -/
lemma pairs (A B : Finset V) : μ w (fun t => np τ A t * np τ B t) =
    ∑ x ∈ A, ∑ y ∈ B, w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => (μ_card (w := w) fun t => x ∈ τ t ∧ y ∈ τ t).symm,
    sum_congr rfl fun x _ => (μ_sum B _).symm, ← μ_sum]
  refine μ_congr fun t => ?_
  rw [np_sum, np_sum, sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h1 : x ∈ τ t <;> by_cases h2 : y ∈ τ t <;> simp [h1, h2]

section
variable (H : Sys τ s w n Z)
include H

lemma np_le (A : Finset V) (t : T) : np τ A t ≤ 3 := (card_filter_le _ _).trans (H.card3 t).le

lemma np_compl (A : Finset V) (t : T) : np τ A t + np τ Aᶜ t = 3 := by
  rw [← np_add disjoint_compl_right, union_compl, np, filter_true_of_mem fun x _ => mem_univ x, H.card3]

/-- all incidences -/
lemma inc_all (A : Finset V) : μ w (np τ A) = A.card * n := by
  have h := inc (τ := τ) (w := w) (fun _ => True) A
  simp only [ite_true, true_and] at h
  rw [show np τ A = fun t => np τ A t from rfl, h, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun x _ => by rw [μ_card, H.deg]

lemma pairs_le {A B : Finset V} (h : Disjoint A B) :
    μ w (fun t => np τ A t * np τ B t) ≤ A.card * B.card := by
  rw [pairs, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← nsmul_one, ← Finset.sum_const]
  refine sum_le_sum fun y hy => H.cod x y fun e => disjoint_left.1 h hx (e ▸ hy)

/-- pairs inside a set -/
lemma pairs_self (A : Finset V) :
    μ w (fun t => np τ A t * (np τ A t - 1)) ≤ A.card * (A.card - 1) := by
  have h1 := pairs (τ := τ) (w := w) A A
  have h2 : μ w (fun t => np τ A t * np τ A t) = μ w (fun t => np τ A t * (np τ A t - 1)) + A.card * n := by
    rw [← inc_all H, ← μ_add]
    refine μ_congr fun t => ?_
    rcases Nat.eq_zero_or_pos (np τ A t) with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [hk]; simp; ring
  have h3 : ∑ x ∈ A, ∑ y ∈ A, w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
      A.card * ((A.card - 1) + n) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← sum_erase_add _ _ hx]
    simp only [and_self, H.deg]
    have := sum_le_card_nsmul (A.erase x) (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1
      fun y hy => H.cod x y (ne_of_mem_erase hy).symm
    rw [nsmul_one, card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)] at this
    push_cast at this
    linarith
  rw [h1] at h2
  linarith

/-! ### Blocked triples -/

lemma bl_nonneg (x : V) : 0 ≤ bl τ w Z x := μ_nonneg H.wpos

/-- all neighbours of a point outside `Z` that lie in `Z` -/
lemma zeta_pt {x : V} (hx : x ∉ Z) : μ w (fun t => if x ∈ τ t then nZ τ Z t else 0) ≤ n := by
  have h := pairs_le H (disjoint_singleton_left.2 hx)
  rw [card_singleton] at h
  refine le_trans (le_of_eq (μ_congr fun t => ?_)) (h.trans (by push_cast; linarith [H.hl]))
  rw [np_sum {x}, sum_singleton, np_Z]; split_ifs <;> simp

/-- weight of the triples at `x` that avoid `Z` -/
noncomputable def fr (τ : T → Finset V) (w : ℚ) (Z : Finset V) (x : V) : ℚ :=
  μ w fun t => if nZ τ Z t = 0 ∧ x ∈ τ t then 1 else 0

omit H in
lemma np_single (x : V) (t : T) : np τ {x} t = if x ∈ τ t then 1 else 0 := by
  rw [np_sum, sum_singleton]

/-- `H(x) ≥ bl(x)` of `FACE_SMALL.md` -/
lemma bl_le_fr {x : V} (hx : x ∉ Z) : bl τ w Z x ≤ fr τ w Z x := by
  have h1 := zeta_pt H hx
  have h2 := inc_all H {x}
  rw [card_singleton, Nat.cast_one, one_mul] at h2
  rw [← h2] at h1
  have h3 : μ w (fun t => np τ {x} t + (if 2 ≤ nZ τ Z t ∧ x ∈ τ t then 1 else 0)) ≤
      μ w (fun t => (if x ∈ τ t then nZ τ Z t else 0) + if nZ τ Z t = 0 ∧ x ∈ τ t then 1 else 0) := by
    refine μ_le H.wpos fun t => ?_
    rw [np_single]
    by_cases h : x ∈ τ t
    · simp only [h, and_true, ite_true]; split_ifs <;> omega
    · simp [h]
  rw [μ_add, μ_add] at h3
  change _ + bl τ w Z x ≤ _ + fr τ w Z x at h3
  linarith

lemma bl_half {x : V} (hx : x ∉ Z) : 2 * bl τ w Z x ≤ n := by
  refine le_trans ?_ (zeta_pt H hx)
  rw [bl, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  exact μ_le H.wpos fun t => by by_cases h : x ∈ τ t <;> simp [h]; split_ifs <;> omega

/-- `Σ bl` over a set, as a weight -/
lemma sum_bl (A : Finset V) : ∑ x ∈ A, bl τ w Z x = μ w fun t => if 2 ≤ nZ τ Z t then np τ A t else 0 :=
  (inc (fun t => 2 ≤ nZ τ Z t) A).symm

/-- incidences of a set with the unblocked triples -/
lemma free_inc (A : Finset V) : μ w (fun t => if nZ τ Z t ≤ 1 then np τ A t else 0) =
    A.card * n - ∑ x ∈ A, bl τ w Z x := by
  rw [sum_bl H, ← inc_all H, eq_sub_iff_add_eq, ← μ_add]
  refine μ_congr fun t => ?_
  split_ifs <;> omega

/-- `p`, the weight of all triples with exactly two points in `Z` -/
noncomputable def pp (τ : T → Finset V) (w : ℚ) (Z : Finset V) : ℚ := ∑ x ∈ Zᶜ, bl τ w Z x

lemma sum_bl_le {A : Finset V} (hA : Disjoint A Z) : ∑ x ∈ A, bl τ w Z x ≤ pp τ w Z :=
  sum_le_sum_of_subset_of_nonneg (fun _ hx => mem_compl.2 (disjoint_left.1 hA hx))
    fun x _ _ => bl_nonneg H x

/-- `ζ(A)`: pairs of a point of `A` and a neighbour in `Z` -/
noncomputable def ζ (τ : T → Finset V) (w : ℚ) (Z A : Finset V) : ℚ := μ w fun t => nZ τ Z t * np τ A t

lemma Zc (t : T) : nZ τ Z t + np τ Zᶜ t = 3 := np_compl H Z t

lemma two_pp : 2 * pp τ w Z ≤ Z.card * (Z.card - 1) := by
  refine le_trans ?_ (pairs_self H Z)
  rw [pp, sum_bl H, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  have h := Zc H t
  rw [np_Z (Z := Z)]
  generalize nZ τ Z t = a at *
  generalize np τ Zᶜ t = b at *
  have : a ≤ 3 := by omega
  interval_cases a <;> simp <;> omega

lemma pp_le : 2 * pp τ w Z ≤ n * (n - 1) := by
  have h1 := two_pp H
  have h2 := H.hl
  have h3 : (2 : ℚ) ≤ Z.card := by exact_mod_cast H.two
  nlinarith

lemma pp_nonneg : 0 ≤ pp τ w Z := sum_nonneg fun x _ => bl_nonneg H x

/-- `M + 2p ≤ 2nl` -/
lemma zeta_all : ζ τ w Z Zᶜ + 2 * pp τ w Z ≤ 2 * (Z.card * n) := by
  rw [← inc_all H, pp, sum_bl H, ζ, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  have h := Zc H t
  rw [np_Z (Z := Z)]
  generalize nZ τ Z t = a at *
  generalize np τ Zᶜ t = b at *
  have : a ≤ 3 := by omega
  interval_cases a <;> simp <;> omega

lemma zeta_all' : ζ τ w Z Zᶜ + 2 * pp τ w Z ≤ 2 * n ^ 2 := by
  have h1 := zeta_all H
  have h2 := H.hl
  have h3 := H.hn
  nlinarith

/-! ### Cuts -/

/-- Degree bound: the points of `A` have many neighbours outside `R ∪ Z`. -/
lemma K_ge {A R : Finset V} (hAR : A ⊆ R) (hR : Disjoint R Z) :
    A.card * (n + 1 - R.card) ≤ 2 * K τ w A (R ∪ Z)ᶜ := by
  have h1 : μ w (fun t => np τ A t * np τ (R ∪ Z)ᶜ t) ≤ 2 * K τ w A (R ∪ Z)ᶜ := by
    rw [K, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    have h := np_compl H (R ∪ Z) t
    have h' := np_mono (τ := τ) (hAR.trans subset_union_left : A ⊆ R ∪ Z) t
    generalize np τ (R ∪ Z)ᶜ t = b at *
    generalize np τ A t = a at *
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> simp at * <;> omega
  refine le_trans ?_ h1
  rw [pairs, ← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  have hxR := hAR hx
  have hxZ := disjoint_left.1 hR hxR
  -- all neighbours
  have h2 : ∑ y, w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ) = 3 * n := by
    have := pairs (τ := τ) (w := w) {x} univ
    rw [sum_singleton] at this
    rw [← this, ← one_mul n, ← Nat.cast_one, ← card_singleton x, ← inc_all H,
      show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_congr fun t => ?_
    have e1 : np τ univ t = 3 := by rw [np]; simp [H.card3]
    rw [e1, mul_comm]
  have h3 := sum_add_sum_compl (R ∪ Z) fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)
  rw [h2, sum_union hR, ← sum_erase_add _ _ hxR] at h3
  simp only [and_self, H.deg] at h3
  have h4 := sum_le_card_nsmul (R.erase x) (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1
    fun y hy => H.cod x y (ne_of_mem_erase hy).symm
  rw [nsmul_one, card_erase_of_mem hxR, Nat.cast_sub (card_pos.2 ⟨x, hxR⟩)] at h4
  push_cast at h4
  have h5 := sum_le_card_nsmul Z (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1
    fun y hy => H.cod x y fun e => hxZ (e ▸ hy)
  rw [nsmul_one] at h5
  have := H.hl
  linarith

/-- `x_W`: unblocked triples that leave `W` -/
noncomputable def xW (τ : T → Finset V) (w : ℚ) (Z W : Finset V) : ℚ :=
  μ w fun t => if nZ τ Z t ≤ 1 ∧ 0 < np τ W t ∧ 0 < np τ Wᶜ t then 1 else 0

/-- all cuts by the degree -/
lemma K_deg (A : Finset V) : A.card * (2 * n + 1 - A.card) ≤ 2 * K τ w A Aᶜ := by
  have h1 : μ w (fun t => np τ A t * np τ Aᶜ t) ≤ 2 * K τ w A Aᶜ := by
    rw [K, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    have h := np_compl H A t
    generalize np τ Aᶜ t = b at *
    generalize np τ A t = a at *
    have : a ≤ 3 := by omega
    obtain rfl : b = 3 - a := by omega
    interval_cases a <;> simp
  refine le_trans ?_ h1
  have h2 : μ w (fun t => np τ A t * np τ Aᶜ t) + μ w (fun t => np τ A t * (np τ A t - 1)) =
      2 * (A.card * n) := by
    rw [← inc_all H, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
    refine μ_congr fun t => ?_
    have h := np_compl H A t
    generalize np τ Aᶜ t = b at *
    generalize np τ A t = a at *
    have : a ≤ 3 := by omega
    obtain rfl : b = 3 - a := by omega
    interval_cases a <;> simp
  have h3 := pairs_self H A
  linarith

/-- Cuts around a set whose size may be a little below `2n/3`. -/
lemma cut_near {A : Finset V} {h : ℚ} (h0 : -1 ≤ h) (hA : 2 * n ≤ 3 * A.card + 3 + 3 * h) (hA' : Lg n Aᶜ) :
    8 * n ^ 2 - 6 * h * n - 9 * (1 + h) * (2 + h) ≤ 18 * K τ w A Aᶜ := by
  have hn := H.hn
  rcases le_or_gt (2 * n) (3 * A.card) with h1 | h1
  · have := H.cut A h1 hA'
    nlinarith
  · have := K_deg H A
    have a0 : (0 : ℚ) ≤ A.card := Nat.cast_nonneg _
    generalize (A.card : ℚ) = e at *
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 3 * e + 3 + 3 * h - 2 * n) (by linarith : (0 : ℚ) ≤ 4 * n + 6 + 3 * h - 3 * e)]

/-- The two cut bounds for a set `W` outside `Z`, without the blocked triples. -/
lemma cut_free {W : Finset V} (hW : Disjoint W Z) :
    K τ w (W ∪ Z)ᶜ (W ∪ Z) + ∑ x ∈ W, bl τ w Z x + pp τ w Z ≤ xW τ w Z W + Z.card * n ∧
    K τ w Wᶜ W ≤ xW τ w Z W + ∑ x ∈ W, bl τ w Z x := by
  have hs : ∀ t, np τ W t + nZ τ Z t + np τ (W ∪ Z)ᶜ t = 3 := fun t => by
    rw [← np_Z, ← np_add hW, np_compl H]
  have hc : ∀ t, np τ W t + np τ Wᶜ t = 3 := np_compl H W
  constructor
  · have d2 : 2 * K τ w (W ∪ Z)ᶜ (W ∪ Z) + 2 * ∑ x ∈ W, bl τ w Z x ≤ 2 * xW τ w Z W + ζ τ w Z Zᶜ := by
      rw [sum_bl H, K, xW, ζ, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_mul,
        ← μ_add, ← μ_add]
      refine μ_le H.wpos fun t => ?_
      have a1 := hs t; have a2 := hc t; have a3 := Zc H t
      have a4 : np τ (W ∪ Z) t = np τ W t + nZ τ Z t := np_add hW t
      rw [a4]
      generalize np τ W t = a at *
      generalize np τ Wᶜ t = a' at *
      generalize nZ τ Z t = b at *
      generalize np τ Zᶜ t = b' at *
      generalize np τ (W ∪ Z)ᶜ t = c at *
      have : a ≤ 3 := by omega
      have : b ≤ 3 := by omega
      obtain rfl : a' = 3 - a := by omega
      obtain rfl : b' = 3 - b := by omega
      obtain rfl : c = 3 - a - b := by omega
      interval_cases a <;> interval_cases b <;> simp at *
    have d3 := zeta_all H
    linarith
  · rw [sum_bl H, K, xW, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    have := hs t; have := hc t
    split_ifs <;> omega

/-- The cut bound for a set outside `Z`, with the neighbours in `Z`. -/
lemma cut_zeta {W : Finset V} (hW : Disjoint W Z) (h1 : Lg n W) (h2 : Lg n Wᶜ) :
    8 * n ^ 2 + 6 * n ≤ 9 * (2 * K τ w W (W ∪ Z)ᶜ + ζ τ w Z W) := by
  have c1 := H.cut W h1 h2
  have d2 : 2 * K τ w W Wᶜ ≤ 2 * K τ w W (W ∪ Z)ᶜ + ζ τ w Z W := by
    rw [K, K, ζ, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    have a1 : np τ W t + nZ τ Z t + np τ (W ∪ Z)ᶜ t = 3 := by rw [← np_Z, ← np_add hW, np_compl H]
    have a2 := np_compl H W t
    generalize np τ W t = a at *
    generalize np τ Wᶜ t = a' at *
    generalize nZ τ Z t = b at *
    generalize np τ (W ∪ Z)ᶜ t = c at *
    have : a ≤ 3 := by omega
    have : b ≤ 3 := by omega
    obtain rfl : a' = 3 - a := by omega
    obtain rfl : c = 3 - a - b := by omega
    interval_cases a <;> interval_cases b <;> simp at *
  linarith

omit H in
lemma zeta_union {A B : Finset V} (h : Disjoint A B) : ζ τ w Z (A ∪ B) = ζ τ w Z A + ζ τ w Z B := by
  simp only [ζ]; rw [← μ_add]; exact μ_congr fun t => by rw [np_add h]; ring

lemma zeta_mono {A B : Finset V} (h : A ⊆ B) : ζ τ w Z A ≤ ζ τ w Z B :=
  μ_le H.wpos fun t => Nat.mul_le_mul_left _ (np_mono h t)

omit H in
lemma zeta_biUnion {ι : Type*} (R : Finset ι) (A : ι → Finset V)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (A i) (A j)) :
    ζ τ w Z (R.biUnion A) = ∑ i ∈ R, ζ τ w Z (A i) := by
  simp only [ζ]; rw [← μ_sum]
  exact μ_congr fun t => by rw [np_biUnion R A hdis, mul_sum]

lemma K_nonneg (A B : Finset V) : 0 ≤ K τ w A B := μ_nonneg H.wpos

omit H in
lemma K_comm (A B : Finset V) : K τ w A B = K τ w B A := by
  simp only [K, and_comm]

lemma K_mono {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : K τ w A B ≤ K τ w A' B' :=
  μ_le H.wpos fun t => by
    have := np_mono (τ := τ) h t; have := np_mono (τ := τ) h' t
    split_ifs <;> omega

lemma K_union (A B C : Finset V) : K τ w (A ∪ B) C ≤ K τ w A C + K τ w B C := by
  rw [K, K, K, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  have : np τ (A ∪ B) t ≤ np τ A t + np τ B t := by
    rw [np_sum, np_sum, np_sum]
    have := sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => if x ∈ τ t then 1 else 0)
    omega
  split_ifs <;> omega

end

end FaceAny
