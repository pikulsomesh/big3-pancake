import HardCase.EvenCriterion

/-! The tree after a point is exploded (`EXPLODE.md`), for an abstract system of triples.
A vertex `x` stands for `w x ∈ {1, 2}` points. -/

namespace Explode

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

/-- A system of triples whose vertices stand for one or two points of a system of degree `2n`, in
which two points have at most `u` common triples. The last condition excludes two large sets that are
almost closed under "two points of a triple". -/
structure SysX {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  upos : 0 < u
  hn : 1000 ≤ n
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card + 2 * u * (w x - 1) = u * (n * w x)
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ u * (w x * w y)
  two : (univ.filter fun x => w x = 2).card ≤ n
  tot : 2 * n ≤ ∑ x, w x
  cut : ∀ A : Finset V, n ≤ 100 * ∑ x ∈ A, w x → n ≤ 100 * ∑ x ∈ Aᶜ, w x →
    u * (100 * n) ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card
  sym : ∀ A₁ A₂ : Finset V, Disjoint A₁ A₂ → (∀ x ∈ A₁ ∪ A₂, w x = 2) →
    n ≤ ∑ x ∈ A₁, w x + 5 → n ≤ ∑ x ∈ A₂, w x + 5 →
    (univ.filter fun t => ((τ t).filter fun x => x ∈ A₁).card = 1 ∨
      ((τ t).filter fun x => x ∈ A₁).card = 3).card ≤ 100 * u →
    (univ.filter fun t => ((τ t).filter fun x => x ∈ A₂).card = 1 ∨
      ((τ t).filter fun x => x ∈ A₂).card = 3).card ≤ 100 * u → False

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysX τ w n u) (N : Normal τ)

/-- number of points in a part -/
noncomputable def kk (w : V → ℕ) (Y : N.P) : ℕ := ∑ x ∈ univ.filter (fun x => N.π x = Y), w x
/-- number of vertices with two points in a part -/
noncomputable def pp (w : V → ℕ) (Y : N.P) : ℕ :=
  (univ.filter fun x => N.π x = Y ∧ w x = 2).card
/-- the triples at a part in blocks -/
noncomputable def tt (Y : N.P) : ℕ := ∑ B ∈ big N, cT N B Y

/-- `n(k-2) + l - q` -/
noncomputable def gX (n u : ℕ) (Y : N.P) : ℚ :=
  n * ((sz N Y : ℚ) - 2) + cL N Y / u - cQ N Y / u

def Huge (n u : ℕ) (Y : N.P) : Prop := 3 ≤ sz N Y ∧ gX N n u Y < (tt N Y / u : ℚ) / 50

noncomputable def hX (n u : ℕ) (Y : N.P) : ℚ :=
  if Huge N n u Y then (tt N Y / u : ℚ) / 50 - gX N n u Y else 0

/-- What a part gives to a block. -/
structure ShX (w : V → ℕ) (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → (n : ℚ) - 1 - cT N B Y / u ≤ x ∧
    ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) ≤ 2 * x
  two : sz N Y = 2 → (n : ℚ) - 6 ≤ x
  three : 3 ≤ sz N Y → (n : ℚ) + (cT N B Y / u : ℚ) / 50 ≤ x

include H

lemma kk_eq (Y : N.P) : kk N w Y = sz N Y + pp N w Y := by
  rw [kk, sz, pp, card_eq_sum_ones, ← filter_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

omit H in
lemma pp_le (Y : N.P) : pp N w Y ≤ sz N Y :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩

lemma deg_X (Y : N.P) : ∑ t, ct N Y t + 2 * u * pp N w Y = u * (n * kk N w Y) := by
  rw [← sum_deg N Y, kk, pp, ← filter_filter, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← H.deg x]
  rcases H.w12 x with h | h <;> simp [h]

lemma q_X (Y : N.P) : 2 * cQ N Y ≤ u * (kk N w Y * (kk N w Y - 1)) := by
  refine (two_q_le H.card3 N Y).trans ?_
  rw [kk, sum_mul, mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h1 : ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x, w y ≤
      (∑ x ∈ univ.filter (fun x => N.π x = Y), w x) - 1 := by
    rw [← add_sum_erase _ _ hx]
    have : 1 ≤ w x := by rcases H.w12 x with h | h <;> omega
    omega
  calc _ ≤ ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x, u * (w x * w y) :=
        sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm
    _ = u * (w x * ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x, w y) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ _ := by gcongr

/-- The numbers of a part, in units. -/
lemma part_X (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) =
      n * (sz N Y + pp N w Y) - 2 * pp N w Y ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * (sz N Y + pp N w Y) - 2 * pp N w Y ∧
    (2 * (cQ N Y / u) : ℚ) ≤ (sz N Y + pp N w Y) * (sz N Y + pp N w Y - 1) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h1 := deg_X H N Y
  have h2 := split_deg H.card3 N Y
  have h3 := q_X H N Y
  have h4 := sz_pos N Y
  rw [kk_eq H] at h1 h3
  have h1' : ((∑ t, ct N Y t : ℕ) : ℚ) + 2 * u * pp N w Y = u * (n * (sz N Y + pp N w Y)) := by
    exact_mod_cast h1
  have e2 : ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * (sz N Y + pp N w Y) - 2 * pp N w Y := by
    rw [div_eq_iff hu.ne']; linarith
  refine ⟨?_, e2, ?_⟩
  · rw [← e2, h2]
    simp only [tt]
    push_cast
    ring
  · have : ((sz N Y + pp N w Y - 1 : ℕ) : ℚ) = sz N Y + pp N w Y - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3' : (2 * cQ N Y : ℚ) ≤ u * ((sz N Y + pp N w Y) * (sz N Y + pp N w Y - 1)) := by
      rw [← this]; exact_mod_cast h3
    rw [← mul_div_assoc, div_le_iff₀ hu]; linarith

omit H in
lemma cT_zero {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : cT N B Y = 0 := sum_eq_zero fun t _ => by
  split_ifs with h'
  · exact ct_zero N fun hY => h (h'.2 hY)
  · rfl

omit H in
lemma tt_eq (Y : N.P) : tt N Y = ∑ B ∈ (big N).filter (fun B => Y ∈ B), cT N B Y := by
  rw [tt, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : Y ∈ B
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, cT_zero N h]

/-- Every part pays the blocks that contain it. -/
lemma exists_shareX (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gX N n u Y + n * ((big N).filter fun B => Y ∈ B).card + hX N n u Y ∧
    ∀ B, ShX N w n u B Y (x B) := by
  obtain ⟨h1, h2, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hp := pp_le (w := w) N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hh : hX N n u Y = 0 := by rw [hX, ite_eq_right]; intro h'; have := h'.1; omega
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [hh, gX]
    set 𝓢 := (big N).filter (fun B => Y ∈ B)
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add] at h1 h2 ⊢
    rw [h] at hp
    rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1) with h5 | h5
    · simp only [h5, Nat.cast_zero, add_zero, mul_zero, mul_one, sub_zero] at h1 h2 ⊢
      refine ⟨fun B => n - (cT N B Y / u : ℚ), ?_, fun B => ⟨fun _ => ⟨by linarith, ?_⟩, by omega,
        by omega⟩⟩
      · rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]; linarith
      · have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
          exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
        have := div_le_div_of_nonneg_right h6 hu.le
        rw [h2] at this
        rw [h2]; linarith
    · simp only [h5, Nat.cast_one] at h1 h2 ⊢
      refine ⟨fun B => n - 1 - (cT N B Y / u : ℚ) / 2, ?_, fun B => ⟨fun _ => ⟨?_, ?_⟩, by omega,
        by omega⟩⟩
      · rw [sum_sub_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
        rcases 𝓢.eq_empty_or_nonempty with h6 | h6
        · rw [h6, sum_empty] at hT
          rw [h6, card_empty]; push_cast; linarith
        · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
          linarith
      · have : (0 : ℚ) ≤ cT N B Y / u := by positivity
        linarith
      · rw [h2]; linarith
  · have hh : hX N n u Y = 0 := by rw [hX, ite_eq_right]; intro h'; have := h'.1; omega
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => n - 6, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    rw [hh, gX]
    set 𝓢 := (big N).filter (fun B => Y ∈ B)
    rw [h] at hp
    have hp' : (pp N w Y : ℚ) ≤ 2 := by exact_mod_cast hp
    have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
    have hq : (cQ N Y / u : ℚ) ≤ 6 := by nlinarith
    rw [sum_const, nsmul_eq_mul]
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      nlinarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      linarith
  · refine ⟨fun B => n + (cT N B Y / u : ℚ) / 50, ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul, hX]
    split_ifs with h6
    · linarith
    · have : (tt N Y / u : ℚ) / 50 ≤ gX N n u Y := by
        by_contra h7; exact h6 ⟨h, not_le.1 h7⟩
      linarith

/-- the single vertices of a block -/
noncomputable def sing (B : Finset N.P) : Finset V :=
  univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) = 1

/-- Few points lie outside the single vertices of `B`. -/
def Exc (w : V → ℕ) (n : ℕ) (B : Finset N.P) : Prop := 100 * ∑ x ∈ (sing N B)ᶜ, w x < n

omit H in
lemma sz_one_inj {x y : V} (h : sz N (N.π x) = 1) (hxy : N.π y = N.π x) : y = x := by
  obtain ⟨z, hz⟩ := card_eq_one.1 h
  have h1 : x ∈ univ.filter fun y => N.π y = N.π x := by simp
  have h2 : y ∈ univ.filter fun y => N.π y = N.π x := by simp [hxy]
  rw [hz, mem_singleton] at h1 h2
  rw [h1, h2]

/-- The block triples at a single vertex `y` of a block with few points in single vertices. -/
lemma T_le {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V} (hy : N.π y ∈ S) :
    (cT N B (N.π y) : ℚ) / u ≤ 2 * ((∑ x ∈ univ.filter fun x => N.π x ∈ S, w x : ℕ) : ℚ) +
      ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set A := univ.filter fun x => N.π x ∈ S with hA
  have h1 : cT N B (N.π y) ≤ ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    simp only [cT, card_filter]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h]
    by_cases hyt : N.π y ∈ im N t
    swap
    · rw [ct_zero N hyt]; exact Nat.zero_le _
    rw [ct_one H.card3 N hyt h.1]
    obtain ⟨y', hy', hyy⟩ := (mem_im N).1 hyt
    obtain rfl := sz_one_inj N (hS _ hy) hyy
    by_cases h2 : ∃ x ∈ A.erase y', x ∈ τ t
    · obtain ⟨x, hx, hxt⟩ := h2
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (single_le_sum (f := fun x => if y' ∈ τ t ∧ x ∈ τ t then 1 else 0)
        (fun _ _ => Nat.zero_le _) hx)
      simp [hy', hxt]
    · push Not at h2
      have h3 : (im N t).erase (N.π y') ⊆ O := by
        intro Z hZ
        obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
        obtain ⟨z, hz, rfl⟩ := (mem_im N).1 hZ
        have := h.2 hZ
        rw [← hSO, mem_union] at this
        refine this.resolve_left fun hzS => h2 z (mem_erase.2 ⟨fun h => hne (by rw [h]), ?_⟩) hz
        exact mem_filter.2 ⟨mem_univ _, hzS⟩
      have h4 : ((im N t).erase (N.π y')).card = 2 := by rw [card_erase_of_mem hyt, h.1]
      have h5 := card_le_card h3
      have h6 := eq_of_subset_of_card_le h3 (by omega)
      have : In3 N B t ∧ y' ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t :=
        ⟨h, hy', by omega, h6 ▸ erase_subset _ _⟩
      rw [ite_eq_left this]; omega
  have h2 : ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card ≤ u * (2 * ∑ x ∈ A, w x) := by
    calc _ ≤ ∑ x ∈ A.erase y, u * (2 * w x) := sum_le_sum fun x hx => by
          refine (H.cod y x (ne_of_mem_erase hx).symm).trans ?_
          have : w y ≤ 2 := by rcases H.w12 y with h | h <;> omega
          gcongr
      _ ≤ ∑ x ∈ A, u * (2 * w x) := sum_le_sum_of_subset (erase_subset _ _)
      _ = _ := by rw [← mul_sum, ← mul_sum]
  have h3 : (cT N B (N.π y) : ℚ) ≤ u * (2 * (∑ x ∈ A, w x : ℕ)) +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  rw [div_le_iff₀ hu, add_mul, div_mul_cancel₀ _ hu.ne']
  linarith

/-- **The blocks are paid**, up to one exceptional block. -/
lemma pay_X {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShX N w n u B Y (x Y)) :
    (n : ℚ) * (B.card - wt B.card) - (if Exc N w n B then 2 * n else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (n : ℚ) * (B.card - wt B.card) ≤ 2 * n := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hO6 : ∀ Y ∈ O, (n : ℚ) - 6 ≤ x Y := fun Y hY => by
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      have : (0 : ℚ) ≤ cT N B Y / u := by positivity
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y ∧
      ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) / 2 ≤ x Y := fun Y hY => by
    have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2
    have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
      exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
    have := div_le_div_of_nonneg_right h6 hu.le
    constructor <;> linarith
  have hOs : (n - 6 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => (hS0 Y hY).1
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : Exc N w n B
  · rw [ite_eq_left hexc, hsum]; nlinarith
  rw [ite_eq_right hexc, sub_zero, hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sing N B := by
    ext x
    simp only [hA, sing, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  by_cases hbig : n ≤ 100 * ∑ x ∈ A, w x
  · -- a large cut
    have h1 := (H.cut A hbig (by rw [hAs]; exact not_lt.1 hexc)).trans (cutZ N hSO)
    have h2 : (cC N B S : ℚ) / u ≤ 2 * ∑ Y ∈ S, x Y := by
      have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
        simp only [cC, cT]
        rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [zero_add]
        · rw [sum_const_zero, add_zero]
      have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
        rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
      rw [h2', sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      have := (hS0 Y hY).2
      rw [sub_div]; linarith
    have h3 : (∑ Y ∈ O, (cT N B Y : ℚ)) / u ≤ 50 * ∑ Y ∈ O, x Y := by
      rw [sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
      · have h4 := (hx Y (hOB hY)).two h
        obtain ⟨-, h5, -⟩ := part_X H N Y
        have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
          exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
        have h7 := div_le_div_of_nonneg_right h6 hu.le
        have h8 : (pp N w Y : ℚ) ≤ 2 := by exact_mod_cast h ▸ pp_le (w := w) N Y
        have h9 : (0 : ℚ) ≤ pp N w Y := by positivity
        rw [h5, h] at h7
        push_cast at h7
        nlinarith
      · have h4 := (hx Y (hOB hY)).three h
        linarith
    have h1' : (u * (100 * n) : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := by exact_mod_cast h1
    have h4 : (100 * n : ℚ) ≤ (cC N B S : ℚ) / u + (∑ Y ∈ O, (cT N B Y : ℚ)) / u := by
      rw [← add_div, le_div_iff₀ hu]; linarith
    have : 0 ≤ ∑ Y ∈ O, x Y := le_trans (by nlinarith) hOs
    linarith
  push Not at hbig
  have hbig' : (100 : ℚ) * (∑ x ∈ A, w x : ℕ) < n := by exact_mod_cast hbig
  -- few points
  have hsmall : O.card ≤ 1 → ∀ Y ∈ S, (n : ℚ) * (97 / 100) ≤ x Y := by
    intro hO1 Y hY
    obtain ⟨y, rfl⟩ := N.surj Y
    have h1 := T_le H N hSO hS hj hY
    have h2 : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t) = ∅ :=
      filter_eq_empty_iff.2 fun t _ h => by omega
    rw [h2, card_empty, Nat.cast_zero, zero_div, add_zero] at h1
    have := ((hx _ (hSB hY)).one (hS _ hY)).1
    linarith
  rcases (by omega : O.card ≤ 1 ∨ O.card = 2) with hj1 | hj2
  · have h1 : (n * (97 / 100) : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum (hsmall hj1)
    rcases (by omega : O.card = 0 ∨ O.card = 1) with h0 | h0
    · rw [h0] at hOs; push_cast at hOs
      rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
        nlinarith
      · have : (4 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
        nlinarith
    · have : (2 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 2 ≤ S.card)
      rw [h0] at hOs; push_cast at hOs
      nlinarith
  · rw [hj2] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    obtain ⟨Y, hY⟩ : S.Nonempty := card_pos.1 (by omega)
    have hYS : x Y ≤ ∑ Y ∈ S, x Y := single_le_sum (fun Y hY => (hS0 Y hY).1) hY
    obtain ⟨y, rfl⟩ := N.surj Y
    have h1 := T_le H N hSO hS hj hY
    have h2 := ((hx _ (hSB hY)).one (hS _ hY)).1
    set F := univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t with hF
    by_cases h3 : (F.card / u : ℚ) ≤ n * (9 / 10)
    · linarith
    push Not at h3
    have h4 : ∀ Z ∈ O, (n : ℚ) + (F.card / u : ℚ) / 50 ≤ x Z := by
      intro Z hZ
      have h5 : F.card ≤ cT N B Z := by
        rw [cT, hF, card_filter]
        refine sum_le_sum fun t _ => ?_
        split_ifs with h6 h7 h7
        · exact (ct_pos N).2 (h6.2.2.2 hZ)
        · exact absurd h6.1 h7
        · exact Nat.zero_le _
        · exact le_rfl
      have h5' : (F.card / u : ℚ) ≤ cT N B Z / u :=
        div_le_div_of_nonneg_right (by exact_mod_cast h5) hu.le
      rcases (by have := hO Z hZ; omega : sz N Z = 2 ∨ 3 ≤ sz N Z) with h | h
      · exfalso
        have h6 : F.card ≤ ∑ z ∈ univ.filter fun z => N.π z = Z,
            (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card := by
          refine (card_le_card fun t ht => ?_).trans card_biUnion_le
          obtain ⟨-, -, h7, -, h8⟩ := mem_filter.1 ht
          obtain ⟨z, hz, hzZ⟩ := (mem_im N).1 (h8 hZ)
          exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, hzZ⟩, mem_filter.2 ⟨mem_univ _, h7, hz⟩⟩
        have h7 : ∑ z ∈ univ.filter fun z => N.π z = Z,
            (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card ≤ sz N Z * (u * 4) := by
          rw [← smul_eq_mul, sz]
          refine sum_le_card_nsmul _ _ _ fun z hz => ?_
          have hzy : y ≠ z := by
            rintro rfl
            have := hS _ hY
            rw [(mem_filter.1 hz).2] at this
            omega
          refine (H.cod y z hzy).trans (Nat.mul_le_mul_left _ ?_)
          rcases H.w12 y with h | h <;> rcases H.w12 z with h' | h' <;> rw [h, h'] <;> norm_num
        rw [h] at h7
        have h8 : (F.card : ℚ) ≤ 8 * u := by exact_mod_cast (by omega : F.card ≤ 8 * u)
        have h9 : (F.card / u : ℚ) ≤ 8 := by rwa [div_le_iff₀ hu]
        linarith
      · have := (hx Z (hOB hZ)).three h
        linarith
    have h5 : ((n : ℚ) + (F.card / u : ℚ) / 50) * 2 ≤ ∑ Y ∈ O, x Y := by
      have : ((2 : ℕ) : ℚ) = 2 := by norm_num
      rw [← this, ← hj2, mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h4
    linarith

/-- A huge part has almost `n` points, and its loss is known. -/
lemma huge_X {Y : N.P} (h : Huge N n u Y) :
    n ≤ kk N w Y + 5 ∧ hX N n u Y = 2 * n - (n * (sz N Y - pp N w Y) / 2 + pp N w Y +
      3 / 2 * (cL N Y / u + cE N Y / u) + 48 / 100 * (tt N Y / u)) ∧ sz N Y ≤ pp N w Y + 4 := by
  obtain ⟨h1, -, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hT : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
  have hps : (pp N w Y : ℚ) ≤ sz N Y := by exact_mod_cast pp_le N Y
  obtain ⟨h4, h5⟩ := h
  have e : hX N n u Y = 2 * n - (n * (sz N Y - pp N w Y) / 2 + pp N w Y +
      3 / 2 * (cL N Y / u + cE N Y / u) + 48 / 100 * (tt N Y / u)) := by
    rw [hX, ite_eq_left ⟨h4, h5⟩, gX]
    linarith
  have h6 : 0 < hX N n u Y := by rw [hX, ite_eq_left ⟨h4, h5⟩]; linarith
  rw [e] at h6
  have hk := kk_eq H N Y
  have h7 : (sz N Y - pp N w Y : ℚ) ≤ 4 := by nlinarith
  refine ⟨?_, e, by exact_mod_cast (by linarith : (sz N Y : ℚ) ≤ pp N w Y + 4)⟩
  have ht : (tt N Y / u : ℚ) ≤ 5 * n := by nlinarith
  rw [gX] at h5
  have h4' : (3 : ℚ) ≤ sz N Y := by exact_mod_cast h4
  by_contra h8
  push Not at h8
  have h8' : (sz N Y + pp N w Y + 6 : ℚ) ≤ n := by rw [hk] at h8; exact_mod_cast h8
  have h9 : (n * (sz N Y - 2) - n / 10 : ℚ) ≤ (sz N Y + pp N w Y) * (sz N Y + pp N w Y - 1) / 2 := by
    linarith
  set k : ℚ := sz N Y + pp N w Y with hkd
  have hk2 : k / 2 ≤ sz N Y := by linarith
  by_cases h10 : k ≤ 6
  · have h11 : k * (k - 1) ≤ 30 := by nlinarith
    nlinarith
  · push Not at h10
    have h11 : (0 : ℚ) ≤ (k - 6) * (n - 6 - k) := mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma odd_triples (Y : N.P) : (univ.filter fun t => ((τ t).filter fun x =>
    x ∈ univ.filter fun x => N.π x = Y).card = 1 ∨ ((τ t).filter fun x =>
    x ∈ univ.filter fun x => N.π x = Y).card = 3).card ≤ cL N Y + cE N Y + tt N Y := by
  have e : ∀ t, ((τ t).filter fun x => x ∈ univ.filter fun x => N.π x = Y).card = ct N Y t := by
    intro t; simp only [mem_filter, mem_univ, true_and]; rfl
  simp only [e]
  have h1 := split_deg H.card3 N Y
  have h2 : (univ.filter fun t => ct N Y t = 1 ∨ ct N Y t = 3).card + 2 * cQ N Y + 2 * cE N Y =
      ∑ t, ct N Y t := by
    rw [card_filter, cQ, cE, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have := ct_le H.card3 N Y t
    interval_cases ct N Y t <;> simp
  rw [tt]; omega

include N in
lemma no_normalX : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  choose x hx using fun Y => exists_shareX H N Y
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gX N n u Y ≤ n * Fintype.card V - 2 * n * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gX N n u Y = n * ∑ Y : N.P, (sz N Y : ℚ) - 2 * n * Fintype.card N.P +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gX, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gX N n u Y + n * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, hX N n u Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let E := (big N).filter fun B => Exc N w n B
  have h4 : n * ∑ B ∈ big N, (B.card : ℚ) - n * ∑ B ∈ big N, (wt B.card : ℚ) - E.card * (2 * n) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_X H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_sub]
  -- at most one exceptional block
  have hE1 : E.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h5 := N.inter B (mem_filter.1 hBb).1 C (mem_filter.1 hCb).1 hne
    have h6 : ∑ y ∈ sing N B ∩ sing N C, w y ≤ 2 := by
      have h7 : (sing N B ∩ sing N C).card ≤ 1 := by
        refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
        · obtain ⟨h7, h8⟩ := mem_inter.1 hy
          exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
        · exact sz_one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
      calc _ ≤ (sing N B ∩ sing N C).card • 2 := sum_le_card_nsmul _ _ _ fun y _ => by
            rcases H.w12 y with h | h <;> omega
        _ ≤ 2 := by rw [smul_eq_mul]; omega
    have h7 : ∑ y, w y ≤ ∑ y ∈ (sing N B)ᶜ, w y + ∑ y ∈ (sing N C)ᶜ, w y +
        ∑ y ∈ sing N B ∩ sing N C, w y := by
      have k1 := sum_add_sum_compl (sing N B ∩ sing N C) w
      rw [compl_inter] at k1
      have k2 := sum_union_inter (s₁ := (sing N B)ᶜ) (s₂ := (sing N C)ᶜ) (f := w)
      omega
    have h8 := H.tot
    have h9 := H.hn
    unfold Exc at hB hC
    omega
  let 𝓗 := univ.filter fun Y => Huge N n u Y
  have hH : ∑ Y, hX N n u Y = ∑ Y ∈ 𝓗, hX N n u Y := by
    rw [sum_filter]
    exact sum_congr rfl fun Y _ => by unfold hX; split_ifs <;> rfl
  have hhu : ∀ Y ∈ 𝓗, _ := fun Y hY => huge_X H N (mem_filter.1 hY).2
  have hpk : ∀ Y ∈ 𝓗, n ≤ 2 * pp N w Y + 9 := fun Y hY => by
    obtain ⟨k1, -, k2⟩ := hhu Y hY
    rw [kk_eq H] at k1
    omega
  have hpp : ∑ Y ∈ 𝓗, pp N w Y ≤ n := by
    refine le_trans ?_ H.two
    rw [show ∑ Y ∈ 𝓗, pp N w Y = (𝓗.biUnion fun Y => univ.filter fun x => N.π x = Y ∧ w x = 2).card from
      (card_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)).symm]
    refine card_le_card fun x hx => ?_
    obtain ⟨Y, -, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  have hH2 : 𝓗.card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq (show 3 ≤ 𝓗.card from h)
    have k1 : S.card • n ≤ ∑ Y ∈ S, (2 * pp N w Y + 9) := card_nsmul_le_sum _ _ _ fun Y hY => hpk Y (hS hY)
    rw [sum_add_distrib, ← mul_sum, sum_const, hS3, smul_eq_mul, smul_eq_mul] at k1
    have k2 : ∑ Y ∈ S, pp N w Y ≤ ∑ Y ∈ 𝓗, pp N w Y := sum_le_sum_of_subset hS
    have := H.hn
    omega
  have hle : ∀ Y ∈ 𝓗, hX N n u Y ≤ 2 * n := fun Y hY => by
    obtain ⟨-, k2, -⟩ := hhu Y hY
    rw [k2]
    have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
    have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
    have hT : (0 : ℚ) ≤ tt N Y / u := by positivity
    have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
    have hps : (pp N w Y : ℚ) ≤ sz N Y := by exact_mod_cast pp_le N Y
    nlinarith
  have main : (3 * n : ℚ) ≤ E.card * (2 * n) + ∑ Y ∈ 𝓗, hX N n u Y := by
    rw [hH] at h3
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n by linarith)
    linarith
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  -- an exceptional block and a huge part exclude each other
  have hEH : E.Nonempty → 𝓗 = ∅ := by
    rintro ⟨B, hB⟩
    rw [eq_empty_iff_forall_notMem]
    intro Y hY
    obtain ⟨k1, -, -⟩ := hhu Y hY
    have k2 : 100 * ∑ x ∈ (sing N B)ᶜ, w x < n := (mem_filter.1 hB).2
    have k3 : kk N w Y ≤ ∑ x ∈ (sing N B)ᶜ, w x := by
      refine sum_le_sum_of_subset fun y hy => mem_compl.2 fun h => ?_
      have k4 := (mem_filter.1 h).2.2
      have k5 := (mem_filter.1 hY).2.1
      rw [(mem_filter.1 hy).2] at k4
      omega
    have := H.hn
    omega
  rcases E.eq_empty_or_nonempty with h0 | h0
  swap
  · rw [hEH h0, sum_empty] at main; nlinarith
  rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_add] at main
  rcases (by omega : 𝓗.card = 0 ∨ 𝓗.card = 1 ∨ 𝓗.card = 2) with h | h | h
  · rw [card_eq_zero.1 h, sum_empty] at main; linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    rw [hY, sum_singleton] at main
    have := hle Y (by rw [hY]; simp)
    linarith
  -- two huge parts
  obtain ⟨Y₁, Y₂, hne, hY⟩ := card_eq_two.1 h
  have m1 : Y₁ ∈ 𝓗 := by rw [hY]; simp
  have m2 : Y₂ ∈ 𝓗 := by rw [hY]; simp
  rw [hY, sum_pair hne] at main
  have pos : ∀ Y : N.P, (0 : ℚ) ≤ cL N Y / u ∧ (0 : ℚ) ≤ cE N Y / u ∧ (0 : ℚ) ≤ tt N Y / u ∧
      (pp N w Y : ℚ) ≤ sz N Y := fun Y =>
    ⟨by positivity, by positivity, by positivity, by exact_mod_cast pp_le N Y⟩
  have p1 : (n : ℚ) ≤ 2 * pp N w Y₁ + 9 := by exact_mod_cast hpk _ m1
  have p2 : (n : ℚ) ≤ 2 * pp N w Y₂ + 9 := by exact_mod_cast hpk _ m2
  obtain ⟨a1, a2, a3, a4⟩ := pos Y₁
  obtain ⟨b1, b2, b3, b4⟩ := pos Y₂
  obtain ⟨c1, c2, -⟩ := hhu _ m1
  obtain ⟨d1, d2, -⟩ := hhu _ m2
  rw [c2, d2] at main
  have f1 : 0 ≤ (n : ℚ) * (sz N Y₁ - pp N w Y₁) := mul_nonneg (by linarith) (by linarith)
  have f2 : 0 ≤ (n : ℚ) * (sz N Y₂ - pp N w Y₂) := mul_nonneg (by linarith) (by linarith)
  have hsm : ∀ z : ℚ, (n : ℚ) * z ≤ 18 → z < 1 := fun z hz => by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ n by linarith)
    linarith
  have hall : ∀ Y : N.P, (sz N Y : ℚ) - pp N w Y < 1 → ∀ x ∈ univ.filter (fun x => N.π x = Y),
      w x = 2 := by
    intro Y h1 x hx
    have h2 : sz N Y ≤ pp N w Y := by
      have : (sz N Y : ℚ) < pp N w Y + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have h3 : (univ.filter fun x => N.π x = Y ∧ w x = 2) = univ.filter fun x => N.π x = Y :=
      eq_of_subset_of_card_le (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩) h2
    rw [← h3] at hx
    exact (mem_filter.1 hx).2.2
  have hodd : ∀ Y : N.P, (cL N Y / u + cE N Y / u + tt N Y / u : ℚ) ≤ 100 →
      cL N Y + cE N Y + tt N Y ≤ 100 * u := by
    intro Y h
    rw [← add_div, ← add_div, div_le_iff₀ hu] at h
    exact_mod_cast h
  refine H.sym (univ.filter fun x => N.π x = Y₁) (univ.filter fun x => N.π x = Y₂) ?_ ?_ c1 d1
    ((odd_triples H N Y₁).trans (hodd _ ?_)) ((odd_triples H N Y₂).trans (hodd _ ?_))
  · refine disjoint_left.2 fun x h1 h2 => hne ?_
    rw [← (mem_filter.1 h1).2, ← (mem_filter.1 h2).2]
  · intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact hall Y₁ (hsm _ (by linarith)) x hx
    · exact hall Y₂ (hsm _ (by linarith)) x hx
  · linarith
  · linarith

omit H in
/-- **The tree.** -/
theorem SysX.exists_forest (H : SysX τ w n u) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normalX H N

end

end Explode
