import Explode.Count

/-! The tree after a point is exploded, with a count that works from degree `2n ≥ 52` on.
The system and the lemmas shared with `ExplodeSharp.Small` need only `n = 12` or `n ≥ 14`
(`EXPLODE_SHARP.md`). The definitions for parts and blocks are those of `Explode.Count`. -/

namespace ExplodeSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

/-- A system of triples whose vertices stand for one or two points of a system of degree `2n`, in
which two points have at most `u` common triples. -/
structure SysS {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  upos : 0 < u
  hn : n = 12 ∨ 14 ≤ n
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card + 2 * u * (w x - 1) = u * (n * w x)
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ u * (w x * w y)
  two : (univ.filter fun x => w x = 2).card ≤ n
  tot : 2 * n ≤ ∑ x, w x
  cut : ∀ A : Finset V, 2 * n ≤ 3 * ∑ x ∈ A, w x → 2 * n ≤ 3 * ∑ x ∈ Aᶜ, w x →
    u * (4 * n * n) ≤ 9 * (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card +
      9 * (u * n)

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysS τ w n u) (N : Normal τ)

/-- A large part that cannot pay a tenth of its triples in blocks. -/
def Huge (n u : ℕ) (Y : N.P) : Prop := 3 ≤ sz N Y ∧ gX N n u Y < (tt N Y / u : ℚ) / 10

noncomputable def hX (n u : ℕ) (Y : N.P) : ℚ :=
  if Huge N n u Y then (tt N Y / u : ℚ) / 10 - gX N n u Y else 0

/-- What a part gives to a block. -/
structure Sh (w : V → ℕ) (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → (1 + pp N w Y : ℚ) * (n - x) ≤ cT N B Y / u + 2 * pp N w Y ∧
    ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) ≤ 2 * x
  two : sz N Y = 2 → (n : ℚ) - 4 ≤ x
  three : 3 ≤ sz N Y → (n : ℚ) + (cT N B Y / u : ℚ) / 10 ≤ x

include H

lemma kk_eq (Y : N.P) : kk N w Y = sz N Y + pp N w Y := by
  rw [kk, sz, pp, card_eq_sum_ones, ← filter_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

lemma deg_X (Y : N.P) : ∑ t, ct N Y t + 2 * u * pp N w Y = u * (n * kk N w Y) := by
  rw [← sum_deg N Y, kk, pp, ← filter_filter, card_filter, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← H.deg x]
  rcases H.w12 x with h | h <;> simp [h]

lemma q_X (Y : N.P) : 2 * cQ N Y + u * ∑ x ∈ univ.filter (fun x => N.π x = Y), w x * w x ≤
    u * (kk N w Y * kk N w Y) := by
  refine (Nat.add_le_add_right (two_q_le H.card3 N Y) _).trans ?_
  rw [kk, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← add_sum_erase _ w hx]
  calc _ ≤ ∑ y ∈ (univ.filter fun x => N.π x = Y).erase x, u * (w x * w y) + u * (w x * w x) :=
        Nat.add_le_add_right (sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm) _
    _ = _ := by rw [← mul_sum, ← mul_sum]; ring

lemma sq_X (Y : N.P) : ∑ x ∈ univ.filter (fun x => N.π x = Y), w x * w x =
    sz N Y + 3 * pp N w Y := by
  rw [sz, pp, card_eq_sum_ones, ← filter_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

/-- The numbers of a part, in units. -/
lemma part_X (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) =
      n * (sz N Y + pp N w Y) - 2 * pp N w Y ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * (sz N Y + pp N w Y) - 2 * pp N w Y ∧
    (2 * (cQ N Y / u) : ℚ) ≤ (sz N Y + pp N w Y) * (sz N Y + pp N w Y) - sz N Y - 3 * pp N w Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h1 := deg_X H N Y
  have h2 := split_deg H.card3 N Y
  have h3 := q_X H N Y
  have h4 := sz_pos N Y
  rw [kk_eq H] at h1
  have h1' : ((∑ t, ct N Y t : ℕ) : ℚ) + 2 * u * pp N w Y = u * (n * (sz N Y + pp N w Y)) := by
    exact_mod_cast h1
  have e2 : ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * (sz N Y + pp N w Y) - 2 * pp N w Y := by
    rw [div_eq_iff hu.ne']; linarith
  refine ⟨?_, e2, ?_⟩
  · rw [← e2, h2]
    simp only [tt]
    push_cast
    ring
  · rw [sq_X H, kk_eq H] at h3
    have h3' : (2 * cQ N Y + u * (sz N Y + 3 * pp N w Y) : ℚ) ≤
        u * ((sz N Y + pp N w Y) * (sz N Y + pp N w Y)) := by exact_mod_cast h3
    rw [← mul_div_assoc, div_le_iff₀ hu]; linarith

/-- Every part pays the blocks that contain it. -/
lemma exists_share (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gX N n u Y + n * ((big N).filter fun B => Y ∈ B).card + hX N n u Y ∧
    ∀ B, Sh N w n u B Y (x B) := by
  obtain ⟨h1, h2, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (12 : ℚ) ≤ n := by exact_mod_cast (show 12 ≤ n by have := H.hn; omega)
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
      refine ⟨fun B => n - (cT N B Y / u : ℚ), ?_, fun B => ⟨fun _ => ⟨?_, ?_⟩, by omega,
        by omega⟩⟩
      · rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]; linarith
      · rw [h5]; push_cast; linarith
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
      · rw [h5]; push_cast; linarith
      · rw [h2]; linarith
  · have hh : hX N n u Y = 0 := by rw [hX, ite_eq_right]; intro h'; have := h'.1; omega
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => n - 4, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    rw [hh, gX]
    set 𝓢 := (big N).filter (fun B => Y ∈ B)
    rw [h] at hp
    have hp' : (pp N w Y : ℚ) ≤ 2 := by exact_mod_cast hp
    have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
    have hq : (cQ N Y / u : ℚ) ≤ 4 := by nlinarith
    rw [sum_const, nsmul_eq_mul]
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      nlinarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      linarith
  · refine ⟨fun B => n + (cT N B Y / u : ℚ) / 10, ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul, hX]
    split_ifs with h6
    · linarith
    · have : (tt N Y / u : ℚ) / 10 ≤ gX N n u Y := by
        by_contra h7; exact h6 ⟨h, not_le.1 h7⟩
      linarith

/-- Few points lie outside the single vertices of `B`. -/
def Exc (w : V → ℕ) (n : ℕ) (B : Finset N.P) : Prop := 3 * ∑ x ∈ (sing N B)ᶜ, w x < 2 * n

/-- The block triples at a single vertex `y` of a block with few points in single vertices. -/
lemma T_le {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V} (hy : N.π y ∈ S) :
    (cT N B (N.π y) : ℚ) / u + w y * w y ≤
      w y * ((∑ x ∈ univ.filter fun x => N.π x ∈ S, w x : ℕ) : ℚ) +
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
  have h2 : ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card + u * (w y * w y) ≤
      u * (w y * ∑ x ∈ A, w x) := by
    rw [← add_sum_erase A w (show y ∈ A from mem_filter.2 ⟨mem_univ _, hy⟩), mul_add, mul_add,
      add_comm, mul_sum, mul_sum]
    exact Nat.add_le_add_left (sum_le_sum fun x hx => H.cod y x (ne_of_mem_erase hx).symm) _
  have h3 : (cT N B (N.π y) : ℚ) + u * (w y * w y) ≤ u * (w y * (∑ x ∈ A, w x : ℕ)) +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    exact_mod_cast (by omega : cT N B (N.π y) + u * (w y * w y) ≤ _)
  rw [← sub_nonneg] at h3 ⊢
  have := div_nonneg h3 hu.le
  refine this.trans (le_of_eq ?_)
  field_simp

/-- The sum of a block, one term for each kind of part. -/
lemma one_ge {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V} (hy : N.π y ∈ S) {x : ℚ} (hx : Sh N w n u B (N.π y) x) {f : ℚ}
    (hf : ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u ≤ f * w y) :
    (n : ℚ) + 1 - f ≤ x + ((∑ x ∈ univ.filter fun x => N.π x ∈ S, w x : ℕ) : ℚ) := by
  have h1 := T_le H N hSO hS hO hy
  have h2 := (hx.one (hS _ hy)).1
  have h3 : (pp N w (N.π y) : ℚ) + 1 = w y := by
    have h4 : pp N w (N.π y) + 1 = w y := by
      have h5 : (univ.filter fun x => N.π x = N.π y ∧ w x = 2) = if w y = 2 then {y} else ∅ := by
        ext z
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h, h'⟩
          obtain rfl := sz_one_inj N (hS _ hy) h
          rw [ite_eq_left h']; simp
        · intro h
          split_ifs at h with h'
          · rw [mem_singleton.1 h]; exact ⟨rfl, h'⟩
          · simp at h
      rw [pp, h5]
      rcases H.w12 y with h | h <;> simp [h]
    exact_mod_cast h4
  have h4 : (pp N w (N.π y) : ℚ) = w y - 1 := by linarith
  rw [h4] at h2
  rcases H.w12 y with h | h <;> rw [h] at h1 h2 hf <;> push_cast at h1 h2 hf ⊢ <;> linarith

lemma two_T {B : Finset N.P} {Z : N.P} (h : sz N Z = 2) : (cT N B Z / u : ℚ) ≤ 4 * n - 4 := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (12 : ℚ) ≤ n := by exact_mod_cast (show 12 ≤ n by have := H.hn; omega)
  obtain ⟨-, h5, -⟩ := part_X H N Z
  have h6 : (cT N B Z : ℚ) ≤ (∑ t, ct N Z t : ℕ) := by
    exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
  have h7 := div_le_div_of_nonneg_right h6 hu.le
  have h8 : (pp N w Z : ℚ) ≤ 2 := by exact_mod_cast h ▸ pp_le (w := w) N Z
  rw [h5, h] at h7
  push_cast at h7
  nlinarith

/-- The triples of a block at `y` that contain a point of a part with two vertices. -/
lemma few_F {B S O : Finset N.P} (hS : ∀ Y ∈ S, sz N Y = 1) {y : V} (hy : N.π y ∈ S)
    {Z : N.P} (hZ : Z ∈ O) (h : sz N Z = 2) :
    ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u ≤ 4 * w y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set F := univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t with hF
  have h6 : F.card ≤ ∑ z ∈ univ.filter fun z => N.π z = Z,
      (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card := by
    refine (card_le_card fun t ht => ?_).trans card_biUnion_le
    obtain ⟨-, -, h7, -, h8⟩ := mem_filter.1 ht
    obtain ⟨z, hz, hzZ⟩ := (mem_im N).1 (h8 hZ)
    exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, hzZ⟩, mem_filter.2 ⟨mem_univ _, h7, hz⟩⟩
  have h7 : ∑ z ∈ univ.filter fun z => N.π z = Z,
      (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card ≤ sz N Z * (u * (2 * w y)) := by
    rw [← smul_eq_mul, sz]
    refine sum_le_card_nsmul _ _ _ fun z hz => ?_
    have hzy : y ≠ z := by
      rintro rfl
      have := hS _ hy
      rw [(mem_filter.1 hz).2] at this
      omega
    refine (H.cod y z hzy).trans (Nat.mul_le_mul_left _ ?_)
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by rcases H.w12 z with h' | h' <;> omega)
  rw [h] at h7
  have h8 : (F.card : ℚ) ≤ 2 * (u * (2 * w y)) := by exact_mod_cast h6.trans h7
  rw [div_le_iff₀ hu]; linarith

/-- **Blocks with few points in single vertices are paid.** Parts with two vertices pay `n - 4`. -/
lemma pay_small {B S O : Finset N.P} (hB3 : 3 ≤ B.card) (hSO : S ∪ O = B) (hdis : Disjoint S O)
    (hS : ∀ Y ∈ S, sz N Y = 1) (hO : ∀ Y ∈ O, sz N Y ≠ 1) (hj : O.card ≤ 2) (x : N.P → ℚ)
    (hx1 : ∀ Y ∈ S, Sh N w n u B Y (x Y)) (hx2 : ∀ Y ∈ O, (n : ℚ) - 4 ≤ x Y)
    (hx3 : ∀ Y ∈ O, 3 ≤ sz N Y → (n : ℚ) ≤ x Y)
    (hbig : 3 * ∑ x ∈ univ.filter (fun x => N.π x ∈ S), w x < 2 * n) :
    (n : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hn : (12 : ℚ) ≤ n := by exact_mod_cast (show 12 ≤ n by have := H.hn; omega)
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
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by
    have := hO Y hY; have := sz_pos N Y; omega
  have hOs : (n - 4 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hx2
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => by
    have h1 := ((hx1 Y hY).one (hS Y hY)).2
    have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
    have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
      exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
    have := div_le_div_of_nonneg_right h6 hu.le
    linarith
  by_cases hbb : O.card = 2 ∧ ∀ Y ∈ O, 3 ≤ sz N Y
  · have h1 : (n : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun Y hY => hx3 Y hY (hbb.2 Y hY)
    rw [hbb.1] at h1; push_cast at h1
    linarith
  set A := univ.filter fun x => N.π x ∈ S with hA
  set α := ∑ x ∈ A, w x with hα
  have hbig' : (3 : ℚ) * (α : ℕ) + 1 ≤ 2 * n := by exact_mod_cast hbig
  have hαS : (α : ℚ) ≤ 2 * S.card := by
    have h1 : α ≤ 2 * S.card := by
      have h2 : A.card ≤ S.card := by
        refine card_le_card_of_injOn N.π (fun y hy => (mem_filter.1 hy).2) fun y hy z hz h => ?_
        exact sz_one_inj N (hS _ (mem_filter.1 hz).2) h
      have h3 : α ≤ A.card • 2 := sum_le_card_nsmul _ _ _ fun y _ => by
        rcases H.w12 y with h | h <;> omega
      rw [smul_eq_mul] at h3; omega
    exact_mod_cast h1
  have hα0 : (0 : ℚ) ≤ (α : ℕ) := by positivity
  rcases (by omega : O.card ≤ 1 ∨ O.card = 2) with hj1 | hj2
  · have hsmall : ∀ Y ∈ S, (n : ℚ) + 1 - (α : ℕ) ≤ x Y := by
      intro Y hY
      obtain ⟨y, rfl⟩ := N.surj Y
      have h2 : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t) = ∅ :=
        filter_eq_empty_iff.2 fun t _ h => by omega
      have := one_ge H N hSO hS hj hY (hx1 _ hY) (f := 0) (by rw [h2]; simp)
      linarith
    have h1 : ((n : ℚ) + 1 - (α : ℕ)) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hsmall
    have hpos : (0 : ℚ) ≤ n + 1 - (α : ℕ) := by linarith
    rcases (by omega : O.card = 0 ∨ O.card = 1) with h0 | h0
    · rw [h0] at hOs; push_cast at hOs
      rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
        nlinarith [mul_le_mul_of_nonneg_left this hpos]
      · have h4 : (4 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
        rcases le_total (2 * ((α : ℕ) : ℚ)) n with h5 | h5
        · nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
        · rcases Nat.lt_or_ge n 18 with h8 | h8
          · have k1 := H.hn
            have k2 : α ≤ 2 * S.card := by exact_mod_cast hαS
            have k3 : n ≤ 2 * α := by exact_mod_cast h5
            have k4 : ∃ j : ℕ, j ≤ S.card ∧ 2 * n ≤ (n + 1 - α) * j := by
              refine ⟨S.card, le_rfl, ?_⟩
              have k5 : α ≤ 11 := by omega
              have k6 : max 4 ((α + 1) / 2) ≤ S.card := by omega
              refine le_trans ?_ (Nat.mul_le_mul_left _ k6)
              clear * - k1 k3 hbig h8 k5
              have k7 : 12 ≤ n := by omega
              interval_cases n <;> interval_cases α <;> omega
            obtain ⟨j, k5, k6⟩ := k4
            have k7 : 2 * n ≤ (n + 1 - α) * S.card := k6.trans (Nat.mul_le_mul_left _ k5)
            have k8 : ((n + 1 - α : ℕ) : ℚ) = n + 1 - (α : ℕ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have k9 : (2 * n : ℚ) ≤ (n + 1 - α : ℕ) * S.card := by exact_mod_cast k7
            rw [k8] at k9
            linarith
          have h8' : (18 : ℚ) ≤ n := by exact_mod_cast h8
          have h6 := mul_le_mul_of_nonneg_left hαS hpos
          have h7 : (0 : ℚ) ≤ (2 * (α : ℕ) - n) * (2 * n - 3 * (α : ℕ)) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
    · rw [h0] at hOs; push_cast at hOs
      rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · have : (2 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 2 ≤ S.card)
        nlinarith [mul_le_mul_of_nonneg_left this hpos]
      · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
        nlinarith [mul_le_mul_of_nonneg_left this hpos]
  · rw [hj2] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    obtain ⟨Z, hZ, hZ2⟩ : ∃ Z ∈ O, sz N Z = 2 := by
      by_contra hcon
      push Not at hcon
      exact hbb ⟨hj2, fun Y hY => (h23 Y hY).resolve_left (hcon Y hY)⟩
    have h1 : ((n : ℚ) - 3 - (α : ℕ)) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨y, rfl⟩ := N.surj Y
      have := one_ge H N hSO hS hj hY (hx1 _ hY) (few_F H N hS hY hZ hZ2)
      linarith
    have k1 := H.hn
    have k2 : α ≤ 2 * S.card := by exact_mod_cast hαS
    have k4 : 8 ≤ (n - 3 - α) * S.card := by
      rcases Nat.lt_or_ge n 18 with h8 | h8
      · have k6 : max 2 ((α + 1) / 2) ≤ S.card := by omega
        refine le_trans ?_ (Nat.mul_le_mul_left _ k6)
        have k5 : α ≤ 11 := by omega
        clear * - k1 hbig h8 k5
        have k7 : 12 ≤ n := by omega
        interval_cases n <;> interval_cases α <;> omega
      · exact Nat.mul_le_mul (show 4 ≤ n - 3 - α by omega) (show 2 ≤ S.card by omega)
    have k8 : ((n - 3 - α : ℕ) : ℚ) = n - 3 - (α : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have k9 : (8 : ℚ) ≤ (n - 3 - α : ℕ) * S.card := by exact_mod_cast k4
    rw [k8] at k9
    linarith

/-- **The blocks are paid**, up to one exceptional block. -/
lemma pay (h26 : 26 ≤ n) {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh N w n u B Y (x Y)) :
    (n : ℚ) * (B.card - wt B.card) - (if Exc N w n B then 2 * n else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (26 : ℚ) ≤ n := by exact_mod_cast h26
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
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hO6 : ∀ Y ∈ O, (n : ℚ) - 4 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      have := hT0 Y
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y ∧
      ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) / 2 ≤ x Y := fun Y hY => by
    have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2
    have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
      exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
    have := div_le_div_of_nonneg_right h6 hu.le
    constructor <;> linarith
  have hOs : (n - 4 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => (hS0 Y hY).1
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : Exc N w n B
  · rw [ite_eq_left hexc, hsum]; nlinarith
  rw [ite_eq_right hexc, sub_zero, hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  -- two parts with three or more vertices are enough
  by_cases hbb : O.card = 2 ∧ ∀ Y ∈ O, 3 ≤ sz N Y
  · have h1 : (n : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      have := (hx Y (hOB hY)).three (hbb.2 Y hY)
      have := hT0 Y
      linarith
    rw [hbb.1] at h1; push_cast at h1
    linarith
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sing N B := by
    ext x
    simp only [hA, sing, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  by_cases hbig : 2 * n ≤ 3 * ∑ x ∈ A, w x
  · -- a large cut
    have h1 := H.cut A hbig (by rw [hAs]; exact not_lt.1 hexc)
    have h1' := cutZ N hSO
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
    have h4 : (4 * n * n : ℚ) ≤ 9 * ((cC N B S : ℚ) / u + ∑ Y ∈ O, (cT N B Y / u : ℚ)) + 9 * n := by
      have h3 : u * (4 * n * n) ≤ 9 * (cC N B S + ∑ Y ∈ O, cT N B Y) + 9 * (u * n) :=
        h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h1') _)
      have h3' : (u * (4 * n * n) : ℚ) ≤ 9 * (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) + 9 * (u * n) := by
        exact_mod_cast h3
      rw [← sum_div, ← add_div]
      have h5 : (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) = u * ((cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) / u) := by
        field_simp
      rw [h5] at h3'
      refine le_of_mul_le_mul_left (a := (u : ℚ)) ?_ hu
      linarith
    have hc0 : (0 : ℚ) ≤ cC N B S / u := by positivity
    rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
    · rw [card_eq_zero.1 h0, sum_empty] at h4 ⊢
      nlinarith
    · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
      rw [sum_singleton] at h4 ⊢
      rcases h23 Z (by simp) with h | h
      · have k1 := (hx Z (hOB (by simp))).two h
        have k2 := two_T H N (B := B) h
        nlinarith
      · have k1 := (hx Z (hOB (by simp))).three h
        nlinarith
    · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
      rw [sum_pair hne] at h4 ⊢
      have k1 := hx Z₁ (hOB (by simp))
      have k2 := hx Z₂ (hOB (by simp))
      rcases h23 Z₁ (by simp) with h | h <;> rcases h23 Z₂ (by simp) with h' | h'
      · have l1 := k1.two h
        have l2 := k2.two h'
        have l3 := two_T H N (B := B) h
        have l4 := two_T H N (B := B) h'
        nlinarith
      · have l1 := k1.two h
        have l2 := k2.three h'
        have l3 := two_T H N (B := B) h
        nlinarith
      · have l1 := k1.three h
        have l2 := k2.two h'
        have l4 := two_T H N (B := B) h'
        nlinarith
      · refine absurd ⟨h0, fun Y hY => ?_⟩ hbb
        rcases mem_insert.1 hY with rfl | hY
        · exact h
        · rwa [mem_singleton.1 hY]
  push Not at hbig
  exact pay_small H N hB3 hSO hdis hS (fun Y hY => by have := hO Y hY; omega) hj x (fun Y hY => hx Y (hSB hY)) hO6
    (fun Y hY h => by have := (hx Y (hOB hY)).three h; have := hT0 Y; linarith) hbig

/-- A huge part has more than `n/3` vertices of two points, and its loss is small. -/
lemma huge_X (h26 : 26 ≤ n) {Y : N.P} (h : Huge N n u Y) :
    n < 3 * pp N w Y ∧ hX N n u Y ≤ 2 * n - pp N w Y ∧
      (2 * pp N w Y ≤ n → 6 * hX N n u Y ≤ 7 * n) := by
  obtain ⟨h1, -, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (26 : ℚ) ≤ n := by exact_mod_cast h26
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hT : (0 : ℚ) ≤ tt N Y / u := by positivity
  obtain ⟨h4, h5⟩ := h
  have e0 : hX N n u Y = (tt N Y / u : ℚ) / 10 - gX N n u Y := by rw [hX, ite_eq_left ⟨h4, h5⟩]
  have h6 : 0 < hX N n u Y := by rw [e0]; linarith
  rw [gX] at e0 h5
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (pp_le (w := w) N Y)
  generalize hX N n u Y = h at *
  generalize pp N w Y = p at *
  rw [hs] at h1 h3 h4 h5 e0
  push_cast at h1 h3 h5 e0
  generalize (cL N Y / u : ℚ) = L at *
  generalize (cE N Y / u : ℚ) = E at *
  generalize (tt N Y / u : ℚ) = T at *
  generalize (cQ N Y / u : ℚ) = q at *
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hs0 : (0 : ℚ) ≤ s := by positivity
  have e : h = 2 * n - (n * s / 2 + p + 3 / 2 * (L + E) + 2 / 5 * T) := by
    rw [e0]; linarith
  have hs3 : s ≤ 3 := by
    by_contra hc
    have : (4 : ℚ) ≤ s := by exact_mod_cast (by omega : 4 ≤ s)
    nlinarith
  have hB : (n : ℚ) * (9 * s + 8 * p - 20) < 4 * ((s + 2 * p) * (s + 2 * p) - s - 4 * p) - 2 * p := by
    nlinarith
  have hns : (0 : ℚ) ≤ n * s := by positivity
  have k1 : n < 3 * p := by
    by_contra hc
    have hc' : (3 * p : ℚ) ≤ n := by exact_mod_cast not_lt.1 hc
    have hp5 : p ≤ 5 := by
      by_contra h7
      have h7' : (6 : ℚ) ≤ p := by exact_mod_cast (by omega : 6 ≤ p)
      interval_cases s <;> push_cast at hB <;> nlinarith
    clear e0 e h1 h3 h5
    interval_cases s <;> interval_cases p <;> first | omega | (push_cast at hB; linarith)
  have k1' : (n : ℚ) < 3 * p := by exact_mod_cast k1
  refine ⟨k1, by rw [e]; linarith, fun h2 => ?_⟩
  have h2' : (2 * p : ℚ) ≤ n := by exact_mod_cast h2
  rcases Nat.eq_zero_or_pos s with h7 | h7
  · subst h7
    push_cast at *
    have a1 : 5 * h ≤ 2 * n - p - 4 * n * (p - 2) + 8 * p * p - 8 * p := by nlinarith
    have a2 : (0 : ℚ) ≤ (3 * p - n) * (n - 2 * p) := mul_nonneg (by linarith) (by linarith)
    have a3 : (0 : ℚ) ≤ (n - 26) * (n - 2 * p) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · have : (1 : ℚ) ≤ s := by exact_mod_cast h7
    have : (n : ℚ) ≤ n * s := by nlinarith
    rw [e]; linarith

include N in
lemma no_normal (h26 : 26 ≤ n) : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (26 : ℚ) ≤ n := by exact_mod_cast h26
  choose x hx using fun Y => exists_share H N Y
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
    have := sum_le_sum fun B hB => pay H N h26 hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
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
  have hhu : ∀ Y ∈ 𝓗, _ := fun Y hY => huge_X H N h26 (mem_filter.1 hY).2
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
    have k1 : S.card • n ≤ ∑ Y ∈ S, (3 * pp N w Y - 1) :=
      card_nsmul_le_sum _ _ _ fun Y hY => by have := (hhu Y (hS hY)).1; omega
    have k1' : ∑ Y ∈ S, (3 * pp N w Y - 1) + ∑ Y ∈ S, 1 = 3 * ∑ Y ∈ S, pp N w Y := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun Y hY => by have := (hhu Y (hS hY)).1; omega
    rw [sum_const, hS3, smul_eq_mul] at k1'
    rw [hS3, smul_eq_mul] at k1
    have k2 : ∑ Y ∈ S, pp N w Y ≤ ∑ Y ∈ 𝓗, pp N w Y := sum_le_sum_of_subset hS
    omega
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
    have k2 : 3 * ∑ x ∈ (sing N B)ᶜ, w x < 2 * n := (mem_filter.1 hB).2
    have k3 : kk N w Y ≤ ∑ x ∈ (sing N B)ᶜ, w x := by
      refine sum_le_sum_of_subset fun y hy => mem_compl.2 fun h => ?_
      have k4 := (mem_filter.1 h).2.2
      have k5 := (mem_filter.1 hY).2.1
      rw [(mem_filter.1 hy).2] at k4
      omega
    have k4 := kk_eq H N Y
    have k5 := pp_le (w := w) N Y
    omega
  rcases E.eq_empty_or_nonempty with h0 | h0
  swap
  · rw [hEH h0, sum_empty] at main; nlinarith
  rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_add] at main
  have hp0 : ∀ Y : N.P, (0 : ℚ) ≤ pp N w Y := fun Y => by positivity
  rcases (by omega : 𝓗.card = 0 ∨ 𝓗.card = 1 ∨ 𝓗.card = 2) with h | h | h
  · rw [card_eq_zero.1 h, sum_empty] at main; linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    rw [hY, sum_singleton] at main
    have := (hhu Y (by rw [hY]; simp)).2.1
    have := hp0 Y
    linarith
  -- two huge parts
  obtain ⟨Y₁, Y₂, hne, hY⟩ := card_eq_two.1 h
  obtain ⟨a1, a2, a3⟩ := hhu Y₁ (by rw [hY]; simp)
  obtain ⟨b1, b2, b3⟩ := hhu Y₂ (by rw [hY]; simp)
  rw [hY, sum_pair hne] at main hpp
  have a1' : (n : ℚ) < 3 * pp N w Y₁ := by exact_mod_cast a1
  have b1' : (n : ℚ) < 3 * pp N w Y₂ := by exact_mod_cast b1
  rcases (by omega : 2 * pp N w Y₁ ≤ n ∨ 2 * pp N w Y₂ ≤ n) with h | h
  · have := a3 h; linarith
  · have := b3 h; linarith

omit H in
/-- **The tree.** -/
theorem SysS.exists_forest (H : SysS τ w n u) (h26 : 26 ≤ n) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normal H N h26

end

end ExplodeSharp
