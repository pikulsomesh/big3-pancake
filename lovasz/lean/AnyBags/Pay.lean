import AnyBags.Parts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Every block is paid by its parts, if many points are joined. A single part pays `1 - t/m`, where `t` counts its
triples in the block, a part with at most `z` points pays a little more than one half, and a larger one pays
`1 + t/2m`. -/

namespace AnyBags

universe u

open Finset HardCase
open Classical

variable {P Q T : Type u} [Fintype P] [Fintype Q] [Fintype T]
variable {tr : T → Finset P} {l d m : ℕ} {π : P → Q} {𝓑 : Finset (Finset Q)}

/-- the single parts of a block, the small ones and the large ones -/
noncomputable def si (π : P → Q) (B : Finset Q) : Finset Q := B.filter fun Y => (pt π Y).card = 1
noncomputable def sm (π : P → Q) (z : ℕ) (B : Finset Q) : Finset Q :=
  B.filter fun Y => 1 < (pt π Y).card ∧ (pt π Y).card ≤ z
noncomputable def la (π : P → Q) (z : ℕ) (B : Finset Q) : Finset Q := B.filter fun Y => z < (pt π Y).card

/-- the points of a set of parts -/
noncomputable def pts (π : P → Q) (S : Finset Q) : Finset P := univ.filter fun p => π p ∈ S

/-- the triples at the single parts of the block that are not in the block -/
noncomputable def cS (tr : T → Finset P) (π : P → Q) (m : ℕ) (B : Finset Q) : ℕ := ∑ Y ∈ si π B, (m - cI tr π B Y)

/-- the triples of the block at large parts -/
noncomputable def cL (tr : T → Finset P) (π : P → Q) (z : ℕ) (B : Finset Q) : ℕ := ∑ Y ∈ la π z B, cI tr π B Y

lemma mem_pts {S : Finset Q} {p : P} : p ∈ pts π S ↔ π p ∈ S := by simp [pts]

lemma card_pts (S : Finset Q) : (pts π S).card = ∑ Y ∈ S, (pt π Y).card := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := S) fun p hp => mem_pts.1 hp]
  refine sum_congr rfl fun Y hY => congrArg card (Finset.ext fun p => ?_)
  simp only [mem_filter, mem_pts, mem_pt]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩

lemma card_pts_si (B : Finset Q) : (pts π (si π B)).card = (si π B).card := by
  rw [card_pts, card_eq_sum_ones]
  exact sum_congr rfl fun Y hY => (mem_filter.1 hY).2

lemma card_pts_sm (z : ℕ) (B : Finset Q) : (pts π (sm π z B)).card ≤ z * (sm π z B).card := by
  rw [card_pts, mul_comm, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun Y hY => (mem_filter.1 hY).2.2

lemma disj_pts (z : ℕ) (B : Finset Q) : Disjoint (pts π (si π B)) (pts π (sm π z B)) :=
  disjoint_left.2 fun p h1 h2 => by
    have := (mem_filter.1 (mem_pts.1 h1)).2
    have := (mem_filter.1 (mem_pts.1 h2)).2
    omega

/-- A sum over the points of the single parts. -/
lemma sum_si (B : Finset Q) (f : Q → ℕ) : ∑ x ∈ pts π (si π B), f (π x) = ∑ Y ∈ si π B, f Y := by
  rw [← sum_fiberwise_of_maps_to (s := pts π (si π B)) (t := si π B) (g := π) fun p hp => mem_pts.1 hp]
  refine sum_congr rfl fun Y hY => ?_
  have h1 : (pts π (si π B)).filter (fun p => π p = Y) = pt π Y := by
    ext p; simp only [mem_filter, mem_pts, mem_pt]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
  rw [h1, sum_congr rfl fun p hp => by rw [mem_pt.1 hp], sum_const, (mem_filter.1 hY).2, one_smul]

section
variable (H : Tri tr l d m) (K : Blk tr π 𝓑)

/-- the triples at a single point that are not in the block -/
lemma Tri.out_eq (H : Tri tr l d m) {B : Finset Q} {x : P} (hx : x ∈ pts π (si π B)) :
    ((At tr x).filter fun t => ¬ ((im tr π t).card = 3 ∧ im tr π t ⊆ B)).card = m - cI tr π B (π x) := by
  have h1 := card_filter_add_card_filter_not (s := At tr x) fun t => (im tr π t).card = 3 ∧ im tr π t ⊆ B
  rw [H.deg] at h1
  have h2 : ((At tr x).filter fun t => (im tr π t).card = 3 ∧ im tr π t ⊆ B) =
      univ.filter fun t => (im tr π t).card = 3 ∧ im tr π t ⊆ B ∧ π x ∈ im tr π t := by
    ext t
    simp only [mem_filter, mem_At, mem_univ, true_and, mem_im]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, x, h1, rfl⟩
    · rintro ⟨h2, h3, p, h1, h4⟩
      obtain ⟨q, hq⟩ := card_eq_one.1 (mem_filter.1 (mem_pts.1 hx)).2
      have h5 : p ∈ pt π (π x) := mem_pt.2 h4
      have h6 : x ∈ pt π (π x) := mem_pt.2 rfl
      rw [hq, mem_singleton] at h5 h6
      exact ⟨h6 ▸ h5 ▸ h1, h2, h3⟩
  rw [h2] at h1
  change cI tr π B (π x) + _ = m at h1
  omega

/-- a point whose part is in the block is single, small or large -/
lemma three_kinds (K : Blk tr π 𝓑) (z : ℕ) {B : Finset Q} {q : P} (hq : π q ∈ B)
    (h : q ∉ pts π (si π B) ∪ pts π (sm π z B)) : π q ∈ la π z B := by
  rw [mem_union, mem_pts, mem_pts, si, sm, mem_filter, mem_filter] at h
  have := K.pt_pos (π q)
  refine mem_filter.2 ⟨hq, ?_⟩
  by_contra h1
  rcases Nat.lt_or_ge 1 (pt π (π q)).card with h2 | h2
  · exact h (Or.inr ⟨hq, h2, by omega⟩)
  · exact h (Or.inl ⟨hq, by omega⟩)

lemma Tri.inc_le (H : Tri tr l d m) (K : Blk tr π 𝓑) {z : ℕ} (hz : 1 ≤ z) (B : Finset Q) :
    ∑ x ∈ pts π (si π B), inc tr (pts π (si π B) ∪ pts π (sm π z B))ᶜ x ≤ cS tr π m B + 2 * cL tr π z B := by
  set X := pts π (si π B) with hX
  set U := (X ∪ pts π (sm π z B))ᶜ with hU
  have h1 : ∀ x ∈ X, inc tr U x ≤ (m - cI tr π B (π x)) +
      ∑ Y ∈ la π z B, ∑ t, if ((im tr π t).card = 3 ∧ im tr π t ⊆ B ∧ Y ∈ im tr π t) ∧ x ∈ tr t then 1 else 0 := by
    intro x hx
    rw [← H.out_eq hx, inc]
    refine le_trans (b := (((At tr x).filter fun t => ¬ ((im tr π t).card = 3 ∧ im tr π t ⊆ B)) ∪
      (la π z B).biUnion fun Y => univ.filter fun t =>
        ((im tr π t).card = 3 ∧ im tr π t ⊆ B ∧ Y ∈ im tr π t) ∧ x ∈ tr t).card) (card_le_card fun t ht => ?_)
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans (le_of_eq ?_)) _))
    · obtain ⟨h2, q, hq, hqU⟩ := mem_filter.1 ht
      rw [mem_union, mem_filter, mem_biUnion]
      by_cases h3 : (im tr π t).card = 3 ∧ im tr π t ⊆ B
      · refine Or.inr ⟨π q, three_kinds K z (h3.2 (mem_im.2 ⟨q, hq, rfl⟩)) (mem_compl.1 hqU), ?_⟩
        exact mem_filter.2 ⟨mem_univ _, ⟨h3.1, h3.2, mem_im.2 ⟨q, hq, rfl⟩⟩, mem_At.1 h2⟩
      · exact Or.inl ⟨h2, h3⟩
    · exact sum_congr rfl fun Y _ => card_filter _ _
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_si B fun Y => m - cI tr π B Y, cS]
  refine Nat.add_le_add_left ?_ _
  rw [sum_comm, cL, mul_sum]
  refine sum_le_sum fun Y hY => ?_
  rw [sum_comm, cI, card_filter, mul_sum]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (im tr π t).card = 3 ∧ im tr π t ⊆ B ∧ Y ∈ im tr π t
  · obtain ⟨q, hq, hqY⟩ := mem_im.1 h.2.2
    simp only [h, and_self, true_and, if_true]
    rw [← card_filter]
    have h2 : (X.filter fun x => x ∈ tr t) ⊆ (tr t).erase q := fun x hx => by
      obtain ⟨h3, h4⟩ := mem_filter.1 hx
      refine mem_erase.2 ⟨?_, h4⟩
      rintro rfl
      have h5 := (mem_filter.1 (mem_pts.1 h3)).2
      have h6 := (mem_filter.1 hY).2
      have h7 := (mem_filter.1 hY).1
      rw [hqY] at h5
      omega
    have := card_le_card h2
    rw [card_erase_of_mem hq, H.card3] at this; omega
  · rw [if_neg h, mul_zero]
    exact le_of_eq (sum_eq_zero fun x _ => if_neg fun h' => h h'.1)

/-- Triples that leave the single parts of a block without small parts. -/
lemma Tri.cross_le (H : Tri tr l d m) (K : Blk tr π 𝓑) (z : ℕ) (B : Finset Q) (h0 : sm π z B = ∅) :
    (univ.filter fun t => (∃ p ∈ tr t, p ∈ pts π (si π B)) ∧ ∃ p ∈ tr t, p ∉ pts π (si π B)).card ≤
      cS tr π m B + cL tr π z B := by
  set X := pts π (si π B) with hX
  have h1 : cS tr π m B = ∑ x ∈ X, ((At tr x).filter fun t => ¬ ((im tr π t).card = 3 ∧ im tr π t ⊆ B)).card := by
    rw [sum_congr rfl fun x hx => H.out_eq (π := π) (B := B) hx, sum_si B fun Y => m - cI tr π B Y, cS]
  rw [h1]
  let F₁ : P → Finset T := fun x => (At tr x).filter fun t => ¬ ((im tr π t).card = 3 ∧ im tr π t ⊆ B)
  let F₂ : Q → Finset T := fun Y => univ.filter fun t => (im tr π t).card = 3 ∧ im tr π t ⊆ B ∧ Y ∈ im tr π t
  refine le_trans (b := (X.biUnion F₁ ∪ (la π z B).biUnion F₂).card) (card_le_card fun t ht => ?_)
    ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  obtain ⟨-, ⟨p, hp, hpX⟩, q, hq, hqX⟩ := mem_filter.1 ht
  rw [mem_union, mem_biUnion, mem_biUnion]
  by_cases h3 : (im tr π t).card = 3 ∧ im tr π t ⊆ B
  · have h4 : π q ∈ im tr π t := mem_im.2 ⟨q, hq, rfl⟩
    refine Or.inr ⟨π q, three_kinds K z (h3.2 h4) ?_, mem_filter.2 ⟨mem_univ _, h3.1, h3.2, h4⟩⟩
    rw [h0, mem_union, not_or]; exact ⟨hqX, by simp [pts]⟩
  · exact Or.inl ⟨p, hpX, mem_filter.2 ⟨mem_At.2 hp, h3⟩⟩

/-- the payment of a part to a block -/
noncomputable def pay (tr : T → Finset P) (π : P → Q) (d m z : ℕ) (B : Finset Q) (Y : Q) : ℚ :=
  if (pt π Y).card = 1 then 1 - cI tr π B Y / m
  else if (pt π Y).card ≤ z then 1 / 2 + (z + 1) / (2 * d) else 1 + cI tr π B Y / (2 * m)

lemma Tri.cI_le (H : Tri tr l d m) {B : Finset Q} {Y : Q} (hY : (pt π Y).card = 1) : cI tr π B Y ≤ m := by
  rw [← H.single_deg hY]
  exact le_trans (card_le_card fun t ht => by
    obtain ⟨-, h1, -, h3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h1, h3⟩) (Nat.le_add_left _ _)

lemma Tri.sum_pay (H : Tri tr l d m) (K : Blk tr π 𝓑) {z : ℕ} (hz : 1 ≤ z) (hm : 0 < m) (B : Finset Q) :
    ∑ Y ∈ B, pay tr π d m z B Y = cS tr π m B / m + (sm π z B).card * (1 / 2 + (z + 1) / (2 * d) : ℚ) +
      (la π z B).card + cL tr π z B / (2 * m) ∧ (si π B).card + (sm π z B).card + (la π z B).card = B.card := by
  have d1 : Disjoint (si π B) (sm π z B) := disjoint_left.2 fun Y h1 h2 => by
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
  have d2 : Disjoint (si π B ∪ sm π z B) (la π z B) := disjoint_left.2 fun Y h1 h2 => by
    have h3 := (mem_filter.1 h2).2
    rcases mem_union.1 h1 with h | h <;> have := (mem_filter.1 h).2 <;> omega
  have e : B = (si π B ∪ sm π z B) ∪ la π z B := by
    ext Y
    simp only [si, sm, la, mem_union, mem_filter]
    have := K.pt_pos Y
    constructor
    · intro h
      by_cases h1 : (pt π Y).card = 1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      by_cases h2 : (pt π Y).card ≤ z
      · exact Or.inl (Or.inr ⟨h, by omega, h2⟩)
      · exact Or.inr ⟨h, by omega⟩
    · tauto
  have m0 : (m : ℚ) ≠ 0 := by positivity
  constructor
  · rw [sum_congr (g := fun Y => pay tr π d m z B Y) e fun _ _ => rfl, sum_union d2, sum_union d1]
    have h1 : ∑ Y ∈ si π B, pay tr π d m z B Y = cS tr π m B / m := by
      rw [cS, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun Y hY => ?_
      have hY := (mem_filter.1 hY).2
      rw [pay, if_pos hY, Nat.cast_sub (H.cI_le hY), sub_div, div_self m0]
    have h2 : ∑ Y ∈ sm π z B, pay tr π d m z B Y = (sm π z B).card * (1 / 2 + (z + 1) / (2 * d) : ℚ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun Y hY => ?_
      have hY := (mem_filter.1 hY).2
      rw [pay, if_neg (by omega), if_pos hY.2]
    have h3 : ∑ Y ∈ la π z B, pay tr π d m z B Y = (la π z B).card + cL tr π z B / (2 * m) := by
      rw [cL, Nat.cast_sum, sum_div, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
      refine sum_congr rfl fun Y hY => ?_
      have hY := (mem_filter.1 hY).2
      rw [pay, if_neg (by omega), if_neg (by omega), Nat.cast_one]
    rw [h1, h2, h3]; ring
  · conv_rhs => rw [e]
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1]

/-- Few points outside: the joined points are in small parts of the block. -/
lemma Blk.out_ge (K : Blk tr π 𝓑) (z : ℕ) (B : Finset Q) (hL : la π z B = ∅) :
    Fintype.card P ≤ Fintype.card Q + (pts π (si π B) ∪ pts π (sm π z B))ᶜ.card + (sm π z B).card * (z - 1) := by
  have h1 : Fintype.card P = ∑ Y : Q, (pt π Y).card := by
    have := card_pts (π := π) univ
    rw [← this, ← card_univ]; exact congrArg card (Finset.ext fun p => by simp [mem_pts])
  have h2 : ∑ Y : Q, (pt π Y).card ≤ ∑ Y : Q, (1 + ((if Y ∈ B then 0 else (pt π Y).card) +
      if Y ∈ sm π z B then z - 1 else 0)) := by
    refine sum_le_sum fun Y _ => ?_
    by_cases hY : Y ∈ B
    · by_cases h3 : Y ∈ sm π z B
      · have := (mem_filter.1 h3).2; simp only [hY, h3, if_true]; omega
      · have h4 : ¬ z < (pt π Y).card := fun h => by
          have : Y ∈ la π z B := mem_filter.2 ⟨hY, h⟩
          rw [hL] at this; exact notMem_empty _ this
        have h5 : ¬ (1 < (pt π Y).card ∧ (pt π Y).card ≤ z) := fun h => h3 (mem_filter.2 ⟨hY, h⟩)
        simp only [hY, h3, if_true, if_false]; omega
    · simp only [hY, if_false]; omega
  have h3 : ∑ Y : Q, (if Y ∈ B then 0 else (pt π Y).card) ≤ (pts π (si π B) ∪ pts π (sm π z B))ᶜ.card := by
    have : ∑ Y : Q, (if Y ∈ B then 0 else (pt π Y).card) = (pts π Bᶜ).card := by
      rw [card_pts, ← sum_filter_add_sum_filter_not univ (· ∈ Bᶜ)]
      rw [sum_eq_zero (s := univ.filter fun Y => ¬ Y ∈ Bᶜ) fun Y hY => if_pos (by simpa using hY), add_zero]
      refine sum_congr (by ext; simp) fun Y hY => if_neg (by simpa using hY)
    rw [this]
    refine card_le_card fun p hp => ?_
    rw [mem_pts, mem_compl] at hp
    simp only [mem_compl, mem_union, mem_pts, si, sm, mem_filter]; tauto
  have h4 : ∑ Y : Q, (if Y ∈ sm π z B then z - 1 else 0) = (sm π z B).card * (z - 1) := by
    rw [← sum_filter, sum_const, smul_eq_mul]; congr 2; ext; simp
  rw [sum_add_distrib, sum_add_distrib, h4, sum_const, card_univ, smul_eq_mul, mul_one] at h2
  omega

/-- **Every block is paid.** -/
lemma Tri.block_paid (H : Tri tr l d m) (K : Blk tr π 𝓑) {z : ℕ} (hz : 2 ≤ z) (hzd : 6 * z ≤ d)
    (hM : Fintype.card Q + 3 * z ≤ Fintype.card P + 1) {B : Finset Q} (hB : B ∈ 𝓑) :
    (B.card : ℚ) ≤ wt B.card + ∑ Y ∈ B, pay tr π d m z B Y := by
  have l0 := H.l0
  have dl := H.dl
  have m0 : 0 < m := by
    have : 0 < l * d := Nat.mul_pos l0 (by omega)
    omega
  obtain ⟨e1, e2⟩ := H.sum_pay K (by omega : 1 ≤ z) m0 B
  have h3 := K.three B hB
  rw [e1]
  set s := (si π B).card with hs
  set β := (sm π z B).card with hβ
  set L := (la π z B).card with hL
  set X := pts π (si π B) with hX
  set W := pts π (sm π z B) with hW
  have hXs : X.card = s := card_pts_si B
  have hWβ : W.card ≤ z * β := card_pts_sm z B
  have hinc := H.inc_le K (by omega : 1 ≤ z) B
  have hU2 : β ≤ 3 → 2 ≤ (X ∪ W)ᶜ.card := by
    intro hb
    by_cases h0 : la π z B = ∅
    · have h4 := K.out_ge z B h0
      rw [← hβ, ← hX, ← hW] at h4
      have h5 : β * (z - 1) ≤ 3 * (z - 1) := Nat.mul_le_mul_right _ hb
      omega
    · obtain ⟨Y, hY⟩ := nonempty_iff_ne_empty.2 h0
      have h5 : pt π Y ⊆ (X ∪ W)ᶜ := fun p hp => by
        have h6 := (mem_filter.1 hY).2
        rw [← mem_pt.1 hp] at h6
        simp only [hX, hW, mem_compl, mem_union, mem_pts, si, sm, mem_filter]; omega
      have := card_le_card h5
      have := (mem_filter.1 hY).2
      omega
  have hU3 : β = 0 → 3 ≤ Xᶜ.card := by
    intro hb
    have hW0 : X ∪ W = X := by
      have : W = ∅ := card_eq_zero.1 (by rw [hb] at hWβ; omega)
      rw [this, union_empty]
    by_cases h0 : la π z B = ∅
    · have h4 := K.out_ge z B h0
      rw [← hβ, hb, ← hX, ← hW, hW0] at h4; omega
    · obtain ⟨Y, hY⟩ := nonempty_iff_ne_empty.2 h0
      have h5 : pt π Y ⊆ Xᶜ := fun p hp => by
        have h6 := (mem_filter.1 hY).2
        rw [← mem_pt.1 hp] at h6
        simp only [hX, mem_compl, mem_pts, si, mem_filter]; omega
      have := card_le_card h5
      have := (mem_filter.1 hY).2
      omega
  -- in units of `m`
  have mq : (0 : ℚ) < m := by exact_mod_cast m0
  have dq : (0 : ℚ) < d := by have : 0 < d := by omega
                              exact_mod_cast this
  have lq : (0 : ℚ) < l := by exact_mod_cast l0
  have dlq : (l : ℚ) * d = 2 * m := by exact_mod_cast dl
  have ld : (l : ℚ) / m = 2 / d := by rw [div_eq_div_iff mq.ne' dq.ne', dlq]
  set σ : ℚ := cS tr π m B / m with hσ
  set τ : ℚ := cL tr π z B / m with hτ
  have hτ2 : (cL tr π z B : ℚ) / (2 * m) = τ / 2 := by rw [hτ]; field_simp
  have σ0 : 0 ≤ σ := by positivity
  have τ0 : 0 ≤ τ := by positivity
  set η : ℚ := 1 / d with hη
  have η0 : 0 < η := by positivity
  set ζ : ℚ := z * η with hζ
  have ζ6 : 6 * ζ ≤ 1 := by
    have : (6 * z : ℚ) ≤ d := by exact_mod_cast hzd
    rw [hζ, hη, mul_one_div, ← mul_div_assoc, div_le_one dq]; exact this
  have ηζ : 2 * η ≤ ζ := by
    have : (2 : ℚ) ≤ z := by exact_mod_cast hz
    exact mul_le_mul_of_nonneg_right this η0.le
  have hh : (1 / 2 + (z + 1) / (2 * d) : ℚ) = 1 / 2 + (ζ + η) / 2 := by rw [hζ, hη]; field_simp
  rw [hτ2, hh]
  have hWq : (W.card : ℚ) * η ≤ β * ζ := by
    have : (W.card : ℚ) ≤ z * β := by exact_mod_cast hWβ
    calc (W.card : ℚ) * η ≤ z * β * η := mul_le_mul_of_nonneg_right this η0.le
      _ = β * ζ := by rw [hζ]; ring
  have N : 2 ≤ s → β ≤ 3 → 2 ≤ σ + 2 * τ + 2 * (β * ζ + η) := by
    intro h4 h5
    have h6 := (H.inc_sum (disj_pts z B) (by rw [← hX, hXs]; exact h4) (hU2 h5)).trans
      (Nat.add_le_add_right hinc _)
    have h7 : (l * d : ℚ) ≤ cS tr π m B + 2 * cL tr π z B + l * (W.card + 1) := by exact_mod_cast h6
    have h8 : (l * d : ℚ) / m ≤ (cS tr π m B + 2 * cL tr π z B + l * (W.card + 1)) / m :=
      div_le_div_of_nonneg_right h7 mq.le
    have h9 : (l * d : ℚ) / m = 2 := by rw [dlq]; field_simp
    have h10 : (cS tr π m B + 2 * cL tr π z B + l * (W.card + 1) : ℚ) / m =
        σ + 2 * τ + (l / m) * (W.card + 1) := by rw [hσ, hτ]; field_simp
    rw [h9, h10, ld] at h8
    have h11 : (2 : ℚ) / d * (W.card + 1) = 2 * (W.card * η + η) := by rw [hη]; ring
    linarith
  have N1 : s = 1 → 2 ≤ 2 * σ + 4 * τ + 2 * (β * ζ) := by
    intro h4
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < X.card)
    have h5 := H.inc_one (W := W) hx
    have h6 : inc tr (X ∪ W)ᶜ x ≤ ∑ x ∈ X, inc tr (X ∪ W)ᶜ x := single_le_sum (fun _ _ => Nat.zero_le _) hx
    rw [hXs, h4, mul_add, mul_add] at h5
    have h7 : l * d ≤ 2 * cS tr π m B + 4 * cL tr π z B + l * W.card := by
      have := h6.trans hinc; omega
    have h7 : (l * d : ℚ) ≤ 2 * cS tr π m B + 4 * cL tr π z B + l * W.card := by exact_mod_cast h7
    have h8 := div_le_div_of_nonneg_right h7 mq.le
    have h9 : (l * d : ℚ) / m = 2 := by rw [dlq]; field_simp
    have h10 : (2 * cS tr π m B + 4 * cL tr π z B + l * W.card : ℚ) / m =
        2 * σ + 4 * τ + (l / m) * W.card := by rw [hσ, hτ]; field_simp
    rw [h9, h10, ld] at h8
    have h11 : (2 : ℚ) / d * W.card = 2 * (W.card * η) := by rw [hη]; ring
    linarith
  have C : 3 ≤ s → β = 0 → 2 ≤ σ + τ := by
    intro h4 h5
    have h6 := (H.cut X (by omega) (hU3 h5)).trans (H.cross_le K z B (card_eq_zero.1 h5))
    have h7 : (2 * m : ℚ) ≤ cS tr π m B + cL tr π z B := by exact_mod_cast h6
    have h8 := div_le_div_of_nonneg_right h7 mq.le
    rwa [mul_div_assoc, div_self mq.ne', add_div, mul_one] at h8
  have hsum : (s : ℚ) + β + L = B.card := by exact_mod_cast e2
  have hβ0 : (0 : ℚ) ≤ β := by positivity
  have hw : B.card ≤ wt B.card + 2 ∧ (B.card % 2 = 1 → B.card ≤ wt B.card + 1) := by unfold wt; omega
  have big : 2 ≤ σ + β * (1 / 2 + (ζ + η) / 2) + L + τ / 2 →
      (B.card : ℚ) ≤ wt B.card + (σ + β * (1 / 2 + (ζ + η) / 2) + L + τ / 2) := by
    intro h
    have : (B.card : ℚ) ≤ wt B.card + 2 := by exact_mod_cast hw.1
    linarith
  have odd : B.card % 2 = 1 → 1 ≤ σ + β * (1 / 2 + (ζ + η) / 2) + L + τ / 2 →
      (B.card : ℚ) ≤ wt B.card + (σ + β * (1 / 2 + (ζ + η) / 2) + L + τ / 2) := by
    intro h' h
    have : (B.card : ℚ) ≤ wt B.card + 1 := by exact_mod_cast hw.2 h'
    linarith
  by_cases b4 : 4 ≤ β
  · have : (4 : ℚ) ≤ β := by exact_mod_cast b4
    refine big ?_
    nlinarith [mul_nonneg hβ0 (add_nonneg (by positivity : 0 ≤ ζ) η0.le), (Nat.cast_nonneg L : (0 : ℚ) ≤ L)]
  by_cases l2 : 2 ≤ L
  · have : (2 : ℚ) ≤ L := by exact_mod_cast l2
    refine big ?_
    nlinarith [mul_nonneg hβ0 (add_nonneg (by positivity : 0 ≤ ζ) η0.le)]
  have hb : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by omega
  have hl : L = 0 ∨ L = 1 := by omega
  have tL : L = 0 → τ = 0 := by
    intro h; rw [hτ, cL, card_eq_zero.1 h]; simp
  clear_value σ τ η ζ
  rcases Nat.mod_two_eq_zero_or_one B.card with hp | hp
  · refine big ?_
    rcases hl with hl | hl <;> [have t0 := tL hl; skip] <;> rcases hb with hb | hb | hb | hb
    · have := C (by omega) hb
      rw [hl, hb]; push_cast; linarith
    · have := N (by omega) (by omega)
      rw [hb] at this; rw [hl, hb]; push_cast at *; linarith
    · have := N (by omega) (by omega)
      rw [hb] at this; rw [hl, hb]; push_cast at *; linarith
    · by_cases s1 : s = 1
      · have := N1 s1
        rw [hb] at this; rw [hl, hb]; push_cast at *; linarith
      · have := N (by omega) (by omega)
        rw [hb] at this; rw [hl, hb]; push_cast at *; linarith
    · have := C (by omega) hb
      rw [hl, hb]; push_cast; linarith
    · have := N (by omega) (by omega)
      rw [hb] at this; rw [hl, hb]; push_cast at *; linarith
    · rw [hl, hb]; push_cast; linarith
    · rw [hl, hb]; push_cast; linarith
  · refine odd hp ?_
    rcases hl with hl | hl <;> [have t0 := tL hl; skip] <;> rcases hb with hb | hb | hb | hb
    · have := C (by omega) hb
      rw [hl, hb]; push_cast; linarith
    · have := N (by omega) (by omega)
      rw [hb] at this; rw [hl, hb]; push_cast at *; linarith
    · rw [hl, hb]; push_cast; linarith
    · rw [hl, hb]; push_cast; linarith
    all_goals
      have hp : 0 ≤ (β : ℚ) * (1 / 2 + (ζ + η) / 2) := mul_nonneg hβ0 (by linarith)
      rw [hl]; push_cast; linarith

end

end AnyBags
