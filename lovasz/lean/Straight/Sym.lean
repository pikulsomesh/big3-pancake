import Straight.Vertex
import Straight.Main

/-! A count that uses the symmetry of the points (`STRAIGHT.md`, section 5, Lemma 3): the hexagons
whose three points are neighbours of `P₀`, and the common neighbours of the points of a hexagon at
`P₀`. -/

namespace Straight

universe u

open Finset HardCase ExplodeSharp
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q]

/-- Two points with a common hexagon. -/
def Nb (Z : Hexes E) (pt : E → Q) (p q : Q) : Prop :=
  p ≠ q ∧ ∃ x, p ∈ tri Z pt x ∧ q ∈ tri Z pt x

/-- The common neighbours of the three points of a hexagon. -/
noncomputable def tn (Z : Hexes E) (pt : E → Q) (x : E) : Finset Q :=
  univ.filter fun q => ∀ r ∈ tri Z pt x, Nb Z pt q r

variable {Z : Hexes E} {pt : E → Q} {n : ℕ} {cr : E → Prop} {Γ : Type*} [Group Γ] [MulAction Γ Q]
  {P₀ : Q}

lemma Nb.symm {p q : Q} (h : Nb Z pt p q) : Nb Z pt q p :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩

section
variable (H : PS Z pt n) (S : Symm Z pt cr n Γ)
include H

lemma nb_iff {p q : Q} : Nb Z pt p q ↔ ∃ r, Pr Z pt p q r := by
  constructor
  · rintro ⟨h, x, h1, h2⟩
    obtain ⟨y, -, h3, h4, -⟩ := H.flag2 h1 h2 h
    exact ⟨_, y, h3, h4.symm, rfl⟩
  · rintro ⟨r, x, rfl, rfl, rfl⟩
    exact ⟨(H.pα x).symm, x, by simp [tri], by simp [tri]⟩

omit H in
include S in
lemma nb_smul (γ : Γ) {p q : Q} (h : Nb Z pt p q) : Nb Z pt (γ • p) (γ • q) := by
  obtain ⟨h, x, h1, h2⟩ := h
  obtain ⟨σ, hσ⟩ := S.act γ
  exact ⟨fun h' => h (smul_left_cancel γ h'), σ x, by rw [hσ]; exact mem_image_of_mem _ h1,
    by rw [hσ]; exact mem_image_of_mem _ h2⟩

omit H in
include S in
lemma nb_smul_iff (γ : Γ) {p q : Q} : Nb Z pt (γ • p) (γ • q) ↔ Nb Z pt p q :=
  ⟨fun h => by have := nb_smul S γ⁻¹ h; rwa [inv_smul_smul, inv_smul_smul] at this, nb_smul S γ⟩

omit H in
include S in
lemma tn_smul (γ : Γ) {σ : Equiv.Perm E} (hσ : ∀ x, tri Z pt (σ x) = (tri Z pt x).image (γ • ·))
    (x : E) : tn Z pt (σ x) = (tn Z pt x).image (γ • ·) := by
  ext q
  simp only [tn, mem_filter, mem_univ, true_and, hσ, mem_image]
  constructor
  · intro h
    refine ⟨γ⁻¹ • q, fun r hr => ?_, smul_inv_smul _ _⟩
    have := h _ ⟨r, hr, rfl⟩
    rwa [← smul_inv_smul γ q, nb_smul_iff S] at this
  · rintro ⟨q, h, rfl⟩ _ ⟨r, hr, rfl⟩
    exact nb_smul S γ (h r hr)

include S in
/-- **The count.** Both sides are the same for every point, and their sums over all points agree. -/
lemma tn_count (p : Q) : ∑ x ∈ univ.filter (fun x => p ∈ tri Z pt x), (tn Z pt x).card =
    3 * (univ.filter fun x => p ∈ tn Z pt x).card := by
  have hpre := H.toCircles.pretransitive S
  have hne : Nonempty Q := ⟨p⟩
  -- both sides do not depend on the point
  have h1 : ∀ q, ∑ x ∈ univ.filter (fun x => q ∈ tri Z pt x), (tn Z pt x).card =
      ∑ x ∈ univ.filter (fun x => p ∈ tri Z pt x), (tn Z pt x).card := by
    intro q
    obtain ⟨γ, rfl⟩ := hpre.exists_smul_eq p q
    obtain ⟨σ, hσ⟩ := S.act γ
    refine (sum_equiv σ (fun x => ?_) fun x _ => ?_).symm
    · simp only [mem_filter, mem_univ, true_and, hσ, mem_image]
      exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨r, hr, h⟩ => smul_left_cancel γ h ▸ hr⟩
    · rw [tn_smul S γ hσ, card_image_of_injective _ (MulAction.injective γ)]
  have h2 : ∀ q, (univ.filter fun x => q ∈ tn Z pt x).card =
      (univ.filter fun x => p ∈ tn Z pt x).card := by
    intro q
    obtain ⟨γ, rfl⟩ := hpre.exists_smul_eq p q
    obtain ⟨σ, hσ⟩ := S.act γ
    refine (card_equiv σ fun x => ?_).symm
    simp only [mem_filter, mem_univ, true_and, tn_smul S γ hσ, mem_image]
    exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨r, hr, h⟩ => smul_left_cancel γ h ▸ hr⟩
  -- the sums over all points agree
  have h3 : ∑ q, ∑ x ∈ univ.filter (fun x => q ∈ tri Z pt x), (tn Z pt x).card =
      3 * ∑ q, (univ.filter fun x => q ∈ tn Z pt x).card := by
    have e1 : ∑ q, ∑ x ∈ univ.filter (fun x => q ∈ tri Z pt x), (tn Z pt x).card =
        ∑ x, ∑ _q ∈ tri Z pt x, (tn Z pt x).card :=
      sum_comm' fun q x => by simp
    have e2 : ∑ q, (univ.filter fun x => q ∈ tn Z pt x).card = ∑ x, (tn Z pt x).card := by
      simp only [card_eq_sum_ones]
      exact sum_comm' fun q x => by simp
    rw [e1, e2, mul_sum]
    exact sum_congr rfl fun x _ => by rw [sum_const, H.tri_card, smul_eq_mul]
  rw [sum_congr rfl fun q _ => h1 q, sum_congr rfl fun q _ => h2 q, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul] at h3
  have h4 : 0 < (univ : Finset Q).card := card_pos.2 ⟨p, mem_univ _⟩
  exact Nat.eq_of_mul_eq_mul_left h4 (by rw [h3]; ring)

/-- The vertices with two points are the pairs of neighbours of `P₀`. -/
lemma ww_two {A : VV Z pt P₀} {p : Q} (hp : p ∈ A.1) : ww A = 2 ↔ Nb Z pt P₀ p := by
  rw [nb_iff H]
  rcases V_cases H A with h | h
  · exact ⟨fun h' => by omega, fun h' => absurd h' (h.2 p hp)⟩
  · exact ⟨fun _ => h.2 p hp, fun _ => h.1⟩

/-- A hexagon at `P₀` for every vertex with two points. -/
lemma exists_hex {A : VV Z pt P₀} (hA : ww A = 2) : ∃ x, tri Z pt x = insert P₀ A.1 := by
  obtain ⟨p, hp⟩ := V_nonempty A
  obtain ⟨q, hq⟩ := (nb_iff H).1 ((ww_two H hp).1 hA)
  obtain ⟨g, hg⟩ := hq.exTri
  refine ⟨g, ?_⟩
  rw [hg, (mem_V H hp).2]
  congr 1; ext r
  rw [mem_cls, mem_insert, mem_singleton]
  exact or_congr_right ⟨fun h => h ▸ hq, fun h => h.unique H hq⟩

/-- Two vertices with two points each: if they have `c` common hexagons, then at least `c - 2` points
of the second are neighbours of both points of the first. -/
lemma common_le {A B : VV Z pt P₀} (hAB : A ≠ B) (hA : ww A = 2) (hB : ww B = 2) :
    (univ.filter fun t : TT Z pt P₀ => A ∈ tv t ∧ B ∈ tv t).card ≤
      12 + 6 * (B.1.filter fun q => ∀ r ∈ A.1, Nb Z pt q r).card := by
  have hmem : ∀ (A : VV Z pt P₀) (t : TT Z pt P₀), A ∈ tv t ↔ ∃ p ∈ tri Z pt t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  -- a common hexagon of two points
  have h1 : ∀ q ∈ B.1, ∀ r ∈ A.1, (univ.filter fun t : TT Z pt P₀ => q ∈ tri Z pt t.1 ∧
      r ∈ tri Z pt t.1).card ≤ if Nb Z pt q r then 6 else 0 := by
    intro q hq r hr
    have hne : q ≠ r := fun h => hAB (V_eq H hr (h ▸ hq))
    split_ifs with h
    · refine le_trans ?_ (H.cod_le hne)
      rw [cardT (P := fun g => q ∈ tri Z pt g ∧ r ∈ tri Z pt g) _ inferInstance, cod]
      exact card_le_card fun g hg => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun t _ h' => h ⟨hne, t.1, h'⟩
  have h2 : (univ.filter fun t : TT Z pt P₀ => A ∈ tv t ∧ B ∈ tv t).card ≤
      ∑ q ∈ B.1, ∑ r ∈ A.1, if Nb Z pt q r then 6 else 0 := by
    refine le_trans ?_ (sum_le_sum fun q hq => sum_le_sum fun r hr => h1 q hq r hr)
    refine le_trans ?_ (sum_le_sum fun q _ => card_biUnion_le)
    refine le_trans ?_ card_biUnion_le
    refine card_le_card fun t ht => ?_
    obtain ⟨-, ha, hb⟩ := mem_filter.1 ht
    obtain ⟨r, hr, hrA⟩ := (hmem _ _).1 ha
    obtain ⟨q, hq, hqB⟩ := (hmem _ _).1 hb
    exact mem_biUnion.2 ⟨q, hqB, mem_biUnion.2 ⟨r, hrA, mem_filter.2 ⟨mem_univ _, hq, hr⟩⟩⟩
  refine h2.trans ?_
  have h3 : ∀ q ∈ B.1, (∑ r ∈ A.1, if Nb Z pt q r then 6 else 0) ≤
      6 + if ∀ r ∈ A.1, Nb Z pt q r then 6 else 0 := by
    intro q _
    obtain ⟨r, r', hne, hr⟩ := card_eq_two.1 hA
    rw [hr, sum_pair hne]
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    by_cases h4 : Nb Z pt q r <;> by_cases h5 : Nb Z pt q r' <;> simp [h4, h5]
  refine (sum_le_sum h3).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, show B.1.card = 2 from hB, ← sum_filter, sum_const]
  simp [mul_comm]

include S in
/-- **The symmetry condition** of Lemma 3. -/
theorem hsym : ∑ x ∈ univ.filter (fun x : VV Z pt P₀ => ww x = 2),
    ∑ y ∈ (univ.filter fun x : VV Z pt P₀ => ww x = 2).erase x,
      ((univ.filter fun t => x ∈ tv t ∧ y ∈ tv t).card - 2 * 6) ≤
        3 * (univ.filter fun t : TT Z pt P₀ => ∀ x ∈ tv t, ww x = 2).card := by
  have hmem : ∀ (A : VV Z pt P₀) (t : TT Z pt P₀), A ∈ tv t ↔ ∃ p ∈ tri Z pt t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  -- the right side
  have h1 : (univ.filter fun t : TT Z pt P₀ => ∀ x ∈ tv t, ww x = 2).card =
      (univ.filter fun x => P₀ ∈ tn Z pt x).card := by
    have e1 : ∀ t : TT Z pt P₀, (∀ x ∈ tv t, ww x = 2) ↔ P₀ ∈ tn Z pt t.1 := by
      intro t
      simp only [tn, mem_filter, mem_univ, true_and]
      constructor
      · intro h r hr
        have hne : r ≠ P₀ := fun h' => t.2 (h' ▸ hr)
        exact (ww_two H (mem_vt hne)).1 (h _ ((hmem _ _).2 ⟨r, hr, mem_vt hne⟩))
      · intro h A hA
        obtain ⟨r, hr, hrA⟩ := (hmem _ _).1 hA
        exact (ww_two H hrA).2 (h r hr)
    simp only [e1]
    rw [cardT (P := fun g => P₀ ∈ tn Z pt g) _ inferInstance]
    congr 1
    refine filter_congr fun x _ => and_iff_right_of_imp fun h h' => ?_
    exact ((mem_filter.1 h).2 _ h').1 rfl
  rw [h1, ← tn_count H S]
  -- a hexagon for every pair
  set W := univ.filter fun x : VV Z pt P₀ => ww x = 2 with hW
  have hWm : ∀ {A}, A ∈ W ↔ ww A = 2 := fun {A} => by simp [hW]
  rcases W.eq_empty_or_nonempty with h0 | ⟨A₀, hA₀⟩
  · rw [h0, sum_empty]; exact Nat.zero_le _
  have : Nonempty E := ⟨(exists_hex H (hWm.1 hA₀)).choose⟩
  choose! hx hhx using fun (A : VV Z pt P₀) (hA : ww A = 2) => exists_hex H hA
  have h2 : ∀ A ∈ W, ∑ y ∈ W.erase A, ((univ.filter fun t => A ∈ tv t ∧ y ∈ tv t).card - 2 * 6) ≤
      ∑ y ∈ Z.hex (hx A), (tn Z pt y).card := by
    intro A hA
    have e1 : ∀ y ∈ Z.hex (hx A), (tn Z pt y).card = (tn Z pt (hx A)).card := fun y hy => by
      simp only [tn, H.tri_hex hy]
    rw [sum_congr rfl e1, sum_const, Z.card_hex, smul_eq_mul]
    have e2 : ∑ y ∈ W.erase A, (y.1.filter fun q => ∀ r ∈ A.1, Nb Z pt q r).card ≤
        (tn Z pt (hx A)).card := by
      rw [← card_biUnion fun B _ C _ h => disjoint_left.2 fun q h3 h4 =>
        h (V_eq H (mem_filter.1 h3).1 (mem_filter.1 h4).1)]
      refine card_le_card fun q hq => ?_
      obtain ⟨B, hB, hqB⟩ := mem_biUnion.1 hq
      obtain ⟨h3, h4⟩ := mem_filter.1 hqB
      refine mem_filter.2 ⟨mem_univ _, fun r hr => ?_⟩
      rw [hhx A (hWm.1 hA), mem_insert] at hr
      rcases hr with rfl | hr
      · exact ((ww_two H h3).1 (hWm.1 (mem_erase.1 hB).2)).symm
      · exact h4 r hr
    refine le_trans ?_ (Nat.mul_le_mul_left 6 e2)
    rw [mul_sum]
    refine sum_le_sum fun B hB => ?_
    obtain ⟨h3, h4⟩ := mem_erase.1 hB
    have := common_le H h3.symm (hWm.1 hA) (hWm.1 h4)
    omega
  refine (sum_le_sum h2).trans ?_
  rw [← sum_biUnion fun A hA B hB hAB => disjoint_left.2 fun y h3 h4 => hAB ?_]
  · refine sum_le_sum_of_subset fun y hy => ?_
    obtain ⟨A, hA, hyA⟩ := mem_biUnion.1 hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [H.tri_hex hyA, hhx A (hWm.1 hA)]; exact mem_insert_self _ _
  · have h5 := (H.tri_hex h3).symm.trans (H.tri_hex h4)
    rw [hhx A (hWm.1 hA), hhx B (hWm.1 hB)] at h5
    have h6 : ∀ C : VV Z pt P₀, P₀ ∉ C.1 := fun C h => (mem_V H h).1 rfl
    exact VV.ext (by rw [← erase_insert (h6 A), h5, erase_insert (h6 B)])

end

end Straight
