import Straight.Points

/-! The bound for cuts of a symmetric system of points (`STRAIGHT.md`, section 3): a set with at
least `2n/3` points inside and outside cuts at least `4n²/9` hexagons. The argument is that of
`HardCase/Cuts.lean`, for hexagons of one or two kinds. -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ} {cr : E → Prop}
  {Γ : Type*} [Group Γ] [MulAction Γ Q]

/-- The kind of the hexagon is `κ`. -/
def Kd (cr : E → Prop) (κ : Prop) (x : E) : Prop := cr x ↔ κ

namespace PS
variable (H : PS Z pt n) (S : Symm Z pt cr n Γ)
include H S

/-- A set that is equal to or disjoint from each translate: if it contains two points of a hexagon of
the kind `κ`, it contains every hexagon of this kind that it meets. -/
lemma closed_kind {A : Finset Q}
    (htr : ∀ γ : Γ, (∃ p, p ∈ A ∧ γ • p ∈ A) → ∀ q ∈ A, γ • q ∈ A) {κ : Prop}
    (hin : ∃ x, (cr x ↔ κ) ∧ pt (Z.α x) ∈ A ∧ pt (Z.β x) ∈ A) {y : E} (hy : cr y ↔ κ)
    {p : Q} (hp : p ∈ tri Z pt y) (hpA : p ∈ A) : ∀ q ∈ tri Z pt y, q ∈ A := by
  obtain ⟨x, hx, h1, h2⟩ := hin
  -- at every vertex, both sides are in or both are out
  have key : ∀ z, (cr z ↔ κ) → (pt (Z.α z) ∈ A ↔ pt (Z.β z) ∈ A) := by
    intro z hz
    obtain ⟨γ, -, h | h⟩ := S.trans x z (hx.trans hz.symm)
    · constructor
      · intro h3; rw [← h.2]; exact htr γ ⟨_, h1, by rw [h.1]; exact h3⟩ _ h2
      · intro h3; rw [← h.1]; exact htr γ ⟨_, h2, by rw [h.2]; exact h3⟩ _ h1
    · constructor
      · intro h3; rw [← h.1]; exact htr γ ⟨_, h2, by rw [h.2]; exact h3⟩ _ h1
      · intro h3; rw [← h.2]; exact htr γ ⟨_, h1, by rw [h.1]; exact h3⟩ _ h2
  have k1 := key y hy
  have k2 := key (Z.α y) ((S.crα y).trans hy)
  have k3 := key (Z.β y) ((S.crβ y).trans hy)
  rw [Z.αα, H.pβα] at k2
  rw [Z.ββ, H.pαβ'] at k3
  simp only [tri, mem_insert, mem_singleton] at hp ⊢
  rintro q (rfl | rfl | rfl) <;> rcases hp with rfl | rfl | rfl <;> tauto

/-- The common argument of the cut bounds: a bound for the sets of `k` to `2k - 2` points gives a
bound for all sets with at least `k` points inside and outside. -/
theorem cut_general {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k * (6 * n)) (ht' : 2 * t ≤ (n + 1) * (6 * n))
    (hsmall : ∀ A : Finset Q, k ≤ A.card → k ≤ Aᶜ.card → A.card + 2 ≤ 2 * k → t ≤ cut Z pt A)
    (A : Finset Q) (hA : k ≤ A.card) (hA' : k ≤ Aᶜ.card) : t ≤ cut Z pt A := by
  by_contra hcon
  push Not at hcon
  let 𝓕 : Finset (Finset Q) := univ.filter fun A =>
    k ≤ A.card ∧ k ≤ Aᶜ.card ∧ cut Z pt A < t
  let M := Fintype.card Q + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => cut Z pt A * M + A.card)
    ⟨A, mem_filter.2 ⟨mem_univ _, hA, hA', hcon⟩⟩
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset Q, B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset Q, k ≤ B.card → k ≤ Bᶜ.card → cut Z pt A ≤ cut Z pt B ∧
      (B.card < A.card → cut Z pt A < cut Z pt B) := by
    intro B h1 h2
    by_cases h3 : cut Z pt B < t
    · have h4 := hmin B (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
      have h5 := hlt B
      have h6 := hlt A
      constructor
      · by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        rw [Nat.succ_mul] at this
        omega
      · intro h8
        by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        omega
    · exact ⟨by omega, fun _ => by omega⟩
  have hcc := card_add_card_compl A
  have hAc : A.card ≤ Aᶜ.card := by
    by_contra h
    have := (hle Aᶜ k2 (by rwa [compl_compl])).2 (by omega)
    rw [cut_compl] at this
    omega
  -- translates are equal or disjoint
  have hsize : 2 * k ≤ A.card + 1 := by
    by_contra h
    have := hsmall A k1 k2 (by omega)
    omega
  have htr : ∀ x : Γ, (∃ p, p ∈ A ∧ p ∈ A.image fun p => x • p) →
      (A.image fun p => x • p) = A := by
    rintro x ⟨p, hp, hp'⟩
    by_contra hne
    set B := A.image fun p => x • p with hB
    have hBc : B.card = A.card := card_image_of_injective _ (MulAction.injective x)
    have hBcr : cut Z pt B = cut Z pt A := cut_smul S x A
    have c1 := card_union_add_card_inter A B
    have c2 := card_sdiff_add_card_inter A B
    have c3 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at c3
    have c4 : 0 < (A ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
    have c5 : (A ∩ B).card < A.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hBc.le).symm
    have comp : ∀ C : Finset Q, C ⊆ A → k ≤ Cᶜ.card := fun C hC =>
      k2.trans (card_le_card (compl_subset_compl.2 hC))
    by_cases h3 : k ≤ (A ∩ B).card
    · have s1 := cut_union (Z := Z) (pt := pt) A B
      have s2 := (hle (A ∩ B) h3 (comp _ inter_subset_left)).2 c5
      have c6 := card_add_card_compl (A ∪ B)
      have s3 := (hle (A ∪ B) (by omega) (by omega)).1
      omega
    · have s1 := cut_sdiff (Z := Z) (pt := pt) A B
      have s2 := (hle (A \ B) (by omega) (comp _ sdiff_subset)).2 (by omega)
      have s3 := (hle (B \ A) (by omega) (by
        refine k1.trans (card_le_card fun q hq => ?_)
        rw [mem_compl, mem_sdiff]; tauto)).2 (by omega)
      omega
  have htr' : ∀ x : Γ, (∃ p, p ∈ A ∧ x • p ∈ A) → ∀ q ∈ A, x • q ∈ A := by
    rintro x ⟨p, hp, hp'⟩ q hq
    have := htr x ⟨x • p, hp', mem_image_of_mem _ hp⟩
    rw [← this]; exact mem_image_of_mem _ hq
  -- if all hexagons that meet `A` are inside, `A` is everything
  have hnot : ¬ ∀ y, ∀ p ∈ tri Z pt y, p ∈ A → ∀ q ∈ tri Z pt y, q ∈ A := by
    intro hall
    obtain ⟨p, hp⟩ : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨q, hq⟩ : Aᶜ.Nonempty := card_pos.1 (by omega)
    exact (mem_compl.1 hq) (H.con (fun p => p ∈ A)
      (fun x hx => hall x _ (by simp [tri]) hx _ (by simp [tri])) p q hp)
  -- a kind without two points of a hexagon in `A`
  have hdeg : ∀ κ : Prop, (¬ ∃ x, Kd cr κ x ∧ pt (Z.α x) ∈ A ∧ pt (Z.β x) ∈ A) →
      ∑ p ∈ A, (univ.filter fun x => p ∈ tri Z pt x ∧ Kd cr κ x).card ≤ cut Z pt A := by
    intro κ hκ
    rw [← card_biUnion]
    · refine card_le_card fun x hx => ?_
      obtain ⟨p, hp, hx⟩ := mem_biUnion.1 hx
      obtain ⟨-, hx, hxκ⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ⟨p, hx, hp⟩, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hκ ⟨x, hxκ, hcon _ (by simp [tri]), hcon _ (by simp [tri])⟩
    · intro p hp q hq hpq
      refine disjoint_left.2 fun x h1 h2 => hκ ?_
      obtain ⟨-, h1, hxκ⟩ := mem_filter.1 h1
      obtain ⟨-, h2, -⟩ := mem_filter.1 h2
      obtain ⟨y, hxy, h3, h4, -⟩ := H.flag2 h1 h2 hpq
      -- the vertex on the third point
      have hc : ∀ z ∈ Z.hex y, (cr z ↔ cr y) := by
        intro z hz
        rcases Z.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [S.crα, S.crβ, Hexes.o]
      refine ⟨Z.β y, ?_, ?_, ?_⟩
      · change cr (Z.β y) ↔ κ; rw [S.crβ, ← hc x hxy]; exact hxκ
      · rw [H.pαβ', h4]; exact hq
      · rw [Z.ββ, h3]; exact hp
  rcases S.kind with hone | htwo
  · -- one kind
    by_cases hin : ∃ x, Kd cr True x ∧ pt (Z.α x) ∈ A ∧ pt (Z.β x) ∈ A
    · exact hnot fun y p hp hpA => H.closed_kind S htr' hin (by simp [hone y]) hp hpA
    · have h1 := hdeg True hin
      have h2 : ∀ p, (univ.filter fun x => p ∈ tri Z pt x ∧ Kd cr True x).card = 6 * n := fun p => by
        rw [← H.deg_eq p]; congr 1; ext x; simp [Kd, hone x]
      rw [sum_congr rfl fun p _ => h2 p, sum_const, smul_eq_mul] at h1
      have := Nat.mul_le_mul_right (6 * n) k1
      omega
  · -- two kinds
    have hfib : ∀ κ : Prop, ∀ q, (univ.filter fun x => pt x = q ∧ Kd cr κ x).card = n := by
      intro κ q
      have h1 := H.fib q
      rw [← card_filter_add_card_filter_not (fun x => cr x), filter_filter, filter_filter,
        htwo q] at h1
      by_cases h : κ
      · rw [← htwo q]; congr 1; ext x; simp [Kd, h]
      · have h2 : (univ.filter fun x => pt x = q ∧ Kd cr κ x) =
            univ.filter fun x => pt x = q ∧ ¬ cr x := by ext x; simp [Kd, h]
        rw [h2]; omega
    have hd3 : ∀ κ : Prop, ∀ p, (univ.filter fun x => p ∈ tri Z pt x ∧ Kd cr κ x).card = 3 * n :=
      fun κ p => by
        rw [H.deg_kind (Kd cr κ) (fun x => by unfold Kd; rw [S.crα]) (fun x => by unfold Kd; rw [S.crβ]), hfib]
    -- a kind without two points in `A` exists, and a kind with two points makes `A` large
    obtain ⟨κ, hκ⟩ : ∃ κ : Prop, ¬ ∃ x, Kd cr κ x ∧ pt (Z.α x) ∈ A ∧ pt (Z.β x) ∈ A := by
      by_contra hcon
      push Not at hcon
      refine hnot fun y p hp hpA => ?_
      obtain ⟨x, h1, h2, h3⟩ := hcon (cr y)
      exact H.closed_kind S htr' (κ := cr y) ⟨x, h1, h2, h3⟩ Iff.rfl hp hpA
    have h1 := hdeg κ hκ
    rw [sum_congr rfl fun p _ => hd3 κ p, sum_const, smul_eq_mul] at h1
    by_cases hκ' : ∃ x, Kd cr (¬ κ) x ∧ pt (Z.α x) ∈ A ∧ pt (Z.β x) ∈ A
    · -- the neighbours through the other kind are all in `A`
      obtain ⟨p, hp⟩ : A.Nonempty := card_pos.1 (by omega)
      have h2 : (univ.filter fun x => pt x = p ∧ Kd cr (¬ κ) x).card ≤ (A.erase p).card := by
        refine card_le_card_of_injOn (fun x => pt (Z.α x)) (fun x hx => ?_) fun x hx y hy h => ?_
        · obtain ⟨-, rfl, h3⟩ := mem_filter.1 (mem_coe.1 hx)
          refine mem_coe.2 (mem_erase.2 ⟨H.pα x, ?_⟩)
          exact H.closed_kind S htr' hκ' h3 (p := pt x) (by simp [tri]) hp _ (by simp [tri])
        · obtain ⟨-, h3, -⟩ := mem_filter.1 (mem_coe.1 hx)
          obtain ⟨-, h4, -⟩ := mem_filter.1 (mem_coe.1 hy)
          exact H.one x y (h3.trans h4.symm) h
      rw [hfib, card_erase_of_mem hp] at h2
      have h3 : (n + 1) * (3 * n) ≤ A.card * (3 * n) := Nat.mul_le_mul_right _ (by omega)
      have h4 : (n + 1) * (6 * n) = 2 * ((n + 1) * (3 * n)) := by ring
      omega
    · have h2 := hdeg (¬ κ) hκ'
      rw [sum_congr rfl fun p _ => hd3 _ p, sum_const, smul_eq_mul] at h2
      have h5 : A.card * (6 * n) ≤ cut Z pt A := by
        have h6 := H.cut_pairs A
        have h7 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod Z pt p q = 0 := by
          refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
          rw [cod, card_eq_zero, filter_eq_empty_iff]
          rintro x - ⟨h8, h9⟩
          obtain ⟨y, -, h10, h11, -⟩ := H.flag2 h8 h9 (ne_of_mem_erase hq).symm
          have h12 : pt (Z.α (Z.β y)) ∈ A ∧ pt (Z.β (Z.β y)) ∈ A :=
            ⟨by rw [H.pαβ', h11]; exact mem_of_mem_erase hq, by rw [Z.ββ, h10]; exact hp⟩
          by_cases h13 : Kd cr κ (Z.β y)
          · exact hκ ⟨_, h13, h12⟩
          · exact hκ' ⟨_, by unfold Kd at h13 ⊢; tauto, h12⟩
        omega
      have := Nat.mul_le_mul_right (6 * n) k1
      omega

/-- If a set and its complement have at least `2n/3` points, at least `4n²/9` hexagons cross. -/
theorem cut_ninth (hn : 1 ≤ n) (A : Finset Q) (hA : 2 * n ≤ 3 * A.card) (hA' : 2 * n ≤ 3 * Aᶜ.card) :
    6 * (4 * n * n) ≤ 9 * cut Z pt A := by
  have key : (24 * (n * n) + 8) / 9 ≤ cut Z pt A := by
    refine H.cut_general S (k := (2 * n + 2) / 3) (by omega) ?_ ?_ ?_ A (by omega) (by omega)
    · have h1 : 2 * (2 * n) ≤ 9 * ((2 * n + 2) / 3) := by omega
      have h2 := Nat.mul_le_mul_right (6 * n) h1
      have h3 : 9 * ((2 * n + 2) / 3) * (6 * n) = 9 * ((2 * n + 2) / 3 * (6 * n)) := by ring
      have h4 : 2 * (2 * n) * (6 * n) = 24 * (n * n) := by ring
      omega
    · have h4 : (n + 1) * (6 * n) = 6 * (n * n) + 6 * n := by ring
      have h5 : n ≤ n * n := Nat.le_mul_self n
      omega
    · intro A h1 h2 h3
      have h4 := H.cut_ge A
      have h5 : 2 * n ≤ 3 * A.card := by omega
      have h6 : 3 * A.card + 2 ≤ 4 * n := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A.card by omega)
      rw [hm] at h4 h5 h6
      rw [Nat.add_sub_cancel_left] at h4
      have h8 : 24 * (n * n) ≤ 9 * cut Z pt A := by
        zify at h4 h5 h6 ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
      omega
  have : 6 * (4 * n * n) = 24 * (n * n) := by ring
  omega

end PS

end Straight
