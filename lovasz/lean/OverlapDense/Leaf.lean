import OverlapDense.Strong
import Dense.RingMain

/-! A tree with a leaf hexagon. The two points `eaD`, `ebaD` are deleted together with their bags, a
tree is taken on the other bags, and the hexagon of `e` is added again. -/

namespace OverlapDense

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap OddOrders ShortChains
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- One of the hexagons at a point has its two other points outside a small set. -/
lemma exists_hex_at [Finite G] (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (u : G)
    (X : Finset (G ⧸ D)) (hX : 2 * X.card < orderOf (c * b)) :
    ∃ j < orderOf (c * b), ((u * (c * b) ^ j * a : G) : G ⧸ D) ∉ X ∧
      ((u * (c * b) ^ j * b * a : G) : G ⧸ D) ∉ X := by
  by_contra hcon
  push Not at hcon
  have hD : ∀ j : ℕ, (c * b) ^ j ∈ D := fun j => D.pow_mem (D.mul_mem H.c_mem H.b_mem) j
  let f₁ : ℕ → G ⧸ D := fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D)
  let f₂ : ℕ → G ⧸ D := fun j => ((u * (c * b) ^ j * b * a : G) : G ⧸ D)
  have hp : ∀ j l : ℕ, ((u * (c * b) ^ j : G) : G ⧸ D) = (u * (c * b) ^ l : G) := fun j l => by
    rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact D.mul_mem (D.inv_mem (hD j)) (hD l)
  have i₁ : Set.InjOn f₁ (Finset.range (orderOf (c * b)) : Set ℕ) := by
    intro j hj l hl h
    have := BagTree.eq_of_flag H hF (hp j l) h
    exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hl) (mul_left_cancel this)
  have i₂ : Set.InjOn f₂ (Finset.range (orderOf (c * b)) : Set ℕ) := by
    intro j hj l hl h
    have := BagTree.eq_of_flag H hF (x := u * (c * b) ^ j * b) (y := u * (c * b) ^ l * b)
      (by rw [H.pb, H.pb]; exact hp j l) h
    exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hl)
      (mul_left_cancel (mul_right_cancel this))
  have hsub : Finset.range (orderOf (c * b)) ⊆
      (Finset.range (orderOf (c * b))).filter (fun j => f₁ j ∈ X) ∪
        (Finset.range (orderOf (c * b))).filter (fun j => f₂ j ∈ X) := by
    intro j hj
    by_cases h : f₁ j ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hcon j (Finset.mem_range.1 hj) h⟩)
  have k : ∀ f : ℕ → G ⧸ D, Set.InjOn f (Finset.range (orderOf (c * b)) : Set ℕ) →
      ((Finset.range (orderOf (c * b))).filter (fun j => f j ∈ X)).card ≤ X.card := fun f hf =>
    Finset.card_le_card_of_injOn f (fun j hj => (Finset.mem_filter.1 hj).2)
      (hf.mono fun j hj => (Finset.mem_filter.1 hj).1)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.range (orderOf (c * b))).filter (fun j => f₁ j ∈ X))
    ((Finset.range (orderOf (c * b))).filter (fun j => f₂ j ∈ X))
  have h3 := k f₁ i₁
  have h4 := k f₂ i₂
  rw [Finset.card_range] at h1
  omega

/-- There is a hexagon without a point in a given small set. -/
lemma exists_hex [Finite G] (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
    (X : Finset (G ⧸ D)) (hX : 2 * X.card < orderOf (c * b)) : ∃ e, ∀ p ∈ tri a b D e, p ∉ X := by
  obtain ⟨j, -, h, -⟩ := exists_hex_at H hF 1 X hX
  obtain ⟨l, -, h1, h2⟩ := exists_hex_at H hF (1 * (c * b) ^ j * a) X hX
  refine ⟨1 * (c * b) ^ j * a * (c * b) ^ l, ?_⟩
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl | rfl)
  · have h3 : ((1 * (c * b) ^ j * a * (c * b) ^ l : G) : G ⧸ D) = (1 * (c * b) ^ j * a : G) := by
      rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
      exact D.pow_mem (D.mul_mem H.c_mem H.b_mem) l
    rwa [h3]
  · exact h1
  · exact h2

/-- A point off the curve that is not at a cut edge is an untouched circle. -/
lemma circle_col0 {L : ℕ} {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}
    (H : Pts a b c D) {x : G} (h1 : ∀ k, (x : G ⧸ D) ≠ g k)
    (h2 : ∀ v, Cut a b c g i neg v → (x : G ⧸ D) ≠ v) : Circle a D (col0 a b c g i neg) x := by
  intro d hd
  have hx : ((x * d : G) : G ⧸ D) = x := by
    rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]; exact hd
  have hcb : ∀ j : ℕ, (c * b) ^ j ∈ D := fun j => D.pow_mem (D.mul_mem H.c_mem H.b_mem) j
  have hC : ¬ InC b c g i (x * d) := by
    rintro ⟨k, j, -, h | h⟩ <;> refine h1 k ?_ <;> rw [← hx, h, eq_comm, QuotientGroup.eq]
    · rw [inv_mul_cancel_left]; exact hcb j
    · rw [mul_assoc, inv_mul_cancel_left]; exact D.mul_mem (hcb j) H.c_mem
  have hB : ¬ InB a b c g i neg (x * d) := by
    rintro ⟨v, hv, h | h⟩ <;> refine h2 v hv ?_ <;> rw [← hx, h]
    exact H.pb v
  simp only [col0, hC, hB, ite_false]

section bags
variable {W : Type v} {bag : G ⧸ D → W} {X₀ : Finset (G ⧸ D)} {e : G}

/-- The bags other than those of `eaD`, `ebaD`. -/
abbrev Rest (a b : G) (bag : G ⧸ D → W) (e : G) : Type v :=
  {w : W // w ≠ bag (e * a : G) ∧ w ≠ bag (e * b * a : G)}

/-- The hexagon of `e` meets three different bags. -/
structure Fit (a b : G) (D : Subgroup G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W) (e : G) : Prop where
  off : ∀ p ∈ tri a b D e, p ∉ X₀
  sep : ∀ p ∈ tri a b D e, ∀ q ∈ tri a b D e, bag p = bag q → p = q

/-- The bag map on the rest. -/
noncomputable def rbag (w₀ : Rest a b bag e) (p : G ⧸ D) : Rest a b bag e :=
  if h : bag p ≠ bag (e * a : G) ∧ bag p ≠ bag (e * b * a : G) then ⟨bag p, h⟩ else w₀

/-- The enlarged set of forbidden points: the two bags are added. -/
noncomputable def grow [Finite G] (a b : G) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W) (e : G) :
    Finset (G ⧸ D) :=
  X₀ ∪ ((Set.toFinite {p | p ∉ X₀ ∧ bag p = bag (e * a : G)}).toFinset ∪
    (Set.toFinite {p | p ∉ X₀ ∧ bag p = bag (e * b * a : G)}).toFinset)

variable [Finite G] (H : Pts a b c D) (A : Fit a b D X₀ bag e)

lemma grow_not {p : G ⧸ D} : p ∉ grow a b X₀ bag e ↔
    p ∉ X₀ ∧ bag p ≠ bag (e * a : G) ∧ bag p ≠ bag (e * b * a : G) := by
  simp only [grow, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  tauto

lemma grow_card (four : ∀ x, {p | p ∉ X₀ ∧ bag p = x}.ncard ≤ 4) :
    (grow a b X₀ bag e).card ≤ X₀.card + 8 := by
  have h : ∀ x, (Set.toFinite {p | p ∉ X₀ ∧ bag p = x}).toFinset.card ≤ 4 := fun x => by
    rw [← Set.ncard_eq_toFinset_card]; exact four x
  have h1 := h (bag ((e * a : G) : G ⧸ D))
  have h2 := h (bag ((e * b * a : G) : G ⧸ D))
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (Set.toFinite {p | p ∉ X₀ ∧ bag p = bag (e * a : G)}).toFinset
    (Set.toFinite {p | p ∉ X₀ ∧ bag p = bag (e * b * a : G)}).toFinset
  omega

lemma rbag_val (w₀ : Rest a b bag e) {p : G ⧸ D} (hp : p ∉ grow a b X₀ bag e) :
    (rbag w₀ p).1 = bag p := by
  obtain ⟨-, h1, h2⟩ := grow_not.1 hp
  simp only [rbag, h1, h2, ne_eq, not_false_eq_true, and_self, dite_true]

include H A

omit [Finite G] in
lemma Fit.ne : bag (e : G) ≠ bag (e * a : G) ∧ bag (e : G) ≠ bag (e * b * a : G) ∧
    bag (e * a : G) ≠ bag (e * b * a : G) :=
  ⟨fun h => H.ne1 e (A.sep _ (by simp [tri]) _ (by simp [tri]) h),
    fun h => H.ne2 e (A.sep _ (by simp [tri]) _ (by simp [tri]) h),
    fun h => H.ne3 e (A.sep _ (by simp [tri]) _ (by simp [tri]) h)⟩

omit [Finite G] in
/-- The bag of `e` itself is in the rest. -/
def Fit.base : Rest a b bag e := ⟨bag (e : G), (A.ne H).1, (A.ne H).2.1⟩

omit [Finite G] in
/-- Two bags fewer. -/
lemma Fit.card_rest [Finite W] : Nat.card (Rest a b bag e) + 2 = Nat.card W := by
  have := Fintype.ofFinite W
  have h : Nat.card (Rest a b bag e) =
      (Finset.univ \ {bag ((e * a : G) : G ⧸ D), bag ((e * b * a : G) : G ⧸ D)} : Finset W).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext w; simp
  have h2 : ({bag ((e * a : G) : G ⧸ D), bag ((e * b * a : G) : G ⧸ D)} : Finset W).card = 2 :=
    Finset.card_pair (A.ne H).2.2
  have h3 := Finset.card_le_univ ({bag ((e * a : G) : G ⧸ D), bag ((e * b * a : G) : G ⧸ D)} : Finset W)
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), h2, Finset.card_univ,
    Nat.card_eq_fintype_card]
  rw [h2] at h3
  omega

/-- A tree on the rest and the hexagon of `e` are a tree on all bags. -/
theorem Fit.tree [Finite W] {S : Finset G}
    (h1 : ∀ f ∈ S, ∀ p ∈ tri a b D f, p ∉ grow a b X₀ bag e)
    (h2 : JoinsV a b (fun x : G => rbag (A.base H) (x : G ⧸ D)) S)
    (h3 : 2 * S.card + 1 ≤ Nat.card (Rest a b bag e)) :
    (∀ f ∈ insert e S, ∀ p ∈ tri a b D f, p ∉ X₀) ∧
    (∀ f ∈ insert e S, f ≠ e → ∀ p ∈ tri a b D f,
      bag p ≠ bag (e * a : G) ∧ bag p ≠ bag (e * b * a : G)) ∧
    JoinsV a b (fun x : G => bag (x : G ⧸ D)) (insert e S) ∧
    2 * (insert e S).card + 1 ≤ Nat.card W := by
  refine ⟨fun f hf p hp => ?_, fun f hf hfe p hp => ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hf with rfl | hf
    · exact A.off p hp
    · exact (grow_not.1 (h1 f hf p hp)).1
  · exact (grow_not.1 (h1 f (Finset.mem_of_mem_insert_of_ne hf hfe) p hp)).2
  · intro R hR
    have k := h2 (R.comap Subtype.val) fun f hf => by
      have t := h1 f hf
      simp only [tri, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at t
      simp only [Setoid.comap_rel, rbag_val _ t.1, rbag_val _ t.2.1, rbag_val _ t.2.2]
      exact hR f (Finset.mem_insert_of_mem hf)
    obtain ⟨r1, r2⟩ := hR e (Finset.mem_insert_self _ _)
    have key : ∀ w, R (bag (e : G)) w := by
      intro w
      by_cases h : w = bag (e * a : G)
      · rw [h]; exact r1
      by_cases h' : w = bag (e * b * a : G)
      · rw [h']; exact r2
      exact k (A.base H) ⟨w, h, h'⟩
    exact fun x y => R.trans (R.symm (key x)) (key y)
  · have := A.card_rest H
    have := Finset.card_insert_le e S
    omega

/-- The deletion for `ShortChains.Bags`. -/
lemma Fit.bags {m M : ℕ} (B : Bags a D X₀ bag m) (hM : m + 8000 ≤ M) :
    Bags a D (grow a b X₀ bag e) (rbag (A.base H)) M := by
  have hv := fun {p : G ⧸ D} (hp : p ∉ grow a b X₀ bag e) => rbag_val (A.base H) hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨p, h3, rfl⟩ := B.surj w
    have h4 : p ∉ grow a b X₀ bag e := grow_not.2 ⟨h3, h1, h2⟩
    exact ⟨p, h4, Subtype.ext (hv h4)⟩
  · intro w
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (B.four w.1)
    rintro p ⟨h1, h2⟩
    exact ⟨(grow_not.1 h1).1, by rw [← hv h1, h2]⟩
  · intro p hp
    have h1 := B.near p (grow_not.1 hp).1
    have h2 : {q | Nb a D p q ∧ (q ∈ grow a b X₀ bag e ∨ ∃ r, r ∉ grow a b X₀ bag e ∧ r ≠ q ∧
        rbag (A.base H) r = rbag (A.base H) q)} ⊆ {q | Nb a D p q ∧
        (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)} ∪
        ({p | p ∉ X₀ ∧ bag p = bag (e * a : G)} ∪ {p | p ∉ X₀ ∧ bag p = bag (e * b * a : G)}) := by
      rintro q ⟨h3, h4⟩
      by_cases h5 : q ∈ grow a b X₀ bag e
      · by_cases h6 : q ∈ X₀
        · exact Or.inl ⟨h3, Or.inl h6⟩
        · refine Or.inr ?_
          by_contra h7
          refine grow_not.2 ⟨h6, fun h => h7 (Or.inl ⟨h6, h⟩), fun h => h7 (Or.inr ⟨h6, h⟩)⟩ h5
      · obtain ⟨r, h6, h7, h8⟩ := h4.resolve_left h5
        exact Or.inl ⟨h3, Or.inr ⟨r, (grow_not.1 h6).1, h7, by
          rw [← hv h6, ← hv h5, h8]⟩⟩
    have h3 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h4 := Set.ncard_union_le {p | p ∉ X₀ ∧ bag p = bag (e * a : G)}
      {p | p ∉ X₀ ∧ bag p = bag (e * b * a : G)}
    have h5 := B.four (bag (e * a : G))
    have h6 := B.four (bag (e * b * a : G))
    omega
  · have := B.small
    have := grow_card (a := a) (b := b) (e := e) B.four
    omega
  · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (B.pairs.trans (by omega))
    rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
    exact ⟨(grow_not.1 h1).1, (grow_not.1 h2).1, h3, by rw [← hv h1, ← hv h2]; exact congrArg _ h4⟩

end bags

end OverlapDense
