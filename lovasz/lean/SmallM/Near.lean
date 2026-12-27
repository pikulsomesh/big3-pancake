import SmallM.Arms

/-! The arms of a point off the curve: its neighbours in a free hexagon that are on the curve cycle or in a
pair (`SMALL_M.md`, section 3). -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type}

lemma ndZ_pt [NeZero L] (k : ZMod L) : ∃ t, ndZ a b D y t = Sum.inl (y k : G ⧸ D) := by
  refine ⟨2 * k.val, ?_⟩
  unfold ndZ nod
  rw [show (2 * (k.val : ℤ)) / 2 = k.val by omega, show ¬ (2 * (k.val : ℤ)) % 2 = 1 by omega |> decide_eq_false]
  simp

lemma ndZ_hx [NeZero L] (k : ZMod L) : ∃ t, ndZ a b D y t = Sum.inr (hx a b (y k)) := by
  refine ⟨2 * k.val + 1, ?_⟩
  unfold ndZ nod
  rw [show (2 * (k.val : ℤ) + 1) / 2 = k.val by omega, show (2 * (k.val : ℤ) + 1) % 2 = 1 by omega |> decide_eq_true]
  simp

lemma ndZ_cases (t : ℤ) : (∃ k, ndZ a b D y t = Sum.inl (y k : G ⧸ D)) ∨ ∃ k, ndZ a b D y t = Sum.inr (hx a b (y k)) := by
  unfold ndZ nod
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

variable (K : Cu a b c D χ L y g i neg)
include K

lemma nz : NeZero L := ⟨by have := K.hL; omega⟩

/-- An arm with two steps. -/
lemma armP {x : G} (hp : ¬ OnC a b c D g i neg (x : G ⧸ D)) (hx' : ¬ Cvx a b y x) {k : ZMod L}
    (h : ((x * a : G) : G ⧸ D) = y k) : ∃ t, Arm a b D y x t 2 := by
  have := nz K
  obtain ⟨t, ht⟩ := ndZ_pt (a := a) (b := b) (D := D) (y := y) k
  refine ⟨t, ?_⟩
  unfold Arm; rw [ht]
  have e1 : (HG a b D).Adj (Sum.inl (x : G ⧸ D)) (Sum.inr (hx a b x)) := inc_mk (D := D) x
  have e2 : (HG a b D).Adj (Sum.inr (hx a b x)) (Sum.inl (y k : G ⧸ D)) := h ▸ inc_a K.H x
  have n1 : (x : G ⧸ D) ≠ y k := fun h' => hp (h' ▸ K.on_y k)
  refine ⟨.cons e1 (.cons e2 .nil), ?_, rfl, le_rfl, by omega, rfl, ?_, ?_⟩
  · simp [n1]
  · rw [h]; rfl
  · intro s hs
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs | hs
    · rcases ndZ_cases (a := a) (b := b) (D := D) (y := y) s with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [hn] at hs
      · exact absurd ((Sum.inl.inj hs) ▸ K.on_y n) hp
      · simp at hs
    · rcases ndZ_cases (a := a) (b := b) (D := D) (y := y) s with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [hn] at hs
      · simp at hs
      · exact absurd ⟨n, (Sum.inr.inj hs).symm⟩ hx'
    · exact hs

/-- An arm with three steps. -/
lemma armU {x : G} (hp : ¬ OnC a b c D g i neg (x : G ⧸ D)) (hx' : ¬ Cvx a b y x) {k : ZMod L}
    (h : ((x * a : G) : G ⧸ D) = (y k * b * a : G)) : ∃ t, Arm a b D y x t 3 := by
  have := nz K
  obtain ⟨t, ht⟩ := ndZ_hx (a := a) (b := b) (D := D) (y := y) k
  refine ⟨t, ?_⟩
  unfold Arm; rw [ht]
  have e1 : (HG a b D).Adj (Sum.inl (x : G ⧸ D)) (Sum.inr (hx a b x)) := inc_mk (D := D) x
  have e2 : (HG a b D).Adj (Sum.inr (hx a b x)) (Sum.inl ((x * a : G) : G ⧸ D)) := inc_a K.H x
  have e3 : (HG a b D).Adj (Sum.inl ((x * a : G) : G ⧸ D)) (Sum.inr (hx a b (y k))) := h ▸ inc_u K.H (y k)
  have n1 := K.H.ne1 x
  have n2 : hx a b x ≠ hx a b (y k) := fun h' => hx' ⟨k, h'⟩
  refine ⟨.cons e1 (.cons e2 (.cons e3 .nil)), ?_, rfl, by omega, by omega, rfl, rfl, ?_⟩
  · simp [n1, n2]
  · intro s hs
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases ndZ_cases (a := a) (b := b) (D := D) (y := y) s with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [hn] at hs ⊢ <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hs ⊢
    · rcases hs with hs | hs
      · exact absurd (hs ▸ K.on_y n) hp
      · rw [h] at hs; exact K.ring.pu0 _ _ hs.symm
    · rcases hs with hs | hs
      · exact absurd ⟨n, hs.symm⟩ hx'
      · exact hs

variable [Fintype G]

/-- An arm with four steps. -/
lemma armM {x : G} (hp : ¬ OnC a b c D g i neg (x : G ⧸ D)) (hx' : Fr a b c g i neg x) {q : Σ k, Fin (i k)}
    (hq : ¬ OnC a b c D g i neg ((x * a : G) : G ⧸ D)) (h : Inc ((x * a : G) : G ⧸ D) (hx a b (swe b c g i q))) :
    ∃ t, Arm a b D y x t 4 := by
  have := nz K
  obtain ⟨t, ht⟩ := ndZ_pt (a := a) (b := b) (D := D) (y := y) q.1
  refine ⟨t, ?_⟩
  unfold Arm; rw [ht]
  have e1 : (HG a b D).Adj (Sum.inl (x : G ⧸ D)) (Sum.inr (hx a b x)) := inc_mk (D := D) x
  have e2 : (HG a b D).Adj (Sum.inr (hx a b x)) (Sum.inl ((x * a : G) : G ⧸ D)) := inc_a K.H x
  have e3 : (HG a b D).Adj (Sum.inl ((x * a : G) : G ⧸ D)) (Sum.inr (hx a b (swe b c g i q))) := h
  have e4 : (HG a b D).Adj (Sum.inr (hx a b (swe b c g i q))) (Sum.inl (y q.1 : G ⧸ D)) := K.inc_sw q
  have n1 := K.H.ne1 x
  have n2 : hx a b x ≠ hx a b (swe b c g i q) := fun h' => K.fr_not_sw hx' ⟨q, h'⟩
  have n3 : (x : G ⧸ D) ≠ y q.1 := fun h' => hp (h' ▸ K.on_y _)
  have n4 : ((x * a : G) : G ⧸ D) ≠ y q.1 := fun h' => hq (h' ▸ K.on_y _)
  refine ⟨.cons e1 (.cons e2 (.cons e3 (.cons e4 .nil))), ?_, rfl, by omega, by omega, rfl, rfl, ?_⟩
  · simp [n1, n2, n3, n4]
  · intro s hs
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases ndZ_cases (a := a) (b := b) (D := D) (y := y) s with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [hn] at hs ⊢ <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hs ⊢
    · rcases hs with hs | hs | hs
      · exact absurd (hs ▸ K.on_y n) hp
      · exact absurd (hs ▸ K.on_y n) hq
      · exact hs
    · rcases hs with hs | hs
      · exact K.fr_not_cvx hx' ⟨n, hs.symm⟩
      · exact K.sw_not_cvx q ⟨n, hs.symm⟩

/-- The neighbours of `p` on the curve cycle, in free hexagons, by elements. -/
noncomputable def _root_.SmallM.iC (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) (p : G ⧸ D) : Finset G :=
  univ.filter fun x : G => (x : G ⧸ D) = p ∧ Fr a b c g i neg x ∧ OnC a b c D g i neg ((x * a : G) : G ⧸ D)
/-- The neighbours of `p` in pairs, in free hexagons, by elements. -/
noncomputable def _root_.SmallM.iM (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) (p : G ⧸ D) : Finset G :=
  univ.filter fun x : G => (x : G ⧸ D) = p ∧ Fr a b c g i neg x ∧ ¬ OnC a b c D g i neg ((x * a : G) : G ⧸ D) ∧
    ∃ q, Inc ((x * a : G) : G ⧸ D) (hx a b (swe b c g i q))

lemma arm_cases {x : G} (hp : ¬ OnC a b c D g i neg (x : G ⧸ D)) (hx' : Fr a b c g i neg x)
    (h : OnC a b c D g i neg ((x * a : G) : G ⧸ D)) : ∃ n, n ≤ 3 ∧ ∃ t, Arm a b D y x t n := by
  rcases K.on_cases h with ⟨k, h⟩ | ⟨k, -, h⟩
  · exact ⟨2, by omega, armP K hp (K.fr_not_cvx hx') h⟩
  · exact ⟨3, le_rfl, armU K hp (K.fr_not_cvx hx') h⟩

/-- **The table of section 3**, both rows: `r = 0`, or `r = 3` if `p` is in a pair. -/
lemma table (hw : Wind a b D y) {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) :
    2 * (iC a b c D g i neg p).card + (iM a b c D g i neg p).card ≤ 5 ∧
      ((∃ q, Inc p (hx a b (swe b c g i q))) → 2 * (iC a b c D g i neg p).card + (iM a b c D g i neg p).card ≤ 2) := by
  have hC : ∀ x, ∃ n, x ∈ iC a b c D g i neg p → n ≤ 3 ∧ ∃ t, Arm a b D y x t n := fun x => by
    by_cases h : x ∈ iC a b c D g i neg p
    · obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
      obtain ⟨n, hn⟩ := arm_cases K (h1 ▸ hp) h2 h3
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose n₁ hn₁ using hC
  have hM : ∀ x ∈ iM a b c D g i neg p, ∃ t, Arm a b D y x t 4 := fun x h => by
    obtain ⟨-, h1, h2, h3, q, h4⟩ := mem_filter.1 h
    exact armM K (h1 ▸ hp) h2 h3 h4
  have hdis : Disjoint (iC a b c D g i neg p) (iM a b c D g i neg p) := disjoint_left.2 fun x h h' =>
    (mem_filter.1 h').2.2.2.1 (mem_filter.1 h).2.2.2
  let n : G → ℕ := fun x => if x ∈ iC a b c D g i neg p then n₁ x else if x ∈ iM a b c D g i neg p then 4 else 2
  have sC : 2 * (iC a b c D g i neg p).card ≤ ∑ x ∈ iC a b c D g i neg p, (5 - n x) := by
    rw [mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    have := (hn₁ x hx).1
    simp only [n, hx, ite_true]; omega
  have sM : (iM a b c D g i neg p).card ≤ ∑ x ∈ iM a b c D g i neg p, (5 - n x) := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun x hx => ?_
    simp only [n, hx, disjoint_right.1 hdis hx, ite_true, ite_false]; omega
  have aC : ∀ x ∈ iC a b c D g i neg p, (x : G ⧸ D) = p ∧ ∃ t, Arm a b D y x t (n x) := fun x hx =>
    ⟨(mem_filter.1 hx).2.1, by simp only [n, hx, ite_true]; exact (hn₁ x hx).2⟩
  have aM : ∀ x ∈ iM a b c D g i neg p, (x : G ⧸ D) = p ∧ ∃ t, Arm a b D y x t (n x) := fun x hx =>
    ⟨(mem_filter.1 hx).2.1, by simp only [n, hx, disjoint_right.1 hdis hx, ite_true, ite_false]; exact hM x hx⟩
  constructor
  · have := arms K.H K.hG K.geo K.hL hw (S := iC a b c D g i neg p ∪ iM a b c D g i neg p) (n := n) fun x hx =>
      (mem_union.1 hx).elim (aC x) (aM x)
    rw [sum_union hdis] at this
    omega
  · rintro ⟨q, hq⟩
    -- the arm through the switched hexagon
    obtain ⟨x₀, e1, e2, e3⟩ := stp K.H hq (K.inc_sw q) (by rintro rfl; exact hp (K.on_y _))
    have nf : ¬ Fr a b c g i neg x₀ := fun h => K.fr_not_sw h ⟨q, e2⟩
    have h0 : x₀ ∉ iC a b c D g i neg p := fun h => nf (mem_filter.1 h).2.2.1
    have h0' : x₀ ∉ iM a b c D g i neg p := fun h => nf (mem_filter.1 h).2.2.1
    have := arms K.H K.hG K.geo K.hL hw (S := insert x₀ (iC a b c D g i neg p ∪ iM a b c D g i neg p)) (n := n) fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · refine ⟨e1, ?_⟩
        simp only [n, h0, h0', ite_false]
        exact armP K (e1 ▸ hp) (fun ⟨k, hk⟩ => K.sw_not_cvx q ⟨k, e2.symm.trans hk⟩) e3
      · exact (mem_union.1 hx).elim (aC x) (aM x)
    rw [sum_insert (by simp [h0, h0']), sum_union hdis] at this
    have h2 : n x₀ = 2 := by simp only [n, h0, h0', ite_false]
    omega

end SmallM
