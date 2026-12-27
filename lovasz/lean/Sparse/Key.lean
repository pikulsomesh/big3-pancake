import Sparse.ToSys
import Sparse.Walks

/-! Sets of points with few leaving edges (`SPARSE.md`, Lemma 7). The dense part of such a set has at least
13 neighbours at each point, which is enough for all `m ≥ 21`. -/

namespace Sparse

open HardCase NoChainLarge Finset LargeOdd
open PathTheorem hiding ev
open OddOrders hiding ev
open Tiling (esc)
open TheoremD (Invs)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- The neighbours of `p` in `A`, by elements. -/
noncomputable def nA [Fintype G] (a : G) (D : Subgroup G) (A : Finset (G ⧸ D)) (p : G ⧸ D) : Finset G :=
  univ.filter fun x : G => (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) ∈ A

section
variable [Fintype G]

lemma out_sum (A B : Finset (G ⧸ D)) : out a D A B = ∑ p ∈ A, (nA a D B p).card := by
  rw [out, card_eq_sum_card_fiberwise (f := fun x : G => (x : G ⧸ D)) (t := A)
    fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2.1]
  refine sum_congr rfl fun p hp => congrArg card ?_
  ext x
  simp only [nA, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ hp, h.2⟩, h.1⟩⟩

/-- **A dense part.** -/
lemma dense (ha : a * a = 1) (haD : a ∉ D) {k : ℕ} : ∀ {n : ℕ} {A : Finset (G ⧸ D)}, A.card = n →
    2 * k * A.card < out a D A A → ∃ A' ⊆ A, A'.Nonempty ∧ ∀ p ∈ A', k < (nA a D A' p).card := by
  intro n
  induction n with
  | zero =>
    intro A h0 h
    rw [card_eq_zero] at h0; subst h0
    simp [out] at h
  | succ n ih =>
    intro A hn h
    by_cases h1 : ∀ p ∈ A, k < (nA a D A p).card
    · exact ⟨A, Subset.rfl, card_pos.1 (by omega), h1⟩
    push Not at h1
    obtain ⟨p, hp, h1⟩ := h1
    have h2 : out a D A A ≤ out a D (A.erase p) (A.erase p) + 2 * (nA a D A p).card := by
      have e1 := out_symm (D := D) ha A {p}
      have e2 : out a D {p} A = (nA a D A p).card := by rw [out_sum, sum_singleton]
      rw [← e2, two_mul]
      nth_rw 2 [← e1]
      rw [out, out, out, out]
      refine le_trans ?_ ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
      refine card_le_card fun x hx => ?_
      obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
      by_cases h5 : (x : G ⧸ D) = p
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_singleton.2 h5, h4⟩))
      by_cases h6 : ((x * a : G) : G ⧸ D) = p
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h3, mem_singleton.2 h6⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨h5, h3⟩, mem_erase.2 ⟨h6, h4⟩⟩)
    have h3 := card_erase_of_mem hp
    obtain ⟨A', h4, h5⟩ := ih (A := A.erase p) (by omega) (by
      rw [h3, hn, Nat.add_sub_cancel]; rw [hn] at h
      have : 2 * k * (n + 1) = 2 * k * n + 2 * k := by ring
      omega)
    exact ⟨A', h4.trans (erase_subset _ _), h5⟩

omit [Fintype G] in
lemma ev_append (l : List G) (d : G) : ev a (l ++ [d]) = ev a l * (d * a) := by
  induction l with
  | nil => simp [ev]
  | cons x l ih => simp only [List.cons_append, ev, ih, mul_assoc]

/-- **Walks without sharp turns** inside a set in which every point has at least `δ` neighbours. -/
lemma spread (H : Pts a b c D) (S : Spr a b c D L) {A : Finset (G ⧸ D)} {δ : ℕ}
    (hd : ∀ p ∈ A, δ ≤ (nA a D A p).card) {x₀ : G} (h0 : (x₀ : G ⧸ D) ∈ A) {n : ℕ} (hn : 2 * (n + 1) < L) :
    ∃ B ⊆ A, (∀ p ∈ B, (pointGraph a D).dist (x₀ : G ⧸ D) p ≤ n + 1) ∧ δ * (δ - 6) ^ n ≤ B.card := by
  have near : (univ.filter fun d : G => Near b c 2 d).card ≤ 6 := by
    refine (card_le_card (t := {1, b, c * b, c * b * b, (c * b)⁻¹, (c * b)⁻¹ * b}) fun d hd => ?_).trans card_le_six
    obtain ⟨j, hj, h⟩ := (mem_filter.1 hd).2
    simp only [mem_insert, mem_singleton]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = -1) with rfl | rfl | rfl <;> rcases h with rfl | rfl <;> simp
  have key : ∀ n, ∃ T : Finset (List G), δ * (δ - 6) ^ n ≤ T.card ∧ ∀ l ∈ T, l.length = n + 1 ∧
      (∀ d ∈ l, d ∈ D) ∧ (∀ d ∈ l.tail, ¬ Near b c 2 d) ∧ ((x₀ * ev a l : G) : G ⧸ D) ∈ A ∧
      (pointGraph a D).dist (x₀ : G ⧸ D) ((x₀ * ev a l : G) : G ⧸ D) ≤ n + 1 := by
    have next : ∀ x : G, (x : G ⧸ D) ∈ A → δ ≤ (univ.filter fun d => d ∈ D ∧ ((x * (d * a) : G) : G ⧸ D) ∈ A).card := by
      intro x hx
      refine (hd _ hx).trans (card_le_card_of_injOn (fun z => x⁻¹ * z) (fun z hz => ?_)
        fun _ _ _ _ h => mul_left_cancel h)
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hz)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, QuotientGroup.eq.1 h1.symm, by
        rwa [← mul_assoc, mul_inv_cancel_left]⟩)
    have dist1 : ∀ x d : G, d ∈ D → (pointGraph a D).dist (x : G ⧸ D) ((x * (d * a) : G) : G ⧸ D) = 1 := by
      intro x d hd
      rw [SimpleGraph.dist_eq_one_iff_adj, adj_iff H.a2]
      have h1 : ((x * d : G) : G ⧸ D) = x := QuotientGroup.mk_mul_of_mem _ hd
      rw [← mul_assoc]
      exact ⟨by rw [← h1]; exact H.ne1 _, x * d, h1, rfl⟩
    intro n
    induction n with
    | zero =>
      refine ⟨(univ.filter fun d => d ∈ D ∧ ((x₀ * (d * a) : G) : G ⧸ D) ∈ A).image fun d => [d], ?_, ?_⟩
      · rw [card_image_of_injective _ fun x y h => by simpa using h, pow_zero, mul_one]
        exact next x₀ h0
      · intro l hl
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hl
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hd
        have e : ev a [d] = d * a := by simp [ev]
        rw [e]
        exact ⟨rfl, by simpa using h1, by simp, h2, (dist1 _ _ h1).le⟩
    | succ n ih =>
      obtain ⟨T, hT, h⟩ := ih
      let N : List G → Finset G := fun l => (univ.filter fun d => d ∈ D ∧ ((x₀ * ev a l * (d * a) : G) : G ⧸ D) ∈ A).filter
        fun d => ¬ Near b c 2 d
      refine ⟨T.biUnion fun l => (N l).image fun d => l ++ [d], ?_, ?_⟩
      · rw [card_biUnion]
        · refine le_trans ?_ (card_nsmul_le_sum T _ (δ - 6) fun l hl => ?_)
          · rw [smul_eq_mul, pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ hT
          · rw [card_image_of_injective _ fun x y h => by simpa using h]
            have h1 := next _ (h l hl).2.2.2.1
            have h2 := card_filter_add_card_filter_not (s := univ.filter fun d => d ∈ D ∧
              ((x₀ * ev a l * (d * a) : G) : G ⧸ D) ∈ A) (fun d => Near b c 2 d)
            have h3 : ((univ.filter fun d => d ∈ D ∧ ((x₀ * ev a l * (d * a) : G) : G ⧸ D) ∈ A).filter
              fun d => Near b c 2 d).card ≤ 6 := (card_le_card (filter_subset_filter _ (subset_univ _))).trans near
            change δ - 6 ≤ (N l).card
            simp only [N]; omega
        · intro l _ l' _ hll
          refine disjoint_left.2 fun z h1 h2 => hll ?_
          obtain ⟨d, -, rfl⟩ := mem_image.1 h1
          obtain ⟨d', -, h3⟩ := mem_image.1 h2
          exact (List.append_inj_left' h3 rfl).symm
      · intro z hz
        obtain ⟨l, hl, hz⟩ := mem_biUnion.1 hz
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hz
        obtain ⟨hd, h1⟩ := mem_filter.1 hd
        obtain ⟨-, h2, h3⟩ := mem_filter.1 hd
        obtain ⟨g1, g2, g3, g4, g5⟩ := h l hl
        have hne : l ≠ [] := by rintro rfl; simp at g1
        rw [ev_append, ← mul_assoc]
        refine ⟨by simp [g1], ?_, ?_, h3, ?_⟩
        · intro d' hd'
          rcases List.mem_append.1 hd' with h' | h'
          · exact g2 _ h'
          · rw [List.mem_singleton.1 h']; exact h2
        · rw [List.tail_append_of_ne_nil hne]
          intro d' hd'
          rcases List.mem_append.1 hd' with h' | h'
          · exact g3 _ h'
          · rw [List.mem_singleton.1 h']; exact h1
        · refine ((connected H).dist_triangle (v := ((x₀ * ev a l : G) : G ⧸ D))).trans ?_
          rw [dist1 _ _ h2]; omega
  obtain ⟨T, hT, h⟩ := key n
  refine ⟨T.image fun l => ((x₀ * ev a l : G) : G ⧸ D), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hp
    exact (h l hl).2.2.2.1
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hp
    exact (h l hl).2.2.2.2
  · rw [card_image_of_injOn]
    · exact hT
    · intro l hl l' hl' he
      obtain ⟨g1, g2, g3, -⟩ := h l hl
      obtain ⟨g1', g2', g3', -⟩ := h l' hl'
      refine S l l' (g1.trans g1'.symm) (by omega) g2 g2' g3 g3' ?_
      rw [QuotientGroup.eq] at he ⊢
      simpa [mul_assoc] using he

end

/-- The numbers for the balls and the dense part. -/
lemma num_key (r : ℕ) : (r + 2) * (8 * (r + 2) + 24) < 13 * 7 ^ (r + 1) ∧
    2 * (2 * (r + 2) + 1) * (8 * (r + 2) + 24) ≤ 42 * 36 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ 7 (r + 1), pow_succ 36 (r + 1)]
    generalize 7 ^ (r + 1) = u at *
    generalize 36 ^ (r + 1) = v at *
    constructor <;> nlinarith [ih.1, ih.2]

namespace Cu

variable (K : Cu a b c D χ L y g i neg) [Fintype G]
include K

/-- A point off the curve has at most 4 neighbours on the curve. -/
lemma nA_cur {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) : (nA a D (cur a b c D g i neg) p).card ≤ 4 := by
  have : NeZero L := ⟨K.C.pos.ne'⟩
  have cv : ∀ {x : G}, (x : G ⧸ D) = p → Cvx a b y x → Ch a b D y p := by
    rintro x rfl ⟨k, hk⟩
    rcases K.pts_cvx (p := (x : G ⧸ D)) ⟨x, rfl, hk⟩ with h | h | h
    exacts [Or.inl ⟨_, h⟩, Or.inl ⟨_, h⟩, Or.inr ⟨_, h⟩]
  by_cases hc : Ch a b D y p
  · -- a third point
    rcases hc with ⟨k, rfl⟩ | ⟨k, hk⟩
    · exact absurd (K.on_y _) hp
    have h1 : (nA a D (cur a b c D g i neg) p).card ≤ ({(y k : G ⧸ D), (y (k + 1) : G ⧸ D)} : Finset (G ⧸ D)).card := by
      refine card_le_card_of_injOn (fun x => ((x * a : G) : G ⧸ D)) (fun x hx => ?_) fun x hx x' hx' h => ?_
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
        have h2 := K.mem_cur.1 h2
        by_cases h3 : Cvx a b y x
        · obtain ⟨n, h3⟩ := h3
          have h4 : p = (y n * b * a : G) := by
            rcases K.pts_cvx (p := p) ⟨x, h1, h3⟩ with rfl | rfl | h
            · exact absurd (K.on_y _) hp
            · exact absurd (K.on_y _) hp
            · exact h
          obtain rfl := K.ring.uu0 _ _ (hk.symm.trans h4)
          rcases K.pts_cvx (p := ((x * a : G) : G ⧸ D)) ⟨_, rfl, (hx_a K.H x).trans h3⟩ with h | h | h
          · simp [h]
          · simp [h]
          · exact absurd (h1.trans (hk.trans h.symm)) (K.H.ne1 x)
        · exact absurd (h1.trans (K.ch_uniq h3 ⟨x, h1, rfl⟩ (inc_a K.H x) (Or.inr ⟨k, hk⟩) (K.on_ch h2))) (K.H.ne1 x)
      · exact inj_a K.H K.hG ((mem_filter.1 (mem_coe.1 hx)).2.1.trans (mem_filter.1 (mem_coe.1 hx')).2.1.symm) h
    exact h1.trans (card_le_two.trans (by omega))
  -- other points
  have nc : ∀ {x : G}, (x : G ⧸ D) = p → ¬ Cvx a b y x := fun h h' => hc (cv h h')
  let S : Finset (ZMod L) := univ.filter fun k => ∃ x : G, (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = (y k * b * a : G)
  have hS : S.card ≤ 3 := by
    refine card_three K.hL fun k hk l hl hkl => ?_
    obtain ⟨-, x, h1, h2⟩ := mem_filter.1 hk
    obtain ⟨-, x', h1', h2'⟩ := mem_filter.1 hl
    exact K.two_U hc (nc h1) (nc h1') ⟨x, h1, rfl⟩ ⟨x', h1', rfl⟩ hkl (h2 ▸ inc_a K.H x) (h2' ▸ inc_a K.H x')
  have h1 : nA a D (cur a b c D g i neg) p ⊆ (univ.filter fun x : G => (x : G ⧸ D) = p ∧ ∃ k, ((x * a : G) : G ⧸ D) = y k) ∪
      S.biUnion fun k => univ.filter fun x : G => (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = (y k * b * a : G) := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    rcases K.on_cases (K.mem_cur.1 h2) with ⟨k, h⟩ | ⟨k, -, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, k, h⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, x, h1, h⟩, mem_filter.2 ⟨mem_univ _, h1, h⟩⟩)
  have h2 : (univ.filter fun x : G => (x : G ⧸ D) = p ∧ ∃ k, ((x * a : G) : G ⧸ D) = y k).card ≤ 1 := by
    refine card_le_one.2 fun x hx x' hx' => ?_
    obtain ⟨-, h1, k, h2⟩ := mem_filter.1 hx
    obtain ⟨-, h1', k', h2'⟩ := mem_filter.1 hx'
    obtain rfl := K.two_P hp (nc h1) (nc h1') ⟨x, h1, rfl⟩ ⟨x', h1', rfl⟩ (h2 ▸ inc_a K.H x) (h2' ▸ inc_a K.H x')
    exact inj_a K.H K.hG (h1.trans h1'.symm) (h2.trans h2'.symm)
  have h3 : (S.biUnion fun k => univ.filter fun x : G => (x : G ⧸ D) = p ∧
      ((x * a : G) : G ⧸ D) = (y k * b * a : G)).card ≤ S.card * 1 := by
    rw [← smul_eq_mul]
    refine card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun k _ => card_le_one.2 fun x hx x' hx' => ?_)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hx'
    exact inj_a K.H K.hG (h1.trans h1'.symm) (h2.trans h2'.symm)
  have := (card_le_card h1).trans (card_union_le _ _)
  omega

lemma card_fib (p : G ⧸ D) : (univ.filter fun x : G => (x : G ⧸ D) = p).card = 2 * orderOf (c * b) := by
  have := card_pts' (D := D) ({p} : Finset (G ⧸ D))
  rw [K.hD, card_singleton, mul_one] at this
  rw [← this]; congr 1; ext x; simp

/-- **Lemma 7.** -/
theorem many (S : Spr a b c D L) (hm : 21 ≤ orderOf (c * b)) : Many a b c D g i neg := by
  intro A hA h1 hv
  by_contra hF
  set m := orderOf (c * b) with hmd
  set F := fi a D (cur a b c D g i neg) A with hFd
  have hdis : Disjoint A (cur a b c D g i neg) := disjoint_left.2 fun p hp h => hA p hp (K.mem_cur.1 h)
  -- edges at the points of `A`
  have e1 : A.card * (2 * m) ≤ out a D A A + F + A.card * 4 := by
    have h2 : A.card * (2 * m) ≤ ∑ p ∈ A, ((nA a D A p).card + (nA a D (A ∪ cur a b c D g i neg)ᶜ p).card + 4) := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun p hp => ?_
      have h3 := K.nA_cur (hA p hp)
      rw [← K.card_fib p]
      refine (card_le_card (t := nA a D A p ∪ nA a D (A ∪ cur a b c D g i neg)ᶜ p ∪ nA a D (cur a b c D g i neg) p)
        fun x hx => ?_).trans (((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)).trans
          (Nat.add_le_add_left h3 _))
      have hx := (mem_filter.1 hx).2
      simp only [nA, mem_union, mem_filter, mem_univ, true_and, mem_compl, hx]
      tauto
    rw [sum_add_distrib, sum_add_distrib, ← out_sum, ← out_sum, sum_const, smul_eq_mul] at h2
    exact h2
  have e2 : out a D A A ≤ A.card * (A.card - 1) := by
    rw [out_sum, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    rw [← card_erase_of_mem hp]
    refine card_le_card_of_injOn (fun x => ((x * a : G) : G ⧸ D)) (fun x hx => ?_) fun x hx x' hx' h => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      exact mem_coe.2 (mem_erase.2 ⟨fun h => K.H.ne1 x (h1.trans h.symm), h2⟩)
    · exact inj_a K.H K.hG ((mem_filter.1 (mem_coe.1 hx)).2.1.trans (mem_filter.1 (mem_coe.1 hx')).2.1.symm) h
  -- a dense part
  have e3 : 16 * m - 8 ≤ (2 * m - 28) * A.card := by
    by_contra h
    obtain ⟨x, hx⟩ : ∃ x, x = A.card := ⟨_, rfl⟩
    rw [← hx] at h h1 e1 e2
    have hm24 : m < 24 := by
      by_contra h'
      obtain ⟨n, hn⟩ : ∃ n, m = n + 24 := ⟨m - 24, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, x = n + 20 + t := ⟨x - (n + 20), by omega⟩
      rw [hn, ht] at h
      apply h
      rw [show 2 * (n + 24) - 28 = 2 * n + 20 by omega]
      refine (Nat.sub_le _ _).trans ?_
      nlinarith [Nat.zero_le (n * t), Nat.zero_le (n * n)]
    have hx24 : x < 24 := by
      by_contra h'
      have : (2 * m - 28) * 24 ≤ (2 * m - 28) * x := Nat.mul_le_mul_left _ (not_lt.1 h')
      omega
    clear_value m F
    interval_cases m <;> interval_cases x <;> omega
  have e4 : 2 * 12 * A.card < out a D A A := by
    have h2 : (2 * m - 28) * A.card + 28 * A.card = A.card * (2 * m) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega), mul_comm]
    omega
  obtain ⟨A', hA', ⟨p₀, hp₀⟩, hd⟩ := dense K.H.a2 K.H.a_notMem rfl e4
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective p₀
  -- the length
  obtain ⟨r, hr⟩ : ∃ r, (L - 1) / 2 = r + 2 := ⟨(L - 1) / 2 - 2, by have := K.hL; omega⟩
  obtain ⟨B, hB, -, hB2⟩ := spread K.H S (δ := 13) (fun p hp => hd p hp) hp₀ (n := r + 1) (by omega)
  have a1 : 13 * 7 ^ (r + 1) ≤ A.card := hB2.trans (card_le_card (hB.trans hA'))
  have a2 : 42 * 36 ^ (r + 1) ≤ (ball a D ((1 : G) : G ⧸ D) (r + 2)).card := by
    obtain ⟨B, -, hB, hB2⟩ := spread K.H S (A := univ) (δ := 2 * m) (x₀ := 1) (fun p _ => by
      rw [← K.card_fib p]; exact card_le_card fun x hx => by simpa [nA] using hx) (mem_univ _) (n := r + 1) (by omega)
    refine le_trans ?_ (hB2.trans (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, hB p hp⟩))
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨n1, n2⟩ := num_key r
  -- leaving edges
  have a3 : esc D A a ≤ m * (8 * (r + 2) + 24) := by
    rw [LargeOdd.esc_split hdis]
    have h2 : out a D A (cur a b c D g i neg) ≤ (cur a b c D g i neg).card * (2 * m) := by
      rw [out_symm K.H.a2, out_sum, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p _ => ?_
      rw [← K.card_fib p]
      exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
    have h3 := card_cur K.H K.C
    have h4 : (cur a b c D g i neg).card * (2 * m) ≤ (4 * (r + 2) + 4) * (2 * m) :=
      Nat.mul_le_mul_right _ (h3.trans (by omega))
    have h5 : (4 * (r + 2) + 4) * (2 * m) + 16 * m = m * (8 * (r + 2) + 24) := by ring
    omega
  have hvu : 2 * A.card ≤ (univ : Finset (G ⧸ D)).card := by rwa [card_univ, ← Nat.card_eq_fintype_card]
  have hex : ∃ R, 2 * A.card ≤ (ball a D ((1 : G) : G ⧸ D) R).card := by
    refine ⟨univ.sup fun p => (pointGraph a D).dist ((1 : G) : G ⧸ D) p, hvu.trans (le_of_eq ?_)⟩
    rw [ball, filter_true_of_mem fun p _ => le_sup (f := fun p => (pointGraph a D).dist ((1 : G) : G ⧸ D) p) (mem_univ p)]
  set R := Nat.find hex with hRd
  have hR := Nat.find_spec hex
  have a4 : A.card ≤ R * (8 * (r + 2) + 24) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
    calc m * A.card ≤ R * esc D A a := iso_ball K.free2 (by omega) hR
      _ ≤ R * (m * (8 * (r + 2) + 24)) := Nat.mul_le_mul_left _ a3
      _ = _ := by ring
  have hRr : r + 2 < R := by
    by_contra h
    have : R * (8 * (r + 2) + 24) ≤ (r + 2) * (8 * (r + 2) + 24) := Nat.mul_le_mul_right _ (not_lt.1 h)
    omega
  have hR1 := Nat.find_min hex (show R - 1 < R by omega)
  have hfar : ∃ p, R ≤ (pointGraph a D).dist ((1 : G) : G ⧸ D) p := by
    by_contra h
    push Not at h
    refine hR1 (hvu.trans (le_of_eq ?_))
    rw [ball, filter_true_of_mem fun p _ => by have := h p; omega]
  have a5 := ball_growth K.H (by omega) hRr hfar
  set β := (ball a D ((1 : G) : G ⧸ D) (r + 2)).card
  set β' := (ball a D ((1 : G) : G ⧸ D) (R - 1)).card
  have a6 : β * R < 2 * (2 * (r + 2) + 1) * (8 * (r + 2) + 24) * R :=
    calc β * R ≤ (2 * (r + 2) + 1) * β' := a5
      _ < (2 * (r + 2) + 1) * (2 * A.card) := Nat.mul_lt_mul_of_pos_left (not_le.1 hR1) (by omega)
      _ ≤ (2 * (r + 2) + 1) * (2 * (R * (8 * (r + 2) + 24))) := by gcongr
      _ = _ := by ring
  have := Nat.lt_of_mul_lt_mul_right a6
  omega

end Cu

end Sparse
