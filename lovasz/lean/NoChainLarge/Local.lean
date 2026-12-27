import NoChainLarge.Isop
import OddOrders.Tree

/-! Counts near the curve that do not depend on its length (`NO_CHAIN_LARGE.md`). -/

namespace NoChainLarge

open HardCase PathTheorem CoreLoop Finset OddOrders
open HardCase.Pts (cod cr)
open TheoremD hiding Good Good.const Good.connected
open Classical
open scoped Pointwise

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type} {f : G ⧸ D → Z}
  {rz : Z → G ⧸ D} {l : Finset Z}

lemma rch_trans {n n' : ℕ} {p q r : G ⧸ D} (h : Rch a b D n p q) (h' : Rch a b D n' q r) :
    Rch a b D (n + n') p r := by
  induction n' generalizing r with
  | zero => obtain rfl : q = r := h'; exact h
  | succ n' ih => obtain ⟨s, h1, h2⟩ := h'; exact ⟨s, ih h1, h2⟩

lemma rch_symm {n : ℕ} {p q : G ⧸ D} (h : Rch a b D n p q) : Rch a b D n q p := by
  induction n generalizing q with
  | zero => exact Eq.symm h
  | succ n ih =>
    obtain ⟨s, h1, h2⟩ := h
    rw [add_comm]
    refine rch_trans (n := 1) ⟨q, rfl, ?_⟩ (ih h1)
    exact h2.imp Eq.symm fun ⟨h, h3, h4⟩ => ⟨h, h4, h3⟩

section
variable [Fintype G]

/-- The numbers of the points `P_k` that are at most two hexagons away from `p`. -/
noncomputable def Kp (a b : G) (D : Subgroup G) (g : ZMod L → G) (p : G ⧸ D) : Set (ZMod L) :=
  {k | Rch a b D 2 p (g k)}

lemma card_Kp [NeZero L] (nr : Near4 a b D g) (p : G ⧸ D) :
    (univ.filter fun k => k ∈ Kp a b D g p).card ≤ 9 := by
  rcases (univ.filter fun k => k ∈ Kp a b D g p).eq_empty_or_nonempty with h | ⟨k₀, h⟩
  · rw [h]; simp
  · have h0 : Rch a b D 2 p (g k₀) := (mem_filter.1 h).2
    refine (card_le_card (t := (Icc (-4 : ℤ) 4).image fun t : ℤ => k₀ + (t : ZMod L)) fun k hk => ?_).trans
      (card_image_le.trans (by simp))
    have h1 : Rch a b D 2 p (g k) := (mem_filter.1 hk).2
    obtain ⟨t, h2, h3⟩ := nr k₀ k (rch_trans (rch_symm h0) h1)
    exact mem_image.2 ⟨t, by rw [mem_Icc]; omega, h2.symm⟩

/-- The points of the curve on a common hexagon with `p`. -/
noncomputable def cN (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) (p : G ⧸ D) : Finset (G ⧸ D) :=
  univ.filter fun q => OnC a b c D g i neg q ∧ ∃ e, p ∈ tri a b D e ∧ q ∈ tri a b D e

variable (H : Pts a b c D) (hG : NoShort a b D) (I : Invs a b c) (C : Curve a b c D χ L g i neg)
include H

omit [Fintype G] in
lemma tri_inc {e : G} {p : G ⧸ D} (h : p ∈ tri a b D e) : Inc p (hx a b e) := by
  obtain ⟨y, h1, h2⟩ := (mem_tri_hx H).1 h
  exact ⟨y, h2, h1⟩

lemma card_cN [NeZero L] (nr : Near4 a b D g) (p : G ⧸ D) : (cN a b c D g i neg p).card ≤ 18 := by
  have h1 : cN a b c D g i neg p ⊆
      ((univ.filter fun k => k ∈ Kp a b D g p).image fun k => ((g k : G) : G ⧸ D)) ∪
      (univ.filter fun k => k ∈ Kp a b D g p).image fun k => ((nxt a b c g i k : G) : G ⧸ D) := by
    intro q hq
    obtain ⟨-, h1, e, h2, h3⟩ := mem_filter.1 hq
    have j2 := tri_inc H h2
    have j3 := tri_inc H h3
    rcases h1 with ⟨k, rfl⟩ | ⟨k, -, rfl⟩
    · exact mem_union_left _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, p,
        ⟨p, rfl, Or.inl rfl⟩, Or.inr ⟨_, j2, j3⟩⟩, rfl⟩)
    · refine mem_union_right _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, _,
        ⟨p, rfl, Or.inr ⟨_, j2, j3⟩⟩, Or.inr ⟨hx a b (g k * (c * b) ^ (i k + 1)), inc_u H _, ?_⟩⟩, rfl⟩)
      exact ⟨_, p_pow H _ _, rfl⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_Kp nr p
  have h4 := card_image_le (s := univ.filter fun k => k ∈ Kp a b D g p)
    (f := fun k => ((g k : G) : G ⧸ D))
  have h5 := card_image_le (s := univ.filter fun k => k ∈ Kp a b D g p)
    (f := fun k => ((nxt a b c g i k : G) : G ⧸ D))
  omega

omit [Fintype G] in
include hG in
/-- Different elements of a point lead to different points. -/
lemma inj_a {x y : G} (h : (x : G ⧸ D) = y) (h' : ((x * a : G) : G ⧸ D) = (y * a : G)) : x = y := by
  rcases same H (two_hex H hG h h') h with h1 | h1
  · exact h1.symm
  · rw [h1] at h'; exact absurd h' (H.ne3 x)

/-! ### Many points on both sides of a cut -/

/-- The hexagon of `e` has no point on the curve. -/
def Offc (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    (e : G) : Prop := ∀ p ∈ tri a b D e, ¬ OnC a b c D g i neg p

/-- The hexagon of `e` meets `B` and its complement. -/
def Crs (a b : G) (D : Subgroup G) (B : Finset (G ⧸ D)) (e : G) : Prop :=
  (∃ p ∈ tri a b D e, p ∈ B) ∧ ∃ p ∈ tri a b D e, p ∉ B

omit H [Fintype G] in
lemma crs_compl [Fintype G] {B : Finset (G ⧸ D)} {e : G} : Crs a b D Bᶜ e ↔ Crs a b D B e := by
  simp only [Crs, mem_compl, not_not]; exact and_comm

include hG in
/-- **A set of points with few crossing hexagons is large.** -/
theorem side_big [NeZero L] (hD : Nat.card D = 2 * orderOf (c * b)) (nr : Near4 a b D g)
    (hm : 20000 ≤ orderOf (c * b)) {B : Finset (G ⧸ D)}
    (hF : (univ.filter fun e => Offc a b c D g i neg e ∧ Crs a b D B e).card < 600 * orderOf (c * b))
    (hB : 2400 ≤ (B.filter fun p => ¬ OnC a b c D g i neg p).card) {n : ℕ}
    (hE : ∀ y L k, Ech a b c D (orderOf (c * b) / 4) y L k → 2 * n + 2 < L) :
    (orderOf (c * b) / 2) ^ n ≤ B.card := by
  set m := orderOf (c * b) with hmd
  let cx : G ⧸ D → Finset G := fun p =>
    univ.filter fun x => (Offc a b c D g i neg x ∧ Crs a b D B x) ∧ (x : G ⧸ D) = p
  let Bd : Finset (G ⧸ D) := univ.filter fun p => m ≤ 4 * (cx p).card
  have hBd : Bd.card < 2400 := by
    have h1 : (univ.filter fun e => Offc a b c D g i neg e ∧ Crs a b D B e).card =
        ∑ p : G ⧸ D, (cx p).card := by
      rw [card_eq_sum_card_fiberwise (f := fun x : G => (x : G ⧸ D)) (t := univ)
        fun _ _ => mem_coe.2 (mem_univ _)]
      exact sum_congr rfl fun p _ => by rw [filter_filter]
    have h2 : Bd.card * m ≤ ∑ p ∈ Bd, 4 * (cx p).card := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun p hp => (mem_filter.1 hp).2
    have h3 : ∑ p ∈ Bd, 4 * (cx p).card ≤ 4 * ∑ p : G ⧸ D, (cx p).card := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    by_contra hc
    have h4 : 2400 * m ≤ Bd.card * m := Nat.mul_le_mul_right _ (not_lt.1 hc)
    omega
  let Gd : Set (G ⧸ D) := {p | p ∈ B ∧ ¬ OnC a b c D g i neg p ∧ p ∉ Bd}
  obtain ⟨p₀, hp₀, hp₀'⟩ := exists_mem_notMem_of_card_lt_card (hBd.trans_le hB)
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp₀
  obtain ⟨z₀, rfl⟩ := QuotientGroup.mk_surjective p₀
  have hk : ∀ z : G, (z : G ⧸ D) ∈ Gd →
      m / 2 ≤ {d : G | MedL b c D (m / 4) d ∧ ((z * d * a : G) : G ⧸ D) ∈ Gd}.ncard := by
    rintro z ⟨hz1, hz2, hz3⟩
    -- the letters that do not lead to `Gd`
    let S1 : Finset G := (cN a b c D g i neg z).biUnion fun q =>
      univ.filter fun d => (z : G ⧸ D) ∈ tri a b D (z * d) ∧ q ∈ tri a b D (z * d)
    let S2 : Finset G := univ.filter fun d => z * d ∈ cx z
    let S3 : Finset G := univ.filter fun d => d ∈ D ∧ ((z * d * a : G) : G ⧸ D) ∈ Bd
    have tr : ∀ (P : G → Prop) [DecidablePred P] [DecidablePred fun d => P (z * d)],
        (univ.filter fun d => P (z * d)).card ≤ (univ.filter P).card :=
      fun P _ _ => card_le_card_of_injOn (fun d => z * d) (fun d hd => by
        simpa using hd) fun x _ y _ h => mul_left_cancel h
    have c1 : S1.card ≤ 18 * 6 := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun q hq => ?_).trans
        (Nat.mul_le_mul_right _ (card_cN H nr _)))
      have hne : (z : G ⧸ D) ≠ q := by rintro rfl; exact hz2 (mem_filter.1 hq).2.1
      exact (tr fun e => (z : G ⧸ D) ∈ tri a b D e ∧ q ∈ tri a b D e).trans
        ((le_of_eq (by congr!)).trans (card_two H hG hne))
    have c2 : 4 * S2.card < m := by
      have h1 : S2.card ≤ (cx z).card := (tr fun e => e ∈ cx z).trans
        (card_le_card fun e he => (mem_filter.1 he).2)
      have h2 : ¬ m ≤ 4 * (cx z).card := fun h => hz3 (mem_filter.2 ⟨mem_univ _, h⟩)
      omega
    have c3 : S3.card ≤ Bd.card := by
      refine card_le_card_of_injOn (fun d => ((z * d * a : G) : G ⧸ D))
        (fun d hd => (mem_filter.1 (mem_coe.1 hd)).2.2) fun x hx y hy h => ?_
      have hx := (mem_filter.1 (mem_coe.1 hx)).2.1
      have hy := (mem_filter.1 (mem_coe.1 hy)).2.1
      refine mul_left_cancel (inj_a H hG (x := z * x) (y := z * y) ?_ h)
      rw [QuotientGroup.mk_mul_of_mem _ hx, QuotientGroup.mk_mul_of_mem _ hy]
    have hsub : {d : G | MedL b c D (m / 4) d} ⊆ {d : G | MedL b c D (m / 4) d ∧
        ((z * d * a : G) : G ⧸ D) ∈ Gd} ∪ ((S1 ∪ S2 ∪ S3 : Finset G) : Set G) := by
      intro d hd
      have hdD : d ∈ D := hd.1
      have hzd : ((z * d : G) : G ⧸ D) = z := QuotientGroup.mk_mul_of_mem _ hdD
      have ht : (z : G ⧸ D) ∈ tri a b D (z * d) := by rw [← hzd]; simp [tri]
      have hta : ((z * d * a : G) : G ⧸ D) ∈ tri a b D (z * d) := by simp [tri]
      by_cases h1 : Offc a b c D g i neg (z * d)
      swap
      · unfold Offc at h1
        push Not at h1
        obtain ⟨q, hq, hq'⟩ := h1
        refine Or.inr (mem_coe.2 (mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨q, ?_, ?_⟩))))
        · exact mem_filter.2 ⟨mem_univ _, hq', _, ht, hq⟩
        · exact mem_filter.2 ⟨mem_univ _, ht, hq⟩
      by_cases h2 : Crs a b D B (z * d)
      · exact Or.inr (mem_coe.2 (mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ⟨h1, h2⟩, hzd⟩⟩))))
      by_cases h3 : ((z * d * a : G) : G ⧸ D) ∈ Bd
      · exact Or.inr (mem_coe.2 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hdD, h3⟩)))
      refine Or.inl ⟨hd, ?_, h1 _ hta, h3⟩
      by_contra h4
      exact h2 ⟨⟨_, ht, hz1⟩, _, hta, h4⟩
    have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := card_med H (m / 4)
    have h3 := card_union_le (S1 ∪ S2) S3
    have h4 := card_union_le S1 S2
    omega
  obtain ⟨S, hS, hS'⟩ := grow H (T := m / 4) (by omega) (z₀ := z₀) (Gd := Gd) (k := m / 2) (by omega)
    ⟨hp1, hp2, hp₀'⟩ hk n hE
  exact hS.trans (card_le_card fun p hp => (hS' p hp).1.1)

omit H [Fintype G] in
/-- The numbers in the last step. -/
lemma num {m L n : ℕ} (hm : 10 ^ 6 ≤ m) (hL : m < 5000 * L) (hn : n = (L - 3) / 2) :
    6 * (2 * (n + 1) + 1) * (600 * m + 2 * L * (m * 6)) < (m / 2) ^ n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 := ⟨n - 2, by omega⟩
  have hs : 90 ≤ s := by omega
  have hL' : L ≤ 2 * s + 8 := by omega
  set k := m / 2 with hk
  have hk1 : 500000 ≤ k := by omega
  have hmk : m ≤ 3 * k := by omega
  have h1 : 6 * (2 * (s + 2 + 1) + 1) * (600 * m + 2 * L * (m * 6)) ≤ 7000 * (s + 1) ^ 2 * k := by
    have e1 : 600 * m + 2 * L * (m * 6) = m * (600 + 12 * L) := by ring
    rw [e1]
    calc _ ≤ 6 * (3 * (s + 1)) * (3 * k * (40 * (s + 1))) := by
          gcongr <;> omega
      _ = 2160 * (s + 1) ^ 2 * k := by ring
      _ ≤ _ := by gcongr; omega
  have h2 : (s + 1) ^ 2 ≤ k ^ s := by
    calc (s + 1) ^ 2 ≤ (2 ^ s) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self 2
      _ = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) s
  have h3 : 0 < (s + 1) ^ 2 * k := by positivity
  calc _ ≤ 7000 * (s + 1) ^ 2 * k := h1
    _ = 7000 * ((s + 1) ^ 2 * k) := by ring
    _ < k * ((s + 1) ^ 2 * k) := Nat.mul_lt_mul_of_pos_right (by omega) h3
    _ ≤ k * (k ^ s * k) := by gcongr
    _ = _ := by ring

include hG C in
/-- **No cut with few hexagons off the curve.** -/
theorem no_cut (hD : Nat.card D = 2 * orderOf (c * b)) (nr : Near4 a b D g)
    (hm : 10 ^ 6 ≤ orderOf (c * b)) (hL : orderOf (c * b) < 5000 * L) {B : Finset (G ⧸ D)}
    (hF : (univ.filter fun e => Offc a b c D g i neg e ∧ Crs a b D B e).card < 600 * orderOf (c * b))
    (hB : 2400 ≤ (B.filter fun p => ¬ OnC a b c D g i neg p).card)
    (hB' : 2400 ≤ (Bᶜ.filter fun p => ¬ OnC a b c D g i neg p).card)
    (hE : ∀ y L' k, Ech a b c D (orderOf (c * b) / 4) y L' k → L ≤ L') : False := by
  have : NeZero L := ⟨C.pos.ne'⟩
  set m := orderOf (c * b) with hmd
  obtain ⟨n, hn⟩ : ∃ n, n = (L - 3) / 2 := ⟨_, rfl⟩
  have hE' : ∀ y L' k, Ech a b c D (m / 4) y L' k → 2 * n + 2 < L' := fun y L' k h => by
    have := hE y L' k h; omega
  have b1 := side_big H hG hD nr (by omega) hF hB hE'
  have b2 := side_big H hG hD nr (by omega) (B := Bᶜ) (by simpa only [crs_compl] using hF) hB' hE'
  -- all crossing hexagons
  have hcr : (univ.filter fun e => Crs a b D B e).card ≤ 600 * m + 2 * L * (m * 6) := by
    have h1 : (univ.filter fun e => Crs a b D B e) ⊆
        (univ.filter fun e => Offc a b c D g i neg e ∧ Crs a b D B e) ∪
          (cur a b c D g i neg).biUnion fun p => univ.filter fun e => p ∈ tri a b D e := by
      intro e he
      have he := (mem_filter.1 he).2
      by_cases h : Offc a b c D g i neg e
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, he⟩)
      · unfold Offc at h
        push Not at h
        obtain ⟨q, hq, h⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, h⟩,
          mem_filter.2 ⟨mem_univ _, hq⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add hF.le ?_))
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (m * 6) fun q _ => ?_).trans ?_)
    · exact (deg_six H hD q).le
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_cur H C)
  -- balls
  have hball : (m / 2) ^ n ≤ (Ql a D ^ (n + 1)).card := by
    obtain ⟨S, hS, hS'⟩ := grow H (T := m / 4) (by omega) (z₀ := a) (Gd := Set.univ) (k := m / 2)
      (by omega) (Set.mem_univ _) (fun z _ => by
        have := card_med H (m / 4)
        simp only [Set.mem_univ, and_true]; omega) n hE'
    refine hS.trans ((card_le_card (t := (Ql a D ^ (n + 1)).image fun x : G => (x : G ⧸ D))
      fun p hp => ?_).trans card_image_le)
    obtain ⟨-, w, hw, rfl⟩ := hS' p hp
    exact mem_image.2 ⟨_, ev_mem H w hw n, by rw [H.a2, one_mul]⟩
  have key : ∀ B : Finset (G ⧸ D), (m / 2) ^ n ≤ B.card →
      (univ.filter fun e => Crs a b D B e).card ≤ 600 * m + 2 * L * (m * 6) →
      2 * (univ.filter fun x : G => (x : G ⧸ D) ∈ B).card ≤ Fintype.card G → False := by
    intro B h1 h2 h3
    set E := univ.filter fun x : G => (x : G ⧸ D) ∈ B with hEd
    have h4 : B.card ≤ E.card := by
      refine (card_le_card (t := E.image fun x : G => (x : G ⧸ D)) fun p hp => ?_).trans card_image_le
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hp⟩, rfl⟩
    have h5 := isop H (E := E) (fun x hx d hd => mem_filter.2 ⟨mem_univ _, by
      rw [QuotientGroup.mk_mul_of_mem _ hd]; exact (mem_filter.1 hx).2⟩) (n := n + 1)
      (N := (m / 2) ^ n) (Nat.pow_pos (by omega)) hball (h1.trans h4) h3
    have h6 : (E.filter fun x => x * a ∉ E).card ≤ (univ.filter fun e => Crs a b D B e).card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨g1, g2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ⟨_, by simp [tri], (mem_filter.1 g1).2⟩, ((x * a : G) : G ⧸ D),
        by simp [tri], fun h => g2 (mem_filter.2 ⟨mem_univ _, h⟩)⟩
    have h7 := h5.trans (Nat.mul_le_mul_left _ (h6.trans h2))
    exact absurd h7 (not_le.2 (num hm hL hn))
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset G)) fun x => (x : G ⧸ D) ∈ B
  rw [card_univ] at hsum
  rcases le_total (univ.filter fun x : G => (x : G ⧸ D) ∈ B).card
    (univ.filter fun x : G => (x : G ⧸ D) ∉ B).card with h | h
  · exact key B b1 hcr (by omega)
  · refine key Bᶜ b2 (by simpa only [crs_compl] using hcr) ?_
    simp only [mem_compl]; omega

end

end NoChainLarge
