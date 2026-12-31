import SmallM.Cut
import SmallM.Large
import SmallM.PlaneTiling
import Explicit.Main

/-! **Many hexagons leave each large set** (`SMALL_M.md`, section 7), for `5 ≤ |bc| ≤ 20` and every length of the
curve. -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Tiling (esc triM Few Qi Qu)
open LargeOdd (ball pointGraph)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

section
variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

omit [Fintype G] in
/-- The edges between a set and its complement. -/
lemma esc_compl [Fintype G] {D : Subgroup G} (H : Pts a b c D) (B : Finset (G ⧸ D)) : esc D Bᶜ a = esc D B a := by
  rw [LargeOdd.esc_eq, LargeOdd.esc_eq]
  refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun x => ?_
  simp only [Equiv.coe_mulRight, H.aa, mem_compl, not_not]
  exact if_congr and_comm rfl rfl

/-- Each letter `a` is at most one step. -/
lemma dist_few (S : Qu cs a b c π) (H : Pts a b c 𝔻) {r : ℕ} {w : W} (h : Few cs r w) :
    (pointGraph a 𝔻).dist ((1 : G) : G ⧸ 𝔻) (π w : G) ≤ r := by
  obtain ⟨ω, h1, rfl⟩ := h
  refine le_trans ?_ h1
  clear h1
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    rw [cs.wordProd_append, cs.wordProd_singleton, map_mul, List.count_append]
    fin_cases i
    · have h2 := (LargeOdd.connected H).dist_triangle (u := ((1 : G) : G ⧸ 𝔻)) (v := (π (cs.wordProd ω) : G))
        (w := ((π (cs.wordProd ω) * a : G) : G ⧸ 𝔻))
      have h3 : (pointGraph a 𝔻).dist ((π (cs.wordProd ω) : G) : G ⧸ 𝔻) ((π (cs.wordProd ω) * a : G) : G ⧸ 𝔻) ≤ 1 :=
        (SimpleGraph.dist_eq_one_iff_adj.2 ((LargeOdd.adj_iff H.a2).2 ⟨H.ne1 _, _, rfl, rfl⟩)).le
      have h4 : π (cs.simple 0) = a := S.πa
      simp only [Fin.zero_eta, Fin.isValue, List.count_singleton_self]
      rw [h4]; omega
    · have h4 : π (cs.simple 1) = b := S.πb
      simp only [Fin.mk_one, Fin.isValue]
      rw [h4, H.pb]; exact ih.trans (Nat.le_add_right _ _)
    · have h4 : π (cs.simple 2) = c := S.πc
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [h4, QuotientGroup.mk_mul_of_mem _ H.c_mem]; exact ih.trans (Nat.le_add_right _ _)

lemma ball_sub (S : Qu cs a b c π) (H : Pts a b c 𝔻) (r : ℕ) :
    Tiling.Ps.Ball cs b c π r ⊆ ball a 𝔻 ((1 : G) : G ⧸ 𝔻) r := fun p hp => by
  obtain ⟨-, w, hw, rfl⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_univ _, dist_few S H hw⟩

/-- **Balls are large.** -/
lemma bb_le (S : Qi cs a b c π R) (H : Pts a b c 𝔻) (hD : Nat.card 𝔻 = 2 * m) (hR : 4 ≤ R) (h5 : 5 ≤ l) :
    ∀ r, 2 * r ≤ R → bb m r ≤ (Tiling.Ps.Ball cs b c π r).card
  | 0, _ => card_pos.2 ⟨_, S.one_ball 0⟩
  | 1, _ => by
    have h1 : (univ.filter fun g : G => g ∈ 𝔻).card = 2 * m := by
      rw [← hD, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Set.InjOn (fun d : G => ((d * a : G) : G ⧸ 𝔻)) (univ.filter fun g : G => g ∈ 𝔻 : Finset G) := fun x hx y hy h =>
      S.nb_inj (by omega) (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 h
    have h3 : ((1 : G) : G ⧸ 𝔻) ∉ (univ.filter fun g : G => g ∈ 𝔻).image fun d : G => ((d * a : G) : G ⧸ 𝔻) := fun h => by
      obtain ⟨d, hd, h⟩ := mem_image.1 h
      have := QuotientGroup.eq.1 h.symm
      rw [inv_one, one_mul] at this
      exact H.a_notMem ((Subgroup.mul_mem_cancel_left _ (mem_filter.1 hd).2).1 this)
    have h4 := card_insert_of_notMem h3
    rw [card_image_of_injOn h2, h1] at h4
    rw [bb, ← h4]
    refine card_le_card fun p hp => ?_
    rcases mem_insert.1 hp with rfl | hp
    · exact S.one_ball 1
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
      obtain ⟨x, hx, rfl⟩ := S.liftD (mem_filter.1 hd).2
      exact S.mem_ball.2 ⟨x * cs.simple 0, (Few.ofD hx).mul Few.s0' |>.mono (by omega), by rw [map_mul, S.πa]⟩
  | 2, _ => by
    refine le_trans (le_of_eq ?_) (S.ball_two' H hR h5)
    rw [hD, bb]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    rw [show 2 * (k + 5) - 2 = 2 * (k + 4) by omega]
    have : 2 * (k + 5) ≤ 4 * (k + 5) * (k + 5) := by nlinarith
    zify [this]; ring
  | r + 3, h => by
    have h1 := bb_le S H hD hR h5 (r + 2) (by omega)
    have h2 := S.growth H (r := r + 2) (by omega)
    rw [hD] at h2
    have h3 : (m - 2) * bb m (r + 2) ≤ (m - 2) * (Tiling.Ps.Ball cs b c π (r + 2)).card := Nat.mul_le_mul_left _ h1
    rw [bb]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    rw [show k + 5 - 2 = k + 3 by omega] at h3 ⊢
    have e : 2 * (k + 5) * (Tiling.Ps.Ball cs b c π (r + 2)).card = 2 * ((k + 3) * (Tiling.Ps.Ball cs b c π (r + 2)).card) +
      4 * (Tiling.Ps.Ball cs b c π (r + 2)).card := by ring
    change (k + 3) * bb (k + 5) (r + 2) ≤ (Tiling.Ps.Ball cs b c π (r + 2 + 1)).card
    omega

/-- **Stage 2.** One ball with a known number of points. -/
lemma stage₂ (S : Qi cs a b c π R) (H : Pts a b c 𝔻) (hD : Nat.card 𝔻 = 2 * m) (hR : 4 ≤ R) (h5 : 5 ≤ l) {M ρ : ℕ}
    {B : Finset (G ⧸ 𝔻)} (hM : esc 𝔻 B a ≤ M) (h2 : 2 ≤ ρ) (hρ : 2 * ρ ≤ R) :
    2 * m * (B.card * (bb m ρ - B.card)) ≤ M * sd m ρ := by
  obtain ⟨Q, hQ, hQ'⟩ : ∃ Q : Finset (G ⧸ 𝔻), Q.card = bb m ρ ∧
      ∑ p ∈ Q, (pointGraph a 𝔻).dist ((1 : G) : G ⧸ 𝔻) p ≤ sd m ρ := by
    by_cases h : ρ = 2
    · subst h
      obtain ⟨Q₁, q1, q2⟩ := exists_subset_card_eq (bb_le S H hD hR h5 1 (by omega))
      obtain ⟨Q₀, z1, z2⟩ : ∃ Q₀ : Finset (G ⧸ 𝔻), Q₀.card = 2 * m + 1 ∧ ((1 : G) : G ⧸ 𝔻) ∈ Q₀ ∧ Q₀ ⊆ Tiling.Ps.Ball cs b c π 1 := by
        obtain ⟨Q, h1, h2, h3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 (S.one_ball 1))
          (show ({((1 : G) : G ⧸ 𝔻)} : Finset (G ⧸ 𝔻)).card ≤ 2 * m + 1 by rw [card_singleton]; omega)
          (bb_le S H hD hR h5 1 (by omega))
        exact ⟨Q, h3, singleton_subset_iff.1 h1, h2⟩
      obtain ⟨z2, z3⟩ := z2
      have hb : 2 * m + 1 ≤ bb m 2 := by
        unfold bb
        have : 4 * m ≤ 4 * m * m := Nat.le_mul_of_pos_right _ (by omega)
        omega
      obtain ⟨Q, h1, h2, h3⟩ := exists_subsuperset_card_eq (z3.trans (S.ball_mono (by omega : 1 ≤ 2)))
        (z1.le.trans hb) (bb_le S H hD hR h5 2 (by omega))
      refine ⟨Q, h3, ?_⟩
      have d1 : ∑ p ∈ Q, ((pointGraph a 𝔻).dist ((1 : G) : G ⧸ 𝔻) p + (if p ∈ Q₀ then 1 else 0) +
          if p = ((1 : G) : G ⧸ 𝔻) then 1 else 0) ≤ ∑ p ∈ Q, 2 := by
        refine sum_le_sum fun p hp => ?_
        have h4 := (mem_filter.1 (ball_sub S.toQu H 2 (h2 hp))).2
        by_cases h5 : p = ((1 : G) : G ⧸ 𝔻)
        · subst h5; simp [z2]
        · by_cases h6 : p ∈ Q₀
          · have h7 := (mem_filter.1 (ball_sub S.toQu H 1 (z3 h6))).2
            simp only [h5, h6, ite_true, ite_false]; omega
          · simp only [h5, h6, ite_false]; omega
      rw [sum_add_distrib, sum_add_distrib, sum_const, h3, smul_eq_mul, sum_ite_eq' Q, ite_eq_left (h1 z2), ← card_filter,
        filter_mem_eq_inter, inter_eq_right.2 h1, z1] at d1
      rw [sd, if_pos rfl]; omega
    · obtain ⟨Q, h1, h2⟩ := exists_subset_card_eq (bb_le S H hD hR h5 ρ hρ)
      refine ⟨Q, h2, ?_⟩
      rw [sd, if_neg h, mul_comm, ← h2, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp => (mem_filter.1 (ball_sub S.toQu H ρ (h1 hp))).2
  have h3 := window H B Q
  rw [hD, hQ] at h3
  exact h3.trans (Nat.mul_le_mul hM hQ')

/-- **A dense part.** A set with at least `p / q` for each point has a part, moved to the point `D`, that loses at least `p / q`
for each point that is taken out. -/
lemma dense_part {A : Finset (G ⧸ 𝔻)} (h0 : A.Nonempty) {p q : ℕ} (hA : p * A.card ≤ q * Tiling.X a b 𝔻 A) :
    ∃ B : Finset (G ⧸ 𝔻), ((1 : G) : G ⧸ 𝔻) ∈ B ∧ B.card ≤ A.card ∧
      ∀ C ⊆ B, p * C.card + q * Tiling.X a b 𝔻 (B \ C) ≤ q * Tiling.X a b 𝔻 B := by
  obtain ⟨B₀, hB₀, hmax⟩ := exists_max_image (A.powerset.filter fun B => B.Nonempty)
    (fun B => (q * Tiling.X a b 𝔻 B : ℤ) - p * B.card) ⟨A, mem_filter.2 ⟨mem_powerset_self A, h0⟩⟩
  obtain ⟨b1, b2⟩ := mem_filter.1 hB₀
  have b1 := mem_powerset.1 b1
  obtain ⟨p₀, hp₀⟩ := b2
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p₀
  have hval := hmax A (mem_filter.2 ⟨mem_powerset_self A, h0⟩)
  have i1 : ∀ (x : G) (C : Finset (G ⧸ 𝔻)), (C.image fun p => x • p).card = C.card := fun x C =>
    card_image_of_injective _ (MulAction.injective _)
  have i2 : ∀ (x : G) (C : Finset (G ⧸ 𝔻)), Tiling.X a b 𝔻 (C.image fun p => x • p) = Tiling.X a b 𝔻 C := fun x C => by
    have := Tiling.X_smul (a := a) (b := b) x C
    convert this
  refine ⟨B₀.image fun p => g⁻¹ • p, mem_image.2 ⟨_, hp₀, by rw [Pts.smul_mk, inv_mul_cancel]⟩,
    (i1 _ _).le.trans (card_le_card b1), fun C hC => ?_⟩
  have h1 : C = (C.image fun p => g • p).image fun p => g⁻¹ • p := by
    rw [image_image]; simp [Function.comp_def]
  have h2 : C.image (fun p => g • p) ⊆ B₀ := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (hC hs)
    simpa using ht
  have h3 : (B₀.image fun p => g⁻¹ • p) \ C = (B₀ \ C.image fun p => g • p).image fun p => g⁻¹ • p := by
    rw [image_sdiff _ _ (MulAction.injective _), ← h1]
  have h4 := card_sdiff_add_card_eq_card h2
  rw [i1] at h4
  rw [h3, i2, i2]
  rcases (B₀ \ C.image fun p => g • p).eq_empty_or_nonempty with h5 | h5
  · rw [h5, card_empty, zero_add] at h4
    have h6 : Tiling.X a b 𝔻 ∅ = 0 := by unfold Tiling.X; simp
    rw [h5, h6, h4]
    zify at hA ⊢; linarith
  · have h6 := hmax _ (mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans b1), h5⟩)
    zify at h4 ⊢
    rw [← h4] at h6
    linarith

/-- **Growth inside a dense set.** -/
lemma inner (S : Qi cs a b c π R) (H : Pts a b c 𝔻) {A : Finset (G ⧸ 𝔻)} (h0 : A.Nonempty) {p q : ℕ}
    (hA : p * A.card ≤ q * Tiling.X a b 𝔻 A) :
    ∃ k : ℕ → ℕ, k 0 = 1 ∧ (∀ j, k j ≤ A.card) ∧
      ∀ j, 2 * (j + 1) ≤ R → p * k j + q * (12 + 6 * (k 1 - 1)) ≤ q * (12 * k (j + 1)) := by
  obtain ⟨B, b1, b2, b3⟩ := dense_part h0 hA
  obtain ⟨k, k0, k1, k2⟩ := S.grow H b1 (p := p) (q := q) fun C hC _ => by convert b3 C hC
  exact ⟨k, k0, fun j => (k1 j).trans b2, k2⟩

/-- The same with the planar bound. -/
lemma inner3 (S : Qi cs a b c π R) (H : Pts a b c 𝔻) (oa : 5 ≤ orderOf (a * c)) (ob : orderOf (b * c) = m)
    {A : Finset (G ⧸ 𝔻)} (h0 : A.Nonempty) {p q : ℕ} (hA : p * A.card ≤ q * Tiling.X a b 𝔻 A) :
    ∃ k : ℕ → ℕ, k 0 = 1 ∧ (∀ j, k j ≤ A.card) ∧
      ∀ j, 2 * (j + 1) ≤ R → p * k j + 6 * q ≤ q * (6 * k (j + 1)) ∨ p * k j + 20 * q ≤ q * (10 * k (j + 1)) := by
  obtain ⟨B, b1, b2, b3⟩ := dense_part h0 hA
  obtain ⟨k, k0, k1, k2⟩ := S.reach H (B := B) b1
    (Φ := fun x _ z => p * x + 6 * q ≤ q * (6 * z) ∨ p * x + 20 * q ≤ q * (10 * z)) (fun x y y' z h h' => h')
    fun r C hr h1 h2 h4 => by
      have q1 := meet3 S H oa ob hr h1 h2 h4
      have q2 := Tiling.X_sdiff (a := a) (b := b) B C
      have q3 : p * C.card + q * Tiling.X a b 𝔻 (B \ C) ≤ q * Tiling.X a b 𝔻 B := b3 C h2
      have q4 := q3.trans (Nat.mul_le_mul_left q q2)
      rw [mul_add] at q4
      have q5 := Nat.add_le_add_iff_left.1 ((add_comm _ _).le.trans (q4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left q (by apply le_of_eq; congr!)) _)))
      rcases q1 with q1 | q1
      · left
        have q6 := Nat.mul_le_mul_left q q1
        rw [mul_add] at q6
        refine le_trans ?_ (by convert q6)
        rw [mul_comm 6 q]; exact Nat.add_le_add_right (by convert q5) _
      · right
        have q6 := Nat.mul_le_mul_left q q1
        rw [mul_add] at q6
        refine le_trans ?_ (by convert q6)
        rw [mul_comm 20 q]; exact Nat.add_le_add_right (by convert q5) _
  exact ⟨k, k0, fun j => (k1 j).trans b2, k2⟩

end

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- **Many hexagons leave a large set.** -/
theorem Cu.manyM [Fintype G] (K : Cu a b c D χ L y g i neg) (hw : Wind a b D y) {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
    {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W} {π : W →* G} (S : Qi cs a b c π (L - 1)) (h5 : 5 ≤ l)
    (hmc : m = orderOf (c * b)) (h7 : 5 ≤ m) (h20 : m ≤ 20) (h6 : m ≤ 6 → 19 ≤ L) (h5' : m ≤ 5 → 29 ≤ L)
    (oa : 5 ≤ orderOf (a * c)) (ob : orderOf (b * c) = m) :
    ManyM a b c D g i neg (Nm m) := by
  obtain rfl := K.H.D_eq
  intro A hA hcl hN hv
  by_contra hc
  rw [← hmc] at hc
  have hL := K.hL
  have hD : Nat.card (Subgroup.closure {b, c} : Subgroup G) = 2 * m := by rw [hmc]; exact K.hD
  obtain ⟨J, hJ, hJ1, hJ2⟩ : ∃ J, 2 ≤ J ∧ 2 * J ≤ L - 1 ∧ L ≤ 2 * J + 2 := ⟨(L - 1) / 2, by omega, by omega, by omega⟩
  obtain ⟨n1, n2, n3, n4⟩ := num h7 h20 hJ (fun h => by have := h6 h; omega) (fun h => by have := h5' h; omega)
  have hq : qq m ≤ A.card := hN
  have q0 : 0 < qq m := Nat.succ_pos _
  -- `A` has many points
  have hn : n0 m J ≤ A.card := by
    refine n3.trans (max_le hq ?_)
    have h1 := rich K hw hA
    rw [← hmc] at h1
    have hd : ∀ q, q ≤ A.card → ((4 * m - 5) * q - 4 * (8 * (m - 1) - 1)) * A.card ≤ q * Tiling.X a b (Subgroup.closure {b, c}) A := by
      intro q hq
      have h2 := Nat.mul_le_mul_left q h1
      have h3 : 4 * (8 * (m - 1) - 1) * q ≤ 4 * (8 * (m - 1) - 1) * A.card := Nat.mul_le_mul_left _ hq
      have h4 : q * (4 * crP a b c (Subgroup.closure {b, c}) g i neg A) ≤ q * (4 * (8 * (m - 1) - 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.sub_mul]
      have e1 : (4 * m - 5) * q * A.card = q * ((4 * m - 5) * A.card) := by ring
      have e2 : 4 * (8 * (m - 1) - 1) * q = q * (4 * (8 * (m - 1) - 1)) := by ring
      rw [mul_add] at h2
      omega
    have h0 := card_pos.1 (show 0 < A.card by omega)
    by_cases h6' : m ≤ 6
    · rw [gm, if_pos h6']
      have h9 := h6 h6'
      have h50 : 50 ≤ A.card := by
        obtain ⟨k, k0, k1, k2⟩ := inner3 S K.H oa ob h0 (hd (qq m) hq)
        exact (fifty_le (R := J) h7 h6' (by omega) k0 (fun j hj => k2 j (by omega))).trans (k1 _)
      obtain ⟨k, k0, k1, k2⟩ := inner3 S K.H oa ob h0 (hd 50 h50)
      exact (gs_le (R := J) h7 h6' k0 (fun j hj => k2 j (by omega)) (J - 1) (by omega)).trans (k1 _)
    · rw [gm, if_neg h6']
      obtain ⟨k, k0, k1, k2⟩ := inner S K.H h0 (hd (qq m) hq)
      exact (gr_le (R := J) (by omega) k0 (fun j hj => k2 j (by omega)) (J - 1) (by omega)).trans (k1 _)
  -- few edges leave `A` or `A ∪ C₀`
  have hcut := cut_small K hA hcl
  rw [← hmc] at hcut
  have hE : 2 * crP a b c (Subgroup.closure {b, c}) g i neg A + L * (2 * m - 2) ≤ mm m J := by
    unfold mm
    have := Nat.mul_le_mul_right (2 * m - 2) hJ2
    omega
  have hbig : bb m J ≤ (ball a (Subgroup.closure {b, c}) ((1 : G) : G ⧸ Subgroup.closure {b, c}) J).card :=
    (bb_le S K.H hD (by omega) h5 J hJ1).trans (card_le_card (ball_sub S.toQu K.H J))
  have hstage := n1.trans (Nat.mul_le_mul_left (3 * m) hbig)
  -- a set with few leaving edges is small
  have small : ∀ B : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G)), esc _ B a ≤ mm m J →
      2 * B.card ≤ Nat.card (G ⧸ (Subgroup.closure {b, c} : Subgroup G)) → B.card < n0 m J := by
    intro B h1 h2
    by_contra h3
    obtain ⟨ρ, r1, r2, r3⟩ := n4 B.card (not_lt.1 h3) (stage K.H (by omega) hD h2 h1 hstage)
    exact absurd (stage₂ S K.H hD (by omega) h5 h1 r1 (by omega)) (not_le.2 r3)
  rcases hcut with h | h
  · have := small A (h.trans hE) hv
    omega
  · set Z := cur a b c (Subgroup.closure {b, c}) g i neg with hZ
    have h1 := card_add_card_compl (A ∪ Z)
    rw [← Nat.card_eq_fintype_card] at h1
    have h2 := card_union_le A Z
    have h3 : Z.card ≤ 2 * L := card_cur K.H K.C
    have h4 : A.card ≤ (A ∪ Z).card := card_le_card subset_union_left
    have h7 : 2 * (A ∪ Z)ᶜ.card ≤ Nat.card (G ⧸ (Subgroup.closure {b, c} : Subgroup G)) := by
      by_contra h8
      have := small (A ∪ Z) ((esc_compl K.H (A ∪ Z)).ge.trans (h.trans hE)) (by omega)
      omega
    have h5 := small (A ∪ Z)ᶜ (h.trans hE) h7
    have h6 : bb m J ≤ Nat.card (G ⧸ (Subgroup.closure {b, c} : Subgroup G)) := by
      rw [Nat.card_eq_fintype_card]; exact hbig.trans (card_le_univ _)
    omega

end SmallM
