import ReflReduce.MergeSy
import ReflReduce.Rain

/-! The tree with a hexagon at three good points, from a count with three merged bags. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem Subtype.instDecidableEq

universe u

section
variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}
  (h3 : ∀ t, (tr t).card = 3) (hm : ∀ p, (At tr p).card = m)
include h3 hm

lemma lines3 : 3 * Fintype.card T = Fintype.card P * m := by
  have h1 : ∑ t : T, (tr t).card = ∑ p : P, (At tr p).card := by
    simp only [At, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter]; congr 1; ext; simp
  rw [sum_congr rfl fun t _ => h3 t, sum_congr rfl fun p _ => hm p, sum_const, sum_const, card_univ, card_univ, smul_eq_mul,
    smul_eq_mul] at h1
  omega

/-- All lines to `M`. -/
lemma lnk_sum (M : Finset P) : ∑ p, lnk tr M p ≤ M.card * (2 * m) := by
  have h1 : ∀ p, lnk tr M p ≤ ∑ q ∈ M, ∑ t : T, if p ∈ tr t ∧ q ∈ tr t ∧ q ≠ p then 1 else 0 := by
    intro p
    have : ((At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ M) ⊆
        M.biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t ∧ q ≠ p := by
      intro t ht
      obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨q, h4, mem_filter.2 ⟨mem_univ _, mem_At.1 h1, h2, h3⟩⟩
    refine ((card_le_card this).trans card_biUnion_le).trans (le_of_eq (sum_congr rfl fun q _ => ?_))
    rw [card_filter]
  refine (sum_le_sum fun p _ => h1 p).trans ?_
  rw [sum_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun q _ => ?_
  rw [sum_comm]
  have h2 : ∀ t : T, (∑ p, if p ∈ tr t ∧ q ∈ tr t ∧ q ≠ p then 1 else 0) ≤ if q ∈ tr t then 2 else 0 := by
    intro t
    rw [← card_filter]
    split_ifs with h
    · have : (univ.filter fun p => p ∈ tr t ∧ q ∈ tr t ∧ q ≠ p) ⊆ (tr t).erase q := fun p hp => by
        obtain ⟨-, h1, -, h2⟩ := mem_filter.1 hp
        exact mem_erase.2 ⟨h2.symm, h1⟩
      refine (card_le_card this).trans ?_
      rw [card_erase_of_mem h, h3]
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun p _ h' => h h'.2.1
  refine (sum_le_sum fun t _ => h2 t).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have := hm q
  unfold At at this
  rw [this, mul_comm]

/-- A line that avoids a set `W` and the points with many lines to `M₀` or `M₁`. -/
lemma low_line {W M₀ M₁ : Finset P} {N B : ℕ} (hW : W.card ≤ 4 * N) (h0 : M₀.card ≤ 2 * N) (h1 : M₁.card ≤ 2 * N) (m0 : 0 < m)
    (hv : 12 * N * (B + 1) + 24 * (m * N) < (B + 1) * Fintype.card P) :
    ∃ t, ∀ p ∈ tr t, p ∉ W ∧ lnk tr M₀ p ≤ B ∧ lnk tr M₁ p ≤ B := by
  have bad : ∀ M : Finset P, M.card ≤ 2 * N → (B + 1) * (univ.filter fun p => B < lnk tr M p).card ≤ 4 * (m * N) := by
    intro M hM
    have h2 := lnk_sum h3 hm M
    have h4 : (univ.filter fun p => B < lnk tr M p).card • (B + 1) ≤ ∑ p ∈ univ.filter fun p => B < lnk tr M p, lnk tr M p :=
      card_nsmul_le_sum _ _ _ fun p hp => (mem_filter.1 hp).2
    have h5 : ∑ p ∈ univ.filter (fun p => B < lnk tr M p), lnk tr M p ≤ ∑ p, lnk tr M p :=
      sum_le_sum_of_subset (subset_univ _)
    have h6 := Nat.mul_le_mul_right (2 * m) hM
    rw [smul_eq_mul] at h4
    calc _ = (univ.filter fun p => B < lnk tr M p).card * (B + 1) := mul_comm _ _
      _ ≤ 2 * N * (2 * m) := h4.trans (h5.trans (h2.trans h6))
      _ = _ := by ring
  by_contra hcon
  push Not at hcon
  set X := W ∪ ((univ.filter fun p => B < lnk tr M₀ p) ∪ (univ.filter fun p => B < lnk tr M₁ p)) with hX
  have h2 : (univ : Finset T) ⊆ X.biUnion fun p => At tr p := by
    intro t _
    obtain ⟨p, hp, h⟩ := hcon t
    refine mem_biUnion.2 ⟨p, ?_, mem_At.2 hp⟩
    by_contra hX'
    simp only [hX, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at hX'
    have := h hX'.1 hX'.2.1
    have := hX'.2.2
    omega
  have h4 := (card_le_card h2).trans card_biUnion_le
  rw [sum_congr rfl fun p _ => hm p, sum_const, smul_eq_mul, card_univ] at h4
  have h5 := lines3 h3 hm
  have h6 : Fintype.card P ≤ 3 * X.card := by
    refine Nat.le_of_mul_le_mul_right ?_ m0
    rw [← h5]; calc _ ≤ 3 * (X.card * m) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  have h7 : X.card ≤ W.card + ((univ.filter fun p => B < lnk tr M₀ p).card + (univ.filter fun p => B < lnk tr M₁ p).card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have b0 := bad M₀ h0
  have b1 := bad M₁ h1
  have h8 := Nat.mul_le_mul_left (B + 1) (h6.trans (Nat.mul_le_mul_left 3 h7))
  have h9 := Nat.mul_le_mul_left (B + 1) hW
  nlinarith
end

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The numbers for the merged count. -/
def Big (m B : ℕ) : Prop := (B ≤ 12 ∧ 105 ≤ m ∧ m ≤ 170) ∨
  ∃ L', 8 ≤ L' ∧ B + 4 ≤ 2 * L' ∧ 18 * L' + 21 ≤ m ∧ L' * L' + 8 * L' + 32 ≤ m

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

lemma un_ge1 (k : ZMod 2) : i k + 1 ≤ un (trh a b D) (bagC a b c D g i neg) (g k : G ⧸ D) := by
  obtain ⟨y, h1, h2⟩ := ReflDense.nb_P H R k
  have n1 : hx a b y ∉ (Icc 1 (i k)).image fun j => hx a b (g k * (c * b) ^ j) := by
    intro h
    obtain ⟨j, hj, e⟩ := mem_image.1 h
    obtain ⟨h0, hj⟩ := mem_Icc.1 hj
    have h3 : (g (k + 1) : G ⧸ D) ∈ trh a b D (hx a b (g k * (c * b) ^ j)) := by
      rw [e, trh_hx H]; simp only [tri, mem_insert, mem_singleton, ← h2, ← h1]
      tauto
    rcases (mem_hx H xb xc E).1 h3 with h | ⟨s, h⟩
    · rw [p_pow H] at h; exact (u1 k).1 (R.inj _ _ h)
    · exact exOff H xb xc E R h0 hj s (Or.inl ⟨k + 1, h.symm⟩)
  have h : ((Icc 1 (i k)).image fun j => hx a b (g k * (c * b) ^ j)).card = i k := by
    rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j hj l hl h
    have t := R.turn k
    have hj := mem_Icc.1 (mem_coe.1 hj)
    have hl := mem_Icc.1 (mem_coe.1 hl)
    exact hx_num H xb xc (by omega) (by omega) h
  rw [← h, ← card_insert_of_notMem n1]
  refine card_le_card fun t ht => ?_
  have hy : ∀ l, l = k ∨ l = k + 1 → (g l : G ⧸ D) ∈ trh a b D (hx a b y) := by
    rintro l hl
    rw [trh_hx H]; simp only [tri, mem_insert, mem_singleton]
    rcases hl with rfl | rfl
    · rw [← h2]; exact Or.inr (Or.inl rfl)
    · rw [← h1]; exact Or.inl rfl
  rcases mem_insert.1 ht with rfl | ht
  · refine mem_filter.2 ⟨mem_At.2 (hy k (Or.inl rfl)), fun h => ?_⟩
    have := h _ (hy k (Or.inl rfl)) _ (hy (k + 1) (Or.inr rfl)) ((bagC_on H I xa xb xc E R (Or.inl ⟨k + 1, rfl⟩)).2 (Or.inl ⟨k, rfl⟩))
    exact (u1 k).1 (R.inj _ _ this).symm
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 ht
    have hj := mem_Icc.1 hj
    exact mem_filter.2 ⟨mem_At.2 (P_on H I xa xb xc E R k j), expl H I xa xb xc E R hj.1 hj.2⟩

/-- **The merged count.** -/
theorem rainy_low {N B : ℕ} (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b))
    (hn : Big (orderOf (c * b)) B) (hv : Even (Nat.card (G ⧸ D))) (hN : ∀ k, i k + 1 = N) (hN2 : 2 * N + 3 ≤ orderOf (c * b))
    (hm : 12 * N * (B + 1) + 24 * (orderOf (c * b) * N) < (B + 1) * Nat.card (G ⧸ D)) : Rainy a b c D g i neg := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have h105 : 93 ≤ orderOf (c * b) := by
    rcases hn with h | ⟨L', h1, h2, h3, h4⟩
    · omega
    · nlinarith
  have Hf := ReflFine.toSy H I xa xb xc E R hL hD (by omega) (by omega) (by omega)
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have i0 := hN 0
  have i1 := hN 1
  rw [Nat.card_eq_fintype_card] at hm
  obtain ⟨t₀, ht₀⟩ := low_line (N := N) (M₀ := Mf a b c D g i 0) (M₁ := Mf a b c D g i 1) Hf.card3 Hf.deg (card_Wd H I xa xb xc E R hN) (by omega) (by omega) (by omega) hm
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective t₀
  have htr : trh a b D (hx a b f) = tri a b D f := trh_hx H f
  obtain ⟨w₁, w₂, w₃, n12, n13, n23, hw⟩ := card_eq_three.1 (Hf.card3 (hx a b f))
  have sg : ∀ w, w ∉ Wd a b c D g i neg → ∀ q, bagC a b c D g i neg q = bagC a b c D g i neg w → q = w := by
    intro w hp q h
    have h1 : ¬ OnC a b c D g i neg w := fun h' => hp (mem_union_left _ (mem_Cf.2 h'))
    have h2 : ¬ ∃ q, Bd a b c D g i w q := fun h' => hp (mem_union_right _ (mem_M.2 h'))
    rcases (ch_iff H I xa xb xc E R h1).1 h with h | h | ⟨s, -, h, -⟩
    exacts [h, absurd ⟨_, h⟩ h2, absurd ⟨_, h⟩ h2]
  have nbw : ∀ p q, p ∈ trh a b D (hx a b f) → q ∈ trh a b D (hx a b f) → p ≠ q →
      2 ≤ (univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t).card := fun p q hp hq hne =>
    line_two H xb xc E hne (nb_of_on H hne (mem_trh.1 hp) (mem_trh.1 hq))
  have K : Tri (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1)
      (hx a b f) w₁ w₂ w₃ B := by
    refine ⟨n12, n13, n23, hw, fun w h => ?_, nbw _ _ (by rw [hw]; simp) (by rw [hw]; simp) n12.symm,
      nbw _ _ (by rw [hw]; simp) (by rw [hw]; simp) n13.symm⟩
    obtain ⟨k1, k2, k3⟩ := ht₀ w (by change w ∈ trh a b D (hx a b f); rw [hw]; simpa using h)
    exact ⟨fun h => k1 (mem_union_left _ h), fun h => k1 (mem_union_right _ (mem_union_left _ h)),
      fun h => k1 (mem_union_right _ (mem_union_right _ h)), sg w k1, k2, k3⟩
  have hodd := odd_cycles H I xa xb xc E R hv
  have al := fun w h => (K.off w h).2.2.2.1
  have hoV : Odd (Fintype.card (Vm (bagC a b c D g i neg) w₂ w₃)) := by
    have h1 : Fintype.card (Vm (bagC a b c D g i neg) w₂ w₃) = (univ \ {bagC a b c D g i neg w₂, bagC a b c D g i neg w₃}).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    have h2 := card_sdiff_add_card_eq_card (subset_univ ({bagC a b c D g i neg w₂, bagC a b c D g i neg w₃} : Finset (Cyl a b c g i neg)))
    rw [card_pair (fun h => K.n23 (al w₃ (by simp) _ h)), card_univ, ← h1] at h2
    rw [Nat.card_eq_fintype_card] at hodd
    obtain ⟨z, hz⟩ := hodd
    exact ⟨z - 1, by omega⟩
  have u0 := un_ge1 H I xa xb xc E R 0
  have u1 := un_ge1 H I xa xb xc E R 1
  have hT : ∃ S : Finset (TU (trh a b D) (bgm K)), IsForest (ta (trh a b D) (bgm K)) S ∧
      2 * S.card + 1 = Fintype.card (Vm (bagC a b c D g i neg) w₂ w₃) := by
    rcases hn with ⟨h1, h2, h3⟩ | ⟨L', h1, h2, h3, h4⟩
    · have Ht := ReflTiny.toSy H I xa xb xc E R (L := 8) (W := 12) (ReflLift.col_mono hL (by norm_num)) hD
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h2, h3⟩)))
      have q0 := ReflTiny.un_le' H I xa xb xc E R hL 0
      have q1 := ReflTiny.un_le' H I xa xb xc E R hL 1
      refine ReflTiny.exists_forest (merged_tiny (L' := 8) (W := 12) Hf K (by norm_num) (by omega) (by omega) (by omega) (by omega)
        ?_ (by omega) (by omega) ?_ Ht.adj (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h2, h3⟩)))) hoV
      · intro p q t h1 h2 h3 X
        exact ReflFine.pair_lnk H E hL (nb_of_on H h3 (mem_trh.1 h1) (mem_trh.1 h2)) X
      · intro p q t h1 h2 h3 X
        refine (card_le_card fun x hx => ?_).trans (ReflFine.cnb_le hL (nb_of_on H h3 (mem_trh.1 h1) (mem_trh.1 h2)))
        obtain ⟨-, ⟨s, s1, s2, s3⟩, s', s1', s2', s3'⟩ := mem_filter.1 hx
        exact ReflFine.mem_cnb.2 ⟨nb_of_on H s3.symm (mem_trh.1 s1) (mem_trh.1 s2),
          nb_of_on H s3'.symm (mem_trh.1 s1') (mem_trh.1 s2')⟩
    · exact ReflFine.exists_forest (merged_fine (L' := L') Hf K (by omega) (by omega) (by omega) (by omega) (by omega) h3 h4) hoV
  obtain ⟨S, hS, hc⟩ := hT
  obtain ⟨S', s1, s2, s3, s4⟩ := tree_of_merged K hS hc Hf.surj
  have hrep : ∀ t : Hx a b, hx a b t.out = t := fun t => QuotientGroup.out_eq' t
  have hus : ∀ t ∈ S', ∀ x, hx a b x = t → cyl a b c g i neg x = bagC a b c D g i neg (x : G ⧸ D) := fun t ht x hx' =>
    cyl_bag H I xa xb xc E R fun k j h0 hj h => us_ne H I xa xb xc E R (s1 t ht) k (by omega) (hx'.symm.trans h)
  have tJ : JoinsV a b (cyl a b c g i neg) (S'.image fun t => t.out) := by
    intro Q hQ
    refine s4 Q fun t ht => ?_
    obtain ⟨q1, q2⟩ := hQ t.out (mem_image_of_mem _ ht)
    have key : ∀ p ∈ trh a b D t, Q (cyl a b c g i neg t.out) (bagC a b c D g i neg p) := by
      intro p hp
      rw [← hrep t, trh_hx H] at hp
      simp only [tri, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hus t ht _ (hrep t)]
      · rw [← hus t ht _ ((hx_a H _).trans (hrep t))]; exact q1
      · rw [← hus t ht _ ((hx_a H _).trans ((hx_b H _).trans (hrep t)))]; exact q2
    exact fun p hp q hq => Q.trans (Q.symm (key p hp)) (key q hq)
  refine ⟨S'.image fun t => t.out, ?_, tJ, ?_, (hx a b f).out, mem_image_of_mem _ s2, ?_⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.1 he
    exact us_free H I xa xb xc E R (by rw [hrep]; exact s1 t ht)
  · have h1 := joins_card tJ
    have h2 := card_image_le (s := S') (f := fun t => t.out)
    rw [Nat.card_eq_fintype_card] at h1 ⊢
    omega
  · intro y hy
    refine gd_of H I xa xb xc E R (ht₀ _ ?_).1
    change (y : G ⧸ D) ∈ trh a b D (hx a b f)
    rw [← hrep (hx a b f), trh_hx H]
    simp only [tri, mem_insert, mem_singleton]
    rcases hy with rfl | rfl | rfl <;> simp
end

end ReflReduce
