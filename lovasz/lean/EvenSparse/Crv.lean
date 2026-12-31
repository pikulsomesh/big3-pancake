import ReflEvenCore.Slots

/-! The closed curve through two points: the letters at the two points of a simple band, and the cycles
that meet only special points. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore
open Reflection (BK Bd Cm Dirty cyl cyl_eq t2 u1 nxt_nb)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Wk a b c D χ g i neg)
include H I xa xb xc R

omit I xa in
lemma onC_no {x : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) : ¬ InC b c g i x := fun h1 => by
  obtain ⟨k, hk⟩ := InC.on H (cv H xb xc R) h1
  exact h (Or.inl ⟨k, hk⟩)

omit I in
/-- At a point with one band there is one cut edge. -/
lemma cut_only {u y : G} (hu : Cut a b c g i neg u) (hc : ¬ Cm a b c D g i (u : G ⧸ D))
    (hy : InB a b c g i neg y) (e : (y : G ⧸ D) = u) : y = u ∨ y = u * b := by
  obtain ⟨u', h1, h2, h3⟩ := InB.pt H (cv H xb xc R) hy
  have : u' = u := by
    by_contra hne
    obtain ⟨k, j, s, j', s', h0, hj, h0', hj', e1, e2, -⟩ := cut_two H xa xb xc R h1 hu (h2.symm.trans e) hne
    refine hc fun l => ?_
    rw [← e, h2]
    rcases t2 k l with rfl | rfl
    exacts [⟨_, j, s, h0, hj, e1, rfl⟩, ⟨_, j', s', h0', hj', e2, rfl⟩]
  rwa [this] at h3

/-- The letters at the points of a simple band. -/
lemma col_band {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    (hc : ∀ s, ¬ Cm a b c D g i (nb a b (g k * (c * b) ^ j) s : G)) {z : G} (hz : z = g k * (c * b) ^ j) :
    (col0 a b c g i neg z = c ∧ col0 a b c g i neg (z * b) = c) ∧
    ∀ u, (u = z * a * b ∨ u = z * b * a) → χ u = 1 ∧
      col0 a b c g i neg u = b ∧ col0 a b c g i neg (u * b) = b ∧
      ∀ y : G, (y : G ⧸ D) = u → y ≠ u → y ≠ u * b → col0 a b c g i neg y = a := by
  subst hz
  have C := cv H xb xc R
  refine ⟨⟨?_, ?_⟩, fun u hu => ?_⟩
  · unfold col0; rw [ite_eq_left (show InC b c g i _ from ⟨k, j, hj, Or.inl rfl⟩)]
  · unfold col0
    rw [ite_eq_left]
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    exact ⟨k, l, by omega, Or.inr (pow_b H _ _)⟩
  have hcut : Cut a b c g i neg u := Or.inl ⟨k, j, h0, hj, hu.symm.imp id id⟩
  have hp : ∃ s, (u : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) := by
    rcases hu with rfl | rfl
    exacts [⟨false, H.pb _⟩, ⟨true, rfl⟩]
  obtain ⟨s, hs⟩ := hp
  have hoff : ¬ OnC a b c D g i neg (u : G ⧸ D) := by rw [hs]; exact exOff H xb xc R h0 hj s
  have cb : ∀ y, InB a b c g i neg y → col0 a b c g i neg y = b := fun y hy => by
    unfold col0; rw [ite_eq_right (not_both H C hy), ite_eq_left hy]
  refine ⟨cut_sg H xa xb xc R hcut, cb _ ⟨u, hcut, Or.inl rfl⟩, cb _ ⟨u, hcut, Or.inr rfl⟩, fun y hy h1 h2 => ?_⟩
  refine ShortChains.col_a (onC_no H xb xc R (by rwa [hy])) fun h3 => ?_
  rcases cut_only H xa xb xc R hcut (by rw [hs]; exact hc s) h3 hy with h | h
  exacts [h1 h, h2 h]

variable [Finite G]

/-- A cycle that meets only special points contains `g 0`, or an element of a point next to `P_0` and `P_1`. -/
lemma spec {x : G} (hd : ∀ y, Re a b c g i neg x y → Dirty a b c D g i neg (y : G ⧸ D)) :
    ∃ u, Re a b c g i neg x u ∧ (u = g 0 ∨ ((∀ k, (u : G ⧸ D) ≠ g k) ∧ ∀ k, Nb a D (g k : G ⧸ D) (u : G ⧸ D))) := by
  obtain ⟨y, y1, y2, y3⟩ := rep_reach H I xa xb xc R x
  by_cases h : ∃ k, (y : G ⧸ D) = g k
  · obtain ⟨k, hk⟩ := h
    exact ⟨g 0, y3.trans ((P_reach H I xa xb xc R k).trans (full_P H I xa xb xc (cv H xb xc R) hk y1)).symm,
      Or.inl rfl⟩
  push Not at h
  rcases hd y y3 with (⟨k, hk⟩ | ⟨k, hk, h1⟩) | h1 | ⟨q, ⟨k, j, s, h0, hj, e1, e2⟩, h2⟩
  · exact absurd hk (h k)
  · refine ⟨y, y3, Or.inr ⟨h, fun l => ?_⟩⟩
    refine nb_of_on H (h l).symm (h := hx a b (g k * (c * b) ^ (i k + 1))) ?_ (by
      rw [h1, nxt_nb]; exact On.nb H _ _)
    rcases t2 k l with rfl | rfl
    · exact onP2 H l _
    · rw [← next_n H R hk]; exact On.nb H _ _
  · exact ⟨y, y3, Or.inr ⟨h, fun l => (h1 l).elim fun q hq => bk_nbr H xb xc R hq⟩⟩
  · have b1 := (band_ends H I xa xb xc (cv H xb xc R) h0 hj).2.1
    have b2 := full_off2 H I xa xb xc R h (y := nb a b (g k * (c * b) ^ j) s) e1.symm
    refine ⟨nb a b (g k * (c * b) ^ j) (!s), (y3.trans b2).trans ?_, Or.inr ⟨fun l hl => ?_, fun l => ?_⟩⟩
    · cases s
      exacts [b1, b1.symm]
    · exact exOff H xb xc R h0 hj _ (Or.inl ⟨l, hl⟩)
    · rw [← e2]; exact (h2 l).elim fun q hq => bk_nbr H xb xc R hq

/-- An untouched hexagon at such an element. The points in `Y` and the numbers in `B` are avoided. -/
lemma slot {u : G} (hu : u = g 0 ∨ ∀ k, (u : G ⧸ D) ≠ g k) {M : ℕ} (hn : Num a b c D M)
    (hM : M ≤ orderOf (c * b)) {J : ℕ} (hJ : ∀ k, i k ≤ J) (Y : Finset (G ⧸ D)) (hY : ∀ k, (g k : G ⧸ D) ∈ Y)
    (B : Finset ℕ) (hm : 2 * Y.card + B.card + J + 2 < M) :
    ∃ j, J + 2 ≤ j ∧ j < M ∧ j ∉ B ∧ (∀ s, ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y) ∧ Re a b c g i neg u (u * (c * b) ^ j) ∧
      ∀ x ∈ hexagon a b (u * (c * b) ^ j), col0 a b c g i neg x = a := by
  obtain ⟨j, hj, hjB, f⟩ : ∃ j ∈ Finset.Ico (J + 2) M, j ∉ B ∧
      ∀ s, ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y := by
    by_contra hcon
    have hbad : Finset.Ico (J + 2) M ⊆ B ∪ (Finset.univ : Finset Bool).biUnion fun s =>
        (Finset.Ico (J + 2) M).filter fun j => ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∈ Y := by
      intro j hj
      by_contra h
      rw [Finset.mem_union, not_or, Finset.mem_biUnion] at h
      exact hcon ⟨j, hj, h.1, fun s hs => h.2 ⟨s, Finset.mem_univ _, Finset.mem_filter.2 ⟨hj, hs⟩⟩⟩
    have h1 := (Finset.card_le_card hbad).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ Y.card fun s _ => ?_)) _))
    · rw [Nat.card_Ico, Finset.card_univ, Fintype.card_bool, smul_eq_mul] at h1
      omega
    · refine Finset.card_le_card_of_injOn (fun j => ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D))
        (fun j hj => (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2) fun j hj l hl h => ?_
      have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      have h3 := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).1
      exact hn u j l s h2.2 h3.2 h
  have hj := Finset.mem_Ico.1 hj
  have pe : ((u * (c * b) ^ j : G) : G ⧸ D) = u := p_pow H _ _
  have noP : ∀ k, (u : G ⧸ D) ≠ g k → ¬ On a b D (g k : G ⧸ D) (hx a b (u * (c * b) ^ j)) := by
    intro k hk h
    obtain ⟨s, hs⟩ := on_nb H h (by rw [pe]; exact hk.symm)
    exact f s (by rw [← hs]; exact hY k)
  refine ⟨j, hj.1, hj.2, hjB, f, ?_, ?_⟩
  · rcases hu with rfl | hu
    · refine full_P H I xa xb xc (cv H xb xc R) pe ?_
      rintro ⟨k, l, h0, hl, h⟩
      have h1 : hx a b (g 0 * (c * b) ^ j) = hx a b (g k * (c * b) ^ l) := by
        rcases h with h | h <;> rw [h]
        rw [hx_b H]
      have t := R.turn k
      have i0 := hJ k
      rcases t2 0 k with rfl | rfl
      · have := hx_num H xb xc (by omega) (by omega) h1; omega
      · exact noP _ (fun h2 => (u1 0).1 (R.inj _ _ h2.symm)) ⟨_, h1.symm, p_pow H _ _⟩
    · exact full_off2 H I xa xb xc R hu pe
  · rcases hu with rfl | hu
    · have key : ∀ k l, l ≤ i k + 1 → hx a b (g k * (c * b) ^ l) ≠ hx a b (g 0 * (c * b) ^ j) := by
        intro k l hl h
        have t := R.turn k
        have i0 := hJ k
        rcases t2 0 k with rfl | rfl
        · have := hx_num H xb xc (by omega) (by omega) h; omega
        · exact noP _ (fun h2 => (u1 0).1 (R.inj _ _ h2.symm)) ⟨_, h, p_pow H _ _⟩
      intro x hx0
      rw [hx_iff H] at hx0
      refine ShortChains.col_a ?_ ?_
      · rintro ⟨k, l, hl, rfl | rfl⟩
        · exact key k l (by omega) hx0
        · rw [← pow_b H, hx_b H] at hx0
          exact key k (l + 1) (by omega) hx0
      · rintro ⟨v, hv, h⟩
        have h3 : hx a b v = hx a b (g 0 * (c * b) ^ j) := by
          rcases h with rfl | rfl
          · exact hx0
          · rwa [hx_b H] at hx0
        rcases cut_form H hv with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
        · rw [nxt, hx_a H, hx_b H] at h3
          exact key k _ le_rfl h3
        · exact key k l (by omega) (h4.symm.trans h3)
    · exact untouched_of H R fun k => noP k (hu k)

end

end EvenSparse
