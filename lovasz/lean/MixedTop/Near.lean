import MixedTop.Num

/-! If there is no spanning forest of the bags, then there are at most `12 m` points. -/

namespace MixedTop

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Dense
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp Usable sum_dF)
open Classical

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {lo : P → ℕ} {m n e r S : ℕ}
variable (B : BagW tr X bag lo m n e r S) (N : Normal fun t => (tr t).image bag)
include B

/-- The points of a good line. -/
lemma good_pts (d : P) {t : T} (ht : t ∈ hG N (wt' X bag) m) {p : P} (hp : p ∈ tr t)
    (hne : p ≠ zz X bag N d t) : p ∈ hA N X m := by
  obtain ⟨z1, z2⟩ := zz_spec B N d t ht
  obtain ⟨h2, -⟩ := mem_filter.1 ht
  obtain ⟨-, Y, h1, h4⟩ := mem_filter.1 h2
  have hin : ∀ {q}, q ∈ tr t → pa N q = Y → q ∈ hA N X m := fun hq h =>
    mem_filter.2 ⟨mem_univ _, B.avoid t _ hq, h ▸ h1⟩
  refine hin hp ?_
  by_contra hpY
  have hzY : pa N (zz X bag N d t) ≠ Y := fun h => z2 (hin z1 h)
  have h5 : ({p, zz X bag N d t} : Finset P) ⊆ (tr t).filter fun p => ¬ pa N p = Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [mem_filter.2 ⟨hp, hpY⟩, mem_filter.2 ⟨z1, hzY⟩]
  have h6 := card_le_card h5
  rw [card_pair hne] at h6
  have h3 : (tr t).card = ((tr t).filter fun p => pa N p = Y).card +
      ((tr t).filter fun p => ¬ pa N p = Y).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter_not _ _ _), filter_union_filter_not_eq]
  rw [← ct_eq B N, h4, B.Γ.card3] at h3
  omega

lemma disj_AZ {p : P} (h : p ∈ hA N X m) (h' : p ∈ zS N X bag) : False := by
  have h1 := (mem_filter.1 h).2.2.1
  have h2 := (mem_filter.1 h').2.2.1
  omega

/-- A good line has exactly one point in `zS`. -/
lemma good_one (d : P) {t : T} (ht : t ∈ hG N (wt' X bag) m) :
    ((tr t).filter fun p => p ∈ zS N X bag) = {zz X bag N d t} := by
  ext p
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact disj_AZ B N (good_pts B N d ht h1 hne) h2
  · rintro rfl; exact ⟨(zz_spec B N d t ht).1, zz_mem B N d t ht⟩

/-- the good lines, counted at their outer points -/
lemma good_count (d : P) :
    ∑ p ∈ zS N X bag, gz (hG N (wt' X bag) m) (zz X bag N d) p = (hG N (wt' X bag) m).card :=
  (card_eq_sum_card_fiberwise fun t ht => mem_coe.2 (zz_mem B N d t (mem_coe.1 ht))).symm

/-- The lines that meet the huge parts or the parts of the kind `Z0` and are not good. -/
lemma not_good_card : (univ.filter fun t => t ∉ hG N (wt' X bag) m ∧
      ∃ p ∈ tr t, p ∈ hA N X m ∪ zS N X bag).card + (hF N m).card + (hG N (wt' X bag) m).card ≤
    m * (hA N X m).card + (hN N m).card := by
  set F := hF N m
  set Gd := hG N (wt' X bag) m
  set A := hA N X m
  set M := univ.filter fun t => t ∉ F ∧ ∃ p ∈ tr t, p ∈ A
  have hGF : Gd ⊆ F := filter_subset _ _
  -- lines that are not hosted by huge parts
  have h1 : M.card + 2 * F.card ≤ m * A.card := by
    have e1 : ∑ p ∈ A, dF F (hp N) p = 2 * F.card := sum_dF (host_hF B N)
    have e2 : M.card ≤ ∑ p ∈ A, (M.filter fun t => p ∈ tr t).card := by
      refine (card_le_card fun t ht => ?_).trans card_biUnion_le
      obtain ⟨-, -, p, h2, h3⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨p, h3, mem_filter.2 ⟨ht, h2⟩⟩
    rw [← e1]
    refine (Nat.add_le_add_right e2 _).trans ?_
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => ?_
    refine le_trans ?_ (B.Γ.deg p)
    rw [dF, ← card_union_of_disjoint]
    · refine card_le_card (union_subset ?_ ?_)
      · exact fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩
      · intro t ht
        obtain ⟨h2, h3⟩ := mem_filter.1 ht
        exact mem_filter.2 ⟨mem_univ _, (host_hF B N).sub t h2 h3⟩
    · exact disjoint_left.2 fun t h2 h3 =>
        (mem_filter.1 (mem_filter.1 h2).1).2.1 (mem_filter.1 h3).1
  have h2 : (univ.filter fun t => t ∉ Gd ∧ ∃ p ∈ tr t, p ∈ A ∪ zS N X bag) ⊆
      (M ∪ (F \ Gd)) ∪ hN N m := by
    intro t ht
    obtain ⟨-, h2, p, h3, h4⟩ := mem_filter.1 ht
    by_cases hF : t ∈ F
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨hF, h2⟩))
    rcases mem_union.1 h4 with h4 | h4
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hF, p, h3, h4⟩))
    · obtain ⟨Y, hY⟩ := hosted B N (⟨h3, (mem_filter.1 h4).2.2⟩ : outer N (wt' X bag) t p)
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, Y, fun h =>
        hF (mem_filter.2 ⟨mem_univ _, Y, h, hY⟩), hY⟩)
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h4 := card_sdiff_add_card_eq_card hGF
  omega

end

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {lo : P → ℕ} {m n e r S : ℕ}

/-- **Few points.** If a set and its complement both have at least `2 m / 3` points, then at least
`4 m² / 9` lines cross. If the usable lines have a normal structure, then there are at most `12 m` points. -/
theorem few_points
    (hcut : ∀ C : Finset P, 2 * m ≤ 3 * C.card → 2 * m ≤ 3 * Cᶜ.card →
      4 * (m * m) ≤ 9 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : BagW (fun t : {t // Usable tr X bag t} => tr t.1) X bag lo m n e r S)
    (N : Normal fun t : {t // Usable tr X bag t} => (tr t.1).image bag)
    (hU : (univ.filter fun t => ¬ Usable tr X bag t).card ≤ r * m) :
    Fintype.card P ≤ 12 * m := by
  obtain ⟨n1, n2, n6, n7⟩ := numbers B N
  obtain ⟨Q, hQ⟩ : ∃ Q, 4 * r + 2 * S + 2000 = Q := ⟨_, rfl⟩
  have hm := B.H.hm
  have hrS := B.hrS
  have hr := B.hr
  have hS := B.hS
  have he := B.he
  rw [hQ] at n2 n6 hrS
  have m0 : 0 < m := by omega
  obtain ⟨d, -⟩ : ∃ d : P, d ∈ hA N X m := card_pos.1 (by omega)
  have k2 := good_count B N d
  have k3 := sum_nz' B N
  have k5 := not_good_card B N
  set A := hA N X m with hAdef
  set Z := zS N X bag with hZdef
  set Gd := hG N (wt' X bag) m with hGd
  have hgF : Gd.card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  -- good lines among all lines
  let 𝒢 : Finset T := Gd.image Subtype.val
  have hAZ : Disjoint A Z := disjoint_left.2 fun p => disj_AZ B N
  set U := A ∪ Z with hUdef
  have h𝒢U : ∀ t ∈ 𝒢, ∀ p ∈ tr t, p ∈ U := by
    intro t ht p hp
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    by_cases h : p = zz X bag N d t'
    · exact mem_union_right _ (h ▸ zz_mem B N d t' ht')
    · exact mem_union_left _ (good_pts B N d ht' hp h)
  -- lines that meet `U` and are not good
  set b := (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U).card with hb
  have cU : b + (hF N m).card + Gd.card ≤ r * m + m * A.card + (hN N m).card := by
    have h1 : (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U) ⊆
        (univ.filter fun t => ¬ Usable tr X bag t) ∪
          (univ.filter fun t : {t // Usable tr X bag t} => t ∉ Gd ∧ ∃ p ∈ tr t.1, p ∈ U).image
            Subtype.val := by
      intro t ht
      obtain ⟨-, h2, h3⟩ := mem_filter.1 ht
      by_cases h : Usable tr X bag t
      · exact mem_union_right _ (mem_image.2 ⟨⟨t, h⟩, mem_filter.2 ⟨mem_univ _, fun h4 =>
          h2 (mem_image.2 ⟨⟨t, h⟩, h4, rfl⟩), h3⟩, rfl⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right hU _))
    have h3 : ((univ.filter fun t : {t // Usable tr X bag t} => t ∉ Gd ∧ ∃ p ∈ tr t.1, p ∈ U).image
        Subtype.val).card + (hF N m).card + Gd.card ≤ m * A.card + (hN N m).card := by
      refine (Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _).trans ?_
      convert k5
    omega
  -- the size of `Z`
  have s3 : m * Z.card ≤ Gd.card + (hN N m).card + 2 * r * m := by
    have h1 : ∑ z ∈ Z, lo z ≤ 2 * r * m :=
      (sum_le_sum_of_subset fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩).trans
        B.loss
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add k2.le k3) h1)
    rw [mul_comm m, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun p hp => gz_big B N d (z := p) hp
  have e2 : 2 * r * m = 2 * (r * m) := by ring
  have eQ' : 50 * Q * m = 50 * (Q * m) := by ring
  rw [e2] at s3
  rw [eQ'] at n2
  have q1 : 10 * (Q * m) ≤ m * m := by
    calc _ = 10 * Q * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hrS
  have q2 : 149 * (r * m) ≤ m * m := by
    calc _ = 149 * r * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hr
  have Z2 : 2 * Z.card ≤ A.card + 2 * m := by
    refine Nat.le_of_mul_le_mul_left (c := m) ?_ m0
    calc m * (2 * Z.card) = 2 * (m * Z.card) := by ring
      _ ≤ m * A.card + 2 * (m * m) := by omega
      _ = _ := by ring
  have b2 : 9 * b < 4 * (m * m) := by
    have := Nat.mul_pos m0 m0
    omega
  -- the points off `U`
  have cW : (univ.filter fun t => (∃ p ∈ tr t, p ∈ U) ∧ ∃ p ∈ tr t, p ∉ U).card ≤ b := by
    refine card_le_card fun t ht => ?_
    obtain ⟨-, ⟨p, h1, h2⟩, q, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, fun h => h4 (h𝒢U t h q h3), p, h1, h2⟩
  have hAU : A.card ≤ U.card := card_le_card subset_union_left
  have W1 : 3 * Uᶜ.card < 2 * m := by
    by_contra hcon
    push Not at hcon
    have h3 := hcut U (by omega) hcon
    omega
  have cP : Fintype.card P = A.card + Z.card + Uᶜ.card := by
    rw [← card_union_of_disjoint hAZ, ← hUdef, card_add_card_compl]
  omega

end MixedTop
