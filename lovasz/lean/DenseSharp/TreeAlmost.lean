import DenseSharp.TreeLines

/-! Almost all lines are good: the points in parts of the kind `Z0` are an almost
exact set, with explicit numbers. -/

namespace DenseSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Dense
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp Usable sum_dF)
open Classical

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {lo : P → ℕ} {m n e r S : ℕ}
variable (B : BagS tr X bag lo m n e r S) (N : Normal fun t => (tr t).image bag)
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

/-- The arithmetic of `almost`, with `m m` and `m` times a number as unknowns. -/
lemma almost_num {M m R S E A F Gd ν Z b : ℕ}
    (n2 : 49 * A + 46 * F + 100 * ν ≤ 98 * F + 46 * Gd + (200 * R + 100 * S + 100000 * m))
    (n7 : 2 * F ≤ A) (hg : Gd ≤ F) (cU : b + F + Gd ≤ R + A + ν) (s3 : Z ≤ Gd + ν + 2 * R)
    (s4 : Gd ≤ Z) (u1 : 1100 * (246 * R + 100 * S + 100000 * m) ≤ M)
    (a1 : A ≤ 2 * E + 6 * S + (4 * R + 2 * S + 2000 * m)) (a2 : 3999 * M ≤ 1000 * A)
    (a3 : E ≤ 3 * M) :
    50600 * b ≤ M ∧ 10000 * Z ≤ 30001 * M ∧ 1999 * M ≤ 1000 * Z := by
  have b1 : 46 * b ≤ 246 * R + 100 * S + 100000 * m := by linarith
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Almost all lines are good.** -/
theorem almost (Γ : GeoL tr m) (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : BagS (fun t : {t // Usable tr X bag t} => tr t.1) X bag lo m n e r S)
    (N : Normal fun t : {t // Usable tr X bag t} => (tr t.1).image bag)
    (hU : (univ.filter fun t => ¬ Usable tr X bag t).card ≤ r * m)
    (hn : 20000 * n ≤ m) (hrS : 1100 * (246 * r + 100 * S + 100000) ≤ m)
    {L : ℕ} (hLn : L ≤ n) (hL : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → (com tr p q).card ≤ L) :
    ∃ Z : Finset P, (∀ p ∈ Z, p ∉ X ∧ (bp X bag (bag p)).card = 1) ∧
      50000 * (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card ≤ m * m ∧
      10000 * Z.card ≤ 30001 * m ∧ 5998 * m ≤ 1000 * Fintype.card P ∧
      10000 * Fintype.card P ≤ 90003 * m ∧ 3998 * m ≤ 2000 * e := by
  have hL' : ∀ t : {t // Usable tr X bag t}, ∀ p ∈ tr t.1, ∀ q ∈ tr t.1, p ≠ q →
      (com (fun t : {t // Usable tr X bag t} => tr t.1) p q).card ≤ L := by
    intro t p hp q hq hpq
    refine (card_le_card fun r hr => ?_).trans (hL t.1 p hp q hq hpq)
    obtain ⟨⟨t1, h1⟩, t2, h2⟩ := mem_com.1 hr
    exact mem_com.2 ⟨⟨t1.1, h1⟩, t2.1, h2⟩
  have hX' : 50000 * (4 * r + 2 * S + 2000) ≤ m := by linarith
  have four := numbers_four B N hLn hn hX' hL'
  obtain ⟨n1, n2, -, n6, n7⟩ := numbers B N
  have hm := B.H.hm
  have m0 : 0 < m := by omega
  have he := B.he
  obtain ⟨d, -⟩ : ∃ d : P, d ∈ hA N X m := card_pos.1 (by omega)
  have k2 := good_count B N d
  have k3 := sum_nz' B N
  have k4 := fun z hz => gz_big B N d (z := z) hz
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
  have h𝒢1 : ∀ t ∈ 𝒢, ((tr t).filter fun p => p ∈ Z).card = 1 := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    rw [good_one B N d ht', card_singleton]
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
    exact sum_le_sum fun p hp => k4 p hp
  have s4 : Gd.card ≤ m * Z.card := by
    rw [← k2, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => gz_le B.Γ (zz_spec B N d) p
  -- arithmetic, with `m m` as unit
  have u1 : 1100 * (246 * (r * m) + 100 * (S * m) + 100000 * m) ≤ m * m :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right m hrS)
  have a1 : m * A.card ≤ 2 * (e * m) + 6 * (S * m) + (4 * (r * m) + 2 * (S * m) + 2000 * m) :=
    (Nat.mul_le_mul_left m n6).trans (le_of_eq (by ring))
  have a2 : 3999 * (m * m) ≤ 1000 * (m * A.card) :=
    le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_left m four).trans (le_of_eq (by ring)))
  have a3 : e * m ≤ 3 * (m * m) := (Nat.mul_le_mul_right m he).trans (le_of_eq (by ring))
  have e1 : 50 * (4 * r + 2 * S + 2000) * m = 200 * (r * m) + 100 * (S * m) + 100000 * m := by ring
  have e2 : 2 * r * m = 2 * (r * m) := by ring
  rw [e1] at n2
  rw [e2] at s3
  obtain ⟨b2, zc', zl'⟩ := almost_num n2 n7 hgF cU s3 s4 u1 a1 a2 a3
  have zc : 10000 * Z.card ≤ 30001 * m := by
    refine Nat.le_of_mul_le_mul_left (c := m) ?_ m0
    calc m * (10000 * Z.card) = 10000 * (m * Z.card) := by ring
      _ ≤ 30001 * (m * m) := zc'
      _ = _ := by ring
  set W := Uᶜ with hW
  set Cr := univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧ ∃ p ∈ tr t, p ∉ W with hCr
  have cW : Cr.card ≤ b := by
    refine card_le_card fun t ht => ?_
    obtain ⟨-, ⟨p, h1, h2⟩, q, h3, h4⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨mem_univ _, fun h => mem_compl.1 h2 (h𝒢U t h p h1), q, h3, ?_⟩
    by_contra h; exact h4 (mem_compl.2 h)
  have hAU : A.card ≤ U.card := card_le_card subset_union_left
  have W1 : 100 * W.card < m := by
    by_contra hcon
    push Not at hcon
    have h3 : m * m ≤ 200 * Cr.card := hcut W hcon (by rw [hW, compl_compl]; omega)
    have h5 : 0 < m * m := Nat.mul_pos m0 m0
    linarith
  -- few lines at a point of `W` lie in `W`
  have ins : ∀ w ∈ W, (univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W).card ≤ W.card := by
    intro w hw
    have ex : ∀ t, ∃ q ∈ tr t, q ≠ w := by
      intro t
      obtain ⟨q, hq, h⟩ := exists_mem_ne (s := tr t) (by rw [Γ.card3]; omega) w
      exact ⟨q, hq, h⟩
    choose f f1 f2 using ex
    refine card_le_card_of_injOn f (fun t ht => ?_) fun t ht t' ht' h => ?_
    · exact mem_coe.2 ((mem_filter.1 (mem_coe.1 ht)).2.2 _ (f1 t))
    · exact Γ.two (f2 t).symm (mem_filter.1 (mem_coe.1 ht)).2.1 (f1 t)
        (mem_filter.1 (mem_coe.1 ht')).2.1 (h ▸ f1 t')
  have W2 : ∀ w ∈ W, 99 * m ≤ 100 * (Cr.filter fun t => w ∈ tr t).card := by
    intro w hw
    have h1 : (univ.filter fun t => w ∈ tr t) ⊆ (Cr.filter fun t => w ∈ tr t) ∪
        univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W := by
      intro t ht
      have ht := (mem_filter.1 ht).2
      by_cases h : ∀ p ∈ tr t, p ∈ W
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ht, h⟩)
      · push Not at h
        exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨w, ht, hw⟩, h⟩, ht⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [hdeg] at h2
    have h3 := ins w hw
    omega
  have W3 : 99 * (W.card * m) ≤ 200 * b := by
    have h1 : ∑ w ∈ W, (Cr.filter fun t => w ∈ tr t).card ≤ Cr.card * 2 := by
      simp only [card_filter _ Cr]
      rw [sum_comm]
      refine sum_le_card_nsmul _ _ 2 fun t ht => ?_
      obtain ⟨-, -, q, h3, h4⟩ := mem_filter.1 ht
      have h5 : W.filter (fun p => p ∈ tr t) ⊆ (tr t).erase q := fun p hp => by
        obtain ⟨h6, h7⟩ := mem_filter.1 hp
        exact mem_erase.2 ⟨fun h => h4 (h ▸ h6), h7⟩
      have h6 := card_le_card h5
      rw [card_erase_of_mem h3, Γ.card3] at h6
      rwa [← card_filter]
    have h2 : W.card * (99 * m) ≤ ∑ w ∈ W, 100 * (Cr.filter fun t => w ∈ tr t).card := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ W2
    rw [← mul_sum] at h2
    have e3 : W.card * (99 * m) = 99 * (W.card * m) := by ring
    omega
  have W4 : 20000 * W.card ≤ m := by
    refine Nat.le_of_mul_le_mul_right (c := m) ?_ m0
    have e3 : 20000 * W.card * m = 20000 * (W.card * m) := by ring
    linarith
  have W5 : 20000 * (W.card * W.card) ≤ W.card * m := by
    calc 20000 * (W.card * W.card) = W.card * (20000 * W.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ W4
  have cb : (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card ≤
      b + W.card * W.card := by
    have h1 : (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1) ⊆
        (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U) ∪
          W.biUnion fun w => univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W := by
      intro t ht
      have h2 : t ∉ 𝒢 := fun h => (mem_filter.1 ht).2 (h𝒢1 t h)
      by_cases h : ∃ p ∈ tr t, p ∈ U
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h⟩)
      · push Not at h
        obtain ⟨p, hp⟩ : (tr t).Nonempty := card_pos.1 (by rw [Γ.card3]; omega)
        exact mem_union_right _ (mem_biUnion.2 ⟨p, mem_compl.2 (h p hp),
          mem_filter.2 ⟨mem_univ _, hp, fun q hq => mem_compl.2 (h q hq)⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    rw [← smul_eq_mul]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ ins)
  have cP : Fintype.card P = A.card + Z.card + W.card := by
    rw [← card_union_of_disjoint hAZ, ← hUdef, hW, card_add_card_compl]
  have zl : 1999 * m ≤ 1000 * Z.card := by
    refine Nat.le_of_mul_le_mul_left (c := m) ?_ m0
    calc m * (1999 * m) = 1999 * (m * m) := by ring
      _ ≤ 1000 * (m * Z.card) := zl'
      _ = _ := by ring
  refine ⟨Z, fun p hp => ?_, ?_, zc, ?_, ?_, ?_⟩
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    exact ⟨h1, h2.2.1 _ rfl⟩
  · linarith
  · rw [cP]; linarith
  · rw [cP]; linarith
  · linarith

end DenseSharp
