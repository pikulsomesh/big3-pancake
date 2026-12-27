import Dense.TreeNumbers

/-! Almost all lines are good: the points in parts of the kind `Z0` are an almost
exact set. -/

namespace Dense

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp Usable sum_dF)
open Classical

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n e : ℕ}
variable (B : BagL tr X bag m n e) (N : Normal fun t => (tr t).image bag)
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

/-- the number of good lines at the points -/
lemma good_count (d : P) : 2 * (hG N (wt' X bag) m).card ≤
      ∑ p ∈ hA N X m, ((hG N (wt' X bag) m).filter fun t => p ∈ tr t).card ∧
    ∑ p ∈ zS N X bag, gz (hG N (wt' X bag) m) (zz X bag N d) p = (hG N (wt' X bag) m).card := by
  constructor
  · refine (sum_dF (ManyNeighbours.host_sub (Gd := hG N (wt' X bag) m) (host_hF B N)
      (filter_subset _ _))).symm.le.trans ?_
    refine sum_le_sum fun p _ => card_le_card fun t ht => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, (mem_filter.1 h2).1⟩
  · exact (card_eq_sum_card_fiberwise fun t ht => mem_coe.2 (zz_mem B N d t (mem_coe.1 ht))).symm

end

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {m n e : ℕ}

/-- **Almost all lines are good.** -/
theorem almost (Γ : GeoL tr m) (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : BagL (fun t : {t // Usable tr X bag t} => tr t.1) X bag m n e)
    (N : Normal fun t : {t // Usable tr X bag t} => (tr t.1).image bag)
    {L : ℕ} (hLn : L ≤ n) (hL : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → (com tr p q).card ≤ L) :
    ∃ Z : Finset P, (∀ p ∈ Z, p ∉ X ∧ (bp X bag (bag p)).card = 1) ∧
      10 ^ 23 * (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card ≤ m * m ∧
      100 * Z.card ≤ 301 * m ∧ 590 * m ≤ 100 * Fintype.card P ∧
      100 * Fintype.card P ≤ 901 * m ∧ 3999 * m ≤ 1000 * (2 * e + 3000 * n) := by
  have hL' : ∀ t : {t // Usable tr X bag t}, ∀ p ∈ tr t.1, ∀ q ∈ tr t.1, p ≠ q →
      (com (fun t : {t // Usable tr X bag t} => tr t.1) p q).card ≤ L := by
    intro t p hp q hq hpq
    refine (card_le_card fun r hr => ?_).trans (hL t.1 p hp q hq hpq)
    obtain ⟨⟨t1, h1⟩, t2, h2⟩ := mem_com.1 hr
    exact mem_com.2 ⟨⟨t1.1, h1⟩, t2.1, h2⟩
  have four := numbers_four B N hLn hL'
  obtain ⟨n1, n2, n3, n4, -, n6, n7⟩ := numbers B N
  have hm := B.H.hm
  have hnm := B.hnm
  have hn1 := B.n1
  have he := B.he
  obtain ⟨d, -⟩ : ∃ d : P, d ∈ hA N X m := card_pos.1 (by omega)
  obtain ⟨k1, k2⟩ := good_count B N d
  have k3 := sum_nz' B N
  have k4 := fun z hz => gz_big B N d (z := z) hz
  set A := hA N X m with hAdef
  set Z := zS N X bag with hZdef
  set Gd := hG N (wt' X bag) m with hGd
  have hgF : Gd.card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  -- good lines among all lines
  let 𝒢 : Finset T := Gd.image Subtype.val
  have hAZ : Disjoint A Z := disjoint_left.2 fun p => disj_AZ B N
  set U := A ∪ Z with hU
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
  let g : P → ℕ := fun p => (𝒢.filter fun t => p ∈ tr t).card
  let ng : P → ℕ := fun p => (univ.filter fun t => p ∈ tr t ∧ t ∉ 𝒢).card
  have gng : ∀ p, g p + ng p = m := by
    intro p
    rw [← hdeg p, ← card_union_of_disjoint]
    · congr 1; ext t
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    · exact disjoint_left.2 fun t h1 h2 => (mem_filter.1 h2).2.2 (mem_filter.1 h1).1
  have gge : ∀ p, (Gd.filter fun t => p ∈ tr t.1).card ≤ g p := by
    intro p
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
    exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ h1, h2⟩)
  -- the lines at points of `A` that are not good
  have s1 : ∑ p ∈ A, ng p + 2 * Gd.card ≤ m * A.card := by
    refine (Nat.add_le_add_left (k1.trans (sum_le_sum fun p _ => gge p)) _).trans ?_
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => by have := gng p; omega
  -- the lines at points of `Z` that are not good
  have s2 : ∑ p ∈ Z, ng p ≤ (hN N m).card + n * Z.card := by
    refine le_trans ?_ (Nat.add_le_add_right k3 _)
    rw [mul_comm n, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h1 := k4 p hp
    have h2 : gz Gd (zz X bag N d) p ≤ g p := by
      refine le_trans (card_le_card fun t ht => ?_) (gge p)
      obtain ⟨h3, h4⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h3, h4 ▸ (zz_spec B N d t h3).1⟩
    have := gng p
    omega
  -- the size of `Z`
  have s3 : m * Z.card ≤ Gd.card + (hN N m).card + n * Z.card := by
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add k2.le k3) _)
    rw [mul_comm n, mul_comm m, ← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun p hp => k4 p hp
  have s4 : Gd.card ≤ m * Z.card := by
    rw [← k2, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => gz_le B.Γ (zz_spec B N d) p
  -- arithmetic, with `n m` and `m m` as units
  have hnm2 : 10 ^ 30 * (n * m) ≤ m * m := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hnm
  have hmm : 1000000 * m ≤ m * m := Nat.mul_le_mul_right _ hm
  have a1 : m * A.card ≤ 6 * (m * m) + 3000 * (n * m) := by
    calc m * A.card ≤ m * (2 * (3 * m) + 3000 * n) :=
          Nat.mul_le_mul_left _ (n6.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) _))
      _ = _ := by ring
  have a2 : 3999 * (m * m) ≤ 1000 * (m * A.card) := by
    calc 3999 * (m * m) = m * (3999 * m) := by ring
      _ ≤ m * (1000 * A.card) := Nat.mul_le_mul_left _ four
      _ = _ := by ring
  rw [mul_assoc] at n2 n3 n4
  have zc : 1000 * Z.card ≤ 3001 * m := by
    by_contra hcon
    push Not at hcon
    have h1 : 3001 * m * m ≤ 1000 * Z.card * m := Nat.mul_le_mul_right _ hcon.le
    have h2 : 10 ^ 30 * n * Z.card ≤ m * Z.card := Nat.mul_le_mul_right _ hnm
    have e1 : 3001 * m * m = 3001 * (m * m) := by ring
    have e2 : 1000 * Z.card * m = 1000 * (m * Z.card) := by ring
    have e3 : 10 ^ 30 * n * Z.card = 10 ^ 30 * (n * Z.card) := by ring
    omega
  have nz : n * Z.card ≤ 4 * (n * m) := by
    calc n * Z.card ≤ n * (4 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have sU : ∑ p ∈ U, ng p ≤ 12004 * (n * m) := by
    rw [hU, sum_union hAZ]; omega
  have zl : 1990 * m ≤ 1000 * Z.card := by
    by_contra hcon
    push Not at hcon
    have h1 : 1000 * Z.card * m ≤ 1990 * m * m := Nat.mul_le_mul_right _ hcon.le
    have e1 : 1990 * m * m = 1990 * (m * m) := by ring
    have e2 : 1000 * Z.card * m = 1000 * (m * Z.card) := by ring
    omega
  -- lines that meet `U` and are not good
  have cU : (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U).card ≤ 12004 * (n * m) := by
    refine le_trans (card_le_card (t := U.biUnion fun p =>
      univ.filter fun t => p ∈ tr t ∧ t ∉ 𝒢) fun t ht => ?_) (card_biUnion_le.trans sU)
    obtain ⟨-, h1, p, h2, h3⟩ := mem_filter.1 ht
    exact mem_biUnion.2 ⟨p, h3, mem_filter.2 ⟨mem_univ _, h2, h1⟩⟩
  set W := Uᶜ with hW
  have cW : (univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧ ∃ p ∈ tr t, p ∉ W).card ≤
      12004 * (n * m) := by
    refine (card_le_card fun t ht => ?_).trans cU
    obtain ⟨-, ⟨p, h1, h2⟩, q, h3, h4⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨mem_univ _, fun h => mem_compl.1 h2 (h𝒢U t h p h1), q, h3, ?_⟩
    by_contra h; exact h4 (mem_compl.2 h)
  have hAU : A.card ≤ U.card := card_le_card subset_union_left
  have W1 : 100 * W.card < m := by
    by_contra hcon
    push Not at hcon
    have := hcut W hcon (by rw [hW, compl_compl]; omega)
    omega
  -- half of the lines at a point of `W` meet `U`
  have W2 : ∀ w ∈ W, m ≤ 2 * ((univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧
      ∃ p ∈ tr t, p ∉ W).filter fun t => w ∈ tr t).card := by
    intro w hw
    have h1 : (univ.filter fun t => w ∈ tr t) ⊆ ((univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧
        ∃ p ∈ tr t, p ∉ W).filter fun t => w ∈ tr t) ∪
        univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W := by
      intro t ht
      have ht := (mem_filter.1 ht).2
      by_cases h : ∀ p ∈ tr t, p ∈ W
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ht, h⟩)
      · push Not at h
        exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨w, ht, hw⟩, h⟩, ht⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [hdeg] at h2
    have h3 : (univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W).card ≤ W.card := by
      have ex : ∀ t, ∃ q ∈ tr t, q ≠ w := by
        intro t
        obtain ⟨q, hq, h⟩ := exists_mem_ne (s := tr t) (by rw [Γ.card3]; omega) w
        exact ⟨q, hq, h⟩
      choose f f1 f2 using ex
      refine card_le_card_of_injOn f (fun t ht => ?_) fun t ht t' ht' h => ?_
      · exact mem_coe.2 ((mem_filter.1 (mem_coe.1 ht)).2.2 _ (f1 t))
      · exact Γ.two (f2 t).symm (mem_filter.1 (mem_coe.1 ht)).2.1 (f1 t)
          (mem_filter.1 (mem_coe.1 ht')).2.1 (h ▸ f1 t')
    omega
  have W3 : W.card * m ≤ 72024 * (n * m) := by
    have h1 : ∑ w ∈ W, ((univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧
        ∃ p ∈ tr t, p ∉ W).filter fun t => w ∈ tr t).card ≤ (univ.filter fun t =>
          (∃ p ∈ tr t, p ∈ W) ∧ ∃ p ∈ tr t, p ∉ W).card * 3 := by
      simp only [card_filter _ (filter _ _)]
      rw [sum_comm]
      refine sum_le_card_nsmul _ _ 3 fun t _ => ?_
      rw [← card_filter, ← Γ.card3 t]
      exact card_le_card fun p hp => (mem_filter.1 hp).2
    have h2 : W.card * m ≤ ∑ w ∈ W, 2 * ((univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧
        ∃ p ∈ tr t, p ∉ W).filter fun t => w ∈ tr t).card := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ W2
    rw [← mul_sum] at h2
    omega
  have W4 : W.card ≤ 72024 * n :=
    Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact W3) (by omega : 0 < m)
  have cb : (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card ≤
      12004 * (n * m) + 72024 * (n * m) := by
    have h1 : (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1) ⊆
        (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U) ∪
          W.biUnion fun p => univ.filter fun t => p ∈ tr t := by
      intro t ht
      have h2 : t ∉ 𝒢 := fun h => (mem_filter.1 ht).2 (h𝒢1 t h)
      by_cases h : ∃ p ∈ tr t, p ∈ U
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h⟩)
      · push Not at h
        obtain ⟨p, hp⟩ : (tr t).Nonempty := card_pos.1 (by rw [Γ.card3]; omega)
        exact mem_union_right _ (mem_biUnion.2 ⟨p, mem_compl.2 (h p hp),
          mem_filter.2 ⟨mem_univ _, hp⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add cU ?_))
    refine le_trans ?_ W3
    rw [← smul_eq_mul]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun p _ => (hdeg p).le)
  have cP : Fintype.card P = A.card + Z.card + W.card := by
    rw [← card_union_of_disjoint hAZ, ← hU, hW, card_add_card_compl]
  refine ⟨Z, fun p hp => ?_, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
  exact ⟨h1, h2.2.1 _ rfl⟩

end Dense
