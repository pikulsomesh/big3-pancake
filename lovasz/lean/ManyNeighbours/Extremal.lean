import ManyNeighbours.Geo

/-! The extremal structure is impossible (`MANY_NEIGHBOURS.md`, end of section 3, (a) to (f)). -/

namespace ManyNeighbours

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}
  {A : Finset P} {F : Finset T} {pr : T → Finset P} {zz : T → P}

/-- The sum of the numbers of points paired with `u` in a set `N`, over all `u` and over `N`. -/
lemma sum_symm (K : Host tr A F pr) {N : Finset P} :
    ∑ u ∈ A, (nF F pr u ∩ N).card = ∑ v ∈ N, (nF F pr v).card := by
  have h1 : ∀ u, (nF F pr u ∩ N).card = ∑ v ∈ N, if v ∈ nF F pr u then 1 else 0 := fun u => by
    rw [← card_filter, inter_comm, filter_mem_eq_inter]
  have h2 : ∀ v, (nF F pr v).card = ∑ u ∈ A, if v ∈ nF F pr u then 1 else 0 := fun v => by
    rw [← card_filter]
    congr 1; ext u; simp only [mem_filter]
    exact ⟨fun h => ⟨nF_sub K v h, nF_symm h⟩, fun h => nF_symm h.2⟩
  simp only [h1, h2]
  exact sum_comm

/-- The good lines `F` cannot have almost `2 m²` elements on `4 m` points. -/
theorem no_extremal (Γ : Geo tr m) (K : Host tr A F pr) (hz : ∀ t ∈ F, zz t ∈ tr t ∧ zz t ∉ A)
    (hm : 1000000 ≤ m) (hA : (A.card : ℚ) ≤ 4 * m + m / 1000000)
    (hg : 2 * (m : ℚ) * m - m * m / 1000000 ≤ F.card)
    (hb : ((F.filter fun t => 1000 * gz F zz (zz t) < 999 * m).card : ℚ) ≤ m * m / 1000000) :
    False := by
  have hμ : (1000000 : ℚ) ≤ m := by exact_mod_cast hm
  set μ : ℚ := (m : ℚ) with hμdef
  have μ0 : 0 < μ := by linarith
  have μμ : 1000000 * μ ≤ μ * μ := by nlinarith
  have hdle : ∀ v, (dF F pr v : ℚ) ≤ μ := fun v => by rw [hμdef]; exact_mod_cast dF_le Γ K v
  have hsum : ∑ v ∈ A, (dF F pr v : ℚ) = 2 * F.card := by exact_mod_cast sum_dF K
  have hdef : ∑ v ∈ A, (μ - dF F pr v) ≤ 3 * (μ * μ) / 1000000 := by
    rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]; nlinarith
  have hdef0 : ∀ v ∈ A, 0 ≤ μ - dF F pr v := fun v _ => sub_nonneg.2 (hdle v)
  -- the bad points
  let bad : P → Prop := fun v => 1000 * dF F pr v < 999 * m
  set Bd := A.filter bad with hBd
  have hBdc : (Bd.card : ℚ) ≤ 3 / 1000 * μ := by
    have h1 : ∑ v ∈ Bd, μ / 1000 ≤ ∑ v ∈ A, (μ - dF F pr v) := by
      refine (sum_le_sum fun v hv => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v hv _ => hdef0 v hv)
      have : (1000 * dF F pr v : ℚ) < 999 * μ := by rw [hμdef]; exact_mod_cast (mem_filter.1 hv).2
      linarith
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : (Bd.card : ℚ) * (μ / 1000) ≤ 3 / 1000 * μ * (μ / 1000) := by
      refine (h1.trans hdef).trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- the lines with three good points
  let st : T → Prop := fun t => ¬ 1000 * gz F zz (zz t) < 999 * m ∧ ∀ v ∈ pr t, ¬ bad v
  set Fs := F.filter st with hFs
  have Ks : Host tr A Fs pr := host_sub K (filter_subset _ _)
  have hFsc : (F.card : ℚ) ≤ Fs.card + 31 / 10000 * (μ * μ) := by
    have h1 : F ⊆ (Fs ∪ F.filter fun t => 1000 * gz F zz (zz t) < 999 * m) ∪
        Bd.biUnion fun v => F.filter fun t => v ∈ pr t := by
      intro t ht
      by_cases h1 : 1000 * gz F zz (zz t) < 999 * m
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨ht, h1⟩))
      by_cases h2 : ∀ v ∈ pr t, ¬ bad v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ht, h1, h2⟩))
      · push Not at h2
        obtain ⟨v, h2, h3⟩ := h2
        exact mem_union_right _ (mem_biUnion.2 ⟨v, mem_filter.2 ⟨K.subA t ht h2, h3⟩,
          mem_filter.2 ⟨ht, h2⟩⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
    have h3 : (∑ v ∈ Bd, ((F.filter fun t => v ∈ pr t).card : ℚ)) ≤ 3 / 1000 * μ * μ := by
      calc _ ≤ ∑ v ∈ Bd, μ := sum_le_sum fun v _ => hdle v
        _ = Bd.card * μ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h2' : (F.card : ℚ) ≤ Fs.card + (F.filter fun t => 1000 * gz F zz (zz t) < 999 * m).card +
      ∑ v ∈ Bd, ((F.filter fun t => v ∈ pr t).card : ℚ) := by exact_mod_cast h2
    linarith
  -- a point `S` with almost all lines good
  obtain ⟨S, hSA, hS⟩ : ∃ S ∈ A, 99 / 100 * μ ≤ dF Fs pr S := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ v ∈ A, (dF Fs pr v : ℚ) ≤ ∑ v ∈ A, 99 / 100 * μ :=
      sum_le_sum fun v hv => (hcon v hv).le
    have h2 : ∑ v ∈ A, (dF Fs pr v : ℚ) = 2 * Fs.card := by exact_mod_cast sum_dF Ks
    rw [h2, sum_const, nsmul_eq_mul] at h1
    have h3 : (A.card : ℚ) * (99 / 100 * μ) ≤ (4 * μ + μ / 1000000) * (99 / 100 * μ) := by gcongr
    nlinarith [mul_pos μ0 μ0]
  have hSs : dF Fs pr S ≤ dF F pr S :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hS' : 99 / 100 * μ ≤ dF F pr S := hS.trans (by exact_mod_cast hSs)
  obtain ⟨t₀, ht₀⟩ : (Fs.filter fun t => S ∈ pr t).Nonempty := by
    rw [← card_pos]
    have : (0 : ℚ) < dF Fs pr S := by linarith
    exact_mod_cast this
  obtain ⟨ht₀, hSt⟩ := mem_filter.1 ht₀
  obtain ⟨ht₀, hgz, -⟩ := mem_filter.1 ht₀
  -- `N`, the pairs at the outer point of `t₀`
  set N := nz F pr zz (zz t₀) with hN
  have hNA : N ⊆ A := nz_sub K _
  have big : ∀ {t}, t ∈ F → ¬ 1000 * gz F zz (zz t) < 999 * m →
      1998 / 1000 * μ ≤ (nz F pr zz (zz t)).card ∧ ((nz F pr zz (zz t)).card : ℚ) ≤ 2 * μ := by
    intro t _ h
    have h1 := nz_card Γ K hz (zz t)
    have h2 := gz_le Γ hz (zz t)
    rw [h1]
    have h3 : (999 * m : ℚ) ≤ 1000 * gz F zz (zz t) := by exact_mod_cast not_lt.1 h
    have h4 : (gz F zz (zz t) : ℚ) ≤ m := by exact_mod_cast h2
    push_cast; constructor <;> linarith
  obtain ⟨hN1, hN2⟩ := big ht₀ hgz
  -- (b)
  have hMc : ((A \ N).card : ℚ) = A.card - N.card := by
    rw [card_sdiff_of_subset hNA, Nat.cast_sub (card_le_card hNA)]
  have hb1 : 19979 / 10000 * (μ * μ) ≤ ∑ u ∈ A \ N, ((nF F pr u ∩ N).card : ℚ) := by
    have h1 : ∑ u ∈ A, ((nF F pr u ∩ N).card : ℚ) = ∑ v ∈ N, (dF F pr v : ℚ) := by
      have := sum_symm (N := N) K
      simp only [nF_card Γ K] at this
      exact_mod_cast this
    have h2 : ∑ u ∈ N, ((nF F pr u ∩ N).card : ℚ) ≤ N.card := by
      rw [card_eq_sum_ones]; push_cast
      refine sum_le_sum fun u hu => ?_
      obtain ⟨t, k1, k2, k3⟩ := mem_nz.1 hu
      have := nz_in Γ K hz k1 k3
      rw [k2] at this
      exact_mod_cast this
    have h3 : ∑ v ∈ N, (μ - dF F pr v) ≤ 3 * (μ * μ) / 1000000 :=
      (sum_le_sum_of_subset_of_nonneg hNA fun v hv _ => hdef0 v hv).trans hdef
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h3
    have h4 := sum_sdiff (f := fun u => ((nF F pr u ∩ N).card : ℚ)) hNA
    have h5 : 1998 / 1000 * μ * μ ≤ N.card * μ := by gcongr
    linarith
  set B := (A \ N).filter fun u => 10 * (nF F pr u ∩ N).card < 9 * m with hB
  have hBc : (B.card : ℚ) ≤ 42 / 1000 * μ := by
    have h1 : ∑ u ∈ A \ N, ((nF F pr u ∩ N).card : ℚ) ≤
        ∑ u ∈ A \ N, (μ - if u ∈ B then μ / 10 else 0) := by
      refine sum_le_sum fun u hu => ?_
      split_ifs with h
      · have : (10 * (nF F pr u ∩ N).card : ℚ) < 9 * μ := by rw [hμdef]; exact_mod_cast (mem_filter.1 h).2
        linarith
      · rw [sub_zero]
        have := hdle u
        rw [← nF_card Γ K] at this
        refine le_trans ?_ this
        exact_mod_cast card_le_card inter_subset_left
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, hMc] at h1
    have h2 : (A \ N).filter (fun u => u ∈ B) = B := by
      ext u; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    rw [h2] at h1
    have h3 : ((A.card : ℚ) - N.card) * μ ≤ (2002 / 1000 * μ + μ / 1000000) * μ := by
      gcongr; linarith
    have h4 : (B.card : ℚ) * (μ / 10) ≤ 42 / 1000 * μ * (μ / 10) := by nlinarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  -- (c)
  obtain ⟨R, hR⟩ := card_eq_one.1 (show ((pr t₀).erase S).card = 1 by
    rw [card_erase_of_mem hSt, K.two t₀ ht₀])
  have hR' : R ∈ (pr t₀).erase S := by rw [hR]; simp
  obtain ⟨r1, r2⟩ := mem_erase.1 hR'
  set 𝓡 := ((nF Fs pr S).erase R).filter fun u => u ∉ B with h𝓡
  have hRc : 947 / 1000 * μ ≤ 𝓡.card := by
    have h1 : (nF Fs pr S).erase R ⊆ 𝓡 ∪ B := fun u hu => by
      by_cases h : u ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.2 ⟨hu, h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := pred_card_le_card_erase (s := nF Fs pr S) (a := R)
    rw [nF_card Γ Ks] at h3
    have h4 : (dF Fs pr S : ℚ) ≤ 𝓡.card + B.card + 1 := by
      exact_mod_cast (by omega : dF Fs pr S ≤ 𝓡.card + B.card + 1)
    linarith
  have hRF : ∀ u ∈ 𝓡, u ∈ nF F pr S := fun u hu => by
    obtain ⟨t, k1, k2, k3, k4⟩ := mem_nF.1 (mem_erase.1 (mem_filter.1 hu).1).2
    exact mem_nF.2 ⟨t, (mem_filter.1 k1).1, k2, k3, k4⟩
  have hSN : (nF F pr S ∩ N).card ≤ 1 := nz_in Γ K hz ht₀ hSt
  -- for every `R₁ ∈ 𝓡` a set `W`
  have hW : ∀ R₁ ∈ 𝓡, ∃ W : Finset P, W ⊆ N ∧ 981 / 1000 * μ ≤ W.card ∧
      ∀ w ∈ W, w ∉ nF F pr R₁ ∧ ((nF F pr S \ nF F pr w).card : ℚ) ≤ 116 / 1000 * μ := by
    intro R₁ hR₁
    obtain ⟨h1, h2⟩ := mem_filter.1 hR₁
    obtain ⟨h1, h3⟩ := mem_erase.1 h1
    obtain ⟨t, k1, k2, k3, k4⟩ := mem_nF.1 h3
    obtain ⟨k1, k5, -⟩ := mem_filter.1 k1
    obtain ⟨hn1, hn2⟩ := big k1 k5
    set N₁ := nz F pr zz (zz t) with hN₁
    have hN₁A : N₁ ⊆ A := nz_sub K _
    have hSN₁ : (nF F pr S ∩ N₁).card ≤ 1 := nz_in Γ K hz k1 k2
    -- `R₁` has many partners in `N`
    have hR₁N : 9 / 10 * μ ≤ (nF F pr R₁ ∩ N).card := by
      have hm1 : R₁ ∈ A \ N := by
        refine mem_sdiff.2 ⟨nF_sub K _ (hRF _ hR₁), fun h => h1 ?_⟩
        exact nz_disj Γ K hz ht₀ hSt r2 r1.symm h (hRF _ hR₁)
      have : ¬ 10 * (nF F pr R₁ ∩ N).card < 9 * m := fun h => h2 (mem_filter.2 ⟨hm1, h⟩)
      have : (9 * m : ℚ) ≤ 10 * (nF F pr R₁ ∩ N).card := by exact_mod_cast not_lt.1 this
      linarith
    have hun : ((N ∪ N₁).card : ℚ) + (N ∩ N₁).card = N.card + N₁.card := by
      exact_mod_cast card_union_add_card_inter N N₁
    have hAu : (((A \ (N ∪ N₁)).card : ℕ) : ℚ) = A.card - (N ∪ N₁).card := by
      rw [card_sdiff_of_subset (union_subset hNA hN₁A),
        Nat.cast_sub (card_le_card (union_subset hNA hN₁A))]
    -- outside `N ∪ N₁`
    have out : ∀ {w}, (nF F pr w ∩ N).card ≤ 1 → (nF F pr w ∩ N₁).card ≤ 1 →
        (nF F pr w \ (A \ (N ∪ N₁))).card ≤ 2 := by
      intro w a1 a2
      refine (card_le_card fun p hp => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add a1 a2))
      obtain ⟨b1, b2⟩ := mem_sdiff.1 hp
      have b3 : p ∈ N ∪ N₁ := by
        by_contra h; exact b2 (mem_sdiff.2 ⟨nF_sub K _ b1, h⟩)
      rcases mem_union.1 b3 with h | h
      · exact mem_union_left _ (mem_inter.2 ⟨b1, h⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨b1, h⟩)
    have hSout := out hSN hSN₁
    have hlow : 985 / 1000 * μ ≤ (N ∩ N₁).card := by
      have h4 := card_le_card_sdiff_add_card (t := A \ (N ∪ N₁)) (s := nF F pr S)
      rw [nF_card Γ K] at h4
      have h5 : (dF F pr S : ℚ) ≤ (nF F pr S \ (A \ (N ∪ N₁))).card + (A \ (N ∪ N₁)).card := by
        exact_mod_cast h4
      have h6 : ((nF F pr S \ (A \ (N ∪ N₁))).card : ℚ) ≤ 2 := by exact_mod_cast hSout
      linarith
    have hdisj : ∀ w ∈ N ∩ N₁, w ≠ S → w ∉ nF F pr R₁ := fun w hw hne h =>
      hne (nz_disj Γ K hz k1 k3 k2 k4 (mem_inter.1 hw).2 h)
    have hup : ((N ∩ N₁).card : ℚ) ≤ 11 / 10 * μ + 1 := by
      have h4 : (N ∩ N₁).erase S ∪ (nF F pr R₁ ∩ N) ⊆ N :=
        union_subset ((erase_subset _ _).trans inter_subset_left) inter_subset_right
      have h5 : Disjoint ((N ∩ N₁).erase S) (nF F pr R₁ ∩ N) := disjoint_left.2 fun w a1 a2 =>
        hdisj w (mem_erase.1 a1).2 (mem_erase.1 a1).1 (mem_inter.1 a2).1
      have h6 := card_le_card h4
      rw [card_union_of_disjoint h5] at h6
      have h7 := pred_card_le_card_erase (s := N ∩ N₁) (a := S)
      have h8 : ((N ∩ N₁).card : ℚ) + (nF F pr R₁ ∩ N).card ≤ N.card + 1 := by
        exact_mod_cast (by omega : (N ∩ N₁).card + (nF F pr R₁ ∩ N).card ≤ N.card + 1)
      linarith
    refine ⟨((N ∩ N₁).erase S).filter fun w => ¬ bad w,
      (filter_subset _ _).trans ((erase_subset _ _).trans inter_subset_left), ?_, ?_⟩
    · set W₀ := ((N ∩ N₁).erase S).filter fun w => ¬ bad w with hW₀
      have h4 : (N ∩ N₁).erase S ⊆ W₀ ∪ Bd := fun u hu => by
        by_cases h : bad u
        · exact mem_union_right _
            (mem_filter.2 ⟨hNA (mem_inter.1 (mem_erase.1 hu).2).1, h⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hu, h⟩)
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      have h6 := pred_card_le_card_erase (s := N ∩ N₁) (a := S)
      have h7 : ((N ∩ N₁).card : ℚ) ≤ W₀.card + Bd.card + 1 := by
        exact_mod_cast (by omega : (N ∩ N₁).card ≤ W₀.card + Bd.card + 1)
      linarith
    · intro w hw
      obtain ⟨hw, hwb⟩ := mem_filter.1 hw
      obtain ⟨hwS, hw⟩ := mem_erase.1 hw
      refine ⟨hdisj w hw hwS, ?_⟩
      obtain ⟨hw1, hw2⟩ := mem_inter.1 hw
      have a1 : (nF F pr w ∩ N).card ≤ 1 := by
        obtain ⟨t', k1, k2, k3⟩ := mem_nz.1 hw1
        have := nz_in Γ K hz k1 k3
        rwa [k2] at this
      have a2 : (nF F pr w ∩ N₁).card ≤ 1 := by
        obtain ⟨t', k1, k2, k3⟩ := mem_nz.1 hw2
        have := nz_in Γ K hz k1 k3
        rwa [k2] at this
      have hwout := out a1 a2
      have hdw : (999 * m : ℚ) ≤ 1000 * dF F pr w := by exact_mod_cast not_lt.1 hwb
      -- both sets lie in `A \ (N ∪ N₁)`
      have h4 : (nF F pr S \ nF F pr w).card + (nF F pr w).card ≤ (A \ (N ∪ N₁)).card + 4 := by
        have h5 : (nF F pr S \ nF F pr w) ∪ nF F pr w ⊆
            (A \ (N ∪ N₁)) ∪ ((nF F pr S \ (A \ (N ∪ N₁))) ∪ (nF F pr w \ (A \ (N ∪ N₁)))) := by
          intro p hp
          by_cases h : p ∈ A \ (N ∪ N₁)
          · exact mem_union_left _ h
          refine mem_union_right _ ?_
          rcases mem_union.1 hp with h' | h'
          · exact mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 h').1, h⟩)
          · exact mem_union_right _ (mem_sdiff.2 ⟨h', h⟩)
        have h6 := card_le_card h5
        rw [card_union_of_disjoint sdiff_disjoint] at h6
        have h7 := card_union_le (A \ (N ∪ N₁))
          ((nF F pr S \ (A \ (N ∪ N₁))) ∪ (nF F pr w \ (A \ (N ∪ N₁))))
        have h8 := card_union_le (nF F pr S \ (A \ (N ∪ N₁))) (nF F pr w \ (A \ (N ∪ N₁)))
        omega
      rw [nF_card Γ K w] at h4
      have h4' : ((nF F pr S \ nF F pr w).card : ℚ) + dF F pr w ≤ (A \ (N ∪ N₁)).card + 4 := by
        exact_mod_cast h4
      linarith
  -- (f): count the pairs
  choose! W W1 W2 W3 using hW
  have h1 : 947 / 1000 * μ * (981 / 1000 * μ) ≤ ∑ R₁ ∈ 𝓡, ((W R₁).card : ℚ) := by
    calc _ ≤ (𝓡.card : ℚ) * (981 / 1000 * μ) := by gcongr
      _ = ∑ R₁ ∈ 𝓡, 981 / 1000 * μ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum W2
  have h2 : ∑ R₁ ∈ 𝓡, ((W R₁).card : ℚ) = ∑ w ∈ N, ((𝓡.filter fun R₁ => w ∈ W R₁).card : ℚ) := by
    have : ∑ R₁ ∈ 𝓡, (W R₁).card = ∑ w ∈ N, (𝓡.filter fun R₁ => w ∈ W R₁).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun R₁ h => ?_
      rw [← card_filter]
      congr 1; ext w; simp only [mem_filter]
      exact ⟨fun h' => ⟨W1 R₁ h h', h'⟩, fun h' => h'.2⟩
    exact_mod_cast this
  have h3 : ∑ w ∈ N, ((𝓡.filter fun R₁ => w ∈ W R₁).card : ℚ) ≤ ∑ w ∈ N, 116 / 1000 * μ := by
    refine sum_le_sum fun w hw => ?_
    rcases (𝓡.filter fun R₁ => w ∈ W R₁).eq_empty_or_nonempty with h | ⟨R₁, h⟩
    · rw [h, card_empty]; push_cast; positivity
    · obtain ⟨h, h'⟩ := mem_filter.1 h
      refine le_trans ?_ (W3 R₁ h w h').2
      have : (𝓡.filter fun R₁ => w ∈ W R₁) ⊆ nF F pr S \ nF F pr w := fun R₂ h2 => by
        obtain ⟨h2, h3⟩ := mem_filter.1 h2
        exact mem_sdiff.2 ⟨hRF R₂ h2, fun h4 => (W3 R₂ h2 w h3).1 (nF_symm h4)⟩
      exact_mod_cast card_le_card this
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 : (N.card : ℚ) * (116 / 1000 * μ) ≤ 2 * μ * (116 / 1000 * μ) := by gcongr
  nlinarith [mul_pos μ0 μ0]

end ManyNeighbours
