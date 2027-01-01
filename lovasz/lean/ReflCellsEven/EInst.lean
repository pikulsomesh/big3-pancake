import ReflCellsEven.ECnt

/-! The points and hexagons for `|bc| = m = gμ` and `r = (cb)ⁿ b` with `gcd(n, m) = g`: the hexagons at every point form `g`
closed chains of length `μ`. -/

namespace ReflCellsEven

open ReflCells

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open ReflMap hiding crs exists_forest
open ReflFine hiding Sy toSy exists_forest crs
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open ReflCubic (crs nbs mem_nbs mem_nbs_iff pt pt_add pt_b pt_inj pt_congr pt_zero zp cut_two nb_pt)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The cut bound for six points.** -/
lemma cut_six' (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (hm5 : 14 ≤ orderOf (c * b))
    (A : Finset (G ⧸ D)) (h2 : 6 ≤ A.card) (h3 : 6 ≤ Aᶜ.card) :
    6 * orderOf (c * b) ≤ (crs (trh a b D) A).card + 24 := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 36 * orderOf (c * b) - 144 ≤ cr a b D A := by
    refine H.cut_general (k := 6) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD]; omega
    · intro B b1 _ b3
      have h1 : 2 * cr a b D B + ∑ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q =
          2 * (B.card * (3 * Nat.card D)) := by convert H.cr_pairs B
      have h4 : ∀ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q ≤ 12 * (nbs (trh a b D) p ∩ B).card := by
        intro p hp
        have e : ∑ q ∈ nbs (trh a b D) p ∩ B, Pts.cod a b D p q = ∑ q ∈ B.erase p, Pts.cod a b D p q := by
          refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
          · obtain ⟨h5, h6⟩ := mem_inter.1 hq
            exact mem_erase.2 ⟨(mem_nbs.1 h5).1, h6⟩
          · obtain ⟨h5, h6⟩ := mem_erase.1 hq
            by_contra h0
            obtain ⟨x, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
            obtain ⟨h7, h8⟩ : p ∈ tri a b D x ∧ q ∈ tri a b D x := by simpa using hy
            refine hq' (mem_inter.2 ⟨mem_nbs.2 ⟨h5, hx a b x, ?_, ?_⟩, h6⟩) <;> rw [trh_hx H] <;> assumption
        rw [← e, mul_comm, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun q hq => ?_
        have h4 := H.codeg_le p q (mem_nbs.1 (mem_inter.1 hq).1).1.symm
        rw [nbrs_eq H E hD, hD] at h4
        refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      have h5 := sum_le_sum h4
      rw [← mul_sum] at h5
      have h6 := few_pairs (nbs (trh a b D)) (fun p q h => nbs_symm h) B (com_two H I xa xb xc E hL)
      rw [hD] at h1
      generalize orderOf (c * b) = o at *
      generalize B.card = x at *
      have b4 : x ≤ 10 := by omega
      interval_cases x <;> omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

/-- **The cut bound for eight points.** -/
lemma cut_eight' (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (hm5 : 14 ≤ orderOf (c * b))
    (A : Finset (G ⧸ D)) (h2 : 8 ≤ A.card) (h3 : 8 ≤ Aᶜ.card) :
    8 * orderOf (c * b) ≤ (crs (trh a b D) A).card + 40 := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 48 * orderOf (c * b) - 240 ≤ cr a b D A := by
    refine H.cut_general (k := 8) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD]; omega
    · intro B b1 _ b3
      have h1 : 2 * cr a b D B + ∑ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q =
          2 * (B.card * (3 * Nat.card D)) := by convert H.cr_pairs B
      have h4 : ∀ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q ≤ 12 * (nbs (trh a b D) p ∩ B).card := by
        intro p hp
        have e : ∑ q ∈ nbs (trh a b D) p ∩ B, Pts.cod a b D p q = ∑ q ∈ B.erase p, Pts.cod a b D p q := by
          refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
          · obtain ⟨h5, h6⟩ := mem_inter.1 hq
            exact mem_erase.2 ⟨(mem_nbs.1 h5).1, h6⟩
          · obtain ⟨h5, h6⟩ := mem_erase.1 hq
            by_contra h0
            obtain ⟨x, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
            obtain ⟨h7, h8⟩ : p ∈ tri a b D x ∧ q ∈ tri a b D x := by simpa using hy
            refine hq' (mem_inter.2 ⟨mem_nbs.2 ⟨h5, hx a b x, ?_, ?_⟩, h6⟩) <;> rw [trh_hx H] <;> assumption
        rw [← e, mul_comm, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun q hq => ?_
        have h4 := H.codeg_le p q (mem_nbs.1 (mem_inter.1 hq).1).1.symm
        rw [nbrs_eq H E hD, hD] at h4
        refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      have h5 := sum_le_sum h4
      rw [← mul_sum] at h5
      have h6 := few_pairs (nbs (trh a b D)) (fun p q h => nbs_symm h) B (com_two H I xa xb xc E hL)
      rw [hD] at h1
      generalize orderOf (c * b) = o at *
      generalize B.card = x at *
      have b4 : x ≤ 14 := by omega
      interval_cases x <;> omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

/-- **The lines.** -/
theorem toTe (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {g μ : ℕ} (hg : 1 ≤ g) (hμ : 3 ≤ μ) (hm5 : 14 ≤ orderOf (c * b))
    (h9 : orderOf (c * b) = g * μ) (h3 : Nat.gcd n (orderOf (c * b)) = g) : Te g μ (orderOf (c * b)) (univ.image (trh a b D)) := by
  have cf : ∀ Pr : Finset (G ⧸ D) → Prop, ((univ.image (trh a b D)).filter Pr).card = (univ.filter fun t => Pr (trh a b D t)).card := by
    intro Pr
    rw [filter_image, card_image_of_injective _ (trh_inj H xb xc E)]
  have ce : ∀ A, (cr3 (univ.image (trh a b D)) A).card = (crs (trh a b D) A).card := fun A => by
    unfold cr3 crs
    convert cf fun κ => (∃ p ∈ κ, p ∈ A) ∧ ∃ p ∈ κ, p ∉ A
  have c3 := (ReflDense.geoL H xb xc E).card3
  obtain ⟨n', hn'⟩ : g ∣ n := h3 ▸ Nat.gcd_dvd_left _ _
  have g0 : (g : ℤ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have cop : Nat.Coprime n' μ := by
    have h := h3
    rw [h9, hn', Nat.gcd_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left hg (by rw [h, mul_one])
  have copZ : IsCoprime (μ : ℤ) (n' : ℤ) := (Nat.isCoprime_iff_coprime.2 cop).symm
  have nz : (n : ℤ) = g * n' := by rw [hn']; push_cast; ring
  have mz : ((orderOf (c * b) : ℕ) : ℤ) = g * μ := by rw [h9]; push_cast; ring
  refine ⟨h9, fun κ hκ => ?_, fun p => ?_, fun κ hκ p hp q hq h => ?_, fun p q hq => ?_, fun A h1 h2 => ?_, fun A h1 h2 => ?_, fun p => ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hκ; exact c3 t
  · rw [← deg_hx H xb xc p]; convert cf fun κ => p ∈ κ
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hκ
    rw [← le_antisymm (ReflDense.two_lines H E h) (line_two H xb xc E h (nb_of_on H h (mem_trh.1 hp) (mem_trh.1 hq)))]
    convert cf fun κ => p ∈ κ ∧ q ∈ κ
  · rw [nb3_eq] at hq ⊢; rw [nb3_eq]; exact com_two H I xa xb xc E hL p q hq
  · rw [ce]; exact cut_six' H I xa xb xc E hL hD hm5 A h1 h2
  · rw [ce]; exact cut_eight' H I xa xb xc E hL hD hm5 A h1 h2
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  have pe : ∀ {x y : ℤ}, ((orderOf (c * b) : ℕ) : ℤ) ∣ x - y → pt a b c D u x = pt a b c D u y := fun h =>
    pt_congr H xa xb xc E ((zp H xa xb xc E).2 h)
  have pi : ∀ {x y : ℤ}, pt a b c D u x = pt a b c D u y → ((orderOf (c * b) : ℕ) : ℤ) ∣ x - y := fun h =>
    (zp H xa xb xc E).1 (pt_inj H xa xb xc E h)
  refine ⟨fun r j => pt a b c D u ((r : ℤ) + j * n), fun r j => pe ⟨n', by rw [mz, nz]; push_cast; ring⟩, ?_,
    fun r j => (mem_nb3.1 (nb3_pt H I xa xb xc E u _)).1, fun r j => ?_, fun κ hκ hp => ?_⟩
  · intro r hr r' hr' j hj j' hj' h
    obtain ⟨q, hq⟩ := pi h
    rw [mz, nz] at hq
    have hr : r = r' := by
      have h1 : (g : ℤ) ∣ (r : ℤ) - r' := ⟨μ * q - j * n' + j' * n', by linear_combination hq⟩
      have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
      omega
    refine ⟨hr, ?_⟩
    subst hr
    have h1 : (n' : ℤ) * ((j : ℤ) - j') = μ * q := mul_left_cancel₀ g0 (by linear_combination hq)
    have h2 : (μ : ℤ) ∣ (j : ℤ) - j' := copZ.dvd_of_dvd_mul_left ⟨q, h1⟩
    have := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
    omega
  · refine mem_image.2 ⟨hx a b (u * (c * b) ^ ((r : ℤ) + (j + 1 : ℕ) * n)), mem_univ _, ?_⟩
    rw [trh_pt H I xa xb xc E, show (r : ℤ) + (j + 1 : ℕ) * n - n = r + j * n by push_cast; ring, pair_comm]
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hκ
    obtain ⟨l, hl, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 hp)
    obtain ⟨x, y, hxy⟩ := copZ
    have μ0 : (0 : ℤ) < μ := by omega
    -- `(j + 1) n' = l / g` modulo `μ`
    obtain ⟨j, hj, q, hq⟩ : ∃ j < μ, ∃ q : ℤ, ((l / g : ℕ) : ℤ) - (j + 1) * n' = μ * q := by
      have h1 := Int.emod_nonneg (((l / g : ℕ) : ℤ) * y - 1) μ0.ne'
      have h2 := Int.emod_lt_of_pos (((l / g : ℕ) : ℤ) * y - 1) μ0
      have h3 := Int.emod_add_mul_ediv (((l / g : ℕ) : ℤ) * y - 1) μ
      refine ⟨((((l / g : ℕ) : ℤ) * y - 1) % μ).toNat, by omega, ((l / g : ℕ) : ℤ) * x + ((((l / g : ℕ) : ℤ) * y - 1) / μ) * n', ?_⟩
      rw [Int.toNat_of_nonneg h1]
      linear_combination (-((l / g : ℕ) : ℤ)) * hxy - (n' : ℤ) * h3
    refine ⟨l % g, Nat.mod_lt _ hg, j, hj, ?_⟩
    have e0 : (l : ℤ) = (l % g : ℕ) + g * (l / g : ℕ) := by exact_mod_cast (Nat.mod_add_div l g).symm
    have e1 : pt a b c D u l = pt a b c D u (((l % g : ℕ) : ℤ) + (j + 1 : ℕ) * n) := pe ⟨q, by
      rw [mz, nz]; push_cast at hq e0 ⊢
      linear_combination e0 + g * hq⟩
    have e2 : pt a b c D u (l - n) = pt a b c D u (((l % g : ℕ) : ℤ) + j * n) := pe ⟨q, by
      rw [mz, nz]; push_cast at hq e0 ⊢
      linear_combination e0 + g * hq⟩
    rw [← zpow_natCast, trh_pt H I xa xb xc E, e1, e2, pair_comm]

variable (R : Ring a b c D χ g i neg)
include R

/-- **The bags.** -/
theorem toBe (hL : ColCommon a D 2) {g' μ κ : ℕ} (hi : i 0 + 1 = κ) (g1 : 1 ≤ g') (m4 : 4 ≤ μ)
    (m18 : 14 ≤ orderOf (c * b)) (ev : Even (orderOf (c * b))) (hg2 : orderOf (c * b) < 16 → 2 ≤ g')
    (hκ : 2 * κ < orderOf (c * b)) (hs : μ = 4 → κ ≤ g' ∧ g' ∣ n ∧ g' ∣ orderOf (c * b)) :
    Be g' μ (orderOf (c * b)) κ (univ.image (trh a b D)) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mp a b c D g i neg) := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have noC : ∀ p, ¬ Cm a b c D g i p := by
    intro p hp
    have h1 := card_J2 H I xa xb xc E R hL
    have h2 : p ∈ Mf a b c D g i 0 ∩ Mf a b c D g i 1 := mem_J.2 hp
    have := card_pos.2 ⟨p, h2⟩
    omega
  have bag_ne : ∀ {p q}, p ∉ Cf a b c D g i neg → bagC a b c D g i neg q = bagC a b c D g i neg p →
      q = p ∨ Bd a b c D g i p q := by
    intro p q hp h
    rcases (ch_iff H I xa xb xc E R fun h' => hp (mem_Cf.2 h')).1 h with h | h | ⟨s, hs, -⟩
    exacts [Or.inl h, Or.inr h, absurd hs (noC s)]
  have mM : ∀ {p}, p ∈ Mp a b c D g i neg ↔ p ∉ Cf a b c D g i neg ∧ ∃ q, q ≠ p ∧
      bagC a b c D g i neg q = bagC a b c D g i neg p := fun {p} => by simp [Mp]
  have mB : ∀ {p}, p ∈ Mp a b c D g i neg → ∃ k, p ∈ Mf a b c D g i k := by
    intro p hp
    obtain ⟨h1, q, h2, h3⟩ := mM.1 hp
    obtain ⟨k, h4⟩ := (bag_ne h1 h3).resolve_left h2
    exact ⟨k, mem_Mf.2 ⟨q, h4⟩⟩
  have mP : ∀ k, (g k : G ⧸ D) ∈ Cf a b c D g i neg := fun k => mem_Cf.2 (Or.inl ⟨k, rfl⟩)
  obtain ⟨d2, d4⟩ := curve_bag_l H I xa xb xc E R
  have c2 : ¬ neg 0 → (Cf a b c D g i neg).card = 2 := by
    intro hn
    refine le_antisymm ?_ d2
    have : Cf a b c D g i neg ⊆ {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
      intro p hp
      rcases mem_Cf.1 hp with ⟨k, rfl⟩ | ⟨k, hk, -⟩
      · rcases t2 0 k with rfl | rfl <;> simp
      · rcases t2 0 k with rfl | rfl
        exacts [absurd hk hn, absurd ((R.sn 0).1 hk) hn]
    exact (card_le_card this).trans card_le_two
  refine ⟨g1, m4, m18, fun h => (hs h).1, hg2, ev, bagC_surj H I xa xb xc E R, d2, d4, fun p hp q => ?_, fun p q hpq h hp => ?_, fun p hp q q' h1 h2 h3 h4 => ?_,
    fun p hp => mM.1 hp, ?_, hκ, ⟨(g 0 : G ⧸ D), (g 1 : G ⧸ D),
      fun c' p q => ∃ k, c' = (g k : G ⧸ D) ∧ BK a b c D g i k p q, fun p q hpq h hp => ?_, fun c' p q h => ?_,
      fun h4 c' q q' s s' h h' hl => ?_⟩, ?_, fun p hp => ?_⟩
  · rw [bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
  · refine ⟨mM.2 ⟨hp, q, hpq.symm, h.symm⟩, ?_⟩
    obtain ⟨k, j, s, h0, hj, e1, e2⟩ := (bag_ne hp h.symm).resolve_left hpq.symm
    refine ⟨_, mem_image_of_mem _ (mem_univ (hx a b (g k * (c * b) ^ j))), ?_, ?_, _, mP k, ?_⟩
    · exact (mem_hx H xb xc E).2 (Or.inr ⟨_, e1⟩)
    · exact (mem_hx H xb xc E).2 (Or.inr ⟨_, e2⟩)
    · exact (mem_hx H xb xc E).2 (Or.inl (p_pow H _ _).symm)
  · by_contra hne
    exact noC p (cm_of H xb xc E R ((bag_ne hp h3).resolve_left h1) ((bag_ne hp h4).resolve_left h2) (Ne.symm hne))
  · have h1 : Mp a b c D g i neg ⊆ Mf a b c D g i 0 ∪ Mf a b c D g i 1 := by
      intro p hp
      obtain ⟨k, hk⟩ := mB hp
      rcases t2 0 k with rfl | rfl
      exacts [mem_union_left _ hk, mem_union_right _ hk]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    omega
  · obtain ⟨k, hk⟩ := (bag_ne hp h.symm).resolve_left hpq.symm
    exact ⟨_, k, rfl, hk⟩
  · obtain ⟨k, rfl, j, s, h0, hj, e1, e2⟩ := h
    refine ⟨mP k, ?_, _, mem_image_of_mem _ (mem_univ (hx a b (g k * (c * b) ^ j))), ?_, ?_, ?_⟩
    · rcases t2 0 k with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · exact (mem_hx H xb xc E).2 (Or.inr ⟨_, e1⟩)
    · exact (mem_hx H xb xc E).2 (Or.inr ⟨_, e2⟩)
    · exact (mem_hx H xb xc E).2 (Or.inl (p_pow H _ _).symm)
  · obtain ⟨h5, h6, h7⟩ := hs h4
    obtain ⟨k, rfl, hk⟩ := h
    obtain ⟨l, hl, hk'⟩ := h'
    have hkl : k = l := by
      by_contra hne
      obtain rfl : l = k + 1 := (t2 k l).resolve_left (Ne.symm hne)
      exact (mem_nb3.1 (by rw [nb3_eq]; exact (mem_nbs_iff H I xa xb xc E).2 (adj_P H R k) :
        (g (k + 1) : G ⧸ D) ∈ nb3 (univ.image (trh a b D)) (g k))).1 hl.symm
    subst hkl
    have z7 : (g' : ℤ) ∣ (orderOf (c * b) : ℕ) := Int.natCast_dvd_natCast.2 h7
    have z6 : (g' : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h6
    have pi : ∀ {x y : ℤ}, pt a b c D (g k) x = pt a b c D (g k) y → (g' : ℤ) ∣ x - y := fun h =>
      z7.trans ((zp H xa xb xc E).1 (pt_inj H xa xb xc E h))
    obtain ⟨j, s0, a1, a2, rfl, rfl⟩ := hk
    obtain ⟨j', s1, b1, b2, rfl, rfl⟩ := hk'
    -- the places modulo `g'`
    have pl : ∀ (j : ℕ) s, ∃ x : ℤ, ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) = pt a b c D (g k) x ∧ (g' : ℤ) ∣ x - j := by
      intro j s
      cases s
      · exact ⟨j, nb_f H xa xb xc E _ _, by simp⟩
      · exact ⟨j - n, nb_t H xa xb xc E _ _, by rw [sub_sub_cancel_left]; exact (dvd_neg).2 z6⟩
    obtain ⟨x, x1, x2⟩ := pl j (!s0)
    obtain ⟨y, y1, y2⟩ := pl j' s1
    have hxy : (g' : ℤ) ∣ x - y := by
      obtain ⟨t, -, ht⟩ := mem_image.1 hl
      have ne := ((ReflDense.geoL H xb xc E).card3 t)
      rw [ht] at ne
      obtain ⟨l, hl, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 (by rw [ht]; simp : (g k : G ⧸ D) ∈ trh a b D t))
      rw [← zpow_natCast, trh_pt H I xa xb xc E] at ht
      have c1 : ∀ z, pt a b c D (g k) z ∈ ({(g k : G ⧸ D), pt a b c D (g k) l, pt a b c D (g k) (l - n)} : Finset (G ⧸ D)) →
          (g' : ℤ) ∣ z - l := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h | h | h
        · exact absurd h (mem_nb3.1 (nb3_pt H I xa xb xc E (g k) z)).1
        · exact pi h
        · have := pi h
          rw [show z - (l : ℤ) = (z - (l - n)) - n by ring]
          exact dvd_sub this z6
      have d1 := c1 x (by rw [ht, x1]; simp)
      have d2 := c1 y (by rw [ht, y1]; simp)
      rw [show x - y = (x - l) - (y - l) by ring]
      exact dvd_sub d1 d2
    have hjj : (g' : ℤ) ∣ (j : ℤ) - j' := by
      rw [show (j : ℤ) - j' = (x - y) - (x - j) + (y - j') by ring]
      exact dvd_add (dvd_sub hxy x2) y2
    have ik : i k = i 0 := by rcases t2 0 k with rfl | rfl; exacts [rfl, si]
    obtain rfl : j = j' := by
      have := Int.eq_zero_of_abs_lt_dvd hjj (by rw [abs_lt]; constructor <;> omega)
      omega
    cases s0 <;> cases s1 <;> simp
  · have h01 : (g 1 : G ⧸ D) ∈ nbs (trh a b D) (g 0) := (mem_nbs_iff H I xa xb xc E).2 (adj_P H R 0)
    exact ⟨_, mP 0, _, mP 1, by rw [nb3_eq]; exact h01⟩
  obtain ⟨k, hk⟩ := mB hp
  refine ⟨_, mP k, ?_⟩
  rw [nb3_eq]
  exact nbs_symm ((mem_nbs_iff H I xa xb xc E).2 (Mf_nbr H xa xb xc E R hk))

/-- **The tree** for `|bc| = gμ`, `g = gcd(n, |bc|)`, `μ ≥ 4`. -/
theorem tree_e (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {μ κ : ℕ}
    (h9 : orderOf (c * b) = Nat.gcd n (orderOf (c * b)) * μ) (hi : i 0 + 1 = κ) (m4 : 4 ≤ μ)
    (m18 : 14 ≤ orderOf (c * b)) (ev : Even (orderOf (c * b))) (hg2 : orderOf (c * b) < 16 → 2 ≤ Nat.gcd n (orderOf (c * b)))
    (hκ : 2 * κ < orderOf (c * b))
    (hs : μ = 4 → κ ≤ Nat.gcd n (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have g1 : 1 ≤ Nat.gcd n (orderOf (c * b)) := Nat.gcd_pos_of_pos_right _ (orderOf_pos _)
  have hT := toTe H I xa xb xc E hL hD g1 (by omega) (by omega) h9 rfl
  obtain ⟨S, hS, hc⟩ := exists_forest_l (ReflDense.geoL H xb xc E).card3 hT (toBe H I xa xb xc E R hL hi g1 m4 m18 ev hg2 hκ
    fun h => ⟨hs h, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCellsEven
