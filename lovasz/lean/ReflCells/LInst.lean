import ReflCells.GInst
import ReflCells.LCnt

/-! The points and hexagons for `|bc| = 3μ`, `μ = 5` or `7`, and `r = (cb)ⁿ b` with `3 ∣ n`, `μ ∤ n`: the hexagons at every
point form three closed chains of length `μ`. -/

namespace ReflCells

lemma fin5 {n κ : ℕ} (h : n = κ ∨ n + κ = 15) (hκ : κ = 3 ∨ κ = 6) : ∀ T ∈ (Finset.Ico 1 κ).powerset,
    4 * (T.card + (T.filter fun j : ℕ => ∃ j' ∈ T, (15 : ℤ) ∣ ((j : ℕ) : ℤ) - 2 * n - j').card) ≤ 6 * T.card := by
  rcases hκ with rfl | rfl <;> rcases h with rfl | h
  · decide +kernel
  · obtain rfl : n = 12 := by omega
    decide +kernel
  · decide +kernel
  · obtain rfl : n = 9 := by omega
    decide +kernel

lemma fin7 {n κ : ℕ} (h : n = κ ∨ n + κ = 21) (hκ : κ = 3 ∨ κ = 6 ∨ κ = 9) : ∀ T ∈ (Finset.Ico 1 κ).powerset,
    6 * (T.card + (T.filter fun j : ℕ => ∃ j' ∈ T, (21 : ℤ) ∣ ((j : ℕ) : ℤ) - 2 * n - j').card) ≤ 10 * T.card := by
  rcases hκ with rfl | rfl | rfl <;> rcases h with rfl | h
  · decide +kernel
  · obtain rfl : n = 18 := by omega
    decide +kernel
  · decide +kernel
  · obtain rfl : n = 15 := by omega
    decide +kernel
  · decide +kernel
  · obtain rfl : n = 12 := by omega
    decide +kernel

lemma ex_j {μ n : ℕ} (hμ : μ = 5 ∨ μ = 7) (h : ¬ μ ∣ n) (q : ℕ) : ∃ j < μ, (μ : ℤ) ∣ (q : ℤ) - (j + 1) * n := by
  rcases hμ with rfl | rfl
  · have key : ∀ x < 5, x ≠ 0 → ∀ y < 5, ∃ j < 5, (j + 1) * x % 5 = y := by decide
    obtain ⟨j, hj, h1⟩ := key (n % 5) (by omega) (by omega) (q % 5) (by omega)
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h1
    refine ⟨j, hj, ?_⟩
    have : ((j : ℤ) + 1) * n = (((j + 1) * n : ℕ) : ℤ) := by push_cast; ring
    rw [this]; generalize (j + 1) * n = w at *; omega
  · have key : ∀ x < 7, x ≠ 0 → ∀ y < 7, ∃ j < 7, (j + 1) * x % 7 = y := by decide
    obtain ⟨j, hj, h1⟩ := key (n % 7) (by omega) (by omega) (q % 7) (by omega)
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h1
    refine ⟨j, hj, ?_⟩
    have : ((j : ℤ) + 1) * n = (((j + 1) * n : ℕ) : ℤ) := by push_cast; ring
    rw [this]; generalize (j + 1) * n = w at *; omega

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

/-- **The cut bound for eight points.** -/
lemma cut_eight (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {m : ℕ} (hm5 : 5 ≤ m) (h9 : orderOf (c * b) = 3 * m)
    (A : Finset (G ⧸ D)) (h2 : 8 ≤ A.card) (h3 : 8 ≤ Aᶜ.card) :
    24 * m ≤ (crs (trh a b D) A).card + 40 := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 144 * m - 240 ≤ cr a b D A := by
    refine H.cut_general (k := 8) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD, h9]; omega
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
      rw [hD, h9] at h1
      generalize B.card = x at *
      have b4 : x ≤ 14 := by omega
      interval_cases x <;> omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

omit I xa in
lemma trh_inj : Function.Injective (trh a b D) := by
  intro t t' h
  have h3 := (ReflDense.geoL H xb xc E).card3 t
  obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := card_eq_three.1 h3
  have mx : x ∈ trh a b D t := by rw [e]; simp
  have my : y ∈ trh a b D t := by rw [e]; simp
  have mz : z ∈ trh a b D t := by rw [e]; simp
  exact line_ne H xb xc E hxy hxz hyz mx my mz (h ▸ mx) (h ▸ my) (h ▸ mz)

omit H I xa xb xc E in
lemma nb3_eq (p : G ⧸ D) : nb3 (univ.image (trh a b D)) p = nbs (trh a b D) p := by
  ext q; simp [mem_nb3, mem_nbs]

lemma nb3_pt (u : G) (e : ℤ) : pt a b c D u e ∈ nb3 (univ.image (trh a b D)) (u : G ⧸ D) := by
  rw [nb3_eq]; exact (mem_nbs_iff H I xa xb xc E).2 (nb_pt H xa xb xc E u e)

/-- **The lines.** -/
theorem toTl (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {μ : ℕ} (hμ : μ = 5 ∨ μ = 7)
    (h9 : orderOf (c * b) = 3 * μ) (h3 : 3 ∣ n) (h3' : ¬ μ ∣ n) : Tl μ (univ.image (trh a b D)) := by
  have cf : ∀ Pr : Finset (G ⧸ D) → Prop, ((univ.image (trh a b D)).filter Pr).card = (univ.filter fun t => Pr (trh a b D t)).card := by
    intro Pr
    rw [filter_image, card_image_of_injective _ (trh_inj H xb xc E)]
  have ce : ∀ A, (cr3 (univ.image (trh a b D)) A).card = (crs (trh a b D) A).card := fun A => by
    unfold cr3 crs
    convert cf fun κ => (∃ p ∈ κ, p ∈ A) ∧ ∃ p ∈ κ, p ∉ A
  have c3 := (ReflDense.geoL H xb xc E).card3
  obtain ⟨n', rfl⟩ := h3
  have hn' : ¬ μ ∣ n' := fun h => h3' (h.mul_left 3)
  refine ⟨fun κ hκ => ?_, fun p => ?_, fun κ hκ p hp q hq h => ?_, fun p q hq => ?_, fun A h1 h2 => ?_, fun A h1 h2 => ?_, fun p => ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hκ; exact c3 t
  · rw [← h9, ← deg_hx H xb xc p]; convert cf fun κ => p ∈ κ
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hκ
    rw [← le_antisymm (ReflDense.two_lines H E h) (line_two H xb xc E h (nb_of_on H h (mem_trh.1 hp) (mem_trh.1 hq)))]
    convert cf fun κ => p ∈ κ ∧ q ∈ κ
  · rw [nb3_eq] at hq ⊢; rw [nb3_eq]; exact com_two H I xa xb xc E hL p q hq
  · rw [ce]; exact cut_six H I xa xb xc E hL hD (by omega) h9 A h1 h2
  · rw [ce]; exact cut_eight H I xa xb xc E hL hD (by omega) h9 A h1 h2
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  have pe : ∀ {x y : ℤ}, ((3 * μ : ℕ) : ℤ) ∣ x - y → pt a b c D u x = pt a b c D u y := fun h =>
    pt_congr H xa xb xc E ((zp H xa xb xc E).2 (by rw [h9]; exact h))
  have pi : ∀ {x y : ℤ}, pt a b c D u x = pt a b c D u y → ((3 * μ : ℕ) : ℤ) ∣ x - y := fun h => by
    rw [← h9]; exact (zp H xa xb xc E).1 (pt_inj H xa xb xc E h)
  refine ⟨fun r j => pt a b c D u ((r : ℤ) + j * (3 * n' : ℕ)), fun r j => pe ⟨n', by push_cast; ring⟩, ?_,
    fun r j => (mem_nb3.1 (nb3_pt H I xa xb xc E u _)).1, fun r j => ?_, fun κ hκ hp => ?_⟩
  · intro r hr r' hr' j hj j' hj' h
    obtain ⟨q, hq⟩ := pi h
    have hr : r = r' := by
      push_cast at hq
      have : (r : ℤ) - r' = 3 * (μ * q - j * n' + j' * n') := by linarith
      omega
    refine ⟨hr, ?_⟩
    subst hr
    push_cast at hq
    have h1 : ((j : ℤ) - j') * n' = μ * q := by linarith
    have hp : Prime (μ : ℤ) := Nat.prime_iff_prime_int.1 (by rcases hμ with rfl | rfl <;> norm_num)
    rcases hp.dvd_or_dvd ⟨q, h1⟩ with h2 | h2
    · obtain ⟨z, hz⟩ := h2
      rcases hμ with rfl | rfl <;> omega
    · exact absurd (Int.natCast_dvd_natCast.1 h2) hn'
  · refine mem_image.2 ⟨hx a b (u * (c * b) ^ ((r : ℤ) + (j + 1 : ℕ) * (3 * n' : ℕ))), mem_univ _, ?_⟩
    rw [trh_pt H I xa xb xc E, show (r : ℤ) + (j + 1 : ℕ) * (3 * n' : ℕ) - (3 * n' : ℕ) = r + j * (3 * n' : ℕ) by push_cast; ring,
      pair_comm]
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hκ
    obtain ⟨l, hl, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 hp)
    obtain ⟨j, hj, q, hq⟩ := ex_j hμ hn' (l / 3)
    refine ⟨l % 3, by omega, j, hj, ?_⟩
    have e0 : (l : ℤ) = (l % 3 : ℕ) + 3 * (l / 3 : ℕ) := by omega
    have e1 : pt a b c D u l = pt a b c D u (((l % 3 : ℕ) : ℤ) + (j + 1 : ℕ) * (3 * n' : ℕ)) := pe ⟨q, by
      push_cast at hq e0 ⊢
      linear_combination e0 + 3 * hq⟩
    have e2 : pt a b c D u (l - (3 * n' : ℕ)) = pt a b c D u (((l % 3 : ℕ) : ℤ) + j * (3 * n' : ℕ)) := pe ⟨q, by
      push_cast at hq e0 ⊢
      linear_combination e0 + 3 * hq⟩
    rw [← zpow_natCast, trh_pt H I xa xb xc E, e1, e2, pair_comm]

omit I in
lemma nb_f (u : G) (j : ℕ) : ((nb a b (u * (c * b) ^ j) false : G) : G ⧸ D) = pt a b c D u j := by
  rw [ReflCubic.pt, zpow_natCast]; rfl

omit I in
lemma nb_t (u : G) (j : ℕ) : ((nb a b (u * (c * b) ^ j) true : G) : G ⧸ D) = pt a b c D u (j - n) := by
  change ((u * (c * b) ^ j * b * a : G) : G ⧸ D) = _
  rw [ReflCubic.pt_b H xa xb xc E, ← zpow_natCast, pt_add H xa xb xc E, ← sub_eq_add_neg]

variable (R : Ring a b c D χ g i neg)
include R

/-- **The bag of the curve** has two points, or four points and two lines. -/
lemma curve_bag_l : 2 ≤ (Cf a b c D g i neg).card ∧
    ((Cf a b c D g i neg).card = 2 ∨ (Cf a b c D g i neg).card = 4 ∧ 2 ≤ ((univ.image (trh a b D)).filter fun κ => κ ⊆ Cf a b c D g i neg).card) := by
  have hne : (g 0 : G ⧸ D) ≠ g 1 := fun h => by
    have := pne (g := g) H R 0
    exact this (by rw [zero_add]; exact h.symm)
  have m0 : (g 0 : G ⧸ D) ∈ Cf a b c D g i neg := mem_Cf.2 (Or.inl ⟨0, rfl⟩)
  have m1 : (g 1 : G ⧸ D) ∈ Cf a b c D g i neg := mem_Cf.2 (Or.inl ⟨1, rfl⟩)
  have h2 : 2 ≤ (Cf a b c D g i neg).card := by
    rw [← card_pair hne]
    refine card_le_card fun p hp => ?_
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  refine ⟨h2, ?_⟩
  by_cases hn : neg 0
  swap
  · left
    refine le_antisymm ?_ h2
    have : Cf a b c D g i neg ⊆ {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
      intro p hp
      rcases mem_Cf.1 hp with ⟨k, rfl⟩ | ⟨k, hk, -⟩
      · rcases t2 0 k with rfl | rfl <;> simp
      · rcases t2 0 k with rfl | rfl
        exacts [absurd hk hn, absurd ((R.sn 0).1 hk) hn]
    exact (card_le_card this).trans card_le_two
  right
  have hk : ∀ k, neg k := fun k => by
    rcases t2 0 k with rfl | rfl
    exacts [hn, (R.sn 0).2 hn]
  -- the two hexagons
  have hl : ∀ k, trh a b D (hx a b (g k * (c * b) ^ (i k + 1))) = {(g k : G ⧸ D), (g (k + 1) : G ⧸ D), ((nxt a b c g i k : G) : G ⧸ D)} := by
    intro k
    ext q
    rw [trh_hx H, ← next_n H R (hk k)]
    simp only [tri, mem_insert, mem_singleton]
    rw [p_pow H]
    rfl
  have hq : ((nxt a b c g i 0 : G) : G ⧸ D) ≠ (nxt a b c g i 1 : G) := by
    intro h
    have h1 := (prev_n H R (hk 0)).2
    rw [zero_add, ← h, nxt_nb] at h1
    rcases R.far 0 0 (i 0 + 1) (by omega) le_rfl h1 with h3 | h3
    · omega
    · exact h3.1 hn
  have n0 : ((nxt a b c g i 0 : G) : G ⧸ D) ≠ g 0 ∧ ((nxt a b c g i 0 : G) : G ⧸ D) ≠ g 1 := by
    have h1 := (ReflDense.geoL H xb xc E).card3 (hx a b (g 0 * (c * b) ^ (i 0 + 1)))
    rw [hl, zero_add] at h1
    constructor <;> intro h <;> rw [h] at h1
    · have := card_le_two (a := (g 0 : G ⧸ D)) (b := (g 1 : G ⧸ D))
      have e : ({(g 0 : G ⧸ D), (g 1 : G ⧸ D), (g 0 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
        ext; simp; tauto
      rw [e] at h1; omega
    · have := card_le_two (a := (g 0 : G ⧸ D)) (b := (g 1 : G ⧸ D))
      have e : ({(g 0 : G ⧸ D), (g 1 : G ⧸ D), (g 1 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
        ext; simp
      rw [e] at h1; omega
  have n1 : ((nxt a b c g i 1 : G) : G ⧸ D) ≠ g 0 ∧ ((nxt a b c g i 1 : G) : G ⧸ D) ≠ g 1 := by
    have h1 := (ReflDense.geoL H xb xc E).card3 (hx a b (g 1 * (c * b) ^ (i 1 + 1)))
    have e1 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hl, e1] at h1
    constructor <;> intro h <;> rw [h] at h1
    · have := card_le_two (a := (g 1 : G ⧸ D)) (b := (g 0 : G ⧸ D))
      have e : ({(g 1 : G ⧸ D), (g 0 : G ⧸ D), (g 0 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 1 : G ⧸ D), (g 0 : G ⧸ D)} := by
        ext; simp
      rw [e] at h1; omega
    · have := card_le_two (a := (g 1 : G ⧸ D)) (b := (g 0 : G ⧸ D))
      have e : ({(g 1 : G ⧸ D), (g 0 : G ⧸ D), (g 1 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 1 : G ⧸ D), (g 0 : G ⧸ D)} := by
        ext; simp; tauto
      rw [e] at h1; omega
  have eC : Cf a b c D g i neg = {(g 0 : G ⧸ D), (g 1 : G ⧸ D), ((nxt a b c g i 0 : G) : G ⧸ D), ((nxt a b c g i 1 : G) : G ⧸ D)} := by
    ext p
    rw [mem_Cf]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, -, rfl⟩) <;> rcases t2 0 k with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr ⟨0, hk 0, rfl⟩, Or.inr ⟨1, hk 1, rfl⟩]
  have c4 : (Cf a b c D g i neg).card = 4 := by
    rw [eC, card_insert_of_notMem, card_insert_of_notMem, card_pair hq]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n0.2.symm, n1.2.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne, n0.1.symm, n1.1.symm⟩
  refine ⟨c4, ?_⟩
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  have hne2 : trh a b D (hx a b (g 0 * (c * b) ^ (i 0 + 1))) ≠ trh a b D (hx a b (g 1 * (c * b) ^ (i 1 + 1))) := by
    intro h
    have h1 : ((nxt a b c g i 0 : G) : G ⧸ D) ∈ trh a b D (hx a b (g 1 * (c * b) ^ (i 1 + 1))) := by rw [← h, hl]; simp
    rw [hl, e1] at h1
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with h1 | h1 | h1
    exacts [n0.2 h1, n0.1 h1, hq h1]
  rw [← card_pair hne2]
  refine card_le_card fun κ hκ => ?_
  simp only [mem_insert, mem_singleton] at hκ
  rcases hκ with rfl | rfl
  · refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    rw [hl, eC, zero_add]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp ⊢
    tauto
  · refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    rw [hl, eC, e1]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp ⊢
    tauto

/-- **The bags.** -/
theorem toBl (hL : ColCommon a D 2) {μ κ : ℕ} (h9 : orderOf (c * b) = 3 * μ) (hi : i 0 + 1 = κ) (hnk : n = κ ∨ n + κ = 3 * μ)
    (hκ : μ = 5 ∧ (κ = 3 ∨ κ = 6) ∨ μ = 7 ∧ (κ = 3 ∨ κ = 6 ∨ κ = 9)) :
    Bl μ (univ.image (trh a b D)) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mp a b c D g i neg) := by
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
  -- the pole of a point
  let z : Bool → ZMod 2 := fun s => if s = true then 1 else 0
  let f : G ⧸ D → Bool := fun p => decide (p ∈ Mf a b c D g i 1)
  have iz : ∀ s, i (z s) + 1 = κ := fun s => by
    cases s
    · exact hi
    · change i 1 + 1 = κ; omega
  have fM : ∀ p ∈ Mp a b c D g i neg, p ∈ Mf a b c D g i (z (f p)) := by
    intro p hp
    obtain ⟨k, hk⟩ := mB hp
    by_cases h : p ∈ Mf a b c D g i 1
    · have : f p = true := decide_eq_true h
      rw [this]; exact h
    · have : f p = false := decide_eq_false h
      rw [this]
      rcases t2 0 k with rfl | rfl
      exacts [hk, absurd hk h]
  have fz : ∀ s, ∀ p ∈ Mf a b c D g i (z s), f p = s := by
    intro s p hp
    cases s
    · exact decide_eq_false fun h => noC p (mem_J.1 (mem_inter.2 ⟨hp, h⟩))
    · exact decide_eq_true hp
  have mfj : ∀ k, ∀ p ∈ Mf a b c D g i k, ∃ j : ℕ, 0 < j ∧ j ≤ i k ∧ (p = pt a b c D (g k) j ∨ p = pt a b c D (g k) (j - n)) := by
    intro k p hp
    obtain ⟨q, j, s, h0, hj, h1, -⟩ := mem_Mf.1 hp
    refine ⟨j, h0, hj, ?_⟩
    rw [h1]
    cases s
    exacts [Or.inl (nb_f H xa xb xc E _ _), Or.inr (nb_t H xa xb xc E _ _)]
  have band : ∀ k, ∀ j : ℕ, 0 < j → j ≤ i k → BK a b c D g i k (pt a b c D (g k) j) (pt a b c D (g k) (j - n)) := fun k j h0 hj =>
    ⟨j, false, h0, hj, (nb_f H xa xb xc E _ _).symm, (nb_t H xa xb xc E _ _).symm⟩
  have bb : ∀ {k p q}, BK a b c D g i k p q → bagC a b c D g i neg q = bagC a b c D g i neg p := by
    intro k p q h
    exact (ch_iff H I xa xb xc E R (Mf_off H xa xb xc E R (mem_Mf.2 ⟨q, h⟩))).2 (Or.inr (Or.inl ⟨k, h⟩))
  refine ⟨bagC_surj H I xa xb xc E R, d2, d4, fun p hp q => ?_, fun p q hpq h hp => ?_, fun p hp q q' h1 h2 h3 h4 => ?_,
    fun p hp => mM.1 hp, ?_, ?_, ?_⟩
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
  · have h01 : (g 1 : G ⧸ D) ∈ nbs (trh a b D) (g 0) := (mem_nbs_iff H I xa xb xc E).2 (adj_P H R 0)
    exact ⟨_, mP 0, _, mP 1, by rw [nb3_eq]; exact h01⟩
  refine ⟨f, fun s => (g (z s) : G ⧸ D), fun s => mP _, fun p hp => ?_, fun S hS hcl => ?_⟩
  · rw [nb3_eq]
    exact nbs_symm ((mem_nbs_iff H I xa xb xc E).2 (Mf_nbr H xa xb xc E R (fM p hp)))
  -- the bands at a pole
  let T : Bool → Finset ℕ := fun s => (Ico 1 κ).filter fun j : ℕ => pt a b c D (g (z s)) j ∈ S
  let X : Bool → Finset ℕ := fun s => (T s).filter fun j : ℕ => ∃ j' ∈ T s, ((3 * μ : ℕ) : ℤ) ∣ (j : ℤ) - 2 * n - j'
  have mT : ∀ {s j}, j ∈ T s ↔ (1 ≤ j ∧ j < κ) ∧ pt a b c D (g (z s)) j ∈ S := fun {s j} => by
    change j ∈ (Ico 1 κ).filter _ ↔ _
    rw [mem_filter, mem_Ico]
  have exj : ∀ s, ∀ p ∈ S, f p = s → ∃ j ∈ T s, p = pt a b c D (g (z s)) j ∨ p = pt a b c D (g (z s)) (j - n) := by
    rintro s p hp rfl
    obtain ⟨j, h0, hj, h⟩ := mfj _ p (fM p (hS hp))
    have := iz (f p)
    refine ⟨j, mT.2 ⟨by omega, ?_⟩, h⟩
    rcases h with h | h
    · rw [← h]; exact hp
    · have h1 := band _ j h0 hj
      rw [← h] at h1
      exact hcl p hp _ (bb h1).symm
  have hT : ∀ s, 2 * (T s).card ≤ (S.filter fun p => f p = s).card := by
    intro s
    have e1 : 2 * (T s).card = (T s ×ˢ (univ : Finset Bool)).card := by rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    rw [e1]
    refine card_le_card_of_injOn (fun x => ((nb a b (g (z s) * (c * b) ^ x.1) x.2 : G) : G ⧸ D)) ?_ ?_
    · rintro ⟨j, t⟩ h
      have h1 := mT.1 (mem_product.1 (mem_coe.1 h)).1
      have h2 := iz s
      have h3 := band (z s) j (by omega) (by omega)
      have h4 : pt a b c D (g (z s)) (j - n) ∈ S := hcl _ h1.2 _ (bb h3)
      refine mem_coe.2 (mem_filter.2 ?_)
      dsimp only
      cases t
      · rw [nb_f H xa xb xc E]
        exact ⟨h1.2, fz s _ (mem_Mf.2 ⟨_, h3⟩)⟩
      · rw [nb_t H xa xb xc E]
        exact ⟨h4, fz s _ (mem_Mf.2 ⟨_, h3.symm⟩)⟩
    · rintro ⟨j, t⟩ h1 ⟨l, t'⟩ h2 h
      have h1 := mT.1 (mem_product.1 (mem_coe.1 h1)).1
      have h2 := mT.1 (mem_product.1 (mem_coe.1 h2)).1
      have h3 := iz s
      obtain ⟨rfl, rfl⟩ := mid' H xb xc E R (by omega) (by omega) (by omega) (by omega) h
      rfl
  have hS2 : (S.filter fun p => f p = true).card + (S.filter fun p => f p = false).card = S.card := by
    have := card_eq_sum_card_fiberwise (f := f) (s := S) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
    rw [this, Fintype.sum_bool]
  have hsub : pol (univ.image (trh a b D)) f (fun s => (g (z s) : G ⧸ D)) S ⊆ univ.biUnion fun s =>
      (T s).image (fun j : ℕ => trh a b D (hx a b (g (z s) * (c * b) ^ (j : ℤ)))) ∪
      (X s).image (fun j : ℕ => trh a b D (hx a b (g (z s) * (c * b) ^ ((j : ℤ) - n)))) := by
    intro κ₀ hκ₀
    obtain ⟨h1, s, y, w, hyw, hy, hw, fy, fw, e⟩ := mem_filter.1 hκ₀
    obtain ⟨t, -, rfl⟩ := mem_image.1 h1
    refine mem_biUnion.2 ⟨s, mem_univ _, ?_⟩
    have h2 : (g (z s) : G ⧸ D) ∈ trh a b D t := by rw [e]; simp
    obtain ⟨l, hl, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 h2)
    rw [← zpow_natCast] at e ⊢
    have in' : ∀ x, pt a b c D (g (z s)) x ∈ trh a b D (hx a b (g (z s) * (c * b) ^ (l : ℤ))) → pt a b c D (g (z s)) x ∈ S ∧
        f (pt a b c D (g (z s)) x) = s := by
      intro x hx'
      have hne := (mem_nb3.1 (nb3_pt H I xa xb xc E (g (z s)) x)).1
      rw [e] at hx'
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with h | h | h
      · exact absurd h hne
      · rw [h]; exact ⟨hy, fy⟩
      · rw [h]; exact ⟨hw, fw⟩
    obtain ⟨a1, a2⟩ := in' l (by rw [trh_pt H I xa xb xc E]; simp)
    obtain ⟨b1, b2⟩ := in' (l - n) (by rw [trh_pt H I xa xb xc E]; simp)
    have pi : ∀ {x y : ℤ}, pt a b c D (g (z s)) x = pt a b c D (g (z s)) y → ((3 * μ : ℕ) : ℤ) ∣ x - y := fun h => by
      rw [← h9]; exact (zp H xa xb xc E).1 (pt_inj H xa xb xc E h)
    have pz : ∀ {x y : ℤ}, ((3 * μ : ℕ) : ℤ) ∣ x - y → (c * b) ^ x = (c * b) ^ y := fun h =>
      (zp H xa xb xc E).2 (by rw [h9]; exact h)
    obtain ⟨j, hj, h3⟩ := exj s _ a1 a2
    obtain ⟨j', hj', h4⟩ := exj s _ b1 b2
    rcases h3 with h3 | h3
    · refine mem_union_left _ (mem_image.2 ⟨j, hj, ?_⟩)
      rw [pz (pi h3)]
    rcases h4 with h4 | h4
    · refine mem_union_right _ (mem_image.2 ⟨j, mem_filter.2 ⟨hj, j', hj', ?_⟩, ?_⟩)
      · have := dvd_sub (pi h4) (pi h3)
        convert this using 1; ring
      · rw [pz (pi h3)]
    · refine mem_union_left _ (mem_image.2 ⟨j', hj', ?_⟩)
      have : (c * b) ^ (l : ℤ) = (c * b) ^ (j' : ℤ) := pz (by
        have := pi h4
        rwa [sub_sub_sub_cancel_right] at this)
      rw [this]
  have hcount : (pol (univ.image (trh a b D)) f (fun s => (g (z s) : G ⧸ D)) S).card ≤
      ((T true).card + (X true).card) + ((T false).card + (X false).card) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [Fintype.sum_bool]
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hpw : ∀ s, T s ∈ (Ico 1 κ).powerset := fun s => mem_powerset.2 (filter_subset _ _)
  have t1 := hT true
  have t2 := hT false
  constructor
  · intro h5
    have hk : κ = 3 ∨ κ = 6 := by omega
    have q2 := fin5 (n := n) (by omega) hk _ (hpw false)
    have x1 : ∀ s, (X s).card = ((T s).filter fun j : ℕ => ∃ j' ∈ T s, (15 : ℤ) ∣ (j : ℤ) - 2 * n - j').card := fun s => by
      subst h5; exact congrArg Finset.card (by ext j; simp only [X, mem_filter]; norm_num)
    have q1 := fin5 (n := n) (by omega) hk _ (hpw true)
    have y1 := x1 true
    have y2 := x1 false
    clear_value T X
    have r1 : 4 * ((T true).card + (X true).card) ≤ 6 * (T true).card := by rw [y1]; convert q1
    have r2 : 4 * ((T false).card + (X false).card) ≤ 6 * (T false).card := by rw [y2]; convert q2
    omega
  · intro h7
    have hk : κ = 3 ∨ κ = 6 ∨ κ = 9 := by omega
    have q1 := fin7 (n := n) (by omega) hk _ (hpw true)
    have q2 := fin7 (n := n) (by omega) hk _ (hpw false)
    have x1 : ∀ s, (X s).card = ((T s).filter fun j : ℕ => ∃ j' ∈ T s, (21 : ℤ) ∣ (j : ℤ) - 2 * n - j').card := fun s => by
      subst h7; exact congrArg Finset.card (by ext j; simp only [X, mem_filter]; norm_num)
    have y1 := x1 true
    have y2 := x1 false
    clear_value T X
    have r1 : 6 * ((T true).card + (X true).card) ≤ 10 * (T true).card := by rw [y1]; convert q1
    have r2 : 6 * ((T false).card + (X false).card) ≤ 10 * (T false).card := by rw [y2]; convert q2
    omega

/-- **The tree** for `|bc| = 3μ`, `μ = 5` or `7`, with three chains at every point. -/
theorem tree_l (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {μ κ : ℕ} (h9 : orderOf (c * b) = 3 * μ)
    (hi : i 0 + 1 = κ) (hnk : n = κ ∨ n + κ = 3 * μ)
    (hκ : μ = 5 ∧ (κ = 3 ∨ κ = 6) ∨ μ = 7 ∧ (κ = 3 ∨ κ = 6 ∨ κ = 9)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have hT := toTl H I xa xb xc E hL hD (μ := μ) (by omega) h9 (by omega) (by rcases hκ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega)
  obtain ⟨S, hS, hc⟩ := exists_forest_l (ReflDense.geoL H xb xc E).card3 hT (toBl H I xa xb xc E R hL h9 hi hnk hκ) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCells
