import ReflEvenCubic.Extra

/-! The number of points, if there are five to eight common neighbours and no proper period: at least `3|bc| - 5`. The sums of two
solutions are many, and they give points with nearly the same neighbours. -/

namespace ReflEvenCubic

universe u

set_option linter.unusedSectionVars false

section
open Finset HardCase ReflMap ReflCubic
open Classical

variable {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m : ℕ}

/-- **Few points, many sums.** -/
theorem few_count (H : Map tr m) {l : ℕ} (hl : l < m) (h4 : ∀ p q, q ∈ nbs tr p → (nbs tr p ∩ nbs tr q).card ≤ l)
    (hv : Fintype.card P + 6 ≤ 3 * m) (y : P) (Z : Finset P) (hy : y ∉ Z)
    (hz : ∀ z ∈ Z, ∃ p q, q ∈ nbs tr p ∧ p ∈ nbs tr y ∧ q ∈ nbs tr y ∧ p ∈ nbs tr z ∧ q ∈ nbs tr z) :
    m * (Z.card + 1) + 16 * Z.card ≤ 10 * l * Z.card + m * l := by
  have small : ∀ p q w, p ∈ nbs tr w → q ∈ nbs tr w → ((nbs tr p ∪ nbs tr q) ∩ nbs tr w).card ≤ 2 * l := by
    intro p q w h1 h2
    rw [union_inter_distrib_right]
    have a1 := h4 p w (nbs_symm h1)
    have a2 := h4 q w (nbs_symm h2)
    have := card_union_le (nbs tr p ∩ nbs tr w) (nbs tr q ∩ nbs tr w)
    omega
  have big : ∀ z ∈ Z, (nbs tr y \ nbs tr z).card + 8 ≤ 5 * l := by
    intro z hzZ
    obtain ⟨p, q, h1, h2, h3, h5, h6⟩ := hz z hzZ
    set U := nbs tr p ∪ nbs tr q with hU
    have a1 := card_union_add_card_inter (nbs tr p) (nbs tr q)
    have a2 := h4 p q h1
    rw [H.card_nbs, H.card_nbs, ← hU] at a1
    have a3 := small p q y h2 h3
    have a4 := small p q z h5 h6
    rw [← hU] at a3 a4
    have pq : ({p, q} : Finset P) ⊆ U ∩ nbs tr y := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [mem_inter.2 ⟨mem_union_right _ (nbs_symm h1), h2⟩, mem_inter.2 ⟨mem_union_left _ h1, h3⟩]
    have a5 : nbs tr y \ nbs tr z ⊆ (U ∩ nbs tr y) \ {p, q} ∪ Uᶜ \ nbs tr z := by
      intro x hx
      obtain ⟨k1, k2⟩ := mem_sdiff.1 hx
      by_cases hxU : x ∈ U
      · refine mem_union_left _ (mem_sdiff.2 ⟨mem_inter.2 ⟨hxU, k1⟩, fun h => k2 ?_⟩)
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl <;> assumption
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_compl.2 hxU, k2⟩)
    have a6 := (card_le_card a5).trans (card_union_le _ _)
    have a7 := card_sdiff_add_card_eq_card pq
    rw [card_pair (mem_nbs.1 h1).1.symm] at a7
    have a8 := card_sdiff_add_card_inter Uᶜ (nbs tr z)
    have a9 := card_sdiff_add_card_inter (nbs tr z) U
    have a10 : nbs tr z \ U = Uᶜ ∩ nbs tr z := by ext; simp [and_comm]
    rw [a10, inter_comm (nbs tr z), H.card_nbs] at a9
    have a11 := card_compl_add_card U
    omega
  let B : T → P → Prop := fun t z => ∃ q ∈ tr t, q ≠ y ∧ q ∉ nbs tr z
  have on : ∀ {t p q}, p ∈ tr t → q ∈ tr t → q ≠ p → q ∈ nbs tr p := fun h1 h2 h3 => mem_nbs.2 ⟨h3, _, h1, h2⟩
  have b1 : ∀ t ∈ At tr y, Z.card + 1 ≤ (Z.filter fun z => B t z).card + l := by
    intro t hty
    have hyt := mem_At.1 hty
    have e1 := card_filter_add_card_filter_not (s := Z) fun z => B t z
    obtain ⟨q, hq, hqy⟩ := exists_mem_ne (by rw [H.card3]; norm_num : 1 < (tr t).card) y
    obtain ⟨w, w1, w2, e⟩ := H.third t hyt hq hqy.symm
    have hw : w ∈ tr t := by rw [e]; simp
    have h5 : insert y (Z.filter fun z => ¬ B t z) ⊆ nbs tr q ∩ nbs tr w := by
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · exact mem_inter.2 ⟨on hq hyt hqy.symm, on hw hyt w1.symm⟩
      · have h6 := (mem_filter.1 hz).2
        simp only [B] at h6; push Not at h6
        exact mem_inter.2 ⟨nbs_symm (h6 q hq hqy), nbs_symm (h6 w hw w1)⟩
    have h6 := (card_le_card h5).trans (h4 q w (on hq hw w2))
    rw [card_insert_of_notMem (fun h => hy (mem_filter.1 h).1)] at h6
    omega
  have b2 : ∀ z ∈ Z, ((At tr y).filter fun t => B t z).card + 16 ≤ 10 * l := by
    intro z hz
    have h5 := big z hz
    have h6 := H.sum_nbs y (nbs tr y \ nbs tr z) (by simp [nbs])
    rw [inter_eq_right.2 sdiff_subset] at h6
    have h7 : ((At tr y).filter fun t => B t z).card ≤ ∑ t ∈ At tr y, (tr t ∩ (nbs tr y \ nbs tr z)).card := by
      rw [card_filter]
      refine sum_le_sum fun t ht => ?_
      split_ifs with h
      · obtain ⟨q, hq, hqy, hqz⟩ := h
        exact card_pos.2 ⟨q, mem_inter.2 ⟨hq, mem_sdiff.2 ⟨on (mem_At.1 ht) hq hqy, hqz⟩⟩⟩
      · exact Nat.zero_le _
    omega
  have h1 := card_nsmul_le_sum (At tr y) _ _ b1
  rw [H.deg, smul_eq_mul, sum_add_distrib, sum_const, H.deg, smul_eq_mul] at h1
  have h2 : ∑ t ∈ At tr y, (Z.filter fun z => B t z).card = ∑ z ∈ Z, ((At tr y).filter fun t => B t z).card := by
    simp only [card_filter]; exact sum_comm
  have h3 := sum_le_card_nsmul Z _ _ b2
  rw [sum_add_distrib, sum_const, smul_eq_mul, smul_eq_mul, ← h2] at h3
  linarith

/-- Values of two functions. -/
lemma card_image_le_of {A X Y : Type*} [DecidableEq X] [DecidableEq Y] (S : Finset A) (f : A → X) (g : A → Y)
    (h : ∀ a ∈ S, ∀ b ∈ S, f a = f b → g a = g b) : (S.image g).card ≤ (S.image f).card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  let F : X → Y := fun x => if h : ∃ a ∈ S, f a = x then g h.choose else g a₀
  refine (card_le_card fun y hy => ?_).trans (card_image_le (s := S.image f) (f := F))
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
  refine mem_image.2 ⟨f a, mem_image_of_mem _ ha, ?_⟩
  have h1 : ∃ b ∈ S, f b = f a := ⟨a, ha, rfl⟩
  simp only [F, dite_eq_left h1]
  exact h _ h1.choose_spec.1 _ ha h1.choose_spec.2

end

/-- The signs of a sum. -/
def sgn (x y : Bool × Bool × Bool) : Bool × (Bool × Bool) × Bool × Bool :=
  (x.1 == y.1, (x.2.1 == y.2.1, x.2.1 && y.2.1), (x.2.2 == y.2.2, x.2.2 && y.2.2))

lemma sgn_many : ∀ S : Finset (Bool × Bool × Bool), 5 ≤ S.card →
    (S.card = 5 ∧ 11 ≤ ((S ×ˢ S).image fun p => sgn p.1 p.2).card ∨
      S.card = 6 ∧ 12 ≤ ((S ×ˢ S).image fun p => sgn p.1 p.2).card ∨
      S.card = 7 ∧ 17 ≤ ((S ×ˢ S).image fun p => sgn p.1 p.2).card ∨
      S.card = 8 ∧ 18 ≤ ((S ×ˢ S).image fun p => sgn p.1 p.2).card) := by
  decide +kernel

open ReflCubic Finset
open HardCase hiding pt
open OddOrders hiding pt
open PathTheorem CoreLoop ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ReflMap (nb_symm)
open ReflJoin (nb_mul)
open ReflShift (Per)
open ReflEv (kinds)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- The signs of the sum of two numbers that are `n` or `-n` modulo `q₁, q₂, q₃`. -/
lemma sgn_eq {n : ℤ} {q : ℤ} (h2 : ¬ q ∣ 2 * n) (h4 : ¬ q ∣ 4 * n) {e f : ℤ} (he : q ∣ e - n ∨ q ∣ e + n) (hf : q ∣ f - n ∨ q ∣ f + n) :
    ((decide (q ∣ e - n) == decide (q ∣ f - n)) = decide (¬ q ∣ e + f)) ∧
      ((decide (q ∣ e - n) && decide (q ∣ f - n)) = decide (q ∣ e + f - 2 * n)) := by
  have pm : ∀ {e : ℤ}, q ∣ e + n → ¬ q ∣ e - n := fun h h' => h2 (by have := dvd_sub h h'; convert this using 1; ring)
  by_cases h1 : q ∣ e - n <;> by_cases h3 : q ∣ f - n
  · have k1 : ¬ q ∣ e + f := fun h => h2 (by
      have := dvd_sub h (dvd_add h1 h3); convert this using 1; ring)
    have k2 : q ∣ e + f - 2 * n := by have := dvd_add h1 h3; convert this using 1; ring
    simp [h1, h3, k1, k2]
  · have h3' := hf.resolve_left h3
    have k1 : q ∣ e + f := by have := dvd_add h1 h3'; convert this using 1; ring
    have k2 : ¬ q ∣ e + f - 2 * n := fun h => h2 (by have := dvd_sub k1 h; convert this using 1; ring)
    simp [h1, h3, k1, k2]
  · have h1' := he.resolve_left h1
    have k1 : q ∣ e + f := by have := dvd_add h1' h3; convert this using 1; ring
    have k2 : ¬ q ∣ e + f - 2 * n := fun h => h2 (by have := dvd_sub k1 h; convert this using 1; ring)
    simp [h1, h3, k1, k2]
  · have h1' := he.resolve_left h1
    have h3' := hf.resolve_left h3
    have k0 := dvd_add h1' h3'
    have k1 : ¬ q ∣ e + f := fun h => h2 (by have := dvd_sub k0 h; convert this using 1; ring)
    have k2 : ¬ q ∣ e + f - 2 * n := fun h => h4 (by have := dvd_sub k0 h; convert this using 1; ring)
    simp [h1, h3, k1, k2]

lemma sgn_eq1 {n : ℤ} {q : ℤ} (h2 : ¬ q ∣ 2 * n) {e f : ℤ} (he : q ∣ e - n ∨ q ∣ e + n) (hf : q ∣ f - n ∨ q ∣ f + n) :
    (decide (q ∣ e - n) == decide (q ∣ f - n)) = decide (¬ q ∣ e + f) := by
  have pm : ∀ {e : ℤ}, q ∣ e + n → ¬ q ∣ e - n := fun h h' => h2 (by have := dvd_sub h h'; convert this using 1; ring)
  by_cases h1 : q ∣ e - n <;> by_cases h3 : q ∣ f - n
  · have k1 : ¬ q ∣ e + f := fun h => h2 (by
      have := dvd_sub h (dvd_add h1 h3); convert this using 1; ring)
    simp [h1, h3, k1]
  · have k1 : q ∣ e + f := by have := dvd_add h1 (hf.resolve_left h3); convert this using 1; ring
    simp [h1, h3, k1]
  · have k1 : q ∣ e + f := by have := dvd_add (he.resolve_left h1) h3; convert this using 1; ring
    simp [h1, h3, k1]
  · have k0 := dvd_add (he.resolve_left h1) (hf.resolve_left h3)
    have k1 : ¬ q ∣ e + f := fun h => h2 (by have := dvd_sub k0 h; convert this using 1; ring)
    simp [h1, h3, k1]

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **Many points.** At most four common neighbours, or at least `3|bc| - 5` points, if `|bc| ≥ 109` has at most three kinds of primes
and there is no proper period. -/
theorem many_eight (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b)))
    (hm : 109 ≤ orderOf (c * b)) (hk : kinds (orderOf (c * b)) ≤ 3)
    (hg : ∀ d : ℤ, Per (c * b) (a * r) d ↔ (orderOf (c * b) : ℤ) ∣ d) :
    ColCommon a D 4 ∨ 3 * orderOf (c * b) ≤ Nat.card (G ⧸ D) + 5 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hL4, hv⟩ := hcon
  have M := toMap H I xa xb xc E hD hn
  have E' : EvenRefl.Fl a b c D χ r n := ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  have nbI : ∀ {p q}, q ∈ nbs (trh a b D) p ↔ Nb a D p q := fun {p q} => mem_nbs_iff H I xa xb xc E
  let Sb : ℤ → Prop := fun e => Nb a D (pt a b c D 1 0) (pt a b c D 1 e)
  have Ss : ∀ {e}, Sb e → ReflDense.Sol (c * b) (a * r) e := fun h => sol_nb H xa xb xc E h
  have hpt : ∀ {e f : ℤ}, pt a b c D 1 e = pt a b c D 1 f ↔ (orderOf (c * b) : ℤ) ∣ e - f := fun {e f} =>
    ⟨fun h => (zp H xa xb xc E).1 (pt_inj H xa xb xc E h), fun h => pt_congr H xa xb xc E ((zp H xa xb xc E).2 h)⟩
  have m0 : (0 : ℤ) < orderOf (c * b) := by omega
  set S : Finset ℤ := (Finset.Ico (0 : ℤ) (orderOf (c * b))).filter Sb with hS
  have mS : ∀ {e}, e ∈ S ↔ (0 ≤ e ∧ e < orderOf (c * b)) ∧ Sb e := fun {e} => by rw [hS, mem_filter, mem_Ico]
  have inj : ∀ e ∈ S, ∀ f ∈ S, (orderOf (c * b) : ℤ) ∣ f - e → e = f := fun e he f hf h => by
    obtain ⟨⟨a1, a2⟩, -⟩ := mS.1 he
    obtain ⟨⟨a3, a4⟩, -⟩ := mS.1 hf
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  -- the common neighbours
  have hcom : ∀ p q, Nb a D p q → (nbs (trh a b D) p ∩ nbs (trh a b D) q).card ≤ S.card := by
    rintro _ _ ⟨x, rfl, rfl⟩
    have h1 : nbs (trh a b D) (x : G ⧸ D) ∩ nbs (trh a b D) ((x * a : G) : G ⧸ D) ⊆ S.image fun e => pt a b c D x e := by
      intro u hu
      obtain ⟨h1, h2⟩ := mem_inter.1 hu
      obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective u
      have h1 := nb_mul x⁻¹ (nbI.1 h1)
      have h2 := nb_mul x⁻¹ (nbI.1 h2)
      rw [inv_mul_cancel] at h1
      rw [← mul_assoc, inv_mul_cancel] at h2
      obtain ⟨e, he⟩ := exists_num H xa xb xc E h1
      rw [he, ← pt_zero H xa xb xc E] at h2
      have h3 : pt a b c D 1 (e % orderOf (c * b)) = pt a b c D 1 e := hpt.2 ⟨-(e / orderOf (c * b)), by
        have := Int.emod_add_mul_ediv e (orderOf (c * b)); linear_combination this⟩
      refine mem_image.2 ⟨e % orderOf (c * b), mS.2 ⟨⟨Int.emod_nonneg _ m0.ne', Int.emod_lt_of_pos _ m0⟩, ?_⟩, ?_⟩
      · change Nb a D _ _; rw [h3]; exact h2
      · have h4 : pt a b c D x (e % orderOf (c * b)) = pt a b c D x e :=
          pt_congr H xa xb xc E ((zp H xa xb xc E).2 (hpt.1 h3))
        rw [h4]
        have h5 := congrArg (fun p : G ⧸ D => x • p) he
        have h6 : x • (((x⁻¹ * v : G)) : G ⧸ D) = (v : G ⧸ D) := by
          change ((x * (x⁻¹ * v) : G) : G ⧸ D) = _; rw [mul_inv_cancel_left]
        have h7 : x • pt a b c D 1 e = pt a b c D x e := by
          unfold pt; change ((x * (1 * (c * b) ^ e * a) : G) : G ⧸ D) = _; rw [one_mul, ← mul_assoc]
        exact (h7.symm.trans h5.symm).trans h6
    exact (card_le_card h1).trans card_image_le
  have h5 : 5 ≤ S.card := by
    by_contra h
    refine hL4 fun p q hpq => ?_
    refine le_trans ?_ ((hcom p q hpq).trans (by omega))
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun s hs => mem_coe.2 (mem_inter.2 ⟨nbI.2 hs.1, nbI.2 hs.2⟩)) (Set.toFinite _)
  -- the classes
  obtain ⟨P, T, hP1, hP, two, same⟩ := ReflShift.exists_struct (E.xx H) (orderOf_pos (c * b)).ne' (pow_orderOf_eq_one (c * b))
    (ReflShift.sol_n H E').2 (orderOf_pos (c * b)) hg
  have hcl : S.card ≤ 2 ^ P.card := by
    rw [← card_powerset]
    refine card_le_card_of_injOn (fun e => P.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n)
      (fun e _ => mem_coe.2 (mem_powerset.2 (filter_subset _ _)))
      fun e he f hf h => inj e he f hf (same e f (Ss (mS.1 he).2) (Ss (mS.1 hf).2) fun p hp => ?_)
    have := Finset.ext_iff.1 h p
    simpa only [mem_filter (s := P), hp, true_and] using this
  have hP3 : P.card = 3 := by
    by_contra h
    have := Nat.pow_le_pow_right two_pos (by omega : P.card ≤ 2)
    omega
  -- an order of the primes, the last two are odd
  obtain ⟨p₁, p₂, p₃, ePP, o2, o3⟩ : ∃ p₁ p₂ p₃, P = {p₁, p₂, p₃} ∧ p₂ ≠ 2 ∧ p₃ ≠ 2 := by
    obtain ⟨x, y, z, h1, h2, h3, rfl⟩ := card_eq_three.1 hP3
    by_cases hy : y = 2
    · exact ⟨y, x, z, by rw [Finset.insert_comm], fun h => h1 (h.trans hy.symm), fun h => h3 (hy.trans h.symm)⟩
    by_cases hz : z = 2
    · exact ⟨z, x, y, by ext w; simp only [mem_insert, mem_singleton]; tauto, fun h => h2 (h.trans hz.symm), hy⟩
    · exact ⟨x, y, z, rfl, hy, hz⟩
  have cop : ∀ p ∈ P, IsCoprime ((p ^ T p : ℕ) : ℤ) (n : ℤ) := fun p hp =>
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.coprime_dvd_right (hP p hp).2.1 hn).symm
  have q2 : ∀ p ∈ P, ¬ ((p ^ T p : ℕ) : ℤ) ∣ 2 * n := fun p hp h => by
    have h1 := (cop p hp).dvd_of_dvd_mul_right h
    have h2 := Int.le_of_dvd (by norm_num) h1
    have := (hP p hp).2.2
    omega
  have q4 : ∀ p ∈ P, p ≠ 2 → ¬ ((p ^ T p : ℕ) : ℤ) ∣ 4 * n := fun p hp h2 h => by
    have h1 := (cop p hp).dvd_of_dvd_mul_right h
    have h3 : Nat.Coprime (p ^ T p) 2 := Nat.Coprime.pow_left _ ((Nat.coprime_primes (hP p hp).1 Nat.prime_two).2 h2)
    have h4 : p ^ T p ∣ 2 * 2 := by exact_mod_cast h1
    have h5 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right h3 h3) h4
    have := (hP p hp).2.2
    omega
  have i1 : p₁ ∈ P := by rw [ePP]; simp
  have i2 : p₂ ∈ P := by rw [ePP]; simp
  have i3 : p₃ ∈ P := by rw [ePP]; simp
  let σ : ℤ → Bool × Bool × Bool := fun e => (decide (((p₁ ^ T p₁ : ℕ) : ℤ) ∣ e - n), decide (((p₂ ^ T p₂ : ℕ) : ℤ) ∣ e - n),
    decide (((p₃ ^ T p₃ : ℕ) : ℤ) ∣ e - n))
  have hσ : (S.image σ).card = S.card := by
    refine card_image_of_injOn fun e he f hf h => ?_
    refine inj e he f hf (same e f (Ss (mS.1 he).2) (Ss (mS.1 hf).2) fun p hp => ?_)
    simp only [σ, Prod.mk.injEq, decide_eq_decide] at h
    rw [ePP] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2]
  set W : Finset (G ⧸ D) := (S ×ˢ S).image fun p => pt a b c D 1 (p.1 + p.2) with hW
  have hWc : (((S.image σ) ×ˢ (S.image σ)).image fun p => sgn p.1 p.2).card ≤ W.card := by
    have h1 : (((S.image σ) ×ˢ (S.image σ)).image fun p => sgn p.1 p.2) ⊆ (S ×ˢ S).image fun p => sgn (σ p.1) (σ p.2) := by
      intro x hx
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 hx
      obtain ⟨hu, hv⟩ := mem_product.1 huv
      obtain ⟨e, he, h1⟩ := mem_image.1 hu
      obtain ⟨f, hf, h2⟩ := mem_image.1 hv
      refine mem_image.2 ⟨(e, f), mem_product.2 ⟨he, hf⟩, ?_⟩
      change sgn (σ e) (σ f) = sgn u v
      rw [h1, h2]
    refine (card_le_card h1).trans ?_
    rw [hW]
    refine card_image_le_of _ _ _ ?_
    rintro ⟨e, f⟩ hef ⟨e', f'⟩ hef' h
    obtain ⟨he, hf⟩ := mem_product.1 hef
    obtain ⟨he', hf'⟩ := mem_product.1 hef'
    have h := hpt.1 h
    have sg : ∀ e ∈ S, ∀ f ∈ S, sgn (σ e) (σ f) = (decide (¬ ((p₁ ^ T p₁ : ℕ) : ℤ) ∣ e + f),
        (decide (¬ ((p₂ ^ T p₂ : ℕ) : ℤ) ∣ e + f), decide (((p₂ ^ T p₂ : ℕ) : ℤ) ∣ e + f - 2 * n)),
        decide (¬ ((p₃ ^ T p₃ : ℕ) : ℤ) ∣ e + f), decide (((p₃ ^ T p₃ : ℕ) : ℤ) ∣ e + f - 2 * n)) := by
      intro e he f hf
      have t := fun p => two e (Ss (mS.1 he).2) p
      have t' := fun p => two f (Ss (mS.1 hf).2) p
      obtain ⟨k1, k2⟩ := sgn_eq (q2 _ i2) (q4 _ i2 o2) (t _) (t' _)
      obtain ⟨k3, k4⟩ := sgn_eq (q2 _ i3) (q4 _ i3 o3) (t _) (t' _)
      have k5 := sgn_eq1 (q2 _ i1) (t _) (t' _)
      simp only [sgn, σ]
      rw [k1, k2, k3, k4, k5]
    have dv : ∀ p ∈ P, ((p ^ T p : ℕ) : ℤ) ∣ e + f - (e' + f') := fun p hp =>
      (Int.natCast_dvd_natCast.2 (hP p hp).2.1).trans h
    have sw : ∀ p ∈ P, ∀ z : ℤ, (((p ^ T p : ℕ) : ℤ) ∣ e + f - z ↔ ((p ^ T p : ℕ) : ℤ) ∣ e' + f' - z) := fun p hp z => by
      have := dv p hp
      constructor <;> intro h
      · have := dvd_sub h this; convert this using 1; ring
      · have := dvd_add h this; convert this using 1; ring
    have sw0 : ∀ p ∈ P, (((p ^ T p : ℕ) : ℤ) ∣ e + f ↔ ((p ^ T p : ℕ) : ℤ) ∣ e' + f') := fun p hp => by
      simpa using sw p hp 0
    change sgn (σ e) (σ f) = sgn (σ e') (σ f')
    rw [sg e he f hf, sg e' he' f' hf']
    simp only [sw _ i2, sw _ i3, sw0 _ i1, sw0 _ i2, sw0 _ i3]
  -- the count
  have hnum := few_count M (l := S.card) (by have := Nat.pow_le_pow_right two_pos hP3.le; omega)
    (fun p q h => hcom p q (nbI.1 h)) (by rw [← Nat.card_eq_fintype_card]; omega) (pt a b c D 1 0) (W.erase (pt a b c D 1 0))
    (by simp) fun z hz => by
      obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.1 (mem_of_mem_erase hz)
      obtain ⟨hs, ht⟩ := mem_product.1 hst
      refine ⟨((1 : G) : G ⧸ D), pt a b c D 1 s, nbI.2 (nb_pt H xa xb xc E 1 s), nbI.2 (nb_symm H (nb_pt H xa xb xc E 1 0)),
        nbI.2 (mS.1 hs).2, nbI.2 (nb_symm H (nb_pt H xa xb xc E 1 _)), nbI.2 (nb_symm H ?_)⟩
      have := nb_shift' H xa xb xc E s (mS.1 ht).2
      rwa [add_zero] at this
  have hw := pred_card_le_card_erase (s := W) (a := pt a b c D 1 0)
  set w := (W.erase (pt a b c D 1 0)).card with hwd
  have hmany := sgn_many (S.image σ) (by rw [hσ]; exact h5)
  rw [hσ] at hmany
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hm
  rw [hx] at hnum
  rcases hmany with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 10 ≤ w by omega)
    rw [h1, hy] at hnum; nlinarith
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 11 ≤ w by omega)
    rw [h1, hy] at hnum; nlinarith
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 16 ≤ w by omega)
    rw [h1, hy] at hnum; nlinarith
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 17 ≤ w by omega)
    rw [h1, hy] at hnum; nlinarith

end ReflEvenCubic
