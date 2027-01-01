import ReflCubic.Geo4
import ReflShift.Main

/-! Three points of a bag, as in `ReflCubic.Geo4`, for `|bc|` even or odd, if half of `|bc|` is not a period of the solutions. Also: the
number of points is at least `3|bc| - 3L`, if two points on a common hexagon have at most `L` common neighbours. -/

namespace ReflEvenCubic

set_option linter.unusedSectionVars false

open ReflCubic
open HardCase hiding pt
open OddOrders hiding pt
open PathTheorem CoreLoop ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ReflMap (nb_symm)
open ReflJoin (nb_mul)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}


section
variable [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H xa xb xc E

/-- A neighbour gives a solution. -/
lemma sol_nb {y : G} {e : ℤ} (h : Nb a D (pt a b c D y 0) (pt a b c D y e)) : ReflDense.Sol (c * b) (a * r) e := by
  rw [pt_zero H xa xb xc E] at h
  exact E.tri H xa xb xc h

/-- Two solutions that differ by half of `|bc|` are not possible. -/
lemma half_eq {y : G} {e : ℤ} (hper : Even (orderOf (c * b)) → ¬ ReflShift.Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ))
    (h : Nb a D (pt a b c D y 0) (pt a b c D y e)) (h2 : (orderOf (c * b) : ℤ) ∣ 2 * (e - n)) :
    (orderOf (c * b) : ℤ) ∣ e - n := by
  rcases Nat.even_or_odd (orderOf (c * b)) with he | ho
  swap
  · refine IsCoprime.dvd_of_dvd_mul_left ?_ h2
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Nat.isCoprime_iff_coprime]
    exact Nat.coprime_two_right.2 ho
  have hp := hper he
  obtain ⟨M, hM⟩ := he
  have e1 : orderOf (c * b) / 2 = M := by omega
  rw [e1] at hp
  obtain ⟨t, ht⟩ := h2
  rw [hM] at ht ⊢
  push_cast at ht ⊢
  have ht' : e - n = M * t := by linarith
  rcases Int.even_or_odd' t with ⟨u, rfl | rfl⟩
  · exact ⟨u, by rw [ht']; ring⟩
  refine absurd ?_ hp
  have pm : (c * b) ^ ((M : ℤ) + M) = 1 := by
    have := pow_orderOf_eq_one (c * b)
    rw [hM] at this; exact_mod_cast this
  have s0 := sol_nb H xa xb xc E (nb_n H xa xb xc E y)
  have s1 := sol_nb H xa xb xc E h
  have per : ∀ z u : ℤ, (c * b) ^ (z + (M + M) * u) = (c * b) ^ z := fun z u => by
    rw [zpow_add, zpow_mul, pm, one_zpow, mul_one]
  refine ReflShift.per_of_three (E.xx H) s0 (g := M) ?_ ?_
  · have e2 : e = n + M + (M + M) * u := by linear_combination ht'
    unfold ReflDense.Sol at s1 ⊢
    rwa [e2, per, show -((n : ℤ) + M + (M + M) * u) = -(n + M) + (M + M) * (-u) by ring, per] at s1
  · have := per n 1
    have h3 := per (-n) (-1)
    unfold ReflDense.Sol at s0 ⊢
    rw [show (n : ℤ) + 2 * M = n + (M + M) * 1 by ring, this,
      show -((n : ℤ) + (M + M) * 1) = -n + (M + M) * (-1) by ring, h3]
    exact s0

variable (R : Ring a b c D χ g i neg)
include R

/-- **Three points of a bag**, the first in both bands. -/
lemma triple_hx' [Fintype G] (hL : ColCommon a D 4) (h15 : 15 ≤ orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b)))
    (hper : Even (orderOf (c * b)) → ¬ ReflShift.Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ)) {k : ZMod 2} {j j' : ℕ} (h0 : 0 < j)
    (hj : j ≤ i k) (h0' : 0 < j') (hj' : j' ≤ i (k + 1)) {s q q' : G ⧸ D}
    (hs : s = (nb a b (g k * (c * b) ^ j) false : G)) (hq : q = (nb a b (g k * (c * b) ^ j) true : G))
    (hs' : s = (nb a b (g (k + 1) * (c * b) ^ j') true : G)) (hq' : q' = (nb a b (g (k + 1) * (c * b) ^ j') false : G))
    (h : Nb a D q q') : ∃ t, trh a b D t = {s, q, q'} := by
  obtain ⟨p, hp, hc⟩ := pole H xa xb xc E R
  have w0 := R.wide 0
  have ik : i k = i 0 := by rcases t2 0 k with rfl | rfl; exacts [rfl, R.si 0]
  have cop : ∀ q : ℤ, 0 < q → q < 15 → ¬ (orderOf (c * b) : ℤ) ∣ q * n := fun q h0 h1 h => by
    have h3 : (orderOf (c * b) : ℤ) ∣ q := (Nat.isCoprime_iff_coprime.2 hn).symm.dvd_of_dvd_mul_right h
    have := Int.le_of_dvd h0 h3
    omega
  have hnm := E.nm
  have hn0 := E.n0
  have nn : ¬ (orderOf (c * b) : ℤ) ∣ n := fun h => by
    have := small0 h (by omega) (by omega); omega
  set x := g k * (c * b) ^ j with hxd
  set x' := g (k + 1) * (c * b) ^ j' with hx'
  have xx : χ x = 1 := by rw [hxd, chi_pow xb xc, R.sign]
  have xx' : χ x' = 1 := by rw [hx', chi_pow xb xc, R.sign]
  have px : (x : G ⧸ D) = g k := p_pow H _ _
  have px' : (x' : G ⧸ D) = g (k + 1) := p_pow H _ _
  set y := x * a * b with hy
  obtain ⟨a1, a2, a3⟩ := nbF H xa xb xc E x
  obtain ⟨b1, b2⟩ := nbT H xa xb xc E x'
  rw [← hy] at a1 a2 a3
  have hys : (y : G ⧸ D) = s := by rw [a1, hs]; rfl
  have xy : χ y = 1 := by rw [hy, map_mul, map_mul, xx, xa, xb]; decide
  have hq0 : q = pt a b c D y 0 := by rw [a3, hq]; rfl
  obtain ⟨l, hl⟩ := pt_same H xa xb xc E (y := y) (y' := x' * b * a) (by rw [hys, hs']; rfl) xy
    (by rw [map_mul, map_mul, xx', xa, xb]; decide)
  rw [hl, pt_add H xa xb xc E, px', add_zero] at b1
  rw [hl, pt_add H xa xb xc E] at b2
  have hq1 : q' = pt a b c D y (l - n) := by rw [sub_eq_add_neg, b2, hq']; rfl
  -- the other point of the curve, seen from `s`
  have hP : (g (k + 1) : G ⧸ D) = pt a b c D x (p - j) := by
    rw [← hp, hxd, ← zpow_natCast, pt_add H xa xb xc E]; congr 1; ring
  have hsn : Nb a D ((x * a : G) : G ⧸ D) (pt a b c D x (p - j)) := by
    rw [← hP]
    refine nb_symm H ?_
    have : ((x * a : G) : G ⧸ D) = (nb a b x' true : G) := by rw [← hs', hs]; rfl
    rw [this]
    exact BK.nbr H xb xc E R ⟨j', true, h0', hj', rfl, rfl⟩
  have h1 := pt_flip H xa xb xc E hsn
  rw [← hP] at h1
  obtain ⟨t, ht⟩ := pt_same H xa xb xc E (y := y) (y' := x * a * r)
    (by rw [a1]; exact (QuotientGroup.mk_mul_of_mem _ E.mem).symm) xy (by rw [map_mul, map_mul, xx, xa, E.sg]; decide)
  have h2 : pt a b c D y t = pt a b c D y (-n) := by
    rw [a2, pt, ← ht]
    have : x * a * r * a = x * r := by rw [mul_assoc (x * a), ← E.com, ← mul_assoc, H.aa]
    rw [this]; exact QuotientGroup.mk_mul_of_mem _ E.mem
  have h3 := (zp H xa xb xc E).1 (pt_inj H xa xb xc E h2)
  rw [ht, pt_add H xa xb xc E, ← b1] at h1
  have h4 := (zp H xa xb xc E).1 (pt_inj H xa xb xc E h1)
  set e : ℤ := j - p with he
  have hle : (orderOf (c * b) : ℤ) ∣ l - (e - n) := by
    have := dvd_sub h3 h4
    convert this using 1; rw [he]; ring
  -- `s`, `P_k`, `P_{k+1}` are not on a hexagon
  have en : ¬ (orderOf (c * b) : ℤ) ∣ e - n ∧ ¬ (orderOf (c * b) : ℤ) ∣ e + n := by
    rcases hc with ⟨-, rfl, h5⟩ | ⟨-, rfl, h5⟩
    · refine ⟨fun h6 => ?_, fun h6 => ?_⟩
      · have := small0 (dvd_sub h6 h5) (by omega) (by omega); omega
      · have := small0 (dvd_add h6 h5) (by omega) (by omega); omega
    · refine ⟨fun h6 => ?_, fun h6 => ?_⟩
      · have := small0 h6 (by omega) (by omega); omega
      · have := small0 (dvd_sub h6 (h5.mul_left 2)) (by omega) (by omega); omega
  have e0 : ¬ (orderOf (c * b) : ℤ) ∣ e := fun h5 => by
    have h6 : pt a b c D y l = pt a b c D y (-n) := pt_congr H xa xb xc E ((zp H xa xb xc E).2 (by
      have := dvd_add hle h5; convert this using 1; ring))
    rw [b1, a2, px] at h6
    exact (u1 k).1 (R.inj _ _ h6)
  -- the neighbours of `q` among those of `s`
  have sy : ∀ z, Nb a D (pt a b c D y 0) (pt a b c D y z) → Nb a D (pt a b c D y 0) (pt a b c D y (-z)) := fun z h => by
    have := nb_shift' H xa xb xc E (-z) h
    rw [add_zero, neg_add_cancel] at this
    exact nb_symm H this
  have s1 := nb_n H xa xb xc E y
  have s3 : Nb a D (pt a b c D y 0) (pt a b c D y e) := by
    have h5 : Nb a D (pt a b c D y (-n)) (pt a b c D y l) := by
      rw [b1, a2, px]
      refine nb_symm H ?_
      have := BK.nbr H xb xc E R (k := k) (p := s) ⟨j, false, h0, hj, hs, rfl⟩
      rw [← hp k]; exact nb_symm H (nb_pt H xa xb xc E _ _)
    have h6 := nb_shift' H xa xb xc E n h5
    rw [add_neg_cancel] at h6
    rwa [pt_congr H xa xb xc E ((zp H xa xb xc E).2 (by convert hle using 1; ring) :
      (c * b) ^ ((n : ℤ) + l) = (c * b) ^ e)] at h6
  have s5 : Nb a D (pt a b c D y 0) (pt a b c D y (l - n)) := by rw [← hq0, ← hq1]; exact h
  have hfin : (orderOf (c * b) : ℤ) ∣ l - n - n := by
    by_contra hno
    have hne : ∀ z w : ℤ, ¬ (orderOf (c * b) : ℤ) ∣ z - w → pt a b c D y z ≠ pt a b c D y w := fun z w h h' =>
      h ((zp H xa xb xc E).1 (pt_inj H xa xb xc E h'))
    by_cases hee : (orderOf (c * b) : ℤ) ∣ 2 * e
    swap
    · have h5 : ({pt a b c D y n, pt a b c D y (-n), pt a b c D y e, pt a b c D y (-e), pt a b c D y (l - n)} :
          Finset (G ⧸ D)).card = 5 := by
        have c1 := hne n (-n) fun h => cop 2 (by norm_num) (by norm_num) (by convert h using 1; ring)
        have c2 := hne n e fun h => en.1 (by rw [← dvd_neg]; convert h using 1; ring)
        have c3 := hne n (-e) fun h => en.2 (by convert h using 1; ring)
        have c4 := hne n (l - n) fun h => hno (by rw [← dvd_neg]; convert h using 1; ring)
        have c5 := hne (-n) e fun h => en.2 (by rw [← dvd_neg]; convert h using 1; ring)
        have c6 := hne (-n) (-e) fun h => en.1 (by convert h using 1; ring)
        have c7 := hne (-n) (l - n) fun h => en.1 (by
          rw [← dvd_neg]; have := dvd_add h hle; convert this using 1; ring)
        have c8 := hne e (-e) fun h => hee (by convert h using 1; ring)
        have c9 := hne e (l - n) fun h => cop 2 (by norm_num) (by norm_num) (by have := dvd_add h hle; convert this using 1; ring)
        have c10 := hne (-e) (l - n) fun h => en.1 (half_eq H xa xb xc E hper s3 (by
          rw [← dvd_neg]; have := dvd_add h hle; convert this using 1; ring))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair c10]
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exacts [⟨c8, c9⟩, ⟨c5, c6, c7⟩, ⟨c1, c2, c3, c4⟩]
      have h6 := hL (y : G ⧸ D) (pt a b c D y 0) (nb_pt H xa xb xc E y 0)
      have h7 : (({pt a b c D y n, pt a b c D y (-n), pt a b c D y e, pt a b c D y (-e), pt a b c D y (l - n)} :
          Finset (G ⧸ D)) : Set (G ⧸ D)) ⊆ {r | Nb a D (y : G ⧸ D) r ∧ Nb a D (pt a b c D y 0) r} := by
        intro z hz
        rw [Finset.mem_coe] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        exacts [⟨nb_pt H xa xb xc E _ _, s1⟩, ⟨nb_pt H xa xb xc E _ _, sy _ s1⟩, ⟨nb_pt H xa xb xc E _ _, s3⟩,
          ⟨nb_pt H xa xb xc E _ _, sy _ s3⟩, ⟨nb_pt H xa xb xc E _ _, s5⟩]
      have h8 := Set.ncard_le_ncard h7 (Set.toFinite _)
      rw [Set.ncard_coe_finset, h5] at h8
      omega
    · have h5 : ({pt a b c D y n, pt a b c D y (-n), pt a b c D y e, pt a b c D y (-(l - n)), pt a b c D y (l - n)} :
          Finset (G ⧸ D)).card = 5 := by
        have c1 := hne (n) (-n) fun h => cop 2 (by norm_num) (by norm_num) (by convert h using 1; ring)
        have c2 := hne (n) (e) fun h => cop 2 (by norm_num) (by norm_num) (by have := dvd_add (h.mul_left 2) hee; convert this using 1; ring)
        have c3 := hne (n) (-(l - n)) fun h => cop 2 (by norm_num) (by norm_num) (by
          have := dvd_sub ((dvd_sub h hle).mul_left 2) hee; rw [← dvd_neg]; convert this using 1; ring)
        have c4 := hne (n) (l - n) fun h => hno (by rw [← dvd_neg]; convert h using 1; ring)
        have c5 := hne (-n) (e) fun h => cop 2 (by norm_num) (by norm_num) (by
          have := dvd_add (h.mul_left 2) hee; rw [← dvd_neg]; convert this using 1; ring)
        have c6 := hne (-n) (-(l - n)) fun h => hno (by convert h using 1; ring)
        have c7 := hne (-n) (l - n) fun h => cop 2 (by norm_num) (by norm_num) (by
          have := dvd_add ((dvd_add h hle).mul_left 2) hee; convert this using 1; ring)
        have c8 := hne (e) (-(l - n)) fun h => cop 4 (by norm_num) (by norm_num) (by
          have := dvd_sub ((dvd_sub h hle).mul_left 2) (hee.mul_left 2); rw [← dvd_neg]; convert this using 1; ring)
        have c9 := hne (e) (l - n) fun h => cop 2 (by norm_num) (by norm_num) (by have := dvd_add h hle; convert this using 1; ring)
        have c10 := hne (-(l - n)) (l - n) fun h => cop 4 (by norm_num) (by norm_num) (by
          have := dvd_add (dvd_add h (hle.mul_left 2)) hee; convert this using 1; ring)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair c10]
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exacts [⟨c8, c9⟩, ⟨c5, c6, c7⟩, ⟨c1, c2, c3, c4⟩]
      have h6 := hL (y : G ⧸ D) (pt a b c D y 0) (nb_pt H xa xb xc E y 0)
      have h7 : (({pt a b c D y n, pt a b c D y (-n), pt a b c D y e, pt a b c D y (-(l - n)), pt a b c D y (l - n)} :
          Finset (G ⧸ D)) : Set (G ⧸ D)) ⊆ {r | Nb a D (y : G ⧸ D) r ∧ Nb a D (pt a b c D y 0) r} := by
        intro z hz
        rw [Finset.mem_coe] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        exacts [⟨nb_pt H xa xb xc E _ _, s1⟩, ⟨nb_pt H xa xb xc E _ _, sy _ s1⟩, ⟨nb_pt H xa xb xc E _ _, s3⟩,
          ⟨nb_pt H xa xb xc E _ _, sy _ s5⟩, ⟨nb_pt H xa xb xc E _ _, s5⟩]
      have h8 := Set.ncard_le_ncard h7 (Set.toFinite _)
      rw [Set.ncard_coe_finset, h5] at h8
      omega
  refine ⟨hx a b (y * (c * b) ^ (n : ℤ)), ?_⟩
  rw [trh_hx H, tri, pt_b H xa xb xc E, pt_add H xa xb xc E, add_neg_cancel, ← hq0,
    QuotientGroup.mk_mul_of_mem _ (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _), hys]
  have : ((y * (c * b) ^ (n : ℤ) * a : G) : G ⧸ D) = q' := by
    rw [hq1]; exact (pt_congr H xa xb xc E ((zp H xa xb xc E).2 hfin)).symm
  rw [this]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end

section
variable [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H xa xb xc E

/-- There are more points than `|bc|`. -/
lemma card_lt : orderOf (c * b) < Nat.card (G ⧸ D) := by
  have h1 : insert ((1 : G) : G ⧸ D) ((Finset.range (orderOf (c * b))).image fun j : ℕ => pt a b c D 1 (j : ℤ)) ⊆
      Finset.univ := Finset.subset_univ _
  have h2 := Finset.card_le_card h1
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range, Finset.card_univ] at h2
  · rw [Nat.card_eq_fintype_card]; omega
  · intro j hj l hl h
    have := pt_inj H xa xb xc E h
    rw [zpow_natCast, zpow_natCast] at this
    exact pow_injOn_Iio_orderOf (Finset.mem_range.1 (Finset.mem_coe.1 hj)) (Finset.mem_range.1 (Finset.mem_coe.1 hl)) this
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    obtain ⟨y, h3, h4⟩ := nb_pt H xa xb xc E 1 (j : ℤ)
    have h5 := QuotientGroup.eq.1 (h3.trans (hj.symm.trans h4.symm))
    rw [inv_mul_cancel_left] at h5
    exact H.a_notMem h5

/-- **The number of points.** The neighbours of the three points of a hexagon. -/
lemma v_ge3 {L : ℕ} (hL : ColCommon a D L) : 3 * orderOf (c * b) ≤ Nat.card (G ⧸ D) + 3 * L := by
  let N : G ⧸ D → Finset (G ⧸ D) := fun p => Finset.univ.filter fun q => Nb a D p q
  have hN : ∀ y : G, orderOf (c * b) ≤ (N (y : G ⧸ D)).card := fun y => by
    rw [← Finset.card_range (orderOf (c * b)), ← Finset.card_image_of_injOn (s := Finset.range (orderOf (c * b)))
      (f := fun j : ℕ => pt a b c D y (j : ℤ))]
    · refine Finset.card_le_card fun q hq => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, nb_pt H xa xb xc E y _⟩
    · intro j hj l hl h
      have := pt_inj H xa xb xc E h
      rw [zpow_natCast, zpow_natCast] at this
      exact pow_injOn_Iio_orderOf (Finset.mem_range.1 (Finset.mem_coe.1 hj)) (Finset.mem_range.1 (Finset.mem_coe.1 hl)) this
  have hI : ∀ p q, Nb a D p q → (N p ∩ N q).card ≤ L := fun p q h => by
    refine le_trans ?_ (hL p q h)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hs)
    exact ⟨(Finset.mem_filter.1 h3).2, (Finset.mem_filter.1 h4).2⟩
  have h1 := hI _ _ (nb_pt H xa xb xc E 1 0)
  have h2 := hI _ _ (nb_pt H xa xb xc E 1 n)
  have h3 := hI _ _ (nb_n H xa xb xc E 1)
  have n1 := hN 1
  have n2 : orderOf (c * b) ≤ (N (pt a b c D 1 0)).card := hN _
  have n3 : orderOf (c * b) ≤ (N (pt a b c D 1 n)).card := hN _
  have u1 := Finset.card_union_add_card_inter (N ((1 : G) : G ⧸ D)) (N (pt a b c D 1 0))
  have u2 := Finset.card_union_add_card_inter (N ((1 : G) : G ⧸ D) ∪ N (pt a b c D 1 0)) (N (pt a b c D 1 n))
  have u3 : ((N ((1 : G) : G ⧸ D) ∪ N (pt a b c D 1 0)) ∩ N (pt a b c D 1 n)).card ≤ L + L := by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h2 h3)
  have u4 := Finset.card_le_univ ((N ((1 : G) : G ⧸ D) ∪ N (pt a b c D 1 0)) ∪ N (pt a b c D 1 n))
  rw [Nat.card_eq_fintype_card]
  omega

end

end ReflEvenCubic
