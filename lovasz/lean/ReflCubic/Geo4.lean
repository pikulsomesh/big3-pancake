import ReflCubic.Main
import ReflFine.Points

/-! Positions around a point, for `D ∩ aDa = {1, r}`. A point in a band at `P_0` and in one at `P_1`: if its two partners
have a common hexagon, the three points are on a hexagon, provided that two points on a common hexagon have at most four
common neighbours. -/

namespace ReflCubic

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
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

/-- the neighbour number `e` of the point of `y` -/
def pt (a b c : G) (D : Subgroup G) (y : G) (e : ℤ) : G ⧸ D := ((y * (c * b) ^ e * a : G) : G ⧸ D)

section
variable [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H xa xb xc E

lemma pt_add (y : G) (l e : ℤ) : pt a b c D (y * (c * b) ^ l) e = pt a b c D y (l + e) := by
  rw [pt, pt, zpow_add, mul_assoc y]

lemma pt_inj {y : G} {e f : ℤ} (h : pt a b c D y e = pt a b c D y f) : (c * b) ^ e = (c * b) ^ f := by
  have h1 := QuotientGroup.eq.1 h
  have h2 : (c * b) ^ (f - e) = 1 := E.rot H xa xb xc _ (by
    convert h1 using 1
    rw [zpow_sub, mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, (Commute.zpow_zpow_self (c * b) f (-e)).eq.symm
      |> fun h => show (c * b) ^ f * ((c * b) ^ e)⁻¹ = ((c * b) ^ e)⁻¹ * (c * b) ^ f by rw [← zpow_neg]; exact h.symm]
    group)
  rw [zpow_sub, mul_inv_eq_one] at h2
  exact h2.symm

lemma pt_congr {y : G} {e f : ℤ} (h : (c * b) ^ e = (c * b) ^ f) : pt a b c D y e = pt a b c D y f := by rw [pt, pt, h]

lemma pt_b (y : G) : ((y * b * a : G) : G ⧸ D) = pt a b c D y (-n) := by
  have hb : b = (c * b) ^ (-(n : ℤ)) * r := by
    rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [pt]
  have : y * b * a = y * (c * b) ^ (-(n : ℤ)) * a * r := by
    conv_lhs => rw [hb]
    simp only [mul_assoc]; rw [E.com]
  rw [this]; exact QuotientGroup.mk_mul_of_mem _ E.mem

/-- The same point, seen from the other end of an edge. -/
lemma pt_flip {u : G} {e : ℤ} (h : Nb a D ((u * a : G) : G ⧸ D) (pt a b c D u e)) :
    pt a b c D (u * a * r) (-e) = pt a b c D u e := by
  have h1 := E.tri H xa xb xc h
  have hx : a * r * (a * r) = 1 := by
    rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]
  have gen : ∀ ρ S : G, ρ * ρ = 1 → ρ * S * ρ = S⁻¹ * ρ * S⁻¹ → ρ * S⁻¹ * ρ = S * ρ * S := by
    intro ρ S h1 h2
    have ir : ρ⁻¹ = ρ := inv_eq_of_mul_eq_one_left h1
    have h3 := congrArg (·⁻¹) h2
    simpa [mul_inv_rev, ir, mul_assoc] using h3
  have h2 := gen _ _ hx (by rw [← zpow_neg]; exact h1)
  rw [← zpow_neg] at h2
  have e1 : u * a * r * (c * b) ^ (-e) * a = u * (c * b) ^ e * a * (r * (c * b) ^ e * r) := by
    calc u * a * r * (c * b) ^ (-e) * a = u * (a * r * (c * b) ^ (-e) * (a * r)) * r := by
          simp only [mul_assoc]; rw [E.sq, mul_one]
      _ = u * ((c * b) ^ e * (a * r) * (c * b) ^ e) * r := by rw [h2]
      _ = _ := by simp only [mul_assoc]
  rw [pt, pt, e1]
  exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (D.mul_mem E.mem (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)) E.mem)

lemma pt_same {y y' : G} (h : (y : G ⧸ D) = y') (h1 : χ y = 1) (h2 : χ y' = 1) : ∃ l : ℤ, y' = y * (c * b) ^ l := by
  obtain ⟨z, hz | hz⟩ := E.form H (QuotientGroup.eq.1 h)
  · exact ⟨z, by rw [← hz, mul_inv_cancel_left]⟩
  · have := congrArg χ hz
    rw [map_mul, map_inv, h1, h2, map_mul, map_zpow, map_mul, xb, xc, E.sg] at this
    simp at this

lemma pt_zero (y : G) : pt a b c D y 0 = (y * a : G) := by rw [pt, zpow_zero, mul_one]

lemma nbF (x : G) : ((x * a * b : G) : G ⧸ D) = (x * a : G) ∧ pt a b c D (x * a * b) (-n) = x ∧
    pt a b c D (x * a * b) 0 = (x * b * a : G) := by
  refine ⟨H.pb _, ?_, ?_⟩
  · rw [← pt_b H xa xb xc E, H.bb, H.aa]
  · rw [pt_zero H xa xb xc E, H.aba]; exact H.pb _

lemma nbT (x : G) : pt a b c D (x * b * a) 0 = x ∧ pt a b c D (x * b * a) (-n) = (x * a : G) := by
  refine ⟨by rw [pt_zero H xa xb xc E, H.aa]; exact H.pb _, ?_⟩
  rw [← pt_b H xa xb xc E]
  have : x * b * a * b * a = x * a * b := by rw [← H.aba, H.aa]
  rw [this]; exact H.pb _

lemma nb_pt (y : G) (e : ℤ) : Nb a D (y : G ⧸ D) (pt a b c D y e) :=
  ⟨y * (c * b) ^ e, QuotientGroup.mk_mul_of_mem _ (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _), rfl⟩

lemma nb_shift' {y : G} {e f : ℤ} (l : ℤ) (h : Nb a D (pt a b c D y e) (pt a b c D y f)) :
    Nb a D (pt a b c D y (l + e)) (pt a b c D y (l + f)) := by
  have := nb_mul (a := a) (D := D) (y * (c * b) ^ l * y⁻¹) h
  have e1 : ∀ z : ℤ, y * (c * b) ^ l * y⁻¹ * (y * (c * b) ^ z * a) = y * (c * b) ^ (l + z) * a := fun z => by
    rw [zpow_add]; group
  rwa [e1, e1] at this

lemma nb_n (y : G) : Nb a D (pt a b c D y 0) (pt a b c D y n) := by
  have h1 : pt a b c D y 0 = ((y * (c * b) ^ (n : ℤ) * b * a : G) : G ⧸ D) := by
    rw [pt_b H xa xb xc E, pt_add H xa xb xc E, add_neg_cancel]
  refine ⟨y * (c * b) ^ (n : ℤ) * b * a * b, by rw [h1]; exact H.pb _, ?_⟩
  rw [← H.aba, H.aa]; exact H.pb _

lemma zp {x y : ℤ} : (c * b) ^ x = (c * b) ^ y ↔ (orderOf (c * b) : ℤ) ∣ x - y := by
  rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, mul_inv_eq_one]

omit H xa xb xc E in
lemma small0 {m z : ℤ} (h : m ∣ z) (h1 : -m < z) (h2 : z < m) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h1, h2⟩)

variable (R : Ring a b c D χ g i neg)
include R

/-- The other point of the curve, as a neighbour. -/
lemma pole : ∃ p : ℤ, (∀ k, pt a b c D (g k) p = g (k + 1)) ∧ ((¬ neg 0 ∧ p = 0 ∧
    (orderOf (c * b) : ℤ) ∣ (i 0 + 1 : ℤ) - n) ∨ (neg 0 ∧ p = -n ∧ (orderOf (c * b) : ℤ) ∣ (i 0 + 1 : ℤ) + n)) := by
  have sn1 : neg 1 ↔ neg 0 := by have := R.sn 0; rwa [zero_add] at this
  have alln : ∀ k, neg k ↔ neg 0 := fun k => by rcases t2 0 k with rfl | rfl; exacts [Iff.rfl, sn1]
  by_cases h : neg 0
  · have h1 : ∀ k, pt a b c D (g k) (-n) = g (k + 1) := fun k => by
      rw [← (prev_n H R ((alln k).2 h)).1, ← pt_b H xa xb xc E, pow_zero, mul_one]; rfl
    refine ⟨-n, h1, Or.inr ⟨h, rfl, ?_⟩⟩
    have h2 : pt a b c D (g 0) ((i 0 + 1 : ℕ) : ℤ) = g (0 + 1) := by rw [pt, zpow_natCast]; exact next_n H R h
    have h3 := (zp H xa xb xc E).1 (pt_inj H xa xb xc E (h2.trans (h1 0).symm))
    push_cast at h3; simpa using h3
  · have h1 : ∀ k, pt a b c D (g k) 0 = g (k + 1) := fun k => by
      rw [← prev_p H R (fun h' => h ((alln k).1 h')), pow_zero, mul_one, pt_zero H xa xb xc E]; rfl
    refine ⟨0, h1, Or.inl ⟨h, rfl, ?_⟩⟩
    have h2 : pt a b c D (g 0) ((i 0 + 1 : ℕ) - n) = g (0 + 1) := by
      rw [sub_eq_add_neg, ← pt_add H xa xb xc E, ← pt_b H xa xb xc E, zpow_natCast]; exact next_p H R h
    have h3 := (zp H xa xb xc E).1 (pt_inj H xa xb xc E (h2.trans (h1 0).symm))
    push_cast at h3; simpa using h3

/-- The number of a common neighbour, seen from the two points of the curve. -/
lemma two_frames {p : ℤ} (hp : ∀ k, pt a b c D (g k) p = g (k + 1)) {k : ZMod 2} {f : ℤ}
    (h : Nb a D (g (k + 1) : G ⧸ D) (pt a b c D (g k) f)) :
    pt a b c D (g k) f = pt a b c D (g (k + 1)) (2 * p - f) := by
  set u := g k * (c * b) ^ p with hu
  have h1 : ((u * a : G) : G ⧸ D) = g (k + 1) := hp k
  have h2 : pt a b c D (g k) f = pt a b c D u (f - p) := by rw [hu, pt_add H xa xb xc E]; congr 1; ring
  rw [h2] at h ⊢
  rw [← h1] at h
  have h3 := pt_flip H xa xb xc E h
  have xu : χ u = 1 := by rw [hu, map_mul, R.sign, map_zpow, map_mul, xb, xc]; simp
  obtain ⟨l, hl⟩ := pt_same H xa xb xc E (y := g (k + 1)) (y' := u * a * r)
    (by rw [← h1]; exact (QuotientGroup.mk_mul_of_mem _ E.mem).symm) (R.sign _)
    (by rw [map_mul, map_mul, xu, xa, E.sg]; decide)
  have h4 : pt a b c D (g (k + 1)) l = pt a b c D (g (k + 1)) p := by
    rw [hp, (u1 k).2, pt, ← hl]
    have : u * a * r * a = u * r := by rw [mul_assoc (u * a), ← E.com, ← mul_assoc, H.aa]
    rw [this, QuotientGroup.mk_mul_of_mem _ E.mem, hu]
    exact QuotientGroup.mk_mul_of_mem _ (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)
  have h5 := (zp H xa xb xc E).1 (pt_inj H xa xb xc E h4)
  rw [← h3, hl, pt_add H xa xb xc E]
  refine pt_congr H xa xb xc E ((zp H xa xb xc E).2 ?_)
  convert h5 using 1; ring

/-- The two bands at a common point lie on different sides. -/
lemma opp {k : ZMod 2} {j j' : ℕ} {t t' : Bool} (h0 : 0 < j) (hj : j ≤ i k) (h0' : 0 < j') (hj' : j' ≤ i (k + 1))
    (h : ((nb a b (g k * (c * b) ^ j) t : G) : G ⧸ D) = (nb a b (g (k + 1) * (c * b) ^ j') t' : G)) : t' = !t := by
  obtain ⟨p, hp, hc⟩ := pole H xa xb xc E R
  have w := R.wide k
  have w0 := R.wide 0
  have ik : i k = i 0 := by rcases t2 0 k with rfl | rfl; exacts [rfl, R.si 0]
  have ik' : i (k + 1) = i 0 := (R.si k).trans ik
  have hF : ∀ k (j : ℕ), ((nb a b (g k * (c * b) ^ j) false : G) : G ⧸ D) = pt a b c D (g k) j := fun k j => by
    rw [pt, zpow_natCast]; rfl
  have hT : ∀ k (j : ℕ), ((nb a b (g k * (c * b) ^ j) true : G) : G ⧸ D) = pt a b c D (g k) (j - n) := fun k j => by
    rw [sub_eq_add_neg, ← pt_add H xa xb xc E, ← pt_b H xa xb xc E, zpow_natCast]; rfl
  have hn : Nb a D (g (k + 1) : G ⧸ D) (nb a b (g k * (c * b) ^ j) t : G) := by
    rw [h]
    exact BK.nbr H xb xc E R ⟨j', t', h0', hj', rfl, rfl⟩
  have key : ∀ f f' : ℤ, ((nb a b (g k * (c * b) ^ j) t : G) : G ⧸ D) = pt a b c D (g k) f →
      ((nb a b (g (k + 1) * (c * b) ^ j') t' : G) : G ⧸ D) = pt a b c D (g (k + 1)) f' →
      (orderOf (c * b) : ℤ) ∣ f + f' - 2 * p := by
    intro f f' e1 e2
    rw [e1] at hn
    have h1 := two_frames H xa xb xc E R hp hn
    rw [← e1, h, e2] at h1
    have := (zp H xa xb xc E).1 (pt_inj H xa xb xc E h1)
    convert this using 1; ring
  cases t <;> cases t'
  · exfalso
    have h1 := key _ _ (hF _ _) (hF _ _)
    rcases hc with ⟨-, rfl, h2⟩ | ⟨-, rfl, h2⟩
    · have := small0 h1 (by omega) (by omega); omega
    · have h3 := dvd_sub h1 (h2.mul_left 2)
      have := small0 h3 (by omega) (by omega); omega
  · rfl
  · rfl
  · exfalso
    have h1 := key _ _ (hT _ _) (hT _ _)
    rcases hc with ⟨-, rfl, h2⟩ | ⟨-, rfl, h2⟩
    · have h3 := dvd_sub h1 (h2.mul_left 2)
      have := small0 h3 (by omega) (by omega); omega
    · have := small0 h1 (by omega) (by omega); omega

/-- **Three points of a bag**, the first in both bands. -/
lemma triple_hx [Fintype G] (hL : ColCommon a D 4) (ho : Odd (orderOf (c * b))) {k : ZMod 2} {j j' : ℕ} (h0 : 0 < j)
    (hj : j ≤ i k) (h0' : 0 < j') (hj' : j' ≤ i (k + 1)) {s q q' : G ⧸ D}
    (hs : s = (nb a b (g k * (c * b) ^ j) false : G)) (hq : q = (nb a b (g k * (c * b) ^ j) true : G))
    (hs' : s = (nb a b (g (k + 1) * (c * b) ^ j') true : G)) (hq' : q' = (nb a b (g (k + 1) * (c * b) ^ j') false : G))
    (h : Nb a D q q') : ∃ t, trh a b D t = {s, q, q'} := by
  obtain ⟨p, hp, hc⟩ := pole H xa xb xc E R
  have w0 := R.wide 0
  have ik : i k = i 0 := by rcases t2 0 k with rfl | rfl; exacts [rfl, R.si 0]
  have odd2 : ∀ z : ℤ, (orderOf (c * b) : ℤ) ∣ 2 * z → (orderOf (c * b) : ℤ) ∣ z := fun z h => by
    refine IsCoprime.dvd_of_dvd_mul_left ?_ h
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Nat.isCoprime_iff_coprime]
    exact Nat.coprime_two_right.2 ho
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
    have h5 : ({pt a b c D y n, pt a b c D y (-n), pt a b c D y e, pt a b c D y (-e), pt a b c D y (l - n)} :
        Finset (G ⧸ D)).card = 5 := by
      have c1 := hne n (-n) fun h => nn (odd2 _ (by convert h using 1; ring))
      have c2 := hne n e fun h => en.1 (by rw [← dvd_neg]; convert h using 1; ring)
      have c3 := hne n (-e) fun h => en.2 (by convert h using 1; ring)
      have c4 := hne n (l - n) fun h => hno (by rw [← dvd_neg]; convert h using 1; ring)
      have c5 := hne (-n) e fun h => en.2 (by rw [← dvd_neg]; convert h using 1; ring)
      have c6 := hne (-n) (-e) fun h => en.1 (by convert h using 1; ring)
      have c7 := hne (-n) (l - n) fun h => en.1 (by
        rw [← dvd_neg]; have := dvd_add h hle; convert this using 1; ring)
      have c8 := hne e (-e) fun h => e0 (odd2 _ (by convert h using 1; ring))
      have c9 := hne e (l - n) fun h => nn (odd2 _ (by have := dvd_add h hle; convert this using 1; ring))
      have c10 := hne (-e) (l - n) fun h => en.1 (odd2 _ (by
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
  refine ⟨hx a b (y * (c * b) ^ (n : ℤ)), ?_⟩
  rw [trh_hx H, tri, pt_b H xa xb xc E, pt_add H xa xb xc E, add_neg_cancel, ← hq0,
    QuotientGroup.mk_mul_of_mem _ (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _), hys]
  have : ((y * (c * b) ^ (n : ℤ) * a : G) : G ⧸ D) = q' := by
    rw [hq1]; exact (pt_congr H xa xb xc E ((zp H xa xb xc E).2 hfin)).symm
  rw [this]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

end

end ReflCubic
