import OrderFiveSeven.Lift
import OrderFiveSeven.Both

/-! The two pairs of bad words that lead to the group with 24360 elements (section 8 of `ORDER57.md`): definitions, and the
steps of the proof that do not need a table. The words are the number 2 of `words57` for `a, b, c`, and the number 0 or 4 of
`words75` for `b, a, c`. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase
open OrderFive (HC invRel commW ev_rev Act ss_t cc_t)

/-- a certificate for an element of `⟨b, c⟩` -/
noncomputable def ED.okD (l m : ℕ) (R : List (List ℕ)) (w : List ℕ) (C : ED) : Bool := thm l m C.A R [[1], [2]] w C.n C.S

/-- the element `g` that normalizes `⟨abac⟩` -/
def gW : List ℕ := [1, 2, 0, 2, 0]
/-- the other word -/
def qW (k : ℕ) : List ℕ := swapW (words75.getD k [])
/-- all relations that are used: `g` and `g⁻¹` conjugate powers of `t` to powers of `t` -/
def conR (k : ℕ) : List (List ℕ) :=
  crossR [2] [k] ++ [gW, gW.reverse].flatMap fun h => [OrderFive.tw, words57.getD 2 [], qW k].flatMap fun v => tRel (h ++ (v ++ h.reverse))
/-- the first relation about `g` -/
def gRel (k : ℕ) : List ℕ := bif Nat.beq k 4 then gW ++ (qW k ++ (gW.reverse ++ OrderFive.tw)) else gW ++ (OrderFive.tw ++ (gW.reverse ++ qW k))

/-- the relations of the group -/
def r0 : List ℕ := (List.replicate 3 [0, 2, 1, 2, 1, 2]).flatten
def r1 : List ℕ := (List.replicate 2 [0, 1, 2, 0, 2, 1, 2, 1, 0, 2]).flatten
def r2 : List ℕ := (List.replicate 5 [0, 2, 1, 2]).flatten
def r3 : List ℕ := (List.replicate 2 [0, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2]).flatten
def r4 : List ℕ := (List.replicate 2 [0, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2]).flatten
def rel29 : List (List ℕ) := [r0, r1, r2, r3, r4]

/-- two commuting elements of order 2 -/
def uW : List ℕ := [0, 2, 1, 2, 1, 0, 2, 0, 1, 2]
def vW : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 2]

/-- the certificates for one of the pairs; `L` is a list of the relations, reduced and sorted -/
structure Lead (k : ℕ) : Prop where
  g : ∃ C : ED, C.ok 5 7 (crossR [2] [k]) (gRel k) = true
  rest : ∃ L : List (List ℕ), (L.all fun w => ((conR k).map cycW).contains w) = true ∧
    (∃ C : ED, C.okD 5 7 L r0 = true) ∧ (∃ C : ED, C.ok 5 7 (r0 :: L) r1 = true) ∧ (∃ C : ED, C.ok 5 7 (r0 :: L) r4 = true) ∧
    (∃ C : ED, C.okD 5 7 (r0 :: r1 :: r4 :: L) r2 = true)

section
variable {G : Type u} [Group G] {a b c : G} (O : OkS a b c 5 7) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
include O

lemma okD_spec {C : ED} {R : List (List ℕ)} {w : List ℕ} (h : C.okD 5 7 R w = true) (hR : ∀ v ∈ R, ev a b c v = 1) :
    ev a b c w ∈ Subgroup.closure {b, c} := big_coset O.toOk h hR
lemma ok_spec {C : ED} {R : List (List ℕ)} {w : List ℕ} (h : C.ok 5 7 R w = true) (hR : ∀ v ∈ R, ev a b c v = 1) :
    ev a b c w = 1 := big_elem O.toOk h hR

/-- if `g` conjugates `⟨t⟩` into itself, so does `g⁻¹` -/
lemma act_inv [Finite G] {t g : G} {j : ℤ} (h : Act t g j) : ∃ i, Act t g⁻¹ i := by
  have h2 : ∀ k : ℕ, ∃ j, Act t (g ^ k) j := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp [Act]⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, by rw [pow_succ]; exact hj.mul h⟩
  obtain ⟨j, hj⟩ := h2 (orderOf g - 1)
  refine ⟨j, ?_⟩
  have h3 : g ^ (orderOf g - 1) = g⁻¹ := by
    have h4 := pow_orderOf_eq_one g
    rw [← Nat.sub_add_cancel (orderOf_pos g), pow_succ] at h4
    exact eq_inv_of_mul_eq_one_left h4
  rwa [h3] at hj

omit O in
lemma act_mem {t g : G} {j : ℤ} (h : Act t g j) {x : G} (hx : x ∈ Subgroup.zpowers t) : g * x * g⁻¹ ∈ Subgroup.zpowers t := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [h.pow]; exact Subgroup.zpow_mem_zpowers _ _

lemma conR_ok [Finite G] {k : ℕ} (hk : k = 0 ∨ k = 4) (h : HoldsL words57 a b c [2]) (h' : HoldsL words75 b a c [k])
    (hg : ∃ C : ED, C.ok 5 7 (crossR [2] [k]) (gRel k) = true) : ∀ w ∈ conR k, ev a b c w = 1 := by
  have I := O.I
  have hC := crossR_spec O h h'
  set t := turn a b c with ht
  have hp : ev a b c (words57.getD 2 []) ∈ Subgroup.zpowers t := by
    obtain ⟨n, hn⟩ := h 2 (by simp); rw [hn]; exact Subgroup.zpow_mem_zpowers _ _
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ev a b c (qW k) = t ^ n := by
    obtain ⟨n, hn⟩ := h' k (by simp)
    exact ⟨n, by rw [qW, ev_swapW, hn, turn_swap I O.h3]⟩
  have hq : ev a b c (qW k) ∈ Subgroup.zpowers t := by rw [hn]; exact Subgroup.zpow_mem_zpowers _ _
  have ew : ev a b c OrderFive.tw = t := ev_tw
  obtain ⟨C, hC'⟩ := hg
  have h1 := ok_spec O hC' hC
  set g := ev a b c gW with hgd
  have key : (∃ j, Act t g j) ∧ ∃ i, Act t g⁻¹ i := by
    rcases hk with rfl | rfl
    · have h2 : ev a b c (gW ++ (OrderFive.tw ++ (gW.reverse ++ qW 0))) = 1 := h1
      rw [ev_append, ev_append, ev_append, ev_rev I, ew, hn] at h2
      have h3 : Act t g (-n) := by
        rw [Act, zpow_neg]; refine eq_inv_of_mul_eq_one_left ?_; rw [← h2]; simp only [mul_assoc]; rfl
      exact ⟨⟨_, h3⟩, act_inv O h3⟩
    · have h2 : ev a b c (gW ++ (qW 4 ++ (gW.reverse ++ OrderFive.tw))) = 1 := h1
      rw [ev_append, ev_append, ev_append, ev_rev I, ew, hn] at h2
      exact Act.of_pow (n := n) (by refine eq_inv_of_mul_eq_one_left ?_; rw [← h2]; simp only [mul_assoc]; rfl)
  obtain ⟨⟨j, hj⟩, i, hi⟩ := key
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact hC w hw
  obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨v, hv, hw⟩ := List.mem_flatMap.1 hw
  have hv' : ev a b c v ∈ Subgroup.zpowers t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [by rw [ew]; exact Subgroup.mem_zpowers _, hp, hq]
  refine ev_mem_T I (Q := [y ++ (v ++ y.reverse)]) (fun u hu => ?_) (List.mem_singleton_self _) w hw
  rw [List.mem_singleton.1 hu, ev_append, ev_append, ev_rev I, ← mul_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact act_mem hj hv'
  · rw [ev_rev I]; exact act_mem hi hv'

/-- the relations `r0`, `r1`, `r2`, `r4` hold -/
lemma lead_ok [Finite G] {k : ℕ} (hk : k = 0 ∨ k = 4) (h : HoldsL words57 a b c [2]) (h' : HoldsL words75 b a c [k])
    (hl : Lead k) : ∀ w ∈ [r0, r1, r2, r4], ev a b c w = 1 := by
  have I := O.I
  have hcon := conR_ok O hk h h' hl.g
  obtain ⟨L, hL, ⟨C0, h0⟩, ⟨C1, h1⟩, ⟨C4, h4⟩, C2, h2⟩ := hl.rest
  have hR : ∀ w ∈ L, ev a b c w = 1 := by
    intro w hw
    have := List.all_eq_true.1 hL w hw
    rw [List.contains_iff_mem] at this
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 this
    exact cycW_spec I (hcon v hv)
  have mb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have mc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cons : ∀ {v : List ℕ} {R : List (List ℕ)}, ev a b c v = 1 → (∀ w ∈ R, ev a b c w = 1) → ∀ w ∈ v :: R, ev a b c w = 1 :=
    fun h1 h2 w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ h1) (h2 w)
  have e0 : ev a b c r0 = 1 := by
    have h5 := okD_spec O h0 hR
    rw [r0, ev_rep, ev_cons] at h5 ⊢
    exact ad_pow O (by simp only [ev_cons, ev_nil, let1, let2, mul_one]; exact mul_mem mc (mul_mem mb (mul_mem mc (mul_mem mb mc)))) h5
  have e1 := ok_spec O h1 (cons e0 hR)
  have e4 := ok_spec O h4 (cons e0 hR)
  have e2 : ev a b c r2 = 1 := by
    have h5 := okD_spec O h2 (cons e0 (cons e1 (cons e4 hR)))
    rw [r2, ev_rep, ev_cons] at h5 ⊢
    exact ad_pow O (by simp only [ev_cons, ev_nil, let1, let2, mul_one]; exact mul_mem mc (mul_mem mb mc)) h5
  exact cons e0 (cons e1 (cons e2 (cons e4 (by simp))))

/-- the certificates for the group: a table for the cosets of `⟨t⟩` and a word that runs once through its rows -/
structure Fin29 (T : OrderFive.Data) (H : List ℕ) : Prop where
  ok : T.Ok (base 5 7 ++ rel29) [OrderFive.tw]
  N : T.N = 840
  len : H.length = 840
  lt : (H.all fun g => Nat.blt g 3) = true
  mask : mask T H 0 = 2 ^ T.N - 1
  close : T.follow H 0 = 0
  r3D : ∃ C : ED, C.okD 5 7 [r0, r1, r2, r4] r3 = true
  r3E : ∃ C : ED, C.okD 5 7 [r0, r1, r2, r4] (0 :: (r3 ++ [0])) = true
  t29 : ∃ C : ED, C.okD 5 7 rel29 (List.replicate 29 OrderFive.tw).flatten = true
  val : ∃ C : ED, C.okD 5 7 rel29 (H ++ (List.replicate 11 OrderFive.tw.reverse).flatten) = true
  uu : ∃ C : ED, C.ok 5 7 rel29 (uW ++ uW) = true
  vv : ∃ C : ED, C.ok 5 7 rel29 (vW ++ vW) = true
  uv : ∃ C : ED, C.ok 5 7 rel29 (commW uW vW) = true
  ne : ∃ cs, runL 5 7 rel29 [[uW], [vW], [uW ++ vW.reverse]] cs = true

include X in
/-- A power of 2, 3, 5, 7 and 29 in the number of elements. -/
lemma card_dvd [Finite G] {u v : G} (hu : u * u = 1) (hv : v * v = 1) (huv : u * v * u⁻¹ * v⁻¹ = 1) (u1 : u ≠ 1) (v1 : v ≠ 1)
    (uv1 : u ≠ v) (xu : χ u = 1) (xv : χ v = 1) (ht : orderOf (turn a b c) = 29) : 24360 ∣ Nat.card G := by
  have I := O.I
  have d3 : 3 ∣ Nat.card G := by
    have : orderOf (a * b) = 3 := by
      refine orderOf_eq_prime O.h3 fun h => I.ab ?_
      rw [← mul_left_inj b, h, I.b2]
    rw [← this]; exact orderOf_dvd_natCard _
  have d5 : 5 ∣ Nat.card G := by rw [← O.hl]; exact orderOf_dvd_natCard _
  have d7 : 7 ∣ Nat.card G := by rw [← O.hm]; exact orderOf_dvd_natCard _
  have d29 : 29 ∣ Nat.card G := by rw [← ht]; exact orderOf_dvd_natCard _
  have d8 : 8 ∣ Nat.card G := by
    have hk := χ.ker.card_mul_index
    have hi : χ.ker.index = 2 := by
      rw [Subgroup.index_ker]
      have : χ.range = ⊤ := by
        rw [MonoidHom.range_eq_top]
        intro y
        rcases Int.units_eq_one_or y with rfl | rfl
        exacts [⟨1, map_one _⟩, ⟨a, X.xa⟩]
      rw [this]
      simp
    have h4 : 4 ∣ Nat.card χ.ker := by
      have hne : ∀ z : G, χ z = 1 → z ≠ a := fun z hz h => by rw [h, X.xa] at hz; exact absurd hz (by decide)
      have I' : TheoremD.Invs a u v := ⟨I.a2, hu, hv, I.a1, u1, v1, (hne u xu).symm, (hne v xv).symm, uv1⟩
      have h5 := card_dihedral I'
      have h6 : orderOf (u * v) = 2 := by
        refine orderOf_eq_prime ?_ fun h => uv1 ?_
        · have iu : u⁻¹ = u := inv_eq_of_mul_eq_one_left hu
          have iv : v⁻¹ = v := inv_eq_of_mul_eq_one_left hv
          rw [iu, iv] at huv
          rw [pow_two, ← huv]; simp only [mul_assoc]
        · rw [← mul_left_inj v, h, hv]
      rw [h6] at h5
      have h7 : Subgroup.closure {u, v} ≤ χ.ker := (Subgroup.closure_le _).2 (by
        rintro z (rfl | rfl)
        exacts [xu, xv])
      have := Subgroup.card_dvd_of_le h7
      rwa [h5] at this
    rw [← hk, hi]
    exact Nat.mul_dvd_mul h4 (dvd_refl 2)
  generalize Nat.card G = n at d3 d5 d7 d29 d8
  have e1 : 3 * 5 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 d5
  have e2 : 3 * 5 * 7 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e1 d7
  have e3 : 3 * 5 * 7 * 29 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) e2 d29
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3 * 5 * 7 * 29) (n := 8) (by norm_num) e3 d8

include X in
/-- **The group with 24360 elements has a Hamilton cycle.** -/
theorem cycle29 [Fintype G] [DecidableEq G] (hgen : Subgroup.closure {a, b, c} = ⊤) (ht1 : turn a b c ≠ 1)
    {T : OrderFive.Data} {H : List ℕ} (F : Fin29 T H) (hR : ∀ w ∈ [r0, r1, r2, r4], ev a b c w = 1) : HC a b c := by
  have I := O.I
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have e3 : ev a b c r3 = 1 := by
    obtain ⟨C, h⟩ := F.r3D
    obtain ⟨C', h'⟩ := F.r3E
    refine O.free _ (okD_spec O h hR) ?_
    have := okD_spec O h' hR
    simpa [ev_cons, ev_append, mul_assoc] using this
  have hR5 : ∀ w ∈ rel29, ev a b c w = 1 := by
    intro w hw
    simp only [rel29, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [hR _ (by simp), hR _ (by simp), hR _ (by simp), e3, hR _ (by simp)]
  have ew : ev a b c OrderFive.tw = turn a b c := ev_tw
  have ht : turn a b c ^ 29 = 1 := by
    obtain ⟨C, h⟩ := F.t29
    have := okD_spec O h hR5
    rw [ev_rep, ew] at this
    have h1 := pow_mem_D O X (n := (29 : ℕ)) (by rw [zpow_natCast]; exact this)
    rwa [zpow_natCast] at h1
  have ho : orderOf (turn a b c) = 29 := by
    haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    exact orderOf_eq_prime ht ht1
  have hH : ∀ g ∈ H, g < 3 := fun g hg => Nat.le_of_ble_eq_true (List.all_eq_true.1 F.lt g hg)
  -- the value of the word
  have hval : ev a b c H = turn a b c ^ 11 := by
    obtain ⟨V, V0, HS⟩ := F.ok.spec I.a2 I.b2 I.c2 (fun w hw => (List.mem_append.1 hw).elim O.toOk.base (hR5 w))
      (((1 : G) : G ⧸ Subgroup.zpowers (turn a b c))) (by
      intro w hw
      rw [List.mem_singleton.1 hw]
      simp only [OrderFive.ac, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      refine QuotientGroup.eq.2 ?_
      rw [mul_one, inv_inv, ew]
      exact Subgroup.mem_zpowers _)
    have h1 := HS.follow F.ok hH (x := 0) (by rw [F.N]; norm_num)
    rw [F.close, V0] at h1
    simp only [OrderFive.ac, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h1
    have h2 := QuotientGroup.eq.1 h1
    rw [inv_one, one_mul] at h2
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.1 (inv_mem h2)
    rw [inv_inv] at hs
    obtain ⟨C, h⟩ := F.val
    have h3 := okD_spec O h hR5
    rw [ev_append, ev_rep, ev_rev I, ew, ← hs, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add] at h3
    have h4 := pow_mem_D O X h3
    rw [zpow_add, zpow_neg, zpow_natCast] at h4
    rw [← hs]; exact mul_inv_eq_one.1 h4
  have hcard : Nat.card G = 24360 := by
    obtain ⟨C1, h1⟩ := F.uu
    obtain ⟨C2, h2⟩ := F.vv
    obtain ⟨C3, h3⟩ := F.uv
    have e1 := ok_spec O h1 hR5
    have e2 := ok_spec O h2 hR5
    have e3 := ok_spec O h3 hR5
    rw [ev_append] at e1 e2
    rw [ev_commW I] at e3
    have ne : ∀ w ∈ [[uW], [vW], [uW ++ vW.reverse]], (∀ v ∈ w, ev a b c v = 1) → False := fun w hw h =>
      runL_spec O.toOk F.ne hR5 hw h
    have xe : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → χ (ev a b c w) = (-1) ^ w.length := by
      intro w
      induction w with
      | nil => simp
      | cons g w ih =>
        intro hw
        rw [ev_cons, map_mul, ih fun g hg => hw g (by simp [hg]), List.length_cons, pow_succ']
        have := hw g (by simp)
        congr 1
        interval_cases g
        exacts [X.xa, X.xb, X.xc]
    have hd := card_dvd O X e1 e2 e3 (fun h => ne [uW] (by simp) (by simpa using h)) (fun h => ne [vW] (by simp) (by simpa using h))
      (fun h => ne [uW ++ vW.reverse] (by simp) (by
        intro v hv
        rw [List.mem_singleton.1 hv, ev_append, ev_rev I, h, mul_inv_cancel]))
      (by rw [xe _ (by decide)]; decide) (by rw [xe _ (by decide)]; decide) ho
    refine Nat.le_antisymm ?_ (Nat.le_of_dvd Nat.card_pos hd)
    have := card_le I hgen F.ok (fun w hw => (List.mem_append.1 hw).elim O.toOk.base (hR5 w)) (by rw [F.N]; norm_num) (p := 29) (j := 11) (e := 8)
      (by norm_num) hH F.mask ht hval (by norm_num)
    rwa [F.len] at this
  exact cycle_of_word I hgen F.ok (fun w hw => (List.mem_append.1 hw).elim O.toOk.base (hR5 w)) (by rw [F.N]; norm_num) (p := 29) (j := 11) (e := 8)
    (by norm_num) hH F.mask ht hval (by norm_num) (by rw [F.len, hcard])
end

end OrderFiveSeven
