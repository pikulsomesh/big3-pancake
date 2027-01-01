import OrderFiveNine.Short
import OrderFive.Count

/-! A small set of points does not violate the cut condition when `(|ac|, |bc|)` is `(5, 9)` or `(9, 5)`. For a point `p` of the set `C` the paths inside `C` with at most two steps lead to many
points, because an open relation gives equal ends only to few pairs of paths. -/

set_option linter.unusedSectionVars false

namespace OrderFiveNine

universe u

open OrderSix PathTheorem HardCase Finset OrderFive

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "D[" x "]" => ev a b c (dw x)

section
variable (O : OkS a b c l m)
include O

lemma D_ne {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 * m) : D[x] ≠ 1 := dw_ne O.I (Nat.pos_of_ne_zero h0) (by rw [O.hm]; exact hx)

lemma D_ex {y : G} (hy : y ∈ 𝔻) : ∃ x < 2 * m, D[x] = y := by
  have := exists_dw O.I (a := a) (by rw [O.hm]; have := O.pos; omega) hy
  rwa [O.hm] at this

lemma D_inv_mul {x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) : D[mulD m (invD m x) y] = (D[x])⁻¹ * D[y] := by
  change ev a b c _ = _
  rw [ev_mulD O _ hy, ev_invD O hx]

lemma D_inj {x y : ℕ} (hx : x < 2 * m) (hy : y < 2 * m) (h : D[x] = D[y]) : x = y := by
  have h1 : D[mulD m (invD m x) y] = 1 := by rw [D_inv_mul O hx hy, h, inv_mul_cancel]
  have h2 : mulD m (invD m x) y = 0 := by
    by_contra h2; exact D_ne O h2 (mulD_lt O _ _) h1
  clear h h1
  revert h2
  have k5 : ∀ x < 2 * 5, ∀ y < 2 * 5, mulD 5 (invD 5 x) y = 0 → x = y := by decide
  have k9 : ∀ x < 2 * 9, ∀ y < 2 * 9, mulD 9 (invD 9 x) y = 0 → x = y := by decide
  rcases O.h57 with rfl | rfl
  exacts [k5 x hx y hy, k9 x hx y hy]

/-- the partner -/
def sw (x : ℕ) : ℕ := bif Nat.beq (Nat.mod x 2) 0 then x + 1 else x - 1

omit O in
lemma sw_eq (x : ℕ) : sw x = if x % 2 = 0 then x + 1 else x - 1 := by
  change (bif Nat.beq (x % 2) 0 then _ else _) = _
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

omit O in
lemma D_sw (I : TheoremD.Invs a b c) (x : ℕ) : D[sw x] = D[x] * b := by
  simp only [ev_dw, sw_eq]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h, h]
    rw [show (x + 1) / 2 = x / 2 by omega, show (x + 1) % 2 = 1 by omega]; simp
  · rw [if_neg (by omega), h]
    rw [show (x - 1) / 2 = x / 2 by omega, show (x - 1) % 2 = 0 by omega]; simp [mul_assoc, I.b2]

omit O in
lemma sw_lt {x : ℕ} (h : x < 2 * m) : sw x < 2 * m := by rw [sw_eq]; split_ifs <;> omega
omit O in
lemma sw_sw (x : ℕ) : sw (sw x) = x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [sw_eq x, if_pos h, sw_eq, if_neg (by omega)]; omega
  · rw [sw_eq x, if_neg (by omega), sw_eq, if_pos (by omega)]; omega

lemma free' {x : ℕ} (h0 : x ≠ 0) (hx : x < 2 * m) (h : a * D[x] * a ∈ 𝔻) : False :=
  D_ne O h0 hx (O.free _ (dw_mem x) h)

lemma a_not : a ∉ 𝔻 := fun h => O.I.a1 (O.free a h (by rw [O.I.a2, one_mul]; exact h))
end

section
variable (O : OkS a b c l m)
include O

/-- the bound from the sum `V` of the numbers of pairs, and the excess `E` over one pair for each difference -/
lemma KB_VE {w κ : ℕ → ℕ} {V E : ℕ} (c3 : w 0 = 0) (c1 : ∑ z ∈ range (2 * m), w z ≤ V) (c2 : ∑ z ∈ range (2 * m), (w z - 1) ≤ E)
    (hκ : ∀ n, n * min (n - 1 + E) V ≤ κ n) : KB m w κ := by
  intro S hS
  set z : ℕ → ℕ → ℕ := fun d d' => mulD m (invD m d) d' with hz
  have hz0 : ∀ d < 2 * m, z d d = 0 := fun d hd => by
    by_contra h
    exact D_ne O h (mulD_lt O _ _) (by rw [hz, D_inv_mul O hd hd, inv_mul_cancel])
  have hzi : ∀ d < 2 * m, ∀ x < 2 * m, ∀ y < 2 * m, z d x = z d y → x = y := fun d hd x hx y hy h => by
    have h1 := congrArg (fun n => D[n]) h
    simp only [hz, D_inv_mul O hd hx, D_inv_mul O hd hy] at h1
    exact D_inj O hx hy (mul_left_cancel h1)
  refine le_trans ?_ (hκ S.card)
  change ∑ d ∈ S, ∑ d' ∈ S, w (z d d') ≤ _
  rw [← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d hd => le_min ?_ ?_
  · rw [← add_sum_erase _ _ hd, hz0 d (hS d hd), c3, zero_add]
    have h2 : ∑ d' ∈ S.erase d, (w (z d d') - 1) ≤ E := by
      refine le_trans ?_ c2
      rw [← sum_image (s := S.erase d) (g := z d) (f := fun z => w z - 1)]
      · refine sum_le_sum_of_subset fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (mulD_lt O _ _)
      · intro x hx y hy h
        exact hzi d (hS d hd) x (hS _ (mem_of_mem_erase (mem_coe.1 hx))) y (hS _ (mem_of_mem_erase (mem_coe.1 hy))) h
    have h3 : ∑ d' ∈ S.erase d, w (z d d') ≤ ∑ d' ∈ S.erase d, (1 + (w (z d d') - 1)) :=
      sum_le_sum fun _ _ => by omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hd] at h3
    omega
  · refine le_trans ?_ c1
    rw [← sum_image (s := S) (g := z d) (f := fun z => w z)]
    · refine sum_le_sum_of_subset fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (mulD_lt O _ _)
    · intro x hx y hy h
      exact hzi d (hS d hd) x (hS _ (mem_coe.1 hx)) y (hS _ (mem_coe.1 hy)) h

end

/-- all subsets of `{0, …, n - 1}` are added to the list `L` with the sum `s` -/
def brute (w : ℕ → ℕ → ℕ) (κ : List ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, L, s => Nat.ble s (κ.getD L.length 0)
  | n + 1, L, s => brute w κ n L s && brute w κ n (n :: L) (s + (w n n + (L.map fun x => w n x + w x n).sum))

lemma brute_spec {w : ℕ → ℕ → ℕ} {κ : List ℕ} : ∀ {n : ℕ} {L : List ℕ} {s : ℕ}, brute w κ n L s = true → L.Nodup → (∀ x ∈ L, n ≤ x) →
    ∑ x ∈ L.toFinset, ∑ y ∈ L.toFinset, w x y ≤ s → ∀ S ⊆ range n, ∑ x ∈ S ∪ L.toFinset, ∑ y ∈ S ∪ L.toFinset, w x y ≤ κ.getD (S ∪ L.toFinset).card 0
  | 0, L, s, h, hL, _, hs, S, hS => by
    obtain rfl : S = ∅ := by simpa using hS
    rw [empty_union, List.toFinset_card_of_nodup hL]
    exact hs.trans (Nat.le_of_ble_eq_true h)
  | n + 1, L, s, h, hL, hn, hs, S, hS => by
    rw [brute, Bool.and_eq_true] at h
    by_cases h1 : n ∈ S
    · have hn' : n ∉ L := fun h2 => by have := hn n h2; omega
      have h3 := brute_spec h.2 (List.nodup_cons.2 ⟨hn', hL⟩) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [le_rfl, (Nat.le_succ n).trans (hn x hx)]) (by
          have hn2 : n ∉ L.toFinset := by rwa [List.mem_toFinset]
          rw [List.toFinset_cons, sum_insert hn2, sum_insert hn2, ← List.sum_toFinset _ hL, sum_add_distrib]
          have h4 : ∑ x ∈ L.toFinset, ∑ y ∈ insert n L.toFinset, w x y = ∑ x ∈ L.toFinset, w x n + ∑ x ∈ L.toFinset, ∑ y ∈ L.toFinset, w x y := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => sum_insert hn2
          rw [h4]; omega) (S.erase n) fun x hx => by
            have h5 := mem_range.1 (hS (mem_of_mem_erase hx))
            have h6 := ne_of_mem_erase hx
            exact mem_range.2 (by omega)
      have h7 : S.erase n ∪ (n :: L).toFinset = S ∪ L.toFinset := by
        ext x; simp only [mem_union, mem_erase, List.mem_toFinset, List.mem_cons]
        by_cases h8 : x = n
        · subst h8; simp [h1]
        · simp [h8]
      rwa [h7] at h3
    · exact brute_spec h.1 hL (fun x hx => (Nat.le_succ n).trans (hn x hx)) hs S fun x hx => by
        have h5 := mem_range.1 (hS hx)
        have h6 : x ≠ n := fun h6 => h1 (h6 ▸ hx)
        exact mem_range.2 (by omega)

/-- the bound from all sets of exits -/
lemma KB_brute {m : ℕ} {w : ℕ → ℕ} {κ : List ℕ} (h : brute (fun x y => w (mulD m (invD m x) y)) κ (2 * m) [] 0 = true) :
    KB m w fun n => κ.getD n 0 := by
  intro S hS
  have := brute_spec h List.nodup_nil (by simp) (by simp) S fun x hx => mem_range.2 (hS x hx)
  simpa using this

lemma KB_mono {m : ℕ} {w w' κ : ℕ → ℕ} (h : KB m w' κ) (hw : ∀ z, w z ≤ w' z) : KB m w κ := fun S hS =>
  (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hw _).trans (h S hS)

/-- the end of the path through the neighbour `x.1` with second step `x.2 + 2`, or without second step if `x.2 = 2m - 2` -/
def pt (m : ℕ) (a b c g : G) (x : ℕ × ℕ) : G ⧸ (Subgroup.closure {b, c} : Subgroup G) :=
  if x.2 = 2 * m - 2 then QuotientGroup.mk (g * ev a b c (dw x.1) * a) else
    QuotientGroup.mk (g * ev a b c (dw x.1) * a * ev a b c (dw (x.2 + 2)) * a)

section
variable {S : Type*}

/-- few equal pairs leave many values -/
lemma card_le_image {α β : Type*} [LinearOrder α] [DecidableEq β] (I : Finset α) (f : α → β) :
    2 * I.card ≤ 2 * (I.image f).card + ((I ×ˢ I).filter fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2).card := by
  classical
  -- the elements that are not the smallest one with their value
  set J := I.filter fun i => ∃ j ∈ I, j < i ∧ f j = f i with hJ
  have h1 : (I \ J).card ≤ (I.image f).card := by
    refine card_le_card_of_injOn f (fun i hi => mem_coe.2 (mem_image_of_mem _ (mem_sdiff.1 (mem_coe.1 hi)).1)) ?_
    intro i hi j hj h
    obtain ⟨hi, hi'⟩ := mem_sdiff.1 (mem_coe.1 hi)
    obtain ⟨hj, hj'⟩ := mem_sdiff.1 (mem_coe.1 hj)
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact (hj' (mem_filter.2 ⟨hj, i, hi, h2, h⟩)).elim
    · exact h2
    · exact (hi' (mem_filter.2 ⟨hi, j, hj, h2, h.symm⟩)).elim
  have h2 : (I \ J).card + J.card = I.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  set E := (I ×ˢ I).filter fun x => x.1 ≠ x.2 ∧ f x.1 = f x.2 with hE
  have h3 : J.card ≤ (E.filter fun x => x.2 < x.1).card := by
    refine (card_le_card (fun i hi => ?_ : J ⊆ (E.filter fun x => x.2 < x.1).image Prod.fst)).trans card_image_le
    obtain ⟨h, j, hj, h4, h5⟩ := mem_filter.1 hi
    exact mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h, hj⟩, h4.ne', h5.symm⟩, h4⟩, rfl⟩
  have h4 : (E.filter fun x => x.2 < x.1).card = (E.filter fun x => ¬ x.2 < x.1).card := by
    refine card_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro x hx
      obtain ⟨h, h5⟩ := mem_filter.1 hx
      obtain ⟨h, h6, h7⟩ := mem_filter.1 h
      obtain ⟨h8, h9⟩ := mem_product.1 h
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h9, h8⟩, h6.symm, h7.symm⟩, not_lt.2 h5.le⟩
    · intro x hx
      obtain ⟨h, h5⟩ := mem_filter.1 hx
      obtain ⟨h, h6, h7⟩ := mem_filter.1 h
      obtain ⟨h8, h9⟩ := mem_product.1 h
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨h9, h8⟩, h6.symm, h7.symm⟩, lt_of_le_of_ne (not_lt.1 h5) h6⟩
  have h5 := card_filter_add_card_filter_not (s := E) (fun x => x.2 < x.1)
  omega
end

section
variable (O : OkS a b c l m) {T : Tab} (hT : TabH a b c m T) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
include O hT X

/-- the reason for equal ends of two paths -/
lemma equal_ends (g : G) {d d' e f : ℕ} (hd : d < 2 * m) (hd' : d' < 2 * m) (he : e < 2 * m - 1) (hf : f < 2 * m - 1)
    (hne : ¬ (d = d' ∧ e = f)) (h : pt m a b c g (d, e) = pt m a b c g (d', f)) :
    ∃ i, Hol T a b c i ∧ key (mulD m (invD m d) d') e f ∈ (T.opens.getD i (0, [])).2 := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left O.I.a2
  have aa : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, O.I.a2, mul_one]
  have p := O.pos
  have be : ∀ e : ℕ, Nat.beq e (Nat.sub (Nat.mul 2 m) 2) = decide (e = 2 * m - 2) := fun e => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl _⟩
  have key' : ∀ y < 2 * m, ev a b c (cyc (wd m (mulD m (invD m d) d') e f y)) = 1 →
      ∃ i, Hol T a b c i ∧ key (mulD m (invD m d) d') e f ∈ (T.opens.getD i (0, [])).2 := by
    intro y hy h1
    refine reason O hT X (mulD_lt O _ _) he hf hy ?_ h1
    rintro ⟨h2, h3⟩
    refine hne ⟨D_inj O hd hd' ?_, h3⟩
    have h4 := D_inv_mul O hd hd'
    rw [h2, ev_dw0] at h4
    exact inv_mul_eq_one.1 h4.symm
  unfold pt at h
  have h1 : (if e = 2 * m - 2 then (1 : G) else D[e + 2] * a)⁻¹ * a * (D[d])⁻¹ * D[d'] * a * (if f = 2 * m - 2 then (1 : G) else D[f + 2] * a) ∈ 𝔻 := by
    split_ifs at h ⊢ <;> convert QuotientGroup.eq.1 h using 1 <;> simp only [mul_inv_rev, ia, mul_assoc, inv_mul_cancel_left, inv_one, one_mul, mul_one]
  obtain ⟨y, hy, hy'⟩ := D_ex O (inv_mem h1)
  refine key' y hy ?_
  rw [wd, be, be]
  have h5 : e ≠ 2 * m - 2 → e + 2 < 2 * m := by omega
  have al : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, O.I.a2, one_mul]
  have hz := D_inv_mul O hd hd'
  by_cases h2 : e = 2 * m - 2
  · by_cases h3 : f = 2 * m - 2
    · simp only [h2, h3, decide_true, _root_.cond_true, if_true, inv_one, one_mul, mul_one, List.nil_append] at hy' ⊢
      simp only [cyc_cons, cyc_nil, mul_one, hy', hz, mul_inv_rev, ia, inv_inv, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel_left, al, O.I.a2]
    · simp only [h2, h3, decide_true, decide_false, _root_.cond_true, cond_false, if_true, if_false, inv_one, one_mul,
        List.nil_append, List.cons_append] at hy' ⊢
      simp only [cyc_cons, cyc_nil, mul_one, hy', hz, mul_inv_rev, ia, inv_inv, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel_left, al, O.I.a2]
  · have h6 : ev a b c (dw (invD m (Nat.add e 2))) = (D[e + 2])⁻¹ := ev_invD O (h5 h2)
    by_cases h3 : f = 2 * m - 2
    · simp only [h2, h3, decide_true, decide_false, _root_.cond_true, cond_false, if_true, if_false, mul_one,
        List.nil_append, List.cons_append] at hy' ⊢
      simp only [cyc_cons, cyc_nil, mul_one, hy', hz, h6, mul_inv_rev, ia, inv_inv, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel_left, al, O.I.a2, mul_inv_cancel]
    · simp only [h2, h3, decide_false, cond_false, if_false, List.nil_append, List.cons_append] at hy' ⊢
      simp only [cyc_cons, cyc_nil, mul_one, hy', hz, h6, mul_inv_rev, ia, inv_inv, mul_assoc, mul_inv_cancel_left,
        inv_mul_cancel_left, al, O.I.a2, mul_inv_cancel, Nat.add_eq]

omit O hT X [Group G] in
/-- the number of pairs of second steps for one difference `z` of the exits -/
lemma count_z (T : Tab) (M : ℕ) (hm : m ≤ 9) (z : ℕ) :
    ((range (2 * m - 1) ×ˢ range (2 * m - 1)).filter fun x : ℕ × ℕ =>
      ∃ i < T.opens.length, bit M i = true ∧ key z x.1 x.2 ∈ (T.opens.getD i (0, [])).2).card ≤ cc T M z := by
  classical
  have h1 : ((range (2 * m - 1) ×ˢ range (2 * m - 1)).filter fun x : ℕ × ℕ =>
      ∃ i < T.opens.length, bit M i = true ∧ key z x.1 x.2 ∈ (T.opens.getD i (0, [])).2) ⊆
      (range T.opens.length).biUnion fun i => (range (2 * m - 1) ×ˢ range (2 * m - 1)).filter fun x : ℕ × ℕ =>
        bit M i = true ∧ key z x.1 x.2 ∈ (T.opens.getD i (0, [])).2 := by
    intro x hx
    obtain ⟨h1, i, hi, h2⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨i, mem_range.2 hi, mem_filter.2 ⟨h1, h2⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [cc, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine sum_le_sum fun i _ => ?_
  cases hb : bit M i with
  | false => simp
  | true =>
    rw [_root_.cond_true]
    simp only [true_and]
    set L := (T.opens.getD i (0, [])).2.filter fun t => Nat.beq (Nat.div t 1024) z
    refine le_trans ?_ (List.toFinset_card_le L)
    refine card_le_card_of_injOn (fun x => key z x.1 x.2) (fun x hx => ?_) fun x hx y hy h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h3, h4⟩ := mem_product.1 h1
      have h3 := mem_range.1 h3
      have h4 := mem_range.1 h4
      refine mem_coe.2 (List.mem_toFinset.2 (List.mem_filter.2 ⟨h2, ?_⟩))
      have : Nat.div (key z x.1 x.2) 1024 = z := by
        change (1024 * z + (32 * x.1 + x.2)) / 1024 = z; omega
      rw [this]; exact Nat.beq_refl z
    · obtain ⟨h3, h4⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 hx)).1
      obtain ⟨h5, h6⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 hy)).1
      have h3 := mem_range.1 h3
      have h4 := mem_range.1 h4
      have h5 := mem_range.1 h5
      have h6 := mem_range.1 h6
      change 1024 * z + (32 * x.1 + x.2) = 1024 * z + (32 * y.1 + y.2) at h
      exact Prod.ext (by omega) (by omega)

/-- the number of ordered pairs of different paths with equal ends -/
theorem equal_pairs [DecidableEq (G ⧸ 𝔻)] : ∃ κ, Cap m κ ∧ ∀ (g : G) {S : Finset ℕ} (_ : ∀ d ∈ S, d < 2 * m),
    (((S ×ˢ range (2 * m - 1)) ×ˢ (S ×ˢ range (2 * m - 1))).filter fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      x.1 ≠ x.2 ∧ pt m a b c g x.1 = pt m a b c g x.2).card ≤ κ S.card := by
  classical
  have hm9 : m ≤ 9 := by rcases O.h57 with h | h <;> omega
  obtain ⟨M, κ, hM', hκ, hc⟩ := hT.clique
  refine ⟨κ, hc, fun g S hS => ?_⟩
  set z : ℕ → ℕ → ℕ := fun d d' => mulD m (invD m d) d' with hz
  -- the pairs for given exits
  have h1 : (((S ×ˢ range (2 * m - 1)) ×ˢ (S ×ˢ range (2 * m - 1))).filter fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      x.1 ≠ x.2 ∧ pt m a b c g x.1 = pt m a b c g x.2).card ≤ ∑ d ∈ S, ∑ d' ∈ S, cc T M (z d d') := by
    rw [← sum_product (f := fun x : ℕ × ℕ => cc T M (z x.1 x.2))]
    rw [card_eq_sum_card_fiberwise (f := fun x : (ℕ × ℕ) × (ℕ × ℕ) => (x.1.1, x.2.1)) (t := S ×ˢ S)]
    · refine sum_le_sum fun y hy => (le_trans ?_ (count_z T M hm9 (z y.1 y.2)))
      obtain ⟨y1, y2⟩ := mem_product.1 hy
      refine card_le_card_of_injOn (fun x => (x.1.2, x.2.2)) (fun x hx => ?_) fun x hx x' hx' h => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hx)
        obtain ⟨h1, h3, h4⟩ := mem_filter.1 h1
        obtain ⟨h5, h6⟩ := mem_product.1 h1
        obtain ⟨⟨d, e⟩, ⟨d', f⟩⟩ := x
        obtain ⟨-, h7⟩ := mem_product.1 h5
        obtain ⟨-, h8⟩ := mem_product.1 h6
        subst h2
        obtain ⟨i, hi, h9⟩ := equal_ends O hT X g (hS _ y1) (hS _ y2) (mem_range.1 h7) (mem_range.1 h8)
          (fun h => h3 (Prod.ext h.1 h.2)) h4
        exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨h7, h8⟩, i, hi.1, hM' i hi, h9⟩)
      · have h2 := (mem_filter.1 (mem_coe.1 hx)).2
        have h3 := (mem_filter.1 (mem_coe.1 hx')).2
        obtain ⟨⟨d, e⟩, ⟨d', f⟩⟩ := x
        obtain ⟨⟨d1, e1⟩, ⟨d1', f1⟩⟩ := x'
        simp only [← h3, Prod.mk.injEq] at h2 h ⊢
        exact ⟨⟨h2.1, h.1⟩, h2.2, h.2⟩
    · intro x hx
      obtain ⟨h1, -⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨h5, h6⟩ := mem_product.1 h1
      exact mem_coe.2 (mem_product.2 ⟨(mem_product.1 h5).1, (mem_product.1 h6).1⟩)
  exact h1.trans (hκ S hS)

omit O hT X in
/-- The number of ends of the paths through the exits in `S`. -/
theorem ends_ge [DecidableEq (G ⧸ 𝔻)] (g : G) {S : Finset ℕ} {κ : ℕ}
    (h1 : (((S ×ˢ range (2 * m - 1)) ×ˢ (S ×ˢ range (2 * m - 1))).filter fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
      x.1 ≠ x.2 ∧ pt m a b c g x.1 = pt m a b c g x.2).card ≤ κ) :
    2 * (S.card * (2 * m - 1)) ≤ 2 * ((S ×ˢ range (2 * m - 1)).image (pt m a b c g)).card + κ := by
  have h := card_le_image (α := ℕ ×ₗ ℕ) ((S ×ˢ range (2 * m - 1)).map toLex.toEmbedding) fun x => pt m a b c g (ofLex x)
  rw [card_map, card_product, card_range] at h
  have e1 : (((S ×ˢ range (2 * m - 1)).map toLex.toEmbedding).image fun x => pt m a b c g (ofLex x)) =
      (S ×ˢ range (2 * m - 1)).image (pt m a b c g) := by
    ext p; simp
  rw [e1] at h
  refine h.trans (Nat.add_le_add_left (le_trans (Eq.le ?_) h1) _)
  refine card_bij (fun x _ => (ofLex x.1, ofLex x.2)) ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x _ y _ h; simpa [Prod.ext_iff] using h
  · intro x hx; exact ⟨(toLex x.1, toLex x.2), by simpa using hx, rfl⟩

omit hT X in
/-- the start is not the end of one of the paths -/
lemma start_ne (g : G) {x : ℕ × ℕ} (hx : x.1 < 2 * m) (hx' : x.2 < 2 * m - 1) : pt m a b c g x ≠ g := by
  intro h
  unfold pt at h
  split_ifs at h with h2
  · have h1 := QuotientGroup.eq.1 h.symm
    rw [mul_assoc, inv_mul_cancel_left] at h1
    exact a_not O ((Subgroup.mul_mem_cancel_left _ (dw_mem (a := a) x.1)).1 h1)
  · have h1 := QuotientGroup.eq.1 h.symm
    refine free' O (x := x.2 + 2) (by omega) (by omega) ((Subgroup.mul_mem_cancel_left _ (dw_mem (a := a) x.1)).1 ?_)
    convert h1 using 1; simp only [mul_assoc, inv_mul_cancel_left]
end

end OrderFiveNine
