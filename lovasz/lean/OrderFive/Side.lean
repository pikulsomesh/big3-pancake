import OrderFive.Cut5
import OrderFive.Exclude
import OrderFive.Checked.Swap
import OrderFive.Checked.PlaceT0
import OrderFive.Checked.PlaceT1
import OrderFive.Checked.PlaceF0
import OrderFive.Checked.PlaceF1

/-! From the lists of places to the conditions of `Explicit/Transfer.lean`: two places of the loop `(abac)ᵏ` are as far
apart as in `Δ`, except for the words number 14 and 15 of `Place.lean` (section 5 of `lovasz/order5/ORDER5.md`). -/

namespace OrderFive

universe u

open Tits HardCase Tiling OrderSix

variable {hl : 4 ≤ 5} {hm : 5 ≤ 5} {W : Type} [Group W] {cs : CoxeterSystem (triM 5 5 hl hm) W}
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G}

local notation "s0" => cs.simple 0
local notation "s1" => cs.simple 1
local notation "s2" => cs.simple 2
local notation "E[" w "]" => ev (cs.simple 0) (cs.simple 1) (cs.simple 2) w

/-! ### Words in `Δ` -/

lemma map_ev {H : Type*} [Group H] {x y z : H} (f : H →* G) (hx : f x = a) (hy : f y = b) (hz : f z = c) (w : List ℕ) :
    f (ev x y z w) = ev a b c w := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [ev_cons, ev_cons, map_mul, ih]
    congr 1
    unfold let3; split_ifs <;> simp [*]

section
variable (hπ : ∀ i, π (cs.simple i) = ![a, b, c] i) (O : Ok a b c 5 5)
include hπ O

lemma okW : TheoremD.Invs s0 s1 s2 ∧ orderOf (s0 * s2) = 5 ∧ orderOf (s1 * s2) = 5 ∧ (s0 * s1) ^ 3 = 1 := by
  have I := O.I
  have h0 : π s0 = a := hπ 0
  have h1 : π s1 = b := hπ 1
  have h2 : π s2 = c := hπ 2
  have ho : ∀ {x y : W} {x' y' : G}, π x = x' → π y = y' → orderOf (x' * y') = 5 → (x * y) ^ 5 = 1 → orderOf (x * y) = 5 := by
    intro x y x' y' hx hy h h'
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h') ?_
    rw [← h, ← hx, ← hy, ← map_mul]; exact orderOf_map_dvd π _
  refine ⟨⟨cs.simple_mul_simple_self 0, cs.simple_mul_simple_self 1, cs.simple_mul_simple_self 2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro h; exact I.a1 (by rw [← h0, h, map_one])
  · intro h; exact I.b1 (by rw [← h1, h, map_one])
  · intro h; exact I.c1 (by rw [← h2, h, map_one])
  · intro h; exact I.ab (by rw [← h0, h, h1])
  · intro h; exact I.ac (by rw [← h0, h, h2])
  · intro h; exact I.bc (by rw [← h1, h, h2])
  · exact ho h0 h2 O.hl (by simpa [triM] using cs.simple_mul_simple_pow 0 2)
  · exact ho h1 h2 O.hm (by simpa [triM] using cs.simple_mul_simple_pow 1 2)
  · simpa [triM] using cs.simple_mul_simple_pow 0 1

lemma baseW : ∀ w ∈ base 5 5, E[w] = 1 := by
  obtain ⟨I, h1, h2, h3⟩ := okW hπ O
  intro w hw
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ev_cons, I.a2]
  · simp [ev_cons, I.b2]
  · simp [ev_cons, I.c2]
  · rw [← h3]; simp [ev_cons, pow_succ, mul_assoc]
  · rw [ev_rep]; simpa [ev_cons, h2] using pow_orderOf_eq_one (s1 * s2)
  · rw [ev_rep]; simpa [ev_cons, h1] using pow_orderOf_eq_one (s0 * s2)

lemma exD {d : W} (hd : d ∈ D cs) : ∃ i < 10, E[dw i] = d := by
  obtain ⟨I, -, h2, -⟩ := okW hπ O
  have := exists_dw I (a := s0) (by rw [h2]; norm_num) hd
  rwa [h2] at this

/-- an element of `⟨a, b⟩` is `d xᵢ e` with `d, e ∈ {1, b}`, `xᵢ ∈ {1, a}` -/
lemma exT {x : W} (hx : x ∈ T cs) : ∃ d ∈ D cs, ∃ e ∈ D cs, ∃ i < 2, x = d * E[mid i] * e := by
  obtain ⟨I, -, -, h3⟩ := okW hπ O
  have hb := bD cs
  have h1 : (1 : W) ∈ D cs := one_mem _
  have I' : TheoremD.Invs s2 s0 s1 := ⟨I.c2, I.a2, I.b2, I.c1, I.a1, I.b1, I.ac.symm, I.bc.symm, I.ab⟩
  have ho : orderOf (s0 * s1) = 3 := by
    refine orderOf_eq_prime h3 fun h => I.ab ?_
    rw [← mul_left_inj s1, h, I.b2]
  have hbr : s0 * s1 * s0 = s1 * s0 * s1 := PathTheorem.braid_of_pow I h3
  obtain ⟨n, hn, rfl⟩ := exists_dw I' (by rw [ho]; norm_num) hx
  rw [ho] at hn
  rw [ev_dw]
  interval_cases n <;> simp only [Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one, one_mul, mul_one]
  · exact ⟨1, h1, 1, h1, 0, by norm_num, by simp [mid]⟩
  · exact ⟨1, h1, 1, h1, 1, by norm_num, by simp [mid, ev_cons]⟩
  · exact ⟨1, h1, _, hb, 1, by norm_num, by simp [mid, ev_cons]⟩
  · exact ⟨_, hb, _, hb, 1, by norm_num, by simp [mid, ev_cons, hbr]⟩
  · refine ⟨_, hb, 1, h1, 1, by norm_num, ?_⟩
    rw [pow_two, ← mul_assoc, hbr]; simp [mid, ev_cons, mul_assoc, I.b2]
  · refine ⟨_, hb, 1, h1, 0, by norm_num, ?_⟩
    rw [pow_two, ← mul_assoc, hbr]; simp only [mul_assoc, I.b2, mul_one, I.a2]; simp [mid]

/-- an element of `⟨a, c⟩` is `d xᵢ e` with `d, e ∈ {1, c}`, `xᵢ ∈ {1, a, aca}` -/
lemma exF {x : W} (hx : x ∈ F cs) : ∃ d ∈ D cs, ∃ e ∈ D cs, ∃ i < 3, x = d * E[mid i] * e := by
  obtain ⟨I, h2, -, -⟩ := okW hπ O
  have hc := cD cs
  have h1 : (1 : W) ∈ D cs := one_mem _
  have ia : s0⁻¹ = s0 := inv_eq_of_mul_eq_one_left I.a2
  have ic : s2⁻¹ = s2 := inv_eq_of_mul_eq_one_left I.c2
  have h5 := pow_orderOf_eq_one (s0 * s2)
  rw [h2] at h5
  have hi : (s0 * s2)⁻¹ = s2 * s0 := by rw [mul_inv_rev, ia, ic]
  have h3 : (s0 * s2) ^ 3 = s2 * s0 * (s2 * s0) := by
    rw [← hi, ← mul_inv_rev, eq_inv_iff_mul_eq_one, ← pow_two, ← pow_add]; exact h5
  have h4 : (s0 * s2) ^ 4 = s2 * s0 := by
    rw [← hi, eq_inv_iff_mul_eq_one, ← pow_succ]; exact h5
  obtain ⟨n, hn, rfl⟩ := exists_dw (a := s1) ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩ (by rw [h2]; norm_num) hx
  rw [h2] at hn
  rw [ev_dw]
  interval_cases n <;> simp only [Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one, one_mul, mul_one, h3, h4]
  · exact ⟨1, h1, 1, h1, 0, by norm_num, by simp [mid]⟩
  · exact ⟨1, h1, 1, h1, 1, by norm_num, by simp [mid, ev_cons]⟩
  · exact ⟨1, h1, _, hc, 1, by norm_num, by simp [mid, ev_cons]⟩
  · exact ⟨1, h1, 1, h1, 2, by norm_num, by simp [mid, ev_cons, mul_assoc]⟩
  · exact ⟨1, h1, _, hc, 2, by norm_num, by simp [mid, ev_cons, mul_assoc, pow_two]⟩
  · refine ⟨_, hc, _, hc, 2, by norm_num, ?_⟩
    rw [← mul_left_inj s0]
    calc _ = (s0 * s2) ^ 2 := by simp only [mul_assoc, I.a2, mul_one]
      _ = ((s0 * s2) ^ 3)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_add]; exact h5
      _ = _ := by
        rw [pow_succ, pow_two]; simp only [mul_inv_rev, ia, ic, mid, ev_cons, let0, let2, ev_nil, mul_one, mul_assoc]
  · exact ⟨_, hc, 1, h1, 2, by norm_num, by simp [mid, ev_cons, mul_assoc]⟩
  · exact ⟨_, hc, _, hc, 1, by norm_num, by simp [mid, ev_cons, mul_assoc, I.a2]⟩
  · exact ⟨_, hc, 1, h1, 1, by norm_num, by simp [mid, ev_cons]⟩
  · exact ⟨_, hc, 1, h1, 0, by norm_num, by simp [mid, mul_assoc, I.a2]⟩

end

/-! ### The conditions on places -/

lemma placesOf_lt (x : ℕ) (u v : Bool) : ∀ w ∈ placesOf x u v, ∀ g ∈ w, g < 3 := by
  have hdw : ∀ n, ∀ g ∈ dw n, g < 3 := by
    intro n g hg
    simp only [dw, List.mem_append, List.mem_flatten, List.mem_replicate] at hg
    rcases hg with ⟨l, ⟨-, rfl⟩, h⟩ | ⟨-, rfl⟩
    · simp at h; omega
    · norm_num
  have hif : ∀ u, ∀ g ∈ aif u, g < 3 := by
    intro u; cases u <;> simp [aif]
  intro w hw g hg
  simp only [placesOf, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨d, -, e, -, rfl⟩ := hw
  simp only [placeW, List.mem_append] at hg
  rcases hg with h | h | h | h | h
  · exact hif u g h
  · exact hdw d g h
  · rcases x with _ | _ | x <;> simp [mid] at h <;> omega
  · exact hdw e g h
  · exact hif v g h

section
variable [Fintype G] [DecidableEq G] (hπ : ∀ i, π (cs.simple i) = ![a, b, c] i) (O : Ok a b c 5 5) (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
include hπ O X hgen hne

lemma core {x m : ℕ} {u v : Bool} (h : ∃ ks, kindsOk m (placesOf x u v) ks = true) (hm : m = 0 ∨ ¬ Holds a b c m)
    {d d' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) {n : ℤ}
    (h1 : π (E[aif u] * d * E[mid x] * d' * E[aif v]) = turn a b c ^ n) :
    ∃ k : ℤ, E[aif u] * d * E[mid x] * d' * E[aif v] = tau cs ^ k := by
  have I := (okW hπ O).1
  have ht : ∀ i < 10, i ∈ tens := by decide
  obtain ⟨w, hw, e⟩ : ∃ w ∈ placesOf x u v, E[w] = E[aif u] * d * E[mid x] * d' * E[aif v] := by
    by_cases hx : x = 0
    · subst hx
      obtain ⟨i, hi, e⟩ := exD hπ O (mul_mem hd hd')
      refine ⟨placeW 0 u v i 0, ?_, ?_⟩
      · simp only [placesOf, List.mem_flatMap, List.mem_map, if_true]
        exact ⟨i, ht i hi, 0, by simp, rfl⟩
      · have h0 : E[dw 0] = 1 := by simp [ev_dw]
        simp only [placeW, ev_append, e, h0, mid, ev_nil, one_mul, mul_one, mul_assoc]
    · obtain ⟨i, hi, rfl⟩ := exD hπ O hd
      obtain ⟨j, hj, rfl⟩ := exD hπ O hd'
      refine ⟨placeW x u v i j, ?_, ?_⟩
      · simp only [placesOf, List.mem_flatMap, List.mem_map, if_neg hx]
        exact ⟨i, ht i hi, j, ht j hj, rfl⟩
      · simp only [placeW, ev_append, mul_assoc]
  rw [← e] at h1 ⊢
  rw [map_ev π (hπ 0) (hπ 1) (hπ 2)] at h1
  obtain ⟨ks, h⟩ := h
  rcases kinds_spec I.a2 I.b2 I.c2 (baseW hπ O) (fun s k => ev_tpow I s k) O X h hw (placesOf_lt x u v) h1 with h | ⟨r, hr, h⟩
  · exact h
  · refine (?_ : ¬ Holds a b c r) h |>.elim
    rcases hr with hr | rfl
    · exact no_place O X hgen hne hr
    · rcases hm with rfl | hm
      exacts [no_place O X hgen hne (by norm_num), hm]

/-- the common form of the conditions -/
lemma core' {u u' d d' x : W} {n : ℤ} {U V : Bool} {i m : ℕ} (hu : E[aif U] = u) (hu' : E[aif V] = u')
    (h : ∃ ks, kindsOk m (placesOf i U V) ks = true) (hm : m = 0 ∨ ¬ Holds a b c m)
    (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hx : ∃ p ∈ D cs, ∃ q ∈ D cs, x = p * E[mid i] * q)
    (h1 : π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n) : ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  have I := (okW hπ O).1
  have iu : u'⁻¹ = u' := by
    rw [← hu']; cases V
    · simp [aif]
    · simpa [aif, ev_cons] using inv_eq_of_mul_eq_one_left I.a2
  have e : u * d * (p * E[mid i] * q) * (u' * d')⁻¹ = E[aif U] * (d * p) * E[mid i] * (q * d'⁻¹) * E[aif V] := by
    rw [mul_inv_rev, iu, hu, hu']; simp only [mul_assoc]
  rw [e] at h1 ⊢
  exact core hπ O X hgen hne h hm (mul_mem hd hp) (mul_mem hq (inv_mem hd')) h1

lemma aifs {u : W} (hu : u = 1 ∨ u = s0) : ∃ U, E[aif U] = u ∧ (U = false ∧ u = 1 ∨ U = true ∧ u = s0) := by
  rcases hu with rfl | rfl
  exacts [⟨false, by simp [aif], Or.inl ⟨rfl, rfl⟩⟩, ⟨true, by simp [aif, ev_cons], Or.inr ⟨rfl, rfl⟩⟩]

/-- points on a hexagon -/
theorem pwT {u u' d d' x : W} {n : ℤ} (hu : u = 1 ∨ u = s0) (hu' : u' = 1 ∨ u' = s0) (hd : d ∈ D cs) (hd' : d' ∈ D cs)
    (hx : x ∈ T cs) (h1 : π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n) : ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k := by
  obtain ⟨U, hU, -⟩ := aifs hπ O X hgen hne hu
  obtain ⟨V, hV, -⟩ := aifs hπ O X hgen hne hu'
  obtain ⟨p, hp, q, hq, i, hi, e⟩ := exT hπ O hx
  refine core' hπ O X hgen hne hU hV (m := 0) (i := i) ?_ (Or.inl rfl) hd hd' ⟨p, hp, q, hq, e⟩ h1
  interval_cases i <;> cases U <;> cases V
  exacts [place000, place001, place010, place011, place100, place101, place110, place111]

/-- points on an `ac`-cycle -/
theorem pwF {u u' d d' x : W} {n : ℤ} (hu : u = 1 ∨ u = s0) (hu' : u' = 1 ∨ u' = s0)
    (h15 : u = 1 → u' = 1 → ¬ Holds a b c 15) (h14 : u = s0 → u' = s0 → ¬ Holds a b c 14) (hd : d ∈ D cs) (hd' : d' ∈ D cs)
    (hx : x ∈ F cs) (h1 : π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n) : ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k := by
  obtain ⟨U, hU, h2⟩ := aifs hπ O X hgen hne hu
  obtain ⟨V, hV, h3⟩ := aifs hπ O X hgen hne hu'
  obtain ⟨p, hp, q, hq, i, hi, e⟩ := exF hπ O hx
  have k : ∀ {m}, (∃ ks, kindsOk m (placesOf i U V) ks = true) → (m = 0 ∨ ¬ Holds a b c m) →
      ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k := fun h h' =>
    core' hπ O X hgen hne hU hV h h' hd hd' ⟨p, hp, q, hq, e⟩ h1
  interval_cases i <;> cases U <;> cases V
  exacts [k place000 (Or.inl rfl), k place001 (Or.inl rfl), k place010 (Or.inl rfl), k place011 (Or.inl rfl),
    k place100 (Or.inl rfl), k place101 (Or.inl rfl), k place110 (Or.inl rfl), k place111 (Or.inl rfl),
    k place200 (Or.inr (h15 (by simpa using h2) (by simpa using h3))), k place201 (Or.inl rfl), k place210 (Or.inl rfl),
    k place211 (Or.inr (h14 (by simpa using h2) (by simpa using h3)))]

omit [DecidableEq G] X hgen hne hπ in
lemma three_le : 3 ≤ orderOf (turn a b c) := by
  have h := fun {w} => runW_spec O (R := []) (w := w) (by simp) order_ok
  have e : ev a b c tw = turn a b c := ev_tw
  by_contra h3
  have h0 := orderOf_pos (turn a b c)
  have h4 := pow_orderOf_eq_one (turn a b c)
  interval_cases h5 : orderOf (turn a b c)
  · exact h (w := tw) (by simp) (by rw [e]; simpa using h4)
  · exact h (w := tw ++ tw) (by simp) (by rw [ev_append, e, ← pow_two]; exact h4)

theorem ps_of (L : Loop a b c χ) : Ps cs a b c χ π where
  L := L
  πa := hπ 0
  πb := hπ 1
  πc := hπ 2
  free := O.free
  hk' := three_le O
  pwT u u' d d' x n h1 h2 h3 h4 h5 h6 := pwT hπ O X hgen hne h1 h2 h3 h4 h5 h6

end

end OrderFive

#print axioms OrderFive.ps_of
#print axioms OrderFive.pwF
