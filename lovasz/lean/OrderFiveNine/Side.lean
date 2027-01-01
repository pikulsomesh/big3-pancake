import OrderFiveNine.Cut
import OrderFiveNine.Place
import Explicit.Main

/-! From the lists of places to the conditions of `Explicit/Transfer.lean`: two places of the loop `(abac)ᵏ` are as far
apart as in `Δ`, except for the words of the list `P` that are powers of `abac` (section 5 of `ORDER59.md`). -/

namespace OrderFiveNine

universe u

open Tits HardCase Tiling OrderSix
open OrderFive (aif tpow ev_tpow)

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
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
variable (hπ : ∀ i, π (cs.simple i) = ![a, b, c] i) (O : OkS a b c l m)
include hπ O

lemma okW : TheoremD.Invs s0 s1 s2 ∧ orderOf (s0 * s2) = l ∧ orderOf (s1 * s2) = m ∧ (s0 * s1) ^ 3 = 1 := by
  have I := O.I
  have h0 : π s0 = a := hπ 0
  have h1 : π s1 = b := hπ 1
  have h2 : π s2 = c := hπ 2
  have ho : ∀ {x y : W} {x' y' : G} {n : ℕ}, π x = x' → π y = y' → orderOf (x' * y') = n → (x * y) ^ n = 1 → orderOf (x * y) = n := by
    intro x y x' y' n hx hy h h'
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

lemma baseW : ∀ w ∈ base l m, E[w] = 1 := by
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

lemma exD {d : W} (hd : d ∈ D cs) : ∃ i < 2 * m, E[dw i] = d := by
  obtain ⟨I, -, h2, -⟩ := okW hπ O
  have := exists_dw I (a := s0) (by rw [h2]; omega) hd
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

/-- an element of `⟨a, c⟩` is `d xᵢ e` with `d, e ∈ {1, c}`, `xᵢ ∈ {1, a, aca, acaca, acacaca}`; if `|ac| = 5` only the
first three are needed -/
lemma exF {x : W} (hx : x ∈ F cs) : ∃ d ∈ D cs, ∃ e ∈ D cs, ∃ i < (l + 1) / 2, x = d * E[mid i] * e := by
  obtain ⟨I, h2, -, -⟩ := okW hπ O
  have hc := cD cs
  have h1 : (1 : W) ∈ D cs := one_mem _
  have ia : s0⁻¹ = s0 := inv_eq_of_mul_eq_one_left I.a2
  have ic : s2⁻¹ = s2 := inv_eq_of_mul_eq_one_left I.c2
  have a2 : ∀ x, s0 * (s0 * x) = x := fun x => by rw [← mul_assoc, I.a2, one_mul]
  have c2 : ∀ x, s2 * (s2 * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
  have h5 := pow_orderOf_eq_one (s0 * s2)
  rw [h2] at h5
  suffices h : ∃ d, (d = 1 ∨ d = s2) ∧ ∃ e ∈ D cs, ∃ i < (l + 1) / 2, x = d * (E[mid i] * e) by
    obtain ⟨d, hd, e, he, i, hi, h⟩ := h
    exact ⟨d, hd.elim (fun h => h ▸ h1) (fun h => h ▸ hc), e, he, i, hi, by rw [h, mul_assoc]⟩
  have hl2 : 3 ≤ (l + 1) / 2 := by rcases O.l57 with h | h <;> omega
  have ka : ∀ x, (∃ d, (d = 1 ∨ d = s2) ∧ ∃ e ∈ D cs, ∃ i < (l + 1) / 2, x = d * (E[mid i] * e)) →
      ∃ d, (d = 1 ∨ d = s2) ∧ ∃ e ∈ D cs, ∃ i < (l + 1) / 2, s0 * x = d * (E[mid i] * e) := by
    rintro x ⟨d, hd, e, he, i, hi, rfl⟩
    have hi4 : i < 5 := by rcases O.l57 with h | h <;> omega
    rcases hd with rfl | rfl
    · interval_cases i
      · exact ⟨1, Or.inl rfl, e, he, 1, by omega, by simp [mid, ev_cons]⟩
      · exact ⟨1, Or.inl rfl, e, he, 0, by omega, by simp [mid, ev_cons, a2]⟩
      · exact ⟨s2, Or.inr rfl, e, he, 1, by omega, by simp [mid, ev_cons, a2, mul_assoc]⟩
      · exact ⟨s2, Or.inr rfl, e, he, 2, by omega, by simp [mid, ev_cons, a2, mul_assoc]⟩
      · exact ⟨s2, Or.inr rfl, e, he, 3, by omega, by simp [mid, ev_cons, a2, mul_assoc]⟩
    · rcases O.l57 with hl' | hl'
      · -- `|ac| = 5`
        replace h5 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq (h2.trans hl'))
        have hi3 : i < 3 := by omega
        clear hi hi4
        have h6 : ∀ y, s0 * (s2 * (s0 * (s2 * (s0 * y)))) = s2 * (s0 * (s2 * (s0 * (s2 * y)))) := by
          intro y
          have h7 : s0 * s2 * (s0 * s2) * s0 * (s2 * (s0 * s2) * (s0 * s2)) = 1 := by
            rw [← h5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          have h8 := eq_inv_of_mul_eq_one_left h7
          simp only [mul_inv_rev, ia, ic, mul_assoc] at h8
          calc _ = (s0 * (s2 * (s0 * (s2 * s0)))) * y := by simp only [mul_assoc]
            _ = _ := by rw [h8]; simp only [mul_assoc]
        interval_cases i
        · exact ⟨1, Or.inl rfl, s2 * e, mul_mem hc he, 1, by omega, by simp [mid, ev_cons]⟩
        · exact ⟨1, Or.inl rfl, e, he, 2, by omega, by simp [mid, ev_cons, mul_assoc]⟩
        · exact ⟨s2, Or.inr rfl, s2 * e, mul_mem hc he, 2, by omega, by simp [mid, ev_cons, mul_assoc, h6]⟩
      · -- `|ac| = 9`
        replace h5 := orderOf_dvd_iff_pow_eq_one.1 (dvd_of_eq (h2.trans hl'))
        clear hi
        have h6 : ∀ y, s0 * (s2 * (s0 * (s2 * (s0 * (s2 * (s0 * (s2 * (s0 * y)))))))) =
            s2 * (s0 * (s2 * (s0 * (s2 * (s0 * (s2 * (s0 * (s2 * y)))))))) := by
          intro y
          have h7 : s0 * s2 * (s0 * s2) * (s0 * s2) * (s0 * s2) * s0 * (s2 * (s0 * s2) * (s0 * s2) * (s0 * s2) * (s0 * s2)) = 1 := by
            rw [← h5]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          have h8 := eq_inv_of_mul_eq_one_left h7
          simp only [mul_inv_rev, ia, ic, mul_assoc] at h8
          calc _ = (s0 * (s2 * (s0 * (s2 * (s0 * (s2 * (s0 * (s2 * s0)))))))) * y := by simp only [mul_assoc]
            _ = _ := by rw [h8]; simp only [mul_assoc]
        interval_cases i
        · exact ⟨1, Or.inl rfl, s2 * e, mul_mem hc he, 1, by omega, by simp [mid, ev_cons]⟩
        · exact ⟨1, Or.inl rfl, e, he, 2, by omega, by simp [mid, ev_cons, mul_assoc]⟩
        · exact ⟨1, Or.inl rfl, e, he, 3, by omega, by simp [mid, ev_cons, mul_assoc]⟩
        · exact ⟨1, Or.inl rfl, e, he, 4, by omega, by simp [mid, ev_cons, mul_assoc]⟩
        · exact ⟨s2, Or.inr rfl, s2 * e, mul_mem hc he, 4, by omega, by simp [mid, ev_cons, mul_assoc, h6]⟩
  have kc : ∀ x, (∃ d, (d = 1 ∨ d = s2) ∧ ∃ e ∈ D cs, ∃ i < (l + 1) / 2, x = d * (E[mid i] * e)) →
      ∃ d, (d = 1 ∨ d = s2) ∧ ∃ e ∈ D cs, ∃ i < (l + 1) / 2, s2 * x = d * (E[mid i] * e) := by
    rintro x ⟨d, rfl | rfl, e, he, i, hi, rfl⟩
    · exact ⟨s2, Or.inr rfl, e, he, i, hi, by rw [one_mul]⟩
    · exact ⟨1, Or.inl rfl, e, he, i, hi, by rw [c2, one_mul]⟩
  replace hx : x ∈ Subgroup.closure {s0, s2} := hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨1, Or.inl rfl, 1, h1, 0, by omega, by simp [mid]⟩
  | mul_left y hy x _ h => rcases hy with rfl | rfl; exacts [ka x h, kc x h]
  | inv_mul_cancel y hy x _ h =>
    rcases hy with rfl | rfl
    · rw [ia]; exact ka x h
    · rw [ic]; exact kc x h
end

/-! ### The conditions on places -/

section
variable {P : List (List ℕ)} {tg : ℕ → Bool → Bool → List ℕ}
variable (hP : TagsOk l m P tg) (hπ : ∀ i, π (cs.simple i) = ![a, b, c] i) (O : OkS a b c l m) (X : Odd3 χ a b c)
include hP hπ O X

lemma core {x : ℕ} (hx : x < (l + 1) / 2) {u v : Bool} (hr : ∀ r, Holds P a b c r → r + 2 ∉ tg x u v)
    {d d' : W} (hd : d ∈ D cs) (hd' : d' ∈ D cs) {n : ℤ}
    (h1 : π (E[aif u] * d * E[mid x] * d' * E[aif v]) = turn a b c ^ n) :
    ∃ k : ℤ, E[aif u] * d * E[mid x] * d' * E[aif v] = tau cs ^ k := by
  have I := (okW hπ O).1
  have p := O.pos
  obtain ⟨i, j, hi, hj, e⟩ : ∃ i j, i < 2 * m ∧ (if x = 0 then j = 0 else j < 2 * m) ∧
      E[placeW x u v i j] = E[aif u] * d * E[mid x] * d' * E[aif v] := by
    by_cases hx : x = 0
    · subst hx
      obtain ⟨i, hi, e⟩ := exD hπ O (mul_mem hd hd')
      refine ⟨i, 0, hi, by simp, ?_⟩
      have h0 : E[dw 0] = 1 := by simp [ev_dw]
      simp only [placeW, ev_append, e, h0, mid, ev_nil, one_mul, mul_one, mul_assoc]
    · obtain ⟨i, hi, rfl⟩ := exD hπ O hd
      obtain ⟨j, hj, rfl⟩ := exD hπ O hd'
      exact ⟨i, j, hi, by simpa [hx] using hj, by simp only [placeW, ev_append, mul_assoc]⟩
  rw [← e] at h1 ⊢
  rw [map_ev π (hπ 0) (hπ 1) (hπ 2)] at h1
  obtain ⟨ks, h⟩ := hP x hx u v
  rcases kinds_spec I.a2 I.b2 I.c2 (baseW hπ O) (fun s k => ev_tpow I s k) O X h (placesOf_get hi hj) placeW_lt h1 with h | ⟨r, h2, h⟩
  · exact h.2
  · refine (hr r h ?_).elim
    rw [← h2, List.getD_eq_getElem?_getD]
    cases h3 : (tg x u v)[pos m x i j]? with
    | none => rw [List.getD_eq_getElem?_getD, h3] at h2; simp at h2
    | some t => exact List.mem_of_getElem? h3

/-- the common form of the conditions -/
lemma core' {u u' d d' x : W} {n : ℤ} {U V : Bool} {i : ℕ} (hi : i < (l + 1) / 2) (hu : E[aif U] = u) (hu' : E[aif V] = u')
    (hr : ∀ r, Holds P a b c r → r + 2 ∉ tg i U V)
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
  exact core hP hπ O X hi hr (mul_mem hd hp) (mul_mem hq (inv_mem hd')) h1

omit hP hπ O X in
lemma aifs {u : W} (hu : u = 1 ∨ u = s0) : ∃ U, E[aif U] = u := by
  rcases hu with rfl | rfl
  exacts [⟨false, by simp [aif]⟩, ⟨true, by simp [aif, ev_cons]⟩]

/-- points on a hexagon -/
theorem pwT (hr : ∀ r, Holds P a b c r → ∀ i < 2, ∀ u v, r + 2 ∉ tg i u v)
    {u u' d d' x : W} {n : ℤ} (hu : u = 1 ∨ u = s0) (hu' : u' = 1 ∨ u' = s0) (hd : d ∈ D cs) (hd' : d' ∈ D cs)
    (hx : x ∈ T cs) (h1 : π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n) : ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k := by
  obtain ⟨U, hU⟩ := aifs hu
  obtain ⟨V, hV⟩ := aifs hu'
  obtain ⟨p, hp, q, hq, i, hi, e⟩ := exT hπ O hx
  exact core' hP hπ O X (by rcases O.l57 with h | h <;> omega) hU hV (fun r h => hr r h i hi U V) hd hd' ⟨p, hp, q, hq, e⟩ h1

/-- points on an `ac`-cycle -/
theorem pwF (hr : ∀ r, Holds P a b c r → ∀ i u v, r + 2 ∉ tg i u v)
    {u u' d d' x : W} {n : ℤ} (hu : u = 1 ∨ u = s0) (hu' : u' = 1 ∨ u' = s0) (hd : d ∈ D cs) (hd' : d' ∈ D cs)
    (hx : x ∈ F cs) (h1 : π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n) : ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k := by
  obtain ⟨U, hU⟩ := aifs hu
  obtain ⟨V, hV⟩ := aifs hu'
  obtain ⟨p, hp, q, hq, i, hi, e⟩ := exF hπ O hx
  exact core' hP hπ O X hi hU hV (fun r h => hr r h i U V) hd hd' ⟨p, hp, q, hq, e⟩ h1

/-- the loop satisfies the conditions, if no word holds that puts two points on a hexagon -/
theorem ps_of [Finite G] (hr : ∀ r, Holds P a b c r → ∀ i < 2, ∀ u v, r + 2 ∉ tg i u v)
    (L : Loop a b c χ) (h3 : 3 ≤ orderOf (turn a b c)) : Ps cs a b c χ π where
  L := L
  πa := hπ 0
  πb := hπ 1
  πc := hπ 2
  free := O.free
  hk' := h3
  pwT _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 := pwT hP hπ O X hr h1 h2 h3 h4 h5 h6
end

/-- `t` and `t²` are not 1 -/
def ordW : List (List (List ℕ)) := [[[0, 1, 0, 2]], [[0, 1, 0, 2, 0, 1, 0, 2]]]

lemma three_le [Finite G] (O : OkS a b c l m) (h : ∃ cs, runL l m [] ordW cs = true) : 3 ≤ orderOf (turn a b c) := by
  have h0 := orderOf_pos (turn a b c)
  have h4 := pow_orderOf_eq_one (turn a b c)
  by_contra h3
  interval_cases h5 : orderOf (turn a b c)
  · refine runL_spec O.toOk h (by simp) (List.mem_cons_self ..) fun v hv => ?_
    rw [List.mem_singleton.1 hv]; simpa [ev_cons, turn, mul_assoc] using h4
  · refine runL_spec O.toOk h (by simp) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) fun v hv => ?_
    rw [List.mem_singleton.1 hv]; simpa [ev_cons, turn, mul_assoc, pow_two] using h4

end OrderFiveNine
