import DenseSharp.AlgLocal

/-! The tables for the odd primes below `101`, and the bounds
`HM m ≤ 1.04·10^15`, `HP m ≤ 1.538·10^6` for odd `m`. -/

namespace DenseSharp

open Finset

/-- Entries `(p, a, b, e1, c)`: `a⁵ ≤ p b⁵`, and the local bound `c/100` for `HM` at `p^k`. -/
def tabM : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 1245, 1000, 11, 77475), (5, 1379, 1000, 7, 13147), (7, 1475, 1000, 6, 5031),
   (11, 1615, 1000, 5, 1983), (13, 1670, 1000, 4, 1533), (17, 1762, 1000, 4, 1004),
   (19, 1801, 1000, 4, 842), (23, 1872, 1000, 4, 616), (29, 1961, 1000, 3, 421),
   (31, 1987, 1000, 3, 378), (37, 2058, 1000, 3, 284), (41, 2101, 1000, 3, 240),
   (43, 2121, 1000, 3, 222), (47, 2159, 1000, 3, 192), (53, 2212, 1000, 3, 157),
   (59, 2260, 1000, 3, 132), (61, 2275, 1000, 3, 125), (67, 2318, 1000, 3, 107),
   (71, 2345, 1000, 3, 100), (73, 2358, 1000, 3, 100), (79, 2396, 1000, 3, 100),
   (83, 2420, 1000, 3, 100), (89, 2454, 1000, 3, 100), (97, 2496, 1000, 3, 100)]

/-- The same for `HP`. -/
def tabP : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 1245, 1000, 9, 1363), (5, 1379, 1000, 6, 720), (7, 1475, 1000, 5, 521),
   (11, 1615, 1000, 4, 324), (13, 1670, 1000, 4, 293), (17, 1762, 1000, 3, 252),
   (19, 1801, 1000, 3, 237), (23, 1872, 1000, 3, 211), (29, 1961, 1000, 3, 182),
   (31, 1987, 1000, 3, 175), (37, 2058, 1000, 3, 157), (41, 2101, 1000, 3, 146),
   (43, 2121, 1000, 3, 142), (47, 2159, 1000, 3, 134), (53, 2212, 1000, 3, 124),
   (59, 2260, 1000, 2, 116), (61, 2275, 1000, 2, 113), (67, 2318, 1000, 2, 107),
   (71, 2345, 1000, 2, 103), (73, 2358, 1000, 2, 101), (79, 2396, 1000, 2, 100),
   (83, 2420, 1000, 2, 100), (89, 2454, 1000, 2, 100), (97, 2496, 1000, 2, 100)]

/-- The check of one entry, for the exponents `kt` of `τ₂` and `j` of `z`. -/
def okEntry (kt j : ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble (x.2.1 ^ 5) (x.1 * x.2.2.1 ^ 5) && Nat.blt 0 x.2.2.1 && Nat.blt 0 x.1 &&
  Nat.ble 100 x.2.2.2.2 && Nat.blt x.1 101 &&
  chk kt j x.2.1 x.2.2.1 (x.1 - 1) x.1 x.2.2.2.1 x.2.2.2.2 100

/-- Every odd prime below `101` has an entry. -/
def covers (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range 101).all fun p => !(decide (Nat.Prime p)) || p == 2 || t.any (·.1 == p)

lemma tabM_ok : tabM.all (okEntry 4 3) = true := by decide
lemma tabP_ok : tabP.all (okEntry 0 2) = true := by decide
set_option maxRecDepth 20000 in
lemma tabM_covers : covers tabM = true := by decide
set_option maxRecDepth 20000 in
lemma tabP_covers : covers tabP = true := by decide
lemma big_ok : chk 4 3 5 2 1 1 3 1 1 = true ∧ chk 0 2 5 2 1 1 2 1 1 = true := by decide

/-- The local constant (times `100`) of a prime. -/
def cn (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (p : ℕ) : ℕ := ((t.find? (·.1 == p)).map (·.2.2.2.2)).getD 100

lemma loc_bound (kt j : ℕ) (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hok : t.all (okEntry kt j) = true)
    (hcov : covers t = true) (hbig : chk kt j 5 2 1 1 3 1 1 = true ∨ chk kt j 5 2 1 1 2 1 1 = true)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    hloc kt j (zp p) (1 - 1 / (p : ℝ)) k ≤ (cn t p : ℝ) / 100 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have z0 := zp_nonneg p
  have q0 : 0 ≤ 1 - 1 / (p : ℝ) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    rw [sub_nonneg, div_le_one p0]; exact this
  cases hf : t.find? (·.1 == p) with
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hx1 : x.1 = p := by simpa using List.find?_some hf
    have hx2 := (List.all_eq_true.1 hok) x hx
    obtain ⟨p', a, b, e1, c⟩ := x
    simp only at hx1
    subst hx1
    simp only [okEntry, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hx2
    obtain ⟨⟨⟨⟨⟨h1, hb⟩, -⟩, -⟩, -⟩, hc⟩ := hx2
    have hc' := hc
    simp only [chk, Bool.and_eq_true, Nat.blt_eq] at hc'
    have ha : 0 < a := by omega
    have e : cn t p' = c := by simp [cn, hf]
    rw [e]
    refine chk_sound hc (by norm_num) hp.pos z0 (zp_le hp.pos ha hb h1) q0 (le_of_eq ?_) k
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp
  | none =>
    have hbig' : 101 ≤ p := by
      by_contra hlt
      push Not at hlt
      have := (List.all_eq_true.1 hcov) p (List.mem_range.2 hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq,
        List.any_eq_true] at this
      rcases this with (h | h) | ⟨y, hy, hy1⟩
      · exact h hp
      · exact h2 h
      · have := List.find?_eq_none.1 hf y hy
        simp [hy1] at this
    have e : cn t p = 100 := by simp [cn, hf]
    rw [e]
    have zb : zp p ≤ (2 : ℕ) / ((5 : ℕ) : ℝ) := zp_le hp.pos (by norm_num) (by norm_num) (by omega)
    have qb : 1 - 1 / (p : ℝ) ≤ ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      simp only [Nat.cast_one, div_one]; linarith
    rcases hbig with hb | hb
    · have := chk_sound hb (by norm_num) (by norm_num) z0 zb q0 qb k
      norm_num at this ⊢; exact this
    · have := chk_sound hb (by norm_num) (by norm_num) z0 zb q0 qb k
      norm_num at this ⊢; exact this

lemma one_le_cn (kt j : ℕ) (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hok : t.all (okEntry kt j) = true)
    (p : ℕ) : 1 ≤ (cn t p : ℝ) / 100 := by
  rw [le_div_iff₀ (by norm_num), one_mul]
  cases hf : t.find? (·.1 == p) with
  | some x =>
    have hx2 := (List.all_eq_true.1 hok) x (List.mem_of_find?_eq_some hf)
    simp only [okEntry, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hx2
    have e : cn t p = x.2.2.2.2 := by simp [cn, hf]
    rw [e]; exact_mod_cast hx2.1.1.2
  | none => simp [cn, hf]

lemma cn_big (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hok : ∀ x ∈ t, x.1 < 101) {p : ℕ} (hp : 101 ≤ p) :
    cn t p = 100 := by
  cases hf : t.find? (·.1 == p) with
  | some x =>
    have h1 := hok x (List.mem_of_find?_eq_some hf)
    have hx1 : x.1 = p := by simpa using List.find?_some hf
    omega
  | none => simp [cn, hf]

lemma keys_lt (kt j : ℕ) (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hok : t.all (okEntry kt j) = true) :
    ∀ x ∈ t, x.1 < 101 := by
  intro x hx
  have hx2 := (List.all_eq_true.1 hok) x hx
  simp only [okEntry, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hx2
  exact hx2.1.2

lemma prod_cn (t : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    ∏ p ∈ range 101, (cn t p : ℝ) / 100 = ((∏ p ∈ range 101, cn t p : ℕ) : ℝ) / 100 ^ 101 := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  push_cast; rfl

lemma prodM : ∏ p ∈ range 101, cn tabM p ≤ 1040 * 10 ^ 12 * 100 ^ 101 := by decide
lemma prodP : ∏ p ∈ range 101, cn tabP p ≤ 1538 * 10 ^ 3 * 100 ^ 101 := by decide

/-- `τ₂(m)⁴ ν(m)⁵ ≤ 1.04·10^15 m^(3/5)` for odd `m`. -/
theorem HM_le {m : ℕ} (hm : Odd m) : HM m ≤ 1040 * 10 ^ 12 := by
  have h := mult_bound HM (fun _ _ h => HM_mul h) (by simp [HM, nu_one, tau2_one])
    (fun p => (cn tabM p : ℝ) / 100) (one_le_cn 4 3 tabM tabM_ok) (range 101)
    (fun p _ _ hp => by
      rw [cn_big tabM (keys_lt 4 3 tabM tabM_ok) (by simpa using hp)]; norm_num)
    (fun p k hp h2 _ => ⟨HM_nonneg _, (HM_prime_pow hp k).trans
      (loc_bound 4 3 tabM tabM_ok tabM_covers (Or.inl big_ok.1) hp h2 k)⟩) hm
  refine h.trans ?_
  rw [prod_cn, div_le_iff₀ (by positivity)]
  exact_mod_cast prodM

/-- `ν(m)⁵ ≤ 1.538·10^6 m^(2/5)` for odd `m`. -/
theorem HP_le {m : ℕ} (hm : Odd m) : HP m ≤ 1538 * 10 ^ 3 := by
  have h := mult_bound HP (fun _ _ h => HP_mul h) (by simp [HP, nu_one])
    (fun p => (cn tabP p : ℝ) / 100) (one_le_cn 0 2 tabP tabP_ok) (range 101)
    (fun p _ _ hp => by
      rw [cn_big tabP (keys_lt 0 2 tabP tabP_ok) (by simpa using hp)]; norm_num)
    (fun p k hp h2 _ => ⟨HP_nonneg _, (HP_prime_pow hp k).le.trans
      (loc_bound 0 2 tabP tabP_ok tabP_covers (Or.inr big_ok.2) hp h2 k)⟩) hm
  refine h.trans ?_
  rw [prod_cn, div_le_iff₀ (by positivity)]
  exact_mod_cast prodP

end DenseSharp
