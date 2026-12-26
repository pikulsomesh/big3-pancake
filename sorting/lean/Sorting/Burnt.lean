import Sorting.Plain

/-!
# Burnt stacks: the fewest Big-3 flips, up to `O(n log² n)`

Main result: `Big3Sort.burnt_bounds`. A burnt stack is a list of the integers `±1, …, ±n`, one sign for
each size; a negative number is a pancake with its burnt side up. The definitions to read are `bflip`,
`IsBurntStack`, `SortsBurnt`, `fewestBurntFlips` and `fewestC`.
-/

namespace Big3Sort
open List Letter

/-- `bflip k p` turns over the top `k` pancakes: their order and all their signs are reversed. -/
def bflip (k : ℕ) (p : List ℤ) : List ℤ := (p.take k).reverse.map (- ·) ++ p.drop k

/-- The sorted burnt stack `1, 2, …, n`, all burnt sides down. -/
def burntSorted (n : ℕ) : List ℤ := (List.range' 1 n).map (↑)

/-- A burnt stack of `n` pancakes: the sizes are `1, …, n` in some order, the signs are free. -/
def IsBurntStack (n : ℕ) (p : List ℤ) : Prop := p.map Int.natAbs ~ range' 1 n

/-- The flip lengths `w`, all equal to `n`, `n - 1` or `n - 2`, sort the burnt stack `p`. -/
def SortsBurnt (n : ℕ) (p : List ℤ) (w : List ℕ) : Prop :=
  (∀ k ∈ w, k = n ∨ k = n - 1 ∨ k = n - 2) ∧ w.foldl (fun q k => bflip k q) p = burntSorted n

/-- `d(p)`: the least number of burnt Big-3 flips that sort `p`. -/
noncomputable def fewestBurntFlips (n : ℕ) (p : List ℤ) : ℕ :=
  sInf {d | ∃ w, SortsBurnt n p w ∧ w.length = d}

/-- `S*(p)`: the least number of flips of length `n - 2` in any sort of `p`. -/
noncomputable def fewestC (n : ℕ) (p : List ℤ) : ℕ := sInf {c | ∃ w, SortsBurnt n p w ∧ w.count (n - 2) = c}

theorem bflip_foldl {n : ℕ} (p : List ℤ) (v : List Letter) :
    (v.map (Letter.len n)).foldl (fun q k => bflip k q) p = gflips (- ·) n p v := foldl_len p v

theorem count_len {n : ℕ} (hn : 3 ≤ n) (v : List Letter) : (v.map (Letter.len n)).count (n - 2) = v.count C := by
  have h : Function.Injective (Letter.len n) := by
    intro a b h; cases a <;> cases b <;> simp [Letter.len] at h ⊢ <;> omega
  exact count_map_of_injective v _ h C

/-- The sorted burnt circle on the line: `1, …, n, -1, …, -n`, repeated. -/
def burntT (n : ℕ) (x : ℤ) : ℤ := if x / n % 2 = 0 then x % n + 1 else -(x % n + 1)

theorem div_add_n {n : ℕ} (hn : 3 ≤ n) (x : ℤ) : (x + n) / n = x / n + 1 := by
  have := fl_add_mul (n := n) (by omega) x 1; rwa [mul_one] at this

theorem burntT_line {n : ℕ} (hn : 3 ≤ n) : Line n 2 (- ·) (burntT n) := by
  refine ⟨hn, .inr rfl, fun x => neg_neg x, fun x => ?_, fun x y => ?_⟩
  · simp only [burntT, div_add_n hn, Int.add_emod_right]
    split_ifs <;> first | rfl | omega
  have a := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
  have b := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
  have a' := Int.mul_ediv_add_emod x n
  have b' := Int.mul_ediv_add_emod y n
  constructor
  · intro h
    have h1 : x % n = y % n ∧ x / n % 2 = y / n % 2 := by
      simp only [burntT] at h; split_ifs at h <;> omega
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ x / n - y / n := by omega
    refine ⟨k, ?_⟩
    have : x - y = n * (x / n - y / n) := by rw [mul_sub]; linarith [h1.1]
    rw [this, hk]; ring
  · rintro ⟨k, hk⟩
    have hx : x = y + n * (2 * k) := by linarith
    have h1 : x % n = y % n := by rw [hx, Int.add_mul_emod_self_left]
    have h2 : x / n = y / n + 2 * k := by rw [hx]; exact fl_add_mul (by omega) _ _
    simp only [burntT, h1, h2, Int.add_mul_emod_self_left]

theorem burntT_sorted {n : ℕ} : sortedOf n (burntT n) = burntSorted n := by
  apply ext_getElem
  · simp [sortedOf, burntSorted]
  · intro i h1 h2
    simp only [sortedOf, length_map, length_range] at h1
    have a : (i : ℤ) % n = i := Int.emod_eq_of_lt (by omega) (by omega)
    have b : (i : ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [sortedOf, burntSorted, burntT, a, b]; omega

/-- The circle of a burnt stack on the line. -/
def burntF (n : ℕ) (p : List ℤ) (x : ℤ) : ℤ :=
  if x / n % 2 = 0 then p.getD (x % n).toNat 0 else -p.getD (x % n).toNat 0

theorem burntF_read {n : ℕ} {p : List ℤ} (hp : p.length = n) : rd n (burntF n p, -1, true) = p := by
  apply ext_getElem
  · simp [rd, hp]
  · intro i h1 h2
    have a : (i : ℤ) % n = i := Int.emod_eq_of_lt (by omega) (by omega)
    have b : (i : ℤ) / n = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [rd, burntF, a, b, h2]

theorem burntF_tw {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} : Tw n (- ·) (burntF n p) := fun x => by
  simp only [burntF, div_add_n hn, Int.add_emod_right]
  split_ifs <;> first | rfl | omega

/-- Where the pancake at place `r < n` of `p` goes in the sorted circle `1, …, n, -1, …, -n`. -/
def burntTarget (n : ℕ) (p : List ℤ) (r : ℤ) : ℤ :=
  |p.getD r.toNat 0| - 1 + if p.getD r.toNat 0 < 0 then (n : ℤ) else 0

theorem burnt_abs {n : ℕ} {p : List ℤ} (hp : IsBurntStack n p) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < n) :
    1 ≤ |p.getD r.toNat 0| ∧ |p.getD r.toNat 0| ≤ n := by
  have hl : p.length = n := by simpa using hp.length_eq
  have h2 : r.toNat < p.length := by omega
  have := hp.mem_iff.1 (mem_map_of_mem (f := Int.natAbs) (getElem_mem h2))
  rw [getD_lt h2, Int.abs_eq_natAbs]
  simp only [mem_range'_1] at this; omega

theorem burnt_target_inj {n : ℕ} {p : List ℤ} (hp : IsBurntStack n p) (r s : ℤ) (h0 : 0 ≤ r)
    (h1 : r < n) (h2 : 0 ≤ s) (h3 : s < n) (h4 : (n : ℤ) ∣ burntTarget n p r - burntTarget n p s) : r = s := by
  have hl : p.length = n := by simpa using hp.length_eq
  have hd : (p.map Int.natAbs).Nodup := hp.nodup_iff.2 nodup_range'
  have a := burnt_abs hp h0 h1
  have b := burnt_abs hp h2 h3
  have h5 : (n : ℤ) ∣ (|p.getD r.toNat 0| - 1) - (|p.getD s.toNat 0| - 1) := by
    simp only [burntTarget] at h4
    generalize |p.getD r.toNat 0| = u at *
    generalize |p.getD s.toNat 0| = v at *
    split_ifs at h4
    · convert h4 using 1; ring
    · have := dvd_sub h4 (dvd_refl (n : ℤ)); convert this using 1; ring
    · have := dvd_add h4 (dvd_refl (n : ℤ)); convert this using 1; ring
    · convert h4 using 1; ring
  have : |p.getD r.toNat 0| = |p.getD s.toNat 0| := by
    by_contra q
    exact not_dvd_window (c := 0) (n := n) (by omega) (by omega) (by omega) h5
  rw [getD_lt (by omega), getD_lt (by omega), Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  have h6 : (p.map Int.natAbs)[r.toNat]'(by simp; omega) = (p.map Int.natAbs)[s.toNat]'(by simp; omega) := by
    simp only [getElem_map]; exact_mod_cast this
  rw [hd.getElem_inj_iff] at h6
  omega

/-- The first lift: every pancake goes to its nearest target to the right of the window's start. -/
def burntLift (n : ℕ) (p : List ℤ) (x : ℤ) : ℤ := burntTarget n p (x % n) + n * (x / n)

theorem burntLift_aff {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : IsBurntStack n p) : Aff n (burntLift n p) :=
  aff_of_window (n := n) (by omega) (burntTarget n p) (burnt_target_inj hp)

theorem burnt_value {n : ℕ} (hn : 3 ≤ n) (u x : ℤ) (a : 1 ≤ |u| ∧ |u| ≤ n) :
    (if x / n % 2 = 0 then u else -u) =
      if ((|u| - 1 + if u < 0 then (n : ℤ) else 0) / n + x / n) % 2 = 0 then
        (|u| - 1 + if u < 0 then (n : ℤ) else 0) % n + 1
      else -((|u| - 1 + if u < 0 then (n : ℤ) else 0) % n + 1) := by
  by_cases q : u < 0
  · have e1 : (|u| - 1 + (n : ℤ)) % n = |u| - 1 := by
      rw [Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : (|u| - 1 + (n : ℤ)) / n = 1 := by
      rw [div_add_n hn, Int.ediv_eq_zero_of_lt (by omega) (by omega)]; rfl
    simp only [q, ite_true, e1, e2]
    have := abs_of_neg q
    split_ifs <;> omega
  · have e1 : (|u| - 1 + 0) % n = |u| - 1 := by
      rw [add_zero]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : (|u| - 1 + 0) / (n : ℤ) = 0 := by
      rw [add_zero, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    simp only [q, ite_false, e1, e2]
    have := abs_of_nonneg (by omega : 0 ≤ u)
    split_ifs <;> omega

theorem burntLift_eq {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : IsBurntStack n p) :
    burntF n p = fun x => burntT n (burntLift n p x) := by
  funext x
  have a := burnt_abs hp (Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)) (Int.emod_lt_of_pos x (by omega))
  simp only [burntT, burntLift, Int.add_mul_emod_self_left]
  rw [fl_add_mul (by omega : (0 : ℤ) < n)]
  exact burnt_value hn _ _ a

/-- The bounds with everything that the proof gives; `m` is `S*(p)`. -/
theorem burnt_core {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : IsBurntStack n p) :
    ∃ m : ℕ, fewestC n p = m ∧
      (∃ T0 e, Two (burntT n) T0 ∧ Best n 2 e ∧ burntF n p = (fun x => T0 (e x)) ∧ N n e = 2 * m) ∧
      (∀ T1 e1, Two (burntT n) T1 → Aff n e1 → burntF n p = (fun x => T1 (e1 x)) → 2 * (m : ℤ) ≤ N n e1) ∧
      (∃ w, SortsBurnt n p w ∧ w.length ≤ 2 * m + 172 * Nat.clog 2 n ^ 2 * n ∧ w.count (n - 2) = m) ∧
      ∀ w, SortsBurnt n p w → 2 * m ≤ w.length + 1 := by
  have hT := burntT_line hn
  have hl : p.length = n := by simpa using hp.length_eq
  obtain ⟨m, T0, e, h0, h1, h2, h3, h4, ⟨v, v1, v2, v3⟩, h6⟩ := main_bounds hT (Nat.clog 2 n)
    (Nat.le_pow_clog (by omega) n) (burntF_tw hn) ⟨_, burntLift_aff hn hp, burntLift_eq hn hp⟩
  rw [burntF_read hl, burntT_sorted] at v1 h6
  have hs : SortsBurnt n p (v.map (Letter.len n)) := ⟨lengths_ok v, by rw [bflip_foldl, v1]⟩
  have hc : (v.map (Letter.len n)).count (n - 2) = m := by rw [count_len hn, v3]
  refine ⟨m, le_antisymm (Nat.sInf_le ⟨_, hs, hc⟩) ?_, ⟨T0, e, h0, h1, h2, h3⟩, h4,
    ⟨_, hs, by simpa using v2, hc⟩, fun w ⟨a, b⟩ => ?_⟩
  · refine le_csInf ⟨m, _, hs, hc⟩ ?_
    rintro m' ⟨w, ⟨a, b⟩, rfl⟩
    obtain ⟨v', rfl⟩ := letters_of_lengths w a
    rw [bflip_foldl] at b
    rw [count_len hn]
    exact (h6 v' b).1
  · obtain ⟨v', rfl⟩ := letters_of_lengths w a
    rw [bflip_foldl] at b
    simpa using (h6 v' b).2

/-- **Near-optimal Big-3 sorting of burnt stacks.** Every burnt stack `p` of `n ≥ 3` pancakes can be sorted,
and `2 S*(p) - 1 ≤ d(p) ≤ 2 S*(p) + 172 n (log₂ n)²`, with the logarithm rounded up. -/
theorem burnt_bounds {n : ℕ} (hn : 3 ≤ n) {p : List ℤ} (hp : IsBurntStack n p) :
    (∃ w, SortsBurnt n p w ∧ w.length = fewestBurntFlips n p) ∧
    (∃ w, SortsBurnt n p w ∧ w.count (n - 2) = fewestC n p) ∧
    2 * fewestC n p ≤ fewestBurntFlips n p + 1 ∧
    fewestBurntFlips n p ≤ 2 * fewestC n p + 172 * n * Nat.clog 2 n ^ 2 := by
  obtain ⟨m, h1, _, _, ⟨w, h3, h4, h4'⟩, h5⟩ := burnt_core hn hp
  have hs : fewestBurntFlips n p ∈ {d | ∃ w, SortsBurnt n p w ∧ w.length = d} := Nat.sInf_mem ⟨_, w, h3, rfl⟩
  have hle : fewestBurntFlips n p ≤ w.length := Nat.sInf_le ⟨w, h3, rfl⟩
  obtain ⟨w', a, b⟩ := hs
  rw [h1]
  exact ⟨⟨w', a, b⟩, ⟨w, h3, h4'⟩, by rw [← b]; exact h5 w' a, hle.trans (h4.trans (le_of_eq (by ring)))⟩

end Big3Sort

#print axioms Big3Sort.burnt_bounds
