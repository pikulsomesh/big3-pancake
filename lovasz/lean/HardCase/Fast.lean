import HardCase.Mixing
import HardCase.ShortWords

/-! Theorem W1 of `lovasz/WIDER.md`: if random products of four blocks mix fast and no short good
word lies in `D = ⟨b, c⟩`, there is a word that meets the hypotheses of `short_walk_cycle`. -/

namespace HardCase

universe u

open Finset Mix
open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G}

lemma walk_add (x : ℕ → G) (m n : ℕ) :
    walk a x (m + n) = walk a x m * walk a (fun i => x (m + i)) n := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [← add_assoc, walk, ih, walk]; simp only [mul_assoc]

lemma walk_congr {x y : ℕ → G} {n : ℕ} (h : ∀ i < n, x i = y i) : walk a x n = walk a y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, walk, ih fun i hi => h i (by omega), h n (by omega)]

/-- The four blocks `bccccc, bcbccc, bccbcc, bcccbc`, by their letters. -/
def blockLetter (b c : G) (i : Fin 4) (s : ℕ) : G :=
  if s = 0 ∨ (i ≠ 0 ∧ s = i + 1) then b else c

/-- The block `a x₁ a x₂ ⋯ a x₆`. -/
def block (a b c : G) (i : Fin 4) : G := walk a (blockLetter b c i) 6

/-- The letters of a product of blocks, repeated periodically. -/
def word (b c : G) (l : List (Fin 4)) (n : ℕ) : G :=
  blockLetter b c (l.getD (n / 6 % l.length) 0) (n % 6)

/-- A word `a x₀ a x₁ ⋯ a xₙ₋₁` is good if `x` has values in `{b, c}` and no two consecutive `b`. -/
def GoodWord (b c : G) (x : ℕ → G) (n : ℕ) : Prop :=
  (∀ i < n, x i = b ∨ x i = c) ∧ (∀ i, i + 1 < n → x i = b → x (i + 1) = c) ∧
    ∀ i, i + 5 < n → ∃ j ≤ 5, x (i + j) = b

omit [Group G] in
lemma word_letters (l : List (Fin 4)) (n : ℕ) : word b c l n = b ∨ word b c l n = c := by
  unfold word blockLetter; split_ifs <;> simp

omit [Group G] in
lemma word_good (hbc : b ≠ c) (l : List (Fin 4)) (n : ℕ) (h : word b c l n = b) :
    word b c l (n + 1) = c := by
  unfold word blockLetter at *
  by_cases h1 : n % 6 = 5
  · rw [h1] at h
    exfalso
    revert h
    generalize l.getD (n / 6 % l.length) 0 = i
    fin_cases i <;> simp [hbc.symm]
  · have h2 : (n + 1) / 6 = n / 6 := by omega
    have h3 : (n + 1) % 6 = n % 6 + 1 := by omega
    rw [h2, h3]
    generalize l.getD (n / 6 % l.length) 0 = i at *
    generalize n % 6 = s at *
    split_ifs at h with h4
    · refine ite_eq_right ?_
      rcases h4 with rfl | ⟨h4, rfl⟩
      · rintro (h | ⟨h5, h6⟩)
        · omega
        · exact h5 (Fin.ext (by simp; omega))
      · rintro (h | ⟨h5, h6⟩) <;> omega
    · exact absurd h.symm hbc

omit [Group G] in
lemma word_run (l : List (Fin 4)) (n : ℕ) : ∃ j ≤ 5, word b c l (n + j) = b := by
  refine ⟨(6 - n % 6) % 6, by omega, ?_⟩
  unfold word blockLetter
  rw [show (n + (6 - n % 6) % 6) % 6 = 0 by omega]
  simp

lemma walk_word {l : List (Fin 4)} {q s : ℕ} (hq : q ≤ l.length) (hs : s ≤ 6)
    (h : 0 < s → q < l.length) : walk a (word b c l) (6 * q + s) =
      ((l.take q).map (block a b c)).prod * walk a (blockLetter b c (l.getD q 0)) s := by
  have key : ∀ q s, s ≤ 6 → (0 < s → q < l.length) →
      walk a (word b c l) (6 * q + s) =
        walk a (word b c l) (6 * q) * walk a (blockLetter b c (l.getD q 0)) s := by
    intro q s hs h
    rw [walk_add]
    congr 1
    refine walk_congr fun i hi => ?_
    have h1 : q < l.length := h (by omega)
    unfold word
    rw [show (6 * q + i) / 6 = q by omega, show (6 * q + i) % 6 = i by omega, Nat.mod_eq_of_lt h1]
  rw [key q s hs h]
  congr 1
  clear h hs s
  induction q with
  | zero => simp [walk]
  | succ q ih =>
    have h1 : q < l.length := by omega
    rw [show 6 * (q + 1) = 6 * q + 6 by ring, key q 6 le_rfl fun _ => h1, ih (by omega),
      List.take_succ_eq_append_getElem h1, List.map_append, List.prod_append]
    simp [block, List.getElem?_eq_getElem h1]

omit [Group G] in
lemma word_period (l : List (Fin 4)) (n : ℕ) : word b c l (6 * l.length + n) = word b c l n := by
  unfold word
  rw [show (6 * l.length + n) / 6 = l.length + n / 6 by omega, Nat.add_mod_left,
    show (6 * l.length + n) % 6 = n % 6 by omega]

/-- The product of a list of blocks. -/
def bprod (a b c : G) (l : List (Fin 4)) : G := (l.map (block a b c)).prod

lemma bprod_append (l l' : List (Fin 4)) : bprod a b c (l ++ l') = bprod a b c l * bprod a b c l' := by
  simp [bprod]
lemma bprod_cons (i : Fin 4) (l : List (Fin 4)) :
    bprod a b c (i :: l) = block a b c i * bprod a b c l := by
  simp [bprod]

/-- the walk inside a block -/
def part (a b c : G) (i : Fin 4) (s : ℕ) : G := walk a (blockLetter b c i) s

lemma walk_at (l l' : List (Fin 4)) (u : Fin 4) {s : ℕ} (hs : s ≤ 6) :
    walk a (word b c (l ++ u :: l')) (6 * l.length + s) = bprod a b c l * part a b c u s := by
  rw [walk_word (by simp) hs fun _ => by simp]
  simp [bprod, part]

/-- `L = log |G|` is large enough for the estimates. -/
lemma numbers {δ c₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc : 0 < c₀) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, C ≤ L → ∃ K : ℕ,
    δ ^ K ≤ Real.exp (-L) / 2 ∧ 8 * (12 * (K : ℝ) + 12) ≤ C * L ∧ 6 ≤ c₀ * L ∧
    9 * (12 * (K : ℝ) + 12) ^ 2 * δ ^ (⌊c₀ * L / 6⌋₊ - 1) < 1 := by
  set lam := -Real.log δ with hl
  have hlam : 0 < lam := by rw [hl, neg_pos]; exact Real.log_neg hδ hδ1
  have hexp : ∀ n : ℕ, δ ^ n = Real.exp (-(lam * n)) := fun n => by
    rw [hl, neg_mul, neg_neg, mul_comm, ← Real.log_pow, Real.exp_log (by positivity)]
  set M := 24 / lam + 24 with hM
  have hM0 : 0 < M := by positivity
  have hμ : 0 < lam * c₀ / 6 := by positivity
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (Filter.tendsto_id.const_mul_atTop hμ)
  have ht' := ht.const_mul (9 * M ^ 2 * Real.exp (2 * lam) / (lam * c₀ / 6) ^ 2)
  rw [mul_zero] at ht'
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (ht'.eventually_lt_const one_pos)
  refine ⟨max (max 1 L₀) (max (6 / c₀) (8 * M)), le_max_of_le_left (le_max_left _ _), ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := le_trans (le_max_of_le_left (le_max_left _ _)) hL
  have hL2 : L₀ ≤ L := le_trans (le_max_of_le_left (le_max_right _ _)) hL
  have hL3 : 6 / c₀ ≤ L := le_trans (le_max_of_le_right (le_max_left _ _)) hL
  have hL4 : 6 ≤ c₀ * L := by rw [div_le_iff₀ hc] at hL3; linarith
  have hK := Nat.le_ceil ((L + 1) / lam)
  have hK' := Nat.ceil_lt_add_one (a := (L + 1) / lam) (by positivity)
  set K := ⌈(L + 1) / lam⌉₊
  have hKM : 12 * (K : ℝ) + 12 ≤ M * L := by
    have h1 : (L + 1) / lam ≤ 2 * L / lam := by gcongr; linarith
    calc 12 * (K : ℝ) + 12 ≤ 12 * (2 * L / lam + 1) + 12 := by linarith
      _ ≤ 24 * L / lam + 24 * L := by
        have : 12 * (2 * L / lam) = 24 * L / lam := by ring
        linarith
      _ = _ := by rw [hM]; ring
  refine ⟨K, ?_, ?_, hL4, ?_⟩
  · rw [hexp]
    have h1 : L + 1 ≤ lam * K := by rw [div_le_iff₀ hlam] at hK; linarith
    have h2 : Real.exp (-(lam * K)) ≤ Real.exp (-L) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by have := Real.add_one_le_exp (1 : ℝ); linarith)
    calc _ ≤ _ := h2
      _ ≤ Real.exp (-L) * (1 / 2) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = _ := by ring
  · calc _ ≤ 8 * (M * L) := by linarith
      _ = 8 * M * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_right _ _)) (by linarith)
  · have h1 := Nat.lt_floor_add_one (c₀ * L / 6)
    have h2 : c₀ * L / 6 - 2 ≤ ((⌊c₀ * L / 6⌋₊ - 1 : ℕ) : ℝ) := by
      have : (⌊c₀ * L / 6⌋₊ : ℝ) ≤ ((⌊c₀ * L / 6⌋₊ - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : ⌊c₀ * L / 6⌋₊ ≤ ⌊c₀ * L / 6⌋₊ - 1 + 1)
      linarith
    have h3 : δ ^ (⌊c₀ * L / 6⌋₊ - 1) ≤ Real.exp (2 * lam) * Real.exp (-(lam * c₀ / 6 * L)) := by
      rw [hexp, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left h2 hlam.le
      nlinarith
    have h4 := hL₀ L hL2
    simp only [Function.comp, id] at h4
    calc _ ≤ 9 * (M * L) ^ 2 * (Real.exp (2 * lam) * Real.exp (-(lam * c₀ / 6 * L))) := by
          gcongr
      _ = _ := by field_simp
      _ < 1 := h4

section Count
variable [Fintype G] {G₀ : Subgroup G} (hU : ∀ i, block a b c i ∈ G₀) {δ : ℝ} (hδ : 0 < δ)
  (hδ1 : δ < 1) (h : Gap (fun i => (⟨block a b c i, hU i⟩ : G₀)) δ)
include hU hδ hδ1 h

/-- The probability that a word closes up and has two equal points at two given places. -/
lemma collision {D : Subgroup G} {l₁ l₂ l₃ K n : ℕ} (s₁ s₂ : ℕ)
    (h1 : K ≤ l₂ ∨ K ≤ l₁ + l₃) (hn : n ≤ l₂) (hn' : n ≤ l₁ + l₃) :
    E (l₁ + (1 + (l₂ + (1 + l₃)))) (fun l => if bprod a b c l = 1 ∧ ∃ L₁ L₂ L₃ : List (Fin 4),
        ∃ u v, L₁.length = l₁ ∧ L₂.length = l₂ ∧ l = L₁ ++ u :: (L₂ ++ v :: L₃) ∧
        (part a b c u s₁)⁻¹ * block a b c u * bprod a b c L₂ * part a b c v s₂ ∈ D
        then (1 : ℝ) else 0) ≤
      ((Nat.card D : ℝ) / Nat.card G₀ + δ ^ n) * (1 / Nat.card G₀ + δ ^ K) := by
  set α := (Nat.card D : ℝ) / Nat.card G₀ + δ ^ n with hα
  set β := 1 / (Nat.card G₀ : ℝ) + δ ^ K with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hpow : ∀ {m k : ℕ}, k ≤ m → δ ^ m ≤ δ ^ k := fun h => pow_le_pow_of_le_one hδ.le hδ1.le h
  rw [E_add]; simp only [E_add 1, E_add l₂, E_one]
  -- the innermost average, with everything written out
  let I : Fin 4 → Fin 4 → List (Fin 4) → List (Fin 4) → List (Fin 4) → ℝ := fun u v L₁ L₂ L₃ =>
    if bprod a b c L₁ * block a b c u * bprod a b c L₂ * block a b c v * bprod a b c L₃ = 1 ∧
      (part a b c u s₁)⁻¹ * block a b c u * bprod a b c L₂ * part a b c v s₂ ∈ D then 1 else 0
  have hI : ∀ u v, E l₁ (fun L₁ => E l₂ fun L₂ => E l₃ fun L₃ => I u v L₁ L₂ L₃) ≤ α * β := by
    intro u v
    rcases h1 with h1 | h1
    · -- the inner part is long
      have e1 : E l₁ (fun L₁ => E l₂ fun L₂ => E l₃ fun L₃ => I u v L₁ L₂ L₃) =
          E l₃ fun L₃ => E l₁ fun L₁ => E l₂ fun L₂ => I u v L₁ L₂ L₃ := by
        simp only [E_swap l₂ l₃]; rw [E_swap l₁ l₃]
      rw [e1]
      have e2 : ∀ L₃ L₁, E l₂ (fun L₂ => I u v L₁ L₂ L₃) ≤
          β * if ((part a b c v s₂)⁻¹ * block a b c v) * bprod a b c (L₃ ++ L₁) *
            part a b c u s₁ ∈ D then 1 else 0 := by
        intro L₃ L₁
        have h2 := (point_le hU hδ.le h
          ((bprod a b c L₁ * block a b c u)⁻¹ * (block a b c v * bprod a b c L₃)⁻¹) l₂).trans
          (show _ ≤ β from add_le_add_right (hpow h1) _)
        by_cases hD : ((part a b c v s₂)⁻¹ * block a b c v) * bprod a b c (L₃ ++ L₁) *
            part a b c u s₁ ∈ D
        · rw [ite_eq_left hD, mul_one]
          refine le_trans (E_mono fun L₂ _ => ?_) h2
          simp only [I]
          split_ifs with h3 h4 h4
          · exact le_rfl
          · refine absurd ?_ h4
            have h5 := h3.1
            change bprod a b c L₂ = _
            rw [eq_mul_inv_iff_mul_eq]
            exact eq_inv_of_mul_eq_one_right (by rw [← h5]; simp only [mul_assoc])
          · exact zero_le_one
          · exact le_rfl
        · rw [ite_eq_right hD, mul_zero]
          refine (E_congr fun L₂ _ => ?_).trans_le (E_const (ι := Fin 4) l₂ 0).le
          refine ite_eq_right fun h3 => hD ?_
          have h4 := D.inv_mem h3.2
          have h5 : bprod a b c L₃ * bprod a b c L₁ =
              (block a b c u * bprod a b c L₂ * block a b c v)⁻¹ := by
            rw [eq_inv_iff_mul_eq_one]
            have h7 := eq_inv_of_mul_eq_one_right h3.1
            rw [h7]; group
          convert h4 using 1
          rw [bprod_append, h5]; group
      calc _ ≤ E l₃ fun L₃ => E l₁ fun L₁ => β * _ := E_mono fun _ _ => E_mono fun _ _ => e2 _ _
        _ = β * E (l₃ + l₁) (fun L => if ((part a b c v s₂)⁻¹ * block a b c v) *
              (L.map (block a b c)).prod * part a b c u s₁ ∈ D then 1 else 0) := by
            simp only [E_mul]; rw [E_add]; rfl
        _ ≤ β * α := by
            refine mul_le_mul_of_nonneg_left ((sub_le hU hδ.le h D _ _ _).trans ?_) hβ0
            exact add_le_add_right (hpow (by omega)) _
        _ = _ := mul_comm _ _
    · -- the outer part is long
      have e1 : E l₁ (fun L₁ => E l₂ fun L₂ => E l₃ fun L₃ => I u v L₁ L₂ L₃) =
          E l₂ fun L₂ => E l₃ fun L₃ => E l₁ fun L₁ => I u v L₁ L₂ L₃ := by
        rw [E_swap l₁ l₂]; simp only [E_swap l₁ l₃]
      rw [e1]
      have e2 : ∀ L₂, E l₃ (fun L₃ => E l₁ fun L₁ => I u v L₁ L₂ L₃) ≤
          β * if ((part a b c u s₁)⁻¹ * block a b c u) * bprod a b c L₂ * part a b c v s₂ ∈ D
            then 1 else 0 := by
        intro L₂
        have h2 := (point_le hU hδ.le h
          (block a b c u * bprod a b c L₂ * block a b c v)⁻¹ (l₃ + l₁)).trans
          (show _ ≤ β from add_le_add_right (hpow (by omega)) _)
        rw [E_add] at h2
        by_cases hD : ((part a b c u s₁)⁻¹ * block a b c u) * bprod a b c L₂ * part a b c v s₂ ∈ D
        · rw [ite_eq_left hD, mul_one]
          refine le_trans (E_mono fun L₃ _ => E_mono fun L₁ _ => ?_) h2
          simp only [I]
          split_ifs with h3 h4 h4
          · exact le_rfl
          · refine absurd ?_ h4
            change bprod a b c (L₃ ++ L₁) = _
            rw [bprod_append, eq_inv_iff_mul_eq_one]
            have h7 := eq_inv_of_mul_eq_one_right h3.1
            rw [h7]; group
          · exact zero_le_one
          · exact le_rfl
        · rw [ite_eq_right hD, mul_zero]
          refine (E_congr fun L₃ _ => (E_congr fun L₁ _ => ?_).trans
            (E_const (ι := Fin 4) l₁ 0)).trans_le (E_const (ι := Fin 4) l₃ 0).le
          exact ite_eq_right fun h3 => hD h3.2
      calc _ ≤ E l₂ fun L₂ => β * _ := E_mono fun _ _ => e2 _
        _ ≤ β * α := by
            rw [E_mul]
            refine mul_le_mul_of_nonneg_left ((sub_le hU hδ.le h D _ _ _).trans ?_) hβ0
            exact add_le_add_right (hpow hn) _
        _ = _ := mul_comm _ _
  have hF : ∀ L₁ : List (Fin 4), L₁.length = l₁ → ∀ u, ∀ L₂ : List (Fin 4), L₂.length = l₂ →
      ∀ v L₃, (if bprod a b c (L₁ ++ ([u] ++ (L₂ ++ ([v] ++ L₃)))) = 1 ∧
        ∃ L₁' L₂' L₃' : List (Fin 4), ∃ u' v', L₁'.length = l₁ ∧ L₂'.length = l₂ ∧
        L₁ ++ ([u] ++ (L₂ ++ ([v] ++ L₃))) = L₁' ++ u' :: (L₂' ++ v' :: L₃') ∧
        (part a b c u' s₁)⁻¹ * block a b c u' * bprod a b c L₂' * part a b c v' s₂ ∈ D
        then (1 : ℝ) else 0) ≤ I u v L₁ L₂ L₃ := by
    intro L₁ hl₁ u L₂ hl₂ v L₃
    simp only [I]
    split_ifs with h3 h4 h4
    · exact le_rfl
    · refine absurd ?_ h4
      obtain ⟨h5, L₁', L₂', L₃', u', v', e1, e2, e3, e4⟩ := h3
      obtain ⟨rfl, e5⟩ := List.append_inj e3 (hl₁.trans e1.symm)
      simp only [List.singleton_append, List.cons.injEq] at e5
      obtain ⟨rfl, e5⟩ := e5
      obtain ⟨rfl, e6⟩ := List.append_inj e5 (hl₂.trans e2.symm)
      simp only [List.cons.injEq] at e6
      obtain ⟨rfl, rfl⟩ := e6
      refine ⟨?_, e4⟩
      rw [← h5]
      simp only [bprod_append, bprod_cons, List.singleton_append, mul_assoc]
    · exact zero_le_one
    · exact le_rfl
  have hc : ((Fintype.card (Fin 4) : ℝ))⁻¹ * ∑ _u : Fin 4, α * β = α * β := by
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]; push_cast; ring
  have h4 : (0 : ℝ) ≤ (Fintype.card (Fin 4) : ℝ)⁻¹ := by positivity
  calc _ ≤ E l₁ fun L₁ => (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ u, E l₂ fun L₂ =>
        (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ v, E l₃ fun L₃ => I u v L₁ L₂ L₃ :=
        E_mono fun L₁ hl₁ => mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => E_mono fun L₂ hl₂ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => E_mono fun L₃ _ =>
            hF L₁ hl₁ u L₂ hl₂ v L₃) h4) h4
    _ = (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ u, (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ v,
        E l₁ fun L₁ => E l₂ fun L₂ => E l₃ fun L₃ => I u v L₁ L₂ L₃ := by
      simp only [E_mul, E_sum]
    _ ≤ (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ u : Fin 4, (Fintype.card (Fin 4) : ℝ)⁻¹ *
        ∑ v : Fin 4, α * β :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun v _ => hI u v) h4) h4
    _ = α * β := by rw [hc, hc]


/-- no good word of length at most `c₀ log |G|` lies in `D` -/
def NoShort (b c a : G) (D : Subgroup G) (R : ℝ) : Prop :=
  ∀ (x : ℕ → G) (n : ℕ), 1 ≤ n → (n : ℝ) ≤ R → GoodWord b c x n → walk a x n ∉ D

omit [Fintype G] hU hδ hδ1 h in
/-- two equal points at a short distance give a short good word in `D` -/
lemma far (hbc : b ≠ c) {D : Subgroup G} {R : ℝ} (hno : NoShort b c a D R) {l : List (Fin 4)}
    (hw : bprod a b c l = 1) {i j : ℕ} (hij : i < j) (hj : j < 6 * l.length)
    (hD : (walk a (word b c l) i)⁻¹ * walk a (word b c l) j ∈ D) :
    R < (j - i : ℕ) ∧ R < (6 * l.length - (j - i) : ℕ) := by
  have good : ∀ m n, GoodWord b c (fun i => word b c l (m + i)) n := fun m n =>
    ⟨fun _ _ => word_letters l _, fun i _ => word_good hbc l (m + i), fun i _ => by
      simpa only [add_assoc] using word_run l (m + i)⟩
  constructor
  · by_contra hR
    refine hno _ (j - i) (by omega) (not_lt.1 hR) (good i _) ?_
    have h1 := walk_add (a := a) (word b c l) i (j - i)
    rw [show i + (j - i) = j by omega] at h1
    rwa [h1, inv_mul_cancel_left] at hD
  · by_contra hR
    refine hno _ (6 * l.length - (j - i)) (by omega) (not_lt.1 hR) (good j _) ?_
    have h1 := walk_add (a := a) (word b c l) j (6 * l.length - (j - i))
    rw [show j + (6 * l.length - (j - i)) = 6 * l.length + i by omega, walk_add] at h1
    have h2 := walk_word (a := a) (b := b) (c := c) (l := l) (q := l.length) (s := 0) le_rfl
      (by omega) (by omega)
    rw [add_zero, List.take_length] at h2
    simp only [walk, mul_one, word_period] at h1 h2
    rw [h2, show (l.map (block a b c)).prod = 1 from hw, one_mul] at h1
    have h3 := D.inv_mem hD
    rwa [mul_inv_rev, inv_inv, h1, inv_mul_cancel_left] at h3

/-- **The word** of Theorem W1. -/
lemma exists_word (hbc : b ≠ c) {D : Subgroup G} (hD : Nat.card D ≤ 2 * Nat.card (D ⊓ G₀ : Subgroup G))
    {c₀ : ℝ} (hno : NoShort b c a D (c₀ * Real.log (Nat.card G))) {K : ℕ}
    (hK : δ ^ K ≤ Real.exp (-Real.log (Nat.card G)) / 2)
    (h6 : 6 ≤ c₀ * Real.log (Nat.card G))
    (h9 : 9 * (12 * (K : ℝ) + 12) ^ 2 * δ ^ (⌊c₀ * Real.log (Nat.card G) / 6⌋₊ - 1) < 1) :
    ∃ x, ShortWalk a b c D (12 * K + 12) x := by
  set R := c₀ * Real.log (Nat.card G) with hR
  set k₁ := ⌊R / 6⌋₊ with hk₁
  have hk1 : 1 ≤ k₁ := Nat.le_floor (by push_cast; linarith)
  have hk1R : 6 * (k₁ : ℝ) ≤ R := by
    have := Nat.floor_le (a := R / 6) (by linarith)
    linarith
  have hG0 : (0 : ℝ) < Nat.card G₀ := by exact_mod_cast Nat.card_pos
  have hGG : (Nat.card G₀ : ℝ) ≤ Nat.card G := by
    exact_mod_cast Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card G₀)
  have hK2 : δ ^ K ≤ 1 / (2 * Nat.card G₀) := by
    refine hK.trans ?_
    rw [Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv, ← mul_inv, one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  -- `D` is small
  have hDs : (Nat.card D : ℝ) / Nat.card G₀ ≤ 2 * δ ^ (k₁ - 1) := by
    have h1 := mem_ge hU hδ.le h D k₁
    have h2 : E k₁ (fun l => if (l.map (block a b c)).prod ∈ D then (1 : ℝ) else 0) = 0 := by
      refine (E_congr fun l hl => ite_eq_right ?_).trans (E_const (ι := Fin 4) k₁ 0)
      have h3 := walk_word (a := a) (b := b) (c := c) (l := l) (q := l.length) (s := 0) le_rfl
        (by omega) (by omega)
      rw [add_zero, List.take_length] at h3
      simp only [walk, mul_one] at h3
      rw [← h3]
      exact hno _ _ (by omega) (by rw [hl]; push_cast; exact hk1R)
        ⟨fun _ _ => word_letters l _, fun i _ => word_good hbc l i,
      fun i _ => word_run l i⟩
    rw [h2] at h1
    have h3 : δ ^ k₁ ≤ δ ^ (k₁ - 1) := pow_le_pow_of_le_one hδ.le hδ1.le (Nat.sub_le _ _)
    calc (Nat.card D : ℝ) / Nat.card G₀ ≤ (2 * Nat.card (D ⊓ G₀ : Subgroup G) : ℝ) / Nat.card G₀ :=
          div_le_div_of_nonneg_right (by exact_mod_cast hD) hG0.le
      _ = 2 * ((Nat.card (D ⊓ G₀ : Subgroup G) : ℝ) / Nat.card G₀) := by ring
      _ ≤ _ := by linarith
  by_contra hnone
  push Not at hnone
  have hone := one_ge hU hδ.le h (2 * K + 2)
  -- the event of a collision at `i < j`
  let F : ℕ × ℕ → List (Fin 4) → ℝ := fun p l => if bprod a b c l = 1 ∧ p.1 < p.2 ∧
    (walk a (word b c l) p.1)⁻¹ * walk a (word b c l) p.2 ∈ D then 1 else 0
  set r := 12 * K + 12 with hr
  set ε := δ ^ (k₁ - 1) with hε
  have hε0 : 0 < ε := by positivity
  have hF : ∀ p ∈ range r ×ˢ range r, E (2 * K + 2) (F p) ≤ 3 * ε * (3 / (2 * Nat.card G₀)) := by
    rintro ⟨i, j⟩ hp
    simp only [mem_product, mem_range] at hp
    by_cases hz : i < j ∧ R < (j - i : ℕ) ∧ R < (r - (j - i) : ℕ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
      refine (E_congr fun l hl => ite_eq_right fun h1 => hz ?_).trans (E_const (ι := Fin 4) _ 0)
      have h2 := far hbc hno h1.1 h1.2.1 (by rw [hl]; omega) h1.2.2
      rw [hl, show 6 * (2 * K + 2) = r by omega] at h2
      exact ⟨h1.2.1, h2⟩
    obtain ⟨hij, h1, h2⟩ := hz
    have h3 : 6 * k₁ < j - i := by exact_mod_cast hk1R.trans_lt h1
    have h4 : 6 * k₁ < r - (j - i) := by exact_mod_cast hk1R.trans_lt h2
    obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ = i / 6 := ⟨_, rfl⟩
    obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = j / 6 - i / 6 - 1 := ⟨_, rfl⟩
    obtain ⟨l₃, hl₃⟩ : ∃ l₃, l₃ = 2 * K + 2 - j / 6 - 1 := ⟨_, rfl⟩
    have key := collision hU hδ hδ1 h (D := D) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (K := K)
      (n := k₁ - 1) (i % 6) (j % 6) (by omega) (by omega) (by omega)
    rw [show l₁ + (1 + (l₂ + (1 + l₃))) = 2 * K + 2 by omega] at key
    refine (E_mono fun l hl => ?_).trans (key.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity)))
    · simp only [F]
      split_ifs with h5 h6 h6
      · exact le_rfl
      · refine absurd ⟨h5.1, l.take l₁, (l.drop (l₁ + 1)).take l₂, (l.drop (l₁ + 1)).drop (l₂ + 1),
          l[l₁]'(by omega), (l.drop (l₁ + 1))[l₂]'(by simp; omega), by simp; omega, by simp; omega,
          ?_, ?_⟩ h6
        · rw [List.cons_getElem_drop_succ, List.take_append_drop, List.cons_getElem_drop_succ,
            List.take_append_drop]
        · have e0 : l = l.take l₁ ++ l[l₁]'(by omega) :: ((l.drop (l₁ + 1)).take l₂ ++
              (l.drop (l₁ + 1))[l₂]'(by simp; omega) :: (l.drop (l₁ + 1)).drop (l₂ + 1)) := by
            rw [List.cons_getElem_drop_succ, List.take_append_drop, List.cons_getElem_drop_succ,
              List.take_append_drop]
          have n1 : (l.take l₁).length = l₁ := by simp; omega
          have n2 : ((l.drop (l₁ + 1)).take l₂).length = l₂ := by simp; omega
          generalize l.take l₁ = L₁ at *
          generalize (l.drop (l₁ + 1)).take l₂ = L₂ at *
          generalize (l.drop (l₁ + 1)).drop (l₂ + 1) = L₃ at *
          generalize l[l₁]'(by omega) = u at *
          generalize (l.drop (l₁ + 1))[l₂]'(by simp; omega) = v at *
          have e1 := walk_at (a := a) (b := b) (c := c) L₁ (L₂ ++ v :: L₃) u (s := i % 6) (by omega)
          have e2 := walk_at (a := a) (b := b) (c := c) (L₁ ++ u :: L₂) L₃ v (s := j % 6) (by omega)
          have h7 := h5.2.2
          rw [List.append_assoc, List.cons_append] at e2
          rw [← e0] at e1 e2
          rw [n1, show 6 * l₁ + i % 6 = i by omega] at e1
          rw [List.length_append, List.length_cons, n1, n2,
            show 6 * (l₁ + (l₂ + 1)) + j % 6 = j by omega, bprod_append, bprod_cons] at e2
          rw [e1, e2] at h7
          convert h7 using 1
          group
      · exact zero_le_one
      · exact le_rfl
    · rw [← hε]; linarith
    · calc _ ≤ 1 / (Nat.card G₀ : ℝ) + 1 / (2 * Nat.card G₀) := add_le_add_right hK2 _
        _ = _ := by field_simp; norm_num
  have hsum : E (2 * K + 2) (fun l => if (l.map (block a b c)).prod = 1 then (1 : ℝ) else 0) ≤
      ∑ p ∈ range r ×ˢ range r, E (2 * K + 2) (F p) := by
    rw [← E_sum]
    refine E_mono fun l hl => ?_
    split_ifs with h1
    swap
    · exact sum_nonneg fun p _ => by simp only [F]; split_ifs <;> norm_num
    have hF0 : ∀ p, 0 ≤ F p l := fun p => by simp only [F]; split_ifs <;> norm_num
    have hclosed : walk a (word b c l) r = 1 := by
      have h3 := walk_word (a := a) (b := b) (c := c) (l := l) (q := l.length) (s := 0) le_rfl
        (by omega) (by omega)
      rw [add_zero, List.take_length] at h3
      simp only [walk, mul_one] at h3
      rwa [h1, hl, show 6 * (2 * K + 2) = r by omega] at h3
    have h2 : ∃ i < r, ∃ j < r, i < j ∧
        (walk a (word b c l) i)⁻¹ * walk a (word b c l) j ∈ D := by
      by_contra h3
      push Not at h3
      refine hnone (word b c l) ⟨word_letters l, hclosed, fun i hi j hj e => ?_⟩
      have h4 := QuotientGroup.eq.1 e
      rcases lt_trichotomy i j with h5 | h5 | h5
      · exact absurd h4 (h3 i hi j hj h5)
      · exact h5
      · refine absurd (D.inv_mem h4) ?_
        rw [mul_inv_rev, inv_inv]; exact h3 j hj i hi h5
    obtain ⟨i, hi, j, hj, hij, h3⟩ := h2
    calc (1 : ℝ) = F (i, j) l := by simp only [F]; rw [ite_eq_left]; exact ⟨h1, hij, h3⟩
      _ ≤ _ := single_le_sum (f := fun p => F p l) (fun p _ => hF0 p)
        (mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩)
  have h1 := hone.trans (hsum.trans (sum_le_sum hF))
  rw [sum_const, card_product, card_range, nsmul_eq_mul] at h1
  have h2 : δ ^ (2 * K + 2) ≤ 1 / (2 * Nat.card G₀) :=
    (pow_le_pow_of_le_one hδ.le hδ1.le (by omega)).trans hK2
  have h3 : (r : ℝ) = 12 * (K : ℝ) + 12 := by rw [hr]; push_cast; ring
  rw [← h3] at h9
  have h4 : 1 / (Nat.card G₀ : ℝ) - 1 / (2 * Nat.card G₀) = 1 / (2 * Nat.card G₀) := by
    field_simp; norm_num
  have h5 : ((r * r : ℕ) : ℝ) * (3 * ε * (3 / (2 * Nat.card G₀))) =
      9 * (r : ℝ) ^ 2 * ε * (1 / (2 * Nat.card G₀)) := by push_cast; ring
  rw [h5] at h1
  have h6 : (0 : ℝ) < 1 / (2 * Nat.card G₀) := by positivity
  nlinarith

end Count

/-- From Lemma W6 of `WIDER.md`: the elements `tⱼ = U₁⁻¹U_{j+1}` generate a normal subgroup of
`⟨w, C⟩`, `w = ab`, `C = ac`, that contains `bc`, `abca` and the block `U₁`. -/
lemma blocks_core {w C : G} (hw : w ^ 3 = 1) {K : Subgroup G}
    (h1 : (w * C ^ 5)⁻¹ * (w * C * w * C ^ 3) ∈ K) (h2 : (w * C ^ 5)⁻¹ * (w * C ^ 2 * w * C ^ 2) ∈ K)
    (h3 : (w * C ^ 5)⁻¹ * (w * C ^ 3 * w * C) ∈ K) :
    w⁻¹ * C ∈ K ∧ w * C⁻¹ ∈ K ∧ w * C ^ 5 ∈ K ∧
      Subgroup.closure {w * C⁻¹, w * (w * C⁻¹) * w⁻¹, w * w * (w * C⁻¹) * w⁻¹ * w⁻¹} ≤ K := by
  have hw' : w * w * w = 1 := by rw [← hw, pow_succ, pow_two]
  set t := w * C⁻¹ with ht
  let S : Set G := {t, w * t * w⁻¹, w * w * t * w⁻¹ * w⁻¹}
  let J := Subgroup.closure S
  have j0 : t ∈ J := Subgroup.subset_closure (by simp [S])
  have j1 : w * t * w⁻¹ ∈ J := Subgroup.subset_closure (by simp [S])
  have j2 : w * w * t * w⁻¹ * w⁻¹ ∈ J := Subgroup.subset_closure (by simp [S])
  -- `C` normalises `J`
  have hwJ : ∀ x ∈ J, w * x * w⁻¹ ∈ J := by
    intro x hx
    have : J ≤ J.comap (MulAut.conj w).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro y (rfl | rfl | rfl)
      · exact j1
      · change w * (w * t * w⁻¹) * w⁻¹ ∈ J
        convert j2 using 1; group
      · change w * (w * w * t * w⁻¹ * w⁻¹) * w⁻¹ ∈ J
        have : w * (w * w * t * w⁻¹ * w⁻¹) * w⁻¹ = (w * w * w) * t * (w * w * w)⁻¹ := by group
        rw [this, hw']; simpa using j0
    exact this hx
  have hCJ : ∀ x ∈ J, C * x * C⁻¹ ∈ J := by
    intro x hx
    have : C * x * C⁻¹ = t⁻¹ * (w * x * w⁻¹) * t := by rw [ht]; group
    rw [this]
    exact J.mul_mem (J.mul_mem (J.inv_mem j0) (hwJ x hx)) j0
  have hbc : w⁻¹ * C ∈ J := by
    have : w⁻¹ * C = (w * w * w)⁻¹ * (w * w * t * w⁻¹ * w⁻¹)⁻¹ * (w * w * w) := by rw [ht]; group
    rw [this, hw']
    simpa using J.inv_mem j2
  -- `C⁻⁴JC⁴` is in `K`
  have hJK : J ≤ K.comap (MulAut.conj (C ^ 4)⁻¹).toMonoidHom := by
    have k1 : (C ^ 4)⁻¹ * t * C ^ 4 ∈ K := by
      have : (C ^ 4)⁻¹ * t * C ^ 4 = (w * C ^ 5)⁻¹ * (w * C * w * C ^ 3) := by rw [ht]; group
      rwa [this]
    have k2 : (C ^ 3)⁻¹ * t * C ^ 3 ∈ K := by
      have : (C ^ 3)⁻¹ * t * C ^ 3 = (w * C ^ 5)⁻¹ * (w * C ^ 2 * w * C ^ 2) := by rw [ht]; group
      rwa [this]
    have k3 : (C ^ 2)⁻¹ * t * C ^ 2 ∈ K := by
      have : (C ^ 2)⁻¹ * t * C ^ 2 = (w * C ^ 5)⁻¹ * (w * C ^ 3 * w * C) := by rw [ht]; group
      rwa [this]
    refine (Subgroup.closure_le _).2 ?_
    rintro y (rfl | rfl | rfl)
    · change (C ^ 4)⁻¹ * t * ((C ^ 4)⁻¹)⁻¹ ∈ K
      rwa [inv_inv]
    · change (C ^ 4)⁻¹ * (w * t * w⁻¹) * ((C ^ 4)⁻¹)⁻¹ ∈ K
      have : (C ^ 4)⁻¹ * (w * t * w⁻¹) * ((C ^ 4)⁻¹)⁻¹ = ((C ^ 4)⁻¹ * t * C ^ 4) *
          ((C ^ 3)⁻¹ * t * C ^ 3) * ((C ^ 4)⁻¹ * t * C ^ 4)⁻¹ := by rw [ht]; group
      rw [this]; exact K.mul_mem (K.mul_mem k1 k2) (K.inv_mem k1)
    · change (C ^ 4)⁻¹ * (w * w * t * w⁻¹ * w⁻¹) * ((C ^ 4)⁻¹)⁻¹ ∈ K
      have : (C ^ 4)⁻¹ * (w * w * t * w⁻¹ * w⁻¹) * ((C ^ 4)⁻¹)⁻¹ = ((C ^ 4)⁻¹ * t * C ^ 4) *
          (((C ^ 3)⁻¹ * t * C ^ 3) * ((C ^ 2)⁻¹ * t * C ^ 2) * ((C ^ 3)⁻¹ * t * C ^ 3)⁻¹) *
          ((C ^ 4)⁻¹ * t * C ^ 4)⁻¹ := by rw [ht]; group
      rw [this]
      exact K.mul_mem (K.mul_mem k1 (K.mul_mem (K.mul_mem k2 k3) (K.inv_mem k2))) (K.inv_mem k1)
  have hall : ∀ x ∈ J, x ∈ K := fun x hx => by
    have h4 := hJK (hCJ _ (hCJ _ (hCJ _ (hCJ _ hx))))
    change (C ^ 4)⁻¹ * _ * ((C ^ 4)⁻¹)⁻¹ ∈ K at h4
    convert h4 using 1
    group
  refine ⟨hall _ hbc, hall _ j0, hall _ ?_, hall⟩
  have : w * C ^ 5 = (w * t * w⁻¹)⁻¹ * (w * w * t * w⁻¹ * w⁻¹)⁻¹ * (w * w * w) * t⁻¹ *
      (w * t * w⁻¹)⁻¹ * (w * w * t * w⁻¹ * w⁻¹)⁻¹ * (w * w * w) := by
    rw [ht, show C ^ 5 = C * C * C * C * C by simp [pow_succ]]; group
  rw [this, hw', mul_one, mul_one]
  exact J.mul_mem (J.mul_mem (J.mul_mem (J.mul_mem (J.inv_mem j1) (J.inv_mem j2))
    (J.inv_mem j0)) (J.inv_mem j1)) (J.inv_mem j2)

lemma block_eq (a b c : G) : block a b c 0 = a * b * (a * c) ^ 5 ∧
    block a b c 1 = a * b * (a * c) * (a * b) * (a * c) ^ 3 ∧
    block a b c 2 = a * b * (a * c) ^ 2 * (a * b) * (a * c) ^ 2 ∧
    block a b c 3 = a * b * (a * c) ^ 3 * (a * b) * (a * c) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [block, walk, blockLetter, pow_succ, mul_assoc]

/-- a subgroup with the elements `U₁⁻¹U_{j+1}` contains `bc`, `abca` and all blocks -/
lemma blocks_mem (I : Invs a b c) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ i, (block a b c 0)⁻¹ * block a b c i ∈ K) :
    b * c ∈ K ∧ a * (b * c) * a ∈ K ∧ ∀ i, block a b c i ∈ K := by
  obtain ⟨e0, e1, e2, e3⟩ := block_eq a b c
  obtain ⟨k1, k2, k3, -⟩ := blocks_core (w := a * b) (C := a * c) h3
    (by rw [← e0, ← e1]; exact hK 1) (by rw [← e0, ← e2]; exact hK 2)
    (by rw [← e0, ← e3]; exact hK 3)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  refine ⟨?_, ?_, fun i => ?_⟩
  · rwa [mul_inv_rev, ia, ib, mul_assoc, ← mul_assoc a a, I.a2, one_mul] at k1
  · rw [mul_inv_rev, ia, ic] at k2; simpa only [mul_assoc] using k2
  · rw [← e0] at k3
    have := K.mul_mem k3 (hK i)
    rwa [mul_inv_cancel_left] at this

lemma bc_mem_blocks (I : Invs a b c) (h3 : (a * b) ^ 3 = 1) :
    b * c ∈ Subgroup.closure (Set.range (block a b c)) :=
  (blocks_mem I h3 fun i => Subgroup.mul_mem _ (Subgroup.inv_mem _ 
    (Subgroup.subset_closure (Set.mem_range_self 0)))
    (Subgroup.subset_closure (Set.mem_range_self i))).1

/-- **Theorem W1** of `WIDER.md`. For all `δ < 1` and `c₀ > 0` there is `C` such that, for every
finite group generated by distinct involutions `a, b, c` with `(ab)³ = 1` and
`log |G| ≥ C`, there is a Hamilton cycle if the average of the translations by the four blocks has
norm at most `δ` on functions of mean `0` on the group the blocks generate, no nonempty good word of
length at most `c₀ log |G|` lies in `D = ⟨b, c⟩`, and the point degree is at least `C log |G|`. -/
theorem fast_mixing {δ c₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (a b c : G),
      orderOf a = 2 → orderOf b = 2 → orderOf c = 2 → a ≠ b → a ≠ c → b ≠ c →
      Subgroup.closure {a, b, c} = ⊤ → (a * b) ^ 3 = 1 →
      C ≤ Real.log (Nat.card G) →
      Gap (fun i => (⟨block a b c i, Subgroup.subset_closure ⟨i, rfl⟩⟩ :
        Subgroup.closure (Set.range (block a b c)))) δ →
      NoShort b c a (Subgroup.closure {b, c}) (c₀ * Real.log (Nat.card G)) →
      C * Real.log (Nat.card G) ≤ (nbrs a (Subgroup.closure {b, c})).ncard →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨C, hC, hnum⟩ := numbers (δ := δ) hδ hδ1 hc₀
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ a b c ha hb hc hab hac hbc hgen h3 hL hgap hno hd
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨K, h1, h2, h4, h5⟩ := hnum _ hL
  have hD : Nat.card (Subgroup.closure {b, c}) ≤ 2 * Nat.card
      (Subgroup.closure {b, c} ⊓ Subgroup.closure (Set.range (block a b c)) : Subgroup G) := by
    rw [PathTheorem.card_dihedral I, ← Nat.card_zpowers]
    refine Nat.mul_le_mul_left 2 (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le ?_))
    rw [Subgroup.zpowers_le]
    exact ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)), bc_mem_blocks I h3⟩
  obtain ⟨x, W⟩ := exists_word (G₀ := Subgroup.closure (Set.range (block a b c)))
    (fun i => Subgroup.subset_closure ⟨i, rfl⟩) hδ hδ1 hgap hbc hD
    hno h1 h4 h5
  refine short_walk_cycle a b c ha hb hc hab hac hbc hgen h3 _ x W ⟨6 * K + 6, by ring⟩ (by omega) ?_
  have : (8 * (12 * K + 12) : ℝ) ≤ (nbrs a (Subgroup.closure {b, c})).ncard := h2.trans hd
  exact_mod_cast this

end HardCase

#print axioms HardCase.fast_mixing
