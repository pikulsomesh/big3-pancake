import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group

/-! Random products of blocks in a finite group (`lovasz/RANDOM_WALKS.md`, (7) and (8)). -/

namespace HardCase.Mix

open Finset
open Classical

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The average of `F` over all words of length `n`. -/
noncomputable def E : ℕ → (List ι → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => (Fintype.card ι : ℝ)⁻¹ * ∑ i, E n fun l => F (i :: l)

lemma cpos : 0 < (Fintype.card ι : ℝ)⁻¹ := by
  have : 0 < Fintype.card ι := Fintype.card_pos
  positivity

lemma E_mono {n : ℕ} {F F' : List ι → ℝ} (h : ∀ l, l.length = n → F l ≤ F' l) : E n F ≤ E n F' := by
  induction n generalizing F F' with
  | zero => exact h _ rfl
  | succ n ih =>
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ih fun l hl => h _ (by simp [hl]))
      cpos.le

lemma E_congr {n : ℕ} {F F' : List ι → ℝ} (h : ∀ l, l.length = n → F l = F' l) : E n F = E n F' :=
  le_antisymm (E_mono fun l hl => (h l hl).le) (E_mono fun l hl => (h l hl).ge)

lemma E_const (n : ℕ) (x : ℝ) : E n (fun _ : List ι => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (Fintype.card ι : ℝ) ≠ 0 := by have : 0 < Fintype.card ι := Fintype.card_pos; positivity
    simp only [E, ih, sum_const, card_univ, nsmul_eq_mul]
    field_simp

omit [Nonempty ι] in
lemma E_mul (n : ℕ) (x : ℝ) (F : List ι → ℝ) : E n (fun l => x * F l) = x * E n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [E, ih, ← mul_sum]; ring

omit [Nonempty ι] in
lemma E_sum {κ : Type*} (s : Finset κ) (n : ℕ) (F : κ → List ι → ℝ) :
    E n (fun l => ∑ k ∈ s, F k l) = ∑ k ∈ s, E n (F k) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => simp only [E, ih, ← mul_sum]; rw [sum_comm]

omit [Nonempty ι] in
lemma E_add (m n : ℕ) (F : List ι → ℝ) :
    E (m + n) F = E m fun l => E n fun l' => F (l ++ l') := by
  induction m generalizing F with
  | zero => simp [E]
  | succ m ih => rw [Nat.succ_add]; simp only [E, ih, List.cons_append]

omit [Nonempty ι] in
lemma E_one (F : List ι → ℝ) : E 1 F = (Fintype.card ι : ℝ)⁻¹ * ∑ i, F [i] := rfl

lemma E_swap (m n : ℕ) (F : List ι → List ι → ℝ) :
    (E m fun l => E n fun l' => F l l') = E n fun l' => E m fun l => F l l' := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih => simp only [E, ih, E_mul, E_sum]

/-- some word is at least as good as the average -/
lemma E_exists {n : ℕ} {F F' : List ι → ℝ} (h : E n F < E n F') : ∃ l, l.length = n ∧ F l < F' l := by
  by_contra h'
  push Not at h'
  exact absurd (E_mono h') (not_le.2 h)

/-! ### The walk operator -/

section Walk
variable {Q : Type*} [Group Q] [Fintype Q] (U : ι → Q)

/-- the average of the translations by the blocks -/
noncomputable def T (f : Q → ℝ) (x : Q) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (x * U i)

/-- `‖M‖ ≤ δ` on functions of mean `0` -/
def Gap (δ : ℝ) : Prop :=
  ∀ f : Q → ℝ, ∑ x, f x = 0 → ∑ x, T U f x ^ 2 ≤ δ ^ 2 * ∑ x, f x ^ 2

omit [Fintype Q] [Nonempty ι] in
lemma E_T (n : ℕ) (f : Q → ℝ) (x : Q) : E n (fun l => f (x * (l.map U).prod)) = (T U)^[n] f x := by
  induction n generalizing x with
  | zero => simp [E]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [E, List.map_cons, List.prod_cons, ← mul_assoc, ih, T]

lemma sum_T (f : Q → ℝ) : ∑ x, T U f x = ∑ x, f x := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by have : 0 < Fintype.card ι := Fintype.card_pos; positivity
  simp only [T, ← mul_sum]
  rw [sum_comm]
  simp only [show ∀ i, ∑ x, f (x * U i) = ∑ x, f x from fun i => Equiv.sum_comp (Equiv.mulRight (U i)) f,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp

variable {U}

lemma Gap.iterate {δ : ℝ} (h : Gap U δ) (n : ℕ) {f : Q → ℝ} (hf : ∑ x, f x = 0) :
    ∑ x, (T U)^[n] f x = 0 ∧ ∑ x, (T U)^[n] f x ^ 2 ≤ (δ ^ n) ^ 2 * ∑ x, f x ^ 2 := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨(sum_T U _).trans ih.1, (h _ ih.1).trans ?_⟩
    calc _ ≤ δ ^ 2 * ((δ ^ n) ^ 2 * ∑ x, f x ^ 2) := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
      _ = _ := by ring

omit [Fintype Q] [Nonempty ι] in
lemma iterate_inv {f : Q → ℝ} {h : Q} (hf : ∀ x, f (h * x) = f x) (n : ℕ) (x : Q) :
    (T U)^[n] f (h * x) = (T U)^[n] f x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => simp only [Function.iterate_succ_apply', T, mul_assoc, ih]

/-- **(8)** of `RANDOM_WALKS.md`: the walk is on a coset of `H` with nearly the right
probability. -/
lemma Gap.coset {δ : ℝ} (hδ : 0 ≤ δ) (h : Gap U δ) (H : Subgroup Q) (y : Q) (n : ℕ) :
    |E n (fun l => if (l.map U).prod * y⁻¹ ∈ H then 1 else 0) -
      (Nat.card H : ℝ) / Fintype.card Q| ≤ δ ^ n := by
  have hq : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  set p := (Nat.card H : ℝ) / Fintype.card Q with hp
  let f : Q → ℝ := fun x => (if x * y⁻¹ ∈ H then 1 else 0) - p
  have hcard : (univ.filter fun x : Q => x * y⁻¹ ∈ H).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine (card_bij (fun (z : H) _ => z.1 * y) (fun z _ => by simp) (fun z _ z' _ e => ?_)
      fun x hx => ⟨⟨x * y⁻¹, (mem_filter.1 hx).2⟩, mem_univ _, by simp⟩).symm
    exact Subtype.ext (mul_right_cancel e)
  have hs : ∑ x : Q, (if x * y⁻¹ ∈ H then (1 : ℝ) else 0) = Nat.card H := by
    rw [sum_boole, hcard]
  have hpq : p * Fintype.card Q = Nat.card H := by rw [hp]; field_simp
  have h0 : ∑ x, f x = 0 := by
    simp only [f, sum_sub_distrib, hs, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_comm, hpq, sub_self]
  have h2 : ∑ x, f x ^ 2 ≤ Nat.card H := by
    have e : ∀ x, f x ^ 2 = (1 - 2 * p) * (if x * y⁻¹ ∈ H then 1 else 0) + p ^ 2 := fun x => by
      simp only [f]; split_ifs <;> ring
    simp only [e, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card Q : ℝ) * p ^ 2 = p * Nat.card H := by rw [← hpq]; ring
    rw [this]
    have hp0 : 0 ≤ p := by positivity
    nlinarith
  have hinv : ∀ z ∈ H, ∀ x, (T U)^[n] f (z * x) = (T U)^[n] f x := fun z hz x =>
    iterate_inv (fun x => by simp only [f, mul_assoc, H.mul_mem_cancel_left hz]) n x
  have h3 : (Nat.card H : ℝ) * (T U)^[n] f 1 ^ 2 ≤ (δ ^ n) ^ 2 * Nat.card H := by
    calc _ = ∑ x ∈ univ.filter (fun x : Q => x ∈ H), (T U)^[n] f x ^ 2 := by
          rw [sum_congr rfl (g := fun _ => (T U)^[n] f 1 ^ 2) fun x hx => by
            have := hinv x (mem_filter.1 hx).2 1
            rw [mul_one] at this; rw [this]]
          rw [sum_const, nsmul_eq_mul]
          congr 2
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ ∑ x, (T U)^[n] f x ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := (h.iterate n h0).2.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  have h4 : (T U)^[n] f 1 ^ 2 ≤ (δ ^ n) ^ 2 := by
    refine le_of_mul_le_mul_left (h3.trans_eq (mul_comm _ _)) hH
  have h5 := abs_le_of_sq_le_sq h4 (pow_nonneg hδ n)
  have h6 := E_T U n f 1
  simp only [one_mul, f] at h6
  have h7 : E n (fun l => (if (l.map U).prod * y⁻¹ ∈ H then (1 : ℝ) else 0) - p) =
      E n (fun l => if (l.map U).prod * y⁻¹ ∈ H then 1 else 0) - p := by
    have := E_sum (ι := ι) (univ : Finset (Fin 2)) n
      ![fun l => if (l.map U).prod * y⁻¹ ∈ H then (1 : ℝ) else 0, fun _ => -p]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, E_const] at this
    simpa only [sub_eq_add_neg] using this
  rw [← h7, h6]
  exact h5

end Walk

/-! ### In a larger group -/

section Sub
variable {G : Type*} [Group G] [Fintype G] {U : ι → G} {G₀ : Subgroup G} (hU : ∀ i, U i ∈ G₀)
  {δ : ℝ} (hδ : 0 ≤ δ) (h : Gap (fun i => (⟨U i, hU i⟩ : G₀)) δ)
include h hδ

omit [Fintype ι] [Nonempty ι] [Fintype G] h hδ in
lemma coe_prod (l : List ι) : ((l.map fun i => (⟨U i, hU i⟩ : G₀)).prod : G) = (l.map U).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih, List.map_cons, List.prod_cons]

lemma sub_le (D : Subgroup G) (g g' : G) (n : ℕ) :
    E n (fun l => if g * (l.map U).prod * g' ∈ D then 1 else 0) ≤
      (Nat.card D : ℝ) / Nat.card G₀ + δ ^ n := by
  have hG : (0 : ℝ) < Nat.card G₀ := by exact_mod_cast Nat.card_pos
  by_cases hx : ∃ x ∈ G₀, g * x * g' ∈ D
  · obtain ⟨x, hx, hxD⟩ := hx
    let H : Subgroup G₀ := (D.map (MulAut.conj g⁻¹).toMonoidHom).comap G₀.subtype
    have hH : ∀ z : G₀, z * (⟨x, hx⟩ : G₀)⁻¹ ∈ H ↔ g * z * g' ∈ D := by
      intro z
      simp only [H, Subgroup.mem_comap, Subgroup.mem_map]
      constructor
      · rintro ⟨d, hd, e⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Subgroup.coe_subtype,
          Subgroup.coe_mul, Subgroup.coe_inv] at e
        have : g * z * g' = d * (g * x * g') := by
          have : (z : G) = g⁻¹ * d * g * x := by rw [e]; group
          rw [this]; group
        rw [this]; exact D.mul_mem hd hxD
      · intro hz
        refine ⟨_, D.mul_mem hz (D.inv_mem hxD), ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, Subgroup.coe_subtype,
          Subgroup.coe_mul, Subgroup.coe_inv]
        group
    have h1 := (abs_le.1 (h.coset hδ H ⟨x, hx⟩ n)).2
    simp only [hH, coe_prod] at h1
    have h2 : Nat.card H ≤ Nat.card D := by
      calc Nat.card H ≤ Nat.card (D.map (MulAut.conj g⁻¹).toMonoidHom) :=
            Nat.card_le_card_of_injective
              (fun z : H => (⟨z.1.1, z.2⟩ : D.map (MulAut.conj g⁻¹).toMonoidHom)) fun z z' e =>
                Subtype.ext (Subtype.ext
                  (congrArg (fun w : D.map (MulAut.conj g⁻¹).toMonoidHom => (w : G)) e))
        _ = Nat.card D := Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective
    have h3 : (Nat.card H : ℝ) / Fintype.card G₀ ≤ (Nat.card D : ℝ) / Nat.card G₀ := by
      rw [Nat.card_eq_fintype_card (α := G₀)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)
    linarith
  · push Not at hx
    have : E n (fun l => if g * (l.map U).prod * g' ∈ D then (1 : ℝ) else 0) = 0 := by
      refine (E_congr fun l _ => ite_eq_right ?_).trans (E_const (ι := ι) n 0)
      rw [← coe_prod hU]
      exact hx _ (Subtype.coe_prop _)
    rw [this]
    positivity

/-- **(7)** of `RANDOM_WALKS.md`, upper bound -/
lemma point_le (g : G) (n : ℕ) :
    E n (fun l => if (l.map U).prod = g then 1 else 0) ≤ 1 / Nat.card G₀ + δ ^ n := by
  have := sub_le hU hδ h ⊥ 1 g⁻¹ n
  rw [Subgroup.card_bot, Nat.cast_one] at this
  simp only [one_mul, Subgroup.mem_bot, mul_inv_eq_one] at this
  exact this

lemma mem_ge (D : Subgroup G) (n : ℕ) : (Nat.card (D ⊓ G₀ : Subgroup G) : ℝ) / Nat.card G₀ - δ ^ n ≤
    E n (fun l => if (l.map U).prod ∈ D then 1 else 0) := by
  have h1 := (abs_le.1 (h.coset hδ (D.comap G₀.subtype) 1 n)).1
  generalize hN : (Nat.card (D.comap G₀.subtype) : ℝ) = N at h1
  simp only [inv_one, mul_one, Subgroup.mem_comap, Subgroup.coe_subtype, coe_prod] at h1
  have h2 : Nat.card (D ⊓ G₀ : Subgroup G) = Nat.card (D.comap G₀.subtype) :=
    Nat.card_congr ⟨fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun x => ⟨x.1.1, x.2, x.1.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h2, hN, Nat.card_eq_fintype_card (α := G₀)]
  linarith

/-- **(7)** of `RANDOM_WALKS.md`, lower bound -/
lemma one_ge (n : ℕ) : 1 / (Nat.card G₀ : ℝ) - δ ^ n ≤
    E n (fun l => if (l.map U).prod = 1 then 1 else 0) := by
  have := mem_ge hU hδ h ⊥ n
  rw [bot_inf_eq, Subgroup.card_bot, Nat.cast_one] at this
  simpa only [Subgroup.mem_bot] using this

end Sub
end HardCase.Mix
