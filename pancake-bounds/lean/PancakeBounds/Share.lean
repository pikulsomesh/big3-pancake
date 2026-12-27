import PancakeBounds.Layer

/-!
# The share of the bad stacks

`share e b` is the number of bad stacks after `e` rows, over all sets of `e` rows, in the unit
`(2 n) ^ e * wt j`, which bounds the number of stacks for one set. The three facts used later: what one row does, what a
batch of `a` rows does, and the end.
-/

namespace Pancake.FT
open Pancake.Rows Pancake.Orders Finset

variable {α ρ : Type} [Fintype α] [Fintype ρ] [DecidableEq ρ]

theorem wt_pos (j : ℕ) : 0 < wt j := by unfold wt; positivity

theorem wt_add (j n : ℕ) : ∀ e, j + e ≤ n → wt (j + e) ≤ (2 * n) ^ e * wt j
  | 0, _ => by simp
  | e + 1, h => by
    have h1 := wt_add j n e (by omega)
    have h2 : wt (j + (e + 1)) = 2 * (j + (e + 1)) * wt (j + e) := by
      rw [← Nat.add_assoc]; unfold wt; rw [Nat.factorial_succ, pow_succ]; ring
    rw [h2, pow_succ]
    calc _ ≤ 2 * n * ((2 * n) ^ e * wt j) := Nat.mul_le_mul (by omega) h1
      _ = _ := by ring

noncomputable def share (G : Links α) (rw : ρ → Row α) (t : ℕ) (F : Finset (Stack α)) (j e b : ℕ) : ℚ :=
  (∑ E ∈ powersetCard e univ, (Bad G rw t F E b).card : ℕ) / ((2 * Fintype.card α : ℚ) ^ e * wt j)

omit [DecidableEq ρ] in
theorem share_nonneg (G : Links α) (rw : ρ → Row α) (t : ℕ) (F : Finset (Stack α)) (j e b : ℕ) :
    0 ≤ share G rw t F j e b := by unfold share; positivity

section
variable {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)} {r t : ℕ} {β : Fin r → List (Cut (Fin t))}
  {F : Finset (Stack α)} {j : ℕ}

omit [DecidableEq ρ] in
theorem rows_le (h : RowSys G rw D) (hG : LinkMatching G) (hj : j + G.ncard = Fintype.card α) :
    j + Fintype.card ρ ≤ Fintype.card α := by
  have := h.card_after hG univ
  rw [card_univ] at this; omega

/-- the general step, with `H` batches for every stack that is not poor -/
theorem share_step (h : RowSys G rw D) (hG : LinkMatching G) (hj : j + G.ncard = Fintype.card α)
    (hβ : ∀ i, OfType β (rw i) (D i)) {N a H e b P : ℕ} (hH : 0 < H) (hea : e + a ≤ Fintype.card ρ) (hα : 0 < Fintype.card α)
    (Φ : Finset ρ → (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α)
    (Poor : Finset ρ → Finset (Stack α)) (hP : ∀ E : Finset ρ, E.card = e → (Poor E).card * P ≤ wt (j + e)) (hP0 : 0 < P)
    (hs : ∀ E : Finset ρ, E.card = e → ∀ T ∈ St (after G rw E), T ∉ Poor E → Starts G rw N t r a H E (Φ E) T) :
    share G rw t F j e (b + N) ≤ 2 ^ Fintype.card α / P +
      (codes N a r).card * (2 * Fintype.card α) ^ a / H * share G rw t F j (e + a) b := by
  classical
  have hle := rows_le h hG hj
  set n := Fintype.card α
  have h1 := layer h hG hβ F e b hea Φ Poor hs
  set S := ∑ E ∈ powersetCard e univ, (Bad G rw t F E (b + N)).card
  set S' := ∑ E ∈ powersetCard (e + a) univ, (Bad G rw t F E b).card
  set Z := ∑ E ∈ powersetCard e univ, (Bad G rw t F E (b + N) \ Poor E).card
  have h2 : S ≤ Z + ∑ E ∈ powersetCard e (univ : Finset ρ), (Poor E).card := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun E _ => ?_
    have := card_le_card (show Bad G rw t F E (b + N) ⊆ (Bad G rw t F E (b + N) \ Poor E) ∪ Poor E by
      intro x hx; by_cases hp : x ∈ Poor E <;> simp [hx, hp])
    exact this.trans (card_union_le _ _)
  have h3 : (∑ E ∈ powersetCard e (univ : Finset ρ), (Poor E).card) * P ≤ 2 ^ n * ((2 * n) ^ e * wt j) := by
    rw [sum_mul]
    calc _ ≤ ∑ E ∈ powersetCard e (univ : Finset ρ), wt (j + e) :=
          sum_le_sum fun E hE => hP E (mem_powersetCard.1 hE).2
      _ = (Fintype.card ρ).choose e * wt (j + e) := by simp
      _ ≤ 2 ^ n * ((2 * n) ^ e * wt j) := by
          refine Nat.mul_le_mul ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (wt_add j n e (by omega))
  have hU : (0 : ℚ) < (2 * n) ^ e * wt j := by
    have := wt_pos j
    have : (0 : ℚ) < n := by exact_mod_cast hα
    have : (0 : ℚ) < wt j := by exact_mod_cast wt_pos j
    positivity
  have hn : (0 : ℚ) < n := by exact_mod_cast hα
  have hH' : (0 : ℚ) < H := by exact_mod_cast hH
  have hP' : (0 : ℚ) < P := by exact_mod_cast hP0
  have hw : (0 : ℚ) < wt j := by exact_mod_cast wt_pos j
  have h1' : (Z : ℚ) ≤ (codes N a r).card * S' / H := by
    rw [le_div_iff₀ hH', mul_comm]; exact_mod_cast h1
  have h3' : ((∑ E ∈ powersetCard e (univ : Finset ρ), (Poor E).card : ℕ) : ℚ) ≤ 2 ^ n * ((2 * n) ^ e * wt j) / P := by
    rw [le_div_iff₀ hP']; exact_mod_cast h3
  have h2' : (S : ℚ) ≤ Z + (∑ E ∈ powersetCard e (univ : Finset ρ), (Poor E).card : ℕ) := by exact_mod_cast h2
  change (S : ℚ) / ((2 * n) ^ e * wt j) ≤ 2 ^ n / P + (codes N a r).card * (2 * n) ^ a / H * ((S' : ℚ) / ((2 * n) ^ (e + a) * wt j))
  rw [div_le_iff₀ hU]
  refine h2'.trans ((add_le_add h1' h3').trans (le_of_eq ?_))
  rw [pow_add]; field_simp; ring

theorem share_single (h : RowSys G rw D) (hG : LinkMatching G) (hj : j + G.ncard = Fintype.card α)
    (hβ : ∀ i, OfType β (rw i) (D i)) {N e b : ℕ} {pos : (Fin r → Bool) → Fin r → List ℕ}
    (hN : BatchBound β N 1 pos) (he : e < Fintype.card ρ) :
    share G rw t F j e (b + N) ≤ (codes N 1 r).card * (2 * Fintype.card α) / (Fintype.card ρ - e : ℕ) *
      share G rw t F j (e + 1) b := by
  classical
  have hle := rows_le h hG hj
  have h1 : ∀ E : Finset ρ, ∃ Φ : (Fin 1 → ρ) → List (Option (Fin 1 × Fin r)) → Stack α → Stack α,
      E.card = e → ∀ T ∈ St (after G rw E), Starts G rw N t r 1 (Fintype.card ρ - e) E Φ T := by
    intro E
    have hr := h.rest E (Subtype.val : {i // i ∉ E} → ρ) Subtype.val_injective fun j => j.2
    obtain ⟨Φ, hΦ⟩ := single hN hr fun i => hβ i.1
    obtain ⟨Φ', hΦ'⟩ := starts_of_rest h (N := N) (t := t) (H := Fintype.card ρ - e) E Φ
    refine ⟨Φ', fun hE T hT => hΦ' T ⟨univ.image fun i => fun _ => i, ?_, fun w hw => ?_⟩⟩
    · rw [card_image_of_injective _ fun i i' e => congrFun e 0, card_univ, Fintype.card_subtype_compl]
      simp [hE]
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hw
      exact ⟨fun c c' _ => Subsingleton.elim _ _, hΦ T hT i⟩
  choose Φ hΦ using h1
  -- no stack is poor, so the first term can be made as small as one likes
  have h2 : ∀ P : ℕ, 0 < P → share G rw t F j e (b + N) ≤ 2 ^ Fintype.card α / P +
      (codes N 1 r).card * (2 * Fintype.card α) / (Fintype.card ρ - e : ℕ) * share G rw t F j (e + 1) b := by
    intro P hP
    have := share_step (F := F) (b := b) h hG hj hβ (H := Fintype.card ρ - e) (by omega) (show e + 1 ≤ _ by omega) (by omega) Φ
      (fun _ => ∅) (P := P) (by simp) hP fun E hE T hT _ => hΦ E hE T hT
    simpa using this
  by_contra hc
  rw [not_le] at hc
  set x := share G rw t F j e (b + N)
  set y := (codes N 1 r).card * (2 * Fintype.card α) / (Fintype.card ρ - e : ℕ) * share G rw t F j (e + 1) b
  obtain ⟨P, hP⟩ := exists_nat_gt ((2 : ℚ) ^ Fintype.card α / (x - y))
  have hxy : 0 < x - y := sub_pos.2 hc
  have hP0 : (0 : ℚ) < P := lt_of_le_of_lt (by positivity) hP
  have h3 := h2 P (by exact_mod_cast hP0)
  rw [div_lt_iff₀ hxy] at hP
  have : (2 : ℚ) ^ Fintype.card α / P < x - y := by rw [div_lt_iff₀ hP0]; linarith
  linarith

theorem share_batch (h : RowSys G rw D) (hG : LinkMatching G) (hj : j + G.ncard = Fintype.card α)
    (hβ : ∀ i, OfType β (rw i) (D i)) {N a e b : ℕ} {pos : (Fin r → Bool) → Fin r → List ℕ} (ha : 0 < a) (hr : 0 < r)
    (hN : BatchBound β N a pos) (hea : e + a ≤ Fintype.card ρ) {W D' l u : ℕ} (hu : 0 < u)
    (hk : 0 < bins r (r * a) W D') (hkj : bins r (r * a) W D' ≤ j) (hkn : bins r (r * a) W D' ^ r ≤ Fintype.card α)
    (hW : Fintype.card α ≤ W * l) (hl : 2 * (r * l) ≤ j)
    (hh : 2 ^ r * (u * bins r (r * a) W D' ^ r + l) ≤ Fintype.card ρ - e) :
    share G rw t F j e (b + N) ≤ 2 ^ Fintype.card α / 2 ^ (D' * Fintype.card α) +
      (codes N a r).card * (2 * Fintype.card α) ^ a / u ^ a * share G rw t F j (e + a) b := by
  classical
  have hle := rows_le h hG hj
  have h1 : ∀ E : Finset ρ, ∃ (Φ : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α)
      (Poor : Finset (Stack α)), E.card = e → Poor.card * 2 ^ (D' * Fintype.card α) ≤ wt (j + e) ∧
        ∀ T ∈ St (after G rw E), T ∉ Poor → Starts G rw N t r a (u ^ a) E Φ T := by
    intro E
    by_cases hE : E.card = e
    swap
    · exact ⟨fun _ _ T => T, ∅, fun h => absurd h hE⟩
    have hs := h.rest E (Subtype.val : {i // i ∉ E} → ρ) Subtype.val_injective fun j => j.2
    have hc : Fintype.card {i // i ∉ E} = Fintype.card ρ - e := by
      rw [Fintype.card_subtype_compl]; simp [hE]
    have hj' : (j + e) + (after G rw E).ncard = Fintype.card α := by
      have := h.card_after hG E; omega
    obtain ⟨Φ, Poor, h2, h3⟩ := many ha hr hN hs (fun i => hβ i.1) (W := W) (D' := D') (n := Fintype.card α) (l := l) (u := u)
      hj' hk (by omega) hkn (by omega) hW (by omega) (by rw [hc]; exact hh)
    obtain ⟨Φ', hΦ'⟩ := starts_of_rest h (N := N) (t := t) (H := u ^ a) E Φ
    exact ⟨Φ', Poor, fun _ => ⟨h2, fun T hT hP => hΦ' T (h3 T hT hP)⟩⟩
  choose Φ Poor h2 using h1
  have := share_step (F := F) (b := b) h hG hj hβ (pow_pos hu a) hea (by omega) Φ Poor (P := 2 ^ (D' * Fintype.card α))
    (fun E hE => (h2 E hE).1) (by positivity) fun E hE => (h2 E hE).2
  push_cast at this
  exact this

omit [DecidableEq ρ] in
/-- at the end only the stacks of `F` are bad -/
theorem share_end (h : RowSys G rw D) (hG : LinkMatching G) (hj : j + G.ncard = Fintype.card α) (hα : 0 < Fintype.card α) {P b : ℕ} (hP : 0 < P)
    (hF : F.card * P ≤ wt (j + Fintype.card ρ)) : share G rw t F j (Fintype.card ρ) b ≤ 1 / P := by
  classical
  have hle := rows_le h hG hj
  have h1 : Bad G rw t F univ b ⊆ F := by
    intro T hT
    obtain ⟨h2, h3⟩ := mem_filter.1 hT
    by_contra hF
    exact h3 ⟨T, h2, hF, 0, Nat.zero_le _, .refl _⟩
  have hw : (0 : ℚ) < wt j := by exact_mod_cast wt_pos j
  have hn : (0 : ℚ) < Fintype.card α := by exact_mod_cast hα
  have hP' : (0 : ℚ) < P := by exact_mod_cast hP
  rw [share, ← card_univ, powersetCard_self, sum_singleton, div_le_div_iff₀ (by positivity) hP', one_mul, card_univ]
  have h2 : (Bad G rw t F univ b).card * P ≤ (2 * Fintype.card α) ^ Fintype.card ρ * wt j :=
    (Nat.mul_le_mul_right _ (card_le_card h1)).trans (hF.trans (wt_add _ _ _ hle))
  exact_mod_cast h2

omit [DecidableEq ρ] in
theorem share_start (b : ℕ) : ((Bad G rw t F ∅ b).card : ℚ) = share G rw t F j 0 b * wt j := by
  have hw : (0 : ℚ) < wt j := by exact_mod_cast wt_pos j
  rw [share, powersetCard_zero, sum_singleton]; field_simp

end
end Pancake.FT
