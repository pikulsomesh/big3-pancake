import PancakeBounds.Poor

/-!
# Counting the bad stacks from one layer to an earlier one

`Bad E b`: the stacks after the rows of `E` from which the other rows cannot be carried out with at most
`b` flips more than one per visit, so that the last stack is not in `F`. If every such stack that is not poor
can start `H` batches, then `H` times their number is at most a constant times the number of bad stacks
after `a` more rows.
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α ρ : Type}

theorem flatMap_inj {κ : Type} {t : ℕ} (f g : κ → List α) (hf : ∀ c, (f c).length = t) (hg : ∀ c, (g c).length = t) :
    ∀ L : List κ, L.flatMap f = L.flatMap g → ∀ c ∈ L, f c = g c
  | [], _, c, hc => by simp at hc
  | d :: L, h, c, hc => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h ((hf d).trans (hg d).symm)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h1
    · exact flatMap_inj f g hf hg L h2 c hc

theorem Step.realizes [DecidableEq ρ] {G : Links α} {rw : ρ → Row α} {N t r a : ℕ}
    {Φ : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α} {w : Fin a → ρ} {T T' : Stack α}
    {code : List (Option (Fin a × Fin r))} (h : Step G rw N t r a Φ w T T' code) :
    Realizes T' (after G rw (univ.image w)) := by
  obtain ⟨T0, -, -, h1, h2, -⟩ := h
  rintro l (⟨h3, h4⟩ | ⟨i, hi, h3⟩)
  · exact h2 l h3 fun c => h4 _ (mem_image_of_mem _ (mem_univ c))
  · obtain ⟨c, -, rfl⟩ := mem_image.1 hi; exact h1 c l h3

theorem OfType.length {r t : ℕ} {β : Fin r → List (Cut (Fin t))} {R : Row α} {D : List (Stack α)}
    (h : OfType β R D) : R.length = t := by
  obtain ⟨vis, f, rfl, -⟩ := h; simp

section
variable [Fintype α] [Fintype ρ] [DecidableEq ρ]

open Classical in
noncomputable def Bad (G : Links α) (rw : ρ → Row α) (t : ℕ) (F : Finset (Stack α)) (E : Finset ρ) (b : ℕ) :
    Finset (Stack α) :=
  (St (after G rw E)).filter fun T => ¬ ∃ T' ∈ St (after G rw univ), T' ∉ F ∧
    ∃ m ≤ b + t * (Fintype.card ρ - E.card), SReach m T T'

/-- all codes -/
noncomputable def codes (N a r : ℕ) : Finset (List (Option (Fin a × Fin r))) :=
  (List.finite_length_le (Option (Fin a × Fin r)) N).toFinset

/-- the start of `H` batches, for the state after the rows of `E` -/
def Starts (G : Links α) (rw : ρ → Row α) (N t r a H : ℕ) (E : Finset ρ)
    (Φ : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α) (T : Stack α) : Prop :=
  ∃ Q : Finset (Fin a → ρ), H ≤ Q.card ∧ ∀ w ∈ Q, Function.Injective w ∧ (∀ c, w c ∉ E) ∧
    ∃ T' ∈ St (after G rw (E ∪ univ.image w)), ∃ code ∈ codes N a r, ∃ T0,
      (∃ m ≤ N + a * t, SReach m T T') ∧ RunS ((List.finRange a).flatMap fun c => rw (w c)) T0 T' ∧ T = Φ w code T0

omit [Fintype ρ] in
/-- from a system of the remaining rows to the whole system -/
theorem starts_of_rest {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)} (h : RowSys G rw D) {N t r a H : ℕ}
    (E : Finset ρ) (Φ : (Fin a → {i // i ∉ E}) → List (Option (Fin a × Fin r)) → Stack α → Stack α) :
    ∃ Φ' : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α, ∀ T,
      (∃ Q : Finset (Fin a → {i // i ∉ E}), H ≤ Q.card ∧ ∀ w ∈ Q, Function.Injective w ∧ ∃ T' code,
        Step (after G rw E) (rw ∘ Subtype.val) N t r a Φ w T T' code) → Starts G rw N t r a H E Φ' T := by
  classical
  refine ⟨fun w code T0 => if hw : ∀ c, w c ∉ E then Φ (fun c => ⟨w c, hw c⟩) code T0 else [], ?_⟩
  rintro T ⟨Q, hQ, h1⟩
  refine ⟨Q.image fun w c => (w c).1, ?_, ?_⟩
  · rw [card_image_of_injective _ fun w w' e => funext fun c => Subtype.ext (congrFun e c)]; exact hQ
  · intro w' hw'
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hw'
    obtain ⟨h2, T', code, h3⟩ := h1 w hw
    have h4 := h3.realizes
    have e : after (after G rw E) (rw ∘ Subtype.val) (univ.image w) = after G rw (E ∪ univ.image fun c => (w c).1) := by
      have := h.after_after E (univ.image w) (Function.Embedding.subtype _) fun j => j.2
      rw [show (rw ∘ Subtype.val) = rw ∘ (Function.Embedding.subtype fun i => i ∉ E) from rfl, this,
        Finset.map_eq_image, Finset.image_image]
      rfl
    rw [e] at h4
    obtain ⟨T0, h5, h6, -, -, h7, h8, h9⟩ := h3
    refine ⟨fun c c' hc => h2 (Subtype.ext hc), fun c => (w c).2, T', mem_St.2 ⟨h6, h4⟩, code, ?_, T0, h7, h8, ?_⟩
    · simp [codes, h5]
    · beta_reduce
      rw [dite_eq_left fun c => (w c).2]; exact h9

open Classical in
/-- **From one layer to an earlier one.** -/
theorem layer {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)} (h : RowSys G rw D) (hG : LinkMatching G)
    {r t N a H : ℕ} {β : Fin r → List (Cut (Fin t))} (hβ : ∀ i, OfType β (rw i) (D i)) (F : Finset (Stack α))
    (e b : ℕ) (hea : e + a ≤ Fintype.card ρ)
    (Φ : Finset ρ → (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α)
    (Poor : Finset ρ → Finset (Stack α))
    (hs : ∀ E : Finset ρ, E.card = e → ∀ T ∈ St (after G rw E), T ∉ Poor E → Starts G rw N t r a H E (Φ E) T) :
    H * ∑ E ∈ powersetCard e univ, (Bad G rw t F E (b + N) \ Poor E).card ≤
      (codes N a r).card * ∑ E ∈ powersetCard (e + a) univ, (Bad G rw t F E b).card := by
  classical
  have ht : ∀ i, (rw i).length = t := fun i => (hβ i).length
  let S : Finset (Σ _ : Finset ρ, Stack α) := (powersetCard e univ).sigma fun E => Bad G rw t F E (b + N) \ Poor E
  have hS : ∀ s ∈ S, Starts G rw N t r a H s.1 (Φ s.1) s.2 := by
    rintro ⟨E, T⟩ hs1
    obtain ⟨h1, h2⟩ := mem_sigma.1 hs1
    obtain ⟨h3, h4⟩ := mem_sdiff.1 h2
    exact hs E (mem_powersetCard.1 h1).2 T (mem_filter.1 h3).1 h4
  let Q : (Σ _ : Finset ρ, Stack α) → Finset (Fin a → ρ) := fun s => if hh : s ∈ S then (hS s hh).choose else ∅
  have hQ : ∀ s (hs : s ∈ S), Q s = (hS s hs).choose := fun s hs => dite_eq_left hs
  let X : Finset (Σ _ : (Σ _ : Finset ρ, Stack α), Fin a → ρ) := S.sigma Q
  let Y : Finset (Σ _ : (Σ _ : Finset ρ, Stack α), List (Option (Fin a × Fin r))) :=
    ((powersetCard (e + a) univ).sigma fun E => Bad G rw t F E b).sigma fun _ => codes N a r
  have hX : H * ∑ E ∈ powersetCard e univ, (Bad G rw t F E (b + N) \ Poor E).card ≤ X.card := by
    rw [card_sigma, ← card_sigma (powersetCard e univ), mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    rw [hQ s hs]; exact (hS s hs).choose_spec.1
  have hY : Y.card = (codes N a r).card * ∑ E ∈ powersetCard (e + a) univ, (Bad G rw t F E b).card := by
    rw [card_sigma, sum_const, card_sigma, smul_eq_mul, mul_comm]
  rw [← hY]
  refine hX.trans ?_
  -- what a batch does
  have key : ∀ x ∈ X, ∃ y ∈ Y, y.1.1 = x.1.1 ∪ univ.image x.2 ∧ Function.Injective x.2 ∧ (∀ c, x.2 c ∉ x.1.1) ∧
      ∃ T0, RunS ((List.finRange a).flatMap fun c => rw (x.2 c)) T0 y.1.2 ∧ x.1.2 = Φ x.1.1 x.2 y.2 T0 := by
    rintro ⟨⟨E, T⟩, w⟩ hx
    obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    have h2 : w ∈ (hS _ h1).choose := by have := hQ _ h1; rw [← this]; exact h2
    obtain ⟨h3, h4, T', hT', code, hcode, T0, ⟨m, hm, h5⟩, h6, h7⟩ := (hS _ h1).choose_spec.2 w h2
    obtain ⟨h8, h9⟩ := mem_sigma.1 h1
    have h8 : E.card = e := (mem_powersetCard.1 h8).2
    have hc : (E ∪ univ.image w).card = e + a := by
      rw [card_union_of_disjoint, card_image_of_injective _ h3, card_univ, Fintype.card_fin, h8]
      rw [disjoint_right]
      intro i hi
      obtain ⟨c, -, rfl⟩ := mem_image.1 hi; exact h4 c
    refine ⟨⟨⟨E ∪ univ.image w, T'⟩, code⟩, mem_sigma.2 ⟨mem_sigma.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, ?_⟩, hcode⟩,
      rfl, h3, h4, T0, h6, h7⟩
    refine mem_filter.2 ⟨hT', ?_⟩
    rintro ⟨T2, hT2, h10, m', hm', h11⟩
    refine (mem_filter.1 (mem_sdiff.1 h9).1).2 ⟨T2, hT2, h10, m + m', ?_, h5.trans h11⟩
    change m' ≤ b + t * (Fintype.card ρ - (E ∪ univ.image w).card) at hm'
    rw [hc] at hm'
    change m + m' ≤ b + N + t * (Fintype.card ρ - E.card)
    rw [h8, show Fintype.card ρ - e = a + (Fintype.card ρ - (e + a)) by omega, Nat.mul_add, Nat.mul_comm t a]
    have hm : m ≤ N + a * t := hm
    omega
  choose! f hf1 hf2 hf3 hf4 hf5 using key
  refine card_le_card_of_injOn f hf1 ?_
  intro x hx x' hx' hxx
  obtain ⟨T0, h1, h2⟩ := hf5 x hx
  obtain ⟨T0', h3, h4⟩ := hf5 x' hx'
  rw [← hxx] at h3 h4
  have hfull : Full (f x).1.2 := by
    have := (mem_sigma.1 (mem_sigma.1 (hf1 x hx)).1).2
    exact (mem_St.1 (mem_filter.1 this).1).1
  have hlen : ∀ w : Fin a → ρ, ((List.finRange a).flatMap fun c => rw (w c)).length = a * t := fun w => by
    rw [List.length_flatMap]; simp [ht]
  have hrow : ∀ i i' v, v ∈ rw i → ∀ v' ∈ rw i', ∀ e, e ∈ cut v → e ∈ cut v' → i = i' := by
    intro i i' v hv v' hv' e he he'
    by_contra hi
    obtain ⟨C, hC, h5⟩ := h.cover i v hv e he
    obtain ⟨C', hC', h6⟩ := h.cover i' v' hv' e he'
    exact h.disj i i' hi C hC C' hC' _ h5 h6
  obtain ⟨h5, rfl⟩ := RunS.inj ((hlen _).trans (hlen _).symm) hfull.1 h1 h3 (by
    intro v hv v' hv' hvv
    obtain ⟨c, _, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨c', _, hv'⟩ := List.mem_flatMap.1 hv'
    have hi := hrow _ _ v hv v' hv' v.2 (by simp [cut]) (by simp [cut, hvv])
    rw [← hi] at hv'
    exact (apart hG (h.nodup _) (h.cutsG _)).out v hv v' hv' hvv)
  have hw : x.2 = x'.2 := by
    funext c
    have h6 := flatMap_inj _ _ (fun c => ht (x.2 c)) (fun c => ht (x'.2 c)) _ h5 c (List.mem_finRange c)
    obtain ⟨v, V, h7⟩ := List.exists_cons_of_ne_nil (h.ne (x.2 c))
    have h8 : v ∈ rw (x.2 c) := by rw [h7]; simp
    exact hrow _ _ v h8 v (h6 ▸ h8) v.1 (by simp [cut]) (by simp [cut])
  have hE : x.1.1 = x'.1.1 := by
    have e1 : ∀ y : (Σ _ : (Σ _ : Finset ρ, Stack α), Fin a → ρ), (∀ c, y.2 c ∉ y.1.1) →
        y.1.1 = (y.1.1 ∪ univ.image y.2) \ univ.image y.2 := by
      intro y hy
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint]
      rw [disjoint_right]
      intro i hi
      obtain ⟨c, -, rfl⟩ := mem_image.1 hi; exact hy c
    rw [e1 x (hf4 x hx), e1 x' (hf4 x' hx'), ← hf2 x hx, ← hf2 x' hx', hxx, hw]
  have hT : x.1.2 = x'.1.2 := by rw [h2, h4, hE, hw]
  obtain ⟨⟨E, T⟩, w⟩ := x
  obtain ⟨⟨E', T'⟩, w'⟩ := x'
  simp only at hw hE hT
  subst hw; subst hE; subst hT; rfl

end
end Pancake.FT
