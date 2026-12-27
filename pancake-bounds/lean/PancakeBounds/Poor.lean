import PancakeBounds.Step
import PancakeBounds.Orders
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Finite.List

/-!
# Most stacks have many batches

`St G` are the stacks that realize `G`. There are `wt j = 2 ^ j * j !` of them, where `j` is the number of
pieces, and all but a share `2 ^ (-D n)` of them can start `h ^ a` different batches of `a` rows.
-/

namespace Pancake.FT
open Pancake.Rows Pancake.Orders Finset

variable {α π ρ : Type}

theorem Full.length [Fintype α] {T : Stack α} (h : Full T) : T.length = Fintype.card α := by
  classical
  have h1 : (T.map Prod.fst).toFinset = univ := by ext a; simpa using h.2 a
  rw [← Finset.card_univ, ← h1, List.toFinset_card_of_nodup h.1, List.length_map]

theorem full_finite [Fintype α] : {T : Stack α | Full T}.Finite :=
  (List.finite_length_eq (End α) (Fintype.card α)).subset fun _ hT => Full.length hT

/-- all signed orders -/
noncomputable def allSt (α : Type) [Fintype α] : Finset (Stack α) := (full_finite (α := α)).toFinset

theorem mem_allSt [Fintype α] {T : Stack α} : T ∈ allSt α ↔ Full T := by simp [allSt]

open Classical in
/-- the stacks that realize `G` -/
noncomputable def St [Fintype α] (G : Links α) : Finset (Stack α) := (allSt α).filter fun T => Realizes T G

theorem mem_St [Fintype α] {G : Links α} {T : Stack α} : T ∈ St G ↔ Full T ∧ Realizes T G := by
  simp [St, mem_allSt]

def wt (j : ℕ) : ℕ := 2 ^ j * j.factorial

section
variable [Fintype π] [DecidableEq π] {j : ℕ}

theorem place_lt {W : Stack π} (h : Full W) (hj : Fintype.card π = j) (p : π) : place W p < j := by
  rw [← hj, ← h.length, ← List.length_map (f := Prod.fst)]
  exact List.idxOf_lt_length_of_mem (h.2 p)

/-- the order of the pieces -/
noncomputable def orderOf' (W : Stack π) (h : Full W) (hj : Fintype.card π = j) : π ≃ Fin j :=
  Equiv.ofBijective (fun p => ⟨place W p, place_lt h hj p⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q e => ?_, by simp [hj]⟩
    have := congrArg Fin.val e
    exact (List.idxOf_inj (h.2 p)).1 this)

/-- the sign of a piece -/
def signOf (W : Stack π) (p : π) : Bool := decide ((p, true) ∈ W)

omit [Fintype π] in
theorem sign_mem {W : Stack π} (h : Full W) (p : π) : (p, signOf W p) ∈ W := by
  obtain ⟨⟨q, s⟩, hx, rfl⟩ := List.mem_map.1 (h.2 p)
  by_cases hp : (q, true) ∈ W
  · simp [signOf, hp]
  · have : signOf W q = false := by simp [signOf, hp]
    simp only
    rw [this]
    cases s
    · exact hx
    · exact absurd hx hp

/-- the stack with a given order and given signs -/
def mk (σ : π ≃ Fin j) (ε : π → Bool) : Stack π := (List.finRange j).map fun i => (σ.symm i, ε (σ.symm i))

omit [Fintype π] [DecidableEq π] in
theorem mk_full (σ : π ≃ Fin j) (ε : π → Bool) : Full (mk σ ε) := by
  have e : (mk σ ε).map Prod.fst = (List.finRange j).map σ.symm := by simp [mk, Function.comp_def]
  refine ⟨?_, fun p => ?_⟩
  · rw [e]; exact (List.nodup_finRange j).map σ.symm.injective
  · rw [e]; exact List.mem_map.2 ⟨σ p, List.mem_finRange _, by simp⟩

theorem mk_eq {W : Stack π} (h : Full W) (hj : Fintype.card π = j) : mk (orderOf' W h hj) (signOf W) = W := by
  have hl : W.length = j := h.length.trans hj
  refine List.ext_getElem (by simp [mk, hl]) fun i h1 h2 => ?_
  have h3 : (orderOf' W h hj).symm ⟨i, hl ▸ h2⟩ = W[i].1 := by
    rw [Equiv.symm_apply_eq]
    refine Fin.ext ?_
    have := h.1.idxOf_getElem i (by simpa using h2)
    simp only [List.getElem_map] at this
    exact this.symm
  have h4 : signOf W W[i].1 = W[i].2 := by
    obtain ⟨k, hk, h5⟩ := List.getElem_of_mem (sign_mem h W[i].1)
    have := (h.1.getElem_inj_iff (hi := by simpa using hk) (hj := by simpa using h2)).1 (by simp [h5])
    subst this
    exact (congrArg Prod.snd h5).symm
  have h5 : (mk (orderOf' W h hj) (signOf W))[i] = ((orderOf' W h hj).symm ⟨i, hl ▸ h2⟩,
      signOf W ((orderOf' W h hj).symm ⟨i, hl ▸ h2⟩)) := by simp [mk]
  rw [h5, h3, h4]

omit [Fintype π] [DecidableEq π] in
theorem mk_inj {σ σ' : π ≃ Fin j} {ε ε' : π → Bool} (h : mk σ ε = mk σ' ε') : σ = σ' ∧ ε = ε' := by
  have h1 := List.map_inj_left.1 h
  have h2 : ∀ i, σ.symm i = σ'.symm i ∧ ε (σ.symm i) = ε' (σ'.symm i) := fun i => by
    simpa using h1 i (List.mem_finRange i)
  have h3 : σ.symm = σ'.symm := Equiv.ext fun i => (h2 i).1
  have h4 : σ = σ' := by simpa using congrArg Equiv.symm h3
  subst h4
  exact ⟨rfl, funext fun p => by simpa using (h2 (σ p)).2⟩

theorem wt_le_all (hj : Fintype.card π = j) : wt j ≤ (allSt π).card := by
  have h1 : wt j = (univ : Finset ((π ≃ Fin j) × (π → Bool))).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_equiv (Fintype.equivFinOfCardEq hj), hj, Fintype.card_fun,
      Fintype.card_bool, hj, wt, mul_comm]
  rw [h1]
  refine Finset.card_le_card_of_injOn (fun p => mk p.1 p.2) (fun p _ => by
    rw [Finset.mem_coe, mem_allSt]; exact mk_full _ _) ?_
  intro p _ q _ h
  obtain ⟨h1, h2⟩ := mk_inj h
  exact Prod.ext h1 h2

open Classical in
/-- the signs give a factor `2 ^ j` -/
theorem card_by_order (hj : Fintype.card π = j) (P : (π ≃ Fin j) → Prop) :
    ((allSt π).filter fun W => ∃ h : Full W, P (orderOf' W h hj)).card ≤
      2 ^ j * ({σ : π ≃ Fin j | P σ} : Finset _).card := by
  have h1 : 2 ^ j * ({σ : π ≃ Fin j | P σ} : Finset _).card =
      ((({σ : π ≃ Fin j | P σ} : Finset _) ×ˢ (univ : Finset (π → Bool))).image fun p => mk p.1 p.2).card := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hj,
      mul_comm]
    intro p _ q _ h
    obtain ⟨h1, h2⟩ := mk_inj h
    exact Prod.ext h1 h2
  rw [h1]
  refine Finset.card_le_card fun W hW => ?_
  obtain ⟨h, h2⟩ := (Finset.mem_filter.1 hW).2
  exact Finset.mem_image.2 ⟨(orderOf' W h hj, signOf W), by simpa using h2, mk_eq h hj⟩

end

/-- there are at least `wt j` stacks -/
theorem wt_le_St [Fintype α] {G : Links α} {T : Stack α} (hT : Full T) (hTG : Realizes T G) {j : ℕ}
    (hj : j + G.ncard = Fintype.card α) : wt j ≤ (St G).card := by
  obtain ⟨m, B, hB, -⟩ := exists_pieceSplit hT hTG
  have h1 : Fintype.card (Fin m) = j := by have := hB.card; omega
  refine (wt_le_all h1).trans ?_
  refine Finset.card_le_card_of_injOn (flat B) (fun W hW => ?_) fun V _ W _ h => hB.flat_inj h
  have hW := mem_allSt.1 (Finset.mem_coe.1 hW)
  exact Finset.mem_coe.2 (mem_St.2 ⟨hB.flat_full hW, hB.flat_realizes hW⟩)

section
variable [Fintype α] [Fintype ρ] {G : Links α} {rw : ρ → Row α} {D : ρ → List (Stack α)}

omit [Fintype ρ] in
/-- **Every stack can start with every row.** -/
theorem single {r t N : ℕ} {β : Fin r → List (Cut (Fin t))} {pos : (Fin r → Bool) → Fin r → List ℕ}
    (hN : BatchBound β N 1 pos) (h : RowSys G rw D) (hβ : ∀ i, OfType β (rw i) (D i)) :
    ∃ Φ : (Fin 1 → ρ) → List (Option (Fin 1 × Fin r)) → Stack α → Stack α, ∀ T ∈ St G, ∀ i : ρ,
      ∃ T' code, Step G rw N t r 1 Φ (fun _ => i) T T' code := by
  classical
  by_cases hne : ∃ T, T ∈ St G
  swap
  · exact ⟨fun _ _ T => T, fun T hT => absurd ⟨T, hT⟩ hne⟩
  obtain ⟨T1, hT1⟩ := hne
  obtain ⟨h1, h2⟩ := mem_St.1 hT1
  obtain ⟨m, B, hB, -⟩ := exists_pieceSplit h1 h2
  obtain ⟨vis, x, ω, hL⟩ := exists_located h hβ hB h1 h2
  obtain ⟨Φ, hΦ⟩ := step_of_columns one_pos hN h hB hL
  refine ⟨Φ, fun T hT i => ?_⟩
  obtain ⟨W, hW, rfl⟩ := hB.exists_order (mem_St.1 hT).1 (mem_St.1 hT).2
  -- sort the pieces of the row by their places
  let q : Fin r → ℕ := fun b => place W (x i b)
  have hq : Function.Injective q := fun b b' e =>
    (hL.inj i i b b' ((List.idxOf_inj (hW.2 _)).1 e)).2
  refine hΦ W (fun _ => i) (fun b => signOf W (x i b) == ω i b) (Tuple.sort q) hW
    (fun c c' _ => Subsingleton.elim _ _) (fun c b => ?_) (fun b b' hb _ _ => ?_) (fun b c c' hc => ?_)
  · have := sign_mem hW (x i b)
    have e : ((signOf W (x i b) == ω i b) == ω i b) = signOf W (x i b) := by
      cases signOf W (x i b) <;> cases ω i b <;> rfl
    rw [e]; exact this
  · have h3 := Tuple.monotone_sort q hb.le
    exact lt_of_le_of_ne h3 fun e => hb.ne ((Tuple.sort q).injective (hq e))
  · rw [Subsingleton.elim c c'] at hc; exact absurd hc (lt_irrefl _)

/-- **Most stacks can start with many batches.** -/
theorem many {r t N a : ℕ} (ha : 0 < a) (hr : 0 < r) {β : Fin r → List (Cut (Fin t))}
    {pos : (Fin r → Bool) → Fin r → List ℕ} (hN : BatchBound β N a pos) (h : RowSys G rw D)
    (hβ : ∀ i, OfType β (rw i) (D i)) {j W D' n l u : ℕ} (hj : j + G.ncard = Fintype.card α)
    (hk : 0 < bins r (r * a) W D') (hkj : bins r (r * a) W D' ≤ j) (hkn : bins r (r * a) W D' ^ r ≤ n)
    (hρ : Fintype.card ρ ≤ n) (hW : n ≤ W * l) (hl : 2 * (r * l) ≤ j)
    (hh : 2 ^ r * (u * bins r (r * a) W D' ^ r + l) ≤ Fintype.card ρ) :
    ∃ (Φ : (Fin a → ρ) → List (Option (Fin a × Fin r)) → Stack α → Stack α) (Poor : Finset (Stack α)),
      Poor.card * 2 ^ (D' * n) ≤ wt j ∧ ∀ T ∈ St G, T ∉ Poor → ∃ Q : Finset (Fin a → ρ), u ^ a ≤ Q.card ∧
        ∀ w ∈ Q, Function.Injective w ∧ ∃ T' code, Step G rw N t r a Φ w T T' code := by
  classical
  by_cases hne : ∃ T, T ∈ St G
  swap
  · exact ⟨fun _ _ T => T, ∅, by simp, fun T hT => absurd ⟨T, hT⟩ hne⟩
  obtain ⟨T1, hT1⟩ := hne
  obtain ⟨h1, h2⟩ := mem_St.1 hT1
  obtain ⟨m, B, hB, -⟩ := exists_pieceSplit h1 h2
  obtain ⟨vis, x, ω, hL⟩ := exists_located h hβ hB h1 h2
  obtain ⟨Φ, hΦ⟩ := step_of_columns ha hN h hB hL
  have hm : Fintype.card (Fin m) = j := by have := hB.card; omega
  let X : ρ × Fin r ↪ Fin m := ⟨fun p => x p.1 p.2, fun p p' e => by
    obtain ⟨h3, h4⟩ := hL.inj _ _ _ _ e; exact Prod.ext h3 h4⟩
  let P : (Fin m ≃ Fin j) → Prop := fun σ => ∃ χ : ρ → Fin (2 ^ r), ∀ s, ¬ Rich hk X σ χ s (r * a) u
  let PW : Finset (Stack (Fin m)) := (allSt (Fin m)).filter fun W => ∃ h : Full W, P (orderOf' W h hm)
  refine ⟨Φ, PW.image (flat B), ?_, fun T hT hTP => ?_⟩
  · have h3 : ({σ : Fin m ≃ Fin j | P σ} : Finset _).card * 2 ^ (D' * n) ≤ j.factorial :=
      rich (Nat.mul_pos hr ha) (by positivity) hk hkj hkn hm hρ hW hl hh X
    calc _ ≤ PW.card * 2 ^ (D' * n) := Nat.mul_le_mul_right _ Finset.card_image_le
      _ ≤ 2 ^ j * ({σ : Fin m ≃ Fin j | P σ} : Finset _).card * 2 ^ (D' * n) :=
          Nat.mul_le_mul_right _ (by convert card_by_order hm P)
      _ = 2 ^ j * (({σ : Fin m ≃ Fin j | P σ} : Finset _).card * 2 ^ (D' * n)) := by ring
      _ ≤ wt j := Nat.mul_le_mul_left _ h3
  · obtain ⟨V, hV, rfl⟩ := hB.exists_order (mem_St.1 hT).1 (mem_St.1 hT).2
    have h3 : ¬ P (orderOf' V hV hm) := fun h4 => hTP (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨mem_allSt.2 hV, hV, h4⟩))
    let e : (Fin r → Bool) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
    let sg : ρ → Fin r → Bool := fun i b => signOf V (x i b) == ω i b
    have h4 : ∃ s, Rich hk X (orderOf' V hV hm) (fun i => e (sg i)) s (r * a) u := by
      by_contra h5
      push Not at h5
      exact h3 ⟨_, h5⟩
    obtain ⟨s0, h4⟩ := h4
    let s := e.symm s0
    -- the prescribed orders of the columns as permutations
    have hp : ∀ b, (pos s b).Perm (List.range a) := hN.1 s
    have hlt : ∀ b (c : Fin a), (pos s b).idxOf c.1 < a := fun b c => by
      have := List.idxOf_lt_length_of_mem ((hp b).mem_iff.2 (List.mem_range.2 c.2))
      rwa [(hp b).length_eq, List.length_range] at this
    let p : Fin r → Equiv.Perm (Fin a) := fun b => Equiv.ofBijective (fun c => ⟨(pos s b).idxOf c.1, hlt b c⟩) (by
      refine Finite.injective_iff_bijective.1 fun c c' h5 => Fin.ext ?_
      exact (List.idxOf_inj ((hp b).mem_iff.2 (List.mem_range.2 c.2))).1 (congrArg Fin.val h5))
    obtain ⟨τ, Q, h5, h6⟩ := batches hk h4 p
    refine ⟨Q, h5, fun w hw => ?_⟩
    obtain ⟨h7, h8, h9⟩ := h6 w hw
    have h10 : Function.Injective w := by
      intro c c' h11
      by_contra hc
      rcases lt_or_gt_of_ne ((p ⟨0, hr⟩).injective.ne hc) with h12 | h12
      · have := h9 ⟨0, hr⟩ c c' h12; rw [h11] at this; exact lt_irrefl _ this
      · have := h9 ⟨0, hr⟩ c' c h12; rw [h11] at this; exact lt_irrefl _ this
    refine ⟨h10, hΦ V w s τ hV h10 (fun c b => ?_) (fun i i' hi c c' => h8 i i' hi c c') fun b c c' hc => h9 b c c' hc⟩
    have h11 : sg (w c) = s := (Equiv.eq_symm_apply e).2 (h7 c)
    have h12 := sign_mem hV (x (w c) b)
    have e : (s b == ω (w c) b) = signOf V (x (w c) b) := by
      rw [← h11]; simp only [sg]
      cases signOf V (x (w c) b) <;> cases ω (w c) b <;> rfl
    rw [e]; exact h12

end
end Pancake.FT
