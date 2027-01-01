import ChainsInt.Inv
import Mathlib.Data.Sym.Card

/-! A set of points whose translates lie in a space of small dimension is a large part of all points;
and an integer function with sum 1 on every line and few values `-1` has no value `-1`. -/

namespace MixedLow

set_option linter.unusedSectionVars false

open Finset Matrix Dense DenseSharp ChainsInt

section
variable {P : Type*} [Fintype P]

/-- In a space of functions of dimension `n` there are `n` points such that no function except `0`
vanishes at all of them. -/
lemma hitting (n : ℕ) : ∀ V : Submodule ℝ (P → ℝ), Module.finrank ℝ V ≤ n →
    ∃ J : Finset P, J.card ≤ n ∧ ∀ f ∈ V, (∀ p ∈ J, f p = 0) → f = 0 := by
  classical
  induction n with
  | zero =>
    intro V hV
    refine ⟨∅, le_rfl, fun f hf _ => ?_⟩
    have h : V = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [h] at hf
    exact (Submodule.mem_bot ℝ).1 hf
  | succ n ih =>
    intro V hV
    by_cases h : ∀ f ∈ V, f = 0
    · exact ⟨∅, by simp, fun f hf _ => h f hf⟩
    push Not at h
    obtain ⟨f, hf, hf0⟩ := h
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hf0
    set V' := V ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : P => ℝ) p)
    have hlt : V' < V := by
      refine lt_of_le_of_ne inf_le_left fun e => ?_
      have : f ∈ V' := e ▸ hf
      exact hp (by simpa using this.2)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨J, hJ, h2⟩ := ih V' (by omega)
    refine ⟨insert p J, (card_insert_le _ _).trans (by omega), fun g hg h3 => h2 g ⟨hg, ?_⟩ ?_⟩
    · simpa using h3 p (mem_insert_self _ _)
    · exact fun q hq => h3 q (mem_insert_of_mem hq)

variable {G : Type*} [Group G] [Fintype G] [MulAction G P]

/-- **Translates in a small space.** If the indicator functions of all translates of a nonempty set
`N` lie in a space of dimension at most `n`, then `N` has at least a part `1/n` of all points. -/
theorem card_le_of_translates [DecidableEq P] [MulAction.IsPretransitive G P] {n : ℕ}
    (V : Submodule ℝ (P → ℝ)) (hV : Module.finrank ℝ V ≤ n) {N : Finset P} (hN : N.Nonempty)
    (h : ∀ g : G, (fun p => if g • p ∈ N then (1 : ℝ) else 0) ∈ V) :
    Fintype.card P ≤ n * N.card := by
  classical
  obtain ⟨J, hJ, h1⟩ := hitting n V hV
  have h2 : ∀ g : G, ∃ p ∈ J, g • p ∈ N := by
    intro g
    by_contra! hcon
    have h3 := h1 _ (h g) fun p hp => by simp [hcon p hp]
    obtain ⟨q, hq⟩ := hN
    have := congrFun h3 (g⁻¹ • q)
    simp [hq] at this
  -- every point is moved into `N` by the same number of elements
  have h3 : ∀ p : P, Fintype.card P * (univ.filter fun g : G => g • p ∈ N).card =
      Fintype.card G * N.card := by
    intro p
    have e : ∀ q : P, (univ.filter fun g : G => g • q ∈ N).card =
        (univ.filter fun g : G => g • p ∈ N).card := by
      intro q
      obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq G p q
      exact card_equiv (Equiv.mulRight x) fun g => by simp [mul_smul]
    have h4 : ∑ q : P, (univ.filter fun g : G => g • q ∈ N).card = ∑ _g : G, N.card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun g _ => ?_
      rw [← card_filter]
      exact card_equiv (MulAction.toPerm g) fun q => by simp
    simp only [e, sum_const, card_univ, smul_eq_mul] at h4
    exact h4
  have h4 : Fintype.card G ≤ ∑ p ∈ J, (univ.filter fun g : G => g • p ∈ N).card := by
    refine le_trans ?_ card_biUnion_le
    rw [← card_univ]
    refine card_le_card fun g _ => ?_
    obtain ⟨p, hp, hg⟩ := h2 g
    exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨mem_univ _, hg⟩⟩
  have h5 := Nat.mul_le_mul_left (Fintype.card P) h4
  rw [mul_sum, sum_congr rfl fun p _ => h3 p, sum_const, smul_eq_mul] at h5
  have hG : 0 < Fintype.card G := Fintype.card_pos
  refine Nat.le_of_mul_le_mul_left (c := Fintype.card G) ?_ hG
  calc Fintype.card G * Fintype.card P = Fintype.card P * Fintype.card G := mul_comm _ _
    _ ≤ J.card * (Fintype.card G * N.card) := h5
    _ ≤ n * (Fintype.card G * N.card) := Nat.mul_le_mul_right _ hJ
    _ = _ := by ring

end

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ}

/-- The functions with sum 1 on every line lie in a space of dimension 15, if `v ≤ 9.005 m`. -/
theorem few_vectors (A : Lines pts m) (hm : 0 < m) (hv0 : 2 * m ≤ Fintype.card P)
    (hv : 1000 * Fintype.card P ≤ 9005 * m) :
    ∃ r : ℕ, r ≤ 14 ∧ ∃ w : Fin r → P → ℝ, ∀ F : P → ℤ, Exact1 pts F →
      ∃ c : Fin r → ℝ, ∀ p, (F p : ℝ) = 1 / 3 + ∑ a, c a * w a p := by
  have hvpos : 0 < Fintype.card P := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hvpos
  have hvR : (1000 : ℝ) * Fintype.card P ≤ 9005 * m := by exact_mod_cast hv
  have hv0R : (2 : ℝ) * m ≤ Fintype.card P := by exact_mod_cast hv0
  set v : ℝ := (Fintype.card P : ℝ)
  have hsv : 2 * m / v * v ≤ 3 * m := by rw [div_mul_cancel₀ _ hv'.ne']; linarith
  obtain ⟨r, hr, w, hw, hcut⟩ := spectral_cut (Bm_symm (pts := pts) (2 * m / v))
    (Bm_psd A hm hvpos hsv) (θ := m / 30) (l := m) (F := 2 * m * v - 4 * m ^ 2) (by linarith)
    (le_of_eq (Bm_frob A hvpos))
  refine ⟨r, ?_, w, fun F hF => ?_⟩
  · by_contra h
    have h15 : (15 : ℝ) ≤ r := by exact_mod_cast (not_le.1 h)
    nlinarith [mul_le_mul_of_nonneg_right h15 (sq_nonneg ((m : ℝ) - m / 30))]
  set φ : P → ℝ := fun p => F p - 1 / 3 with hφ
  have hE : φ - sproj w φ = 0 := by
    have h1 := hcut φ
    rw [Bm_form] at h1
    have h2 : ∀ l, ∑ p ∈ pts l, φ p = 0 := fun l => by
      have h4 : ∑ p ∈ pts l, (F p : ℝ) = 1 := by exact_mod_cast hF l
      simp only [φ, sum_sub_distrib, sum_const, A.three, h4]; norm_num
    simp only [h2] at h1
    have h5 : 0 ≤ 2 * m / v * (∑ p, φ p) ^ 2 := by positivity
    have h6 := dot_self_nonneg (φ - sproj w φ)
    have h7 : (m : ℝ) / 30 * ((φ - sproj w φ) ⬝ᵥ (φ - sproj w φ)) ≤ 0 := by
      refine h1.trans ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
      linarith
    refine dot_self_zero (le_antisymm ?_ h6)
    by_contra! h8
    have : 0 < (m : ℝ) / 30 * ((φ - sproj w φ) ⬝ᵥ (φ - sproj w φ)) := by positivity
    linarith
  refine ⟨fun a => φ ⬝ᵥ w a, fun p => ?_⟩
  have h1 := congrFun hE p
  simp only [Pi.sub_apply, Pi.zero_apply, sproj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
  simp only [hφ] at h1 ⊢
  linarith

variable {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]
  (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
include hG

/-- **A value `-1` is taken at a part `1/120` of the points**, if `v ≤ 9.005 m`. -/
theorem neg_part [MulAction.IsPretransitive G P] (A : Lines pts m) (hm : 0 < m)
    (hv0 : 2 * m ≤ Fintype.card P) (hv : 1000 * Fintype.card P ≤ 9005 * m) {F : P → ℤ}
    (h3 : Three F) (hF : Exact1 pts F) (hne : (neg F).Nonempty) :
    Fintype.card P ≤ 120 * (neg F).card := by
  classical
  obtain ⟨r, hr, w, hw⟩ := few_vectors A hm hv0 hv
  let u : Option (Fin r) → P → ℝ := fun o => o.elim (fun _ => 1) w
  let q : Sym2 (Option (Fin r)) → P → ℝ :=
    Sym2.lift ⟨fun a b => u a * u b, fun a b => mul_comm _ _⟩
  have hq : ∀ a b, u a * u b ∈ Submodule.span ℝ (Set.range q) := fun a b =>
    Submodule.subset_span ⟨s(a, b), rfl⟩
  refine card_le_of_translates (G := G) (Submodule.span ℝ (Set.range q)) ?_ hne fun g => ?_
  · refine (finrank_range_le_card q).trans ?_
    rw [_root_.Sym2.card, Fintype.card_option, Fintype.card_fin]
    exact (Nat.choose_le_choose 2 (by omega : r + 1 + 1 ≤ 16)).trans (by decide)
  · obtain ⟨c, hc⟩ := hw _ (exact1_smul hG hF g)
    let d : Option (Fin r) → ℝ := fun o => o.elim (1 / 3) c
    have e1 : (fun p => (F (g • p) : ℝ)) = ∑ o, d o • u o := by
      funext p
      rw [hc p, Finset.sum_apply, Fintype.sum_option]
      simp [d, u]
    have e2 : (fun p => if g • p ∈ neg F then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) • ((fun p => (F (g • p) : ℝ)) * (fun p => (F (g • p) : ℝ)) -
          u none * fun p => (F (g • p) : ℝ)) := by
      funext p
      have : g • p ∈ neg F ↔ F (g • p) = -1 := by simp [ChainsInt.neg]
      simp only [this]
      rcases h3 (g • p) with h | h | h <;> simp [h, u] <;> norm_num
    rw [e2, e1]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · rw [Finset.sum_mul_sum]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      rw [smul_mul_smul_comm]
      exact Submodule.smul_mem _ _ (hq a b)
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun b _ => ?_
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ (hq none b)

/-- **No value `-1`**, if there are at most `m/21` of them. -/
theorem neg_empty [MulAction.IsPretransitive G P] (A : Lines pts m) (hm : 0 < m)
    (hv : 1000 * Fintype.card P ≤ 9005 * m) {F : P → ℤ} (h3 : Three F) (hF : Exact1 pts F)
    (he : 21 * (neg F).card ≤ m) : neg F = ∅ := by
  by_contra hne
  have hne := nonempty_iff_ne_empty.2 hne
  have h1 := neg_many A hm h3 hF hne
  have h2 := neg_part hG A hm (by omega) hv h3 hF hne
  omega

end MixedLow
