import ChainsInt.Inv
import Mathlib.GroupTheory.Perm.Fin

/-! **Few points**: if `v < 3.6 m` and the error is small, then the points have an invariant colouring with
3 colours in which every line has one point of each colour. -/

namespace ChainsInt

set_option linter.unusedSectionVars false

open Finset Dense DenseSharp

variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
  {pts : L → Finset P} {m : ℕ} {G : Type*} [Group G] [Fintype G] [MulAction G P] [MulAction G L]

/-- An invariant colouring with 3 colours, with different colours on every line. -/
def Coloured (G : Type*) [Group G] [MulAction G P] (pts : L → Finset P) : Prop :=
  ∃ (κ : P → Fin 3) (π : G →* Equiv.Perm (Fin 3)), (∀ g p, κ (g • p) = π g (κ p)) ∧
    ∀ l, ∀ p ∈ pts l, ∀ q ∈ pts l, κ p = κ q → p = q

/-- Four exact functions with values 0, 1 need `3.6 m` points. -/
lemma four (A : Lines pts m) (hm : 0 < m) (S : Finset (P → ℤ)) (hS : S.card = 4)
    (h01 : ∀ F ∈ S, ∀ p, F p = 0 ∨ F p = 1) (hF : ∀ F ∈ S, Exact1 pts F) :
    18 * m ≤ 5 * Fintype.card P := by
  have h1 : ∀ F ∈ S, 3 * ∑ p, F p = Fintype.card P := fun F h => total A hm (hF F h)
  have hsq : ∀ F ∈ S, ∀ p, F p * F p = F p := fun F h p => by
    rcases h01 F h p with h | h <;> rw [h] <;> rfl
  have h2 : ∀ F ∈ S, ∀ F' ∈ S, 3 * ∑ p, F p * F' p ≤
      Fintype.card P - 3 * m + if F = F' then 3 * (m : ℤ) else 0 := by
    intro F h F' h'
    by_cases he : F = F'
    · subst he
      rw [ite_eq_left rfl, sum_congr rfl fun p _ => hsq F h p, h1 F h]; linarith
    · rw [ite_eq_right he]
      have h3 := dist_ge A (hF F h) (hF F' h') he
      have h4 : ∑ p, (F p - F' p) ^ 2 = ∑ p, F p + ∑ p, F' p - 2 * ∑ p, F p * F' p := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun p _ => by linear_combination hsq F h p + hsq F' h' p
      have h5 := h1 F h
      have h6 := h1 F' h'
      omega
  have h3 : ∀ p, 3 * ∑ F ∈ S, F p ≤ 2 + ∑ F ∈ S, ∑ F' ∈ S, F p * F' p := fun p => by
    rw [← sum_mul_sum]
    generalize ∑ F ∈ S, F p = x
    rcases le_or_gt x 1 with h | h
    · nlinarith
    · nlinarith
  have h4 := sum_le_sum fun p (_ : p ∈ univ) => h3 p
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul, sum_comm (s := univ),
    sum_congr rfl fun F (_ : F ∈ S) => sum_comm (s := univ) (t := S)] at h4
  have h5 : 3 * ∑ F ∈ S, ∑ p, F p = 4 * Fintype.card P := by
    rw [mul_sum, sum_congr rfl h1, sum_const, hS, nsmul_eq_mul]; rfl
  have h6 := sum_le_sum fun F (h : F ∈ S) => sum_le_sum fun F' (h' : F' ∈ S) => h2 F h F' h'
  simp only [← mul_sum] at h6
  have h7 : ∑ F ∈ S, ∑ F' ∈ S, ((Fintype.card P : ℤ) - 3 * m + if F = F' then 3 * (m : ℤ) else 0) =
      16 * ((Fintype.card P : ℤ) - 3 * m) + 12 * m := by
    simp only [sum_add_distrib, sum_const, hS, nsmul_eq_mul, sum_ite_eq, sum_ite_mem, inter_self]
    push_cast; ring
  rw [h7] at h6
  omega

variable (hG : ∀ (g : G) (l : L) (p : P), g • p ∈ pts (g • l) ↔ p ∈ pts l)
include hG

/-- **The colouring**, from one exact function with values 0, 1. -/
theorem coloured_of_exact [MulAction.IsPretransitive G P] (A : Lines pts m) (hm : 0 < m)
    (hv0 : 0 < Fintype.card P) (hv : 5 * Fintype.card P < 18 * m) {F : P → ℤ}
    (h01 : ∀ p, F p = 0 ∨ F p = 1) (hF : Exact1 pts F) : Coloured G pts := by
  classical
  set T : Finset (P → ℤ) := univ.image fun g : G => fun p => F (g • p)
  have hT : ∀ {f}, f ∈ T ↔ ∃ g : G, (fun p => F (g • p)) = f := by simp [T]
  have T01 : ∀ f ∈ T, ∀ p, f p = 0 ∨ f p = 1 := fun f hf p => by
    obtain ⟨g, rfl⟩ := hT.1 hf; exact h01 _
  have TF : ∀ f ∈ T, Exact1 pts f := fun f hf => by
    obtain ⟨g, rfl⟩ := hT.1 hf; exact exact1_smul hG hF g
  have Tm : ∀ (h : G), ∀ f ∈ T, (fun p => f (h • p)) ∈ T := fun h f hf => by
    obtain ⟨g, rfl⟩ := hT.1 hf; exact hT.2 ⟨g * h, by simp only [mul_smul]⟩
  obtain ⟨p₀⟩ : Nonempty P := Fintype.card_pos_iff.1 hv0
  have hconst : ∀ p, ∑ f ∈ T, f p = ∑ f ∈ T, f p₀ := fun p => by
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G p₀ p
    refine sum_bij' (fun f _ => fun p => f (h • p)) (fun f _ => fun p => f (h⁻¹ • p))
      (fun f hf => Tm h f hf) (fun f hf => Tm h⁻¹ f hf) (fun f _ => ?_) (fun f _ => ?_)
      fun f _ => rfl
    · funext p; simp only [smul_inv_smul]
    · funext p; simp only [inv_smul_smul]
  obtain ⟨l₀, hl₀⟩ : ∃ l, p₀ ∈ pts l := by
    have h1 := A.deg p₀
    obtain ⟨l, hl⟩ := card_pos.1 (h1 ▸ hm)
    exact ⟨l, (mem_filter.1 hl).2⟩
  have hcard : (T.card : ℤ) = 3 * ∑ f ∈ T, f p₀ := by
    have h1 : ∑ p ∈ pts l₀, ∑ f ∈ T, f p = ∑ f ∈ T, ∑ p ∈ pts l₀, f p := sum_comm
    rw [sum_congr rfl fun p _ => hconst p, sum_congr rfl fun f hf => TF f hf l₀, sum_const, sum_const,
      A.three, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  have hTne : 0 < T.card := card_pos.2 ⟨_, hT.2 ⟨1, rfl⟩⟩
  have hT4 : T.card < 4 := by
    by_contra! h
    obtain ⟨S, hS, h4⟩ := exists_subset_card_eq h
    have := four A hm S h4 (fun f hf => T01 f (hS hf)) fun f hf => TF f (hS hf)
    omega
  have hT3 : T.card = 3 := by omega
  have hone : ∀ p, ∑ f ∈ T, f p = 1 := fun p => by rw [hconst]; omega
  have hex : ∀ p, ∃ f ∈ T, f p = 1 := fun p => by
    by_contra! h
    have := hone p
    rw [sum_eq_zero fun f hf => (T01 f hf p).resolve_right (h f hf)] at this
    simp at this
  have huni : ∀ p, ∀ f ∈ T, ∀ f' ∈ T, f p = 1 → f' p = 1 → f = f' := fun p f hf f' hf' h h' => by
    by_contra hne
    have h1 := hone p
    rw [← add_sum_erase _ _ hf, ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, hf'⟩), h, h'] at h1
    have h2 : 0 ≤ ∑ x ∈ (T.erase f).erase f', x p := sum_nonneg fun x hx => by
      rcases T01 x (mem_of_mem_erase (mem_of_mem_erase hx)) p with h | h <;> omega
    omega
  choose κ hκ hκ1 using hex
  let act : MulAction G T :=
    { smul := fun g f => ⟨fun p => f.1 (g⁻¹ • p), Tm _ _ f.2⟩
      one_smul := fun f => Subtype.ext (funext fun p => by
        change f.1 ((1 : G)⁻¹ • p) = f.1 p; rw [inv_one, one_smul])
      mul_smul := fun g h f => Subtype.ext (funext fun p => by
        change f.1 ((g * h)⁻¹ • p) = f.1 (h⁻¹ • g⁻¹ • p); rw [mul_inv_rev, mul_smul]) }
  have hact : ∀ (g : G) (f : T) (p : P), (g • f).1 p = f.1 (g⁻¹ • p) := fun _ _ _ => rfl
  let e : T ≃ Fin 3 := T.equivFinOfCardEq hT3
  refine ⟨fun p => e ⟨κ p, hκ p⟩, (e.permCongrHom : _ →* _).comp (MulAction.toPermHom G T),
    fun g p => ?_, fun l p hp q hq h => ?_⟩
  · have h1 : (⟨κ (g • p), hκ _⟩ : T) = g • ⟨κ p, hκ p⟩ := Subtype.ext <|
      huni (g • p) _ (hκ _) _ (g • (⟨κ p, hκ p⟩ : T)).2 (hκ1 _) (by
        rw [hact, inv_smul_smul]; exact hκ1 p)
    simp only [h1]
    simp [Equiv.permCongrHom, Equiv.permCongr_apply]
  · have h1 : κ p = κ q := congrArg Subtype.val (e.injective h)
    by_contra hne
    have h2 := TF _ (hκ p) l
    rw [← add_sum_erase _ _ hp, ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hne, hq⟩), hκ1 p, h1,
      hκ1 q] at h2
    have h3 : 0 ≤ ∑ x ∈ ((pts l).erase p).erase q, κ q x := sum_nonneg fun x _ => by
      rcases T01 _ (hκ q) x with h | h <;> omega
    omega

/-- **Few points.** If the error of a set `Z` is at most `m² / 450` and `0 < v < 3.6 m`, then the points
have an invariant colouring with 3 colours, with one point of each colour on every line. -/
theorem coloured [MulAction.IsPretransitive G L] [MulAction.IsPretransitive G P] (A : Lines pts m)
    (hm : 0 < m) (hv0 : 0 < Fintype.card P) (hv : 5 * Fintype.card P < 18 * m) (Z : Finset P)
    (hZ : 450 * err pts Z ≤ m * m) : Coloured G pts := by
  obtain ⟨F, h3, hF, h1⟩ := lemmaF hG A hm Z hZ
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have he : 80 * (exc F Z).card ≤ m := by
    have h2 : (m : ℤ) * (76 * 450 * (exc F Z).card) ≤ m * (231 * m) := by nlinarith
    have h4 := le_of_mul_le_mul_left h2 hm'
    omega
  have h4 := neg_le_exc F Z
  have h5 : neg F = ∅ := by
    by_contra hne
    have := neg_many A hm h3 hF (nonempty_iff_ne_empty.2 hne)
    omega
  refine coloured_of_exact hG A hm hv0 hv (fun p => (h3 p).resolve_left fun h => ?_) hF
  have : p ∈ neg F := mem_filter.2 ⟨mem_univ _, h⟩
  rw [h5] at this; simp at this

end ChainsInt
