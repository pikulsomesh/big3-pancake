import EvenRot.Share

/-! The tree on the double cover, for degree `2n ≥ 44`. At most one block has few vertices outside its
single vertices, and at most two blocks are sheets, that is, have one vertex over almost every point. All
other blocks are paid in full. -/

namespace EvenRot

universe u

open Finset HardCase Explode EvenAll
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

/-- Few vertices are not in `A`. -/
def Few (n : ℕ) (A : Finset V') : Prop := Aᶜ.card + 7 ≤ n

/-- `A` and its complement meet almost all points. -/
def Sheet (π : V' → V) (w : V → ℕ) (n : ℕ) (A : Finset V') : Prop :=
  ¬ Few n A ∧ ∑ W ∈ (A.image π)ᶜ, w W ≤ 11 ∧ ∑ W ∈ (Aᶜ.image π)ᶜ, w W ≤ 11

/-- What a block may lack. -/
noncomputable def lack (π : V' → V) (w : V → ℕ) (n : ℕ) (A : Finset V') : ℚ :=
  if Few n A then 2 * (n - 1) else if Sheet π w n A then n + 1 else 0

/-- Arithmetic for few single vertices: `s` vertices over points of weight `I`. -/
lemma small {n s I : ℕ} (hn : 22 ≤ n) (hI : I + 7 ≤ n) (hs : I ≤ 2 * s) :
    (2 ≤ s → (4 : ℚ) ≤ (n - 1) / n * (s * (n + 1 - I))) ∧
    (3 ≤ s → (n + 1 : ℚ) ≤ (n - 1) / n * (s * (n + 1 - I))) ∧
    (4 ≤ s → (2 * (n - 1) : ℚ) ≤ (n - 1) / n * (s * (n + 1 - I))) := by
  have hn' : (22 : ℚ) ≤ n := by exact_mod_cast hn
  have hI' : (I + 7 : ℚ) ≤ n := by exact_mod_cast hI
  have hs' : (I : ℚ) ≤ 2 * s := by exact_mod_cast hs
  have hI0 : (0 : ℚ) ≤ I := by positivity
  have h0 : (0 : ℚ) < n := by linarith
  have key : ∀ a b : ℚ, b * n ≤ (n - 1) * a → b ≤ (n - 1) / n * a := fun a b h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; exact h
  have h4 : 4 ≤ s → (2 * n : ℚ) ≤ s * (n + 1 - I) := by
    intro h
    have h' : (4 : ℚ) ≤ s := by exact_mod_cast h
    rcases le_total (n : ℚ) (4 * s) with h1 | h1
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h1)]
  refine ⟨fun h => key _ _ ?_, fun h => key _ _ ?_, fun h => key _ _ ?_⟩
  · have h' : (2 : ℚ) ≤ s := by exact_mod_cast h
    have : (16 : ℚ) ≤ s * (n + 1 - I) := by nlinarith
    nlinarith
  · have : (n + 3 : ℚ) ≤ s * (n + 1 - I) := by
      rcases (by omega : s = 3 ∨ 4 ≤ s) with h5 | h5
      · rw [h5] at hs' ⊢; push_cast at hs' ⊢; nlinarith
      · have := h4 h5; linarith
    nlinarith
  · have := h4 h
    nlinarith

section
variable (E : Dbl σ w τ π κ kT) (S : SysB σ w n u) (N : Normal τ)
include E S

/-- A set of vertices that is neither few nor a sheet, and meets many points, is cut by many triples. -/
lemma cut_other {A : Finset V'} (h1 : ¬ Few n A) (h2 : ¬ Sheet π w n A)
    (h3 : n ≤ ∑ W ∈ A.image π, w W + 6) : u * (4 * n + 5) ≤ cutc τ A := by
  unfold Few at h1
  by_cases h4 : 12 ≤ ∑ W ∈ (A.image π)ᶜ, w W
  · exact cut_big E S A h4 h3
  have h5 : 12 ≤ ∑ W ∈ (Aᶜ.image π)ᶜ, w W := by
    by_contra h5; exact h2 ⟨h1, by omega, by omega⟩
  rw [← cutc_compl]
  have := (E.cut S.w12 Aᶜ).1
  exact cut_big E S Aᶜ h5 (by omega)

/-- **The blocks are paid**, up to `lack`. -/
lemma pay_R {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShR N n u B Y (x Y)) :
    (n - 1 : ℚ) * (B.card - wt B.card) - lack π w n (sing N B) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨P, O, hPO, hdis, hP, hO⟩ := split_parts' N B
  have hPB : P ⊆ B := hPO ▸ subset_union_left
  have hOB : O ⊆ B := hPO ▸ subset_union_right
  have hcard : P.card + O.card = B.card := by rw [← hPO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ P, x Y + ∑ Y ∈ O, x Y := by rw [← hPO, sum_union hdis]
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have hn : (22 : ℚ) ≤ n := by exact_mod_cast S.hn
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
      unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (n - 1 : ℚ) * (B.card - wt B.card) ≤ 2 * (n - 1) := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have h234 : ∀ Y ∈ O, sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y := fun Y hY => by
    have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hO3 : ∀ Y ∈ O, sz N Y ≠ 2 → (n : ℚ) - 1 + (cT N B Y / u : ℚ) / 5 ≤ x Y := fun Y hY h2 => by
    have := hT0 Y
    rcases h234 Y hY with h | h | h
    · exact absurd h h2
    · exact (hx Y (hOB hY)).three h
    · have := (hx Y (hOB hY)).four h; linarith
  have hO6 : ∀ Y ∈ O, (n : ℚ) - 3 ≤ x Y := fun Y hY => by
    by_cases h : sz N Y = 2
    · exact (hx Y (hOB hY)).two h
    · have := hO3 Y hY h
      have := hT0 Y
      linarith
  set ρ : ℚ := (n - 1) / n with hρ
  have r0 : (21 / 22 : ℚ) ≤ ρ := by rw [hρ, le_div_iff₀ (by linarith)]; linarith
  have r1 : ρ * n = n - 1 := div_mul_cancel₀ _ (by linarith)
  have hS0 : ∀ Y ∈ P, 0 ≤ x Y := fun Y hY => by
    refine le_trans (mul_nonneg (by linarith) (sub_nonneg.2 ?_)) ((hx Y (hPB hY)).one (hP Y hY))
    exact cT_le E S N B Y
  have hOs : (n - 3 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ P, x Y := sum_nonneg hS0
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  set A := univ.filter fun x => N.π x ∈ P with hA
  have hAs : sing N B = A := by
    ext x
    simp only [hA, sing, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ⟨hPB h, hP _ h⟩⟩
    rw [← hPO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  rw [hAs]
  -- the cut
  set C : ℚ := cC N B P / u with hC
  have hC0 : 0 ≤ C := by positivity
  have hCx : ρ * C ≤ ∑ Y ∈ P, x Y := by
    have h2 : cC N B P + ∑ Y ∈ P, cT N B Y = ∑ Y ∈ P, ∑ t, ct N Y t := by
      simp only [cC, cT]
      rw [sum_comm (s := P), sum_comm (s := P), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [zero_add]
      · rw [sum_const_zero, add_zero]
    have h2' : (cC N B P : ℚ) = ∑ Y ∈ P, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
      rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
    rw [hC, h2', sum_div, mul_sum]
    refine sum_le_sum fun Y hY => ?_
    rw [sub_div]; exact (hx Y (hPB hY)).one (hP Y hY)
  have hcut : ∀ z : ℕ, u * z ≤ cutc τ A → (z : ℚ) ≤ C + ∑ Y ∈ O, (cT N B Y / u : ℚ) := by
    intro z hz
    have h1 : (u * z : ℚ) ≤ cC N B P + ∑ Y ∈ O, (cT N B Y : ℚ) := by
      exact_mod_cast hz.trans (cutZ N hPO)
    rw [← sum_div, hC, ← add_div, le_div_iff₀ hu]; linarith
  rw [hsum]
  unfold lack
  by_cases hfew : Few n A
  · rw [ite_eq_left hfew]; nlinarith
  rw [ite_eq_right hfew]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    split_ifs <;> nlinarith
  by_cases hsheet : Sheet π w n A
  · rw [ite_eq_left hsheet]
    rcases Nat.eq_zero_or_pos O.card with h0 | h0
    · have h1 := cut_sheet E S A hsheet.2.1 hsheet.2.2
      have h2 : u * (n - 1) ≤ cutc τ A := by rw [Nat.mul_sub, mul_one]; omega
      have h3 := hcut _ h2
      rw [card_eq_zero.1 h0, sum_empty, add_zero, Nat.cast_sub (by have := S.hn; omega)] at h3
      rw [card_eq_zero.1 h0, sum_empty]
      push_cast at h3
      nlinarith
    · have : (1 : ℚ) ≤ O.card := by exact_mod_cast h0
      nlinarith
  rw [ite_eq_right hsheet, sub_zero]
  have hAP : A.card = P.card := by
    refine card_bij (fun y _ => N.π y) (fun y hy => (mem_filter.1 hy).2) (fun y hy z hz h => ?_) ?_
    · exact sz_one_inj N (hP _ (mem_filter.1 hz).2) h
    · intro Y hY
      obtain ⟨y, rfl⟩ := N.surj Y
      exact ⟨y, mem_filter.2 ⟨mem_univ _, hY⟩, rfl⟩
  have hI2 : ∑ W ∈ A.image π, w W ≤ 2 * P.card := by
    have h1 : ∑ W ∈ A.image π, w W ≤ (A.image π).card • 2 := sum_le_card_nsmul _ _ _ fun W _ => by
      rcases S.w12 W with h | h <;> omega
    have h2 : (A.image π).card ≤ A.card := card_image_le
    rw [smul_eq_mul] at h1; omega
  by_cases hI : ∑ W ∈ A.image π, w W + 7 ≤ n
  · -- the single vertices of `B` meet few points
    have hone : ∀ f : ℕ, (∀ y, N.π y ∈ P →
        (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card ≤ f * u) →
        ρ * (P.card * (n + 1 - (∑ W ∈ A.image π, w W : ℕ) - f)) ≤ ∑ Y ∈ P, x Y := by
      intro f hf
      rw [mul_left_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨y, rfl⟩ := N.surj Y
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) ((hx _ (hPB hY)).one (hP _ hY))
      exact one_geR E S N hPO hP hj hY (hf y hY)
    obtain ⟨a2, a3, a4⟩ := small S.hn hI hI2
    rw [← hρ] at a2 a3 a4
    rcases (by omega : O.card ≤ 1 ∨ O.card = 2) with hj1 | hj2
    · have h1 := hone 0 fun y _ => by
        rw [zero_mul, Nat.le_zero, card_eq_zero]
        exact filter_eq_empty_iff.2 fun t _ h => by omega
      rw [Nat.cast_zero, sub_zero] at h1
      rcases (by omega : O.card = 0 ∨ O.card = 1) with h0 | h0 <;> rw [h0] at hOs <;>
        push_cast at hOs <;> rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · have := a3 (by omega); linarith
      · have := a4 (by omega); linarith
      · have := a2 (by omega); linarith
      · have := a3 (by omega); linarith
    · rw [hj2] at hOs; push_cast at hOs
      rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · linarith
      by_cases hZ : ∃ Z ∈ O, sz N Z = 2
      · obtain ⟨Z, hZ, hZ2⟩ := hZ
        have h1 := hone 4 fun y hy => few_R E S N hP hy hZ hZ2
        have h2 : (2 : ℚ) ≤ P.card := by exact_mod_cast (by omega : 2 ≤ P.card)
        have h3 : ((∑ W ∈ A.image π, w W : ℕ) + 7 : ℚ) ≤ n := by exact_mod_cast hI
        have h4 : (8 : ℚ) ≤ P.card * (n + 1 - (∑ W ∈ A.image π, w W : ℕ) - (4 : ℕ)) := by
          push_cast at h3 ⊢; nlinarith
        nlinarith
      · push Not at hZ
        have h1 : (n - 1 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
          rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
          refine sum_le_sum fun Y hY => ?_
          have := hO3 Y hY (hZ Y hY)
          have := hT0 Y
          linarith
        rw [hj2] at h1; push_cast at h1
        linarith
  -- a large cut
  have h1 := hcut _ (cut_other E S hfew hsheet (by omega))
  push_cast at h1
  have hT2 : ∀ Y ∈ O, sz N Y = 2 → (cT N B Y / u : ℚ) ≤ 2 * n := fun Y _ h => by
    have h2 := cT_le (u := u) E S N B Y
    have h3 := (part_R E S N Y).2.1
    rw [h] at h3; push_cast at h2 h3; linarith
  have hT3 : ∀ Y ∈ O, sz N Y = 3 → (cT N B Y / u : ℚ) ≤ 3 * n := fun Y _ h => by
    have h2 := cT_le (u := u) E S N B Y
    have h3 := (part_R E S N Y).2.1
    rw [h] at h3; push_cast at h2 h3; linarith
  have hρC : 21 / 22 * C ≤ ρ * C := mul_le_mul_of_nonneg_right r0 hC0
  have hρC' : ρ * C = C - (1 - ρ) * C := by ring
  have hall : ∀ Y ∈ O, (sz N Y = 2 ∧ (n : ℚ) - 3 ≤ x Y ∧ (cT N B Y / u : ℚ) ≤ 2 * n) ∨
      ((n : ℚ) - 1 + (cT N B Y / u : ℚ) / 5 ≤ x Y ∧ (cT N B Y / u : ℚ) ≤ 3 * n) ∨
      (n : ℚ) - 1 + (cT N B Y / u : ℚ) / 4 ≤ x Y := fun Y hY => by
    rcases h234 Y hY with h | h | h
    · exact Or.inl ⟨h, hO6 Y hY, hT2 Y hY h⟩
    · exact Or.inr (Or.inl ⟨(hx Y (hOB hY)).three h, hT3 Y hY h⟩)
    · exact Or.inr (Or.inr ((hx Y (hOB hY)).four h))
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty] at h1 ⊢
    linarith
  · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
    have k0 := hT0 Z
    rw [sum_singleton] at h1 ⊢
    rcases hall Z (by simp) with ⟨-, k1, k2⟩ | ⟨k1, k2⟩ | k1 <;> linarith
  · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
    have k0 := hT0 Z₁
    have l0 := hT0 Z₂
    rw [sum_pair hne] at h1 ⊢
    rcases hall Z₁ (by simp) with ⟨-, k1, k2⟩ | ⟨k1, k2⟩ | k1 <;>
      rcases hall Z₂ (by simp) with ⟨-, l1, l2⟩ | ⟨l1, l2⟩ | l1 <;> linarith

omit E S in
/-- Two blocks have at most one common single vertex. -/
lemma sing_inter {B C : Finset N.P} (hB : B ∈ big N) (hC : C ∈ big N) (hne : B ≠ C) :
    (sing N B ∩ sing N C).card ≤ 1 := by
  refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_)
    (N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne)
  · obtain ⟨h7, h8⟩ := mem_inter.1 hy
    exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
  · exact sz_one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h

include N in
lemma no_normalR : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have hn' := S.hn
  have hn : (22 : ℚ) ≤ n := by exact_mod_cast S.hn
  choose x hx using fun Y => exists_shareR E S N Y
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gR N n u Y ≤ (n - 1) * Fintype.card V' - 2 * (n - 1) * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gR N n u Y = (n - 1) * ∑ Y : N.P, (sz N Y : ℚ) -
        2 * (n - 1) * Fintype.card N.P +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gR, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le (E.card3 S.card3) N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V' := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V' : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V' + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gR N n u Y + (n - 1) * ∑ B ∈ big N, (B.card : ℚ) := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let F := (big N).filter fun B => Few n (sing N B)
  let Q := (big N).filter fun B => Sheet π w n (sing N B)
  have hlack : ∑ B ∈ big N, lack π w n (sing N B) = F.card * (2 * (n - 1)) + Q.card * (n + 1) := by
    have : ∀ B ∈ big N, lack π w n (sing N B) = (if Few n (sing N B) then 2 * (n - 1) else 0 : ℚ) +
        (if Sheet π w n (sing N B) then n + 1 else 0 : ℚ) := fun B _ => by
      unfold lack
      by_cases h : Few n (sing N B)
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right fun h' => h'.1 h, add_zero]
      · rw [ite_eq_right h, ite_eq_right h, zero_add]
    rw [sum_congr rfl this, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
  have h4 : (n - 1) * ∑ B ∈ big N, (B.card : ℚ) - (n - 1) * ∑ B ∈ big N, (wt B.card : ℚ) -
      (F.card * (2 * (n - 1)) + Q.card * (n + 1)) ≤ ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_R E S N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, hlack, ← mul_sum, sum_sub_distrib]; ring
  have main : (3 * (n - 1) : ℚ) ≤ F.card * (2 * (n - 1)) + Q.card * (n + 1) := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n - 1 by linarith)
    linarith
  have tot := card_ge E S
  -- at most one block of the first kind
  have hF1 : F.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h7 := sing_inter N hBb hCb hne
    have k1 := card_add_card_compl (sing N B ∩ sing N C)
    rw [compl_inter] at k1
    have k2 := card_union_le (sing N B)ᶜ (sing N C)ᶜ
    unfold Few at hB hC
    omega
  let P2 : Finset N.P → Finset V' := fun B => (sing N B).filter fun x => w (π x) = 2
  have hP2 : ∀ B ∈ Q, n ≤ (P2 B).card + 5 := fun B hB =>
    pairs_ge E S _ (mem_filter.1 hB).2.2.1
  have hin : ∀ B C, B ∈ big N → C ∈ big N → B ≠ C → (P2 B ∩ P2 C).card ≤ 1 := fun B C h h' hne =>
    (card_le_card (inter_subset_inter (filter_subset _ _) (filter_subset _ _))).trans
      (sing_inter N h h' hne)
  -- the two kinds exclude each other
  have hFQ : F.Nonempty → Q = ∅ := by
    rintro ⟨B, hB⟩
    rw [eq_empty_iff_forall_notMem]
    intro C hC
    have h5 := hP2 C hC
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h6 := sing_inter N hBb hCb fun h => hC.1 (h ▸ hB)
    have h7 : P2 C ⊆ (sing N B)ᶜ ∪ (sing N B ∩ sing N C) := fun y hy => by
      by_cases h : y ∈ sing N B
      · exact mem_union_right _ (mem_inter.2 ⟨h, (mem_filter.1 hy).1⟩)
      · exact mem_union_left _ (mem_compl.2 h)
    have h8 := (card_le_card h7).trans (card_union_le _ _)
    unfold Few at hB
    omega
  -- at most two blocks of the second kind
  have hQ2 : Q.card ≤ 2 := by
    by_contra h
    push Not at h
    obtain ⟨B, hB, C, hC, D, hD, h1, h2, h3⟩ := two_lt_card.1 h
    have b := hP2 B hB
    have c := hP2 C hC
    have d := hP2 D hD
    have hB := (mem_filter.1 hB).1
    have hC := (mem_filter.1 hC).1
    have hD := (mem_filter.1 hD).1
    have e1 := hin B C hB hC h1
    have e2 := hin B D hB hD h2
    have e3 := hin C D hC hD h3
    have k1 := card_union_add_card_inter (P2 B) (P2 C)
    have k2 := card_union_add_card_inter (P2 B ∪ P2 C) (P2 D)
    rw [union_inter_distrib_right] at k2
    have k3 := card_union_le (P2 B ∩ P2 D) (P2 C ∩ P2 D)
    have k4 : (P2 B ∪ P2 C ∪ P2 D).card ≤ 2 * n := by
      rw [← card_pairs E S]
      refine card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hy with hy | hy
      · rcases mem_union.1 hy with hy | hy <;> exact (mem_filter.1 hy).2
      · exact (mem_filter.1 hy).2
    omega
  rcases F.eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_add] at main
    have : (Q.card : ℚ) ≤ 2 := by exact_mod_cast hQ2
    nlinarith
  · rw [hFQ h0, card_empty, Nat.cast_zero, zero_mul, add_zero] at main
    have : (F.card : ℚ) ≤ 1 := by exact_mod_cast hF1
    nlinarith

omit S in
/-- **The tree on the double cover.** -/
theorem exists_forest (S : SysB σ w n u) (hodd : Odd (Fintype.card V')) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V' :=
  (forest_or_normal Graphic.graphicParity τ (E.card3 S.card3) hodd).resolve_right
    fun ⟨N⟩ => no_normalR E S N

end

end EvenRot
