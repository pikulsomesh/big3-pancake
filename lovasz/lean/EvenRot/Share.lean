import EvenRot.Cover

/-! What the parts give to the blocks, in the count for the tree on the double cover (`2n ≥ 44`). -/

namespace EvenRot

universe u

open Finset HardCase Explode EvenAll
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

section
variable (E : Dbl σ w τ π κ kT) (S : SysB σ w n u) (N : Normal τ)

/-- `(n-1)(k-2) + l - q` -/
noncomputable def gR (n u : ℕ) (Y : N.P) : ℚ :=
  (n - 1) * ((sz N Y : ℚ) - 2) + cL N Y / u - cQ N Y / u

/-- What a part gives to a block. -/
structure ShR (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → (n - 1 : ℚ) / n * ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u) ≤ x
  two : sz N Y = 2 → (n : ℚ) - 3 ≤ x
  three : sz N Y = 3 → (n : ℚ) - 1 + (cT N B Y / u : ℚ) / 5 ≤ x
  four : 4 ≤ sz N Y → (n : ℚ) - 1 + (cT N B Y / u : ℚ) / 4 ≤ x

include E S

/-- The numbers of a part, in units. -/
lemma part_R (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) =
      (∑ t, ct N Y t : ℕ) / u ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) ≤ n * sz N Y ∧ (n - 1 : ℚ) * sz N Y ≤ (∑ t, ct N Y t : ℕ) / u ∧
    ((cQ N Y / u) : ℚ) ≤ sz N Y * (sz N Y - 1) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have h2 := split_deg (E.card3 S.card3) N Y
  have h1 := sum_deg N Y
  have hdeg : ∀ x : V', (univ.filter fun t => x ∈ τ t).card ≤ u * n ∧
      u * n ≤ (univ.filter fun t => x ∈ τ t).card + u := fun x => by
    have := deg_eq E S x
    rcases S.w12 (π x) with h | h <;> rw [h] at this <;> simp at this <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2]
    simp only [tt]
    push_cast
    ring
  · rw [div_le_iff₀ hu]
    have : ∑ t, ct N Y t ≤ sz N Y * (u * n) := by
      rw [← h1, ← smul_eq_mul, sz]
      exact sum_le_card_nsmul _ _ _ fun x _ => (hdeg x).1
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ sz N Y * (u * n) := by exact_mod_cast this
    linarith
  · rw [le_div_iff₀ hu]
    have : sz N Y * (u * n) ≤ ∑ t, ct N Y t + sz N Y * u := by
      rw [← h1, ← smul_eq_mul, ← smul_eq_mul (sz N Y) u, sz, ← sum_const, ← sum_const,
        ← sum_add_distrib]
      exact sum_le_sum fun x _ => (hdeg x).2
    have : (sz N Y * (u * n) : ℚ) ≤ (∑ t, ct N Y t : ℕ) + sz N Y * u := by exact_mod_cast this
    linarith
  · have h3 : 2 * cQ N Y ≤ sz N Y * ((sz N Y - 1) * (u * 2)) := by
      refine (two_q_le (E.card3 S.card3) N Y).trans ?_
      rw [← smul_eq_mul (sz N Y), sz]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      rw [← card_erase_of_mem hx, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => cod_two E S (ne_of_mem_erase hy).symm
    have : ((sz N Y - 1 : ℕ) : ℚ) = sz N Y - 1 := by rw [Nat.cast_sub (sz_pos N Y)]; simp
    have h3' : (2 * cQ N Y : ℚ) ≤ sz N Y * ((sz N Y - 1) * (u * 2)) := by
      rw [← this]; exact_mod_cast h3
    rw [div_le_iff₀ hu]; linarith

lemma cT_le (B : Finset N.P) (Y : N.P) : (cT N B Y / u : ℚ) ≤ (∑ t, ct N Y t : ℕ) / u := by
  have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
    exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
  exact div_le_div_of_nonneg_right h6 (by positivity)

/-- Every part pays the blocks that contain it. -/
lemma exists_shareR (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gR N n u Y + (n - 1) * ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B, ShR N n u B Y (x B) := by
  obtain ⟨h1, h2, h2', h3⟩ := part_R E S N Y
  have hn : (22 : ℚ) ≤ n := by exact_mod_cast S.hn
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hT0 : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hc := fun B => cT_le (u := u) E S N B Y
  rw [gR]
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  set Δ : ℚ := (∑ t, ct N Y t : ℕ) / u with hΔ
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ 5 ≤ sz N Y) with
    h | h | h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, mul_one,
      sub_zero] at h1 h2 h2' ⊢
    have hΔ0 : 0 < Δ := by linarith
    set ρ : ℚ := (n - 1) / Δ with hρ
    have r1 : ρ * Δ = n - 1 := div_mul_cancel₀ _ hΔ0.ne'
    have r2 : ρ ≤ 1 := by rw [hρ, div_le_one hΔ0]; exact h2'
    have r3 : (n - 1 : ℚ) / n ≤ ρ := div_le_div_of_nonneg_left (by linarith) hΔ0 h2
    refine ⟨fun B => ρ * (Δ - cT N B Y / u), ?_, fun B => ⟨fun _ => ?_, by omega, by omega, by omega⟩⟩
    · rw [← mul_sum, sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]
      have e1 : ρ * (𝓢.card * Δ - tt N Y / u) = (n - 1) * 𝓢.card - ρ * (tt N Y / u) := by
        rw [← r1]; ring
      rw [e1]
      have : 0 ≤ (1 - ρ) * (cL N Y / u : ℚ) := mul_nonneg (by linarith) hL
      have e2 : ρ * (cL N Y / u : ℚ) + ρ * (tt N Y / u) = n - 1 := by rw [← r1, ← h1]; ring
      linarith
    · exact mul_le_mul_of_nonneg_right r3 (sub_nonneg.2 (hc B))
  · have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => n - 3, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega, by omega⟩⟩
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h2 h2' h3 ⊢
    rw [sum_const, nsmul_eq_mul]
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6]; simp only [card_empty, Nat.cast_zero, zero_mul, mul_zero]; linarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      linarith
  · refine ⟨fun B => n - 1 + (cT N B Y / u : ℚ) / 5, ?_,
      fun B => ⟨by omega, by omega, fun _ => le_rfl, by omega⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    rw [h] at h2 h3 ⊢; push_cast at h2 h3 ⊢; linarith
  · refine ⟨fun B => n - 1 + (cT N B Y / u : ℚ) / 4, ?_,
      fun B => ⟨by omega, by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    rw [h] at h2 h3 ⊢; push_cast at h2 h3 ⊢; linarith
  · refine ⟨fun B => n - 1 + (cT N B Y / u : ℚ) / 4, ?_,
      fun B => ⟨by omega, by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    have h6 : (5 : ℚ) ≤ sz N Y := by exact_mod_cast h
    nlinarith

/-- The triples of a block `B` that contain the single vertex `y`, by the points met by the single
vertices of `B`. -/
lemma T_leR {B P O : Finset N.P} (hPO : P ∪ O = B) (hP : ∀ Y ∈ P, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V'} (hy : N.π y ∈ P) :
    cT N B (N.π y) + u * w (π y) ≤
      u * ∑ W ∈ (univ.filter fun x => N.π x ∈ P).image π, w W +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
  set A := univ.filter fun x => N.π x ∈ P with hA
  have h3 := E.card3 S.card3
  have h1 : cT N B (N.π y) ≤ ∑ W ∈ (A.image π).erase (π y), (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t).card +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    simp only [cT, card_filter]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h]
    by_cases hyt : N.π y ∈ im N t
    swap
    · rw [ct_zero N hyt]; exact Nat.zero_le _
    rw [ct_one h3 N hyt h.1]
    obtain ⟨y', hy', hyy⟩ := (mem_im N).1 hyt
    obtain rfl := sz_one_inj N (hP _ hy) hyy
    by_cases h2 : ∃ x ∈ A.erase y', x ∈ τ t
    · obtain ⟨x, hx, hxt⟩ := h2
      obtain ⟨hxy, hxA⟩ := mem_erase.1 hx
      refine le_trans ?_ (Nat.le_add_right _ _)
      have hm : π x ∈ (A.image π).erase (π y') := mem_erase.2
        ⟨fun h => hxy (E.injOn S.card3 t hxt hy' h), mem_image_of_mem _ hxA⟩
      refine le_trans ?_ (single_le_sum (f := fun W => if y' ∈ τ t ∧ W ∈ σ t then 1 else 0)
        (fun _ _ => Nat.zero_le _) hm)
      have : π x ∈ σ t := by rw [E.im]; exact mem_image_of_mem _ hxt
      simp [hy', this]
    · push Not at h2
      have h3 : (im N t).erase (N.π y') ⊆ O := by
        intro Z hZ
        obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
        obtain ⟨z, hz, rfl⟩ := (mem_im N).1 hZ
        have := h.2 hZ
        rw [← hPO, mem_union] at this
        refine this.resolve_left fun hzS => h2 z (mem_erase.2 ⟨fun h => hne (by rw [h]), ?_⟩) hz
        exact mem_filter.2 ⟨mem_univ _, hzS⟩
      have h4 : ((im N t).erase (N.π y')).card = 2 := by rw [card_erase_of_mem hyt, h.1]
      have h5 := card_le_card h3
      have h6 := eq_of_subset_of_card_le h3 (by omega)
      have : In3 N B t ∧ y' ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t :=
        ⟨h, hy', by omega, h6 ▸ erase_subset _ _⟩
      rw [ite_eq_left this]; omega
  have hyA : π y ∈ A.image π := mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hy⟩)
  have h2 : ∑ W ∈ (A.image π).erase (π y), (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t).card ≤
      u * ∑ W ∈ (A.image π).erase (π y), w W := by
    rw [mul_sum]
    exact sum_le_sum fun W hW => cod_fib E S y (ne_of_mem_erase hW).symm
  rw [← add_sum_erase _ w hyA, mul_add]
  omega

/-- The triples of a block at `y` that contain a vertex of a part with two vertices. -/
lemma few_R {B P O : Finset N.P} (hP : ∀ Y ∈ P, sz N Y = 1) {y : V'} (hy : N.π y ∈ P)
    {Z : N.P} (hZ : Z ∈ O) (h : sz N Z = 2) :
    (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card ≤ 4 * u := by
  have h6 : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card ≤
      ∑ z ∈ univ.filter fun z => N.π z = Z, (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card := by
    refine (card_le_card fun t ht => ?_).trans card_biUnion_le
    obtain ⟨-, -, h7, -, h8⟩ := mem_filter.1 ht
    obtain ⟨z, hz, hzZ⟩ := (mem_im N).1 (h8 hZ)
    exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, hzZ⟩, mem_filter.2 ⟨mem_univ _, h7, hz⟩⟩
  have h7 : ∑ z ∈ univ.filter fun z => N.π z = Z,
      (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card ≤ sz N Z * (u * 2) := by
    rw [← smul_eq_mul, sz]
    refine sum_le_card_nsmul _ _ _ fun z hz => cod_two E S ?_
    rintro rfl
    have := hP _ hy
    rw [(mem_filter.1 hz).2] at this
    omega
  rw [h] at h7
  omega

/-- What a single vertex `y` of a block pays, if `f` units of block triples at `y` have no other single
vertex. -/
lemma one_geR {B P O : Finset N.P} (hPO : P ∪ O = B) (hP : ∀ Y ∈ P, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V'} (hy : N.π y ∈ P) {f : ℕ}
    (hf : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card ≤ f * u) :
    (n : ℚ) + 1 - (∑ W ∈ (univ.filter fun x => N.π x ∈ P).image π, w W : ℕ) - f ≤
      (∑ t, ct N (N.π y) t : ℕ) / u - cT N B (N.π y) / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have h1 := T_leR E S N hPO hP hO hy
  have h2 : (univ.filter fun t => y ∈ τ t).card = ∑ t, ct N (N.π y) t := by
    rw [← sum_deg N]
    obtain ⟨z, hz⟩ := card_eq_one.1 (hP _ hy)
    have : y ∈ univ.filter fun x => N.π x = N.π y := by simp
    rw [hz, mem_singleton] at this
    rw [hz, sum_singleton, this]
  have h3 := deg_eq E S y
  rw [h2] at h3
  generalize ∑ W ∈ (univ.filter fun x => N.π x ∈ P).image π, w W = I at *
  have h4 : u * n + cT N B (N.π y) + u ≤ ∑ t, ct N (N.π y) t + u * I + f * u := by
    rcases S.w12 (π y) with h | h <;> rw [h] at h1 h3 <;> simp only [Nat.sub_self, mul_zero,
      mul_one, add_zero, Nat.reduceSub] at h1 h3 <;> omega
  have h4' : (u * n + cT N B (N.π y) + u : ℚ) ≤ (∑ t, ct N (N.π y) t : ℕ) + u * I + f * u := by
    exact_mod_cast h4
  rw [← sub_div, le_div_iff₀ hu]
  linarith

end

end EvenRot
