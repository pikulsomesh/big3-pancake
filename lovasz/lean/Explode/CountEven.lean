import Explode.Count

/-! The abstract count again, for `|D ∩ aDa|` even (`EXPLODE.md`): every vertex has the
degree `n` or `n - 1`, in units `u`. There are no huge parts. -/

namespace Explode

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

/-- A system of triples with degrees between `u(n-1)` and `un` and at most `4u` flags for two
vertices. -/
structure SysY {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (n u : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  upos : 0 < u
  hn : 1000 ≤ n
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card ≤ u * n ∧
    u * n ≤ (univ.filter fun t => x ∈ τ t).card + u
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ u * 4
  tot : 2 * n ≤ Fintype.card V
  cut : ∀ A : Finset V, n ≤ 100 * A.card → n ≤ 100 * Aᶜ.card →
    u * (100 * n) ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {n u : ℕ}

section
variable (H : SysY τ n u) (N : Normal τ)

/-- `n(k-2) + n/(n-1) (l - q)` -/
noncomputable def gH (n u : ℕ) (Y : N.P) : ℚ :=
  n * ((sz N Y : ℚ) - 2) + n / (n - 1) * (cL N Y / u - cQ N Y / u)

/-- What a part gives to a block. -/
structure ShH (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) ≤ x
  two : sz N Y = 2 → (n : ℚ) - 6 ≤ x
  three : 3 ≤ sz N Y → (n : ℚ) + (cT N B Y / u : ℚ) / 50 ≤ x

include H

/-- The numbers of a part, in units. -/
lemma part_H (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) =
      (∑ t, ct N Y t : ℕ) / u ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) ≤ n * sz N Y ∧ (n - 1 : ℚ) * sz N Y ≤ (∑ t, ct N Y t : ℕ) / u ∧
    ((cQ N Y / u) : ℚ) ≤ 2 * (sz N Y * (sz N Y - 1)) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h2 := split_deg H.card3 N Y
  have h1 := sum_deg N Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2]
    simp only [tt]
    push_cast
    ring
  · rw [div_le_iff₀ hu]
    have : ∑ t, ct N Y t ≤ sz N Y * (u * n) := by
      rw [← h1, ← smul_eq_mul, sz]
      exact sum_le_card_nsmul _ _ _ fun x _ => (H.deg x).1
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ sz N Y * (u * n) := by exact_mod_cast this
    linarith
  · rw [le_div_iff₀ hu]
    have : sz N Y * (u * n) ≤ ∑ t, ct N Y t + sz N Y * u := by
      rw [← h1, ← smul_eq_mul, ← smul_eq_mul (sz N Y) u, sz, ← sum_const, ← sum_const,
        ← sum_add_distrib]
      exact sum_le_sum fun x _ => (H.deg x).2
    have : (sz N Y * (u * n) : ℚ) ≤ (∑ t, ct N Y t : ℕ) + sz N Y * u := by exact_mod_cast this
    linarith
  · have h3 : 2 * cQ N Y ≤ sz N Y * ((sz N Y - 1) * (u * 4)) := by
      refine (two_q_le H.card3 N Y).trans ?_
      rw [← smul_eq_mul (sz N Y), sz]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      rw [← card_erase_of_mem hx, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y (ne_of_mem_erase hy).symm
    have : ((sz N Y - 1 : ℕ) : ℚ) = sz N Y - 1 := by rw [Nat.cast_sub (sz_pos N Y)]; simp
    have h3' : (2 * cQ N Y : ℚ) ≤ sz N Y * ((sz N Y - 1) * (u * 4)) := by
      rw [← this]; exact_mod_cast h3
    rw [div_le_iff₀ hu]; linarith

omit H in
lemma theta (hn : (1000 : ℚ) ≤ n) : (1 : ℚ) ≤ n / (n - 1) ∧ (n / (n - 1) : ℚ) ≤ 101 / 100 ∧
    (n / (n - 1) : ℚ) * (n - 1) = n := by
  have h : (0 : ℚ) < n - 1 := by linarith
  refine ⟨?_, ?_, div_mul_cancel₀ _ h.ne'⟩
  · rw [le_div_iff₀ h]; linarith
  · rw [div_le_iff₀ h]; linarith

/-- Every part pays the blocks that contain it. -/
lemma exists_shareH (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gH N n u Y + n * ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B, ShH N n u B Y (x B) := by
  obtain ⟨h1, h2, h2', h3⟩ := part_H H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  obtain ⟨t1, t2, t3⟩ := theta (n := n) hn
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hT0 : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  rw [gH]
  set φ : ℚ := n / (n - 1) with hφ
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  set Δ : ℚ := (∑ t, ct N Y t : ℕ) / u with hΔ
  have hcard : 𝓢 = ∅ ∧ (tt N Y / u : ℚ) = 0 ∧ (𝓢.card : ℚ) = 0 ∨ (1 : ℚ) ≤ 𝓢.card := by
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · exact Or.inl ⟨h6, by rw [hT, h6, sum_empty], by rw [h6]; simp⟩
    · exact Or.inr (by exact_mod_cast card_pos.2 h6)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, mul_one,
      sub_zero] at h1 h2 h2' ⊢
    refine ⟨fun B => Δ - (cT N B Y / u : ℚ), ?_, fun B => ⟨fun _ => le_rfl, by omega, by omega⟩⟩
    rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]
    rcases hcard with ⟨-, h5, h6⟩ | h6
    · rw [h5, h6]
      rw [h5, add_zero] at h1
      rw [h1]
      nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 t1) hL]
  · have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => n - 6, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h2 h2' h3 ⊢
    have hq : (cQ N Y / u : ℚ) ≤ 4 := by linarith
    have hφq : φ * (cQ N Y / u : ℚ) ≤ 101 / 100 * 4 := mul_le_mul t2 hq hQ (by norm_num)
    have hφl : (cL N Y / u : ℚ) ≤ φ * (cL N Y / u : ℚ) := le_mul_of_one_le_left hL t1
    rw [sum_const, nsmul_eq_mul]
    rcases hcard with ⟨-, h5, h6⟩ | h6
    · rw [h6]; rw [h5] at h1; linarith
    · linarith
  · refine ⟨fun B => n + (cT N B Y / u : ℚ) / 50, ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    have hφl : (cL N Y / u : ℚ) ≤ φ * (cL N Y / u : ℚ) := le_mul_of_one_le_left hL t1
    have hφq : φ * (cQ N Y / u : ℚ) ≤ 101 / 100 * (cQ N Y / u : ℚ) := mul_le_mul_of_nonneg_right t2 hQ
    rcases (by omega : sz N Y = 3 ∨ sz N Y = 4 ∨ 5 ≤ sz N Y) with h5 | h5 | h5
    · rw [h5] at h2 h3 ⊢; push_cast at h2 h3 ⊢; linarith
    · rw [h5] at h2 h3 ⊢; push_cast at h2 h3 ⊢; linarith
    · have h6 : (5 : ℚ) ≤ sz N Y := by exact_mod_cast h5
      have h7 : (n : ℚ) * 5 ≤ n * sz N Y := mul_le_mul_of_nonneg_left h6 (by linarith)
      linarith

/-- Few vertices are not single vertices of `B`. -/
def ExcH (n : ℕ) (B : Finset N.P) : Prop := 100 * (sing N B)ᶜ.card < n

/-- The block triples at a single vertex `y` of a block with few points in single vertices. -/
lemma T_leH {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 2)
    {y : V} (hy : N.π y ∈ S) :
    (cT N B (N.π y) : ℚ) / u ≤ 4 * (((univ.filter fun x => N.π x ∈ S).card : ℕ) : ℚ) +
      ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  set A := univ.filter fun x => N.π x ∈ S with hA
  have h1 : cT N B (N.π y) ≤ ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card +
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
    rw [ct_one H.card3 N hyt h.1]
    obtain ⟨y', hy', hyy⟩ := (mem_im N).1 hyt
    obtain rfl := sz_one_inj N (hS _ hy) hyy
    by_cases h2 : ∃ x ∈ A.erase y', x ∈ τ t
    · obtain ⟨x, hx, hxt⟩ := h2
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (single_le_sum (f := fun x => if y' ∈ τ t ∧ x ∈ τ t then 1 else 0)
        (fun _ _ => Nat.zero_le _) hx)
      simp [hy', hxt]
    · push Not at h2
      have h3 : (im N t).erase (N.π y') ⊆ O := by
        intro Z hZ
        obtain ⟨hne, hZ⟩ := mem_erase.1 hZ
        obtain ⟨z, hz, rfl⟩ := (mem_im N).1 hZ
        have := h.2 hZ
        rw [← hSO, mem_union] at this
        refine this.resolve_left fun hzS => h2 z (mem_erase.2 ⟨fun h => hne (by rw [h]), ?_⟩) hz
        exact mem_filter.2 ⟨mem_univ _, hzS⟩
      have h4 : ((im N t).erase (N.π y')).card = 2 := by rw [card_erase_of_mem hyt, h.1]
      have h5 := card_le_card h3
      have h6 := eq_of_subset_of_card_le h3 (by omega)
      have : In3 N B t ∧ y' ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t :=
        ⟨h, hy', by omega, h6 ▸ erase_subset _ _⟩
      rw [ite_eq_left this]; omega
  have h2 : ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card ≤ u * (4 * A.card) := by
    calc _ ≤ (A.erase y).card • (u * 4) := sum_le_card_nsmul _ _ _ fun x hx =>
          H.cod y x (ne_of_mem_erase hx).symm
      _ ≤ A.card * (u * 4) := by
          rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
      _ = _ := by ring
  have h3 : (cT N B (N.π y) : ℚ) ≤ u * (4 * (A.card : ℕ)) +
      (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t).card := by
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  rw [div_le_iff₀ hu, add_mul, div_mul_cancel₀ _ hu.ne']
  linarith

/-- **The blocks are paid**, up to one exceptional block. -/
lemma pay_H {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShH N n u B Y (x Y)) :
    (n : ℚ) * (B.card - wt B.card) - (if ExcH N n B then 2 * n else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (n : ℚ) * (B.card - wt B.card) ≤ 2 * n := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hO6 : ∀ Y ∈ O, (n : ℚ) - 6 ≤ x Y := fun Y hY => by
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      have : (0 : ℚ) ≤ cT N B Y / u := by positivity
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y ∧
      ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) / 2 ≤ x Y := fun Y hY => by
    have h1 := (hx Y (hSB hY)).one (hS Y hY)
    have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
      exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
    have := div_le_div_of_nonneg_right h6 hu.le
    constructor <;> linarith
  have hS1 : ∀ Y ∈ S, (n : ℚ) - 1 - cT N B Y / u ≤ x Y := fun Y hY => by
    have h1 := (hx Y (hSB hY)).one (hS Y hY)
    obtain ⟨-, -, h2, -⟩ := part_H H N Y
    rw [hS Y hY] at h2
    push_cast at h1 h2
    linarith
  have hOs : (n - 6 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => (hS0 Y hY).1
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : ExcH N n B
  · rw [ite_eq_left hexc, hsum]; nlinarith
  rw [ite_eq_right hexc, sub_zero, hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sing N B := by
    ext x
    simp only [hA, sing, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  by_cases hbig : n ≤ 100 * A.card
  · -- a large cut
    have h1 := (H.cut A hbig (by rw [hAs]; exact not_lt.1 hexc)).trans (cutZ N hSO)
    have h2 : (cC N B S : ℚ) / u ≤ 2 * ∑ Y ∈ S, x Y := by
      have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
        simp only [cC, cT]
        rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [zero_add]
        · rw [sum_const_zero, add_zero]
      have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
        rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
      rw [h2', sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      have := (hS0 Y hY).2
      rw [sub_div]; linarith
    have h3 : (∑ Y ∈ O, (cT N B Y : ℚ)) / u ≤ 50 * ∑ Y ∈ O, x Y := by
      rw [sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
      · have h4 := (hx Y (hOB hY)).two h
        obtain ⟨-, h5, -⟩ := part_H H N Y
        have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
          exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
        have h7 := div_le_div_of_nonneg_right h6 hu.le
        rw [h] at h5
        push_cast at h5 h7
        linarith
      · have h4 := (hx Y (hOB hY)).three h
        linarith
    have h1' : (u * (100 * n) : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := by exact_mod_cast h1
    have h4 : (100 * n : ℚ) ≤ (cC N B S : ℚ) / u + (∑ Y ∈ O, (cT N B Y : ℚ)) / u := by
      rw [← add_div, le_div_iff₀ hu]; linarith
    have : 0 ≤ ∑ Y ∈ O, x Y := le_trans (by nlinarith) hOs
    linarith
  push Not at hbig
  have hbig' : (100 : ℚ) * (A.card : ℕ) < n := by exact_mod_cast hbig
  -- few points
  have hsmall : O.card ≤ 1 → ∀ Y ∈ S, (n : ℚ) * (95 / 100) ≤ x Y := by
    intro hO1 Y hY
    obtain ⟨y, rfl⟩ := N.surj Y
    have h1 := T_leH H N hSO hS hj hY
    have h2 : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t) = ∅ :=
      filter_eq_empty_iff.2 fun t _ h => by omega
    rw [h2, card_empty, Nat.cast_zero, zero_div, add_zero] at h1
    have := hS1 _ hY
    linarith
  rcases (by omega : O.card ≤ 1 ∨ O.card = 2) with hj1 | hj2
  · have h1 : (n * (95 / 100) : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum (hsmall hj1)
    rcases (by omega : O.card = 0 ∨ O.card = 1) with h0 | h0
    · rw [h0] at hOs; push_cast at hOs
      rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
        nlinarith
      · have : (4 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
        nlinarith
    · have : (2 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 2 ≤ S.card)
      rw [h0] at hOs; push_cast at hOs
      nlinarith
  · rw [hj2] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    obtain ⟨Y, hY⟩ : S.Nonempty := card_pos.1 (by omega)
    have hYS : x Y ≤ ∑ Y ∈ S, x Y := single_le_sum (fun Y hY => (hS0 Y hY).1) hY
    obtain ⟨y, rfl⟩ := N.surj Y
    have h1 := T_leH H N hSO hS hj hY
    have h2 := hS1 _ hY
    set F := univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t with hF
    by_cases h3 : (F.card / u : ℚ) ≤ n * (9 / 10)
    · linarith
    push Not at h3
    have h4 : ∀ Z ∈ O, (n : ℚ) + (F.card / u : ℚ) / 50 ≤ x Z := by
      intro Z hZ
      have h5 : F.card ≤ cT N B Z := by
        rw [cT, hF, card_filter]
        refine sum_le_sum fun t _ => ?_
        split_ifs with h6 h7 h7
        · exact (ct_pos N).2 (h6.2.2.2 hZ)
        · exact absurd h6.1 h7
        · exact Nat.zero_le _
        · exact le_rfl
      have h5' : (F.card / u : ℚ) ≤ cT N B Z / u :=
        div_le_div_of_nonneg_right (by exact_mod_cast h5) hu.le
      rcases (by have := hO Z hZ; omega : sz N Z = 2 ∨ 3 ≤ sz N Z) with h | h
      · exfalso
        have h6 : F.card ≤ ∑ z ∈ univ.filter fun z => N.π z = Z,
            (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card := by
          refine (card_le_card fun t ht => ?_).trans card_biUnion_le
          obtain ⟨-, -, h7, -, h8⟩ := mem_filter.1 ht
          obtain ⟨z, hz, hzZ⟩ := (mem_im N).1 (h8 hZ)
          exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, hzZ⟩, mem_filter.2 ⟨mem_univ _, h7, hz⟩⟩
        have h7 : ∑ z ∈ univ.filter fun z => N.π z = Z,
            (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card ≤ sz N Z * (u * 4) := by
          rw [← smul_eq_mul, sz]
          refine sum_le_card_nsmul _ _ _ fun z hz => ?_
          have hzy : y ≠ z := by
            rintro rfl
            have := hS _ hY
            rw [(mem_filter.1 hz).2] at this
            omega
          exact H.cod y z hzy
        rw [h] at h7
        have h8 : (F.card : ℚ) ≤ 8 * u := by exact_mod_cast (by omega : F.card ≤ 8 * u)
        have h9 : (F.card / u : ℚ) ≤ 8 := by rwa [div_le_iff₀ hu]
        linarith
      · have := (hx Z (hOB hZ)).three h
        linarith
    have h5 : ((n : ℚ) + (F.card / u : ℚ) / 50) * 2 ≤ ∑ Y ∈ O, x Y := by
      have : ((2 : ℕ) : ℚ) = 2 := by norm_num
      rw [← this, ← hj2, mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h4
    linarith

include N in
lemma no_normalH : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (1000 : ℚ) ≤ n := by exact_mod_cast H.hn
  choose x hx using fun Y => exists_shareH H N Y
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gH N n u Y ≤ n * Fintype.card V - 2 * n * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gH N n u Y = n * ∑ Y : N.P, (sz N Y : ℚ) - 2 * n * Fintype.card N.P +
        n / (n - 1) * ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gH, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    obtain ⟨t1, -, -⟩ := theta (n := n) hn
    rw [e1, e3]
    nlinarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gH N n u Y + n * ∑ B ∈ big N, (B.card : ℚ) := by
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
  let E := (big N).filter fun B => ExcH N n B
  have h4 : n * ∑ B ∈ big N, (B.card : ℚ) - n * ∑ B ∈ big N, (wt B.card : ℚ) - E.card * (2 * n) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_H H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_sub]
  -- at most one exceptional block
  have hE1 : E.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h5 := N.inter B (mem_filter.1 hBb).1 C (mem_filter.1 hCb).1 hne
    have h7 : (sing N B ∩ sing N C).card ≤ 1 := by
      refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
      · obtain ⟨h7, h8⟩ := mem_inter.1 hy
        exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
      · exact sz_one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
    have k1 := card_add_card_compl (sing N B ∩ sing N C)
    rw [compl_inter] at k1
    have k2 := card_union_le (sing N B)ᶜ (sing N C)ᶜ
    have h8 := H.tot
    have h9 := H.hn
    unfold ExcH at hB hC
    omega
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n by linarith)
  nlinarith

omit H in
/-- **The tree.** -/
theorem SysY.exists_forest (H : SysY τ n u) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normalH H N

end

end Explode
