import PathTheorem.ContractBlocks
import Graphic.Main

/-! The Contraction Lemma of `lovasz/CYCLES.md` for an abstract system of triples. -/

namespace PathTheorem

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m l : ℕ} {bl : V → ℕ}
  (H : CSys τ s m l bl) (N : Normal τ)

lemma sum_T (Y : N.P) :
    ∑ B ∈ big N, cT N B Y = ∑ B ∈ (big N).filter (fun B => Y ∈ B), cT N B Y := by
  rw [sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : Y ∈ B
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun t _ => ?_
    split_ifs with h'
    · exact ct_zero N fun hY => h (h'.2 hY)
    · rfl

lemma ct_le_size (Y : N.P) (t : T) : ct N Y t ≤ sz N Y :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩

include H

/-- Every ordinary part and every single point can pay. -/
lemma part_pays {Y : N.P} (hY : Y ≠ N.π s) :
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), don N m l bl s Y B ≤
      6 * m * ((sz N Y : ℚ) - 2) + 4 / 3 * ((cL N Y : ℚ) - cQ N Y) := by
  have hd := split_deg H.card3 N Y
  change kY N Y = _ at hd
  rw [sum_T] at hd
  have h1 := sum_deg_le H N hY
  have h2 := sum_deg_ge H N hY
  have hq := cQ_le N H.codeg hY
  have hm := H.hm
  have hmq : (18 : ℚ) ≤ m := by exact_mod_cast hm
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  have h0 := sz_pos N Y
  have hdq : (kY N Y : ℚ) = 2 * cQ N Y + 3 * cE N Y + cL N Y + ∑ B ∈ 𝓢, (cT N B Y : ℚ) := by
    exact_mod_cast hd
  have hL : (0 : ℚ) ≤ cL N Y := by positivity
  have hE : (0 : ℚ) ≤ cE N Y := by positivity
  have hT : (0 : ℚ) ≤ ∑ B ∈ 𝓢, (cT N B Y : ℚ) := by positivity
  have h1q : (kY N Y : ℚ) ≤ 6 * m * sz N Y := by exact_mod_cast h1
  have h2q : (9 * m * sz N Y : ℚ) ≤ 2 * kY N Y := by exact_mod_cast h2
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · -- a single point
    have hq0 : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_size N Y t; omega)
    have he0 : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_size N Y t; omega)
    have hdon : ∀ B ∈ 𝓢, don N m l bl s Y B = -(6 * m - kY N Y : ℚ) + -(cT N B Y : ℚ) :=
      fun B _ => by rw [don, ite_eq_right hY, ite_eq_left h]; ring
    rw [sum_congr rfl hdon, sum_add_distrib, sum_const, nsmul_eq_mul, sum_neg_distrib, h, hq0]
    rw [h] at h1q h2q
    rw [hq0, he0] at hdq
    push_cast at *
    rcases Nat.eq_zero_or_pos 𝓢.card with h5 | h5
    · rw [card_eq_zero] at h5
      rw [h5] at hdq ⊢
      simp only [sum_empty, card_empty, Nat.cast_zero] at hdq ⊢
      linarith
    · have h6 : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast h5
      nlinarith
  · -- a pair
    have hdon : ∀ B ∈ 𝓢, don N m l bl s Y B = if cL N Y < cQ N Y then (-8 : ℚ) else 0 :=
      fun B _ => by rw [don, ite_eq_right hY, ite_eq_right (by omega), ite_eq_left h]
    rw [sum_congr rfl hdon, sum_const, nsmul_eq_mul, h]
    rw [h] at hq h2q
    have he0 : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_size N Y t; omega)
    have hq6 : (cQ N Y : ℚ) ≤ 6 := by exact_mod_cast (by omega : cQ N Y ≤ 6)
    push_cast at *
    split_ifs with h5
    · have h5q : (cL N Y : ℚ) < cQ N Y := by exact_mod_cast h5
      have h6 : (1 : ℚ) ≤ 𝓢.card := by
        rcases Nat.eq_zero_or_pos 𝓢.card with h7 | h7
        · exfalso
          rw [card_eq_zero] at h7
          rw [h7, he0] at hdq
          simp only [sum_empty, Nat.cast_zero] at hdq
          linarith
        · exact_mod_cast h7
      linarith
    · have h5q : (cQ N Y : ℚ) ≤ cL N Y := by exact_mod_cast not_lt.1 h5
      linarith
  · have hdon : ∀ B ∈ 𝓢, don N m l bl s Y B = 2 / 7 * (cT N B Y : ℚ) :=
      fun B _ => by rw [don, ite_eq_right hY, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [sum_congr rfl hdon, ← mul_sum]
    refine arith7 hmq ?_ hL hT (by linarith) ?_
    · rcases (by omega : sz N Y = 3 ∨ sz N Y = 4 ∨ sz N Y = 5 ∨ 6 ≤ sz N Y) with h | h | h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (Or.inl (by exact_mod_cast h))
      · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
      · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
    · rw [sq]; exact_mod_cast hq

/-- At most one block with the special part is heavy. -/
lemma heavy_unique {B C : Finset N.P} (hB : B ∈ big N) (hC : C ∈ big N) (hsB : N.π s ∈ B)
    (hsC : N.π s ∈ C) (h1 : Heavy N m l bl s B) (h2 : Heavy N m l bl s C) : B = C := by
  by_contra hne
  have hi := N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 hne
  have hdis : Disjoint (pts N (sing N s B)) (pts N (sing N s C)) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_pts] at hx hx'
    obtain ⟨k1, k2, -⟩ := mem_filter.1 hx
    obtain ⟨k3, -, -⟩ := mem_filter.1 hx'
    have := one_lt_card.2 ⟨_, mem_inter.2 ⟨hsB, hsC⟩, _, mem_inter.2 ⟨k1, k3⟩, k2.symm⟩
    omega
  have hs1 := s_notMem (s := s) N (B := B)
  have hs2 := s_notMem (s := s) N (B := C)
  have hz := H.zsum (pts N (sing N s B) ∪ pts N (sing N s C)) (by simp [hs1, hs2])
  rw [sum_union hdis] at hz
  change zeta bl s _ τ + zeta bl s _ τ ≤ _ at hz
  have hcard : (sing N s B).card + (sing N s C).card + 1 ≤ Fintype.card V := by
    rw [← card_sing N, ← card_sing N, ← card_union_of_disjoint hdis]
    have := card_lt_univ_of_notMem (show s ∉ pts N (sing N s B) ∪ pts N (sing N s C) by
      simp [hs1, hs2])
    omega
  have hzx : ∀ D : Finset N.P, zeta bl s (pts N (sing N s D)) τ ≤ (sing N s D).card * (6 * l) := by
    intro D
    rw [← card_sing N]
    exact sum_le_card_nsmul _ _ _ fun x hx => H.zx x fun h => s_notMem (s := s) N (h ▸ hx)
  have hlm := H.hlm
  have hv := H.hv
  have hml : 2 * (m * l) ≤ m * m := by nlinarith
  -- if few points are outside one block, the other block is not heavy
  have key : ∀ b c z : ℕ, 3 * (Fintype.card V + l) < 2 * m + 3 * b + 3 →
      b + c + 1 ≤ Fintype.card V → z ≤ c * (6 * l) →
      ¬ (3 * (m * m) < z ∨ 3 * (Fintype.card V + l) < 2 * m + 3 * c + 3) := by
    intro b c z k1 k2 k3 k4
    rcases k4 with k4 | k4
    · have k5 : 3 * c ≤ 2 * m := by omega
      nlinarith
    · omega
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · omega
    · exact key _ _ _ h2 (by omega) (hzx B) (Or.inl h1)
  · exact key _ _ _ h1 hcard (hzx C) h2

/-- The special part can pay, with something left. -/
lemma star_pays :
    ∑ B ∈ (big N).filter (fun B => N.π s ∈ B), don N m l bl s (N.π s) B <
      18 * m + (6 * m * ((sz N (N.π s) : ℚ) - 2) +
        4 / 3 * ((cL N (N.π s) : ℚ) - cQ N (N.π s))) := by
  have h1 := star' H.card3 N s
  have hm : (18 : ℚ) ≤ m := by exact_mod_cast H.hm
  set E := (univ.filter fun x => N.π x = N.π s).erase s
  have hE : E.card + 1 = sz N (N.π s) :=
    card_erase_add_one (mem_filter.2 ⟨mem_univ _, rfl⟩)
  have h2 : ∑ x ∈ E, ((univ.filter fun t => x ∈ τ t).card + zc τ s x) ≤ E.card * (9 * m) := by
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    have hx' := ne_of_mem_erase hx
    have h3 := H.deg x hx'
    have h4 := H.zx x hx'
    have h5 := H.hlm
    omega
  have h3 : ∑ B ∈ (big N).filter (fun B => N.π s ∈ B), cS N s B ≤ ∑ B ∈ big N, cS N s B :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h4 : 2 * cQ N (N.π s) + ∑ B ∈ (big N).filter (fun B => N.π s ∈ B), cS N s B ≤
      E.card * (9 * m) := by omega
  have h4q : (2 * cQ N (N.π s) + ∑ B ∈ (big N).filter (fun B => N.π s ∈ B), (cS N s B : ℚ)) ≤
      E.card * (9 * m) := by exact_mod_cast h4
  have hEq : (sz N (N.π s) : ℚ) = E.card + 1 := by exact_mod_cast hE.symm
  have hL : (0 : ℚ) ≤ cL N (N.π s) := by positivity
  have h5 : ∑ B ∈ (big N).filter (fun B => N.π s ∈ B),
      (if Heavy N m l bl s B then (6 * m : ℚ) else 0) ≤ 6 * m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (((big N).filter fun B => N.π s ∈ B).filter fun B => Heavy N m l bl s B).card ≤ 1 := by
      rw [card_le_one]
      intro B hB C hC
      obtain ⟨hB, hB2⟩ := mem_filter.1 hB
      obtain ⟨hC, hC2⟩ := mem_filter.1 hC
      obtain ⟨hB, hB3⟩ := mem_filter.1 hB
      obtain ⟨hC, hC3⟩ := mem_filter.1 hC
      exact heavy_unique H N hB hC hB3 hC3 hB2 hC2
    have h6 : ((((big N).filter fun B => N.π s ∈ B).filter fun B => Heavy N m l bl s B).card : ℚ)
      ≤ 1 := by exact_mod_cast this
    nlinarith
  have h6 : ∑ B ∈ (big N).filter (fun B => N.π s ∈ B), don N m l bl s (N.π s) B =
      2 / 3 * ∑ B ∈ (big N).filter (fun B => N.π s ∈ B), (cS N s B : ℚ) +
        ∑ B ∈ (big N).filter (fun B => N.π s ∈ B),
          (if Heavy N m l bl s B then (6 * m : ℚ) else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun B _ => by rw [don, ite_eq_left rfl]
  rw [h6, hEq]
  linarith

include N in
/-- There is no normal form, so there is a spanning forest. -/
lemma no_normal : False := by
  have h1 : ∑ B ∈ big N, ∑ Y ∈ B, don N m l bl s Y B =
      ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), don N m l bl s Y B := by
    have e1 : ∀ B : Finset N.P, ∑ Y ∈ B, don N m l bl s Y B =
        ∑ Y, if Y ∈ B then don N m l bl s Y B else 0 := fun B => by
      rw [← sum_filter]; congr 1; ext; simp
    simp only [e1]
    rw [sum_comm]
    exact sum_congr rfl fun Y _ => (sum_filter _ _).symm
  have h2 : 0 ≤ ∑ B ∈ big N, ((6 * m * wt B.card : ℚ) + ∑ Y ∈ B, don N m l bl s Y B) := by
    refine sum_nonneg fun B hB => ?_
    have h3 := (mem_filter.1 hB).2
    by_cases hs : N.π s ∈ B
    · exact block_star H N hs h3
    · exact block_plain H N hs h3
  rw [sum_add_distrib, h1] at h2
  have h3 : ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), don N m l bl s Y B <
      ∑ Y, ((if Y = N.π s then (18 * m : ℚ) else 0) + (6 * m * ((sz N Y : ℚ) - 2) +
        4 / 3 * ((cL N Y : ℚ) - cQ N Y))) := by
    refine sum_lt_sum (fun Y _ => ?_) ⟨N.π s, mem_univ _, ?_⟩
    · by_cases hY : Y = N.π s
      · subst hY; rw [ite_eq_left rfl]; exact (star_pays H N).le
      · rw [ite_eq_right hY, zero_add]; exact part_pays H N hY
    · rw [ite_eq_left rfl]; exact star_pays H N
  have h4 : (∑ Y, (cL N Y : ℚ)) ≤ ∑ Y, (cQ N Y : ℚ) := by exact_mod_cast sum_l_le H.card3 N
  have h5 : (∑ Y, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ (N.π s), ite_eq_left (mem_univ _),
    ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, h5, sum_const, card_univ,
    nsmul_eq_mul] at h3
  have h6 : (∑ B ∈ big N, (6 * m * wt B.card : ℚ)) ≤ 6 * m * ∑ B ∈ N.𝓑, (wt B.card : ℚ) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have h7 : (Fintype.card V + 3 + ∑ B ∈ N.𝓑, (wt B.card : ℚ)) ≤ 2 * Fintype.card N.P := by
    exact_mod_cast N.count
  have hm : (18 : ℚ) ≤ m := by exact_mod_cast H.hm
  have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℚ) ≤ 6 * m by positivity)
  linarith


/-- **The Contraction Lemma** for an abstract system: there is a spanning forest of triples. -/
theorem CSys.exists_forest :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 H.odd).resolve_right fun ⟨N⟩ => no_normal H N

end PathTheorem
