import HardCase.Criterion

/-! A loop through four points: the counting argument of `lovasz/ORDER4.md`, sections 3 and 4, for
an abstract system of triples. The four points form the set `Z`, which lies in one part. The points
are not contracted, so the normal form counts them once each (`e = 4`, `o = 4`). -/

namespace Order4

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m d : ℕ}
  {Z : Finset V} {e o : ℕ}

/-- `N` is a normal form for the merged points, all points have full degree, and two points of `Z`
have a common triple. -/
structure Four (τ : T → Finset V) (s : V) (m d : ℕ) (Z : Finset V) (N : Normal τ e o) : Prop
    extends SysC τ s m d Z where
  mem : s ∈ Z
  card4 : Z.card = 4
  same : ∀ z ∈ Z, N.π z = N.π s
  deg' : ∀ x, (univ.filter fun t => x ∈ τ t).card = m
  codeg' : ∀ x y, x ≠ y → d * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 2 * m
  edge : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ ∃ t, x ∈ τ t ∧ y ∈ τ t

variable {N : Normal τ e o} (H : Four τ s m d Z N)
include H

lemma Four.sub : Z ⊆ univ.filter fun x => N.π x = N.π s := fun z hz => by simp [H.same z hz]

lemma Four.sz4 : 4 ≤ sz N (N.π s) := by rw [← H.card4]; exact card_le_card H.sub

lemma Four.deg_sum (Y : N.P) : ∑ t, ct N Y t = m * sz N Y := by
  rw [← sum_deg N Y, sum_congr rfl (g := fun _ => m), sum_const, smul_eq_mul, mul_comm]; rfl
  exact fun x _ => H.deg' x

/-- At most `m/3` triples hold two given points. -/
lemma Four.co (x y : V) (h : x ≠ y) : 3 * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ m :=
  three_mu H.toSysC (H.codeg' x y h)

/-- Two points have at least `5m/3` triples that leave them. -/
lemma Four.cut2 {A : Finset V} (hA : ∀ z ∈ Z, z ∉ A) (h2 : 2 ≤ A.card) :
    5 * m ≤ 3 * (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card := by
  by_cases h3 : 3 ≤ A.card
  · have := H.cut A hA h3; omega
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (show A.card = 2 by omega)
  have h4 : (univ.filter fun t => (∃ u ∈ τ t, u ∈ ({x, y} : Finset V)) ∧
      ∃ u ∈ τ t, u ∉ ({x, y} : Finset V)) =
      univ.filter fun t => x ∈ τ t ∨ y ∈ τ t := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨u, hu, rfl | rfl⟩, -⟩
      exacts [Or.inl hu, Or.inr hu]
    · intro h
      refine ⟨h.elim (fun h => ⟨x, h, Or.inl rfl⟩) (fun h => ⟨y, h, Or.inr rfl⟩), ?_⟩
      by_contra hn
      push Not at hn
      have : τ t ⊆ {x, y} := fun u hu => by simpa using hn u hu
      have h5 := card_le_card this
      rw [H.card3, card_pair hxy] at h5
      omega
  have h5 := card_union_add_card_inter (univ.filter fun t => x ∈ τ t) (univ.filter fun t => y ∈ τ t)
  rw [← filter_or, ← filter_and, H.deg', H.deg'] at h5
  have h6 := H.co x y hxy
  rw [h4]
  omega

/-- **Blocks with the special part**: they are paid when this part gives half of its three-part
triples. There is equality only if the block has no such triple, or if all other parts are singles
and every triple at one of them is a three-part triple of the block. -/
lemma Four.pay {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∈ B) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y)) :
    0 < (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y + (cT N B (N.π s) : ℚ) / 2 ∨
    0 = (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y + (cT N B (N.π s) : ℚ) / 2 ∧
      (cT N B (N.π s) = 0 ∨ cT N B (N.π s) = 2 * m ∧ cC N B (B.erase (N.π s)) = 0) := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO', hdis, hS, hO⟩ := split_parts H.toSysC N (B.erase (N.π s))
  have hSO : S ∪ insert (N.π s) O = B := by
    rw [union_insert, hSO', insert_erase hs]
  have hSE : S ⊆ B.erase (N.π s) := hSO' ▸ subset_union_left
  have hOE : O ⊆ B.erase (N.π s) := hSO' ▸ subset_union_right
  have hSB : S ⊆ B := hSE.trans (erase_subset _ _)
  have hOB : O ⊆ B := hOE.trans (erase_subset _ _)
  have hneS : ∀ Y ∈ S, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hSE hY)
  have hneO : ∀ Y ∈ O, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hOE hY)
  have hsO : N.π s ∉ O := fun h => hneO _ h rfl
  have hcr := credit H.toSysC N hSB (fun Y hY => ⟨hneS Y hY, hS Y hY⟩) x hx
  have hcard : S.card + O.card + 1 = B.card := by
    rw [← card_union_of_disjoint hdis, hSO', card_erase_add_one hs]
  have hsum : ∑ Y ∈ B.erase (N.π s), x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
    rw [← hSO', sum_union hdis]
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hC0 := p0 (cC N B S)
  have hT0 := p0 (cT N B (N.π s))
  have hge : -(m : ℚ) / 3 * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Y hY =>
      share_ge H.toSysC N (hneO Y hY) (hO Y hY) (hx Y (hOB hY) (hneO Y hY))
  have hsS : ∀ R : Finset N.P, R ⊆ B.erase (N.π s) → ∀ z ∈ Z, z ∉ univ.filter fun x => N.π x ∈ R :=
    fun R hR z hz h => ne_of_mem_erase (hR (mem_filter.1 h).2) (H.same z hz)
  rw [hsum, hcr]
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  rcases hwt with ⟨h, -⟩ | ⟨h, hev⟩
  · -- an odd number of parts
    have h' : (wt B.card : ℚ) = S.card + O.card := by exact_mod_cast (by omega)
    rw [h']
    by_cases hO0 : O.card = 0
    · rw [card_eq_zero.1 hO0]
      simp only [card_empty, Nat.cast_zero, add_zero, sum_empty]
      by_cases hT : cT N B (N.π s) = 0
      · rw [hT]
        rcases hC0.eq_or_lt with h0 | h0
        · right; refine ⟨?_, Or.inl rfl⟩; rw [← h0]; push_cast; ring
        · left; push_cast; linarith
      · left
        have : (0 : ℚ) < cT N B (N.π s) := by exact_mod_cast Nat.pos_of_ne_zero hT
        linarith
    · left
      have : (1 : ℚ) ≤ O.card := by exact_mod_cast Nat.pos_of_ne_zero hO0
      nlinarith
  -- an even number
  have h' : (wt B.card : ℚ) = S.card + O.card - 1 := by
    have : (wt B.card : ℚ) + 1 = S.card + O.card := by exact_mod_cast (by omega)
    linarith
  rw [h']
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ 2 ≤ O.card) with hj | hj | hj
  · -- all other parts are singles
    rw [card_eq_zero] at hj
    subst hj
    simp only [card_empty, Nat.cast_zero, add_zero, sum_empty] at *
    have k1 := (H.cut _ (hsS S hSE) ((by omega : 3 ≤ S.card).trans (le_card_fib N S))).trans
      (cutZ N hSO)
    rw [insert_empty_eq, sum_singleton] at k1
    have hSe : S = B.erase (N.π s) := by rw [← hSO', union_empty]
    have k1' : (2 * m : ℚ) ≤ cC N B S + cT N B (N.π s) := by exact_mod_cast k1
    by_cases h0 : cC N B S = 0
    · rw [h0] at k1 k1' ⊢
      by_cases h2 : cT N B (N.π s) = 2 * m
      · right
        refine ⟨by rw [h2]; push_cast; ring, Or.inr ⟨h2, by rw [← hSe]; exact h0⟩⟩
      · left
        have : (2 * m + 1 : ℚ) ≤ cT N B (N.π s) := by exact_mod_cast (by omega)
        push_cast; linarith
    · left
      have : (0 : ℚ) < cC N B S := by exact_mod_cast Nat.pos_of_ne_zero h0
      linarith
  · left
    obtain ⟨Y, rfl⟩ := card_eq_one.1 hj
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hYs := hneO Y hYO
    have hf := hx Y (hOB hYO) hYs
    have hk := hO Y hYO
    simp only [sum_singleton, card_singleton, Nat.cast_one, mul_one] at *
    have hYS : Y ∉ S := fun h => disjoint_left.1 hdis h hYO
    have hS2 : 2 ≤ S.card := by omega
    have k1 := (Nat.mul_le_mul_left 3 (cutZ N hSO)).trans' (H.cut2 (hsS S hSE)
      (hS2.trans (le_card_fib N S)))
    rw [sum_insert hsO, sum_singleton] at k1
    have hSO₂ : S ∪ {Y, N.π s} = B := by rw [pair_comm]; exact hSO
    have k2 := (H.cut _ (hsS (insert Y S) (insert_subset (hOE hYO) hSE)) (by
      refine le_trans ?_ (le_card_fib N _)
      rw [card_insert_of_notMem hYS]; omega)).trans (cutZY H.card3 N hB' hSO₂)
    have k3 := four H.card3 N (B := B) Y
    rw [deg_part H.toSysC N hYs] at k3
    have k1' : (5 * m : ℚ) ≤ 3 * (cC N B S + (cT N B (N.π s) + cT N B Y)) := by exact_mod_cast k1
    have k2' : (2 * m : ℚ) ≤ cC N B S + cF N B Y + cT N B (N.π s) + cW N B Y := by
      exact_mod_cast k2
    have k3' : (cF N B Y : ℚ) + cT N B Y + cW N B Y + cQ N Y + 3 * cE N Y ≤ m * sz N Y := by
      exact_mod_cast k3
    have a1 := p0 (cT N B Y)
    have a2 := p0 (cQ N Y)
    have a3 := p0 (cE N Y)
    rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
    · have h1 := (hf.two hk).1
      have h2 : (3 : ℚ) * cQ N Y ≤ m := by
        exact_mod_cast three_mu H.toSysC (q_two H.toSysC N hYs hk).1
      rw [hk] at k3'; push_cast at k3'
      linarith
    · have h1 := (hf.three hk).1
      rw [hk] at k3'; push_cast at k3'
      linarith
    · have h1 := hf.four hk
      linarith
  · left
    have : (2 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith

/-- **What is left.** The part of the four points has no other point, and `2m` triples hold exactly
two of them. -/
theorem Four.main (hcount : Fintype.card V + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P) :
    sz N (N.π s) = 4 ∧ cQ N (N.π s) = 2 * m := by
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hsh : ∀ Y : N.P, ∃ x : Finset N.P → ℚ, Y ≠ N.π s →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ fY N m Y ∧
      ∀ B ∈ big N, Y ∈ B → ShFact N m B Y (x B) := by
    intro Y
    by_cases hY : Y = N.π s
    · exact ⟨fun _ => 0, fun h => absurd hY h⟩
    · obtain ⟨x, hx⟩ := exists_share H.toSysC N hY; exact ⟨x, fun _ => hx⟩
  choose x hx using hsh
  have h1 : ∑ Y : N.P, fY N m Y ≤ m * Fintype.card V - 2 * m * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, fY N m Y = m * ∑ Y : N.P, (sz N Y : ℚ) - 2 * m * Fintype.card N.P +
        (∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ)) := by
      simp only [fY, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (Nat.add_le_add_left this _).trans hcount
  -- the special part
  have hd0 := split_deg H.card3 N (N.π s)
  rw [H.deg_sum] at hd0
  have hd0' : (m : ℚ) * sz N (N.π s) = 2 * cQ N (N.π s) + 3 * cE N (N.π s) + cL N (N.π s) +
      ∑ B ∈ big N, (cT N B (N.π s) : ℚ) := by exact_mod_cast hd0
  have hsz : (4 : ℚ) ≤ sz N (N.π s) := by exact_mod_cast H.sz4
  -- the parts pay the blocks
  have h4 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B ≤
      ∑ Y ∈ univ.erase (N.π s), fY N m Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B =
        ∑ Y ∈ univ.erase (N.π s), ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_erase, mem_filter, mem_univ, and_true]
      tauto
    rw [e1]
    exact sum_le_sum fun Y hY => (hx Y (ne_of_mem_erase hY)).1
  have hcT : ∀ B, N.π s ∉ B → cT N B (N.π s) = 0 := fun B h =>
    sum_eq_zero fun t _ => by
      split_ifs with h'
      · exact ct_zero N fun hY => h (h'.2 hY)
      · rfl
  -- the value of a block
  let val : Finset N.P → ℚ := fun B =>
    (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y B + (cT N B (N.π s) : ℚ) / 2
  have hf : ∀ B ∈ big N, ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y B) :=
    fun B hB Y hY hne => (hx Y hne).2 B hB hY
  have h5 : ∀ B ∈ big N, 0 ≤ val B := by
    intro B hB
    by_cases hs : N.π s ∈ B
    · rcases H.pay hB hs (fun Y => x Y B) (hf B hB) with h | h
      · exact h.le
      · exact h.1.le
    · have := pay₁ H.toSysC N H.same hB hs (fun Y => x Y B) (hf B hB)
      change 0 ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y B + _ / 2
      rw [erase_eq_of_notMem hs, hcT B hs]; push_cast; linarith
  have h6 : ∑ B ∈ big N, val B = m * ∑ B ∈ big N, (wt B.card : ℚ) +
      ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B +
      (∑ B ∈ big N, (cT N B (N.π s) : ℚ)) / 2 := by
    simp only [val, sum_add_distrib, mul_sum, sum_div]
  have h6' := sum_nonneg h5
  have h10 := add_sum_erase univ (fun Y => fY N m Y) (mem_univ (N.π s))
  have b1 := p0 (cE N (N.π s))
  have b2 := p0 (cL N (N.π s))
  have hfs : fY N m (N.π s) = m * ((sz N (N.π s) : ℚ) - 2) + cL N (N.π s) - cQ N (N.π s) := rfl
  have h7 : (m : ℚ) * sz N (N.π s) / 2 - 2 * m + 3 / 2 * (cL N (N.π s) + cE N (N.π s)) +
      ∑ B ∈ big N, val B ≤ 0 := by
    have : (m : ℚ) * ∑ B ∈ big N, (wt B.card : ℚ) ≤
        2 * m * Fintype.card N.P - m * Fintype.card V := by nlinarith
    linarith
  have h8 : (m : ℚ) * 4 ≤ m * sz N (N.π s) := by nlinarith
  have k4 : sz N (N.π s) = 4 := by
    have : (m : ℚ) * sz N (N.π s) = m * 4 := by linarith
    exact_mod_cast mul_left_cancel₀ hm.ne' this
  have hE : cE N (N.π s) = 0 := by
    have : (cE N (N.π s) : ℚ) = 0 := by linarith
    exact_mod_cast this
  have hL : cL N (N.π s) = 0 := by
    have : (cL N (N.π s) : ℚ) = 0 := by linarith
    exact_mod_cast this
  have hval : ∀ B ∈ big N, val B = 0 := by
    refine (sum_eq_zero_iff_of_nonneg h5).1 ?_
    linarith
  have hZ : Z = univ.filter fun x => N.π x = N.π s :=
    eq_of_subset_of_card_le H.sub (by change sz N (N.π s) ≤ _; rw [k4, H.card4])
  -- some triple has two points in `Z`
  obtain ⟨t₀, ht₀⟩ : ∃ t, ct N (N.π s) t = 2 := by
    obtain ⟨u, hu, w, hw, huw, t, hut, hwt⟩ := H.edge
    refine ⟨t, ?_⟩
    have c1 : 1 < ct N (N.π s) t := one_lt_card.2 ⟨u, mem_filter.2 ⟨hut, H.same u hu⟩, w,
      mem_filter.2 ⟨hwt, H.same w hw⟩, huw⟩
    have c2 := ct_le H.card3 N (N.π s) t
    have c3 : ct N (N.π s) t ≠ 3 := fun h => by
      have := sum_eq_zero_iff.1 hE t (mem_univ t)
      rw [ite_eq_left h] at this; omega
    omega
  have hq0 : 0 < cQ N (N.π s) :=
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, mem_univ _, by rw [ite_eq_left ht₀]; norm_num⟩
  -- no block has a three-part triple at the special part
  have hT : ∀ B ∈ big N, cT N B (N.π s) = 0 := by
    intro B hB
    by_cases hs : N.π s ∈ B
    swap
    · exact hcT B hs
    rcases H.pay hB hs (fun Y => x Y B) (hf B hB) with h | ⟨-, h | ⟨hT2, hC⟩⟩
    · exact absurd (hval B hB) h.ne'
    · exact h
    exfalso
    -- every triple with a point of the block outside `Z` has three parts in the block
    have hin : ∀ t, ∀ w ∈ τ t, N.π w ∈ B → N.π w ≠ N.π s → In3 N B t := by
      intro t w hw hwB hws
      by_contra hn
      have h1 := sum_eq_zero_iff.1 hC t (mem_univ t)
      rw [ite_eq_right hn] at h1
      have h2 := sum_eq_zero_iff.1 h1 _ (mem_erase.2 ⟨hws, hwB⟩)
      have := (ct_pos N).2 ((mem_im N).2 ⟨w, hw, rfl⟩)
      omega
    let U : Finset V := univ.filter fun w => N.π w ∉ B
    have hU : ∀ w, w ∈ U ↔ N.π w ∉ B := fun w => by simp [U]
    rcases (by omega : U.card = 0 ∨ (0 < U.card ∧ U.card ≤ 2) ∨ 3 ≤ U.card) with hU0 | hU0 | hU0
    · -- the triple `t₀`
      obtain ⟨w, hw, hws⟩ : ∃ w ∈ τ t₀, N.π w ≠ N.π s := by
        by_contra hn
        push Not at hn
        have : (τ t₀).filter (fun w => N.π w = N.π s) = τ t₀ := filter_true_of_mem hn
        unfold ct at ht₀
        rw [this, H.card3] at ht₀; omega
      have hwB : N.π w ∈ B := by
        by_contra h
        have := (hU w).2 h
        rw [card_eq_zero.1 hU0] at this
        exact notMem_empty _ this
      have h1 := hin t₀ w hw hwB hws
      have h2 := ct_one H.card3 N ((ct_pos N).1 (by rw [ht₀]; norm_num : 0 < ct N (N.π s) t₀)) h1.1
      omega
    · -- a point of `U` has too few neighbours
      obtain ⟨u, hu⟩ := card_pos.1 hU0.1
      have h1 : ∀ t, u ∈ τ t → τ t ⊆ U ∪ Z := by
        intro t hut w hw
        by_contra hn
        rw [mem_union, not_or, hU, not_not] at hn
        have h2 : N.π w ≠ N.π s := fun h => hn.2 (by rw [hZ]; simp [h])
        have h3 := hin t w hw hn.1 h2
        exact (hU u).1 hu (h3.2 ((mem_im N).2 ⟨u, hut, rfl⟩))
      have h2 : ∑ w ∈ (U ∪ Z).erase u, (univ.filter fun t => u ∈ τ t ∧ w ∈ τ t).card = 2 * m := by
        rw [← H.deg' u, card_eq_sum_ones, mul_sum]
        simp only [card_filter]
        rw [sum_comm, sum_filter]
        refine sum_congr rfl fun t _ => ?_
        by_cases hut : u ∈ τ t
        · rw [ite_eq_left hut]
          simp only [hut, true_and]
          rw [← card_filter]
          have : ((U ∪ Z).erase u).filter (fun w => w ∈ τ t) = (τ t).erase u := by
            ext w
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h1 t hut h.2⟩, h.2⟩⟩
          rw [this, card_erase_of_mem hut, H.card3]; rfl
        · simp [hut]
      have h3 : d * (2 * m) ≤ 5 * (2 * m) := by
        rw [← h2, mul_sum, h2]
        refine (sum_le_sum fun w hw => H.codeg' u w (ne_of_mem_erase hw).symm).trans ?_
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        have := card_union_le U Z
        have := H.card4
        rw [card_erase_of_mem (mem_union_left _ hu)]
        omega
      have h4 := Nat.le_of_mul_le_mul_right h3 (by have := H.mpos; omega)
      have := H.six
      omega
    · -- a cut
      have h1 := H.cut U (fun z hz h => (hU z).1 h (by rw [H.same z hz]; exact hs)) hU0
      have h2 := cutW N (mem_filter.1 hB).1 (S := B.erase (N.π s)) (O := {N.π s}) (by
        rw [union_comm, ← insert_eq, insert_erase hs])
      rw [hC, sum_singleton, zero_add] at h2
      have h3 : (univ.filter fun t => (∃ x ∈ τ t, x ∈ U) ∧ ∃ x ∈ τ t, x ∉ U).card ≤
          (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ B) ∧
            ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ B).card := by
        refine card_le_card fun t ht => ?_
        simp only [mem_filter, mem_univ, true_and, hU, not_not] at ht ⊢
        exact ht.symm
      have h4 := four H.card3 N (B := B) (N.π s)
      rw [H.deg_sum, k4] at h4
      omega
  refine ⟨k4, ?_⟩
  rw [hE, hL, sum_eq_zero hT, k4] at hd0
  omega

omit H in
/-- So `d = 6` and any two of the four points have a common triple. -/
theorem Four.six_pairs {N : Normal τ 4 4} (F : Four τ s m d Z N) :
    d = 6 ∧ ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ∃ t, x ∈ τ t ∧ y ∈ τ t := by
  obtain ⟨k4, hq⟩ := F.main (by have := N.count; omega)
  have hZ : Z = univ.filter fun x => N.π x = N.π s :=
    eq_of_subset_of_card_le F.sub (by change sz N (N.π s) ≤ _; rw [k4, F.card4])
  have hm : 0 < m := F.mpos
  let f : V × V → ℕ := fun e => (univ.filter fun t => e.1 ∈ τ t ∧ e.2 ∈ τ t).card
  -- ordered pairs of points of `Z` on a common triple
  have h1 : 2 * cQ N (N.π s) ≤ ∑ e ∈ Z.offDiag, f e := by
    simp only [f, card_filter]
    rw [sum_comm, cQ, mul_sum]
    refine sum_le_sum fun t _ => ?_
    split_ifs with h
    swap
    · omega
    rw [← card_filter]
    have h2 : ((τ t).filter fun x => N.π x = N.π s).offDiag ⊆
        Z.offDiag.filter fun e => e.1 ∈ τ t ∧ e.2 ∈ τ t := by
      intro e he
      rw [mem_offDiag, mem_filter, mem_filter] at he
      rw [mem_filter, mem_offDiag, hZ, mem_filter, mem_filter]
      exact ⟨⟨⟨mem_univ _, he.1.2⟩, ⟨mem_univ _, he.2.1.2⟩, he.2.2⟩, he.1.1, he.2.1.1⟩
    have h3 := card_le_card h2
    rw [offDiag_card, show ((τ t).filter fun x => N.π x = N.π s).card = 2 from h] at h3
    omega
  have h2 : ∀ e ∈ Z.offDiag, d * f e ≤ 2 * m := fun e he =>
    F.codeg' _ _ (mem_offDiag.1 he).2.2
  have h3 : (Z.offDiag).card = 12 := by rw [offDiag_card, F.card4]
  have h4 : d * (4 * m) ≤ ∑ e ∈ Z.offDiag, d * f e := by
    rw [← mul_sum]; exact Nat.mul_le_mul_left _ (by omega)
  have hd := F.six
  have h5 : d ≤ 6 := by
    have := h4.trans (sum_le_sum h2)
    rw [sum_const, h3, smul_eq_mul] at this
    by_contra h
    have : 7 * (4 * m) ≤ d * (4 * m) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨by omega, fun x hx y hy hxy => ?_⟩
  by_contra hn
  have h6 : f (x, y) = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun t _ h => hn ⟨t, h⟩)
  have hmem : (x, y) ∈ Z.offDiag := mem_offDiag.2 ⟨hx, hy, hxy⟩
  rw [← add_sum_erase _ _ hmem, h6] at h4
  have h7 := sum_le_sum fun e (he : e ∈ Z.offDiag.erase (x, y)) => h2 e (mem_of_mem_erase he)
  rw [sum_const, card_erase_of_mem hmem, h3, smul_eq_mul] at h7
  have : 6 * (4 * m) ≤ d * (4 * m) := Nat.mul_le_mul_right _ hd
  omega

end Order4
