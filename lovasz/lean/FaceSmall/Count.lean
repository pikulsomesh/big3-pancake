import FaceSmall.Blocks
import FaceSmall.Large

/-! Merging a set of points for small degree (`lovasz/FACE_SMALL.md`, Theorem 1), for an abstract
system of triples: the account, and the end of the proof. -/

namespace FaceSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ FF zz tQ val pp host')
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {M d w l φ : ℕ}
  {Z : Finset V} {e o : ℕ}

variable (H : Sys τ s M d w l Z) (N : Normal τ e o) (same : ∀ z ∈ Z, N.π z = N.π s)

/-- the points of the parts of a block other than the special part -/
noncomputable def pts (N : Normal τ e o) (s : V) (Q : Finset N.P) : Finset V :=
  univ.filter fun x => N.π x ∈ Q.erase (N.π s)

lemma pts_disj {Q Q' : Finset N.P} (hQ : Q ∈ N.𝓑) (hQ' : Q' ∈ N.𝓑) (hne : Q ≠ Q')
    (h1 : N.π s ∈ Q) (h2 : N.π s ∈ Q') : Disjoint (pts N s Q) (pts N s Q') := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨a2, a1⟩ := mem_erase.1 (mem_filter.1 hx).2
  obtain ⟨-, a3⟩ := mem_erase.1 (mem_filter.1 hx').2
  have h3 := N.inter Q hQ Q' hQ' hne
  have h4 : 1 < (Q ∩ Q').card := one_lt_card.2
    ⟨_, mem_inter.2 ⟨a1, a3⟩, _, mem_inter.2 ⟨h1, h2⟩, a2⟩
  omega

include H same

omit H in
lemma pts_Z (Q : Finset N.P) : ∀ z ∈ Z, z ∉ pts N s Q := fun z hz h =>
  (mem_erase.1 (mem_filter.1 h).2).1 (same z hz)

/-- Triples at the points of a block, against what the parts pay. `S` are the singles and `O` the
other parts. -/
lemma FF_pts {Q S O : Finset N.P} (hSO : S ∪ O = Q.erase (N.π s)) :
    FF τ Z (pts N s Q) + zz τ Z (pts N s Q) + ∑ Y ∈ O, (cQ N Y + cT N Q Y) ≤
      cC N Q S + tQ N s Z Q + ∑ Y ∈ O, ∑ t, ct N Y t := by
  have e1 : ∑ Y ∈ O, (cQ N Y + cT N Q Y) =
      ∑ t, ∑ Y ∈ O, ((if ct N Y t = 2 then 1 else 0) + if In3 N Q t then ct N Y t else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun Y _ => by rw [cQ, cT, sum_add_distrib]
  have e2 : ∑ Y ∈ O, ∑ t, ct N Y t = ∑ t, ∑ Y ∈ O, ct N Y t := sum_comm
  rw [e1, e2, FF, zz, cC, tQ, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h0 : (if nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ pts N s Q) ∧ ∃ x ∈ τ t, x ∉ pts N s Q ∧ x ∉ Z then 1
      else 0) + (if 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ pts N s Q then 1 else 0) ≤
      if ∃ x ∈ τ t, x ∈ pts N s Q then 1 else 0 := by
    by_cases hB : ∃ x ∈ τ t, x ∈ pts N s Q
    · rw [ite_eq_left hB]; split_ifs <;> omega
    · rw [ite_eq_right hB, ite_eq_right fun h => hB h.2.1, ite_eq_right fun h => hB h.2]
  by_cases h3 : In3 N Q t
  · have h5 : ∑ Y ∈ O, ((if ct N Y t = 2 then 1 else 0) + if In3 N Q t then ct N Y t else 0) =
        ∑ Y ∈ O, ct N Y t := by
      refine sum_congr rfl fun Y _ => ?_
      rw [ite_eq_left h3, ite_eq_right, zero_add]
      intro h
      have := ct_two H.card3 N h
      have := h3.1
      omega
    rw [h5, ite_eq_left h3]
    have h4 : ¬ 2 ≤ nZ τ Z t := by
      intro h4
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < nZ τ Z t from h4)
      rw [mem_filter] at hx hy
      have h5 : 1 < ct N (N.π s) t := one_lt_card.2 ⟨x, mem_filter.2 ⟨hx.1, same x hx.2⟩, y,
        mem_filter.2 ⟨hy.1, same y hy.2⟩, hxy⟩
      have := ct_one H.card3 N (Y := N.π s) ((ct_pos N).1 (by omega)) h3.1
      omega
    have h6 : (if 2 ≤ nZ τ Z t ∧ ∃ x ∈ τ t, x ∈ pts N s Q then 1 else 0) = 0 :=
      ite_eq_right fun h => h4 h.1
    rw [h6]
    by_cases h5 : ∃ x ∈ τ t, x ∉ pts N s Q ∧ x ∉ Z
    swap
    · rw [ite_eq_right fun h => h5 h.2.2]; omega
    obtain ⟨x, hx, hx1, hx2⟩ := h5
    have h6 := h3.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
    have h7 : N.π x = N.π s := by
      by_contra h
      exact hx1 (mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨h, h6⟩⟩)
    rw [ite_eq_left (show In3 N Q t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z from ⟨h3, x, hx, h7, hx2⟩)]
    split_ifs <;> omega
  · have h5 : ∀ Y ∈ O, ((if ct N Y t = 2 then 1 else 0) + if In3 N Q t then ct N Y t else 0) ≤
        ct N Y t := fun Y _ => by
      rw [ite_eq_right h3]; split_ifs <;> omega
    have h6 := sum_le_sum h5
    refine le_trans (Nat.add_le_add_right h0 _) ?_
    rw [ite_eq_right h3]
    by_cases hB : ∃ x ∈ τ t, x ∈ pts N s Q
    swap
    · rw [ite_eq_right hB]; omega
    rw [ite_eq_left hB]
    obtain ⟨x, hx, hxB⟩ := hB
    have h7 := (mem_filter.1 hxB).2
    rw [← hSO, mem_union] at h7
    rcases h7 with h7 | h7
    · have := one_le_sum N hx h7; omega
    · have h8 : ∑ Y ∈ O, ((if ct N Y t = 2 then 1 else 0) + if In3 N Q t then ct N Y t else 0) <
          ∑ Y ∈ O, ct N Y t := by
        refine sum_lt_sum h5 ⟨_, h7, ?_⟩
        have := (ct_pos N).2 ((mem_im N).2 ⟨x, hx, rfl⟩)
        rw [ite_eq_right h3]; split_ifs <;> omega
      omega

/-- **The two kinds of bad blocks.** -/
lemma kinds {Q : Finset N.P} (hQ : Q ∈ big N) (hs : N.π s ∈ Q) (x : N.P → ℚ)
    (hx : ∀ Y ∈ Q, Y ≠ N.π s → Sh N M s Q Y (x Y)) (hbad : val N s Z M Q x < 0) :
    ((FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) - M ≤ val N s Z M Q x ∧
      3 ≤ (pts N s Q).card) ∨
    ((FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) - 2 * w ≤ val N s Z M Q x ∧
      4 ≤ (pts N s Q).card) := by
  obtain ⟨hQ', hQ3⟩ := mem_filter.1 hQ
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts H.toC N (Q.erase (N.π s))
  have hSE : S ⊆ Q.erase (N.π s) := hSO ▸ subset_union_left
  have hOE : O ⊆ Q.erase (N.π s) := hSO ▸ subset_union_right
  have hSB : S ⊆ Q := hSE.trans (erase_subset _ _)
  have hOB : O ⊆ Q := hOE.trans (erase_subset _ _)
  have hneS : ∀ Y ∈ S, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hSE hY)
  have hneO : ∀ Y ∈ O, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hOE hY)
  have hcr := credit' H N hSB (fun Y hY => ⟨hneS Y hY, hS Y hY⟩) x hx
  have hcard : S.card + O.card + 1 = Q.card := by
    rw [← card_union_of_disjoint hdis, hSO, card_erase_add_one hs]
  have hsum : ∑ Y ∈ Q.erase (N.π s), x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
    rw [← hSO, sum_union hdis]
  have hkey := FF_pts H N same hSO
  have hpc : (pts N s Q).card = S.card + ∑ Y ∈ O, sz N Y := by
    rw [FaceSmall.pts, card_fib, ← hSO, sum_union hdis, sum_congr rfl hS, ← card_eq_sum_ones]
  have hw : (0 : ℚ) < w := by exact_mod_cast H.wpos
  have hM4 : (4 * w : ℚ) ≤ M := by exact_mod_cast H.M4
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hC0 := p0 (cC N Q S)
  have hT0 := p0 (tQ N s Z Q)
  have hge1 : ∀ Y ∈ O, -(w : ℚ) ≤ x Y := fun Y hY =>
    sh_ge H N (hneO Y hY) (hO Y hY) (hx Y (hOB hY) (hneO Y hY))
  have hge : -(w : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hge1
  have hval : val N s Z M Q x = (M : ℚ) * wt Q.card + (cC N Q S - M * S.card) +
      ∑ Y ∈ O, x Y + tQ N s Z Q := by
    rw [Face.val, hsum, hcr]; ring
  have hwt : wt Q.card + 1 = Q.card ∧ Q.card % 2 = 1 ∨ wt Q.card + 2 = Q.card ∧ Q.card % 2 = 0 := by
    unfold wt; omega
  rcases hwt with ⟨h, -⟩ | ⟨h, hev⟩
  · exfalso
    have h' : (wt Q.card : ℚ) = S.card + O.card := by exact_mod_cast (by omega)
    rw [hval, h'] at hbad
    have := p0 O.card
    nlinarith
  have h' : (wt Q.card : ℚ) = S.card + O.card - 1 := by
    have : (wt Q.card : ℚ) + 1 = S.card + O.card := by exact_mod_cast (by omega)
    linarith
  rw [h'] at hval
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ 2 ≤ O.card) with hj | hj | hj
  · left
    rw [card_eq_zero] at hj
    subst hj
    simp only [card_empty, Nat.cast_zero, add_zero, sum_empty] at *
    have hkey' : (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) ≤ cC N Q S + tQ N s Z Q := by
      exact_mod_cast hkey
    refine ⟨by rw [hval]; linarith, by omega⟩
  · right
    obtain ⟨Y, rfl⟩ := card_eq_one.1 hj
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hYs := hneO Y hYO
    have hf := hx Y (hOB hYO) hYs
    simp only [sum_singleton, card_singleton, Nat.cast_one] at *
    have hval' : val N s Z M Q x = cC N Q S + x Y + tQ N s Z Q := by rw [hval]; ring
    have hneg : ¬ 0 ≤ x Y := fun h => by rw [hval'] at hbad; linarith
    have hk2 : sz N Y = 2 := by
      have := hO Y hYO
      by_contra hne
      refine hneg ?_
      rcases (by omega : sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h
      · exact (hf.three h).1
      · exact (div_nonneg (p0 _) (by norm_num)).trans (hf.four h)
    have hxe := ((hf.two hk2).resolve_left hneg).2 hs
    have hq : (cQ N Y : ℚ) ≤ w := by exact_mod_cast (q_pair H N hYs hk2).1
    rw [deg_part H.toC N hYs, hk2] at hkey
    have hkey' : (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) + (cQ N Y + cT N Q Y) : ℚ) ≤
        cC N Q S + tQ N s Z Q + M * 2 := by exact_mod_cast hkey
    refine ⟨by rw [hval', hxe]; linarith, by omega⟩
  · exfalso
    have : (2 : ℚ) ≤ O.card := by exact_mod_cast hj
    rw [hval] at hbad
    nlinarith

/-- **The account.** -/
lemma account (hcount : Fintype.card V + 4 + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P + l) :
    ∃ x : N.P → Finset N.P → ℚ, (∀ Q ∈ big N, ∀ Y ∈ Q, Y ≠ N.π s → Sh N M s Q Y (x Y Q)) ∧
      (2 * M : ℚ) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q),
        val N s Z M Q (fun Y => x Y Q) ≤ pp N s Z := by
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hsh : ∀ Y : N.P, ∃ x : Finset N.P → ℚ, Y ≠ N.π s →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ fY N M Y ∧
      ∀ B ∈ big N, Y ∈ B → Sh N M s B Y (x B) := by
    intro Y
    by_cases hY : Y = N.π s
    · exact ⟨fun _ => 0, fun h => absurd hY h⟩
    · obtain ⟨x, hx⟩ := exists_sh H N hY; exact ⟨x, fun _ => hx⟩
  choose x hx using hsh
  refine ⟨x, fun Q hQ Y hY hne => (hx Y hne).2 Q hQ hY, ?_⟩
  have h1 : ∑ Y : N.P, fY N M Y ≤ M * Fintype.card V - 2 * M * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, fY N M Y = M * ∑ Y : N.P, (sz N Y : ℚ) - 2 * M * Fintype.card N.P +
        (∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ)) := by
      simp only [fY, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 4 + ∑ B ∈ big N, (wt B.card : ℚ) ≤
      2 * Fintype.card N.P + l := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (Nat.add_le_add_left this _).trans hcount
  have h4 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B ≤
      ∑ Y ∈ univ.erase (N.π s), fY N M Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B.erase (N.π s), x Y B =
        ∑ Y ∈ univ.erase (N.π s), ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_erase, mem_filter, mem_univ, and_true]
      tauto
    rw [e1]
    exact sum_le_sum fun Y hY => (hx Y (ne_of_mem_erase hY)).1
  have h5 : ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q),
      ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) ≤
      ∑ Q ∈ big N, ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Q hQ hs => ?_
    have hs' : N.π s ∉ Q := fun h => hs (mem_filter.2 ⟨hQ, h⟩)
    rw [erase_eq_of_notMem hs']
    exact pay' H N same hQ hs' (fun Y => x Y Q) fun Y hY hne => (hx Y hne).2 Q hQ hY
  have h6 : ∑ Q ∈ big N, ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) =
      M * ∑ Q ∈ big N, (wt Q.card : ℚ) + ∑ Q ∈ big N, ∑ Y ∈ Q.erase (N.π s), x Y Q := by
    rw [sum_add_distrib, mul_sum]
  have h7 : ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), val N s Z M Q (fun Y => x Y Q) =
      ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q),
        ((M : ℚ) * wt Q.card + ∑ Y ∈ Q.erase (N.π s), x Y Q) +
      ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), (tQ N s Z Q : ℚ) := by
    rw [← sum_add_distrib]; rfl
  have h8 : (cQ N (N.π s) : ℚ) + ∑ Q ∈ (big N).filter (fun Q => N.π s ∈ Q), (tQ N s Z Q : ℚ) +
      M * l ≤ M * sz N (N.π s) + pp N s Z := by exact_mod_cast host' N same H.card3 H.deg H.cardZ
  have h10 := add_sum_erase univ (fun Y => fY N M Y) (mem_univ (N.π s))
  have hfs : fY N M (N.π s) = M * ((sz N (N.π s) : ℚ) - 2) + cL N (N.π s) - cQ N (N.π s) := rfl
  have b2 := p0 (cL N (N.π s))
  have h11 : (M : ℚ) * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      2 * M * Fintype.card N.P + M * l - M * Fintype.card V - 4 * M := by
    have := mul_le_mul_of_nonneg_left h2 (p0 M)
    linarith
  rw [h7]
  linarith

/-- A normal form gives sets of the two kinds. If such sets do not exist, there is no normal form. -/
theorem no_normal_of (hbad : ∀ (I₀ I₁ : Finset (Finset N.P)) (A : Finset N.P → Finset V),
      Disjoint I₀ I₁ → (∀ i, i ∈ I₀ ∨ i ∈ I₁ → ∀ z ∈ Z, z ∉ A i) →
      (∀ i, i ∈ I₀ ∨ i ∈ I₁ → ∀ j, j ∈ I₀ ∨ j ∈ I₁ → i ≠ j → Disjoint (A i) (A j)) →
      (∀ i ∈ I₀, 3 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < M) →
      (∀ i ∈ I₁, 4 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < 2 * w) →
      2 * M + (∑ i ∈ I₀, (FF τ Z (A i) + zz τ Z (A i)) +
          ∑ i ∈ I₁, (FF τ Z (A i) + zz τ Z (A i))) ≤
        zz τ Z Zᶜ + I₀.card * M + I₁.card * (2 * w) → False)
    (hcount : Fintype.card V + 4 + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P + l) : False := by
  obtain ⟨x, hx, hacc⟩ := account H N same hcount
  have hpp : pp N s Z ≤ zz τ Z Zᶜ := by
    refine card_le_card fun t ht => ?_
    obtain ⟨-, h1, y, hy, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h1, y, hy, mem_compl.2 fun h => h2 (same y h)⟩
  let G := (big N).filter fun Q => N.π s ∈ Q
  let v : Finset N.P → ℚ := fun Q => val N s Z M Q fun Y => x Y Q
  let F1 : Finset N.P → Prop := fun Q =>
    ((FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) - M ≤ v Q ∧ 3 ≤ (pts N s Q).card)
  let R₀ := G.filter fun Q => v Q < 0 ∧ F1 Q
  let R₁ := G.filter fun Q => v Q < 0 ∧ ¬ F1 Q
  have hG : ∀ Q, Q ∈ R₀ ∨ Q ∈ R₁ → Q ∈ big N ∧ N.π s ∈ Q ∧ v Q < 0 := by
    intro Q hQ
    rcases hQ with h | h
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 h; exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, h2⟩
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 h; exact ⟨(mem_filter.1 h1).1, (mem_filter.1 h1).2, h2⟩
  have hR : Disjoint R₀ R₁ := disjoint_left.2 fun Q h h' =>
    (mem_filter.1 h').2.2 (mem_filter.1 h).2.2
  have hk0 : ∀ Q ∈ R₀, F1 Q ∧ v Q < 0 := fun Q h => ⟨(mem_filter.1 h).2.2, (mem_filter.1 h).2.1⟩
  have hk1 : ∀ Q ∈ R₁, (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) - 2 * w ≤ v Q ∧
      4 ≤ (pts N s Q).card := by
    intro Q h
    obtain ⟨h1, h2, h3⟩ := hG Q (Or.inr h)
    exact (kinds H N same h1 h2 (fun Y => x Y Q) (hx Q h1) h3).resolve_left (mem_filter.1 h).2.2
  refine hbad R₀ R₁ (pts N s) hR (fun Q _ => pts_Z N same Q) (fun Q hQ Q' hQ' hne => ?_)
    (fun Q hQ => ?_) (fun Q hQ => ?_) ?_
  · have h1 := hG Q hQ
    have h2 := hG Q' hQ'
    exact pts_disj N (mem_filter.1 h1.1).1 (mem_filter.1 h2.1).1 hne h1.2.1 h2.2.1
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hk0 Q hQ
    refine ⟨h2, ?_⟩
    have : (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) < M := by linarith
    exact_mod_cast this
  · obtain ⟨h1, h2⟩ := hk1 Q hQ
    have h3 := (hG Q (Or.inr hQ)).2.2
    refine ⟨h2, ?_⟩
    have : (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) < 2 * w := by linarith
    exact_mod_cast this
  · have h1 : ∑ Q ∈ R₀ ∪ R₁, v Q ≤ ∑ Q ∈ G, v Q := by
      refine sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
        fun Q hQ hn => ?_
      by_contra h
      push Not at h
      refine hn (mem_union.2 ?_)
      by_cases h' : F1 Q
      · exact Or.inl (mem_filter.2 ⟨hQ, h, h'⟩)
      · exact Or.inr (mem_filter.2 ⟨hQ, h, h'⟩)
    rw [sum_union hR] at h1
    have h2 : ∑ Q ∈ R₀, ((FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) - M) ≤ ∑ Q ∈ R₀, v Q :=
      sum_le_sum fun Q hQ => (hk0 Q hQ).1.1
    have h3 : ∑ Q ∈ R₁, ((FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) - 2 * w) ≤ ∑ Q ∈ R₁, v Q :=
      sum_le_sum fun Q hQ => (hk1 Q hQ).1
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h2 h3
    have h4 : (pp N s Z : ℚ) ≤ zz τ Z Zᶜ := by exact_mod_cast hpp
    have h5 : (2 * M : ℚ) + ∑ Q ∈ G, v Q ≤ pp N s Z := hacc
    have : (2 * M : ℚ) + (∑ Q ∈ R₀, (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ) +
        ∑ Q ∈ R₁, (FF τ Z (pts N s Q) + zz τ Z (pts N s Q) : ℚ)) ≤
        zz τ Z Zᶜ + R₀.card * M + R₁.card * (2 * w) := by linarith
    exact_mod_cast this

/-- **Theorem 1** of `FACE_SMALL.md` for an abstract system: there is no normal form. -/
theorem no_normal (HB : Big τ M d w l φ Z)
    (hcount : Fintype.card V + 4 + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P + l) : False :=
  no_normal_of H N same (fun I₀ I₁ A h1 h2 h3 h4 h5 h6 => HB.no_bad I₀ I₁ A h1
    (fun i hi => h2 i ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hi))
    (fun i hi j hj => h3 i ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hi) j
      ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hj)) h4 h5 h6) hcount

end FaceSmall
