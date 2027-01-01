import HardCase.TheoremL
import Order4.Forest

/-! A loop when some triples have two points in it (Theorem L″ of `lovasz/order77/EXCEPTIONS.md`). The points of the loop `Z` are
not merged; they lie in one part of the normal form. A triple with two points in `Z` and one point in `B` counts for the cut
around `B`. -/

namespace HardCase

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m d : ℕ} {c : V → V}
  {Z : Finset V} {e o : ℕ}

/-- the triples with at least two points in `Z` -/
noncomputable def twoZ (τ : T → Finset V) (Z : Finset V) : Finset T :=
  univ.filter fun t => 2 ≤ ((τ t).filter fun x => x ∈ Z).card

/-- the triples with exactly two points in `Z` -/
noncomputable def exZ (τ : T → Finset V) (Z : Finset V) : Finset T :=
  univ.filter fun t => ((τ t).filter fun x => x ∈ Z).card = 2

lemma exZ_sub : exZ τ Z ⊆ twoZ τ Z := fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.ge⟩

/-- A system of triples with a special set `Z` that contains `s`; `c` gives the components of the other points. -/
structure SysT (τ : T → Finset V) (s : V) (m d : ℕ) (Z : Finset V) (c : V → V) : Prop extends SysC τ s m d Z where
  mem : s ∈ Z
  deg' : ∀ x, (univ.filter fun t => x ∈ τ t).card = m
  cut' : ∀ A : Finset V, (∀ z ∈ Z, z ∉ A) → (∃ x ∈ A, ∃ y ∉ A, y ∉ Z ∧ c x = c y) →
    m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ((∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) ∨ t ∈ twoZ τ Z)).card
  comp_even : ∀ i, Even (univ.filter fun x => x ∉ Z ∧ c x = i).card
  few : d * (exZ τ Z).card + 2 * m * ((univ.filter fun x => x ∉ Z).image c).card < 2 * m * d

section
variable (h3 : ∀ t, (τ t).card = 3) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s)

include h3 hZ in
lemma im_twoZ {t : T} (h : t ∈ twoZ τ Z) : (im N t).card ≠ 3 := by
  intro h4
  have h1 : 2 ≤ ct N (N.π s) t := (mem_filter.1 h).2.trans
    (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, hZ x (mem_filter.1 hx).2⟩)
  have := ct_one h3 N ((ct_pos N).1 (by omega : 0 < ct N (N.π s) t)) h4
  omega

/-- incidences of the points of the special part outside `Z` with the three-part triples of `B` -/
noncomputable def cJ (s : V) (Z : Finset V) (B : Finset N.P) : ℕ :=
  ∑ t, if In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z then 1 else 0

include h3 hZ in
lemma cutT {B S O : Finset N.P} (hSO : insert (N.π s) (S ∪ O) = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ S) ∧
      ((∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ S) ∧ x ∉ Z) ∨ t ∈ twoZ τ Z)).card ≤
      cC N B S + cJ N s Z B + ∑ Y ∈ O, cT N B Y := by
  have h1 : ∑ Y ∈ O, cT N B Y = ∑ t, ∑ Y ∈ O, if In3 N B t then ct N Y t else 0 := sum_comm
  rw [h1, cC, cJ, ← sum_add_distrib, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ S) ∧
      ((∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ S) ∧ x ∉ Z) ∨ t ∈ twoZ τ Z)
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, h⟩ := h
  simp only [mem_filter, mem_univ, true_and] at hxS h
  by_cases h2 : In3 N B t
  · obtain ⟨y, hy, hyS, hys⟩ := h.resolve_right fun h' => im_twoZ h3 N hZ h' h2.1
    have hyB := h2.2 ((mem_im N).2 ⟨y, hy, rfl⟩)
    rw [← hSO, mem_insert, mem_union] at hyB
    rcases hyB with h4 | h4 | h4
    · have : In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z := ⟨h2, y, hy, h4, hys⟩
      rw [ite_eq_left this]; omega
    · exact absurd h4 hyS
    · have := one_le_sum N hy h4
      simp only [ite_eq_left h2]; omega
  · have := one_le_sum N hx hxS
    simp only [ite_eq_right h2]; omega

include h3 hZ in
lemma cutTY {B S : Finset N.P} {Y : N.P} (hYs : Y ≠ N.π s) (hS : N.π s ∉ S) (hSO : insert (N.π s) (S ∪ {Y}) = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Y S) ∧
      ((∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ insert Y S) ∧ x ∉ Z) ∨ t ∈ twoZ τ Z)).card ≤
      cC N B S + cJ N s Z B + (cQ N Y + cL N Y + ∑ C ∈ (big N).erase B, cT N C Y) := by
  have h1 : ∑ C ∈ (big N).erase B, cT N C Y =
      ∑ t, ∑ C ∈ (big N).erase B, if In3 N C t then ct N Y t else 0 := sum_comm
  rw [h1, cC, cJ, cQ, cL, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Y S) ∧
      ((∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ insert Y S) ∧ x ∉ Z) ∨ t ∈ twoZ τ Z)
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, h⟩ := h
  -- a point of the triple outside `Y` and `S`
  have hy' : ∃ y ∈ τ t, N.π y ≠ Y ∧ N.π y ∉ S ∧ (In3 N B t → y ∉ Z) := by
    rcases h with ⟨y, hy, h1, h2⟩ | h'
    · simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at h1
      exact ⟨y, hy, h1.1, h1.2, fun _ => h2⟩
    · obtain ⟨y, hy⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) (mem_filter.1 h').2)
      obtain ⟨hy, hyZ⟩ := mem_filter.1 hy
      exact ⟨y, hy, by rw [hZ y hyZ]; exact hYs.symm, by rw [hZ y hyZ]; exact hS,
        fun h => absurd h.1 (im_twoZ h3 N hZ h')⟩
  obtain ⟨y, hy, hyY, hyS, hys⟩ := hy'
  simp only [mem_filter, mem_univ, true_and, mem_insert] at hxS
  have hxi := (mem_im N).2 ⟨x, hx, rfl⟩
  have hyi := (mem_im N).2 ⟨y, hy, rfl⟩
  by_cases h2 : In3 N B t
  · have hyB := h2.2 hyi
    rw [← hSO, mem_insert, mem_union, mem_singleton] at hyB
    have h4 : N.π y = N.π s := hyB.resolve_right fun h => h.elim hyS hyY
    have : In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z := ⟨h2, y, hy, h4, hys h2⟩
    rw [ite_eq_left this]; omega
  · rcases hxS with hxY | hxS
    swap
    · have := one_le_sum N hx hxS
      simp only [ite_eq_right h2]; omega
    have hYi : Y ∈ im N t := hxY ▸ hxi
    have h5 := (ct_pos N).2 hYi
    have h6 := ct_add h3 N hYi
    have h7 : 1 < (im N t).card :=
      one_lt_card.2 ⟨_, hxi, _, hyi, by rw [hxY]; exact Ne.symm hyY⟩
    by_cases h8 : (im N t).card = 3
    · obtain ⟨C, hC, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
      have hCB : C ≠ B := fun h => h2 ⟨h8, h ▸ hs⟩
      have hC' : C ∈ (big N).erase B :=
        mem_erase.2 ⟨hCB, mem_filter.2 ⟨hC, h8 ▸ card_le_card hs⟩⟩
      have h9 : ct N Y t ≤ ∑ C ∈ (big N).erase B, if In3 N C t then ct N Y t else 0 := by
        have := single_le_sum (f := fun C => if In3 N C t then ct N Y t else 0)
          (fun _ _ => Nat.zero_le _) hC'
        rwa [ite_eq_left (show In3 N C t from ⟨h8, hs⟩)] at this
      omega
    · have h9 : (im N t).card = 2 := by omega
      rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2) with h | h
      · simp only [h, h9]; simp; omega
      · simp only [h, h9]; simp; omega

include h3 hZ in
/-- The special part. -/
lemma starT : cQ N (N.π s) + ∑ B ∈ big N, cJ N s Z B ≤
    ∑ x ∈ (univ.filter fun x => N.π x = N.π s) \ Z, (univ.filter fun t => x ∈ τ t).card + (exZ τ Z).card := by
  have h1 : ∑ B ∈ big N, cJ N s Z B = ∑ t, ∑ B ∈ big N,
      if In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z then 1 else 0 := sum_comm
  have h2 : ∑ x ∈ (univ.filter fun x => N.π x = N.π s) \ Z,
      (univ.filter fun t => x ∈ τ t).card = ∑ t, ((τ t).filter fun x =>
        N.π x = N.π s ∧ x ∉ Z).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext x; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto
  rw [h1, h2, cQ, exZ, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : ∃ B ∈ big N, In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z
  · obtain ⟨B, hB, h4, x, hx, h5, h6⟩ := h
    have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z then 1 else 0) ≤ 1 := by
      rw [sum_eq_single_of_mem B hB]
      · split_ifs <;> omega
      intro C hC hne
      rw [ite_eq_right]
      rintro ⟨hC', -⟩
      have h8 := N.inter C (mem_filter.1 hC).1 B (mem_filter.1 hB).1 hne
      have h9 := card_le_card (subset_inter hC'.2 h4.2)
      have := h4.1
      omega
    have h8 : ct N (N.π s) t ≠ 2 := by
      intro h9
      have := ct_two h3 N h9
      have := h4.1
      omega
    have h9 : 0 < ((τ t).filter fun x => N.π x = N.π s ∧ x ∉ Z).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, h5, h6⟩⟩
    rw [ite_eq_right h8]; omega
  · have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ∉ Z then 1 else 0) = 0 :=
      sum_eq_zero fun C hC => ite_eq_right fun h' => h ⟨C, hC, h'⟩
    rw [h7, add_zero]
    split_ifs with h8 h9
    · omega
    · by_contra h10
      have h11 : ((τ t).filter fun x => N.π x = N.π s ∧ x ∉ Z).card = 0 := by omega
      have h12 : (τ t).filter (fun x => N.π x = N.π s) ⊆ (τ t).filter fun x => x ∈ Z := by
        intro x hx
        obtain ⟨hx, hxs⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨hx, ?_⟩
        by_contra hxZ
        have : x ∈ (τ t).filter fun x => N.π x = N.π s ∧ x ∉ Z := mem_filter.2 ⟨hx, hxs, hxZ⟩
        rw [card_eq_zero.1 h11] at this
        exact notMem_empty _ this
      have h13 := card_le_card h12
      have h14 : ((τ t).filter fun x => x ∈ Z).card ≤ ct N (N.π s) t :=
        card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, hZ x (mem_filter.1 hx).2⟩
      change ct N (N.π s) t ≤ _ at h13
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _

end

variable (H : SysT τ s m d Z c) (N : Normal τ e o)

/-- A nonempty union of components inside the parts of `B` other than the special one. -/
def ExcT (s : V) (Z : Finset V) (c : V → V) (B : Finset N.P) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ (∀ x ∈ A, N.π x ∈ B.erase (N.π s)) ∧
    ∀ x ∈ A, ∀ y, y ∉ Z → c x = c y → y ∈ A

include H

lemma SysT.even_of_closed {A : Finset V} (hs : ∀ z ∈ Z, z ∉ A) (h : ∀ x ∈ A, ∀ y, y ∉ Z → c x = c y → y ∈ A) :
    Even A.card := by
  rw [card_eq_sum_card_image c A]
  refine even_sum _ fun i hi => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  convert H.comp_even (c x) using 2
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hy, h1⟩; exact ⟨fun h' => hs y h' hy, h1⟩
  · rintro ⟨hy, h1⟩; exact ⟨h x hx y hy h1.symm, h1⟩

variable (hZ : ∀ z ∈ Z, N.π z = N.π s)
include hZ

/-- **Blocks with the special part.** -/
lemma payT {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∈ B) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y)) :
    -(cJ N s Z B : ℚ) ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y ∨
    (-(cJ N s Z B : ℚ) - 2 * m / d ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y ∧
      ExcT N s Z c B) := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO', hdis, hS, hO⟩ := split_parts H.toSysC N (B.erase (N.π s))
  have hSO : insert (N.π s) (S ∪ O) = B := by rw [hSO', insert_erase hs]
  have hSE : S ⊆ B.erase (N.π s) := hSO' ▸ subset_union_left
  have hOE : O ⊆ B.erase (N.π s) := hSO' ▸ subset_union_right
  have hSB : S ⊆ B := hSE.trans (erase_subset _ _)
  have hOB : O ⊆ B := hOE.trans (erase_subset _ _)
  have hneS : ∀ Y ∈ S, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hSE hY)
  have hneO : ∀ Y ∈ O, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hOE hY)
  have hcr := credit H.toSysC N hSB (fun Y hY => ⟨hneS Y hY, hS Y hY⟩) x hx
  have hcard : S.card + O.card + 1 = B.card := by
    rw [← card_union_of_disjoint hdis, hSO', card_erase_add_one hs]
  have hsum : ∑ Y ∈ B.erase (N.π s), x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
    rw [← hSO', sum_union hdis]
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have hd : (0 : ℚ) < d := by have := H.six; exact_mod_cast (by omega : 0 < d)
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hC0 := p0 (cC N B S)
  have hS0 := p0 (cJ N s Z B)
  have hcardQ : (S.card : ℚ) + O.card + 1 = B.card := by exact_mod_cast hcard
  have hge : -(m : ℚ) / 3 * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Y hY =>
      share_ge H.toSysC N (hneO Y hY) (hO Y hY) (hx Y (hOB hY) (hneO Y hY))
  have hsS : ∀ R : Finset N.P, R ⊆ B.erase (N.π s) → ∀ z ∈ Z, z ∉ univ.filter fun x => N.π x ∈ R :=
    fun R hR z hz h => (ne_of_mem_erase (hR (mem_filter.1 h).2)) (hZ z hz)
  rw [hsum, hcr]
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  rcases hwt with ⟨h, -⟩ | ⟨h, hev⟩
  · left
    have h' : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h
    have e : (m : ℚ) * wt B.card = m * S.card + m * O.card := by
      rw [show (wt B.card : ℚ) = S.card + O.card by linarith]; ring
    have := p0 O.card
    nlinarith
  have h' : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h
  have e : (m : ℚ) * wt B.card = m * S.card + m * O.card - m := by
    rw [show (wt B.card : ℚ) = S.card + O.card - 1 by linarith]; ring
  -- a cut condition or a union of components
  have hcut : ∀ R : Finset N.P, R ⊆ B.erase (N.π s) → R.Nonempty →
      (m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ R) ∧
        ((∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ R) ∧ x ∉ Z) ∨ t ∈ twoZ τ Z)).card) ∨
      (ExcT N s Z c B ∧ Even (univ.filter fun x => N.π x ∈ R).card) := by
    intro R hR hne
    by_cases h1 : ∃ x ∈ univ.filter (fun x => N.π x ∈ R), ∃ y ∉ univ.filter (fun x => N.π x ∈ R),
        y ∉ Z ∧ c x = c y
    · exact Or.inl (H.cut' _ (hsS R hR) h1)
    · push Not at h1
      have h2 : ∀ x ∈ univ.filter (fun x => N.π x ∈ R), ∀ y, y ∉ Z → c x = c y →
          y ∈ univ.filter (fun x => N.π x ∈ R) := fun x hx y hy hc => by
        by_contra hn; exact h1 x hx y hn hy hc
      refine Or.inr ⟨⟨_, ?_, fun x hx => hR (mem_filter.1 hx).2, h2⟩,
        H.even_of_closed (hsS R hR) h2⟩
      obtain ⟨Y, hY⟩ := hne
      obtain ⟨x, hx⟩ := N.surj Y
      exact ⟨x, by simp [hx, hY]⟩
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ 2 ≤ O.card) with hj | hj | hj
  · left
    rw [card_eq_zero] at hj
    subst hj
    simp only [card_empty, Nat.cast_zero, add_zero, mul_zero, sum_empty] at *
    rcases hcut S hSE (card_pos.1 (by omega)) with h1 | ⟨-, h1⟩
    · have := h1.trans (cutT H.card3 N hZ (O := ∅) (by simpa using hSO))
      rw [sum_empty, add_zero] at this
      have : (m : ℚ) ≤ cC N B S + cJ N s Z B := by exact_mod_cast this
      linarith
    · exfalso
      have h2 : (univ.filter fun x => N.π x ∈ S).card = S.card := by
        rw [card_fib, card_eq_sum_ones]; exact sum_congr rfl fun Y hY => hS Y hY
      rw [h2, Nat.even_iff] at h1
      omega
  · obtain ⟨Y, rfl⟩ := card_eq_one.1 hj
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hYs := hneO Y hYO
    have hf := hx Y (hOB hYO) hYs
    have hk := hO Y hYO
    simp only [sum_singleton, card_singleton, Nat.cast_one, mul_one] at *
    have hT0 := p0 (cT N B Y)
    rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
    swap
    · left; have := (hf.three hk).1; linarith
    swap
    · left; have := hf.four hk; linarith
    have hf := hf.two hk
    have hq := q_two H.toSysC N hYs hk
    have hq' : (d : ℚ) * cQ N Y ≤ 2 * m := by exact_mod_cast hq.1
    have hq3 : (3 : ℚ) * cQ N Y ≤ m := by exact_mod_cast three_mu H.toSysC hq.1
    have hexc : ExcT N s Z c B → -(cJ N s Z B : ℚ) - 2 * m / d ≤
        m * wt B.card + (cC N B S - m * S.card + x Y) := fun _ => by
      have : (cQ N Y : ℚ) ≤ 2 * m / d := by rw [le_div_iff₀ hd]; linarith
      linarith [hf.1]
    rcases hcut S hSE (card_pos.1 (by omega)) with h1 | ⟨h1, -⟩
    swap
    · exact Or.inr ⟨hexc h1, h1⟩
    rcases hcut (insert Y S) (insert_subset (hOE hYO) hSE) (insert_nonempty _ _) with h2 | ⟨h2, -⟩
    swap
    · exact Or.inr ⟨hexc h2, h2⟩
    left
    have k1 := h1.trans (cutT H.card3 N hZ hSO)
    have k2 := h2.trans (cutTY H.card3 N hZ hYs (fun h => hneS _ h rfl) hSO)
    rw [sum_singleton] at k1
    have k3 := split_deg H.card3 N Y
    rw [deg_part H.toSysC N hYs, hk, hq.2, ← add_sum_erase (big N) (fun B => cT N B Y) hB] at k3
    have k1' : (m : ℚ) ≤ cC N B S + cJ N s Z B + cT N B Y := by exact_mod_cast k1
    have k2' : (m : ℚ) ≤ cC N B S + cJ N s Z B +
        (cQ N Y + cL N Y + ∑ C ∈ (big N).erase B, (cT N C Y : ℚ)) := by exact_mod_cast k2
    have k3' : (m : ℚ) * 2 = 2 * cQ N Y + 3 * 0 + cL N Y +
        (cT N B Y + ∑ C ∈ (big N).erase B, (cT N C Y : ℚ)) := by exact_mod_cast k3
    have := p0 (cQ N Y)
    rcases hf.2 with h3 | h3 <;> linarith
  · left
    have : (2 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith

/-- There is no normal form in which `Z` lies in one part. -/
lemma SysT.no_normal (hcount : Fintype.card V + 4 + ∑ B ∈ N.𝓑, wt B.card ≤ 2 * Fintype.card N.P + Z.card) : False := by
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have hd : (0 : ℚ) < d := by have := H.six; exact_mod_cast (by omega : 0 < d)
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  -- the shares
  have hsh : ∀ Y : N.P, ∃ x : Finset N.P → ℚ, Y ≠ N.π s →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ fY N m Y ∧
      ∀ B ∈ big N, Y ∈ B → ShFact N m B Y (x B) := by
    intro Y
    by_cases hY : Y = N.π s
    · exact ⟨fun _ => 0, fun h => absurd hY h⟩
    · obtain ⟨x, hx⟩ := exists_share H.toSysC N hY; exact ⟨x, fun _ => hx⟩
  choose x hx using hsh
  -- the sum of all values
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
  have h2 : (Fintype.card V : ℚ) + 4 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P + Z.card := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (by omega : Fintype.card V + 4 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P + Z.card)
  -- the special part
  have h3 : (m : ℚ) * (Z.card - 2) - (exZ τ Z).card + ∑ B ∈ big N, (cJ N s Z B : ℚ) ≤ fY N m (N.π s) := by
    have e1 := starT H.card3 N hZ
    have hsub : Z ⊆ univ.filter fun x => N.π x = N.π s := fun z hz => mem_filter.2 ⟨mem_univ _, hZ z hz⟩
    rw [sum_congr rfl (g := fun _ => m) (fun x _ => H.deg' x), sum_const, smul_eq_mul, card_sdiff_of_subset hsub] at e1
    have e2 : (((univ.filter fun x => N.π x = N.π s).card - Z.card : ℕ) : ℚ) = sz N (N.π s) - Z.card := by
      rw [Nat.cast_sub (card_le_card hsub)]; rfl
    have e3 : (cQ N (N.π s) : ℚ) + ∑ B ∈ big N, (cJ N s Z B : ℚ) ≤ (sz N (N.π s) - Z.card) * m + (exZ τ Z).card := by
      rw [← e2]; exact_mod_cast e1
    have := p0 (cL N (N.π s))
    rw [fY]; linarith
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
  -- the blocks
  let E := (big N).filter fun B => N.π s ∈ B ∧ ExcT N s Z c B
  have h5 : ∀ B ∈ big N, -(cJ N s Z B : ℚ) - (if B ∈ E then 2 * (m : ℚ) / d else 0) ≤
      m * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y B := by
    intro B hB
    have h0 := p0 (cJ N s Z B)
    have h0' : (0 : ℚ) ≤ if B ∈ E then 2 * (m : ℚ) / d else 0 := by split_ifs <;> positivity
    have hf : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y B) := fun Y hY hne => (hx Y hne).2 B hB hY
    by_cases hs : N.π s ∈ B
    · rcases payT H N hZ hB hs (fun Y => x Y B) hf with h | ⟨h, he⟩
      · linarith
      · have : B ∈ E := mem_filter.2 ⟨hB, hs, he⟩
        rw [ite_eq_left this]; exact h
    · have := pay₁ H.toSysC N hZ hB hs (fun Y => x Y B) hf
      rw [erase_eq_of_notMem hs]; linarith
  have h6 := sum_le_sum h5
  rw [sum_sub_distrib, sum_neg_distrib, sum_add_distrib, ← mul_sum] at h6
  have h7 : ∑ B ∈ big N, (if B ∈ E then 2 * (m : ℚ) / d else 0) = E.card * (2 * m / d) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    exact filter_mem_eq_inter.trans (inter_eq_right.2 (filter_subset _ _))
  -- few exceptional blocks
  have h8 : E.card ≤ ((univ.filter fun x => x ∉ Z).image c).card := by
    have hE : ∀ B ∈ E, ∃ A : Finset V, A.Nonempty ∧ (∀ x ∈ A, N.π x ∈ B.erase (N.π s)) ∧
      ∀ x ∈ A, ∀ y, y ∉ Z → c x = c y → y ∈ A := fun B hB => (mem_filter.1 hB).2.2
    choose! A hA1 hA2 hA3 using hE
    have : Nonempty V := ⟨s⟩
    choose! p hp using hA1
    refine card_le_card_of_injOn (fun B => c (p B)) ?_ ?_
    · intro B hB
      refine mem_coe.2 (mem_image.2 ⟨p B, mem_filter.2 ⟨mem_univ _, fun h => ?_⟩, rfl⟩)
      have := hA2 B hB _ (hp B hB)
      rw [hZ _ h] at this
      exact ne_of_mem_erase this rfl
    · intro B hB C hC h
      by_contra hne
      have hB := mem_coe.1 hB
      have hC := mem_coe.1 hC
      have h1 := hA2 C hC _ (hp C hC)
      have h2 : p C ∈ A B := hA3 B hB _ (hp B hB) _
        (fun h => by rw [hZ _ h] at h1; exact ne_of_mem_erase h1 rfl) h
      have h3 := hA2 B hB _ h2
      have h4 := N.inter B (mem_filter.1 (mem_filter.1 hB).1).1 C
        (mem_filter.1 (mem_filter.1 hC).1).1 hne
      have h5 : 1 < (B ∩ C).card := one_lt_card.2 ⟨N.π s,
        mem_inter.2 ⟨(mem_filter.1 hB).2.1, (mem_filter.1 hC).2.1⟩, N.π (p C),
        mem_inter.2 ⟨mem_of_mem_erase h3, mem_of_mem_erase h1⟩, (ne_of_mem_erase h1).symm⟩
      omega
  have h9 : ((exZ τ Z).card : ℚ) + E.card * (2 * m / d) < 2 * m := by
    have hf : (d : ℚ) * (exZ τ Z).card + 2 * m * ((univ.filter fun x => x ∉ Z).image c).card < 2 * m * d := by
      exact_mod_cast H.few
    have : (E.card : ℚ) ≤ ((univ.filter fun x => x ∉ Z).image c).card := by exact_mod_cast h8
    have h12 : (exZ τ Z).card + (E.card : ℚ) * (2 * m / d) = (d * (exZ τ Z).card + E.card * (2 * m)) / d := by field_simp
    rw [h12, div_lt_iff₀ hd]
    nlinarith
  have h10 := add_sum_erase univ (fun Y => fY N m Y) (mem_univ (N.π s))
  rw [h7] at h6
  nlinarith

omit H hZ

set_option maxHeartbeats 800000 in
/-- **A forest around a loop with a few triples that have two points in it.** `Z` is an even set of points. For every set `B`
of points outside `Z`, not empty and not everything, at least `m = |bc|` triples meet `B` and either have another point outside
`B` and `Z` or have two points in `Z`. At most 12 triples (for `m = 14`) have exactly two points in `Z`. (A triple is counted six times.) -/
theorem forest_of_cuts {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} (H : Pts a b c D)
    (hd : 6 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D))) {Z : Finset (G ⧸ D)} (hZe : Even Z.card) (hZ3 : 3 ≤ Z.card)
    (hfew : (nbrs a D).ncard * (exZ (tri a b D) Z).card + 2 * (3 * Nat.card D) < 2 * (3 * Nat.card D) * (nbrs a D).ncard)
    (h2 : ∀ B : Finset (G ⧸ D), (∀ z ∈ Z, z ∉ B) → B.Nonempty → (∃ p, p ∉ B ∧ p ∉ Z) →
      3 * Nat.card D ≤ (univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧
        ((∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z) ∨ g ∈ twoZ (tri a b D) Z)).card) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  refine (Order4.forest_or_part H hv hZe hs).resolve_right fun ⟨N, hN⟩ => ?_
  have S : SysT (tri a b D) s (3 * Nat.card D) (nbrs a D).ncard Z (fun _ => s) :=
    { card3 := H.tri_card
      mpos := by have : 0 < Nat.card D := Nat.card_pos; omega
      six := hd
      deg := fun x _ => by convert H.deg_eq x
      codeg := fun x y _ _ h => by
        have := H.codeg_le x y h
        unfold Pts.cod at this
        convert this
      cut := fun A hA h3 => by
        have h4 : Z ⊆ Aᶜ := fun z hz => mem_compl.2 (hA z hz)
        have h6 := H.cut_bound hd A h3 (hZ3.trans (card_le_card h4))
        unfold Pts.cr at h6
        convert h6
      mem := hs
      deg' := fun x => by convert H.deg_eq x
      cut' := fun A hA ⟨x, hx, y, hy, hyZ, _⟩ => by convert h2 A hA ⟨x, hx⟩ ⟨y, hy, hyZ⟩
      comp_even := fun i => by
        by_cases hi : s = i
        · have h3 : Even Zᶜ.card := by
            rw [card_compl, ← Nat.card_eq_fintype_card]
            exact (Nat.even_sub ((card_le_univ Z).trans (Nat.card_eq_fintype_card (α := G ⧸ D)).ge)).2 (iff_of_true hv hZe)
          convert h3 using 2; ext x; simp [hi]
        · refine (congrArg Even (card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => hi (mf.1 hx).2.2))).mpr Even.zero
      few := by
        refine lt_of_le_of_lt ?_ hfew
        have h3 : ((univ.filter fun x => x ∉ Z).image fun _ : G ⧸ D => s).card ≤ 1 :=
          (card_le_card (image_subset_iff.2 fun _ _ => mem_singleton_self s)).trans (card_singleton s).le
        have h4 := Nat.mul_le_mul_left (2 * (3 * Nat.card D)) h3
        rw [mul_one] at h4
        exact Nat.add_le_add_left (by convert h4) _ }
  exact S.no_normal N hN N.count

end HardCase
