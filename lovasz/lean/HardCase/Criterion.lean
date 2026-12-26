import HardCase.Account
import Graphic.Main

/-! Theorem L⁺ of `lovasz/LOOP.md` for an abstract system of triples: the blocks are paid. -/

namespace HardCase

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m d : ℕ} {c : V → V}
  {Z : Finset V} {e o : ℕ}

section Common
variable (H : SysC τ s m d Z) (N : Normal τ e o)

/-- `f(Y) = m(k-2) + l - q` -/
noncomputable def fY (m : ℕ) (Y : N.P) : ℚ :=
  m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y

/-- What a part of size `k` gives to a block: `x`. -/
structure ShFact (m : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → x = -(cT N B Y : ℚ)
  two : sz N Y = 2 → -(cQ N Y : ℚ) ≤ x ∧
    (-(cQ N Y : ℚ) / 2 ≤ x ∨ 2 * (m : ℚ) - 3 * cQ N Y - cT N B Y ≤ x)
  three : sz N Y = 3 → 0 ≤ x ∧ (m < cT N B Y → ((m : ℚ) - cQ N Y) / 2 ≤ x)
  four : 4 ≤ sz N Y → (cT N B Y : ℚ) / 2 ≤ x

include H

lemma deg_part {Y : N.P} (hY : Y ≠ N.π s) : ∑ t, ct N Y t = m * sz N Y := by
  rw [← sum_deg N Y, sum_congr rfl (g := fun _ => m), sum_const, smul_eq_mul, mul_comm]; rfl
  intro x hx
  exact H.deg _ fun h => hY (by rw [← (mem_filter.1 hx).2, h])

lemma ct_le_sz (Y : N.P) (t : T) : ct N Y t ≤ sz N Y :=
  card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩

/-- A pair of points in two triples. -/
lemma q_two {Y : N.P} (hY : Y ≠ N.π s) (h : sz N Y = 2) : d * cQ N Y ≤ 2 * m ∧ cE N Y = 0 := by
  constructor
  · obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 h
    have hx : x ∈ univ.filter fun x => N.π x = Y := by rw [he]; simp
    have hy : y ∈ univ.filter fun x => N.π x = Y := by rw [he]; simp
    have hxs : x ≠ s := fun h' => hY (by rw [← (mem_filter.1 hx).2, h'])
    have hys : y ≠ s := fun h' => hY (by rw [← (mem_filter.1 hy).2, h'])
    refine le_trans (Nat.mul_le_mul_left d ?_) (H.codeg x y hxs hys hxy)
    rw [cQ, ← card_filter]
    refine card_le_card fun t ht => ?_
    have h1 : ct N Y t = 2 := (mem_filter.1 ht).2
    have h2 : (τ t).filter (fun x => N.π x = Y) = univ.filter fun x => N.π x = Y :=
      eq_of_subset_of_card_le (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
        (by change sz N Y ≤ ct N Y t; omega)
    rw [← h2] at hx hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).1, (mem_filter.1 hy).1⟩
  · exact sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz H N Y t; omega)

lemma three_mu {x : ℕ} (h : d * x ≤ 2 * m) : 3 * x ≤ m := by
  have := Nat.mul_le_mul_right x H.six
  omega

lemma q_three {Y : N.P} (hY : Y ≠ N.π s) (h : sz N Y = 3) : cQ N Y ≤ m := by
  obtain ⟨x, y, z, hxy, hxz, hyz, he⟩ := card_eq_three.1 h
  have mem : ∀ u ∈ ({x, y, z} : Finset V), u ≠ s := fun u hu h' => hY (by
    rw [← he, mem_filter] at hu; rw [← hu.2, h'])
  have hx := mem x (by simp)
  have hy := mem y (by simp)
  have hz := mem z (by simp)
  have h1 := three_mu H (H.codeg x y hx hy hxy)
  have h2 := three_mu H (H.codeg x z hx hz hxz)
  have h3 := three_mu H (H.codeg y z hy hz hyz)
  have h4 : cQ N Y ≤ (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card +
      (univ.filter fun t => x ∈ τ t ∧ z ∈ τ t).card +
      (univ.filter fun t => y ∈ τ t ∧ z ∈ τ t).card := by
    rw [cQ, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h5 : ct N Y t = 2
    swap
    · rw [ite_eq_right h5]; exact Nat.zero_le _
    obtain ⟨u, v, huv, hf⟩ := card_eq_two.1 h5
    have hu : u ∈ (τ t).filter fun x => N.π x = Y := by rw [hf]; simp
    have hv : v ∈ (τ t).filter fun x => N.π x = Y := by rw [hf]; simp
    rw [mem_filter] at hu hv
    have hu' : u ∈ ({x, y, z} : Finset V) := by rw [← he]; simp [hu.2]
    have hv' : v ∈ ({x, y, z} : Finset V) := by rw [← he]; simp [hv.2]
    simp only [mem_insert, mem_singleton] at hu' hv'
    have hu1 := hu.1
    have hv1 := hv.1
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl huv
        | (simp only [hu1, hv1, h5, and_self, ite_true]; omega)
  omega

/-- Every part other than the special one pays the blocks that contain it. -/
lemma exists_share {Y : N.P} (hY : Y ≠ N.π s) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ fY N m Y ∧
    ∀ B ∈ big N, Y ∈ B → ShFact N m B Y (x B) := by
  have hd := split_deg H.card3 N Y
  rw [deg_part H N hY] at hd
  have hT : ∑ B ∈ big N, cT N B Y = ∑ B ∈ (big N).filter (fun B => Y ∈ B), cT N B Y := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    by_cases h : Y ∈ B
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      refine sum_eq_zero fun t _ => ?_
      split_ifs with h'
      · exact ct_zero N fun hY => h (h'.2 hY)
      · rfl
  rw [hT] at hd
  set 𝓢 := (big N).filter (fun B => Y ∈ B) with h𝓢
  have hdq : (m : ℚ) * sz N Y = 2 * cQ N Y + 3 * cE N Y + cL N Y + ∑ B ∈ 𝓢, (cT N B Y : ℚ) := by
    exact_mod_cast hd
  have hL : (0 : ℚ) ≤ cL N Y := by positivity
  have hE : (0 : ℚ) ≤ cE N Y := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y := by positivity
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have h0 := sz_pos N Y
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h | h
  · refine ⟨fun B => -(cT N B Y : ℚ), ?_, fun B _ _ => ⟨fun _ => rfl, by omega, by omega, by omega⟩⟩
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz H N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz H N Y t; omega)
    rw [sum_neg_distrib, fY]
    rw [h, hq, he] at hdq
    rw [h, hq]
    push_cast at hdq ⊢
    linarith
  · obtain ⟨-, he⟩ := q_two H N hY h
    rw [h, he] at hdq
    push_cast at hdq
    have hf : fY N m Y = cL N Y - cQ N Y := by rw [fY, h]; push_cast; ring
    by_cases hneg : 0 ≤ fY N m Y
    · refine ⟨fun _ => 0, by simpa using hneg, fun B _ _ => ⟨by omega, fun _ => ⟨by linarith,
        Or.inl (by linarith)⟩, by omega, by omega⟩⟩
    push Not at hneg
    have hne : 𝓢.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      rw [hn, sum_empty] at hdq
      have hq3 : (3 : ℚ) * cQ N Y ≤ m := by exact_mod_cast three_mu H (q_two H N hY h).1
      linarith
    have hpos : (0 : ℚ) < 𝓢.card := by exact_mod_cast card_pos.2 hne
    refine ⟨fun _ => fY N m Y / 𝓢.card, ?_, fun B hB hYB => ⟨by omega, fun _ => ?_, by omega,
      by omega⟩⟩
    · rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
    have h1 : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 hne
    have h2 : fY N m Y ≤ fY N m Y / 𝓢.card := by
      rw [le_div_iff₀ hpos]; nlinarith
    refine ⟨by linarith, ?_⟩
    by_cases h3 : 𝓢.card = 1
    · right
      obtain ⟨C, hC⟩ := card_eq_one.1 h3
      have hBC : B = C := by
        have : B ∈ 𝓢 := mem_filter.2 ⟨hB, hYB⟩
        rw [hC, mem_singleton] at this; exact this
      rw [hC, sum_singleton, ← hBC] at hdq
      rw [h3, hf]
      push_cast
      linarith
    · left
      have h4 : (2 : ℚ) ≤ 𝓢.card := by
        have := card_pos.2 hne
        exact_mod_cast (by omega : 2 ≤ 𝓢.card)
      rw [le_div_iff₀ hpos]
      nlinarith
  · have hq := q_three H N hY h
    have hq' : (cQ N Y : ℚ) ≤ m := by exact_mod_cast hq
    rw [h] at hdq
    push_cast at hdq
    have hf : fY N m Y = m + cL N Y - cQ N Y := by rw [fY, h]; push_cast; ring
    have hf0 : 0 ≤ fY N m Y := by rw [hf]; linarith
    refine ⟨fun B => if m < cT N B Y then fY N m Y / 2 else 0, ?_, fun B _ _ =>
      ⟨by omega, by omega, fun _ => ?_, by omega⟩⟩
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h1 : (𝓢.filter fun B => m < cT N B Y).card ≤ 2 := by
        by_contra hn
        push Not at hn
        have h2 : (𝓢.filter fun B => m < cT N B Y).card * (m + 1) ≤ ∑ B ∈ 𝓢, cT N B Y := by
          calc _ = ∑ _B ∈ 𝓢.filter fun B => m < cT N B Y, (m + 1) := by
                rw [sum_const, smul_eq_mul]
            _ ≤ ∑ B ∈ 𝓢.filter fun B => m < cT N B Y, cT N B Y :=
                sum_le_sum fun B hB => (mem_filter.1 hB).2
            _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
        have h3 := Nat.mul_le_mul_right (m + 1) hn
        rw [h] at hd
        omega
      have h1' : ((𝓢.filter fun B => m < cT N B Y).card : ℚ) ≤ 2 := by exact_mod_cast h1
      nlinarith
    · beta_reduce
      split_ifs with h1
      · exact ⟨by linarith, fun _ => by rw [hf]; linarith⟩
      · exact ⟨le_rfl, fun h' => absurd h' h1⟩
  · refine ⟨fun B => (cT N B Y : ℚ) / 2, ?_, fun B _ _ => ⟨by omega, by omega, by omega,
      fun _ => le_rfl⟩⟩
    rw [← sum_div, fY]
    have h4 : (4 : ℚ) ≤ sz N Y := by exact_mod_cast h
    nlinarith

/-- The credit of a block in terms of its singles and other parts. -/
lemma credit {B S : Finset N.P} (hSB : S ⊆ B)
    (hS : ∀ Y ∈ S, Y ≠ N.π s ∧ sz N Y = 1) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y)) :
    ∑ Y ∈ S, x Y = cC N B S - m * S.card := by
  have h1 : ∑ Y ∈ S, x Y = ∑ Y ∈ S, -(cT N B Y : ℚ) := sum_congr rfl fun Y hY =>
    (hx Y (hSB hY) (hS Y hY).1).one (hS Y hY).2
  have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = m * S.card := by
    have h3 : ∑ Y ∈ S, ∑ t, ct N Y t = m * S.card := by
      rw [sum_congr rfl fun Y hY => (deg_part H N (hS Y hY).1).trans (by rw [(hS Y hY).2, mul_one]),
        sum_const, smul_eq_mul, mul_comm]
    rw [← h3]
    simp only [cC, cT]
    rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [sum_const_zero, add_zero]
  rw [h1, sum_neg_distrib]
  have : (cC N B S : ℚ) + ∑ Y ∈ S, (cT N B Y : ℚ) = m * S.card := by exact_mod_cast h2
  linarith

omit H in
lemma card_fib (S : Finset N.P) : (univ.filter fun x => N.π x ∈ S).card = ∑ Y ∈ S, sz N Y := by
  rw [card_eq_sum_card_fiberwise (f := N.π) (t := S) (fun x hx => by simpa using hx)]
  refine sum_congr rfl fun Y hY => ?_
  rw [sz]; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl; exact hY

omit H in
lemma le_card_fib (S : Finset N.P) : S.card ≤ (univ.filter fun x => N.π x ∈ S).card := by
  rw [card_fib, card_eq_sum_ones]; exact sum_le_sum fun Y _ => sz_pos N Y

/-- Splitting a set of parts into singles and others. -/
lemma split_parts (R : Finset N.P) : ∃ S O : Finset N.P, S ∪ O = R ∧ Disjoint S O ∧
    (∀ Y ∈ S, sz N Y = 1) ∧ ∀ Y ∈ O, 2 ≤ sz N Y := by
  refine ⟨R.filter fun Y => sz N Y = 1, R.filter fun Y => ¬ sz N Y = 1,
    filter_union_filter_not_eq _ _, disjoint_filter_filter_not _ _ _,
    fun Y hY => (mem_filter.1 hY).2, fun Y hY => ?_⟩
  have := (mem_filter.1 hY).2
  have := sz_pos N Y
  omega

/-- A share is at least `-m/3`. -/
lemma share_ge {B : Finset N.P} {Y : N.P} (hY : Y ≠ N.π s) (h2 : 2 ≤ sz N Y) {x : ℚ}
    (hx : ShFact N m B Y x) : -(m : ℚ) / 3 ≤ x := by
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h
  · have h3 : (3 : ℚ) * cQ N Y ≤ m := by exact_mod_cast three_mu H (q_two H N hY h).1
    have := (hx.two h).1
    linarith
  · have := (hx.three h).1; linarith
  · have := hx.four h
    have : (0 : ℚ) ≤ cT N B Y := by positivity
    linarith

/-- The number of common three-part triples, for a block with two singles and two other parts. -/
lemma two_singles {B : Finset N.P} {A₁ A₂ Y₁ Y₂ : N.P} (hA : A₁ ≠ A₂) (hY : Y₁ ≠ Y₂)
    (hB : ({A₁, A₂} : Finset N.P) ∪ {Y₁, Y₂} = B) (hdis : Disjoint ({A₁, A₂} : Finset N.P) {Y₁, Y₂})
    (hs₁ : A₁ ≠ N.π s) (hs₂ : A₂ ≠ N.π s) (h1 : sz N A₁ = 1) (h2 : sz N A₂ = 1) :
    2 * (cT N B A₁ + cT N B A₂) ≤ cT N B Y₁ + cT N B Y₂ + m := by
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  obtain ⟨y, hy⟩ := card_eq_one.1 h2
  have ex : ∀ u, N.π u = A₁ ↔ u = x := fun u => by
    have := Finset.ext_iff.1 hx u; simpa using this
  have ey : ∀ u, N.π u = A₂ ↔ u = y := fun u => by
    have := Finset.ext_iff.1 hy u; simpa using this
  have hxA := (ex x).2 rfl
  have hyA := (ey y).2 rfl
  have hco := three_mu H (H.codeg x y (fun h => hs₁ (by rw [← hxA, h]))
    (fun h => hs₂ (by rw [← hyA, h])) (fun h => hA (by rw [← hxA, ← hyA, h])))
  refine le_trans ?_ (Nat.add_le_add_left hco _)
  rw [cT, cT, cT, cT, card_filter, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t
  swap
  · simp [h]
  simp only [ite_eq_left h]
  have h3 := sum_ct H.card3 N t
  have h4 : ∑ Y ∈ im N t, ct N Y t = ∑ Y ∈ B, ct N Y t :=
    sum_subset h.2 fun Y _ hY => ct_zero N hY
  rw [h4, ← hB, sum_union hdis, sum_pair hA, sum_pair hY] at h3
  have h5 : ∀ Y, ct N Y t ≤ 1 := fun Y => by
    by_cases hY : Y ∈ im N t
    · exact (ct_one H.card3 N hY h.1).le
    · rw [ct_zero N hY]; exact Nat.zero_le _
  have a1 := h5 A₁
  have a2 := h5 A₂
  have a3 := h5 Y₁
  have a4 := h5 Y₂
  by_cases h6 : x ∈ τ t ∧ y ∈ τ t
  · rw [ite_eq_left h6]; omega
  · rw [ite_eq_right h6]
    have : ct N A₁ t = 0 ∨ ct N A₂ t = 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨u, hu, hu'⟩ := (mem_im N).1 ((ct_pos N).1 (Nat.pos_of_ne_zero hn.1))
      obtain ⟨v, hv, hv'⟩ := (mem_im N).1 ((ct_pos N).1 (Nat.pos_of_ne_zero hn.2))
      rw [ex] at hu'; rw [ey] at hv'
      exact h6 ⟨hu' ▸ hu, hv' ▸ hv⟩
    omega

/-- **Blocks without the special part are paid** (`PROOF.md`, section 7). -/
lemma pay₁ (hZ : ∀ z ∈ Z, N.π z = N.π s) {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∉ B)
    (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y)) :
    0 ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts H N B
  have hne : ∀ Y ∈ B, Y ≠ N.π s := fun Y hY h => hs (h ▸ hY)
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcr := credit H N hSB (fun Y hY => ⟨hne Y (hSB hY), hS Y hY⟩) x hx
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have hC0 : (0 : ℚ) ≤ cC N B S := by positivity
  have hcardQ : (S.card : ℚ) + O.card = B.card := by exact_mod_cast hcard
  have hsF : ∀ R : Finset N.P, R ⊆ B → ∀ z ∈ Z, z ∉ univ.filter fun x => N.π x ∈ R :=
    fun R hR z hz h => hs (hZ z hz ▸ hR (mem_filter.1 h).2)
  have hge : -(m : ℚ) / 3 * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Y hY =>
      share_ge H N (hne Y (hOB hY)) (hO Y hY) (hx Y (hOB hY) (hne Y (hOB hY)))
  rw [hsum, hcr]
  -- the weight
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  have hwt' : (wt B.card : ℚ) + 1 = B.card ∧ B.card % 2 = 1 ∨
      (wt B.card : ℚ) + 2 = B.card ∧ B.card % 2 = 0 :=
    hwt.imp (fun h => ⟨by exact_mod_cast h.1, h.2⟩) fun h => ⟨by exact_mod_cast h.1, h.2⟩
  have kW' := (H.cut _ (hsF B Subset.rfl) (hB3.trans (le_card_fib N B))).trans
    (cutW N hB' hSO)
  have kW : (2 * m : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cF N B Y : ℚ) := by exact_mod_cast kW'
  have kZ : 3 ≤ S.card → (2 * m : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := fun h => by
    have := (H.cut _ (hsF S hSB) (h.trans (le_card_fib N S))).trans (cutZ N hSO)
    exact_mod_cast this
  have h4 : ∀ Y ∈ O, (cF N B Y : ℚ) + cT N B Y + cW N B Y + cQ N Y + 3 * cE N Y ≤
      m * sz N Y := fun Y hY => by
    have := four H.card3 N (B := B) Y
    rw [deg_part H N (hne Y (hOB hY))] at this
    exact_mod_cast this
  have hq2 : ∀ Y ∈ O, sz N Y = 2 → (3 : ℚ) * cQ N Y ≤ m := fun Y hY h => by
    exact_mod_cast three_mu H (q_two H N (hne Y (hOB hY)) h).1
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ 3 ≤ O.card) with hj | hj | hj | hj
  · -- no other part
    rw [card_eq_zero] at hj
    subst hj
    simp only [sum_empty, card_empty, Nat.cast_zero, add_zero] at kW hcardQ ⊢
    rcases hwt' with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith
  · obtain ⟨Y, rfl⟩ := card_eq_one.1 hj
    have hYO : Y ∈ ({Y} : Finset N.P) := mem_singleton_self _
    have hf := hx Y (hOB hYO) (hne Y (hOB hYO))
    have h4 := h4 Y hYO
    have hk := hO Y hYO
    have hq2 := hq2 Y hYO
    simp only [sum_singleton] at kW kZ ⊢
    rw [hj] at hcardQ
    push_cast at hcardQ
    have a1 := p0 (cF N B Y)
    have a2 := p0 (cT N B Y)
    have a3 := p0 (cW N B Y)
    have a4 := p0 (cQ N Y)
    have a5 := p0 (cE N Y)
    rcases hwt' with ⟨h, -⟩ | ⟨h, hev⟩
    · have e : (m : ℚ) * wt B.card = m * S.card := by
        rw [show (wt B.card : ℚ) = S.card by linarith]
      rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
      · have := (hf.two hk).1
        rw [hk] at h4; push_cast at h4
        linarith
      · have := (hf.three hk).1; linarith
      · have := hf.four hk; linarith
    · have e : (m : ℚ) * wt B.card = m * S.card - m := by
        rw [show (wt B.card : ℚ) = S.card - 1 by linarith]; ring
      have kZ := kZ (by omega)
      rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
      · have h5 := hf.two hk
        have hq2 := hq2 hk
        rw [hk] at h4; push_cast at h4
        rcases h5.2 with h6 | h6 <;> linarith
      · have h5 := hf.three hk
        have hq3 : (cQ N Y : ℚ) ≤ m := by exact_mod_cast q_three H N (hne Y (hOB hYO)) hk
        rw [hk] at h4; push_cast at h4
        by_cases h6 : m < cT N B Y
        · have := h5.2 h6; linarith
        · have : (cT N B Y : ℚ) ≤ m := by exact_mod_cast not_lt.1 h6
          linarith [h5.1]
      · have := hf.four hk; linarith
  · -- two other parts
    obtain ⟨Y₁, Y₂, hY, rfl⟩ := card_eq_two.1 hj
    rw [hj] at hcardQ
    push_cast at hcardQ
    rcases hwt' with ⟨h, -⟩ | ⟨h, hev⟩
    · have e : (m : ℚ) * wt B.card = m * S.card + m := by
        rw [show (wt B.card : ℚ) = S.card + 1 by linarith]; ring
      rw [hj] at hge; push_cast at hge
      linarith
    have e : (m : ℚ) * wt B.card = m * S.card := by
      rw [show (wt B.card : ℚ) = S.card by linarith]
    -- it is enough to have the first share negative
    by_cases hCm : (m : ℚ) ≤ cC N B S
    · rw [hj] at hge; push_cast at hge; linarith
    push Not at hCm
    have hS2 : 2 ≤ S.card := by omega
    have cZ₂ : (2 * m : ℚ) ≤ cC N B S + (cT N B Y₁ + cT N B Y₂) := by
      rcases (by omega : S.card = 2 ∨ 3 ≤ S.card) with h2 | h2
      · obtain ⟨A₁, A₂, hA, rfl⟩ := card_eq_two.1 h2
        have m1 : A₁ ∈ ({A₁, A₂} : Finset N.P) := by simp
        have m2 : A₂ ∈ ({A₁, A₂} : Finset N.P) := by simp
        have := two_singles H N hA hY hSO hdis (hne _ (hSB m1)) (hne _ (hSB m2)) (hS _ m1)
          (hS _ m2)
        have h3 : (2 : ℚ) * (cT N B A₁ + cT N B A₂) ≤ cT N B Y₁ + cT N B Y₂ + m := by
          exact_mod_cast this
        rw [sum_pair hA, (hx _ (hSB m1) (hne _ (hSB m1))).one (hS _ m1),
          (hx _ (hSB m2) (hne _ (hSB m2))).one (hS _ m2), h2] at hcr
        push_cast at hcr
        linarith
      · have := kZ h2
        rwa [sum_pair hY] at this
    have key : ∀ Y₁ Y₂ : N.P, Y₁ ≠ Y₂ → S ∪ {Y₁, Y₂} = B →
        (2 * m : ℚ) ≤ cC N B S + (cT N B Y₁ + cT N B Y₂) →
        (2 * m : ℚ) ≤ cC N B S + (cF N B Y₁ + cF N B Y₂) → sz N Y₁ = 2 → 2 ≤ sz N Y₂ →
        0 ≤ cC N B S + (x Y₁ + x Y₂) := by
      intro Y₁ Y₂ hY hSO cZ₂ kW k1 k2
      have m1 : Y₁ ∈ B := hSO ▸ mem_union_right _ (by simp)
      have m2 : Y₂ ∈ B := hSO ▸ mem_union_right _ (by simp)
      have cZY : (2 * m : ℚ) ≤ cC N B S + cF N B Y₁ + cT N B Y₂ + cW N B Y₁ := by
        have h5 : 3 ≤ (univ.filter fun x => N.π x ∈ insert Y₁ S).card := by
          have h6 : sz N Y₁ ≤ (univ.filter fun x => N.π x = Y₁).card := le_rfl
          by_cases h7 : Y₁ ∈ S
          · have := hS _ h7; omega
          · have := le_card_fib N (insert Y₁ S)
            rw [card_insert_of_notMem h7] at this
            omega
        have := (H.cut _ (hsF _ (insert_subset m1 hSB)) h5).trans (cutZY H.card3 N hB' hSO)
        exact_mod_cast this
      have f1 := (hx Y₁ m1 (hne _ m1)).two k1
      have f2 := hx Y₂ m2 (hne _ m2)
      have g1 : (cF N B Y₁ : ℚ) + cT N B Y₁ + cW N B Y₁ + cQ N Y₁ + 3 * cE N Y₁ ≤ m * 2 := by
        have := four H.card3 N (B := B) Y₁
        rw [deg_part H N (hne Y₁ m1), k1] at this
        exact_mod_cast this
      have g2 : (cF N B Y₂ : ℚ) + cT N B Y₂ + cW N B Y₂ + cQ N Y₂ + 3 * cE N Y₂ ≤
          m * sz N Y₂ := by
        have := four H.card3 N (B := B) Y₂
        rw [deg_part H N (hne Y₂ m2)] at this
        exact_mod_cast this
      have q1 : (3 : ℚ) * cQ N Y₁ ≤ m := by exact_mod_cast three_mu H (q_two H N (hne _ m1) k1).1
      have a1 := p0 (cF N B Y₁)
      have a2 := p0 (cT N B Y₁)
      have a3 := p0 (cW N B Y₁)
      have a4 := p0 (cQ N Y₁)
      have a5 := p0 (cE N Y₁)
      have b1 := p0 (cF N B Y₂)
      have b2 := p0 (cT N B Y₂)
      have b3 := p0 (cW N B Y₂)
      have b4 := p0 (cQ N Y₂)
      have b5 := p0 (cE N Y₂)
      rcases (by omega : sz N Y₂ = 2 ∨ sz N Y₂ = 3 ∨ 4 ≤ sz N Y₂) with hk | hk | hk
      · have q2 : (3 : ℚ) * cQ N Y₂ ≤ m := by
          exact_mod_cast three_mu H (q_two H N (hne _ m2) hk).1
        have f2 := f2.two hk
        -- the same cut around the other pair
        have cZY₂ : (2 * m : ℚ) ≤ cC N B S + cF N B Y₂ + cT N B Y₁ + cW N B Y₂ := by
          have h5 : 3 ≤ (univ.filter fun x => N.π x ∈ insert Y₂ S).card := by
            by_cases h7 : Y₂ ∈ S
            · have := hS _ h7; omega
            · have := le_card_fib N (insert Y₂ S)
              rw [card_insert_of_notMem h7] at this
              omega
          have hSO' : S ∪ {Y₂, Y₁} = B := by rw [pair_comm]; exact hSO
          have := (H.cut _ (hsF _ (insert_subset m2 hSB)) h5).trans (cutZY H.card3 N hB' hSO')
          exact_mod_cast this
        rw [hk] at g2; push_cast at g2
        rcases f1.2 with h1 | h1 <;> rcases f2.2 with h2 | h2 <;> linarith [f1.1, f2.1]
      · have f3 := f2.three hk
        have q3 : (cQ N Y₂ : ℚ) ≤ m := by exact_mod_cast q_three H N (hne _ m2) hk
        rw [hk] at g2; push_cast at g2
        by_cases h6 : m < cT N B Y₂
        · have := f3.2 h6
          rcases f1.2 with h1 | h1 <;> linarith
        · have : (cT N B Y₂ : ℚ) ≤ m := by exact_mod_cast not_lt.1 h6
          rcases f1.2 with h1 | h1 <;> linarith [f3.1]
      · have := f2.four hk
        rcases f1.2 with h1 | h1 <;> linarith
    rw [sum_pair hY] at kW ⊢
    have n1 := hO Y₁ (by simp)
    have n2 := hO Y₂ (by simp)
    have fin : 0 ≤ cC N B S + (x Y₁ + x Y₂) := by
      by_cases k1 : sz N Y₁ = 2
      · exact key Y₁ Y₂ hY hSO cZ₂ kW k1 n2
      by_cases k2 : sz N Y₂ = 2
      · have := key Y₂ Y₁ hY.symm (by rw [pair_comm]; exact hSO) (by linarith) (by linarith) k2 n1
        linarith
      · have pos : ∀ Y ∈ ({Y₁, Y₂} : Finset N.P), sz N Y ≠ 2 → 0 ≤ x Y := by
          intro Y hYO hk
          have hf := hx Y (hOB hYO) (hne Y (hOB hYO))
          have := hO Y hYO
          rcases (by omega : sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h
          · exact (hf.three h).1
          · have := hf.four h; have := p0 (cT N B Y); linarith
        have := pos Y₁ (by simp) k1
        have := pos Y₂ (by simp) k2
        linarith
    linarith
  · -- at least three other parts
    have h5 : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    rcases hwt' with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith

end Common

variable (H : Sys τ s m d c) (N : Normal τ)

/-- A nonempty union of components inside the parts of `B` other than the special one. -/
def Exc (s : V) (c : V → V) (B : Finset N.P) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ (∀ x ∈ A, N.π x ∈ B.erase (N.π s)) ∧
    ∀ x ∈ A, ∀ y, y ≠ s → c x = c y → y ∈ A

include H

/-- A union of components has an even number of points. -/
lemma even_of_closed {A : Finset V} (hs : s ∉ A) (h : ∀ x ∈ A, ∀ y, y ≠ s → c x = c y → y ∈ A) :
    Even A.card := by
  rw [card_eq_sum_card_image c A]
  refine even_sum _ fun i hi => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  convert H.comp_even (c x) using 2
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hy, h1⟩; exact ⟨fun h' => hs (h' ▸ hy), h1⟩
  · rintro ⟨hy, h1⟩; exact ⟨h x hx y hy h1.symm, h1⟩

/-- **Blocks with the special part** (`LOOP.md`, sections 3 and 4). -/
lemma pay₂ {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∈ B) (x : N.P → ℚ)
    (hx : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y)) :
    -(cS N s B : ℚ) ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y ∨
    (-(cS N s B : ℚ) - 2 * m / d ≤ (m : ℚ) * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y ∧
      Exc N s c B) := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO', hdis, hS, hO⟩ := split_parts H.toC N (B.erase (N.π s))
  have hSO : insert (N.π s) (S ∪ O) = B := by rw [hSO', insert_erase hs]
  have hSE : S ⊆ B.erase (N.π s) := hSO' ▸ subset_union_left
  have hOE : O ⊆ B.erase (N.π s) := hSO' ▸ subset_union_right
  have hSB : S ⊆ B := hSE.trans (erase_subset _ _)
  have hOB : O ⊆ B := hOE.trans (erase_subset _ _)
  have hneS : ∀ Y ∈ S, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hSE hY)
  have hneO : ∀ Y ∈ O, Y ≠ N.π s := fun Y hY => ne_of_mem_erase (hOE hY)
  have hcr := credit H.toC N hSB (fun Y hY => ⟨hneS Y hY, hS Y hY⟩) x hx
  have hcard : S.card + O.card + 1 = B.card := by
    rw [← card_union_of_disjoint hdis, hSO', card_erase_add_one hs]
  have hsum : ∑ Y ∈ B.erase (N.π s), x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by
    rw [← hSO', sum_union hdis]
  have hm : (0 : ℚ) < m := by exact_mod_cast H.mpos
  have hd : (0 : ℚ) < d := by have := H.six; exact_mod_cast (by omega : 0 < d)
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hC0 := p0 (cC N B S)
  have hS0 := p0 (cS N s B)
  have hcardQ : (S.card : ℚ) + O.card + 1 = B.card := by exact_mod_cast hcard
  have hge : -(m : ℚ) / 3 * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun Y hY =>
      share_ge H.toC N (hneO Y hY) (hO Y hY) (hx Y (hOB hY) (hneO Y hY))
  have hsS : ∀ R : Finset N.P, R ⊆ B.erase (N.π s) → s ∉ univ.filter fun x => N.π x ∈ R :=
    fun R hR h => (ne_of_mem_erase (hR (mem_filter.1 h).2)) rfl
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
        ∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ R) ∧ x ≠ s).card) ∨
      (Exc N s c B ∧ Even (univ.filter fun x => N.π x ∈ R).card) := by
    intro R hR hne
    by_cases h1 : ∃ x ∈ univ.filter (fun x => N.π x ∈ R), ∃ y ∉ univ.filter (fun x => N.π x ∈ R),
        y ≠ s ∧ c x = c y
    · exact Or.inl (H.cut' _ (hsS R hR) h1)
    · push Not at h1
      have h2 : ∀ x ∈ univ.filter (fun x => N.π x ∈ R), ∀ y, y ≠ s → c x = c y →
          y ∈ univ.filter (fun x => N.π x ∈ R) := fun x hx y hy hc => by
        by_contra hn; exact h1 x hx y hn hy hc
      refine Or.inr ⟨⟨_, ?_, fun x hx => hR (mem_filter.1 hx).2, h2⟩,
        even_of_closed H (hsS R hR) h2⟩
      obtain ⟨Y, hY⟩ := hne
      obtain ⟨x, hx⟩ := N.surj Y
      exact ⟨x, by simp [hx, hY]⟩
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ 2 ≤ O.card) with hj | hj | hj
  · left
    rw [card_eq_zero] at hj
    subst hj
    simp only [card_empty, Nat.cast_zero, add_zero, mul_zero, sum_empty] at *
    rcases hcut S hSE (card_pos.1 (by omega)) with h1 | ⟨-, h1⟩
    · have := h1.trans (cutZ' N (s := s) (O := ∅) (by simpa using hSO))
      rw [sum_empty, add_zero] at this
      have : (m : ℚ) ≤ cC N B S + cS N s B := by exact_mod_cast this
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
    have hq := q_two H.toC N hYs hk
    have hq' : (d : ℚ) * cQ N Y ≤ 2 * m := by exact_mod_cast hq.1
    have hq3 : (3 : ℚ) * cQ N Y ≤ m := by exact_mod_cast three_mu H.toC hq.1
    have hexc : Exc N s c B → -(cS N s B : ℚ) - 2 * m / d ≤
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
    have k1 := h1.trans (cutZ' N (s := s) hSO)
    have k2 := h2.trans (cutZY' H.card3 N (s := s) hSO)
    rw [sum_singleton] at k1
    have k3 := split_deg H.card3 N Y
    rw [deg_part H.toC N hYs, hk, hq.2, ← add_sum_erase (big N) (fun B => cT N B Y) hB] at k3
    have k1' : (m : ℚ) ≤ cC N B S + cS N s B + cT N B Y := by exact_mod_cast k1
    have k2' : (m : ℚ) ≤ cC N B S + cS N s B +
        (cQ N Y + cL N Y + ∑ C ∈ (big N).erase B, (cT N C Y : ℚ)) := by exact_mod_cast k2
    have k3' : (m : ℚ) * 2 = 2 * cQ N Y + 3 * 0 + cL N Y +
        (cT N B Y + ∑ C ∈ (big N).erase B, (cT N C Y : ℚ)) := by exact_mod_cast k3
    have := p0 (cQ N Y)
    rcases hf.2 with h3 | h3 <;> linarith
  · left
    have : (2 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith

/-- There is no normal form, so there is a spanning forest. -/
lemma no_normal (N : Normal τ) : False := by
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
    · obtain ⟨x, hx⟩ := exists_share H.toC N hY; exact ⟨x, fun _ => hx⟩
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
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  -- the special part
  have h3 : -(m : ℚ) + ∑ B ∈ big N, (cS N s B : ℚ) ≤ fY N m (N.π s) := by
    have e1 := star H.card3 N s
    rw [sum_congr rfl (g := fun _ => m) (fun x hx => H.deg x (ne_of_mem_erase hx)), sum_const,
      smul_eq_mul, card_erase_of_mem (by simp)] at e1
    have e2 : (((univ.filter fun x => N.π x = N.π s).card - 1 : ℕ) : ℚ) = sz N (N.π s) - 1 := by
      have h0 : 1 ≤ (univ.filter fun x => N.π x = N.π s).card := sz_pos N (N.π s)
      rw [Nat.cast_sub h0]; simp [sz]
    have e3 : (cQ N (N.π s) : ℚ) + ∑ B ∈ big N, (cS N s B : ℚ) ≤ (sz N (N.π s) - 1) * m := by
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
  let E := (big N).filter fun B => N.π s ∈ B ∧ Exc N s c B
  have h5 : ∀ B ∈ big N, -(cS N s B : ℚ) - (if B ∈ E then 2 * (m : ℚ) / d else 0) ≤
      m * wt B.card + ∑ Y ∈ B.erase (N.π s), x Y B := by
    intro B hB
    have h0 := p0 (cS N s B)
    have h0' : (0 : ℚ) ≤ if B ∈ E then 2 * (m : ℚ) / d else 0 := by split_ifs <;> positivity
    have hf : ∀ Y ∈ B, Y ≠ N.π s → ShFact N m B Y (x Y B) := fun Y hY hne => (hx Y hne).2 B hB hY
    by_cases hs : N.π s ∈ B
    · rcases pay₂ H N hB hs (fun Y => x Y B) hf with h | ⟨h, he⟩
      · linarith
      · have : B ∈ E := mem_filter.2 ⟨hB, hs, he⟩
        rw [ite_eq_left this]; exact h
    · have := pay₁ H.toC N (by simp) hB hs (fun Y => x Y B) hf
      rw [erase_eq_of_notMem hs]; linarith
  have h6 := sum_le_sum h5
  rw [sum_sub_distrib, sum_neg_distrib, sum_add_distrib, ← mul_sum] at h6
  have h7 : ∑ B ∈ big N, (if B ∈ E then 2 * (m : ℚ) / d else 0) = E.card * (2 * m / d) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    exact filter_mem_eq_inter.trans (inter_eq_right.2 (filter_subset _ _))
  -- few exceptional blocks
  have h8 : E.card < d := by
    refine lt_of_le_of_lt ?_ H.comp_few
    have hE : ∀ B ∈ E, ∃ A : Finset V, A.Nonempty ∧ (∀ x ∈ A, N.π x ∈ B.erase (N.π s)) ∧
      ∀ x ∈ A, ∀ y, y ≠ s → c x = c y → y ∈ A := fun B hB => (mem_filter.1 hB).2.2
    choose! A hA1 hA2 hA3 using hE
    have : Nonempty V := ⟨s⟩
    choose! p hp using hA1
    refine card_le_card_of_injOn (fun B => c (p B)) ?_ ?_
    · intro B hB
      refine mem_coe.2 (mem_image.2 ⟨p B, mem_filter.2 ⟨mem_univ _, fun h => ?_⟩, rfl⟩)
      have := hA2 B hB _ (hp B hB)
      rw [h] at this
      exact ne_of_mem_erase this rfl
    · intro B hB C hC h
      by_contra hne
      have hB := mem_coe.1 hB
      have hC := mem_coe.1 hC
      have h1 := hA2 C hC _ (hp C hC)
      have h2 : p C ∈ A B := hA3 B hB _ (hp B hB) _
        (fun h => by rw [h] at h1; exact ne_of_mem_erase h1 rfl) h
      have h3 := hA2 B hB _ h2
      have h4 := N.inter B (mem_filter.1 (mem_filter.1 hB).1).1 C
        (mem_filter.1 (mem_filter.1 hC).1).1 hne
      have h5 : 1 < (B ∩ C).card := one_lt_card.2 ⟨N.π s,
        mem_inter.2 ⟨(mem_filter.1 hB).2.1, (mem_filter.1 hC).2.1⟩, N.π (p C),
        mem_inter.2 ⟨mem_of_mem_erase h3, mem_of_mem_erase h1⟩, (ne_of_mem_erase h1).symm⟩
      omega
  have h9 : (E.card : ℚ) * (2 * m / d) < 2 * m := by
    have : (E.card : ℚ) < d := by exact_mod_cast h8
    rw [mul_div_assoc', div_lt_iff₀ hd]
    nlinarith
  have h10 := add_sum_erase univ (fun Y => fY N m Y) (mem_univ (N.π s))
  rw [h7] at h6
  nlinarith

/-- **The contraction criterion** (Theorem L⁺ of `LOOP.md`) for an abstract system: there is a
spanning forest of triples. -/
theorem Sys.exists_forest :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 H.odd).resolve_right fun ⟨N⟩ => no_normal H N

end HardCase
