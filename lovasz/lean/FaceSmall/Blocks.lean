import Face.Count

/-! Merging a set of points for small degree (`lovasz/FACE_SMALL.md`, Theorem 1): the parts and the
blocks. The system of triples is abstract. `Z` is any set of points. It is not merged, but lies in
one part of the normal form. Two different points lie on no common triple or on exactly `w`. -/

namespace FaceSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ FF zz tQ val pp host')
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {M d w l : ℕ}
  {Z : Finset V} {e o : ℕ}

/-- The conditions on the triples. Every point lies on `M` triples and has `d` neighbours. -/
structure Sys (τ : T → Finset V) (s : V) (M d w l : ℕ) (Z : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  wpos : 0 < w
  hd : 8 ≤ d
  hM : 2 * M = d * w
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ w
  /-- `3d - 6` edges leave a set -/
  cut3 : ∀ A : Finset V, (∀ z ∈ Z, z ∉ A) → 3 ≤ A.card →
    3 * M ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card + 3 * w
  mem : s ∈ Z
  cardZ : Z.card = l

variable (H : Sys τ s M d w l Z) (N : Normal τ e o)

/-- What a part of size `k` gives to a block. The loss of a pair is charged to one block. If the
special part is in this block, no other block contains the pair. -/
structure Sh (M : ℕ) (s : V) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → x = -(cT N B Y : ℚ)
  two : sz N Y = 2 → 0 ≤ x ∨ (-(cQ N Y : ℚ) ≤ x ∧
    (N.π s ∈ B → x = 2 * (M : ℚ) - 3 * cQ N Y - cT N B Y))
  three : sz N Y = 3 → 0 ≤ x ∧ (M < cT N B Y → ((M : ℚ) - cQ N Y) / 2 ≤ x)
  four : 4 ≤ sz N Y → (cT N B Y : ℚ) / 2 ≤ x

include H

lemma Sys.M4 : 4 * w ≤ M := by
  have := H.hM; have := Nat.mul_le_mul_right w H.hd; omega

lemma Sys.toC : SysC τ s M d Z where
  card3 := H.card3
  mpos := by have := H.M4; have := H.wpos; omega
  six := by have := H.hd; omega
  deg x _ := H.deg x
  codeg x y _ _ h := by rw [H.hM]; exact Nat.mul_le_mul_left _ (H.cod x y h)
  cut A hA h3 := by have := H.cut3 A hA h3; have := H.M4; omega

lemma q_pair {Y : N.P} (hY : Y ≠ N.π s) (h : sz N Y = 2) : cQ N Y ≤ w ∧ cE N Y = 0 := by
  obtain ⟨h1, h2⟩ := q_two H.toC N hY h
  rw [H.hM] at h1
  exact ⟨Nat.le_of_mul_le_mul_left h1 (by have := H.hd; omega), h2⟩

/-- Every part other than the special one pays the blocks that contain it. -/
lemma exists_sh {Y : N.P} (hY : Y ≠ N.π s) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ fY N M Y ∧
    ∀ B ∈ big N, Y ∈ B → Sh N M s B Y (x B) := by
  by_cases h2 : sz N Y = 2
  swap
  · obtain ⟨x, h1, h3⟩ := exists_share H.toC N hY
    exact ⟨x, h1, fun B hB hYB => ⟨(h3 B hB hYB).one, fun h => absurd h h2, (h3 B hB hYB).three,
      (h3 B hB hYB).four⟩⟩
  obtain ⟨hqw, he⟩ := q_pair H N hY h2
  have hM4 := H.M4
  have hw := H.wpos
  have hd := split_deg H.card3 N Y
  rw [deg_part H.toC N hY, h2, he] at hd
  have hT0 : ∀ B, Y ∉ B → cT N B Y = 0 := fun B h => sum_eq_zero fun t _ => by
    split_ifs with h'
    · exact ct_zero N fun hY => h (h'.2 hY)
    · rfl
  set 𝓢 := (big N).filter (fun B => Y ∈ B) with h𝓢
  have hf : fY N M Y = cL N Y - cQ N Y := by rw [fY, h2]; push_cast; ring
  by_cases hneg : 0 ≤ fY N M Y
  · exact ⟨fun _ => 0, by simpa using hneg, fun B _ _ => ⟨by omega, fun _ => Or.inl le_rfl,
      by omega, by omega⟩⟩
  push Not at hneg
  have hlq : cL N Y < cQ N Y := by
    have : (cL N Y : ℚ) < cQ N Y := by linarith
    exact_mod_cast this
  have hne : 𝓢.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have : ∑ B ∈ big N, cT N B Y = 0 := sum_eq_zero fun B hB => hT0 B fun h => by
      have : B ∈ 𝓢 := mem_filter.2 ⟨hB, h⟩
      rw [hn] at this; exact absurd this (notMem_empty _)
    omega
  -- the block that pays: one without the special part if possible
  obtain ⟨B₀, hB₀, hB₀'⟩ : ∃ B₀ ∈ 𝓢, N.π s ∈ B₀ → ∀ C ∈ 𝓢, N.π s ∈ C := by
    by_cases h1 : ∃ C ∈ 𝓢, N.π s ∉ C
    · obtain ⟨C, hC, h2⟩ := h1; exact ⟨C, hC, fun h' => absurd h' h2⟩
    · push Not at h1; obtain ⟨C, hC⟩ := hne; exact ⟨C, hC, fun _ => h1⟩
  refine ⟨fun B => if B = B₀ then fY N M Y else 0, ?_, fun B hB hYB => ⟨by omega, fun _ => ?_,
    by omega, by omega⟩⟩
  · rw [sum_ite_eq' 𝓢 B₀, ite_eq_left hB₀]
  beta_reduce
  split_ifs with h1
  swap
  · exact Or.inl le_rfl
  subst h1
  refine Or.inr ⟨by rw [hf]; linarith [show (0 : ℚ) ≤ cL N Y by positivity], fun hs => ?_⟩
  have h5 : ∑ C ∈ big N, cT N C Y = cT N B Y := by
    refine sum_eq_single_of_mem B hB fun C hCb hCB => hT0 C fun hYC => ?_
    have h2 := hB₀' hs C (mem_filter.2 ⟨hCb, hYC⟩)
    have h3 := N.inter C (mem_filter.1 hCb).1 B (mem_filter.1 hB).1 hCB
    have : 1 < (C ∩ B).card := one_lt_card.2 ⟨Y, mem_inter.2 ⟨hYC, hYB⟩, N.π s,
      mem_inter.2 ⟨h2, hs⟩, hY⟩
    omega
  rw [h5] at hd
  have hd' : (M * 2 : ℚ) = 2 * cQ N Y + 3 * 0 + cL N Y + cT N B Y := by exact_mod_cast hd
  rw [hf]; linarith

lemma credit' {B S : Finset N.P} (hSB : S ⊆ B) (hS : ∀ Y ∈ S, Y ≠ N.π s ∧ sz N Y = 1)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Y ≠ N.π s → Sh N M s B Y (x Y)) :
    ∑ Y ∈ S, x Y = cC N B S - M * S.card := by
  have h1 : ∑ Y ∈ S, x Y = ∑ Y ∈ S, -(cT N B Y : ℚ) := sum_congr rfl fun Y hY =>
    (hx Y (hSB hY) (hS Y hY).1).one (hS Y hY).2
  have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = M * S.card := by
    have h3 : ∑ Y ∈ S, ∑ t, ct N Y t = M * S.card := by
      rw [sum_congr rfl fun Y hY => (deg_part H.toC N (hS Y hY).1).trans
        (by rw [(hS Y hY).2, mul_one]), sum_const, smul_eq_mul, mul_comm]
    rw [← h3]
    simp only [cC, cT]
    rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [sum_const_zero, add_zero]
  rw [h1, sum_neg_distrib]
  have : (cC N B S : ℚ) + ∑ Y ∈ S, (cT N B Y : ℚ) = M * S.card := by exact_mod_cast h2
  linarith

/-- a share is at least `-w` -/
lemma sh_ge {B : Finset N.P} {Y : N.P} (hY : Y ≠ N.π s) (h2 : 2 ≤ sz N Y) {x : ℚ}
    (hx : Sh N M s B Y x) : -(w : ℚ) ≤ x := by
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hw := p0 w
  rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h | h
  · have h3 : (cQ N Y : ℚ) ≤ w := by exact_mod_cast (q_pair H N hY h).1
    rcases hx.two h with h | h
    · linarith
    · linarith [h.1]
  · linarith [(hx.three h).1]
  · linarith [hx.four h, p0 (cT N B Y)]

/-- The number of common three-part triples, for a block with two singles and two other parts. -/
lemma two_singles' {B : Finset N.P} {A₁ A₂ Y₁ Y₂ : N.P} (hA : A₁ ≠ A₂) (hY : Y₁ ≠ Y₂)
    (hB : ({A₁, A₂} : Finset N.P) ∪ {Y₁, Y₂} = B) (hdis : Disjoint ({A₁, A₂} : Finset N.P) {Y₁, Y₂})
    (h1 : sz N A₁ = 1) (h2 : sz N A₂ = 1) :
    2 * (cT N B A₁ + cT N B A₂) ≤ cT N B Y₁ + cT N B Y₂ + 3 * w := by
  obtain ⟨x, hx⟩ := card_eq_one.1 h1
  obtain ⟨y, hy⟩ := card_eq_one.1 h2
  have ex : ∀ u, N.π u = A₁ ↔ u = x := fun u => by
    have := Finset.ext_iff.1 hx u; simpa using this
  have ey : ∀ u, N.π u = A₂ ↔ u = y := fun u => by
    have := Finset.ext_iff.1 hy u; simpa using this
  have hxA := (ex x).2 rfl
  have hyA := (ey y).2 rfl
  have hco := H.cod x y (fun h => hA (by rw [← hxA, ← hyA, h]))
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hco) _)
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

/-- **Blocks without the special part are paid**, also when a pair charges its whole loss to one
block. -/
lemma pay' (hZ : ∀ z ∈ Z, N.π z = N.π s) {B : Finset N.P} (hB : B ∈ big N) (hs : N.π s ∉ B)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Y ≠ N.π s → Sh N M s B Y (x Y)) :
    0 ≤ (M : ℚ) * wt B.card + ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts H.toC N B
  have hne : ∀ Y ∈ B, Y ≠ N.π s := fun Y hY h => hs (h ▸ hY)
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcr := credit' H N hSB (fun Y hY => ⟨hne Y (hSB hY), hS Y hY⟩) x hx
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have p0 : ∀ n : ℕ, (0 : ℚ) ≤ n := fun n => by positivity
  have hw : (0 : ℚ) < w := by exact_mod_cast H.wpos
  have hM4 : (4 * w : ℚ) ≤ M := by exact_mod_cast H.M4
  have hC0 := p0 (cC N B S)
  have hcardQ : (S.card : ℚ) + O.card = B.card := by exact_mod_cast hcard
  have hsF : ∀ R : Finset N.P, R ⊆ B → ∀ z ∈ Z, z ∉ univ.filter fun x => N.π x ∈ R :=
    fun R hR z hz h => hs (hZ z hz ▸ hR (mem_filter.1 h).2)
  have hge1 : ∀ Y ∈ O, -(w : ℚ) ≤ x Y := fun Y hY =>
    sh_ge H N (hne Y (hOB hY)) (hO Y hY) (hx Y (hOB hY) (hne Y (hOB hY)))
  have hge : -(w : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hge1
  rw [hsum, hcr]
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  have hwt' : (wt B.card : ℚ) + 1 = B.card ∧ B.card % 2 = 1 ∨
      (wt B.card : ℚ) + 2 = B.card ∧ B.card % 2 = 0 :=
    hwt.imp (fun h => ⟨by exact_mod_cast h.1, h.2⟩) fun h => ⟨by exact_mod_cast h.1, h.2⟩
  have kW : (3 * M : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cF N B Y : ℚ) + 3 * w := by
    have := (H.cut3 _ (hsF B Subset.rfl) (hB3.trans (le_card_fib N B))).trans
      (Nat.add_le_add_right (cutW N hB' hSO) _)
    exact_mod_cast this
  have kZ : 3 ≤ S.card → (3 * M : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) + 3 * w := fun h => by
    have := (H.cut3 _ (hsF S hSB) (h.trans (le_card_fib N S))).trans
      (Nat.add_le_add_right (cutZ N hSO) _)
    exact_mod_cast this
  have h4 : ∀ Y ∈ O, (cF N B Y : ℚ) + cT N B Y + cW N B Y + cQ N Y + 3 * cE N Y ≤
      M * sz N Y := fun Y hY => by
    have := four H.card3 N (B := B) Y
    rw [deg_part H.toC N (hne Y (hOB hY))] at this
    exact_mod_cast this
  have hq2 : ∀ Y ∈ O, sz N Y = 2 → (cQ N Y : ℚ) ≤ w := fun Y hY h => by
    exact_mod_cast (q_pair H N (hne Y (hOB hY)) h).1
  have hx2 : ∀ Y ∈ O, sz N Y = 2 → -(cQ N Y : ℚ) ≤ x Y := fun Y hY h => by
    rcases (hx Y (hOB hY) (hne Y (hOB hY))).two h with h | h
    · linarith [p0 (cQ N Y)]
    · exact h.1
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
    have hx2 := hx2 Y hYO
    simp only [sum_singleton] at kW kZ ⊢
    rw [hj] at hcardQ
    push_cast at hcardQ
    have a1 := p0 (cF N B Y)
    have a2 := p0 (cT N B Y)
    have a3 := p0 (cW N B Y)
    have a4 := p0 (cQ N Y)
    have a5 := p0 (cE N Y)
    rcases hwt' with ⟨h, -⟩ | ⟨h, hev⟩
    · have e : (M : ℚ) * wt B.card = M * S.card := by
        rw [show (wt B.card : ℚ) = S.card by linarith]
      rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
      · have := hx2 hk
        rw [hk] at h4; push_cast at h4
        linarith
      · have := (hf.three hk).1; linarith
      · have := hf.four hk; linarith
    · have e : (M : ℚ) * wt B.card = M * S.card - M := by
        rw [show (wt B.card : ℚ) = S.card - 1 by linarith]; ring
      have kZ := kZ (by omega)
      rcases (by omega : sz N Y = 2 ∨ sz N Y = 3 ∨ 4 ≤ sz N Y) with hk | hk | hk
      · have := hx2 hk
        have := hq2 hk
        rw [hk] at h4; push_cast at h4
        linarith
      · have h3 := hf.three hk
        rw [hk] at h4; push_cast at h4
        by_cases h6 : M < cT N B Y
        · have := h3.2 h6; linarith
        · have : (cT N B Y : ℚ) ≤ M := by exact_mod_cast not_lt.1 h6
          linarith [h3.1]
      · have := hf.four hk; linarith
  · rcases hwt' with ⟨h, -⟩ | ⟨h, hev⟩
    · have e : (M : ℚ) * wt B.card = M * S.card + M := by
        rw [show (wt B.card : ℚ) = S.card + 1 by rw [hj] at hcardQ; push_cast at hcardQ; linarith]
        ring
      rw [hj] at hge; push_cast at hge
      linarith
    have e : (M : ℚ) * wt B.card = M * S.card := by
      rw [show (wt B.card : ℚ) = S.card by rw [hj] at hcardQ; push_cast at hcardQ; linarith]
    rw [e]
    by_cases hCM : 2 * (w : ℚ) ≤ cC N B S
    · rw [hj] at hge; push_cast at hge; linarith
    push Not at hCM
    obtain ⟨Y₁, Y₂, hY, rfl⟩ := card_eq_two.1 hj
    have m1 : Y₁ ∈ ({Y₁, Y₂} : Finset N.P) := by simp
    have m2 : Y₂ ∈ ({Y₁, Y₂} : Finset N.P) := by simp
    have kZ₂ : (3 * M : ℚ) ≤ cC N B S + (cT N B Y₁ + cT N B Y₂) + 3 * w := by
      by_cases h3 : 3 ≤ S.card
      · have := kZ h3; rwa [sum_pair hY] at this
      · obtain ⟨A₁, A₂, hA, rfl⟩ := card_eq_two.1 (show S.card = 2 by omega)
        have h5 := two_singles' H N hA hY hSO hdis (hS _ (by simp)) (hS _ (by simp))
        have h5' : (2 * (cT N B A₁ + cT N B A₂) : ℚ) ≤ cT N B Y₁ + cT N B Y₂ + 3 * w := by
          exact_mod_cast h5
        have n1 : A₁ ∈ ({A₁, A₂} : Finset N.P) := by simp
        have n2 : A₂ ∈ ({A₁, A₂} : Finset N.P) := by simp
        rw [sum_pair hA, (hx _ (hSB n1) (hne _ (hSB n1))).one (hS _ n1),
          (hx _ (hSB n2) (hne _ (hSB n2))).one (hS _ n2), card_pair hA] at hcr
        push_cast at hcr
        linarith
    rw [sum_pair hY] at kW ⊢
    set O₀ : Finset N.P := {Y₁, Y₂} with hO₀
    have key : ∀ Y₁ Y₂ : N.P, Y₁ ≠ Y₂ → S ∪ {Y₁, Y₂} = B → Y₁ ∈ O₀ → Y₂ ∈ O₀ →
        (3 * M : ℚ) ≤ cC N B S + (cT N B Y₁ + cT N B Y₂) + 3 * w →
        (3 * M : ℚ) ≤ cC N B S + (cF N B Y₁ + cF N B Y₂) + 3 * w → sz N Y₁ = 2 →
        0 ≤ cC N B S + (x Y₁ + x Y₂) := by
      intro Y₁ Y₂ hY hSO m1 m2 kZ kW k1
      have cZY : (3 * M : ℚ) ≤ cC N B S + cF N B Y₁ + cT N B Y₂ + cW N B Y₁ + 3 * w := by
        have h5 : 3 ≤ (univ.filter fun x => N.π x ∈ insert Y₁ S).card := by
          have h7 : Y₁ ∉ S := fun h7 => by have := hS _ h7; omega
          have h8 : 0 < S.card := by omega
          rw [card_fib, sum_insert h7, k1, sum_congr rfl hS, sum_const, smul_eq_mul]
          omega
        have := (H.cut3 _ (hsF _ (insert_subset (hOB m1) hSB)) h5).trans
          (Nat.add_le_add_right (cutZY H.card3 N hB' hSO) _)
        exact_mod_cast this
      have f2 := hx Y₂ (hOB m2) (hne _ (hOB m2))
      have g1 := h4 Y₁ m1
      have g2 := h4 Y₂ m2
      have a := hx2 Y₁ m1 k1
      have b := hq2 Y₁ m1 k1
      rw [k1] at g1; push_cast at g1
      have n2 := hO Y₂ m2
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
      · have a' := hx2 Y₂ m2 hk
        have b' := hq2 Y₂ m2 hk
        rw [hk] at g2; push_cast at g2
        linarith
      · have f3 := f2.three hk
        rw [hk] at g2; push_cast at g2
        by_cases h6 : M < cT N B Y₂
        · have := f3.2 h6; linarith
        · have : (cT N B Y₂ : ℚ) ≤ M := by exact_mod_cast not_lt.1 h6
          linarith [f3.1]
      · have := f2.four hk; linarith
    have fin : 0 ≤ cC N B S + (x Y₁ + x Y₂) := by
      by_cases k1 : sz N Y₁ = 2
      · exact key Y₁ Y₂ hY hSO m1 m2 kZ₂ kW k1
      by_cases k2 : sz N Y₂ = 2
      · have := key Y₂ Y₁ hY.symm (by rw [pair_comm]; exact hSO) m2 m1 (by linarith) (by linarith) k2
        linarith
      · have pos : ∀ Y ∈ ({Y₁, Y₂} : Finset N.P), sz N Y ≠ 2 → 0 ≤ x Y := by
          intro Y hYO hk
          have hf := hx Y (hOB hYO) (hne Y (hOB hYO))
          have := hO Y hYO
          rcases (by omega : sz N Y = 3 ∨ 4 ≤ sz N Y) with h | h
          · exact (hf.three h).1
          · have := hf.four h; have := p0 (cT N B Y); linarith
        have := pos Y₁ m1 k1
        have := pos Y₂ m2 k2
        linarith
    linarith
  · have h5 : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    rcases hwt' with ⟨h, -⟩ | ⟨h, -⟩
    · rw [show (wt B.card : ℚ) = S.card + O.card - 1 by linarith]
      nlinarith
    · rw [show (wt B.card : ℚ) = S.card + O.card - 2 by linarith]
      nlinarith

end FaceSmall
