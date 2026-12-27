import VertexLink.TwinNumbers

/-! Counting for Theorem D of `lovasz/VERTEX_LINK.md`, in the graph of twin pairs. Every point there stands for two
points, so a part with a single point counts twice, and a point of `K` as well. -/

namespace VertexLink

open Finset
open Classical

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop} {n J J₁ : ℕ}

lemma BigT.not_ins {n J J₁ r T i S : ℤ} (h : BigT n J J₁ r T i) (hr : 0 < r) (hS : r * i * n - T ≤ r * S) :
    i * (1 + J₁) * S + i ^ 3 * J < S ^ 2 + i * J * S + i * i * J := by
  obtain ⟨h1, h2, h3⟩ := h
  set X := r * i * n - T
  obtain ⟨y, hy⟩ : ∃ y, r * S = X + y := ⟨r * S - X, by ring⟩
  have hy0 : 0 ≤ y := by linarith
  have h4 : r * r * (i * (1 + J₁) * S + i ^ 3 * J) < r * r * (S ^ 2 + i * J * S + i * i * J) := by
    have e1 : r * r * (i * (1 + J₁) * S + i ^ 3 * J) = i * (1 + J₁) * r * (r * S) + r * r * i ^ 3 * J := by ring
    have e2 : r * r * (S ^ 2 + i * J * S + i * i * J) = (r * S) ^ 2 + i * J * r * (r * S) + r * r * i * i * J := by ring
    rw [e1, e2, hy]
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 h2), mul_nonneg hy0 hy0]
  exact lt_of_mul_lt_mul_left h4 (by positivity)

namespace Surf
variable (H : Surf G E n J J₁)
include H

/-- The cut bound from (E), with any number `T`. -/
lemma out_T {k r T : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (hkm : T < r * (k * n))
    (hbig : ∀ i : ℕ, k ≤ i → i + 2 ≤ 2 * k → BigT n J J₁ r T i) (C : Finset V) (hC : k ≤ C.card) (hC' : k ≤ Cᶜ.card) :
    T < r * out E C := by
  by_contra hcon
  push Not at hcon
  have key := H.cut_general (t := out E C + 1) hk (by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul_left r (Nat.lt_succ_iff.1 h)
    omega) (fun A h1 h2 => ?_) C hC hC'
  · omega
  by_contra h
  push Not at h
  have h3 := Nat.mul_le_mul_left r (Nat.lt_succ_iff.1 h)
  have e1 := H.out_add_ins A
  have e2 := H.ins_sq A
  have h4 := (hbig _ h1 h2).not_ins (S := ins E A) (by exact_mod_cast hr) (by
    zify at e1 h3 hcon
    have : (r : ℤ) * out E A + r * ins E A = r * (n * A.card) := by rw [← mul_add, e1]
    linarith)
  zify at e2
  nlinarith

/-- Pairs of points of `A` with a common neighbour, when no two points of `A` are adjacent. -/
lemma sq_sum_ind (A : Finset V) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ E x y) :
    ∑ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card + J * A.card ≤ A.card * n + J * (A.card * A.card) := by
  have h2 : ∑ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card = ∑ x ∈ A, ∑ y ∈ A, (nb E x ∩ nb E y).card := by
    have e : ∀ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card =
        ∑ x ∈ A, ∑ y ∈ A, if u ∈ nb E x ∩ nb E y then 1 else 0 := fun u => by
      have h3 : (nb E u ∩ A).card = ∑ x ∈ A, if u ∈ nb E x then 1 else 0 := by
        rw [← card_filter]
        refine congrArg card (Finset.ext fun x => ?_)
        simp only [mem_inter, mem_nb, mem_filter]
        exact ⟨fun h => ⟨h.2, H.symm _ _ h.1⟩, fun h => ⟨H.symm _ _ h.2, h.1⟩⟩
      rw [h3, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h4 : u ∈ nb E x <;> by_cases h5 : u ∈ nb E y <;> simp [h4, h5]
    rw [sum_congr rfl fun u _ => e u, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_filter]
    exact congrArg card (Finset.ext fun u => by simp)
  rw [h2]
  have e1 : J * A.card = ∑ x ∈ A, ∑ y ∈ A, if x = y then J else 0 := by
    rw [sum_congr rfl fun x hx => (by simp [hx] : (∑ y ∈ A, if x = y then J else 0) = J), sum_const,
      smul_eq_mul, mul_comm]
  have e2 : A.card * n = ∑ x ∈ A, ∑ y ∈ A, if x = y then n else 0 := by
    rw [sum_congr rfl fun x hx => (by simp [hx] : (∑ y ∈ A, if x = y then n else 0) = n), sum_const, smul_eq_mul]
  have e3 : J * (A.card * A.card) = ∑ x ∈ A, ∑ y ∈ A, J := by simp only [sum_const, smul_eq_mul]; ring
  rw [e1, e2, e3]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  by_cases hxy : x = y
  · subst hxy; simp [H.deg]
  · simp only [hxy, ite_false, add_zero, zero_add]
    exact H.cod x y hxy (hA x hx y hy)

variable {w : V} {K : Finset V} {P : Finset (Finset V)}

/-- **(D)** without the three extra points. -/
lemma bound_D₀ (hw : w ∈ K) (hN : nb E w ⊆ K) (hP : Parts E K P) :
    ∑ C ∈ P, out E C + 2 * n + n * J₁ ≤ n * (n + 1 + (rest E w K).card) := by
  have h1 := H.sum_out hP
  have h2 := H.out_add_ins K
  rw [← H.card_rest hw hN]
  suffices 2 * n + n * J₁ ≤ ins E K by omega
  have hw1 : (nb E w ∩ K).card = n := by rw [inter_eq_left.2 hN, H.deg]
  have h3 : ∀ z ∈ nb E w, 1 + J₁ ≤ (nb E z ∩ K).card := fun z hz => by
    rw [mem_nb] at hz
    rw [← H.cod₁ w z hz, add_comm, ← card_insert_of_notMem fun h => H.arc.irr w (mem_nb.1 (mem_inter.1 h).1)]
    refine card_le_card fun y hy => ?_
    rcases mem_insert.1 hy with rfl | h
    · exact mem_inter.2 ⟨mem_nb.2 (H.symm _ _ hz), hw⟩
    · exact mem_inter.2 ⟨(mem_inter.1 h).2, hN (mem_inter.1 h).1⟩
  have h4 := card_nsmul_le_sum _ _ _ h3
  rw [H.deg, smul_eq_mul] at h4
  rw [ins, H.sum_K hw hN, hw1]
  have h5 : n * (1 + J₁) = n + n * J₁ := by ring
  omega

/-- Degree 8: five or six single points do not fit. -/
lemma singles (H8 : n = 8) (hJ : J ≤ 4) (hw : w ∈ K) (hN : nb E w ⊆ K) (hP : Parts E K P)
    (h1 : ∀ C ∈ P, C.card = 1) (hc : P.card = (rest E w K).card) (ht : P.card = 4 ∨ P.card = 5) : False := by
  subst H8
  let A := P.biUnion id
  have hA : A.card = P.card := by
    have h := card_biUnion (s := P) (t := id) fun C hC C' hC' hne =>
      disjoint_left.2 fun x hx hx' => hne (hP.disj C hC C' hC' x hx hx')
    simp only [A, h, id]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
  have mA : ∀ x ∈ A, ∃ C ∈ P, C = {x} := fun x hx => by
    obtain ⟨C, hC, hx⟩ := mem_biUnion.1 hx
    obtain ⟨y, hy⟩ := card_eq_one.1 (h1 C hC)
    refine ⟨C, hC, ?_⟩
    simp only [id, hy, mem_singleton] at hx; rw [hx]; exact hy
  have nA : ∀ x ∈ A, ∀ y, E x y → y ∈ K := fun x hx y hxy => by
    obtain ⟨C, hC, rfl⟩ := mA x hx
    refine (hP.closed _ hC x (mem_singleton_self x) y hxy).resolve_left fun h => ?_
    rw [mem_singleton] at h; subst h; exact H.arc.irr _ hxy
  have KA : ∀ x ∈ A, x ∉ K := fun x hx => by
    obtain ⟨C, hC, rfl⟩ := mA x hx
    exact hP.out _ hC x (mem_singleton_self x)
  have key := H.sq_sum_ind A fun x hx y hy h => KA y hy (nA x hx y h)
  have hs : ∑ u ∈ K.erase w, (nb E u ∩ A).card = 8 * A.card := by
    have e : ∀ u ∈ K.erase w, (nb E u ∩ A).card = ∑ x ∈ A, if E x u then 1 else 0 := fun u _ => by
      rw [← card_filter]
      refine congrArg card (Finset.ext fun x => ?_)
      simp only [mem_inter, mem_nb, mem_filter]
      exact ⟨fun h => ⟨h.2, H.symm _ _ h.1⟩, fun h => ⟨H.symm _ _ h.2, h.1⟩⟩
    rw [sum_congr rfl e, sum_comm, sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul, mul_comm]
    rw [← card_filter, ← H.deg x]
    refine congrArg card (Finset.ext fun u => ?_)
    rw [mem_filter, mem_erase, mem_nb]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, nA x hx u h⟩, h⟩⟩
    rintro rfl
    exact KA x hx (hN (mem_nb.2 (H.symm _ _ h)))
  have hsq : ∑ u ∈ K.erase w, (nb E u ∩ A).card * (nb E u ∩ A).card ≤ ∑ u : V, (nb E u ∩ A).card * (nb E u ∩ A).card :=
    sum_le_sum_of_subset (subset_univ _)
  have hK := H.card_rest hw hN
  have hKe := card_erase_of_mem hw
  have q : ∀ a b : ℕ, (∀ e : ℕ, a * e ≤ e * e + b) → a * (8 * A.card) ≤
      ∑ u ∈ K.erase w, (nb E u ∩ A).card * (nb E u ∩ A).card + (K.erase w).card * b := fun a b h => by
    rw [← hs, mul_sum, ← smul_eq_mul (K.erase w).card, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun u _ => h _
  have hJ2 : J * (A.card * A.card) + 4 * A.card ≤ J * A.card + 4 * (A.card * A.card) := by
    have h : 0 < A.card := by omega
    · have h2 : A.card ≤ A.card * A.card := Nat.le_mul_of_pos_left _ h
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hJ
      rw [hx, hy]; nlinarith
  rcases ht with h | h
  · have h5 := q 5 6 fun e => by
      rcases le_or_gt e 2 with h | h
      · interval_cases e <;> norm_num
      · nlinarith
    rw [hA, h] at key h5 hJ2
    omega
  · have h5 := q 7 12 fun e => by
      rcases le_or_gt e 3 with h | h
      · interval_cases e <;> norm_num
      · nlinarith
    rw [hA, h] at key h5 hJ2
    omega

set_option maxHeartbeats 1000000 in
/-- **The numbers do not allow too many parts**, in the graph of twin pairs. -/
theorem parts_twin (hn : 8 ≤ n) (h3 : n % 3 ≠ 0) (hJ : 4 * J ≤ n + 8) (hJ₁ : 4 * J₁ ≤ n + 8) (hw : w ∈ K)
    (hN : nb E w ⊆ K) (hP : Parts E K P) (hK2 : K.card + 2 ≤ 2 * n) :
    P.card + (P.filter fun C => C.card = 1).card ≤ 2 * (rest E w K).card + 1 := by
  by_contra hcon
  push Not at hcon
  have hK := H.card_rest hw hN
  have hD := H.bound_D₀ hw hN hP
  set t := (rest E w K).card with ht
  set S := P.filter fun C => C.card = 1 with hS
  have hSP : S.card ≤ P.card := card_filter_le _ _
  have hJ2 : 2 ≤ J₁ := by
    obtain ⟨f, R⟩ := H.rot w
    rw [← H.cod₁ w (f 1) (R.at' 1)]
    have : ({f 0, f 2} : Finset V) ⊆ nb E w ∩ nb E (f 1) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.2 ⟨mem_nb.2 (R.at' 0), mem_nb.2 (H.symm _ _ (R.next 0))⟩
      · exact mem_inter.2 ⟨mem_nb.2 (R.at' 2), mem_nb.2 (R.next 1)⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_pair fun h => absurd (R.inj 0 (by omega) 2 (by omega) h) (by norm_num)]
  have hcomp : ∀ C ∈ P, n + 1 ≤ Cᶜ.card := fun C hC =>
    le_trans (by omega) (card_le_card (fun x hx => mem_compl.2 fun h => hP.out C hC x h hx : K ⊆ Cᶜ))
  have pos : ∀ C ∈ P, 1 ≤ C.card := fun C hC => card_pos.2 (hP.ne C hC)
  have cut : ∀ k, 1 ≤ k → 3 * k ≤ n + 3 → ∀ C ∈ P, k ≤ C.card → k * (n + 1 - k) ≤ out E C := fun k h1 h3 C hC h4 =>
    H.out_simple h1 h3 C h4 (by have := hcomp C hC; omega)
  rcases le_or_gt 2 S.card with hS2 | hS2
  · -- two single points: only for `n = 8`
    obtain ⟨C, hC, C', hC', hne⟩ := one_lt_card.1 hS2
    obtain ⟨hC, c1⟩ := mem_filter.1 hC
    obtain ⟨hC', c1'⟩ := mem_filter.1 hC'
    have h4 := H.bound_C hw hN hP hC hC' hne
    rw [← ht] at h4
    have hn8 : n = 8 := by omega
    subst hn8
    have hsum : 8 * S.card + 14 * (P.card - S.card) ≤ ∑ C ∈ P, out E C := by
      rw [← sum_filter_add_sum_filter_not P fun C => C.card = 1]
      have e1 : S.card * 8 ≤ ∑ C ∈ S, out E C := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun C hC => ?_
        have := cut 1 le_rfl (by norm_num) C (mem_filter.1 hC).1 (mem_filter.1 hC).2.ge
        simpa using this
      have e2 : (P.filter fun C => ¬ C.card = 1).card * 14 ≤ ∑ C ∈ P.filter fun C => ¬ C.card = 1, out E C := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun C hC => ?_
        obtain ⟨h1, h2⟩ := mem_filter.1 hC
        have := cut 2 (by norm_num) (by norm_num) C h1 (by have := pos C h1; omega)
        simpa using this
      have e3 := card_filter_add_card_filter_not (s := P) (fun C => C.card = 1)
      rw [← hS] at e3 ⊢
      omega
    obtain ⟨S', hs, hc⟩ := exists_subset_card_eq (by omega : t ≤ S.card)
    refine H.singles rfl (by omega) hw hN (hP.mono (hs.trans (filter_subset _ _)))
      (fun C hC => (mem_filter.1 (hs hC)).2) hc (by omega)
  -- the smallest part
  obtain ⟨C₀, hC₀, hmin⟩ := exists_min_image P card (card_pos.1 (by omega))
  have hB := H.bound_B hw hN hP hC₀
  rw [← ht] at hB
  have S0 : 2 ≤ C₀.card → S.card = 0 := fun h => by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro C hC h1
    have := hmin C hC; omega
  have hC : ∀ C ∈ P.erase C₀, 2 ≤ C.card ∧ 2 * n + 2 ≤ 2 * C.card + 3 * J + t := fun C hC => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hC
    have h4 := H.bound_C hw hN hP h2 hC₀ h1
    have h5 := hmin C h2
    refine ⟨?_, by omega⟩
    by_contra h6
    have := pos C h2
    have := pos C₀ hC₀
    have : ({C, C₀} : Finset (Finset V)) ⊆ S := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact mem_filter.2 ⟨h2, by omega⟩
      · exact mem_filter.2 ⟨hC₀, by omega⟩
    have := card_le_card this
    rw [card_pair h1] at this; omega
  -- `J` may be replaced by its bound
  have H5 : Surf G E n ((n + 8) / 4) J₁ := ⟨H.arc, H.symm, H.cod₁, fun x y h h' =>
    (H.cod x y h h').trans (by omega), H.rot⟩
  have few : ∀ e, e ≤ 1 → t + e = 1 → False := by
    intro e he hte
    have hs := S0 (by omega)
    have hT : n * (n - e - J₁) + (n * (e + J₁)) = n * n := by rw [← mul_add]; congr 1; omega
    have hT2 : n * 2 ≤ n * (e + J₁) := Nat.mul_le_mul_left _ (by omega)
    have key : ∀ C ∈ P, n * (n - e - J₁) < (4 - 2 * e) * out E C := fun C hC => by
      refine H5.out_T (k := n + e - (n + 8) / 4) (by omega) (by omega) ?_ (fun i h1 h2 => ?_) C ?_ ?_
      · have h1 : n ≤ (4 - 2 * e) * (n + e - (n + 8) / 4) := by
          have : e = 0 ∨ e = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have h2 := Nat.mul_le_mul_right n h1
        rw [mul_assoc] at h2; omega
      · have := bigT_all (n := n) (J₁ := J₁) (i := i) he hn hJ2 hJ₁ (by omega) h2
        have e1 : ((n * (n - e - J₁) : ℕ) : ℤ) = n * (n - e - J₁) := by
          push_cast [Nat.cast_sub (by omega : e ≤ n), Nat.cast_sub (by omega : J₁ ≤ n - e)]; ring
        rw [e1]; exact this
      · have := H.bound_B hw hN hP hC; omega
      · have := hcomp C hC; omega
    obtain ⟨P', hs', hc⟩ := exists_subset_card_eq (by omega : 4 - 2 * e ≤ P.card)
    have hD' := H.bound_D₀ hw hN (hP.mono hs')
    rw [← ht] at hD'
    have h4 := sum_le_sum fun C hC => Nat.succ_le_of_lt (key C (hs' hC))
    rw [sum_const, hc, smul_eq_mul, ← mul_sum] at h4
    have h5 := Nat.le_of_mul_le_mul_left h4 (by omega)
    have h6 : n * (n + 1 + t) = n * n + 2 * n - n * e := by
      rw [show n + 1 + t = n + (2 - e) by omega, mul_add, Nat.mul_sub, mul_comm n 2]
      have := Nat.mul_le_mul_left n he
      omega
    rw [mul_add] at hT
    omega
  rcases (by omega : t + 1 = 1 ∨ t + 0 = 1 ∨ 2 ≤ t) with h | h | ht2
  · exact few 1 le_rfl h
  · exact few 0 (by norm_num) h
  have hchk := cutCheck_ok hn h3 ht2 (by omega)
  unfold cutCheck at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hT : n * (n + 1 + t) ≤ n * (n + t - 3) + 2 * n + n * J₁ := by
    have h1 : n * 2 ≤ n * J₁ := Nat.mul_le_mul_left _ hJ2
    have h2 : n * (n + 1 + t) = n * (n + t - 3) + n * 4 := by rw [← mul_add]; congr 1; omega
    omega
  rcases hchk with ⟨h4, h5⟩ | h5
  · set k := min (n + 1 - (n + 8) / 4 - t) ((n + 2) / 3) with hk
    have hs := S0 (by omega)
    have h6 : ∀ C ∈ P, k * (n + 1 - k) ≤ out E C := fun C hC =>
      cut k (by omega) (by omega) C hC (by have := hmin C hC; omega)
    have h7 : P.card * (k * (n + 1 - k)) ≤ ∑ C ∈ P, out E C := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h6
    have h8 := Nat.mul_le_mul_right (k * (n + 1 - k)) (by omega : 2 * t + 2 ≤ P.card)
    omega
  · set k := min (max 2 ((2 * n + 3 - 3 * ((n + 8) / 4) - t) / 2)) ((n + 2) / 3) with hk
    have h6 : ∀ C ∈ P.erase C₀, k * (n + 1 - k) ≤ out E C := fun C hC' =>
      cut k (by omega) (by omega) C (mem_of_mem_erase hC') (by
        have := hC C hC'
        have hJ' : J ≤ (n + 8) / 4 := by omega
        omega)
    have h7 : (P.card - 1) * (k * (n + 1 - k)) ≤ ∑ C ∈ P.erase C₀, out E C := by
      rw [← smul_eq_mul, ← card_erase_of_mem hC₀]; exact card_nsmul_le_sum _ _ _ h6
    have h8 := Nat.mul_le_mul_right (k * (n + 1 - k)) (by omega : 2 * t ≤ P.card - 1)
    have h9 := cut 1 le_rfl (by omega) C₀ hC₀ (pos _ hC₀)
    rw [← add_sum_erase _ _ hC₀] at hD
    simp only [Nat.add_sub_cancel, one_mul] at h9
    omega

end Surf
end VertexLink

#print axioms VertexLink.Surf.parts_twin
