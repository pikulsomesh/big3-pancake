import Tutte.Connectivity
import Mathlib.Algebra.Order.Chebyshev

/-! Counting in an arc-transitive graph whose links are cycles (`lovasz/VERTEX_LINK.md`, section 4).
Nothing here mentions the group that generates the Cayley graph. -/

namespace VertexLink

open Finset
open Classical

variable {V : Type*} [Fintype V]

/-- The neighbours of `x`. -/
noncomputable def nb (E : V → V → Prop) (x : V) : Finset V := univ.filter (E x)

/-- `f` runs once around the neighbours of `z`, and each neighbour is adjacent to the next one. -/
structure Rot (E : V → V → Prop) (m : ℕ) (z : V) (f : ℕ → V) : Prop where
  per : ∀ k, f (k + m) = f k
  inj : ∀ k < m, ∀ k' < m, f k = f k' → k = k'
  at' : ∀ k, E z (f k)
  next : ∀ k, E (f k) (f (k + 1))

/-- An arc-transitive graph of degree `m`: adjacent points have `J₁` common neighbours, others at most `J`,
and the neighbours of each point form a cycle. -/
structure Surf (G : Type*) [Group G] [MulAction G V] (E : V → V → Prop) (m J J₁ : ℕ) : Prop where
  arc : Tutte.ArcTr G E m
  symm : ∀ x y, E x y → E y x
  cod₁ : ∀ x y, E x y → (nb E x ∩ nb E y).card = J₁
  cod : ∀ x y, x ≠ y → ¬ E x y → (nb E x ∩ nb E y).card ≤ J
  rot : ∀ z, ∃ f, Rot E m z f

/-- The number of arcs from `C` to the other points. -/
noncomputable def out (E : V → V → Prop) (C : Finset V) : ℕ := ∑ x ∈ C, (nb E x \ C).card

/-- The number of arcs inside `C`. -/
noncomputable def ins (E : V → V → Prop) (C : Finset V) : ℕ := ∑ x ∈ C, (nb E x ∩ C).card

variable {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop} {m J J₁ : ℕ}

lemma mem_nb {x y : V} : y ∈ nb E x ↔ E x y := by simp [nb]

lemma out_eq (C : Finset V) : out E C = ((C ×ˢ Cᶜ).filter fun p => E p.1 p.2).card := by
  rw [out, card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter]
  refine congrArg card (Finset.ext fun y => ?_)
  simp [mem_nb, and_comm]

namespace Surf
variable (H : Surf G E m J J₁)
include H

lemma deg (x : V) : (nb E x).card = m := H.arc.out x

lemma out_add_ins (C : Finset V) : out E C + ins E C = m * C.card := by
  rw [out, ins, ← sum_add_distrib, sum_congr rfl fun x _ => (card_sdiff_add_card_inter _ _).trans (H.deg x),
    sum_const, smul_eq_mul, mul_comm]

lemma out_compl (C : Finset V) : out E Cᶜ = out E C := by
  rw [out_eq, out_eq]
  refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
  · simp only [mem_filter, mem_product, compl_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm _ _ hp.2⟩
  · simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · simp only [mem_filter, mem_product, compl_compl] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, H.symm _ _ hp.2⟩, rfl⟩

lemma out_smul (g : G) (C : Finset V) : out E (C.image fun x => g • x) = out E C := by
  have hi : ∀ x, g • x ∈ C.image (fun x => g • x) ↔ x ∈ C := fun x => by simp [smul_left_cancel_iff]
  rw [out, sum_image fun x _ y _ h => MulAction.injective g h]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine card_bij (fun y _ => g • y) (fun y hy => ?_) (fun _ _ _ _ h => MulAction.injective g h) fun y hy => ?_
  · rw [mem_sdiff, mem_nb] at hy ⊢
    exact ⟨H.arc.inv g _ _ hy.1, by rw [hi]; exact hy.2⟩
  · rw [mem_sdiff, mem_nb] at hy
    refine ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩
    rw [mem_sdiff, mem_nb, ← hi, smul_inv_smul]
    exact ⟨by have := H.arc.inv g⁻¹ _ _ hy.1; rwa [inv_smul_smul] at this, hy.2⟩

omit H in
lemma out_union (A B : Finset V) : out E (A ∪ B) + out E (A ∩ B) ≤ out E A + out E B := by
  have h : ∀ C : Finset V, out E C = ∑ x : V, ∑ y : V, if x ∈ C ∧ y ∉ C ∧ E x y then 1 else 0 := by
    intro C
    rw [out_eq, ← Finset.sum_product', ← card_filter]
    refine congrArg card (Finset.ext fun p => ?_)
    simp [and_assoc]
  simp only [h, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> by_cases h3 : y ∈ A <;> by_cases h4 : y ∈ B <;>
    by_cases h5 : E x y <;> simp [h1, h2, h3, h4, h5]

lemma out_sdiff (A B : Finset V) : out E (A \ B) + out E (B \ A) ≤ out E A + out E B := by
  have h := out_union (E := E) A Bᶜ
  have e1 : A ∪ Bᶜ = (B \ A)ᶜ := by ext x; simp; tauto
  have e2 : A ∩ Bᶜ = A \ B := by ext x; simp
  rw [e1, e2, H.out_compl, H.out_compl] at h
  omega

/-- **Lemma 1″ of `EVEN.md`** for arcs: a bound for the sets of `k` to `2k - 2` points gives a bound for all sets
with at least `k` points inside and outside. -/
theorem cut_general {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k * m)
    (hsmall : ∀ A : Finset V, k ≤ A.card → A.card + 2 ≤ 2 * k → t ≤ out E A)
    (A : Finset V) (hA : k ≤ A.card) (hA' : k ≤ Aᶜ.card) : t ≤ out E A := by
  by_contra hcon
  push Not at hcon
  let 𝓕 : Finset (Finset V) := univ.filter fun A => k ≤ A.card ∧ k ≤ Aᶜ.card ∧ out E A < t
  let M := Fintype.card V + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => out E A * M + A.card)
    ⟨A, mem_filter.2 ⟨mem_univ _, hA, hA', hcon⟩⟩
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset V, B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset V, k ≤ B.card → k ≤ Bᶜ.card → out E A ≤ out E B ∧
      (B.card < A.card → out E A < out E B) := by
    intro B h1 h2
    by_cases h3 : out E B < t
    · have h4 := hmin B (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
      have h5 := hlt B
      have h6 := hlt A
      constructor
      · by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        rw [Nat.succ_mul] at this
        omega
      · intro h8
        by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        omega
    · exact ⟨by omega, fun _ => by omega⟩
  have hcc := card_add_card_compl A
  have hAc : A.card ≤ Aᶜ.card := by
    by_contra h
    have := (hle Aᶜ k2 (by rwa [compl_compl])).2 (by omega)
    rw [H.out_compl] at this
    omega
  have hsize : 2 * k ≤ A.card + 1 := by
    by_contra h
    have := hsmall A k1 (by omega)
    omega
  -- translates are equal or disjoint
  have htr : ∀ x : G, (∃ p, p ∈ A ∧ p ∈ A.image fun p => x • p) → (A.image fun p => x • p) = A := by
    rintro x ⟨p, hp, hp'⟩
    by_contra hne
    set B := A.image fun p => x • p with hB
    have hBc : B.card = A.card := card_image_of_injective _ (MulAction.injective x)
    have hBcr : out E B = out E A := H.out_smul x A
    have c1 := card_union_add_card_inter A B
    have c2 := card_sdiff_add_card_inter A B
    have c3 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at c3
    have c5 : (A ∩ B).card < A.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hBc.le).symm
    have comp : ∀ C : Finset V, C ⊆ A → k ≤ Cᶜ.card := fun C hC =>
      k2.trans (card_le_card (compl_subset_compl.2 hC))
    by_cases h3 : k ≤ (A ∩ B).card
    · have s1 := out_union (E := E) A B
      have s2 := (hle (A ∩ B) h3 (comp _ inter_subset_left)).2 c5
      have c6 := card_add_card_compl (A ∪ B)
      have s3 := (hle (A ∪ B) (by omega) (by omega)).1
      omega
    · have s1 := H.out_sdiff A B
      have c4 : 0 < (A ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
      have s2 := (hle (A \ B) (by omega) (comp _ sdiff_subset)).2 (by omega)
      have s3 := (hle (B \ A) (by omega) (by
        refine k1.trans (card_le_card fun q hq => ?_)
        rw [mem_compl, mem_sdiff]; tauto)).2 (by omega)
      omega
  by_cases hin : ∃ p ∈ A, ∃ q ∈ A, E p q
  · -- then `A` is everything
    obtain ⟨p, hp, q, hq, hpq⟩ := hin
    obtain ⟨y, hy⟩ := H.arc.conn A ⟨p, hp⟩ (by
      rintro rfl
      rw [compl_univ, card_empty] at k2; omega)
    obtain ⟨hyA, x, hx, hxy⟩ := Tutte.mem_bdry.1 hy
    obtain ⟨g, rfl, rfl⟩ := H.arc.tr p q x y hpq hxy
    have := htr g ⟨_, hx, mem_image_of_mem _ hp⟩
    exact hyA (this ▸ mem_image_of_mem _ hq)
  · push Not at hin
    have : ins E A = 0 := sum_eq_zero fun x hx => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_inter, mem_nb] at hy
      exact hin x hx y hy.2 hy.1
    have h1 := H.out_add_ins A
    have := Nat.mul_le_mul_right m k1
    rw [mul_comm m] at h1
    omega

/-- **(E)** The arcs inside a set `C` of `n` points: `S² ≤ n(S(1 + J₁ - J) + n(n-1)J)`. -/
lemma ins_sq (C : Finset V) : ins E C * ins E C + C.card * J * ins E C + C.card * C.card * J ≤
    C.card * (1 + J₁) * ins E C + C.card * C.card * C.card * J := by
  set n := C.card with hn
  set S := ins E C with hS
  have h1 : S * S ≤ n * ∑ u ∈ C, (nb E u ∩ C).card * (nb E u ∩ C).card := by
    have := sq_sum_le_card_mul_sum_sq (s := C) (f := fun u => (nb E u ∩ C).card)
    simp only [pow_two, Nat.cast_id] at this
    exact this
  have h2 : ∑ u ∈ C, (nb E u ∩ C).card * (nb E u ∩ C).card ≤
      ∑ x ∈ C, ∑ y ∈ C, (nb E x ∩ nb E y ∩ C).card := by
    have e : ∀ u ∈ C, (nb E u ∩ C).card * (nb E u ∩ C).card =
        ∑ x ∈ C, ∑ y ∈ C, if u ∈ nb E x ∩ nb E y then 1 else 0 := fun u _ => by
      have h3 : (nb E u ∩ C).card = ∑ x ∈ C, if u ∈ nb E x then 1 else 0 := by
        rw [← card_filter]
        refine congrArg card (Finset.ext fun x => ?_)
        simp only [mem_inter, mem_nb, mem_filter]
        exact ⟨fun h => ⟨h.2, H.symm _ _ h.1⟩, fun h => ⟨H.symm _ _ h.2, h.1⟩⟩
      rw [h3, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h4 : u ∈ nb E x <;> by_cases h5 : u ∈ nb E y <;> simp [h4, h5]
    rw [sum_congr rfl e, sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← card_filter]
    exact card_le_card fun u hu => mem_inter.2 ⟨(mem_filter.1 hu).2, (mem_filter.1 hu).1⟩
  have h3 : ∑ x ∈ C, ∑ y ∈ C, (nb E x ∩ nb E y ∩ C).card + J * S + J * n ≤ S + J₁ * S + J * (n * n) := by
    have e1 : J * n = ∑ x ∈ C, ∑ y ∈ C, if x = y then J else 0 := by
      rw [sum_congr rfl fun x hx => (by simp [hx] : (∑ y ∈ C, if x = y then J else 0) = J), sum_const,
        smul_eq_mul, mul_comm]
    have e2 : S = ∑ x ∈ C, ∑ y ∈ C, if x = y then (nb E x ∩ C).card else 0 :=
      sum_congr rfl fun x hx => by simp [hx]
    have e3 : ∀ j : ℕ, j * S = ∑ x ∈ C, ∑ y ∈ C, if E x y then j else 0 := fun j => by
      rw [hS, ins, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      congr 2; ext y; simp [mem_nb, and_comm]
    have e4 : J * (n * n) = ∑ x ∈ C, ∑ y ∈ C, J := by simp only [sum_const, smul_eq_mul]; ring
    rw [e1, e3, e3, e4]
    conv_rhs => rw [e2]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy
      have := H.arc.irr x
      simp [this]
    · have h5 : (nb E x ∩ nb E y ∩ C).card ≤ (nb E x ∩ nb E y).card := card_le_card inter_subset_left
      by_cases h4 : E x y
      · have := H.cod₁ x y h4
        simp only [hxy, h4, ite_true, ite_false]; omega
      · have := H.cod x y hxy h4
        simp only [hxy, h4, ite_false]; omega
  have h4 := Nat.mul_le_mul_left n (h2.trans (le_refl _))
  have h5 := Nat.mul_le_mul_left n h3
  nlinarith

end Surf

omit [Fintype V] in
lemma Rot.shift {z : V} {f : ℕ → V} (R : Rot E m z f) (s : ℕ) : Rot E m z fun k => f (k + s) where
  per k := by rw [add_right_comm]; exact R.per _
  inj k hk k' hk' h := by
    have hm : 0 < m := by omega
    have e : ∀ k, f k = f (k % m) := fun k => by
      conv_lhs => rw [← Nat.mod_add_div k m]
      induction k / m with
      | zero => rw [mul_zero, add_zero]
      | succ n ih => rw [Nat.mul_succ, ← add_assoc, R.per, ih]
    rw [e (k + s), e (k' + s)] at h
    have h1 := R.inj _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) h
    have h2 : k ≡ k' [MOD m] := Nat.ModEq.add_right_cancel' s h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
  at' k := R.at' _
  next k := by rw [add_right_comm]; exact R.next _

/-- The set `Z` of Lemma 1: `w`, its neighbours, and three points that follow each other around `z₀`. -/
structure Pocket (E : V → V → Prop) (m : ℕ) (w z₀ : V) (g : ℕ → V) : Prop where
  wz : E w z₀
  rot : Rot E m z₀ g
  off : ∀ k < 3, g k ≠ w ∧ ¬ E w (g k)

/-- Disjoint nonempty sets outside `K`, whose neighbours are in the set itself or in `K`. -/
structure Parts (E : V → V → Prop) (K : Finset V) (P : Finset (Finset V)) : Prop where
  ne : ∀ C ∈ P, C.Nonempty
  out : ∀ C ∈ P, ∀ x ∈ C, x ∉ K
  disj : ∀ C ∈ P, ∀ C' ∈ P, ∀ x, x ∈ C → x ∈ C' → C = C'
  closed : ∀ C ∈ P, ∀ x ∈ C, ∀ y, E x y → y ∈ C ∨ y ∈ K

namespace Surf
variable (H : Surf G E m J J₁)
include H

lemma rot_mem {z : V} {f : ℕ → V} (R : Rot E m z f) : (range m).image f = nb E z := by
  refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hy; exact mem_nb.2 (R.at' k)
  · rw [H.deg, card_image_of_injOn, card_range]
    exact fun k hk k' hk' h => R.inj k (by simpa using hk) k' (by simpa using hk') h

omit H in
/-- The sets at `z`: each of them follows a point of `K` on the way around `z`. -/
lemma parts_exits {K : Finset V} {P : Finset (Finset V)} (hP : Parts E K P) (hsym : ∀ x y, E x y → E y x)
    {z w : V} {f : ℕ → V} (R : Rot E m z f) (hm : 0 < m) (hw : ∃ k < m, f k = w) (hwK : w ∈ K)
    (hf : ∀ y, E z y → ∃ k < m, f k = y) :
    (P.filter fun C => ∃ x ∈ C, E z x).card ≤ ((range m).filter fun k => f k ∈ K ∧ f (k + 1) ∉ K).card := by
  have key : ∀ C ∈ P.filter fun C => ∃ x ∈ C, E z x, ∃ k < m, f k ∈ K ∧ f (k + 1) ∈ C := by
    intro C hC
    obtain ⟨hC, x, hx, hzx⟩ := mem_filter.1 hC
    by_contra hcon
    push Not at hcon
    have per : ∀ k, f k = f (k % m) := fun k => by
      conv_lhs => rw [← Nat.mod_add_div k m]
      induction k / m with
      | zero => rw [mul_zero, add_zero]
      | succ n ih => rw [Nat.mul_succ, ← add_assoc, R.per, ih]
    have back : ∀ k, f (k + 1) ∈ C → f k ∈ C := fun k hk => by
      refine (hP.closed C hC _ hk _ (hsym _ _ (R.next k))).resolve_right fun h => ?_
      refine hcon (k % m) (Nat.mod_lt _ hm) (by rwa [← per]) ?_
      rwa [per, Nat.mod_add_mod, ← per]
    have down : ∀ n k, f (k + n) ∈ C → f k ∈ C := by
      intro n
      induction n with
      | zero => exact fun k h => h
      | succ n ih => exact fun k h => ih k (back _ h)
    obtain ⟨i, hi, rfl⟩ := hf x hzx
    obtain ⟨k, hk, rfl⟩ := hw
    rw [← R.per i] at hx
    exact hP.out C hC _ (down (i + m - k) k (by rwa [show k + (i + m - k) = i + m by omega])) hwK
  choose! k hk using key
  refine card_le_card_of_injOn k (fun C hC => ?_) fun C hC C' hC' h => ?_
  · obtain ⟨h1, h2, h3⟩ := hk C hC
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨h1, h2, hP.out C (mem_filter.1 hC).1 _ h3⟩
  · have h1 := (hk C hC).2.2
    rw [h] at h1
    exact hP.disj C (mem_filter.1 hC).1 C' (mem_filter.1 hC').1 _ h1 (hk C' hC').2.2

section Bounds
variable {w z₀ : V} {g : ℕ → V} {K : Finset V} {P : Finset (Finset V)} (hm : 8 ≤ m) (Q : Pocket E m w z₀ g)
  (hw : w ∈ K) (hN : nb E w ⊆ K) (hg : ∀ k < 3, g k ∈ K) (hP : Parts E K P)

/-- The points of `K` other than `w` and its neighbours. -/
noncomputable def rest (E : V → V → Prop) (w : V) (K : Finset V) : Finset V := (K.erase w) \ nb E w

omit H in
lemma mem_rest {x : V} : x ∈ rest E w K ↔ x ∈ K ∧ x ≠ w ∧ ¬ E w x := by
  rw [rest, mem_sdiff, mem_erase, mem_nb]; tauto

include hw hN in
lemma card_rest : K.card = m + 1 + (rest E w K).card := by
  have h1 : nb E w ⊆ K.erase w := fun x hx => mem_erase.2 ⟨by
    rintro rfl; exact H.arc.irr _ (mem_nb.1 hx), hN hx⟩
  have h2 := card_sdiff_add_card_eq_card h1
  rw [H.deg] at h2
  have h3 := card_erase_add_one hw
  rw [rest]; omega

/-- A sum over `K` splits. -/
lemma sum_K (hw : w ∈ K) (hN : nb E w ⊆ K) (φ : V → ℕ) :
    ∑ x ∈ K, φ x = φ w + ∑ x ∈ nb E w, φ x + ∑ x ∈ rest E w K, φ x := by
  have h1 : nb E w ⊆ K.erase w := fun x hx => mem_erase.2 ⟨by
    rintro rfl; exact H.arc.irr _ (mem_nb.1 hx), hN hx⟩
  rw [← add_sum_erase _ _ hw, ← sum_sdiff h1, rest]; ring

include hw hN hP in
/-- A point of a part: not `w`, not next to `w`, and its neighbours. -/
lemma nb_part {C : Finset V} (hC : C ∈ P) {x : V} (hx : x ∈ C) :
    m + 1 ≤ C.card + J + (nb E x ∩ rest E w K).card := by
  have hxK := hP.out C hC x hx
  have hxw : w ≠ x := by rintro rfl; exact hxK hw
  have hwx : ¬ E w x := fun h => hxK (hN (mem_nb.2 h))
  have h1 := H.cod w x hxw hwx
  have h2 : nb E x ⊆ (C.erase x) ∪ ((nb E w ∩ nb E x) ∪ (nb E x ∩ rest E w K)) := by
    intro y hy
    rw [mem_nb] at hy
    simp only [mem_union, mem_erase, mem_inter, mem_nb, mem_rest]
    rcases hP.closed C hC x hx y hy with h | h
    · exact Or.inl ⟨by rintro rfl; exact H.arc.irr _ hy, h⟩
    · by_cases h3 : E w y
      · exact Or.inr (Or.inl ⟨h3, hy⟩)
      · refine Or.inr (Or.inr ⟨hy, h, ?_, h3⟩)
        rintro rfl; exact hwx (H.symm _ _ hy)
  have h3 := card_le_card h2
  have h4 := card_union_le (C.erase x) ((nb E w ∩ nb E x) ∪ (nb E x ∩ rest E w K))
  have h5 := card_union_le (nb E w ∩ nb E x) (nb E x ∩ rest E w K)
  have h6 := card_erase_add_one hx
  rw [H.deg] at h3
  omega

include hw hN hP in
/-- **(B)** -/
lemma bound_B {C : Finset V} (hC : C ∈ P) : m + 1 ≤ C.card + J + (rest E w K).card := by
  obtain ⟨x, hx⟩ := hP.ne C hC
  have := H.nb_part hw hN hP hC hx
  have := card_le_card (inter_subset_right : nb E x ∩ rest E w K ⊆ _)
  omega

include hw hN hP in
/-- **(C)** -/
lemma bound_C {C C' : Finset V} (hC : C ∈ P) (hC' : C' ∈ P) (hne : C ≠ C') :
    2 * m + 2 ≤ C.card + C'.card + 3 * J + (rest E w K).card := by
  obtain ⟨x, hx⟩ := hP.ne C hC
  obtain ⟨y, hy⟩ := hP.ne C' hC'
  have h1 := H.nb_part hw hN hP hC hx
  have h2 := H.nb_part hw hN hP hC' hy
  have hxy : x ≠ y := by rintro rfl; exact hne (hP.disj C hC C' hC' _ hx hy)
  have hE : ¬ E x y := fun h => (hP.closed C hC x hx y h).elim
    (fun h => hne (hP.disj C hC C' hC' _ h hy)) (hP.out C' hC' y hy)
  have h3 := H.cod x y hxy hE
  have h4 := card_union_add_card_inter (nb E x ∩ rest E w K) (nb E y ∩ rest E w K)
  have h5 := card_le_card (union_subset inter_subset_right inter_subset_right :
    nb E x ∩ rest E w K ∪ nb E y ∩ rest E w K ⊆ _)
  have h6 : (nb E x ∩ rest E w K ∩ (nb E y ∩ rest E w K)).card ≤ (nb E x ∩ nb E y).card :=
    card_le_card fun u hu => by simp only [mem_inter] at hu ⊢; tauto
  omega

include hP in
/-- The arcs that leave the parts end in `K`. -/
lemma sum_out : ∑ C ∈ P, out E C ≤ out E K := by
  have h1 : ∀ C ∈ P, out E C = ∑ x ∈ C, (nb E x ∩ K).card := fun C hC => by
    refine sum_congr rfl fun x hx => congrArg card (Finset.ext fun y => ?_)
    rw [mem_sdiff, mem_inter, mem_nb]
    exact ⟨fun h => ⟨h.1, (hP.closed C hC x hx y h.1).resolve_left h.2⟩, fun h =>
      ⟨h.1, fun h' => hP.out C hC y h' h.2⟩⟩
  rw [sum_congr rfl h1, ← H.out_compl K, out, ← sum_biUnion]
  · refine (sum_le_sum_of_subset (t := Kᶜ) fun x hx => ?_).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    · obtain ⟨C, hC, hx⟩ := mem_biUnion.1 hx
      exact mem_compl.2 (hP.out C hC x hx)
    · refine congrArg card (Finset.ext fun y => ?_)
      simp
  · intro C hC C' hC' hne
    exact disjoint_left.2 fun x hx hx' => hne (hP.disj C hC C' hC' x hx hx')

include hm Q hw hN hg hP in
/-- **(D)** -/
lemma bound_D : ∑ C ∈ P, out E C + 2 * m + m * J₁ + 10 ≤ m * (m + 1 + (rest E w K).card) := by
  have h1 := H.sum_out hP
  have h2 := H.out_add_ins K
  rw [← H.card_rest hw hN]
  suffices 2 * m + m * J₁ + 10 ≤ ins E K by omega
  have g3 : ∀ k < 3, g k ∈ rest E w K := fun k hk =>
    mem_rest.2 ⟨hg k hk, (Q.off k hk).1, (Q.off k hk).2⟩
  have gne : ∀ i < 3, ∀ j < 3, i ≠ j → g i ≠ g j := fun i hi j hj h h' =>
    h (Q.rot.inj i (by omega) j (by omega) h')
  have hw1 : (nb E w ∩ K).card = m := by rw [inter_eq_left.2 hN, H.deg]
  -- neighbours of `w`
  have h3 : ∀ z ∈ nb E w, 1 + J₁ + (nb E z ∩ rest E w K).card ≤ (nb E z ∩ K).card := fun z hz => by
    rw [mem_nb] at hz
    have e := H.cod₁ w z hz
    have e1 : insert w (nb E w ∩ nb E z) ∪ nb E z ∩ rest E w K ⊆ nb E z ∩ K := by
      intro y hy
      simp only [mem_union, mem_insert, mem_inter, mem_nb, mem_rest] at hy ⊢
      rcases hy with (rfl | h) | h
      · exact ⟨H.symm _ _ hz, hw⟩
      · exact ⟨h.2, hN (mem_nb.2 h.1)⟩
      · exact ⟨h.1, h.2.1⟩
    refine le_trans (le_of_eq ?_) (card_le_card e1)
    rw [card_union_of_disjoint, card_insert_of_notMem, e, add_comm 1]
    · exact fun h => H.arc.irr w (mem_nb.1 (mem_inter.1 h).1)
    · refine disjoint_left.2 fun y hy hy' => ?_
      simp only [mem_insert, mem_inter, mem_nb, mem_rest] at hy hy'
      tauto
  have h4 : 3 ≤ (nb E z₀ ∩ rest E w K).card := by
    have : ({g 0, g 1, g 2} : Finset V) ⊆ nb E z₀ ∩ rest E w K := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;>
        exact mem_inter.2 ⟨mem_nb.2 (Q.rot.at' _), g3 _ (by norm_num)⟩
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_eq_three.2 ⟨_, _, _, gne 0 (by norm_num) 1 (by norm_num) (by norm_num),
      gne 0 (by norm_num) 2 (by norm_num) (by norm_num), gne 1 (by norm_num) 2 (by norm_num) (by norm_num), rfl⟩]
  have h5 : m * (1 + J₁) + 3 ≤ ∑ z ∈ nb E w, (nb E z ∩ K).card := by
    refine le_trans ?_ (sum_le_sum h3)
    rw [sum_add_distrib, sum_const, H.deg, smul_eq_mul]
    have := single_le_sum (f := fun z => (nb E z ∩ rest E w K).card) (fun _ _ => Nat.zero_le _)
      (mem_nb.2 Q.wz)
    omega
  -- the three points
  have adj : ∀ x y, E x y → y ∈ rest E w K → x ∈ rest E w K → y ∈ nb E x ∩ K := fun x y h hy _ =>
    mem_inter.2 ⟨mem_nb.2 h, (mem_rest.1 hy).1⟩
  have zK : ∀ k < 3, z₀ ∈ nb E (g k) ∩ K := fun k hk =>
    mem_inter.2 ⟨mem_nb.2 (H.symm _ _ (Q.rot.at' k)), hN (mem_nb.2 Q.wz)⟩
  have zg : ∀ k < 3, z₀ ≠ g k := fun k hk h => (Q.off k hk).2 (h ▸ Q.wz)
  have a01 := Q.rot.next 0
  have a12 := Q.rot.next 1
  have g0 := g3 0 (by norm_num)
  have g1 := g3 1 (by norm_num)
  have g2 := g3 2 (by norm_num)
  have c0 : 2 ≤ (nb E (g 0) ∩ K).card := by
    refine le_trans (le_of_eq ?_) (card_le_card (insert_subset (zK 0 (by norm_num))
      (singleton_subset_iff.2 (adj _ _ a01 g1 g0))))
    rw [card_pair (zg 1 (by norm_num))]
  have c2 : 2 ≤ (nb E (g 2) ∩ K).card := by
    refine le_trans (le_of_eq ?_) (card_le_card (insert_subset (zK 2 (by norm_num))
      (singleton_subset_iff.2 (adj _ _ (H.symm _ _ a12) g1 g2))))
    rw [card_pair (zg 1 (by norm_num))]
  have c1 : 3 ≤ (nb E (g 1) ∩ K).card := by
    refine le_trans (le_of_eq ?_) (card_le_card (insert_subset (zK 1 (by norm_num))
      (insert_subset (adj _ _ (H.symm _ _ a01) g0 g1) (singleton_subset_iff.2 (adj _ _ a12 g2 g1)))))
    rw [card_eq_three.2 ⟨_, _, _, zg 0 (by norm_num), zg 2 (by norm_num),
      gne 0 (by norm_num) 2 (by norm_num) (by norm_num), rfl⟩]
  have h6 : 7 ≤ ∑ x ∈ rest E w K, (nb E x ∩ K).card := by
    have : ({g 0, g 1, g 2} : Finset V) ⊆ rest E w K := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    refine le_trans ?_ (sum_le_sum_of_subset this)
    rw [sum_insert, sum_pair (gne 1 (by norm_num) 2 (by norm_num) (by norm_num))]
    · omega
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨gne 0 (by norm_num) 1 (by norm_num) (by norm_num), gne 0 (by norm_num) 2 (by norm_num) (by norm_num)⟩
  rw [ins, H.sum_K hw hN, hw1]
  nlinarith

include hm Q hw hN hg hP in
/-- **(G)**, with the numbers of neighbours of the parts. -/
lemma bound_G' : ∑ C ∈ P, (Tutte.bdry E C).card + 2 + m ≤
    m * J₁ + (rest E w K).card * J + (rest E w K).card * P.card := by
  have hm0 : 0 < m := by omega
  have h2 : ∀ C ∈ P, Tutte.bdry E C ⊆ K := fun C hC y hy => by
    obtain ⟨h1, x, hx, h⟩ := Tutte.mem_bdry.1 hy
    exact (hP.closed C hC x hx y h).resolve_left h1
  let κ : V → ℕ := fun z => (P.filter fun C => ∃ x ∈ C, E z x).card
  have h3 : ∑ C ∈ P, (Tutte.bdry E C).card ≤ ∑ z ∈ K, κ z := by
    have e : ∀ C ∈ P, (Tutte.bdry E C).card = ∑ z ∈ K, if z ∈ Tutte.bdry E C then 1 else 0 :=
      fun C hC => by
        rw [← card_filter]
        exact congrArg card (Finset.ext fun z => by
          rw [mem_filter]; exact ⟨fun h => ⟨h2 C hC h, h⟩, fun h => h.2⟩)
    rw [sum_congr rfl e, sum_comm]
    refine sum_le_sum fun z _ => ?_
    rw [← card_filter]
    refine card_le_card fun C hC => ?_
    obtain ⟨h4, h5⟩ := mem_filter.1 hC
    obtain ⟨-, x, hx, h⟩ := Tutte.mem_bdry.1 h5
    exact mem_filter.2 ⟨h4, x, hx, H.symm _ _ h⟩
  have hκw : κ w = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro C hC ⟨x, hx, h⟩
    exact hP.out C hC x hx (hN (mem_nb.2 h))
  have hκr : ∑ z ∈ rest E w K, κ z ≤ (rest E w K).card * P.card := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun z _ => card_filter_le _ _
  -- the exits at a neighbour of `w`
  have split : ∀ z f, Rot E m z f → κ z ≤ ((range m).filter fun k => f k ∈ K ∧ f (k + 1) ∉ K).card →
      ∀ I : Finset ℕ, (∀ k ∈ I, k < m ∧ f k ∈ K ∧ f (k + 1) ∈ K) → κ z + I.card ≤ (nb E z ∩ K).card := by
    intro z f R h I hI
    have e : (nb E z ∩ K).card = ((range m).filter fun k => f k ∈ K).card := by
      rw [← H.rot_mem R]
      have : ((range m).filter fun k => f k ∈ K).image f = (range m).image f ∩ K := by
        ext y; simp only [mem_image, mem_filter, mem_inter]
        constructor
        · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨k, h1, rfl⟩, h2⟩
        · rintro ⟨⟨k, h1, rfl⟩, h2⟩; exact ⟨k, ⟨h1, h2⟩, rfl⟩
      rw [← this, card_image_of_injOn]
      intro k hk k' hk' h
      simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hk hk'
      exact R.inj k hk.1 k' hk'.1 h
    rw [e]
    refine (Nat.add_le_add_right h _).trans ?_
    rw [← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun k hk => ?_) fun k hk => ?_)
      · obtain ⟨h1, h2, -⟩ := mem_filter.1 hk; exact mem_filter.2 ⟨h1, h2⟩
      · obtain ⟨h1, h2, -⟩ := hI k hk; exact mem_filter.2 ⟨mem_range.2 h1, h2⟩
    · exact disjoint_left.2 fun k hk hk' => (mem_filter.1 hk).2.2 (hI k hk').2.2
  have surj : ∀ z f, Rot E m z f → ∀ y, E z y → ∃ k < m, f k = y := fun z f R y hy => by
    have := mem_nb.2 hy
    rw [← H.rot_mem R] at this
    obtain ⟨k, hk, h⟩ := mem_image.1 this
    exact ⟨k, mem_range.1 hk, h⟩
  have ex : ∀ z ∈ nb E w, ∀ f, Rot E m z f →
      κ z ≤ ((range m).filter fun k => f k ∈ K ∧ f (k + 1) ∉ K).card := fun z hz f R =>
    parts_exits hP H.symm R hm0 (surj z f R w (H.symm _ _ (mem_nb.1 hz))) hw (surj z f R)
  have next : ∀ z f k, Rot E m z f → f (k + 1) = w → f k ∈ K ∧ f (k + 2) ∈ K := fun z f k R h =>
    ⟨hN (mem_nb.2 (H.symm _ _ (h ▸ R.next k))), hN (mem_nb.2 (h ▸ R.next (k + 1)))⟩
  have h4 : ∀ z ∈ nb E w, κ z + 2 ≤ (nb E z ∩ K).card := fun z hz => by
    obtain ⟨f, R⟩ := H.rot z
    obtain ⟨k, hk, h⟩ := surj z f R w (H.symm _ _ (mem_nb.1 hz))
    have R' := R.shift (k + m - 1)
    have h' : f (0 + 1 + (k + m - 1)) = w := by
      rw [show 0 + 1 + (k + m - 1) = k + m by omega, R.per, h]
    obtain ⟨n1, n2⟩ := next z _ 0 R' h'
    refine split z _ R' (ex z hz _ R') {0, 1} fun i hi => ?_
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨hm0, n1, by simp only [h', hw]⟩
    · exact ⟨by omega, by simp only [zero_add] at h' ⊢; rw [h']; exact hw, n2⟩
  have h5 : κ z₀ + 4 ≤ (nb E z₀ ∩ K).card := by
    obtain ⟨k, hk, h⟩ := surj z₀ g Q.rot w (H.symm _ _ Q.wz)
    have hk3 : 3 ≤ k := by
      by_contra h3
      exact (Q.off k (by omega)).1 h
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n1, n2⟩ := next z₀ g i Q.rot h
    refine le_trans (le_of_eq ?_) (split z₀ g Q.rot (ex z₀ (mem_nb.2 Q.wz) g Q.rot) {0, 1, i, i + 1} fun k hk => ?_)
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (by omega)]
      · simp only [mem_insert, mem_singleton]; omega
      · simp only [mem_insert, mem_singleton]; omega
    · simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨hm0, hg 0 (by norm_num), hg 1 (by norm_num)⟩
      · exact ⟨by omega, hg 1 (by norm_num), hg 2 (by norm_num)⟩
      · exact ⟨by omega, n1, by rw [h]; exact hw⟩
      · exact ⟨hk, by rw [h]; exact hw, n2⟩
  -- the neighbours of `z` in `K`
  have h6 : ∀ z ∈ nb E w, (nb E z ∩ K).card ≤ 1 + J₁ + (nb E z ∩ rest E w K).card := fun z hz => by
    have e := H.cod₁ w z (mem_nb.1 hz)
    have e1 : nb E z ∩ K ⊆ insert w (nb E w ∩ nb E z) ∪ nb E z ∩ rest E w K := by
      intro y hy
      simp only [mem_union, mem_insert, mem_inter, mem_nb, mem_rest] at hy ⊢
      tauto
    have := card_le_card e1
    have := card_union_le (insert w (nb E w ∩ nb E z)) (nb E z ∩ rest E w K)
    have := card_insert_le w (nb E w ∩ nb E z)
    omega
  have h7 : ∑ z ∈ nb E w, (nb E z ∩ rest E w K).card ≤ (rest E w K).card * J := by
    have e : ∀ z ∈ nb E w, (nb E z ∩ rest E w K).card = ∑ u ∈ rest E w K, if E z u then 1 else 0 :=
      fun z _ => by
        rw [← card_filter]
        exact congrArg card (Finset.ext fun u => by simp [mem_nb, and_comm])
    rw [sum_congr rfl e, sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun u hu => ?_
    obtain ⟨-, h1, h2⟩ := mem_rest.1 hu
    refine le_trans ?_ (H.cod w u h1.symm h2)
    rw [← card_filter]
    refine card_le_card fun z hz => ?_
    obtain ⟨h3, h4⟩ := mem_filter.1 hz
    exact mem_inter.2 ⟨h3, mem_nb.2 (H.symm _ _ h4)⟩
  have h8 : ∑ z ∈ nb E w, κ z + 2 * m + 2 ≤ ∑ z ∈ nb E w, (nb E z ∩ K).card := by
    have hz := mem_nb.2 Q.wz
    rw [← add_sum_erase _ _ hz, ← add_sum_erase (nb E w) (fun z => (nb E z ∩ K).card) hz]
    have := sum_le_sum fun z (h : z ∈ (nb E w).erase z₀) => h4 z (mem_of_mem_erase h)
    rw [sum_add_distrib, sum_const, card_erase_of_mem hz, H.deg, smul_eq_mul] at this
    omega
  have h9 := sum_le_sum h6
  rw [sum_add_distrib, sum_const, H.deg, smul_eq_mul] at h9
  rw [H.sum_K hw hN, hκw] at h3
  nlinarith

include hm Q hw hN hg hP in
/-- **(G)** -/
lemma bound_G : P.card * m + 2 + m ≤ m * J₁ + (rest E w K).card * J + (rest E w K).card * P.card := by
  -- a part has at least `m` neighbours in `K`
  have h1 : ∀ C ∈ P, m ≤ (Tutte.bdry E C).card := fun C hC =>
    H.arc.connectivity C (hP.ne C hC) ⟨w, Tutte.mem_far.2 ⟨fun h => hP.out C hC _ h hw, fun x hx h =>
      hP.out C hC x hx (hN (mem_nb.2 (H.symm _ _ h)))⟩⟩
  have h2 := card_nsmul_le_sum _ _ _ h1
  rw [smul_eq_mul] at h2
  have := H.bound_G' hm Q hw hN hg hP
  omega

end Bounds

end Surf
end VertexLink
