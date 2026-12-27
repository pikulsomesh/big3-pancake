import EvenOverlap.Central

/-! The two cycles over a pair of neighbours of `D`, second part: the elements of each of the two sets
of `Central.lean` lie on one cycle. -/

namespace EvenOverlap

universe u

open Finset HardCase TheoremD Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n)
include H R I


/-- The edges of one segment. -/
lemma seg {x : G} (hx : x ∈ D) (i : ℤ) (t : ℕ) (ht : (t : ℤ) < n) :
    Re a b c D (x * a * (c * b) ^ (n * i)) (x * a * (c * b) ^ (n * i + t)) := by
  have hn := R.pos
  induction t with
  | zero => simp only [Nat.cast_zero, add_zero]; exact .refl _
  | succ t ih =>
    refine (ih (by push_cast at ht; omega)).trans ?_
    have h1 := step_c H I (xs_notMem H hx (n * i + t))
    have h2 : ¬ ((1 : G) : G ⧸ D) ∈ tri a b D (x * a * (c * b) ^ (n * i + t) * c) := by
      rw [tog' H R hx, add_assoc, dvd_add_right (Dvd.intro _ rfl)]
      intro h
      have := Int.le_of_dvd (by omega) h
      push_cast at ht; omega
    have h3 := step_b H I h2
    refine h1.trans ?_
    convert h3 using 1
    rw [mul_assoc (x * a), mul_assoc (x * a), sc' H]; push_cast; rw [add_assoc]

/-- An element is on the cycle of the first element of its segment. -/
lemma to_start {x g : G} (hx : x ∈ D) {j : ℤ} (h : Seg a b c x g j) :
    Re a b c D (x * a * (c * b) ^ (n * (j / n))) g := by
  have hn := R.pos
  have h1 := Int.emod_add_mul_ediv j n
  have h2 := Int.emod_nonneg j hn.ne'
  have h3 := Int.emod_lt_of_pos j hn
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h2
  have h4 := seg H I R hx (j / n) t (by omega)
  rw [← ht, add_comm, h1] at h4
  rcases h with rfl | rfl
  · exact h4
  · exact h4.trans (step_c H I (xs_notMem H hx j))

/-- the end of the segment before `n i` -/
lemma to_end {x : G} (hx : x ∈ D) (i : ℤ) :
    Re a b c D (x * a * (c * b) ^ (n * (i - 1))) (x * a * (c * b) ^ (n * i) * b) := by
  have hn := R.pos
  have h := to_start H I R hx (j := n * i - 1) (Or.inr rfl)
  rw [div_mul_pred hn] at h
  rwa [mul_assoc _ _ c, ← sc H, ← mul_assoc] at h

/-- Between the two points through `D`, from the start of an even segment. -/
lemma even_link {x : G} (hx : x ∈ D) (i : ℤ) :
    Re a b c D (x * a * (c * b) ^ (n * (2 * i))) (x * b * a * (c * b) ^ (n * (2 * -i))) := by
  have h1 := step_a H I ((tog H R hx (n * (2 * i))).2 (Dvd.intro _ rfl))
  have h4 : 2 * n ∣ n * (2 * i) := ⟨i, by ring⟩
  have e1 : x * a * (c * b) ^ (n * (2 * i)) * a = x * (c * b) ^ (n * (2 * -i)) := by
    rw [show n * (2 * -i) = -(n * (2 * i)) by ring, ← a_rot H R h4]; simp only [mul_assoc]
  have hD := D.mul_mem hx (s_mem H (n * (2 * -i)))
  have h2 := step_b' H I hD
  have h3 := step_a H I ((tog H R (D.mul_mem hx H.b_mem) (n * (2 * -i))).2 (Dvd.intro _ rfl))
  have h5 : 2 * n ∣ n * (2 * -i) := ⟨-i, by ring⟩
  have e2 : x * b * a * (c * b) ^ (n * (2 * -i)) * a = x * (c * b) ^ (n * (2 * -i)) * b := by
    rw [mul_assoc x _ b, show n * (2 * -i) = -(n * (2 * i)) by ring, ← bs H,
      show n * (2 * i) = -(-(n * (2 * i))) by ring, ← a_rot H R (j := -(n * (2 * i))) ⟨-i, by ring⟩]
    simp only [mul_assoc, neg_neg]
  rw [e1] at h1
  rw [e2] at h3
  exact (h1.trans h2).trans h3.symm

/-- Between the two points through `D`, from the end of an even segment. -/
lemma even_link' {x : G} (hx : x ∈ D) (i : ℤ) :
    Re a b c D (x * a * (c * b) ^ (n * (2 * i))) (x * b * a * (c * b) ^ (n * (2 * -(i + 1)))) := by
  have hxb := D.mul_mem hx H.b_mem
  have h0 := to_end H I R hx (2 * i + 1)
  rw [add_sub_cancel_right] at h0
  set j := n * (2 * i + 1) with hj
  have h4 : 2 * n ∣ j - n := ⟨i, by rw [hj]; ring⟩
  have t1 : ((1 : G) : G ⧸ D) ∈ tri a b D (x * a * (c * b) ^ j * b) := by
    rw [H.tri_b, tog H R hx]; exact Dvd.intro _ rfl
  have h1 := step_a H I t1
  have e1 : x * a * (c * b) ^ j * b * a = x * (c * b) ^ (-j) * b := by
    rw [show x * a * (c * b) ^ j * b * a = x * (a * ((c * b) ^ j * b) * a) by
      simp only [mul_assoc], a_ref H R h4, ← mul_assoc]
  have h2 := step_b' H I (D.mul_mem hx (s_mem H (-j)))
  have h4' : 2 * n ∣ -j - n := ⟨-i - 1, by rw [hj]; ring⟩
  have t3 : ((1 : G) : G ⧸ D) ∈ tri a b D (x * b * a * (c * b) ^ (-j) * b) := by
    rw [H.tri_b, tog H R hxb]; exact dvd_neg.2 (Dvd.intro _ rfl)
  have h3 := step_a H I t3
  have e3 : x * b * a * (c * b) ^ (-j) * b * a = x * (c * b) ^ (-j) := by
    have h5 := a_ref H R h4'
    have h7 := bs H (-j)
    rw [neg_neg] at h5 h7
    have : x * b * a * (c * b) ^ (-j) * b * a = x * (b * (a * ((c * b) ^ (-j) * b) * a)) := by
      simp only [mul_assoc]
    rw [this, h5, ← h7, ← mul_assoc b b, H.b2, one_mul]
  have h6 := to_end H I R hxb (2 * -i - 1)
  rw [show n * (2 * -i - 1) = -j by rw [hj]; ring, show (2 * -i - 1 - 1 : ℤ) = 2 * -(i + 1) by ring] at h6
  rw [e1] at h1
  rw [e3] at h3
  exact (((h0.trans h1).trans h2.symm).trans h3.symm).trans h6.symm

/-- Between the two points directly, from the start of an odd segment. -/
lemma odd_link {x : G} (hx : x ∈ D) (i : ℤ) :
    Re a b c D (x * a * (c * b) ^ (n * (2 * i + 1))) (x * b * a * (c * b) ^ (n * (2 * -(i + 1) + 1))) := by
  have h1 := step_a H I ((tog H R hx (n * (2 * i + 1))).2 (Dvd.intro _ rfl))
  set j := n * (2 * i + 1) with hj
  have h4 : 2 * n ∣ j - n := ⟨i, by rw [hj]; ring⟩
  have e : x * a * (c * b) ^ j * a = x * b * a * (c * b) ^ (-j) := by
    have h5 := a_ref H R h4
    rw [← bs H] at h5
    calc x * a * (c * b) ^ j * a = x * (a * b * (b * (c * b) ^ j) * a) := by
          simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul]
      _ = x * (a * b * a * ((c * b) ^ j * b)) := by
          rw [← h5]; simp only [mul_assoc, H.a2, mul_one]
      _ = x * (b * a * (b * (c * b) ^ j * b)) := by rw [H.braid]; simp only [mul_assoc]
      _ = _ := by
          rw [bs H, mul_assoc _ b b, H.b2, mul_one]; simp only [mul_assoc]
  rw [e] at h1
  convert h1 using 3
  rw [hj]; ring

/-- Between the two points directly, from the end of an odd segment. -/
lemma odd_link' {x : G} (hx : x ∈ D) (i : ℤ) :
    Re a b c D (x * a * (c * b) ^ (n * (2 * i + 1))) (x * b * a * (c * b) ^ (n * (2 * -(i + 2) + 1))) := by
  have hxb := D.mul_mem hx H.b_mem
  have h0 := to_end H I R hx (2 * i + 2)
  rw [show (2 * i + 2 - 1 : ℤ) = 2 * i + 1 by ring] at h0
  set j := n * (2 * i + 2) with hj
  have h4 : 2 * n ∣ j := ⟨i + 1, by rw [hj]; ring⟩
  have t1 : ((1 : G) : G ⧸ D) ∈ tri a b D (x * a * (c * b) ^ j * b) := by
    rw [H.tri_b, tog H R hx]; exact Dvd.intro _ rfl
  have h1 := step_a H I t1
  have e : x * a * (c * b) ^ j * b * a = x * b * a * (c * b) ^ (-j) * b := by
    have h5 := a_rot H R h4
    calc x * a * (c * b) ^ j * b * a = x * ((a * (c * b) ^ j * a) * (a * b * a)) := by
          simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
      _ = x * (((c * b) ^ (-j) * b) * a * b) := by
          rw [h5, H.braid]; simp only [mul_assoc]
      _ = x * (b * ((c * b) ^ j * a) * b) := by rw [← bs H]; simp only [mul_assoc]
      _ = _ := by
          rw [← h5]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
  have h6 := to_end H I R hxb (2 * -i - 2)
  rw [show n * (2 * -i - 2) = -j by rw [hj]; ring,
    show (2 * -i - 2 - 1 : ℤ) = 2 * -(i + 2) + 1 by ring] at h6
  rw [e] at h1
  exact (h0.trans h1).trans h6.symm

/-- The segments of one parity are on one cycle. -/
lemma all_seg {x : G} (hx : x ∈ D) (i : ℤ) :
    Re a b c D (x * a) (x * a * (c * b) ^ (n * (2 * i))) ∧
    Re a b c D (x * a * (c * b) ^ n) (x * a * (c * b) ^ (n * (2 * i + 1))) := by
  have hxb := D.mul_mem hx H.b_mem
  have s0 : ∀ i, Re a b c D (x * a * (c * b) ^ (n * (2 * i))) (x * a * (c * b) ^ (n * (2 * (i + 1)))) := by
    intro i
    have h1 := even_link' H I R hx i
    have h2 := even_link H I R hxb (-(i + 1))
    rw [H.bb, neg_neg] at h2
    exact h1.trans h2
  have s1 : ∀ i, Re a b c D (x * a * (c * b) ^ (n * (2 * i + 1)))
      (x * a * (c * b) ^ (n * (2 * (i + 1) + 1))) := by
    intro i
    have h1 := odd_link' H I R hx i
    have h2 := odd_link H I R hxb (-(i + 2))
    rw [H.bb, show -(-(i + 2) + 1) = i + 1 by ring] at h2
    exact h1.trans h2
  induction i using Int.induction_on with
  | zero => simp only [mul_zero, zpow_zero, mul_one, zero_add]; exact ⟨.refl _, .refl _⟩
  | succ i ih => exact ⟨ih.1.trans (s0 _), ih.2.trans (s1 _)⟩
  | pred i ih =>
    have h0 := s0 (-i - 1)
    have h1 := s1 (-i - 1)
    rw [sub_add_cancel] at h0 h1
    exact ⟨ih.1.trans h0.symm, ih.2.trans h1.symm⟩

/-- `C0` is one cycle. -/
lemma C0.reach {x g : G} (hx : x ∈ D) (h : C0 a b c n x g) : Re a b c D (x * a) g := by
  have hn := R.pos
  have hxb := D.mul_mem hx H.b_mem
  have key : ∀ g j, Even (j / n) → Seg a b c x g j ∨ Seg a b c (x * b) g j → Re a b c D (x * a) g := by
    rintro g j ⟨i, hi⟩ (h | h)
    · have h1 := to_start H I R hx h
      rw [hi, ← two_mul] at h1
      exact (all_seg H I R hx i).1.trans h1
    · have h1 := to_start H I R hxb h
      rw [hi, ← two_mul] at h1
      have h2 := even_link H I R hx 0
      simp only [neg_zero, mul_zero, zpow_zero, mul_one] at h2
      exact (h2.trans (all_seg H I R hxb i).1).trans h1
  rcases h with ⟨j, hj, h⟩ | ⟨j, hj, h2⟩
  · exact key g j hj h
  · have hgD : g ∈ D := by
      rcases h2 with rfl | rfl
      exacts [D.mul_mem hx (s_mem H j), D.mul_mem (D.mul_mem hx (s_mem H j)) H.b_mem]
    have h3 : (fac a b c (ex a b c D)).Adj g (g * a) :=
      I.adj (ex_valid H) (by simp) g (by rw [ex, ite_eq_left hgD]; exact I.ac)
    have h4 := C0_adj H R hx (Or.inr ⟨j, hj, h2⟩) h3
    have h5 : g * a ∉ D := fun h => H.a_notMem ((D.mul_mem_cancel_left hgD).1 h)
    rcases h4 with ⟨j, hj, h⟩ | ⟨j, -, h⟩
    · exact (key _ j hj h).trans h3.reachable.symm
    · refine absurd ?_ h5
      rcases h with h | h <;> rw [h]
      exacts [D.mul_mem hx (s_mem H j), D.mul_mem (D.mul_mem hx (s_mem H j)) H.b_mem]

/-- `C1` is one cycle. -/
lemma C1.reach {x g : G} (hx : x ∈ D) (h : C1 a b c n x g) : Re a b c D (x * a * (c * b) ^ n) g := by
  have hxb := D.mul_mem hx H.b_mem
  obtain ⟨j, ⟨i, hi⟩, h | h⟩ := h
  · have h1 := to_start H I R hx h
    rw [hi] at h1
    exact (all_seg H I R hx i).2.trans h1
  · have h1 := to_start H I R hxb h
    rw [hi] at h1
    have h2 := odd_link H I R hx 0
    exact (((all_seg H I R hx 0).2.trans h2).trans (all_seg H I R hxb _).2.symm).trans
      ((all_seg H I R hxb i).2.trans h1)

/-- **The two cycles over a pair.** Two elements over the pair are on one cycle if and only if both
are in `C0` or neither is. -/
lemma pair_iff {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {x g g' : G} (hx : x ∈ D)
    (hg : rep a D g = (x * a : G) ∨ rep a D g = (x * b * a : G))
    (hg' : rep a D g' = (x * a : G) ∨ rep a D g' = (x * b * a : G)) :
    Re a b c D g g' ↔ (C0 a b c n x g ↔ C0 a b c n x g') := by
  constructor
  · intro h
    have key : ∀ g g', (fac a b c (ex a b c D)).Walk g g' → C0 a b c n x g → C0 a b c n x g' := by
      intro g g' p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun h1 => ih (C0_adj H R hx h1 h)
    exact ⟨h.elim fun p => key _ _ p, h.symm.elim fun p => key _ _ p⟩
  · intro h
    rcases cover H R hx hg with h1 | h1
    · exact (C0.reach H I R hx h1).symm.trans (C0.reach H I R hx (h.1 h1))
    · have h2 := (cover H R hx hg').resolve_left fun h' => C1.not H R xb xc hx h1 (h.2 h')
      exact (C1.reach H I R hx h1).symm.trans (C1.reach H I R hx h2)

end

end EvenOverlap
