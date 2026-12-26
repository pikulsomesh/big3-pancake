import FlipsK.Geo

/-!
# Blocks of `k` positions, and their states

Block `j` is the set of positions from `j k` to `(j + 1) k - 1`. The gap between the blocks `2 q - 1` and `2 q` is the
middle of a *region*. Using `c` at this gap changes one of the two blocks. Each block is in one of two states.
-/

namespace FlipsK
open Equiv

variable {n : ℕ} [NeZero n]

/-- What we need to know about the third flip `c`: it is an involution, moves only the first `k` places, and moves
`t`. The number `B` bounds the blocks that we use. -/
structure Setup (c : P n) (k : ℕ) (t : ZMod n) (B : ℕ) : Prop where
  inv : c * c = 1
  supp : ∀ i, c i ≠ i → i.val < k
  ne : c t ≠ t
  big : k * (B + 8) ≤ n

variable {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B)
include S

theorem Setup.cc (i : ZMod n) : c (c i) = i := by
  have := congrArg (fun f : P n => f i) S.inv; simpa using this
theorem Setup.supp' {i : ZMod n} (h : c i ≠ i) : (c i).val < k := S.supp _ (by rw [S.cc]; exact h.symm)
theorem Setup.tk : t.val < k := S.supp _ S.ne
theorem Setup.ctk : (c t).val < k := S.supp' S.ne
theorem Setup.k0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) S.tk
theorem Setup.k2 : 2 ≤ k := by
  by_contra h
  have h1 := S.tk; have h2 := S.ctk
  exact S.ne (ZMod.val_injective n (by omega))
theorem Setup.mul_le {j : ℕ} (h : j ≤ B + 8) : k * j ≤ n := (Nat.mul_le_mul_left k h).trans S.big

theorem Setup.mv_mv (g : ZMod n) (e : Bool) : mv c g e * mv c g e = 1 := by
  simp [mv, mul_assoc, ← mul_assoc c c, S.inv]

/-- where `c`, used at the gap `g`, moves something -/
theorem Setup.mv_ne {g : ZMod n} {e : Bool} {p : ZMod n} (h1 : k ≤ g.val) (h2 : g.val + k ≤ n)
    (h : mv c g e p ≠ p) :
    if e then g.val ≤ p.val ∧ p.val < g.val + k else g.val - k ≤ p.val ∧ p.val < g.val := by
  set i := (d g e)⁻¹ p with hi
  have hp : p = d g e i := by simp [hi]
  have h3 : c i ≠ i := by
    intro h3; apply h; rw [mv, Perm.mul_apply, Perm.mul_apply, ← hi, h3, ← hp]
  have h4 := S.supp i h3
  rw [hp]
  cases e
  · simp only [d_false, Bool.false_eq_true, if_false]; rw [val_left (by omega)]; omega
  · simp only [d_true, if_true]; rw [val_right (by omega)]; omega

theorem Setup.mv_ne' {g : ZMod n} {e : Bool} {p : ZMod n} (h : mv c g e p ≠ p) :
    mv c g e (mv c g e p) ≠ mv c g e p := by
  have := congrArg (fun f : P n => f p) (S.mv_mv g e)
  simp only [Perm.mul_apply, Perm.one_apply] at this
  rw [this]; exact h.symm

omit S in
/-- the gap in the middle of region `q` -/
def gapN (n k q : ℕ) [NeZero n] : ZMod n := ((k * (2 * q) : ℕ) : ZMod n)
omit S in
/-- the gap of the region of block `j` -/
def gp (n k j : ℕ) [NeZero n] : ZMod n := gapN n k ((j + 1) / 2)
omit S in
/-- on which side of its gap block `j` lies -/
def sd (j : ℕ) : Bool := decide (j % 2 = 0)

theorem Setup.gapN_val {q : ℕ} (h : 2 * q ≤ B + 7) : (gapN n k q).val = k * (2 * q) := by
  apply val_nat
  have := S.mul_le (j := 2 * q + 1) (by omega)
  have h0 := S.k0
  rw [Nat.mul_succ] at this; omega

omit S in
/-- use `c` on block `j` -/
def fl (c : P n) (k j : ℕ) : P n := mv c (gp n k j) (sd j)

theorem Setup.fl_ne {j : ℕ} {p : ZMod n} (h1 : 1 ≤ j) (h2 : j ≤ B) (h : fl c k j p ≠ p) : p.val / k = j := by
  have h3 := S.gapN_val (q := (j + 1) / 2) (by omega)
  have h4 := S.mul_le (j := 2 * ((j + 1) / 2) + 1) (by omega)
  have h5 : k * 1 ≤ k * (2 * ((j + 1) / 2)) := Nat.mul_le_mul_left k (by omega)
  rw [Nat.mul_succ] at h4
  have := S.mv_ne (by rw [gp, h3]; omega) (by rw [gp, h3]; exact h4) h
  rw [gp, h3] at this
  have hk := S.k0
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · simp only [sd, hj, decide_true, if_true, show 2 * ((j + 1) / 2) = j by omega] at this
    rw [Nat.div_eq_iff hk, Nat.mul_comm j]; omega
  · simp only [sd, hj, one_ne_zero, decide_false, Bool.false_eq_true, if_false,
      show 2 * ((j + 1) / 2) = j + 1 by omega, Nat.mul_succ] at this
    rw [Nat.div_eq_iff hk, Nat.mul_comm j]; omega

theorem Setup.fl_fl (j : ℕ) (p : ZMod n) : fl c k j (fl c k j p) = p := by
  have := congrArg (fun f : P n => f p) (S.mv_mv (gp n k j) (sd j)); exact this

theorem Setup.fl_blk {j : ℕ} {p : ZMod n} (h1 : 1 ≤ j) (h2 : j ≤ B) (hp : p.val / k = j) :
    (fl c k j p).val / k = j := by
  by_cases h : fl c k j p = p
  · rw [h, hp]
  · exact S.fl_ne h1 h2 (S.mv_ne' h)

omit S in
/-- the blocks we may use -/
def Okb (B j : ℕ) : Prop := 3 ≤ j ∧ j < B

open Classical in
omit S in
noncomputable def phiFun (c : P n) (k B : ℕ) (w : Finset ℕ) (p : ZMod n) : ZMod n :=
  if p.val / k ∈ w ∧ Okb B (p.val / k) then fl c k (p.val / k) p else p

theorem Setup.phi_invol (w : Finset ℕ) : Function.Involutive (phiFun c k B w) := by
  intro p
  by_cases h : p.val / k ∈ w ∧ Okb B (p.val / k)
  · have h1 : phiFun c k B w p = fl c k (p.val / k) p := ite_eq_left h
    have h2 := S.fl_blk (by have := h.2.1; omega) h.2.2.le (rfl : p.val / k = p.val / k)
    rw [h1, phiFun, h2, ite_eq_left h, S.fl_fl]
  · have h1 : phiFun c k B w p = p := ite_eq_right h
    rw [h1, h1]

/-- use `c` on all blocks in `w` -/
noncomputable def Setup.phi (w : Finset ℕ) : P n := (S.phi_invol w).toPerm

theorem Setup.phi_in {w : Finset ℕ} {p : ZMod n} (h : p.val / k ∈ w) (h' : Okb B (p.val / k)) :
    S.phi w p = fl c k (p.val / k) p := ite_eq_left ⟨h, h'⟩
theorem Setup.phi_out {w : Finset ℕ} {p : ZMod n} (h : p.val / k ∉ w) : S.phi w p = p := ite_eq_right fun h' => h h'.1
theorem Setup.phi_out' {w : Finset ℕ} {p : ZMod n} (h : ¬Okb B (p.val / k)) : S.phi w p = p := ite_eq_right fun h' => h h'.2

theorem Setup.phi_mul (w w' : Finset ℕ) : S.phi w * S.phi w' = S.phi (symmDiff w w') := by
  ext p
  rw [Perm.mul_apply]
  by_cases h0 : Okb B (p.val / k)
  · have h2 := S.fl_blk (by have := h0.1; omega) h0.2.le (rfl : p.val / k = p.val / k)
    by_cases h : p.val / k ∈ w' <;> by_cases h' : p.val / k ∈ w
    · rw [S.phi_in h h0, S.phi_in (by rwa [h2]) (by rwa [h2]), h2, S.fl_fl,
        S.phi_out (by simp [Finset.mem_symmDiff, h, h'])]
    · rw [S.phi_in h h0, S.phi_out (by rwa [h2]), S.phi_in (by simp [Finset.mem_symmDiff, h, h']) h0]
    · rw [S.phi_out h, S.phi_in h' h0, S.phi_in (by simp [Finset.mem_symmDiff, h, h']) h0]
    · rw [S.phi_out h, S.phi_out h', S.phi_out (by simp [Finset.mem_symmDiff, h, h'])]
  · rw [S.phi_out' h0, S.phi_out' h0, S.phi_out' h0]

theorem Setup.phi_empty : S.phi ∅ = 1 := by ext p; rw [S.phi_out (by simp)]; rfl
theorem Setup.phi_self (w : Finset ℕ) : S.phi w * S.phi w = 1 := by rw [S.phi_mul, symmDiff_self]; exact S.phi_empty

theorem Setup.phi_single {j : ℕ} (h : Okb B j) : S.phi {j} = fl c k j := by
  ext p
  by_cases hp : p.val / k = j
  · subst hp; rw [S.phi_in (by simp) h]
  · rw [S.phi_out (by simpa using hp)]
    by_contra h'
    exact hp (S.fl_ne (by have := h.1; omega) h.2.le (fun h'' => h' (by rw [h''])))

/-! ## Gaps far from pancake 0 -/

omit S in
def Far (n k : ℕ) [NeZero n] (g : ZMod n) : Prop := k + 2 ≤ g.val ∧ g.val + k + 1 ≤ n

omit S in
/-- the blocks met by the places next to the gap `g` -/
def mt (k : ℕ) (g : ZMod n) : Finset ℕ := {g.val / k - 1, g.val / k, g.val / k + 1}

theorem Setup.far_gp {j : ℕ} (h : Okb B j) : Far n k (gp n k j) := by
  have h3 := S.gapN_val (q := (j + 1) / 2) (by have := h.2; omega)
  have h4 := S.mul_le (j := 2 * ((j + 1) / 2) + 2) (by have := h.2; omega)
  have h5 : k * 3 ≤ k * (2 * ((j + 1) / 2)) := Nat.mul_le_mul_left k (by have := h.1; omega)
  have := S.k2
  rw [Nat.mul_succ, Nat.mul_succ] at h4
  refine ⟨?_, ?_⟩ <;> rw [gp, h3] <;> omega

theorem Setup.mv_mt {g : ZMod n} (hg : Far n k g) {e : Bool} {p : ZMod n} (h : mv c g e p ≠ p) :
    p.val / k ∈ mt k g := by
  have h1 := S.mv_ne (by have := hg.1; omega) (by have := hg.2; omega) h
  have hk := S.k0
  have h2 : g.val - k ≤ p.val ∧ p.val < g.val + k := by
    cases e
    · have h1 : g.val - k ≤ p.val ∧ p.val < g.val := by simpa only [Bool.false_eq_true, if_false] using h1
      omega
    · have h1 : g.val ≤ p.val ∧ p.val < g.val + k := by simpa only [if_true] using h1
      omega
  have h3 : p.val / k ≤ g.val / k + 1 := by
    rw [← Nat.add_div_right _ hk]; exact Nat.div_le_div_right h2.2.le
  have hgp : g.val ≤ p.val + k := by omega
  have h4 : g.val / k ≤ p.val / k + 1 := by
    rw [← Nat.add_div_right _ hk]; exact Nat.div_le_div_right hgp
  simp only [mt, Finset.mem_insert, Finset.mem_singleton]
  generalize p.val / k = i at *
  generalize g.val / k = j at *
  omega

theorem Setup.mv_fix {g : ZMod n} (hg : Far n k g) {e : Bool} {p : ZMod n} (h : p.val < 2 ∨ n ≤ p.val + 1) :
    mv c g e p = p := by
  by_contra h'
  have h1 := S.mv_ne (by have := hg.1; omega) (by have := hg.2; omega) h'
  have := hg.1; have := hg.2
  cases e <;> simp at h1 <;> omega

theorem Setup.n3 : 3 ≤ n := by
  have := S.big; have := S.k2
  have : 2 * 8 ≤ k * (B + 8) := Nat.mul_le_mul this (by omega)
  omega

theorem Setup.val_one : (1 : ZMod n).val = 1 := by
  have := S.n3; have := val_nat (n := n) (G := 1) (by omega); simpa using this
theorem Setup.val_neg_one : (-1 : ZMod n).val = n - 1 := by
  have := S.n3
  have h : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by rw [Nat.cast_sub (by omega)]; simp
  rw [h, val_nat (by omega)]

theorem Setup.cn_mv {y : P n} (hy : Cn y) {g : ZMod n} (hg : Far n k g) (e : Bool) : Cn (y * mv c g e) := by
  have := S.n3
  refine ⟨?_, ?_⟩
  · rw [Perm.mul_apply, S.mv_fix hg (.inl (by simp)), hy.1]
  · rw [Perm.mul_apply, Perm.mul_apply, S.mv_fix hg (.inl (by rw [S.val_one]; omega)),
      S.mv_fix hg (.inr (by rw [S.val_neg_one]; omega))]
    exact hy.2

theorem Setup.phi_fix {w : Finset ℕ} {p : ZMod n} (h : p.val < 3 * k ∨ B * k ≤ p.val) : S.phi w p = p := by
  apply S.phi_out'
  rintro ⟨h1, h2⟩
  have hk := S.k0
  rw [Nat.le_div_iff_mul_le hk] at h1
  rw [Nat.div_lt_iff_lt_mul hk] at h2
  omega

theorem Setup.cn_phi {y : P n} (hy : Cn y) (w : Finset ℕ) : Cn (y * S.phi w) := by
  have := S.n3; have hk := S.k0; have := S.big
  have hB : B * k + 8 * k = k * (B + 8) := by ring
  refine ⟨?_, ?_⟩
  · rw [Perm.mul_apply, S.phi_fix (.inl (by simp; omega)), hy.1]
  · rw [Perm.mul_apply, Perm.mul_apply, S.phi_fix (.inl (by rw [S.val_one]; omega)),
      S.phi_fix (.inr (by rw [S.val_neg_one]; omega))]
    exact hy.2

theorem Setup.mv_phi {g : ZMod n} (hg : Far n k g) (e : Bool) {w : Finset ℕ} (h : Disjoint w (mt k g)) :
    mv c g e * S.phi w = S.phi w * mv c g e := by
  refine Perm.Disjoint.commute (Perm.disjoint_iff_eq_or_eq.2 fun p => ?_)
  by_cases h1 : mv c g e p = p
  · exact .inl h1
  · exact .inr (S.phi_out fun h2 => Finset.disjoint_left.1 h h2 (S.mv_mt hg h1))

theorem Setup.mv_comm {g : ZMod n} (hg : Far n k g) (e e' : Bool) :
    mv c g e * mv c g e' = mv c g e' * mv c g e := by
  by_cases he : e = e'
  · rw [he]
  · refine Perm.Disjoint.commute (Perm.disjoint_iff_eq_or_eq.2 fun p => ?_)
    by_contra h
    rw [not_or] at h
    have h1 := S.mv_ne (by have := hg.1; omega) (by have := hg.2; omega) h.1
    have h2 := S.mv_ne (by have := hg.1; omega) (by have := hg.2; omega) h.2
    cases e <;> cases e' <;> simp at h1 h2 he <;> omega

/-! ## States -/

omit S in
/-- the state of block `j` -/
def bit (c : P n) (k : ℕ) (t : ZMod n) (j : ℕ) (y : P n) : Prop :=
  (y (d (gp n k j) (sd j) t)).val < (y (d (gp n k j) (sd j) (c t))).val

omit S in
open Classical in
/-- the blocks in state 1 -/
noncomputable def cs (c : P n) (k : ℕ) (t : ZMod n) (B : ℕ) (y : P n) : Finset ℕ :=
  (Finset.Ico 3 B).filter fun j => bit c k t j y

theorem Setup.pt_blk {j : ℕ} (h : Okb B j) {i : ZMod n} (hi : i.val < k) :
    (d (gp n k j) (sd j) i).val / k = j := by
  have h3 := S.gapN_val (q := (j + 1) / 2) (by have := h.2; omega)
  have h4 := S.mul_le (j := 2 * ((j + 1) / 2) + 1) (by have := h.2; omega)
  have h5 : k * 1 ≤ k * (2 * ((j + 1) / 2)) := Nat.mul_le_mul_left k (by have := h.1; omega)
  rw [Nat.mul_succ] at h4
  have hk := S.k0
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · simp only [sd, hj, decide_true, d_true]
    rw [val_right (by rw [gp, h3]; omega), gp, h3, show 2 * ((j + 1) / 2) = j by omega, Nat.div_eq_iff hk,
      Nat.mul_comm j]
    omega
  · have : k * (2 * ((j + 1) / 2)) = k * j + k := by rw [← Nat.mul_succ]; congr 1; omega
    simp only [sd, hj, one_ne_zero, decide_false, d_false]
    rw [val_left (by rw [gp, h3]; omega), gp, h3, this, Nat.div_eq_iff hk, Nat.mul_comm j]
    omega

theorem Setup.bit_congr {j : ℕ} (h : Okb B j) {y y' : P n} (H : ∀ p : ZMod n, p.val / k = j → y p = y' p) :
    bit c k t j y ↔ bit c k t j y' := by
  unfold bit
  rw [H _ (S.pt_blk h S.tk), H _ (S.pt_blk h S.ctk)]

theorem Setup.bit_fl {j : ℕ} {y y' : P n} (H : ∀ p : ZMod n, p.val / k = j → y' p = y (fl c k j p)) (h : Okb B j) :
    bit c k t j y' ↔ ¬bit c k t j y := by
  have h1 : fl c k j (d (gp n k j) (sd j) t) = d (gp n k j) (sd j) (c t) := by simp [fl, mv]
  have h2 : fl c k j (d (gp n k j) (sd j) (c t)) = d (gp n k j) (sd j) t := by simp [fl, mv, S.cc]
  unfold bit
  rw [H _ (S.pt_blk h S.tk), H _ (S.pt_blk h S.ctk), h1, h2, not_lt]
  refine ⟨le_of_lt, fun h' => lt_of_le_of_ne h' fun h'' => S.ne ?_⟩
  exact (d _ _).injective (y.injective (ZMod.val_injective n h''))

omit S in
theorem mem_cs {y : P n} {j : ℕ} : j ∈ cs c k t B y ↔ Okb B j ∧ bit c k t j y := by
  classical
  unfold cs
  rw [Finset.mem_filter, Finset.mem_Ico]; rfl

omit S in
theorem cs_sub (y : P n) : cs c k t B y ⊆ Finset.Ico 3 B :=
  fun _ h => Finset.mem_Ico.2 (mem_cs.1 h).1

theorem Setup.cs_phi (y : P n) {w : Finset ℕ} (hw : w ⊆ Finset.Ico 3 B) :
    cs c k t B (y * S.phi w) = symmDiff (cs c k t B y) w := by
  ext j
  rw [Finset.mem_symmDiff, mem_cs, mem_cs]
  by_cases h : Okb B j
  · by_cases hj : j ∈ w
    · rw [S.bit_fl (y := y) (fun p hp => by subst hp; rw [Perm.mul_apply, S.phi_in hj h]) h]; tauto
    · rw [S.bit_congr h (y' := y) (fun p hp => by subst hp; rw [Perm.mul_apply, S.phi_out hj])]; tauto
  · have : j ∉ w := fun hj => h (by simpa [Okb] using hw hj)
    tauto

theorem Setup.cs_mv (y : P n) {g : ZMod n} (hg : Far n k g) (e : Bool) {j : ℕ} (hj : j ∉ mt k g) :
    j ∈ cs c k t B (y * mv c g e) ↔ j ∈ cs c k t B y := by
  rw [mem_cs, mem_cs]
  by_cases h : Okb B j
  · rw [S.bit_congr h (y' := y) (fun p hp => ?_)]
    rw [Perm.mul_apply]; congr 1
    by_contra h'; exact hj (hp ▸ S.mv_mt hg h')
  · tauto

end FlipsK
