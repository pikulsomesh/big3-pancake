import FlipsK.Tree
import FlipsK.Joint

/-!
# Joining the four members of a square

For a square `τ` we use sixteen circles for each of its four members: a *unit*. We change what is switched inside the
four units, as in `Joint.lean`, so that the members are joined and nothing is disconnected.
-/

namespace FlipsK
open Equiv

section
variable {n : ℕ} [NeZero n]

/-- the blocks given by the binary digits of `u` -/
def un (o u : ℕ) : Finset ℕ := ((Finset.range 4).filter fun i => u.testBit i).image (· + o)

theorem mem_un {o u i : ℕ} : i ∈ un o u ↔ o ≤ i ∧ i < o + 4 ∧ u.testBit (i - o) := by
  simp only [un, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by omega, by simpa using h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨i - o, ⟨by omega, h3⟩, by omega⟩

theorem un_xor (o u : ℕ) {i : ℕ} (hi : i < 4) : un o (u ^^^ 2 ^ i) = symmDiff (un o u) {o + i} := by
  ext l
  rw [Finset.mem_symmDiff, mem_un, mem_un, Nat.testBit_xor, Nat.testBit_two_pow, Finset.mem_singleton]
  by_cases h : l = o + i
  · subst h; simp [hi]
  · by_cases h1 : o ≤ l
    · have : i ≠ l - o := by omega
      simp [this, h]
    · simp [h1, h]

theorem tb_ext {u v N : ℕ} (hu : u < 2 ^ N) (hv : v < 2 ^ N) (h : ∀ i < N, u.testBit i = v.testBit i) : u = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < N
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem un_inj {o u v : ℕ} (hu : u < 16) (hv : v < 16) (h : un o u = un o v) : u = v := by
  refine tb_ext (N := 4) hu hv fun i hi => ?_
  have := congrArg (o + i ∈ ·) h
  simp only [mem_un, Nat.le_add_right, Nat.add_sub_cancel_left, true_and, eq_iff_iff] at this
  have h2 : o + i < o + 4 := by omega
  simp only [h2, true_and] at this
  exact Bool.eq_iff_iff.2 this

/-- the member `a` of the square at the gap `g` -/
def mu (c : P n) (g : ZMod n) (a : ℕ) : P n :=
  (if a.testBit 0 then mv c g false else 1) * (if a.testBit 1 then mv c g true else 1)

theorem sub_val (a b : ZMod n) : (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split
  · next h => exact ZMod.val_sub h
  · next h =>
    have h1 := ZMod.val_lt a; have h2 := ZMod.val_lt b
    have : a - b = ((n + a.val - b.val : ℕ) : ZMod n) := by rw [Nat.cast_sub (by omega)]; simp
    rw [this, val_nat (by omega)]

/-- going along a circle over gaps that are not switched -/
theorem arc_path {c : P n} {Q : Set (P n)} {y : P n} {x : ZMod n} : ∀ i : ℕ, 0 < i →
    (∀ l, 0 < l → l < i → ∀ e, st y (x + (l : ℕ)) e ∉ Q) → Cq c Q (st y x false) (st y (x + (i : ℕ)) true) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using arc_edge Q y x
    · have h1 := ih hi fun l h1 h2 => h l h1 (by omega)
      have h2 := gap_edge (c := c) (h i hi (by omega) true)
      have h3 := arc_edge (c := c) Q y (x + (i : ℕ))
      rw [show x + (i : ℕ) + 1 = x + ((i + 1 : ℕ) : ZMod n) by push_cast; ring] at h3
      exact (h1.trans h2).trans h3

theorem arc_to {c : P n} {Q : Set (P n)} {y : P n} {x z : ZMod n} (hxz : x ≠ z)
    (h : ∀ w, w ≠ x → w ≠ z → (w - x).val < (z - x).val → ∀ e, st y w e ∉ Q) :
    Cq c Q (st y x false) (st y z true) := by
  have h0 : 0 < (z - x).val := Nat.pos_of_ne_zero fun h => hxz (by
    rw [ZMod.val_eq_zero] at h; exact (sub_eq_zero.1 h).symm)
  have h1 := arc_path (c := c) (Q := Q) (y := y) (x := x) (z - x).val h0 fun l h1 h2 e => by
    have hl : (x + (l : ℕ) - x : ZMod n).val = l := by
      rw [add_sub_cancel_left, val_nat (h2.trans (ZMod.val_lt _))]
    refine h _ (fun h3 => ?_) (fun h3 => ?_) (by rw [hl]; exact h2) e
    · rw [h3] at hl; simp at hl; omega
    · rw [h3] at hl; omega
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1

variable {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B)
include S

theorem Setup.mu_mv {g : ZMod n} (hg : Far n k g) (a : ℕ) (e : Bool) :
    mu c g a * mv c g e = mu c g (a ^^^ (if e then 2 else 1)) := by
  have h1 := S.mv_mv g false
  have h2 := S.mv_mv g true
  have h3 := S.mv_comm hg false true
  have b0 : (a ^^^ 1).testBit 0 = !a.testBit 0 := by
    rw [Nat.testBit_xor, show (1 : ℕ).testBit 0 = true by decide, Bool.xor_true]
  have b1 : (a ^^^ 1).testBit 1 = a.testBit 1 := by
    rw [Nat.testBit_xor, show (1 : ℕ).testBit 1 = false by decide, Bool.xor_false]
  have b2 : (a ^^^ 2).testBit 0 = a.testBit 0 := by
    rw [Nat.testBit_xor, show (2 : ℕ).testBit 0 = false by decide, Bool.xor_false]
  have b3 : (a ^^^ 2).testBit 1 = !a.testBit 1 := by
    rw [Nat.testBit_xor, show (2 : ℕ).testBit 1 = true by decide, Bool.xor_true]
  cases e
  · simp only [mu, Bool.false_eq_true, ite_false, b0, b1]
    cases a.testBit 0 <;> cases a.testBit 1 <;> simp [h1]
    · exact h3.symm
    · rw [mul_assoc, ← h3, ← mul_assoc, h1, one_mul]
  · simp only [mu, ite_true, b2, b3]
    cases a.testBit 0 <;> cases a.testBit 1 <;> simp [h2, mul_assoc]

theorem Setup.mu_inj {g : ZMod n} (hg : Far n k g) {a a' : ℕ} (ha : a < 4) (ha' : a' < 4) (h : mu c g a = mu c g a') :
    a = a' := by
  have key : ∀ e : Bool, ∀ a, mu c g a (d g e t) = if a.testBit (if e then 1 else 0) then d g e (c t) else d g e t := by
    intro e a
    have h1 : mv c g e (d g e t) = d g e (c t) := by simp [mv]
    have h1' : mv c g e (d g e (c t)) = d g e t := by simp [mv, S.cc]
    have ne : d g e t ≠ d g e (c t) := fun h => S.ne ((d g e).injective h).symm
    -- the other side does not move these places
    have h2 : ∀ p, p = d g e t ∨ p = d g e (c t) → mv c g (!e) p = p := by
      intro p hp
      by_contra h2
      have h3 : mv c g e p ≠ p := by
        rcases hp with rfl | rfl
        · rw [h1]; exact ne.symm
        · rw [h1']; exact ne
      have h4 := S.mv_ne (by have := hg.1; omega) (by have := hg.2; omega) h2
      have h5 := S.mv_ne (by have := hg.1; omega) (by have := hg.2; omega) h3
      cases e <;> simp at h4 h5 <;> omega
    cases e
    · simp only [mu, Bool.false_eq_true, ite_false, Perm.mul_apply]
      have h3 := h2 _ (.inl rfl)
      rw [Bool.not_false] at h3
      cases a.testBit 1 <;> cases a.testBit 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true, Perm.one_apply, h3, h1]
    · simp only [mu, ite_true, Perm.mul_apply]
      have h3 := h2 _ (.inl rfl)
      have h4 := h2 _ (.inr rfl)
      rw [Bool.not_true] at h3 h4
      cases a.testBit 1 <;> cases a.testBit 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true, Perm.one_apply, h3, h4, h1]
  refine tb_ext (N := 2) ha ha' fun i hi => ?_
  have hh : ∀ e : Bool, a.testBit (if e then 1 else 0) = a'.testBit (if e then 1 else 0) := by
    intro e
    have h1 := key e a
    rw [h, key e a'] at h1
    have ne : d g e t ≠ d g e (c t) := fun h => S.ne ((d g e).injective h).symm
    revert h1
    cases a.testBit (if e then 1 else 0) <;> cases a'.testBit (if e then 1 else 0) <;> simp [ne, ne.symm]
  interval_cases i
  · exact hh false
  · exact hh true

omit S in
/-- which of the two pairs of regions is used for a square at the gap `g` -/
def jT (k : ℕ) (g : ZMod n) : Bool := decide (g.val / k ≤ 7)

omit S in
theorem jT_mt (g : ZMod n) : Disjoint (Zs (jT k g) 2) (mt k g) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [mt, Finset.mem_insert, Finset.mem_singleton] at h2
  by_cases h : g.val / k ≤ 7
  · rw [show jT k g = true from decide_eq_true h] at h1
    simp only [Zs, ofs, ite_true, Finset.mem_Ico] at h1; omega
  · rw [show jT k g = false from decide_eq_false h] at h1
    simp only [Zs, ofs, Bool.false_eq_true, ite_false, Finset.mem_Ico] at h1; omega

/-- the member `a` of the chosen square -/
noncomputable def Setup.rt (y : P n) (g : ZMod n) (w : Finset ℕ) (a : ℕ) : P n := y * mu c g a * S.phi w
/-- the circle `u` of its unit -/
noncomputable def Setup.ci (y : P n) (g : ZMod n) (w : Finset ℕ) (a u : ℕ) : P n :=
  S.rt y g w a * S.phi (un (ofs (jT k g)) u)

omit S in
/-- What we need of one chosen square. -/
structure Chosen (c : P n) (k : ℕ) (t : ZMod n) (B m : ℕ) (y : P n) (g : ZMod n) (w : Finset ℕ) : Prop where
  cn : Cn y
  far : Far n k g
  zero : ∀ i ∈ cs c k t B y, i ∈ Zs false (m + 4) → i ∈ mt k g
  sub : w ⊆ Finset.Ico 13 (13 + 2 * m)
  dis : Disjoint w (mt k g)

variable {m : ℕ} (hm : 13 + 2 * m ≤ B) {y : P n} {g : ZMod n} {w : Finset ℕ} (H : Chosen c k t B m y g w)
include hm H

omit H in
theorem Setup.mu_cs (hg : Far n k g) (y : P n) (a : ℕ) {i : ℕ} (hi : i ∉ mt k g) :
    i ∈ cs c k t B (y * mu c g a) ↔ i ∈ cs c k t B y := by
  unfold mu
  cases a.testBit 0 <;> cases a.testBit 1 <;>
    simp [← mul_assoc, S.cs_mv _ hg _ hi]

omit hm in
theorem Setup.mu_cn (a : ℕ) : Cn (y * mu c g a) := by
  unfold mu
  cases a.testBit 0 <;> cases a.testBit 1 <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one]
  · exact H.cn
  · exact S.cn_mv H.cn H.far _
  · exact S.cn_mv H.cn H.far _
  · rw [← mul_assoc]; exact S.cn_mv (S.cn_mv H.cn H.far _) H.far _

omit hm in
theorem Setup.ci_cn (a u : ℕ) : Cn (S.ci y g w a u) := S.cn_phi (S.cn_phi (S.mu_cn H a) _) _

omit H hm in
theorem Setup.ci_zero (a : ℕ) : S.ci y g w a 0 = S.rt y g w a := by
  have : un (ofs (jT k g)) 0 = ∅ := by ext; simp [mem_un]
  rw [ci, this, S.phi_empty, mul_one]

omit S H hm in
theorem un_sub (j : Bool) (u : ℕ) : un (ofs j) u ⊆ Zs j 2 := fun i hi => by
  rw [mem_un] at hi; simp only [Zs, Finset.mem_Ico]; omega

theorem Setup.rt_cs (a : ℕ) : cs c k t B (S.rt y g w a) ∩ Zs (jT k g) 2 = ∅ := by
  ext i
  rw [Finset.mem_inter, rt, S.cs_phi _ (H.sub.trans fun i hi => by rw [Finset.mem_Ico] at *; omega)]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  have h3 := Finset.disjoint_left.1 (jT_mt (k := k) g) h2
  have h4 := Zs_AA _ (by omega) h2
  have h5 : i ∉ w := fun h => by
    have := H.sub h
    simp only [AA, Finset.mem_union, Finset.mem_Ico] at h4 this; omega
  have h6 : i ∈ cs c k t B (y * mu c g a) := by
    rw [Finset.mem_symmDiff] at h1; tauto
  rw [S.mu_cs hm H.far y a h3] at h6
  exact h3 (H.zero i h6 (by
    rw [← Zs_indep (jT k g) false (by omega)]; exact Zs_mono _ (by omega) h2))

theorem Setup.ci_cs (a u : ℕ) : cs c k t B (S.ci y g w a u) ∩ Zs (jT k g) 2 = un (ofs (jT k g)) u := by
  rw [ci, S.cs_phi _ ((un_sub _ u).trans (ZsB hm _ (by omega)))]
  ext i
  have h1 := congrArg (i ∈ ·) (S.rt_cs hm H a)
  have h2 := @un_sub (jT k g) u i
  simp only [Finset.mem_inter, Finset.notMem_empty, eq_iff_iff, iff_false, not_and] at h1
  simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto

theorem Setup.ci_inj {a a' u u' : ℕ} (ha : a < 4) (ha' : a' < 4) (hu : u < 16) (hu' : u' < 16)
    (h : S.ci y g w a u = S.ci y g w a' u') : a = a' ∧ u = u' := by
  have h1 : u = u' := un_inj hu hu' (by rw [← S.ci_cs hm H a u, ← S.ci_cs hm H a' u', h])
  subst h1
  refine ⟨S.mu_inj H.far ha ha' ?_, rfl⟩
  exact mul_left_cancel (mul_right_cancel (mul_right_cancel h))

/-- changing blocks of the unit -/
theorem Setup.ci_blk (a u : ℕ) {i : ℕ} (hi : i < 4) :
    S.ci y g w a u * S.phi {ofs (jT k g) + i} = S.ci y g w a (u ^^^ 2 ^ i) := by
  rw [ci, ci, mul_assoc, S.phi_mul, un_xor _ _ hi]

/-- using `c` at the gap of the square -/
theorem Setup.ci_mv (a u : ℕ) (e : Bool) :
    S.ci y g w a u * mv c g e = S.ci y g w (a ^^^ (if e then 2 else 1)) u := by
  have h1 := S.mv_phi H.far e (Finset.disjoint_of_subset_left (un_sub (jT k g) u) (jT_mt g))
  have h2 := S.mv_phi H.far e H.dis
  rw [ci, ci, rt, rt, mul_assoc, ← h1, ← mul_assoc, mul_assoc (y * _), ← h2, ← mul_assoc, mul_assoc y, S.mu_mv H.far]

/-! ## The inside of the four units -/

omit S H hm in
/-- the two gaps of the regions, and the gap of the square -/
def gpos (k : ℕ) (g : ZMod n) : ℕ → ZMod n
  | 0 => gapN n k (qs (jT k g) 0)
  | 1 => gapN n k (qs (jT k g) 1)
  | _ => g

omit S H hm in
/-- the part of a circle that belongs to the unit -/
def InArc (k : ℕ) (g : ZMod n) (u : ℕ) (x : ZMod n) : Prop :=
  u = 0 → (gpos k g 0).val ≤ x.val ∧ x.val ≤ (gpos k g 1).val

/-- the inside of the four units -/
def Setup.Ins (y : P n) (g : ZMod n) (w : Finset ℕ) : Set (P n) :=
  {v | ∃ a < 4, ∃ u < 16, ∃ x e, InArc k g u x ∧ v = st (S.ci y g w a u) x e}

/-- what is switched inside, for the choice `ps`, `U` -/
def Setup.New (y : P n) (g : ZMod n) (w : Finset ℕ) (ps : List ℕ) (U : ℕ) : Set (P n) :=
  {v | ∃ a < 4, ∃ u < 16, ∃ x e, ((∃ s < 2, x = gpos k g s ∧ sw (ps.getD a 0) u s = true) ∨
    (x = g ∧ U.testBit u = true)) ∧ v = st (S.ci y g w a u) x e}

omit H in
/-- the numbers behind the positions -/
theorem Setup.gpos_val (hg : Far n k g) :
    (gpos k g 1).val = (gpos k g 0).val + 2 * k ∧ 4 * k ≤ (gpos k g 0).val ∧ (gpos k g 1).val + 9 * k ≤ n ∧
      (g.val < (gpos k g 0).val ∨ (gpos k g 1).val < g.val) ∧ 0 < k := by
  have hk := S.k0
  have h1 := S.gapN_val (q := qs (jT k g) 0) (by cases jT k g <;> simp [qs] <;> omega)
  have h2 := S.gapN_val (q := qs (jT k g) 1) (by cases jT k g <;> simp [qs] <;> omega)
  have h3 := S.mul_le (j := 21) (by omega)
  simp only [gpos]
  rw [h1, h2]
  by_cases h : g.val / k ≤ 7
  · rw [show jT k g = true from decide_eq_true h]
    have : g.val < k * 8 := by rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hk]; omega
    simp only [qs, ite_true]; omega
  · rw [show jT k g = false from decide_eq_false h]
    have : k * 8 ≤ g.val := by rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hk]; omega
    simp only [qs, Bool.false_eq_true, ite_false]; omega

omit H in
theorem Setup.gpos_inj (hg : Far n k g) {s s' : ℕ} (hs : s < 3) (hs' : s' < 3) (h : gpos k g s = gpos k g s') : s = s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.gpos_val hm hg
  have h := congrArg ZMod.val h
  have e2 : (gpos k g 2).val = g.val := rfl
  interval_cases s <;> interval_cases s' <;> first | rfl | (exfalso; omega)

omit H in
theorem Setup.arc_line (hg : Far n k g) {s : ℕ} (hs : s < 2) (u : ℕ) : InArc k g u (gpos k g s) := by
  intro _
  obtain ⟨h1, _⟩ := S.gpos_val hm hg
  interval_cases s <;> omega

omit H in
/-- a region of the unit: which blocks its gap changes -/
theorem Setup.mv_gpos (hg : Far n k g) {s : ℕ} (hs : s < 2) (e : Bool) :
    mv c (gpos k g s) e = S.phi {ofs (jT k g) + (2 * s + if e then 1 else 0)} := by
  have h0 := S.qs_ok hm (jT k g) (show s < m + 4 by omega)
  have hq : 2 * qs (jT k g) s = ofs (jT k g) + 2 * s + 1 := by
    interval_cases s <;> cases jT k g <;> rfl
  have hg' : gpos k g s = gapN n k (qs (jT k g) s) := by interval_cases s <;> rfl
  rw [hg']
  have := qs_ge (jT k g) s
  cases e
  · rw [show ofs (jT k g) + (2 * s + if false = true then 1 else 0) = 2 * qs (jT k g) s - 1 by simp; omega]
    rw [S.phi_single h0.1, fl, gp_odd _ _ _ (by omega)]
    rw [show sd (2 * qs (jT k g) s - 1) = false by simp [sd]; omega]
  · rw [show ofs (jT k g) + (2 * s + if true = true then 1 else 0) = 2 * qs (jT k g) s by simp; omega]
    rw [S.phi_single h0.2, fl, gp_even]
    rw [show sd (2 * qs (jT k g) s) = true by simp [sd]]

theorem Setup.ci_gpos {s : ℕ} (hs : s < 2) (a u : ℕ) (e : Bool) :
    S.ci y g w a u * mv c (gpos k g s) e = S.ci y g w a (u ^^^ 2 ^ (2 * s + if e then 1 else 0)) := by
  rw [S.mv_gpos hm H.far hs, S.ci_blk hm H _ _ (by split <;> omega)]

omit S H hm in
theorem xor16 {u i : ℕ} (hu : u < 16) (hi : i < 4) : u ^^^ 2 ^ i < 16 :=
  Nat.xor_lt_two_pow (n := 4) hu (Nat.pow_lt_pow_right (by norm_num) hi)
omit S H hm in
theorem xor4 {a : ℕ} (ha : a < 4) (e : Bool) : a ^^^ (if e then 2 else 1) < 4 :=
  Nat.xor_lt_two_pow (n := 2) ha (by cases e <;> decide)

omit S H hm in
theorem sw_xor : ∀ p < 8, ∀ u < 16, ∀ s < 2, ∀ e : Bool,
    sw p (u ^^^ 2 ^ (2 * s + if e then 1 else 0)) s = sw p u s := by decide +kernel

omit hm H in
theorem Setup.new_ins (hm : 13 + 2 * m ≤ B) (hg : Far n k g) {ps : List ℕ} {U : ℕ} (hU : U.testBit 0 = false) :
    S.New y g w ps U ⊆ S.Ins y g w := by
  rintro v ⟨a, ha, u, hu, x, e, h, rfl⟩
  refine ⟨a, ha, u, hu, x, e, ?_, rfl⟩
  rcases h with ⟨s, hs, rfl, _⟩ | ⟨rfl, h⟩
  · exact S.arc_line hm hg hs u
  · rintro rfl; rw [hU] at h; cases h

theorem Setup.new_good {ps : List ℕ} {U : ℕ} (hp : ∀ a, ps.getD a 0 < 8) : Good c (S.New y g w ps U) := by
  rintro v ⟨a, ha, u, hu, x, e, h, rfl⟩
  refine ⟨⟨a, ha, u, hu, x, !e, h, st_rn _ _ _⟩, ?_⟩
  rw [st_c]
  rcases h with ⟨s, hs, rfl, h⟩ | ⟨rfl, h⟩
  · rw [S.ci_gpos hm H hs]
    exact ⟨a, ha, _, xor16 hu (by split <;> omega), _, e, .inl ⟨s, hs, rfl, by rw [sw_xor _ (hp a) u hu s hs]; exact h⟩, rfl⟩
  · rw [S.ci_mv hm H]
    exact ⟨_, xor4 ha e, u, hu, _, e, .inr ⟨rfl, h⟩, rfl⟩

theorem Setup.mem_ins {a u : ℕ} (ha : a < 4) (hu : u < 16) {x : ZMod n} {e : Bool} :
    st (S.ci y g w a u) x e ∈ S.Ins y g w ↔ InArc k g u x := by
  constructor
  · rintro ⟨a', ha', u', hu', x', e', h, h'⟩
    obtain ⟨h1, rfl, _⟩ := st_inj (S.ci_cn H _ _) (S.ci_cn H _ _) h'
    obtain ⟨rfl, rfl⟩ := S.ci_inj hm H ha ha' hu hu' h1
    exact h
  · exact fun h => ⟨a, ha, u, hu, x, e, h, rfl⟩

theorem Setup.mem_new {ps : List ℕ} {U : ℕ} {a u : ℕ} (ha : a < 4) (hu : u < 16) {x : ZMod n} {e : Bool} :
    st (S.ci y g w a u) x e ∈ S.New y g w ps U ↔ ((∃ s < 2, x = gpos k g s ∧ sw (ps.getD a 0) u s = true) ∨
    (x = g ∧ U.testBit u = true)) := by
  constructor
  · rintro ⟨a', ha', u', hu', x', e', h, h'⟩
    obtain ⟨h1, rfl, _⟩ := st_inj (S.ci_cn H _ _) (S.ci_cn H _ _) h'
    obtain ⟨rfl, rfl⟩ := S.ci_inj hm H ha ha' hu hu' h1
    exact h
  · exact fun h => ⟨a, ha, u, hu, x, e, h, rfl⟩

theorem Setup.ins_rn {v : P n} (h : v ∈ S.Ins y g w) : v * rn ∈ S.Ins y g w := by
  obtain ⟨a, ha, u, hu, x, e, h, rfl⟩ := h
  exact ⟨a, ha, u, hu, x, !e, h, st_rn _ _ _⟩

omit S H hm in
/-- the stack at a node of the finite picture -/
noncomputable def nd {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B) (y : P n) (g : ZMod n) (w : Finset ℕ)
    (x : Node) : P n := st (S.ci y g w x.1 x.2.1) (gpos k g x.2.2.1) x.2.2.2

theorem Setup.nd_inj {x x' : Node} (hx : IsNode x) (hx' : IsNode x') (h : nd S y g w x = nd S y g w x') : x = x' := by
  obtain ⟨a, u, s, e⟩ := x
  obtain ⟨a', u', s', e'⟩ := x'
  obtain ⟨h1, h2, h3, _⟩ := hx
  obtain ⟨h1', h2', h3', _⟩ := hx'
  obtain ⟨e1, e2, e3⟩ := st_inj (S.ci_cn H _ _) (S.ci_cn H _ _) h
  obtain ⟨e4, e5⟩ := S.ci_inj hm H h1 h1' h2 h2' e1
  have e6 := S.gpos_inj hm H.far h3 h3' e2
  simp only at e3 e4 e5 e6
  rw [e3, e4, e5, e6]

omit S H hm in
theorem endN_node {i : ℕ} (hi : i < 8) : IsNode (endN i) := by
  interval_cases i <;> simp [endN, IsNode]
omit S H hm in
theorem endN_inj : ∀ i < 8, ∀ j < 8, endN i = endN j → i = j := by decide

/-- an end of the units -/
theorem Setup.ins_end {v : P n} (h : v ∈ S.Ins y g w) (h' : v * rm ∉ S.Ins y g w) :
    ∃ i < 8, v = nd S y g w (endN i) := by
  obtain ⟨a, ha, u, hu, x, e, h, rfl⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := S.gpos_val hm H.far
  have hu0 : u = 0 := by
    by_contra h0
    apply h'
    cases e
    · rw [st_rm_false, S.mem_ins hm H ha hu]; exact fun h => absurd h h0
    · rw [st_rm_true, S.mem_ins hm H ha hu]; exact fun h => absurd h h0
  subst hu0
  have hx := h rfl
  cases e
  · rw [st_rm_false, S.mem_ins hm H ha hu, InArc, Classical.not_imp] at h'
    have h1 := h'.2
    have h2 : (x + 1).val = x.val + 1 := by rw [val_right (by rw [S.val_one]; omega), S.val_one]
    rw [h2] at h1
    refine ⟨2 * a + 1, by omega, ?_⟩
    have h3 : x = gpos k g 1 := ZMod.val_injective n (by omega)
    simp only [nd, endN, show (2 * a + 1) % 2 ≠ 0 by omega, ite_false, show (2 * a + 1) / 2 = a by omega, h3]
  · rw [st_rm_true, S.mem_ins hm H ha hu, InArc, Classical.not_imp] at h'
    have h1 := h'.2
    have h2 : (x - 1).val = x.val - 1 := by rw [ZMod.val_sub (by rw [S.val_one]; omega), S.val_one]
    rw [h2] at h1
    refine ⟨2 * a, by omega, ?_⟩
    have h3 : x = gpos k g 0 := ZMod.val_injective n (by omega)
    simp only [nd, endN, show (2 * a) % 2 = 0 by omega, ite_true, show (2 * a) / 2 = a by omega, h3]

theorem Setup.end_ins {i : ℕ} (hi : i < 8) :
    nd S y g w (endN i) ∈ S.Ins y g w ∧ nd S y g w (endN i) * rm ∉ S.Ins y g w := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := S.gpos_val hm H.far
  unfold nd endN
  split
  · refine ⟨(S.mem_ins hm H (by simp; omega) (by simp)).2 (S.arc_line hm H.far (by simp) _), ?_⟩
    simp only
    rw [st_rm_true, S.mem_ins hm H (by omega) (by omega)]
    intro h
    have h2 : (gpos k g 0 - 1).val = (gpos k g 0).val - 1 := by rw [ZMod.val_sub (by rw [S.val_one]; omega), S.val_one]
    have := h rfl
    omega
  · refine ⟨(S.mem_ins hm H (by simp; omega) (by simp)).2 (S.arc_line hm H.far (by simp) _), ?_⟩
    simp only
    rw [st_rm_false, S.mem_ins hm H (by omega) (by omega)]
    intro h
    have h2 : (gpos k g 1 + 1).val = (gpos k g 1).val + 1 := by
      rw [val_right (by rw [S.val_one]; omega), S.val_one]
    have := h rfl
    omega

end
end FlipsK
