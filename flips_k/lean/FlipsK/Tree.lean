import FlipsK.Blocks

/-!
# Clusters

A *cluster* consists of the circles obtained from one circle by using `c` on the blocks `3, …, 6`, `9, …, 12` and
`13, …, 2 m + 12`. We switch squares region by region, until each cluster is connected.
-/

namespace FlipsK
open Equiv

section
variable {n : ℕ} [NeZero n]

open Classical in
/-- the second pairing: use `c` on the stacks in `Q`, and turn over everything elsewhere -/
noncomputable def bS (c : P n) (Q : Set (P n)) (v : P n) : P n := if v ∈ Q then v * c else v * rn

/-- connected by the flip of all pancakes but one, and the second pairing -/
abbrev Cq (c : P n) (Q : Set (P n)) : P n → P n → Prop := Conn (Rn (· * rm) (bS c Q))

/-- closed under both flips of the squares -/
def Good (c : P n) (Q : Set (P n)) : Prop := ∀ v ∈ Q, v * rn ∈ Q ∧ v * c ∈ Q

/-- the stacks at the pairs (circle, gap) given by `T` -/
def Sw (T : P n → ZMod n → Prop) : Set (P n) := {v | ∃ y g e, Cn y ∧ v = st y g e ∧ T y g}

theorem mem_Sw {T : P n → ZMod n → Prop} {y : P n} {g e} (hy : Cn y) : st y g e ∈ Sw T ↔ T y g := by
  constructor
  · rintro ⟨y', g', e', h, h1, h2⟩
    obtain ⟨rfl, rfl, _⟩ := st_inj hy h h1; exact h2
  · exact fun h => ⟨y, g, e, hy, rfl, h⟩

theorem bS_in {c : P n} {Q : Set (P n)} {v : P n} (h : v ∈ Q) : bS c Q v = v * c := ite_eq_left h
theorem bS_out {c : P n} {Q : Set (P n)} {v : P n} (h : v ∉ Q) : bS c Q v = v * rn := ite_eq_right h

variable {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B)
include S

theorem Setup.rm_invol : Function.Involutive (fun v : P n => v * rm) := fun v => by simp [mul_assoc, rm_rm]
theorem Setup.rm_ne (v : P n) : v * rm ≠ v := by
  intro h
  have h1 : (rm : P n) = 1 := mul_left_cancel (h.trans (mul_one v).symm)
  have h2 := congrArg (fun f : P n => (f (-1)).val) h1
  have h3 := congrArg (fun f : P n => f 0) h1
  simp only [rm_apply, Perm.one_apply] at h2 h3
  have h4 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -h3
  rw [ZMod.natCast_eq_zero_iff] at h4
  have := S.n3
  exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

theorem Setup.rn_ne (v : P n) : v * rn ≠ v := by
  intro h
  have h1 : (rn : P n) = 1 := mul_left_cancel (h.trans (mul_one v).symm)
  have h3 := congrArg (fun f : P n => f 0) h1
  simp only [rn_apply, Perm.one_apply] at h3
  have h4 : ((1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -h3
  rw [ZMod.natCast_eq_zero_iff] at h4
  have := S.n3
  exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)

theorem Setup.c_ne (v : P n) : v * c ≠ v := by
  intro h
  have h1 : c = 1 := mul_left_cancel (h.trans (mul_one v).symm)
  exact S.ne (by rw [h1]; rfl)

omit S in
theorem Good.rn_mem {Q : Set (P n)} (hQ : Good c Q) {v : P n} : v * rn ∈ Q ↔ v ∈ Q :=
  ⟨fun h => by have := (hQ _ h).1; rwa [mul_assoc, rn_rn, mul_one] at this, fun h => (hQ _ h).1⟩

theorem Setup.bS_invol {Q : Set (P n)} (hQ : Good c Q) : Function.Involutive (bS c Q) := by
  intro v
  by_cases h : v ∈ Q
  · rw [bS_in h, bS_in (hQ v h).2, mul_assoc, S.inv, mul_one]
  · rw [bS_out h, bS_out (fun h' => h (hQ.rn_mem.1 h')), mul_assoc, rn_rn, mul_one]

theorem Setup.bS_ne (Q : Set (P n)) (v : P n) : bS c Q v ≠ v := by
  by_cases h : v ∈ Q
  · rw [bS_in h]; exact S.c_ne v
  · rw [bS_out h]; exact S.rn_ne v

omit S in
theorem Good.union {Q I : Set (P n)} (hQ : Good c Q) (hI : Good c I) : Good c (Q ∪ I) := fun v hv =>
  hv.elim (fun h => ⟨.inl (hQ v h).1, .inl (hQ v h).2⟩) fun h => ⟨.inr (hI v h).1, .inr (hI v h).2⟩

/-- Switch new squares, at most one pair of places on each old cycle: nothing is disconnected, and the members of the
new squares are joined. -/
theorem Setup.layer {Q I : Set (P n)} (hQ : Good c Q) (hI : Good c I) (hd : ∀ v ∈ I, v ∉ Q)
    (H : ∀ v ∈ I, ∀ w ∈ I, Cq c Q v w → w = v ∨ w = v * rn) :
    (∀ x y, Cq c Q x y → Cq c (Q ∪ I) x y) ∧ ∀ v ∈ I, Cq c (Q ∪ I) v (v * c) := by
  refine ⟨fun x y h => ?_, fun v hv => .of (.inr (bS_in (.inr hv)).symm)⟩
  have : NeZero n := inferInstance
  refine family S.rm_invol (S.bS_invol hQ) S.rm_ne (S.bS_ne Q) I (fun v hv => ?_) (fun v hv => ?_) (fun v hv w hw h => ?_) h
  · rw [bS_out (hd v hv)]; exact (hI v hv).1
  · by_cases h : v ∈ Q
    · rw [bS_in h, bS_in (.inl h)]
    · rw [bS_out h, bS_out (by rintro (h' | h') <;> contradiction)]
  · rw [bS_out (hd v hv)]; exact H v hv w hw h

/-! ## Circles -/

omit S in
theorem arc_edge (Q : Set (P n)) (y : P n) (g : ZMod n) : Cq c Q (st y g false) (st y (g + 1) true) :=
  .of (.inl (st_rm_false y g).symm)
omit S in
theorem gap_edge {Q : Set (P n)} {y : P n} {g : ZMod n} {e} (h : st y g e ∉ Q) : Cq c Q (st y g e) (st y g !e) :=
  .of (.inr (by rw [bS_out h, st_rn]))

omit S in
/-- with nothing switched, each circle is connected -/
theorem circle0 (y : P n) (g : ZMod n) (e : Bool) : Cq c ∅ (st y 0 true) (st y g e) := by
  have key : ∀ i : ℕ, Cq c ∅ (st y 0 true) (st y (i : ZMod n) true) := by
    intro i
    induction i with
    | zero => simpa using Conn.rfl'
    | succ i ih =>
      push_cast
      exact (ih.trans (gap_edge (by simp))).trans (arc_edge _ _ _)
  have h := key g.val
  rw [ZMod.natCast_zmod_val] at h
  cases e
  · exact h.trans (gap_edge (by simp))
  · exact h

/-! ## The order in which regions are used -/

omit S in
section
def ofs (j : Bool) : ℕ := if j then 9 else 3
/-- the region used at stage `s`; the two regions chosen by `j` come first -/
def qs (j : Bool) : ℕ → ℕ
  | 0 => if j then 5 else 2
  | 1 => if j then 6 else 3
  | 2 => if j then 2 else 5
  | 3 => if j then 3 else 6
  | s + 4 => s + 7
/-- the blocks used before stage `s` -/
def Zs (j : Bool) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => Finset.Ico (ofs j) (ofs j + 2)
  | 2 => Finset.Ico (ofs j) (ofs j + 4)
  | 3 => Finset.Ico (ofs j) (ofs j + 4) ∪ Finset.Ico (ofs !j) (ofs (!j) + 2)
  | s + 4 => Finset.Ico 3 7 ∪ Finset.Ico 9 (13 + 2 * s)
/-- the state of these blocks on the lines of stage `s` -/
def des (j : Bool) (s : ℕ) : Finset ℕ := if s = 1 then {ofs j} else ∅
def AA : Finset ℕ := Finset.Ico 3 7 ∪ Finset.Ico 9 13

theorem Zs_succ (j : Bool) (s : ℕ) : Zs j (s + 1) = Zs j s ∪ {2 * qs j s - 1, 2 * qs j s} := by
  match s with
  | 0 => cases j <;> decide
  | 1 => cases j <;> decide
  | 2 => cases j <;> decide
  | 3 => cases j <;> decide
  | s + 4 =>
    ext i
    simp only [Zs, qs, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
theorem Zs_new (j : Bool) (s : ℕ) : ∀ i ∈ Zs j s, i ≠ 2 * qs j s - 1 ∧ i ≠ 2 * qs j s := by
  match s with
  | 0 => cases j <;> decide
  | 1 => cases j <;> decide
  | 2 => cases j <;> decide
  | 3 => cases j <;> decide
  | s + 4 =>
    intro i
    simp only [Zs, qs, Finset.mem_union, Finset.mem_Ico]; omega
theorem Zs_mono (j : Bool) {s s' : ℕ} (h : s ≤ s') : Zs j s ⊆ Zs j s' := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (by rw [Zs_succ]; exact Finset.subset_union_left)
theorem Zs_AA (j : Bool) {s : ℕ} (h : s ≤ 4) : Zs j s ⊆ AA := (Zs_mono j h).trans (by cases j <;> decide)
theorem Zs_indep (j j' : Bool) {s : ℕ} (h : 4 ≤ s) : Zs j s = Zs j' s := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h; rfl
theorem qs_indep (j j' : Bool) {s : ℕ} (h : 4 ≤ s) : qs j s = qs j' s := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h; rfl
theorem des_indep (j j' : Bool) {s : ℕ} (h : 4 ≤ s) : des j s = des j' s := by
  simp [des, show s ≠ 1 by omega]
theorem Zs_le (j : Bool) (m : ℕ) : ∀ i ∈ Zs j (m + 4), 3 ≤ i ∧ i < 13 + 2 * m := by
  intro i
  simp only [Zs, Finset.mem_union, Finset.mem_Ico]; omega
theorem des_sub (j : Bool) (s : ℕ) : des j s ⊆ Zs j s := by
  unfold des; split
  · next h => subst h; cases j <;> decide
  · simp
theorem qs_inj (j : Bool) {s s' : ℕ} (h : qs j s = qs j s') : s = s' := by
  match s, s' with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => cases j <;> simp [qs] at h
  | 0, s + 4 | 1, s + 4 | 2, s + 4 | 3, s + 4 => cases j <;> simp [qs] at h <;> omega
  | s + 4, 0 | s + 4, 1 | s + 4, 2 | s + 4, 3 => cases j <;> simp [qs] at h <;> omega
  | s + 4, s' + 4 => simp [qs] at h; omega
theorem qs_ge (j : Bool) (s : ℕ) : 2 ≤ qs j s := by
  match s with
  | 0 | 1 | 2 | 3 => cases j <;> decide
  | s + 4 => simp [qs]
theorem gp_even (n k q : ℕ) [NeZero n] : gp n k (2 * q) = gapN n k q := by
  rw [gp, show (2 * q + 1) / 2 = q by omega]
theorem gp_odd (n k q : ℕ) [NeZero n] (h : 1 ≤ q) : gp n k (2 * q - 1) = gapN n k q := by
  rw [gp, show (2 * q - 1 + 1) / 2 = q by omega]
end

/-! ## Zeroing blocks -/

/-- bring the blocks in `Z` to state 0 -/
noncomputable def Setup.zr (Z : Finset ℕ) (y : P n) : P n := y * S.phi (cs c k t B y ∩ Z)

theorem Setup.zr_phi {Z w : Finset ℕ} (hZ : Z ⊆ Finset.Ico 3 B) (hw : w ⊆ Z) (y : P n) :
    S.zr Z (y * S.phi w) = S.zr Z y := by
  rw [zr, zr, S.cs_phi y (hw.trans hZ), mul_assoc, S.phi_mul]
  congr 2
  ext i
  have := @hw i
  simp only [Finset.mem_symmDiff, Finset.mem_inter]; tauto

theorem Setup.zr_zr {Z Z' : Finset ℕ} (hZ : Z ⊆ Finset.Ico 3 B) (h : Z' ⊆ Z) (y : P n) :
    S.zr Z (S.zr Z' y) = S.zr Z y := S.zr_phi hZ (Finset.inter_subset_right.trans h) y

theorem Setup.cs_zr {Z : Finset ℕ} (hZ : Z ⊆ Finset.Ico 3 B) (y : P n) :
    cs c k t B (S.zr Z y) = cs c k t B y \ Z := by
  rw [zr, S.cs_phi y (Finset.inter_subset_right.trans hZ)]
  ext i
  simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff]; tauto

/-! ## The lines -/

/-- the choice of the first two regions depends only on the other blocks -/
noncomputable def Setup.jj (J : P n → Bool) (y : P n) : Bool := J (S.zr AA y)

/-- the line of stage `s` -/
def Setup.Ln (J : P n → Bool) (s : ℕ) (y : P n) (g : ZMod n) : Prop :=
  g = gapN n k (qs (S.jj J y) s) ∧ cs c k t B y ∩ Zs (S.jj J y) s = des (S.jj J y) s

/-- all lines before stage `N` -/
def Setup.Tr (J : P n → Bool) (N : ℕ) : Set (P n) := Sw fun y g => ∃ s < N, S.Ln J s y g

variable {m : ℕ} (hm : 13 + 2 * m ≤ B)
include hm

omit S in
theorem ZsB (j : Bool) {s : ℕ} (hs : s ≤ m + 4) : Zs j s ⊆ Finset.Ico 3 B := fun i hi => by
  have := Zs_le j m i (Zs_mono j hs hi); rw [Finset.mem_Ico]; omega
omit S in
theorem AAB : AA ⊆ Finset.Ico 3 B := fun i hi => by
  simp only [AA, Finset.mem_union, Finset.mem_Ico] at *; omega

theorem Setup.jj_AA (J : P n → Bool) {w : Finset ℕ} (hw : w ⊆ AA) (y : P n) : S.jj J (y * S.phi w) = S.jj J y := by
  rw [jj, jj, S.zr_phi (AAB hm) hw]

/-- changing blocks used before stage `s` does not change which blocks these are -/
theorem Setup.stab (J : P n → Bool) {s s' : ℕ} {w : Finset ℕ} (y : P n) (h : s' ≤ s ∨ s' ≤ s + 1 ∧ s ≠ 4)
    (hw : w ⊆ Zs (S.jj J y) s') : 4 ≤ s ∨ S.jj J (y * S.phi w) = S.jj J y := by
  by_cases h4 : 4 ≤ s
  · exact .inl h4
  · exact .inr (S.jj_AA hm J (hw.trans (Zs_AA _ (by omega))) y)

theorem Setup.ZsEq (J : P n → Bool) {s s' : ℕ} {w : Finset ℕ} (y : P n) (h : s' ≤ s + 1)
    (hw : w ⊆ Zs (S.jj J y) s') : Zs (S.jj J (y * S.phi w)) s = Zs (S.jj J y) s ∧
      qs (S.jj J (y * S.phi w)) s = qs (S.jj J y) s ∧ des (S.jj J (y * S.phi w)) s = des (S.jj J y) s := by
  by_cases h4 : 4 ≤ s
  · exact ⟨Zs_indep _ _ h4, qs_indep _ _ h4, des_indep _ _ h4⟩
  · rw [S.jj_AA hm J (hw.trans (Zs_AA _ (by omega))) y]; exact ⟨rfl, rfl, rfl⟩

theorem Setup.qs_ok (j : Bool) {s : ℕ} (hs : s < m + 4) : Okb B (2 * qs j s - 1) ∧ Okb B (2 * qs j s) := by
  have h : ∀ i ∈ Zs j (s + 1), Okb B i := fun i hi => by simpa [Okb] using ZsB hm j (by omega) hi
  rw [Zs_succ] at h
  exact ⟨h _ (by simp), h _ (by simp)⟩

theorem Setup.far_qs (j : Bool) {s : ℕ} (hs : s < m + 4) : Far n k (gapN n k (qs j s)) := by
  rw [← gp_even]; exact S.far_gp (S.qs_ok hm j hs).2

/-- using `c` at the gap of region `q` is using it on a block -/
theorem Setup.mv_block (j : Bool) {s : ℕ} (hs : s < m + 4) (e : Bool) :
    ∃ i ∈ ({2 * qs j s - 1, 2 * qs j s} : Finset ℕ), mv c (gapN n k (qs j s)) e = S.phi {i} := by
  obtain ⟨h1, h2⟩ := S.qs_ok hm j hs
  have := qs_ge j s
  cases e
  · refine ⟨2 * qs j s - 1, by simp, ?_⟩
    rw [S.phi_single h1, fl, gp_odd _ _ _ (by omega)]
    rw [show sd (2 * qs j s - 1) = false by simp [sd]; omega]
  · refine ⟨2 * qs j s, by simp, ?_⟩
    rw [S.phi_single h2, fl, gp_even]
    rw [show sd (2 * qs j s) = true by simp [sd]]

theorem Setup.Ln_mv (J : P n → Bool) {s : ℕ} (hs : s < m + 4) {y : P n} {g : ZMod n} (h : S.Ln J s y g) (e : Bool) :
    ∃ i ∈ ({2 * qs (S.jj J y) s - 1, 2 * qs (S.jj J y) s} : Finset ℕ), mv c g e = S.phi {i} ∧
      S.Ln J s (y * S.phi {i}) g := by
  obtain ⟨i, hi, hi'⟩ := S.mv_block hm (S.jj J y) hs e
  rw [← h.1] at hi'
  refine ⟨i, hi, hi', ?_⟩
  have hiZ : ({i} : Finset ℕ) ⊆ Zs (S.jj J y) (s + 1) := by
    rw [Zs_succ, Finset.singleton_subset_iff]; exact Finset.mem_union_right _ hi
  obtain ⟨e1, e2, e3⟩ := S.ZsEq hm J y le_rfl hiZ
  refine ⟨by rw [e2]; exact h.1, ?_⟩
  rw [e1, e3, ← h.2, S.cs_phi y (hiZ.trans (ZsB hm _ (by omega)))]
  ext l
  have := Zs_new (S.jj J y) s l
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | ⟨h1, _⟩, h2⟩
    · exact ⟨h1.1, h2⟩
    · subst h1; have := this h2; tauto
  · rintro ⟨h1, h2⟩
    refine ⟨.inl ⟨h1, fun h3 => ?_⟩, h2⟩
    subst h3; have := this h2; tauto

theorem Setup.good_Sw {T : P n → ZMod n → Prop} (h : ∀ y g e, Cn y → T y g → Far n k g ∧ T (y * mv c g e) g) :
    Good c (Sw T) := by
  rintro _ ⟨y, g, e, hy, rfl, ht⟩
  obtain ⟨h1, h2⟩ := h y g e hy ht
  exact ⟨by rw [st_rn, mem_Sw hy]; exact ht, by rw [st_c, mem_Sw (S.cn_mv hy h1 e)]; exact h2⟩

theorem Setup.good_ln (J : P n → Bool) {s : ℕ} (hs : s < m + 4) : Good c (Sw (S.Ln J s)) := by
  refine S.good_Sw hm fun y g e _ h => ⟨by rw [h.1]; exact S.far_qs hm _ hs, ?_⟩
  obtain ⟨i, _, h1, h2⟩ := S.Ln_mv hm J hs h e
  rw [h1]; exact h2

theorem Setup.good_tr (J : P n → Bool) {N : ℕ} (hN : N ≤ m + 4) : Good c (S.Tr J N) := by
  refine S.good_Sw hm fun y g e _ => ?_
  rintro ⟨s, hs, h⟩
  refine ⟨by rw [h.1]; exact S.far_qs hm _ (by omega), s, hs, ?_⟩
  obtain ⟨i, _, h1, h2⟩ := S.Ln_mv hm J (by omega) h e
  rw [h1]; exact h2

omit hm in
theorem Setup.tr_succ (J : P n → Bool) (N : ℕ) : S.Tr J (N + 1) = S.Tr J N ∪ Sw (S.Ln J N) := by
  ext v
  constructor
  · rintro ⟨y, g, e, hy, rfl, s, hs, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
    · exact .inl ⟨y, g, e, hy, rfl, s, h', h⟩
    · exact .inr ⟨y, g, e, hy, rfl, h⟩
  · rintro (⟨y, g, e, hy, rfl, s, hs, h⟩ | ⟨y, g, e, hy, rfl, h⟩)
    · exact ⟨y, g, e, hy, rfl, s, by omega, h⟩
    · exact ⟨y, g, e, hy, rfl, N, by omega, h⟩

omit hm in
theorem Setup.exists_cn (v : P n) : ∃ y g e, Cn y ∧ v = st y g e := exists_st S.n3 v

omit hm in
/-- A function of the circle that no switched square changes is constant on connected sets. -/
theorem Setup.inv_conn {β : Type*} {Q : Set (P n)} (F : P n → β)
    (h : ∀ y g e, Cn y → st y g e ∈ Q → Far n k g ∧ F (y * mv c g e) = F y) {y y' : P n} {g g' e e'} (hy : Cn y)
    (hy' : Cn y') (hc : Cq c Q (st y g e) (st y' g' e')) : F y = F y' := by
  have key : ∀ v w, Cq c Q v w → ∀ y g e y' g' e', Cn y → Cn y' → v = st y g e → w = st y' g' e' → F y = F y' := by
    intro v w hc
    induction hc with
    | rel v w hvw =>
      rintro y g e y' g' e' hy hy' rfl rfl
      rcases hvw with hvw | hvw
      · cases e
        · beta_reduce at hvw
          rw [st_rm_false] at hvw; rw [(st_inj hy' hy hvw).1]
        · beta_reduce at hvw
          rw [st_rm_true] at hvw; rw [(st_inj hy' hy hvw).1]
      · by_cases hm : st y g e ∈ Q
        · rw [bS_in hm, st_c] at hvw
          obtain ⟨h1, h2⟩ := h y g e hy hm
          rw [(st_inj hy' (S.cn_mv hy h1 e) hvw).1, h2]
        · rw [bS_out hm, st_rn] at hvw; rw [(st_inj hy' hy hvw).1]
    | refl v => rintro y g e y' g' e' hy hy' rfl h; rw [(st_inj hy hy' h).1]
    | symm v w _ ih => intro y g e y' g' e' hy hy' h h'; exact (ih _ _ _ _ _ _ hy' hy h' h).symm
    | trans u v w _ _ ih1 ih2 =>
      intro y g e y' g' e' hy hy' h h'
      obtain ⟨z, g1, e1, hz, rfl⟩ := S.exists_cn v
      exact (ih1 _ _ _ _ _ _ hy hz h rfl).trans (ih2 _ _ _ _ _ _ hz hy' rfl h')
  exact key _ _ hc _ _ _ _ _ _ hy hy' rfl rfl

/-- blocks used before stage `s`, brought to state 0 -/
noncomputable def Setup.Fs (J : P n → Bool) (s : ℕ) (y : P n) : P n := S.zr (Zs (S.jj J y) s) y

theorem Setup.Fs_tr (J : P n → Bool) {N : ℕ} (hN : N ≤ m + 4) (y : P n) (g : ZMod n) (e : Bool) (hy : Cn y)
    (h : st y g e ∈ S.Tr J N) : Far n k g ∧ S.Fs J N (y * mv c g e) = S.Fs J N y := by
  obtain ⟨s, hs, h⟩ := (mem_Sw hy).1 h
  refine ⟨by rw [h.1]; exact S.far_qs hm _ (by omega), ?_⟩
  obtain ⟨i, hi, h1, _⟩ := S.Ln_mv hm J (by omega) h e
  have hiZ : ({i} : Finset ℕ) ⊆ Zs (S.jj J y) (s + 1) := by
    rw [Zs_succ, Finset.singleton_subset_iff]; exact Finset.mem_union_right _ hi
  have hiN := hiZ.trans (Zs_mono _ (show s + 1 ≤ N by omega))
  rw [h1, Fs, Fs, (S.ZsEq hm J y (Nat.le_succ N) hiN).1, S.zr_phi (ZsB hm _ hN) hiN]

theorem Setup.Ln_inj (J : P n → Bool) {s : ℕ} (hs : s < m + 4) {y y' : P n} {g g' : ZMod n} (h : S.Ln J s y g)
    (h' : S.Ln J s y' g') (e : S.Fs J s y = S.Fs J s y') : y = y' ∧ g = g' := by
  have hj : Zs (S.jj J y) s = Zs (S.jj J y') s ∧ qs (S.jj J y) s = qs (S.jj J y') s ∧
      des (S.jj J y) s = des (S.jj J y') s := by
    by_cases h4 : 4 ≤ s
    · exact ⟨Zs_indep _ _ h4, qs_indep _ _ h4, des_indep _ _ h4⟩
    · have : S.jj J y = S.jj J y' := by
        have h1 := congrArg (S.zr AA) e
        rw [Fs, Fs, S.zr_zr (AAB hm) (Zs_AA _ (by omega)), S.zr_zr (AAB hm) (Zs_AA _ (by omega))] at h1
        rw [jj, jj, h1]
      rw [this]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3⟩ := hj
  refine ⟨?_, by rw [h.1, h'.1, e2]⟩
  rw [Fs, Fs, zr, zr, h.2, h'.2, e3] at e
  exact mul_right_cancel e

/-- one more stage of lines -/
theorem Setup.tr_step (J : P n → Bool) {N : ℕ} (hN : N < m + 4) :
    (∀ x y, Cq c (S.Tr J N) x y → Cq c (S.Tr J (N + 1)) x y) ∧
      ∀ v ∈ Sw (S.Ln J N), Cq c (S.Tr J (N + 1)) v (v * c) := by
  rw [S.tr_succ]
  refine S.layer (S.good_tr hm J hN.le) (S.good_ln hm J hN) ?_ ?_
  · rintro _ ⟨y, g, e, hy, rfl, h⟩ h'
    obtain ⟨s, hs, h'⟩ := (mem_Sw hy).1 h'
    have h1 := S.gapN_val (q := qs (S.jj J y) N) (by have := (S.qs_ok hm (S.jj J y) hN).2.2; omega)
    have h2 := S.gapN_val (q := qs (S.jj J y) s) (by
      have := (S.qs_ok hm (S.jj J y) (show s < m + 4 by omega)).2.2; omega)
    rw [← h.1] at h1
    rw [← h'.1, h1] at h2
    have := Nat.eq_of_mul_eq_mul_left S.k0 h2
    have := qs_inj (S.jj J y) (show qs (S.jj J y) N = qs (S.jj J y) s by omega)
    omega
  · rintro _ ⟨y, g, e, hy, rfl, h⟩ _ ⟨y', g', e', hy', rfl, h'⟩ hc
    have h1 := S.inv_conn (S.Fs J N) (S.Fs_tr hm J hN.le) hy hy' hc
    obtain ⟨rfl, rfl⟩ := S.Ln_inj hm J hN h h' h1
    by_cases he : e' = e
    · exact .inl (by rw [he])
    · exact .inr (by rw [st_rn]; congr 1; cases e <;> cases e' <;> simp_all)

omit hm in
/-- the circles `y` and `y'` are connected -/
abbrev Cc (c : P n) (Q : Set (P n)) (y y' : P n) : Prop := ∀ g e g' e', Cq c Q (st y g e) (st y' g' e')

theorem Setup.tr_all (J : P n → Bool) : ∀ N ≤ m + 4,
    ∀ y, Cn y → ∀ w ⊆ Zs (S.jj J y) N, Cc c (S.Tr J N) y (y * S.phi w) := by
  intro N
  induction N with
  | zero =>
    intro _ y _ w hw g e g' e'
    have h0 : S.Tr J 0 = ∅ := by
      ext v; constructor
      · rintro ⟨_, _, _, _, _, _, h, _⟩; omega
      · exact fun h => h.elim
    rw [Finset.subset_empty.1 hw, S.phi_empty, mul_one, h0]
    exact (circle0 y g e).symm.trans (circle0 y g' e')
  | succ N ih =>
    intro hN y hy w hw
    have hN' : N ≤ m + 4 := by omega
    obtain ⟨st1, st2⟩ := S.tr_step hm J (show N < m + 4 by omega)
    have ih' : ∀ y, Cn y → ∀ w ⊆ Zs (S.jj J y) N, Cc c (S.Tr J (N + 1)) y (y * S.phi w) :=
      fun y hy w hw g e g' e' => st1 _ _ (ih hN' y hy w hw g e g' e')
    -- one new block
    have one : ∀ y, Cn y → ∀ i ∈ ({2 * qs (S.jj J y) N - 1, 2 * qs (S.jj J y) N} : Finset ℕ),
        Cc c (S.Tr J (N + 1)) y (y * S.phi {i}) := by
      intro y hy i hi
      set j := S.jj J y with hj
      set u := symmDiff (cs c k t B y ∩ Zs j N) (des j N) with hu
      have huZ : u ⊆ Zs j N := by
        intro l hl
        have := @des_sub j N l
        simp only [hu, Finset.mem_symmDiff, Finset.mem_inter] at hl; tauto
      obtain ⟨e1, e2, e3⟩ := S.ZsEq hm J y (Nat.le_succ N) huZ
      have hln : S.Ln J N (y * S.phi u) (gapN n k (qs j N)) := by
        refine ⟨by rw [e2], ?_⟩
        rw [e1, e3, S.cs_phi y (huZ.trans (ZsB hm _ hN'))]
        ext l
        have := @des_sub j N l
        simp only [hu, Finset.mem_symmDiff, Finset.mem_inter]; tauto
      have hq := qs_ge j N
      have hok := S.qs_ok hm j (show N < m + 4 by omega)
      obtain ⟨e, he⟩ : ∃ e, mv c (gapN n k (qs j N)) e = S.phi {i} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · refine ⟨false, ?_⟩
          rw [S.phi_single hok.1, fl, gp_odd _ _ _ (by omega)]
          rw [show sd (2 * qs j N - 1) = false by simp [sd]; omega]
        · refine ⟨true, ?_⟩
          rw [S.phi_single hok.2, fl, gp_even]
          rw [show sd (2 * qs j N) = true by simp [sd]]
      have h1 := st2 _ ⟨_, _, e, S.cn_phi hy u, rfl, hln⟩
      rw [st_c, he] at h1
      have hiZ : ({i} : Finset ℕ) ⊆ Zs (S.jj J y) (N + 1) := by
        rw [Zs_succ, Finset.singleton_subset_iff]; exact Finset.mem_union_right _ hi
      have h2 := ih' (y * S.phi {i}) (S.cn_phi hy _) u (by rw [(S.ZsEq hm J y le_rfl hiZ).1]; exact huZ)
      have h3 : y * S.phi {i} * S.phi u = y * S.phi u * S.phi {i} := by
        rw [mul_assoc, mul_assoc, S.phi_mul, S.phi_mul, symmDiff_comm]
      intro g e' g' e''
      exact ((ih' y hy u huZ g e' _ _).trans h1).trans (by rw [← h3]; exact (h2 _ _ _ _).symm)
    -- all blocks
    have gen : ∀ w : Finset ℕ, w ⊆ Zs (S.jj J y) (N + 1) → Cc c (S.Tr J (N + 1)) y (y * S.phi w) := by
      intro w
      induction w using Finset.induction_on with
      | empty => intro _; exact ih' y hy ∅ (by simp)
      | insert i w hi ihw =>
        intro hw
        have hw' := (Finset.subset_insert i w).trans hw
        have h1 := ihw hw'
        have h2 : y * S.phi (insert i w) = y * S.phi w * S.phi {i} := by
          rw [mul_assoc, S.phi_mul]; congr 2
          ext l; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | h)
            · exact .inr ⟨rfl, hi⟩
            · exact .inl ⟨h, fun h' => hi (h' ▸ h)⟩
          · tauto
        rw [h2]
        obtain ⟨e1, e2, _⟩ := S.ZsEq hm J y le_rfl hw'
        have h3 : Cc c (S.Tr J (N + 1)) (y * S.phi w) (y * S.phi w * S.phi {i}) := by
          have hmem := hw (Finset.mem_insert_self i w)
          rw [Zs_succ, Finset.mem_union] at hmem
          rcases hmem with h | h
          · exact ih' _ (S.cn_phi hy _) {i} (by rw [e1]; simpa using h)
          · exact one _ (S.cn_phi hy _) i (by rw [e2]; exact h)
        intro g e g' e'
        exact (h1 g e 0 true).trans (h3 0 true g' e')
    exact gen w hw

/-- After the last stage every cluster is connected. -/
theorem Setup.cluster (J : P n → Bool) {y : P n} (hy : Cn y) {w : Finset ℕ} (hw : w ⊆ Zs false (m + 4)) :
    Cc c (S.Tr J (m + 4)) y (y * S.phi w) :=
  S.tr_all hm J _ le_rfl y hy w (by rwa [Zs_indep _ false (by omega)])

end
end FlipsK
