import Face.Group

/-! Walking around the face (`lovasz/FACE.md`, section 6): with (P3) no set of outer points is cut
off, and a set that misses the two side triples at a point of the face has two crossing triples. -/

namespace Face

universe u

set_option linter.unusedSectionVars false

open Finset HardCase PathTheorem Pts
open TheoremD (Invs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {m : ℕ}

/-- The elements `b, bc, bcb, …` of `⟨b, c⟩`, in the order around a point. -/
def rot (b c : G) : ℕ → G
  | 0 => b
  | n + 1 => rot b c n * if n % 2 = 0 then c else b

lemma rot_even {n : ℕ} (h : n % 2 = 0) : rot b c (n + 1) = rot b c n * c := by simp [rot, h]
lemma rot_odd {n : ℕ} (h : n % 2 = 1) : rot b c (n + 1) = rot b c n * b := by simp [rot, h]

lemma rot_pow (j : ℕ) : rot b c (2 * j + 1) = (b * c) ^ (j + 1) := by
  induction j with
  | zero => simp [rot]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, rot_even (by omega),
      rot_odd (by omega), ih, pow_succ _ (j + 1), mul_assoc]

/-- A switch between two values of a sequence. -/
lemma exists_step (Q : ℕ → Prop) {i j : ℕ} (hij : i ≤ j) (h : ¬ (Q i ↔ Q j)) :
    ∃ k, i ≤ k ∧ k < j ∧ ¬ (Q k ↔ Q (k + 1)) := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd Iff.rfl h
  | succ j hj ih =>
    by_cases h1 : Q i ↔ Q j
    · exact ⟨j, hj, Nat.lt_succ_self j, fun h2 => h (h1.trans h2)⟩
    · obtain ⟨k, k1, k2, k3⟩ := ih h1
      exact ⟨k, k1, by omega, k3⟩

/-- `p` is on the face of the flag `g`. -/
def OnFace (a c : G) (D : Subgroup G) (g : G) (p : G ⧸ D) : Prop :=
  ∃ e ∈ EE a c, ((g * e : G) : G ⧸ D) = p

/-- **(P3)**: two different faces have at most one common point. -/
def Faces (a c : G) (D : Subgroup G) : Prop :=
  ∀ g h : G, ∀ p q : G ⧸ D, p ≠ q → OnFace a c D g p → OnFace a c D g q → OnFace a c D h p →
    OnFace a c D h q → g⁻¹ * h ∈ EE a c

/-- `t` is counted in `F(B)`. -/
def Cr (a b : G) (Z B : Finset (G ⧸ D)) (t : G) : Prop :=
  nZ (tri a b D) Z t ≤ 1 ∧ (∃ x ∈ tri a b D t, x ∈ B) ∧ ∃ x ∈ tri a b D t, x ∉ B ∧ x ∉ Z

namespace FaceSys
variable [Fintype G] {Z : Finset (G ⧸ D)} (H : FaceSys a b c D m Z)
include H

lemma order_bc : orderOf (b * c) = m := by
  have h1 := card_dihedral H.I
  have h2 := H.cardD
  rw [H.D_eq] at h2
  omega

lemma rot_mem (n : ℕ) : rot b c n ∈ D := by
  induction n with
  | zero => exact H.b_mem
  | succ n ih =>
    rw [rot]
    refine D.mul_mem ih ?_
    split_ifs
    exacts [H.cD, H.b_mem]

lemma rot_last : rot b c (2 * m - 1) = 1 := by
  have := H.mpos
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt this
  rw [zero_add] at hj
  rw [show 2 * m - 1 = 2 * j + 1 by omega, rot_pow, ← hj, ← H.order_bc, pow_orderOf_eq_one]

lemma rot_last' : rot b c (2 * m - 2) = c := by
  have := H.mpos
  have h1 := H.rot_last
  rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, rot_even (by omega)] at h1
  rw [eq_inv_of_mul_eq_one_left h1, inv_eq_of_mul_eq_one_left H.c2]

lemma rot_last3 (hm : 4 ≤ m) : rot b c (2 * m - 3) = c * b := by
  have := H.rot_last'
  rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, rot_odd (by omega)] at this
  have h1 := congrArg (· * b) this
  simpa only [mul_assoc, H.b2, mul_one] using h1

lemma rot_surj {x : G} (hx : x ∈ D) : ∃ n < 2 * m, rot b c n = x := by
  have hm := H.mpos
  have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧
      ∀ x, (∃ n < 2 * m, rot b c n = x) → ∃ n < 2 * m, rot b c n = x * y := by
    rintro y (rfl | rfl)
    · refine ⟨inv_eq_of_mul_eq_one_left H.b2, ?_⟩
      rintro _ ⟨n, hn, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rcases Nat.eq_zero_or_pos n with rfl | h0
        · exact ⟨2 * m - 1, by omega, by rw [H.rot_last]; exact H.b2.symm⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h0
          refine ⟨k, by omega, ?_⟩
          rw [zero_add, rot_odd (by omega), mul_assoc, H.b2, mul_one]
      · by_cases h1 : n = 2 * m - 1
        · exact ⟨0, by omega, by rw [h1, H.rot_last, one_mul]; rfl⟩
        · exact ⟨n + 1, by omega, rot_odd h⟩
    · refine ⟨inv_eq_of_mul_eq_one_left H.c2, ?_⟩
      rintro _ ⟨n, hn, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact ⟨n + 1, by omega, rot_even h⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show 0 < n by omega)
        refine ⟨k, by omega, ?_⟩
        rw [zero_add, rot_even (by omega), mul_assoc, H.c2, mul_one]
  rw [H.D_eq] at hx
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨2 * m - 1, by omega, H.rot_last⟩
  | mul_right x _ y hy h => exact (hs y hy).2 _ h
  | mul_inv_cancel x _ y hy h => rw [(hs y hy).1]; exact (hs y hy).2 _ h

lemma rot_inj {i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m) (h : rot b c i = rot b c j) : i = j := by
  have h1 : Set.InjOn (rot b c) (range (2 * m) : Finset ℕ) := by
    refine injOn_of_card_image_eq (le_antisymm card_image_le ?_)
    have h2 : (range (2 * m)).card = (univ.filter fun x : G => x ∈ D).card := by
      rw [card_range, ← H.cardD, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h2]
    refine card_le_card fun x hx => ?_
    obtain ⟨n, hn, h⟩ := H.rot_surj (mem_filter.1 hx).2
    exact mem_image.2 ⟨n, mem_range.2 hn, h⟩
  exact h1 (by simpa using hi) (by simpa using hj) h

/-- `D ∩ E = {1, c}`. -/
lemma DE {x : G} (hx : x ∈ D) (hx' : x ∈ EE a c) : x = 1 ∨ x = c :=
  (inter_two H.I H.cD H.free).2 x hx' hx

lemma rot_notMem {n : ℕ} (hn : n < 2 * m - 2) : rot b c n ∉ EE a c := by
  intro h
  rcases H.DE (H.rot_mem n) h with h | h
  · have := H.rot_inj (by omega) (by omega) (h.trans H.rot_last.symm); omega
  · have := H.rot_inj (by omega) (by omega) (h.trans H.rot_last'.symm); omega

lemma pt_rot (e : G) (n : ℕ) : ((e * rot b c n : G) : G ⧸ D) = e :=
  QuotientGroup.mk_mul_of_mem e (H.rot_mem n)

/-- The neighbours of a point of the face, other than its two neighbours on the face. -/
lemma nb_out {e : G} (he : e ∈ EE a c) {n : ℕ} (hn : n < 2 * m - 2) :
    ((e * rot b c n * a : G) : G ⧸ D) ∉ Z := fun h => by
  have h1 := H.memE (by rw [H.pt_rot]; exact H.memZ he) h
  exact H.rot_notMem hn ((Subgroup.mul_mem_cancel_left _ he).1 h1)

lemma nZ_one {x y : G ⧸ D} {t : G} (hxy : x ≠ y) (hx : x ∈ tri a b D t) (hy : y ∈ tri a b D t)
    (hx' : x ∉ Z) (hy' : y ∉ Z) : nZ (tri a b D) Z t ≤ 1 := by
  have h1 := card_filter_add_card_filter_not (s := tri a b D t) (fun p => p ∈ Z)
  rw [H.tri_card] at h1
  have h2 : 1 < ((tri a b D t).filter fun p => ¬ p ∈ Z).card :=
    one_lt_card.2 ⟨x, mem_filter.2 ⟨hx, hx'⟩, y, mem_filter.2 ⟨hy, hy'⟩, hxy⟩
  have h3 : nZ (tri a b D) Z t = ((tri a b D t).filter fun p => p ∈ Z).card := rfl
  omega

omit H in
lemma cr_of {B : Finset (G ⧸ D)} {x y : G ⧸ D} {t : G} (h1 : nZ (tri a b D) Z t ≤ 1)
    (hx : x ∈ tri a b D t) (hy : y ∈ tri a b D t) (hx' : x ∉ Z) (hy' : y ∉ Z)
    (h : ¬ (x ∈ B ↔ y ∈ B)) : Cr a b Z B t := by
  by_cases hxB : x ∈ B
  · exact ⟨h1, ⟨x, hx, hxB⟩, y, hy, fun h' => h ⟨fun _ => h', fun _ => hxB⟩, hy'⟩
  · refine ⟨h1, ⟨y, hy, ?_⟩, x, hx, hxB, hx'⟩
    by_contra h'
    exact h ⟨fun h => absurd h hxB, fun h => absurd h h'⟩

variable (P3 : Faces a c D)
include P3

omit P3 in
lemma onSelf {g e : G} {n : ℕ} (hg : g = e * rot b c n) : OnFace a c D g (e : G ⧸ D) :=
  ⟨1, Subgroup.one_mem _, by rw [mul_one, hg, H.pt_rot]⟩

/-- The other points of a face at `eD` are not on the face `⟨a, c⟩`. -/
lemma face_out {e : G} (he : e ∈ EE a c) {n : ℕ} (hn : n < 2 * m - 2) {p : G ⧸ D}
    (hp : OnFace a c D (e * rot b c n) p) (hne : p ≠ (e : G ⧸ D)) : p ∉ Z := by
  intro h
  obtain ⟨f, hf, h1⟩ := (H.mem p).1 h
  have h2 := P3 1 (e * rot b c n) p (e : G ⧸ D) hne ⟨f, hf, by rw [one_mul]; exact h1⟩
    ⟨e, he, by rw [one_mul]⟩ hp (H.onSelf rfl)
  rw [inv_one, one_mul] at h2
  exact H.rot_notMem hn ((Subgroup.mul_mem_cancel_left _ he).1 h2)

/-- What is known about the triple used in step `n` of the walk around `eD`. -/
def Info (a b c : G) (D : Subgroup G) (e : G) (n : ℕ) (t : G) : Prop :=
  (n % 2 = 1 ∧ tri a b D t = tri a b D (e * rot b c n)) ∨
  (n % 2 = 0 ∧ ∃ p ∈ tri a b D t, ∃ q ∈ tri a b D t, p ≠ q ∧ p ≠ (e : G ⧸ D) ∧ q ≠ (e : G ⧸ D) ∧
    OnFace a c D (e * rot b c n) p ∧ OnFace a c D (e * rot b c n) q)

/-- **One step of the walk around `eD`.** -/
lemma step {e : G} (he : e ∈ EE a c) {n : ℕ} (hn : n + 1 < 2 * m - 2) {B : Finset (G ⧸ D)}
    (h : ¬ (((e * rot b c n * a : G) : G ⧸ D) ∈ B ↔
      ((e * rot b c (n + 1) * a : G) : G ⧸ D) ∈ B)) :
    ∃ t, Cr a b Z B t ∧ Info a b c D e n t := by
  have o1 := H.nb_out he (show n < 2 * m - 2 by omega)
  have o2 := H.nb_out he hn
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · -- along a face
    set g := e * rot b c n with hg
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
    have hl : 2 ≤ orderOf (a * c) := by
      obtain ⟨k, hk⟩ := H.even
      have := orderOf_pos (a * c)
      omega
    have e1 : ((g * (a * c) ^ 1 : G) : G ⧸ D) = (g * a : G) := by
      rw [pow_one, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ H.cD
    have e2 : ((g * (a * c) ^ (orderOf (a * c) - 1) : G) : G ⧸ D) =
        (e * rot b c (n + 1) * a : G) := by
      have : (a * c) ^ (orderOf (a * c) - 1) = c * a := by
        have h3 : (a * c) ^ (orderOf (a * c) - 1) * (a * c) = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
        rw [eq_inv_of_mul_eq_one_left h3, mul_inv_rev, ia, ic]
      rw [this, rot_even hp, ← mul_assoc, ← mul_assoc]
    obtain ⟨k, k1, k2, k3⟩ := exists_step
      (fun k => ((g * (a * c) ^ k : G) : G ⧸ D) ∈ B) (i := 1) (j := orderOf (a * c) - 1)
      (by omega) (by simp only [e1, e2]; exact h)
    have hface : ∀ k, OnFace a c D g ((g * (a * c) ^ k : G) : G ⧸ D) := fun k =>
      ⟨_, Subgroup.pow_mem _ (Subgroup.mul_mem _ aE cE) k, rfl⟩
    have hne : ∀ k, 1 ≤ k → k < orderOf (a * c) →
        ((g * (a * c) ^ k : G) : G ⧸ D) ≠ (e : G ⧸ D) := by
      intro k h1 h2 h3
      rw [← H.pt_rot e n, ← hg] at h3
      have h4 := QuotientGroup.eq.1 h3.symm
      rw [inv_mul_cancel_left] at h4
      have h5 := (inter_two H.I H.cD H.free).1 _
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k) h4
      have := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h5)
      omega
    have e3 : ((g * (a * c) ^ (k + 1) : G) : G ⧸ D) = (g * (a * c) ^ k * a : G) := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ H.cD
    have t1 := tri_mk (a := a) (b := b) (D := D) (g * (a * c) ^ k)
    have t2 := tri_mk_a (a := a) (b := b) (D := D) (g * (a * c) ^ k)
    rw [← e3] at t2
    have n1 := hne k k1 (by omega)
    have n2 := hne (k + 1) (by omega) (by omega)
    have n3 : ((g * (a * c) ^ k : G) : G ⧸ D) ≠ (g * (a * c) ^ (k + 1) : G) := by
      rw [e3]; exact H.ne1 _
    have z1 := H.face_out P3 he (show n < 2 * m - 2 by omega) (hface k) n1
    have z2 := H.face_out P3 he (show n < 2 * m - 2 by omega) (hface (k + 1)) n2
    exact ⟨g * (a * c) ^ k, cr_of (H.nZ_one n3 t1 t2 z1 z2) t1 t2 z1 z2 k3,
      Or.inr ⟨hp, _, t1, _, t2, n3, n1, n2, hface k, hface (k + 1)⟩⟩
  · -- through a triple at `eD`
    rw [rot_odd hp, ← mul_assoc] at h o2
    have t1 := tri_mk_a (a := a) (b := b) (D := D) (e * rot b c n)
    have t2 := tri_mk_ba (a := a) (b := b) (D := D) (e * rot b c n)
    exact ⟨e * rot b c n, cr_of (H.nZ_one (H.ne3 _) t1 t2 o1 o2) t1 t2 o1 o2 h,
      Or.inl ⟨hp, rfl⟩⟩

lemma face_eq {e : G} {i j : ℕ} {p : G ⧸ D} (hne : p ≠ (e : G ⧸ D))
    (hi : OnFace a c D (e * rot b c i) p) (hj : OnFace a c D (e * rot b c j) p) :
    (rot b c i)⁻¹ * rot b c j ∈ EE a c := by
  have := P3 _ _ p e hne hi (H.onSelf rfl) hj (H.onSelf rfl)
  rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this

lemma ne_mixed {e : G} {i j : ℕ} {t t' : G} (hi' : i % 2 = 1)
    (ht : tri a b D t = tri a b D (e * rot b c i))
    (ht' : ∃ p ∈ tri a b D t', ∃ q ∈ tri a b D t', p ≠ q ∧ p ≠ (e : G ⧸ D) ∧ q ≠ (e : G ⧸ D) ∧
      OnFace a c D (e * rot b c j) p ∧ OnFace a c D (e * rot b c j) q) :
    tri a b D t ≠ tri a b D t' := by
  intro h
  obtain ⟨p, hp, q, hq, hpq, hp1, hq1, hp2, hq2⟩ := ht'
  rw [← h, ht] at hp hq
  have h1 : OnFace a c D (e * rot b c i) ((e * rot b c i * a : G) : G ⧸ D) := ⟨a, aE, rfl⟩
  have h2 : OnFace a c D (e * rot b c (i + 1)) ((e * rot b c i * b * a : G) : G ⧸ D) :=
    ⟨a, aE, by rw [rot_odd hi', ← mul_assoc]⟩
  have hs : ((e * rot b c i : G) : G ⧸ D) = (e : G ⧸ D) := H.pt_rot e i
  have key : ∀ {p q}, p ≠ (e : G ⧸ D) → q ≠ (e : G ⧸ D) → OnFace a c D (e * rot b c j) p →
      OnFace a c D (e * rot b c j) q → p = ((e * rot b c i * a : G) : G ⧸ D) →
      q = ((e * rot b c i * b * a : G) : G ⧸ D) → False := by
    rintro p q n1 n2 f1 f2 rfl rfl
    have k1 := H.face_eq P3 n1 h1 f1
    have k2 := H.face_eq P3 n2 h2 f2
    have k3 := Subgroup.mul_mem _ k1 (Subgroup.inv_mem _ k2)
    have k4 : (rot b c i)⁻¹ * rot b c j * ((rot b c (i + 1))⁻¹ * rot b c j)⁻¹ = b := by
      rw [rot_odd hi']; group
    rw [k4] at k3
    rcases H.DE H.b_mem k3 with k | k
    · exact H.I.b1 k
    · exact H.I.bc k
  simp only [tri, mem_insert, mem_singleton, hs] at hp hq
  rcases hp.resolve_left hp1 with hp | hp <;> rcases hq.resolve_left hq1 with hq | hq
  · exact hpq (hp.trans hq.symm)
  · exact key hp1 hq1 hp2 hq2 hp hq
  · exact key hq1 hp1 hq2 hp2 hq hp
  · exact hpq (hp.trans hq.symm)

/-- **Different steps use different triples.** -/
lemma info_ne {e : G} {i j : ℕ} (hij : i ≠ j) (hi : i + 1 < 2 * m) (hj : j + 1 < 2 * m) {t t' : G}
    (h : Info a b c D e i t) (h' : Info a b c D e j t') : tri a b D t ≠ tri a b D t' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · intro h
    rw [h2, h2'] at h
    rcases tri_inj H.toFree2 (by rw [H.pt_rot, H.pt_rot]) h with k | k
    · exact hij (H.rot_inj (by omega) (by omega) (mul_left_cancel k)).symm
    · rw [mul_assoc, ← rot_odd h1] at k
      have := H.rot_inj (by omega) (by omega) (mul_left_cancel k)
      omega
  · exact H.ne_mixed P3 h1 h2 h2'
  · exact (H.ne_mixed P3 h1' h2' h2).symm
  · intro h
    obtain ⟨p, hp, q, hq, hpq, hp1, hq1, hp2, hq2⟩ := h2
    obtain ⟨p', hp', q', hq', hpq', hp1', hq1', hp2', hq2'⟩ := h2'
    rw [← h] at hp' hq'
    obtain ⟨r, hr, r1, r2⟩ : ∃ r, r ≠ (e : G ⧸ D) ∧ OnFace a c D (e * rot b c i) r ∧
        OnFace a c D (e * rot b c j) r := by
      by_contra hn
      push Not at hn
      have d : Disjoint ({p, q} : Finset (G ⧸ D)) {p', q'} := by
        rw [disjoint_left]
        intro r h1 h2
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        exacts [hn _ hp1 hp2 hp2', hn _ hp1 hp2 hq2', hn _ hq1 hq2 hp2', hn _ hq1 hq2 hq2']
      have h3 : ({p, q} ∪ {p', q'} : Finset (G ⧸ D)) ⊆ tri a b D t := by
        intro r hr
        simp only [mem_union, mem_insert, mem_singleton] at hr
        rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption
      have h4 := card_le_card h3
      rw [card_union_of_disjoint d, card_pair hpq, card_pair hpq', H.tri_card] at h4
      omega
    have h3 := H.face_eq P3 hr r1 r2
    rcases H.DE (D.mul_mem (D.inv_mem (H.rot_mem i)) (H.rot_mem j)) h3 with k | k
    · exact hij (H.rot_inj (by omega) (by omega) (inv_mul_eq_one.1 k))
    · rw [inv_mul_eq_iff_eq_mul, ← rot_even h1] at k
      have := H.rot_inj (by omega) (by omega) k
      omega

omit H P3 in
lemma FF_eq (B : Finset (G ⧸ D)) :
    FF (tri a b D) Z B = (univ.filter fun t => Cr a b Z B t).card := by
  unfold FF Cr
  congr

/-- **Lemma 2** of `FACE.md`. -/
theorem two_cross (hm : 4 ≤ m) (B : Finset (G ⧸ D)) (hB : ∀ z ∈ Z, z ∉ B) (s : G ⧸ D) (hs : s ∈ Z)
    (h1 : ∃ t, s ∈ tri a b D t ∧ nZ (tri a b D) Z t = 1 ∧ ∃ x ∈ tri a b D t, x ∈ B)
    (h2 : ¬ ∃ t, 2 ≤ nZ (tri a b D) Z t ∧ s ∈ tri a b D t ∧ ∃ x ∈ tri a b D t, x ∈ B) :
    2 * 6 ≤ FF (tri a b D) Z B := by
  obtain ⟨e, he, rfl⟩ := (H.mem s).1 hs
  let Q : ℕ → Prop := fun n => ((e * rot b c n * a : G) : G ⧸ D) ∈ B
  have side : ∀ f ∈ EE a c, (f : G ⧸ D) = e → ((f * b * a : G) : G ⧸ D) ∉ B := by
    intro f hf h h3
    refine h2 ⟨f, one_lt_card.2 ⟨_, mem_filter.2 ⟨tri_mk f, H.memZ hf⟩, _,
      mem_filter.2 ⟨tri_mk_a f, H.memZ (Subgroup.mul_mem _ hf aE)⟩, H.ne1 f⟩, h ▸ tri_mk f,
      _, tri_mk_ba f, h3⟩
  have q0 : ¬ Q 0 := side e he rfl
  have q1 : ¬ Q (2 * m - 3) := by
    simp only [Q, H.rot_last3 hm, ← mul_assoc]
    exact side (e * c) (Subgroup.mul_mem _ he cE) (QuotientGroup.mk_mul_of_mem e H.cD)
  obtain ⟨n, hn, hQ⟩ : ∃ n < 2 * m - 2, Q n := by
    obtain ⟨t, ht, -, x, hx, hxB⟩ := h1
    obtain ⟨g, hg, hgt⟩ := H.exists_flag ht
    rw [← hgt] at hx
    have key : ∀ g : G, (g : G ⧸ D) = e → ((g * a : G) : G ⧸ D) ∈ B → ∃ n < 2 * m - 2, Q n := by
      intro g hg h
      have h3 : e⁻¹ * g ∈ D := QuotientGroup.eq.1 hg.symm
      obtain ⟨n, hn, h4⟩ := H.rot_surj h3
      have h5 : g = e * rot b c n := by rw [h4, mul_inv_cancel_left]
      have h6 : g ∉ EE a c := fun h7 => hB _ (H.memZ (Subgroup.mul_mem _ h7 aE)) h
      refine ⟨n, ?_, by simp only [Q]; rwa [← h5]⟩
      by_contra h8
      rcases (by omega : n = 2 * m - 2 ∨ n = 2 * m - 1) with h9 | h9
      · rw [h5, h9, H.rot_last'] at h6
        exact h6 (Subgroup.mul_mem _ he cE)
      · rw [h5, h9, H.rot_last, mul_one] at h6
        exact h6 he
    simp only [tri, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd hxB (by rw [hg]; exact hB _ hs)
    · exact key g hg hxB
    · exact key (g * b) ((H.pb g).trans hg) hxB
  obtain ⟨i, -, i2, i3⟩ := exists_step Q (Nat.zero_le n) (by tauto)
  obtain ⟨j, j1, j2, j3⟩ := exists_step Q (show n ≤ 2 * m - 3 by omega) (by tauto)
  obtain ⟨t, ht, ht'⟩ := H.step P3 he (show i + 1 < 2 * m - 2 by omega) i3
  obtain ⟨u, hu, hu'⟩ := H.step P3 he (show j + 1 < 2 * m - 2 by omega) j3
  have hne := H.info_ne P3 (show i ≠ j by omega) (by omega) (by omega) ht' hu'
  have hsub : ∀ t, Cr a b Z B t → ∀ t', tri a b D t' = tri a b D t → Cr a b Z B t' := by
    intro t ht t' h
    unfold Cr nZ at ht ⊢
    rwa [h]
  have h5 := six_flags H.toFree2 t
  have h6 := six_flags H.toFree2 u
  rw [FF_eq]
  have h7 : ((univ.filter fun h => tri a b D h = tri a b D t) ∪
      (univ.filter fun h => tri a b D h = tri a b D u)).card ≤
      (univ.filter fun t => Cr a b Z B t).card := card_le_card fun h hh => by
    simp only [mem_union, mem_filter, mem_univ, true_and] at hh ⊢
    rcases hh with h | h
    exacts [hsub t ht _ h, hsub u hu _ h]
  rw [card_union_of_disjoint (disjoint_left.2 fun h h1 h2 =>
    hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))] at h7
  omega

/-- A set that no triple leaves contains the third point of the first side triple. -/
lemma closed_mem (hm : 4 ≤ m) (B : Finset (G ⧸ D)) (hB : ∀ z ∈ Z, z ∉ B) (hB0 : B.Nonempty)
    (h : ∀ t, ¬ Cr a b Z B t) : ((1 * b * a : G) : G ⧸ D) ∈ B := by
  -- the walk around one point
  have walk : ∀ e ∈ EE a c, ∀ n, n < 2 * m - 2 → (((e * rot b c 0 * a : G) : G ⧸ D) ∈ B ↔
      ((e * rot b c n * a : G) : G ⧸ D) ∈ B) := by
    intro e he n hn
    by_contra hne
    obtain ⟨k, -, k2, k3⟩ := exists_step
      (fun n => ((e * rot b c n * a : G) : G ⧸ D) ∈ B) (Nat.zero_le n) hne
    obtain ⟨t, ht, -⟩ := H.step P3 he (show k + 1 < 2 * m - 2 by omega) k3
    exact h t ht
  have h3 := H.rot_last3 hm
  -- around the face
  have around : ∀ e ∈ EE a c, (((1 * b * a : G) : G ⧸ D) ∈ B ↔ ((e * b * a : G) : G ⧸ D) ∈ B) := by
    have hs : ∀ y ∈ ({a, c} : Set G), y⁻¹ = y ∧ ∀ e ∈ EE a c,
        (((e * b * a : G) : G ⧸ D) ∈ B ↔ ((e * y * b * a : G) : G ⧸ D) ∈ B) := by
      rintro y (rfl | rfl)
      · exact ⟨inv_eq_of_mul_eq_one_left H.a2, fun e _ => by rw [H.paba]⟩
      · refine ⟨inv_eq_of_mul_eq_one_left H.c2, fun e he => ?_⟩
        have := walk e he (2 * m - 3) (by omega)
        rw [h3, ← mul_assoc] at this
        exact this
    intro e he
    induction he using Subgroup.closure_induction_right with
    | one => exact Iff.rfl
    | mul_right x hx y hy ih => exact ih.trans ((hs y hy).2 x hx)
    | mul_inv_cancel x hx y hy ih => rw [(hs y hy).1]; exact ih.trans ((hs y hy).2 x hx)
  by_contra hn
  obtain ⟨p, hp⟩ := hB0
  have hall := H.all_of_closed (fun p => p ∈ B) (fun g hg => ?_) hp
  · exact hB _ (H.memZ (Subgroup.one_mem _)) (hall _)
  by_contra hg'
  by_cases hZ : ((g * a : G) : G ⧸ D) ∈ Z
  · obtain ⟨e, he, h4⟩ := (H.mem _).1 hZ
    obtain ⟨n, hn', h5⟩ := H.rot_surj (QuotientGroup.eq.1 h4)
    have h6 : e * rot b c n * a = g := by
      rw [h5, mul_inv_cancel_left, H.aa]
    by_cases h7 : n < 2 * m - 2
    · have := (walk e he n h7).2 (by rw [h6]; exact hg)
      exact hn ((around e he).2 this)
    · have h8 : rot b c n ∈ EE a c := by
        rcases (by omega : n = 2 * m - 2 ∨ n = 2 * m - 1) with h9 | h9
        · rw [h9, H.rot_last']; exact cE
        · rw [h9, H.rot_last]; exact Subgroup.one_mem _
      refine hB _ ?_ hg
      rw [← h6]
      exact H.memZ (Subgroup.mul_mem _ (Subgroup.mul_mem _ he h8) aE)
  · have hgZ : (g : G ⧸ D) ∉ Z := fun h => hB _ h hg
    exact h g ⟨H.nZ_one (H.ne1 g) (tri_mk g) (tri_mk_a g) hgZ hZ, ⟨_, tri_mk g, hg⟩, _, tri_mk_a g,
      hg', hZ⟩

/-- **Lemma 1** of `FACE.md`. -/
theorem one_cross (hm : 4 ≤ m) (B : Finset (G ⧸ D)) (hB : ∀ z ∈ Z, z ∉ B) (hB0 : B.Nonempty)
    (hC : ∃ x, x ∉ B ∧ x ∉ Z) : 0 < FF (tri a b D) Z B := by
  rw [FF_eq]
  by_contra h0
  have h1 : ∀ t, ¬ Cr a b Z B t := fun t ht =>
    h0 (card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩)
  have h2 := H.closed_mem P3 hm B hB hB0 h1
  obtain ⟨x, hx, hxZ⟩ := hC
  have h3 := H.closed_mem P3 hm (univ.filter fun x => x ∉ B ∧ x ∉ Z)
    (fun z hz h => (mem_filter.1 h).2.2 hz) ⟨x, by simp [hx, hxZ]⟩ (fun t ⟨ht, ⟨y, hy, hy'⟩, z, hz,
      hz', hzZ⟩ => by
    obtain ⟨-, hy1, hy2⟩ := mem_filter.1 hy'
    refine h1 t ⟨ht, ⟨z, hz, ?_⟩, y, hy, hy1, hy2⟩
    by_contra h
    exact hz' (by simp [h, hzZ]))
  exact (mem_filter.1 h3).2.1 h2

end FaceSys

end Face
