import Pgl2.Family

/-! Distances in the dense family: every point has distance at most `4` from the point `D`. -/

namespace Pgl2

universe u v

open TheoremD (Invs)
open HardCase PathTheorem LargeOdd
open scoped MatrixGroups

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {F : Type v} [Field F] {G : Type u} [Group G]

/-- `Q → R → P` are the cyclic shifts of a positively oriented triple. -/
def Ori (P Q R : F × F) : Prop := Sq (bk P Q * bk Q R * bk R P)

lemma Ori.rot {P Q R : F × F} (h : Ori P Q R) : Ori Q R P := by
  unfold Ori at *; convert h using 1; ring

lemma bk_smul (l : F) (P Q : F × F) : bk (l • P) Q = l * bk P Q := by simp [bk]; ring
lemma bk_smul' (l : F) (P Q : F × F) : bk P (l • Q) = l * bk P Q := by simp [bk]; ring
lemma bk_neg (P Q : F × F) : bk Q P = -bk P Q := by simp only [bk]; ring
lemma bk_self (P : F × F) : bk P P = 0 := by simp [bk]; ring

/-- Vectors on the same line are proportional. -/
lemma exists_smul {P Q : F × F} (h : bk P Q = 0) (hP : P ≠ 0) (hQ : Q ≠ 0) : ∃ l : F, l ≠ 0 ∧ Q = l • P := by
  simp only [bk] at h
  by_cases h1 : P.1 = 0
  · have h2 : P.2 ≠ 0 := fun h2 => hP (Prod.ext h1 h2)
    have h3 : Q.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h2
    have h4 : Q.2 ≠ 0 := fun h4 => hQ (Prod.ext h3 h4)
    refine ⟨Q.2 / P.2, div_ne_zero h4 h2, Prod.ext ?_ ?_⟩
    · simp [h1, h3]
    · simp [h2]
  · have h4 : Q.1 ≠ 0 := by
      intro h4
      rw [h4, mul_zero, sub_zero] at h
      exact hQ (Prod.ext h4 ((mul_eq_zero.1 h).resolve_left h1))
    refine ⟨Q.1 / P.1, div_ne_zero h4 h1, Prod.ext ?_ ?_⟩
    · simp [h1]
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linear_combination h

lemma left_ne {P Q : F × F} (h : bk P Q ≠ 0) : P ≠ 0 := by rintro rfl; simp [bk] at h
lemma right_ne {P Q : F × F} (h : bk P Q ≠ 0) : Q ≠ 0 := by rintro rfl; simp [bk] at h

/-- Every element is a difference of two nonzero squares. -/
def Dif (F : Type v) [Field F] : Prop := ∀ d : F, d ≠ 0 → ∃ u w : F, u ≠ 0 ∧ w ≠ 0 ∧ u * u - w * w = d

/-- the point of the two lines has distance at most `n` from the point `D` -/
def Near (f : G →* PGL(2, F)) (a b c : G) (n : ℕ) (P Q : F × F) : Prop :=
  ∃ z, On f b c P Q z ∧
    (pointGraph a (Subgroup.closure ({b, c} : Set G))).dist ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) z ≤ n

namespace Fam

variable {f : G →* PGL(2, F)} {a b c : G} {s : F} (K : Fam f a b c s)

lemma Near.mono {n k : ℕ} (h : n ≤ k) {P Q : F × F} : Near f a b c n P Q → Near f a b c k P Q
  | ⟨z, h1, h2⟩ => ⟨z, h1, h2.trans h⟩

include K

lemma a_notMem [Finite G] : a ∉ Subgroup.closure ({b, c} : Set G) := by
  intro h
  have h1 := K.free a h (by rw [K.a2, one_mul]; exact h)
  have h2 := K.ma
  rw [h1] at h2
  obtain ⟨k, -, -, -, h3, -⟩ := (Mt.one f).conv h2
  simp at h3

lemma invs [Finite G] : Invs a b c := by
  have hab : a ≠ b := fun h => K.a_notMem (h ▸ Subgroup.subset_closure (by simp))
  have hac : a ≠ c := fun h => K.a_notMem (h ▸ Subgroup.subset_closure (by simp))
  refine ⟨K.a2, K.b2, K.c2, ?_, ?_, ?_, hab, hac, ?_⟩
  · intro h; exact K.a_notMem (h ▸ Subgroup.one_mem _)
  · intro h
    have h1 := K.mb
    rw [h] at h1
    obtain ⟨k, k0, h2, -⟩ := (Mt.one f).conv h1
    exact k0 (by simpa using h2.symm)
  · intro h
    have h1 := K.mc
    rw [h] at h1
    obtain ⟨k, k0, h2, -⟩ := (Mt.one f).conv h1
    exact k0 (by simpa using h2.symm)
  · intro h
    have h1 := K.mb
    rw [h] at h1
    obtain ⟨k, -, -, h2, h3, -⟩ := h1.conv K.mc
    exact K.s1 (by rw [h2, ← h3])

lemma pts [Finite G] : Pts a b c (Subgroup.closure ({b, c} : Set G)) :=
  ⟨⟨K.a2, K.b2, braid_of_pow K.invs K.ab3, Subgroup.subset_closure (by simp)⟩, K.c2, rfl, K.gen, K.a_notMem⟩

variable [Finite G]

lemma near_one : Near f a b c 0 (1, 0) (0, 1) := ⟨_, K.on_one, by simp⟩

lemma adj_dist {e e' : G} (z₀ : G ⧸ Subgroup.closure ({b, c} : Set G))
    (h : (e : G ⧸ Subgroup.closure ({b, c} : Set G)) = e') :
    (pointGraph a (Subgroup.closure ({b, c} : Set G))).dist z₀ (e' * a : G) ≤
      (pointGraph a (Subgroup.closure ({b, c} : Set G))).dist z₀ e + 1 := by
  have := Fintype.ofFinite G
  rw [h]
  have h1 : (pointGraph a (Subgroup.closure ({b, c} : Set G))).Adj (e' : G) (e' * a : G) :=
    (adj_iff K.a2).2 ⟨K.pts.ne1 e', e', rfl, rfl⟩
  exact ((connected K.pts).dist_triangle).trans (Nat.add_le_add_left (SimpleGraph.dist_eq_one_iff_adj.2 h1).le _)

lemma near_step {n : ℕ} {P Q R : F × F} (h : Near f a b c n P Q) (ho : Ori P Q R) :
    Near f a b c (n + 1) Q R ∧ Near f a b c (n + 1) R P := by
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨e, rfl, h3, h4⟩ := K.step h1 ho
  refine ⟨⟨_, h3, (K.adj_dist _ rfl).trans (Nat.succ_le_succ h2)⟩,
    ⟨_, h4, (K.adj_dist (e := e) _ ?_).trans (Nat.succ_le_succ h2)⟩⟩
  exact (QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))).symm

omit K in
lemma _root_.Pgl2.Near.smul {n : ℕ} {P Q : F × F} (h : Near f a b c n P Q) {l k : F} (hl : l ≠ 0) (hk : k ≠ 0)
    {P' Q' : F × F} (h1 : P = l • P') (h2 : Q = k • Q') : Near f a b c n P' Q' := by
  obtain ⟨z, h3, h4⟩ := h
  exact ⟨z, h3.smul hl hk h1 h2, h4⟩

omit K [Finite G] in
/-- A line `T` with `(P, Q, T)` and `(Q, T, R)` positively oriented. -/
lemma exists_mid (hd : Dif F) {P Q R : F × F} (h1 : bk P Q ≠ 0) (h2 : bk R Q ≠ 0) (h3 : bk P R ≠ 0) :
    ∃ T, Ori P Q T ∧ Ori Q T R := by
  set k := bk P Q with hk
  obtain ⟨u, w, u0, w0, h4⟩ := hd (k * (bk P R / bk R Q)) (mul_ne_zero h1 (div_ne_zero h3 h2))
  refine ⟨P + (u * u / k) • Q, ⟨k * u, mul_ne_zero h1 u0, ?_⟩, ⟨bk R Q * w, mul_ne_zero h2 w0, ?_⟩⟩
  · have e1 : bk Q (P + (u * u / k) • Q) = -k := by
      rw [hk]; simp only [bk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have e2 : bk (P + (u * u / k) • Q) P = -(u * u) := by
      have : bk (P + (u * u / k) • Q) P = -(u * u / k * k) := by
        rw [hk]; simp only [bk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this, div_mul_cancel₀ _ h1]
    rw [e1, e2]; ring
  · have e1 : bk Q (P + (u * u / k) • Q) = -k := by
      rw [hk]; simp only [bk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have e2 : bk (P + (u * u / k) • Q) R = bk P R - u * u / k * bk R Q := by
      simp only [bk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have h5 : w * w = u * u - k * (bk P R / bk R Q) := by linear_combination -h4
    rw [e1, e2, show bk R Q * w * (bk R Q * w) = bk R Q * bk R Q * (w * w) by ring, h5]
    field_simp; ring

/-- Changing the first line takes at most two steps. -/
lemma near_left (hd : Dif F) {n : ℕ} {P Q R : F × F} (h : Near f a b c n P Q) (h1 : bk P Q ≠ 0) (h2 : bk R Q ≠ 0) :
    Near f a b c (n + 2) R Q := by
  by_cases h3 : bk P R = 0
  · obtain ⟨l, l0, hl⟩ := exists_smul (Q := P) (P := R) (by rw [bk_neg, h3, neg_zero]) (left_ne h2) (left_ne h1)
    exact Near.mono (by omega) (h.smul l0 one_ne_zero hl (one_smul _ _).symm)
  · obtain ⟨T, h4, h5⟩ := exists_mid hd h1 h2 h3
    exact (K.near_step (K.near_step h h4).1 h5).2

/-- Changing the second line takes at most two steps. -/
lemma near_right (hd : Dif F) {n : ℕ} {P Q R : F × F} (h : Near f a b c n P Q) (h1 : bk P Q ≠ 0) (h2 : bk P R ≠ 0) :
    Near f a b c (n + 2) P R := by
  by_cases h3 : bk Q R = 0
  · obtain ⟨l, l0, hl⟩ := exists_smul (Q := Q) (P := R) (by rw [bk_neg, h3, neg_zero]) (right_ne h2) (right_ne h1)
    exact Near.mono (by omega) (h.smul one_ne_zero l0 (one_smul _ _).symm hl)
  · -- need `T` with `(P, Q, T)` and `(T, P, R)` positively oriented
    let σ : F × F → F × F := fun P => (P.1, -P.2)
    have hσ : ∀ P Q, bk (σ P) (σ Q) = -bk P Q := fun P Q => by simp only [bk, σ]; ring
    obtain ⟨T, h4, h5⟩ := exists_mid hd (P := σ Q) (Q := σ P) (R := σ R) (by rwa [hσ, ← bk_neg])
      (by rwa [hσ, ← bk_neg]) (by rwa [hσ, neg_ne_zero])
    obtain ⟨T, rfl⟩ : ∃ T', T = σ T' := ⟨σ T, by simp [σ]⟩
    have h6 : Ori P Q T := by
      unfold Ori at *; convert h4 using 1; rw [hσ, hσ, hσ, bk_neg P Q, bk_neg P T, bk_neg Q T]; ring
    have h7 : Ori T P R := by
      unfold Ori at *; convert h5 using 1; rw [hσ, hσ, hσ, bk_neg P T, bk_neg T R, bk_neg R P]; ring
    exact (K.near_step (K.near_step h h6).2 h7).1

/-- **Every point has distance at most `4` from the point `D`.** -/
lemma near_four (hd : Dif F) {P Q : F × F} (h : bk P Q ≠ 0) : Near f a b c 4 P Q := by
  have h0 := K.near_one
  have h1 : bk ((1, 0) : F × F) (0, 1) ≠ 0 := by simp [bk]
  by_cases h2 : bk P (0, 1) = 0
  · -- `P` is the second line
    obtain ⟨l, l0, hl⟩ := exists_smul (Q := (0, 1)) h2 (left_ne h) (by simp)
    obtain ⟨T, h3, -⟩ := exists_mid hd (P := (1, 0)) (Q := (0, 1)) (R := (1, 1)) h1 (by simp [bk]) (by simp [bk])
    have h4 := (K.near_step h0 h3).1
    have h5 := h4.smul (P' := P) l0 one_ne_zero hl (one_smul _ _).symm
    obtain ⟨w, w0, h6⟩ := h3
    refine Near.mono (by omega) (K.near_right hd h5 ?_ h)
    intro h7
    rw [hl, bk_smul, h7] at h6
    simp [w0] at h6
  · exact K.near_right hd (K.near_left hd h0 h1 h2) h2 h

end Fam
end Pgl2
