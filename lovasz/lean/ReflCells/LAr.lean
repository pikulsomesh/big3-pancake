import Mathlib.Tactic

/-! Arithmetic for the chains. `w = 2e`, `u`: points of a part with one or two bag halves; `K = μk` lines of chains, `dᵢ`
losses, `Nᵢ` blocks, `F` incidences. -/

namespace ReflCells

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

private lemma x5_2_1 {k N4 d4 : ℕ} (k0 : 1 ≤ k) (k1 : k ≤ 2)
    (h : 10 * k + (50 * N4 + 5 * d4) ≤ 67) (h0 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d4) ≤ 30 := by
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N4 <;> omega

private lemma x5_3_0 {k N4 d4 : ℕ} (k0 : 0 ≤ k) (k1 : k ≤ 3)
    (h : 10 * k + (50 * N4 + 5 * d4) ≤ 78) (h0 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d4) ≤ 30 := by
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N4 <;> omega

private lemma x5_3_1 {k N3 d3 N4 d4 : ℕ} (k0 : 4 ≤ k) (k1 : k ≤ 4)
    (h : 10 * k + (30 * N3 + 10 * d3) + (50 * N4 + 5 * d4) ≤ 93) (h0 : d3 ≤ 6 * N3) (h1 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d3 + d4) ≤ 60 := by
  have nN3 : N3 ≤ 1 := by omega
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_4_0 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 3 ≤ k) (k1 : k ≤ 5)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (50 * N4 + 5 * d4) ≤ 104) (h0 : d1 ≤ N1) (h1 : d2 ≤ 2 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 60 := by
  have nN1 : N1 ≤ 6 := by omega
  have nN2 : N2 ≤ 3 := by omega
  have nN3 : N3 ≤ 2 := by omega
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_4_1 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 7 ≤ k) (k1 : k ≤ 7)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (36 * N4 + 5 * d4) ≤ 119) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 2 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 90 := by
  have nN1 : N1 ≤ 4 := by omega
  have nN2 : N2 ≤ 2 := by omega
  have nN3 : N3 ≤ 1 := by omega
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_5_0 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 6 ≤ k) (k1 : k ≤ 7)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (36 * N4 + 5 * d4) ≤ 130) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 2 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 90 := by
  have nN1 : N1 ≤ 5 := by omega
  have nN2 : N2 ≤ 2 := by omega
  have nN3 : N3 ≤ 2 := by omega
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_5_1 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 11 ≤ k) (k1 : k ≤ 11)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (36 * N4 + 5 * d4) ≤ 145) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 2 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 120 := by
  have nN1 : N1 ≤ 2 := by omega
  have nN2 : N2 ≤ 1 := by omega
  have nN3 : N3 ≤ 1 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_6_1 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 14 ≤ k) (k1 : k ≤ 15)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (36 * N4 + 5 * d4) ≤ 171) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 6 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 150 := by
  have nN1 : N1 ≤ 2 := by omega
  have nN2 : N2 ≤ 1 := by omega
  have nN3 : N3 ≤ 1 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_6_2 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 18 ≤ k) (k1 : k ≤ 18)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (36 * N4 + 5 * d4) ≤ 186) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 6 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 180 := by
  have nN1 : N1 ≤ 0 := by omega
  have nN2 : N2 ≤ 0 := by omega
  have nN3 : N3 ≤ 0 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x5_7_1 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 17 ≤ k) (k1 : k ≤ 17)
    (h : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + (36 * N4 + 5 * d4) ≤ 197) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 6 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    10 * k + 5 * (d1 + d2 + d3 + d4) ≤ 180 := by
  have nN1 : N1 ≤ 2 := by omega
  have nN2 : N2 ≤ 1 := by omega
  have nN3 : N3 ≤ 0 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma pick5 {u e k I c D F : ℕ} (he : e ≤ 10) (hu : u ≤ 3) (h6 : 4 ≤ 2 * e + 2 * u) (h5 : 5 ≤ 2 * e + u)
    (r : 11 * D ≤ 60 * k + 5 * F)
    (k1 : k ≤ I + c) (k2 : 2 * c ≤ 15 * u) (k3 : 2 * (5 * k + I) ≤ (2 * e + u) * (2 * e + u)) (k4 : 4 * I ≤ 3 * (2 * e))
    (k5 : 0 < k → 5 ≤ 2 * e + u) (k6 : 10 * k ≤ F) (hF' : F + 2 * (2 * e) ≤ 15 * (2 * e + u)) :
    D + 60 ≤ 15 * (2 * e + 2 * u) ∨
    (e = 2 ∧ u = 1 ∧ 1 ≤ k ∧ k ≤ 2) ∨
    (e = 3 ∧ u = 0 ∧ 0 ≤ k ∧ k ≤ 3) ∨
    (e = 3 ∧ u = 1 ∧ 4 ≤ k ∧ k ≤ 4) ∨
    (e = 4 ∧ u = 0 ∧ 3 ≤ k ∧ k ≤ 5) ∨
    (e = 4 ∧ u = 1 ∧ 7 ≤ k ∧ k ≤ 7) ∨
    (e = 5 ∧ u = 0 ∧ 6 ≤ k ∧ k ≤ 7) ∨
    (e = 5 ∧ u = 1 ∧ 11 ≤ k ∧ k ≤ 11) ∨
    (e = 6 ∧ u = 1 ∧ 14 ≤ k ∧ k ≤ 15) ∨
    (e = 6 ∧ u = 2 ∧ 18 ≤ k ∧ k ≤ 18) ∨
    (e = 7 ∧ u = 1 ∧ 17 ≤ k ∧ k ≤ 17) := by
  interval_cases u <;> interval_cases e <;> simp at k5 ⊢ <;> omega

/-- **The arithmetic** for chains of length 5. -/
lemma ar5 {w u e k I c D d1 d2 d3 d4 N1 N2 N3 N4 F F0 F1 F2 F3 F4 : ℕ} (hw : w ≤ 20) (he : w = 2 * e) (h6 : 4 ≤ w + 2 * u)
    (k1 : 5 * k ≤ 5 * (I + c)) (k2 : 2 * c ≤ 15 * u) (k3 : 2 * (5 * k + I) ≤ (w + u) * (w + u))
    (k4 : 4 * I ≤ 3 * w) (k5 : 0 < k → 5 ≤ w + u)
    (hD : D ≤ 2 * (5 * k) + 5 * d1 + 5 * d2 + 5 * d3 + 5 * d4) (hF : F0 + F1 + F2 + F3 + F4 ≤ F)
    (hF' : F + 2 * w ≤ 15 * (w + u)) (f0 : 2 * (5 * k) ≤ F0)
    (a1 : 0 < N1 → 10 ≤ w + u + 2) (a2 : 12 * N1 + 10 * d1 ≤ F1) (a3 : w + u + 2 = 10 → d1 ≤ N1) (a4 : d1 ≤ 6 * N1)
    (b1 : 0 < N2 → 10 ≤ w + u + 2) (b2 : 24 * N2 + 10 * d2 ≤ F2) (b3 : w + u + 4 ≤ 15 → d2 ≤ 2 * N2) (b4 : d2 ≤ 6 * N2)
    (c1 : 0 < N3 → 10 ≤ w + u + 3) (c2 : 30 * N3 + 10 * d3 ≤ F3) (c4 : d3 ≤ 6 * N3)
    (e1 : 0 < N4 → 5 ≤ w + u) (e2 : 36 * N4 + 5 * d4 ≤ F4) (e3 : w + u + 8 ≤ 16 → 50 * N4 + 5 * d4 ≤ F4) (e4 : d4 ≤ 6 * N4) :
    D + 60 ≤ 15 * (w + 2 * u) := by
  subst he
  have hk1 : k ≤ I + c := by clear * - k1; omega
  have z1 : 2 * e + u + 2 < 10 → N1 = 0 := fun h => by clear * - a1 h; omega
  have z2 : 2 * e + u + 2 < 10 → N2 = 0 := fun h => by clear * - b1 h; omega
  have z3 : 2 * e + u + 3 < 10 → N3 = 0 := fun h => by clear * - c1 h; omega
  have z4 : 2 * e + u < 5 → N4 = 0 := fun h => by clear * - e1 h; omega
  have z5 : 2 * e + u < 5 → k = 0 := fun h => by clear * - k5 h; omega
  have tot : 10 * k + (12 * N1 + 10 * d1) + (24 * N2 + 10 * d2) + (30 * N3 + 10 * d3) + F4 ≤ F := by
    clear * - a2 b2 c2 f0 hF; omega
  by_cases h5 : 2 * e + u < 5
  · have y1 := z1 (by omega)
    have y2 := z2 (by omega)
    have y3 := z3 (by omega)
    have y4 := z4 h5
    have y5 := z5 (by omega)
    clear * - hD a4 b4 c4 e4 y1 y2 y3 y4 y5 h6
    omega
  have r : 11 * D ≤ 60 * k + 5 * F := by
    clear * - hD tot e2 a4 b4 c4 e4
    linarith
  have k6 : 10 * k ≤ F := by clear * - tot; omega
  by_cases hu : 4 ≤ u
  · clear * - r k6 hF' hu; omega
  rcases pick5 (by clear * - hw; omega) (by clear * - hu; omega) (by clear * - h6; omega) (by clear * - h5; omega) r hk1 k2 k3 k4 k5 k6 hF' with
    h | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩
  · clear * - h; omega
  · have g3 := e3 (by norm_num)
    have qz1 := z1 (by norm_num)
    have qz2 := z2 (by norm_num)
    have qz3 := z3 (by norm_num)
    have := x5_2_1 (k := k) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (e4)
    clear * - this hD a4 b4 c4 e4 qz1 qz2 qz3
    omega
  · have g3 := e3 (by norm_num)
    have qz1 := z1 (by norm_num)
    have qz2 := z2 (by norm_num)
    have qz3 := z3 (by norm_num)
    have := x5_3_0 (k := k) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (e4)
    clear * - this hD a4 b4 c4 e4 qz1 qz2 qz3
    omega
  · have g3 := e3 (by norm_num)
    have qz1 := z1 (by norm_num)
    have qz2 := z2 (by norm_num)
    have := x5_3_1 (k := k) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 qz1 qz2
    omega
  · have g3 := e3 (by norm_num)
    have := x5_4_0 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a3 (by norm_num)) (b3 (by norm_num)) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x5_4_1 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b3 (by norm_num)) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x5_5_0 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b3 (by norm_num)) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x5_5_1 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b3 (by norm_num)) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x5_6_1 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b4) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x5_6_2 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b4) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x5_7_1 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b4) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
private lemma x7_3_0 {k N4 d4 : ℕ} (k0 : 0 ≤ k) (k1 : k ≤ 0)
    (h : 14 * k + (86 * N4 + 7 * d4) ≤ 114) (h0 : d4 ≤ 6 * N4) :
    14 * k + 7 * (d4) ≤ 42 := by
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N4 <;> omega

private lemma x7_4_0 {k N4 d4 : ℕ} (k0 : 3 ≤ k) (k1 : k ≤ 4)
    (h : 14 * k + (86 * N4 + 7 * d4) ≤ 152) (h0 : d4 ≤ 6 * N4) :
    14 * k + 7 * (d4) ≤ 84 := by
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N4 <;> omega

private lemma x7_5_0 {k N4 d4 : ℕ} (k0 : 6 ≤ k) (k1 : k ≤ 6)
    (h : 14 * k + (86 * N4 + 7 * d4) ≤ 190) (h0 : d4 ≤ 6 * N4) :
    14 * k + 7 * (d4) ≤ 126 := by
  have nN4 : N4 ≤ 1 := by omega
  interval_cases N4 <;> omega

private lemma x7_9_1 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 23 ≤ k) (k1 : k ≤ 23)
    (h : 14 * k + (24 * N1 + 14 * d1) + (48 * N2 + 14 * d2) + (66 * N3 + 14 * d3) + (60 * N4 + 7 * d4) ≤ 363) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 6 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    14 * k + 7 * (d1 + d2 + d3 + d4) ≤ 336 := by
  have nN1 : N1 ≤ 1 := by omega
  have nN2 : N2 ≤ 0 := by omega
  have nN3 : N3 ≤ 0 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x7_9_2 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 27 ≤ k) (k1 : k ≤ 27)
    (h : 14 * k + (24 * N1 + 14 * d1) + (48 * N2 + 14 * d2) + (66 * N3 + 14 * d3) + (60 * N4 + 7 * d4) ≤ 384) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 6 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    14 * k + 7 * (d1 + d2 + d3 + d4) ≤ 378 := by
  have nN1 : N1 ≤ 0 := by omega
  have nN2 : N2 ≤ 0 := by omega
  have nN3 : N3 ≤ 0 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma x7_10_1 {k N1 d1 N2 d2 N3 d3 N4 d4 : ℕ} (k0 : 26 ≤ k) (k1 : k ≤ 26)
    (h : 14 * k + (24 * N1 + 14 * d1) + (48 * N2 + 14 * d2) + (66 * N3 + 14 * d3) + (60 * N4 + 7 * d4) ≤ 401) (h0 : d1 ≤ 6 * N1) (h1 : d2 ≤ 6 * N2) (h2 : d3 ≤ 6 * N3) (h3 : d4 ≤ 6 * N4) :
    14 * k + 7 * (d1 + d2 + d3 + d4) ≤ 378 := by
  have nN1 : N1 ≤ 1 := by omega
  have nN2 : N2 ≤ 0 := by omega
  have nN3 : N3 ≤ 0 := by omega
  have nN4 : N4 ≤ 0 := by omega
  interval_cases N1 <;> interval_cases N2 <;> interval_cases N3 <;> interval_cases N4 <;> omega

private lemma pick7 {u e k I c D F : ℕ} (he : e ≤ 16) (hu : u ≤ 3) (h6 : 4 ≤ 2 * e + 2 * u) (h5 : 5 ≤ 2 * e + u)
    (r : 17 * D ≤ 140 * k + 7 * F)
    (k1 : k ≤ I + c) (k2 : 2 * c ≤ 21 * u) (k3 : 2 * (7 * k + I) ≤ (2 * e + u) * (2 * e + u)) (k4 : 6 * I ≤ 5 * (2 * e))
    (k5 : 0 < k → 7 ≤ 2 * e + u) (k6 : 14 * k ≤ F) (hF' : F + 2 * (2 * e) ≤ 21 * (2 * e + u)) :
    D + 84 ≤ 21 * (2 * e + 2 * u) ∨
    (e = 3 ∧ u = 0 ∧ 0 ≤ k ∧ k ≤ 0) ∨
    (e = 4 ∧ u = 0 ∧ 3 ≤ k ∧ k ≤ 4) ∨
    (e = 5 ∧ u = 0 ∧ 6 ≤ k ∧ k ≤ 6) ∨
    (e = 9 ∧ u = 1 ∧ 23 ≤ k ∧ k ≤ 23) ∨
    (e = 9 ∧ u = 2 ∧ 27 ≤ k ∧ k ≤ 27) ∨
    (e = 10 ∧ u = 1 ∧ 26 ≤ k ∧ k ≤ 26) := by
  interval_cases u <;> interval_cases e <;> simp at k5 ⊢ <;> omega

/-- **The arithmetic** for chains of length 7. -/
lemma ar7 {w u e k I c D d1 d2 d3 d4 N1 N2 N3 N4 F F0 F1 F2 F3 F4 : ℕ} (hw : w ≤ 32) (he : w = 2 * e) (h6 : 4 ≤ w + 2 * u)
    (k1 : 7 * k ≤ 7 * (I + c)) (k2 : 2 * c ≤ 21 * u) (k3 : 2 * (7 * k + I) ≤ (w + u) * (w + u))
    (k4 : 6 * I ≤ 5 * w) (k5 : 0 < k → 7 ≤ w + u)
    (hD : D ≤ 2 * (7 * k) + 7 * d1 + 7 * d2 + 7 * d3 + 7 * d4) (hF : F0 + F1 + F2 + F3 + F4 ≤ F)
    (hF' : F + 2 * w ≤ 21 * (w + u)) (f0 : 2 * (7 * k) ≤ F0)
    (a1 : 0 < N1 → 14 ≤ w + u + 2) (a2 : 24 * N1 + 14 * d1 ≤ F1) (a3 : w + u + 2 = 14 → d1 ≤ N1) (a4 : d1 ≤ 6 * N1)
    (b1 : 0 < N2 → 14 ≤ w + u + 2) (b2 : 48 * N2 + 14 * d2 ≤ F2) (b3 : w + u + 4 ≤ 21 → d2 ≤ 2 * N2) (b4 : d2 ≤ 6 * N2)
    (c1 : 0 < N3 → 14 ≤ w + u + 3) (c2 : 66 * N3 + 14 * d3 ≤ F3) (c4 : d3 ≤ 6 * N3)
    (e1 : 0 < N4 → 5 ≤ w + u) (e2 : 60 * N4 + 7 * d4 ≤ F4) (e3 : w + u + 8 ≤ 22 → 86 * N4 + 7 * d4 ≤ F4) (e4 : d4 ≤ 6 * N4) :
    D + 84 ≤ 21 * (w + 2 * u) := by
  subst he
  have hk1 : k ≤ I + c := by clear * - k1; omega
  have z1 : 2 * e + u + 2 < 14 → N1 = 0 := fun h => by clear * - a1 h; omega
  have z2 : 2 * e + u + 2 < 14 → N2 = 0 := fun h => by clear * - b1 h; omega
  have z3 : 2 * e + u + 3 < 14 → N3 = 0 := fun h => by clear * - c1 h; omega
  have z4 : 2 * e + u < 5 → N4 = 0 := fun h => by clear * - e1 h; omega
  have z5 : 2 * e + u < 7 → k = 0 := fun h => by clear * - k5 h; omega
  have tot : 14 * k + (24 * N1 + 14 * d1) + (48 * N2 + 14 * d2) + (66 * N3 + 14 * d3) + F4 ≤ F := by
    clear * - a2 b2 c2 f0 hF; omega
  by_cases h5 : 2 * e + u < 5
  · have y1 := z1 (by omega)
    have y2 := z2 (by omega)
    have y3 := z3 (by omega)
    have y4 := z4 h5
    have y5 := z5 (by omega)
    clear * - hD a4 b4 c4 e4 y1 y2 y3 y4 y5 h6
    omega
  have r : 17 * D ≤ 140 * k + 7 * F := by
    clear * - hD tot e2 a4 b4 c4 e4
    linarith
  have k6 : 14 * k ≤ F := by clear * - tot; omega
  by_cases hu : 4 ≤ u
  · clear * - r k6 hF' hu; omega
  rcases pick7 (by clear * - hw; omega) (by clear * - hu; omega) (by clear * - h6; omega) (by clear * - h5; omega) r hk1 k2 k3 k4 k5 k6 hF' with
    h | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, rfl, l1, l2⟩
  · clear * - h; omega
  · have g3 := e3 (by norm_num)
    have qz1 := z1 (by norm_num)
    have qz2 := z2 (by norm_num)
    have qz3 := z3 (by norm_num)
    have := x7_3_0 (k := k) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (e4)
    clear * - this hD a4 b4 c4 e4 qz1 qz2 qz3
    omega
  · have g3 := e3 (by norm_num)
    have qz1 := z1 (by norm_num)
    have qz2 := z2 (by norm_num)
    have qz3 := z3 (by norm_num)
    have := x7_4_0 (k := k) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (e4)
    clear * - this hD a4 b4 c4 e4 qz1 qz2 qz3
    omega
  · have g3 := e3 (by norm_num)
    have qz1 := z1 (by norm_num)
    have qz2 := z2 (by norm_num)
    have qz3 := z3 (by norm_num)
    have := x7_5_0 (k := k) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (e4)
    clear * - this hD a4 b4 c4 e4 qz1 qz2 qz3
    omega
  · have g3 := e2
    have := x7_9_1 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b4) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x7_9_2 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b4) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega
  · have g3 := e2
    have := x7_10_1 (k := k) (N1 := N1) (d1 := d1) (N2 := N2) (d2 := d2) (N3 := N3) (d3 := d3) (N4 := N4) (d4 := d4) l1 l2 (by clear * - tot g3 hF'; omega) (a4) (b4) (c4) (e4)
    clear * - this hD a4 b4 c4 e4 
    omega

end ReflCells
