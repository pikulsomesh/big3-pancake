import SmallTurns.Algebra

/-! With the choice of the chain there are no closed chains of bands, and the two ends of each cut
edge are on one cycle (`SMALL_TURNS.md`, Lemmas B, C, D). -/

namespace SmallTurns

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

lemma TC.min {x : ℕ} (hmin : ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p) (H : Pts a b c D)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) {p q s : ℕ} {e₁ e₂ e₃ : Bool}
    (h : TC a b c p q s e₁ e₂ e₃) : (e₁ ≠ e₂ → e₂ = e₃ → x ≤ p) ∧ (e₂ ≠ e₃ → e₃ = e₁ → x ≤ q) ∧
      (e₃ ≠ e₁ → e₁ = e₂ → x ≤ s) := by
  have key : ∀ {p q s e₁ e₂ e₃}, TC a b c p q s e₁ e₂ e₃ → e₁ ≠ e₂ → e₂ = e₃ → x ≤ p := by
    intro p q s e₁ e₂ e₃ h h1 h2
    obtain rfl := (h.all H hF).2.1 h2
    subst h2
    obtain rfl : e₁ = !e₂ := by cases e₁ <;> cases e₂ <;> simp_all
    exact hmin _ _ _ h
  exact ⟨key h, key h.rot, key h.rot.rot⟩

lemma z3a (k l : ZMod 3) (h : l + 1 + 1 = k) : k + 1 = l := by revert k l; decide

lemma z3b (l : ZMod 3) : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide

/-- The curve of a relation. -/
theorem bas_of_tc (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    {α : ZMod 3 → ℕ} {e : ZMod 3 → Bool}
    (h : TC a b c (α 0) (α 1) (α 2) (e 0) (e 1) (e 2)) :
    ∃ g : ZMod 3 → G, Bas a b c D χ 3 g (fun k => α k - 1) (fun k => e k = false) := by
  let g : ZMod 3 → G := ![1, (c * b) ^ α 0 * W a b (e 0),
    (c * b) ^ α 0 * W a b (e 0) * (c * b) ^ α 1 * W a b (e 1)]
  have hα : ∀ k, 0 < α k ∧ α k < orderOf (c * b) := by
    intro k
    fin_cases k
    exacts [⟨h.p0, h.p1⟩, ⟨h.q0, h.q1⟩, ⟨h.s0, h.s1⟩]
  have gs : ∀ k, g (k + 1) = g k * (c * b) ^ α k * W a b (e k) := by
    intro k
    fin_cases k
    · change (c * b) ^ α 0 * W a b (e 0) = 1 * (c * b) ^ α 0 * W a b (e 0)
      rw [one_mul]
    · rfl
    · exact h.rel.symm
  have sW : ∀ e, χ (W a b e) = 1 := by intro e; cases e <;> simp [W, xa, xb]
  have sg : ∀ k, χ (g k) = 1 := by
    intro k
    fin_cases k
    · exact map_one χ
    · change χ ((c * b) ^ α 0 * W a b (e 0)) = 1
      rw [map_mul, sW, map_pow, map_mul, xb, xc]; simp
    · change χ ((c * b) ^ α 0 * W a b (e 0) * (c * b) ^ α 1 * W a b (e 1)) = 1
      rw [map_mul, sW, chi_pow xb xc, map_mul, sW, map_pow, map_mul, xb, xc]; simp
  have hst : ∀ k, (g k : G ⧸ D) ≠ g (k + 1) := by
    intro k h1
    rw [gs, QuotientGroup.eq, mul_assoc, inv_mul_cancel_left] at h1
    exact W_notMem H _ ((Subgroup.mul_mem_cancel_left _ (cb_mem H _)).1 h1)
  have hn : ∀ k, nxt a b c g (fun k => α k - 1) k = g k * (c * b) ^ α k * W a b true := by
    intro k
    rw [nxt, Nat.sub_add_cancel (hα k).1]; simp only [W, ite_true, mul_assoc]
  refine ⟨g, by norm_num, sg, fun k => ?_, fun k hk => ?_, fun k hk => ?_, fun k l h1 => ?_⟩
  · have := hα k; omega
  · rw [hn, gs, Bool.eq_true_of_not_eq_false hk]
  · rw [hn, gs, hk, mul_assoc _ b a, show b * a = W a b true from rfl, mul_assoc _ (W a b true),
      W_sq H]; rfl
  · rcases t3 k l with rfl | rfl | rfl
    · rfl
    · exact absurd h1 (hst k)
    · have := hst (k + 2)
      rw [(t1 k).2.2.2.2] at this
      exact absurd h1.symm this

section
variable {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {e : ZMod 3 → Bool}
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)

omit T in
include H B hE in
lemma g_step (k : ZMod 3) : g (k + 1) = g k * (c * b) ^ (i k + 1) * W a b (e k) := by
  by_cases h : neg k
  · rw [B.next' k h, nxt, (hE k).1 h]
    simp only [W, Bool.false_eq_true, ite_false]
    rw [H.aba, H.bb, mul_assoc]
  · rw [B.next k h, nxt, Bool.eq_true_of_not_eq_false fun h' => h ((hE k).2 h')]
    simp only [W, ite_true, mul_assoc]

lemma nxt_W (k : ZMod 3) : nxt a b c g i k = g k * (c * b) ^ (i k + 1) * W a b true := by
  simp only [nxt, W, ite_true, mul_assoc]

include H in
lemma hx_W (x : G) (s : Bool) : hx a b (x * W a b s) = hx a b x := by
  cases s <;> simp only [W, ite_true, Bool.false_eq_true, ite_false, ← mul_assoc, hx_a H, hx_b H]

include H in
lemma pt_W (x : G) (s : Bool) : ((x * W a b s : G) : G ⧸ D) = (nb a b x s : G) := by
  cases s
  · simp only [W, Bool.false_eq_true, ite_false, ← mul_assoc, H.pb, nb]
  · simp only [W, ite_true, ← mul_assoc, nb]

omit T in
/-- The cut edges. -/
lemma cut_W {v : G} : Cut a b c g i neg v ↔
    (∃ k j s, 0 < j ∧ j ≤ i k ∧ v = g k * (c * b) ^ j * W a b s) ∨
      ∃ k, neg k ∧ v = nxt a b c g i k := by
  constructor
  · rintro (⟨k, j, h0, hj, h | h⟩ | h)
    · exact Or.inl ⟨k, j, true, h0, hj, by rw [h, W, ite_eq_left rfl, mul_assoc _ b a]⟩
    · exact Or.inl ⟨k, j, false, h0, hj, by rw [h, W]; simp [mul_assoc]⟩
    · exact Or.inr h
  · rintro (⟨k, j, s, h0, hj, h⟩ | h)
    · refine Or.inl ⟨k, j, h0, hj, ?_⟩
      cases s
      · right; rw [h, W]; simp [mul_assoc]
      · left; rw [h, W]; simp [mul_assoc]
    · exact Or.inr h

include xa xb in
lemma chi_W (x : G) (s : Bool) : χ (x * W a b s) = χ x := by
  cases s <;> simp [W, xa, xb]

variable [Finite G]

include H xb xc in
/-- Two even elements of one point on different hexagons. -/
lemma turn_ex {u v : G} (hp : (v : G ⧸ D) = u) (hs : χ v = χ u) (hh : hx a b u ≠ hx a b v) :
    ∃ n, 0 < n ∧ n < orderOf (c * b) ∧ v = u * (c * b) ^ n := by
  obtain ⟨n, hn, h | h⟩ := mem_coset H hp
  · refine ⟨n, Nat.pos_of_ne_zero ?_, hn, h⟩
    rintro rfl
    rw [pow_zero, mul_one] at h
    exact hh (by rw [h])
  · exact absurd (by rw [h]; simp) (pow_ne_c (u := v) (v := u) xb xc hs (j := 0) (l := n))

include H hE xa xb xc B

omit [Finite G] in
/-- The chain `P_k h_k P_{k+1} f R e` (chain (B), and the chain of Lemma C). -/
lemma tc_band {k k' : ZMod 3} (hk : k + 1 = k') {j j' n : ℕ} {s s' : Bool} (hj : j ≤ i k)
    (h0' : 0 < j') (hj' : j' < orderOf (c * b)) (h0 : 0 < n) (hn : n < orderOf (c * b))
    (h : g k * (c * b) ^ j * W a b s = g k' * (c * b) ^ j' * W a b s' * (c * b) ^ n) :
    TC a b c (i k + 1 - j) j' n (e k) s' (!s) := by
  have t := B.turn k
  refine ⟨by omega, by omega, h0', hj', h0, hn, ?_⟩
  subst hk
  rw [g_step H B hE] at h
  have h1 : (c * b) ^ (i k + 1) = (c * b) ^ j * (c * b) ^ (i k + 1 - j) := by
    rw [← pow_add]; congr 1; omega
  rw [h1] at h
  rw [← W_inv H]
  have h2 : W a b s = (c * b) ^ (i k + 1 - j) * W a b (e k) * (c * b) ^ j' * W a b s' *
      (c * b) ^ n := by
    have h3 : g k * (c * b) ^ j * W a b s = g k * (c * b) ^ j * ((c * b) ^ (i k + 1 - j) *
        W a b (e k) * (c * b) ^ j' * W a b s' * (c * b) ^ n) := by
      rw [h]; simp only [mul_assoc]
    exact mul_left_cancel h3
  rw [← h2, mul_inv_cancel]

omit [Finite G] in
/-- The chain (A). -/
lemma tc_third {l k : ZMod 3} (hk : l + 1 + 1 = k) (hl : neg l) {j n : ℕ} {s : Bool}
    (h0' : 0 < j) (hj' : j < orderOf (c * b)) (h0 : 0 < n) (hn : n < orderOf (c * b))
    (h : nxt a b c g i l = g k * (c * b) ^ j * W a b s * (c * b) ^ n) :
    TC a b c (i (l + 1) + 1) j n (e (l + 1)) s true := by
  have t := B.turn (l + 1)
  refine ⟨by omega, by omega, h0', hj', h0, hn, ?_⟩
  subst hk
  have h1 := B.next' l hl
  rw [mul_assoc, show b * a = W a b true from rfl] at h1
  rw [g_step H B hE (l + 1), ← mul_inv_eq_iff_eq_mul.2 h1, W_inv H] at h
  have h2 : (c * b) ^ (i (l + 1) + 1) * W a b (e (l + 1)) * (c * b) ^ j * W a b s * (c * b) ^ n =
      W a b (!true) := by
    refine mul_left_cancel (a := g (l + 1)) ?_
    rw [h]; simp only [mul_assoc]
  rw [h2, ← W_inv H, inv_mul_cancel]

include T

omit hE in
omit [Finite G] in
/-- A hexagon at `P_k`, not on the chain, contains a third point `U_l` only for `k = l + 2`. -/
lemma key_U {k l : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    (hl : neg l) (h1 : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hx a b (g k * (c * b) ^ j))) :
    l + 1 + 1 = k := by
  have h2 : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hk a b c g i l) := ⟨_, rfl, rfl⟩
  have h3 : ∀ {l'}, On a b D (g k : G ⧸ D) (hk a b c g i l') → l' ≠ l := by
    rintro l' h3 rfl
    exact num3 H xb xc T B h0 hj hji l'
      (T (third3 H xb xc T B hl) h1 (onP3 H xb xc B k j) h2 h3)
  rcases t3 l k with rfl | rfl | rfl
  · exact absurd rfl (h3 (on3 H xb xc B _))
  · exact absurd rfl (h3 (on3' H xb xc B _))
  · exact (t1 l).2.2.2.1

include hF

/-- **Lemma B.** No exploded hexagon contains a `U`; if all chains are pure, no hexagon off the
chain contains a `P` and a `U`. -/
theorem no_U (hB : Best a b c (fun k => i k + 1) e) {k l : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j)
    (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    (hor : j ≤ i k ∨ ∀ k, e k = false) (hl : neg l) :
    ((nxt a b c g i l : G) : G ⧸ D) ≠ (g k * (c * b) ^ j * W a b s : G) := by
  intro hp
  have hkl := key_U H xa xb xc T B h0 hj hji hl (by
    rw [hp]; exact ⟨_, hx_W H _ _, rfl⟩)
  have hh : hx a b (nxt a b c g i l) ≠ hx a b (g k * (c * b) ^ j * W a b s) := by
    rw [hx_W H]; exact fun h => num3 H xb xc T B h0 hj hji l h.symm
  have s1 : χ (nxt a b c g i l) = 1 := by rw [nxt_W, chi_W xa xb, chi_pow xb xc, B.sign]
  have s2 : χ (g k * (c * b) ^ j * W a b s) = 1 := by rw [chi_W xa xb, chi_pow xb xc, B.sign]
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc hp (by rw [s1, s2]) hh.symm
  have tA := tc_third H xa xb xc B hE hkl hl h0 hj n0 n1 hn
  have hel := (hE l).1 hl
  have tl := B.turn l
  have tk := B.turn k
  -- chain (A) is mixed if the other signs are all `-`
  rcases hB with ⟨δ, x, hx2, a0, a1, e0, e1, e2, hmin⟩ | ⟨x, -, he, -, hM⟩
  swap
  · rw [he] at tA
    have ⟨r1, r2, r3⟩ := tA.all H hF
    cases s
    · obtain rfl := r1 rfl; exact hM _ _ false tA.rot.rot
    · obtain rfl := r2 rfl; exact hM _ _ true tA
  have hji' : j ≤ i k := hor.resolve_right fun hM => by
    rw [hM] at e0 e1; rw [← e1] at e0; cases e0
  have hn' : g k * (c * b) ^ j * W a b s = g l * (c * b) ^ (i l + 1) * W a b true *
      (c * b) ^ (orderOf (c * b) - n) := by
    rw [← nxt_W, hn, mul_assoc _ ((c * b) ^ n), ← pow_add, Nat.add_sub_cancel' n1.le,
      pow_orderOf_eq_one, mul_one]
  have hkl' : k + 1 = l := z3a k l hkl
  have tB := tc_band H xa xb xc B hE hkl' hji' (by omega) (by omega) (by omega) (by omega) hn'
  simp only at a0 a1
  have fin : ∀ {p q s p' q' s' : ℕ} {e₁ e₂ e₃ e₁' e₂' e₃'}, TC a b c p q s e₁ e₂ e₃ →
      TC a b c p' q' s' e₁' e₂' e₃' →
      ((e₁ = e₂ → p = s) ∧ (e₂ = e₃ → q = p) ∧ (e₃ = e₁ → s = q)) ∧
      ((e₁ ≠ e₂ → e₂ = e₃ → x ≤ p) ∧ (e₂ ≠ e₃ → e₃ = e₁ → x ≤ q) ∧ (e₃ ≠ e₁ → e₁ = e₂ → x ≤ s)) ∧
      ((e₁' = e₂' → p' = s') ∧ (e₂' = e₃' → q' = p') ∧ (e₃' = e₁' → s' = q')) ∧
      ((e₁' ≠ e₂' → e₂' = e₃' → x ≤ p') ∧ (e₂' ≠ e₃' → e₃' = e₁' → x ≤ q') ∧
        (e₃' ≠ e₁' → e₁' = e₂' → x ≤ s')) := fun t t' =>
    ⟨t.all H hF, t.min hmin H hF, t'.all H hF, t'.min hmin H hF⟩
  have F := fin tA tB
  clear fin tA tB hmin hn hn' s1 s2 hh hp hor
  rcases z3b l with rfl | rfl | rfl
  · obtain rfl : k = 2 := by rw [← hkl]; decide
    rw [show (0 : ZMod 3) + 1 = 1 by decide] at F
    rw [e1, e2] at F
    obtain rfl : δ = true := by
      rw [hel] at e0; cases δ
      · exact absurd e0 (by decide)
      · rfl
    cases s <;> simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false, and_true, true_and] at F <;> omega
  · obtain rfl : k = 0 := by rw [← hkl]; decide
    rw [show (1 : ZMod 3) + 1 = 2 by decide] at F
    rw [e0, e2] at F
    obtain rfl : δ = false := by rw [← e1, hel]
    cases s <;> simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false, and_true, true_and] at F <;> omega
  · obtain rfl : k = 1 := by rw [← hkl]; decide
    rw [show (2 : ZMod 3) + 1 = 0 by decide] at F
    rw [e0, e1] at F
    obtain rfl : δ = false := by rw [← e2, hel]
    cases s <;> simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false, and_true, true_and] at F <;> omega

/-- **Lemma C**, for bands at `P_k` and `P_{k+1}`. -/
lemma two_bands (hB : Best a b c (fun k => i k + 1) e) {k k' : ZMod 3} (hk : k + 1 = k')
    {j j' : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j ≤ i k) (h0' : 0 < j') (hj' : j' ≤ i k')
    (hp : ((g k * (c * b) ^ j * W a b s : G) : G ⧸ D) = (g k' * (c * b) ^ j' * W a b s' : G)) :
    ∃ δ, True ∧ (k = 0 → s = δ ∧ s' = !δ) ∧ (k = 1 → s = !δ) ∧
      (k = 2 → s' = δ) ∧ e 1 = δ ∧ ∃ k, e k = true := by
  have t := B.turn k
  have t' := B.turn k'
  have hh : hx a b (g k' * (c * b) ^ j' * W a b s') ≠ hx a b (g k * (c * b) ^ j * W a b s) := by
    rw [hx_W H, hx_W H]
    intro h
    have := (ex_inj H xb xc T B h0' hj' hj h).1
    rw [this] at hk
    exact (t1 _).1 hk
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc hp (by
    rw [chi_W xa xb, chi_W xa xb, chi_pow xb xc, chi_pow xb xc, B.sign, B.sign]) hh
  have tB := tc_band H xa xb xc B hE hk hj h0' (by omega) n0 n1 hn
  rcases hB with ⟨δ, x, hx2, a0, a1, e0, e1, e2, hmin⟩ | ⟨x, ha, he, hmin, hM⟩
  swap
  · -- pure chains
    exfalso
    have ⟨r1, r2, r3⟩ := tB.all H hF
    have h2 := ha k
    have h3 := ha k'
    simp only at h2 h3
    rw [he] at tB r1 r3
    cases s' <;> cases s
    · obtain h4 := r1 rfl; rw [h4] at tB; exact hM _ _ false tB.rot.rot
    · obtain h4 := r1 rfl
      obtain h5 := r2 rfl
      subst h4; subst h5
      have := hmin _ tB
      omega
    · obtain h5 := r2 rfl; rw [h5] at tB; exact hM _ _ true tB
    · obtain h5 := r3 rfl; rw [h5] at tB; exact hM _ _ false tB.rot
  simp only at a0 a1
  refine ⟨δ, trivial, ?_, ?_, ?_, e1, ?_⟩
  · rintro rfl
    obtain rfl : k' = 1 := by rw [← hk]; decide
    rw [e0] at tB
    have ⟨m1, m2, m3⟩ := tB.min hmin H hF
    have ⟨r1, r2, r3⟩ := tB.all H hF
    cases δ <;> cases s <;> cases s' <;> first
      | exact ⟨rfl, rfl⟩
      | (exfalso
         simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
          not_false_eq_true, Bool.not_true, Bool.not_false] at m1 m2 m3 r1 r2 r3 <;> omega)
  · rintro rfl
    rw [e1] at tB
    have ⟨m1, m2, m3⟩ := tB.min hmin H hF
    have ⟨r1, r2, r3⟩ := tB.all H hF
    cases δ <;> cases s <;> cases s' <;> first
      | exact rfl
      | (exfalso
         simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
          not_false_eq_true, Bool.not_true, Bool.not_false] at m1 m2 m3 r1 r2 r3 <;> omega)
  · rintro rfl
    obtain rfl : k' = 0 := by rw [← hk]; decide
    rw [e2] at tB
    have ⟨m1, m2, m3⟩ := tB.min hmin H hF
    have ⟨r1, r2, r3⟩ := tB.all H hF
    cases δ <;> cases s <;> cases s' <;> first
      | exact rfl
      | (exfalso
         simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
          not_false_eq_true, Bool.not_true, Bool.not_false] at m1 m2 m3 r1 r2 r3 <;> omega)
  · cases δ
    exacts [⟨0, e0⟩, ⟨1, e1⟩]

/-- The only cut edge at its point. -/
def Solo (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ) (neg : ZMod 3 → Prop)
    (u : G) : Prop := ∀ v, Cut a b c g i neg v → (v : G ⧸ D) = u → v = u

omit hF hE in
omit [Finite G] in
lemma ex_same {k : ZMod 3} {j j' : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j ≤ i k) (h0' : 0 < j')
    (hj' : j' ≤ i k)
    (hp : ((g k * (c * b) ^ j * W a b s : G) : G ⧸ D) = (g k * (c * b) ^ j' * W a b s' : G)) :
    g k * (c * b) ^ j * W a b s = g k * (c * b) ^ j' * W a b s' := by
  have c1 : Cut a b c g i neg (g k * (c * b) ^ j * W a b s) := cut_W.2 (Or.inl ⟨k, j, s, h0, hj, rfl⟩)
  have c2 : Cut a b c g i neg (g k * (c * b) ^ j' * W a b s') :=
    cut_W.2 (Or.inl ⟨k, j', s', h0', hj', rfl⟩)
  refine cut_same H xa xb xc T B c1 c2 hp ?_
  have h1 := onP3 H xb xc B k j
  have h2 := onP3 H xb xc B k j'
  rw [← hx_W H _ s] at h1
  rw [← hx_W H _ s'] at h2
  exact T (Cut.not_P H (B.cv3 H xb xc T) c1 k) (on_self H _) h1 (by rw [hp]; exact on_self H _) h2

/-- The third points are in no band. -/
lemma solo_U (hB : Best a b c (fun k => i k + 1) e) {l : ZMod 3} (hl : neg l) :
    Solo a b c D g i neg (nxt a b c g i l) := by
  intro v hv hp
  rcases cut_W.1 hv with ⟨k, j, s, h0, hj, rfl⟩ | ⟨l', hl', rfl⟩
  · have t := B.turn k
    exact absurd hp.symm (no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl)
  · have ou : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hk a b c g i l) := ⟨_, rfl, rfl⟩
    have ov : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hk a b c g i l') := ⟨_, rfl, hp⟩
    rcases t3 l l' with rfl | rfl | rfl
    · rfl
    · exact absurd (hk_inj H xb xc B (T (third3 H xb xc T B hl) ou (on3' H xb xc B l) ov
        (on3 H xb xc B _))) (t1 l).1.symm
    · exact absurd (hk_inj H xb xc B (T (third3 H xb xc T B hl) ou (on3 H xb xc B l) ov
        (on3'' H xb xc B _))) (t1 l).2.1.symm

/-- If all signs are `-`, each end of a band is in no other band. -/
lemma solo_pure (hB : Best a b c (fun k => i k + 1) e) (he : ∀ k, e k = false) {k : ZMod 3}
    {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j ≤ i k) :
    Solo a b c D g i neg (g k * (c * b) ^ j * W a b s) := by
  intro v hv hp
  have t := B.turn k
  rcases cut_W.1 hv with ⟨k', j', s', h0', hj', rfl⟩ | ⟨l', hl', rfl⟩
  · rcases t3 k k' with rfl | rfl | rfl
    · exact ex_same H xa xb xc T B h0' hj' h0 hj hp
    · obtain ⟨-, -, -, -, -, -, k₀, h⟩ := two_bands H hF xa xb xc T B hE hB rfl h0 hj h0' hj' hp.symm
      rw [he] at h; cases h
    · obtain ⟨-, -, -, -, -, -, k₀, h⟩ :=
        two_bands H hF xa xb xc T B hE hB (t1 k).2.2.2.2 h0' hj' h0 hj hp
      rw [he] at h; cases h
  · exact absurd hp (no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl')

/-- Each band of `P_1`, `P_2` has an end that is in no other band. -/
lemma solo_end (hB : Best a b c (fun k => i k + 1) e) {k : ZMod 3} (hk : k ≠ 2) :
    ∃ s, ∀ j, 0 < j → j ≤ i k → Solo a b c D g i neg (g k * (c * b) ^ j * W a b s) := by
  rcases (show k = 0 ∨ k = 1 by revert hk; revert k; decide) with rfl | rfl
  · refine ⟨!(e 1), fun j h0 hj v hv hp => ?_⟩
    have t := B.turn 0
    rcases cut_W.1 hv with ⟨k', j', s', h0', hj', rfl⟩ | ⟨l', hl', rfl⟩
    · rcases z3b k' with rfl | rfl | rfl
      · exact ex_same H xa xb xc T B h0' hj' h0 hj hp
      · obtain ⟨δ, -, h, -, -, h', -⟩ :=
          two_bands H hF xa xb xc T B hE hB (by decide) h0 hj h0' hj' hp.symm
        have := (h rfl).1
        rw [h'] at this; cases δ <;> cases this
      · obtain ⟨δ, -, -, -, h, h', -⟩ :=
          two_bands H hF xa xb xc T B hE hB (by decide) h0' hj' h0 hj hp
        have := h rfl
        rw [h'] at this; cases δ <;> cases this
    · exact absurd hp (no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl')
  · refine ⟨e 1, fun j h0 hj v hv hp => ?_⟩
    have t := B.turn 1
    rcases cut_W.1 hv with ⟨k', j', s', h0', hj', rfl⟩ | ⟨l', hl', rfl⟩
    · rcases z3b k' with rfl | rfl | rfl
      · obtain ⟨δ, -, h, -, -, h', -⟩ :=
          two_bands H hF xa xb xc T B hE hB (by decide) h0' hj' h0 hj hp
        have := (h rfl).2
        rw [h'] at this; cases δ <;> cases this
      · exact ex_same H xa xb xc T B h0' hj' h0 hj hp
      · obtain ⟨δ, -, -, h, -, h', -⟩ :=
          two_bands H hF xa xb xc T B hE hB (by decide) h0 hj h0' hj' hp.symm
        have := h rfl
        rw [h'] at this; cases δ <;> cases this
    · exact absurd hp (no_U H hF xa xb xc T B hE hB h0 (by omega) (by omega) (Or.inl hj) hl')

/-! ### Reachability -/

variable (I : Invs a b c)
include I

omit hF hE in
/-- All elements of the point of a cut edge `u` are on one cycle, if the two ends of every other cut
edge at it are. -/
lemma full_but {u x : G} (h : Cut a b c g i neg u)
    (ho : ∀ v, Cut a b c g i neg v → (v : G ⧸ D) = u → v ≠ u → Re a b c g i neg v (v * b))
    (hx : (x : G ⧸ D) = u) : Re a b c g i neg u x := by
  have C := B.cv3 H xb xc T
  have h1 : ∀ y : G, (y : G ⧸ D) = u → ¬ InC b c g i y := by
    intro y hy h'
    obtain ⟨k, hk⟩ := InC.on H C h'
    exact Cut.not_P H C h k (hy.symm.trans hk)
  obtain ⟨j, hj, hx'⟩ := mem_coset H hx
  have := arc H I C (u := u) (n := orderOf (c * b)) (fun j _ => h1 _ (p_pow H _ _))
    (fun j hj => by
    by_cases h2 : InB a b c g i neg (u * (c * b) ^ j * c)
    swap
    · exact step_b H I C h2
    obtain ⟨u', hu', h3, h4⟩ := InB.pt H C h2
    by_cases h5 : u' = u
    · exfalso
      subst h5
      rcases h4 with h4 | h4
      · exact pow_ne_c xb xc (u := u') (v := u') rfl (j := 0) (l := j) (by rw [h4]; simp)
      · rw [ShortChains.mul_b_last H u'] at h4
        have := pow_inj (by omega) (by have := orderOf_pos (c * b); omega) (mul_right_cancel h4)
        omega
    · have h6 := ho u' hu' (by rw [← h3, pc H, p_pow H]) h5
      rcases h4 with h4 | h4 <;> rw [h4]
      · exact h6
      · rw [H.bb]; exact h6.symm) hj
  rcases hx' with rfl | rfl
  exacts [this.1, this.2]

omit hF hE in
/-- If at one end of a band the two ends of the cut edge are on one cycle, then at both. -/
lemma heal_band {k : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j ≤ i k)
    (h : Re a b c g i neg (g k * (c * b) ^ j * W a b s) (g k * (c * b) ^ j * W a b s * b))
    (s' : Bool) :
    Re a b c g i neg (g k * (c * b) ^ j * W a b s') (g k * (c * b) ^ j * W a b s' * b) := by
  obtain ⟨-, b1, b2⟩ := band_ends H I xa xb xc (B.cv3 H xb xc T) h0 hj
  have e1 : ∀ z : G, z * W a b true = z * b * a := fun z => by simp [W, mul_assoc]
  have e2 : ∀ z : G, z * W a b false = z * a * b := fun z => by simp [W, mul_assoc]
  cases s <;> cases s' <;> simp only [e1, e2, H.bb] at h ⊢
  · exact h
  · exact (b1.symm.trans h.symm).trans b2
  · exact (b2.trans h.symm).trans b1.symm
  · exact h

/-- **No rings (Lemma D).** The two ends of each cut edge are on one cycle. -/
theorem heal3 (hB : Best a b c (fun k => i k + 1) e) {v : G} (hv : Cut a b c g i neg v) :
    Re a b c g i neg v (v * b) := by
  have C := B.cv3 H xb xc T
  have solo : ∀ {u}, Cut a b c g i neg u → Solo a b c D g i neg u →
      Re a b c g i neg u (u * b) := fun hu h => full_cut H I xa xb xc C hu h (H.pb _)
  have ex : ∀ {k j} s, 0 < j → j ≤ i k → Cut a b c g i neg (g k * (c * b) ^ j * W a b s) :=
    fun s h0 hj => cut_W.2 (Or.inl ⟨_, _, s, h0, hj, rfl⟩)
  have low : ∀ {k j} s, k ≠ 2 → 0 < j → j ≤ i k →
      Re a b c g i neg (g k * (c * b) ^ j * W a b s) (g k * (c * b) ^ j * W a b s * b) := by
    intro k j s hk h0 hj
    obtain ⟨s', hs⟩ := solo_end H hF xa xb xc T B hE hB hk
    exact heal_band H xa xb xc T B I h0 hj (solo (ex s' h0 hj) (hs j h0 hj)) s
  rcases cut_W.1 hv with ⟨k, j, s, h0, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · by_cases hk : k = 2
    swap
    · exact low s hk h0 hj
    refine full_but H xa xb xc T B I hv (fun w hw hp hne => ?_) (H.pb _)
    rcases cut_W.1 hw with ⟨k', j', s', h0', hj', rfl⟩ | ⟨l, hl, rfl⟩
    · refine low s' (fun hk' => hne ?_) h0' hj'
      obtain rfl : k' = k := hk'.trans hk.symm
      exact ex_same H xa xb xc T B h0' hj' h0 hj hp
    · exact solo hw (solo_U H hF xa xb xc T B hE hB hl)
  · exact solo hv (solo_U H hF xa xb xc T B hE hB hl)

/-- **All elements of a point off the points `P_k` are on one cycle.** -/
theorem full3 (hB : Best a b c (fun k => i k + 1) e) {x y : G} (hP : ∀ k, (x : G ⧸ D) ≠ g k)
    (h : (y : G ⧸ D) = x) : Re a b c g i neg x y :=
  full_heal H I xa xb xc (B.cv3 H xb xc T) hP
    (fun _ hv _ => heal3 H hF xa xb xc T B hE I hB hv) h

lemma to_succ3 (hB : Best a b c (fun k => i k + 1) e) (k : ZMod 3) :
    Re a b c g i neg (g k) (g (k + 1)) := by
  have C := B.cv3 H xb xc T
  have h1 := to_nxt H I xa xb xc C k
  by_cases h : neg k
  · rw [B.next' k h]
    exact (h1.trans (heal3 H hF xa xb xc T B hE I hB (Or.inr ⟨k, h, rfl⟩))).trans
      (step_a H I C (Or.inr ⟨_, Or.inr ⟨k, h, rfl⟩, Or.inr rfl⟩))
  · rwa [B.next k h]

/-- All points of the curve are on one cycle. -/
lemma curve3 (hB : Best a b c (fun k => i k + 1) e) (k l : ZMod 3) :
    Re a b c g i neg (g k) (nxt a b c g i l) := by
  refine .trans ?_ (to_nxt H I xa xb xc (B.cv3 H xb xc T) l)
  have h1 := to_succ3 H hF xa xb xc T B hE I hB k
  have h2 := to_succ3 H hF xa xb xc T B hE I hB (k + 1)
  rw [(t1 k).2.2.2.1] at h2
  rcases t3 k l with rfl | rfl | rfl
  exacts [.refl _, h1, h1.trans h2]

end

end SmallTurns
