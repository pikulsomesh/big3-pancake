import StraightOdd.Table

/-! The checker for all numbers of vertices, and the rules from it (`n` is 5 or 7). -/

namespace StraightOdd

/-- The numbers of a scheme, times `W = 2 * h`. -/
structure Par where
  /-- half of the scale -/
  h : ℤ
  /-- loss of a heavy vertex -/
  g : ℤ
  /-- slope of a heavy vertex -/
  m : ℤ
  /-- slope of a big part -/
  th : ℤ
  /-- loss of two vertices -/
  pr : ℕ → ℤ
  /-- its floor -/
  fl : ℕ → ℤ
  /-- its ceiling -/
  ce : ℕ → ℤ
  /-- slope of a part with two vertices: numerator -/
  sn : ℕ → ℤ
  /-- denominator -/
  sd : ℕ → ℤ
  /-- can two vertices have more common triples than their loss? -/
  hi : ℕ → Bool
  /-- can they have less? -/
  lo : ℕ → Bool
  /-- what other parts have to pay first -/
  a : ℕ → ℕ → ℤ

/-- The numbers belong to the scheme. -/
structure Par.Ok (n : ℕ) (σ : Scheme n) (A : Par) : Prop where
  h0 : 0 < A.h
  g : σ.γ * (2 * A.h) = A.g
  m : σ.μ * (2 * A.h) = A.m
  th : σ.θ * (2 * A.h) = A.th
  pr : ∀ p ≤ 2, σ.pr p * (2 * A.h) = A.pr p
  fl : ∀ p ≤ 2, (A.fl p : ℚ) ≤ σ.pr p
  ce : ∀ p ≤ 2, σ.pr p ≤ A.ce p
  sd : ∀ p ≤ 2, 0 < A.sd p
  sl : ∀ p ≤ 2, (A.sn p : ℚ) * (n * (2 + p) - 2 * p) ≤ A.sd p * σ.pr p
  sn : ∀ p ≤ 2, 0 ≤ A.sn p
  hi : ∀ p ≤ 2, A.hi p = false → qm p ≤ σ.pr p
  lo : ∀ p ≤ 2, A.lo p = false → σ.pr p ≤ 0
  a : ∀ s ≤ 3, ∀ p, 3 ≤ s + p → 2 * p ≤ n → max 0 (capA n s p - σ.ls s p) * (2 * A.h) ≤ A.a s p
  a4 : ∀ s p, 4 ≤ s → capA n s p ≤ σ.ls s p

/-- integer version of `qm` -/
def qz (p : ℕ) : ℤ := if p = 0 then 1 else if p = 1 then 2 else 4

/-- two vertices with many common triples -/
def pairHi (n : ℕ) (A : Par) (p : ℕ) : Prt :=
  ⟨2 + p, p, n * (2 + p) - 2 * p, fun _ => (n * (2 * A.h) + A.pr p, 0, 2 * A.h), A.fl p, qz p⟩
/-- two vertices with few common triples -/
def pairLo (n : ℕ) (A : Par) (p : ℕ) : Prt :=
  ⟨2 + p, p, n * (2 + p) - 2 * p, fun k => (n * (2 * A.h), k * A.sn p / A.sd p, k), 0, A.ce p⟩
/-- three or more vertices, at most three light -/
def many (n : ℕ) (A : Par) (s p : ℕ) : Prt :=
  ⟨s + 2 * p, p, n * (s + 2 * p) - 2 * p,
    fun k => if k = 0 then (n * (2 * A.h), 0, 0) else (n * (2 * A.h) - A.a s p, A.h, 0), 0, 0⟩
/-- four or more light vertices; the weight is counted with the rest -/
def large (n : ℕ) (A : Par) (p : ℕ) : Prt :=
  ⟨0, p, 0, fun k => if k = 0 then (n * (2 * A.h), 0, 0) else (n * (2 * A.h), A.h, 0), 0, 0⟩
/-- a big part; the weight is counted with the rest -/
def bigP (n : ℕ) (A : Par) (p : ℕ) : Prt := ⟨0, p, 0, fun _ => (n * (2 * A.h), A.th, 0), 0, 0⟩
/-- no part -/
def noP : Prt := ⟨0, 0, 0, fun _ => (0, 0, 0), 0, 0⟩

section
variable {n : ℕ} {σ : Scheme n} {A : Par}

lemma noP_sem {W : ℤ} : noP.Sem W 0 0 0 := ⟨le_rfl, by simp [noP], by simp [noP], fun k _ _ => by simp [noP]⟩

lemma big_sem (hA : A.Ok n σ) {p : ℕ} {t : ℚ} (ht : 0 ≤ t) :
    (bigP n A p).Sem (2 * A.h) t 0 (n + σ.θ * t) :=
  ⟨ht, by simp [bigP], by simp [bigP], fun k _ _ => by
    simp only [bigP]; push_cast; rw [← hA.th]; apply le_of_eq; ring⟩

lemma half_line {h a b t : ℚ} {n : ℕ} (h0 : 0 < h) (ha : a * (2 * h) ≤ b) :
    (n : ℚ) * (2 * h) - b + h * t ≤ 2 * h * (n + max 0 (t / 2 - a)) := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (t / 2 - a)) (by linarith : (0 : ℚ) ≤ 2 * h)
  linarith

lemma many_sem (hA : A.Ok n σ) {s p : ℕ} (hs : s ≤ 3) (h3 : 3 ≤ s + p) (hp : 2 * p ≤ n) {t : ℚ} (ht : 0 ≤ t) :
    (many n A s p).Sem (2 * A.h) t 0 (manyPay n σ s p t) :=
  ⟨ht, by simp [many], by simp [many], fun k _ _ => by
    have h0 : (0 : ℚ) < A.h := by exact_mod_cast hA.h0
    have h1 := half_line (n := n) (t := t) h0 (hA.a s hs p h3 hp)
    simp only [many, manyPay]
    split_ifs
    · push_cast
      have := mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * A.h) (le_max_left 0 (t / 2 - max 0 (capA n s p - σ.ls s p)))
      linarith
    · push_cast; linarith⟩

lemma large_sem (hA : A.Ok n σ) {s p : ℕ} (hs : 4 ≤ s) {t : ℚ} (ht : 0 ≤ t) :
    (large n A p).Sem (2 * A.h) t 0 (manyPay n σ s p t) :=
  ⟨ht, by simp [large], by simp [large], fun k _ _ => by
    have h0 : (0 : ℚ) < A.h := by exact_mod_cast hA.h0
    have h2 : max 0 (capA n s p - σ.ls s p) = 0 := max_eq_left (by linarith [hA.a4 s p hs])
    have h1 := half_line (n := n) (a := 0) (b := 0) (t := t) h0 (by simp)
    simp only [large, manyPay, h2]
    split_ifs
    · push_cast
      have := mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * A.h) (le_max_left 0 (t / 2 - 0))
      linarith
    · push_cast; linarith⟩

lemma pair_sem (hA : A.Ok n σ) (h5 : 5 ≤ n) {p : ℕ} (hp : p ≤ 2) {Q t : ℚ} (ht : 0 ≤ t) (hQ : 0 ≤ Q)
    (hQ2 : Q ≤ qm p) (hD : t + 2 * Q ≤ n * (2 + p) - 2 * p) :
    A.hi p = true ∧ (pairHi n A p).Sem (2 * A.h) t Q (pairPay n σ p Q t) ∨
      A.lo p = true ∧ (pairLo n A p).Sem (2 * A.h) t Q (pairPay n σ p Q t) := by
  have h0 : (0 : ℚ) < A.h := by exact_mod_cast hA.h0
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast h5
  have hD0 : 0 < (n * (2 + p) - 2 * p - 2 * Q : ℚ) := by
    interval_cases p <;> norm_num [qm] at hQ2 ⊢ <;> linarith
  have hc : A.hi p = true ∧ σ.pr p ≤ Q ∨ A.lo p = true ∧ Q ≤ σ.pr p := by
    cases h1 : A.hi p
    · cases h2 : A.lo p
      · have := hA.hi p hp h1; have := hA.lo p hp h2
        have : 0 < qm p := by interval_cases p <;> norm_num [qm]
        linarith
      · exact Or.inr ⟨rfl, hQ2.trans (hA.hi p hp h1)⟩
    · cases h2 : A.lo p
      · exact Or.inl ⟨rfl, (hA.lo p hp h2).trans hQ⟩
      · rcases le_total (σ.pr p) Q with h | h
        exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
  rcases hc with ⟨hc, h⟩ | ⟨hc, h⟩
  · refine Or.inl ⟨hc, ht, (hA.fl p hp).trans h, ?_, fun k _ _ => ?_⟩
    · interval_cases p <;> norm_num [qm, qz, pairHi] at hQ2 ⊢ <;> exact hQ2
    · simp only [pairHi, pairPay]
      push_cast
      rw [← hA.pr p hp, max_eq_right (by linarith), max_eq_left (by linarith)]
      apply le_of_eq; ring
  · refine Or.inr ⟨hc, ht, by simpa [pairLo] using hQ, h.trans (hA.ce p hp), fun k hk hk' => ?_⟩
    simp only [pairLo, pairPay]
    rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
    set D : ℚ := n * (2 + p) - 2 * p with hDdef
    have hsd : (0 : ℚ) < A.sd p := by exact_mod_cast hA.sd p hp
    have hk0 : (0 : ℚ) ≤ k := by exact_mod_cast hk
    have hk1 : (k : ℚ) ≤ 2 * A.h := by exact_mod_cast hk'
    set y := (σ.pr p - Q) * (t / (D - 2 * Q)) with hy
    have y0 : 0 ≤ y := mul_nonneg (by linarith) (div_nonneg ht hD0.le)
    have hDp : 0 < D := by linarith
    have hρ : t / (D - 2 * Q) ≤ 1 := by rw [div_le_one hD0]; linarith
    have hρ' : t / D ≤ t / (D - 2 * Q) := div_le_div_of_nonneg_left ht hD0 (by linarith)
    have hpr : 0 ≤ σ.pr p := σ.pr0 p
    have h1 : σ.pr p * (t / D) - Q ≤ y := by
      have e1 := mul_le_mul_of_nonneg_left hρ' hpr
      have e2 := mul_le_mul_of_nonneg_left hρ hQ
      rw [hy, sub_mul]; linarith
    have h2 : ((k * A.sn p / A.sd p : ℤ) : ℚ) ≤ k * A.sn p / A.sd p := by
      rw [le_div_iff₀ hsd]
      exact_mod_cast Int.ediv_mul_le (k * A.sn p) (hA.sd p hp).ne'
    have h3 : (A.sn p / A.sd p : ℚ) ≤ σ.pr p / D := by
      rw [div_le_div_iff₀ hsd hDp]; have := hA.sl p hp; linarith
    have h4 : ((k * A.sn p / A.sd p : ℤ) : ℚ) * t ≤ k * (σ.pr p * (t / D)) := by
      calc ((k * A.sn p / A.sd p : ℤ) : ℚ) * t ≤ k * A.sn p / A.sd p * t := mul_le_mul_of_nonneg_right h2 ht
        _ = k * (A.sn p / A.sd p) * t := by ring
        _ ≤ k * (σ.pr p / D) * t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hk0) ht
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_left h1 hk0
    have h6 := mul_le_mul_of_nonneg_right hk1 y0
    push_cast at h4 ⊢
    linarith

end

/-- All certificates are tried for given numbers of vertices. -/
def one (n : ℕ) (K : List (ℕ × ℕ)) (A : Par) (cs : List Cert) (x y : Prt) (full : Bool) (need s p r q : ℕ) : Bool :=
  cs.any (chk n (2 * A.h) A.g A.m x y full s p need (cv n K s 0 (2 * p + (x.k + y.k) + r) n)
    (cv n K (s + 2 * p) p (x.k + y.k + r) (x.p + y.p + q))
    (if full then cv n K (s + 2 * p + (x.k + y.k)) (p + x.p + y.p) r q else 0)
    (cv n K (s + 2 * p + x.k) (p + x.p) (y.k + r) (y.p + q))
    (if full then cv n K (s + 2 * p + y.k) (p + y.p) (x.k + r) (x.p + q) else 0)
    (if full then max (n + 1 - (s + 2 * p) - x.k) (n + 1 - (s + 2 * p) - y.k) else n + 1 - (s + 2 * p) - x.k))

/-- What is asked of the numbers; `par` is the parity of the number of single vertices, if it is given, and `z`
the number of vertices of the other parts. -/
def guard (n : ℕ) (x y : Prt) (lowq : Bool) (par : Option ℕ) (z s p r q : ℕ) : Prop :=
  p + x.p + y.p + q = n ∧ 2 ≤ s + p ∧ (∀ i ∈ par, (s + p) % 2 = i) ∧ 2 * q ≤ r ∧ (s + p + z + r + q) % 2 = 0 ∧
    2 * n + 1 ≤ s + 2 * p + (x.k + y.k) + r ∧ (lowq = true → n < 2 * q) ∧ (y.k = 0 → 2 * q + 2 * y.p ≤ r)

instance (n : ℕ) (x y : Prt) (lowq : Bool) (par : Option ℕ) (z s p r q : ℕ) :
    Decidable (guard n x y lowq par z s p r q) := by unfold guard; infer_instance

/-- All numbers of vertices. -/
def loop (n : ℕ) (K : List (ℕ × ℕ)) (A : Par) (cs : List Cert) (x y : Prt) (full lowq : Bool) (par : Option ℕ)
    (z : ℕ) : Bool :=
  (List.range (n + 1)).all fun p => (List.range (2 * n + 3)).all fun s => (List.range (2 * n + 3)).all fun r =>
    !decide (guard n x y lowq par z s p r (n - (p + x.p + y.p))) ||
      one n K A cs x y full (if par = none ∧ (s + p) % 2 = 0 then n else 2 * n) s p r (n - (p + x.p + y.p))

lemma CF.of {n i pi j pj i' pi' j' pj' : ℕ} {c : ℚ} (h : CF n i pi j pj c) (h1 : i = i') (h2 : pi = pi')
    (h3 : j = j') (h4 : pj = pj') : CF n i' pi' j' pj' c := by subst h1 h2 h3 h4; exact h

/-- **The checker is sound.** -/
theorem loop_sound {n : ℕ} {σ : Scheme n} {K : List (ℕ × ℕ)} {A : Par} {cs : List Cert} {x y : Prt}
    {full lowq : Bool} {par : Option ℕ} {z : ℕ} (h5 : 5 ≤ n) (hA : A.Ok n σ) (hK : ∀ x ∈ K, CutOk n x.1 x.2)
    (h : loop n K A cs x y full lowq par z = true) {s p r q : ℕ} (hg : guard n x y lowq par z s p r q)
    {cl ch P t₁ Q₁ pay₁ t₂ Q₂ pay₂ c₁ c₂ c₃ c₄ : ℚ}
    (hx : x.Sem (2 * A.h) t₁ Q₁ pay₁) (hy : y.Sem (2 * A.h) t₂ Q₂ pay₂)
    (hS : Sg n s p (2 * p + (x.k + y.k) + r) σ cl ch (t₁ + t₂) P)
    (hP1 : Pt n s p x.k cl ch) (hP2 : full = true → Pt n s p y.k cl ch)
    (C₁ : CF n (s + 2 * p) p (x.k + y.k + r) (x.p + y.p + q) c₁) (h₁ : c₁ ≤ cl + ch + (t₁ + t₂))
    (C₂ : full = true → CF n (s + 2 * p + (x.k + y.k)) (p + x.p + y.p) r q c₂ ∧
      c₂ ≤ cl + ch + ((x.D - t₁ - Q₁) + (y.D - t₂ - Q₂)))
    (C₃ : CF n (s + 2 * p + x.k) (p + x.p) (y.k + r) (y.p + q) c₃) (h₃ : c₃ ≤ cl + ch + (x.D - t₁ - Q₁) + t₂)
    (C₄ : full = true → CF n (s + 2 * p + y.k) (p + y.p) (x.k + r) (x.p + q) c₄ ∧
      c₄ ≤ cl + ch + (y.D - t₂ - Q₂) + t₁)
    (d1 : t₁ + 2 * Q₁ ≤ x.D) (d2 : full = true → t₂ + 2 * Q₂ ≤ y.D) (q1 : 0 ≤ Q₁) (q2 : 0 ≤ Q₂) :
    ((if par = none ∧ (s + p) % 2 = 0 then n else 2 * n : ℕ) : ℚ) ≤ P + (pay₁ + pay₂) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hg
  obtain ⟨s1, s2, s3⟩ := capN_spec n s
  obtain ⟨r1, r2, r3⟩ := capN_spec n r
  have hl := hS.l0
  have hh := hS.h0
  have hx0 := hx.t0
  have hy0 := hy.t0
  set s' := capN n s
  set r' := capN n r
  have hg' : guard n x y lowq par z s' p r' q := by
    refine ⟨g1, ?_, fun i hi => by rw [← g3 i hi]; omega, ?_, by omega, ?_, g7, fun hy => ?_⟩ <;> [clear g8; clear g8; clear g8; have g8 := g8 hy] <;> clear s2 r2 g5 g3 h <;>
      rcases s1 with s1 | s1 <;> rcases r1 with r1 | r1 <;> omega
  have hq : q = n - (p + x.p + y.p) := by omega
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h p (List.mem_range.2 (by omega))) s'
    (List.mem_range.2 s3)) r' (List.mem_range.2 r3)
  rw [← hq, decide_eq_true hg', Bool.not_true, Bool.false_or, one, List.any_eq_true] at h1
  obtain ⟨c, -, hc⟩ := h1
  have e1 : (if par = none ∧ (s + p) % 2 = 0 then n else 2 * n) =
      if par = none ∧ (s' + p) % 2 = 0 then n else 2 * n := by rw [show (s' + p) % 2 = (s + p) % 2 by omega]
  rw [e1]
  have pos1 : 0 ≤ cl + ch + (t₁ + t₂) := by linarith
  have hpt : ∀ d : ℕ, Pt n s p d cl ch → ((s' * (n + 1 - (s' + 2 * p) - d) : ℕ) : ℚ) ≤ cl ∧
      ((2 * p * (n + 1 - (s' + 2 * p) - d) : ℕ) : ℚ) ≤ ch := by
    intro d hd
    rcases le_total (n + 1) (s' + 2 * p + d) with h3 | h3
    · rw [show n + 1 - (s' + 2 * p) - d = 0 by omega]; simpa using ⟨hl, hh⟩
    · have h4 : s' = s := by
        clear s2 r2 g5 g3 h r1
        rcases s1 with s1 | s1 <;> omega
      rw [h4] at h3 ⊢
      have h5 : ((n + 1 - (s + 2 * p) - d : ℕ) : ℚ) = n + 1 - (s + 2 * p) - d := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h5]
      push_cast; exact hd
  have hmono : ∀ {i' pi j' pj i j : ℕ} {c : ℚ}, CF n i pi j pj c → 0 ≤ c → Cap n i' i → Cap n j' j →
      (cv n K i' pi j' pj : ℚ) ≤ c := fun h h0 hi hj =>
    le_trans (by exact_mod_cast cv_cap hi hj K) (h.cv h0 K hK)
  have capx : ∀ a, Cap n (s' + a) (s + a) := fun a => by unfold Cap at *; omega
  have capr : ∀ a, Cap n (a + r') (a + r) := fun a => by unfold Cap at *; omega
  have capx2 : ∀ a b, Cap n (s' + a + b) (s + a + b) := fun a b => by unfold Cap at *; omega
  have cge : ∀ {i pi j pj : ℕ} {c b : ℚ}, CF n i pi j pj c → c ≤ b → 0 ≤ b → CF n i pi j pj b := by
    intro i pi j pj c b h hcb _
    exact ⟨h.sl.trans hcb, h.sr.trans hcb, fun k C a b d => (h.kl k C a b d).trans hcb,
      fun k C a b d => (h.kr k C a b d).trans hcb⟩
  have hD1 : 0 ≤ x.D - t₁ - Q₁ := by linarith
  obtain ⟨c₀, C₀, h₀⟩ := hS.light
  refine chk_sound (cl := cl) (ch := ch) (by have := hA.h0; omega) hc hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ d1 d2 q1 q2
  · have := mul_le_mul_of_nonneg_right hS.pay (by have : (0 : ℚ) < A.h := by exact_mod_cast hA.h0
                                                  linarith : (0 : ℚ) ≤ 2 * A.h)
    have e2 := hA.g; have e3 := hA.m
    push_cast
    calc cl * (2 * A.h) + A.g * p + A.m * ch = (cl + σ.γ * p + σ.μ * ch) * (2 * A.h) := by
          rw [← e2, ← e3]; ring
      _ ≤ _ := this
  · cases full
    · exact (hpt _ hP1).1
    · simp only [ite_true]
      rcases max_choice (n + 1 - (s' + 2 * p) - x.k) (n + 1 - (s' + 2 * p) - y.k) with h | h <;> rw [h]
      exacts [(hpt _ hP1).1, (hpt _ (hP2 rfl)).1]
  · intro h; exact hS.sz (by unfold Cap at s1; omega)
  · cases full
    · exact (hpt _ hP1).2
    · simp only [ite_true]
      rcases max_choice (n + 1 - (s' + 2 * p) - x.k) (n + 1 - (s' + 2 * p) - y.k) with h | h <;> rw [h]
      exacts [(hpt _ hP1).2, (hpt _ (hP2 rfl)).2]
  · exact hS.hT
  · have := hS.hT
    exact hmono (cge C₀ h₀ (by linarith)) (by linarith) s1 (capr _)
  · exact hmono (cge C₁ h₁ pos1) pos1 (capx _) (capr _)
  · rintro rfl
    obtain ⟨k1, k2⟩ := C₂ rfl
    have := d2 rfl
    have h0 : 0 ≤ cl + ch + ((x.D - t₁ - Q₁) + (y.D - t₂ - Q₂)) := by linarith
    simp only [ite_true]
    exact hmono (cge k1 k2 h0) h0 (capx2 _ _) r1
  · have h0 : 0 ≤ cl + ch + (x.D - t₁ - Q₁) + t₂ := by linarith
    exact hmono (cge C₃ h₃ h0) h0 (capx2 _ _) (capr _)
  · rintro rfl
    obtain ⟨k1, k2⟩ := C₄ rfl
    have := d2 rfl
    have h0 : 0 ≤ cl + ch + (y.D - t₂ - Q₂) + t₁ := by linarith
    simp only [ite_true]
    exact hmono (cge k1 k2 h0) h0 (capx2 _ _) (capr _)

end StraightOdd
