import StraightOdd.Loop

/-! The same checker in a form that the kernel computes quickly. -/

namespace StraightOdd

/-- `f k`, with `k` computed first -/
def frc (k : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) k

lemma frc_eq (k : ℕ) (f : ℕ → Bool) : frc k f = f k := by cases k <;> rfl

/-- `f k` for all `k < N` -/
def allN (N : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun m ih => and (f m) ih) N

lemma allN_lt {N : ℕ} {f : ℕ → Bool} (h : allN N f = true) : ∀ k < N, f k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    have h' : (f N && allN N f) = true := h
    rw [Bool.and_eq_true] at h'
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
    exacts [ih h'.2 k h1, h'.1]

/-- a certificate together with two parts -/
structure Pre where
  /-- constant -/
  kp : ℕ
  /-- minus the constant -/
  kn : ℕ
  /-- light cut -/
  l0 : ℕ
  /-- cut -/
  l1 : ℕ
  /-- cut -/
  l2 : ℕ
  /-- cut -/
  l3 : ℕ
  /-- cut -/
  l4 : ℕ
  /-- triples at light vertices -/
  cl : ℕ
  /-- triples at heavy vertices -/
  hp : ℕ
  /-- minus this -/
  hn : ℕ

/-- the constant part of the sum in `chk` -/
def cst (x y : Prt) (c : Cert) : ℤ :=
  (x.ln c.k1).1 + (y.ln c.k2).1 - c.l2 * (x.D + y.D) - c.l3 * x.D - c.l4 * y.D - c.v1 * x.D - c.v2 * y.D +
    bx ((x.ln c.k1).2.1 - c.lL - c.l1 + c.l2 + c.l3 - c.l4 + c.v1) 0 x.D +
    bx ((y.ln c.k2).2.1 - c.lL - c.l1 + c.l2 - c.l3 + c.l4 + c.v2) 0 y.D +
    bx (-(x.ln c.k1).2.2 + c.l2 + c.l3 + 2 * c.v1) x.q0 x.q1 +
    bx (-(y.ln c.k2).2.2 + c.l2 + c.l4 + 2 * c.v2) y.q0 y.q1

/-- the conditions in `chk` that do not depend on the single vertices -/
def cok (W : ℤ) (x y : Prt) (full : Bool) (c : Cert) : Bool :=
  decide (0 ≤ c.lL) && decide (0 ≤ c.l1) && decide (0 ≤ c.l2) && decide (0 ≤ c.l3) && decide (0 ≤ c.l4) &&
  decide (0 ≤ c.k1) && decide (0 ≤ c.k2) && decide (0 ≤ c.v1) && decide (0 ≤ c.v2) &&
  decide (c.k1 ≤ W) && decide (c.k2 ≤ W) && decide (0 ≤ W - c.lL - (c.l1 + c.l2 + c.l3 + c.l4)) &&
  (full || (decide (c.l2 = 0) && decide (c.l4 = 0) && decide (c.v2 = 0) &&
    decide (0 ≤ (y.ln c.k2).2.1 - c.lL - c.l1 + c.l2 - c.l3 + c.l4 + c.v2)))

/-- the numbers of `Pre` -/
def mk (W m : ℤ) (x y : Prt) (c : Cert) : Pre :=
  ⟨(cst x y c).toNat, (-cst x y c).toNat, c.lL.toNat, c.l1.toNat, c.l2.toNat, c.l3.toNat, c.l4.toNat,
    (W - c.lL - (c.l1 + c.l2 + c.l3 + c.l4)).toNat, (m + c.lL - (c.l1 + c.l2 + c.l3 + c.l4)).toNat,
    (-(m + c.lL - (c.l1 + c.l2 + c.l3 + c.l4))).toNat⟩

/-- all certificates are computed before the loop -/
def pres (W m : ℤ) (x y : Prt) (full : Bool) : List Cert → (List Pre → Bool) → Bool
  | [], f => f []
  | c :: cs, f => cond (cok W x y full c)
      (frc (mk W m x y c).kp fun kp => frc (mk W m x y c).kn fun kn => frc (mk W m x y c).l0 fun l0 =>
        frc (mk W m x y c).l1 fun l1 => frc (mk W m x y c).l2 fun l2 => frc (mk W m x y c).l3 fun l3 =>
        frc (mk W m x y c).l4 fun l4 => frc (mk W m x y c).cl fun cl => frc (mk W m x y c).hp fun hp =>
        frc (mk W m x y c).hn fun hn => pres W m x y full cs fun L => f (⟨kp, kn, l0, l1, l2, l3, l4, cl, hp, hn⟩ :: L))
      (pres W m x y full cs f)

lemma pres_eq (W m : ℤ) (x y : Prt) (full : Bool) (cs : List Cert) (f : List Pre → Bool) :
    pres W m x y full cs f = f ((cs.filter (cok W x y full)).map (mk W m x y)) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [pres, List.filter_cons]
    simp only [frc_eq, ih]
    cases cok W x y full c <;> simp

/-- the inequality -/
def test (w g m2 s p C0 C1 C2 C3 C4 e : ℕ) (P : Pre) : Bool :=
  Nat.ble (Nat.add (Nat.add w P.kn) (Nat.mul (Nat.mul (Nat.add P.l0 P.hn) m2) p))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add P.kp (Nat.mul g p)) (Nat.mul P.l0 C0))
      (Nat.mul P.l1 C1)) (Nat.mul P.l2 C2)) (Nat.mul P.l3 C3)) (Nat.mul P.l4 C4))
      (Nat.mul P.cl (Nat.mul s e))) (Nat.mul P.hp (Nat.mul (Nat.mul 2 p) e)))

lemma test_chk {n : ℕ} {W g m : ℤ} {x y : Prt} {full : Bool} {s p need C0 C1 C2 C3 C4 e : ℕ} {c : Cert} {w g' : ℕ}
    (hn : 1 ≤ n) (hw : (w : ℤ) = need * W) (hg : (g' : ℤ) = g) (hc : cok W x y full c = true)
    (h : test w g' (2 * n - 2) s p C0 C1 C2 C3 C4 e (mk W m x y c) = true) :
    chk n W g m x y full s p need C0 C1 C2 C3 C4 e c = true := by
  simp only [cok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, h1⟩, h2⟩, h3⟩, h4⟩, k1⟩, k2⟩, v1⟩, v2⟩, k1'⟩, k2'⟩, hs⟩, hf⟩ := hc
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL, h1⟩, h2⟩, h3⟩, h4⟩, k1⟩, k2⟩, v1⟩, v2⟩, k1'⟩, k2'⟩, Or.inr hs⟩, hf⟩, ?_⟩
  have h' := Nat.le_of_ble_eq_true h
  simp only [mk, Nat.add_eq, Nat.mul_eq] at h'
  have h5 := Int.ofNat_le.2 h'
  push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * n)] at h5
  rw [Int.toNat_of_nonneg hL, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3,
    Int.toNat_of_nonneg h4, hw, hg, Int.toNat_of_nonneg hs] at h5
  have e1 := Int.toNat_sub_toNat_neg (cst x y c)
  have e2 : ((m + c.lL - (c.l1 + c.l2 + c.l3 + c.l4)).toNat : ℤ) * (2 * p * e) -
      ((-(m + c.lL - (c.l1 + c.l2 + c.l3 + c.l4))).toNat : ℤ) * (2 * n - 2) * p =
      bx (m + c.lL - (c.l1 + c.l2 + c.l3 + c.l4)) (2 * p * e : ℕ) ((2 * n - 2) * p) := by
    unfold bx
    generalize m + c.lL - (c.l1 + c.l2 + c.l3 + c.l4) = z
    split_ifs with h
    · rw [Int.toNat_of_nonneg h, Int.toNat_of_nonpos (by omega)]; push_cast; ring
    · rw [Int.toNat_of_nonpos (by omega), Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [ite_eq_left hs, ← e2]
  unfold cst at *
  push_cast at h5 e1 ⊢
  linarith

/-- the cuts -/
def cvb (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], i, pi, j, pj, v => mx (mx v (Nat.sub (Nat.div (Nat.mul i (Nat.sub (Nat.succ (Nat.mul 2 n)) i)) 2) pi))
      (Nat.sub (Nat.div (Nat.mul j (Nat.sub (Nat.succ (Nat.mul 2 n)) j)) 2) pj)
  | (k, C) :: K, i, pi, j, pj, v => cvb n K i pi j pj
      (mx (mx v (cond (and (Nat.ble k i) (Nat.ble k (Nat.succ j))) (Nat.sub C pi) 0))
        (cond (and (Nat.ble k j) (Nat.ble k (Nat.succ i))) (Nat.sub C pj) 0))
where
  /-- maximum -/
  mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

lemma mx_eq (a b : ℕ) : cvb.mx a b = max a b := by
  unfold cvb.mx
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp; omega
  · have := Nat.le_of_ble_eq_true h
    simp; omega

lemma cvb_eq (n : ℕ) : ∀ (K : List (ℕ × ℕ)) (i pi j pj v : ℕ), cvb n K i pi j pj v = max v (cv n K i pi j pj)
  | [], i, pi, j, pj, v => by
    rw [cvb, mx_eq, mx_eq, cv, max_assoc]; rfl
  | (k, C) :: K, i, pi, j, pj, v => by
    have hb : ∀ a b : ℕ, Nat.ble a b = decide (a ≤ b) := fun a b => rfl
    have hc : ∀ (P : Prop) [Decidable P] (a b : ℕ), cond (decide P) a b = if P then a else b := fun P _ a b => by
      by_cases h : P <;> simp [h]
    rw [cvb, cvb_eq n K, mx_eq, mx_eq, cv, hb, hb, hb, hb, ← Bool.decide_and, ← Bool.decide_and, hc, hc]
    simp only [Nat.succ_eq_add_one, Nat.sub_eq]
    omega

/-- is the number of single vertices allowed? -/
def parb (par : Option ℕ) (S : ℕ) : Bool :=
  match par with
  | none => true
  | some i => Nat.beq (Nat.mod S 2) i

/-- `guard`, computed: what depends on `p` -/
def gb1 (n xp yp : ℕ) (lowq : Bool) (p q : ℕ) : Bool :=
  and (Nat.ble (Nat.add (Nat.add p xp) yp) n) (or (not lowq) (Nat.ble (Nat.succ n) (Nat.mul 2 q)))

/-- what depends on `p` and `s` -/
def gb2 (par : Option ℕ) (S : ℕ) : Bool := and (Nat.ble 2 S) (parb par S)

/-- the rest -/
def gb3 (n xk yk yp z S X q r : ℕ) : Bool :=
  and (Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.add S z) r) q) 2) 0) <| and (Nat.ble (Nat.mul 2 q) r) <|
  and (Nat.ble (Nat.succ (Nat.mul 2 n)) (Nat.add (Nat.add X (Nat.add xk yk)) r))
    (or (not (Nat.beq yk 0)) (Nat.ble (Nat.add (Nat.mul 2 q) (Nat.mul 2 yp)) r))

/-- what has to be paid -/
def nd (n : ℕ) (par : Option ℕ) (S : ℕ) : ℕ :=
  match par with
  | none => cond (Nat.beq (Nat.mod S 2) 0) n (Nat.mul 2 n)
  | some _ => Nat.mul 2 n

/-- one tuple -/
def fone (n : ℕ) (K : List (ℕ × ℕ)) (full : Bool) (par : Option ℕ) (W g m2 xk xp yk yp s p r q : ℕ) (L : List Pre) : Bool :=
  frc (Nat.add s (Nat.mul 2 p)) fun X => frc (Nat.sub (Nat.succ n) X) fun e0 =>
  frc (cvb n K s 0 (Nat.add (Nat.add (Nat.mul 2 p) (Nat.add xk yk)) r) n 0) fun C0 =>
  frc (cvb n K X p (Nat.add (Nat.add xk yk) r) (Nat.add (Nat.add xp yp) q) 0) fun C1 =>
  frc (cond full (cvb n K (Nat.add X (Nat.add xk yk)) (Nat.add (Nat.add p xp) yp) r q 0) 0) fun C2 =>
  frc (cvb n K (Nat.add X xk) (Nat.add p xp) (Nat.add yk r) (Nat.add yp q) 0) fun C3 =>
  frc (cond full (cvb n K (Nat.add X yk) (Nat.add p yp) (Nat.add xk r) (Nat.add xp q) 0) 0) fun C4 =>
  frc (cond full (cvb.mx (Nat.sub e0 xk) (Nat.sub e0 yk)) (Nat.sub e0 xk)) fun e =>
  frc (Nat.mul (nd n par (Nat.add s p)) W) fun w => L.any (test w g m2 s p C0 C1 C2 C3 C4 e)

/-- `loop`, computed -/
def fast (n : ℕ) (K : List (ℕ × ℕ)) (A : Par) (cs : List Cert) (x y : Prt) (full lowq : Bool) (par : Option ℕ)
    (z : ℕ) : Bool :=
  frc x.k fun xk => frc x.p fun xp => frc y.k fun yk => frc y.p fun yp => frc (2 * A.h).toNat fun W =>
  frc A.g.toNat fun g => frc (Nat.sub (Nat.mul 2 n) 2) fun m2 =>
  pres (2 * A.h) A.m x y full cs fun L =>
  allN (Nat.succ n) fun p => frc (Nat.sub n (Nat.add (Nat.add p xp) yp)) fun q => cond (gb1 n xp yp lowq p q)
    (allN (Nat.add (Nat.mul 2 n) 3) fun s => frc (Nat.add s p) fun S => cond (gb2 par S)
      (frc (Nat.add s (Nat.mul 2 p)) fun X => allN (Nat.add (Nat.mul 2 n) 3) fun r =>
        cond (gb3 n xk yk yp z S X q r) (fone n K full par W g m2 xk xp yk yp s p r q L) true) true) true

lemma fast_loop {n : ℕ} {K : List (ℕ × ℕ)} {A : Par} {cs : List Cert} {x y : Prt} {full lowq : Bool}
    {par : Option ℕ} {z : ℕ} (hn : 1 ≤ n) (hh : 0 ≤ A.h) (hg : 0 ≤ A.g)
    (h : fast n K A cs x y full lowq par z = true) : loop n K A cs x y full lowq par z = true := by
  unfold fast at h
  simp only [frc_eq, pres_eq] at h
  unfold loop
  simp only [List.all_eq_true, List.mem_range]
  intro p hp s hs r hr
  have h1 := allN_lt h p hp
  dsimp only [Nat.add_eq, Nat.sub_eq] at h1
  by_cases hG : guard n x y lowq par z s p r (n - (p + x.p + y.p))
  swap
  · simp [hG]
  have b1 : ∀ {a b : ℕ}, a ≤ b → Nat.ble a b = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : ∀ {a b : ℕ}, a = b → Nat.beq a b = true := fun h => by subst h; exact Nat.beq_refl _
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := id hG
  have G1 : gb1 n x.p y.p lowq p (n - (p + x.p + y.p)) = true := by
    unfold gb1
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨b1 (by simp only [Nat.add_eq]; omega), ?_⟩
    cases lowq
    · exact Or.inl rfl
    · exact Or.inr (b1 (g7 rfl))
  have G2 : gb2 par (s + p) = true := by
    unfold gb2
    simp only [Bool.and_eq_true]
    refine ⟨b1 g2, ?_⟩
    cases par with
    | none => rfl
    | some i => exact b2 (g3 i rfl)
  have G3 : gb3 n x.k y.k y.p z (s + p) (s + Nat.mul 2 p) (n - (p + x.p + y.p)) r = true := by
    unfold gb3
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨b2 g5, b1 g4, b1 g6, ?_⟩
    by_cases hy : y.k = 0
    · exact Or.inr (b1 (g8 hy))
    · left
      cases h0 : Nat.beq y.k 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h0) hy
  rw [G1, cond_true] at h1
  have h2 := allN_lt h1 s hs
  rw [G2, cond_true] at h2
  have h3 := allN_lt h2 r hr
  rw [G3, cond_true] at h3
  clear h h1 h2
  rename _ => h1
  rw [decide_eq_true hG, Bool.not_true, Bool.false_or, one, List.any_eq_true]
  unfold fone at h1
  simp only [frc_eq, cvb_eq, mx_eq, Nat.zero_max] at h1
  obtain ⟨P, hP, ht⟩ := List.any_eq_true.1 h1
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hP
  obtain ⟨hc1, hc2⟩ := List.mem_filter.1 hc
  refine ⟨c, hc1, test_chk (w := Nat.mul (if par = none ∧ (s + p) % 2 = 0 then n else 2 * n) (2 * A.h).toNat)
    hn ?_ (Int.toNat_of_nonneg hg) hc2 ?_⟩
  · rw [Nat.mul_eq]; push_cast
    rw [Int.toNat_of_nonneg (by omega)]
  · have e1 : nd n par (Nat.add s p) = if par = none ∧ (s + p) % 2 = 0 then n else 2 * n := by
      cases par with
      | none =>
        simp only [nd, true_and, Nat.add_eq]
        by_cases h2 : (s + p) % 2 = 0
        · rw [ite_eq_left h2]; have : Nat.beq ((s + p).mod 2) 0 = true := by
            have : (s + p).mod 2 = 0 := h2
            rw [this]; rfl
          rw [this]; rfl
        · rw [ite_eq_right h2]
          have : Nat.beq ((s + p).mod 2) 0 = false := by
            have : (s + p).mod 2 = 1 := by change (s + p) % 2 = 1; omega
            rw [this]; rfl
          rw [this]; rfl
      | some i => simp [nd]
    rw [e1] at ht
    cases full <;> exact ht

end StraightOdd
