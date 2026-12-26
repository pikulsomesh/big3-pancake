import FlipsK.JoinStep

/-!
# Joining everything

There are two kinds of squares. A square at a gap far from pancake 0 is joined with the joint of `JoinStep.lean`. A
square at a gap near pancake 0 changes the standard reading of the circle; it is simply switched, at one chosen place.
Here we assume that the places are chosen without conflicts, and show that all stacks get connected.
-/

namespace FlipsK
open Equiv

variable {n : ℕ} [NeZero n]

/-! ## The eight stacks of a square -/

/-- the changes of a square at the start of a stack: `c` at either end -/
def pm (c : P n) (a : ℕ) : P n := (if a.testBit 0 then rn * c * rn else 1) * (if a.testBit 1 then c else 1)
def el (c : P n) (a : ℕ) (r : Bool) : P n := pm c a * (if r then rn else 1)

theorem d_mul (a b : ZMod n) (e f : Bool) : ∃ g h, d a e * d b f = d g h := by
  cases e <;> cases f
  · exact ⟨a - b, true, by ext i; simp; ring_nf⟩
  · exact ⟨a - b, false, by ext i; simp; ring_nf⟩
  · exact ⟨a + b, false, by ext i; simp; ring_nf⟩
  · exact ⟨a + b, true, by ext i; simp; ring_nf⟩

variable {c : P n} {k : ℕ} {t : ZMod n} {B : ℕ} (S : Setup c k t B)
include S

theorem Setup.c_comm : (rn * c * rn) * c = c * (rn * c * rn) := by
  refine Perm.Disjoint.commute (Perm.disjoint_iff_eq_or_eq.2 fun p => ?_)
  by_contra h
  rw [not_or] at h
  have h1 := S.supp p h.2
  have h2 := S.supp (rn p) (fun h' => h.1 (by
    rw [Perm.mul_apply, Perm.mul_apply, h', ← Perm.mul_apply, rn_rn, Perm.one_apply]))
  have h3 : ((rn : P n) p).val = n - 1 - p.val := by
    rw [rn_apply, ZMod.val_sub (by rw [S.val_neg_one]; have := ZMod.val_lt p; omega), S.val_neg_one]
  have := S.mul_le (j := 2) (by omega)
  have := S.k0
  rw [h3] at h2; omega

theorem Setup.pm_pm {a b : ℕ} (ha : a < 4) (hb : b < 4) : pm c a * pm c b = pm c (a ^^^ b) := by
  have h1 := S.inv
  have h2 : (rn * c * rn) * (rn * c * rn) = 1 := by
    rw [show (rn * c * rn : P n) * (rn * c * rn) = rn * (c * (rn * rn) * c) * rn by simp only [mul_assoc], rn_rn,
      mul_one, h1, mul_one, rn_rn]
  have h3 := S.c_comm
  have b0 : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor ..
  have b1 : (a ^^^ b).testBit 1 = (a.testBit 1 ^^ b.testBit 1) := Nat.testBit_xor ..
  unfold pm
  rw [b0, b1]
  generalize (rn * c * rn : P n) = c' at *
  have h1' : ∀ z, c * (c * z) = z := fun z => by rw [← mul_assoc, h1, one_mul]
  have h2' : ∀ z, c' * (c' * z) = z := fun z => by rw [← mul_assoc, h2, one_mul]
  have h3' : ∀ z, c' * (c * z) = c * (c' * z) := fun z => by rw [← mul_assoc, h3, mul_assoc]
  cases a.testBit 0 <;> cases a.testBit 1 <;> cases b.testBit 0 <;> cases b.testBit 1 <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, mul_assoc, h1, h2, h3, h1', h2', h3']

theorem Setup.rn_pm {a : ℕ} (ha : a < 4) : ∃ b < 4, rn * pm c a = pm c b * rn := by
  have h : (rn : P n) * rn = 1 := rn_rn
  interval_cases a
  · exact ⟨0, by omega, by simp [pm]⟩
  · refine ⟨2, by omega, ?_⟩
    rw [show pm c 1 = rn * c * rn by simp [pm, show Nat.testBit 1 1 = false by decide],
      show pm c 2 = c by simp [pm, show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide]]
    rw [mul_assoc rn c rn, ← mul_assoc, h, one_mul]
  · refine ⟨1, by omega, ?_⟩
    rw [show pm c 1 = rn * c * rn by simp [pm, show Nat.testBit 1 1 = false by decide],
      show pm c 2 = c by simp [pm, show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide]]
    rw [mul_assoc, h, mul_one]
  · refine ⟨3, by omega, ?_⟩
    rw [show pm c 3 = rn * c * rn * c by simp [pm, show Nat.testBit 3 0 = true by decide, show Nat.testBit 3 1 = true by decide]]
    have h' : ∀ z : P n, rn * (rn * z) = z := fun z => by rw [← mul_assoc, h, one_mul]
    conv_rhs => rw [S.c_comm]
    simp only [mul_assoc, h, h', mul_one]

/-- the inverse of a change followed by another one -/
theorem Setup.el_el {a a' : ℕ} (ha : a < 4) (ha' : a' < 4) (r r' : Bool) :
    ∃ b < 4, ∃ q, (el c a r)⁻¹ * el c a' r' = el c b q := by
  have hpi : (pm c a)⁻¹ = pm c a := by
    rw [inv_eq_iff_mul_eq_one, S.pm_pm ha ha, Nat.xor_self]; simp [pm]
  have hrn : (rn : P n)⁻¹ = rn := by rw [inv_eq_iff_mul_eq_one, rn_rn]
  have hx := @Nat.xor_lt_two_pow a a' 2 ha ha'
  cases r
  · exact ⟨a ^^^ a', hx, r', by simp only [el, Bool.false_eq_true, ite_false, mul_one, hpi]; rw [← mul_assoc, S.pm_pm ha ha']⟩
  · obtain ⟨b, hb, hb'⟩ := S.rn_pm hx
    refine ⟨b, hb, !r', ?_⟩
    simp only [el, ite_true, mul_inv_rev, hpi, hrn]
    rw [mul_assoc, ← mul_assoc (pm c a), S.pm_pm ha ha', ← mul_assoc, hb', mul_assoc]
    cases r' <;> simp [rn_rn]

/-! ## Gaps near pancake 0 -/

/-- positions near pancake 0 -/
def Nr (n k B : ℕ) [NeZero n] (p : ZMod n) : Prop := p.val < 3 * k ∨ k * (B + 5) ≤ p.val

theorem Setup.near_sup {g : ZMod n} (hg : ¬Far n k g) {e : Bool} {q : ZMod n} (h : mv c g e q ≠ q) : Nr n k B q := by
  set i := (d g e)⁻¹ q with hi
  have hp : q = d g e i := by simp [hi]
  have h3 : c i ≠ i := by
    intro h3; apply h; rw [mv, Perm.mul_apply, Perm.mul_apply, ← hi, h3, ← hp]
  have h4 := S.supp i h3
  have hgn := ZMod.val_lt g
  have h5 := S.k2
  have h6 : k * (B + 5) + 3 * k ≤ n := by
    have h7 : k * (B + 5) + 3 * k = k * (B + 8) := by ring
    rw [h7]; exact S.big
  unfold Far at hg
  unfold Nr
  rw [hp]
  cases e
  · rw [d_false, show g - 1 - i = g - (1 + i) by ring, sub_val, val_right (by rw [S.val_one]; omega), S.val_one]
    split <;> omega
  · rw [d_true, ZMod.val_add]
    by_cases h7 : g.val + i.val < n
    · rw [Nat.mod_eq_of_lt h7]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem Setup.nr_fix {q : ZMod n} (h : Nr n k B q) (w : Finset ℕ) : S.phi w q = q := by
  refine S.phi_fix (h.imp id fun h => le_trans ?_ h)
  rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k (by omega)

theorem Setup.near_phi {g : ZMod n} (hg : ¬Far n k g) (e : Bool) (w : Finset ℕ) :
    mv c g e * S.phi w = S.phi w * mv c g e := by
  refine Perm.Disjoint.commute (Perm.disjoint_iff_eq_or_eq.2 fun p => ?_)
  by_cases h1 : mv c g e p = p
  · exact .inl h1
  · exact .inr (S.nr_fix (S.near_sup hg h1) w)

/-- A stack with pancake 0 far from both ends has its gap far from pancake 0. -/
theorem Setup.far_st {v : P n} {i : ZMod n} (h0 : v i = 0) (h1 : k + 1 ≤ i.val) (h2 : i.val + k + 2 ≤ n) :
    ∃ y g e, Cn y ∧ Far n k g ∧ v = st y g e := by
  obtain ⟨y, g, e, hy, rfl⟩ := S.exists_cn v
  refine ⟨y, g, e, hy, ?_, rfl⟩
  have h3 : d g e i = 0 := y.injective (by rw [hy.1]; simpa [st] using h0)
  cases e
  · have : g = i + 1 := by rw [d_false] at h3; linear_combination h3
    have h4 : g.val = i.val + 1 := by rw [this, val_right (by rw [S.val_one]; omega), S.val_one]
    unfold Far; omega
  · have : g = 0 - i := by rw [d_true] at h3; linear_combination h3
    have h4 : g.val = n - i.val := by
      rw [this, sub_val, ZMod.val_zero, ite_eq_right (by omega)]; omega
    unfold Far; omega

/-! ## The choices -/

omit S in
/-- blocks used only to choose near squares -/
def BB (B m : ℕ) : Finset ℕ := Finset.Ico (13 + 2 * m) B

omit S in
/-- one representative for the far squares that differ only in blocks of the cluster that they do not meet -/
def FarI (c : P n) (k : ℕ) (t : ZMod n) (B m : ℕ) : Type :=
  {p : P n × ZMod n // Cn p.1 ∧ Far n k p.2 ∧ ∀ i ∈ cs c k t B p.1, i ∈ Zs false (m + 4) → i ∈ mt k p.2}
omit S in
/-- one representative for the near squares that differ only in the blocks `BB` -/
def NearI (c : P n) (k : ℕ) (t : ZMod n) (B m : ℕ) : Type :=
  {p : P n × ZMod n // Cn p.1 ∧ ¬Far n k p.2 ∧ Disjoint (cs c k t B p.1) (BB B m)}

/-- the chosen near stack -/
noncomputable def Setup.vn {m : ℕ} (x : NearI c k t B m) (w : Finset ℕ) : P n := st (x.1.1 * S.phi w) x.1.2 true

variable {m : ℕ}

/-- a choice of places without conflicts -/
structure Setup.Choice (f : FarI c k t B m → Finset ℕ) (h : NearI c k t B m → Finset ℕ) : Prop where
  fsub : ∀ τ, f τ ⊆ Finset.Ico 13 (13 + 2 * m)
  fdis : ∀ τ, Disjoint (f τ) (mt k τ.1.2)
  hsub : ∀ x, h x ⊆ BB B m
  ff : ∀ τ τ', ∀ a < 4, ∀ a' < 4,
    S.zr AA (S.rt τ.1.1 τ.1.2 (f τ) a) = S.zr AA (S.rt τ'.1.1 τ'.1.2 (f τ') a') → τ = τ'
  fn : ∀ τ x, ∀ a < 4, ∀ b < 4, ∀ r y g e, Cn y → S.vn x (h x) * el c b r = st y g e →
    S.zr AA (S.rt τ.1.1 τ.1.2 (f τ) a) ≠ S.zr AA y
  nn : ∀ x x', ∀ b < 4, ∀ r, ∀ b' < 4, ∀ r' y g e y' g' e', Cn y → Cn y' → S.vn x (h x) * el c b r = st y g e →
    S.vn x' (h x') * el c b' r' = st y' g' e' → S.zr (Zs false (m + 4)) y = S.zr (Zs false (m + 4)) y' → x = x'

/-- the near squares that we switch -/
def Setup.DD (h : NearI c k t B m → Finset ℕ) : Set (P n) := {v | ∃ x, ∃ b < 4, ∃ r, v = S.vn x (h x) * el c b r}

omit S in
theorem el_rn (b : ℕ) (r : Bool) : el c b r * rn = el c b (!r) := by cases r <;> simp [el, mul_assoc, rn_rn]
theorem Setup.el_c {b : ℕ} (hb : b < 4) (r : Bool) : ∃ b' < 4, el c b r * c = el c b' r := by
  have h2 : pm c 2 = c := by
    simp [pm, show Nat.testBit 2 0 = false by decide, show Nat.testBit 2 1 = true by decide]
  have h1 : pm c 1 = rn * c * rn := by simp [pm, show Nat.testBit 1 1 = false by decide]
  cases r
  · refine ⟨b ^^^ 2, Nat.xor_lt_two_pow (n := 2) hb (by norm_num), ?_⟩
    simp only [el, Bool.false_eq_true, ite_false, mul_one]
    rw [← S.pm_pm hb (by norm_num), h2]
  · refine ⟨b ^^^ 1, Nat.xor_lt_two_pow (n := 2) hb (by norm_num), ?_⟩
    simp only [el, ite_true]
    rw [← S.pm_pm hb (by norm_num), h1]
    simp [mul_assoc, rn_rn]

theorem Setup.DD_good (h : NearI c k t B m → Finset ℕ) : Good c (S.DD h) := by
  rintro _ ⟨x, b, hb, r, rfl⟩
  refine ⟨⟨x, b, hb, !r, by rw [mul_assoc, el_rn]⟩, ?_⟩
  obtain ⟨b', hb', e⟩ := S.el_c hb r
  exact ⟨x, b', hb', r, by rw [mul_assoc, e]⟩

omit S in
def FarSt (k : ℕ) (v : P n) : Prop := ∃ y g e, Cn y ∧ Far n k g ∧ v = st y g e
omit S in
theorem FarSt.rn {v : P n} (h : FarSt k v) : FarSt k (v * rn) := by
  obtain ⟨y, g, e, h1, h2, rfl⟩ := h; exact ⟨y, g, !e, h1, h2, st_rn _ _ _⟩
theorem Setup.far_c {v : P n} (h : FarSt k v) : FarSt k (v * c) := by
  obtain ⟨y, g, e, h1, h2, rfl⟩ := h; exact ⟨_, g, e, S.cn_mv h1 h2 e, h2, st_c _ _ _ _⟩
theorem Setup.far_el {v : P n} (h : FarSt k v) (b : ℕ) (r : Bool) : FarSt k (v * el c b r) := by
  have h1 : FarSt k (v * pm c b) := by
    unfold pm
    cases b.testBit 0 <;> cases b.testBit 1 <;> simp only [Bool.false_eq_true, ite_false, ite_true, mul_one, one_mul]
    · exact h
    · exact S.far_c h
    · simp only [← mul_assoc]; exact (S.far_c h.rn).rn
    · simp only [← mul_assoc]; exact S.far_c (S.far_c h.rn).rn
  cases r
  · simpa [el] using h1
  · simpa [el, ← mul_assoc] using h1.rn

/-- the stacks of a near square have near gaps -/
theorem Setup.DD_near (h : NearI c k t B m → Finset ℕ) {y : P n} {g e} (hy : Cn y) (hv : st y g e ∈ S.DD h) :
    ¬Far n k g := by
  obtain ⟨x, b, hb, r, hv⟩ := hv
  intro hg
  have h1 : FarSt k (S.vn x (h x)) := by
    obtain ⟨b', hb', q, h2⟩ := S.el_el hb (show 0 < 4 by norm_num) r false
    have h3 := S.far_el ⟨y, g, e, hy, hg, rfl⟩ b' q
    rw [hv, ← h2, mul_assoc, mul_inv_cancel_left] at h3
    simpa [el, pm] using h3
  obtain ⟨y', g', e', h4, h5, h6⟩ := h1
  obtain ⟨_, h7, _⟩ := st_inj (S.cn_phi x.2.1 _) h4 h6
  exact x.2.2.1 (h7 ▸ h5)

/-- The members of a near square lie in different clusters. -/
theorem Setup.near_distinct (hB : 14 + 2 * m ≤ B) {y : P n} {g g' : ZMod n} {e e' : Bool} (hg : ¬Far n k g) {u : Finset ℕ}
    (hu : u ⊆ Zs false (m + 4)) {b : ℕ} (hb : b < 4) {r : Bool}
    (E : st y g e * el c b r = st (y * S.phi u) g' e') : el c b r = (if r then rn else 1) := by
  -- the change, seen on the circle
  set X := d g e * pm c b * (d g e)⁻¹ with hX
  obtain ⟨g2, e2, hδ⟩ : ∃ g2 e2, d g e * (if r then rn else 1) * (d g' e')⁻¹ = d g2 e2 := by
    have h1 : ∃ a f, (d g' e')⁻¹ = d a f := by
      cases e'
      · exact ⟨g', false, by ext i; simp⟩
      · exact ⟨-g', true, by ext i; simp; ring_nf⟩
    obtain ⟨a, f, h1⟩ := h1
    rw [h1]
    cases r
    · simpa using d_mul g a e f
    · have h2 : d g e * rn = d g (!e) := by have := st_rn (1 : P n) g e; simpa [st] using this
      simp only [ite_true]; rw [h2]; exact d_mul g a _ f
  have hE : X * d g2 e2 = S.phi u := by
    rw [← hδ, hX]
    have : d g e * el c b r = S.phi u * d g' e' := by
      apply mul_left_cancel (a := y); simpa [st, mul_assoc] using E
    calc _ = d g e * el c b r * (d g' e')⁻¹ := by simp [el, mul_assoc]
      _ = _ := by rw [this]; simp
  -- where it moves something
  have hsup : ∀ q, ¬Nr n k B q → X q = q := by
    intro q hq
    have h1 : ∀ f, mv c g f q = q := fun f => by_contra fun h => hq (S.near_sup hg h)
    have h2 : X = (if b.testBit 0 then mv c g (!e) else 1) * (if b.testBit 1 then mv c g e else 1) := by
      have h3 : d g e * rn = d g (!e) := by have := st_rn (1 : P n) g e; simpa [st] using this
      have h4 : (d g (!e))⁻¹ = rn * (d g e)⁻¹ := by
        rw [← h3, mul_inv_rev, inv_eq_iff_mul_eq_one.2 (rn_rn (n := n))]
      rw [hX]; unfold pm mv
      rw [h4, ← h3]
      cases b.testBit 0 <;> cases b.testBit 1 <;> simp [mul_assoc]
    rw [h2]
    cases b.testBit 0 <;> cases b.testBit 1 <;> simp [h1]
  have hXi : ∀ q, ¬Nr n k B q → X⁻¹ q = q := fun q hq => by
    rw [Perm.inv_eq_iff_eq]; exact (hsup q hq).symm
  -- two neighbouring places that nothing moves
  have hk := S.k2
  have hbig := S.big
  have hδq : ∀ q : ZMod n, q.val / k = 13 + 2 * m → d g2 e2 q = q := by
    intro q hq
    have h1 : S.phi u q = q := S.phi_out fun h => by have := Zs_le _ _ _ (hu h); omega
    have h2 : X (d g2 e2 q) = q := by rw [← Perm.mul_apply, hE, h1]
    have h3 : ¬Nr n k B q := by
      have h4 : (13 + 2 * m) * k ≤ q.val := by rw [← Nat.le_div_iff_mul_le (by omega)]; omega
      have h5 : q.val < (13 + 2 * m + 1) * k := by rw [← Nat.div_lt_iff_lt_mul (by omega)]; omega
      have h6 : 3 * k ≤ (13 + 2 * m) * k := Nat.mul_le_mul_right k (by omega)
      have h7 : (13 + 2 * m + 1) * k ≤ k * (B + 5) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k (by omega)
      unfold Nr; omega
    calc d g2 e2 q = X⁻¹ (X (d g2 e2 q)) := by simp
      _ = X⁻¹ q := by rw [h2]
      _ = q := hXi q h3
  have hp0 : k * (13 + 2 * m + 1) ≤ n := S.mul_le (by omega)
  rw [Nat.mul_succ] at hp0
  have hv0 := val_nat (n := n) (G := k * (13 + 2 * m)) (by omega)
  have hv1 := val_nat (n := n) (G := k * (13 + 2 * m) + 1) (by omega)
  have q0 := hδq ((k * (13 + 2 * m) : ℕ) : ZMod n) (by rw [hv0, Nat.mul_div_cancel_left _ (by omega)])
  have q1 := hδq ((k * (13 + 2 * m) + 1 : ℕ) : ZMod n) (by
    rw [hv1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero])
  have hδ1 : d g2 e2 = 1 := by
    generalize k * (13 + 2 * m) = G at q0 q1
    push_cast at q1
    cases e2
    · exfalso
      simp only [d_false] at q0 q1
      have h4 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination q0 - q1
      rw [ZMod.natCast_eq_zero_iff] at h4
      have := S.n3
      exact absurd (Nat.le_of_dvd (by omega) h4) (by omega)
    · simp only [d_true] at q0
      have : g2 = 0 := by linear_combination q0
      ext i; simp [this]
  rw [hδ1, mul_one] at hE
  have hX1 : X = 1 := by
    ext q
    by_cases hq : Nr n k B q
    · rw [hE, S.nr_fix hq]; rfl
    · rw [hsup q hq]; rfl
  have : pm c b = 1 := by
    have h1 : pm c b = (d g e)⁻¹ * X * d g e := by rw [hX]; simp [mul_assoc]
    rw [h1, hX1]; simp
  rw [el, this, one_mul]

end FlipsK
