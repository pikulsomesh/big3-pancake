import ReflBlow.Chain
import ReflBlow.One

/-! Commuting conjugates: the algebra. `s = cb`, `X = s^d`, `Z = a s^d a`, `r = s^k b` commutes with `a`. -/

namespace ReflAbel

universe u
variable {G : Type u} [Group G]

/-- The setting for the algebra. -/
structure Com (a b c r : G) (k : ℤ) (d : ℕ) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  braid : a * b * a = b * a * b
  eq : r = (c * b) ^ k * b
  ar : a * r = r * a
  com : Commute ((c * b) ^ d) (a * (c * b) ^ d * a)

namespace Com
variable {a b c r : G} {k : ℤ} {d : ℕ} (C : Com a b c r k d)
include C

lemma ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left C.a2
lemma ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left C.b2
lemma ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left C.c2

/-- `b` inverts the rotations. -/
lemma bs (i : ℤ) : b * (c * b) ^ i * b = (c * b) ^ (-i) := by
  have h : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
    rw [C.ib, mul_inv_rev, C.ib, C.ic, mul_assoc, mul_assoc c, C.b2, mul_one]
  have := conj_zpow (i := i) (a := b) (b := c * b)
  rw [h, C.ib] at this
  rw [← this, inv_zpow, zpow_neg]

lemma rr : r * r = 1 := by
  have h := C.bs k
  rw [C.eq, mul_assoc, ← mul_assoc b, h, ← zpow_add, add_neg_cancel, zpow_zero]

lemma ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left C.rr

lemma rs (i : ℤ) : r * (c * b) ^ i * r = (c * b) ^ (-i) := by
  have e : r⁻¹ = b * (c * b) ^ (-k) := by rw [C.eq, mul_inv_rev, C.ib, zpow_neg]
  calc r * (c * b) ^ i * r = (c * b) ^ k * b * (c * b) ^ i * (b * (c * b) ^ (-k)) := by rw [← e, C.ir, ← C.eq]
    _ = (c * b) ^ k * (b * (c * b) ^ i * b) * (c * b) ^ (-k) := by simp only [mul_assoc]
    _ = _ := by rw [C.bs, ← zpow_add, ← zpow_add]; congr 1; ring

lemma bsk : b * r = (c * b) ^ (-k) := by rw [C.eq, ← mul_assoc, C.bs]

/-- `r` inverts `Z`. -/
lemma rZ : r * (a * (c * b) ^ d * a) * r = (a * (c * b) ^ d * a)⁻¹ := by
  have h := C.rs d
  rw [zpow_natCast, zpow_neg, zpow_natCast] at h
  calc r * (a * (c * b) ^ d * a) * r = (r * a) * (c * b) ^ d * (a * r) := by simp only [mul_assoc]
    _ = a * (r * (c * b) ^ d * r) * a := by rw [← C.ar]; nth_rewrite 2 [C.ar]; simp only [mul_assoc]
    _ = _ := by rw [h, mul_inv_rev, mul_inv_rev, C.ia, ← mul_assoc]

/-- Cubes of products. -/
lemma cube {x g : G} (hg : g ^ 3 = 1) : (x * g) ^ 3 = x * (g * x * g⁻¹) * (g⁻¹ * x * g) := by
  have h : g⁻¹ = g * g := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← pow_succ]; exact hg)
  have h2 : g⁻¹ * g⁻¹ = g := by rw [← mul_inv_rev, ← h, inv_inv]
  calc (x * g) ^ 3 = x * g * x * g * x * g := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = x * g * x * (g⁻¹ * g⁻¹) * x * g := by rw [h2]
    _ = _ := by simp only [mul_assoc]

lemma bZ : b * (a * (c * b) ^ d * a) * b = (c * b) ^ (-k) * (a * (c * b) ^ d * a)⁻¹ * (c * b) ^ k := by
  have h1 : r * b = (c * b) ^ k := by rw [C.eq, mul_assoc, C.b2, mul_one]
  rw [← C.bsk, ← C.rZ, ← h1]
  simp only [mul_assoc]
  rw [← mul_assoc r r, C.rr, one_mul, ← mul_assoc r r, C.rr, one_mul]

/-- The two conjugates of `X` under `s^q ba`. -/
lemma conj1 (q : ℤ) : (c * b) ^ q * (b * a) * (c * b) ^ d * ((c * b) ^ q * (b * a))⁻¹ =
    (c * b) ^ (q - k) * (a * (c * b) ^ d * a)⁻¹ * (c * b) ^ (-(q - k)) := by
  calc _ = (c * b) ^ q * (b * (a * (c * b) ^ d * a) * b) * (c * b) ^ (-q) := by
        rw [mul_inv_rev, mul_inv_rev, C.ia, C.ib, ← zpow_neg]; simp only [mul_assoc]
    _ = (c * b) ^ q * (c * b) ^ (-k) * (a * (c * b) ^ d * a)⁻¹ * ((c * b) ^ k * (c * b) ^ (-q)) := by
        rw [C.bZ]; simp only [mul_assoc]
    _ = _ := by rw [← zpow_add, ← zpow_add]; congr 2; ring

lemma conj2 (q : ℤ) : ((c * b) ^ q * (b * a))⁻¹ * (c * b) ^ d * ((c * b) ^ q * (b * a)) = (a * (c * b) ^ d * a)⁻¹ := by
  have h := C.bs d
  calc _ = a * (b * ((c * b) ^ (-q) * (c * b) ^ (d : ℤ) * (c * b) ^ q) * b) * a := by
        rw [mul_inv_rev, mul_inv_rev, C.ia, C.ib, ← zpow_neg, zpow_natCast]; simp only [mul_assoc]
    _ = a * (b * (c * b) ^ (d : ℤ) * b) * a := by rw [← zpow_add, ← zpow_add, show -q + d + q = (d : ℤ) by ring]
    _ = _ := by rw [h, mul_inv_rev, mul_inv_rev, C.ia, zpow_neg, zpow_natCast, mul_assoc]

/-- Two hexagon numbers that differ by `d`. -/
lemma diff {p : ℤ} (h0 : ((c * b) ^ p * (b * a)) ^ 3 = 1) (h1 : ((c * b) ^ (p + d) * (b * a)) ^ 3 = 1) :
    (c * b) ^ (p - k) * (a * (c * b) ^ d * a) * (c * b) ^ (-(p - k)) = (c * b) ^ d * (a * (c * b) ^ d * a)⁻¹ := by
  rw [show (c * b) ^ (p + d) * (b * a) = (c * b) ^ d * ((c * b) ^ p * (b * a)) by
    rw [add_comm, zpow_add, zpow_natCast, mul_assoc], C.cube h0, C.conj1, C.conj2] at h1
  have hc := C.com
  generalize (c * b) ^ d = X at h1 hc ⊢
  generalize a * X * a = Z at h1 hc ⊢
  have h2 := eq_inv_of_mul_eq_one_left h1
  rw [inv_inv, ← eq_inv_mul_iff_mul_eq] at h2
  have h3 := congrArg (·⁻¹) h2
  simp only [mul_inv_rev, inv_inv, zpow_neg] at h3 ⊢
  rw [mul_assoc, h3, (hc.inv_right).eq]

/-- Two elements that force `X = 1`. -/
lemma bad1 (hfree : ∀ i : ℤ, a * (c * b) ^ i * a ∈ Subgroup.zpowers (c * b) → (c * b) ^ i = 1)
    (h : (c * b) ^ d = (a * (c * b) ^ d * a) ^ 2) : (c * b) ^ d = 1 := by
  have h1 := hfree (2 * d) (by
    rw [show a * (c * b) ^ (2 * d : ℤ) * a = (a * (c * b) ^ d * a) ^ 2 by
      rw [mul_comm, zpow_mul, zpow_natCast, zpow_two, pow_two]
      simp only [mul_assoc]; rw [← mul_assoc a a, C.a2, one_mul], ← h]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  have h2 : (a * (c * b) ^ d * a) ^ 2 = a * (c * b) ^ (2 * d : ℤ) * a := by
    rw [mul_comm, zpow_mul, zpow_natCast, zpow_two, pow_two]
    simp only [mul_assoc]; rw [← mul_assoc a a, C.a2, one_mul]
  rw [h, h2, h1, mul_one, C.a2]

omit C in
lemma bad2 (hfree : ∀ i : ℤ, a * (c * b) ^ i * a ∈ Subgroup.zpowers (c * b) → (c * b) ^ i = 1)
    (h : (a * (c * b) ^ d * a)⁻¹ = (c * b) ^ d) : (c * b) ^ d = 1 := by
  have := hfree d (by
    rw [zpow_natCast, ← inv_inv (a * (c * b) ^ d * a), h]
    exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))
  rwa [zpow_natCast] at this

/-- **Structure.** Let `X = (cb)^d ≠ 1` commute with `Z = aXa`, and let `p`, `p + d` be numbers with
`((cb)^p ba)³ = ((cb)^(p+d) ba)³ = 1` and `p - k` prime to `d`. Then `d` is even, `(cb)²` commutes with `Z`,
`((cb)^d ba)³ = 1`, and every `q` with `((cb)^q ba)³ = 1` is even. -/
theorem structure_thm (hfree : ∀ i : ℤ, a * (c * b) ^ i * a ∈ Subgroup.zpowers (c * b) → (c * b) ^ i = 1)
    (hX : (c * b) ^ d ≠ 1) {p : ℤ} (h0 : ((c * b) ^ p * (b * a)) ^ 3 = 1)
    (h1 : ((c * b) ^ (p + d) * (b * a)) ^ 3 = 1) (hg : IsCoprime (p - k) (d : ℤ)) :
    Even d ∧ Commute ((c * b) ^ 2) (a * (c * b) ^ d * a) ∧ ((c * b) ^ d * (b * a)) ^ 3 = 1 ∧ Odd k ∧
      ∀ q : ℤ, ((c * b) ^ q * (b * a)) ^ 3 = 1 → Even q := by
  have e1 := C.diff h0 h1
  have hc := C.com
  have n1 := mt (C.bad1 hfree) hX
  have n2 := mt (bad2 (a := a) (b := b) (c := c) (d := d) hfree) hX
  have k1 := C.conj1
  have k2 := C.conj2
  have k3 : ∀ g : G, g ^ 3 = 1 → ((c * b) ^ d * g) ^ 3 = (c * b) ^ d * (g * (c * b) ^ d * g⁻¹) * (g⁻¹ * (c * b) ^ d * g) :=
    fun g hg => C.cube hg
  have cX : ∀ i : ℤ, Commute ((c * b) ^ i) ((c * b) ^ d) := fun i => by
    rw [← zpow_natCast]; exact Commute.zpow_zpow_self _ _ _
  have pX : ((c * b) ^ d) = (c * b) ^ (d : ℤ) := (zpow_natCast _ _).symm
  generalize hZ' : a * (c * b) ^ d * a = Z at *
  generalize hs : c * b = s at *
  -- conjugation by `s^i`
  let F : ℤ → G → G := fun i w => s ^ i * w * s ^ (-i)
  have Fd : ∀ i w, F i w = s ^ i * w * s ^ (-i) := fun _ _ => rfl
  have tr : ∀ (i : ℤ) (w : G), F i w = w ↔ Commute (s ^ i) w := fun i w => by
    rw [Fd, zpow_neg, mul_inv_eq_iff_eq_mul]; rfl
  have Fa : ∀ i j w, F (i + j) w = F i (F j w) := fun i j w => by
    simp only [F]; rw [neg_add_rev, zpow_add, zpow_add]; simp only [mul_assoc]
  have Fi : ∀ i w, F i w⁻¹ = (F i w)⁻¹ := fun i w => by
    simp only [F]; rw [mul_inv_rev, mul_inv_rev, zpow_neg, inv_inv, mul_assoc]
  have Fm : ∀ i w w', F i (w * w') = F i w * F i w' := fun i w w' => by
    simp only [F]; rw [zpow_neg]; group
  have FX : ∀ i, F i (s ^ d) = s ^ d := fun i => (tr i _).2 (cX i)
  have e2 : F (p - k) Z = s ^ d * Z⁻¹ := e1
  have cf : Commute (s ^ (2 * (p - k))) Z := by
    rw [← tr, two_mul, Fa, e2, Fm, Fi, e2, FX, mul_inv_rev, inv_inv, ← mul_assoc, hc.eq, mul_inv_cancel_right]
  have cd : Commute (s ^ (d : ℤ)) Z := by rw [← pX]; exact hc
  have cc : ∀ {i j : ℤ}, Commute (s ^ i) Z → Commute (s ^ j) Z → ∀ u v : ℤ, Commute (s ^ (i * u + j * v)) Z :=
    fun hi hj u v => by rw [zpow_add, zpow_mul, zpow_mul]; exact (hi.zpow_left u).mul_left (hj.zpow_left v)
  have c2 : Commute (s ^ (2 : ℤ)) Z := by
    obtain ⟨u, v, h⟩ := hg
    have := cc cf cd u (2 * v)
    rwa [show 2 * (p - k) * u + d * (2 * v) = 2 * (u * (p - k) + v * d) by ring, h, mul_one] at this
  have c0 : ∀ {j : ℤ}, Even j → Commute (s ^ j) Z := fun {j} hj => by
    obtain ⟨l, rfl⟩ := hj
    have := c2.zpow_left l
    rwa [← zpow_mul, two_mul] at this
  have ne : ¬ Commute (s ^ (p - k)) Z := fun h => by
    rw [← tr, e2, mul_inv_eq_iff_eq_mul, ← pow_two] at h
    exact n1 h
  have dd : Even d := by
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    obtain ⟨l, hl⟩ := h
    have h1 := cc cd c2 (p - k) (-l * (p - k))
    rw [show (d : ℤ) * (p - k) + 2 * (-l * (p - k)) = p - k by rw [hl]; push_cast; ring] at h1
    exact ne h1
  have oe : Odd (p - k) := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    exact ne (c0 h)
  have od : ∀ {j : ℤ}, Odd j → F j Z = s ^ d * Z⁻¹ := fun {j} hj => by
    have h1 := (tr _ _).2 (c0 (hj.sub_odd oe))
    have h2 := Fa (p - k) (j - (p - k)) Z
    rwa [h1, e2, add_sub_cancel] at h2
  have pu : ∀ q : ℤ, (s ^ q * (b * a)) ^ 3 = 1 → Odd (q - k) := fun q hq => by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    have h1 := k1 q
    have h2 := k2 q
    have h3 : s ^ (q - k) * Z⁻¹ * s ^ (-(q - k)) = Z⁻¹ := (tr _ _).2 (c0 h).inv_right
    rw [h3] at h1
    generalize s ^ q * (b * a) = g at hq h1 h2
    refine n2 ?_
    have h4 : g⁻¹ = g * g := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← pow_succ]; exact hq)
    have h5 : g * (g * (s ^ d) * g⁻¹) * g⁻¹ = Z⁻¹ := by
      rw [← h2, h4]; nth_rewrite 3 [← inv_inv g]; rw [h4]; simp only [mul_inv_rev, mul_assoc]
      simp
    rw [h1] at h5
    calc Z⁻¹ = g * Z⁻¹ * g⁻¹ := h5.symm
      _ = g * (g⁻¹ * s ^ d * g) * g⁻¹ := by rw [h2]
      _ = s ^ d := by group
  have ok : Odd k := by
    have := pu 0 (by
      rw [zpow_zero, one_mul]
      have h := C.braid
      have : (b * a) ^ 3 = b * (a * b * a) * b * a := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [this, h]; simp only [← mul_assoc]
      rw [C.b2, one_mul, mul_assoc a b b, C.b2, mul_one, C.a2])
    have := this.neg; rwa [zero_sub, neg_neg] at this
  have pe : ∀ q : ℤ, (s ^ q * (b * a)) ^ 3 = 1 → Even q := fun q hq => by
    have := (pu q hq).add_odd ok
    rwa [sub_add_cancel] at this
  have b3 : (b * a) ^ 3 = 1 := by
    have h := C.braid
    have : (b * a) ^ 3 = b * (a * b * a) * b * a := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, h]; simp only [← mul_assoc]
    rw [C.b2, one_mul, mul_assoc a b b, C.b2, mul_one, C.a2]
  refine ⟨dd, by exact_mod_cast c2, ?_, ok, pe⟩
  have h1 := k1 0
  have h2 := k2 0
  rw [zpow_zero, one_mul] at h1 h2
  rw [k3 _ b3, h1, h2]
  have h3 : F (0 - k) Z⁻¹ = (s ^ d * Z⁻¹)⁻¹ := by rw [Fi, od (by rw [zero_sub]; exact ok.neg)]
  rw [show s ^ (0 - k) * Z⁻¹ * s ^ (-(0 - k)) = F (0 - k) Z⁻¹ from rfl, h3, mul_inv_rev, inv_inv, ← mul_assoc, hc.eq,
    mul_inv_cancel_right, mul_inv_cancel]

end Com
end ReflAbel
