import OrderFive.Place
import OrderFive.Index
import OrderFive.Paths

/-! Relations proved by large tables, and the words of `Place.lean` that are left over (section 9a of
`lovasz/order5/ORDER5.md`): the definitions for the certificates and the group theory. -/

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase

/-- The word `w` leads back to the first row, in the table for the relations `R`; with `Q = [[1], [2]]` the rows are
cosets of `⟨b, c⟩`. -/
noncomputable def Facts.thm (A : Facts) (R Q : List (List ℕ)) (w : List ℕ) (n S : ℕ) : Bool :=
  Facts.all A.defOk A.nd 0 && (Facts.all (A.stepsOk (base 5 5 ++ R) Q) ((A.nf - A.nd + 31) / 32) 0 && A.wordOk w n S)

section
variable {G : Type u} [Group G] {a b c : G} (O : Ok a b c 5 5)
include O

omit O in
lemma thm_ok {A : Facts} {R Q : List (List ℕ)} {w : List ℕ} {n S : ℕ} (h : A.thm R Q w n S = true) :
    A.Ok (base 5 5 ++ R) Q ∧ A.wordOk w n S = true := by
  rw [Facts.thm, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨⟨fun i hi => Facts.all_spec h.1 i (Nat.zero_le _) (by omega), fun i hi => Facts.all_spec h.2.1 i (Nat.zero_le _) (by omega)⟩, h.2.2⟩

lemma big_elem {A : Facts} {R : List (List ℕ)} {w : List ℕ} {n S : ℕ} (h : A.thm R [] w n S = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) : ev a b c w = 1 := by
  obtain ⟨h1, h2⟩ := thm_ok h
  have := h1.word O.I.a2 O.I.b2 O.I.c2 (fun v hv => (List.mem_append.1 hv).elim O.base (hR v)) (1 : G) (by simp) h2
  simpa [ac] using this

lemma big_coset {A : Facts} {R : List (List ℕ)} {w : List ℕ} {n S : ℕ} (h : A.thm R [[1], [2]] w n S = true)
    (hR : ∀ v ∈ R, ev a b c v = 1) : ev a b c w ∈ Subgroup.closure {b, c} := by
  obtain ⟨h1, h2⟩ := thm_ok h
  have mb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have mc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have := h1.word O.I.a2 O.I.b2 O.I.c2 (fun v hv => (List.mem_append.1 hv).elim O.base (hR v))
    (((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G))) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only [ev_cons, ev_nil, mul_one, let1, let2, ac, MulAction.Quotient.smul_mk, smul_eq_mul]
      · exact QuotientGroup.eq.2 (by simpa using mb)
      · exact QuotientGroup.eq.2 (by simpa using mc)) h2
  simp only [ac, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
  simpa using QuotientGroup.eq.1 this

/-- excluded by a table of cosets: `a y a ∈ ⟨b, c⟩` -/
lemma big_false {A : Facts} {R : List (List ℕ)} {y n S : ℕ} (hy : (!Nat.beq y 0 && Nat.blt y 10) = true)
    (h : A.thm R [[1], [2]] (0 :: (dw y ++ [0])) n S = true) (hR : ∀ v ∈ R, ev a b c v = 1) : False := by
  have h1 := big_coset O h hR
  rw [Bool.and_eq_true] at hy
  refine free' O (x := y) (Nat.ne_of_beq_eq_false (by simpa using hy.1)) (Nat.le_of_ble_eq_true hy.2) ?_
  simpa [ev_cons, ev_append, mul_assoc] using h1
end

/-! ### The words -/

def commW (u v : List ℕ) : List ℕ := u ++ (v ++ (u.reverse ++ v.reverse))
/-- the relation `p tᵏ = 1` or `p t⁻ᵏ = 1` for the word number `r` -/
def powW (r : ℕ) (neg : Bool) (k : ℕ) : List (List ℕ) := [places.getD r [] ++ tpow neg k]
def x0 : List ℕ := [1, 2, 0, 2, 1, 2, 0, 2, 1]
def gW (r : ℕ) : List ℕ := bif Nat.beq r 12 then [1, 2, 1, 2, 0] else [0, 2, 1, 2, 1]
def tw : List ℕ := [0, 1, 0, 2]
def conW (v y y' : List ℕ) : List ℕ := commW (v ++ (y ++ (v.reverse ++ y'))) tw
def six (v : List ℕ) : List (List ℕ) := [conW v (x0 ++ [2]) [], conW v [2] [2], conW v [0, 1, 0] [0, 1, 0]]
def sW (r : ℕ) : List ℕ := places.getD r [] ++ [2, 0, 1, 0]
def zW (r : ℕ) : List ℕ := sW r ++ sW r
/-- `x t x⁻¹ t` and `g p g⁻¹ t` -/
def xtW : List ℕ := x0 ++ (tw ++ (x0.reverse ++ tw))
def gpW (r : ℕ) : List ℕ := gW r ++ (places.getD r [] ++ ((gW r).reverse ++ tw))
def rel1 (r : ℕ) : List (List ℕ) :=
  invRel (places.getD r []) ++ (six (gW r) ++ (bif Nat.beq r 12 then six (gW r).reverse else []))
def rel2 (r : ℕ) : List (List ℕ) := rel1 r ++ [commW (zW r) (gW r), commW (zW r) x0]
def rel3 (r : ℕ) : List (List ℕ) := invRel (places.getD r []) ++ [zW r, commW (sW r) (gW r), commW (sW r) x0]

/-! ### Group theory -/

section
variable {G : Type u} [Group G] {a b c : G}

/-- `v` conjugates `t` to `tʲ` -/
def Act (t v : G) (j : ℤ) : Prop := v * t * v⁻¹ = t ^ j

namespace Act
variable {t v w : G} {i j : ℤ}
lemma pow (h : Act t v j) (n : ℤ) : v * t ^ n * v⁻¹ = t ^ (j * n) := by
  rw [← conj_zpow, show v * t * v⁻¹ = t ^ j from h, zpow_mul]
lemma mul (h : Act t v j) (h' : Act t w i) : Act t (v * w) (j * i) := by
  have := h.pow i
  rw [← show w * t * w⁻¹ = t ^ i from h'] at this
  rw [Act, ← this, mul_inv_rev]; simp only [mul_assoc]
lemma id (h : Act t v j) (h' : Act t v⁻¹ i) : t ^ (j * i) = t := by
  have := h.mul h'
  rw [mul_inv_cancel] at this
  rw [← show 1 * t * 1⁻¹ = t ^ (j * i) from this]; simp
lemma comm (h : Act t v j) (hj : t ^ j = t) : v * t * v⁻¹ * t⁻¹ = 1 := by
  rw [show v * t * v⁻¹ = t ^ j from h, hj, mul_inv_cancel]
/-- `v y v⁻¹ y'` commutes with `t` -/
lemma con {y y' : G} {ε : ℤ} (hε : ε * ε = 1) (h : Act t v j) (h' : Act t v⁻¹ i) (hy : Act t y ε) (hy' : Act t y' ε) :
    (v * (y * (v⁻¹ * y'))) * t * (v * (y * (v⁻¹ * y')))⁻¹ * t⁻¹ = 1 := by
  refine comm (h.mul (hy.mul (h'.mul hy'))) ?_
  rw [show j * (ε * (i * ε)) = j * i * (ε * ε) by ring, hε, mul_one, h.id h']
/-- the powers of `t` with square 1 commute with `v` -/
lemma invol (h : Act t v j) {n : ℤ} (hn : t ^ n * t ^ n = 1) : t ^ n * v * (t ^ n)⁻¹ * v⁻¹ = 1 := by
  have h1 : v * t ^ n * v⁻¹ = t ^ n := by
    have h2 : (t ^ n) ^ (2 : ℤ) = 1 := by rw [zpow_ofNat, pow_two, hn]
    have h3 := h.pow n
    rw [mul_comm, zpow_mul] at h3
    rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at h3
      have h4 : t ^ n = 1 := by simpa using h3
      rw [h4]; simp
    · rw [h3, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  calc t ^ n * v * (t ^ n)⁻¹ * v⁻¹ = t ^ n * (v * t ^ n * v⁻¹)⁻¹ := by group
    _ = 1 := by rw [h1, mul_inv_cancel]
/-- If `g p g⁻¹ = t⁻¹` for a power `p` of `t`, then `g` and `g⁻¹` act on the powers of `t`. -/
lemma of_pow [Finite G] {g : G} {n : ℤ} (h : g * t ^ n * g⁻¹ = t⁻¹) : (∃ j, Act t g j) ∧ ∃ i, Act t g⁻¹ i := by
  have h1 : Act t g⁻¹ (-n) := by
    rw [Act, inv_inv, zpow_neg]
    have : g⁻¹ * t⁻¹ * g = t ^ n := by rw [← h]; group
    rw [← this]; group
  refine ⟨?_, -n, h1⟩
  have h2 : ∀ k : ℕ, ∃ j, Act t (g⁻¹ ^ k) j := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp [Act]⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, by rw [pow_succ]; exact hj.mul h1⟩
  obtain ⟨j, hj⟩ := h2 (orderOf g⁻¹ - 1)
  refine ⟨j, ?_⟩
  have h3 : g⁻¹ ^ (orderOf g⁻¹ - 1) = g := by
    have h4 := pow_orderOf_eq_one g⁻¹
    rw [← Nat.sub_add_cancel (orderOf_pos g⁻¹), pow_succ] at h4
    exact mul_inv_eq_one.1 h4
  rwa [h3] at hj
end Act

/-- **A power of `t` in `⟨b, c⟩` is 1.** -/
lemma pow_mem_D (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c) {n : ℤ}
    (h : turn a b c ^ n ∈ Subgroup.closure {b, c}) : turn a b c ^ n = 1 := by
  have I := O.I
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hbr : a * b * a = b * a * b := braid_of_pow I O.h3
  have h1 := ss_t I n
  rw [zpow_neg] at h1
  have hχ : χ (turn a b c ^ n) = 1 := by
    rw [map_zpow, show χ (turn a b c) = 1 by simp [turn, X.xa, X.xb, X.xc], one_zpow]
  generalize turn a b c ^ n = τ at *
  -- `τ` is a power of `bc`, so `b` inverts it
  have h2 : b * τ * b = τ⁻¹ := by
    obtain ⟨x, hx, rfl⟩ := D_ex O h
    have hx2 : x % 2 = 0 := by
      rw [X.dw] at hχ; exact neg_pow_even hχ
    rw [ev_dw, hx2, pow_zero, mul_one]
    have : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by rw [mul_inv_rev, ib, ic, ← mul_assoc, I.b2, one_mul]
    calc _ = b * (b * c) ^ (x / 2) * b⁻¹ := by rw [ib]
      _ = _ := by rw [← conj_pow, this, inv_pow]
  have h3 : a * τ⁻¹ * a = τ := by
    rw [hbr] at h1
    have h4 : b * (a * (b * τ * b) * a) * b = τ⁻¹ := by rw [← h1]; simp only [mul_assoc]
    rw [h2] at h4
    calc a * τ⁻¹ * a = b * (b * (a * τ⁻¹ * a) * b) * b := by
          simp only [mul_assoc, I.b2, mul_one]; rw [← mul_assoc b b, I.b2, one_mul]
      _ = b * τ⁻¹ * b := by rw [h4]
      _ = (b * τ * b)⁻¹ := by simp only [mul_inv_rev, ib, mul_assoc]
      _ = τ := by rw [h2, inv_inv]
  have := O.free τ⁻¹ (inv_mem h) (by rw [h3]; exact h)
  exact inv_eq_one.1 this
end

end OrderFive
