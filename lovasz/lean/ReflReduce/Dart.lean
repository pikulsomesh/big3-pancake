import OverlapDense.Strong

/-! The cycles of a 2-factor that is invariant under a subgroup `K`: the elements of `K` that map a cycle to itself
form a cyclic group. -/

namespace ReflReduce

open TheoremD Classical

universe u
variable {G : Type u} [Group G] {a b c : G} {col : G → G}

/-- the third letter -/
noncomputable def oth (a b c p q : G) : G := if a ≠ p ∧ a ≠ q then a else if b ≠ p ∧ b ≠ q then b else c

lemma oth_spec (I : Invs a b c) {p q : G} (hp : p = a ∨ p = b ∨ p = c) (hq : q = a ∨ q = b ∨ q = c) (h : q ≠ p) :
    (oth a b c p q = a ∨ oth a b c p q = b ∨ oth a b c p q = c) ∧ oth a b c p q ≠ p ∧ oth a b c p q ≠ q ∧
      (∀ s, (s = a ∨ s = b ∨ s = c) → s ≠ p → s ≠ q → s = oth a b c p q) := by
  have h1 := I.ab; have h2 := I.ac; have h3 := I.bc
  have h1' := h1.symm; have h2' := h2.symm; have h3' := h3.symm
  unfold oth
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
    | exact absurd rfl h
    | (refine ⟨?_, ?_, ?_, ?_⟩
       · simp [h1, h2, h3, h1', h2', h3']
       · simp [h1, h2, h3, h1', h2', h3']
       · simp [h1, h2, h3, h1', h2', h3']
       · rintro s (rfl | rfl | rfl) <;> simp [h1, h2, h3, h1', h2', h3'])

/-- an element with a letter that the 2-factor uses there -/
def Dt (a b c : G) (col : G → G) : Type u := {d : G × G // (d.2 = a ∨ d.2 = b ∨ d.2 = c) ∧ d.2 ≠ col d.1}

section
variable (I : Invs a b c) (hc : Valid a b c col)
include I hc

lemma col_ne {x u : G} (hu : u = a ∨ u = b ∨ u = c) (h : u ≠ col x) : u ≠ col (x * u) := fun h' => by
  have := (hc (x * u)).2
  rw [← h', mul_assoc, (I.sq hu).1, mul_one] at this
  exact h this.symm

/-- One step along the cycle. -/
noncomputable def stp : Equiv.Perm (Dt a b c col) where
  toFun d := ⟨(d.1.1 * d.1.2, oth a b c (col (d.1.1 * d.1.2)) d.1.2), by
    have h := oth_spec I (hc (d.1.1 * d.1.2)).1 d.2.1 (col_ne I hc d.2.1 d.2.2)
    exact ⟨h.1, h.2.1⟩⟩
  invFun d := ⟨(d.1.1 * oth a b c (col d.1.1) d.1.2, oth a b c (col d.1.1) d.1.2), by
    have h := oth_spec I (hc d.1.1).1 d.2.1 d.2.2
    exact ⟨h.1, col_ne I hc h.1 h.2.1⟩⟩
  left_inv := by
    rintro ⟨⟨x, u⟩, hu, hu'⟩
    have h := oth_spec I (hc (x * u)).1 hu (col_ne I hc hu hu')
    have h' := oth_spec I (hc (x * u)).1 h.1 h.2.1
    have e : oth a b c (col (x * u)) (oth a b c (col (x * u)) u) = u :=
      (h'.2.2.2 u hu (col_ne I hc hu hu') h.2.2.1.symm).symm
    refine Subtype.ext (Prod.ext ?_ e)
    change x * u * oth a b c (col (x * u)) (oth a b c (col (x * u)) u) = x
    rw [e, mul_assoc, (I.sq hu).1, mul_one]
  right_inv := by
    rintro ⟨⟨x, u⟩, hu, hu'⟩
    have h := oth_spec I (hc x).1 hu hu'
    have h' := oth_spec I (hc x).1 h.1 h.2.1
    have e0 : x * oth a b c (col x) u * oth a b c (col x) u = x := by rw [mul_assoc, (I.sq h.1).1, mul_one]
    have e : oth a b c (col x) (oth a b c (col x) u) = u := (h'.2.2.2 u hu hu' h.2.2.1.symm).symm
    refine Subtype.ext (Prod.ext e0 ?_)
    change oth a b c (col (x * oth a b c (col x) u * oth a b c (col x) u)) (oth a b c (col x) u) = u
    rw [e0, e]

/-- the same edge from the other end -/
def rvs (d : Dt a b c col) : Dt a b c col := ⟨(d.1.1 * d.1.2, d.1.2), d.2.1, col_ne I hc d.2.1 d.2.2⟩

lemma rvs_stp (d : Dt a b c col) : rvs I hc (stp I hc d) = (stp I hc)⁻¹ (rvs I hc d) := rfl

lemma rvs_zpow (j : ℤ) (d : Dt a b c col) : rvs I hc ((stp I hc ^ j) d) = (stp I hc ^ (-j)) (rvs I hc d) := by
  have h1 : ∀ (n : ℕ) d, rvs I hc ((stp I hc ^ n) d) = (stp I hc ^ (-(n : ℤ))) (rvs I hc d) := by
    intro n
    induction n with
    | zero => intro d; simp
    | succ n ih =>
      intro d
      rw [pow_succ, Equiv.Perm.mul_apply, ih, rvs_stp, ← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]
      congr 2; push_cast; ring
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [zpow_natCast]; exact h1 n d
  · have := h1 n ((stp I hc ^ (-(n : ℤ))) d)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at this
    rw [this, ← Equiv.Perm.mul_apply, ← zpow_add]; simp

/-- All elements of the cycle are reached by steps. -/
lemma orb {x y : G} (h : (fac a b c col).Reachable x y) (d : Dt a b c col) (hd : d.1.1 = x) :
    ∃ j : ℤ, ((stp I hc ^ j) d).1.1 = y := by
  obtain ⟨w⟩ := h
  have key : ∀ {y z : G}, (fac a b c col).Walk y z → (∃ j : ℤ, ((stp I hc ^ j) d).1.1 = y) →
      ∃ j : ℤ, ((stp I hc ^ j) d).1.1 = z := by
    intro y z w
    induction w with
    | nil => exact id
    | @cons y y' z hadj _ ih =>
      rintro ⟨j, hj⟩
      refine ih ?_
      obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
      obtain ⟨d', hd'⟩ : ∃ d', d' = (stp I hc ^ j) d := ⟨_, rfl⟩
      rw [← hd'] at hj
      subst hj
      by_cases hsu : s = d'.1.2
      · refine ⟨1 + j, ?_⟩
        rw [zpow_add, Equiv.Perm.mul_apply, ← hd', zpow_one, hsu]; rfl
      · refine ⟨-1 + j, ?_⟩
        rw [zpow_add, Equiv.Perm.mul_apply, ← hd', zpow_neg_one]
        rw [(oth_spec I (hc d'.1.1).1 d'.2.1 d'.2.2).2.2.2 s hs h3 hsu]; rfl
  exact key w ⟨0, by simpa using hd⟩

variable {K : Subgroup G} (hK : ∀ n ∈ K, ∀ x, col (n * x) = col x)
  (hfr : ∀ n ∈ K, ∀ x u, (u = a ∨ u = b ∨ u = c) → n * x * u ≠ x)
include hK

/-- multiplication by an element of `K` -/
def lft (n : K) (d : Dt a b c col) : Dt a b c col :=
  ⟨(n.1 * d.1.1, d.1.2), d.2.1, by have h := d.2.2; rwa [← hK n.1 n.2] at h⟩

lemma lft_stp (n : K) (d : Dt a b c col) : lft hK n (stp I hc d) = stp I hc (lft hK n d) := by
  refine Subtype.ext (Prod.ext (mul_assoc _ _ _).symm ?_)
  change oth a b c (col (d.1.1 * d.1.2)) d.1.2 = oth a b c (col (n.1 * d.1.1 * d.1.2)) d.1.2
  rw [mul_assoc, hK n.1 n.2]

lemma lft_zpow (n : K) (j : ℤ) (d : Dt a b c col) :
    lft hK n ((stp I hc ^ j) d) = (stp I hc ^ j) (lft hK n d) := by
  have h1 : ∀ (m : ℕ) d, lft hK n ((stp I hc ^ m) d) = (stp I hc ^ m) (lft hK n d) := by
    intro m
    induction m with
    | zero => intro d; simp
    | succ m ih => intro d; rw [pow_succ, Equiv.Perm.mul_apply, ih, lft_stp, ← Equiv.Perm.mul_apply]
  obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
  · rw [zpow_natCast]; exact h1 m d
  · have := h1 m ((stp I hc ^ (-(m : ℤ))) d)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at this
    rw [this, ← Equiv.Perm.mul_apply, ← zpow_add]; simp

include hfr

/-- The elements of `K` that map the cycle of `x` to itself are powers of one of them. -/
theorem cyc (x : G) : ∃ n₀ ∈ K, ∀ n ∈ K, (fac a b c col).Reachable x (n * x) → n ∈ Subgroup.zpowers n₀ := by
  obtain ⟨d, hd⟩ : ∃ d : Dt a b c col, d.1.1 = x := by
    by_cases h : a = col x
    · exact ⟨⟨(x, b), by simp, fun h' => I.ab (h.trans h'.symm)⟩, rfl⟩
    · exact ⟨⟨(x, a), by simp, h⟩, rfl⟩
  have lmul : ∀ (n n' : K) (d : Dt a b c col), lft hK (n * n') d = lft hK n (lft hK n' d) := fun n n' d =>
    Subtype.ext (Prod.ext (by change n.1 * n'.1 * _ = n.1 * (n'.1 * _); rw [mul_assoc]) rfl)
  have lone : ∀ d : Dt a b c col, lft hK 1 d = d := fun d =>
    Subtype.ext (Prod.ext (by change (1 : G) * _ = _; rw [one_mul]) rfl)
  let J : AddSubgroup ℤ :=
    { carrier := {j | ∃ n : K, (stp I hc ^ j) d = lft hK n d}
      zero_mem' := ⟨1, by rw [lone]; simp⟩
      add_mem' := by
        rintro i j ⟨n, hn⟩ ⟨n', hn'⟩
        exact ⟨n' * n, by rw [zpow_add, Equiv.Perm.mul_apply, hn', ← lft_zpow, hn, lmul]⟩
      neg_mem' := by
        rintro j ⟨n, hn⟩
        refine ⟨n⁻¹, ?_⟩
        have h1 := congrArg (stp I hc ^ (-j)) hn
        rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply, ← lft_zpow] at h1
        conv_rhs => rw [h1]
        rw [← lmul, inv_mul_cancel, lone] }
  obtain ⟨m, hm⟩ : ∃ m : ℤ, J = AddSubgroup.zmultiples m := by
    obtain ⟨e, he⟩ := (AddSubgroup.isAddCyclic J).exists_zsmul_surjective
    exact ⟨e, AddSubgroup.ext fun x => ⟨fun hx => by
      obtain ⟨n, hn⟩ := he ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩, fun hx => by
      obtain ⟨n, rfl⟩ := hx
      exact J.zsmul_mem e.2 n⟩⟩
  obtain ⟨n₀, h0⟩ : m ∈ J := by rw [hm]; exact AddSubgroup.mem_zmultiples m
  have hpow : ∀ q : ℤ, (stp I hc ^ (m * q)) d = lft hK (n₀ ^ q) d := by
    have h1 : ∀ q : ℕ, (stp I hc ^ (m * q)) d = lft hK (n₀ ^ q) d := by
      intro q
      induction q with
      | zero => simp [lone]
      | succ q ih =>
        rw [Nat.cast_succ, mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, h0, ← lft_zpow, ih, ← lmul, pow_succ']
    intro q
    obtain ⟨n, rfl | rfl⟩ := q.eq_nat_or_neg
    · rw [zpow_natCast]; exact h1 n
    · have h2 := congrArg (stp I hc ^ (m * (-(n : ℤ)))) (h1 n)
      rw [← Equiv.Perm.mul_apply, ← zpow_add, show m * (-(n : ℤ)) + m * n = 0 by ring, zpow_zero, Equiv.Perm.one_apply,
        ← lft_zpow] at h2
      conv_rhs => rw [h2]
      rw [← lmul, zpow_neg, zpow_natCast, inv_mul_cancel, lone]
  refine ⟨n₀.1, n₀.2, fun n hn hr => ?_⟩
  obtain ⟨j, hj⟩ := orb I hc hr d hd
  by_cases hu : ((stp I hc ^ j) d).1.2 = d.1.2
  · have hjJ : j ∈ J := ⟨⟨n, hn⟩, Subtype.ext (Prod.ext (by rw [hj]; change _ = n * d.1.1; rw [hd]) hu)⟩
    have hjJ' := hjJ
    rw [hm, Int.mem_zmultiples_iff] at hjJ'
    obtain ⟨q, rfl⟩ := hjJ'
    have h1 := hpow q
    have h2 := congrArg (fun d : Dt a b c col => d.1.1) h1
    beta_reduce at h2
    rw [hj] at h2
    have h3 : n * x = (n₀ ^ q : K).1 * d.1.1 := h2
    rw [hd] at h3
    rw [mul_right_cancel h3]
    exact ⟨q, by simp⟩
  -- the cycle would be reversed
  exfalso
  set N : K := ⟨n, hn⟩ with hN
  have e1 : (stp I hc ^ j) d = lft hK N (rvs I hc ((stp I hc)⁻¹ d)) := by
    have hc0 : col (n * x) = col x := hK n hn x
    have h3 := ((stp I hc ^ j) d).2
    rw [hj, hc0] at h3
    have h4 := (oth_spec I (hc x).1 d.2.1 (by have := d.2.2; rwa [hd] at this)).2.2.2 _ h3.1 h3.2 hu
    have h5 := oth_spec I (hc x).1 d.2.1 (by have := d.2.2; rwa [hd] at this)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [hj]
      change n * x = n * (d.1.1 * oth a b c (col d.1.1) d.1.2 * oth a b c (col d.1.1) d.1.2)
      rw [mul_assoc d.1.1, hd, (I.sq h5.1).1, mul_one]
    · rw [h4]; change _ = oth a b c (col d.1.1) d.1.2; rw [hd]
  obtain ⟨d', hd'⟩ : ∃ d', d' = (stp I hc)⁻¹ d := ⟨_, rfl⟩
  have e2 : d = stp I hc d' := by rw [hd']; simp
  rw [← hd'] at e1
  have e3 : (stp I hc ^ (j + 1)) d' = lft hK N (rvs I hc d') := by
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, ← e2, e1]
  have main : ∀ l : ℤ, lft hK N (rvs I hc ((stp I hc ^ l) d')) = (stp I hc ^ (j + 1 - l)) d' := fun l => by
    rw [rvs_zpow, lft_zpow, ← e3, ← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
  rcases Int.even_or_odd' (j + 1) with ⟨l, h | h⟩
  · have h1 := main l
    rw [show j + 1 - l = l by omega] at h1
    obtain ⟨z, hz⟩ : ∃ z, z = (stp I hc ^ l) d' := ⟨_, rfl⟩
    rw [← hz] at h1
    have h2 := congrArg (fun d : Dt a b c col => d.1.1) h1
    have h3 : n * (z.1.1 * z.1.2) = z.1.1 := h2
    exact hfr n hn z.1.1 z.1.2 z.2.1 (by rw [mul_assoc]; exact h3)
  · have h1 := main l
    rw [show j + 1 - l = 1 + l by omega, zpow_add, Equiv.Perm.mul_apply, zpow_one] at h1
    obtain ⟨z, hz⟩ : ∃ z, z = (stp I hc ^ l) d' := ⟨_, rfl⟩
    rw [← hz] at h1
    have h2 := congrArg (fun d : Dt a b c col => d.1.2) h1
    have h3 : z.1.2 = oth a b c (col (z.1.1 * z.1.2)) z.1.2 := h2
    exact (oth_spec I (hc (z.1.1 * z.1.2)).1 z.2.1 (col_ne I hc z.2.1 z.2.2)).2.2.1 h3.symm

end

end ReflReduce
