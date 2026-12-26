import Order3.Algebra

/-! Theorem U: the hexagon graph as an instance of `HexMap.Zig`. The dart `g` stands for the edge
`{g, gb}` seen from `g`; the faces turn along `a` and `c`. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G]

namespace Trio
variable (T : Trio G)

/-- The next dart at the same hexagon. -/
def tau (g : G) : G := if T.χ g = 1 then g * T.b * T.a else g * T.b * T.c

/-- The next dart of the closed walk. -/
def pi (g : G) : G := if T.χ g = 1 then T.t⁻¹ * g * T.b else T.t * g * T.b

variable {T} in
lemma tau_e {g : G} (h : T.χ g = 1) : T.tau g = g * T.b * T.a := ite_eq_left h
variable {T} in
lemma tau_o {g : G} (h : T.χ g = -1) : T.tau g = g * T.b * T.c :=
  ite_eq_right (by rw [h]; decide)

lemma x_ba (g : G) : T.χ (g * T.b * T.a) = T.χ g := by simp [map_mul, T.xa, T.xb]
lemma x_bc (g : G) : T.χ (g * T.b * T.c) = T.χ g := by simp [map_mul, T.xc, T.xb]
lemma x_b (g : G) : T.χ (g * T.b) = - T.χ g := by simp [map_mul, T.xb]

lemma x_tau (g : G) : T.χ (T.tau g) = T.χ g := by
  rcases T.x1 g with h | h
  · rw [tau_e h, T.x_ba]
  · rw [tau_o h, T.x_bc]

/-- `φ g = g c` for even `g` and `g a` for odd `g`. -/
lemma tau_b_e {g : G} (h : T.χ g = 1) : T.tau (g * T.b) = g * T.c := by
  rw [tau_o (by rw [T.x_b, h])]; word T
lemma tau_b_o {g : G} (h : T.χ g = -1) : T.tau (g * T.b) = g * T.a := by
  rw [tau_e (by rw [T.x_b, h, neg_neg])]; word T

lemma x_c (g : G) : T.χ (g * T.c) = - T.χ g := by simp [map_mul, T.xc]
lemma x_a (g : G) : T.χ (g * T.a) = - T.χ g := by simp [map_mul, T.xa]

/-- The darts of the closed walk. -/
def Dset : Set G := {g | ∃ i : ℤ, g = T.t ^ i ∨ g = T.t ^ i * T.b}

lemma x_tb (i : ℤ) : T.χ (T.t ^ i * T.b) = -1 := by rw [T.x_b, T.xti]

lemma pi_e (i : ℤ) : T.pi (T.t ^ i) = T.t ^ (i - 1) * T.b := by
  rw [pi, ite_eq_left (T.xti i), zpow_sub_one, ← zpow_neg_one, ← zpow_add, add_comm, zpow_add,
    zpow_neg_one]

lemma pi_o (i : ℤ) : T.pi (T.t ^ i * T.b) = T.t ^ (i + 1) := by
  rw [pi, ite_eq_right (by rw [T.x_tb]; decide), ← mul_assoc, mul_assoc _ T.b, T.b2, mul_one,
    ← zpow_one_add, add_comm]

lemma tsub (i j : ℤ) : T.t ^ (i - j) = (T.t ^ j)⁻¹ * T.t ^ i := by
  rw [← zpow_neg, ← zpow_add]; congr 1; ring

variable [Fintype G]

open Classical in
/-- The hexagon graph with its closed walk. -/
noncomputable def zig : Zig G where
  α g := g * T.b
  τ := T.tau
  aa g := by rw [mul_assoc, T.b2, mul_one]
  ttt g := by
    have h3 := T.hab
    rcases T.x1 g with h | h
    · rw [tau_e (by rw [T.x_tau, T.x_tau, h]), tau_e (by rw [T.x_tau, h]), tau_e h]; word T
    · rw [tau_o (by rw [T.x_tau, T.x_tau, h]), tau_o (by rw [T.x_tau, h]), tau_o h]; word T
  a1 g h := by
    have := congrArg T.χ h
    rw [T.x_b] at this
    rcases T.x1 g with h | h <;> rw [h] at this <;> exact absurd this (by decide)
  t1 g h := by
    rcases T.x1 g with h' | h'
    · rw [tau_e h', mul_assoc, mul_eq_left, mul_eq_one_iff_eq_inv, T.ai] at h; exact T.nab h.symm
    · rw [tau_o h', mul_assoc, mul_eq_left, mul_eq_one_iff_eq_inv, T.ci] at h; exact T.nbc h
  univ := by
    intro A hne ha ht
    have hs : ∀ g ∈ A, g * T.a ∈ A ∧ g * T.c ∈ A := by
      intro g hg
      have h1 := ht _ (ha g hg)
      rcases T.x1 g with h | h
      · rw [T.tau_b_e h] at h1
        have h2 := ha _ (ht _ (ht _ hg))
        rw [tau_e (by rw [T.x_tau, h]), tau_e h] at h2
        refine ⟨?_, h1⟩
        have e : g * T.b * T.a * T.b * T.a * T.b = g * T.a := by word T
        rwa [e] at h2
      · rw [T.tau_b_o h] at h1
        have h2 := ha _ (ht _ (ht _ hg))
        rw [tau_o (by rw [T.x_tau, h]), tau_o h] at h2
        refine ⟨h1, ?_⟩
        have e : g * T.b * T.c * T.b * T.c * T.b = g * T.c := by word T
        rwa [e] at h2
    exact T.mul_closed (fun g hg => (hs g hg).1) ha (fun g hg => (hs g hg).2) hne
  trans g y := by
    have key : ∀ d : G, T.χ d = 1 → (∀ h, (Equiv.mulLeft d) (h * T.b) = (Equiv.mulLeft d) h * T.b) ∧
        ∀ h, (Equiv.mulLeft d) (T.tau h) = T.tau ((Equiv.mulLeft d) h) := by
      intro d hd
      refine ⟨fun h => (mul_assoc _ _ _).symm, fun h => ?_⟩
      simp only [Equiv.coe_mulLeft]
      have : T.χ (d * h) = T.χ h := by rw [map_mul, hd, one_mul]
      rw [tau, tau, this]
      split_ifs <;> simp only [mul_assoc]
    by_cases h : T.χ y = T.χ g
    · refine ⟨Equiv.mulLeft (y * g⁻¹), key _ ?_, Or.inl (by simp)⟩
      rw [map_mul, map_inv, h, mul_inv_cancel]
    · refine ⟨Equiv.mulLeft (y * (g * T.b)⁻¹), key _ ?_, Or.inr
        (inv_mul_cancel_right _ _)⟩
      rw [map_mul, map_inv, T.x_b]
      rcases T.x1 y with h1 | h1 <;> rcases T.x1 g with h2 | h2 <;> rw [h1, h2] at h ⊢ <;>
        first | exact absurd rfl h | decide
  f1 g h := by
    have := congrArg T.χ h
    rw [T.x_tau, T.x_b] at this
    rcases T.x1 g with h | h <;> rw [h] at this <;> exact absurd this (by decide)
  f2 g h := by
    rcases T.x1 g with h' | h'
    · rw [T.tau_b_e h', T.tau_b_o (by rw [T.x_c, h']), mul_assoc, mul_eq_left,
        mul_eq_one_iff_eq_inv, T.ai] at h
      exact T.nac h.symm
    · rw [T.tau_b_o h', T.tau_b_e (by rw [T.x_a, h', neg_neg]), mul_assoc, mul_eq_left,
        mul_eq_one_iff_eq_inv, T.ci] at h
      exact T.nac h
  D := Finset.univ.filter (· ∈ T.Dset)
  π := T.pi
  base := 1
  base_mem := by simpa using ⟨0, Or.inl (by simp)⟩
  Da := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    obtain ⟨i, rfl | rfl⟩ := hd
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl (by rw [mul_assoc, T.b2, mul_one])⟩
  Dp := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    obtain ⟨i, rfl | rfl⟩ := hd
    · exact ⟨i - 1, Or.inr (T.pi_e i)⟩
    · exact ⟨i + 1, Or.inl (T.pi_o i)⟩
  Dpa := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨i, rfl | rfl⟩ := hd
    · rw [T.tau_b_e (T.xti i), T.pi_e, T.tau_b_o (T.x_tb _), zpow_sub_one, T.ti]; word T
    · rw [T.tau_b_o (T.x_tb i), T.pi_o, T.tau_b_e (T.xti _), zpow_add_one, t]; word T
  conn := by
    intro A h0 ha hp d hd
    have mt : ∀ i : ℤ, T.t ^ i ∈ Finset.univ.filter (· ∈ T.Dset) := fun i => by
      simpa using ⟨i, Or.inl rfl⟩
    have mb : ∀ i : ℤ, T.t ^ i * T.b ∈ Finset.univ.filter (· ∈ T.Dset) := fun i => by
      simpa using ⟨i, Or.inr rfl⟩
    have h1 : ∀ i : ℤ, T.t ^ i ∈ A := by
      intro i
      induction i using Int.induction_on with
      | zero => simpa using h0
      | succ i ih =>
        have := (hp _ (mb i)).1 (ha _ (mt i) ih)
        rwa [T.pi_o] at this
      | pred i ih =>
        have := (hp _ (mt _)).1 ih
        rw [T.pi_e] at this
        have := ha _ (mb _) this
        rwa [mul_assoc, T.b2, mul_one] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨i, rfl | rfl⟩ := hd
    exacts [h1 i, ha _ (mt i) (h1 i)]
  disj1 := by
    intro d e hd he h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd he
    have hx := congrArg T.χ h
    obtain ⟨i, rfl | rfl⟩ := hd <;> obtain ⟨j, rfl | rfl⟩ := he
    · rw [T.x_tau, T.x_tb, T.xti] at hx; exact absurd hx (by decide)
    · rw [T.tau_b_o (T.x_tb j)] at h
      exact T.ne_ba (i - j) (by rw [T.tsub, h]; group)
    · rw [T.tau_b_e (T.xti j)] at h
      apply T.ne_cb (-j + i)
      rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.b), mul_assoc, h]; word T
    · rw [T.x_tb, T.x_tau, T.x_b, T.x_tb] at hx; exact absurd hx (by decide)
  disj2 := by
    intro d e hd he h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd he
    have hx := congrArg T.χ h
    rw [T.x_tau, T.x_b, T.x_tau, T.x_b, neg_neg] at hx
    obtain ⟨i, rfl | rfl⟩ := hd <;> obtain ⟨j, rfl | rfl⟩ := he
    · rw [T.tau_b_e (T.xti j), T.tau_b_o (by rw [T.x_c, T.xti])] at h
      exact T.ne_ca (i - j) (by rw [T.tsub, h]; group)
    · rw [T.xti, T.x_tb] at hx; exact absurd hx (by decide)
    · rw [T.xti, T.x_tb] at hx; exact absurd hx (by decide)
    · rw [T.tau_b_o (T.x_tb j), T.tau_b_e (by rw [T.x_a, T.x_tb, neg_neg])] at h
      apply T.ne_bacb (-j + i)
      rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.b), mul_assoc, h]; word T
  site := by
    rintro d hd ⟨e, he, h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd he
    obtain ⟨i, rfl | rfl⟩ := hd
    · have e1 : T.tau (T.tau (T.t ^ i)) * T.b = T.t ^ i * T.a := by
        rw [tau_e (by rw [T.x_tau, T.xti]), tau_e (T.xti i)]; word T
      rw [e1] at h
      have hx : T.χ (T.t ^ i * T.a) = -1 := by rw [T.x_a, T.xti]
      obtain ⟨j, rfl | rfl⟩ := he
      · rcases h with h | h | h
        · rw [h, T.xti] at hx; exact absurd hx (by decide)
        · rw [T.tau_b_e (T.xti j)] at h
          apply T.ne_ca (-j + i)
          rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.a), mul_assoc, h]; word T
        · rw [h, T.x_tau, T.x_b, T.x_tau, T.x_b, T.xti] at hx; exact absurd hx (by decide)
      · rcases h with h | h | h
        · apply T.ne_ba (-j + i)
          rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.a), mul_assoc, h]; word T
        · rw [h, T.x_tau, T.x_b, T.x_tb] at hx; exact absurd hx (by decide)
        · rw [T.tau_b_o (T.x_tb j), T.tau_b_e (by rw [T.x_a, T.x_tb, neg_neg])] at h
          apply T.ne_acab (-(-j + i))
          have : T.t ^ (-j + i) = T.b * T.a * T.c * T.a := by
            rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.a), mul_assoc, h]; word T
          rw [zpow_neg, this]; word T
    · have e1 : T.tau (T.tau (T.t ^ i * T.b)) * T.b = T.t ^ i * T.b * T.c := by
        rw [tau_o (by rw [T.x_tau, T.x_tb]), tau_o (T.x_tb i)]; word T
      rw [e1] at h
      have hx : T.χ (T.t ^ i * T.b * T.c) = 1 := by rw [T.x_bc, T.xti]
      obtain ⟨j, rfl | rfl⟩ := he
      · rcases h with h | h | h
        · apply T.ne_cb (-j + i)
          rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.b * T.c), mul_assoc,
            ← mul_assoc _ T.b, h]
          word T
        · rw [h, T.x_tau, T.x_b, T.xti] at hx; exact absurd hx (by decide)
        · rw [T.tau_b_e (T.xti j), T.tau_b_o (by rw [T.x_c, T.xti])] at h
          apply T.ne_bcac (-(-j + i))
          have : T.t ^ (-j + i) = T.c * T.a * T.c * T.b := by
            rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.b * T.c), mul_assoc,
              ← mul_assoc _ T.b, h]
            word T
          rw [zpow_neg, this]; word T
      · rcases h with h | h | h
        · rw [h, T.x_tb] at hx; exact absurd hx (by decide)
        · rw [T.tau_b_o (T.x_tb j)] at h
          apply T.ne_bacb (-j + i)
          rw [zpow_add, zpow_neg, ← mul_right_cancel_iff (a := T.b * T.c), mul_assoc,
            ← mul_assoc _ T.b, h]
          word T
        · rw [h, T.x_tau, T.x_b, T.x_tau, T.x_b, T.x_tb] at hx; exact absurd hx (by decide)

end Trio
end Order3
