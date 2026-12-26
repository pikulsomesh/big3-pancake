import Order3.Cuts

/-! Theorem U: components of the hexagon graph off the closed walk, the runs of a face between two
visits to the walk, and the translations that preserve a component. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable (T : Trio G)

lemma ψ_e {g : G} (h : T.χ g = 1) : T.zig.ψ g = g * T.a := by
  apply T.zig.φ_inj
  rw [T.zig.φψ, Zig.φ, zτ, zα, T.tau_b_o (by rw [T.x_a, h])]; word T
lemma ψ_o {g : G} (h : T.χ g = -1) : T.zig.ψ g = g * T.c := by
  apply T.zig.φ_inj
  rw [T.zig.φψ, Zig.φ, zτ, zα, T.tau_b_e (by rw [T.x_c, h, neg_neg])]; word T

lemma ψ2_e {g : G} (h : T.χ g = 1) (n : ℕ) : T.zig.ψ^[2 * n] g = g * (T.a * T.c) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : T.χ (g * (T.a * T.c) ^ n) = 1 := by
      rw [map_mul, h, map_pow, map_mul, T.xa, T.xc]; simp
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, T.ψ_e hx, T.ψ_o (by rw [T.x_a, hx]), pow_succ]
    simp only [mul_assoc]

lemma ψ2_o {g : G} (h : T.χ g = -1) (n : ℕ) : T.zig.ψ^[2 * n] g = g * (T.c * T.a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : T.χ (g * (T.c * T.a) ^ n) = -1 := by
      rw [map_mul, h, map_pow, map_mul, T.xa, T.xc]; simp
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, T.ψ_o hx, T.ψ_e (by rw [T.x_c, hx, neg_neg]), pow_succ]
    simp only [mul_assoc]

/-- The length of a face divides `2l`, `l = |ac|`. -/
lemma ψ_period (g : G) : T.zig.ψ^[2 * orderOf (T.a * T.c)] g = g := by
  have h1 : (T.c * T.a) ^ orderOf (T.a * T.c) = 1 := by
    have : T.c * T.a = (T.a * T.c)⁻¹ := by word T
    rw [this, inv_pow, pow_orderOf_eq_one, inv_one]
  rcases T.x1 g with h | h
  · rw [T.ψ2_e h, pow_orderOf_eq_one, mul_one]
  · rw [T.ψ2_o h, h1, mul_one]

lemma ψi_t (i : ℤ) (n : ℕ) (g : G) : T.zig.ψ^[n] (T.t ^ i * g) = T.t ^ i * T.zig.ψ^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T.ψ_t, Function.iterate_succ_apply']

lemma x_ψi (n : ℕ) (g : G) : T.χ (T.zig.ψ^[n] g) = (-1) ^ n * T.χ g := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', T.x_ψ, ih, pow_succ]; simp

lemma x_φi (n : ℕ) (g : G) : T.χ (T.zig.φ^[n] g) = (-1) ^ n * T.χ g := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', T.x_φ, ih, pow_succ]; simp

lemma φψs (n : ℕ) (g : G) : T.zig.φ (T.zig.ψ^[n + 1] g) = T.zig.ψ^[n] g := by
  rw [Function.iterate_succ_apply', T.zig.φψ]

lemma φψi (n : ℕ) (g : G) : T.zig.φ^[n] (T.zig.ψ^[n] g) = g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, φψs, ih]

lemma φ_period (g : G) : T.zig.φ^[2 * orderOf (T.a * T.c)] g = g := by
  nth_rw 1 [← T.ψ_period g]; exact T.φψi _ _

/-- The base dart of each kind: `1` with sign `1`, `b` with sign `-1`. -/
def Base (d : G) (ε : ℤ) : Prop := (d = 1 ∧ ε = 1) ∨ (d = T.b ∧ ε = -1)

variable {T} {d : G} {ε : ℤ}

lemma Base.mem (B : T.Base d ε) : d ∈ T.zig.D := by
  rw [mem_D]
  rcases B with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [⟨0, Or.inl (by simp)⟩, ⟨0, Or.inr (by simp)⟩]

/-- Elements of the walk with the parity of `d`. -/
lemma Base.same (B : T.Base d ε) {g : G} (hg : g ∈ T.zig.D) (hx : T.χ g = T.χ d) :
    ∃ i : ℤ, g = T.t ^ i * d := by
  obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hg <;> rcases B with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨i, by simp⟩
  · rw [T.xti, T.xb] at hx; exact absurd hx (by decide)
  · rw [T.x_tb, map_one] at hx; exact absurd hx (by decide)
  · exact ⟨i, rfl⟩

lemma Base.other (B : T.Base d ε) {g : G} (hg : g ∈ T.zig.D) (hx : T.χ g = - T.χ d) :
    ∃ i : ℤ, g = T.t ^ i * (d * T.b) := by
  obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hg <;> rcases B with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [T.xti, map_one] at hx; exact absurd hx (by decide)
  · exact ⟨i, by rw [T.b2, mul_one]⟩
  · exact ⟨i, by simp⟩
  · rw [T.x_tb, T.xb] at hx; exact absurd hx (by decide)

lemma Base.flip (B : T.Base d ε) : T.Base (d * T.b) (-ε) := by
  rcases B with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨by simp, rfl⟩
  · exact Or.inl ⟨T.b2, by norm_num⟩

/-- Crossing the hexagon at a site leads to the last dart of another run. -/
lemma Base.turn (B : T.Base d ε) :
    T.zig.τ (T.zig.ψ d) = T.t ^ ε * T.zig.φ (T.zig.φ (T.zig.φ d)) := by
  have fe : ∀ {g : G}, T.χ g = 1 → T.zig.φ g = g * T.c := fun h => T.tau_b_e h
  have fo : ∀ {g : G}, T.χ g = -1 → T.zig.φ g = g * T.a := fun h => T.tau_b_o h
  rcases B with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : T.χ (1 : G) = 1 := map_one _
    have h2 : T.χ (1 * T.c) = -1 := by rw [T.x_c, h1]
    have h3 : T.χ (1 * T.c * T.a) = 1 := by rw [T.x_a, h2, neg_neg]
    rw [T.ψ_e h1, zτ, tau_o (by rw [T.x_a, h1]), fe h1, fo h2, fe h3, zpow_one, t]; word T
  · have h1 := T.xb
    have h2 : T.χ (T.b * T.a) = 1 := by rw [T.x_a, h1, neg_neg]
    have h3 : T.χ (T.b * T.a * T.c) = -1 := by rw [T.x_c, h2]
    rw [T.ψ_o h1, zτ, tau_e (by rw [T.x_c, h1, neg_neg]), fo h1, fe h2, fo h3, zpow_neg_one, T.ti]
    word T

/-- `r` is the first return of the face through `d` to the walk. -/
structure Ret (T : Trio G) (d : G) (r : ℕ) : Prop where
  pos : 0 < r
  mem : T.zig.ψ^[r] d ∈ T.zig.D
  min : ∀ i, 0 < i → i < r → T.zig.ψ^[i] d ∉ T.zig.D

lemma Base.exists_ret (B : T.Base d ε) : ∃ r, Ret T d r := by
  classical
  have hex : ∃ r, 0 < r ∧ T.zig.ψ^[r] d ∈ T.zig.D :=
    ⟨2 * orderOf (T.a * T.c), by have := orderOf_pos (T.a * T.c); omega, by
      rw [T.ψ_period]; exact B.mem⟩
  obtain ⟨h0, hD⟩ := Nat.find_spec hex
  exact ⟨_, h0, hD, fun i h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩

variable {r : ℕ}

/-- Between two visits the face stays off the walk. -/
lemma Ret.mem_V (R : Ret T d r) {j : ℕ} (h1 : 1 ≤ j) (h3 : j + 3 ≤ r) :
    T.zig.ψ^[j] d ∈ T.zig.V := by
  rw [Zig.mem_V]
  rintro ⟨e, he, h | h | h⟩
  · exact R.min j (by omega) (by omega) (h ▸ he)
  · refine R.min (j + 1) (by omega) (by omega) ?_
    rw [Function.iterate_succ_apply', h, T.zig.ψφ]; exact he
  · refine R.min (j + 2) (by omega) (by omega) ?_
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, T.zig.ψφ, T.zig.ψφ]; exact he

lemma Ret.four (R : Ret T d r) (B : T.Base d ε) : 4 ≤ r := by
  by_contra hlt
  have h0 := R.pos
  have h1 := R.mem
  apply T.zig.ψ_notMem B.mem
  have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact T.zig.D_mem_C h1
  · exact ⟨_, h1, Or.inr (Or.inl (T.zig.φψ _).symm)⟩
  · refine ⟨_, h1, Or.inr (Or.inr ?_)⟩
    change _ = T.zig.φ (T.zig.φ (T.zig.ψ (T.zig.ψ (T.zig.ψ d))))
    rw [T.zig.φψ, T.zig.φψ]

/-- The last dart of a run. -/
lemma Ret.last (R : Ret T d r) (B : T.Base d ε) :
    T.zig.ψ^[r - 3] d = T.zig.φ (T.zig.φ (T.zig.φ (T.zig.ψ^[r] d))) := by
  have h4 := R.four B
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ r by omega)
  rw [show q + 3 = q + 2 + 1 by ring, T.φψs, show q + 2 = q + 1 + 1 by ring, T.φψs, T.φψs]
  rfl

/-- After an even number of steps the face is back at a translate of `d`; then the number of
translations needed has an odd multiple that is trivial. -/
lemma Ret.even (hodd : Odd (orderOf (T.a * T.c))) (R : Ret T d r) (B : T.Base d ε) (hr : r % 2 = 0) :
    ∃ m : ℤ, ∃ h : ℕ, T.zig.ψ^[r] d = T.t ^ m * d ∧ h % 2 = 1 ∧ T.t ^ (m * h) = 1 ∧
      r % 4 = 2 := by
  obtain ⟨m, hm⟩ := B.same R.mem (by
    rw [T.x_ψi, (Nat.even_iff.2 hr).neg_one_pow, one_mul])
  have h1 : ∀ q : ℕ, T.zig.ψ^[r * q] d = T.t ^ (m * q) * d := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, T.ψi_t, hm, T.ttL]
      congr 2; push_cast; ring
  rw [Nat.odd_iff] at hodd
  have h2 := T.ψ_period d
  obtain ⟨l, hl⟩ : ∃ l, l = orderOf (T.a * T.c) := ⟨_, rfl⟩
  rw [← hl] at h2 hodd
  have h3 : 2 * l = 2 * l % r + r * (2 * l / r) := (Nat.mod_add_div _ _).symm
  have h4 : 2 * l % r = 0 := by
    by_contra hne
    refine R.min _ (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ R.pos) ?_
    rw [h3, Function.iterate_add_apply, h1, T.ψi_t] at h2
    have := congrArg (T.t ^ (-(m * (2 * l / r : ℕ))) * ·) h2
    simp only [T.ttL, neg_add_cancel, zpow_zero, one_mul] at this
    rw [this]
    exact T.D_t B.mem
  rw [h4, zero_add] at h3
  have h5 := h1 (2 * l / r)
  rw [← h3, h2] at h5
  obtain ⟨j, hj⟩ : ∃ j, r = 2 * j := ⟨r / 2, by omega⟩
  generalize 2 * l / r = h at h3 h5
  have h6 : l = j * h := by
    rw [hj, mul_assoc] at h3; omega
  have h7 : j % 2 = 1 ∧ h % 2 = 1 := by
    rw [h6] at hodd; exact Nat.odd_mul.1 (Nat.odd_iff.2 hodd) |>.imp Nat.odd_iff.1 Nat.odd_iff.1
  exact ⟨m, h, hm, h7.2, by simpa using h5.symm, by omega⟩

/-- If the face through `1` returns after an odd number of steps then `t` has odd order. -/
lemma Ret.odd (hodd : Odd (orderOf (T.a * T.c))) (R : Ret T 1 r) (hr : r % 2 = 1) : ∃ h : ℕ, h % 2 = 1 ∧ T.t ^ h = 1 := by
  have B : T.Base 1 1 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨m, hm⟩ := B.other R.mem (by
    rw [T.x_ψi, (Nat.odd_iff.2 hr).neg_one_pow]; simp)
  obtain ⟨j, rfl⟩ : ∃ j, r = 2 * j + 1 := ⟨r / 2, by omega⟩
  rw [one_mul, Function.iterate_succ_apply', T.ψ2_e (map_one _), one_mul,
    T.ψ_e (by rw [map_pow, map_mul, T.xa, T.xc]; simp)] at hm
  have h1 : T.t ^ (2 * m + 1) = (T.a * T.c) ^ (2 * j + 1) := by
    have e2 : T.t ^ m * T.b * T.a * (T.t ^ m * T.b)⁻¹ * T.c = T.t ^ (2 * m + 1) := by
      have := T.bab_t (-m)
      rw [neg_neg] at this
      calc _ = T.t ^ m * ((T.b * T.a * T.b) * T.t ^ (-m)) * T.c := by
            rw [mul_inv_rev, T.bi, zpow_neg]; group
        _ = T.t ^ m * T.t ^ m * (T.b * T.a * T.b) * T.c := by rw [this]; group
        _ = T.t ^ m * T.t ^ m * T.t := by rw [T.tc]; word T
        _ = _ := by rw [← zpow_add, ← zpow_add_one]; congr 1; ring
    have e3 : T.a * ((T.a * T.c) ^ j)⁻¹ = (T.a * T.c) ^ j * T.a := by
      have : T.a * (T.a * T.c)⁻¹ * T.a⁻¹ = T.a * T.c := by word T
      have h := congrArg (· ^ j) this
      simp only [conj_pow, inv_pow] at h
      have h' := congrArg (· * T.a) h
      simpa using h'
    rw [← e2, ← hm]
    calc _ = (T.a * T.c) ^ j * T.a * T.a * (T.a⁻¹ * ((T.a * T.c) ^ j)⁻¹) * T.c := by
          rw [mul_inv_rev]
      _ = (T.a * T.c) ^ j * (T.a * ((T.a * T.c) ^ j)⁻¹) * T.c := by
          rw [T.ai, mul_assoc _ T.a T.a, T.a2, mul_one]
      _ = (T.a * T.c) ^ j * (T.a * T.c) ^ j * (T.a * T.c) := by rw [e3]; simp only [mul_assoc]
      _ = _ := by rw [← pow_add, ← pow_succ, two_mul]
  have h2 : T.t ^ ((2 * m + 1) * orderOf (T.a * T.c)) = 1 := by
    rw [zpow_mul, h1, zpow_natCast, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  refine ⟨((2 * m + 1) * orderOf (T.a * T.c)).natAbs, ?_, ?_⟩
  · have := hodd
    rw [← Nat.odd_iff, Int.natAbs_odd]
    exact (odd_two_mul_add_one m).mul (by exact_mod_cast this)
  · rcases Int.natAbs_eq ((2 * m + 1) * orderOf (T.a * T.c)) with h | h
    · rw [h] at h2; exact_mod_cast h2
    · rw [h, zpow_neg, inv_eq_one] at h2; exact_mod_cast h2

end Trio

namespace Comp'

variable {T : Trio G} {K : Finset G} (C : Comp T.zig K)
include C

lemma cl_iff {g : G} (hg : g ∈ T.zig.V) (hga : T.zig.α g ∈ T.zig.V) : T.zig.α g ∈ K ↔ g ∈ K :=
  ⟨fun h => by have := C.cl _ h (by rwa [T.zig.aa]); rwa [T.zig.aa] at this, fun h => C.cl g h hga⟩

lemma step {g : G} (hg : g ∈ T.zig.V) (h : T.zig.φ g ∈ T.zig.V) : T.zig.φ g ∈ K ↔ g ∈ K := by
  rw [Zig.φ] at h ⊢
  rw [T.zig.TC_iff T.zig.TC_V] at h
  rw [T.zig.TC_iff C.tc, cl_iff C hg h]

lemma tr (i : ℤ) : Comp T.zig (HexMap.tr (T.tl i) K) := by
  have h1 : ∀ i : ℤ, ∀ A : Finset G,
      (∀ g ∈ A, g ∈ T.zig.V → T.zig.α g ∈ T.zig.V → T.zig.α g ∈ A) →
      ∀ g ∈ HexMap.tr (T.tl i) A, g ∈ T.zig.V → T.zig.α g ∈ T.zig.V →
        T.zig.α g ∈ HexMap.tr (T.tl i) A := by
    intro i A hA' g hg h1 h2
    rw [T.mem_trt] at hg ⊢
    have e : T.t ^ (-i) * T.zig.α g = T.zig.α (T.t ^ (-i) * g) := (mul_assoc _ _ _).symm
    rw [e]
    exact hA' _ hg (T.V_t.2 h1) (by rw [← e]; exact T.V_t.2 h2)
  refine ⟨C.ne.image _, fun g hg => ?_, tr_TC (T.aut i) C.tc, fun g hg hv => ?_, ?_⟩
  · rw [T.mem_trt] at hg; exact T.V_t.1 (C.sub hg)
  · exact h1 i K (fun g hg _ hv => C.cl g hg hv) g hg
      (by rw [T.mem_trt] at hg; exact T.V_t.1 (C.sub hg)) hv
  · rintro A hA hA' ⟨g, hg⟩
    rw [Finset.mem_inter, T.mem_trt] at hg
    have := C.conn (HexMap.tr (T.tl (-i)) A) (tr_TC (T.aut _) hA) (h1 _ A hA')
      ⟨T.t ^ (-i) * g, Finset.mem_inter.2 ⟨by rw [T.mem_trt, T.ttL]; simpa using hg.1, hg.2⟩⟩
    intro h hh
    rw [T.mem_trt] at hh
    have := this hh
    rw [T.mem_trt, T.ttL] at this; simpa using this

lemma eq {K' : Finset G} (C' : Comp T.zig K') (h : (K ∩ K').Nonempty) : K = K' :=
  Finset.Subset.antisymm
    (C.conn K' C'.tc (fun g hg _ hv => C'.cl g hg hv) (by rwa [Finset.inter_comm]))
    (C'.conn K C.tc (fun g hg _ hv => C.cl g hg hv) h)

/-- A translation that sends one point of `K` into `K` preserves `K`. -/
lemma stab {i : ℤ} {g : G} (hg : g ∈ K) (hdg : T.t ^ i * g ∈ K) (h : G) :
    T.t ^ i * h ∈ K ↔ h ∈ K := by
  have := eq C (tr C i) ⟨T.t ^ i * g, Finset.mem_inter.2 ⟨hdg, T.mem_trt.2 (by
    rw [T.ttL]; simpa using hg)⟩⟩
  nth_rw 1 [this]
  rw [T.mem_trt, T.ttL]; simp

/-- The translations that preserve `K` are the powers of one of them. -/
lemma exists_gen {n : ℕ} (hn : n % 2 = 1) {g : G} (hg : g ∈ K)
    (h : T.t ^ (n : ℤ) * g ∈ K) : ∃ e : ℕ, e % 2 = 1 ∧ e ∣ orderOf T.t ∧
      ∀ i : ℤ, ∀ g ∈ K, T.t ^ i * g ∈ K ↔ (e : ℤ) ∣ i := by
  let S : AddSubgroup ℤ :=
    { carrier := {i | ∀ g, T.t ^ i * g ∈ K ↔ g ∈ K}
      zero_mem' := by simp
      add_mem' := by
        intro i j hi hj g
        rw [← T.ttL, hi, hj]
      neg_mem' := by
        intro i hi g
        rw [← hi (T.t ^ (-i) * g), T.ttL]; simp }
  have mS : ∀ i : ℤ, ∀ g ∈ K, T.t ^ i * g ∈ K ↔ i ∈ S := fun i g hg =>
    ⟨fun h => stab C hg h, fun h => (h g).2 hg⟩
  obtain ⟨e, he⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top S).1 inferInstance
  have mem : ∀ i, i ∈ S ↔ ((e.natAbs : ℕ) : ℤ) ∣ i := by
    intro i
    rw [← he, Int.natCast_natAbs, abs_dvd, Int.mem_zmultiples_iff]
  refine ⟨e.natAbs, ?_, ?_, fun i g hg => (mS i g hg).trans (mem i)⟩
  · have h1 := (mem n).1 ((mS n g hg).1 h)
    have h2 : e.natAbs ∣ n := by exact_mod_cast h1
    exact Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hn) h2)
  · have h1 := (mem (orderOf T.t)).1 ((mS _ g hg).1 (by
      rw [zpow_natCast, pow_orderOf_eq_one, one_mul]; exact hg))
    exact_mod_cast h1

variable {d : G} {ε : ℤ} {r : ℕ} (hd : T.zig.ψ d ∈ K)
include hd

/-- The run after a site stays in `K`. -/
lemma run (R : Trio.Ret T d r) {j : ℕ} (h1 : 1 ≤ j) (h3 : j + 3 ≤ r) : T.zig.ψ^[j] d ∈ K := by
  induction j, h1 using Nat.le_induction with
  | base => exact hd
  | succ j hj ih =>
    rw [← step C (R.mem_V (by omega) h3) (by rw [T.φψs]; exact R.mem_V hj (by omega)), T.φψs]
    exact ih (by omega)

/-- The two ends of the first run differ by a translation. -/
lemma turn_even (B : T.Base d ε) (R : Trio.Ret T d r) {m : ℤ} (hm : T.zig.ψ^[r] d = T.t ^ m * d) :
    T.zig.τ (T.zig.ψ d) = T.t ^ (ε - m) * T.zig.ψ^[r - 3] d ∧
      ∀ g ∈ K, T.t ^ (ε - m) * g ∈ K := by
  have h1 : T.zig.τ (T.zig.ψ d) = T.t ^ (ε - m) * T.zig.ψ^[r - 3] d := by
    rw [B.turn, R.last B, hm, T.φ_t, T.φ_t, T.φ_t, T.ttL, sub_add_cancel]
  have h4 := R.four B
  refine ⟨h1, fun g hg => ?_⟩
  exact (stab C (run C hd R (j := r - 3) (by omega) (by omega)) (by
    rw [← h1]; exact C.tc _ hd) g).2 hg

/-- If the first return takes an odd number of steps then `K` has a site of the other kind. -/
lemma turn_odd (B : T.Base d ε) (R : Trio.Ret T d r) (hr : r % 2 = 1) :
    ∃ i : ℤ, T.t ^ i * T.zig.ψ (d * T.b) ∈ K := by
  obtain ⟨m, hm⟩ := B.other R.mem (by
    rw [T.x_ψi, (Nat.odd_iff.2 hr).neg_one_pow]; simp)
  have h4 := R.four B
  have h1 := run C hd R (j := r - 3) (by omega) (by omega)
  have h2 := B.flip.turn
  refine ⟨m + ε, ?_⟩
  rw [← T.zig.TC_iff C.tc, Trio.zτ, T.tau_t, ← Trio.zτ, h2, T.ttL, add_neg_cancel_right]
  rwa [R.last B, hm, T.φ_t, T.φ_t, T.φ_t] at h1

/-- An odd power of `t` preserves `K`. -/
lemma odd_stab (hodd : Odd (orderOf (T.a * T.c))) (B : T.Base d ε) (R : Trio.Ret T d r) (hr : r % 2 = 1 → d = 1) :
    ∃ e : ℕ, e % 2 = 1 ∧ e ∣ orderOf T.t ∧ ∀ i : ℤ, ∀ g ∈ K, T.t ^ i * g ∈ K ↔ (e : ℤ) ∣ i := by
  by_cases h : r % 2 = 1
  · obtain rfl := hr h
    obtain ⟨n, hn, h1⟩ := R.odd hodd h
    exact exists_gen C hn hd (by rw [zpow_natCast, h1, one_mul]; exact hd)
  · obtain ⟨m, n, hm, hn, h1, -⟩ := R.even hodd B (by omega)
    have h2 := (turn_even C hd B R hm).2
    have h3 : ∀ q : ℕ, ∀ g ∈ K, T.t ^ ((ε - m) * q) * g ∈ K := by
      intro q
      induction q with
      | zero => intro g hg; simpa using hg
      | succ q ih =>
        intro g hg
        have := h2 _ (ih g hg)
        rw [T.ttL] at this
        convert this using 3; push_cast; ring
    have h4 := h3 n _ hd
    rw [sub_mul, zpow_sub, h1, inv_one, mul_one] at h4
    refine exists_gen C hn hd ?_
    rcases B with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simpa using h4
    · have h5 := (stab C hd h4 (T.t ^ (n : ℤ) * T.zig.ψ d)).1 (by
        rw [T.ttL]; simpa using hd)
      exact h5

end Comp'
end Order3
