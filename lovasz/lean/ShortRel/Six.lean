import ShortRel.SixLoop

/-! A forest for the six points of the quotient by `(abac)⁴` gives a Hamilton cycle of `G`
(`lovasz/SIX_POINTS.md`, section 5). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The six points of the walk `(cabaca)²`. -/
def sixPoints (a b c : G) (D : Subgroup G) : Set (G ⧸ D) :=
  {x | ∃ k < 6, x = (start a (six b c) k : G)}

/-- `(cabaca)² = (abac)⁻⁴`. -/
lemma sa_sq (P : Par a b c χ) (hs : turn a b c ^ 2 * (a * b) = b * a * turn a b c ^ 2)
    (hq : Commute (turn a b c ^ 4) (a * b)) :
    c * a * b * a * c * a * (c * a * b * a * c * a) = (turn a b c ^ 4)⁻¹ ∧
    c * a * b * a * c * b * (c * a * b * a * c * b) = (turn a b c ^ 4)⁻¹ := by
  set t := turn a b c with ht
  have t2 : t ^ 2 = a * b * a * (c * a * b * a * c) := by
    rw [pow_two, ht, turn]; simp only [mul_assoc]
  have t4 : t ^ 4 = t ^ 2 * t ^ 2 := by rw [← pow_add]
  have hS : c * a * b * a * c = a * b * a * t ^ 2 := by
    rw [t2, ← mul_assoc]; simp only [mul_assoc, P.aa, P.bb]
  have hs' : ∀ x, t ^ 2 * (a * (b * x)) = b * (a * (t ^ 2 * x)) := fun x => by
    simpa only [mul_assoc] using congrArg (· * x) hs
  have hs2 : ∀ x, t ^ 2 * (b * (a * x)) = a * (b * (t ^ 2 * x)) := fun x => by
    have := hs' (b * (a * x))
    simp only [P.bb, P.aa] at this
    rw [this]; simp only [P.aa, P.bb]
  have m4 : t ^ 4 ∈ core a b c 4 := Subgroup.mem_zpowers _
  have ka := core_a P hq m4
  have kb := core_b P hq m4
  rw [hS]
  constructor
  · rw [← ka, t4]
    calc a * b * a * t ^ 2 * a * (a * b * a * t ^ 2 * a)
        = a * b * a * (t ^ 2 * (b * (a * (t ^ 2 * a)))) := by simp only [mul_assoc, P.aa]
      _ = _ := by rw [hs2]; simp only [mul_assoc, P.aa, P.bb]
  · rw [← kb, t4]
    have br : ∀ x, a * (b * (a * x)) = b * (a * (b * x)) := fun x => by
      simpa only [mul_assoc] using congrArg (· * x) P.braid
    calc a * b * a * t ^ 2 * b * (a * b * a * t ^ 2 * b)
        = a * b * a * (t ^ 2 * (a * (b * (t ^ 2 * b)))) := by
          have br2 : ∀ x, b * (a * (b * (a * x))) = a * (b * x) := fun x => by rw [br, P.bb]
          simp only [mul_assoc, br2]
      _ = _ := by rw [hs']; simp only [mul_assoc]; rw [br]; simp only [P.aa, P.bb]

/-- The six starts in `G`. -/
lemma six_lift {H : Type u} [Group H] (φ : G →* H) (k : ℕ) :
    φ (start a (six b c) k) = start (φ a) (six (φ b) (φ c)) k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [start, map_mul, map_mul, ih, start]
    congr 2
    unfold six; split_ifs <;> rfl

theorem hamilton_six [Fintype G] [DecidableEq G] {H : Type u} [Group H] [Finite H] {φ : G →* H}
    (L : Loop a b c χ) (hs : turn a b c ^ 2 * (a * b) = b * a * turn a b c ^ 2)
    (hq : Commute (turn a b c ^ 4) (a * b)) (Q' : Q a b c 4 H φ)
    (X : SixPts (φ a) (φ b) (φ c)) (haD : φ a ∉ Subgroup.closure {φ b, φ c})
    {S : Finset H}
    (hS : JoinsAll (φ a) (φ b) (sixPoints (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ)) S)
    (hc : 2 * S.card + (sixPoints (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ)).ncard =
      Nat.card (H ⧸ (Subgroup.closure {b, c}).map φ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have P := L.toPar
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have hmD : D.map φ = Subgroup.closure {φ b, φ c} := map_D φ
  have mD : ∀ g, g ∈ D → φ g ∈ Subgroup.closure {φ b, φ c} := fun g hg => by
    rw [← hmD]; exact Subgroup.mem_map_of_mem φ hg
  set N := core a b c 4 with hN
  have hker : φ.ker = N := Q'.ker
  have hN1 : ∀ n ∈ N, φ n = 1 := fun n hn => by rw [← hker] at hn; exact hn
  have na : ∀ n ∈ N, a * n * a = n⁻¹ := fun n hn => core_a P hq hn
  have nb : ∀ n ∈ N, b * n * b = n⁻¹ := fun n hn => core_b P hq hn
  have nc : ∀ n ∈ N, c * n * c = n⁻¹ := fun n hn => P.c_inv (core_le 4 hn)
  have mv : ∀ y : G, y * y = 1 → (∀ n ∈ N, y * n * y = n⁻¹) → ∀ n ∈ N, y * n = n⁻¹ * y := by
    intro y hy h n hn
    rw [← h n hn, mul_assoc, hy, mul_one]
  obtain ⟨sq1, sq2⟩ := sa_sq P hs hq
  set w := (turn a b c ^ 4)⁻¹ with hw
  have hNw : N = Subgroup.zpowers w := by rw [hw, Subgroup.zpowers_inv]
  have hwN : w ∈ N := by rw [hNw]; exact Subgroup.mem_zpowers w
  have even : ∀ n ∈ N, χ n = 1 := by
    intro n hn
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [map_zpow, map_pow, P.xt, one_pow, one_zpow]
  let s := six b c
  let m := orderOf (φ b * φ c)
  have hstart6 : start a s 6 = w := by
    rw [← sq1]; simp [start, s, six, mul_assoc]
  have hstart5 : start a s 5 = w * a * c := by
    have : start a s 6 = start a s 5 * c * a := by simp [start, s, six]
    rw [← hstart6, this]; simp only [mul_assoc, P.aa, P.I.c2, mul_one]
  have A : Arcs a b c N 6 s m χ :=
    { I := P.I
      braid := P.braid
      chi := ⟨P.xa, P.xb, P.xc⟩
      even := even
      na := mv a P.I.a2 na
      nb := mv b P.I.b2 nb
      nc := mv c P.I.c2 nc
      letters := fun k => by simp only [s, six]; split_ifs <;> simp
      distinct := by
        intro k hk l hl n hn h
        apply X.dist k hk l hl
        have := mD _ h
        rwa [map_mul, map_mul, map_inv, hN1 n hn, mul_one, six_lift, six_lift] at this
      closed := by rw [hstart6]; exact hwN
      mpos := orderOf_pos _
      hm := fun e => by
        rw [← hker, MonoidHom.mem_ker, map_pow, map_mul, orderOf_dvd_iff_pow_eq_one] }
  have rot : ∀ k : ℕ, 0 < k → k < 6 → (b * c) ^ k ∉ N := by
    intro k h1 h2 h
    apply X.rot k h1 h2
    have := hN1 _ h
    rw [map_pow, map_mul] at this
    rw [this, mul_one, ← map_mul, P.I.a2, map_one]
    exact Subgroup.one_mem _
  have m6 : 6 ≤ m := by
    by_contra h
    exact rot m A.mpos (by omega) ((A.hm m).2 dvd_rfl)
  -- the points
  let pr := sixPoints (φ a) (φ b) (φ c) (D.map φ)
  obtain ⟨T, hT, hTc⟩ := lift_forest (D := D) Q'.surj ⟨P.I.a2, P.I.b2, P.braid, hbD⟩
    (fun n hn => na n (hker ▸ hn)) (fun n hn => nb n (hker ▸ hn))
    (show (sixPoints (φ a) (φ b) (φ c) (D.map φ)).Nonempty from ⟨_, 0, by omega, rfl⟩) hS hc
  let Z : Finset (G ⧸ D) := (Set.toFinite (down φ D ⁻¹' pr)).toFinset
  have hZ : (Z : Set (G ⧸ D)) = down φ D ⁻¹' pr := by simp only [Z, Set.Finite.coe_toFinset]
  have memZ : ∀ g : G, (g : G ⧸ D) ∈ Z ↔ ∃ k < 6, ∃ n ∈ N, ∃ d ∈ D, g = n * start a s k * d := by
    intro g
    rw [← Finset.mem_coe, hZ, Set.mem_preimage, down_mk]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [← six_lift, eq_comm, down_eq, hker]
    constructor
    · rintro ⟨n, hn, h⟩
      rw [QuotientGroup.eq] at h
      refine ⟨n, hn, _, D.inv_mem h, ?_⟩
      rw [← A.start_comm k hn]
      change g = start a (six b c) k * n * _
      group
    · rintro ⟨n, hn, d, hd, rfl⟩
      refine ⟨n, hn, ?_⟩
      rw [A.start_comm k hn]
      exact QuotientGroup.mk_mul_of_mem _ hd
  -- the exponents
  have hmN := (A.hm m).2 dvd_rfl
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, w ^ J = (b * c) ^ m := by
    rw [hNw] at hmN; exact Subgroup.mem_zpowers_iff.1 hmN
  have hJ' : w ^ (-J) = (c * b) ^ m := by
    rw [zpow_neg, hJ, ← inv_pow, mul_inv_rev, P.ib, P.ic]
  have wN : ∀ i : ℤ, w ^ i ∈ N := fun i => N.zpow_mem hwN i
  have stepc : ∀ k < 6, s k = c → (Arcs.F a b c N 6 s).Reachable (start a s k)
      (w ^ J * start a s (k + 1)) := by
    intro k hk h
    have := A.step hk
    rwa [Arcs.other, ite_eq_right (by rw [h]; exact P.I.bc.symm), h, ← hJ] at this
  have stepb : ∀ k < 6, s k = b → (Arcs.F a b c N 6 s).Reachable (start a s k)
      (w ^ (-J) * start a s (k + 1)) := by
    intro k hk h
    have := A.step hk
    rwa [Arcs.other, ite_eq_left h, h, ← hJ'] at this
  have next : ∀ (k : ℕ) (i j : ℤ), (Arcs.F a b c N 6 s).Reachable 1 (w ^ i * start a s k) →
      (Arcs.F a b c N 6 s).Reachable (start a s k) (w ^ j * start a s (k + 1)) →
      (Arcs.F a b c N 6 s).Reachable 1 (w ^ (i + j) * start a s (k + 1)) := by
    intro k i j h1 h2
    have := A.reach_left (wN i) h2
    rw [← mul_assoc, ← zpow_add] at this
    exact h1.trans this
  have hturn : (Arcs.F a b c N 6 s).Reachable 1 (w ^ (2 * J + 1)) := by
    have h0 : (Arcs.F a b c N 6 s).Reachable 1 (w ^ (0 : ℤ) * start a s 0) := by simp [start]
    have h1 := next 0 _ _ h0 (stepc 0 (by omega) (by simp [s, six]))
    have h2 := next 1 _ _ h1 (stepb 1 (by omega) (by simp [s, six]))
    have h3 := next 2 _ _ h2 (stepc 2 (by omega) (by simp [s, six]))
    have h4 := next 3 _ _ h3 (stepc 3 (by omega) (by simp [s, six]))
    have h5 := next 4 _ _ h4 (stepb 4 (by omega) (by simp [s, six]))
    have h6 := next 5 _ _ h5 (stepc 5 (by omega) (by simp [s, six]))
    rw [show (5 : ℕ) + 1 = 6 from rfl, hstart6, ← zpow_add_one] at h6
    convert h6 using 2; ring
  -- the hexagon at `a r`
  set r := b * c * b * c * b with hr
  have chr : χ r = -1 := by simp [hr, P.xb, P.xc]
  have hrD : r ∈ D :=
    D.mul_mem (D.mul_mem (D.mul_mem (D.mul_mem hbD hcD) hbD) hcD) hbD
  have ar2 : a * r * a = w * r := by
    have h1 : a * r * a * r = w := by
      -- conjugate the inverse of `c w c`
      have e1 : a * b * a * c * b * c * (a * b * a * c * b * c) = w⁻¹ := by
        rw [← nc w hwN, ← sq2]; simp only [mul_assoc, P.cc]
      have e2 : c * b * c * (a * b * a) * (c * b * c * (a * b * a)) = w := by
        rw [← inv_inv w, ← e1]; simp only [mul_inv_rev, P.ia, P.ib, P.ic, mul_assoc]
      have e3 : a * b * w = w * (a * b) := (core_comm hq hwN).symm
      have e4 : a * b * w * (b * a) = w := by
        rw [e3]; simp only [mul_assoc, P.bb, P.I.a2, mul_one]
      rw [← e4, ← e2, hr]
      have br : ∀ x, a * (b * (a * x)) = b * (a * (b * x)) := fun x => by
        simpa only [mul_assoc] using congrArg (· * x) P.braid
      simp only [mul_assoc, br, P.bb, P.I.a2, mul_one]
    have h2 : r * r = 1 := by rw [hr]; simp only [mul_assoc, P.bb, P.cc, P.I.b2]
    rw [← h1, mul_assoc _ r r, h2, mul_one]
  have rN : ∀ k : ℕ, 0 < k → k < 6 → ∀ n ∈ N, (b * c) ^ k ≠ n :=
    fun k h1 h2 n hn h => rot k h1 h2 (h ▸ hn)
  have third : ((a * r * b * a : G) : G ⧸ D) ∉ Z := by
    rw [memZ]
    rintro ⟨k, hk, n, hn, d, hd, h⟩
    apply X.third k hk
    have e : a * r * b * a = w * (b * c * b * c * a) * b := by
      calc a * r * b * a = a * r * a * (a * b * a) := by simp only [mul_assoc, P.aa]
        _ = _ := by rw [ar2, P.braid, hr]; simp only [mul_assoc, P.bb]
    have e2 : b * c * b * c * a = w⁻¹ * n * start a s k * (d * b) := by
      calc b * c * b * c * a = w⁻¹ * (w * (b * c * b * c * a) * b) * b := by
            simp only [mul_assoc, P.I.b2, mul_one, inv_mul_cancel_left]
        _ = _ := by rw [← e, h]; simp only [mul_assoc]
    have e3 := congrArg φ e2
    simp only [map_mul, map_inv] at e3
    rw [e3, hN1 n hn, hN1 w hwN, six_lift, inv_one, one_mul, one_mul, inv_mul_cancel_left, ← map_mul]
    exact mD _ (D.mul_mem hd hbD)
  have h01 : (Arcs.F a b c N 6 s).Reachable 1 a := by
    have := A.edge (Or.inl rfl) 1 (by
      rw [A.out_end (k := 0) (by omega) ⟨1, N.one_mem, Or.inl (by simp [start])⟩]
      simpa [s, six] using P.I.ac)
    rwa [one_mul] at this
  have h1r : (Arcs.F a b c N 6 s).Reachable 1 r := by
    have := (A.arc (k := 0) (by omega) 2 (by omega)).2
    have e : start a s 0 * (Arcs.other b c s 0 * s 0) ^ 2 * Arcs.other b c s 0 = r := by
      simp [start, Arcs.other, s, six, P.I.bc.symm, pow_two, hr, mul_assoc]
    rwa [e] at this
  have har : (Arcs.F a b c N 6 s).Reachable a (a * r) := by
    have o5 : Arcs.other b c s 5 = b := by simp [Arcs.other, s, six, P.I.bc.symm]
    have s5 : s 5 = c := by simp [s, six]
    have h1 := (A.arc (k := 5) (by omega) (m - 1) (by omega)).2
    have h2 := (A.arc (k := 5) (by omega) (m - 3) (by omega)).1
    rw [o5, s5] at h1 h2
    have e0 : ∀ i ≤ m, (b * c) ^ (m - i) = w ^ J * ((b * c) ^ i)⁻¹ := fun i hi => by
      rw [hJ, pow_sub _ hi]
    have comm5 : ∀ x, start a s 5 * (w ^ J * x) = w ^ J * w * (a * (c * x)) := fun x => by
      rw [← mul_assoc, A.start_comm 5 (wN J), hstart5]; simp only [mul_assoc]
    have h3 := h1.symm.trans h2
    rw [e0 1 (by omega), e0 3 (by omega), mul_assoc, mul_assoc, comm5, comm5] at h3
    have h4 := A.reach_left (N.inv_mem (N.mul_mem (wN J) hwN)) h3
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at h4
    convert h4 using 1
    · simp only [pow_one, mul_inv_rev, P.ib, P.ic, mul_assoc, P.I.b2, P.I.c2, mul_one]
    · simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, P.ib, P.ic, mul_assoc, P.cc, hr]
  have M : Many a b c D N 6 s Z w J (2 * J + 1) (a * r) :=
    { rpos := by omega
      memZ := memZ
      gen := hNw
      turn := hturn
      todd := ⟨J, rfl⟩
      cop := ⟨1, -2, by ring⟩
      fix := by
        intro i g
        have key : ∀ g : G, ∀ n ∈ N, g⁻¹ * n * g = n ∨ g⁻¹ * n * g = n⁻¹ := by
          have st : ∀ y x : G, y⁻¹ = y → (∀ n ∈ N, y * n * y = n⁻¹) →
              (∀ n ∈ N, x⁻¹ * n * x = n ∨ x⁻¹ * n * x = n⁻¹) →
              ∀ n ∈ N, (y * x)⁻¹ * n * (y * x) = n ∨ (y * x)⁻¹ * n * (y * x) = n⁻¹ := by
            intro y x hy h hx n hn
            have e : (y * x)⁻¹ * n * (y * x) = x⁻¹ * n⁻¹ * x := by
              rw [mul_inv_rev, hy, ← h n hn]; simp only [mul_assoc]
            rw [e]
            rcases hx _ (N.inv_mem hn) with h1 | h1 <;> rw [h1]
            exacts [Or.inr rfl, Or.inl (inv_inv n)]
          exact P.left_ind (fun g => ∀ n ∈ N, g⁻¹ * n * g = n ∨ g⁻¹ * n * g = n⁻¹)
            (fun n _ => Or.inl (by simp)) (fun x => st a x P.ia na) (fun x => st b x P.ib nb)
            (fun x => st c x P.ic nc)
        have hn : (w ^ J) ^ i ∈ N := N.zpow_mem (wN J) i
        have hd : (w ^ J) ^ i ∈ D := by
          rw [hJ]; exact D.zpow_mem (D.pow_mem (D.mul_mem hbD hcD) _) _
        rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
        rcases key g _ hn with h | h <;> rw [h]
        exacts [hd, D.inv_mem hd]
      r1 := h01.trans har
      r2 := by
        rw [ar2]
        simpa using A.reach_left hwN h1r
      hexa := by
        have notD : ∀ x : G, (x = r ∨ x = r * b) → ∀ n ∈ N, x ≠ n ∧ x ≠ n * c := by
          intro x hx n hn
          have cn := even n hn
          rcases hx with rfl | rfl
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · have := congrArg χ h
              rw [chr, cn] at this; exact absurd this (by decide)
            · refine rN 3 (by omega) (by omega) n hn ?_
              have := congrArg (· * c) h
              simpa only [hr, pow_succ, pow_zero, one_mul, mul_assoc, P.I.c2, mul_one] using this
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · refine rN 2 (by omega) (by omega) n hn ?_
              rw [← h, hr]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, P.I.b2, mul_one]
            · have := congrArg χ h
              rw [map_mul χ n, cn, P.xc] at this
              exact absurd this (by simp [hr, P.xb, P.xc])
        have hnD : ∀ x ∈ D, (x = r ∨ x = r * b) → ∀ n ∈ N, out a N 6 s (n * x) = a := by
          intro x hxD hx n hn
          refine Arcs.out_a ?_
          rintro ⟨l, hl, h⟩
          obtain rfl := A.end_at (k := 0) (by omega) hl hn hxD (by simpa [start] using h)
          obtain ⟨n', hn', h⟩ := h
          have := notD x hx (n⁻¹ * n') (N.mul_mem (N.inv_mem hn) hn')
          rcases h with h | h
          · exact this.1 (by rw [eq_inv_mul_iff_mul_eq, h]; simp [start])
          · exact this.2 (by rw [mul_assoc, eq_inv_mul_iff_mul_eq, h]; simp [start, s, six])
        have outa : ∀ g, out a N 6 s (g * a) = a → out a N 6 s g = a := by
          intro g h
          have := (A.valid (g * a)).2
          rwa [h, mul_assoc, P.I.a2, mul_one] at this
        have hy : ∀ g : G, (g : G ⧸ D) ∉ Z → out a N 6 s g = a := by
          intro g hg
          refine Arcs.out_a ?_
          rintro ⟨l, hl, n, hn, h⟩
          refine hg ((memZ g).2 ⟨l, hl, n, hn, ?_⟩)
          rcases h with h | h
          exacts [⟨1, D.one_mem, by rw [h, mul_one]⟩, ⟨_, A.sD l, h⟩]
        have h3 : out a N 6 s (a * r * b * a) = a := hy _ third
        have h4 : out a N 6 s (a * r * b * a * b) = a := hy _ (by
          rwa [QuotientGroup.mk_mul_of_mem _ hbD])
        have h5 : out a N 6 s (a * r * a) = a := by
          rw [ar2]; exact hnD r hrD (Or.inl rfl) w hwN
        have h6 : out a N 6 s (a * r * a * b) = a := by
          rw [ar2, mul_assoc]; exact hnD (r * b) (D.mul_mem hrD hbD) (Or.inr rfl) w hwN
        intro g hg
        rw [mem_hex] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [outa _ h5, outa _ h3, h5, h6, h3, h4]
      third := third }
  refine hamilton_of_many A rfl M (T := T) (by rw [hZ]; exact hT) ?_
  rw [← hTc, ← hZ, Set.ncard_coe_finset]

end ShortRel
