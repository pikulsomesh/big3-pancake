import VertexLink.Theorems

/-! Theorem C of `lovasz/VERTEX_LINK.md`: `⟨bc⟩` contains a normal subgroup `N`, and `G/N` is a group of Theorem A, B or
D. No condition on the order of `N` is needed. -/

namespace VertexLink

open Finset HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- If `⟨ζ⟩` is normal and `b` inverts `ζ`, then so does `a`, because `aba = bab`. -/
lemma conj_a (I : Invs a b c) (braid : a * b * a = b * a * b) {ζ : G} (hN : (Subgroup.zpowers ζ).Normal)
    (hb : b * ζ = ζ⁻¹ * b) : a * ζ = ζ⁻¹ * a := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem _ (Subgroup.mem_zpowers ζ) a)
  have hb : b * ζ * b⁻¹ = ζ⁻¹ := by rw [hb, mul_inv_cancel_right]
  have ha2 : ζ ^ (k * k) = ζ := by
    calc ζ ^ (k * k) = (a * ζ * a⁻¹) ^ k := by rw [← hk, zpow_mul]
      _ = a * (a * ζ * a⁻¹) * a⁻¹ := by rw [conj_zpow, hk]
      _ = (a * a) * ζ * (a * a)⁻¹ := by group
      _ = ζ := by rw [I.a2]; group
  have e1 : (a * b * a) * ζ * (a * b * a)⁻¹ = ζ⁻¹ := by
    calc (a * b * a) * ζ * (a * b * a)⁻¹ = a * (b * (a * ζ * a⁻¹) * b⁻¹) * a⁻¹ := by group
      _ = ((ζ ^ k) ^ k)⁻¹ := by
          rw [← hk, ← conj_zpow, hb, ← conj_zpow]
          rw [show a * ζ⁻¹ * a⁻¹ = (a * ζ * a⁻¹)⁻¹ by group, ← hk, inv_zpow]
      _ = _ := by rw [← zpow_mul, ha2]
  have e2 : (b * a * b) * ζ * (b * a * b)⁻¹ = ζ ^ k := by
    calc (b * a * b) * ζ * (b * a * b)⁻¹ = b * (a * (b * ζ * b⁻¹) * a⁻¹) * b⁻¹ := by group
      _ = b * (ζ ^ k)⁻¹ * b⁻¹ := by rw [hb, show a * ζ⁻¹ * a⁻¹ = (a * ζ * a⁻¹)⁻¹ by group, ← hk]
      _ = (b * ζ * b⁻¹) ^ (-k) := by rw [conj_zpow, zpow_neg]
      _ = _ := by rw [hb]; simp
  rw [braid, e2, hk] at e1
  rw [← e1]; group

/-- `G` lies over `G/N`. -/
lemma over_quotient [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (b * c)) (I : Invs a b c)
    (braid : a * b * a = b * a * b) (gen : Subgroup.closure {a, b, c} = ⊤) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
    (I' : Invs (a : G ⧸ N) b c) :
    Over a b c (Subgroup.closure {b, c}) (orderOf ((b : G ⧸ N) * c)) (QuotientGroup.mk' N) := by
  set M := orderOf ((b : G ⧸ N) * c) with hM
  set ν := (b * c) ^ M with hν
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have pow1 : ∀ k : ℤ, (b * c) ^ k ∈ N ↔ (M : ℤ) ∣ k := fun k => by
    rw [← QuotientGroup.eq_one_iff, hM, orderOf_dvd_iff_zpow_eq_one]; rfl
  have hNz : N = Subgroup.zpowers ν := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hN hx)
      obtain ⟨t, rfl⟩ := (pow1 k).1 hx
      rw [zpow_mul, zpow_natCast]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
    · rw [Subgroup.zpowers_le, hν, ← zpow_natCast, pow1]
  have nb : b * ν = ν⁻¹ * b := by
    have h : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by rw [mul_inv_rev, ib, ic, ← mul_assoc, I.b2, one_mul]
    rw [← mul_inv_eq_iff_eq_mul, hν, ← conj_pow, h, inv_pow]
  have nc : c * ν = ν⁻¹ * c := by
    have h : c * (b * c) * c⁻¹ = (b * c)⁻¹ := by rw [mul_inv_rev, ib, ic, ← mul_assoc, mul_assoc _ c c, I.c2, mul_one]
    rw [← mul_inv_eq_iff_eq_mul, hν, ← conj_pow, h, inv_pow]
  have hnorm : (Subgroup.zpowers ν).Normal := by rw [← hNz]; infer_instance
  have xρ : ∀ k : ℕ, χ ((b * c) ^ k) = 1 := fun k => by rw [map_pow, map_mul, xb, xc]; norm_num
  exact {
    I := I, braid := braid, hD := rfl, M0 := orderOf_pos _, na := conj_a I braid hnorm nb, nb := nb, nc := nc
    least := fun k h0 h1 h => by
      rw [← hNz, ← zpow_natCast, pow1, Int.natCast_dvd_natCast] at h
      have := Nat.le_of_dvd h0 h; omega
    refl := fun k k' h => by
      have := congrArg χ h
      rw [map_mul, xρ, xρ, xb] at this; exact absurd this (by decide)
    memD := fun d hd => by
      have npow : ∀ k : ℤ, ∃ n : ℕ, (b * c) ^ k = (b * c) ^ n := fun k => by
        obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite (b * c)).mem_powers_iff_mem_zpowers.2
          (Subgroup.zpow_mem _ (Subgroup.mem_zpowers (b * c)) k)
        exact ⟨n, hn.symm⟩
      obtain ⟨k, rfl | rfl⟩ := (HardCase.mem_dihedral I.b2 I.c2).1 hd
      · obtain ⟨n, hn⟩ := npow k; exact ⟨n, Or.inl hn⟩
      · obtain ⟨n, hn⟩ := npow (k - 1)
        refine ⟨n, Or.inr ?_⟩
        rw [← hn, zpow_sub, zpow_one, mul_inv_rev, ib, ic, mul_assoc, mul_assoc, I.b2, mul_one]
    gen := gen
    surj := QuotientGroup.mk'_surjective N
    ker := fun g => by rw [← hNz]; exact QuotientGroup.eq_one_iff g
    I' := I' }

/-- **Theorem C** of `lovasz/VERTEX_LINK.md`, without its condition on numbers. Let `N` be a normal subgroup of `G` inside
`⟨bc⟩`, and let `G/N` be a group as in Theorem A, B or D. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem theoremC {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (ha : orderOf a = 2)
    (hb : orderOf b = 2) (hc : orderOf c = 2) (gen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (b * c)) {j : ℕ} (S : Setup (a : G ⧸ N) b c j)
    (h : NumbersA (a : G ⧸ N) b c ∨ NumbersB (a : G ⧸ N) b c ∨ NumbersD (a : G ⧸ N) b c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hab : a ≠ b := fun h => S.hab (by rw [h])
  have hac : a ≠ c := fun h => S.hac (by rw [h])
  have hbc : b ≠ c := fun h => S.hbc (by rw [h])
  rcases parity_or ha hb hc hab hac hbc gen h3 with h' | ⟨hv, haD, χ, xa, xb, xc⟩
  · exact h'
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have I' := PathTheorem.invs_of_order S.ha S.hb S.hc S.hab S.hac S.hbc
  have O := over_quotient N hN I (PathTheorem.braid_of_pow I h3) gen xb xc I'
  set φ := QuotientGroup.mk' N with hφ
  set M := orderOf ((b : G ⧸ N) * c) with hM
  -- the parity character of the quotient
  let χ' : G ⧸ N →* ℤˣ := QuotientGroup.lift N χ fun x hx => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hN hx)
    rw [MonoidHom.mem_ker, map_zpow, map_mul, xb, xc]; norm_num
  have xa' : χ' (a : G ⧸ N) = -1 := xa
  have xb' : χ' (b : G ⧸ N) = -1 := xb
  have xc' : χ' (c : G ⧸ N) = -1 := xc
  have haD' : (a : G ⧸ N) ∉ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} := fun h => haD ((O.mem_D' a).1 h)
  have hv' : Even (Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})) := by
    have e : Subgroup.closure {b, c} = (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}).comap φ := by
      ext g; exact (O.mem_D' g).symm
    have : (Subgroup.closure {b, c}).index = (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}).index := by
      rw [e]; exact Subgroup.index_comap_of_surjective _ O.surj
    change Even (Subgroup.index _); rw [← this]; exact hv
  obtain ⟨Z, F, col, P⟩ := S.plan h hv' haD' xa' xb' xc'
  -- `(ca)ᴹ` is an odd power of `ν`
  have hm8 : 8 ≤ M := by rcases h with h | h | h <;> have := h.1 <;> omega
  obtain ⟨s, i, C⟩ := S.cls_of_parity hm8 haD' xa' xb' xc'
  set w : G := c * ((b * c) ^ i * c) * b * a with hw
  have hs : ((((b * c) ^ i * c : G)) : G ⧸ N) = s := by rw [C.hs]; rfl
  have h1 : ((c * a * w : G) : G ⧸ N) = ((w * ((b * c) ^ (i - 1))⁻¹ : G) : G ⧸ N) := by
    have h2 := C.conj
    rw [C.bs_inv] at h2
    have e : (w : G ⧸ N) = (c : G ⧸ N) * s * b * a := by rw [← hs]; rfl
    calc ((c * a * w : G) : G ⧸ N) = (c : G ⧸ N) * a * (w : G ⧸ N) := rfl
      _ = (w : G ⧸ N) * (((b : G ⧸ N) * c) ^ (i - 1))⁻¹ := by rw [e, h2]
      _ = _ := rfl
  obtain ⟨t, ht⟩ := O.same h1.symm
  set ν := (b * c) ^ M with hν
  obtain ⟨t', ht'⟩ : ∃ t' : ℤ, ν ^ t * w = w * ν ^ t' := by
    rcases O.comm_or gen w with h | h
    · exact ⟨t, ((show Commute w ν from h).zpow_right t).eq.symm⟩
    · refine ⟨-t, ?_⟩
      have h5 : w * ν * w⁻¹ = ν⁻¹ := by rw [h, mul_inv_cancel_right]
      symm
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h5, inv_zpow, zpow_neg, inv_inv]
  set z : ℤ := M * t' - (i - 1 : ℕ) with hz
  have h4 : c * a * w = w * (b * c) ^ z := by
    rw [ht, ← mul_assoc, ht', mul_assoc, hz, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast]
  have h5 : (c * a) ^ M * w = w * ν ^ z := by
    have h6 : ∀ n : ℕ, (c * a) ^ n * w = w * ((b * c) ^ z) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_assoc, h4, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    rw [h6, hν, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hzodd : Odd z := by
    obtain ⟨n, hn⟩ := S.even
    have hj3 := C.j3
    have hi : Odd (i - 1) := by rw [Nat.odd_iff]; omega
    have h7 : Even ((M : ℤ) * t') := ((Int.even_coe_nat M).2 ⟨n, hn⟩).mul_right _
    exact h7.sub_odd ((Int.odd_coe_nat _).2 hi)
  obtain ⟨σ, hσ, ho⟩ : ∃ σ : ℤ, (c * a) ^ M = ν ^ σ ∧ Odd σ := by
    rcases O.comm_or gen w with h | h
    · refine ⟨z, mul_right_cancel (h5.trans ((show Commute w ν from h).zpow_right z).eq), hzodd⟩
    · refine ⟨-z, mul_right_cancel (b := w) (h5.trans ?_), hzodd.neg⟩
      have h8 : w * ν * w⁻¹ = ν⁻¹ := by rw [h, mul_inv_cancel_right]
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h8, inv_zpow, zpow_neg]
  exact O.hamilton_of_plan P rfl xa' xb' xc' hσ ho

end VertexLink

#print axioms VertexLink.theoremC
