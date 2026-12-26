import HardCase.OneCycle

/-! Theorem J and Corollary 1 of `lovasz/ONE_CYCLE.md`: the final statements. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- A bipartite Cayley graph for `a, b, c` gives a parity for which `a, b, c` are odd. -/
lemma exists_parity (I : Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    ∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1 := by
  obtain ⟨C⟩ := h
  let κ : G → ℤˣ := fun g => if C g = 0 then 1 else -1
  have hs : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ ∀ g, κ (g * s) = -κ g := by
    intro s hs
    have h1 : s * s = 1 ∧ s ≠ 1 := I.sq (by simpa using hs)
    refine ⟨inv_eq_of_mul_eq_one_left h1.1, fun g => ?_⟩
    have h2 : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Adj g (g * s) :=
      (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨by simpa using h1.2, s, hs, Or.inl rfl⟩
    have h3 := C.valid h2
    simp only [κ]
    by_cases h4 : C g = 0
    · have h5 : C (g * s) ≠ 0 := fun h5 => h3 (h4.trans h5.symm)
      simp [h4, h5]
    · have h5 : C (g * s) = 0 := by omega
      simp [h4, h5]
  have hmul : ∀ x g : G, κ (g * x) = κ g * (κ 1 * κ x) := by
    intro x
    have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    have hsq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
    induction hx using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one, hsq, mul_one]
    | mul_right x _ y hy ih => intro g; rw [← mul_assoc, (hs y hy).2, (hs y hy).2, ih]; simp
    | mul_inv_cancel x _ y hy ih =>
      intro g; rw [(hs y hy).1, ← mul_assoc, (hs y hy).2, (hs y hy).2, ih]; simp
  refine ⟨⟨⟨fun g => κ 1 * κ g, Int.units_mul_self _⟩, fun x y => ?_⟩, ?_, ?_, ?_⟩
  · change κ 1 * κ (x * y) = κ 1 * κ x * (κ 1 * κ y)
    rw [hmul, mul_assoc]
  · change κ 1 * κ a = -1
    have := (hs a (by simp)).2 1
    rw [one_mul] at this
    rw [this, mul_neg, Int.units_mul_self]
  · change κ 1 * κ b = -1
    have := (hs b (by simp)).2 1
    rw [one_mul] at this
    rw [this, mul_neg, Int.units_mul_self]
  · change κ 1 * κ c = -1
    have := (hs c (by simp)).2 1
    rw [one_mul] at this
    rw [this, mul_neg, Int.units_mul_self]

/-- The number of points `exD`, `e ∈ E`. -/
lemma ncard_orbit [Finite G] (E D K : Subgroup G) (x : G) (hK : ∀ g, g ∈ K ↔ x⁻¹ * g * x ∈ D) :
    {p : G ⧸ D | ∃ e ∈ E, p = (e * x : G)}.ncard * Nat.card (K ⊓ E : Subgroup G) =
      Nat.card E := by
  rw [← Subgroup.relIndex_mul_card K E]
  congr 1
  let f : E → G ⧸ D := fun e => ((e.1 * x : G) : G ⧸ D)
  have hf : ∀ y z : E, f y = f z ↔ y⁻¹ * z ∈ K.subgroupOf E := by
    intro y z
    rw [Subgroup.mem_subgroupOf, hK, QuotientGroup.eq]
    simp only [mul_inv_rev, mul_assoc, Subgroup.coe_mul, Subgroup.coe_inv]
  let F : E ⧸ K.subgroupOf E → G ⧸ D :=
    Quotient.lift f fun y z h => (hf y z).2 (QuotientGroup.leftRel_apply.1 h)
  have hF : Function.Injective F := by
    intro y z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    exact fun h => QuotientGroup.eq.2 ((hf y z).1 h)
  have hr : Set.range F = {p : G ⧸ D | ∃ e ∈ E, p = (e * x : G)} := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨y.1, y.2, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨QuotientGroup.mk ⟨e, he⟩, rfl⟩
  rw [← hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hF, Subgroup.relIndex,
    Subgroup.index]

namespace Loop

variable {χ : G →* ℤˣ} [Finite G] (L : Loop a b c χ)
include L

/-- The number of points of the loop if `|ac|` is odd. -/
lemma ncard_loopPoints (hl : Odd (orderOf (a * c))) :
    (loopPoints a b c (Subgroup.closure {b, c})).ncard *
      Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) : Subgroup G) =
      2 * orderOf (turn a b c) := by
  set D : Subgroup G := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  let K : Subgroup G := D.comap (MulAut.conj a⁻¹).toMonoidHom
  have hK : ∀ g, g ∈ K ↔ a⁻¹ * g * a ∈ D := fun g => by
    simp [K, Subgroup.mem_comap]
  have h0 : Nat.card (loopGroup a b c) = 2 * orderOf (turn a b c) := by
    rw [odd_sq L.xc (Par.c_mem (a := a) (b := b)), L.toPar.even_loopGroup, Nat.card_zpowers]
  have h1 := ncard_orbit (loopGroup a b c) D D 1 (fun g => by simp)
  have h2 := ncard_orbit (loopGroup a b c) D K a hK
  have e1 : (D ⊓ loopGroup a b c) ⊓ χ.ker =
      Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) := by
    rw [← L.toPar.even_loopGroup, ← L.toPar.even_D, ← hD]
    ext g; simp only [Subgroup.mem_inf]; tauto
  have e2 : (K ⊓ loopGroup a b c) ⊓ χ.ker =
      Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) := by
    ext g
    have h3 : g ∈ Subgroup.zpowers (turn a b c) ↔ g ∈ loopGroup a b c ∧ χ g = 1 := by
      rw [← L.toPar.even_loopGroup]; rfl
    have h4 : ∀ g, g ∈ Subgroup.zpowers (b * c) ↔ g ∈ D ∧ χ g = 1 := fun g => by
      rw [← L.toPar.even_D]; rfl
    have h5 : χ (a * g * a) = χ g := by simp [L.xa]
    simp only [Subgroup.mem_inf, hK, L.toPar.ia, MonoidHom.mem_ker]
    constructor
    · rintro ⟨⟨h6, h7⟩, h8⟩
      have h9 := h3.2 ⟨h7, h8⟩
      exact ⟨L.toPar.odd_mem hl h9 ((h4 _).2 ⟨h6, h5.trans h8⟩), h9⟩
    · rintro ⟨h6, h7⟩
      refine ⟨⟨?_, (h3.1 h7).1⟩, (h3.1 h7).2⟩
      rw [L.toPar.a_inv h7 h6]
      exact D.inv_mem ((h4 _).1 h6).1
  rw [odd_sq L.xc (show c ∈ D ⊓ loopGroup a b c from ⟨hcD, Par.c_mem⟩), e1, h0] at h1
  rw [odd_sq L.toPar.xs (show a * b * a ∈ K ⊓ loopGroup a b c from ⟨(hK _).2 (by
    rw [L.toPar.ia]; simpa only [mul_assoc, L.toPar.aa, L.I.a2, mul_one] using hbD), Par.s_mem⟩),
    e2, h0] at h2
  have hU : loopPoints a b c D = {p : G ⧸ D | ∃ e ∈ loopGroup a b c, p = (e * 1 : G)} ∪
      {p : G ⧸ D | ∃ e ∈ loopGroup a b c, p = (e * a : G)} := by
    ext p
    rw [L.mem_loopPoints hbD]
    simp only [mul_one]
    constructor
    · rintro ⟨e, he, h | h⟩
      exacts [Or.inl ⟨e, he, h⟩, Or.inr ⟨e, he, h⟩]
    · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
      exacts [⟨e, he, Or.inl h⟩, ⟨e, he, Or.inr h⟩]
  have hdis : Disjoint {p : G ⧸ D | ∃ e ∈ loopGroup a b c, p = (e * 1 : G)}
      {p : G ⧸ D | ∃ e ∈ loopGroup a b c, p = (e * a : G)} := by
    rw [Set.disjoint_left]
    rintro p ⟨e, he, rfl⟩ ⟨e', he', h⟩
    have h3 := QuotientGroup.eq.1 h
    rw [mul_one, ← mul_assoc] at h3
    exact L.toPar.lemma1 L.even (Subgroup.mul_mem _ (Subgroup.inv_mem _ he) he') h3
  have h3 := Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _)
  rw [← hU] at h3
  rw [h3, add_mul]
  nlinarith

/-- `k/h ≥ 2`. -/
lemma two_mul_le : 2 * Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) :
    Subgroup G) ≤ orderOf (turn a b c) := by
  obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le (inf_le_right :
    Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) ≤ Subgroup.zpowers (turn a b c))
  rw [Nat.card_zpowers] at hq
  have hpos := orderOf_pos (turn a b c)
  rcases Nat.lt_or_ge q 2 with h | h
  swap
  · rw [hq, mul_comm]; exact Nat.mul_le_mul_left _ h
  exfalso
  have hq1 : q = 1 := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hq; omega
    · omega
  rw [hq1, mul_one] at hq
  have h1 : Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) =
      Subgroup.zpowers (turn a b c) :=
    Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [Nat.card_zpowers, ← hq])
  have h2 : turn a b c ∈ Subgroup.zpowers (b * c) := by
    have : turn a b c ∈ Subgroup.zpowers (turn a b c) := Subgroup.mem_zpowers _
    rw [← h1] at this; exact this.1
  have h3 : turn a b c ∈ Subgroup.closure {b, c} := by
    rw [← L.toPar.even_D] at h2; exact h2.1
  -- then `a ∈ D`
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have h4 : a = b * (turn a b c * c) * b := by
    have : turn a b c * c = b * a * b := by
      rw [← L.braid, turn, mul_assoc _ c c, L.I.c2, mul_one]
    rw [this]; simp only [mul_assoc, L.toPar.bb, L.I.b2, mul_one]
  have h5 : a ∈ Subgroup.closure {b, c} := by
    rw [h4]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hbD (Subgroup.mul_mem _ h3 hcD)) hbD
  exact L.toPar.lemma1 L.even (Subgroup.one_mem _) (by rwa [one_mul])

end Loop

/-- What the hypotheses of the theorems give. -/
lemma exists_loop [Finite G] (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) : ∃ χ, Loop a b c χ := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← sq, ← hx, pow_orderOf_eq_one], fun h => by simp [h] at hx⟩
  have I : Invs a b c := ⟨(sq a ha).1, (sq b hb).1, (sq c hc).1, (sq a ha).2, (sq b hb).2,
    (sq c hc).2, hab, hac, hbc⟩
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have braid : a * b * a = b * a * b := by
    have : (a * b * a) * (b * a * b) = 1 := by
      rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [eq_inv_of_mul_eq_one_left this]
    simp [ia, ib, mul_assoc]
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  exact ⟨χ, ⟨I, braid, hgen, xa, xb, xc⟩, hv⟩

/-- **Theorem J.** `G` is a finite group generated by distinct involutions `a, b, c` with
`(ab)³ = 1` whose Cayley graph is bipartite, and `v = |G/⟨b,c⟩|` is even. Let `t = abac` and
`k = |t|`. Then the `4k` elements on the closed walk `(abac)ᵏ` are distinct, toggling the walk in
the 2-factor of the `b`- and `c`-edges gives a 2-factor, and the number of its cycles on the points
of the walk is `gcd(k, 1 + u' - u)`. If `|ac|` is odd this number is one, and the walk visits
`2k/h` points, with `h = |⟨bc⟩ ∩ ⟨t⟩|` and `k/h ≥ 2`. -/
theorem theoremJ {G : Type u} [Group G] [Finite G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (j j' : ℕ) (u u' : ℤ)
    (hj : IsLeast {n : ℕ | 1 ≤ n ∧ (b * c) ^ n ∈ Subgroup.zpowers (turn a b c)} j)
    (hj' : IsLeast {n : ℕ | 1 ≤ n ∧ a * (c * b) ^ n * a ∈ Subgroup.zpowers (turn a b c)} j')
    (hu : turn a b c ^ u = (b * c) ^ j) (hu' : turn a b c ^ u' = a * (c * b) ^ j' * a) :
    Function.Injective (fun p : Fin (orderOf (turn a b c)) × Fin 4 =>
      turn a b c ^ (p.1 : ℕ) * ![1, a, a * b, a * b * a] p.2) ∧
    (∀ g, ((toggled a b c).neighborSet g).ncard = 2) ∧
    (loopCycles a b c (Subgroup.closure {b, c})).ncard =
      Int.gcd (orderOf (turn a b c)) (1 + u' - u) ∧
    (Odd (orderOf (a * c)) →
      (loopCycles a b c (Subgroup.closure {b, c})).ncard = 1 ∧
      (loopPoints a b c (Subgroup.closure {b, c})).ncard *
        Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) : Subgroup G) =
        2 * orderOf (turn a b c) ∧
      2 * Nat.card (Subgroup.zpowers (b * c) ⊓ Subgroup.zpowers (turn a b c) : Subgroup G) ≤
        orderOf (turn a b c)) := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have X : Loop.Exps a b c j j' := ⟨hj, hj'⟩
  refine ⟨?_, ?_, L.ncard_eq_gcd X hu hu', fun hl =>
    ⟨by rw [L.ncard_eq_gcd X hu hu', L.gcd_eq_one X hl hu hu'], L.ncard_loopPoints hl,
      L.two_mul_le⟩⟩
  · have e1 : ∀ i : ℕ, turn a b c ^ i ∈ loopGroup a b c := fun i =>
      L.toPar.mem_loopGroup'.2 ⟨i, Or.inl rfl⟩
    have e2 : ∀ i : ℕ, turn a b c ^ i * a * b * a ∈ loopGroup a b c := fun i =>
      L.toPar.mem_loopGroup'.2 ⟨i, Or.inr rfl⟩
    have x1 : ∀ i : ℕ, χ (turn a b c ^ i) = 1 := fun i => by rw [map_pow, L.toPar.xt, one_pow]
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    have hE : ∀ i : ℕ, turn a b c ^ i * (a * b) ∉ loopGroup a b c := fun i h => by
      have := L.l2 (e1 i) (Subgroup.subset_closure (by simp : b ∈ ({b, c} : Set G)))
      exact this (by rwa [mul_assoc])
    have hinj : ∀ (i i' : Fin (orderOf (turn a b c))) (x : G),
        turn a b c ^ (i : ℕ) * x = turn a b c ^ (i' : ℕ) * x → i = i' := fun i i' x h =>
      Fin.ext (pow_injOn_Iio_orderOf i.2 i'.2 (mul_right_cancel h))
    rintro ⟨i, r⟩ ⟨i', r'⟩ h
    have hχ := congrArg χ h
    fin_cases r <;> fin_cases r' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, map_mul, x1, L.xa,
        L.xb, mul_one, mul_neg, neg_neg, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h hχ <;>
      first
        | exact absurd hχ (by decide)
        | rw [hinj i i' _ h]
        | (rw [hinj i i' 1 (by simpa using h)])
        | (exfalso; exact hE i' (by rw [← h]; exact e1 i))
        | (exfalso; exact hE i (by rw [h]; exact e1 i'))
        | (exfalso; exact L.la (e1 i) (by rw [h]; simpa only [mul_assoc] using e2 i'))
        | (exfalso; exact L.la (e1 i') (by rw [← h]; simpa only [mul_assoc] using e2 i))
  · intro g
    rw [L.toggled_eq]
    apply L.I.isCycles L.valid
    by_cases h : a = loopCol a b c g
    · exact ⟨_, L.I.adj L.valid (s := b) (by simp) g (h ▸ L.I.ab.symm)⟩
    · exact ⟨_, L.I.adj L.valid (s := a) (by simp) g h⟩

/-- If toggling the loop leaves one cycle through its points, a forest that joins everything gives a
Hamilton cycle. -/
theorem Loop.hamiltonian [Fintype G] [DecidableEq G] {χ : G →* ℤˣ} (L : Loop a b c χ)
    (hone : (loopCycles a b c (Subgroup.closure {b, c})).ncard = 1)
    (S : Finset G) (hS : JoinsAll a b (loopPoints a b c (Subgroup.closure {b, c})) S)
    (hcard : 2 * S.card + (loopPoints a b c (Subgroup.closure {b, c})).ncard =
      Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  set D : Subgroup G := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  obtain ⟨C, hC⟩ := Set.ncard_eq_one.1 hone
  let Z : Finset (G ⧸ D) := (Set.toFinite (loopPoints a b c D)).toFinset
  have hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c D := fun p => by simp [Z]
  have hZc : (Z : Set (G ⧸ D)) = loopPoints a b c D := by ext p; simp [hZ]
  have hrZ : ∀ g g' : G, (g : G ⧸ D) ∈ Z → (g' : G ⧸ D) ∈ Z →
      (fac a b c (loopCol a b c)).Reachable g g' := by
    intro g g' hg hg'
    have h1 : (toggled a b c).connectedComponentMk g ∈ loopCycles a b c D :=
      ⟨g, rfl, (hZ _).1 hg⟩
    have h2 : (toggled a b c).connectedComponentMk g' ∈ loopCycles a b c D :=
      ⟨g', rfl, (hZ _).1 hg'⟩
    rw [hC, Set.mem_singleton_iff] at h1 h2
    have := SimpleGraph.ConnectedComponent.eq.1 (h1.trans h2.symm)
    rwa [L.toggled_eq] at this
  have hout : ∀ g : G, (g : G ⧸ D) ∉ Z → loopCol a b c g = a := by
    intro g hg
    rw [hZ, L.mem_loopPoints hbD] at hg
    push Not at hg
    have h1 : g ∉ loopGroup a b c := fun h => (hg g h).1 rfl
    have h2 : g * a ∉ loopGroup a b c := fun h => (hg _ h).2 (by
      rw [mul_assoc, L.I.a2, mul_one])
    simp [loopCol, h1, h2]
  have hG : HardCase.Good a b c (Z : Set (G ⧸ D)) ∅ (loopCol a b c) := by
    refine ⟨L.valid, fun g => ?_, fun g => ?_, hrZ, by simp, fun g => ?_⟩
    · by_cases hg : (g : G ⧸ D) ∈ Z
      · exact hrZ _ _ hg (by rwa [QuotientGroup.mk_mul_of_mem _ hbD])
      · exact L.step (by simp) (by rw [hout g hg]; exact L.I.ab.symm)
    · by_cases hg : (g : G ⧸ D) ∈ Z
      · exact hrZ _ _ hg (by rwa [QuotientGroup.mk_mul_of_mem _ hcD])
      · exact L.step (by simp) (by rw [hout g hg]; exact L.I.ac.symm)
    · have key : ∀ e ∈ loopGroup a b c, (e : G ⧸ D) ∈ Z ∧ ((e * a : G) : G ⧸ D) ∈ Z :=
        fun e he => ⟨(hZ _).2 ((L.mem_loopPoints hbD).2 ⟨e, he, Or.inl rfl⟩),
          (hZ _).2 ((L.mem_loopPoints hbD).2 ⟨e, he, Or.inr rfl⟩)⟩
      by_cases h1 : g ∈ loopGroup a b c
      · exact Or.inr fun R hR => hR.1 _ (key g h1).1 _ (key g h1).2
      by_cases h2 : g * a ∈ loopGroup a b c
      · refine Or.inr fun R hR => hR.1 _ ?_ _ (key _ h2).1
        have := (key _ h2).2
        rwa [mul_assoc, L.I.a2, mul_one] at this
      · exact Or.inl (by simp [loopCol, h1, h2])
  refine Hex.hamiltonian (D := D) ⟨L.I.a2, L.I.b2, L.braid, hbD⟩ L.I hD ?_ hG (S := S) ?_ ?_
  · exact ⟨_, (hZ _).2 ⟨0, Or.inl rfl⟩⟩
  · rw [hZc]; exact hS
  · rw [← Set.ncard_coe_finset Z, hZc]; exact hcard

/-- The exponents of Theorem J exist. -/
lemma Loop.exists_exps [Finite G] {χ : G →* ℤˣ} (L : Loop a b c χ) :
    ∃ j j', ∃ u u' : ℤ, Loop.Exps a b c j j' ∧ turn a b c ^ u = (b * c) ^ j ∧
      turn a b c ^ u' = a * (c * b) ^ j' * a := by
  have hk := orderOf_pos (b * c)
  have hk' := orderOf_pos (c * b)
  obtain ⟨j, hj⟩ : ∃ j, IsLeast {n : ℕ | 1 ≤ n ∧ (b * c) ^ n ∈
      Subgroup.zpowers (turn a b c)} j :=
    BddBelow.exists_isLeast_of_nonempty (OrderBot.bddBelow _)
      ⟨orderOf (b * c), hk, by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  obtain ⟨j', hj'⟩ : ∃ j, IsLeast {n : ℕ | 1 ≤ n ∧ a * (c * b) ^ n * a ∈
      Subgroup.zpowers (turn a b c)} j :=
    BddBelow.exists_isLeast_of_nonempty (OrderBot.bddBelow _)
      ⟨orderOf (c * b), hk', by rw [pow_orderOf_eq_one, mul_one, L.I.a2]; exact Subgroup.one_mem _⟩
  have X : Loop.Exps a b c j j' := ⟨hj, hj'⟩
  obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.1 hj.1.2
  obtain ⟨u', hu'⟩ := Subgroup.mem_zpowers_iff.1 hj'.1.2
  exact ⟨j, j', u, u', X, hu, hu'⟩

/-- **Corollary 1.** Let the Cayley graph be bipartite, `v` even and `|ac|` odd. If contracting the
points of the loop leaves a forest of `(v - |Z|)/2` triples that joins everything, there is a
Hamilton cycle. -/
theorem corollaryJ1 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) (hl : Odd (orderOf (a * c)))
    (S : Finset G) (hS : JoinsAll a b (loopPoints a b c (Subgroup.closure {b, c})) S)
    (hcard : 2 * S.card + (loopPoints a b c (Subgroup.closure {b, c})).ncard =
      Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  obtain ⟨j, j', u, u', X, hu, hu'⟩ := L.exists_exps
  exact L.hamiltonian (by rw [L.ncard_eq_gcd X hu hu', L.gcd_eq_one X hl hu hu']) S hS hcard

end HardCase

#print axioms HardCase.theoremJ
#print axioms HardCase.corollaryJ1
