import ShortRel.Odd
import ShortRel.Few

/-! The two families of `lovasz/SHORT_RELATIONS.md`: `aba` inverts `c(ab)c`, or commutes with it. -/

namespace ShortRel

open HardCase

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- An involution in the centre that is not in `D` pairs the points off. -/
lemma even_points [Finite G] {D : Subgroup G} {z : G} (hz : z * z = 1) (hc : ∀ g, z * g = g * z)
    (hD : z ∉ D) : Even (Nat.card (G ⧸ D)) := by
  classical
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  rw [← ZMod.natCast_eq_zero_iff_even, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.cast_card]
  refine Finset.sum_involution (fun p _ => z • p) (fun p _ => by decide) (fun p _ _ h => ?_)
    (fun _ _ => Finset.mem_univ _) (fun p _ => by rw [smul_smul, hz, one_smul])
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have h1 := QuotientGroup.eq.1 (show ((g : G) : G ⧸ D) = (z * g : G) from h.symm)
  rw [hc, inv_mul_cancel_left] at h1
  exact hD h1

/-- If an odd power of `z` is in `D`, the number of cosets of `⟨z⟩ ∩ D` in `⟨z⟩` is odd. -/
lemma odd_index [Finite G] {D N : Subgroup G} {z : G} (hN : N = Subgroup.zpowers z) {j : ℤ}
    (h : z ^ (1 - 2 * j) ∈ D) : Odd (Nat.card (N ⧸ D.subgroupOf N)) := by
  subst hN
  set N : Subgroup G := Subgroup.zpowers z
  have hcomm : ∀ x y : N, x * y = y * x := fun x y => by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 x.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 y.2
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  have : (D.subgroupOf N).Normal := ⟨fun n hn g => by
    rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N ⧸ D.subgroupOf N) 2 hodd.two_dvd
  have h1 : x ^ (1 - 2 * j) = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 y.2
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.coe_zpow, ← hm, ← zpow_mul, mul_comm, zpow_mul]
    exact D.zpow_mem h m
  have h2 : x ^ (2 : ℤ) = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    exact_mod_cast this
  have h3 : x = 1 := by
    rw [zpow_sub, zpow_mul, h2, one_zpow, inv_one, mul_one, zpow_one] at h1
    exact h1
  rw [h3, orderOf_one] at hx
  exact absurd hx (by decide)

/-- Exponents: `p = 2` or `p = 4`. -/
lemma exponent {p : ℕ} (hp : p = 2 ∨ p = 4) {i : ℕ} (h : ¬ 2 * p ∣ i) :
    ∃ k m, i * k = p + 2 * p * m := by
  rcases hp with rfl | rfl
  · have : i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases this with h | h | h
    exacts [⟨2, 2 * (i / 4), by omega⟩, ⟨1, i / 4, by omega⟩, ⟨2, 2 * (i / 4) + 1, by omega⟩]
  · have : i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨ i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 := by
      omega
    rcases this with h | h | h | h | h | h | h
    exacts [⟨4, 4 * (i / 8), by omega⟩, ⟨2, 2 * (i / 8), by omega⟩,
      ⟨4, 4 * (i / 8) + 1, by omega⟩, ⟨1, i / 8, by omega⟩, ⟨4, 4 * (i / 8) + 2, by omega⟩,
      ⟨2, 2 * (i / 8) + 1, by omega⟩, ⟨4, 4 * (i / 8) + 3, by omega⟩]

lemma pow_exponent {t : G} {p : ℕ} (ht : t ^ (2 * p) = 1) {i k m : ℕ}
    (h : i * k = p + 2 * p * m) : (t ^ i) ^ k = t ^ p := by
  rw [← pow_mul, h, pow_add, pow_mul, ht, one_pow, mul_one]

lemma conj_pow (h : a * a = 1) (x : G) (k : ℕ) : (a * x * a) ^ k = a * x ^ k * a := by
  have : a⁻¹ = a := inv_eq_of_mul_eq_one_left h
  have := _root_.conj_pow (a := a) (b := x) (i := k)
  rwa [‹a⁻¹ = a›] at this

/-- The square of a group element acts on the cosets of `D` as an even permutation. If it is an
involution without fixed cosets, the number of cosets is a multiple of 4. -/
lemma four_dvd [Finite G] {D : Subgroup G} {y z : G} (hy : z = y ^ 2) (hz : z * z = 1)
    (hc : ∀ g, z * g = g * z) (hD : z ∉ D) : 4 ∣ Nat.card (G ⧸ D) := by
  classical
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  let f := MulAction.toPermHom G (G ⧸ D)
  have h2 : f z ^ 2 = 1 := by rw [← map_pow, pow_two, hz, map_one]
  have h0 : Fintype.card (Function.fixedPoints (f z)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have h1 := QuotientGroup.eq.1 (show ((g : G) : G ⧸ D) = (z * g : G) from hp.symm)
    rw [hc, inv_mul_cancel_left] at h1
    exact hD h1
  have h3 := Equiv.Perm.sign_of_pow_two_eq_one h2
  have h4 : Equiv.Perm.sign (f z) = 1 := by
    rw [hy, map_pow, map_pow, Int.units_sq]
  rw [h0, h4, Nat.sub_zero] at h3
  have h5 : Even (Fintype.card (G ⧸ D) / 2) := by
    by_contra h
    rw [(Nat.not_even_iff_odd.1 h).neg_one_pow] at h3
    exact absurd h3 (by decide)
  have h6 := even_points hz hc hD
  rw [Nat.card_eq_fintype_card] at h6 ⊢
  obtain ⟨i, hi⟩ := h5
  obtain ⟨j, hj⟩ := h6
  omega

/-- **The number of points stays even.** If `(abac)^p` commutes with `ab`, `p` is even, and the
number of points is even, then so is the number of points of the quotient by `(abac)^p`. -/
theorem even_quot [Finite G] (L : Loop a b c χ) {p : ℕ}
    (hp : Even p) (hq : Commute (turn a b c ^ p) (a * b)) :
    Even (Nat.card (G ⧸ big a b c p)) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have P := L.toPar
  have hq' : Commute (turn a b c ^ (2 * p)) (a * b) := by
    rw [mul_comm, pow_mul]; exact hq.pow_left 2
  obtain ⟨H₁, _, φ₁, F₁⟩ := exists_Q P hq
  obtain ⟨H, _, φ, F⟩ := exists_Q P hq'
  have : Finite H := Finite.of_surjective φ F.surj
  have : Finite H₁ := Finite.of_surjective φ₁ F₁.surj
  set z := turn a b c ^ p with hz
  have hzD : φ z ∉ (Subgroup.closure {b, c}).map φ := by
    rintro ⟨d, hd, h⟩
    have h1 : d⁻¹ * z ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h]; simp
    rw [F.ker, core, mul_comm 2 p, pow_mul, ← hz] at h1
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
    have h2 : z ^ (1 - 2 * j) = d := by
      rw [zpow_sub, zpow_one, zpow_mul]
      have : z ^ (2 : ℤ) = z ^ 2 := by exact_mod_cast rfl
      rw [this, hj]; group
    have h3 := odd_index (D := Subgroup.closure {b, c}) (N := φ₁.ker) (z := z) F₁.ker
      (j := j) (by rw [h2]; exact hd)
    have h4 := card_points (D := Subgroup.closure {b, c}) F₁.surj
    rw [card_quot F₁] at h4
    exact Nat.not_even_iff_odd.2 (h4 ▸ hodd.mul h3) L.even
  have hzz : φ z * φ z = 1 := by
    have : z * z ∈ φ.ker := by
      rw [F.ker, hz, ← pow_add, ← two_mul]; exact Subgroup.mem_zpowers _
    rw [← map_mul]; exact this
  have hzi : (φ z)⁻¹ = φ z := inv_eq_of_mul_eq_one_left hzz
  have hzc : ∀ g : H, φ z * g = g * φ z := by
    intro g
    obtain ⟨g, rfl⟩ := F.surj g
    have hs : ∀ x : G, x * x = 1 → x * z * x = z⁻¹ → φ z * φ x = φ x * φ z := by
      intro x hx h
      have h1 : z * x = x * z⁻¹ := by rw [← h]; simp only [← mul_assoc, hx, one_mul]
      rw [← map_mul, h1, map_mul, map_inv, hzi]
    have hcore : z ∈ core a b c p := Subgroup.mem_zpowers _
    refine P.left_ind (fun g => φ z * φ g = φ g * φ z) (by simp) ?_ ?_ ?_ g
    · intro g h
      have := hs a P.I.a2 (core_a P hq hcore)
      rw [map_mul, ← mul_assoc, this, mul_assoc, h, mul_assoc]
    · intro g h
      have := hs b P.I.b2 (core_b P hq hcore)
      rw [map_mul, ← mul_assoc, this, mul_assoc, h, mul_assoc]
    · intro g h
      have := hs c P.I.c2 (P.c_inv (core_le p hcore))
      rw [map_mul, ← mul_assoc, this, mul_assoc, h, mul_assoc]
  have h4 : 4 ∣ Nat.card (H ⧸ (Subgroup.closure {b, c}).map φ) := by
    obtain ⟨k, hk⟩ := hp
    refine four_dvd (y := φ (turn a b c ^ k)) ?_ hzz hzc hzD
    rw [← map_pow, ← pow_mul, hz, hk, mul_two]
  rw [card_quot F] at h4
  -- the points of the two quotients are 2 to 1
  have hJK : big a b c (2 * p) ≤ big a b c p := by
    rw [big, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · rw [mul_comm, pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) 2
  have hzK : z ∈ big a b c p := Subgroup.subset_closure (by simp [hz, turn])
  have hmem : ∀ g, g ∈ big a b c (2 * p) ↔ φ g ∈ (Subgroup.closure {b, c}).map φ :=
    fun g => (mem_big F).symm
  have h5 : (big a b c (2 * p)).relIndex (big a b c p) = 2 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_two_iff']
    refine ⟨⟨z, hzK⟩, fun ⟨g, hg⟩ => ?_⟩
    simp only [Subgroup.mem_subgroupOf, hmem, map_mul, Subgroup.coe_mul]
    have h6 : φ g ∈ (Subgroup.closure {b, c}).map φ ∨ φ z * φ g ∈ (Subgroup.closure {b, c}).map φ := by
      have key : ∀ x ∈ ({b, c, z} : Set G), φ x ∈ (Subgroup.closure {b, c}).map φ ∨
          φ z * φ x ∈ (Subgroup.closure {b, c}).map φ := by
        rintro x (rfl | rfl | rfl)
        · exact Or.inl (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp)))
        · exact Or.inl (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp)))
        · exact Or.inr (by rw [hzz]; exact Subgroup.one_mem _)
      refine Subgroup.closure_induction (p := fun x _ => φ x ∈ (Subgroup.closure {b, c}).map φ ∨
        φ z * φ x ∈ (Subgroup.closure {b, c}).map φ) key ?_ ?_ ?_ hg
      · exact Or.inl (by rw [map_one]; exact Subgroup.one_mem _)
      · intro x y _ _ hx hy
        rw [map_mul]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact Or.inl (Subgroup.mul_mem _ hx hy)
        · right; rw [← mul_assoc, hzc, mul_assoc]; exact Subgroup.mul_mem _ hx hy
        · right; rw [← mul_assoc]; exact Subgroup.mul_mem _ hx hy
        · left
          have := Subgroup.mul_mem _ hx hy
          rwa [hzc, mul_assoc, ← mul_assoc (φ z), hzz, one_mul] at this
      · intro x _ hx
        rw [map_inv]
        rcases hx with hx | hx
        · exact Or.inl (Subgroup.inv_mem _ hx)
        · right
          have := Subgroup.inv_mem _ hx
          rwa [mul_inv_rev, hzi, ← hzc] at this
    have h7 : ¬ (φ g ∈ (Subgroup.closure {b, c}).map φ ∧
        φ z * φ g ∈ (Subgroup.closure {b, c}).map φ) := fun h =>
      hzD ((Subgroup.mul_mem_cancel_right _ h.1).1 h.2)
    unfold Xor
    tauto
  have h6 := Subgroup.relIndex_mul_index hJK
  rw [h5] at h6
  have e1 : (big a b c (2 * p)).index = Nat.card (G ⧸ big a b c (2 * p)) := rfl
  have e2 : (big a b c p).index = Nat.card (G ⧸ big a b c p) := rfl
  rw [e1, e2] at h6
  obtain ⟨i, hi⟩ := h4
  obtain ⟨j, hj⟩ := hodd
  omega

/-- `aba` inverts `c(ab)c`, for a parity and an even number of points. -/
theorem inverting_aux [Fintype G] [DecidableEq G] (L : Loop a b c χ)
    (hq : Commute (turn a b c ^ 2) (a * b)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have P := L.toPar
  have hev := even_quot L (by decide) hq
  obtain ⟨H, _, φ, F⟩ := exists_Q P hq
  have : Finite H := Finite.of_surjective φ F.surj
  have : Fintype H := Fintype.ofFinite H
  rw [← card_quot F] at hev
  obtain ⟨χ', P'⟩ := par_quot P F (by decide) hev
  have ht := turn_pow F
  rw [map_D] at hev
  have haD : φ a ∉ Subgroup.closure {φ b, φ c} := by
    simpa using P'.lemma1 hev (e := 1) (Subgroup.one_mem _)
  set D' := Subgroup.closure {φ b, φ c} with hD'
  have hbD : φ b ∈ D' := Subgroup.subset_closure (by simp)
  have hcD : φ c ∈ D' := Subgroup.subset_closure (by simp)
  have hodd2 : ∀ {i : ℕ}, ¬ 2 ∣ i → turn (φ a) (φ b) (φ c) ^ i = turn (φ a) (φ b) (φ c) := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = 2 * m + 1 := ⟨i / 2, by omega⟩
    rw [pow_succ, pow_mul, ht, one_pow, one_mul]
  have tD : turn (φ a) (φ b) (φ c) ∉ D' := fun h => by
    rw [turn, P'.braid, Subgroup.mul_mem_cancel_right _ hcD, Subgroup.mul_mem_cancel_right _ hbD,
      Subgroup.mul_mem_cancel_left _ hbD] at h
    exact haD h
  -- `abac = caba`
  have h8 : φ a * φ b * φ a * φ c = φ c * (φ a * φ b * φ a) := by
    have h1 : turn (φ a) (φ b) (φ c) = (turn (φ a) (φ b) (φ c))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_two]; exact ht)
    rw [turn] at h1
    conv_lhs => rw [h1]
    simp only [mul_inv_rev, P'.ia, P'.ib, P'.ic, mul_assoc]
  have hex : Hex (φ a) (φ b) D' := ⟨P'.I.a2, P'.I.b2, P'.braid, hbD⟩
  have n1 : ((1 : H) : H ⧸ D') ≠ (φ a : H) := fun h => haD (by simpa using QuotientGroup.eq.1 h)
  have n2 : ((1 : H) : H ⧸ D') ≠ (φ b * φ a : H) := fun h => haD (by
    have := QuotientGroup.eq.1 h
    rwa [inv_one, one_mul, Subgroup.mul_mem_cancel_left _ hbD] at this)
  have hsm : ∀ x y z : H, (y : H ⧸ D') = z → ((x * y : H) : H ⧸ D') = (x * z : H) :=
    fun x y z h => congrArg (x • ·) h
  have paba : ((φ a * φ b * φ a : H) : H ⧸ D') = (φ b * φ a : H) := by simpa using hex.paba 1
  have n3 : ((φ a : H) : H ⧸ D') ≠ (φ b * φ a : H) := fun h => n2 (by
    have := hsm (φ a) _ _ h
    rwa [P'.I.a2, ← mul_assoc, paba] at this)
  have hcba : ((φ c * (φ b * φ a) : H) : H ⧸ D') = (φ b * φ a : H) := by
    have h1 := hsm (φ c) _ _ paba
    rw [← h1, ← h8, QuotientGroup.mk_mul_of_mem _ hcD, paba]
  have tB : φ a * turn (φ a) (φ b) (φ c) * φ a ∉ D' := by
    -- otherwise there are exactly three points
    intro h
    have h' : φ a * (φ c * φ a) ∈ D' := by
      have e : φ a * turn (φ a) (φ b) (φ c) * φ a = φ b * (φ a * (φ c * φ a)) := by
        simp only [turn, mul_assoc, P'.aa]
      rwa [e, Subgroup.mul_mem_cancel_left _ hbD] at h
    have hca : ((φ c * φ a : H) : H ⧸ D') = (φ a : H) := by
      refine (QuotientGroup.eq.2 ?_).symm
      rwa [P'.ia]
    let Y : Finset (H ⧸ D') := {((1 : H) : H ⧸ D'), (φ a : H ⧸ D'), ((φ b * φ a : H) : H ⧸ D')}
    have hY : ∀ x, x ∈ Y ↔ x = ((1 : H) : H ⧸ D') ∨ x = (φ a : H) ∨
        x = ((φ b * φ a : H) : H ⧸ D') := fun x => by simp [Y]
    have hun : Y = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      refine P'.left_ind (fun g => (g : H ⧸ D') ∈ Y) ((hY _).2 (Or.inl rfl)) ?_ ?_ ?_ g
      · intro g hg
        rw [hY] at hg ⊢
        rcases hg with hg | hg | hg <;> rw [hsm _ _ _ hg]
        · right; left; rw [mul_one]
        · left; rw [P'.I.a2]
        · right; right; rw [← mul_assoc]; exact paba
      · intro g hg
        rw [hY] at hg ⊢
        rcases hg with hg | hg | hg <;> rw [hsm _ _ _ hg]
        · left; exact QuotientGroup.mk_mul_of_mem 1 hbD ▸ by simp
        · right; right; rfl
        · right; left; rw [P'.bb]
      · intro g hg
        rw [hY] at hg ⊢
        rcases hg with hg | hg | hg <;> rw [hsm _ _ _ hg]
        · left; exact QuotientGroup.mk_mul_of_mem 1 hcD ▸ by simp
        · right; left; exact hca
        · right; right; exact hcba
    have hcard : Y.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩
    rw [hun, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcard
    rw [hcard] at hev
    exact absurd hev (by decide)
  have hA : ∀ i : ℕ, turn (φ a) (φ b) (φ c) ^ i ∈ D' → 2 ∣ i := fun i hi => by
    by_contra h; rw [hodd2 h] at hi; exact tD hi
  have hB : ∀ i : ℕ, φ a * turn (φ a) (φ b) (φ c) ^ i * φ a ∈ D' → 2 ∣ i := fun i hi => by
    by_contra h; rw [hodd2 h] at hi; exact tB hi
  have hn := ncard_points P' hev two_pos ht hA hB
  let Z := (Set.toFinite (loopPoints (φ a) (φ b) (φ c) D')).toFinset
  have hZm : ∀ p, p ∈ Z ↔ p ∈ loopPoints (φ a) (φ b) (φ c) D' := fun p => by simp [Z]
  have hZ : (Z : Set _) = loopPoints (φ a) (φ b) (φ c) D' := by ext p; exact hZm p
  have hZc : Z.card = 4 := by rw [← Set.ncard_coe_finset, hZ, hn]; norm_num
  let r := φ b * φ c * φ b
  have hrD : r ∈ D' := Subgroup.mul_mem _ (Subgroup.mul_mem _ hbD hcD) hbD
  have hcr : φ c = φ b * r * φ b := by simp only [r, mul_assoc, P'.bb, P'.I.b2, mul_one]
  have S : TheoremD.Setting (φ a) (φ b) r D' := by
    refine ⟨P'.I.a2, P'.I.b2, ?_, P'.braid, ?_, ?_, ?_, haD⟩
    · simp only [r, mul_assoc, P'.bb, P'.cc, P'.I.b2]
    · have e1 : φ b * (φ a * φ b * φ a * φ c) * φ b = φ a * r := by
        rw [P'.braid]; simp only [r, mul_assoc, P'.bb]
      have e2 : φ b * (φ c * (φ a * φ b * φ a)) * φ b = r * φ a := by
        rw [P'.braid]; simp only [r, mul_assoc, P'.I.b2, mul_one]
      rw [← e1, ← e2, h8]
    · rw [eq_top_iff, ← P'.gen, Subgroup.closure_le]
      have mb : φ b ∈ Subgroup.closure ({φ a, φ b, r} : Set H) := Subgroup.subset_closure (by simp)
      have mr : r ∈ Subgroup.closure ({φ a, φ b, r} : Set H) := Subgroup.subset_closure (by simp)
      rintro x (h | h | h)
      · rw [h]; exact Subgroup.subset_closure (by simp)
      · rw [h]; exact mb
      · rw [h, hcr]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ mb mr) mb
    · apply le_antisymm
      · rw [hD', Subgroup.closure_le]
        have mb : φ b ∈ Subgroup.closure ({φ b, r} : Set H) := Subgroup.subset_closure (by simp)
        have mr : r ∈ Subgroup.closure ({φ b, r} : Set H) := Subgroup.subset_closure (by simp)
        rintro x (h | h)
        · rw [h]; exact mb
        · rw [h, hcr]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ mb mr) mb
      · rw [Subgroup.closure_le]
        rintro x (h | h) <;> rw [h]
        exacts [hbD, hrD]
  have z0 : ((1 : H) : H ⧸ D') ∈ Z := (hZm _).2 ⟨0, Or.inl (by simp)⟩
  have z1 : ((φ a : H) : H ⧸ D') ∈ Z := (hZm _).2 ⟨0, Or.inr (Or.inl (by simp))⟩
  have z2 : ((φ b * φ a : H) : H ⧸ D') ∈ Z :=
    (hZm _).2 ⟨0, Or.inr (Or.inr (Or.inr (by simp only [pow_zero, one_mul]; exact paba.symm)))⟩
  have hin : (1 : H) ∈ TheoremD.inner (φ a) (φ b) D' Z := by
    rw [TheoremD.mem_inner]; simpa using ⟨z0, z1, z2⟩
  have hnb : ∀ x ∈ Z, ∃ h : H, (h : H ⧸ D') = x ∧ ((h * φ a : H) : H ⧸ D') ∈ Z := by
    intro x hx
    obtain ⟨i, h | h | h | h⟩ := (hZm x).1 hx
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inl (by rw [mul_assoc, P'.I.a2, mul_one])⟩⟩
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inr (Or.inr (Or.inl (by
        rw [mul_assoc _ (φ a) (φ a), P'.I.a2, mul_one])))⟩⟩
  obtain ⟨T, hT, hTc⟩ := diamond_forest S Z (Or.inr (.of_four hZc ⟨1, hin⟩ hnb)) (by
    rw [hZc, ← Nat.card_eq_fintype_card, add_assoc]; exact hev.add_odd (by decide))
  rw [hZ] at hT
  have e := map_D (b := b) (c := c) φ
  refine hamilton_of_quotient L hq φ F.surj F.ker hB (S := T) ?_ ?_
  · rw [e]; exact hT
  · rw [e, ← hD', hn, ← hTc, hZc]; norm_num

/-- `aba` commutes with `c(ab)c`, for a parity and an even number of points. -/
theorem commuting_aux [Fintype G] [DecidableEq G] (L : Loop a b c χ)
    (hs : turn a b c ^ 2 * (a * b) = b * a * turn a b c ^ 2)
    (hd : 30 ≤ degree a b c 4 ∨ 13 ≤ degree a b c 4 ∧
      ∃ k : ℕ, Odd k ∧ (b * c) ^ k ∈ Subgroup.zpowers ((a * b * a * c) ^ 4)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have P := L.toPar
  have hq : Commute (turn a b c ^ 4) (a * b) := by
    have e : turn a b c ^ 4 = turn a b c ^ 2 * turn a b c ^ 2 := by rw [← pow_add]
    have h1 : a * b * (b * a) = 1 := by simp only [mul_assoc, P.bb, P.I.a2]
    have h2 : b * a * (a * b) = 1 := by simp only [mul_assoc, P.aa, P.I.b2]
    have h3 : turn a b c ^ 2 * (b * a) = a * b * turn a b c ^ 2 := by
      calc turn a b c ^ 2 * (b * a) = a * b * (b * a * turn a b c ^ 2) * (b * a) := by
            rw [← mul_assoc (a * b), h1, one_mul]
        _ = a * b * turn a b c ^ 2 * (a * b * (b * a)) := by rw [← hs]; simp only [mul_assoc]
        _ = _ := by rw [h1, mul_one]
    change turn a b c ^ 4 * (a * b) = a * b * turn a b c ^ 4
    rw [e, mul_assoc, hs, ← mul_assoc, h3, mul_assoc]
  have hev := even_quot L (by decide) hq
  obtain ⟨H, _, φ, F⟩ := exists_Q P hq
  have : Finite H := Finite.of_surjective φ F.surj
  rw [← card_quot F] at hev
  obtain ⟨χ', P'⟩ := par_quot P F (by decide) hev
  have ht := turn_pow F
  have hev' := hev
  rw [map_D] at hev'
  have haD : φ a ∉ Subgroup.closure {φ b, φ c} := by
    simpa using P'.lemma1 hev' (e := 1) (Subgroup.one_mem _)
  set D' := Subgroup.closure {φ b, φ c} with hD'
  have hbD : φ b ∈ D' := Subgroup.subset_closure (by simp)
  have hcD : φ c ∈ D' := Subgroup.subset_closure (by simp)
  set t := turn (φ a) (φ b) (φ c) with htd
  have h2 : (t ^ 2)⁻¹ = t ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact ht)
  have k0 : t ^ 2 * (φ a * φ b) = φ b * φ a * t ^ 2 := by
    have := congrArg φ hs
    simpa only [map_mul, map_pow, map_turn] using this
  have ks : t ^ 2 * (φ a * φ b * φ a) = φ a * φ b * φ a * t ^ 2 := by
    have h1 := P'.s_inv (Subgroup.npow_mem_zpowers t 2)
    rw [h2] at h1
    calc t ^ 2 * (φ a * φ b * φ a)
        = φ a * φ b * φ a * t ^ 2 * ((φ a * φ b * φ a) * (φ a * φ b * φ a)) := by
          conv_lhs => rw [← h1]
          simp only [mul_assoc]
      _ = _ := by rw [P'.s2, mul_one]
  have k2 : t ^ 2 * φ a = φ b * t ^ 2 := by
    have e1 : φ a = φ a * φ b * φ a * (φ a * φ b) := by
      simp only [mul_assoc, P'.aa, P'.I.b2, mul_one]
    have e2 : φ a * φ b * φ a * (φ b * φ a) = φ b := by
      rw [P'.braid]; simp only [mul_assoc, P'.bb, P'.I.a2, mul_one]
    calc t ^ 2 * φ a = t ^ 2 * (φ a * φ b * φ a) * (φ a * φ b) := by
          conv_lhs => rw [e1]
          simp only [mul_assoc]
      _ = φ a * φ b * φ a * (φ b * φ a) * t ^ 2 := by rw [ks, mul_assoc, k0]; simp only [mul_assoc]
      _ = _ := by rw [e2]
  have k1 : t ^ 2 * φ b = φ a * t ^ 2 := by
    calc t ^ 2 * φ b = t ^ 2 * φ b * (t ^ 2 * t ^ 2) := by
          rw [show t ^ 2 * t ^ 2 = 1 by rw [← pow_add]; exact ht, mul_one]
      _ = t ^ 2 * (φ b * t ^ 2) * t ^ 2 := by simp only [mul_assoc]
      _ = (t ^ 2 * t ^ 2) * φ a * t ^ 2 := by rw [← k2]; simp only [mul_assoc]
      _ = _ := by rw [show t ^ 2 * t ^ 2 = 1 by rw [← pow_add]; exact ht, one_mul]
  have k3 : t ^ 2 * φ c = φ c * t ^ 2 := by
    have h1 := P'.c_inv (Subgroup.npow_mem_zpowers t 2)
    rw [h2] at h1
    calc t ^ 2 * φ c = φ c * (φ c * t ^ 2 * φ c) := by simp only [mul_assoc, P'.cc]
      _ = φ c * t ^ 2 := by rw [h1]
  have tA : t ^ 2 ∉ D' := fun h => haD (by
    have h1 : φ a = t ^ 2 * φ b * (t ^ 2)⁻¹ := by rw [k1, mul_inv_cancel_right]
    rw [h1]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h hbD) (Subgroup.inv_mem _ h))
  have tB : φ a * t ^ 2 * φ a ∉ D' := by
    intro h
    -- then `D'` contains `a b c b a`, and with it `t²`
    have h1 : φ a * φ b * φ c * φ b * φ a ∈ D' := by
      have e : φ a * φ b * φ c * φ b * φ a =
          (φ a * t ^ 2 * φ a) * φ c * (φ a * t ^ 2 * φ a)⁻¹ := by
        have e1 : φ a * t ^ 2 * φ a = φ a * φ b * t ^ 2 := by
          rw [mul_assoc, k2, mul_assoc]
        rw [e1, eq_mul_inv_iff_mul_eq]
        calc φ a * φ b * φ c * φ b * φ a * (φ a * φ b * t ^ 2)
            = φ a * φ b * (φ c * t ^ 2) := by simp only [mul_assoc, P'.aa, P'.bb]
          _ = φ a * φ b * t ^ 2 * φ c := by rw [← k3]; simp only [mul_assoc]
      rw [e]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h hcD) (Subgroup.inv_mem _ h)
    apply tA
    have e : t ^ 2 = φ b * (φ a * φ b * φ c * φ b * φ a) * φ b * φ c := by
      rw [htd, pow_two, turn]
      calc φ a * φ b * φ a * φ c * (φ a * φ b * φ a * φ c)
          = (φ b * φ a * φ b) * φ c * (φ b * φ a * φ b) * φ c := by
            rw [← P'.braid]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hbD h1) hbD) hcD
  have ht' : t ^ (2 * 2) = 1 := ht
  have hA : ∀ i : ℕ, t ^ i ∈ D' → 4 ∣ i := by
    intro i hi
    by_contra h
    obtain ⟨k, m, hk⟩ := exponent (Or.inl rfl) (i := i) h
    exact tA (by rw [← pow_exponent ht' hk]; exact Subgroup.pow_mem _ hi k)
  have hB : ∀ i : ℕ, φ a * t ^ i * φ a ∈ D' → 4 ∣ i := by
    intro i hi
    by_contra h
    obtain ⟨k, m, hk⟩ := exponent (Or.inl rfl) (i := i) h
    have h1 := Subgroup.pow_mem _ hi k
    rw [conj_pow P'.I.a2, pow_exponent ht' hk] at h1
    exact tB h1
  rcases hd with hd | ⟨hd, k, hk, hbc⟩
  · exact hamilton_few L (by decide) hq F P' (by omega) (by omega) hev hA hB
  -- `c(aba)c = aba t²` commutes with `b`
  have e : φ c * (φ a * φ b * φ a) * φ c = φ a * φ b * φ a * t ^ 2 := by
    rw [htd, pow_two, turn]
    calc φ c * (φ a * φ b * φ a) * φ c
        = (φ a * φ b * φ a) * (φ a * φ b * φ a) * (φ c * (φ a * φ b * φ a) * φ c) := by
          rw [P'.s2, one_mul]
      _ = _ := by simp only [mul_assoc]
  refine hamilton_odd L hq F P' hd hev' ?_ hk hbc hA hB
  rw [e]
  calc φ a * φ b * φ a * t ^ 2 * φ b = φ a * φ b * (φ a * φ a) * t ^ 2 := by
        rw [mul_assoc _ (t ^ 2), k1]; simp only [mul_assoc]
    _ = φ a * φ b * t ^ 2 := by rw [P'.I.a2, mul_one]
    _ = φ b * (φ a * φ b * φ a * t ^ 2) := by
        rw [P'.braid]; simp only [← mul_assoc, P'.I.b2, one_mul]

/-! ### The statements -/

section Statements
variable [Fintype G] [DecidableEq G]

/-- Everything outside the bipartite case with an even number of points is known. -/
lemma reduce (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1)
    (h : ∀ χ : G →* ℤˣ, Loop a b c χ →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hv
  · obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
    exact h χ L
  · have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
    by_cases haD : a ∈ Subgroup.closure {b, c}
    · exact PathTheorem.cycle_of_mem I hgen haD
    · exact (PathTheorem.Base.hamiltonian ⟨I, PathTheorem.braid_of_pow I h3, rfl, haD, hgen⟩).2 hv

/-- **Family 1.** `a, b, c` are distinct involutions that generate a finite group, `(ab)³ = 1`, and
`aba` inverts `c(ab)c`. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_of_inverting (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hrel : (a * b * a) * (c * (a * b) * c) * (a * b * a) = (c * (a * b) * c)⁻¹) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine reduce a b c ha hb hc hab hac hbc hgen h3 fun χ L => inverting_aux L ?_
  have P := L.toPar
  have h1 : (a * b * a) * (a * b)⁻¹ = a * b * (a * b * a) := by
    simp only [mul_inv_rev, P.ia, P.ib, mul_assoc]
  have h2 : (c * (a * b * a) * c) * (a * b) = (a * b)⁻¹ * (c * (a * b * a) * c) := by
    have h3 : (a * b)⁻¹ = c * ((a * b * a) * (c * (a * b) * c) * (a * b * a)) * c := by
      rw [hrel]; simp only [mul_inv_rev, P.ic, mul_assoc, P.cc, P.I.c2, mul_one]
    rw [h3]; simp only [mul_assoc, P.cc]
    simp only [P.aa, P.bb, P.I.c2, mul_one]
  change turn a b c ^ 2 * (a * b) = a * b * turn a b c ^ 2
  have h4 : turn a b c ^ 2 = (a * b * a) * (c * (a * b * a) * c) := by
    rw [pow_two, turn]; simp only [mul_assoc]
  rw [h4, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

/-- **Family 2.** `a, b, c` are distinct involutions that generate a finite group, `(ab)³ = 1`, and
`aba` commutes with `c(ab)c`. If the quotient by `(abac)⁴` has degree at least 30, or degree at
least 13 and there an odd power of `bc` is trivial, the Cayley graph has a Hamilton cycle. -/
theorem hamilton_of_commuting (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hrel : Commute (a * b * a) (c * (a * b) * c))
    (hd : 30 ≤ degree a b c 4 ∨ 13 ≤ degree a b c 4 ∧
      ∃ k : ℕ, Odd k ∧ (b * c) ^ k ∈ Subgroup.zpowers ((a * b * a * c) ^ 4)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine reduce a b c ha hb hc hab hac hbc hgen h3 fun χ L => commuting_aux L ?_ hd
  have P := L.toPar
  have h2 : (c * (a * b * a) * c) * (a * b) = a * b * (c * (a * b * a) * c) := by
    have h := congrArg (fun x => c * x * c) hrel.eq
    simpa only [mul_assoc, P.cc, P.I.c2, mul_one] using h
  have h1 : (a * b * a) * (a * b) = b * a * (a * b * a) := by
    simp only [mul_assoc, P.aa, P.I.b2, mul_one, P.bb]
  have h4 : turn a b c ^ 2 = (a * b * a) * (c * (a * b * a) * c) := by
    rw [pow_two, turn]; simp only [mul_assoc]
  rw [h4, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

end Statements
end ShortRel

#print axioms ShortRel.hamilton_of_quotient
#print axioms ShortRel.hamilton_of_inverting
#print axioms ShortRel.hamilton_of_commuting
