import ReflLiftAb.Rows

/-! `d = 6`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open scoped Pointwise

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- A translate of a forest. -/
lemma joins_smul {Q : Type u} [Group Q] {A B : Q} {E : Subgroup Q} {Z Z' : Set (Q ⧸ E)} {S : Finset Q} (g : Q)
    (h : JoinsAll A B Z S) (hZ : ∀ p ∈ Z, g • p ∈ Z') : JoinsAll A B Z' (S.image (g * ·)) := by
  intro R hR x y
  let R' : Setoid (Q ⧸ E) := Setoid.comap (fun p => g • p) R
  have h1 := h R' ⟨fun p hp q hq => hR.1 _ (hZ p hp) _ (hZ q hq), fun e he => by
    have h2 := hR.2 (g * e) (Finset.mem_image_of_mem _ he)
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc e] at h2
    exact h2⟩ (g⁻¹ • x) (g⁻¹ • y)
  change R (g • g⁻¹ • x) (g • g⁻¹ • y) at h1
  rwa [smul_inv_smul, smul_inv_smul] at h1

/-- the inequality is an equality -/
lemma exact_card {Q : Type u} [Group Q] [Finite Q] {A B : Q} {E : Subgroup Q} (H : Hex A B E) {Z : Finset (Q ⧸ E)} (hZ : Z.Nonempty)
    {S : Finset Q} (h : JoinsAll A B (Z : Set (Q ⧸ E)) S) (h1 : 2 * S.card + Z.card ≤ Nat.card (Q ⧸ E)) :
    2 * S.card + Z.card = Nat.card (Q ⧸ E) := by
  have := card_le H _ _ _ rfl (by exact_mod_cast hZ) h
  rw [Set.ncard_coe_finset] at this
  omega

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ}
  (S : Set' a b c r (Subgroup.closure {b, c}) k 6) (hd : 6 ∣ orderOf (c * b)) {Q : Type u} [Group Q] {φ : G →* Q}
  (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
include hd hφ hk

lemma lapQ : ∀ u ∈ (Subgroup.closure {b, c}).map φ, φ a * u * φ a ∈ (Subgroup.closure {b, c}).map φ → u = 1 ∨ u = φ r := by
  rintro _ ⟨u, hu, rfl⟩ ⟨e, he, h⟩
  have h1 : a * u * a = e * (e⁻¹ * (a * u * a)) := by group
  have h2 : e⁻¹ * (a * u * a) ∈ S.N := by
    rw [← S.kN hk, map_mul, map_inv, h, map_mul, map_mul, inv_mul_cancel]
  obtain ⟨i, rfl | rfl⟩ := S.mem_D hu
  · left; exact (S.kN hk).2 (S.lap_rot he h2 h1)
  · right
    have h3 := (S.kN hk).2 (S.lap_ref he h2 h1)
    rw [S.eq, show (c * b) ^ i * b = (c * b) ^ (i - k) * ((c * b) ^ k * b) by
      rw [← mul_assoc, ← zpow_add]; congr 2; ring, map_mul, h3, one_mul]

lemma six1 : (φ c * φ b) ^ 6 = 1 := by
  rw [← map_mul, ← map_pow]; exact (S.kN hk).2 (by simpa using S.XN 1)

lemma tor_pos {i : ℤ} (hi : k = (6 : ℕ) * i + 1) : Tor (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) := by
  have P := S.pts hk hφ
  have hrc : φ r = φ c := by
    have : r = Xx b c 6 ^ i * c := by
      rw [S.eq, hi, zpow_add, zpow_one, ← S.Xpow]; simp only [mul_assoc, S.b2, mul_one]
    have e := congrArg φ this
    rw [map_mul, (S.kN hk).2 (S.XN i), one_mul] at e; exact e
  refine ⟨P.a2, P.b2, P.c2, P.braid, by rw [← hrc, ← map_mul, ← map_mul, S.ar], six1 S hd hφ hk,
    Subgroup.mem_map_of_mem _ S.bD, Subgroup.mem_map_of_mem _ S.cD, P.gen, by rw [← hrc]; exact lapQ S hd hφ hk, fun h => ?_⟩
  have h : ((φ ((c * b) ^ (1 : ℤ) * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ ((c * b) ^ (0 : ℤ) * b * a) : Q) := by
    simpa using h
  have := S.p2 hk hd h; omega

lemma tor_neg {i : ℤ} (hi : k = (6 : ℕ) * i - 1) : Tor (φ a) (φ b) (φ b * φ c * φ b) ((Subgroup.closure {b, c}).map φ) := by
  have P := S.pts hk hφ
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have cE : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
  have sh : ∀ x : Q, φ b * (φ b * x) = x := fun x => by rw [← mul_assoc, P.b2, one_mul]
  have sc : ∀ x : Q, φ c * (φ c * x) = x := fun x => by rw [← mul_assoc, P.c2, one_mul]
  have ib : (φ b)⁻¹ = φ b := inv_eq_of_mul_eq_one_left P.b2
  have ic : (φ c)⁻¹ = φ c := inv_eq_of_mul_eq_one_left P.c2
  have hrc : φ r = φ b * φ c * φ b := by
    have : r = Xx b c 6 ^ i * (b * c * b) := by
      rw [S.eq, hi, sub_eq_add_neg, zpow_add, ← S.Xpow, zpow_neg, zpow_one, mul_inv_rev, S.ib, S.ic]; simp only [mul_assoc]
    have e := congrArg φ this
    rw [map_mul, (S.kN hk).2 (S.XN i), one_mul, map_mul, map_mul] at e; exact e
  have hcb : φ b * φ c * φ b * φ b = (φ c * φ b)⁻¹ := by
    rw [mul_assoc, P.b2, mul_one, mul_inv_rev, ib, ic]
  refine ⟨P.a2, P.b2, by simp only [mul_assoc, sh, sc, P.b2], P.braid, by rw [← hrc, ← map_mul, ← map_mul, S.ar], ?_,
    bE, Subgroup.mul_mem _ (Subgroup.mul_mem _ bE cE) bE, ?_, by rw [← hrc]; exact lapQ S hd hφ hk, fun h => ?_⟩
  · rw [hcb, inv_pow, six1 S hd hφ hk, inv_one]
  · rw [eq_top_iff, ← P.gen, Subgroup.closure_le]
    have mb : φ b ∈ Subgroup.closure {φ a, φ b, φ b * φ c * φ b} := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact mb
    · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ mb (Subgroup.subset_closure (show φ b * φ c * φ b ∈ ({φ a, φ b, φ b * φ c * φ b} : Set Q) by simp))) mb
      simp only [mul_assoc, sh, P.b2, mul_one] at this ⊢; exact this
  · rw [hcb] at h
    have h : ((φ ((c * b) ^ (-1 : ℤ) * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ ((c * b) ^ (0 : ℤ) * b * a) : Q) := by
      rw [zpow_neg, zpow_one, zpow_zero, one_mul, map_mul, map_mul φ b a, map_inv, map_mul]; exact h
    have := S.p2 hk hd h; omega
end

lemma six_forest {G : Type u} [Group G] {a b c r : G} {k : ℤ}
    (S : Set' a b c r (Subgroup.closure {b, c}) k 6) (hd : 6 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (6 : ℕ) * i + 1)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (Z : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ))
    (hZ : Z = {qp φ _ 1, qp φ _ a} ∨ Z = {qp φ _ (b * a), qp φ _ 1, qp φ _ a} ∨
        Z = {qp φ _ ((c * b) ^ (2 : ℤ) * a), qp φ _ 1, qp φ _ a} ∨
        Z = {qp φ _ ((c * b) ^ (2 : ℤ) * b * a), qp φ _ 1, qp φ _ a})
    (hv : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) + Z.card)) :
    ∃ T : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T ∧
        2 * T.card + Z.card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) := by
  have O := tor_pos S hd hφ hk hi
  have P := S.pts hk hφ
  have sh : ∀ x, φ b * (φ b * x) = x := fun x => by rw [← mul_assoc, P.b2, one_mul]
  have e0 : qp φ (Subgroup.closure {b, c}) 1 = Tor.pp (φ a) (φ b) (φ c) _ 0 0 := by rw [Tor.pp, Tor.tt0, qp, map_one]
  have e1 : qp φ (Subgroup.closure {b, c}) a = Tor.pp (φ a) (φ b) (φ c) _ 1 0 := O.nb0
  have e2 : qp φ (Subgroup.closure {b, c}) (b * a) = Tor.pp (φ a) (φ b) (φ c) _ 1 (-1) := by rw [← O.nb5, qp, map_mul]
  have e3 : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (2 : ℤ) * a) = Tor.pp (φ a) (φ b) (φ c) _ (-1) 1 := by
    rw [← O.nb2, qp, show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]; simp only [map_mul]
  have e4 : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (2 : ℤ) * b * a) = Tor.pp (φ a) (φ b) (φ c) _ 0 1 := by
    have e := (O.dnT 0 0).2.2
    rw [zero_add] at e
    rw [← e, qp, show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one, Tor.tt0, one_mul]; simp only [map_mul]
  have n01 : qp φ (Subgroup.closure {b, c}) 1 ≠ qp φ _ a := by
    have := S.p0 hk (Subgroup.one_mem _); rwa [one_mul] at this
  have three : ∀ x ∈ Subgroup.closure {b, c}, qp φ (Subgroup.closure {b, c}) (x * a) ≠ qp φ _ a →
      Z = {qp φ _ (x * a), qp φ _ 1, qp φ _ a} → (∃ T : Finset Q, JoinsAll (φ a) (φ b) ({qp φ _ 1, qp φ _ a, qp φ _ (x * a)} : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T ∧
        2 * T.card + 3 ≤ Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) → ∃ T : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T ∧
        2 * T.card + Z.card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) := fun x hx h hZ' ⟨T, t1, t2⟩ => by
    have cZ : Z.card = 3 := by rw [hZ']; exact Finset.card_eq_three.2 ⟨_, _, _, (S.p0 hk hx).symm, h, n01, rfl⟩
    have hs : (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) = {qp φ _ 1, qp φ _ a, qp φ _ (x * a)} := by
      rw [hZ']; ext p; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hs] at t1
    exact ⟨T, t1, exact_card P.toHex (Finset.card_pos.1 (by omega)) t1 (by omega)⟩
  have hodd : Z.card = 3 → Odd (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) := fun h => by
    rw [h, Nat.even_add] at hv
    rw [← Nat.not_even_iff_odd]; intro h'; exact absurd (hv.1 h') (by decide)
  have c3 : ∀ x ∈ Subgroup.closure {b, c}, qp φ (Subgroup.closure {b, c}) (x * a) ≠ qp φ _ a →
      Z = {qp φ _ (x * a), qp φ _ 1, qp φ _ a} → Z.card = 3 := fun x hx h hZ' => by
    rw [hZ']; exact Finset.card_eq_three.2 ⟨_, _, _, (S.p0 hk hx).symm, h, n01, rfl⟩
  have n1 : qp φ (Subgroup.closure {b, c}) (b * a) ≠ qp φ _ a := fun h => by
    have h : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (0 : ℤ) * a) = qp φ _ ((c * b) ^ (0 : ℤ) * b * a) := by
      rw [zpow_zero, one_mul, one_mul, h]
    have := S.p2 hk hd h; omega
  have n2 : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (2 : ℤ) * a) ≠ qp φ _ a := fun h => by
    have h : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (0 : ℤ) * a) = qp φ _ ((c * b) ^ (2 : ℤ) * a) := by
      rw [zpow_zero, one_mul, h]
    have := S.p1 hk hd h; omega
  have n3 : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (2 : ℤ) * b * a) ≠ qp φ _ a := fun h => by
    have h : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (0 : ℤ) * a) = qp φ _ ((c * b) ^ (2 : ℤ) * b * a) := by
      rw [zpow_zero, one_mul, h]
    have := S.p2 hk hd h; omega
  rcases hZ with hZ | hZ | hZ | hZ
  · have cZ : Z.card = 2 := by rw [hZ]; exact Finset.card_pair n01
    obtain ⟨⟨T, t1, t2⟩, -⟩ := O.forest_even (by
      rw [cZ, Nat.even_add] at hv; exact hv.2 (by decide))
    rw [← e0, ← e1] at t1
    have t1' : JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T := by rw [hZ]; simpa using t1
    exact ⟨T, t1', exact_card P.toHex (Finset.card_pos.1 (by omega)) t1' (by omega)⟩
  · refine three b S.bD n1 hZ ?_
    obtain ⟨T, t1, t2⟩ := O.forest_odd (hodd (c3 _ S.bD n1 hZ)) (Or.inl rfl)
    refine ⟨T.image (φ c * ·), joins_smul (φ c) t1 ?_, by have := Finset.card_image_le (s := T) (f := (φ c * ·)); omega⟩
    rw [e0, e1, e2]
    rintro p (rfl | rfl | rfl) <;> rw [O.c_act] <;> simp
  · refine three _ (S.sD 2) n2 hZ ?_
    obtain ⟨T, t1, t2⟩ := O.forest_odd (hodd (c3 _ (S.sD 2) n2 hZ)) (Or.inr rfl)
    exact ⟨T, by rw [e0, e1, e3]; exact t1, t2⟩
  · refine three _ (Subgroup.mul_mem _ (S.sD 2) S.bD) n3 hZ ?_
    obtain ⟨T, t1, t2⟩ := O.forest_odd (hodd (c3 _ (Subgroup.mul_mem _ (S.sD 2) S.bD) n3 hZ)) (Or.inl rfl)
    exact ⟨T, by rw [e0, e1, e4]; exact t1, t2⟩

/-- `k ≡ 1`, `d = 6`. -/
theorem hamilton_of_six {G : Type u} [Group G] {a b c r : G} {k : ℤ} [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k 6) (hd : 6 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (6 : ℕ) * i + 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hN := S.normal
  have hφ : Function.Surjective (QuotientGroup.mk' S.N) := QuotientGroup.mk'_surjective _
  have hk : (QuotientGroup.mk' S.N).ker = S.N := QuotientGroup.ker_mk' _
  refine hamilton_of_set ha hb hc hab hac hbc hgen h3 S hd hi hφ hk (six_forest S hd hi hφ hk) (by norm_num)

/-- `k ≡ -1`, `d = 6`, an even number of points in `G/N`. -/
theorem hamilton_of_neg_six {G : Type u} [Group G] {a b c r : G} {k : ℤ} [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k 6) (hd : 6 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (6 : ℕ) * i - 1)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (hv : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have O := tor_neg S hd hφ hk hi
  have P := S.pts hk hφ
  have sh : ∀ x, φ b * (φ b * x) = x := fun x => by rw [← mul_assoc, P.b2, one_mul]
  have e0 : qp φ (Subgroup.closure {b, c}) 1 = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 0 0 := by rw [Tor.pp, Tor.tt0, qp, map_one]
  have e1 : qp φ (Subgroup.closure {b, c}) a = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 1 0 := O.nb0
  have e2 : qp φ (Subgroup.closure {b, c}) (b * a) = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 1 (-1) := by rw [← O.nb5, qp, map_mul]
  have e3 : qp φ (Subgroup.closure {b, c}) (c * a) = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 0 (-1) := by
    have := O.B_act 0 1
    rw [← O.nb1, Tor.smk] at this
    rw [show (-(0 + 1) : ℤ) = -1 by norm_num] at this
    rw [← this, qp, map_mul]; congr 1; simp only [mul_assoc, sh]
  obtain ⟨d1, d2, d3', d4, d5, d6⟩ := four_ne S hd hi hφ hk (by norm_num)
  obtain ⟨⟨T, t1, t2⟩, ⟨U, u1, u2⟩⟩ := O.forest_even hv
  have f1 := joins_smul (Z' := {qp φ _ 1, qp φ _ (b * a)}) (φ b) t1 (by
    rw [e0, e2]; rintro p (rfl | rfl) <;> rw [O.B_act] <;> simp)
  have f2 := joins_smul (Z' := {qp φ _ 1, qp φ _ (b * a), qp φ _ a, qp φ _ (c * a)}) (φ b * φ c * φ b) u1 (by
    rw [e0, e1, e2, e3]; rintro p (rfl | rfl | rfl | rfl) <;> rw [O.c_act] <;> simp)
  have cT := Finset.card_image_le (s := T) (f := (φ b * ·))
  have cU := Finset.card_image_le (s := U) (f := (φ b * φ c * φ b * ·))
  refine hamilton_of_neg I h3 xa xb xc S hd hi (by norm_num) hφ hk ⟨_, f2, ?_⟩ ⟨_, f1, ?_⟩
  · have := card_le P.toHex _ _ _ rfl ⟨_, Set.mem_insert _ _⟩ f2
    have h4 := (Set.ncard_insert_le (qp φ (Subgroup.closure {b, c}) 1) {qp φ _ (b * a), qp φ _ a, qp φ _ (c * a)})
    have h5 := (Set.ncard_insert_le (qp φ (Subgroup.closure {b, c}) (b * a)) {qp φ _ a, qp φ _ (c * a)})
    have h6 := (Set.ncard_insert_le (qp φ (Subgroup.closure {b, c}) a) {qp φ _ (c * a)})
    rw [Set.ncard_singleton] at h6
    omega
  · have := card_le P.toHex _ _ _ rfl ⟨_, Set.mem_insert _ _⟩ f1
    rw [Set.ncard_pair d1] at this
    omega
end ReflLiftAb
