import ReflLiftAb.Merge

/-! The lifting theorem for the walk `D, aD, uD, uaD` with `u = abac`, when `u²` fixes the points `aD` and `uaD`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift CoreLoop Classical PathTheorem
open TheoremD hiding Good Good.const Good.connected

universe u v

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c u : G} {D : Subgroup G} {χ : G →* ℤˣ} {Q : Type v} [Group Q] {φ : G →* Q}

/-- the points above `D` and `uD` that are not on the walk, through `aD` -/
lemma Tw.sides [Finite G] (T : Tw a b c D u χ) (hN : Two a D φ) (hw : φ (u * u) = 1) :
    orderOf (u * u) ≤ Nat.card ↥(φ.ker ⊓ D) ∧ ∃ S : Finset G, S.card ≤ Nat.card ↥(φ.ker ⊓ D) - orderOf (u * u) ∧
      ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ n : ℤ, R z (u ^ n : G)) → R z (a : G) → Gl a b S R →
        ∀ q, down φ D q = (φ 1 : Q) ∨ down φ D q = (φ u : Q) → R z q := by
  have := Fintype.ofFinite G
  have H := T.H
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left T.I.a2
  have hwk : ∀ j : ℤ, (u * u) ^ j ∈ φ.ker := fun j => φ.ker.zpow_mem (MonoidHom.mem_ker.2 hw) j
  have hak : ∀ n ∈ φ.ker, a * n * a ∈ φ.ker := fun n hn => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 hn, mul_one, ← map_mul, T.I.a2, map_one]
  let A : Finset G := Finset.univ.filter fun x => x ∈ φ.ker ⊓ D
  let B : Finset G := A.filter fun x => a * x * a ∈ Subgroup.zpowers (u * u)
  have cA : A.card = Nat.card ↥(φ.ker ⊓ D) := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]; congr 1; exact congrArg (fun s : Set G => ↥s) (by ext x; simp [A])
  have cB : B.card = orderOf (u * u) := by
    rw [← Nat.card_zpowers, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun x => ⟨a * x.1 * a, (Finset.mem_filter.1 (Finset.mem_coe.1 x.2)).2⟩, fun y => ⟨a * y.1 * a, ?_⟩, fun x => ?_, fun y => ?_⟩
    · obtain ⟨y, hy⟩ := y
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      have h3 : a * (a * (u * u) ^ j * a) * a = (u * u) ^ j := by
        simp only [← mul_assoc, T.I.a2, one_mul]; rw [mul_assoc, T.I.a2, mul_one]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hak _ (hwk j), T.fixz j⟩, ?_⟩)
      change a * (a * (u * u) ^ j * a) * a ∈ _
      rw [h3]; exact hy
    · refine Subtype.ext ?_
      change a * (a * x.1 * a) * a = x.1
      simp only [← mul_assoc, T.I.a2, one_mul]; rw [mul_assoc, T.I.a2, mul_one]
    · refine Subtype.ext ?_
      change a * (a * y.1 * a) * a = y.1
      simp only [← mul_assoc, T.I.a2, one_mul]; rw [mul_assoc, T.I.a2, mul_one]
  have hBA : B ⊆ A := Finset.filter_subset _ _
  refine ⟨by rw [← cA, ← cB]; exact Finset.card_le_card hBA, (A \ B).image fun x => a * x, ?_, fun R z hz hza hR => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_sdiff_of_subset hBA, cA, cB]
  have key : ∀ x ∈ φ.ker ⊓ D, R z (a * x * a : G) ∧ R z (a * x * b * a : G) := by
    intro x hx
    have hxA : x ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
    by_cases h : x ∈ B
    · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (Finset.mem_filter.1 h).2
      have e1 : a * x = (u * u) ^ j * a := by
        change (u * u) ^ j = a * x * a at hj
        rw [hj, mul_assoc, T.I.a2, mul_one]
      refine ⟨?_, ?_⟩
      · rw [e1, H.aa, Tw.uu]; exact hz _
      · have e2 : ((a * x * b * a : G) : G ⧸ D) = (u ^ (2 * j + 1) : G) := by
          rw [e1, H.paba, Tw.uu, T.uba]
        rw [e2]; exact hz _
    · have h3 := hR (a * x) (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hxA, h⟩))
      rw [show ((a * x : G) : G ⧸ D) = a from QuotientGroup.mk_mul_of_mem _ hx.2] at h3
      exact ⟨R.trans hza h3.1, R.trans hza h3.2⟩
  rintro q (hq | hq)
  · obtain ⟨y, rfl, hy⟩ := lift_mem hq
    obtain ⟨x, hx, y', hy', hn⟩ := hN y (by rw [MonoidHom.mem_ker, hy, map_one])
    rw [hn, QuotientGroup.mk_mul_of_mem _ hy'.2]; exact (key x hx).1
  · have hq' : down φ D q = (φ (a * b * a) : Q) := by
      rw [hq, T.ueq, map_mul φ (a * b * a) c]
      exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ T.cD)
    obtain ⟨y, rfl, hy⟩ := lift_mem hq'
    obtain ⟨x, hx, y', hy', hn⟩ := hN ((a * b * a)⁻¹ * y) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel])
    have e1 : y = a * (b * x * b) * b * a * y' := by
      rw [inv_mul_eq_iff_eq_mul] at hn
      rw [hn]; simp only [mul_assoc]; rw [← mul_assoc a a, T.I.a2, one_mul, ← mul_assoc b b (a * y'), T.I.b2, one_mul]
    rw [e1, QuotientGroup.mk_mul_of_mem _ hy'.2]
    exact (key _ (conj_b H hx)).2
end

theorem double_core {G : Type u} [Group G] [Fintype G] [DecidableEq G] {Q : Type v} [Group Q] [Finite Q] {a b c w : G}
    {D : Subgroup G} {χ : G →* ℤˣ} (T : Tw a b c D w χ) {φ : G →* Q} (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hN1 : ∀ n ∈ φ.ker, n ∈ D → a * n * a ∈ D → n = 1)
    (hw1 : φ (w * w) = 1)
    (h2 : ∀ j : ℕ, ((a * (w * w) ^ j * b * a : G) : G ⧸ D) = ((w * w) ^ j * b * a : G))
    {p₀ p₁ q₀ q₁ : Q ⧸ D.map φ} (e0 : p₀ = (φ 1 : Q)) (e1 : p₁ = (φ w : Q)) (e2 : q₀ = (φ a : Q))
    (e3 : q₁ = (φ (w * a) : Q)) (d1 : p₀ ≠ p₁) (d2 : p₀ ≠ q₀) (d3 : p₀ ≠ q₁) (d4 : p₁ ≠ q₀) (d5 : p₁ ≠ q₁) (d6 : q₀ ≠ q₁)
    {S₁ S₂ : Finset Q} (s1 : JoinsAll (φ a) (φ b) ({p₀, p₁, q₀, q₁} : Set (Q ⧸ D.map φ)) S₁)
    (s1' : 2 * S₁.card + 4 = Nat.card (Q ⧸ D.map φ))
    (s2 : JoinsAll (φ a) (φ b) ({p₀, p₁} : Set (Q ⧸ D.map φ)) S₂)
    (s2' : 2 * S₂.card + 2 = Nat.card (Q ⧸ D.map φ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hwk : ∀ j : ℤ, φ ((w * w) ^ j) = 1 := fun j => by rw [map_zpow, hw1, one_zpow]
  have hodd : ∀ j : ℤ, φ (w ^ (2 * j + 1)) = φ w := fun j => by
    rw [zpow_add, ← Tw.uu, map_mul, hwk, one_mul, zpow_one]
  have heven : ∀ j : ℤ, φ (w ^ (2 * j)) = 1 := fun j => by rw [← Tw.uu, hwk]
  have dn : ∀ g g' : G, (g : G ⧸ D) = g' →
      ((φ g : Q) : Q ⧸ D.map φ) = (φ g' : Q) := fun g g' h =>
    congrArg (down φ D) h
  have H := T.H
  have Hq := Hex.map H φ
  obtain ⟨e, f, he, hf1, hf2, -, main⟩ := T.hamilton (fun h => d6 (by rw [e2, e3, dn _ _ h])) h2 (fun j n h => by
    have h := dn _ _ h
    rw [map_mul, ← zpow_natCast, hwk, mul_one] at h
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [heven] at h; exact d2 (by rw [e0, e2, map_one, h])
    · rw [hodd] at h; exact d4 (by rw [e1, e2, h])) (fun j h => by
    have h := dn _ _ h
    rw [map_mul, ← zpow_natCast, hwk, mul_one] at h
    exact d6 (by rw [e2, e3, h]))
  obtain ⟨l1, S₀, l2, l3⟩ := T.sides hN hw1
  have l4 := card_deg (φ := φ) (D := D) T.I.a2 hN1
  have l5 := card_points (D := D) hφ
  set t := deg φ D with ht
  set o := orderOf (w * w) with ho
  have c2 : ({p₀, p₁} : Set (Q ⧸ D.map φ)).ncard = 2 := Set.ncard_pair d1
  have c4 : ({p₀, p₁, q₀, q₁} : Set (Q ⧸ D.map φ)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair d6]
    · rintro (h | h); exacts [d4 h, d5 h]
    · rintro (h | h | h); exacts [d1 h, d2 h, d3 h]
  obtain ⟨E₁, u1, u2⟩ := order Hq S₁.card S₁ _ rfl ⟨p₀, by simp⟩ s1 (by rw [c4]; omega)
  obtain ⟨E₂, u3, u4⟩ := order Hq S₂.card S₂ _ rfl ⟨p₀, by simp⟩ s2 (by rw [c2]; omega)
  -- the points above `aD` and `uaD`
  let J : Finset ℕ := insert 0 ((Finset.Icc (e + 1) (2 * e)).image f)
  have cJ : J.card = e + 1 := by
    rw [Finset.card_insert_of_notMem (fun h => by
      obtain ⟨j, hj, h⟩ := Finset.mem_image.1 h
      have := (hf1 j hj).1; omega), Finset.card_image_of_injOn hf2, Nat.card_Icc]; omega
  have Jo : ∀ j ∈ J, j < o := fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · omega
    · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
      exact (hf1 j hj').2
  let K : G → Set (G ⧸ D) := fun g => (fun j : ℕ => ((g * (a * (w * w) ^ j) : G) : G ⧸ D)) '' (J : Set ℕ)
  have cK : ∀ g, (K g).ncard = e + 1 := fun g => by
    rw [Set.InjOn.ncard_image, Set.ncard_coe_finset, cJ]
    intro i hi j hj h
    have h3 := QuotientGroup.eq.1 h
    rw [show (g * (a * (w * w) ^ i))⁻¹ * (g * (a * (w * w) ^ j)) = (w * w) ^ (-(i : ℤ) + j) by
      rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; group, Tw.uu] at h3
    have h4 := T.free _ h3
    rw [← Tw.uu, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at h4
    exact pow_injOn_Iio_orderOf (Jo i hi) (Jo j hj) h4
  have hK0 : ∀ x ∈ K 1, down φ D x = q₀ := by
    rintro _ ⟨j, -, rfl⟩
    change ((φ _ : Q) : Q ⧸ D.map φ) = _
    rw [one_mul, map_mul, ← zpow_natCast, hwk, mul_one, e2]
  have hK1 : ∀ x ∈ K w, down φ D x = q₁ := by
    rintro _ ⟨j, -, rfl⟩
    change ((φ _ : Q) : Q ⧸ D.map φ) = _
    rw [← mul_assoc, map_mul, ← zpow_natCast, hwk, mul_one, e3]
  -- one layer
  obtain ⟨L₀, hL, hL'⟩ := Set.exists_subset_card_eq (s := Fb φ D p₀) (n := e + 1) (by rw [card_above hφ]; omega)
  let An : Set (G ⧸ D) := {((1 : G) : G ⧸ D), ((w : G) : G ⧸ D)} ∪ K 1 ∪ K w
  have z0 : ((a : G) : G ⧸ D) ∈ K 1 := ⟨0, by simp [J], by simp⟩
  have z1 : ((w * a : G) : G ⧸ D) ∈ K w := ⟨0, by simp [J], by simp⟩
  obtain ⟨S₃, L, m1, m2, -, m3⟩ := layer H hφ hN l4 (j := e + 1) (by omega) (by omega) (u₀ := p₀) hL hL' E₁ _ An u2 (by
    rintro p (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), e0.symm⟩
    · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), e1.symm⟩
    · exact ⟨_, Or.inl (Or.inr z0), e2.symm⟩
    · exact ⟨_, Or.inr z1, e3.symm⟩)
  -- the rest
  let M : Set (G ⧸ D) := {x | x ∈ L ∧ down φ D x ∉ ({p₀, p₁, q₀, q₁} : Set (Q ⧸ D.map φ))} ∪ K 1 ∪ K w
  obtain ⟨S₄, r1, r2⟩ := pairs (o := e + 1) (W := M) H hφ hN E₂ _ (fun p hp => by
    by_cases h0 : p = q₀
    · have : M ∩ down φ D ⁻¹' {p} = K 1 := by
        ext x; constructor
        · rintro ⟨(hx | hx) | hx, hx'⟩
          · exact absurd (Or.inr (Or.inr (Or.inl ((show down φ D x = p from hx').trans h0)))) hx.2
          · exact hx
          · exact absurd (((show down φ D x = p from hx').trans h0).symm.trans (hK1 x hx)) d6
        · exact fun hx => ⟨Or.inl (Or.inr hx), by rw [h0]; exact hK0 x hx⟩
      rw [this, cK]
    by_cases h1 : p = q₁
    · have : M ∩ down φ D ⁻¹' {p} = K w := by
        ext x; constructor
        · rintro ⟨(hx | hx) | hx, hx'⟩
          · exact absurd (Or.inr (Or.inr (Or.inr ((show down φ D x = p from hx').trans h1)))) hx.2
          · exact absurd ((hK0 x hx).symm.trans ((show down φ D x = p from hx').trans h1)) d6
          · exact hx
        · exact fun hx => ⟨Or.inr hx, by rw [h1]; exact hK1 x hx⟩
      rw [this, cK]
    have hp4 : p ∉ ({p₀, p₁, q₀, q₁} : Set (Q ⧸ D.map φ)) := by
      rintro (h | h | h | h)
      exacts [hp (Or.inl h), hp (Or.inr h), h0 h, h1 h]
    have : M ∩ down φ D ⁻¹' {p} = L ∩ Fb φ D p := by
      ext x; constructor
      · rintro ⟨(hx | hx) | hx, hx'⟩
        · exact ⟨hx.1, hx'⟩
        · exact absurd ((show down φ D x = p from hx').symm.trans (hK0 x hx)) h0
        · exact absurd ((show down φ D x = p from hx').symm.trans (hK1 x hx)) h1
      · rintro ⟨hx, hx'⟩
        exact ⟨Or.inl (Or.inl ⟨hx, by rw [show down φ D x = p from hx']; exact hp4⟩), hx'⟩
    rw [this]; exact m2 p hp4) u4.pr
  refine main (S₀ ∪ S₃ ∪ S₄) (fun R z hz hza hzu hY hR => ?_) ?_
  · have k0 : ∀ x ∈ K 1, R z x := by
      rintro _ ⟨j, hj, rfl⟩
      beta_reduce
      rw [one_mul]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [pow_zero, mul_one]; exact hza
      · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
        exact (hY j hj').1
    have k1 : ∀ x ∈ K w, R z x := by
      rintro _ ⟨j, hj, rfl⟩
      beta_reduce
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [pow_zero, mul_one]; exact hzu
      · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
        exact (hY j hj').2
    have g0 := l3 R z hz hza fun f hf => hR f (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
    have g1 := m3 R z (by
      rintro x (((rfl | rfl) | hx) | hx)
      · simpa using hz 0
      · simpa using hz 1
      · exact k0 x hx
      · exact k1 x hx) fun f hf => hR f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
    refine r2 R z ?_ ?_ fun f hf => hR f (Finset.mem_union_right _ hf)
    · rintro x ((hx | hx) | hx)
      exacts [g1 x hx.1, k0 x hx, k1 x hx]
    · rintro q (hq | hq)
      · exact g0 q (Or.inl (hq.trans e0))
      · exact g0 q (Or.inr (hq.trans e1))
  · have n1 := Finset.card_union_le (S₀ ∪ S₃) S₄
    have n2 := Finset.card_union_le S₀ S₃
    rw [u1] at m1; rw [u3] at r1
    have n3 : S₂.card = S₁.card + 1 := by omega
    rw [l5, ← s1']
    rw [n3, ← ht] at r1
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show e + 1 ≤ t by omega)
    rw [hy, Nat.add_sub_cancel_left] at r1
    have n4 : (2 * S₁.card + 4) * t = 2 * (S₁.card * (e + 1)) + 2 * ((S₁.card + 1) * y) + 2 * t + 2 * (e + 1) := by
      rw [hy]; ring
    rw [n4]
    omega

/-- **The lifting theorem for the doubled walk.** -/
theorem hamilton_of_double {G : Type u} [Group G] [Fintype G] [DecidableEq G] {Q : Type v} [Group Q] [Finite Q] {a b c w : G}
    (I : Invs a b c) (h3 : (a * b) ^ 3 = 1) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hw : w = a * b * a * c) {φ : G →* Q} (hφ : Function.Surjective φ) (hN : Two a (Subgroup.closure {b, c}) φ)
    (hN1 : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → a * n * a ∈ Subgroup.closure {b, c} → n = 1)
    (hw1 : φ (w * w) = 1) (hfix : a * (w * w) * a ∈ Subgroup.closure {b, c})
    (h2 : ∀ j : ℕ, ((a * (w * w) ^ j * b * a : G) : G ⧸ Subgroup.closure {b, c}) = ((w * w) ^ j * b * a : G))
    {p₀ p₁ q₀ q₁ : Q ⧸ (Subgroup.closure {b, c}).map φ} (e0 : p₀ = (φ 1 : Q)) (e1 : p₁ = (φ w : Q)) (e2 : q₀ = (φ a : Q))
    (e3 : q₁ = (φ (w * a) : Q)) (d1 : p₀ ≠ p₁) (d2 : p₀ ≠ q₀) (d3 : p₀ ≠ q₁) (d4 : p₁ ≠ q₀) (d5 : p₁ ≠ q₁) (d6 : q₀ ≠ q₁)
    {S₁ S₂ : Finset Q} (s1 : JoinsAll (φ a) (φ b) ({p₀, p₁, q₀, q₁} : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S₁)
    (s1' : 2 * S₁.card + 4 = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))
    (s2 : JoinsAll (φ a) (φ b) ({p₀, p₁} : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S₂)
    (s2' : 2 * S₂.card + 2 = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have braid := PathTheorem.braid_of_pow I h3
  have hwk : ∀ j : ℤ, φ ((w * w) ^ j) = 1 := fun j => by rw [map_zpow, hw1, one_zpow]
  have hodd : ∀ j : ℤ, φ (w ^ (2 * j + 1)) = φ w := fun j => by
    rw [zpow_add, ← Tw.uu, map_mul, hwk, one_mul, zpow_one]
  have heven : ∀ j : ℤ, φ (w ^ (2 * j)) = 1 := fun j => by rw [← Tw.uu, hwk]
  have dn : ∀ g g' : G, (g : G ⧸ Subgroup.closure {b, c}) = g' →
      ((φ g : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ g' : Q) := fun g g' h =>
    congrArg (down φ (Subgroup.closure {b, c})) h
  have T : Tw a b c (Subgroup.closure {b, c}) w χ := by
    have fixz : ∀ j : ℤ, a * (w * w) ^ j * a ∈ Subgroup.closure {b, c} := fun j => by
      have := (Subgroup.closure {b, c}).zpow_mem hfix j
      rwa [show a * (w * w) * a = a * (w * w) * a⁻¹ by rw [inv_eq_of_mul_eq_one_left I.a2], conj_zpow,
        inv_eq_of_mul_eq_one_left I.a2] at this
    refine ⟨I, braid, hw, rfl, hfix, fun n hn => ?_, fun n hn => ?_, xa, xb, xc⟩
    · have h := dn 1 (w ^ n * a) (by rw [QuotientGroup.eq]; simpa using hn)
      rw [map_mul] at h
      rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
      · rw [heven, one_mul] at h; exact d2 (by rw [e0, e2, h])
      · rw [hodd, ← map_mul] at h; exact d3 (by rw [e0, e3, h])
    · rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
      · rw [← Tw.uu] at hn ⊢
        exact hN1 _ (MonoidHom.mem_ker.2 (hwk j)) hn (fixz j)
      · have h := dn 1 (w ^ (2 * j + 1)) (by rw [QuotientGroup.eq]; simpa using hn)
        rw [hodd] at h; exact absurd (by rw [e0, e1, h]) d1
  exact double_core T hφ hN hN1 hw1 h2 e0 e1 e2 e3 d1 d2 d3 d4 d5 d6 s1 s1' s2 s2'

end ReflLiftAb
