import ReflLiftAb.NegFinal

/-! The doubled walk over two quotients: `φ` for the points of the walk, `ψ` (a smaller kernel) for the other points. It is used
when the number of points of the first quotient is odd. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift CoreLoop Classical PathTheorem
open TheoremD hiding Good Good.const Good.connected

universe u v

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

theorem half_core {G : Type u} [Group G] [Fintype G] [DecidableEq G] {Q Q' : Type v} [Group Q] [Finite Q] [Group Q'] [Finite Q'] {a b c w : G}
    {D : Subgroup G} {χ : G →* ℤˣ} (T : Tw a b c D w χ) {φ : G →* Q} (hN : Two a D φ)
    (hw1 : φ (w * w) = 1)
    (h2 : ∀ j : ℕ, ((a * (w * w) ^ j * b * a : G) : G ⧸ D) = ((w * w) ^ j * b * a : G))
    (d2 : ((φ 1 : Q) : Q ⧸ D.map φ) ≠ (φ a : Q)) (d4 : ((φ w : Q) : Q ⧸ D.map φ) ≠ (φ a : Q))
    (d6 : ((φ a : Q) : Q ⧸ D.map φ) ≠ (φ (w * a) : Q))
    {ψ : G →* Q'} (hψ : Function.Surjective ψ) (hM : Two a D ψ) (hM1 : ∀ n ∈ ψ.ker, n ∈ D → a * n * a ∈ D → n = 1)
    (hle : ψ.ker ≤ φ.ker) (hw2 : ψ (w * w * (w * w)) = 1) (ho2 : Even (orderOf (w * w)))
    (hdeg : Nat.card ↥(φ.ker ⊓ D) ≤ 2 * deg ψ D)
    {F : Set (Q' ⧸ D.map ψ)} {q₀ q₁ : Q' ⧸ D.map ψ}
    (hF : F = {((ψ 1 : Q') : Q' ⧸ D.map ψ), ((ψ (w * w) : Q') : Q' ⧸ D.map ψ), ((ψ w : Q') : Q' ⧸ D.map ψ), ((ψ (w * w * w) : Q') : Q' ⧸ D.map ψ)})
    (e2 : q₀ = (ψ a : Q')) (e3 : q₁ = (ψ (w * a) : Q'))
    (c4 : F.ncard = 4) (i0 : q₀ ∉ F) (i1 : q₁ ∉ F) (i6 : q₀ ≠ q₁)
    {S₁ S₂ : Finset Q'} (s1 : JoinsAll (ψ a) (ψ b) (insert q₀ (insert q₁ F)) S₁)
    (s1' : 2 * S₁.card + 6 = Nat.card (Q' ⧸ D.map ψ))
    (s2 : JoinsAll (ψ a) (ψ b) F S₂)
    (s2' : 2 * S₂.card + 4 = Nat.card (Q' ⧸ D.map ψ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hwk : ∀ j : ℤ, φ ((w * w) ^ j) = 1 := fun j => by rw [map_zpow, hw1, one_zpow]
  have hodd : ∀ j : ℤ, φ (w ^ (2 * j + 1)) = φ w := fun j => by
    rw [zpow_add, ← Tw.uu, map_mul, hwk, one_mul, zpow_one]
  have heven : ∀ j : ℤ, φ (w ^ (2 * j)) = 1 := fun j => by rw [← Tw.uu, hwk]
  have hev2 : ∀ j : ℕ, Even j → ψ ((w * w) ^ j) = 1 := fun j ⟨m, hm⟩ => by
    rw [hm, ← two_mul, pow_mul, pow_two, map_pow, hw2, one_pow]
  have dn : ∀ g g' : G, (g : G ⧸ D) = g' →
      ((φ g : Q) : Q ⧸ D.map φ) = (φ g' : Q) := fun g g' h =>
    congrArg (down φ D) h
  have H := T.H
  have Hq := Hex.map H ψ
  obtain ⟨e, f, he, hf1, hf2, hf3, main⟩ := T.hamilton (fun h => d6 (by rw [dn _ _ h])) h2 (fun j n h => by
    have h := dn _ _ h
    rw [map_mul, ← zpow_natCast, hwk, mul_one] at h
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · rw [heven] at h; exact d2 (by rw [map_one, h])
    · rw [hodd] at h; exact d4 (by rw [h])) (fun j h => by
    have h := dn _ _ h
    rw [map_mul, ← zpow_natCast, hwk, mul_one] at h
    exact d6 (by rw [h]))
  have hf4 : ∀ j ∈ Finset.Icc (e + 1) (2 * e), Even (f j) := fun j hj => hf3 ho2 j hj
  obtain ⟨l1, S₀, l2, l3⟩ := T.sides hN hw1
  have l4 := card_deg (φ := ψ) (D := D) T.I.a2 hM1
  have l5 := card_points (D := D) hψ
  set t := deg ψ D with ht
  set o := orderOf (w * w) with ho
  have Fne : ((ψ 1 : Q') : Q' ⧸ D.map ψ) ∈ F := by rw [hF]; exact Or.inl rfl
  have c6 : (insert q₀ (insert q₁ F) : Set (Q' ⧸ D.map ψ)).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem (by rintro (h | h); exacts [i6 h, i0 h]) (Set.toFinite _), Set.ncard_insert_of_notMem i1 (Set.toFinite _), c4]
  obtain ⟨E₁, u1, u2⟩ := order Hq S₁.card S₁ _ rfl ⟨q₀, Or.inl rfl⟩ s1 (by rw [c6]; omega)
  obtain ⟨E₂, u3, u4⟩ := order Hq S₂.card S₂ _ rfl ⟨_, Fne⟩ s2 (by rw [c4]; omega)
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
  have Je : ∀ j ∈ J, Even j := fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Even.zero
    · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
      exact hf4 j hj'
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
  have hK0 : ∀ x ∈ K 1, down ψ D x = q₀ := by
    rintro _ ⟨j, hj, rfl⟩
    change ((ψ _ : Q') : Q' ⧸ D.map ψ) = _
    rw [one_mul, map_mul, hev2 j (Je j hj), mul_one, e2]
  have hK1 : ∀ x ∈ K w, down ψ D x = q₁ := by
    rintro _ ⟨j, hj, rfl⟩
    change ((ψ _ : Q') : Q' ⧸ D.map ψ) = _
    rw [← mul_assoc, map_mul, hev2 j (Je j hj), mul_one, e3]
  have et : e + 1 ≤ t := by
    rw [← cK 1, ht, ← card_above hψ q₀]
    exact Set.ncard_le_ncard (fun x hx => hK0 x hx) (Set.toFinite _)
  -- the points above the walk
  have side : ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ n : ℤ, R z (w ^ n : G)) → R z (a : G) → Gl a b S₀ R →
      ∀ q, down ψ D q ∈ F → R z q := fun R z hz hza hR q hq => by
    refine l3 R z hz hza hR q ?_
    have red : ∀ g : G, down ψ D q = (ψ g : Q') → down φ D q = (φ g : Q) := fun g h => by
      obtain ⟨y, rfl, hy⟩ := lift_mem h
      have h3 : g⁻¹ * y ∈ φ.ker := hle (by rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel])
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h3
      change ((φ y : Q) : Q ⧸ D.map φ) = _
      rw [h3]
    rw [hF] at hq
    rcases hq with hq | hq | hq | hq
    · exact Or.inl (red _ hq)
    · left; rw [red _ hq, hw1, map_one]
    · exact Or.inr (red _ hq)
    · right; rw [red _ hq, map_mul φ (w * w), hw1, one_mul]
  -- one layer
  obtain ⟨L₀, hL, hL'⟩ := Set.exists_subset_card_eq (s := Fb ψ D q₀) (n := e + 1) (by rw [card_above hψ]; omega)
  let An : Set (G ⧸ D) := Set.range (fun n : ℤ => ((w ^ n : G) : G ⧸ D)) ∪ K 1 ∪ K w
  have z0 : ((a : G) : G ⧸ D) ∈ K 1 := ⟨0, by simp [J], by simp⟩
  have z1 : ((w * a : G) : G ⧸ D) ∈ K w := ⟨0, by simp [J], by simp⟩
  obtain ⟨S₃, L, m1, m2, -, m3⟩ := layer H hψ hM l4 (j := e + 1) (by omega) et (u₀ := q₀) hL hL' E₁ _ An u2 (by
    rintro p (rfl | rfl | hp)
    · exact ⟨_, Or.inl (Or.inr z0), e2.symm⟩
    · exact ⟨_, Or.inr z1, e3.symm⟩
    · rw [hF] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨_, Or.inl (Or.inl ⟨0, rfl⟩), by beta_reduce; rw [zpow_zero]; rfl⟩
      · exact ⟨_, Or.inl (Or.inl ⟨2, rfl⟩), by beta_reduce; rw [zpow_two]; rfl⟩
      · exact ⟨_, Or.inl (Or.inl ⟨1, rfl⟩), by beta_reduce; rw [zpow_one]; rfl⟩
      · exact ⟨_, Or.inl (Or.inl ⟨3, rfl⟩), by beta_reduce; rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, zpow_add, zpow_add, zpow_one]; rfl⟩)
  -- the rest
  let M : Set (G ⧸ D) := {x | x ∈ L ∧ down ψ D x ∉ (insert q₀ (insert q₁ F) : Set (Q' ⧸ D.map ψ))} ∪ K 1 ∪ K w
  obtain ⟨S₄, r1, r2⟩ := pairs (o := e + 1) (W := M) H hψ hM E₂ _ (fun p hp => by
    by_cases h0 : p = q₀
    · have : M ∩ down ψ D ⁻¹' {p} = K 1 := by
        ext x; constructor
        · rintro ⟨(hx | hx) | hx, hx'⟩
          · exact absurd (Or.inl ((show down ψ D x = p from hx').trans h0)) hx.2
          · exact hx
          · exact absurd (((show down ψ D x = p from hx').trans h0).symm.trans (hK1 x hx)) i6
        · exact fun hx => ⟨Or.inl (Or.inr hx), by rw [h0]; exact hK0 x hx⟩
      rw [this, cK]
    by_cases h1 : p = q₁
    · have : M ∩ down ψ D ⁻¹' {p} = K w := by
        ext x; constructor
        · rintro ⟨(hx | hx) | hx, hx'⟩
          · exact absurd (Or.inr (Or.inl ((show down ψ D x = p from hx').trans h1))) hx.2
          · exact absurd ((hK0 x hx).symm.trans ((show down ψ D x = p from hx').trans h1)) i6
          · exact hx
        · exact fun hx => ⟨Or.inr hx, by rw [h1]; exact hK1 x hx⟩
      rw [this, cK]
    have hp4 : p ∉ (insert q₀ (insert q₁ F) : Set (Q' ⧸ D.map ψ)) := by
      rintro (h | h | h)
      exacts [h0 h, h1 h, hp h]
    have : M ∩ down ψ D ⁻¹' {p} = L ∩ Fb ψ D p := by
      ext x; constructor
      · rintro ⟨(hx | hx) | hx, hx'⟩
        · exact ⟨hx.1, hx'⟩
        · exact absurd ((show down ψ D x = p from hx').symm.trans (hK0 x hx)) h0
        · exact absurd ((show down ψ D x = p from hx').symm.trans (hK1 x hx)) h1
      · rintro ⟨hx, hx'⟩
        exact ⟨Or.inl (Or.inl ⟨hx, by rw [show down ψ D x = p from hx']; exact hp4⟩), hx'⟩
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
    have g0 := side R z hz hza fun f hf => hR f (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
    have g1 := m3 R z (by
      rintro x ((⟨n, rfl⟩ | hx) | hx)
      · exact hz n
      · exact k0 x hx
      · exact k1 x hx) fun f hf => hR f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
    refine r2 R z ?_ g0 fun f hf => hR f (Finset.mem_union_right _ hf)
    rintro x ((hx | hx) | hx)
    exacts [g1 x hx.1, k0 x hx, k1 x hx]
  · have n1 := Finset.card_union_le (S₀ ∪ S₃) S₄
    have n2 := Finset.card_union_le S₀ S₃
    rw [u1] at m1; rw [u3] at r1
    have n3 : S₂.card = S₁.card + 1 := by omega
    rw [l5, ← s1']
    rw [n3, ← ht] at r1
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le et
    rw [hy, Nat.add_sub_cancel_left] at r1
    have n4 : (2 * S₁.card + 6) * t = 2 * (S₁.card * (e + 1)) + 2 * ((S₁.card + 1) * y) + 4 * t + 2 * t - 2 * y := by
      have : (2 * S₁.card + 6) * t + 2 * y = 2 * (S₁.card * (e + 1)) + 2 * ((S₁.card + 1) * y) + 4 * t + 2 * t := by rw [hy]; ring
      omega
    rw [n4]
    omega

end ReflLiftAb
