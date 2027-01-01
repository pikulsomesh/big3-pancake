import ReflLiftAb.HalfNeg
import ReflLiftAb.SixFinal

/-! `k ≡ -1`, `|bc|/|x| ≥ 8`, without a condition on the parities. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

/-- `k ≡ -1`, `X` of even order, and forests for two sets in the quotient `Q'` by `⟨X², Z²⟩`. -/
theorem hamilton_of_neg_half [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd' : 2 * d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i - 1) (h8 : 6 ≤ d)
    (ht : Even (orderOf (Xx b c d)))
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (S' : Set' a b c r (Subgroup.closure {b, c}) k (2 * d))
    {Q' : Type u} [Group Q'] [Finite Q'] {ψ : G →* Q'} (hψ : Function.Surjective ψ) (hker : ψ.ker = S'.N)
    (hsm : ∀ Z : Finset (Q' ⧸ (Subgroup.closure {b, c}).map ψ), ∀ w, w = a * b * a * c →
      (Z = {qp ψ _ 1, qp ψ _ (w * w), qp ψ _ w, qp ψ _ (w * w * w)} ∧ Z.card = 4 ∨
        Z = {qp ψ _ a, qp ψ _ (w * a), qp ψ _ 1, qp ψ _ (w * w), qp ψ _ w, qp ψ _ (w * w * w)} ∧ Z.card = 6) →
      Even (Nat.card (Q' ⧸ (Subgroup.closure {b, c}).map ψ) + Z.card) →
      (∀ p ∈ Z, ∃ q ∈ Z, Arc (ψ a) ((Subgroup.closure {b, c}).map ψ) p q) →
      ∃ T : Finset Q', JoinsAll (ψ a) (ψ b) (Z : Set (Q' ⧸ (Subgroup.closure {b, c}).map ψ)) T ∧
        2 * T.card + Z.card = Nat.card (Q' ⧸ (Subgroup.closure {b, c}).map ψ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hd : d ∣ orderOf (c * b) := (Dvd.intro_left 2 rfl).trans hd'
  have hψ2 : ∀ g, ψ g = 1 ↔ g ∈ S'.N := fun g => S'.kN hker
  have pt := fun {g g'} => S'.pt hker (g := g) (g' := g')
  have g1 := S'.two hker
  have g2 := S'.triv hker
  have dt := S.deg_eq hk hφ
  have ds := S'.deg_eq hker hψ
  have pt1 := card_points (D := Subgroup.closure {b, c}) hφ
  have pt2 := card_points (D := Subgroup.closure {b, c}) hψ
  have hb8 := fun {j : ℤ} (hj : k = (2 * d : ℕ) * j - 1) => hamilton_of_neg_eight I h3 xa xb xc S' hd' hj (by omega) hψ hker
  have t0 : 0 < orderOf (Xx b c d) := orderOf_pos _
  have hdd : deg φ (Subgroup.closure {b, c}) = 2 * deg ψ (Subgroup.closure {b, c}) := by
    rw [dt, ds, Xtwo]
    obtain ⟨m, hm⟩ := ht
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, orderOf_pow_of_dvd (x := Xx b c d) (n := 2) (by norm_num) ⟨m, by omega⟩]; omega
  have hv : Even (Nat.card ((Q') ⧸ (Subgroup.closure {b, c}).map ψ)) := by
    rw [pt1, hdd] at pt2
    have p0 : 0 < deg ψ (Subgroup.closure {b, c}) := by omega
    have := Nat.eq_of_mul_eq_mul_right p0 ((by rw [← pt2]; ring : Nat.card ((Q') ⧸ (Subgroup.closure {b, c}).map ψ) * deg ψ (Subgroup.closure {b, c}) =
      (2 * Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) * deg ψ (Subgroup.closure {b, c})))
    rw [this]; exact even_two_mul _
  rcases Int.even_or_odd' i with ⟨j, rfl | hij⟩
  · exact hb8 (j := j) (by rw [hi]; push_cast; ring) hv
  have io : Odd i := ⟨j, hij⟩
  obtain ⟨T, h2, hw1, d1, d2, d3, d4, d5, d6⟩ := neg_tw I h3 xa xb xc S hd hi (by omega) hφ hk
  have hw := S.sq hi
  have hub : ∀ g : G, ((g * (a * b * a * c) : G) : G ⧸ Subgroup.closure {b, c}) = (g * b * a : G) := fun g => by
    rw [S.braid, QuotientGroup.eq, show (g * (b * a * b * c))⁻¹ * (g * b * a) = (b * c)⁻¹ by group]
    exact Subgroup.inv_mem _ (Subgroup.mul_mem _ S.bD S.cD)
  have hsm := fun Z => hsm Z _ rfl
  generalize a * b * a * c = w at *
  -- two lifts of a point
  have tw : ∀ g, ((ψ g : Q') : (Q') ⧸ (Subgroup.closure {b, c}).map ψ) ≠ (ψ (g * (w * w)) : Q') := fun g h => by
    obtain ⟨e, he, n, ⟨p, q, rfl⟩, hn⟩ := pt h
    rw [inv_mul_cancel_left, hw, Xtwo, S.Ztwo, ← zpow_mul, ← zpow_mul] at hn
    have h5 : Zz a b c d ^ (-i - 2 * q) ∈ Subgroup.closure {b, c} := by
      rw [zpow_sub, hn, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      exact Subgroup.mul_mem _ he (S.XD _)
    have h6 := orderOf_dvd_iff_zpow_eq_one.2 (S.Z_free h5).1
    have h7 : (2 : ℤ) ∣ -i - 2 * q := (by exact_mod_cast even_iff_two_dvd.1 ht : (2 : ℤ) ∣ orderOf (Xx b c d)).trans h6
    omega
  have hle : ψ.ker ≤ φ.ker := by rw [hker, hk]; exact S.dbl_le S'
  have red : ∀ g g' : G, ((ψ g : Q') : (Q') ⧸ (Subgroup.closure {b, c}).map ψ) = (ψ g' : Q') →
      ((φ g : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ g' : Q) := fun g g' h => by
    obtain ⟨e, he, n, hn, h5⟩ := pt h
    have h6 : φ n = 1 := hle (by rw [hker]; exact hn)
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, h5, map_mul, h6, mul_one]
    exact Subgroup.mem_map_of_mem _ he
  have f2 : φ (w * w * w) = φ w := by rw [map_mul φ (w * w), hw1, one_mul]
  have f3 : φ (w * w) = φ 1 := by rw [hw1, map_one]
  have tw1 := tw 1
  have tw2 := tw w
  rw [one_mul] at tw1
  rw [← mul_assoc] at tw2
  have hw2 : ψ (w * w * (w * w)) = 1 := by
    rw [hψ2, hw, ← zpow_add, show -i + -i = 2 * (-i) by ring, zpow_mul, ← S.Ztwo]
    exact S'.ZN _
  have ho2 : Even (orderOf (w * w)) := by
    have h5 := pow_orderOf_eq_one (w * w)
    nth_rewrite 1 [hw] at h5
    rw [← zpow_natCast, ← zpow_mul] at h5
    have h6 := orderOf_dvd_iff_zpow_eq_one.2 (S.Z_free (i := -i * (orderOf (w * w) : ℤ)) (by rw [h5]; exact Subgroup.one_mem _)).1
    have h7 : Even (-i * (orderOf (w * w) : ℤ)) := even_iff_two_dvd.2 ((by exact_mod_cast even_iff_two_dvd.1 ht : (2 : ℤ) ∣ orderOf (Xx b c d)).trans h6)
    rcases Int.even_mul.1 h7 with h8 | h8
    · exact absurd io (Int.not_odd_iff_even.2 (even_neg.1 h8))
    · exact_mod_cast h8
  -- arcs
  have a2 : ψ a * ψ a = 1 := by rw [← map_mul, S.a2, map_one]
  have arcA : ∀ g, Arc (ψ a) ((Subgroup.closure {b, c}).map ψ) (ψ g : Q') (ψ (g * a) : Q') := fun g => ⟨ψ g, rfl, by rw [map_mul]⟩
  have arcU : ∀ g, Arc (ψ a) ((Subgroup.closure {b, c}).map ψ) (ψ g : Q') (ψ (g * w) : Q') := fun g =>
    ⟨ψ (g * b), by rw [map_mul]; exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ S.bD), by
      rw [← map_mul]; exact (congrArg (down ψ (Subgroup.closure {b, c})) (hub g)).symm⟩
  let F : Finset ((Q') ⧸ (Subgroup.closure {b, c}).map ψ) :=
    {qp ψ (Subgroup.closure {b, c}) 1, qp ψ (Subgroup.closure {b, c}) (w * w), qp ψ (Subgroup.closure {b, c}) w, qp ψ (Subgroup.closure {b, c}) (w * w * w)}
  have c4 : F.card = 4 := by
    have n1 : qp ψ (Subgroup.closure {b, c}) 1 ≠ (ψ w : Q') := fun h => d1 (red _ _ h)
    have n2 : qp ψ (Subgroup.closure {b, c}) 1 ≠ (ψ (w * w * w) : Q') := fun h => d1 (by
      have := red _ _ h; rwa [f2] at this)
    have n3 : qp ψ (Subgroup.closure {b, c}) (w * w) ≠ (ψ w : Q') := fun h => d1 (by
      have := red _ _ h; rwa [f3] at this)
    have n4 : qp ψ (Subgroup.closure {b, c}) (w * w) ≠ (ψ (w * w * w) : Q') := fun h => d1 (by
      have := red _ _ h; rwa [f3, f2] at this)
    simp only [F]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair tw2]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n3, n4⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨tw1, n1, n2⟩
  have i0 : qp ψ (Subgroup.closure {b, c}) a ∉ F := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => d2 (red _ _ h).symm, fun h => d2 ?_, fun h => d4 (red _ _ h).symm, fun h => d4 ?_⟩
    · have := (red _ _ h).symm; rwa [f3] at this
    · have := (red _ _ h).symm; rwa [f2] at this
  have i1 : qp ψ (Subgroup.closure {b, c}) (w * a) ∉ F := by
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => d3 (red _ _ h).symm, fun h => d3 ?_, fun h => d5 (red _ _ h).symm, fun h => d5 ?_⟩
    · have := (red _ _ h).symm; rwa [f3] at this
    · have := (red _ _ h).symm; rwa [f2] at this
  have i6 : qp ψ (Subgroup.closure {b, c}) a ≠ qp ψ (Subgroup.closure {b, c}) (w * a) := fun h => d6 (red _ _ h)
  have c6 : (insert (qp ψ (Subgroup.closure {b, c}) a) (insert (qp ψ (Subgroup.closure {b, c}) (w * a)) F)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨i6, i0⟩), Finset.card_insert_of_notMem i1, c4]
  have m1 : qp ψ (Subgroup.closure {b, c}) 1 ∈ F := by simp [F]
  have m2 : qp ψ (Subgroup.closure {b, c}) w ∈ F := by simp [F]
  have m3 : qp ψ (Subgroup.closure {b, c}) (w * w) ∈ F := by simp [F]
  have m4 : qp ψ (Subgroup.closure {b, c}) (w * w * w) ∈ F := by simp [F]
  have A4 : ∀ p ∈ F, ∃ q ∈ F, Arc (ψ a) ((Subgroup.closure {b, c}).map ψ) p q := by
    have x1 := arcU 1
    rw [one_mul] at x1
    have x2 := arcU (w * w)
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨_, m2, x1⟩, ⟨_, m4, x2⟩, ⟨_, m1, arc_symm a2 x1⟩, ⟨_, m3, arc_symm a2 x2⟩]
  have A6 : ∀ p ∈ (insert (qp ψ (Subgroup.closure {b, c}) a) (insert (qp ψ (Subgroup.closure {b, c}) (w * a)) F)),
      ∃ q ∈ (insert (qp ψ (Subgroup.closure {b, c}) a) (insert (qp ψ (Subgroup.closure {b, c}) (w * a)) F)),
      Arc (ψ a) ((Subgroup.closure {b, c}).map ψ) p q := by
    have x1 := arcA 1
    rw [one_mul] at x1
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m1), arc_symm a2 x1⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m2), arc_symm a2 (arcA w)⟩
    · obtain ⟨q, hq, h⟩ := A4 p hp
      exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq), h⟩
  obtain ⟨S₁, s1, s1'⟩ := hsm _ (Or.inr ⟨rfl, c6⟩) (by rw [c6]; exact hv.add (by decide)) A6
  obtain ⟨S₂, s2, s2'⟩ := hsm _ (Or.inl ⟨rfl, c4⟩) (by rw [c4]; exact hv.add (by decide)) A4
  rw [c6] at s1'; rw [c4] at s2'
  refine half_core T (S.two hk) hw1 h2 d2 d4 d6 hψ g1 g2 hle hw2 ho2 ?_ (F := (F : Set _)) ?_ rfl rfl ?_ ?_ ?_ i6
    (S₁ := S₁) (S₂ := S₂) ?_ s1' s2 s2'
  · rw [← hdd]; exact card_deg I.a2 (S.triv hk)
  · simp only [F, Finset.coe_insert, Finset.coe_singleton]
  · rw [Set.ncard_coe_finset, c4]
  · exact fun h => i0 (Finset.mem_coe.1 h)
  · exact fun h => i1 (Finset.mem_coe.1 h)
  · rw [Finset.coe_insert, Finset.coe_insert] at s1; exact s1

/-- `k ≡ -1`, `d ≥ 8`, `X` of even order. -/
theorem hamilton_of_neg_half_eight [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd' : 2 * d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i - 1) (h8 : 8 ≤ d)
    (ht : Even (orderOf (Xx b c d)))
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (S' : Set' a b c r (Subgroup.closure {b, c}) k (2 * d)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hM := S'.normal
  refine hamilton_of_neg_half I h3 xa xb xc S hd' hi (by omega) ht hφ hk S' (QuotientGroup.mk'_surjective S'.N) (QuotientGroup.ker_mk' _)
    fun Z w _ hZ hv hA => ?_
  refine S'.small' (QuotientGroup.ker_mk' _) (QuotientGroup.mk'_surjective S'.N) hd' (by omega) ?_ hv hA ?_
  · exact Finset.card_pos.1 (by omega)
  · rcases hZ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> omega
end
end ReflLiftAb
