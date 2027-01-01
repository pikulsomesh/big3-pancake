import ReflLiftAb.Quo

/-! `k ≡ 1` modulo `d`: then `(ac)²` lies in `N`, and the walk `D, aD` with the letters `c, c` is closed in `G/N`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {Q : Type u} [Group Q] {a : Q} {D : Subgroup Q}
lemma arc_of (x y : Q) (h : x * a = y) : Arc a D (x : Q) (y : Q) := ⟨x, rfl, by rw [h]⟩
lemma arc_symm (ha : a * a = 1) {p q : Q ⧸ D} (h : Arc a D p q) : Arc a D q p := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨g * a, rfl, by rw [mul_assoc, ha, mul_one]⟩
end

variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

/-- the point of `G/N` below `gD` -/
abbrev qp {Q : Type u} [Group Q] (φ : G →* Q) (D : Subgroup G) (g : G) : Q ⧸ D.map φ := ((φ g : Q) : Q ⧸ D.map φ)

theorem hamilton_of_set [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i + 1)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (hF : ∀ Z : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ),
      (Z = {qp φ _ 1, qp φ _ a} ∨ Z = {qp φ _ (b * a), qp φ _ 1, qp φ _ a} ∨
        Z = {qp φ _ ((c * b) ^ (2 : ℤ) * a), qp φ _ 1, qp φ _ a} ∨
        Z = {qp φ _ ((c * b) ^ (2 : ℤ) * b * a), qp φ _ 1, qp φ _ a}) →
      Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) + Z.card) →
      ∃ S : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S ∧
        2 * S.card + Z.card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))
    (d4 : 4 ≤ d) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hk1 : ∀ {n}, n ∈ S.N → φ n = 1 := fun h => (S.kN hk).2 h
  have hcD : c ∈ Subgroup.closure {b, c} := S.cD
  -- the walk
  have hr : r = Xx b c d ^ i * c := by
    rw [S.eq, hi, zpow_add, zpow_one, ← S.Xpow]; simp only [mul_assoc, S.b2, mul_one]
  have hw : walk a (fun _ => c) 2 = Zz a b c d ^ (-i) * Xx b c d ^ i := by
    have h1 := S.ar
    rw [hr] at h1
    have h2 : Zz a b c d ^ i * (a * c) = Xx b c d ^ i * c * a := by
      rw [← h1, S.Zpow]; simp only [mul_assoc]; rw [← mul_assoc a a, S.a2, one_mul]
    have h4 : a * c = Zz a b c d ^ (-i) * (Xx b c d ^ i * c * a) := by rw [← h2, ← mul_assoc, ← zpow_add]; simp
    simp only [walk, one_mul]
    rw [mul_assoc (a * c), h4]
    nth_rewrite 2 [show c = c from rfl]
    have : c * a * (a * c) = 1 := by rw [mul_assoc, ← mul_assoc a, S.a2, one_mul, S.c2]
    calc Zz a b c d ^ (-i) * (Xx b c d ^ i * c * a) * (Zz a b c d ^ (-i) * (Xx b c d ^ i * c * a))
        = Zz a b c d ^ (-i) * Xx b c d ^ i * (c * a * (Zz a b c d ^ (-i) * (Xx b c d ^ i * c * a))) := by simp only [mul_assoc]
      _ = _ := by rw [← h4, this, mul_one]
  have hwN : ∀ m : ℤ, walk a (fun _ => c) 2 ^ m = Zz a b c d ^ (-i * m) * Xx b c d ^ (i * m) := fun m => by
    rw [hw, (S.cXZ i (-i)).symm.mul_zpow, zpow_mul, zpow_mul]
  have hwD : ∀ m : ℤ, walk a (fun _ => c) 2 ^ m ∈ Subgroup.closure {b, c} → walk a (fun _ => c) 2 ^ m = 1 := fun m hm => by
    rw [hwN] at hm ⊢
    have h1 := (S.Z_free (i := -i * m) (by
      have := Subgroup.mul_mem _ hm (Subgroup.inv_mem _ (S.XD (i * m))); rwa [mul_inv_cancel_right] at this))
    rw [h1.2, one_mul, ← inv_eq_one, ← zpow_neg, ← h1.1]; congr 1; ring
  have cl : φ (walk a (fun _ => c) 2) = 1 := hk1 (by rw [hw]; exact S.N.mul_mem (S.ZN _) (S.XN _))
  have q0 : ((walk (φ a) (φ ∘ fun _ => c) 0 : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ 1 : Q) := by
    rw [map_one]; rfl
  have q1 : ((walk (φ a) (φ ∘ fun _ => c) 1 : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ a : Q) := by
    simp only [walk, one_mul, Function.comp]
    exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ hcD)
  have n01 : qp φ (Subgroup.closure {b, c}) 1 ≠ (φ a : Q) := by
    have := S.p0 hk (Subgroup.one_mem _); rwa [one_mul] at this
  have W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) 2 (φ ∘ fun _ => c) := by
    refine ⟨fun _ => Or.inr rfl, by rw [← map_walk, cl], fun i hi j hj h => ?_⟩
    interval_cases i <;> interval_cases j <;> simp only [q0, q1] at h
    exacts [rfl, absurd h n01, absurd h.symm n01, rfl]
  have hPe : ({qp φ (Subgroup.closure {b, c}) 1, qp φ (Subgroup.closure {b, c}) a} : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ)) =
      walkPoints (φ a) ((Subgroup.closure {b, c}).map φ) 2 (φ ∘ fun _ => c) := by
    ext p
    rw [mem_walkPoints, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨0, by omega, q0.symm⟩, ⟨1, by omega, q1.symm⟩]
    · rintro ⟨i, hi, rfl⟩
      interval_cases i
      exacts [Or.inl q0, Or.inr q1]
  have dne : ∀ {m : ℤ}, (d : ℤ) ∣ m → |m| < d → m = 0 := fun h h' => Int.eq_zero_of_abs_lt_dvd h h'
  have hdi : (d : ℤ) ∣ k - 1 := ⟨i, by rw [hi]; ring⟩
  have ea : ∀ x : G, φ (x * a) = φ x * φ a := fun x => map_mul _ _ _
  have s0 : (φ a : Q) = φ ((c * b) ^ (0 : ℤ) * a) := by simp
  have t0 : (φ (b * a) : Q) = φ ((c * b) ^ (0 : ℤ) * b * a) := by simp
  have o1 : ((φ (b * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ 1 : Q) :=
    (S.p0 hk S.bD).symm
  have o2 : ((φ (b * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ a : Q) := by
    rw [s0, t0]; intro h
    have h1 := dvd_add (S.p2 hk hd h.symm) hdi
    have := dne (m := -1) (by convert h1 using 1; ring) (by simp; omega)
    omega
  have o3 : ((φ ((c * b) ^ (2 : ℤ) * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ a : Q) := by
    rw [s0]; intro h
    have := dne (S.p1 hk hd h.symm) (by rw [abs_lt]; omega); omega
  have o4 : ((φ ((c * b) ^ (2 : ℤ) * b * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (φ a : Q) := by
    rw [s0]; intro h
    have h1 := dvd_add (S.p2 hk hd h.symm) hdi
    have := dne (m := 1) (by convert h1 using 1; ring) (by rw [abs_lt]; omega)
    omega
  have o5 : ((φ ((c * b) ^ (2 : ℤ) * a) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠
      (φ ((c * b) ^ (2 : ℤ) * b * a) : Q) := by
    intro h
    have h1 := dvd_add (S.p2 hk hd h) hdi
    have := dne (m := -1) (by convert h1 using 1; ring) (by rw [abs_lt]; omega)
    omega
  have hb2 : φ b * φ a * φ a = φ b := by rw [mul_assoc, ← map_mul, S.a2, map_one, mul_one]
  have hb3 : φ b * φ a * φ b * φ a = φ a * φ b := by
    simp only [← map_mul]; congr 1; rw [← S.braid]; simp only [mul_assoc, S.a2, mul_one]
  have bD' : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have hb2' : ((φ b * φ a * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ 1 : Q) := by
    rw [hb2, map_one]; exact (QuotientGroup.eq.2 (by rw [mul_one]; exact Subgroup.inv_mem _ bD'))
  have hb3' : ((φ b * φ a * φ b * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ a : Q) := by
    rw [hb3]; exact QuotientGroup.mk_mul_of_mem _ bD'
  refine hamilton_of_forests ha hb hc hab hac hbc hgen h3 hφ (S.two hk) (S.triv hk) (r := 2) (by norm_num) (x := fun _ => c)
    (fun _ => Or.inr rfl) W (fun j hj m hm => ?_) ?_ (P := ({qp φ _ 1, qp φ _ a} : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ))) hPe
    (e₀ := φ b * φ a) (e := φ ((c * b) ^ (2 : ℤ))) (E := []) ?_ rfl ?_ ?_ ?_ ?_ ?_
  · interval_cases j
    · refine hwD m ?_
      simpa [walk] using hm
    · have h1 : a * walk a (fun _ => c) 2 ^ m * a ∈ Subgroup.closure {b, c} := by
        have h2 := Subgroup.mul_mem _ (Subgroup.mul_mem _ hcD hm) hcD
        have h4 : c * ((walk a (fun _ => c) 1)⁻¹ * walk a (fun _ => c) 2 ^ m * walk a (fun _ => c) 1) * c =
            a * walk a (fun _ => c) 2 ^ m * a := by
          simp only [walk, one_mul, mul_inv_rev, S.ia, S.ic]
          simp only [← mul_assoc, S.c2, one_mul]; simp only [mul_assoc, S.c2, mul_one]
        rwa [h4] at h2
      rw [hwN] at h1 ⊢
      have h5 : a * (Zz a b c d ^ (-i * m) * Xx b c d ^ (i * m)) * a = Xx b c d ^ (-i * m) * Zz a b c d ^ (i * m) := by
        have e1 : a * (Zz a b c d ^ (-i * m) * Xx b c d ^ (i * m)) * a =
            a * Zz a b c d ^ (-i * m) * a * (a * Xx b c d ^ (i * m) * a) := by
          rw [show a * Zz a b c d ^ (-i * m) * a * (a * Xx b c d ^ (i * m) * a) =
            a * Zz a b c d ^ (-i * m) * (a * a) * Xx b c d ^ (i * m) * a by simp only [mul_assoc], S.a2, mul_one]
          simp only [mul_assoc]
        rw [e1, S.aZa, S.Zpow (i * m)]
      rw [h5] at h1
      have h6 := S.Z_free (i := i * m) (by
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ (S.XD (-i * m))) h1; rwa [inv_mul_cancel_left] at this)
      rw [h6.1, mul_one, neg_mul, zpow_neg, h6.2, inv_one]
  · rw [S.deg_eq hk hφ]
    refine orderOf_dvd_of_pow_eq_one ?_
    have h1 := hwN (orderOf (Xx b c d))
    rw [zpow_natCast] at h1
    have h2 : ∀ j : ℤ, Xx b c d ^ (j * orderOf (Xx b c d)) = 1 := fun j => by
      rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    rw [h1, S.Zpow, h2, h2, mul_one, mul_one, S.a2]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← ea]
      intro h
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 h) with h | h
      exacts [o1 h, o2 (Finset.mem_singleton.1 h)]
    · rw [hb2']; exact fun h => h (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    · rw [hb3']; exact fun h => h (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · refine Set.eq_univ_of_forall fun p => ?_
      by_cases h : p ∈ ({qp φ (Subgroup.closure {b, c}) 1, qp φ (Subgroup.closure {b, c}) a} : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ))
      · rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hb2'.symm))
        · exact Or.inr (Or.inr (Or.inr hb3'.symm))
      · exact Or.inl (by simpa using h)
  · have : ((φ ((c * b) ^ (2 : ℤ)) : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = (φ 1 : Q) := by
      rw [map_one, QuotientGroup.eq, mul_one]; exact Subgroup.inv_mem _ (Subgroup.mem_map_of_mem _ (S.sD 2))
    rw [this]; exact Finset.mem_insert_self _ _
  · rw [← ea, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(S.p0 hk (S.sD 2)).symm, o3⟩
  · rw [← map_mul, ← map_mul, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(S.p0 hk (Subgroup.mul_mem _ (S.sD 2) S.bD)).symm, o4⟩
  · rw [← ea, ← map_mul, ← map_mul]; exact o5
  · intro Z hZ
    refine hF Z ?_
    simpa only [← map_mul] using hZ

end ReflLiftAb
