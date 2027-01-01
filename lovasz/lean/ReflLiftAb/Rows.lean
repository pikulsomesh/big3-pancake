import ReflLiftAb.Torus

/-! Forests of the triangulated torus. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

namespace Tor
variable {Q : Type u} [Group Q] {A B C : Q} {E : Subgroup Q} (O : Tor A B C E)
include O

/-- The torus has `q` rows of `n` points. -/
lemma rows [Finite Q] : ∃ n q : ℕ, 0 < n ∧ 2 ≤ q ∧ q ∣ n ∧ Nat.card (Q ⧸ E) = n * q ∧
    (∀ x y (m : ℤ), pp A B C E (x + n * m) y = pp A B C E x y) ∧
    (∀ x y, ∃ (x' : ℤ) (y' : ℕ), y' < q ∧ pp A B C E x y = pp A B C E x' y') := by
  let L : AddSubgroup ℤ := (Subgroup.zpowers (t0 A B C)).toAddSubgroup.comap (zmultiplesHom (Additive Q) (Additive.ofMul (t1 A B C)))
  have hL : ∀ j, j ∈ L ↔ t1 A B C ^ j ∈ Subgroup.zpowers (t0 A B C) := fun _ => Iff.rfl
  obtain ⟨g₀, hg₀⟩ := (AddSubgroup.isAddCyclic L).exists_generator
  have hk : ∀ n, n ∈ L ↔ ((g₀.1.natAbs : ℕ) : ℤ) ∣ n := fun n => by
    rw [Int.natAbs_dvd]
    constructor
    · intro hn
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg₀ ⟨n, hn⟩)
      have := congrArg Subtype.val hm
      exact ⟨m, by simpa [mul_comm] using this.symm⟩
    · rintro ⟨m, rfl⟩
      have := L.zsmul_mem g₀.2 m
      rwa [smul_eq_mul, mul_comm] at this
  set q := g₀.1.natAbs with hq
  set n := orderOf (t0 A B C) with hn
  have n0 : 0 < n := orderOf_pos _
  have h1 : t1 A B C ^ n = 1 := by
    unfold t1; rw [_root_.conj_pow, hn, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  have hqn : q ∣ n := by
    refine Int.natCast_dvd_natCast.1 ((hk _).1 ((hL _).2 ?_))
    rw [zpow_natCast, h1]; exact Subgroup.one_mem _
  have q0 : 0 < q := Nat.pos_of_dvd_of_pos hqn n0
  have q1 : q ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((hL 1).1 ((hk 1).2 (by rw [h]; simp)))
    have hm : t0 A B C ^ m = t1 A B C := hm.trans (zpow_one _)
    have h2 := O.ct1
    rw [← hm, ← conj_zpow, O.ct0, hm] at h2
    refine O.ne ?_
    rw [O.nb1, O.nb5]
    unfold pp tt
    rw [zpow_zero, one_mul, zpow_one, zpow_one, zpow_neg, zpow_one, ← h2]
  have per : ∀ x y (m : ℤ), pp A B C E (x + n * m) y = pp A B C E x y := fun x y m => by
    unfold pp tt
    rw [zpow_add, zpow_mul, zpow_natCast, hn, pow_orderOf_eq_one, one_zpow, mul_one]
  have red : ∀ x y, ∃ (x' : ℤ) (y' : ℕ), y' < q ∧ pp A B C E x y = pp A B C E x' y' := fun x y => by
    have q0' : (0 : ℤ) < q := by exact_mod_cast q0
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((hL (q * (y / q))).1 ((hk _).2 (dvd_mul_right _ _)))
    have e1 := Int.emod_nonneg y q0'.ne'
    have e2 := Int.emod_lt_of_pos y q0'
    refine ⟨x + m, (y % q).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg e1]
    have hm : t0 A B C ^ m = t1 A B C ^ ((q : ℤ) * (y / q)) := hm
    unfold pp tt
    congr 1
    rw [zpow_add, hm, mul_assoc, ← zpow_add, Int.mul_ediv_add_emod]
  refine ⟨n, q, n0, by omega, hqn, ?_, per, red⟩
  let f : Fin n × Fin q → Q ⧸ E := fun p => pp A B C E p.1.1 p.2.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have h2 : tt A B C (-(x.1 : ℤ) + x'.1) (-(y.1 : ℤ) + y'.1) = 1 := O.inj h
      have h3 : (q : ℤ) ∣ -(y.1 : ℤ) + y'.1 := by
        refine (hk _).1 ((hL _).2 ?_)
        rw [← inv_eq_of_mul_eq_one_right h2]
        exact Subgroup.inv_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
      have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; have := y.2; have := y'.2; constructor <;> omega)
      rw [h4, tt, zpow_zero, mul_one] at h2
      have h5 := Int.eq_zero_of_abs_lt_dvd (orderOf_dvd_iff_zpow_eq_one.2 h2) (by rw [abs_lt]; have := x.2; have := x'.2; constructor <;> omega)
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · intro p
      obtain ⟨x, y, rfl⟩ := O.cover p
      obtain ⟨x', y', h3, h4⟩ := red x y
      have n0' : (0 : ℤ) < n := by exact_mod_cast n0
      have h5 := Int.emod_lt_of_pos x' n0'
      have h6 := Int.emod_nonneg x' n0'.ne'
      refine ⟨⟨⟨(x' % n).toNat, by omega⟩, ⟨y', h3⟩⟩, ?_⟩
      change pp A B C E ((x' % n).toNat : ℤ) (y' : ℤ) = _
      rw [Int.toNat_of_nonneg h6, h4, ← per (x' % n) y' (x' / n), Int.emod_add_mul_ediv]
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

/-- **Forests, even case.** For the two points `(0,0), (1,0)`, and for these with `(0,1), (-1,1)`. -/
theorem forest_even [Finite Q] (hv : Even (Nat.card (Q ⧸ E))) :
    (∃ S : Finset Q, JoinsAll A B ({pp A B C E 0 0, pp A B C E 1 0} : Set (Q ⧸ E)) S ∧ 2 * S.card + 2 ≤ Nat.card (Q ⧸ E)) ∧
    ∃ S : Finset Q, JoinsAll A B ({pp A B C E 0 0, pp A B C E 1 0, pp A B C E 0 1, pp A B C E (-1) 1} : Set (Q ⧸ E)) S ∧
      2 * S.card + 4 ≤ Nat.card (Q ⧸ E) := by
  obtain ⟨n, q, n0, q2, hqn, hv', per, red⟩ := O.rows
  have hne : Even n := by
    rw [hv', Nat.even_mul] at hv
    rcases hv with h | h
    exacts [h, (even_iff_two_dvd.2 ((even_iff_two_dvd.1 h).trans hqn))]
  obtain ⟨h, hh⟩ := even_iff_two_dvd.1 hne
  let S₁ : Finset Q := (Finset.Icc 1 (n - 2)).image fun x : ℕ => tt A B C x 0 * (C * B)
  let S₃ : Finset Q := (Finset.range h ×ˢ Finset.Icc 1 (q - 2)).image fun p : ℕ × ℕ =>
    tt A B C (2 * p.1 + 1) p.2 * (C * B * (C * B))
  have c1 : S₁.card ≤ n - 2 := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have c3 : S₃.card ≤ h * (q - 2) := Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; simp)
  -- the induction
  have key : ∀ R : Setoid (Q ⧸ E), R (pp A B C E 0 0) (pp A B C E 1 0) → R (pp A B C E 0 0) (pp A B C E 0 1) →
      R (pp A B C E 0 0) (pp A B C E (-1) 1) → (∀ g ∈ S₁ ∪ S₃, R (g : Q) (g * A : Q) ∧ R (g : Q) (g * B * A : Q)) →
      ∀ p, R (pp A B C E 0 0) p := by
    intro R r1 r2 r3 hR
    have n0' : (0 : ℤ) < n := by exact_mod_cast n0
    have up1 : ∀ x : ℕ, 1 ≤ x → x ≤ n - 2 → R (pp A B C E x 0) (pp A B C E x 1) ∧ R (pp A B C E x 0) (pp A B C E (x + 1) 0) := by
      intro x h1 h2
      have h3 := hR _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩)))
      obtain ⟨e1, e2, e3⟩ := O.upT x 0
      rwa [e1, e2, e3, zero_add] at h3
    have dn1 : ∀ i y : ℕ, i < h → 1 ≤ y → y ≤ q - 2 → R (pp A B C E (2 * i + 1) y) (pp A B C E (2 * i) (y + 1)) ∧
        R (pp A B C E (2 * i + 1) y) (pp A B C E (2 * i + 1) (y + 1)) := by
      intro i y h1 h2 h4
      have h3 := hR _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_range.2 h1, Finset.mem_Icc.2 (show 1 ≤ (i, y).2 ∧ (i, y).2 ≤ q - 2 from ⟨h2, h4⟩)⟩)))
      obtain ⟨e1, e2, e3⟩ := O.dnT (2 * i + 1) y
      rwa [e1, e2, e3, add_sub_cancel_right] at h3
    have mod : ∀ x y : ℤ, ∃ m : ℕ, m < n ∧ pp A B C E x y = pp A B C E m y := fun x y => by
      have e1 := Int.emod_nonneg x n0'.ne'
      have e2 := Int.emod_lt_of_pos x n0'
      refine ⟨(x % n).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg e1, ← per (x % n) y (x / n), Int.emod_add_mul_ediv]
    have row0 : ∀ x : ℕ, x + 1 < n → R (pp A B C E 0 0) (pp A B C E (x + 1) 0) := by
      intro x
      induction x with
      | zero => intro _; simpa using r1
      | succ x ih =>
        intro hx
        have h1 := (up1 (x + 1) (by omega) (by omega)).2
        push_cast at h1 ⊢
        exact R.trans (ih (by omega)) h1
    have row1 : ∀ x : ℤ, R (pp A B C E 0 0) (pp A B C E x 1) := by
      intro x
      obtain ⟨m, hm, e⟩ := mod x 1
      rw [e]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; exact r2
      by_cases h1 : m = n - 1
      · have : pp A B C E m 1 = pp A B C E (-1) 1 := by
          rw [← per (-1) 1 1]; exact ppc (by omega) rfl
        rw [this]; exact r3
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' h0
        have h2 := row0 m' hm
        have h3 := (up1 (m' + 1) (by omega) (by omega)).1
        push_cast at h3 ⊢
        exact R.trans h2 h3
    have rowy : ∀ y : ℕ, y + 1 < q → ∀ x : ℤ, R (pp A B C E 0 0) (pp A B C E x (y + 1)) := by
      intro y
      induction y with
      | zero => intro _ x; simpa using row1 x
      | succ y ih =>
        intro hy x
        obtain ⟨m, hm, e⟩ := mod x (((y + 1 : ℕ) : ℤ) + 1)
        rw [e]
        have h1 := dn1 (m / 2) (y + 1) (by omega) (by omega) (by omega)
        have h2 := ih (by omega) (2 * ((m / 2 : ℕ) : ℤ) + 1)
        push_cast at h1 h2 ⊢
        rcases Nat.even_or_odd' m with ⟨i, hi | hi⟩
        · have : (m : ℤ) = 2 * ((m : ℤ) / 2) := by omega
          rw [this]; exact R.trans h2 (by simpa using h1.1)
        · have : (m : ℤ) = 2 * ((m : ℤ) / 2) + 1 := by omega
          rw [this]; exact R.trans h2 (by simpa using h1.2)
    intro p
    obtain ⟨x, y, rfl⟩ := O.cover p
    obtain ⟨x', y', h3, h4⟩ := red x y
    rw [h4]
    rcases y' with _ | y'
    · obtain ⟨m, hm, e⟩ := mod x' ((0 : ℕ) : ℤ)
      rw [e]
      rcases m with _ | m
      · exact R.refl _
      · simpa using row0 m hm
    · simpa using rowy y' h3 x'
  have fin : ∀ (Z : Set (Q ⧸ E)) (S : Finset Q), S₁ ∪ S₃ ⊆ S → pp A B C E 0 0 ∈ Z → pp A B C E 1 0 ∈ Z →
      (∀ R : Setoid (Q ⧸ E), Glues A B Z S R → R (pp A B C E 0 0) (pp A B C E 0 1) ∧ R (pp A B C E 0 0) (pp A B C E (-1) 1)) →
      JoinsAll A B Z S := by
    intro Z S hS z0 z1 hz R hR
    obtain ⟨g1, g2⟩ := hz R hR
    have h1 := key R (hR.1 _ z0 _ z1) g1 g2 fun g hg => hR.2 g (hS hg)
    exact fun x y => R.trans (R.symm (h1 x)) (h1 y)
  have cU := Finset.card_union_le S₁ S₃
  have cnt : 2 * (S₁ ∪ S₃).card + 4 ≤ Nat.card (Q ⧸ E) := by
    rw [hv', hh]
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' q2
    rw [Nat.add_sub_cancel] at c3
    have h1 : 2 * h * (q' + 2) = 2 * (h * q') + 4 * h := by ring
    have h2 : 1 ≤ h := by omega
    omega
  constructor
  · refine ⟨insert (tt A B C 0 0 * (C * B * (C * B))) (S₁ ∪ S₃), fin _ _ (Finset.subset_insert _ _) (by simp) (by simp) fun R hR => ?_, ?_⟩
    · have h3 := hR.2 _ (Finset.mem_insert_self _ _)
      obtain ⟨e1, e2, e3⟩ := O.dnT 0 0
      rw [e1, e2, e3] at h3
      exact ⟨by simpa using h3.2, by simpa using h3.1⟩
    · have := Finset.card_insert_le (tt A B C 0 0 * (C * B * (C * B))) (S₁ ∪ S₃); omega
  · exact ⟨S₁ ∪ S₃, fin _ _ subset_rfl (by simp) (by simp) fun R hR => ⟨hR.1 _ (by simp) _ (by simp), hR.1 _ (by simp) _ (by simp)⟩, cnt⟩

/-- **Forests, odd case.** For the points `(0,0), (1,0), (z,1)`, where `z = 0` or `z = -1`. -/
theorem forest_odd [Finite Q] (hv : Odd (Nat.card (Q ⧸ E))) {z : ℤ} (hz : z = 0 ∨ z = -1) :
    ∃ S : Finset Q, JoinsAll A B ({pp A B C E 0 0, pp A B C E 1 0, pp A B C E z 1} : Set (Q ⧸ E)) S ∧
      2 * S.card + 3 ≤ Nat.card (Q ⧸ E) := by
  obtain ⟨n, q, n0, q2, hqn, hv', per, red⟩ := O.rows
  rw [hv', Nat.odd_mul] at hv
  obtain ⟨⟨h, hh⟩, ⟨l, hl⟩⟩ := hv
  have hqn' := Nat.le_of_dvd n0 hqn
  set m : ℤ := -1 - z with hm
  let S₁ : Finset Q := (Finset.Icc 1 (n - 2)).image fun x : ℕ => tt A B C x 0 * (C * B)
  let S₃ : Finset Q := (Finset.range h ×ˢ Finset.Icc 1 (q - 2)).image fun p : ℕ × ℕ =>
    tt A B C (m + 2 + 2 * p.1) p.2 * (C * B * (C * B))
  let S₄ : Finset Q := (Finset.range l).image fun j : ℕ => tt A B C m (2 * j + 1) * (C * B)
  have c1 : S₁.card ≤ n - 2 := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have c3 : S₃.card ≤ h * (q - 2) := Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range, Nat.card_Icc]; simp)
  have c4 : S₄.card ≤ l := Finset.card_image_le.trans (by rw [Finset.card_range])
  refine ⟨S₁ ∪ S₃ ∪ S₄, ?_, ?_⟩
  · intro R hR
    have r1 : R (pp A B C E 0 0) (pp A B C E 1 0) := hR.1 _ (by simp) _ (by simp)
    have r2 : R (pp A B C E 0 0) (pp A B C E z 1) := hR.1 _ (by simp) _ (by simp)
    replace hR := hR.2
    have n0' : (0 : ℤ) < n := by exact_mod_cast n0
    have up1 : ∀ x : ℕ, 1 ≤ x → x ≤ n - 2 → R (pp A B C E x 0) (pp A B C E x 1) ∧ R (pp A B C E x 0) (pp A B C E (x + 1) 0) := by
      intro x h1 h2
      have h3 := hR _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩))))
      obtain ⟨e1, e2, e3⟩ := O.upT x 0
      rwa [e1, e2, e3, zero_add] at h3
    have dn1 : ∀ i y : ℕ, i < h → 1 ≤ y → y ≤ q - 2 → R (pp A B C E (m + 2 + 2 * i) y) (pp A B C E (m + 2 + 2 * i - 1) (y + 1)) ∧
        R (pp A B C E (m + 2 + 2 * i) y) (pp A B C E (m + 2 + 2 * i) (y + 1)) := by
      intro i y h1 h2 h4
      have h3 := hR _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_range.2 h1, Finset.mem_Icc.2 (show 1 ≤ (i, y).2 ∧ (i, y).2 ≤ q - 2 from ⟨h2, h4⟩)⟩))))
      obtain ⟨e1, e2, e3⟩ := O.dnT (m + 2 + 2 * i) y
      rwa [e1, e2, e3] at h3
    have up2 : ∀ j : ℕ, j < l → R (pp A B C E m (2 * j + 1)) (pp A B C E m (2 * j + 1 + 1)) ∧
        R (pp A B C E m (2 * j + 1)) (pp A B C E (m + 1) (2 * j + 1)) := by
      intro j h1
      have h3 := hR _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 h1)))
      obtain ⟨e1, e2, e3⟩ := O.upT m (2 * j + 1)
      rwa [e1, e2, e3] at h3
    -- columns counted from `s`
    have mod : ∀ s x y : ℤ, ∃ i : ℕ, i < n ∧ pp A B C E x y = pp A B C E (s + i) y := fun s x y => by
      have e1 := Int.emod_nonneg (x - s) n0'.ne'
      have e2 := Int.emod_lt_of_pos (x - s) n0'
      refine ⟨((x - s) % n).toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg e1, ← per (s + (x - s) % n) y ((x - s) / n)]
      refine ppc ?_ rfl
      have := Int.emod_add_mul_ediv (x - s) n
      linarith
    have row0 : ∀ x : ℕ, x + 1 < n → R (pp A B C E 0 0) (pp A B C E (x + 1) 0) := by
      intro x
      induction x with
      | zero => intro _; simpa using r1
      | succ x ih =>
        intro hx
        have h1 := (up1 (x + 1) (by omega) (by omega)).2
        push_cast at h1 ⊢
        exact R.trans (ih (by omega)) h1
    have row0' : ∀ x : ℤ, R (pp A B C E 0 0) (pp A B C E x 0) := by
      intro x
      obtain ⟨i, hi, e⟩ := mod 0 x 0
      rw [e, zero_add]
      rcases i with _ | i
      · exact R.refl _
      · simpa using row0 i hi
    have mid : ∀ x : ℕ, 1 ≤ x → x ≤ n - 2 → R (pp A B C E 0 0) (pp A B C E x 1) := fun x h1 h2 =>
      R.trans (row0' x) (up1 x h1 h2).1
    have row1 : ∀ i : ℕ, i < n - 1 → R (pp A B C E 0 0) (pp A B C E (m + 1 + i) 1) := by
      intro i hi
      rcases hz with rfl | rfl
      · rcases i with _ | i
        · simpa [hm] using r2
        · have := mid (i + 1) (by omega) (by omega)
          rwa [show m + 1 + ((i + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) by rw [hm]; ring]
      · by_cases h1 : i = n - 2
        · have : pp A B C E (m + 1 + i) 1 = pp A B C E (-1) 1 := by
            rw [← per (-1) 1 1]; exact ppc (by omega) rfl
          rw [this]; exact r2
        · have := mid (i + 1) (by omega) (by omega)
          rwa [show m + 1 + (i : ℤ) = ((i + 1 : ℕ) : ℤ) by rw [hm]; push_cast; ring]
    -- a full row gives the next one without one point
    have next : ∀ y : ℕ, 1 ≤ y → y ≤ q - 2 → (∀ i : ℕ, i < n - 1 → R (pp A B C E 0 0) (pp A B C E (m + 1 + i) y)) →
        ∀ i : ℕ, i < n - 1 → R (pp A B C E 0 0) (pp A B C E (m + 1 + i) (y + 1)) := by
      intro y h1 h2 h3 i hi
      have h4 := dn1 (i / 2) y (by omega) h1 h2
      have h5 := h3 (2 * (i / 2) + 1) (by omega)
      rw [show m + 1 + ((2 * (i / 2) + 1 : ℕ) : ℤ) = m + 2 + 2 * ((i / 2 : ℕ) : ℤ) by push_cast; ring] at h5
      rcases Nat.even_or_odd' i with ⟨i', hi' | hi'⟩
      · have : m + 1 + (i : ℤ) = m + 2 + 2 * ((i / 2 : ℕ) : ℤ) - 1 := by omega
        rw [this]; exact R.trans h5 h4.1
      · have : m + 1 + (i : ℤ) = m + 2 + 2 * ((i / 2 : ℕ) : ℤ) := by omega
        rw [this]; exact R.trans h5 h4.2
    have full : ∀ y : ℤ, (∀ i : ℕ, i < n - 1 → R (pp A B C E 0 0) (pp A B C E (m + 1 + i) y)) → R (pp A B C E 0 0) (pp A B C E m y) →
        ∀ x, R (pp A B C E 0 0) (pp A B C E x y) := by
      intro y h1 h2 x
      obtain ⟨i, hi, e⟩ := mod (m + 1) x y
      rw [e]
      by_cases h3 : i = n - 1
      · rw [show pp A B C E (m + 1 + i) y = pp A B C E m y by rw [← per m y 1]; exact ppc (by omega) rfl]; exact h2
      · exact h1 i (by omega)
    have main : ∀ j : ℕ, 2 * j < q → (∀ x, R (pp A B C E 0 0) (pp A B C E x (2 * j))) ∧
        (2 * j + 1 < q → ∀ i : ℕ, i < n - 1 → R (pp A B C E 0 0) (pp A B C E (m + 1 + i) (2 * j + 1))) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨by simpa using row0', fun _ => by simpa using row1⟩
      | succ j ih =>
        intro hj
        obtain ⟨-, i2⟩ := ih (by omega)
        have i2 := i2 (by omega)
        have u := up2 j (by omega)
        have u1 : R (pp A B C E 0 0) (pp A B C E m (2 * j + 1)) := R.trans (by simpa using i2 0 (by omega)) (R.symm u.2)
        have n2 := next (2 * j + 1) (by omega) (by omega) (by push_cast; exact i2)
        push_cast at n2
        have f2 := full (2 * j + 1 + 1) n2 (R.trans u1 u.1)
        have e : ((2 * (j : ℤ) + 1 + 1)) = 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e] at f2
        refine ⟨f2, fun h1 => ?_⟩
        have := next (2 * (j + 1)) (by omega) (by omega) (fun i _ => by have := f2 (m + 1 + i); push_cast at this ⊢; exact this)
        push_cast at this ⊢; exact this
    have all : ∀ p, R (pp A B C E 0 0) p := by
      intro p
      obtain ⟨x, y, rfl⟩ := O.cover p
      obtain ⟨x', y', h3, h4⟩ := red x y
      rw [h4]
      rcases Nat.even_or_odd' y' with ⟨j, hj | hj⟩
      · have := (main j (by omega)).1 x'
        rw [hj]; push_cast; exact this
      · have h5 := (main j (by omega)).2 (by omega)
        have u := up2 j (by omega)
        have := full (2 * j + 1) h5 (R.trans (by simpa using h5 0 (by omega)) (R.symm u.2)) x'
        rw [hj]; push_cast; exact this
    exact fun x y => R.trans (R.symm (all x)) (all y)
  · have u1 := Finset.card_union_le (S₁ ∪ S₃) S₄
    have u2 := Finset.card_union_le S₁ S₃
    rw [hv', hh, hl]
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have h0 : 1 ≤ h := by omega
    rw [show q - 2 = 2 * l' + 1 by omega] at c3
    have h1 : (2 * h + 1) * (2 * (l' + 1) + 1) = 2 * (h * (2 * l' + 1)) + 4 * h + 2 * l' + 3 := by ring
    omega
end Tor
end ReflLiftAb
