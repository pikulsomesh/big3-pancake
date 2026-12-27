import ShortRel.SixForest

/-! Six of the fifteen pairs of the walk are not neighbours. The reason: if `bcbcb` commutes with `a` and
a common neighbour of the points `D` and `aD` is moved by `a`, it does not go to a neighbour of `D`
(`lovasz/SIX_POINTS.md`, section 3). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- **Lemma.** If `aya ∈ DaD` with `y ∈ D`, then `a` fixes the point `yaD`. -/
lemma fixed_of_nbr (P : Par a b c χ) (hr : b * c * b * c * b * a = a * (b * c * b * c * b)) {y x d : G}
    (hy : y ∈ Subgroup.closure {b, c}) (hx : x ∈ Subgroup.closure {b, c})
    (hd : d ∈ Subgroup.closure {b, c}) (h : a * y * a = x * a * d) :
    a * y⁻¹ * a * y * a ∈ Subgroup.closure {b, c} := by
  have hχ1 : χ (b * c) = 1 := by rw [map_mul, P.xb, P.xc]; decide
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  set r := b * c * b * c * b with hrdef
  set ρ := b * c with hρ
  have hrD : r ∈ D :=
    D.mul_mem (D.mul_mem (D.mul_mem (D.mul_mem hbD hcD) hbD) hcD) hbD
  have hρD : ∀ k : ℤ, ρ ^ k ∈ D := fun k => D.zpow_mem (D.mul_mem hbD hcD) k
  have r2 : r * r = 1 := by
    rw [hrdef, hρ]; simp only [mul_assoc, P.bb, P.cc, P.I.b2]
  have rr : ∀ z, r * (r * z) = z := fun z => by rw [← mul_assoc, r2, one_mul]
  have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left r2
  have rρ : r * ρ * r⁻¹ = ρ⁻¹ := by
    rw [ir, hrdef, hρ]; simp only [mul_assoc, mul_inv_rev, P.ib, P.ic, P.bb, P.cc, P.I.b2, mul_one]
  have rρk : ∀ (k : ℤ) (z : G), r * (ρ ^ k * z) = ρ ^ (-k) * (r * z) := fun k z => by
    have : r * ρ ^ k * r⁻¹ = ρ ^ (-k) := by rw [← conj_zpow, rρ, inv_zpow, zpow_neg]
    rw [← this]; simp only [mul_assoc, inv_mul_cancel_left]
  have ra : ∀ z, r * (a * z) = a * (r * z) := fun z => by rw [← mul_assoc, hr, mul_assoc]
  have norm : ∀ d ∈ D, ∃ k : ℤ, d = ρ ^ k ∨ d = ρ ^ k * r := by
    intro d hd
    obtain ⟨n, rfl | rfl⟩ := (mem_dihedral P.I.b2 P.I.c2).1 hd
    · exact ⟨n, Or.inl rfl⟩
    · refine ⟨n - 3, Or.inr ?_⟩
      have h4 : r = ρ ^ (3 : ℤ) * c := by
        rw [zpow_ofNat, hrdef, hρ]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, P.I.c2, mul_one]
      rw [h4, ← mul_assoc, ← zpow_add, sub_add_cancel]
  -- normal form of the relation
  obtain ⟨p, q, t, hpq, hy'⟩ : ∃ p q t : ℤ, a * ρ ^ p * a = ρ ^ q * a * ρ ^ t * r ∧
      (y = ρ ^ p ∨ y = ρ ^ p * r) := by
    have hχr : χ r = -1 := by simp [hrdef, hχ1, P.xb, P.xc]
    have hχρ : ∀ k : ℤ, χ (ρ ^ k) = 1 := fun k => by
      rw [map_zpow, hχ1, one_zpow]
    have key : ∀ (p : ℤ) (x d : G), x ∈ D → d ∈ D → a * ρ ^ p * a = x * a * d →
        ∃ q t : ℤ, a * ρ ^ p * a = ρ ^ q * a * ρ ^ t * r := by
      intro p x d hx hd h
      obtain ⟨q, rfl | rfl⟩ := norm x hx <;> obtain ⟨t, rfl | rfl⟩ := norm d hd
      · exfalso
        have := congrArg χ h
        simp only [map_mul, hχρ, P.xa] at this
        exact absurd this (by decide)
      · exact ⟨q, t, by rw [h]; simp only [mul_assoc]⟩
      · refine ⟨q, -t, ?_⟩
        rw [h]
        have := rρk t 1
        rw [mul_one, mul_one] at this
        simp only [mul_assoc, ra, this]
      · exfalso
        have := congrArg χ h
        simp only [map_mul, hχρ, hχr, P.xa] at this
        exact absurd this (by decide)
    obtain ⟨p, hp | hp⟩ := norm y hy
    · obtain ⟨q, t, h1⟩ := key p x d hx hd (by rw [← hp]; exact h)
      exact ⟨p, q, t, h1, Or.inl hp⟩
    · obtain ⟨q, t, h1⟩ := key p x (d * r) hx (D.mul_mem hd hrD) (by
        rw [show x * a * (d * r) = x * a * d * r by simp only [mul_assoc], ← h, hp]
        have : a * r = r * a := hr.symm
        simp only [mul_assoc]
        rw [this, rr])
      exact ⟨p, q, t, h1, Or.inr hp⟩
  -- `a` inverts `ρ^(q+t)`
  have inv : ∀ p q t : ℤ, a * ρ ^ p * a = ρ ^ q * a * ρ ^ t * r →
      a * ρ ^ (q + t) * a = ρ ^ (-(q + t)) := by
    intro p q t h
    have h1 : a * ρ ^ (-p) * a = ρ ^ t * a * ρ ^ q * r := by
      have := congrArg (·⁻¹) h
      simp only [mul_inv_rev, P.ia, ir, ← zpow_neg] at this
      rw [← mul_assoc] at this
      rw [this]
      have e := rρk (-q) 1
      rw [mul_one, mul_one, neg_neg] at e
      simp only [mul_assoc]
      rw [rρk, ra, e, neg_neg]
    have h2 : a * ρ ^ p * a = ρ ^ (-t) * a * ρ ^ (-q) * r := by
      have := congrArg (fun z => r * z * r) h1
      have e := rρk (-p) (a * r)
      simp only [mul_assoc, ra, rρk, r2, mul_one] at this
      rw [neg_neg] at this
      simpa only [mul_assoc] using this
    have h3 : ρ ^ q * a * ρ ^ t = ρ ^ (-t) * a * ρ ^ (-q) := mul_right_cancel (h.symm.trans h2)
    have h4 : ρ ^ t * (ρ ^ q * a * ρ ^ t) * ρ ^ q = a := by
      rw [h3]; simp only [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
    have h5 : ρ ^ (q + t) * (a * ρ ^ (q + t)) = a := by
      have e1 : ρ ^ (q + t) = ρ ^ t * ρ ^ q := by rw [← zpow_add, add_comm]
      refine Eq.trans ?_ h4
      rw [e1]; simp only [mul_assoc]
    rw [zpow_neg, eq_inv_iff_mul_eq_one]
    calc a * ρ ^ (q + t) * a * ρ ^ (q + t) = a * (ρ ^ (q + t) * (a * ρ ^ (q + t))) := by
          simp only [mul_assoc]
      _ = 1 := by rw [h5, P.I.a2]
  have h6 : a * ρ ^ t * a = ρ ^ (-q) * a * ρ ^ p * r := by
    have e : a * (ρ ^ t * (a * r)) = ρ ^ (-q) * (a * (ρ ^ p * 1)) := by
      have := congrArg (fun z => ρ ^ (-q) * z * a) hpq
      simp only [mul_assoc, P.I.a2] at this
      rw [this, ← mul_assoc (ρ ^ (-q)) (ρ ^ q), ← zpow_add, neg_add_cancel, zpow_zero, one_mul,
        ← hr]
    have := congrArg (· * r) e
    simpa only [mul_assoc, r2, mul_one, one_mul] using this
  have h7 := inv _ _ _ h6
  have h8 : a * ρ ^ (-p) * a * ρ ^ p * a ∈ D := by
    have e : a * ρ ^ (-p) * a * ρ ^ p * a = a * ρ ^ (-p) * ρ ^ q * a * ρ ^ t * r := by
      rw [mul_assoc (a * ρ ^ (-p)) a, mul_assoc (a * ρ ^ (-p)), hpq]; simp only [mul_assoc]
    have e2 : a * ρ ^ (-p) * ρ ^ q * a = ρ ^ (-q + p) := by
      have := congrArg (·⁻¹) h7
      simp only [mul_inv_rev, P.ia, ← zpow_neg, neg_neg] at this
      rw [← this]; simp only [mul_assoc]
      rw [← mul_assoc (ρ ^ (-p)), ← zpow_add]
      congr 3; ring
    rw [e, e2]
    exact D.mul_mem (D.mul_mem (hρD _) (hρD _)) hrD
  rcases hy' with rfl | rfl
  · rwa [← zpow_neg]
  · have e : a * (ρ ^ p * r)⁻¹ * a * (ρ ^ p * r) * a = r * (a * ρ ^ (-p) * a * ρ ^ p * a) * r := by
      rw [mul_inv_rev, ir, ← zpow_neg]
      have : a * r = r * a := hr.symm
      simp only [mul_assoc, ← ra]
      rw [this]
    rw [e]; exact D.mul_mem (D.mul_mem hrD h8) hrD

/-- Two points that are not neighbours. -/
def Far (a b c g h : G) : Prop :=
  ∀ x ∈ Subgroup.closure {b, c}, ∀ d ∈ Subgroup.closure {b, c}, g⁻¹ * h ≠ x * a * d

lemma Far.symm (P : Par a b c χ) {g h : G} (H : Far a b c g h) : Far a b c h g := by
  intro x hx d hd e
  refine H d⁻¹ (Subgroup.inv_mem _ hd) x⁻¹ (Subgroup.inv_mem _ hx) ?_
  have := congrArg (·⁻¹) e
  simpa only [mul_inv_rev, inv_inv, P.ia, mul_assoc] using this

/-- The six pairs. -/
theorem six_far (P : Par a b c χ) (R : Rel a b c) (haD : a ∉ Subgroup.closure {b, c})
    (X : SixPts a b c) {k l : ℕ}
    (hkl : (k, l) ∈ ({(0, 3), (2, 5), (0, 4), (1, 3), (1, 5), (2, 4)} : Finset (ℕ × ℕ))) :
    Far a b c (start a (six b c) k) (start a (six b c) l) := by
  have hr := comm_r P.I R.braid R.sb
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have sa' : ∀ x, c * (a * (b * (a * (c * (a * x))))) = a * (c * (a * (b * (a * (c * x))))) :=
    fun x => by simpa only [mul_assoc] using congrArg (· * x) R.sa
  have hP : ∀ k, start a (six b c) (k + 1) = start a (six b c) k * six b c k * a := fun _ => rfl
  have p0 : start a (six b c) 0 = 1 := rfl
  have p1 : start a (six b c) 1 = c * a := by simp [hP, p0, six]
  have p2 : start a (six b c) 2 = c * a * b * a := by rw [hP, p1]; simp [six]
  have p3 : start a (six b c) 3 = c * a * b * a * c * a := by rw [hP, p2]; simp [six]
  have p4 : start a (six b c) 4 = c * a * b * a * c * a * c * a := by rw [hP, p3]; simp [six]
  have p5 : start a (six b c) 5 = c * a * b * a * c * a * c * a * b * a := by
    rw [hP, p4]; simp [six]
  have f1 : ∀ x ∈ D, ∀ d ∈ D, a * c * a ≠ x * a * d := by
    intro x hx d hd h
    have := fixed_of_nbr P hr hcD hx hd h
    rw [P.ic] at this
    exact not_three P R haD this
  have f2 : ∀ x ∈ D, ∀ d ∈ D, c * (a * b * a) * c * a ≠ x * a * d := by
    intro x hx d hd h
    have e : a * (c * b) * a = x * a * (d * (c * b)) := by
      rw [← mul_assoc (x * a) d, ← h, R.sa, R.braid]
      simp only [mul_assoc, R.cc, R.b2, mul_one]
    have h1 := fixed_of_nbr P hr (D.mul_mem hcD hbD) hx (D.mul_mem hd (D.mul_mem hcD hbD)) e
    refine absurd (X.dist 2 (by omega) 3 (by omega) ?_) (by omega)
    have h2 := D.mul_mem (D.mul_mem hbD h1) (D.mul_mem hbD hcD)
    have e3 : c * a * b * a * c * a = a * (c * b) * a * (b * c) := by
      have : c * (a * b * a) * c * a = a * (c * (b * a * b) * c) := by rw [R.sa, R.braid]
      simpa only [mul_assoc] using this
    have e2 : c * a * b * a = c * b * a * b := by
      have := congrArg (c * ·) R.braid
      simpa only [mul_assoc] using this
    rw [p2, p3, e3, e2]
    simpa only [mul_inv_rev, P.ia, P.ib, P.ic, mul_assoc] using h2
  have use : ∀ g h y l r : G, l ∈ D → r ∈ D → (∀ x ∈ D, ∀ d ∈ D, y ≠ x * a * d) →
      l * (g⁻¹ * h) * r = y → Far a b c g h := by
    intro g h y l r hl hr' hy e x hx d hd h1
    refine hy (l * x) (D.mul_mem hl hx) (d * r) (D.mul_mem hd hr') ?_
    rw [← e, h1]; simp only [mul_assoc]
  have o := D.one_mem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hkl
  rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [p0, p3]; refine use _ _ _ 1 1 o o f2 ?_
    simp only [mul_assoc, inv_one, one_mul, mul_one]
  · rw [p2, p5]; refine use _ _ _ c c hcD hcD f2 ?_
    rw [R.sa]
    simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc]
  · rw [p0, p4]; refine use _ _ _ 1 b o hbD f1 ?_
    simp only [mul_assoc, inv_one, one_mul, sa', R.cc, R.aa, R.b2, mul_one]
  · rw [p1, p3]; refine use _ _ _ b 1 hbD o f1 ?_
    simp only [mul_assoc, mul_inv_rev, R.ia, R.ic, R.aa, R.bb, R.cc, mul_one]
  · rw [p1, p5]; refine use _ _ _ 1 c o hcD f1 ?_
    have e : c * a * b * a * c * a * c * a * b * a = a * c := by
      simp only [mul_assoc, sa', R.cc, R.aa, R.bb, R.a2, mul_one]
    rw [e]; simp only [mul_assoc, mul_inv_rev, R.ia, R.ic, R.c2, mul_one, one_mul]
  · rw [p2, p4]; refine use _ _ _ c 1 hcD o f1 ?_
    simp only [mul_assoc, mul_inv_rev, R.ia, R.ib, R.ic, R.aa, R.bb, R.cc, mul_one]

section Count
open Classical Finset
open HardCase.Pts (cod)
variable [Fintype G]
attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- Points that are not neighbours lie on no common triple. -/
lemma cod_far (P : Par a b c χ) (H : Pts a b c (Subgroup.closure {b, c})) {g h : G}
    (hF : Far a b c g h) (hne : (g : G ⧸ Subgroup.closure {b, c}) ≠ h) :
    cod a b (Subgroup.closure {b, c}) (g : G ⧸ Subgroup.closure {b, c}) h = 0 := by
  by_contra h0
  obtain ⟨f, hf⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
  simp only [mem_filter, mem_univ, true_and] at hf
  have h1 : (g : G ⧸ Subgroup.closure {b, c}) ∈ tri a b (Subgroup.closure {b, c}) f := by convert hf.1
  have h2 : (h : G ⧸ Subgroup.closure {b, c}) ∈ tri a b (Subgroup.closure {b, c}) f := by convert hf.2
  obtain ⟨e, he, ht⟩ := H.exists_flag h1
  rw [← ht] at h2
  have hg := QuotientGroup.eq.1 he.symm
  have key : ∀ y ∈ Subgroup.closure {b, c}, (h : G ⧸ Subgroup.closure {b, c}) = (e * y * a : G) →
      False := by
    intro y hy h3
    refine hF (g⁻¹ * e * y) (Subgroup.mul_mem _ hg hy) _
      (Subgroup.inv_mem _ (QuotientGroup.eq.1 h3)) ?_
    group
  simp only [tri, mem_insert, mem_singleton] at h2
  rcases h2 with h2 | h2 | h2
  · exact hne (he.symm.trans h2.symm)
  · exact key 1 (Subgroup.one_mem _) (by rw [mul_one]; exact h2)
  · exact key b H.b_mem h2

/-- The triples with exactly two points on the walk, if the pairs of `E` are not neighbours. -/
theorem blocked_of_far (P : Par a b c χ) (R : Rel a b c) (haD : a ∉ Subgroup.closure {b, c})
    (X : SixPts a b c) {Z : Finset (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ x, x ∈ Z ↔ ∃ k < 6, x = (start a (six b c) k : G)) {E : Finset (ℕ × ℕ)}
    (hE : ∀ kl ∈ E, kl.1 < kl.2 ∧ kl.2 < 6)
    (hEf : ∀ kl ∈ E, Far a b c (start a (six b c) kl.1) (start a (six b c) kl.2)) :
    FaceSmall.blocked a b (Subgroup.closure {b, c}) Z +
      E.card * FaceSmall.unit a (Subgroup.closure {b, c}) ≤
      12 * FaceSmall.unit a (Subgroup.closure {b, c}) := by
  have H := pts_of P haD
  have h1 := blocked_inside H Z
  let U := FaceSmall.unit a (Subgroup.closure {b, c})
  let pt : ℕ → G ⧸ Subgroup.closure {b, c} := fun k => (start a (six b c) k : G)
  have inj : ∀ k < 6, ∀ l < 6, pt k = pt l → k = l := fun k hk l hl h =>
    X.dist k hk l hl (QuotientGroup.eq.1 h)
  have sub : ∀ k, k = 0 ∨ k = 3 →
      tri a b (Subgroup.closure {b, c}) (start a (six b c) k * c) ⊆ Z := by
    intro k hk x hx
    rw [six_tri R hk] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hZ]
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, by omega, rfl⟩
  have h2 : U ≤ inside a b (Subgroup.closure {b, c}) Z :=
    inside_ge P H (sub 0 (Or.inl rfl)) (sub 3 (Or.inr rfl)) (by
      intro h
      rw [six_tri R (Or.inl rfl), six_tri R (Or.inr rfl)] at h
      have := (Finset.ext_iff.1 h (start a (six b c) 0 : G)).1 (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact absurd (inj 0 (by omega) 3 (by omega) h) (by omega)
      · exact absurd (inj 0 (by omega) (3 + 1) (by omega) h) (by omega)
      · exact absurd (inj 0 (by omega) (3 + 2) (by omega) h) (by omega))
  have hcod : ∀ x y : G ⧸ Subgroup.closure {b, c}, x ≠ y →
      cod a b (Subgroup.closure {b, c}) x y ≤ U := by
    intro x y hxy
    have h := H.codeg_le x y hxy
    have h3 := FaceSmall.unit_mul (a := a) (D := Subgroup.closure {b, c})
    exact Nat.le_of_mul_le_mul_left (by rw [← h3]; exact h) FaceSmall.pos_nbrs
  -- the pairs that are not neighbours
  let E' : Finset (ℕ × ℕ) := E ∪ E.image Prod.swap
  have hfar : ∀ kl ∈ E', cod a b (Subgroup.closure {b, c}) (pt kl.1) (pt kl.2) = 0 := by
    intro kl hkl
    have hlt : ∀ kl ∈ E, kl.1 < 6 ∧ kl.2 < 6 ∧ kl.1 ≠ kl.2 := fun kl h => by
      have := hE kl h; omega
    rcases mem_union.1 hkl with h | h
    · obtain ⟨a1, a2, a3⟩ := hlt _ h
      exact cod_far P H (hEf _ h) fun h' => a3 (inj _ a1 _ a2 h')
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
      obtain ⟨a1, a2, a3⟩ := hlt _ hq
      exact cod_far P H (Far.symm P (hEf _ hq)) fun h' => a3 (inj _ a2 _ a1 h').symm
  have hsum : ∑ pq ∈ Z.offDiag, cod a b (Subgroup.closure {b, c}) pq.1 pq.2 =
      ∑ kl ∈ (range 6).offDiag, cod a b (Subgroup.closure {b, c}) (pt kl.1) (pt kl.2) := by
    symm
    refine sum_bij (fun kl _ => (pt kl.1, pt kl.2)) ?_ ?_ ?_ fun _ _ => rfl
    · intro kl h
      obtain ⟨a1, a2, a3⟩ := mem_offDiag.1 h
      rw [mem_range] at a1 a2
      exact mem_offDiag.2 ⟨(hZ _).2 ⟨_, a1, rfl⟩, (hZ _).2 ⟨_, a2, rfl⟩, fun h' =>
        a3 (inj _ a1 _ a2 h')⟩
    · intro kl h kl' h' e
      obtain ⟨a1, a2, -⟩ := mem_offDiag.1 h
      obtain ⟨b1, b2, -⟩ := mem_offDiag.1 h'
      rw [mem_range] at a1 a2 b1 b2
      exact Prod.ext (inj _ a1 _ b1 (Prod.ext_iff.1 e).1) (inj _ a2 _ b2 (Prod.ext_iff.1 e).2)
    · rintro ⟨x, y⟩ h
      obtain ⟨a1, a2, a3⟩ := mem_offDiag.1 h
      obtain ⟨k, hk, rfl⟩ := (hZ _).1 a1
      obtain ⟨l, hl, rfl⟩ := (hZ _).1 a2
      exact ⟨(k, l), mem_offDiag.2 ⟨mem_range.2 hk, mem_range.2 hl, fun h => a3 (by
        change k = l at h; rw [h])⟩, rfl⟩
  have h3 : ∑ kl ∈ (range 6).offDiag, cod a b (Subgroup.closure {b, c}) (pt kl.1) (pt kl.2) ≤
      (30 - 2 * E.card) * U := by
    have hsub : E' ⊆ (range 6).offDiag := by
      intro kl h
      rw [mem_offDiag, mem_range, mem_range]
      rcases mem_union.1 h with h | h
      · have := hE _ h; omega
      · obtain ⟨q, hq, rfl⟩ := mem_image.1 h
        have := hE _ hq
        simp only [Prod.fst_swap, Prod.snd_swap]; omega
    have hE'c : E'.card = 2 * E.card := by
      have hdis : Disjoint E (E.image Prod.swap) := by
        rw [disjoint_left]
        intro kl h h'
        obtain ⟨q, hq, rfl⟩ := mem_image.1 h'
        have h1 := hE _ h
        have h2 := hE _ hq
        simp only [Prod.fst_swap, Prod.snd_swap] at h1; omega
      rw [card_union_of_disjoint hdis, card_image_of_injective _ Prod.swap_injective]; ring
    rw [← sum_sdiff hsub, sum_eq_zero hfar, add_zero]
    refine (sum_le_card_nsmul _ _ U fun kl h => ?_).trans ?_
    · obtain ⟨a1, a2, a3⟩ := mem_offDiag.1 (mem_sdiff.1 h).1
      rw [mem_range] at a1 a2
      exact hcod _ _ fun h' => a3 (inj _ a1 _ a2 h')
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      rw [card_sdiff_of_subset hsub, hE'c, offDiag_card, card_range]
  rw [hsum] at h1
  have h4 : E.card ≤ 15 := by
    have : E ⊆ ((range 6).offDiag.filter fun kl => kl.1 < kl.2) := fun kl h => by
      have := hE kl h
      rw [mem_filter, mem_offDiag, mem_range, mem_range]; omega
    exact (card_le_card this).trans (by decide)
  have h5 : (30 - 2 * E.card) * U + 2 * (E.card * U) = 30 * U := by
    rw [← mul_assoc, ← add_mul]; congr 1; omega
  change _ + E.card * U ≤ 12 * U
  omega

/-- At most six units of triples have exactly two points on the walk. -/
theorem blocked_six (P : Par a b c χ) (R : Rel a b c) (haD : a ∉ Subgroup.closure {b, c})
    (X : SixPts a b c) {Z : Finset (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ x, x ∈ Z ↔ ∃ k < 6, x = (start a (six b c) k : G)) :
    FaceSmall.blocked a b (Subgroup.closure {b, c}) Z ≤
      6 * FaceSmall.unit a (Subgroup.closure {b, c}) := by
  have h := blocked_of_far P R haD X hZ
    (E := {(0, 3), (2, 5), (0, 4), (1, 3), (1, 5), (2, 4)}) (by decide)
    fun kl h => six_far P R haD X h
  rw [show ({(0, 3), (2, 5), (0, 4), (1, 3), (1, 5), (2, 4)} : Finset (ℕ × ℕ)).card = 6 by decide] at h
  omega

end Count
end ShortRel
