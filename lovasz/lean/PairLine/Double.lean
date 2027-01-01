import PairLine.Ring
import PairLine.Inv

/-! One extra octagon parallel to an edge of the tree. If `a` maps `(b * c) ^ s` to a power of `b * c`, two
octagons join the block `u` of `y` to the block `r` of `y * a`. If the octagon that joins `u` to its partner
lies between them on one line of `u` and not on the other, switching both gives one cycle. This settles all
groups with three blocks. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

section
variable (H : Base a b c z E)
include H

/-- **Two parallel octagons.** -/
theorem ham_of_double [Fintype G] (hconn : (blocks a E H.aa H.aE).Connected) (y : G) (M : G ⧸ E → G ⧸ E)
    (hM : ∀ v, M (M v) = v ∧ (M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v)) ∧
      (M v = v ↔ v = ((y * a : G) : G ⧸ E)))
    {q q' s j : ℕ} (h0 : 0 < q') (h1 : q' < s) (h2 : s < q) (h3 : q < orderOf (b * c)) (j0 : 0 < j)
    (jm : j < orderOf (b * c)) (hq : z * (b * c) ^ q * z = (b * c) ^ q') (hs : z * (b * c) ^ s * z = (b * c) ^ s)
    (hj : a * (b * c) ^ s * a = (b * c) ^ j)
    (hMu : M (y : G ⧸ E) = ((y * (b * c) ^ q * a : G) : G ⧸ E))
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hm0 : 0 < orderOf (b * c) := orderOf_pos _
  set r : G ⧸ E := ((y * a : G) : G ⧸ E) with hr
  set u : G ⧸ E := (y : G ⧸ E) with hu
  set u' : G ⧸ E := ((y * (b * c) ^ q * a : G) : G ⧸ E) with hu'
  have mρ : ∀ (i : ℤ) (x : G), ((x * (b * c) ^ i : G) : G ⧸ E) = x := fun i x => H.mk_mul (E.zpow_mem H.rE i) x
  have mρ' : ∀ (i : ℕ) (x : G), ((x * (b * c) ^ i : G) : G ⧸ E) = x := fun i x => H.mk_mul (E.pow_mem H.rE i) x
  have ru : r ≠ u := H.ne_a y
  have Mr : M r = r := (hM r).2.2.2 rfl
  have uu' : u' ≠ u := by have := H.ne_a (y * (b * c) ^ q); rwa [mρ'] at this
  have ru' : u' ≠ r := fun h => ru (by rw [← (hM u).1, hMu, h, Mr])
  have Mu' : M u' = u := by rw [← hMu, (hM u).1]
  have ysa : y * (b * c) ^ s * a = y * a * (b * c) ^ j := by
    rw [← hj]; simp only [← mul_assoc]; rw [H.ra]
  obtain ⟨par, rk, hp⟩ := exists_forest hconn {r, u, u'} ⟨r, by simp⟩ M
    (fun v => (hM v).1) (fun v => (hM v).2.1)
    (fun v hv h => hv (by simp [(hM v).2.2.1 h]))
  have hrep : ∀ v, ∃ x : G, v ∉ ({r, u, u'} : Finset (G ⧸ E)) →
      (x : G ⧸ E) = v ∧ ((x * a : G) : G ⧸ E) = par v := by
    intro v
    by_cases h : v ∉ ({r, u, u'} : Finset (G ⧸ E))
    · obtain ⟨x, hx⟩ := (hp v h).1
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  let P : Arms a b z E :=
    { W := {v | v ∈ ({r, u, u'} : Finset (G ⧸ E))}
      M := M
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      rep1 := fun v h1 => (hrep v h1).1
      rep2 := fun v h1 => (hrep v h1).2
      rkl := fun v h1 => (hp v h1).2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      MM := fun v => (hM v).1
      sp := fun v h1 => (hp v h1).2.2 }
  have PW : ∀ v, v ∈ P.W ↔ v = r ∨ v = u ∨ v = u' := fun v => by
    change v ∈ ({r, u, u'} : Finset (G ⧸ E)) ↔ _; simp
  let I : ℕ → Prop := fun i => i = 0 ∨ i = s ∨ i = q
  have ha' : ∀ i, I i → ((y * (b * c) ^ i * a : G) : G ⧸ E) = r ∨ ((y * (b * c) ^ i * a : G) : G ⧸ E) = u' := by
    rintro i (h | h | h) <;> rw [h]
    · left; rw [pow_zero, mul_one]
    · left; rw [ysa, mρ']
    · right; rfl
  let X : Set G := {x | ∃ i, I i ∧ ∃ t, V4 b z t ∧ (x = y * (b * c) ^ i * t ∨ x = y * (b * c) ^ i * a * t)}
  refine P.ham_more H X ?_ ?_ ?_ ?_ ha hb hc hab hac hbc
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · refine ⟨i, hi, _, v4_a H ht, Or.inr ?_⟩
      rw [h]; simp only [← mul_assoc]; rw [H.ra]
    · refine ⟨i, hi, _, v4_a H ht, Or.inl ?_⟩
      rw [h]; simp only [← mul_assoc]
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inl (by rw [h, mul_assoc])⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inr (by rw [h, mul_assoc])⟩
  · rintro x ⟨i, hi, t, ht, h | h⟩ <;> rw [PW, h, H.mk_mul (H.v4_mem ht)]
    · right; left; rw [mρ']
    · rcases ha' i hi with h | h <;> rw [h] <;> simp
  intro f F fc fa fb
  have S : ∀ x : G, (x : G ⧸ E) ∈ (Set.univ : Set (G ⧸ E)) → f (x * c) = f x := fun x _ => fc x
  -- all other octagons are quiet
  have quiet : ∀ x : G, (x : G ⧸ E) ∈ P.W → (∀ t, V4 b z t → x * t ∉ X) → Plan.Z0 b z f x := by
    intro x hx h
    by_cases tg : P.Sw x
    · rcases P.cls H rfl tg with ⟨h3, -⟩ | ⟨v, h3, h4, t, ht, rfl⟩
      · exact absurd hx h3
      · refine Plan.Z0_v4 H ht (P.child H F hm0 h3 fun h5 => h3 ?_)
        have h6 : v = M (P.par v) := by rw [h5]; exact ((hM v).1).symm
        rw [h6, h4]
        rcases (PW _).1 hx with h | h | h <;> rw [h, PW]
        exacts [Or.inl Mr, Or.inr (Or.inr hMu), Or.inr (Or.inl Mu')]
    · exact ⟨fb x tg (by simpa using h 1 (by simp [V4])),
        fb _ (P.sw_v4' H (by simp [V4]) tg) (h z (by simp [V4]))⟩
  have qu : ∀ i : ℤ, (b * c) ^ i ≠ 1 → (b * c) ^ i ≠ (b * c) ^ s → (b * c) ^ i ≠ (b * c) ^ q →
      Plan.Z0 b z f (y * (b * c) ^ i) := by
    intro i i1 i2 i3
    refine quiet _ ((PW _).2 (Or.inr (Or.inl (mρ i y)))) ?_
    rintro t ht ⟨l, hl, t', ht', h | h⟩
    · have e : (b * c) ^ i = (b * c) ^ l := by
        have e1 : (b * c) ^ (-(l : ℤ) + i) = t' * t⁻¹ := by
          rw [mul_assoc, mul_assoc] at h
          have := mul_left_cancel h
          rw [zpow_add, zpow_neg, zpow_natCast, eq_mul_inv_iff_mul_eq, mul_assoc, this, inv_mul_cancel_left]
        have e2 := H.ind _ (by rw [e1]; exact H.v4_mul ht' (H.v4_inv ht))
        rwa [zpow_add, zpow_neg, zpow_natCast, inv_mul_eq_one, eq_comm] at e2
      rcases hl with h | h | h <;> rw [h] at e
      exacts [i1 (by rw [e, pow_zero]), i2 e, i3 e]
    · have e : u = ((y * (b * c) ^ l * a : G) : G ⧸ E) := by
        rw [← H.mk_mul (H.v4_mem ht') (y * (b * c) ^ l * a), ← h, H.mk_mul (H.v4_mem ht), mρ]
      rcases ha' l hl with h | h
      exacts [ru (h.symm.trans e.symm), uu' (h.symm.trans e.symm)]
  -- the values at the three octagons
  have sX : ∀ i, I i → ∀ t, V4 b z t → f (y * (b * c) ^ i * t * a) = f (y * (b * c) ^ i * t) :=
    fun i hi t ht => fa _ ⟨i, hi, t, ht, Or.inl rfl⟩
  have e1 : ∀ x : G, x * b * a = x * a * z * b := fun x => by
    have := H.aba (x * a)
    rwa [H.ra] at this
  have e2 : ∀ x : G, x * (z * b) * a = x * a * b := fun x => by
    rw [← mul_assoc, ← H.aba, H.ra]
  have four : ∀ i, I i → f (y * (b * c) ^ i * a) = f (y * (b * c) ^ i) ∧
      f (y * (b * c) ^ i * a * z * b) = f (y * (b * c) ^ i * b) ∧
      f (y * (b * c) ^ i * a * z) = f (y * (b * c) ^ i * z) ∧
      f (y * (b * c) ^ i * a * b) = f (y * (b * c) ^ i * z * b) := by
    intro i hi
    refine ⟨by simpa using sX i hi 1 (by simp [V4]), ?_, ?_, ?_⟩
    · rw [← e1]; exact sX i hi b (by simp [V4])
    · rw [← H.za]; exact sX i hi z (by simp [V4])
    · rw [← e2, sX i hi _ (by simp [V4]), ← mul_assoc]
  obtain ⟨y1, y2, y3, y4⟩ := four 0 (Or.inl rfl)
  obtain ⟨s1, s2, s3, s4⟩ := four s (Or.inr (Or.inl rfl))
  obtain ⟨q1, q2, q3, q4⟩ := four q (Or.inr (Or.inr rfl))
  rw [pow_zero, mul_one] at y1 y2 y3 y4
  -- at `r`
  have qr : ∀ x : G, (x : G ⧸ E) = r → (¬ ∃ t, V4 b z t ∧ x = y * a * t) →
      (¬ ∃ t, V4 b z t ∧ x = y * a * (b * c) ^ j * t) → Plan.Z0 b z f x := by
    intro x hx n1 n2
    refine quiet x ((PW _).2 (Or.inl hx)) ?_
    rintro t ht ⟨l, hl, t', ht', h | h⟩
    · refine ru ?_
      rw [← hx, ← H.mk_mul (H.v4_mem ht) x, h, H.mk_mul (H.v4_mem ht'), mρ']
    · have e : x = y * (b * c) ^ l * a * (t' * t⁻¹) := by rw [← mul_assoc, ← h, mul_inv_cancel_right]
      have ht2 := H.v4_mul ht' (H.v4_inv ht)
      rcases hl with h | h | h <;> rw [h] at e
      · exact n1 ⟨_, ht2, by rw [e, pow_zero, mul_one]⟩
      · exact n2 ⟨_, ht2, by rw [e, ysa]⟩
      · exact ru' (by rw [← hx, e, H.mk_mul (H.v4_mem ht2)])
  obtain ⟨r1, r2, r3, r4⟩ := two_eq H S (g := y * a) (h := y * a * (b * c) ^ j) trivial (mρ' j _) j j0 jm rfl qr
  rw [← ysa] at r1 r2 r3 r4
  -- at `u'`
  have qu' : ∀ x : G, (x : G ⧸ E) = u' → (¬ ∃ t, V4 b z t ∧ x = y * (b * c) ^ q * a * t) →
      Plan.Z0 b z f x := by
    intro x hx n1
    refine quiet x ((PW _).2 (Or.inr (Or.inr hx))) ?_
    rintro t ht ⟨l, hl, t', ht', h | h⟩
    · refine uu' ?_
      rw [← hx, ← H.mk_mul (H.v4_mem ht) x, h, H.mk_mul (H.v4_mem ht'), mρ']
    · have e : x = y * (b * c) ^ l * a * (t' * t⁻¹) := by rw [← mul_assoc, ← h, mul_inv_cancel_right]
      have ht2 := H.v4_mul ht' (H.v4_inv ht)
      have e' : u' = ((y * (b * c) ^ l * a : G) : G ⧸ E) := by rw [← hx, e, H.mk_mul (H.v4_mem ht2)]
      rcases hl with h | h | h <;> rw [h] at e e'
      · exact ru' (by rw [e', pow_zero, mul_one])
      · exact ru' (by rw [e', ysa, mρ'])
      · exact n1 ⟨_, ht2, e⟩
  obtain ⟨k1, k2⟩ := last H S (g := y * (b * c) ^ q * a) trivial hm0 qu'
  -- the first line of `u`
  have inj : ∀ i l : ℕ, i < orderOf (b * c) → l < orderOf (b * c) → (b * c) ^ i = (b * c) ^ l → i = l :=
    fun i l hi hl h => pow_injOn_Iio_orderOf (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hl) h
  have l1 : ∀ i : ℕ, i < orderOf (b * c) → i ≠ 0 → i ≠ s → i ≠ q →
      f (y * (b * c) ^ i * b) = f (y * (b * c) ^ i) := by
    intro i hi n1 n2 n3
    have := (qu i (fun h => n1 (inj i 0 hi hm0 (by rw [pow_zero, ← zpow_natCast, h])))
      (fun h => n2 (inj i s hi (by omega) (by rw [← zpow_natCast, h])))
      (fun h => n3 (inj i q hi h3 (by rw [← zpow_natCast, h])))).1
    rwa [zpow_natCast] at this
  have a1 : f (y * (b * c) ^ s) = f (y * b) := line_walk H S trivial (by omega) fun i i0 i1 =>
    l1 i (by omega) (by omega) (by omega) (by omega)
  have shift : ∀ (x : G) (i l : ℕ), x * (b * c) ^ i * (b * c) ^ l = x * (b * c) ^ (i + l) := fun x i l => by
    rw [pow_add, mul_assoc]
  have a2 : f (y * (b * c) ^ q) = f (y * (b * c) ^ s * b) := by
    have := line_walk H S (g := y * (b * c) ^ s) trivial (n := q - s) (by omega) fun i i0 i1 => by
      rw [shift]; exact l1 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show s + (q - s) = q by omega] at this
  have a3 : f y = f (y * (b * c) ^ q * b) := by
    have := line_walk H S (g := y * (b * c) ^ q) trivial (n := orderOf (b * c) - q) (by omega) fun i i0 i1 => by
      rw [shift]; exact l1 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show q + (orderOf (b * c) - q) = orderOf (b * c) by omega, pow_orderOf_eq_one, mul_one] at this
  -- the second line of `u`
  have l2 : ∀ i : ℕ, i < orderOf (b * c) → i ≠ 0 → i ≠ s → i ≠ q' →
      f (y * z * (b * c) ^ i * b) = f (y * z * (b * c) ^ i) := by
    intro i hi n1 n2 n3
    obtain ⟨l, hl⟩ := H.pow i
    have back : (b * c) ^ i = z * (b * c) ^ l * z := by
      rw [← hl, zpow_natCast]; simp only [← mul_assoc]; rw [H.zz, one_mul, H.rz]
    have e : y * z * (b * c) ^ i = y * (b * c) ^ l * z := by
      rw [back]; simp only [← mul_assoc]; rw [H.rz]
    rw [e]
    refine (qu l (fun h => n1 ?_) (fun h => n2 ?_) fun h => n3 ?_).2
    · exact inj i 0 hi hm0 (by rw [back, h, mul_one, H.zz, pow_zero])
    · exact inj i s hi (by omega) (by rw [back, h, hs])
    · exact inj i q' hi (by omega) (by rw [back, h, hq])
  have zq : y * z * (b * c) ^ q' = y * (b * c) ^ q * z := by
    rw [← hq]; simp only [← mul_assoc]; rw [H.rz]
  have zs : y * z * (b * c) ^ s = y * (b * c) ^ s * z := by
    nth_rewrite 1 [← hs]; simp only [← mul_assoc]; rw [H.rz]
  have b1 : f (y * (b * c) ^ q * z) = f (y * z * b) := by
    rw [← zq]
    exact line_walk H S trivial h0 fun i i0 i1 => l2 i (by omega) (by omega) (by omega) (by omega)
  have b2 : f (y * (b * c) ^ s * z) = f (y * (b * c) ^ q * z * b) := by
    have := line_walk H S (g := y * z * (b * c) ^ q') trivial (n := s - q') (by omega) fun i i0 i1 => by
      rw [shift]; exact l2 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show q' + (s - q') = s by omega, zs, zq] at this
  have b3 : f (y * z) = f (y * (b * c) ^ s * z * b) := by
    have := line_walk H S (g := y * z * (b * c) ^ s) trivial (n := orderOf (b * c) - s) (by omega) fun i i0 i1 => by
      rw [shift]; exact l2 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show s + (orderOf (b * c) - s) = orderOf (b * c) by omega, pow_orderOf_eq_one, mul_one,
      zs] at this
  -- all values are equal
  have g1 : f (y * b) = f (y * z * b) := by rw [← a1, ← s1, r1, y4]
  have g2 : f (y * z) = f y := by rw [b3, ← s4, ← r2, y1]
  have g3 : f (y * z * b) = f y := by rw [← b1, ← q3, ← k2, q2, ← a3]
  have g4 : f (y * b) = f y := by rw [g1, g3]
  have p1 : f (y * (b * c) ^ s) = f y := by rw [a1, g4]
  have p2 : f (y * (b * c) ^ s * b) = f y := by rw [← s2, ← r4, y3, g2]
  have p3 : f (y * (b * c) ^ s * z) = f y := by rw [← s3, r3, y2, g4]
  have p4 : f (y * (b * c) ^ s * z * b) = f y := by rw [← b3, g2]
  have o1 : f (y * (b * c) ^ q) = f y := by rw [a2, p2]
  have o2 : f (y * (b * c) ^ q * b) = f y := a3.symm
  have o3 : f (y * (b * c) ^ q * z) = f y := by rw [b1, g3]
  have o4 : f (y * (b * c) ^ q * z * b) = f y := by rw [← b2, p3]
  have zu : ∀ x : G, (x : G ⧸ E) = u → Plan.Z0 b z f x := by
    intro x hx
    obtain ⟨i, t, ht, rfl⟩ := H.form' hx.symm
    refine Plan.Z0_v4 H ht ?_
    by_cases i1 : (b * c) ^ i = 1
    · rw [i1, mul_one]; exact ⟨g4, by rw [g3, g2]⟩
    by_cases i2 : (b * c) ^ i = (b * c) ^ s
    · rw [i2]; exact ⟨by rw [p2, p1], by rw [p4, p3]⟩
    by_cases i3 : (b * c) ^ i = (b * c) ^ q
    · rw [i3]; exact ⟨by rw [o2, o1], by rw [o4, o3]⟩
    exact qu i i1 i2 i3
  have zr : ∀ x : G, (x : G ⧸ E) = r → Plan.Z0 b z f x := by
    intro x hx
    by_cases n1 : ∃ t, V4 b z t ∧ x = y * a * t
    · obtain ⟨t, ht, rfl⟩ := n1
      exact Plan.Z0_v4 H ht ⟨by rw [y4, y1, g3], by rw [y2, y3, g4, g2]⟩
    by_cases n2 : ∃ t, V4 b z t ∧ x = y * a * (b * c) ^ j * t
    · obtain ⟨t, ht, rfl⟩ := n2
      rw [← ysa]
      exact Plan.Z0_v4 H ht ⟨by rw [s4, s1, p4, p1], by rw [s2, s3, p2, p3]⟩
    exact qr x hx n1 n2
  have zu' : ∀ x : G, (x : G ⧸ E) = u' → Plan.Z0 b z f x := by
    intro x hx
    by_cases n1 : ∃ t, V4 b z t ∧ x = y * (b * c) ^ q * a * t
    · obtain ⟨t, ht, rfl⟩ := n1
      exact Plan.Z0_v4 H ht ⟨k1, k2⟩
    exact qu' x hx n1
  refine ⟨f y, fun x hx => ?_⟩
  rcases (PW _).1 hx with h | h | h
  · rw [block_const H S hm0 (v := r) trivial zr (q := y * a) rfl (by rw [y3, y1, g2]) x h, y1]
  · exact block_const H S hm0 (v := u) trivial zu (q := y) rfl g2 x h
  · rw [block_const H S hm0 (v := u') trivial zu' (q := y * (b * c) ^ q * a) rfl (by rw [q3, q1, o3, o1]) x h, q1,
      o1]

end

/-- If a conjugate of `z` is a power of `bc`, then `z` and `bc` do not commute. -/
lemma conj_ne {a b c z : G} {E : Subgroup G} (H : Base a b c z E) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hz1 : z ≠ 1) (hconj : ¬ ∀ g : G, g⁻¹ * z * g ∉ Subgroup.zpowers (b * c)) : z * (b * c) * z ≠ b * c := by
  intro hkl
  push Not at hconj
  obtain ⟨g, i, hi⟩ := hconj
  have hi : (b * c) ^ i = g⁻¹ * z * g := hi
  have zr : z * (b * c) = b * c * z := by
    have := congrArg (· * z) hkl
    simp only [H.rz] at this; exact this
  have cen : ∀ x : G, z * x = x * z := by
    intro x
    have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := hg ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with h | h | h <;> rw [h]
      · have := H.za 1; simpa using this
      · exact H.bz
      · have h5 : c = b * (b * c) := by rw [← mul_assoc, H.bb, one_mul]
        rw [h5, ← mul_assoc, H.bz, mul_assoc, zr]; simp only [mul_assoc]
    | one => rw [one_mul, mul_one]
    | mul x y _ _ h h' => rw [← mul_assoc, h, mul_assoc, h', mul_assoc]
    | inv x _ h => rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h, mul_inv_cancel_right]
  rw [mul_assoc, cen, inv_mul_cancel_left] at hi
  have := H.ind i (by rw [hi]; simp [V4])
  exact hz1 (by rw [← hi, this])

/-- **The case that `a (bc)² a` lies in `E`.** Let a finite group be generated by involutions `a, b, c` with
`|ab| = 4` and `|bc| ≥ 3`, let `(ab)²` map `⟨b, c⟩` to itself, and let the index of `E = ⟨b, c, (ab)²⟩` be odd.
If `a (bc)² a` lies in `E`, the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_two [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (h3 : ¬ Even (Blk a b c).index) (a2 : a * (b * c) ^ 2 * a ∈ Blk a b c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hdiv : 4 ∣ orderOf (b * c)
  swap
  · exact hamilton_not_four a b c ha hb hc hg hab hbc hdiv hn
  by_cases hinv : (a * b) ^ 2 * (b * c) ^ 2 * (a * b) ^ 2 = ((b * c) ^ 2)⁻¹
  · exact hamilton_inv a b c ha hb hc hg hab hbc hn hinv
  by_cases hconj : ∀ g : G, g⁻¹ * (a * b) ^ 2 * g ∉ Subgroup.zpowers (b * c)
  · exact hamilton_not_conj a b c ha hb hc hg hab hbc hn hconj
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have hbc' : b ≠ c := fun h => by
    rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hab' : a ≠ b := fun h => hD (by rw [h]; exact mul_mem (mul_mem bD bD) bD)
  have hac' : a ≠ c := fun h => hD (by rw [h]; exact mul_mem (mul_mem cD bD) cD)
  have hz1 : (a * b) ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  set z := (a * b) ^ 2 with hz
  set E := Blk a b c with hE
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have ci := inv_eq_of_mul_eq_one_left H.cc
  have zi := inv_eq_of_mul_eq_one_left H.zz
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have odd : ¬ Even (Fintype.card (G ⧸ E)) := by rw [← Nat.card_eq_fintype_card]; exact h3
  obtain ⟨M, hM⟩ := exists_near (blocks_conn H hg) (blocks_trans H) odd ((1 : G) : G ⧸ E)
  have haca := aca_not_mem H M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2)
  have aρ : a * (b * c) * a ∉ E := fun h => haca (by
    have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
    rwa [show a * b * a * (a * (b * c) * a) = a * c * a by
      simp only [← mul_assoc]; rw [H.ra, H.rb]] at this)
  have one : ∀ x : G, ((x : G) : G ⧸ E) = ((1 : G) : G ⧸ E) ↔ x ∈ E := fun x => by
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
  obtain ⟨k, hk, hk2⟩ := exists_k H
  set m := orderOf (b * c) with hm
  have m0 : (0 : ℤ) < m := by omega
  -- `a ρ⁴ a` is a power of `ρ`
  obtain ⟨j₀, hj₀⟩ : ∃ j : ℤ, a * (b * c) ^ 4 * a = (b * c) ^ j := by
    have e : a * (b * c) ^ 4 * a = (a * (b * c) ^ 2 * a) ^ 2 := by
      rw [pow_two (a * (b * c) ^ 2 * a), show 4 = 2 + 2 from rfl, pow_add]; simp only [← mul_assoc]; rw [H.ra]
    rw [e]
    obtain ⟨i, h | h | h | h⟩ := sq_mem H hk a2
    exacts [⟨_, h⟩, ⟨0, by rw [h, zpow_zero]⟩, ⟨_, h⟩, ⟨_, h⟩]
  have inv4 : ∀ i : ℤ, b * (b * c) ^ i * b = (b * c) ^ (-i) := by
    intro i
    have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
      rw [mul_inv_rev, bi, ci, ← mul_assoc, H.bb, one_mul]
    have : b * (b * c) ^ i * b⁻¹ = (b * c) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rwa [bi] at this
  -- `z` commutes with `ρ⁴`
  have hs : z * (b * c) ^ 4 * z = (b * c) ^ 4 := by
    have h1 : a * (b * c) ^ j₀ * a = (b * c) ^ 4 := by
      rw [← hj₀]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
    have h2 : a * (b * c) ^ (-4 : ℤ) * a = (b * c) ^ (-j₀) := by
      have := congrArg (·⁻¹) hj₀
      simp only [mul_inv_rev, ai, ← zpow_neg, ← mul_assoc] at this
      rw [← this, zpow_neg]; norm_cast
    have h3 : b * (b * c) ^ 4 * b = (b * c) ^ (-4 : ℤ) := by have := inv4 4; exact_mod_cast this
    have h4 : b * (b * c) ^ (-j₀) * b = (b * c) ^ j₀ := by rw [inv4, neg_neg]
    have z' : z = b * a * b * a := by
      rw [← zi, H.hz]; simp only [mul_inv_rev, ai, bi, mul_assoc]
    calc z * (b * c) ^ 4 * z = a * (b * (a * (b * (b * c) ^ 4 * b) * a) * b) * a := by
          nth_rewrite 1 [H.hz]; rw [z']; simp only [← mul_assoc]
      _ = (b * c) ^ 4 := by rw [h3, h2, h4, h1]
  -- the exponent `k`, between 0 and `m`
  obtain ⟨e0, e1⟩ := (⟨Int.emod_nonneg k m0.ne', Int.emod_lt_of_pos k m0⟩ : 0 ≤ k % m ∧ k % m < m)
  obtain ⟨l, hl⟩ : ∃ l : ℕ, k % m = l := ⟨(k % m).toNat, by omega⟩
  have hkl : z * (b * c) * z = (b * c) ^ l := by
    rw [hk, ← zpow_mod_orderOf, ← hm, hl, zpow_natCast]
  have hlk : z * (b * c) ^ l * z = b * c := by
    rw [← hkl]; simp only [← mul_assoc]; rw [H.zz, one_mul, H.rz]
  have zpowl : ∀ i : ℕ, z * (b * c) ^ i * z = (b * c) ^ (l * i) := fun i => by
    have := (conj_pow (i := i) (a := z) (b := b * c)).symm
    rw [zi, hkl, ← pow_mul] at this; exact this
  have hll : l * l % m = 1 % m := by
    have : (b * c) ^ (l * l) = (b * c) ^ 1 := by rw [← zpowl, hlk, pow_one]
    exact pow_eq_pow_iff_modEq.1 this
  have hl4 : l * 4 % m = 4 % m := by
    have : (b * c) ^ (l * 4) = (b * c) ^ 4 := by rw [← zpowl, hs]
    exact pow_eq_pow_iff_modEq.1 this
  obtain ⟨n, hmn⟩ := hdiv
  have lm : l < m := by omega
  have lodd : l % 2 = 1 := by
    have h1 : l * l % 2 = 1 := by
      have := congrArg (· % 2) hll
      simp only [Nat.mod_mod_of_dvd _ (show 2 ∣ m from ⟨2 * n, by omega⟩)] at this
      omega
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · rw [Nat.mul_mod, h] at h1; omega
    · exact h
  -- `z` is not central
  have l1 : l ≠ 1 := fun h => conj_ne H hg hz1 hconj (by rw [hkl, h, pow_one])
  -- the case that Theorem 6 covers
  have l3 : l ≠ 3 := by
    intro h
    apply hinv
    rw [zpowl, h, eq_comm, inv_eq_iff_mul_eq_one, ← pow_add]
    refine orderOf_dvd_iff_pow_eq_one.1 ?_
    rw [← hm]
    rw [h] at hl4
    exact (Nat.modEq_iff_dvd' (by norm_num : 4 ≤ 3 * 4)).1 hl4.symm
  have l4 : 4 < l := by omega
  obtain ⟨j, hj, jm⟩ : ∃ j : ℕ, a * (b * c) ^ 4 * a = (b * c) ^ j ∧ j < m := by
    have k0 := Int.emod_nonneg j₀ m0.ne'
    have k1 := Int.emod_lt_of_pos j₀ m0
    refine ⟨(j₀ % m).toNat, ?_, by omega⟩
    rw [← zpow_natCast (b * c) (j₀ % m).toNat, Int.toNat_of_nonneg k0, hm, zpow_mod_orderOf, hj₀]
  have j0 : 0 < j := by
    by_contra h
    have h : j = 0 := by omega
    rw [h, pow_zero] at hj
    have : (b * c) ^ 4 = 1 := by
      have := congrArg (fun x => a * x * a) hj
      simp only [← mul_assoc] at this
      rwa [H.aa, one_mul, H.ra, mul_one, H.aa] at this
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one this)
    omega
  have aza : a * z * a = z := by rw [H.za, H.aa, one_mul]
  have u1 : ((a * z : G) : G ⧸ E) ≠ ((1 : G) : G ⧸ E) := by
    rw [H.mk_mul H.zE, Ne, one]; exact H.aE
  have ew : a * z * (b * c) ^ l * a = a * (b * c) * a * z := by
    have : z * (b * c) ^ l = b * c * z := by
      have := congrArg (· * z) hlk
      simp only [H.rz] at this; exact this
    rw [mul_assoc a z, this, ← mul_assoc, H.za]
  have w1 : ((a * z * (b * c) ^ l * a : G) : G ⧸ E) ≠ ((1 : G) : G ⧸ E) := by
    rw [ew, H.mk_mul H.zE, Ne, one]; exact aρ
  have uw : ((a * z : G) : G ⧸ E) ≠ ((a * z * (b * c) ^ l * a : G) : G ⧸ E) := by
    have := H.ne_a (a * z * (b * c) ^ l)
    rw [H.mk_mul (E.pow_mem H.rE l)] at this; exact this.symm
  refine ham_of_double H (blocks_conn H hg) (a * z) M (fun v => ?_) (q := l) (q' := 1) (s := 4) (j := j)
    (by norm_num) (by norm_num) l4 lm j0 jm (by rw [hlk, pow_one]) hs hj ?_ (ne1 a ha) (ne1 b hb) (ne1 c hc)
    hab' hac' hbc'
  · rw [aza, (one z).2 H.zE]; exact hM v
  · -- the partner of the block of `a z`
    have uM : M ((a * z : G) : G ⧸ E) ≠ ((a * z : G) : G ⧸ E) := fun h => u1 ((hM _).2.2.1 h)
    obtain ⟨x, h1, h2⟩ := (hM ((a * z : G) : G ⧸ E)).2.1 uM
    obtain ⟨i, t, ht, e⟩ := H.form' h1.symm
    have h3 : ((x * a : G) : G ⧸ E) = ((a * z * (b * c) ^ i * a : G) : G ⧸ E) := by
      have : x * a = a * z * (b * c) ^ i * a * (a * t * a) := by
        rw [e]; simp only [← mul_assoc]; rw [H.ra]
      rw [this, H.mk_mul (H.v4_mem (v4_a H ht))]
    have even : ∀ j : ℤ, a * (b * c) ^ (2 * j) * a ∈ E := fun j => by
      have h4 : a * (b * c) ^ (2 * j) * a = (a * (b * c) ^ 2 * a) ^ j := by
        have := (conj_zpow (i := j) (a := a) (b := (b * c) ^ 2)).symm
        rw [ai, ← zpow_natCast, ← zpow_mul] at this; exact_mod_cast this
      rw [h4]; exact E.zpow_mem a2 j
    rw [← h2, h3]
    rcases Int.even_or_odd' i with ⟨j, hj' | hj'⟩
    · exfalso
      apply u1
      have h5 : a * z * (b * c) ^ i * a ∈ E := by
        obtain ⟨n, hn'⟩ : ∃ n : ℤ, z * (b * c) ^ i * z = (b * c) ^ (2 * n) := by
          refine ⟨k * j, ?_⟩
          have := (conj_zpow (i := i) (a := z) (b := b * c)).symm
          rw [zi, hk, ← zpow_mul] at this
          rw [this, hj']; congr 1; ring
        have h6 : a * z * (b * c) ^ i * a = a * (b * c) ^ (2 * n) * a * z := by
          have : z * (b * c) ^ i = (b * c) ^ (2 * n) * z := by rw [← hn', H.rz]
          rw [mul_assoc a z, this, ← mul_assoc, H.za]
        rw [h6]; exact E.mul_mem (even n) H.zE
      have h6 := (hM ((a * z : G) : G ⧸ E)).1
      rw [← h2, h3, (one _).2 h5, (hM _).2.2.2 rfl] at h6
      exact h6.symm
    · rw [QuotientGroup.eq]
      have h5 : (a * z * (b * c) ^ i * a)⁻¹ * (a * z * (b * c) ^ l * a) = a * (b * c) ^ ((l : ℤ) - i) * a := by
        have : (b * c) ^ ((l : ℤ) - i) = ((b * c) ^ i)⁻¹ * (b * c) ^ l := by
          rw [← zpow_neg, ← zpow_natCast, ← zpow_add]; congr 1; ring
        rw [this]; simp only [mul_inv_rev, ai, zi, ← mul_assoc]; rw [H.ra, H.rz]
      have h6 : (l : ℤ) - i = 2 * ((l / 2 : ℕ) - j) := by rw [hj']; push_cast; omega
      rw [h5, h6]; exact even _

/-- **Theorem 8.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4` and
`|bc| ≥ 3`, let `(ab)²` map `⟨b, c⟩` to itself, and let `⟨b, c, (ab)²⟩` have index 3. Then the Cayley graph
for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_three [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (h3 : (Subgroup.closure ({b, c, (a * b) ^ 2} : Set G)).index = 3) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · have hbc' : b ≠ c := fun h => by
      rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
    exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  refine hamilton_two a b c ha hb hc hg hab hbc hn (by rw [Blk, h3]; decide) ?_
  set z := (a * b) ^ 2 with hz
  set E := Blk a b c with hE
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have card : Fintype.card (G ⧸ E) = 3 := by rw [← Nat.card_eq_fintype_card]; exact h3
  have odd : ¬ Even (Fintype.card (G ⧸ E)) := by rw [card]; decide
  obtain ⟨M, hM⟩ := exists_near (blocks_conn H hg) (blocks_trans H) odd ((1 : G) : G ⧸ E)
  have haca := aca_not_mem H M (fun v => (hM v).1) (fun v => (hM v).2.1) (fun v => (hM v).2.2)
  have aρ : a * (b * c) * a ∉ E := fun h => haca (by
    have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
    rwa [show a * b * a * (a * (b * c) * a) = a * c * a by
      simp only [← mul_assoc]; rw [H.ra, H.rb]] at this)
  -- three different blocks are all blocks
  have three : ∀ v1 v2 v3 v : G ⧸ E, v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 → v = v1 ∨ v = v2 ∨ v = v3 := by
    intro v1 v2 v3 v h1 h2 h3
    have h : ({v1, v2, v3} : Finset (G ⧸ E)) = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, card]; exact Finset.card_eq_three.2 ⟨v1, v2, v3, h1, h2, h3, rfl⟩
    have := Finset.mem_univ v
    rw [← h] at this; simpa using this
  have one : ∀ x : G, ((x : G) : G ⧸ E) = ((1 : G) : G ⧸ E) ↔ x ∈ E := fun x => by
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
  have n1 : ∀ i : ℕ, (((b * c) ^ i * a : G) : G ⧸ E) ≠ ((1 : G) : G ⧸ E) := fun i h => by
    rw [one] at h
    have := E.mul_mem (E.inv_mem (E.pow_mem H.rE i)) h
    rw [inv_mul_cancel_left] at this; exact H.aE this
  have n2 : ∀ i : ℕ, (((b * c) ^ i * a : G) : G ⧸ E) ≠ (((b * c) ^ (i + 1) * a : G) : G ⧸ E) := fun i h => by
    rw [QuotientGroup.eq, mul_inv_rev, ai, pow_succ] at h
    apply aρ
    have e : a * ((b * c) ^ i)⁻¹ * ((b * c) ^ i * (b * c) * a) = a * (b * c) * a := by group
    rwa [e] at h
  rcases three _ _ _ (((b * c) ^ 2 * a : G) : G ⧸ E) (n1 0).symm (n1 1).symm (n2 0) with h | h | h
  · exact absurd h (n1 2)
  · rw [eq_comm, QuotientGroup.eq, pow_zero, one_mul, ai, ← mul_assoc] at h; exact h
  · exact absurd h.symm (n2 1)

end PairLine
