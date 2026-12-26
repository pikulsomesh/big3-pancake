import Order3.PureA

/-! The pure case, part 2: `G` is the union of `D` and the cosets `D b r^i`, with `r = pc`, and the
number `m` of these cosets satisfies `m ∣ 2s + 1`. -/

namespace Order3

variable {G : Type*} [Group G]

/-- Same right coset of `D`. -/
def Same (p c : G) (x y : G) : Prop := x * y⁻¹ ∈ Dh p c

section
variable {p c x y z : G}

lemma Same.refl (x : G) : Same p c x x := by unfold Same; rw [mul_inv_cancel]; exact Subgroup.one_mem _
lemma Same.symm (h : Same p c x y) : Same p c y x := by
  have := Subgroup.inv_mem _ h; rwa [mul_inv_rev, inv_inv] at this
lemma Same.trans (h : Same p c x y) (h' : Same p c y z) : Same p c x z := by
  have := Subgroup.mul_mem _ h h'; rwa [mul_assoc, inv_mul_cancel_left] at this
lemma Same.mul (h : Same p c x y) (g : G) : Same p c (x * g) (y * g) := by
  unfold Same; rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
lemma Same.left {d : G} (hd : d ∈ Dh p c) (x : G) : Same p c (d * x) x := by
  unfold Same; rwa [mul_inv_cancel_right]
end

/-- What the ring of a pure system gives. -/
structure Per (p b c : G) (s m : ℕ) : Prop where
  s1 : 1 ≤ s
  bD : b ∉ Dh p c
  hs : Same p c (b * (p * c) ^ (s : ℤ) * p) b
  two : ∀ t : ℤ, 0 ≤ t → t ≤ s → Two p b c (b * (p * c) ^ t * b)
  per : ∀ t : ℤ, b * (p * c) ^ t * b ∈ Dh p c ↔ (m : ℤ) ∣ t
  m0 : 0 < m

namespace Tri
variable {p b c : G} {χ : G →* ℤˣ} (H : Tri p b c χ)
include H

lemma exists_period [Finite G] : ∃ m : ℕ, 0 < m ∧
    ∀ t : ℤ, b * (p * c) ^ t * b ∈ Dh p c ↔ (m : ℤ) ∣ t := by
  classical
  have hadd : ∀ i j : ℤ, b * (p * c) ^ (i + j) * b = (b * (p * c) ^ i * b) * (b * (p * c) ^ j * b) := by
    intro i j
    rw [zpow_add]
    simp only [← mul_assoc]; rw [H.bb]
  let Z : AddSubgroup ℤ :=
    { carrier := {t | b * (p * c) ^ t * b ∈ Dh p c}
      zero_mem' := by simp [H.b2]
      add_mem' := fun {i j} hi hj => by
        change _ ∈ Dh p c; rw [hadd]; exact Subgroup.mul_mem _ hi hj
      neg_mem' := fun {i} hi => by
        change _ ∈ Dh p c
        have := Subgroup.inv_mem _ (show b * (p * c) ^ i * b ∈ Dh p c from hi)
        rwa [mul_inv_rev, mul_inv_rev, H.bi, ← zpow_neg, ← mul_assoc] at this }
  obtain ⟨⟨g, hgZ⟩, hg⟩ := (AddSubgroup.isAddCyclic Z).exists_generator
  have hk : ((orderOf (p * c) : ℕ) : ℤ) ∈ Z := by
    change _ ∈ Dh p c
    rw [zpow_natCast, pow_orderOf_eq_one, mul_one, H.b2]; exact Subgroup.one_mem _
  have hmem : ∀ t : ℤ, t ∈ Z ↔ g ∣ t := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨t, ht⟩)
      have := congrArg Subtype.val hn
      exact ⟨n, by simpa [mul_comm] using this.symm⟩
    · rintro ⟨n, rfl⟩
      simpa [mul_comm] using Z.zsmul_mem hgZ n
  refine ⟨g.natAbs, ?_, fun t => ?_⟩
  · rw [Int.natAbs_pos]; rintro rfl
    rw [hmem, zero_dvd_iff] at hk
    have := orderOf_pos (p * c); omega
  · rw [Int.natAbs_dvd]; exact hmem t

/-- Walking along the ring. -/
lemma exists_per [Finite G] {A C : G → Prop} (S : Sep p b c A C) (hb : b ∉ Dh p c)
    (hS : ∀ x, A x → Two p b c x) : ∃ s m, Per p b c s m := by
  classical
  obtain ⟨m, hm0, hm⟩ := H.exists_period
  have hE : ∀ t : ℤ, b * (p * c) ^ t ∉ Dh p c := fun t h =>
    hb ((Subgroup.mul_mem_cancel_right _ (r_mem t)).1 h)
  have hCA : ∀ x, C x → A x := fun x hx => by
    by_cases h : x ∈ Dh p c ∨ x * b ∈ Dh p c
    · exact (S.on x h).1
    · exact (S.off x h).2 hx
  have h1 := S.on 1 (Or.inl (Subgroup.one_mem _))
  have hA0 : A (b * (p * c) ^ (0 : ℤ)) := by
    have := (S.Ab 1).2 h1.1; simpa using this
  have hC : ∀ t : ℤ, C (b * (p * c) ^ t * p) ↔ C (b * (p * c) ^ (t + 1)) := by
    intro t
    rw [← S.Cc (b * (p * c) ^ (t + 1)), mul_assoc b _ c, H.r_c, add_sub_cancel_right, ← mul_assoc]
  have step : ∀ t : ℤ, ¬ (b * (p * c) ^ t * p * b ∈ Dh p c) → A (b * (p * c) ^ t) →
      C (b * (p * c) ^ (t + 1)) := by
    intro t ht hA
    rw [← hC, ← S.off _ (not_or.2 ⟨fun h => hE t ((Subgroup.mul_mem_cancel_right _ p_mem).1 h), ht⟩),
      S.Ap]
    exact hA
  have hex : ∃ s : ℕ, b * (p * c) ^ (s : ℤ) * p * b ∈ Dh p c := by
    by_contra hne
    push Not at hne
    have hall : ∀ n : ℕ, A (b * (p * c) ^ (n : ℤ)) := by
      intro n
      induction n with
      | zero => exact hA0
      | succ n ih => push_cast; exact hCA _ (step n (hne n) ih)
    have hk := step ((orderOf (p * c) - 1 : ℕ) : ℤ) (hne _) (hall _)
    have hpos := orderOf_pos (p * c)
    rw [show ((orderOf (p * c) - 1 : ℕ) : ℤ) + 1 = (orderOf (p * c) : ℕ) by omega, zpow_natCast,
      pow_orderOf_eq_one] at hk
    have := (S.Cb 1).1 (by simpa using hk)
    exact h1.2 this
  have hsp := Nat.find_spec hex
  have hmin := fun n (h : n < Nat.find hex) => Nat.find_min hex h
  set s := Nat.find hex
  have hA : ∀ n : ℕ, n ≤ s → A (b * (p * c) ^ (n : ℤ)) := by
    intro n
    induction n with
    | zero => intro _; exact hA0
    | succ n ih => intro h; push_cast; exact hCA _ (step n (hmin n (by omega)) (ih (by omega)))
  refine ⟨s, m, ⟨?_, hb, ?_, ?_, hm, hm0⟩⟩
  · by_contra h0
    have h0 : s = 0 := by omega
    rw [h0] at hsp
    simp only [Nat.cast_zero, zpow_zero, mul_one, ← H.pbp] at hsp
    exact hb ((Subgroup.mul_mem_cancel_left _ p_mem).1 ((Subgroup.mul_mem_cancel_right _ p_mem).1 hsp))
  · unfold Same; rwa [H.bi]
  · intro t h0 ht
    lift t to ℕ using h0
    exact hS _ ((S.Ab _).2 (hA t (by omega)))

end Tri

namespace Per
variable {p b c : G} {χ : G →* ℤˣ} {s m : ℕ} (P : Per p b c s m) (H : Tri p b c χ)
include P H

lemma same_iff (i j : ℤ) : Same p c (b * (p * c) ^ i) (b * (p * c) ^ j) ↔ (m : ℤ) ∣ i - j := by
  rw [← P.per, Same, mul_inv_rev, H.bi, ← zpow_neg, ← mul_assoc, mul_assoc b, ← zpow_add, sub_eq_add_neg]

lemma p' (t : ℤ) : Same p c (b * (p * c) ^ t * p) (b * (p * c) ^ (s - t)) := by
  have := P.hs.mul ((p * c) ^ ((s : ℤ) - t))
  rwa [mul_assoc _ p, H.p_r, ← mul_assoc, mul_assoc b, ← zpow_add,
    show (s : ℤ) + -(s - t) = t by ring] at this

lemma c' (t : ℤ) : Same p c (b * (p * c) ^ t * c) (b * (p * c) ^ (s + 1 - t)) := by
  have := P.p' H (t - 1)
  rwa [mul_assoc b, ← H.r_c, ← mul_assoc, show (s : ℤ) - (t - 1) = s + 1 - t by ring] at this

/-- Reduction of `D b D` to the powers of `r`. -/
lemma two_iff {x : G} (h : Two p b c x) : x ∈ Dh p c ∨ ∃ t : ℤ, Same p c x (b * (p * c) ^ t) := by
  rcases h with h | ⟨d, hd, e, he, rfl⟩
  · exact Or.inl h
  · right
    obtain ⟨i, rfl | rfl⟩ := H.mem_D he
    · exact ⟨i, by rw [mul_assoc]; exact Same.left hd _⟩
    · exact ⟨s + 1 - i, by
        rw [mul_assoc]; refine (Same.left hd _).trans ?_
        rw [← mul_assoc]; exact P.c' H i⟩

omit H in
lemma bp_notMem (h : b * p * b ∈ Dh p c) (H : Tri p b c χ) : False := by
  rw [← H.pbp] at h
  exact P.bD ((Subgroup.mul_mem_cancel_left _ p_mem).1 ((Subgroup.mul_mem_cancel_right _ p_mem).1 h))

lemma m1 : m ≠ 1 := by
  rintro rfl
  have h1 := P.hs
  have h2 := (P.per s).2 (by simp)
  unfold Same at h1
  rw [H.bi] at h1
  refine P.bp_notMem ?_ H
  have := Subgroup.mul_mem _ (Subgroup.inv_mem _ h2) h1
  rwa [show (b * (p * c) ^ (s : ℤ) * b)⁻¹ * (b * (p * c) ^ (s : ℤ) * p * b) = b * p * b by
    rw [show b * (p * c) ^ (s : ℤ) * p * b = b * (p * c) ^ (s : ℤ) * b * (b * p * b) by
      simp only [← mul_assoc]; rw [H.bb], inv_mul_cancel_left]] at this

lemma sb : Same p c (b * (p * c) ^ (s : ℤ) * b) (b * (p * c) ^ (s : ℤ)) := by
  have h1 : Same p c (b * p) (b * (p * c) ^ (s : ℤ)) := by simpa using P.p' H 0
  refine (h1.symm.mul b).trans ?_
  rw [← H.pbp, mul_assoc]
  exact (Same.left p_mem _).trans h1

lemma s1b : Same p c (b * (p * c) ^ (s + 1 : ℤ) * b) (b * (p * c) ^ (s + 1 : ℤ)) := by
  have h1 : Same p c (b * c) (b * (p * c) ^ (s + 1 : ℤ)) := by simpa using P.c' H 0
  refine (h1.symm.mul b).trans ?_
  rw [H.bcb, mul_assoc]
  exact (Same.left c_mem _).trans h1

lemma exists_u : ∃ u : ℤ, Same p c (b * (p * c) ^ (1 : ℤ) * b) (b * (p * c) ^ u) := by
  rcases P.two_iff H (P.two 1 (by omega) (by have := P.s1; omega)) with h | h
  · exact absurd (by simpa using Int.natAbs_dvd_natAbs.2 ((P.per 1).1 h)) (P.m1 H)
  · exact h

lemma dvd : (m : ℤ) ∣ 2 * s + 1 := by
  obtain ⟨u, hu⟩ := P.exists_u H
  -- the relation `bcb = cbc`
  have h1 : (m : ℤ) ∣ u - (s + 1 - u) := by
    rw [← P.same_iff H]
    have e1 : Same p c (b * (p * c) ^ (s : ℤ) * c) (b * (p * c) ^ (1 : ℤ)) := by
      have := P.c' H s; rwa [show (s : ℤ) + 1 - s = 1 by ring] at this
    have a1 := (((P.sb H).mul c).mul b).trans ((e1.mul b).trans hu)
    have a2 := ((e1.mul b).mul c).trans ((hu.mul c).trans (P.c' H u))
    refine a1.symm.trans (Same.trans ?_ a2)
    rw [show b * (p * c) ^ (s : ℤ) * b * c * b = b * (p * c) ^ (s : ℤ) * (b * c * b) by group, H.bcb,
      show b * (p * c) ^ (s : ℤ) * (c * b * c) = b * (p * c) ^ (s : ℤ) * c * b * c by group]
    exact Same.refl _
  -- the element `d₀ = b r^s p b`
  have h2 : Same p c (b * (p * c) ^ (-1 : ℤ) * b) (b * (p * c) ^ (-u)) := by
    have hd := P.hs; unfold Same at hd; rw [H.bi] at hd
    obtain ⟨i, hi⟩ := H.odd_D hd (by simp only [map_mul, H.x_r, H.xb, H.xp]; decide)
    have act : ∀ t : ℤ, Same p c (b * (p * c) ^ t * (b * (p * c) ^ (s : ℤ) * p * b))
        (b * (p * c) ^ (s + 1 - t - i)) := by
      intro t
      rw [hi, ← mul_assoc, mul_assoc b, ← zpow_add]
      have := P.c' H (t + i)
      rwa [show (s : ℤ) + 1 - (t + i) = s + 1 - t - i by ring] at this
    have h0 : (m : ℤ) ∣ s + 1 - i := by
      have a := act 0
      have e : b * (p * c) ^ (0 : ℤ) * (b * (p * c) ^ (s : ℤ) * p * b) = (p * c) ^ (s : ℤ) * p * b := by
        rw [zpow_zero, mul_one]; simp only [← mul_assoc]; rw [H.b2, one_mul]
      rw [e] at a
      have a' : Same p c b (b * (p * c) ^ (s + 1 - 0 - i)) :=
        (Same.left (Subgroup.mul_mem _ (r_mem (s : ℤ)) p_mem) b).symm.trans a
      have := (P.same_iff H (s + 1 - 0 - i) 0).1 (by simpa using a'.symm)
      simpa using this
    have a1 := (hu.mul _).trans (act u)
    have e : b * (p * c) ^ (1 : ℤ) * b * (b * (p * c) ^ (s : ℤ) * p * b)
        = b * (p * c) ^ (s + 1 : ℤ) * p * b := by
      simp only [← mul_assoc]; rw [H.bb, mul_assoc b, ← zpow_add, add_comm]
    rw [e] at a1
    have a2 := (P.p' H (s + 1)).mul b
    rw [show (s : ℤ) - (s + 1) = -1 by ring] at a2
    refine (a2.symm.trans a1).trans ((P.same_iff H _ _).2 ?_)
    rwa [show (s : ℤ) + 1 - u - i - -u = s + 1 - i by ring]
  have h3 : (m : ℤ) ∣ -u - (s - -u) := by
    rw [← P.same_iff H]
    refine Same.trans ?_ (P.p' H (-u))
    refine Same.trans ?_ (h2.mul p)
    refine h2.symm.trans ?_
    rw [zpow_neg_one, H.r_inv]
    have : b * (c * p) * b * p = c * (b * (c * p) * b) := by
      calc b * (c * p) * b * p = b * c * (p * b * p) := by group
        _ = (b * c * b) * p * b := by rw [H.pbp]; group
        _ = _ := by rw [H.bcb]; group
    rw [this]
    exact (Same.left c_mem _).symm
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h3
  exact ⟨-x - y, by linear_combination -hx - hy⟩

/-- Every element is in `D` or in some `D b r^i`. -/
lemma cover (x : G) : x ∈ Dh p c ∨ ∃ t : ℤ, Same p c x (b * (p * c) ^ t) := by
  have hle : (m : ℤ) ≤ 2 * s + 1 := Int.le_of_dvd (by positivity) (P.dvd H)
  have hm := P.m0
  have hb : ∀ t : ℤ, b * (p * c) ^ t * b ∈ Dh p c ∨
      ∃ t' : ℤ, Same p c (b * (p * c) ^ t * b) (b * (p * c) ^ t') := by
    intro t
    have h1 := Int.emod_add_mul_ediv (t + s) m
    have h2 := Int.emod_nonneg (t + s) (b := m) (by omega)
    have h3 := Int.emod_lt_of_pos (t + s) (b := m) (by omega)
    set q := (t + s) % (m : ℤ)
    have h4 : Two p b c (b * (p * c) ^ (q - s) * b) := by
      by_cases h : 0 ≤ q - s
      · exact P.two _ h (by omega)
      · have := Tri.Two.inv H (P.two (-(q - s)) (by omega) (by omega))
        rwa [mul_inv_rev, mul_inv_rev, H.bi, ← zpow_neg, neg_neg, ← mul_assoc] at this
    have h5 : Same p c (b * (p * c) ^ t * b) (b * (p * c) ^ (q - s) * b) := by
      refine ((P.same_iff H _ _).2 ⟨(t + s) / m, by linarith⟩).mul b
    rcases P.two_iff H h4 with h | ⟨t', h⟩
    · left
      have := Subgroup.mul_mem _ h5 h
      rwa [inv_mul_cancel_right] at this
    · exact Or.inr ⟨t', h5.trans h⟩
  let Q : G → Prop := fun x => x ∈ Dh p c ∨ ∃ t : ℤ, Same p c x (b * (p * c) ^ t)
  have qp : ∀ x, Q x → Q (x * p) := by
    rintro x (h | ⟨t, h⟩)
    · exact Or.inl (Subgroup.mul_mem _ h p_mem)
    · exact Or.inr ⟨_, (h.mul p).trans (P.p' H t)⟩
  have qc : ∀ x, Q x → Q (x * c) := by
    rintro x (h | ⟨t, h⟩)
    · exact Or.inl (Subgroup.mul_mem _ h c_mem)
    · exact Or.inr ⟨_, (h.mul c).trans (P.c' H t)⟩
  have qb : ∀ x, Q x → Q (x * b) := by
    rintro x (h | ⟨t, h⟩)
    · exact Or.inr ⟨0, by simpa using Same.left h b⟩
    · rcases hb t with h' | ⟨t', h'⟩
      · left
        have := Subgroup.mul_mem _ (h.mul b) h'
        rwa [inv_mul_cancel_right] at this
      · exact Or.inr ⟨t', (h.mul b).trans h'⟩
  exact (H.const (Q := Q) (fun x => ⟨fun h => by simpa [H.pp] using qp _ h, qp x⟩)
    (fun x => ⟨fun h => by simpa [H.bb] using qb _ h, qb x⟩)
    (fun x => ⟨fun h => by simpa [H.cc] using qc _ h, qc x⟩) x).2 (Or.inl (Subgroup.one_mem _))

end Per
end Order3
