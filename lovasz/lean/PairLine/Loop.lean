import PairLine.Small

/-! One extra 16-cycle. Let `v = a * b * a` and let `(c * v) ^ 2 = σ` be the element of order 2 among the
powers of `b * c`. Then `(c a b a) ^ 4` is a relation. If the number of blocks is odd, this 16-cycle is
switched at one block `r`. It meets two or four neighbours of `r`. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z σ : G} {E : Subgroup G}

/-- The data of the 16-cycle: `σ = (bc)^g` has order 2 and is central in `E`. -/
structure Tw (b c z σ : G) (g : ℕ) : Prop where
  eq : σ = (b * c) ^ g
  g1 : 1 < g
  gm : orderOf (b * c) = 2 * g
  ss : σ * σ = 1
  sb : σ * b = b * σ
  sc : σ * c = c * σ
  sz : σ * z = z * σ
  cv : c * (z * b) = z * b * c * σ

/-- The group `⟨c, v⟩` with 8 elements. -/
def Lp (b c z : G) : Subgroup G := Subgroup.closure {c, z * b}

namespace Tw
variable {g : ℕ} (T : Tw b c z σ g) (H : Base a b c z E)
include T H

lemma s1 : σ ≠ 1 := by
  rw [T.eq]; have := T.gm; have := T.g1
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega)

lemma sE : σ ∈ E := by rw [T.eq]; exact E.pow_mem H.rE g

lemma vv (x : G) : x * z * b * z * b = x := by rw [H.zb x, H.rz, H.rb]

lemma mem_or {t : G} (h : t ∈ Lp b c z) : ∃ u, (u = 1 ∨ u = c ∨ u = σ ∨ u = σ * c) ∧
    (t = u ∨ t = u * (z * b)) := by
  have vv' : z * b * (z * b) = 1 := by
    have := T.vv H 1; simpa only [one_mul, ← mul_assoc] using this
  -- right multiplication by `c` and by `z * b`
  have rc : ∀ t : G, (∃ u, (u = 1 ∨ u = c ∨ u = σ ∨ u = σ * c) ∧ (t = u ∨ t = u * (z * b))) →
      ∃ u, (u = 1 ∨ u = c ∨ u = σ ∨ u = σ * c) ∧ (t * c = u ∨ t * c = u * (z * b)) := by
    -- `v c = c v σ`
    have k : z * b * c = σ * c * (z * b) := by
      have : σ * c * (z * b) = c * (z * b) * σ := by
        rw [T.sc, mul_assoc c, ← mul_assoc σ, T.sz, mul_assoc z, T.sb]; simp only [mul_assoc]
      rw [this, T.cv, mul_assoc _ σ σ, T.ss, mul_one]
    have ks : ∀ u : G, u * (z * b) * c = u * σ * c * (z * b) := fun u => by
      rw [mul_assoc, k]; simp only [mul_assoc]
    rintro t ⟨u, hu, rfl | rfl⟩
    · rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨c, by simp, Or.inl (one_mul _)⟩
      · exact ⟨1, by simp, Or.inl H.cc⟩
      · exact ⟨_, by simp, Or.inl rfl⟩
      · exact ⟨σ, by simp, Or.inl (H.rc _)⟩
    · rw [ks]
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨σ * c, by simp, Or.inr (by rw [one_mul])⟩
      · exact ⟨σ, by simp, Or.inr (by rw [← T.sc, H.rc])⟩
      · exact ⟨c, by simp, Or.inr (by rw [T.ss, one_mul])⟩
      · exact ⟨1, by simp, Or.inr (by
          rw [mul_assoc σ c σ, ← T.sc, ← mul_assoc σ σ c, T.ss, one_mul, H.cc])⟩
  have rv : ∀ t : G, (∃ u, (u = 1 ∨ u = c ∨ u = σ ∨ u = σ * c) ∧ (t = u ∨ t = u * (z * b))) →
      ∃ u, (u = 1 ∨ u = c ∨ u = σ ∨ u = σ * c) ∧ (t * (z * b) = u ∨ t * (z * b) = u * (z * b)) := by
    rintro t ⟨u, hu, rfl | rfl⟩
    · exact ⟨_, hu, Or.inr rfl⟩
    · exact ⟨u, hu, Or.inl (by rw [mul_assoc, vv', mul_one])⟩
  induction h using Subgroup.closure_induction_right with
  | one => exact ⟨1, by simp, by simp⟩
  | mul_right t _ s hs ih =>
    rcases hs with rfl | rfl
    exacts [rc _ ih, rv _ ih]
  | mul_inv_cancel t _ s hs ih =>
    rcases hs with rfl | rfl
    · rw [inv_eq_of_mul_eq_one_left H.cc]; exact rc _ ih
    · rw [inv_eq_of_mul_eq_one_left vv']; exact rv _ ih

lemma LE {t : G} (h : t ∈ Lp b c z) : t ∈ E := by
  have cE : c ∈ E := by
    have := E.mul_mem H.bE H.rE
    rwa [← mul_assoc, H.bb, one_mul] at this
  refine (Subgroup.closure_le E).2 ?_ h
  rintro s (rfl | rfl)
  exacts [cE, E.mul_mem H.zE H.bE]

lemma cL : c ∈ Lp b c z := Subgroup.subset_closure (by simp)
lemma vL : z * b ∈ Lp b c z := Subgroup.subset_closure (by simp)
lemma sL : σ ∈ Lp b c z := by
  have h : σ = (z * b * c)⁻¹ * (c * (z * b)) := by rw [T.cv, inv_mul_cancel_left]
  rw [h]
  exact mul_mem (inv_mem (mul_mem (T.vL H) (T.cL H))) (mul_mem (T.cL H) (T.vL H))

/-- `σ` and `v` commute. -/
lemma sv : σ * (z * b) = z * b * σ := by
  rw [← mul_assoc, T.sz, mul_assoc, T.sb, ← mul_assoc]

/-- Along a line from a vertex of the 16-cycle, the next `g - 1` vertices are not on the cycle. -/
lemma avoid (hb : b ≠ 1) (hz1 : z ≠ 1) {i : ℕ} (hi : i + 1 < g) : (b * c) ^ i * b ∉ Lp b c z := by
  intro h
  have gm := T.gm
  have ne : ∀ j : ℕ, 0 < j → j < 2 * g → (b * c) ^ j ≠ 1 := fun j h1 h2 =>
    pow_ne_one_of_lt_orderOf h1.ne' (by omega)
  have key : ∀ (j : ℕ) (t : G), V4 b z t → (b * c) ^ j = t → t = 1 := fun j t ht e => by
    have := H.ind (j : ℕ) (by rw [zpow_natCast, e]; exact ht)
    rwa [zpow_natCast, e] at this
  have key' : ∀ (j : ℕ) (t : G), V4 b z t → (b * c) ^ j = σ * t → t = 1 := fun j t ht e => by
    refine key (g + j) t ht ?_
    rw [pow_add, ← T.eq, e, ← mul_assoc, T.ss, one_mul]
  have succ : ∀ t : G, (b * c) ^ i * b = t → (b * c) ^ (i + 1) = t * c := fun t e => by
    rw [pow_succ, ← mul_assoc, e]
  have can : ∀ t : G, (b * c) ^ i * b = t → (b * c) ^ i = t * b := fun t e => by rw [← e, H.rb]
  have vb : ∀ t : G, t * (z * b) * b = t * z := fun t => by rw [← mul_assoc, H.rb]
  have vc : c * (z * b) * c = z * b * σ := by
    rw [T.cv, mul_assoc _ σ c, T.sc, ← mul_assoc, H.rc]
  have zbV : V4 b z (z * b) := by simp [V4]
  have zb1 : z * b ≠ 1 := fun h => by
    have h2 := congrArg (· * b) h
    simp only [H.rb, one_mul] at h2
    -- then `c v = c = v c σ = c σ`
    have := T.cv
    rw [h, one_mul, mul_one] at this
    exact T.s1 H (by simpa using this.symm)
  obtain ⟨u, hu, e | e⟩ := T.mem_or H h
  · rcases hu with rfl | rfl | rfl | rfl
    · exact hb (key _ b (by simp [V4]) (by simpa using can _ e))
    · exact ne (i + 1) (by omega) (by omega) (by rw [succ _ e, H.cc])
    · exact hb (key' _ b (by simp [V4]) (can _ e))
    · have := succ _ e
      rw [H.rc, T.eq] at this
      have := pow_injOn_Iio_orderOf (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) this
      omega
  · rcases hu with rfl | rfl | rfl | rfl
    · exact hz1 (key _ z (by simp [V4]) (by rw [can _ e, vb, one_mul]))
    · exact zb1 (key' (i + 1) _ zbV (by rw [succ _ e, vc, T.sv H]))
    · exact hz1 (key' _ z (by simp [V4]) (by rw [can _ e, vb]))
    · refine zb1 (key (i + 1) _ zbV ?_)
      rw [succ _ e, mul_assoc σ c, mul_assoc σ, vc, ← T.sv H, ← mul_assoc, T.ss, one_mul]

end Tw

namespace Arms
variable (P : Arms a b z E) (H : Base a b c z E) {g : ℕ} (T : Tw b c z σ g)
include H T
variable {α : Type*} {f : G → α} (F : P.Inv c f)
include F

/-- A block of `W` whose partner is outside `W` and that the 16-cycle meets twice, at `h` and at `hσz`. -/
lemma side2 (hm : 0 < orderOf (b * c)) {h : G} (hQ : (h : G ⧸ E) ∈ P.W) (hM : P.M (h : G ⧸ E) ∉ P.W)
    (hs : ¬ P.Sw h) (hs' : ¬ P.Sw (h * σ)) (hc : ∀ x : G, (x : G ⧸ E) = h → f (x * c) = f x)
    (hb : ∀ x : G, (x : G ⧸ E) = h → ¬ P.Sw x → x ≠ h → x ≠ h * b → x ≠ h * σ * z → x ≠ h * σ * z * b →
      f (x * b) = f x) (hb1 : b ≠ 1) (hz1 : z ≠ 1) :
    f h = f (h * σ * z * b) ∧ ((∀ x : G, (x : G ⧸ E) = h → (∃ t, V4 b z t ∧ (x = h * t ∨ x = h * σ * t)) →
      Plan.Z0 b z f x) → ∀ x : G, (x : G ⧸ E) = h → Plan.Z0 b z f x) := by
  set u := P.M (h : G ⧸ E) with hu
  have pu : P.par u = P.M u := by
    refine (P.sp u hM).resolve_right fun h' => h'.1 ?_
    rw [hu, P.MM]; exact hQ
  have Mu : P.M u = h := P.MM _
  set g₀ := P.rep u * a * b with hgdef
  have cg : Plan.CR b z f g₀ := P.partner H F hm hM pu
  have hg : (g₀ : G ⧸ E) = h := by rw [hgdef, H.mk_mul H.bE, P.rep2 u hM, pu, Mu]
  have S : ∀ x : G, (x : G ⧸ E) ∈ ({(h : G ⧸ E)} : Set (G ⧸ E)) → f (x * c) = f x := hc
  have sg : P.Sw g₀ := P.sw_ab H (P.sw_rep H hM)
  -- all other strands
  have Z : ∀ x : G, (x : G ⧸ E) = h → (¬ ∃ t, V4 b z t ∧ x = g₀ * t) → x ≠ h → x ≠ h * b →
      x ≠ h * σ * z → x ≠ h * σ * z * b → f (x * b) = f x := by
    intro x hx h1 n1 n2 n3 n4
    by_cases tg : P.Sw x
    · rcases P.cls H hx tg with ⟨h3, -⟩ | ⟨v, h3, h4, t, ht, rfl⟩
      · exact absurd hQ h3
      · refine (Plan.Z0_v4 H ht (P.child H F hm h3 fun h5 => h1 ⟨t, ht, ?_⟩)).1
        have : v = u := by rw [hu, ← h4, h5, P.MM]
        rw [this]
    · exact hb x hx tg n1 n2 n3 n4
  constructor
  · -- `g₀ = h ρ^i` up to the four-group
    obtain ⟨i, t, ht, e⟩ := H.form' hg.symm
    have cg' : Plan.CR b z f (h * (b * c) ^ i) := by
      have := Plan.CR_v4 H (H.v4_inv ht) cg
      rwa [e, mul_inv_cancel_right] at this
    set y := h * (b * c) ^ i with hy
    have sy : P.Sw y := by
      have := P.sw_v4 H (H.v4_inv ht) sg
      rwa [e, mul_inv_cancel_right] at this
    have yQ : (y : G ⧸ E) = h := H.mk_mul (E.zpow_mem H.rE i) h
    have hy1 : y ≠ h := fun e => hs (e ▸ sy)
    have hyσ : y ≠ h * σ := fun e => hs' (e ▸ sy)
    have ex : ∀ w w' : G, (∃ n : ℤ, w' = w * (b * c) ^ n) → w' ≠ w →
        ∃ n : ℕ, 0 < n ∧ n < orderOf (b * c) ∧ w' = w * (b * c) ^ n := by
      rintro w w' ⟨n, rfl⟩ hne
      have k0 := Int.emod_nonneg n (show (orderOf (b * c) : ℤ) ≠ 0 by omega)
      have k1 := Int.emod_lt_of_pos n (show (0 : ℤ) < orderOf (b * c) by omega)
      have e1 : (b * c) ^ (n % orderOf (b * c)).toNat = (b * c) ^ n := by
        rw [← zpow_natCast, Int.toNat_of_nonneg k0, zpow_mod_orderOf]
      refine ⟨_, ?_, ?_, by rw [e1]⟩
      · by_contra h0
        have h0' : (n % orderOf (b * c)).toNat = 0 := by omega
        rw [h0', pow_zero] at e1
        exact hne (by rw [← e1, mul_one])
      · omega
    have npos : ∀ (w : G) (n j : ℕ), 0 < j → j < n → n < orderOf (b * c) →
        w * (b * c) ^ j ≠ w ∧ w * (b * c) ^ j ≠ w * (b * c) ^ n := fun w n j h1 h2 h3 => by
      refine ⟨fun h => pow_ne_one_of_lt_orderOf h1.ne' (show j < orderOf (b * c) by omega)
        (by simpa using h), fun h => ?_⟩
      have := pow_injOn_Iio_orderOf (Set.mem_Iio.2 (show j < orderOf (b * c) by omega))
        (Set.mem_Iio.2 h3) (mul_left_cancel h)
      omega
    -- a power of `bc` is no element of the four-group but 1
    have pw : ∀ (n : ℤ) (t : G), V4 b z t → (b * c) ^ n = t → t = 1 := fun n t ht e => by
      rw [← e]; exact H.ind n (by rw [e]; exact ht)
    have pw' : ∀ (n n' : ℤ) (t : G), V4 b z t → (b * c) ^ n = (b * c) ^ n' * t → t = 1 := by
      intro n n' t ht e
      refine pw (n - n') t ht ?_
      rw [sub_eq_neg_add, zpow_add, e, zpow_neg, inv_mul_cancel_left]
    have zi := inv_eq_of_mul_eq_one_left H.zz
    have zb1 : z * b ≠ 1 := fun h => by
      have := T.cv
      rw [h, one_mul, mul_one] at this
      exact T.s1 H (by simpa using this.symm)
    have zbn : z * b * z = b := H.zbz
    -- one line: from `y` to `h`
    have l1 : f h = f (y * b) := by
      obtain ⟨n, n0, n1, e1⟩ := ex y h ⟨-i, by rw [hy, zpow_neg, mul_inv_cancel_right]⟩ hy1.symm
      have := line_walk H S (g := y) (by simpa using yQ) n0 fun j j0 j1 => by
        have hj : y * (b * c) ^ j = h * (b * c) ^ (i + j) := by
          rw [hy, mul_assoc, zpow_add, zpow_natCast]
        have np := npos y n j j0 j1 n1
        refine Z _ (by rw [H.mk_mul (E.pow_mem H.rE j), yQ]) ?_ (by rw [e1]; exact np.2) ?_ ?_ ?_
        · rintro ⟨s, hs, e2⟩
          rw [e, mul_assoc y] at e2
          have := mul_left_cancel e2
          have h4 := pw j _ (H.v4_mul ht hs) (by rw [zpow_natCast]; exact this)
          exact np.1 (by rw [this, h4, mul_one])
        · intro e2
          rw [hj] at e2
          exact hb1 (pw _ b (by simp [V4]) (mul_left_cancel e2))
        · intro e2
          rw [hj, mul_assoc h, T.eq] at e2
          exact hz1 (pw' (i + j) g z (by simp [V4]) (by rw [zpow_natCast]; exact mul_left_cancel e2))
        · intro e2
          rw [hj, mul_assoc _ z b, mul_assoc h, T.eq] at e2
          exact zb1 (pw' (i + j) g (z * b) (by simp [V4]) (by rw [zpow_natCast]; exact mul_left_cancel e2))
      rw [← this, ← e1]
    -- the other line: from `hσz` to `yz`
    have l2 : f (y * z) = f (h * σ * z * b) := by
      have hyz : y * z ≠ h * σ * z := fun e => hyσ (mul_right_cancel e)
      obtain ⟨j', hj'⟩ := H.pow (-(g : ℤ) + i)
      have e0 : h * σ * z * (b * c) ^ j' = y * z := by
        rw [← hj', hy, T.eq, zpow_add, zpow_neg, zpow_natCast]
        simp only [← mul_assoc]
        rw [H.rz, mul_inv_cancel_right]
      obtain ⟨n, n0, n1, e1⟩ := ex (h * σ * z) (y * z) ⟨j', e0.symm⟩ hyz
      have hp : ((h * σ * z : G) : G ⧸ E) = h := by rw [H.mk_mul H.zE, H.mk_mul (T.sE H)]
      have := line_walk H S (g := h * σ * z) (by simpa using hp) n0 fun j j0 j1 => by
        have np := npos (h * σ * z) n j j0 j1 n1
        obtain ⟨l, hl⟩ := H.pow j
        have hj : h * σ * z * (b * c) ^ j = h * (b * c) ^ (g + l) * z := by
          rw [zpow_add, ← hl, T.eq, zpow_natCast, zpow_natCast]
          simp only [← mul_assoc]; rw [H.rz]
        refine Z _ (by rw [H.mk_mul (E.pow_mem H.rE j), hp]) ?_ ?_ ?_ np.1 ?_
        · rintro ⟨s, hs, e2⟩
          have hv2 := H.v4_mul (s := z) (by simp [V4]) (H.v4_mul ht hs)
          have ey : y = h * σ * z * (b * c) ^ n * z := by rw [← e1, H.rz]
          have e3 : (b * c) ^ (j : ℤ) = (b * c) ^ (n : ℤ) * (z * (t * s)) := by
            rw [zpow_natCast, zpow_natCast]
            have : h * σ * z * (b * c) ^ j = h * σ * z * ((b * c) ^ n * (z * (t * s))) := by
              rw [e2, e, ey]; simp only [mul_assoc]
            exact mul_left_cancel this
          have := pw' _ _ _ hv2 e3
          rw [this, mul_one, zpow_natCast, zpow_natCast] at e3
          exact np.2 (by rw [e3])
        · intro e2
          rw [hj, mul_assoc h] at e2
          have : (b * c) ^ (g + l) * z = 1 := by simpa using e2
          exact hz1 (pw (g + l) z (by simp [V4]) (by
            have := congrArg (· * z) this; simpa only [H.rz, one_mul] using this))
        · intro e2
          rw [hj, mul_assoc h] at e2
          have := congrArg (· * z) (mul_left_cancel e2)
          simp only [H.rz] at this
          rw [← H.bz] at this
          exact zb1 (pw (g + l) (z * b) (by simp [V4]) this)
        · intro e2
          exact hb1 (pw j b (by simp [V4]) (by rw [zpow_natCast]; exact mul_left_cancel e2))
      rw [← this, ← e1]
    rw [l1, cg'.2, l2]
  · intro h0
    have oth : ∀ x : G, (x : G ⧸ E) = h → (¬ ∃ t, V4 b z t ∧ x = g₀ * t) → Plan.Z0 b z f x := by
      intro x hx h1
      by_cases h2 : ∃ t, V4 b z t ∧ (x = h * t ∨ x = h * σ * t)
      · exact h0 x hx h2
      · have n : ∀ x : G, (¬ ∃ t, V4 b z t ∧ (x = h * t ∨ x = h * σ * t)) → x ≠ h ∧ x ≠ h * b ∧
            x ≠ h * σ * z ∧ x ≠ h * σ * z * b := fun x h2 =>
          ⟨fun e => h2 ⟨1, by simp [V4], by simp [e]⟩, fun e => h2 ⟨b, by simp [V4], Or.inl e⟩,
            fun e => h2 ⟨z, by simp [V4], Or.inr e⟩,
            fun e => h2 ⟨z * b, by simp [V4], Or.inr (by rw [e, mul_assoc _ z b])⟩⟩
        have hz : ∀ (w : G) (t : G), x * z = w * t → x = w * (t * z) := fun w t e => by
          rw [← mul_assoc, ← e, H.rz]
        have zV : V4 b z z := by simp [V4]
        obtain ⟨n1, n2, n3, n4⟩ := n x h2
        obtain ⟨m1, m2, m3, m4⟩ := n (x * z) (fun ⟨t, ht, e⟩ => h2 ⟨t * z, H.v4_mul ht zV,
          e.imp (hz _ _) (hz _ _)⟩)
        exact ⟨Z x hx h1 n1 n2 n3 n4, Z _ (by rw [H.mk_mul H.zE, hx])
          (fun ⟨t, ht, e⟩ => h1 ⟨t * z, H.v4_mul ht zV, hz _ _ e⟩) m1 m2 m3 m4⟩
    intro x hx
    by_cases h1 : ∃ t, V4 b z t ∧ x = g₀ * t
    · obtain ⟨t, ht, rfl⟩ := h1
      exact Plan.Z0_v4 H ht (last H S hg hm fun y hy => oth y (hy.trans hg))
    · exact oth x hx h1

end Arms

section
variable (H : Base a b c z E) {g : ℕ} (T : Tw b c z σ g)
include H T

/-- **The 16-cycle.** `M` is a matching of the blocks that misses only the block of `x` and joins no two
of the blocks that the 16-cycle meets. -/
theorem ham_of_loop [Fintype G] (hconn : (blocks a E H.aa H.aE).Connected) (x : G)
    (M : G ⧸ E → G ⧸ E) (hM : ∀ v, M (M v) = v)
    (hadj : ∀ v, M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v)) (hfix : ∀ v, M v = v ↔ v = x)
    (h1 : a * c * a ∉ E) (h2 : a * (σ * c) * a ∉ E) (h3 : a * σ * a ∉ E ∨ a * σ * a = σ * z)
    (hno : ∀ s ∈ Lp b c z, ∀ t ∈ Lp b c z,
      M ((x * s * a : G) : G ⧸ E) ≠ ((x * t * a : G) : G ⧸ E))
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hz1 : z ≠ 1) (hzb : z ≠ b) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have gm := T.gm
  have g1 := T.g1
  have hm0 : 0 < orderOf (b * c) := by omega
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have zbV : V4 b z (z * b) := by simp [V4]
  set L := Lp b c z with hL
  set r : G ⧸ E := (x : G ⧸ E) with hr
  set K : Set G := {y | x⁻¹ * y ∈ L} with hK
  have Kx : x ∈ K := by change x⁻¹ * x ∈ L; rw [inv_mul_cancel]; exact L.one_mem
  have Km : ∀ y ∈ K, ∀ t ∈ L, y * t ∈ K := fun y hy t ht => by
    change x⁻¹ * (y * t) ∈ L; rw [← mul_assoc]; exact L.mul_mem hy ht
  have Kd : ∀ y ∈ K, ∀ y' ∈ K, y⁻¹ * y' ∈ L := fun y hy y' hy' => by
    have := L.mul_mem (L.inv_mem hy) hy'
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  have Kr : ∀ y ∈ K, (y : G ⧸ E) = r := fun y hy => (QuotientGroup.eq.2 (T.LE H hy)).symm
  have Kdiv : ∀ y ∈ K, ∃ s ∈ L, y = x * s := fun y hy => ⟨_, hy, by rw [mul_inv_cancel_left]⟩
  have cL := T.cL H
  have vL := T.vL H
  have sL := T.sL H
  have mza : ∀ y : G, ((y * (z * b) * a : G) : G ⧸ E) = ((y * a : G) : G ⧸ E) := fun y =>
    Plan.mk_ta H zbV y
  -- when two elements of the 16-cycle at `r` have the same neighbour
  have sep : ∀ t ∈ L, a * t * a ∈ E → t = 1 ∨ t = z * b ∨ ((t = σ ∨ t = σ * (z * b)) ∧ a * σ * a = σ * z) := by
    intro t ht hE
    have red : ∀ u : G, a * (u * (z * b)) * a ∈ E → a * u * a ∈ E := fun u h => by
      have := E.mul_mem h (E.inv_mem (conj_v4 H zbV))
      rwa [show a * (u * (z * b)) * a * (a * (z * b) * a)⁻¹ = a * u * a by
        rw [mul_inv_rev, mul_inv_rev, ai]; simp only [← mul_assoc]
        rw [H.ra]; group] at this
    obtain ⟨u, hu, e | e⟩ := T.mem_or H ht
    · rcases hu with h | h | h | h <;> rw [h] at e <;> rw [e] at hE
      · exact Or.inl e
      · exact absurd hE h1
      · exact Or.inr (Or.inr ⟨Or.inl e, h3.resolve_left fun h => h hE⟩)
      · exact absurd hE h2
    · rw [e] at hE
      have hE := red u hE
      rcases hu with h | h | h | h <;> rw [h] at e hE
      · exact Or.inr (Or.inl (by rw [e, one_mul]))
      · exact absurd hE h1
      · exact Or.inr (Or.inr ⟨Or.inr e, h3.resolve_left fun h => h hE⟩)
      · exact absurd hE h2
  have sep' : ∀ y ∈ K, ∀ y' ∈ K, ((y * a : G) : G ⧸ E) = ((y' * a : G) : G ⧸ E) →
      y' = y ∨ y' = y * (z * b) ∨ ((y' = y * σ ∨ y' = y * σ * (z * b)) ∧ a * σ * a = σ * z) := by
    intro y hy y' hy' h
    have h := QuotientGroup.eq.1 h
    rw [mul_inv_rev, ai] at h
    have := sep _ (Kd y hy y' hy') (by simpa only [mul_assoc] using h)
    have e : y' = y * (y⁻¹ * y') := by rw [mul_inv_cancel_left]
    rcases this with h | h | ⟨h | h, h'⟩ <;> rw [h] at e
    · exact Or.inl (by rwa [mul_one] at e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨Or.inl e, h'⟩)
    · exact Or.inr (Or.inr ⟨Or.inr (by rwa [← mul_assoc] at e), h'⟩)
  let W : Finset (G ⧸ E) := Finset.univ.filter fun v => v = r ∨ ∃ y ∈ K, v = ((y * a : G) : G ⧸ E)
  have memW : ∀ v, v ∈ W ↔ v = r ∨ ∃ y ∈ K, v = ((y * a : G) : G ⧸ E) := fun v => by simp [W]
  have rW : r ∈ W := (memW _).2 (Or.inl rfl)
  have QW : ∀ y ∈ K, ((y * a : G) : G ⧸ E) ∈ W := fun y hy => (memW _).2 (Or.inr ⟨y, hy, rfl⟩)
  have Mr : M r = r := (hfix r).2 rfl
  have Qr : ∀ y ∈ K, ((y * a : G) : G ⧸ E) ≠ r := fun y hy => by
    rw [← Kr y hy]; exact H.ne_a y
  have MQ : ∀ y ∈ K, M ((y * a : G) : G ⧸ E) ∉ W := fun y hy h => by
    rcases (memW _).1 h with h | ⟨y', hy', h⟩
    · exact Qr y hy (by rw [← hM ((y * a : G) : G ⧸ E), h, Mr])
    · obtain ⟨s, hs, rfl⟩ := Kdiv y hy
      obtain ⟨t, ht, rfl⟩ := Kdiv y' hy'
      exact hno s hs t ht h
  obtain ⟨par, rk, hp⟩ := exists_forest hconn W ⟨r, rW⟩ M hM hadj
    (fun v hv h => hv (by rw [(hfix v).1 h]; exact rW))
  have hrep : ∀ v, ∃ y : G, v ∉ W → (y : G ⧸ E) = v ∧ ((y * a : G) : G ⧸ E) = par v := by
    intro v
    by_cases h : v ∉ W
    · obtain ⟨y, hy⟩ := (hp v h).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  let P : Arms a b z E :=
    { W := {v | v ∈ W}
      M := M
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      rep1 := fun v h1 => (hrep v h1).1
      rep2 := fun v h1 => (hrep v h1).2
      rkl := fun v h1 => (hp v h1).2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      MM := hM
      sp := fun v h1 => (hp v h1).2.2 }
  have mv : ∀ y : G, y * z * b = y * (z * b) := fun y => mul_assoc _ _ _
  refine P.ham H K (fun y hy => Km y hy c cL) (fun y hy => by rw [mv]; exact Km y hy _ vL)
    (fun y hy => ⟨by change (y : G ⧸ E) ∈ W; rw [Kr y hy]; exact rW, QW y hy⟩)
    (fun y hy h => H.ne_a y ((Kr _ h).trans (Kr y hy).symm)) ?_ ha hb hc hab hac hbc
  intro f F fc fa fb
  refine ⟨f x, ?_⟩
  have nsw : ∀ y ∈ K, ¬ P.Sw (y * a) := fun y hy h => by
    rcases P.sw_out H h with h' | h'
    · exact h' (QW y hy)
    · rw [H.ra] at h'; exact h' (by change (y : G ⧸ E) ∈ W; rw [Kr y hy]; exact rW)
  -- the block `r`
  have zr : ∀ y : G, (y : G ⧸ E) = r → Plan.Z0 b z f y := P.root_zero H F hm0 rW Mr
    fun y hy s => fb y s fun h => H.ne_a y ((Kr _ h).trans hy.symm)
  have arc : ∀ y ∈ K, f (y * (σ * c)) = f y := by
    intro y hy
    have yr := Kr y hy
    have line : ∀ i : ℕ, i < g → f (y * (b * c) ^ i) = f y := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hy' : ((y * (b * c) ^ i : G) : G ⧸ E) = r := by rw [H.mk_mul (E.pow_mem H.rE i), yr]
        have e : y * (b * c) ^ (i + 1) = y * (b * c) ^ i * b * c := by
          rw [pow_succ]; simp only [mul_assoc]
        rw [e, fc _ ?_, (zr _ hy').1, ih (by omega)]
        intro h
        have := Kd y hy _ h
        rw [mul_assoc y, inv_mul_cancel_left] at this
        exact T.avoid H hb hz1 hi this
    have hy' : ((y * (b * c) ^ (g - 1) : G) : G ⧸ E) = r := by rw [H.mk_mul (E.pow_mem H.rE _), yr]
    have h4 := line (g - 1) (by omega)
    rw [← (zr _ hy').1] at h4
    rw [← h4]; congr 1
    have : σ = (b * c) ^ (g - 1) * b * c := by
      rw [T.eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [this, H.rc, mul_assoc]
  -- the neighbours
  have cQ : ∀ y ∈ K, ∀ w : G, (w : G ⧸ E) = ((y * a : G) : G ⧸ E) → f (w * c) = f w := fun y hy w hw =>
    fc w fun h => Qr y hy (hw.symm.trans (Kr w h))
  have Ya : ∀ y : G, y * (z * b) * a = y * a * b := fun y => by rw [← mv, ← H.aba, H.ra]
  have key : (∀ y ∈ K, f (y * (z * b)) = f y ∧
        ∀ w : G, (w : G ⧸ E) = ((y * a : G) : G ⧸ E) → f w = f y) ∨
      ((∀ y ∈ K, f (y * σ * (z * b)) = f y) ∧ ((∀ y ∈ K, f y = f x) → ∀ y ∈ K,
        ∀ w : G, (w : G ⧸ E) = ((y * a : G) : G ⧸ E) → f w = f x)) := by
    by_cases hs : a * σ * a = σ * z
    · right
      -- `y σ a = y a σ z`
      have as : ∀ y : G, y * σ * a = y * a * σ * z := fun y => by
        have : σ * a = a * (σ * z) := by rw [← hs]; simp only [← mul_assoc]; rw [H.aa, one_mul]
        rw [mul_assoc y, this]; simp only [← mul_assoc]
      have sz : ∀ y : G, y * σ * z = y * z * σ := fun y => by rw [mul_assoc, T.sz, ← mul_assoc]
      have two := fun y (hy : y ∈ K) => P.side2 H T F hm0 (h := y * a) (QW y hy) (MQ y hy) (nsw y hy)
        (fun h => nsw (y * σ) (Km y hy σ sL) (by
          rw [as]; exact P.sw_v4 H (by simp [V4]) h)) (cQ y hy)
        (fun w hw s n1 n2 n3 n4 => fb w s fun h => by
          have hw' : ((y * a : G) : G ⧸ E) = ((w * a * a : G) : G ⧸ E) := by rw [H.ra]; exact hw.symm
          have ew : ∀ u : G, w * a = u → w = u * a := fun u e => by rw [← e, H.ra]
          rcases sep' y hy _ h hw' with e | e | ⟨e | e, -⟩
          · exact n1 (ew _ e)
          · exact n2 (by rw [ew _ e, Ya])
          · exact n3 (by rw [ew _ e, as])
          · exact n4 (by rw [ew _ e, Ya, as])) hb hz1
      refine ⟨fun y hy => ?_, fun hx y hy w hw => ?_⟩
      · have h4 := (two y hy).1
        rw [fa y hy, ← as, ← Ya, fa _ (Km _ (Km y hy σ sL) _ vL)] at h4
        exact h4.symm
      · have yv := Km y hy _ vL
        have ys := Km y hy σ sL
        have e1 : f (y * a) = f x := by rw [fa y hy, hx y hy]
        have e2 : f (y * a * b) = f x := by rw [← Ya, fa _ yv, hx _ yv]
        have e3 : f (y * a * σ * z) = f x := by rw [← as, fa _ ys, hx _ ys]
        have e4 : f (y * a * σ * z * b) = f x := by
          rw [← as, ← Ya, fa _ (Km _ ys _ vL), hx _ (Km _ ys _ vL)]
        -- the two `b`-edges that are still there
        have hQ : ∀ t : G, t ∈ E → ((y * a * t : G) : G ⧸ E) = ((y * a : G) : G ⧸ E) := fun t ht =>
          H.mk_mul ht _
        have s1 := T.s1 H
        have pw : ∀ t : G, V4 b z t → σ ≠ t := fun t ht e => by
          have := H.ind g (by rw [zpow_natCast, ← T.eq, e]; exact ht)
          rw [zpow_natCast, ← T.eq] at this; exact s1 this
        have stay : ∀ t : G, t = z ∨ t = σ → f (y * a * t * b) = f (y * a * t) := by
          rintro t ht
          refine fb _ ?_ fun h => ?_
          · intro h
            rcases ht with e0 | e0 <;> rw [e0] at h
            · have := P.sw_v4 H (t := z) (by simp [V4]) h
              rw [H.rz] at this; exact nsw y hy this
            · refine nsw _ ys ?_
              rw [as]; exact P.sw_v4 H (by simp [V4]) h
          · have hw' : ((y * a : G) : G ⧸ E) = ((y * a * t * a * a : G) : G ⧸ E) := by
              rw [H.ra, hQ _ (by rcases ht with e0 | e0 <;> rw [e0]; exacts [H.zE, T.sE H])]
            have ew : ∀ u : G, y * a * t * a = u → y * a * t = u * a := fun u e => by rw [← e, H.ra]
            have can : ∀ t' : G, y * a * t = y * a * t' → t = t' := fun t' e => mul_left_cancel e
            have r1 : t = 1 ∨ t = b ∨ t = σ * z ∨ t = σ * z * b := by
              rcases sep' y hy _ h hw' with e | e | ⟨e | e, -⟩
              · exact Or.inl (can _ (by rw [ew _ e, mul_one]))
              · exact Or.inr (Or.inl (can _ (by rw [ew _ e, Ya])))
              · exact Or.inr (Or.inr (Or.inl (can _ (by rw [ew _ e, as]; simp only [mul_assoc]))))
              · exact Or.inr (Or.inr (Or.inr (can _ (by rw [ew _ e, Ya, as]; simp only [mul_assoc]))))
            rcases ht with e0 | e0 <;> rw [e0] at r1
            · rcases r1 with e | e | e | e
              · exact hz1 e
              · exact hzb e
              · exact s1 (by simpa using e.symm)
              · have := congrArg (· * (z * b)) e
                have q : z * (z * b) = b := by rw [← mul_assoc, H.zz, one_mul]
                have q2 : σ * z * b * (z * b) = σ := by
                  have := T.vv H σ; simpa only [← mul_assoc] using this
                simp only [q, q2] at this
                exact pw b (by simp [V4]) this.symm
            · rcases r1 with e | e | e | e
              · exact s1 e
              · exact pw b (by simp [V4]) e
              · exact hz1 (by simpa using e.symm)
              · have : z * b = 1 := by
                  rw [mul_assoc] at e; simpa using e.symm
                have h5 := T.cv
                rw [this, one_mul, mul_one] at h5
                exact s1 (by simpa using h5.symm)
        have z1 : Plan.Z0 b z f (y * a) := ⟨by rw [e2, e1], stay z (Or.inl rfl)⟩
        have z2 : Plan.Z0 b z f (y * a * σ) := ⟨stay σ (Or.inr rfl), by rw [e4, e3]⟩
        have all := (two y hy).2 fun w hw => by
          rintro ⟨t, ht, rfl | rfl⟩
          exacts [Plan.Z0_v4 H ht z1, Plan.Z0_v4 H ht z2]
        rw [← e1]
        -- the two lines have the same value
        have S : ∀ w : G, (w : G ⧸ E) ∈ ({((y * a : G) : G ⧸ E)} : Set (G ⧸ E)) → f (w * c) = f w := cQ y hy
        have e5 : f (y * a * z) = f (y * a) := by
          have l := line_walk H S (g := y * a * σ * z) (n := g) (by
            change ((y * a * σ * z : G) : G ⧸ E) = _
            rw [mul_assoc (y * a), hQ _ (E.mul_mem (T.sE H) H.zE)]) (by omega) fun i _ _ =>
            (all _ (by
              rw [H.mk_mul (E.pow_mem H.rE i), mul_assoc (y * a), hQ _ (E.mul_mem (T.sE H) H.zE)])).1
          rw [← T.eq, sz, mul_assoc _ σ σ, T.ss, mul_one, ← sz, e4] at l
          rw [l, e1]
        exact block_const H S hm0 rfl all rfl e5 w hw
    · left
      intro y hy
      have one := P.side H F hm0 (h := y * a) (QW y hy) (MQ y hy) (nsw y hy) hz1 hzb (cQ y hy)
        (fun w hw s n1 n2 => fb w s fun h => by
          have hw' : ((y * a : G) : G ⧸ E) = ((w * a * a : G) : G ⧸ E) := by rw [H.ra]; exact hw.symm
          have ew : ∀ u : G, w * a = u → w = u * a := fun u e => by rw [← e, H.ra]
          rcases sep' y hy _ h hw' with e | e | ⟨-, e⟩
          · exact n1 (ew _ e)
          · exact n2 (by rw [ew _ e, Ya])
          · exact hs e)
      refine ⟨?_, fun w hw => by rw [one w hw, fa y hy]⟩
      rw [← fa _ (Km y hy _ vL), one _ (mza y), fa y hy]
  -- all values on the 16-cycle are equal
  have onK : ∀ y ∈ K, f y = f x := by
    have scL := L.mul_mem sL cL
    have svL := L.mul_mem sL vL
    have vv' : z * b * (z * b) = 1 := by
      have := T.vv H 1; simpa only [one_mul, ← mul_assoc] using this
    have cvcv : c * (z * b) * (c * (z * b)) = σ := by
      nth_rewrite 1 [T.cv]
      rw [mul_assoc (z * b * c) σ, ← mul_assoc σ c, T.sc, mul_assoc c σ, ← mul_assoc (z * b * c) c, H.rc,
        T.sv H, ← mul_assoc, vv', one_mul]
    have ss := T.ss
    -- `σ`, `c` and `v` do not change the value
    have q : (∀ y ∈ K, f (y * σ) = f y) ∧ ∀ y ∈ K, f (y * (z * b)) = f y := by
      have e1 : ∀ y : G, y * (σ * c) * (z * b) * (σ * c) * (z * b) = y * σ := fun y => by
        have : σ * c * (z * b) * (σ * c * (z * b)) = c * (z * b) * (c * (z * b)) := by
          have k : σ * (c * (z * b)) = c * (z * b) * σ := by
            rw [← mul_assoc, T.sc, mul_assoc, T.sv H, ← mul_assoc]
          rw [mul_assoc σ c]
          nth_rewrite 1 [k]
          rw [mul_assoc, ← mul_assoc σ, ss, one_mul]
        rw [cvcv] at this
        calc y * (σ * c) * (z * b) * (σ * c) * (z * b) = y * (σ * c * (z * b) * (σ * c * (z * b))) := by
              simp only [mul_assoc]
          _ = y * σ := by rw [this]
      rcases key with key | key
      · refine ⟨fun y hy => ?_, fun y hy => (key y hy).1⟩
        have y1 := Km y hy _ scL
        have y2 := Km _ y1 _ vL
        have y3 := Km _ y2 _ scL
        rw [← e1, (key _ y3).1, arc _ y2, (key _ y1).1, arc _ hy]
      · have e2 : ∀ y : G, y * (σ * c) * σ * (z * b) * (σ * c) * σ * (z * b) = y * σ := fun y => by
          have k : ∀ w : G, w * (σ * c) * σ * (z * b) = w * σ * (σ * c) * (z * b) := fun w => by
            rw [mul_assoc w (σ * c) σ, mul_assoc σ c σ, ← T.sc, ← mul_assoc w σ]
          have k2 : ∀ w : G, w * (z * b) * σ = w * σ * (z * b) := fun w => by
            rw [mul_assoc, ← T.sv H, ← mul_assoc]
          have k3 : ∀ w : G, w * (σ * c) * σ = w * σ * (σ * c) := fun w => by
            rw [mul_assoc w (σ * c) σ, mul_assoc σ c σ, ← T.sc, ← mul_assoc w σ]
          rw [k, k, k2, k3, mul_assoc y σ σ, ss, mul_one, e1]
        have j : ∀ y ∈ K, f (y * σ) = f y := fun y hy => by
          have y1 := Km y hy _ scL
          have y2 := Km _ (Km _ y1 _ sL) _ vL
          have y3 := Km _ y2 _ scL
          rw [← e2, key.1 _ y3, arc _ y2, key.1 _ y1, arc _ hy]
        refine ⟨j, fun y hy => ?_⟩
        have := key.1 _ (Km y hy σ sL)
        rwa [mul_assoc y σ σ, ss, mul_one, j y hy] at this
    have qc : ∀ y ∈ K, f (y * c) = f y := fun y hy => by
      have := arc _ (Km y hy σ sL)
      rwa [← mul_assoc, mul_assoc y σ σ, ss, mul_one, q.1 y hy] at this
    have all : ∀ s ∈ L, f (x * s) = f x := by
      intro s hs
      induction hs using Subgroup.closure_induction_right with
      | one => rw [mul_one]
      | mul_right t ht s hs ih =>
        have k := Km x Kx t ht
        rcases hs with rfl | rfl
        · rw [← mul_assoc, qc _ k, ih]
        · rw [← mul_assoc x t, q.2 _ k, ih]
      | mul_inv_cancel t ht s hs ih =>
        have k := Km x Kx t ht
        rcases hs with rfl | rfl
        · rw [inv_eq_of_mul_eq_one_left H.cc, ← mul_assoc, qc _ k, ih]
        · rw [inv_eq_of_mul_eq_one_left vv', ← mul_assoc x t, q.2 _ k, ih]
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Kdiv y hy
    exact all s hs
  have S : ∀ y : G, (y : G ⧸ E) ∈ ({r} : Set (G ⧸ E)) → f (y * c) = f y := by
    intro y _
    by_cases hy : y ∈ K
    · rw [onK _ hy, onK _ (Km y hy c cL)]
    · exact fc y hy
  intro y hy
  rcases (memW _).1 hy with h | ⟨y', hy', h⟩
  · refine block_const H S hm0 rfl zr rfl ?_ y h
    rw [← (zr x rfl).2, mv, onK _ (Km x Kx _ vL)]
  · rcases key with key | key
    · rw [(key y' hy').2 y h, onK y' hy']
    · exact key.2 onK y' hy' y h

end
end PairLine
