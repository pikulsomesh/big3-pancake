import ReflLiftAb.Main2

/-! If `⟨x, axa⟩` is normal then `k` is odd. So the family `|bc| = 4|x|` needs no condition on `k`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical

universe u

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

lemma com_bZb (C : Com a b c r k d) (cube : ((c * b) ^ d * (b * a)) ^ 3 = 1) : b * Zz a b c d * b = (Xx b c d)⁻¹ * Zz a b c d := by
  have hg : (b * a) ^ 3 = 1 := by
    have : (b * a) ^ 3 = (b * a * b) * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, C.braid]; simp only [← mul_assoc]
    rw [mul_assoc (b * a) b b, C.b2, mul_one, mul_assoc b a a, C.a2, mul_one, C.b2]
  have h := cube
  rw [C.cube hg] at h
  have h1 := C.conj1 0
  have h2 := C.conj2 0
  rw [zpow_zero, one_mul] at h1 h2
  rw [zero_sub, neg_neg] at h1
  rw [h2, h1, ← C.bZ] at h
  have := eq_mul_inv_of_mul_eq h
  rw [inv_inv, one_mul] at this
  exact eq_inv_mul_of_mul_eq this

lemma com_skZ (C : Com a b c r k d) (cube : ((c * b) ^ d * (b * a)) ^ 3 = 1) :
    (c * b) ^ k * Zz a b c d * (c * b) ^ (-k) = Xx b c d * (Zz a b c d)⁻¹ := by
  have h := C.bZ
  have h1 := com_bZb C cube
  have hc : Commute ((c * b) ^ k) (Xx b c d) := ((Commute.refl (c * b)).zpow_left k).pow_right d
  rw [h1] at h
  have h2 : (c * b) ^ k * ((Xx b c d)⁻¹ * Zz a b c d) * (c * b) ^ (-k) = (Zz a b c d)⁻¹ := by
    rw [h, zpow_neg]; group
  have h3 : (Xx b c d)⁻¹ * ((c * b) ^ k * Zz a b c d * (c * b) ^ (-k)) = (Zz a b c d)⁻¹ := by
    rw [← h2]; simp only [← mul_assoc]; rw [(hc.inv_right).eq]
  exact eq_mul_of_inv_mul_eq h3

/-- If `cZc ∈ ⟨X, Z⟩` then `k` is odd. -/
lemma odd_of_normal (C : Com a b c r k d)
    (cube : ((c * b) ^ d * (b * a)) ^ 3 = 1)
    (free : ∀ i : ℤ, a * (c * b) ^ i * a ∈ Subgroup.closure {b, c} → (c * b) ^ i = 1) (one : Xx b c d ≠ 1)
    {i j : ℤ} (h : c * Zz a b c d * c = Xx b c d ^ i * Zz a b c d ^ j) : Odd k := by
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left C.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left C.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left C.c2
  have h1 := com_bZb C cube
  have h2 := com_skZ C cube
  have XD : ∀ m : ℤ, Xx b c d ^ m ∈ Subgroup.closure ({b, c} : Set G) := fun m =>
    Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ cD bD) _) m
  have Zf : ∀ m : ℤ, Zz a b c d ^ m ∈ Subgroup.closure ({b, c} : Set G) → Xx b c d ^ m = 1 := fun m hm => by
    have e : Zz a b c d ^ m = a * (c * b) ^ ((d : ℤ) * m) * a := by
      have := conj_zpow (i := m) (a := a) (b := (c * b) ^ d)
      rw [ia] at this; rw [zpow_mul, zpow_natCast]; exact this
    rw [e] at hm
    have := free _ hm
    rwa [zpow_mul, zpow_natCast] at this
  have com : ∀ m n : ℤ, Xx b c d ^ m * Zz a b c d ^ n = Zz a b c d ^ n * Xx b c d ^ m := fun m n => (C.com.zpow_zpow m n).eq
  have cj : ∀ (g : G) (m n : ℤ), g * (Xx b c d ^ m * Zz a b c d ^ n) * g⁻¹ = (g * Xx b c d * g⁻¹) ^ m * (g * Zz a b c d * g⁻¹) ^ n :=
    fun g m n => by rw [conj_zpow, conj_zpow]; group
  have pw : ∀ m n l : ℤ, (Xx b c d ^ m * Zz a b c d ^ n) ^ l = Xx b c d ^ (m * l) * Zz a b c d ^ (n * l) := fun m n l => by
    rw [(C.com.zpow_zpow m n).mul_zpow, zpow_mul, zpow_mul]
  have sX : (c * b) * Xx b c d * (c * b)⁻¹ = Xx b c d := by
    rw [((Commute.refl (c * b)).pow_right d).eq, mul_inv_cancel_right]
  have bX : b * Xx b c d * b = (Xx b c d)⁻¹ := by
    have := _root_.conj_pow (i := d) (a := b) (b := c * b)
    rw [ib, show b * (c * b) * b = (c * b)⁻¹ by rw [mul_inv_rev, ib, ic]; simp only [mul_assoc, C.b2, mul_one]] at this
    rw [Xx, ← inv_pow]; exact this.symm
  have cX : c * Xx b c d * c⁻¹ = (Xx b c d) ^ (-1 : ℤ) := by
    have e : ∀ x, c * x * c⁻¹ = (c * b) * (b * x * b) * (c * b)⁻¹ := fun x => by
      have : (c * b) * (b * x * b) * (c * b)⁻¹ = c * (b * b) * x * (b * b⁻¹) * c⁻¹ := by group
      rw [this, C.b2, mul_one, mul_inv_cancel, mul_one]
    rw [e, bX, zpow_neg, zpow_one, (((Commute.refl (c * b)).pow_right d).inv_right).eq, mul_inv_cancel_right]
  have cZ : c * Zz a b c d * c⁻¹ = Xx b c d ^ i * Zz a b c d ^ j := by rw [ic]; exact h
  -- `Z` twice by `c`
  have e1 : Zz a b c d = Xx b c d ^ (-i + i * j) * Zz a b c d ^ (j * j) := by
    have : Zz a b c d = c * (c * Zz a b c d * c⁻¹) * c⁻¹ := by
      have : c * (c * Zz a b c d * c⁻¹) * c⁻¹ = (c * c) * Zz a b c d * (c * c)⁻¹ := by group
      rw [this, C.c2, one_mul, inv_one, mul_one]
    rw [cZ, cj, cX, cZ, pw, ← mul_assoc, ← zpow_mul, ← zpow_add] at this
    rw [show -i + i * j = -1 * i + i * j by ring]; exact this
  have sZ : (c * b) * Zz a b c d * (c * b)⁻¹ = Xx b c d ^ (i + 1) * Zz a b c d ^ j := by
    have e : (c * b) * Zz a b c d * (c * b)⁻¹ = c * (Xx b c d ^ (-1 : ℤ) * Zz a b c d ^ (1 : ℤ)) * c⁻¹ := by
      rw [zpow_neg, zpow_one, zpow_one, ← h1, mul_inv_rev, ib]; simp only [mul_assoc]
    rw [e, cj, cX, cZ, ← zpow_mul, zpow_one, ← mul_assoc, ← zpow_add]; congr 2; ring
  have e2 : Xx b c d ^ (j * j - 1) = 1 := by
    refine Zf _ ?_
    have : Zz a b c d ^ (j * j - 1) = Xx b c d ^ (i - i * j) := by
      rw [zpow_sub, zpow_one, mul_inv_eq_iff_eq_mul]
      nth_rewrite 2 [e1]
      rw [← mul_assoc, ← zpow_add, show i - i * j + (-i + i * j) = 0 by ring, zpow_zero, one_mul]
    rw [this]; exact XD _
  by_contra hk
  obtain ⟨m, hm⟩ := Int.not_odd_iff_even.1 hk
  have s2 : ((c * b) * (c * b)) * Zz a b c d * ((c * b) * (c * b))⁻¹ = Xx b c d ^ (2 * i + 1 + j) * Zz a b c d := by
    have e : ((c * b) * (c * b)) * Zz a b c d * ((c * b) * (c * b))⁻¹ = (c * b) * ((c * b) * Zz a b c d * (c * b)⁻¹) * (c * b)⁻¹ := by group
    rw [e, sZ, cj, sX, sZ, pw]
    nth_rewrite 2 [e1]
    rw [← mul_assoc, ← zpow_add, ← mul_assoc, ← zpow_add]; congr 2; ring
  have cs : Commute ((c * b) * (c * b)) (Xx b c d) := (((Commute.refl (c * b)).mul_left (Commute.refl _))).pow_right d
  have sn : ∀ n : ℕ, ((c * b) * (c * b)) ^ n * Zz a b c d * (((c * b) * (c * b)) ^ n)⁻¹ = Xx b c d ^ ((2 * i + 1 + j) * n) * Zz a b c d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : ((c * b) * (c * b)) ^ (n + 1) * Zz a b c d * (((c * b) * (c * b)) ^ (n + 1))⁻¹ =
          ((c * b) * (c * b)) ^ n * (((c * b) * (c * b)) * Zz a b c d * ((c * b) * (c * b))⁻¹) * (((c * b) * (c * b)) ^ n)⁻¹ := by
        rw [pow_succ]; group
      have e' : ((c * b) * (c * b)) ^ n * (Xx b c d ^ (2 * i + 1 + j) * Zz a b c d) * (((c * b) * (c * b)) ^ n)⁻¹ =
          Xx b c d ^ (2 * i + 1 + j) * (((c * b) * (c * b)) ^ n * Zz a b c d * (((c * b) * (c * b)) ^ n)⁻¹) := by
        rw [← mul_assoc, ((cs.pow_left n).zpow_right (2 * i + 1 + j)).eq]; simp only [mul_assoc]
      rw [e, s2, e', ih, ← mul_assoc, ← zpow_add]; congr 2; push_cast; ring
  have sz : ∀ n : ℤ, ((c * b) * (c * b)) ^ n * Zz a b c d * (((c * b) * (c * b)) ^ n)⁻¹ = Xx b c d ^ ((2 * i + 1 + j) * n) * Zz a b c d := by
    intro n
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast]; exact sn n
    · have h5 := sn n
      have hc := ((cs.pow_left n).zpow_right (-((2 * i + 1 + j) * n))).eq
      have h6 : Zz a b c d = Xx b c d ^ (-((2 * i + 1 + j) * n)) * (((c * b) * (c * b)) ^ n * Zz a b c d * (((c * b) * (c * b)) ^ n)⁻¹) := by
        rw [h5, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      have h7 : Zz a b c d = ((c * b) * (c * b)) ^ n * (Xx b c d ^ (-((2 * i + 1 + j) * n)) * Zz a b c d) * (((c * b) * (c * b)) ^ n)⁻¹ := by
        nth_rewrite 1 [h6]; rw [← mul_assoc _ (Xx b c d ^ _), hc]; simp only [mul_assoc]
      rw [zpow_neg, zpow_natCast, inv_inv, mul_neg]
      nth_rewrite 1 [h7]; group
  have h3 : Xx b c d ^ ((2 * i + 1 + j) * m) * Zz a b c d = Xx b c d * (Zz a b c d)⁻¹ := by
    rw [← sz m, ← h2, zpow_neg, show (c * b) ^ k = ((c * b) * (c * b)) ^ m by rw [hm, ← zpow_two, ← zpow_mul, two_mul]]
  have h4 : Xx b c d ^ (2 : ℤ) = 1 := by
    refine Zf 2 ?_
    have : Zz a b c d ^ (2 : ℤ) = Xx b c d ^ (-((2 * i + 1 + j) * m) + 1) := by
      rw [zpow_add, zpow_one, zpow_neg, zpow_two, eq_inv_mul_iff_mul_eq, ← mul_assoc, h3, inv_mul_cancel_right]
    rw [this]; exact XD _
  have jo : Odd j := by
    by_contra hj
    obtain ⟨n, hn⟩ := Int.not_odd_iff_even.1 hj
    refine one ?_
    have : Xx b c d = Xx b c d ^ (2 * (n * j)) * (Xx b c d ^ (j * j - 1))⁻¹ := by
      rw [← zpow_neg, ← zpow_add, show 2 * (n * j) + -(j * j - 1) = 1 by nth_rewrite 2 [hn]; ring, zpow_one]
    rw [this, e2, zpow_mul, h4, one_zpow, inv_one, mul_one]
  obtain ⟨n, hn⟩ := jo
  have h5 : Xx b c d ^ ((2 * i + 1 + j) * m) = 1 := by
    rw [show (2 * i + 1 + j) * m = 2 * ((i + 1 + n) * m) by rw [hn]; ring, zpow_mul, h4, one_zpow]
  rw [h5, one_mul] at h3
  have h6 : Xx b c d = Zz a b c d ^ (2 : ℤ) := by rw [zpow_two]; nth_rewrite 1 [h3]; rw [inv_mul_cancel_right]
  have h7 : Zz a b c d ^ (2 : ℤ) = a * Xx b c d ^ (2 : ℤ) * a := by
    have := conj_zpow (i := 2) (a := a) (b := (c * b) ^ d)
    rw [ia] at this; exact this
  rw [h4, mul_one, C.a2] at h7
  exact one (h6.trans h7)
end

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
include ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2

/-- **A normal abelian group `⟨x, axa⟩` with `|bc| = 4|x|`.** In the setting of `hamilton_cycle_of_pm_one` let
`|bc| = 4|x|`. Instead of a condition on `k` let `c(axa)c` be in `⟨x⟩⟨axa⟩`, which holds if `⟨x, axa⟩` is normal. Then the Cayley graph
has a Hamilton cycle. -/
theorem hamilton_cycle_of_normal {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1) (h8 : orderOf (b * c) = 4 * orderOf x)
    (hn : ∃ i j : ℤ, c * (a * x * a) * c = x ^ i * (a * x * a) ^ j) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have ie : (b * c)⁻¹ = c * b := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hx' : x ∈ Subgroup.zpowers (c * b) := by rwa [← ie, Subgroup.zpowers_inv]
  have ho : orderOf (c * b) = orderOf (b * c) := by rw [← ie, orderOf_inv]
  obtain ⟨hd, p, hp'⟩ := root hx'
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := HardCase.exists_parity I hgen hbip
  have H : HardCase.Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨n, E⟩ := Reflection.exists_fl H I xa xb xc hr hrot har hfree h2
  have h4 : orderOf (c * b) / orderOf x = 4 := by rw [ho, h8]; exact Nat.mul_div_cancel _ (orderOf_pos x)
  rw [h4] at hp'
  have oX : orderOf ((c * b) ^ 4) = orderOf x := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [ho, h8]; exact Dvd.intro _ rfl), ho, h8]; omega
  have hz : Subgroup.zpowers ((c * b) ^ 4) = Subgroup.zpowers x := by
    refine Subgroup.eq_of_le_of_card_ge (by rw [Subgroup.zpowers_le, hp']; exact Subgroup.zpow_mem_zpowers _ _) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, oX]
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (hz ▸ Subgroup.mem_zpowers x : x ∈ Subgroup.zpowers ((c * b) ^ 4))
  have co : ∀ (g y : G) (m : ℤ), g * g = 1 → g * y ^ m * g = (g * y * g) ^ m := fun g y m hg => by
    have := conj_zpow (i := m) (a := g) (b := y)
    rw [inv_eq_of_mul_eq_one_left hg] at this; exact this.symm
  obtain ⟨i₀, hi₀⟩ := mem_powers_iff_mem_zpowers.2 hx'
  have hi₀ : (c * b) ^ i₀ = x := hi₀
  have C₀ : Com a b c r k i₀ := ⟨I.a2, I.b2, I.c2, braid, hk, E.com, by rw [hi₀]; exact hcom⟩
  have C : Com a b c r k 4 := ⟨I.a2, I.b2, I.c2, braid, hk, E.com, by rw [hp']; exact com_pow I.a2 hcom _⟩
  obtain ⟨i, j, hij⟩ := hn
  have hodd := odd_of_normal C
    (by rw [hp']; have := C₀.om_pow p; rw [hi₀] at this; exact this.trans (by rw [hp, one_zpow]))
    (fun i hi => hfree _ (by rw [← Subgroup.zpowers_inv, ie]; exact Subgroup.zpow_mem_zpowers _ _) hi)
    (fun h => hx1 (orderOf_eq_one_iff.1 (by rw [← oX]; exact orderOf_eq_one_iff.2 h)))
    (i := q * (i * p)) (j := j) (by
      change c * (a * (c * b) ^ 4 * a) * c = ((c * b) ^ 4) ^ (q * (i * p)) * (a * (c * b) ^ 4 * a) ^ j
      rw [zpow_mul, hq, hp', co a x p I.a2, co c _ p I.c2, hij, (hcom.zpow_zpow i j).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm j p])
  exact hamilton_cycle_of_four ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp h8 hodd
end

end ReflLiftAb
