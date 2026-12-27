import OverlapDense.Arcs

/-! The lift of one cycle and two leaves (`K = ⟨(bc)ⁿ⟩` normal of odd order). If a 2-factor of `G/K`
has three cycles, joined by one untouched hexagon, and two of them have the same shift, a generator of
`K`, then switching suitable lifts of this one hexagon gives one cycle of `G`. Nothing is needed about
the third cycle. -/

namespace OverlapDense

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℕ} {χ : G →* ℤˣ}

section
variable {col : G → G} {ζ e : G}

lemma liftSet_mul [Finite G] (i : ℕ) {x : G} (h : ζ ^ i * x ∈ liftSet a b ζ e) :
    x ∈ liftSet a b ζ e := by
  obtain ⟨k, hk⟩ := h
  have h1 : (ζ ^ i)⁻¹ = ζ ^ ((orderOf ζ - 1) * i) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add]
    have : i + (orderOf ζ - 1) * i = orderOf ζ * i := by
      obtain ⟨m, hm⟩ : ∃ m, orderOf ζ = m + 1 := ⟨orderOf ζ - 1, by have := orderOf_pos ζ; omega⟩
      rw [hm, Nat.add_sub_cancel]; ring
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
  refine ⟨(orderOf ζ - 1) * i + k, ?_⟩
  have h2 : x = ζ ^ ((orderOf ζ - 1) * i) * (ζ ^ i * x) := by rw [← h1, inv_mul_cancel_left]
  rw [pow_add]
  rw [mem_hexagon] at hk ⊢
  rcases hk with h | h | h | h | h | h <;> rw [h2, h] <;> simp only [mul_assoc, true_or, or_true]

/-- The 2-factor without the edges of the lifts is invariant. -/
lemma cut_mul [Finite G] (hinv : ∀ x, col (ζ * x) = col x) (i : ℕ) {x y : G}
    (h : (cutFac a b c col (liftSet a b ζ e)).Reachable x y) :
    (cutFac a b c col (liftSet a b ζ e)).Reachable (ζ ^ i * x) (ζ ^ i * y) := by
  have hi : ∀ (i : ℕ) x, col (ζ ^ i * x) = col x := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih => intro x; rw [pow_succ', mul_assoc, hinv, ih]
  refine h.map (⟨fun g => ζ ^ i * g, ?_⟩ : cutFac a b c col (liftSet a b ζ e) →g
    cutFac a b c col (liftSet a b ζ e))
  rintro x y ⟨⟨s, h1, rfl, h2, h3, h4, h5⟩, h6, h7⟩
  refine ⟨⟨s, h1, by group, by rwa [hi], fun h => h3 (mul_left_cancel h), h4, by rwa [hi]⟩, ?_, ?_⟩
  · rintro ⟨e1, e2⟩
    exact h6 ⟨mul_left_cancel (a := ζ ^ i) (by rw [e1]; simp only [mul_assoc]), liftSet_mul i e2⟩
  · rintro ⟨e1, e2⟩
    exact h7 ⟨mul_left_cancel (a := ζ ^ i) (by rw [e1]; simp only [mul_assoc]), liftSet_mul i e2⟩

/-- `OddOverlap.exists_lifts` for two leaves of any shape: `ζ` generates `K`, and both leaves lead
from one lift of the hexagon to the next one. -/
theorem exists_lifts [Finite G] (O : OddNormal a b c n) (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x)
    (hz : ζ ∈ Ker b c n) (hgen : ∀ κ ∈ Ker b c n, ∃ i : ℕ, κ = ζ ^ i)
    (hfree : ∀ x ∈ hexagon a b e, col x = a)
    {B : G → Fin 3} (hB : ∀ x y, (fac a b c col).Reachable x y → B x = B y)
    (hBK : ∀ κ ∈ Ker b c n, ∀ x, B (κ * x) = B x)
    (b0 : B e = 0) (b1 : B (e * a) = 1) (b2 : B (e * b * a) = 2)
    (arc₁ : (cutFac a b c col (liftSet a b ζ e)).Reachable (e * a) (ζ * (e * a * b)))
    (arc₂ : (cutFac a b c col (liftSet a b ζ e)).Reachable (e * b * a * b) (ζ * (e * b * a))) :
    ∃ g, Lifts a b c col χ ζ e g ∧
      ∀ κ ∈ Ker b c n, ∃ i < g, (fac a b c col).Reachable (κ * e) (ζ ^ i * e) := by
  classical
  set K := Ker b c n with hK
  have hzp : ∀ i : ℕ, ζ ^ i ∈ K := fun i => K.pow_mem hz i
  have hRz : ∀ {x y : G}, (fac a b c col).Reachable x y → ∀ k ∈ K,
      (fac a b c col).Reachable (k * x) (k * y) := fun h k hk => reach_mul (hinv k hk) h
  have hex : ∃ g, 0 < g ∧ (fac a b c col).Reachable e (ζ ^ g * e) :=
    ⟨orderOf ζ, orderOf_pos ζ, by rw [pow_orderOf_eq_one, one_mul]⟩
  set g := Nat.find hex with hg
  obtain ⟨g0, gR⟩ := Nat.find_spec hex
  rw [← hg] at g0 gR
  have gmin : ∀ m, 0 < m → (fac a b c col).Reachable e (ζ ^ m * e) → g ≤ m := fun m h3 h4 =>
    Nat.find_min' hex ⟨h3, h4⟩
  have gmul : ∀ k, (fac a b c col).Reachable e (ζ ^ (g * k) * e) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have := hRz gR _ (hzp (g * k))
      rwa [← mul_assoc, ← pow_add] at this
  have gmod : ∀ m, (fac a b c col).Reachable (ζ ^ m * e) (ζ ^ (m % g) * e) := by
    intro m
    have := hRz (gmul (m / g)) _ (hzp (m % g))
    rw [← mul_assoc, ← pow_add, Nat.mod_add_div] at this
    exact this.symm
  have gdvd : g ∣ orderOf ζ := by
    refine Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos fun h => ?_)
    have h3 := gmod (orderOf ζ)
    rw [pow_orderOf_eq_one, one_mul] at h3
    have := gmin _ h h3
    have := Nat.mod_lt (orderOf ζ) g0
    omega
  have godd : Odd g := by
    have h1 : orderOf ζ ∣ orderOf ((b * c) ^ n) := by
      have h2 := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.2 hz)
      rwa [Nat.card_zpowers, Nat.card_zpowers] at h2
    exact Odd.of_dvd_nat O.odd (gdvd.trans h1)
  have hlt : ∀ i j, i < j → j < g → ¬ (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * e) := by
    intro i j hij hj h
    have h3 := hRz h _ (K.inv_mem (hzp i))
    rw [inv_mul_cancel_left, ← mul_assoc] at h3
    have h4 : (ζ ^ i)⁻¹ * ζ ^ j = ζ ^ (j - i) := by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add]; congr 1; omega
    rw [h4] at h3
    have := gmin _ (by omega) h3
    omega
  have cc : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e), col x = a := by
    intro i x hx
    have h3 : ∃ y ∈ hexagon a b e, x = ζ ^ i * y := by
      rcases Lifts.mem_hex hx with h | h | h | h | h | h <;> rw [h]
      · exact ⟨e, mem_hexagon.2 (by simp), rfl⟩
      · exact ⟨e * b, mem_hexagon.2 (by simp), by group⟩
      · exact ⟨e * a, mem_hexagon.2 (by simp), rfl⟩
      · exact ⟨e * a * b, mem_hexagon.2 (by simp), by group⟩
      · exact ⟨e * b * a, mem_hexagon.2 (by simp), rfl⟩
      · exact ⟨e * b * a * b, mem_hexagon.2 (by simp), by group⟩
    obtain ⟨y, hy, rfl⟩ := h3
    rw [hinv _ (hzp i)]; exact hfree y hy
  refine ⟨g, ⟨godd, Nat.le_of_dvd (orderOf_pos _) gdvd, sign_K xb xc hz, cc, ?_, ?_, ?_, ?_,
    fun i => ?_, fun i => ?_⟩, ?_⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with h3 | h3 | h3
    · exact absurd h (hlt i j h3 hj)
    · exact h3
    · exact absurd h.symm (hlt j i h3 hi)
  · intro i j h
    have := hB _ _ h
    rw [hBK _ (hzp i), hBK _ (hzp j), b0, b1] at this
    exact absurd this (by decide)
  · intro i j h
    have := hB _ _ h
    rw [hBK _ (hzp i), hBK _ (hzp j), b0, b2] at this
    exact absurd this (by decide)
  · intro i j h
    have := hB _ _ h
    rw [hBK _ (hzp i), hBK _ (hzp j), b1, b2] at this
    exact absurd this (by decide)
  · have := cut_mul (hinv ζ hz) i arc₁
    rwa [← mul_assoc (ζ ^ i) ζ, ← pow_succ] at this
  · have := cut_mul (hinv ζ hz) i arc₂
    rwa [← mul_assoc (ζ ^ i) ζ, ← pow_succ] at this
  · intro κ hκ
    obtain ⟨m, rfl⟩ := hgen κ hκ
    exact ⟨m % g, Nat.mod_lt _ g0, gmod m⟩

lemma cut_le {C : Set G} {x y : G} (h : (cutFac a b c col C).Reachable x y) :
    (fac a b c col).Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | cons h _ ih => exact h.1.reachable.trans ih

end

section quot
variable {Q : Type u} [Group Q] [Fintype G] {π : G →* Q} {cq : Q → Q}

/-- **One cycle with two leaves lifts.** The 2-factor `cq` of `Q = G/K` has the three cycles of
`e`, `ea`, `eba`, and the hexagon of `e` is untouched. In `G` the leaves lead from the hexagon of `e`
to its image under `ζ`, a generator of `K`. Then `G` has a 2-factor that is one cycle. -/
theorem lift_ear (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xb : χ b = -1) (xc : χ c = -1) (hker : π.ker = Ker b c n)
    (Iq : Invs (π a) (π b) (π c)) (h0 : Valid (π a) (π b) (π c) cq) {e ζ : G}
    (hfree : ∀ x ∈ hexagon (π a) (π b) (π e), cq x = π a)
    (cov : ∀ q, (fac (π a) (π b) (π c) cq).Reachable (π e) q ∨
      (fac (π a) (π b) (π c) cq).Reachable (π (e * a)) q ∨
      (fac (π a) (π b) (π c) cq).Reachable (π (e * b * a)) q)
    (n1 : ¬ (fac (π a) (π b) (π c) cq).Reachable (π e) (π (e * a)))
    (n2 : ¬ (fac (π a) (π b) (π c) cq).Reachable (π e) (π (e * b * a)))
    (n3 : ¬ (fac (π a) (π b) (π c) cq).Reachable (π (e * a)) (π (e * b * a)))
    (hz : ζ ∈ Ker b c n) (hgen : ∀ κ ∈ Ker b c n, ∃ i : ℕ, κ = ζ ^ i)
    (arc₁ : (cutFac a b c (pull π a b c cq) (liftSet a b ζ e)).Reachable (e * a) (ζ * (e * a * b)))
    (arc₂ : (cutFac a b c (pull π a b c cq) (liftSet a b ζ e)).Reachable (e * b * a * b)
      (ζ * (e * b * a))) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  classical
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c cq (κ * x) = pull π a b c cq x :=
    fun κ hκ x => pull_ker (hk κ hκ) x
  have hv := pull_valid Iq h0
  let R := (fac (π a) (π b) (π c) cq).Reachable
  let Bq : Q → Fin 3 := fun q => if R (π e) q then 0 else if R (π (e * a)) q then 1 else 2
  have hBq : ∀ p q, R p q → Bq p = Bq q := by
    intro p q h
    have h1 : ∀ r, R r p ↔ R r q := fun r => ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
    simp only [Bq, h1]
  let B : G → Fin 3 := fun x => Bq (π x)
  have hB : ∀ x y, (fac a b c (pull π a b c cq)).Reachable x y → B x = B y := fun x y h =>
    hBq _ _ (pull_down Iq h0 h)
  have hBK : ∀ κ ∈ Ker b c n, ∀ x, B (κ * x) = B x := fun κ hκ x => by
    simp only [B]; rw [map_mul, hk κ hκ, one_mul]
  have b0 : B e = 0 := by simp only [B, Bq]; exact ite_eq_left (.refl _)
  have b1 : B (e * a) = 1 := by
    simp only [B, Bq]; rw [ite_eq_right n1, ite_eq_left (.refl _)]
  have b2 : B (e * b * a) = 2 := by
    simp only [B, Bq]; rw [ite_eq_right n2, ite_eq_right n3]
  have hf : ∀ x ∈ hexagon a b e, pull π a b c cq x = a := fun x hx => by
    rw [pull_iff Iq h0 I (by simp)]; exact hfree _ (map_hexagon hx)
  obtain ⟨g, W, hc⟩ := exists_lifts O xb xc hinv hz hgen hf hB hBK b0 b1 b2 arc₁ arc₂
  have back : ∀ x y, R (π x) (π y) → ∃ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable x (κ * y) := by
    intro x y h
    obtain ⟨κ, hκ, h1⟩ := pull_same Iq h0 I h
    rw [hker] at hκ
    refine ⟨κ⁻¹, inv_mem hκ, ?_⟩
    have := reach_mul (hinv κ⁻¹ (inv_mem hκ)) h1
    rwa [inv_mul_cancel_left] at this
  -- a leaf is one cycle
  have leaf : ∀ y, (fac a b c (pull π a b c cq)).Reachable y (ζ * y) → ∀ x, R (π x) (π y) →
      (fac a b c (pull π a b c cq)).Reachable x y := by
    intro y hy x hx
    obtain ⟨κ, hκ, h1⟩ := back x y hx
    refine h1.trans ?_
    obtain ⟨i, rfl⟩ := hgen κ hκ
    clear h1 hκ
    induction i with
    | zero => simp
    | succ i ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [pow_succ, mul_assoc]
      exact (reach_mul (hinv _ (pow_mem hz i)) hy).symm
  have stepb : ∀ x ∈ hexagon a b e, (fac a b c (pull π a b c cq)).Reachable x (x * b) := fun x hx =>
    (I.adj hv (by simp) x (by rw [hf x hx]; exact I.ab.symm)).reachable
  have l1 := leaf (e * a) ((cut_le arc₁).trans
    (reach_mul (hinv ζ hz) (stepb _ (mem_hexagon.2 (by simp))).symm))
  have l2 := leaf (e * b * a) ((stepb _ (mem_hexagon.2 (by simp))).trans (cut_le arc₂))
  have case : ∀ x, B x ≠ 0 → (B x = 1 ∧ R (π x) (π (e * a))) ∨ (B x = 2 ∧ R (π x) (π (e * b * a))) := by
    intro x hx
    rcases cov (π x) with h | h | h
    · exact absurd ((hBq _ _ h).symm.trans b0) hx
    · exact Or.inl ⟨(hBq _ _ h).symm.trans b1, h.symm⟩
    · exact Or.inr ⟨(hBq _ _ h).symm.trans b2, h.symm⟩
  refine one_cycle_of_lifts (V := Fin 3) (v := B) (S := {e}) H.toHex I hv (fun z => ?_) xb
    (fun x => hBK ζ hz x) hB (fun x y hxy hx => ?_) (fun x hx => ?_) W (by simp)
    (fun f hf' => by rw [Finset.mem_singleton.1 hf']; exact hf) (fun S hS => ?_) (by simp)
  · fin_cases z
    exacts [⟨e, b0⟩, ⟨e * a, b1⟩, ⟨e * b * a, b2⟩]
  · rw [b0] at hx
    rcases case x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases case y (hxy ▸ hx) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact (l1 x h2).trans (l1 y h4).symm
    · rw [h1, h3] at hxy; exact absurd hxy (by decide)
    · rw [h1, h3] at hxy; exact absurd hxy (by decide)
    · exact (l2 x h2).trans (l2 y h4).symm
  · rw [b0] at hx
    have h1 : R (π x) (π e) := by
      rcases cov (π x) with h | h | h
      · exact h.symm
      · have := (hBq _ _ h).symm.trans b1
        rw [show Bq (π x) = 0 from hx] at this; exact absurd this (by decide)
      · have := (hBq _ _ h).symm.trans b2
        rw [show Bq (π x) = 0 from hx] at this; exact absurd this (by decide)
    obtain ⟨κ, hκ, h2⟩ := back x e h1
    obtain ⟨i, hi, h3⟩ := hc κ hκ
    exact ⟨i, hi, h2.trans h3⟩
  · obtain ⟨h1, h2⟩ := hS e (by simp)
    rw [b0, b1] at h1
    rw [b0, b2] at h2
    have key : ∀ x, S 0 x := by
      intro x; fin_cases x
      exacts [S.refl _, h1, h2]
    exact fun x y => S.trans (S.symm (key x)) (key y)

end quot

end OverlapDense
