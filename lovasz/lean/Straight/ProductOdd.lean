import Straight.Swap
import Straight.ProductThree

/-! Two generators `a`, `b` with `(ab)^3 = 1`, when the order of `aba` is odd (`STRAIGHT.md`,
Theorem 11). Let `s` be `a` or `b⁻¹`, and let `u = as` have even order. The closed chain of hexagons of
`Straight.Chain` goes through `1, a, u, ua, u^2, ...`. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b s s' w : G}

/-- The vertices `z` of the chain, for `z` in `⟨w⟩`, each in the copy whose hexagon contains the edges
to `za` and `zb⁻¹`. -/
def CU₀ (w : G) (x : G × Bool) : Prop := x.2 = false ∧ x.1 ∈ Subgroup.zpowers w

/-- The vertices `za` of the chain, for `z` in `⟨w⟩`. -/
def CU₁ (a w : G) (x : G × Bool) : Prop := x.2 = false ∧ x.1 * a⁻¹ ∈ Subgroup.zpowers w

lemma rep₀ {x : G × Bool} (h : CU₀ w x) : ∃ z ∈ Subgroup.zpowers w, x = (z, false) :=
  ⟨x.1, h.2, Prod.ext rfl h.1⟩

lemma rep₁ {x : G × Bool} (h : CU₁ a w x) : ∃ z ∈ Subgroup.zpowers w, x = (z * a, false) :=
  ⟨x.1 * a⁻¹, h.2, Prod.ext (inv_mul_cancel_right _ _).symm h.1⟩

lemma mk₀ {z : G} (h : z ∈ Subgroup.zpowers w) : CU₀ w (z, false) := ⟨rfl, h⟩

lemma mk₁ {z : G} (h : z ∈ Subgroup.zpowers w) : CU₁ a w (z * a, false) :=
  ⟨rfl, by change z * a * a⁻¹ ∈ _; rwa [mul_inv_cancel_right]⟩

/-- The cosets `zR`, `zaR`, `zas'R`, for `z` in `⟨w⟩`, are different. -/
def Diff (R : Subgroup G) (a s' w : G) : Prop :=
  ∀ z ∈ Subgroup.zpowers w, ∀ z' ∈ Subgroup.zpowers w, ∀ i j : Fin 3,
    (z * ![1, a, a * s'] i)⁻¹ * (z' * ![1, a, a * s'] j) ∈ R → z = z' ∧ i = j

/-- **The chain.** -/
lemma chainU {Z : Hexes (G × Bool)} {R : Subgroup G} (hw : w ≠ 1)
    (f0 : ∀ z ∈ Subgroup.zpowers w, Z.τ (Z.β (z, false)) = (z * a, false))
    (f1 : ∀ z ∈ Subgroup.zpowers w, Z.τ (Z.β (z * a, false)) = (z * w, false))
    (f2 : ∀ z ∈ Subgroup.zpowers w, (z * (a * s'))⁻¹ * (Z.α (z * a, false)).1 ∈ R)
    (hF : Diff R a s' w) :
    Chain Z (fun x => (x.1 : G ⧸ R)) (CU₀ w) (CU₁ a w) := by
  have hwm := Subgroup.mem_zpowers w
  have back : ∀ x y : G × Bool, Z.τ (Z.β x) = y → Z.β (Z.τ y) = x := fun x y h => by
    rw [← h, Z.ττ, Z.ββ]
  have g0 : ∀ z ∈ Subgroup.zpowers w, Z.β (Z.τ (z * a, false)) = (z, false) := fun z hz =>
    back _ _ (f0 z hz)
  have g1 : ∀ z ∈ Subgroup.zpowers w, Z.β (Z.τ (z, false)) = (z * w⁻¹ * a, false) := fun z hz =>
    back _ _ (by rw [f1 _ (Subgroup.mul_mem _ hz (Subgroup.inv_mem _ hwm)), inv_mul_cancel_right])
  -- the points of the chain
  have fin3 : ∀ {z z' : G} {i j : Fin 3}, z ∈ Subgroup.zpowers w → z' ∈ Subgroup.zpowers w →
      ((z * ![1, a, a * s'] i : G) : G ⧸ R) = ((z' * ![1, a, a * s'] j : G) : G ⧸ R) → z = z' ∧ i = j :=
    fun {z z' i j} hz hz' h => hF z hz z' hz' i j (QuotientGroup.eq.1 h)
  have e0 : ∀ z : G, z * ![1, a, a * s'] 0 = z := fun z => mul_one z
  have e1 : ∀ z : G, z * ![1, a, a * s'] 1 = z * a := fun z => rfl
  have e2 : ∀ z ∈ Subgroup.zpowers w,
      ((Z.α (z * a, false)).1 : G ⧸ R) = ((z * ![1, a, a * s'] 2 : G) : G ⧸ R) := fun z hz =>
    (QuotientGroup.eq.2 (f2 z hz)).symm
  have kind : ∀ x, CU₀ w x ∨ CU₁ a w x → ∃ z ∈ Subgroup.zpowers w, ∃ i : Fin 3, i ≠ 2 ∧
      x = (z * ![1, a, a * s'] i, false) := by
    rintro x (h | h)
    · obtain ⟨z, hz, rfl⟩ := rep₀ h
      exact ⟨z, hz, 0, by decide, by rw [e0]⟩
    · obtain ⟨z, hz, rfl⟩ := rep₁ h
      exact ⟨z, hz, 1, by decide, rfl⟩
  refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h h' => ?_, fun x h => ?_,
    fun x y hx hy h => ?_, fun x y hx hy h => ?_, fun x y hx hy h => ?_, fun P hP x y hx hy h => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := rep₀ h
    rw [f0 z hz]; exact mk₁ hz
  · obtain ⟨z, hz, rfl⟩ := rep₁ h
    rw [f1 z hz]; exact mk₀ (Subgroup.mul_mem _ hz hwm)
  · obtain ⟨z, hz, rfl⟩ := rep₀ h
    rw [g1 z hz]; exact mk₁ (Subgroup.mul_mem _ hz (Subgroup.inv_mem _ hwm))
  · obtain ⟨z, hz, rfl⟩ := rep₁ h
    rw [g0 z hz]; exact mk₀ hz
  · obtain ⟨z, hz, rfl⟩ := rep₀ h
    obtain ⟨z', hz', h2⟩ := rep₁ h'
    have h5 : z = z' * a := (Prod.ext_iff.1 h2).1
    have h3 := (fin3 (i := 0) (j := 1) hz hz' (by rw [e0, e1, ← h5])).2
    exact absurd h3 (by decide)
  · intro h2
    rcases h with h | h
    · obtain ⟨z, hz, rfl⟩ := rep₀ h
      rw [f0 z hz, f1 z hz] at h2
      exact hw (mul_eq_left.1 (Prod.ext_iff.1 h2).1)
    · obtain ⟨z, hz, rfl⟩ := rep₁ h
      rw [f1 z hz, f0 _ (Subgroup.mul_mem _ hz hwm)] at h2
      exact hw (mul_eq_left.1 (mul_right_cancel (Prod.ext_iff.1 h2).1))
  · obtain ⟨z, hz, i, -, rfl⟩ := kind x hx
    obtain ⟨z', hz', j, -, rfl⟩ := kind y hy
    obtain ⟨rfl, rfl⟩ := fin3 hz hz' h
    rfl
  · obtain ⟨z, hz, rfl⟩ := rep₁ hx
    obtain ⟨z', hz', j, hj, rfl⟩ := kind y hy
    exact hj (fin3 hz hz' ((e2 z hz).symm.trans h)).2.symm
  · obtain ⟨z, hz, rfl⟩ := rep₁ hx
    obtain ⟨z', hz', rfl⟩ := rep₁ hy
    obtain ⟨rfl, -⟩ := fin3 hz hz' ((e2 z hz).symm.trans (h.trans (e2 z' hz')))
    rfl
  · have s0 : ∀ z ∈ Subgroup.zpowers w, (P (z, false) ↔ P (z * a, false)) := fun z hz => by
      have := hP (z, false) (Or.inl (mk₀ hz)); rwa [f0 z hz] at this
    have s1 : ∀ z ∈ Subgroup.zpowers w, (P (z, false) ↔ P (z * w, false)) := fun z hz => by
      have := hP (z * a, false) (Or.inr (mk₁ hz)); rw [f1 z hz] at this
      exact (s0 z hz).trans this
    have key : ∀ k : ℤ, ∀ z ∈ Subgroup.zpowers w, (P (z, false) ↔ P (z * w ^ k, false)) := by
      intro k
      induction k using Int.induction_on with
      | zero => intro z _; rw [zpow_zero, mul_one]
      | succ i ih =>
        intro z hz
        rw [ih z hz, s1 _ (Subgroup.mul_mem _ hz (Subgroup.zpow_mem _ hwm _)), mul_assoc, zpow_add,
          zpow_one]
      | pred i ih =>
        intro z hz
        rw [ih z hz, s1 (z * w ^ (-(i : ℤ) - 1)) (Subgroup.mul_mem _ hz (Subgroup.zpow_mem _ hwm _)),
          mul_assoc, zpow_sub_one, inv_mul_cancel_right]
    have all : ∀ z ∈ Subgroup.zpowers w, ∀ z' ∈ Subgroup.zpowers w, P (z, false) → P (z', false) :=
      fun z hz z' hz' h => by
        obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mul_mem _ (Subgroup.inv_mem _ hz) hz')
        have h3 := (key i z hz).1 h
        rwa [hi, mul_inv_cancel_left] at h3
    have st : ∀ x, CU₀ w x ∨ CU₁ a w x → ∃ z ∈ Subgroup.zpowers w, (P x ↔ P (z, false)) := by
      rintro x (h | h)
      · obtain ⟨z, hz, rfl⟩ := rep₀ h
        exact ⟨z, hz, Iff.rfl⟩
      · obtain ⟨z, hz, rfl⟩ := rep₁ h
        exact ⟨z, hz, (s0 z hz).symm⟩
    obtain ⟨z, hz, h3⟩ := st x hx
    obtain ⟨z', hz', h4⟩ := st y hy
    exact h4.2 (all z hz z' hz' (h3.1 h))

/-- The number of hexagons of the second kind. -/
lemma card_CU₁ [Fintype G] (a w : G) : (univ.filter (CU₁ a w)).card = orderOf w := by
  rw [← Nat.card_zpowers, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr ⟨fun x => ⟨x.1.1 * a⁻¹, x.2.2⟩, fun z => ⟨(z.1 * a, false), mk₁ z.2⟩,
    fun x => ?_, fun z => ?_⟩
  · exact Subtype.ext (Prod.ext (inv_mul_cancel_right _ _) x.2.1.symm)
  · exact Subtype.ext (mul_inv_cancel_right _ _)

/-- One step along the chain multiplies with `a` or `b⁻¹`. -/
lemma step_chain (h : (a * b) ^ 3 = 1) (x : G) :
    hstep (a * b * a)⁻¹ (hstep (a * b)⁻¹ (x, false)) = (x * a, false) ∧
    hstep (a * b * a)⁻¹ (hstep (a * b)⁻¹⁻¹ (x, false)) = (x * b⁻¹, false) := by
  constructor
  · simp only [hstep, Bool.cond_false, Bool.not_false, Bool.cond_true, Bool.not_true,
      Prod.mk.injEq, and_true]
    group
  · simp only [hstep, Bool.cond_false, Bool.not_false, Bool.cond_true, Bool.not_true,
      Prod.mk.injEq, and_true]
    rw [inv_inv, inv_inv, mul_assoc, abc h]

/-- Theorem 11, if the number of points is even. -/
lemma chain_aux [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1)
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a))
    (hb : b ^ 2 ≠ 1) (hab : a ≠ b) (hs : s = a ∧ s' = b⁻¹ ∨ s = b⁻¹ ∧ s' = a) (hw : a * s ≠ 1)
    (he : Even (orderOf (a * s))) (hF : Diff (Subgroup.zpowers (a * b * a)) a s' (a * s))
    (hn : 12 * orderOf (a * s) ≤ orderOf (a * b * a))
    (hv : Even (Subgroup.zpowers (a * b * a)).index) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have hm := Subgroup.mem_zpowers (a * b * a)
  have hm' := Subgroup.inv_mem _ hm
  have h1 : a * b ≠ 1 := fun h1 => k2 (a * b * a)⁻¹ hm' (by
    rw [h1, one_mul, mul_inv_cancel, one_mul]; rwa [h1, one_mul] at hm)
  have ha : a ^ 2 ≠ 1 := fun h2 => k2 1 (Subgroup.one_mem _) (by
    rw [mul_one, ← pow_two, h2]; exact Subgroup.one_mem _)
  obtain ⟨e1, e2, e3, e4⟩ := start3 h h1 (fun h2 => hb (by rw [h2, one_pow]))
    (fun h2 => ha (by rw [h2, one_pow]))
  obtain ⟨n1, n2, n3, n4⟩ := nb3 h ha hb hab h1
  have H := psH e1 e2 e3 e4 (gen3 hgen) (fun d hd hd' => by
      rw [Subgroup.zpowers_inv] at hd hd'
      refine k1 d hd ?_
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) hd') hm
      rwa [show (a * b * a)⁻¹ * ((a * b)⁻¹⁻¹ * d * (a * b)⁻¹) * (a * b * a) = a⁻¹ * d * a by group]
        at this)
    (fun d hd hd' => by
      rw [Subgroup.zpowers_inv] at hd hd'
      refine k2 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) hd) ?_
      have := Subgroup.mul_mem _ hd' hm
      rwa [show (a * b)⁻¹ * d * (a * b)⁻¹ * (a * b * a) = a * ((a * b * a)⁻¹ * d) * a by group]
        at this)
  rw [orderOf_inv] at H
  have Y := symmH e1 e2 e3 e4 (Subgroup.zpowers (a * b * a)⁻¹) (orderOf (a * b * a))
  have h5 : 0 < orderOf (a * s) := orderOf_pos _
  have h8 := card_CU₁ a (a * s)
  have hv' : Even (Fintype.card (G ⧸ Subgroup.zpowers (a * b * a)⁻¹)) := by
    rw [← Nat.card_eq_fintype_card, Subgroup.zpowers_inv]; exact hv
  have hF' : Diff (Subgroup.zpowers (a * b * a)⁻¹) a s' (a * s) := by rwa [Subgroup.zpowers_inv]
  have hm2 : (a * b * a)⁻¹ ∈ Subgroup.zpowers (a * b * a)⁻¹ := Subgroup.mem_zpowers _
  have n5 := fun x : G × Bool =>
    n4 x _ ((fl_eq _ _).2 (Or.inr rfl)) (Bool.not_not _).symm
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- along the powers of `a`
    have K := chainU (Z := hexesH e1 e2 e3 e4) (R := Subgroup.zpowers (s * b * s)⁻¹) hw
      (fun z _ => (step_chain h z).1)
      (fun z _ => by rw [← mul_assoc]; exact (step_chain h (z * s)).1)
      (fun z _ => by
        change (z * (s * b⁻¹))⁻¹ * (z * s * (s * b)⁻¹⁻¹) ∈ _
        rw [show (z * (s * b⁻¹))⁻¹ * (z * s * (s * b)⁻¹⁻¹) = b * (s * b) by group]
        have h9 : b * (s * b) = (s * b * s)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one]
          have h10 : (b * s) ^ 3 = s⁻¹ * (s * b) ^ 3 * s := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left]
          rw [h, mul_one, inv_mul_cancel] at h10
          rw [← h10]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [h9]; exact hm2) hF'
    obtain ⟨p, hp⟩ := H.cycle_chain Y K hv' (by rwa [h8]) (by rwa [h8]) (by rwa [h8])
      fl_eq fl_surj _ n1 n2 n3 n5 v
    exact ⟨p, by convert hp⟩
  · -- along the powers of `ab⁻¹`
    let Z := hexesH e1 e2 e3 e4
    let T : G × Bool → Prop := Ac Z (CU₁ s' (s' * b⁻¹))
    have hα : ∀ x, T (Z.α x) ↔ T x := fun x =>
      ⟨fun ⟨y, hy, hx⟩ => ⟨y, hy, by have := hexα hx; rwa [Z.αα] at this⟩,
        fun ⟨y, hy, hx⟩ => ⟨y, hy, hexα hx⟩⟩
    have hβ : ∀ x, T (Z.β x) ↔ T x := fun x =>
      ⟨fun ⟨y, hy, hx⟩ => ⟨y, hy, by have := hexβ hx; rwa [Z.ββ] at this⟩,
        fun ⟨y, hy, hx⟩ => ⟨y, hy, hexβ hx⟩⟩
    have hwm := Subgroup.mem_zpowers (s' * b⁻¹)
    have hT1 : ∀ z ∈ Subgroup.zpowers (s' * b⁻¹), T (z * s', false) := fun z hz =>
      ⟨_, mk₁ hz, hex_self _⟩
    -- the chain enters no hexagon in both ways
    have hT0 : ∀ z ∈ Subgroup.zpowers (s' * b⁻¹), ¬ T (z, false) := by
      rintro z hz ⟨y, hy, hzy⟩
      obtain ⟨z', hz', rfl⟩ := rep₁ hy
      have hzw := Subgroup.mul_mem _ hz' hwm
      have q1 : ∀ x : G, ((Z.β (x, false)).1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) =
          ((x * s' : G) : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) := fun x => by
        rw [← H.pτ (Z.β (x, false))]
        exact congrArg (fun x : G × Bool => (x.1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹))
          (step_chain h x).1
      have q2 : ∀ x : G, ((Z.α (x, false)).1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) =
          ((x * b⁻¹ : G) : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) := fun x => by
        rw [← H.pτ (Z.α (x, false))]
        exact congrArg (fun x : G × Bool => (x.1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹))
          (step_chain h x).2
      have dd : ∀ x ∈ Subgroup.zpowers (s' * b⁻¹), ∀ x' ∈ Subgroup.zpowers (s' * b⁻¹), ∀ i j : Fin 3,
          ∀ y y', y = x * ![1, s', s' * s'] i → y' = x' * ![1, s', s' * s'] j →
          (y : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) = y' → x = x' ∧ i = j := by
        rintro x hx x' hx' i j y y' rfl rfl h
        exact hF' x hx x' hx' i j (QuotientGroup.eq.1 h)
      have ht := H.tri_hex hzy
      have m1 : ((z : G) : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) ∈
          tri Z (fun x => (x.1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹)) (z' * s', false) := by
        rw [← ht]; simp [tri]
      have m2 : ((Z.β (z, false)).1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹) ∈
          tri Z (fun x => (x.1 : G ⧸ Subgroup.zpowers (s' * b * s')⁻¹)) (z' * s', false) := by
        rw [← ht]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simp only [tri, mem_insert, mem_singleton] at m1 m2
      rw [q1, q2] at m1
      rw [q1, q1, q2] at m2
      have e0 : ∀ x : G, x = x * ![1, s', s' * s'] 0 := fun x => (mul_one x).symm
      have e1 : ∀ x : G, x * s' = x * ![1, s', s' * s'] 1 := fun x => rfl
      have e2 : ∀ x : G, x * s' * s' = x * ![1, s', s' * s'] 2 := fun x => mul_assoc _ _ _
      have e3 : z' * s' * b⁻¹ = z' * (s' * b⁻¹) * ![1, s', s' * s'] 0 := by rw [← e0, mul_assoc]
      have m3 : z = z' * (s' * b⁻¹) := by
        rcases m1 with m1 | m1 | m1
        · exact absurd (dd z hz z' hz' 0 1 _ _ (e0 _) (e1 _) m1).2 (by decide)
        · exact (dd z hz _ hzw 0 0 _ _ (e0 _) e3 m1).1
        · exact absurd (dd z hz z' hz' 0 2 _ _ (e0 _) (e2 _) m1).2 (by decide)
      rcases m2 with m2 | m2 | m2
      · have m4 := (dd z hz z' hz' 1 1 _ _ (e1 _) (e1 _) m2).1
        rw [m3, mul_eq_left] at m4
        exact hw m4
      · exact absurd (dd z hz _ hzw 1 0 _ _ (e1 _) e3 m2).2 (by decide)
      · exact absurd (dd z hz z' hz' 1 2 _ _ (e1 _) (e2 _) m2).2 (by decide)
    have K := chainU (Z := Z.swap T hα hβ) (R := Subgroup.zpowers (s' * b * s')⁻¹) hw
      (fun z hz => by
        rw [swap_β, ite_eq_right (hT0 z hz)]; exact (step_chain h z).1)
      (fun z hz => by
        rw [swap_β, ite_eq_left (hT1 z hz), ← mul_assoc]; exact (step_chain h (z * s')).2)
      (fun z hz => by
        rw [swap_α, ite_eq_left (hT1 z hz)]
        change (z * (s' * s'))⁻¹ * (z * s' * (s' * b)⁻¹) ∈ _
        rwa [show (z * (s' * s'))⁻¹ * (z * s' * (s' * b)⁻¹) = (s' * b * s')⁻¹ by group]) hF'
    obtain ⟨p, hp⟩ := H.cycle_chain_swap Y K hv' (by rwa [h8]) (by rwa [h8]) (by rwa [h8])
      fl_eq fl_surj _ n1 n2 n3 n5 v
    exact ⟨p, by convert hp⟩

/-! ### Exchanging `a` and `b` -/

/-- `b` in terms of `a` and `r = aba`. -/
lemma b_eq (h : (a * b) ^ 3 = 1) : b = (a * b * a)⁻¹ * a * (a * b * a)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq]
  have := rbr h
  simpa only [mul_assoc] using this

lemma conj_eq {r a b : G} (h : b = r⁻¹ * a * r⁻¹) (d : G) :
    b⁻¹ * d * b = r * (a⁻¹ * (r * d * r⁻¹) * a) * r⁻¹ ∧
      b * d * b = r⁻¹ * (a * (r⁻¹ * d * r⁻¹) * a) * r⁻¹ := by
  subst h; constructor <;> group

/-- The conditions on the points do not change if `a` and `b` are exchanged. -/
lemma swap_conditions (h : (a * b) ^ 3 = 1)
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a)) :
    (b * a) ^ 3 = 1 ∧ b * a * b = (a * b * a)⁻¹ ∧
    (∀ d ∈ Subgroup.zpowers (b * a * b), b⁻¹ * d * b ∈ Subgroup.zpowers (b * a * b) → d = 1) ∧
    ∀ d ∈ Subgroup.zpowers (b * a * b), b * d * b ∉ Subgroup.zpowers (b * a * b) := by
  have e1 : (b * a) ^ 3 = 1 := by
    have : (b * a) ^ 3 = a⁻¹ * (a * b) ^ 3 * a := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, inv_mul_cancel_left]
    rw [this, h, mul_one, inv_mul_cancel]
  have e2 : b * a * b = (a * b * a)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← e1]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hm := Subgroup.mem_zpowers (a * b * a)
  have hm' := Subgroup.inv_mem _ hm
  refine ⟨e1, e2, fun d hd hd' => ?_, fun d hd hd' => ?_⟩
  · rw [e2, Subgroup.zpowers_inv] at hd hd'
    rw [(conj_eq (b_eq h) d).1] at hd'
    have h3 := k1 _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hm hd) hm') (by
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hm' hd') hm
      generalize a * b * a = r at this ⊢
      rwa [show r⁻¹ * (r * (a⁻¹ * (r * d * r⁻¹) * a) * r⁻¹) * r = a⁻¹ * (r * d * r⁻¹) * a by group]
        at this)
    rw [mul_inv_eq_one, mul_eq_left] at h3
    exact h3
  · rw [e2, Subgroup.zpowers_inv] at hd hd'
    rw [(conj_eq (b_eq h) d).2] at hd'
    refine k2 _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hm' hd) hm') ?_
    have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hm hd') hm
    generalize a * b * a = r at this ⊢
    rwa [show r * (r⁻¹ * (a * (r⁻¹ * d * r⁻¹) * a) * r⁻¹) * r = a * (r⁻¹ * d * r⁻¹) * a by group]
      at this

/-- Simple consequences of the conditions on the points. -/
lemma easy (h : (a * b) ^ 3 = 1)
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a))
    (hr : a * b * a ≠ 1) :
    a ^ 2 ∉ Subgroup.zpowers (a * b * a) ∧ b ^ 2 ≠ 1 ∧ a ∉ Subgroup.zpowers (a * b * a) ∧
      b ∉ Subgroup.zpowers (a * b * a) ∧ b * a ∉ Subgroup.zpowers (a * b * a) ∧
      a * b⁻¹ ∉ Subgroup.zpowers (a * b * a) := by
  have hm := Subgroup.mem_zpowers (a * b * a)
  have hm' := Subgroup.inv_mem _ hm
  have hb := b_eq h
  have h1 : a ^ 2 ∉ Subgroup.zpowers (a * b * a) := fun h2 =>
    k2 1 (Subgroup.one_mem _) (by rwa [mul_one, ← pow_two])
  have h3 : a ∉ Subgroup.zpowers (a * b * a) := fun h3 => h1 (Subgroup.pow_mem _ h3 2)
  have h4 : b ∉ Subgroup.zpowers (a * b * a) := fun h4 => h3 (by
    have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hm h4) hm
    generalize a * b * a = r at hb this ⊢
    rw [hb] at this
    rwa [show r * (r⁻¹ * a * r⁻¹) * r = a by group] at this)
  refine ⟨h1, fun h2 => ?_, h3, h4, fun h5 => h3 ?_, fun h5 => ?_⟩
  · refine k2 _ (Subgroup.mul_mem _ hm' hm') ?_
    have hrb := rbr h
    generalize a * b * a = r at hrb hm ⊢
    have h3 : a * (r⁻¹ * r⁻¹) * a = r * (b * b) * r := by rw [← hrb]; group
    rw [h3, ← pow_two b, h2, mul_one]
    exact Subgroup.mul_mem _ hm hm
  · have := Subgroup.mul_mem _ hm (Subgroup.inv_mem _ h5)
    rwa [show a * b * a * (b * a)⁻¹ = a by group] at this
  · have h6 : a * (a * b * a) * a⁻¹ ∈ Subgroup.zpowers (a * b * a) := by
      have := Subgroup.mul_mem _ h5 hm'
      generalize a * b * a = r at hb this ⊢
      rw [hb] at this
      rwa [show a * (r⁻¹ * a * r⁻¹)⁻¹ * r⁻¹ = a * r * a⁻¹ by group] at this
    have h7 := k1 _ h6 (by
      rwa [show a⁻¹ * (a * (a * b * a) * a⁻¹) * a = a * b * a by group])
    exact hr (by rwa [mul_inv_eq_one, mul_eq_left] at h7)

/-! ### An involution -/

/-- If `as` is an involution and the order of `aba` is odd, the cosets of the chain are different. -/
lemma diff_two (h : (a * b) ^ 3 = 1)
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a))
    (hr : a * b * a ≠ 1) (hs : s = a ∧ s' = b⁻¹ ∨ s = b⁻¹ ∧ s' = a) (hw : a * s ≠ 1)
    (hw2 : (a * s) ^ 2 = 1) (hn : Odd (orderOf (a * b * a))) :
    Diff (Subgroup.zpowers (a * b * a)) a s' (a * s) := by
  obtain ⟨c1, -, c3, c4, c5, c6⟩ := easy h k1 k2 hr
  have hm := Subgroup.mem_zpowers (a * b * a)
  have hwi : (a * s)⁻¹ = a * s := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hw2)
  have hsa : a * s * a = s⁻¹ := by
    rw [← hwi, mul_inv_rev, inv_mul_cancel_right]
  have hx : ∀ {x : G}, x ∉ Subgroup.zpowers (a * b * a) → x⁻¹ ∉ Subgroup.zpowers (a * b * a) :=
    fun {x} h h' => h (by simpa using h')
  -- no conjugate of the involution is in `R`
  have o2 : ∀ x : G, x⁻¹ * (a * s) * x ∉ Subgroup.zpowers (a * b * a) := fun x h3 => by
    have h4 : (x⁻¹ * (a * s) * x) ^ 2 = 1 := by
      rw [show (x⁻¹ * (a * s) * x) ^ 2 = x⁻¹ * (a * s) ^ 2 * x by rw [pow_two, pow_two]; group, hw2]
      group
    have h5 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_mem_zpowers h3)
    rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_left.2 hn), Nat.dvd_one, orderOf_eq_one_iff] at h5
    refine hw ?_
    calc a * s = x * (x⁻¹ * (a * s) * x) * x⁻¹ := by group
      _ = 1 := by rw [h5]; group
  have a02 : a * s' ∉ Subgroup.zpowers (a * b * a) := by
    rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [c6, by rwa [← pow_two]]
  have a12 : s' ∉ Subgroup.zpowers (a * b * a) := by
    rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hx c4, c3]
  have b01 : a * s * a ∉ Subgroup.zpowers (a * b * a) := by
    rw [hsa]
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hx c3, by rwa [inv_inv]]
  have b02 : a * s * (a * s') ∉ Subgroup.zpowers (a * b * a) := by
    rw [← mul_assoc, hsa]
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← mul_inv_rev]; exact hx c5
    · rwa [inv_inv]
  have b12 : a⁻¹ * (a * s) * (a * s') ∉ Subgroup.zpowers (a * b * a) := by
    rw [inv_mul_cancel_left]
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h3
      refine hr (k1 _ hm ?_)
      have h4 := Subgroup.inv_mem _ h3
      have h5 : (s * (s * b⁻¹))⁻¹ = s⁻¹ * (s * b * s) * s := by
        rw [show (s * (s * b⁻¹))⁻¹ = b * (s * s)⁻¹ by group, hwi]; group
      rwa [h5] at h4
    · intro h3
      have h4 := Subgroup.mul_mem _ h3 (Subgroup.inv_mem _ hm)
      have h5 : b⁻¹ * (s' * s') * (s' * b * s')⁻¹ = (s' ^ 2)⁻¹ := by
        have h6 : b⁻¹ * s' = s'⁻¹ * b := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← eq_mul_inv_iff_mul_eq, ← hwi]; group
        rw [← mul_assoc, h6, pow_two]; group
      rw [h5] at h4
      exact hx c1 h4
  have f3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have key1 : ∀ i j : Fin 3, (![1, a, a * s'] i)⁻¹ * ![1, a, a * s'] j ∈ Subgroup.zpowers (a * b * a) →
      i = j := by
    intro i j h3
    rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl
    · rfl
    · exact absurd (by simpa using h3) c3
    · exact absurd (by simpa using h3) a02
    · exact absurd (by simpa using h3) c3
    · rfl
    · exact absurd (by simpa using h3) a12
    · exact absurd h3 (by
        change (a * s')⁻¹ * 1 ∉ _; rw [mul_one]; exact hx a02)
    · exact absurd h3 (by
        change (a * s')⁻¹ * a ∉ _; rw [show (a * s')⁻¹ * a = s'⁻¹ by group]; exact hx a12)
    · rfl
  have key2 : ∀ i j : Fin 3,
      (![1, a, a * s'] i)⁻¹ * (a * s) * ![1, a, a * s'] j ∉ Subgroup.zpowers (a * b * a) := by
    intro i j
    have hi : ∀ x y : G, x⁻¹ * (a * s) * y ∉ Subgroup.zpowers (a * b * a) →
        y⁻¹ * (a * s) * x ∉ Subgroup.zpowers (a * b * a) := fun x y h3 => by
      have := hx h3
      rwa [mul_inv_rev, mul_inv_rev, inv_inv, hwi, ← mul_assoc] at this
    have b01' : (1 : G)⁻¹ * (a * s) * a ∉ Subgroup.zpowers (a * b * a) := by
      rwa [inv_one, one_mul]
    have b02' : (1 : G)⁻¹ * (a * s) * (a * s') ∉ Subgroup.zpowers (a * b * a) := by
      rwa [inv_one, one_mul]
    rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl
    exacts [o2 _, b01', b02', hi _ _ b01', o2 _, b12, hi _ _ b02', hi _ _ b12, o2 _]
  intro z hz z' hz' i j h3
  have h4 : z⁻¹ * z' = 1 ∨ z⁻¹ * z' = a * s := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mul_mem _ (Subgroup.inv_mem _ hz) hz')
    obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' k
    · left; rw [← hk, zpow_mul, zpow_ofNat, hw2, one_zpow]
    · right; rw [← hk, zpow_add, zpow_mul, zpow_ofNat, hw2, one_zpow, one_mul, zpow_one]
  have h5 : (z * ![1, a, a * s'] i)⁻¹ * (z' * ![1, a, a * s'] j) =
      (![1, a, a * s'] i)⁻¹ * (z⁻¹ * z') * ![1, a, a * s'] j := by group
  rw [h5] at h3
  rcases h4 with h4 | h4 <;> rw [h4] at h3
  · rw [mul_one] at h3
    exact ⟨inv_mul_eq_one.1 h4, key1 i j h3⟩
  · exact absurd h3 (key2 i j)

/-! ### The theorem -/

/-- Theorem 11 (a), if `as` is an involution. -/
lemma two_aux [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1)
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a))
    (hs : s = a ∧ s' = b⁻¹ ∨ s = b⁻¹ ∧ s' = a) (hw2 : (a * s) ^ 2 = 1)
    (hn : 24 ≤ orderOf (a * b * a)) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  by_cases he : Even (orderOf (a * b * a))
  · exact cycle_aux a b hgen h k1 k2 (by omega) he v
  have hr : a * b * a ≠ 1 := fun h2 => by rw [h2, orderOf_one] at hn; omega
  obtain ⟨c1, hb, -, -, -, c6⟩ := easy h k1 k2 hr
  have ha : a ^ 2 ≠ 1 := fun h2 => c1 (by rw [h2]; exact Subgroup.one_mem _)
  have hab : a ≠ b := fun h2 => c6 (by rw [h2, mul_inv_cancel]; exact Subgroup.one_mem _)
  by_cases hv : Odd (Subgroup.zpowers (a * b * a)).index
  · exact hamilton_cycle_product_three_odd a b hgen h ha hb hv v
  have hw : a * s ≠ 1 := by
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rwa [← pow_two]
    · exact fun h2 => hab (mul_inv_eq_one.1 h2)
  have h2 : orderOf (a * s) = 2 := orderOf_eq_prime hw2 hw
  exact chain_aux a b hgen h k1 k2 hb hab hs hw (by rw [h2]; exact even_two)
    (diff_two h k1 k2 hr hs hw hw2 (Nat.not_even_iff_odd.1 he)) (by omega)
    (Nat.not_odd_iff_even.1 hv) v

/-- **Theorem 11 (a)** of `STRAIGHT.md`. A finite group is generated by `a` and `b`, with `(ab)^3 = 1`.
Suppose that one of `a^2`, `b^2`, `ab⁻¹` is an involution. Let `R = ⟨aba⟩`. Suppose that `R` contains
no normal subgroup of `G` but `1`, and that the coset `aR` contains no involution. If the order of
`aba` is at least 24, even or odd, the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_product_three_involution [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1)
    (h2 : (a ^ 2) ^ 2 = 1 ∨ (b ^ 2) ^ 2 = 1 ∨ (a * b⁻¹) ^ 2 = 1)
    (hN : ∀ N : Subgroup G, N.Normal → N ≤ Subgroup.zpowers (a * b * a) → N = ⊥)
    (hI : ∀ d ∈ Subgroup.zpowers (a * b * a), (a * d) ^ 2 ≠ 1)
    (hn : 24 ≤ orderOf (a * b * a)) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have k1 := k1_of_normal hgen hN
  have k2 := k2_of_coset k1 hI
  rcases h2 with h2 | h2 | h2
  · exact two_aux a b hgen h k1 k2 (Or.inl ⟨rfl, rfl⟩) (by rwa [← pow_two a]) hn v
  · obtain ⟨e1, e2, k1', k2'⟩ := swap_conditions h k1 k2
    have := two_aux b a (by rwa [Set.pair_comm]) e1 k1' k2' (Or.inl ⟨rfl, rfl⟩) (by rwa [← pow_two b])
      (by rwa [e2, orderOf_inv]) v
    rwa [Set.pair_comm] at this
  · exact two_aux a b hgen h k1 k2 (Or.inr ⟨rfl, rfl⟩) h2 hn v

/-- **Theorem 11 (b)** of `STRAIGHT.md`. A finite group is generated by `a` and `b`, with `(ab)^3 = 1`.
Let `R = ⟨aba⟩`. Suppose that `R` contains no normal subgroup of `G` but `1`, and that the coset `aR`
contains no involution. Let `s` be one of `a`, `b⁻¹`, and `s'` the other one. Suppose that `as` has
even order, that the order of `aba` is at least 12 times as large, and that the cosets `zR`, `zaR`,
`zas'R` are different, for all `z` in `⟨as⟩`. Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_product_three_chain [Fintype G] [DecidableEq G] (a b s s' : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1)
    (hN : ∀ N : Subgroup G, N.Normal → N ≤ Subgroup.zpowers (a * b * a) → N = ⊥)
    (hI : ∀ d ∈ Subgroup.zpowers (a * b * a), (a * d) ^ 2 ≠ 1)
    (hs : s = a ∧ s' = b⁻¹ ∨ s = b⁻¹ ∧ s' = a) (he : Even (orderOf (a * s)))
    (hn : 12 * orderOf (a * s) ≤ orderOf (a * b * a))
    (hF : Function.Injective fun x : Subgroup.zpowers (a * s) × Fin 3 =>
      ((x.1.1 * ![1, a, a * s'] x.2 : G) : G ⧸ Subgroup.zpowers (a * b * a))) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have k1 := k1_of_normal hgen hN
  have k2 := k2_of_coset k1 hI
  have h0 : 0 < orderOf (a * s) := orderOf_pos _
  have hw : a * s ≠ 1 := fun h2 => by rw [h2, orderOf_one] at he; exact absurd he (by decide)
  obtain ⟨k, hk⟩ := he
  by_cases he' : Even (orderOf (a * b * a))
  · exact cycle_aux a b hgen h k1 k2 (by omega) he' v
  have hr : a * b * a ≠ 1 := fun h2 => by rw [h2, orderOf_one] at hn; omega
  obtain ⟨c1, hb, -, -, -, c6⟩ := easy h k1 k2 hr
  have ha : a ^ 2 ≠ 1 := fun h2 => c1 (by rw [h2]; exact Subgroup.one_mem _)
  have hab : a ≠ b := fun h2 => c6 (by rw [h2, mul_inv_cancel]; exact Subgroup.one_mem _)
  by_cases hv : Odd (Subgroup.zpowers (a * b * a)).index
  · exact hamilton_cycle_product_three_odd a b hgen h ha hb hv v
  refine chain_aux a b hgen h k1 k2 hb hab hs hw ⟨k, hk⟩ (fun z hz z' hz' i j h3 => ?_) hn
    (Nat.not_odd_iff_even.1 hv) v
  have := @hF (⟨z, hz⟩, i) (⟨z', hz'⟩, j) (QuotientGroup.eq.2 h3)
  exact ⟨congrArg Subtype.val (Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩

end Straight
