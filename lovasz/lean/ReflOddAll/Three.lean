import ReflOddAll.Signs

/-! The prime 3 for a curve with `b`-turns: a part of the tree for which the next level exists, if there are
enough cycles. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open Reflection (Cyl cyl cyl_eq t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {ζ g₀ : G} {t : ℤ}
  {S T : Finset Q} {F : Cyl (π a) (π b) (π c) g i neg → ℚ}
  {κ : Cyl (π a) (π b) (π c) g i neg → Cyl (π a) (π b) (π c) g i neg}

/-- the number of points of a cycle of the curve in `Q` -/
noncomputable abbrev wtq (π : G →* Q) (a b c : G) (D : Subgroup G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (z : Cyl (π a) (π b) (π c) g i neg) : ℕ :=
  wt (π a) (π b) (π c) (D.map π) g i neg z

/-- the sign of a cycle -/
noncomputable def sgn (F : Cyl (π a) (π b) (π c) g i neg → ℚ) (z : Cyl (π a) (π b) (π c) g i neg) : ℤ :=
  if F z = F (cyq π a b c g i neg (g 0)) then 1 else -1

section
variable [Finite G] [Fintype Q] [Fintype (Cyl (π a) (π b) (π c) g i neg)]

/-- the number of points of a class -/
lemma npt_su (hκ : Lb (π a) (π b) (cyq π a b c g i neg) T κ) (x₀ : Q) : npt π a b c D g i neg T x₀ =
    su κ (wt (π a) (π b) (π c) (D.map π) g i neg) (κ (cyq π a b c g i neg x₀)) := by
  rw [npt, Nat.card_eq_fintype_card, Fintype.card_subtype, su,
    card_eq_sum_card_fiberwise (f := fun p => cyq π a b c g i neg (ne (π b) (π c) (D.map π) g i p))
      (t := univ.filter fun z => κ z = κ (cyq π a b c g i neg x₀)) fun p hp =>
        mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hκ _ _).2 (Setoid.symm' _ (mem_filter.1 (mem_coe.1 hp)).2)⟩)]
  refine sum_congr rfl fun z hz => ?_
  have hz := (mem_filter.1 hz).2
  rw [wt, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨(hκ _ _).1 (by rw [← hz, ← h]), h⟩⟩

variable (X : Cxt a b c D π χ χq g i neg ζ g₀ t S)
include X

/-- the number of points of the class of the curve, with signs -/
lemma npt_wg (hn : neg 0) (hκ : Lb (π a) (π b) (cyq π a b c g i neg) T κ) :
    (npt π a b c D g i neg T (g 0) : ℤ) - 2 * nng π a b c D g i neg T F (g 0) =
      wg κ (wt (π a) (π b) (π c) (D.map π) g i neg) (sgn F) (cyq π a b c g i neg (g 0)) := by
  let w : Q ⧸ D.map π → Q := fun p => ne (π b) (π c) (D.map π) g i p
  let o := cyq π a b c g i neg (g 0)
  let q : Q ⧸ D.map π → ℤ := fun p => if κ (cyq π a b c g i neg (w p)) = κ o then
    (if nv (π a) (π b) (π c) (D.map π) g i neg F (w p) then -1 else 1) else 0
  have hr : ∀ p, rl (π a) (π b) (cyq π a b c g i neg) T (g 0) (w p) ↔ κ (cyq π a b c g i neg (w p)) = κ o :=
    fun p => ⟨fun h => ((hκ _ _).2 h).symm, fun h => (hκ _ _).1 h.symm⟩
  have e1 : (npt π a b c D g i neg T (g 0) : ℤ) - 2 * nng π a b c D g i neg T F (g 0) = ∑ p, q p := by
    rw [npt, nng, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
      card_filter, card_filter]
    push_cast
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [q]
    change (if rl (π a) (π b) (cyq π a b c g i neg) T (g 0) (w p) then (1 : ℤ) else 0) -
      2 * (if rl (π a) (π b) (cyq π a b c g i neg) T (g 0) (w p) ∧
        nv (π a) (π b) (π c) (D.map π) g i neg F (w p) then 1 else 0) = _
    rw [hr]
    split_ifs <;> first | rfl | tauto
  rw [e1, wg, ← sum_fiberwise (s := univ) (g := fun p => cyq π a b c g i neg (w p))]
  refine sum_congr rfl fun z _ => ?_
  have cz : ((univ.filter fun p => cyq π a b c g i neg (w p) = z).card : ℤ) =
      wt (π a) (π b) (π c) (D.map π) g i neg z := by
    rw [wt, Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hz : z = o
  · rw [ite_eq_right fun h => h.2 hz]
    obtain ⟨c4, c2⟩ := card_onC (D := D) X.Iq X.Hq X.ya X.yb X.yc X.R hn
    have hnv : ∀ p, cyq π a b c g i neg (w p) = z → (nv (π a) (π b) (π c) (D.map π) g i neg F (w p) ↔
        ∀ k, p ≠ (g k : Q)) := fun p hp => by
      unfold nv uu
      rw [(ne_spec X.Hq X.Iq X.ya X.yb X.yc X.R p).2, show cyl (π a) (π b) (π c) g i neg (w p) =
        cyl (π a) (π b) (π c) g i neg (g 0) from hp.trans hz]
      by_cases h : ∀ k, p ≠ (g k : Q)
      · simp [h]
      · rw [ite_eq_right fun h' => h h'.2]; simp [h]
    have h4 : ∑ p ∈ univ.filter (fun p => cyq π a b c g i neg (w p) = z), q p =
        ∑ p ∈ univ.filter (fun p => cyq π a b c g i neg (w p) = z), ((1 : ℤ) - 2 * if ∀ k, p ≠ (g k : Q) then 1 else 0) := by
      refine sum_congr rfl fun p hp => ?_
      have hp := (mem_filter.1 hp).2
      simp only [q]
      rw [ite_eq_left (by rw [hp, hz])]
      by_cases h : ∀ k, p ≠ (g k : Q)
      · rw [ite_eq_left ((hnv p hp).2 h), ite_eq_left h]; norm_num
      · rw [ite_eq_right fun h' => h ((hnv p hp).1 h'), ite_eq_right h]; norm_num
    have hC : ∀ p, cyq π a b c g i neg (w p) = z ↔ OnC (π a) (π b) (π c) (D.map π) g i neg p := fun p => by
      rw [hz]; exact ne_onC X.Hq X.Iq X.ya X.yb X.yc X.R p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at c4 c2
    rw [h4, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, mul_one, filter_filter, filter_congr fun p _ => hC p,
      filter_congr fun p _ => and_congr_left' (hC p), c4, c2]
    norm_num
  · by_cases hk : κ z = κ o
    · rw [ite_eq_left ⟨hk, hz⟩, ← cz, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun p hp => ?_
      have hp := (mem_filter.1 hp).2
      simp only [q]
      rw [ite_eq_left (by rw [hp, hk])]
      have hp' : cyl (π a) (π b) (π c) g i neg (w p) = z := hp
      have u0 : uu (π a) (π b) (π c) (D.map π) g i neg (w p) = 0 := ite_eq_right fun h => hz (hp.symm.trans h.1)
      unfold nv sgn
      rw [hp', u0, add_zero]
      by_cases h : F z = F (cyq π a b c g i neg (g 0)) <;> simp [h]
    · rw [ite_eq_right fun h => hk h.1]
      refine sum_eq_zero fun p hp => ?_
      have hp := (mem_filter.1 hp).2
      simp only [q]
      rw [ite_eq_right (by rw [hp]; exact hk)]

/-- **A part of the tree for the prime 3.** -/
theorem exists_part3 (hn : neg 0)
    (hw : ∀ z, z ≠ cyq π a b c g i neg (g 0) → 1 ≤ wtq π a b c D g i neg z ∧ wtq π a b c D g i neg z ≤ 3)
    (hb : 2 * Nat.card (Q ⧸ D.map π) < 3 * Nat.card (Cyl (π a) (π b) (π c) g i neg) + 5) :
    ∃ T ⊆ S, ∃ F, Fs (π a) (π b) (π c) (D.map π) g i neg T F ∧
      (∀ x₀, ¬ rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0) → ¬ 3 ∣ npt π a b c D g i neg T x₀) ∧
      ¬ (3 : ℤ) ∣ t - (npt π a b c D g i neg T (g 0) - 2 * nng π a b c D g i neg T F (g 0)) := by
  have : Nonempty (Cyl (π a) (π b) (π c) g i neg) := ⟨cyq π a b c g i neg (g 0)⟩
  set u := uu (π a) (π b) (π c) (D.map π) g i neg with hu
  have hS := X.s3
  rw [Nat.card_eq_fintype_card] at hS
  obtain ⟨F, hF⟩ := X.s2.free hS (fun e => u e - u (e * π a)) (fun e => u e - u (e * π b * π a))
  have hFs : Fs (π a) (π b) (π c) (D.map π) g i neg S F := by
    rintro e he y (rfl | rfl | rfl)
    · rfl
    · have := (hF e he).1
      change F (cyq π a b c g i neg (e * π a)) + u (e * π a) = F (cyq π a b c g i neg e) + u e
      linarith
    · have := (hF e he).2
      change F (cyq π a b c g i neg (e * π b * π a)) + u (e * π b * π a) = F (cyq π a b c g i neg e) + u e
      linarith
  set w := wtq π a b c D g i neg with hwt
  set o := cyq π a b c g i neg (g 0) with ho
  have wo : w o = 4 := by
    rw [hwt, ho, wtq, wt, ← (card_onC (D := D) X.Iq X.Hq X.ya X.yb X.yc X.R hn).1]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun p => ne_onC X.Hq X.Iq X.ya X.yb X.yc X.R p)
  have hsum : ∑ z, w z = Nat.card (Q ⧸ D.map π) := by
    rw [← wt_sum X.Hq X.Iq X.ya X.yb X.yc X.R, finsum_eq_sum_of_fintype]
  have h0 : Lb (π a) (π b) (cyq π a b c g i neg) ∅ id := fun x y =>
    ⟨fun h => rl_v h, fun h => rl_le (s := Setoid.ker (cyq π a b c g i neg)) (fun _ _ h => h) (by simp) h⟩
  have hP : 0 < Ph id w o := by
    have e1 : ∀ l, su id w l = w l := fun l => by
      rw [su, show (univ.filter fun z => id z = l) = {l} by ext; simp, sum_singleton]
    have e2 : Ph id w o = ∑ l, ((3 : ℤ) - 2 * w l) - ∑ l, if l = o then (3 - 2 * 4 : ℤ) else 0 := by
      rw [Ph, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [e1, id]
      by_cases h : l = o
      · rw [ite_eq_left h, ite_eq_left h, h, wo]; norm_num
      · rw [ite_eq_right h, ite_eq_right h]
        have h1 := hw l h
        have h2 : w l = 1 ∨ w l = 2 ∨ w l = 3 := by omega
        rcases h2 with h2 | h2 | h2 <;> rw [h2] <;> rfl
    rw [e2, sum_sub_distrib, ← mul_sum, sum_ite_eq' univ o, sum_const, card_univ, nsmul_eq_mul, ← Nat.cast_sum, hsum,
      ← Nat.card_eq_fintype_card, ite_eq_left (mem_univ _)]
    push_cast; omega
  obtain ⟨T, κ, hT, hκ, k1, k2⟩ := grow3 (wt := w) (sg := sgn F) (t := t) (o := g 0) X.s2 hS (fun z => z.exists_rep)
    (fun z => by
      by_cases h : z = o
      · rw [h, wo]; omega
      · exact (hw z h).1)
    (fun z => by unfold sgn; split_ifs <;> simp) (fun e he y y' hy hy' h1 h2 => by
      have e1 := hFs e he y hy
      have e2 := hFs e he y' hy'
      have u0 : ∀ y, cyq π a b c g i neg y ≠ cyq π a b c g i neg (g 0) →
        uu (π a) (π b) (π c) (D.map π) g i neg y = 0 := fun y h => ite_eq_right fun h' => h h'.1
      rw [u0 y h1, add_zero] at e1
      rw [u0 y' h2, add_zero] at e2
      unfold sgn
      rw [show F (cyq π a b c g i neg y) = F (cyq π a b c g i neg y') from e1.trans e2.symm])
    _ ∅ id rfl (empty_subset _) h0 hP
  refine ⟨T, hT, F, fun e he => hFs e (hT he), fun x₀ h => ?_, ?_⟩
  · rw [npt_su hκ]
    exact k1 x₀ fun h' => h (Setoid.symm' _ h')
  · rw [npt_wg X hn hκ]; exact k2

end

end ReflOddAll
