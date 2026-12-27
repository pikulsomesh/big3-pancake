import OrderSix.Even
import OrderSix.Loop
import OrderSix.Checked.J3_6_7
import OrderSix.Checked.OV_5_6
import OrderSix.Checked.OV_5_8
import OrderSix.Checked.OV_7_6
import OrderSix.Checked.OV_7_8
import OrderSix.Checked.SHORT

/-! The pairs with `|ac|` odd (`lovasz/order6/ORDER6.md`, section 7): exchange `a` and `b`, or use the list
OV when `⟨a, c⟩ ∩ b⟨a, c⟩b ≠ 1`. -/

namespace OrderSix

universe u

open HardCase PathTheorem
open TheoremD (Invs)

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ} {χ : G →* ℤˣ}

lemma ev_ew_swap (x : ℕ) : ev a b c (ew x) = ev b a c (dw x) := by rw [ev_ew, ev_dw]

lemma swap_invs (I : Invs a b c) : Invs b a c :=
  ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩

/-- Either `a` and `b` can be exchanged, or a relation of the list OV holds. -/
lemma Ok.exchange (O : Ok a b c l m) (X : Odd3 χ a b c) (hl : 0 < l) {surv : List (List ℕ)} {cs : List Cert}
    (h : OrderSix.run l m surv (listO l) cs = true) : Ok b a c m l ∨ ∃ w ∈ surv, ev a b c w = 1 := by
  by_cases hf : ∀ x ∈ Subgroup.closure {a, c}, b * x * b ∈ Subgroup.closure {a, c} → x = 1
  · left
    refine ⟨swap_invs O.I, ?_, O.hm, O.hl, hf⟩
    have : (b * a) ^ 3 = ((a * b) ^ 3)⁻¹ := by
      rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left O.I.a2, inv_eq_of_mul_eq_one_left O.I.b2]
    rw [this, O.h3, inv_one]
  · right
    push Not at hf
    obtain ⟨x, hx, hy, h1⟩ := hf
    obtain ⟨i, hi, rfl⟩ := exists_dw (swap_invs O.I) (by rw [O.hl]; exact hl) hx
    obtain ⟨j, hj, h2⟩ := exists_dw (swap_invs O.I) (by rw [O.hl]; exact hl) (Subgroup.inv_mem _ hy)
    rw [O.hl] at hi hj
    have h0 : ev b a c (dw 0) = 1 := by simp [ev_dw]
    have X' : Odd3 χ b a c := ⟨X.xb, X.xa, X.xc⟩
    have hrel : ev a b c (ow i j) = 1 := by
      rw [ow, ev_cons, ev_append, ev_cons, ev_ew_swap, ev_ew_swap, h2]
      simp only [let1]
      group
    refine ⟨_, O.run h (mem_listO ?_ hi ?_ hj ?_) hrel, hrel⟩
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd h0 h1
      · exact h
    · rcases Nat.eq_zero_or_pos j with rfl | h
      · refine absurd ?_ h1
        rw [h0, eq_comm, inv_eq_one] at h2
        have e : ev b a c (dw i) = b⁻¹ * (b * ev b a c (dw i) * b) * b⁻¹ := by group
        rw [e, h2, mul_one, inv_eq_of_mul_eq_one_left O.I.b2, O.I.b2]
      · exact h
    · have := congrArg χ hrel
      rw [ow, ev_cons, ev_append, ev_cons, ev_ew_swap, ev_ew_swap] at this
      simp only [let1, map_mul, X.xb, X'.dw, map_one] at this
      apply neg_pow_even
      rw [pow_add]
      simpa using this

variable [Fintype G] [DecidableEq G] (hgen : Subgroup.closure {a, b, c} = ⊤) (X : Odd3 χ a b c)
include hgen X

/-- (6,7): this pair is needed for (7,6). -/
theorem cycle_6_7 (O : Ok a b c 6 7) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := O.I
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid_of_pow I O.h3, O.b_mem⟩, I.c2, rfl, hgen, O.a_notMem⟩
  have H2 : Free2 a b c (Subgroup.closure {b, c}) 7 :=
    { toPts := H, free := O.free, cardD := by rw [card_dihedral I, O.hm] }
  -- the point `(ac)³D` is not a neighbour
  have h3 : ∀ y ∈ Subgroup.closure {b, c},
      ((y * a : G) : G ⧸ Subgroup.closure {b, c}) ≠ ((a * c) ^ 3 : G) := by
    intro y hy h
    have h1 := QuotientGroup.eq.1 h
    refine O.relJ X (i := 3) (by norm_num) (fun x y hx hy hp he => by
      simpa using O.run run_J3_6_7 (mem_listJ3 hx hy hp) he) hy h1 ?_
    have h6 : (a * c) ^ 3 * (a * c) ^ 3 = 1 := by
      have := pow_orderOf_eq_one (a * c)
      rw [O.hl] at this
      rw [← pow_add]; exact this
    have : (a * c) ^ 3 * y * a * ((y * a)⁻¹ * (a * c) ^ 3) = (a * c) ^ 3 * (a * c) ^ 3 := by group
    rw [this, h6]
  have hJ : (FaceSmall.faceNbrs a c (Subgroup.closure {b, c})).ncard ≤ 4 := by
    classical
    have hsub : FaceSmall.faceNbrs a c (Subgroup.closure {b, c}) ⊆
        ((({1, 2, 4, 5} : Finset ℕ).image fun i => (((a * c) ^ i : G) : G ⧸ Subgroup.closure {b, c})) :
          Set (G ⧸ Subgroup.closure {b, c})) := by
      rintro p ⟨⟨y, hy, rfl⟩, e, he, h⟩
      -- `e` may be replaced by a power of `ac`
      obtain ⟨r, hr, hre⟩ : ∃ r ∈ Subgroup.zpowers (a * c),
          (e : G ⧸ Subgroup.closure {b, c}) = (r : G) := by
        have J := swap_invs I
        rcases ((dihedral J).2.2 e).1 he with h1 | h1
        · exact ⟨e, h1, rfl⟩
        · refine ⟨e * c, ?_, (QuotientGroup.mk_mul_of_mem _ O.c_mem).symm⟩
          rw [show e * c = e * a * (a * c) by rw [mul_assoc, ← mul_assoc a a, I.a2, one_mul]]
          exact Subgroup.mul_mem _ (by
            have := (dihedral J).2.1 _ h1
            rwa [← mul_assoc, I.a2, one_mul] at this) (Subgroup.mem_zpowers _)
      obtain ⟨i, hi, rfl⟩ : ∃ i < 6, (a * c) ^ i = r := by
        have hfin : IsOfFinOrder (a * c) := isOfFinOrder_of_finite _
        rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf] at hr
        obtain ⟨k, hk, h⟩ := Finset.mem_image.1 hr
        exact ⟨k, O.hl ▸ Finset.mem_range.1 hk, h⟩
      have hy' := h.symm.trans hre
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨i, ?_, hy'.symm⟩
      have i0 : i ≠ 0 := by
        rintro rfl
        have := QuotientGroup.eq.1 hy'
        rw [pow_zero, mul_one] at this
        exact O.a_notMem ((Subgroup.mul_mem_cancel_left _ hy).1 ((Subgroup.inv_mem_iff _).1 this))
      have i3 : i ≠ 3 := by rintro rfl; exact h3 y hy hy'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by decide)
  refine FaceSmall.hamilton_cycle_of_face a b c (orderOf_eq_prime (by rw [pow_two, I.a2]) I.a1)
      (orderOf_eq_prime (by rw [pow_two, I.b2]) I.b1) (orderOf_eq_prime (by rw [pow_two, I.c2]) I.c1)
      I.ab I.ac I.bc hgen O.h3 (by rw [O.hl]; decide) 14 _ (H2.deg_two_m) rfl (by rw [O.hl]; norm_num) ?_
      (inter_two I O.c_mem O.free).1
  rw [O.hl]
  refine Or.inr ⟨by norm_num, ?_⟩
  rcases Nat.lt_or_eq_of_le hJ with h | h
  · exact Or.inl (Nat.le_of_lt_succ h)
  · exact Or.inr ⟨h, by norm_num⟩

/-- The four pairs with `|ac|` odd. -/
theorem cycle_odd (O : Ok a b c l m)
    (h : (l, m) ∈ [(5, 6), (5, 8), (7, 6), (7, 8)]) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hset : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  have hgen' : Subgroup.closure {b, a, c} = ⊤ := hset ▸ hgen
  have X' : Odd3 χ b a c := ⟨X.xb, X.xa, X.xc⟩
  have pow3 : ev a b c [0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2] = (a * b * a * c) ^ 3 := by
    simp [pow_succ, mul_assoc]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases O.exchange X (by norm_num) run_OV_5_6 with O' | ⟨w, hw, -⟩
    · rw [hset]; exact cycle_6_5 hgen' X' O'
    · simp at hw
  · rcases O.exchange X (by norm_num) run_OV_5_8 with O' | ⟨w, hw, -⟩
    · rw [hset]; exact cycle_8_5 hgen' X' O'
    · simp at hw
  · rcases O.exchange X (by norm_num) run_OV_7_6 with O' | ⟨w, hw, h1⟩
    · rw [hset]; exact cycle_6_7 hgen' X' O'
    · rw [List.mem_singleton] at hw
      refine O.cycle_loop (by norm_num) hgen (pow3.symm.trans ?_)
      refine check_spec O.I.a2 O.I.b2 O.I.c2 (fun v hv => ?_) run_SHORT_6
      rcases List.mem_append.1 hv with hv | hv
      · exact O.base hv
      · rw [List.mem_singleton.1 hv, ← hw]; exact h1
  · rcases O.exchange X (by norm_num) run_OV_7_8 with O' | ⟨w, hw, h1⟩
    · rw [hset]; exact cycle_8_7 hgen' X' O'
    · rw [List.mem_singleton] at hw
      refine O.cycle_loop (by norm_num) hgen (pow3.symm.trans ?_)
      refine check_spec O.I.a2 O.I.b2 O.I.c2 (fun v hv => ?_) run_SHORT_8
      rcases List.mem_append.1 hv with hv | hv
      · exact O.base hv
      · rw [List.mem_singleton.1 hv, ← hw]; exact h1

end OrderSix
