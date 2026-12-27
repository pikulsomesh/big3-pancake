import OrderSix.Even
import OrderSix.Loop
import OrderSix.Six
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
    · rw [hset]; exact cycle_6 hgen' X' O' (by norm_num)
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
