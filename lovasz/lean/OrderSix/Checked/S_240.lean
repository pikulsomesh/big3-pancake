import OrderSix.Table
import OrderSix.Data.T_240
import OrderSix.Data.R_240

/-! A group with 240 elements (`lovasz/order6/ORDER6.md`, section 6.3): its Hamilton cycle. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_R_240 : run2 6 5 (reps_240.map fun w => (jw 2 5 6, w)) cR_240 = true := by
  decide +kernel
theorem run_T_240 : tcheck (base 6 5 ++ [jw 2 5 6]) cT_240 tab_240 = true := by
  decide +kernel
theorem inv_240 : tab_240.inv = true := by
  decide +kernel
theorem conj_240_ok : tab_240.conj reps_240 0 conj_240 = true := by
  decide +kernel
theorem ham_240_ok : tab_240.ham (dec 240 ham_240) 0 0 = true ∧ (dec 240 ham_240).length = 240 := by
  decide +kernel

/-- If the relation holds, there is a Hamilton cycle. -/
theorem Ok.cycle_240 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (O : Ok a b c 6 5)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h : ev a b c (jw 2 5 6) = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨V, H⟩ := tcheck_spec O.I.a2 O.I.b2 O.I.c2 (R := OrderSix.base 6 5 ++ [jw 2 5 6]) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact O.base hw
    · rw [List.mem_singleton.1 hw]; exact h) run_T_240
  refine H.cycle O.I hgen inv_240 conj_240_ok (by decide) (fun R hR h1 => ?_) (dec_lt _ _)
    ham_240_ok.2 (by decide) ham_240_ok.1
  exact O.run2 run_R_240 (List.mem_map_of_mem hR) h h1

end OrderSix
