import OrderSix.Table
import OrderSix.Data.T_672a
import OrderSix.Data.R_672a

/-! A group with 672 elements (`lovasz/order6/ORDER6.md`, section 6.3): its Hamilton cycle. -/

set_option maxRecDepth 100000

namespace OrderSix

theorem run_R_672a : run2 8 7 (reps_672a.map fun w => (jw 3 11 12, w)) cR_672a = true := by
  decide +kernel
theorem run_T_672a : tcheck (base 8 7 ++ [jw 3 11 12]) cT_672a tab_672a = true := by
  decide +kernel
theorem inv_672a : tab_672a.inv = true := by
  decide +kernel
theorem conj_672a_ok : tab_672a.conj reps_672a 0 conj_672a = true := by
  decide +kernel
theorem ham_672a_ok : tab_672a.ham (dec 672 ham_672a) 0 0 = true ∧ (dec 672 ham_672a).length = 672 := by
  decide +kernel

/-- If the relation holds, there is a Hamilton cycle. -/
theorem Ok.cycle_672a {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (O : Ok a b c 8 7)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h : ev a b c (jw 3 11 12) = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨V, H⟩ := tcheck_spec O.I.a2 O.I.b2 O.I.c2 (R := OrderSix.base 8 7 ++ [jw 3 11 12]) (fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact O.base hw
    · rw [List.mem_singleton.1 hw]; exact h) run_T_672a
  refine H.cycle O.I hgen inv_672a conj_672a_ok (by decide) (fun R hR h1 => ?_) (dec_lt _ _)
    ham_672a_ok.2 (by decide) ham_672a_ok.1
  exact O.run2 run_R_672a (List.mem_map_of_mem hR) h h1

end OrderSix
