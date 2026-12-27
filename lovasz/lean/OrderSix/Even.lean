import OrderSix.Cliques
import OrderSix.Checked.J_6_5
import OrderSix.Checked.J_8_5
import OrderSix.Checked.J_8_7
import OrderSix.Checked.J_10_7
import OrderSix.Checked.BL_6_5
import OrderSix.Checked.BL_8_5
import OrderSix.Checked.BL_8_7
import OrderSix.Checked.BL_10_7
import OrderSix.Checked.S_240
import OrderSix.Checked.S_672a
import OrderSix.Checked.S_672b

/-! The Hamilton cycle for `(|ac|, |bc|) = (6,5), (8,5), (8,7), (10,7)`
(`lovasz/order6/ORDER6.md`, section 7). -/

namespace OrderSix

universe u

open HardCase PathTheorem

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {l m k φ s : ℕ}

/-- Theorem B and the switching of the face. -/
theorem FaceG.cycle (H : FaceG a b c (Subgroup.closure {b, c}) m l) (h3 : (a * b) ^ 3 = 1)
    (N : Num a (Subgroup.closure {b, c}) m l k φ s) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := H.I
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hodd
  swap
  · exact cycle_of_odd I (orderOf_eq_prime (by rw [pow_two, I.a2]) I.a1)
      (orderOf_eq_prime (by rw [pow_two, I.b2]) I.b1) (orderOf_eq_prime (by rw [pow_two, I.c2]) I.c1)
      H.gen h3 (Nat.not_even_iff_odd.2 hodd)
  obtain ⟨S, hS, hSc⟩ := H.forest N hv
  exact H.toHex.hamiltonian I rfl ⟨_, mem_ring.2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
    (FaceAny.gadget_good I rfl (inter_two I H.c_mem H.free).1 fun p => by
      rw [Finset.mem_coe]; exact mem_ring) hS hSc

variable (hgen : Subgroup.closure {a, b, c} = ⊤) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
include hgen X

theorem cycle_6_5 (O : Ok a b c 6 5) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h : ev a b c (jw 2 5 6) = 1
  · exact O.cycle_240 hgen h
  have H := O.faceG X hgen (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun i x y h1 h2 hx hy hp he => h (by
      have := O.run run_J_6_5 (mem_listJ h1 h2 hx hy hp) he
      rwa [← List.mem_singleton.1 this]))
    (fun i k h1 h2 hk he => by simpa using O.run run_BL_6_5 (mem_listB h1 h2 hk) he)
  suffices N : Num a (Subgroup.closure {b, c}) 5 6 4 28 0 from H.cycle O.h3 N
  refine ⟨by norm_num, by norm_num, by norm_num, fun i h1 h2 => Or.inl ?_,
    Or.inl (by norm_num), Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
  have : i ≤ 6 := by omega
  interval_cases i <;> norm_num

theorem cycle_8_7 (O : Ok a b c 8 7) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h : ev a b c (jw 3 11 12) = 1
  · exact O.cycle_672a hgen h
  by_cases h' : ev a b c (jw 3 9 10) = 1
  · exact O.cycle_672b hgen h'
  have H := O.faceG X hgen (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun i x y h1 h2 hx hy hp he => by
      have := O.run run_J_8_7 (mem_listJ h1 h2 hx hy hp) he
      rw [List.mem_cons, List.mem_singleton] at this
      rcases this with h1 | h1 <;> rw [h1] at he
      · exact h' he
      · exact h he)
    (fun i k h1 h2 hk he => by simpa using O.run run_BL_8_7 (mem_listB h1 h2 hk) he)
  suffices N : Num a (Subgroup.closure {b, c}) 7 8 5 50 0 from H.cycle O.h3 N
  refine ⟨by norm_num, by norm_num, by norm_num, fun i h1 h2 => Or.inl ?_,
    Or.inl (by norm_num), Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
  have : i ≤ 8 := by omega
  interval_cases i <;> norm_num

theorem cycle_8_5 (O : Ok a b c 8 5) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have H := O.faceG X hgen (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun i x y h1 h2 hx hy hp he => by simpa using O.run run_J_8_5 (mem_listJ h1 h2 hx hy hp) he)
    (fun i k h1 h2 hk he => by simpa using O.run run_BL_8_5 (mem_listB h1 h2 hk) he)
  have hK := no_K4 O X H.toPts
  suffices N : Num a (Subgroup.closure {b, c}) 5 8 5 34 4 from H.cycle O.h3 N
  refine ⟨by norm_num, by norm_num, by norm_num, fun i h1 h2 => ?_,
    Or.inr fun K h h1 => hK K h (by omega), Or.inr ⟨rfl, rfl⟩, by norm_num, by norm_num, by norm_num⟩
  exact Or.inr ⟨hK, by omega, by have : i ≤ 8 := by omega
                                 interval_cases i <;> norm_num⟩

theorem cycle_10_7 (O : Ok a b c 10 7) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have H := O.faceG X hgen (by norm_num) (by norm_num) (by norm_num) (by decide)
    (fun i x y h1 h2 hx hy hp he => by simpa using O.run run_J_10_7 (mem_listJ h1 h2 hx hy hp) he)
    (fun i k h1 h2 hk he => by simpa using O.run run_BL_10_7 (mem_listB h1 h2 hk) he)
  have hK := no_K9 O X H.toPts
  suffices N : Num a (Subgroup.closure {b, c}) 7 10 6 54 9 from H.cycle O.h3 N
  refine ⟨by norm_num, by norm_num, by norm_num, fun i h1 h2 => ?_,
    Or.inl (by norm_num), Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
  rcases Nat.lt_or_ge i 9 with h | h
  · left; interval_cases i <;> norm_num
  · exact Or.inr ⟨hK, h, by obtain rfl | rfl := (by omega : i = 9 ∨ i = 10) <;> norm_num⟩

end OrderSix
