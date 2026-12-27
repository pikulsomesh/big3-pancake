import OrderFive.Count5

/-! Condition (Z2) for `|ac| = |bc| = 5` (Lemma 2 (b) of `lovasz/order5/ORDER5.md`). -/

set_option linter.unusedSectionVars false

namespace OrderFive

universe u

open Tits HardCase Tiling Finset OrderSix
open Classical

variable {hl : 4 ≤ 5} {hm : 5 ≤ 5} {W : Type} [Group W] {cs : CoxeterSystem (triM 5 5 hl hm) W}
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

theorem cut5 (S : Ps cs a b c χ π) (O : Ok a b c 5 5) (X : Odd3 χ a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hne : ¬ HC a b c) {Z : Finset (G ⧸ 𝔻)} (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c 𝔻) (H : Pts a b c 𝔻)
    (B : Finset (G ⧸ 𝔻))
    (h : ∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧ (outGraph a b 𝔻 Z).Reachable x y) : Z2 a b 𝔻 Z B := by
  have hN : Nat.card 𝔻 = 2 * 5 := by rw [← O.hm]; exact PathTheorem.card_dihedral O.I
  refine S.cut_of hZ H hN (fun C h2 h3 he hC hf => ?_) B h
  have h71 : 71 ≤ (Ps.Ball cs b c π 2).card := by
    refine ball5 O X hgen hne _ fun i hi => ?_
    have fD : ∀ x, ∃ d ∈ D cs, π d = ev a b c (dw x) := fun x => S.liftD (dw_mem O x)
    rcases cases91 hi with hi | rfl | ⟨d, hd, e, he, rfl⟩
    · obtain ⟨d, k, e⟩ := fD i
      rw [pt_n hi, ← e]
      exact S.mem_ball.2 ⟨d * cs.simple 0, ((Few.ofD k).mul Few.s0').mono (by omega), by simp [S.πa]⟩
    · rw [pt_c]; exact S.one_ball 2
    · obtain ⟨d', k, e1⟩ := fD d
      obtain ⟨f, k', e2⟩ := fD (e + 2)
      rw [pt_p he, ← e1, ← e2]
      exact S.mem_ball.2 ⟨d' * cs.simple 0 * f * cs.simple 0,
        ((((Few.ofD k).mul Few.s0').mul (Few.ofD k')).mul Few.s0').mono (by omega), by simp [S.πa]⟩
  have h22 : C.card ≤ 22 := by
    rcases S.few_points2 H (Or.inr ⟨rfl, h71⟩) hN C h3 he with h4 | h4
    · omega
    · by_contra h5
      push Not at h5
      have h6 : (23 : ℤ) ≤ C.card := by exact_mod_cast h5
      norm_num at h4
      nlinarith
  refine count5 O X hgen hne H C h2 h22 (by simpa [esc] using he) ?_
  have h8 := S.lonely hZ H hC
  omega

end OrderFive
