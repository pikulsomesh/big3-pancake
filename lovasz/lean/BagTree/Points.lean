import OddOrders.Points
import BagTree.Count

/-! Points and hexagons if `D ∩ aDa = 1`, and the hexagons that join three different bags
(`SHORT_CHAINS.md`, section 4: facts F1 and F2, and the cut bound). -/

namespace BagTree

open HardCase PathTheorem CoreLoop OddOrders Finset
open HardCase.Pts (cod cr)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `D ∩ aDa = 1`, by elements. -/
def Free (a : G) (D : Subgroup G) : Prop := ∀ x ∈ D, a * x * a ∈ D → x = 1

/-- `q` is a neighbour of the point `p`: the points are on a common `a`-edge. (For `p ≠ q` this is
the same as being on a common hexagon.) -/
def Nb (a : G) (D : Subgroup G) (p q : G ⧸ D) : Prop :=
  ∃ x : G, (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = q

lemma notMem_of_free (ha : a * a = 1) (h1 : a ≠ 1) (hF : Free a D) : a ∉ D := fun h =>
  h1 (hF a h (by rwa [ha, one_mul]))

section
variable (H : Pts a b c D) (hF : Free a D)
include H

include hF

/-- An element is given by its point and the point of its `a`-neighbour. -/
lemma eq_of_flag {x y : G} (h : (x : G ⧸ D) = y) (h' : ((x * a : G) : G ⧸ D) = (y * a : G)) :
    x = y := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have k1 := QuotientGroup.eq.1 h
  have k2 := QuotientGroup.eq.1 h'
  rw [show (x * a)⁻¹ * (y * a) = a * (x⁻¹ * y) * a by rw [mul_inv_rev, ia]; group] at k2
  exact inv_mul_eq_one.1 (hF _ k1 k2)

/-- Two points are on at most one hexagon. -/
lemma hx_unique' {e e' : G} {p q : G ⧸ D} (h : p ≠ q) (hp : p ∈ tri a b D e)
    (hq : q ∈ tri a b D e) (hp' : p ∈ tri a b D e') (hq' : q ∈ tri a b D e') :
    hx a b e = hx a b e' := by
  obtain ⟨x, h1, h2, h3⟩ := step_tri H hp hq h
  obtain ⟨y, h1', h2', h3'⟩ := step_tri H hp' hq' h
  rw [← h1, ← h1', eq_of_flag H hF (h2.trans h2'.symm) (h3.trans h3'.symm)]

variable [Fintype G]

lemma card_two' {p q : G ⧸ D} (h : p ≠ q) :
    (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 6 :=
  card_one_hx H (P := fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e)
    fun _ _ hx hy => hx_unique' H hF h hx.1 hx.2 hy.1 hy.2

variable (hD : Nat.card D = 2 * orderOf (c * b))
include hD

lemma nbrs_card' : (nbrs a D).ncard = 2 * orderOf (c * b) := by
  have h1 := Explode.card_nbrs (D := D) H.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have h2 : (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia] at hx ⊢
    rw [hF y hy hx, mul_one, H.a2]; exact Subgroup.one_mem _
  rw [h2, hD] at h1
  simpa using h1

/-- The cut bound. -/
lemma cr_big' (B : Finset (G ⧸ D)) (h1 : orderOf (c * b) ≤ 100 * B.card)
    (h2 : orderOf (c * b) ≤ 100 * Bᶜ.card) :
    orderOf (c * b) * (orderOf (c * b) * 6) ≤ 200 * cr a b D B := by
  have hd := nbrs_card' H hF hD
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have hge := fun B => H.cr_ge (A := B)
  have hni := H.cut_ninth (by omega) B
  rw [hd] at hge hni
  rw [show 3 * Nat.card D = orderOf (c * b) * 6 by omega] at hge hni
  set n := orderOf (c * b)
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 100 * B.card → B.card ≤ n → n * (n * 6) ≤ 200 * cr a b D B := by
    intro B h1 h2
    have h3 := hge B
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * k * (n * 6) ≤ (k + 1) * n * (n * 6) := by
      gcongr; omega
    have h5 : (k + 1) * (n * 6) * (2 * n) = 2 * ((k + 1) * n * (n * 6)) := by ring
    have h6 : (k + 1) * n * (n * 6) ≤ 2 * n * cr a b D B := by
      have : cr a b D B * (2 * n) = 2 * n * cr a b D B := by ring
      omega
    have h7 : n * ((k + 1) * (n * 6)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * 6) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : n * (n * 6) ≤ 100 * (k + 1) * (n * 6) := Nat.mul_le_mul_right _ (by omega)
    have h10 : 100 * (k + 1) * (n * 6) = 100 * ((k + 1) * (n * 6)) := by ring
    omega
  by_cases h3 : B.card ≤ n
  · exact key B h1 h3
  by_cases h4 : Bᶜ.card ≤ n
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := hni (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  have h6 : 2 * (2 * n) * (n * 6) = 4 * (n * (n * 6)) := by ring
  omega

end

end BagTree
