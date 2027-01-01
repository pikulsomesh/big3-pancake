import EvenSmall.Count
import FewOuter.Main
import ExplodeSharp.Tree

/-! The tree of hexagons away from the exploded point when there are two cycles over each pair of
neighbours and a point has at least 12 neighbours. -/

namespace EvenSmall

universe u

open Finset HardCase TheoremD Explode ExplodeSharp
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H hK

local notation "un" => FaceSmall.unit a D

omit hK in
include hd in
/-- The cuts with a third of the neighbours on each side. -/
lemma cr_third (hn : 6 ≤ n) (A : Finset (G ⧸ D)) (h1 : 2 * n + 1 ≤ 3 * A.card)
    (h2 : 2 * n + 1 ≤ 3 * Aᶜ.card) : un * (5 * n - 13 + n / 2) ≤ cr a b D A := by
  have hu := deg_un H hd
  have hge := fun A => H.cr_ge (A := A)
  rw [hd, hu] at hge
  obtain ⟨k, hk⟩ : ∃ k, k = (2 * n + 3) / 3 := ⟨_, rfl⟩
  have k5 : 5 ≤ k := by omega
  have k6 : 8 ≤ n → 6 ≤ k := by omega
  have key : ∀ i, k ≤ i → i + 2 ≤ 2 * k → 2 * (5 * n - 13 + n / 2) + i * i ≤ i * (2 * n + 1) := by
    intro i h3 h4
    rcases (by omega : n = 6 ∨ n = 7 ∨ 8 ≤ n) with rfl | rfl | h5
    · obtain ⟨h6, h7⟩ : 5 ≤ i ∧ i ≤ 8 := by omega
      interval_cases i <;> omega
    · obtain ⟨h6, h7⟩ : 5 ≤ i ∧ i ≤ 8 := by omega
      interval_cases i <;> omega
    · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 6 ≤ i by have := k6 h5; omega)
      obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show i + 6 ≤ 2 * n + 1 by omega)
      have h6 : i * (2 * n + 1) = i * i + 6 * (2 * n + 1) + x * y - 36 := by
        refine (Nat.sub_eq_of_eq_add ?_).symm
        rw [hy, hx]; ring
      have := Nat.zero_le (x * y)
      omega
  refine H.cut_general (k := k) (by omega) ?_ (fun B hB _ hB2 => ?_) A (by omega)
      (le_trans (by omega : k ≤ Aᶜ.card) (le_of_eq (by congr!)))
  · rw [hu, show k * (n * un) = un * (k * n) by ring]
    refine Nat.mul_le_mul_left _ ?_
    rcases (by omega : n = 6 ∨ n = 7 ∨ 8 ≤ n) with rfl | rfl | h5
    · omega
    · omega
    · have := Nat.mul_le_mul_right n (k6 h5); omega
  · have h4 := hge B
    have h5 := key _ hB hB2
    generalize cr a b D B = C at *
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 1 ≤ B.card by omega)
    generalize B.card = i at *
    rw [show i - 1 = j by omega] at h4
    have h6 : n * (2 * (un * (5 * n - 13 + n / 2))) ≤ n * (2 * C) := by
      have h7 := Nat.mul_le_mul_left (n * un) h5
      have e1 : n * un * (2 * (5 * n - 13 + n / 2) + i * i) =
        n * (2 * (un * (5 * n - 13 + n / 2))) + i * i * (n * un) := by ring
      have e2 : n * un * (i * (2 * n + 1)) = i * (n * un) * (2 * n) + i * (n * un) := by ring
      have e3 : i * j * (n * un) + i * (n * un) = i * i * (n * un) := by rw [hj]; ring
      have e4 : C * (2 * n) = n * (2 * C) := by ring
      omega
    have := Nat.le_of_mul_le_mul_left h6 (by omega)
    omega

include hd in
/-- The conditions of the abstract theorem. -/
lemma toSysD (hn : 6 ≤ n) (hv : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    SysD (tv (a := a) (b := b) (D := D)) ww n un := by
  have h2 := sum_two H hK hd
  refine ⟨toSysS H hK hd hn, ?_, ?_, fun A h1 h2 => ?_⟩
  · rw [pw]; omega
  · have h4 := card_V H hK hd
    have h6 := card_filter_add_card_filter_not (s := (univ : Finset (VV a b D))) (fun A => ww A = 1)
    have h7 : (univ.filter fun A : VV a b D => ¬ ww A = 1) =
        univ.filter fun A : VV a b D => ww A = 2 := by
      ext A; simp only [mem_filter, mem_univ, true_and]
      rcases V_cases H hK A with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    rw [h7, card_univ] at h6
    rw [ow]
    omega
  · have h3 := cr_third H hd hn _ ((card_union_V H hK A).symm ▸ h1)
      (h2.trans (Nat.mul_le_mul_left 3 (compl_V' H hK A)))
    have h4 := cut_V' H hK hd A
    omega

include hd in
/-- The tree on a double cover of the vertices. -/
theorem exists_tree_dbl {π : Cy a b c D → VV a b D} {κ : Cy a b c D → Cy a b c D}
    {kT : TT a b D → TT a b D}
    (E : Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) π κ kT) (hn : 6 ≤ n)
    (hv : Even (Nat.card (G ⧸ D))) (hv' : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have S := toSysD H hK hd hn hv'
  refine exists_forest E S ?_
  have h1 := sum_ww H hK
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

end

section
variable (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
include H I xb xc

/-- **The tree**, for `D ∩ aDa` a group of rotations of even order. -/
theorem exists_tree_rot {k : ℕ} (R : Rots a b c D k) (he : Even (orderOf ((c * b) ^ k))) {n : ℕ}
    (hd : (nbrs a D).ncard = 2 * n) (hn : 6 ≤ n) (hv : Even (Nat.card (G ⧸ D)))
    (hv' : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) :=
  exists_tree_dbl H (bnorm H R) hd (Explode.dbl H I xb xc R he) hn hv hv'

/-- **The tree**, for a central reflection in `D ∩ aDa`. -/
theorem exists_tree_ref {k : ℤ} (R : EvenOverlap.Ref a b c D k) {n : ℕ}
    (hd : (nbrs a D).ncard = 2 * n) (hn : 6 ≤ n) (hv : Even (Nat.card (G ⧸ D)))
    (hv' : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) :=
  exists_tree_dbl H (R.bnorm H) hd (EvenOverlap.dbl H I R xb xc) hn hv hv'

end

end EvenSmall
