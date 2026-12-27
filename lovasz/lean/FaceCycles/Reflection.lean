import FaceCycles.Fan
import FaceOverlap.Reflect
import FaceSmall.Main

/-! **Theorem C (1)** of `lovasz/FACE_CYCLES.md`: a face that leaves one cycle, when `D` and `aDa` share a reflection. -/

namespace FaceCycles

universe u

open Finset HardCase PathTheorem FaceOverlap
open FaceAny (Arc)
open FaceSmall (faceNbrs card_face_nbrs)
open TheoremD (Invs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G}

lemma pow_two_mem {M : Subgroup G} {x : G} {i : ℤ} (h : x ^ i ∈ M) (hf : Int.gcd i (orderOf x) ≤ 2)
    (h0 : 0 < orderOf x) : x ^ (2 : ℤ) ∈ M := by
  have h1 : x ^ (Int.gcd i (orderOf x) : ℤ) ∈ M := by
    rw [Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    exact M.zpow_mem h _
  have h2 : 0 < Int.gcd i (orderOf x) := Int.gcd_pos_of_ne_zero_right _ (by omega)
  rcases (by omega : Int.gcd i (orderOf x) = 1 ∨ Int.gcd i (orderOf x) = 2) with h | h <;> rw [h] at h1
  · have := M.zpow_mem h1 2
    rwa [← zpow_mul] at this
  · exact h1

/-- If `D ∩ aDa` contains `r = (bc)ʲc` and `gcd(j - 1, |bc|) ≤ 2`, there are at most two umbrellas. -/
lemma fan_of [Finite G] (T : Tri a b c) {χ : G →* ℤˣ} (ha : χ a = -1) (hb : χ b = -1) (hc : χ c = -1) {j : ℤ}
    (hr : a * ((b * c) ^ j * c) * a ∈ Subgroup.closure ({b, c} : Set G))
    (hf : Int.gcd (j - 1) (orderOf (b * c)) ≤ 2) :
    Fan a b (Subgroup.closure ({b, c} : Set G)) ((b * c) ^ j * c) := by
  set D := Subgroup.closure ({b, c} : Set G) with hD
  set r := (b * c) ^ j * c with hrd
  have hrD : r ∈ D := (mem_dihedral T.b2 T.c2).2 ⟨j, Or.inr rfl⟩
  have hro : χ r = -1 := by rw [hrd, map_mul, Tri.rot_even hb hc ⟨j, rfl⟩, hc, one_mul]
  have hrl : r ∈ lap a b c := T.mem_lap.2 ⟨hrD, hr⟩
  have hbt : b ∈ turn a b D := turn_b
  have hrt : r ∈ turn a b D := turn_lap hrD hr
  have h2 : (b * c) ^ (2 : ℤ) ∈ turn a b D := by
    refine pow_two_mem (i := j - 1) ?_ hf (orderOf_pos _)
    have : r * b = (b * c) ^ (j - 1) := by
      rw [hrd, zpow_sub_one, mul_inv_rev, T.ic, T.ib, mul_assoc]
    rw [← this]; exact Subgroup.mul_mem _ hrt hbt
  -- every element or its product with `c` moves along the umbrella
  have hal : ∀ x ∈ D, x ∈ turn a b D ∨ c * x ∈ turn a b D := by
    intro x hx
    have ev : ∀ i : ℤ, (b * c) ^ (2 * i) ∈ turn a b D := fun i => by rw [zpow_mul]; exact Subgroup.zpow_mem _ h2 i
    have hcb : ∀ i : ℤ, c * (b * c) ^ i = (b * c) ^ (-i) * c := fun i => by
      have := (conj_rot T.b2 T.c2 (k := (b * c) ^ i) ⟨i, rfl⟩).2
      rw [zpow_neg, ← this, mul_assoc _ c c, T.c2, mul_one]
    have od : ∀ i : ℤ, (b * c) ^ (2 * i + 1) * c ∈ turn a b D := fun i => by
      rw [zpow_add_one, mul_assoc, mul_assoc b, T.c2, mul_one]; exact Subgroup.mul_mem _ (ev i) hbt
    obtain ⟨i, rfl | rfl⟩ := (mem_dihedral T.b2 T.c2).1 hx
    · rcases Int.even_or_odd' i with ⟨n, rfl | rfl⟩
      · exact Or.inl (ev n)
      · right; rw [hcb, show -(2 * n + 1) = 2 * (-n - 1) + 1 by ring]; exact od _
    · rcases Int.even_or_odd' i with ⟨n, rfl | rfl⟩
      · right; rw [← mul_assoc, hcb, mul_assoc, T.c2, mul_one, show -(2 * n) = 2 * -n by ring]; exact ev _
      · exact Or.inl (od n)
  refine ⟨hrD, hr, fun x hx hx' => ?_, fun x hx y hy h1 h2 => ?_⟩
  · have hxl : x ∈ lap a b c := T.mem_lap.2 ⟨hx, hx'⟩
    have hfix : ∀ y ∈ lap a b c, χ y = 1 → ∀ p : G ⧸ D, y • p = p := fun y hy h p =>
      T.core_fix ha hb hc (by rw [← T.lap_even ha hb hc]; exact ⟨hy, h⟩) p
    rcases Int.units_eq_one_or (χ x) with e | e
    · left
      have := hfix x hxl e ((b * a : G) : G ⧸ D)
      rw [Pts.smul_mk, ← mul_assoc] at this
      exact this
    · right
      have := hfix (r⁻¹ * x) (Subgroup.mul_mem _ (Subgroup.inv_mem _ hrl) hxl) (by
        rw [map_mul, map_inv, hro, e]; simp) ((b * a : G) : G ⧸ D)
      have := congrArg (fun p => r • p) this
      simp only [Pts.smul_mk] at this
      rwa [show r * (r⁻¹ * x * (b * a)) = x * b * a by group, ← mul_assoc] at this
  · have := Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hal x hx).resolve_left h1)) ((hal y hy).resolve_left h2)
    rwa [show (c * x)⁻¹ * (c * y) = x⁻¹ * y by group] at this

/-- each umbrella at a point of the face contains a point of the face -/
lemma face_umb {D : Subgroup G} (H : Pts a b c D) {r : G} (F : Fan a b D r) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) (g : G) (hg : (g : G ⧸ D) ∈ Z) :
    ∃ x ∈ turn a b D, ((g * x * a : G) : G ⧸ D) ∈ Z := by
  obtain ⟨e, he, h⟩ := (hZ _).1 hg
  have ha : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have hx : g⁻¹ * e ∈ D := QuotientGroup.eq.1 h.symm
  by_cases h1 : g⁻¹ * e ∈ turn a b D
  · exact ⟨_, h1, (hZ _).2 ⟨e * a, Subgroup.mul_mem _ he ha, by rw [mul_inv_cancel_left]⟩⟩
  · by_cases h2 : c ∈ turn a b D
    · refine absurd ?_ h1
      have : D ≤ turn a b D := by
        nth_rewrite 1 [H.D_eq]
        rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact turn_b
        · exact h2
      exact this hx
    · refine ⟨(g⁻¹ * e) * c, ?_, (hZ _).2 ⟨e * c * a, Subgroup.mul_mem _ (Subgroup.mul_mem _ he hc) ha, by
        congr 1; group⟩⟩
      have := F.index (g⁻¹ * e)⁻¹ (D.inv_mem hx) c H.c_mem (fun h => h1 (by simpa using Subgroup.inv_mem _ h)) h2
      rwa [inv_inv] at this

/-- The forest for a face, for any number `l` of points with `l J < 2d`. -/
theorem face_forest [Fintype G] {D : Subgroup G} (H : Pts a b c D) {r : G} (F : Fan a b D r) (hd : 8 ≤ (nbrs a D).ncard)
    {Z : Finset (G ⧸ D)} (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p)
    (hv : Even (Nat.card (G ⧸ D) + Z.card)) (hJ : Z.card * (faceNbrs a c D).ncard < 2 * (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  refine forest_of_fan H F hd ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩ hv (face_umb H F hZ) (lt_of_le_of_lt ?_ hJ)
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun z hz => (card_face_nbrs hZ hz).le

end
end FaceCycles
