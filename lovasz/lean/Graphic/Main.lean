import Graphic.Contract
import Parity.Main
import HardCase.Blocks

/-! **Lovász's matroid parity formula for graphs** (1980), from the vector version. -/

open Module HardCase

namespace Graphic

universe u

local notation "ed" => edF ℚ
local notation "Z" => ZF ℚ
local notation "res" => resF ℚ

lemma joinS_eq {V T : Type u} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] {τ : T → Finset V} {x y z : T → V}
    (h : ∀ t, τ t = {x t, y t, z t}) (A : Finset T) : joinS τ (A : Set T) = J x y z A := by
  apply le_antisymm
  · refine Setoid.eqvGen_le ?_
    rintro v w ⟨t, ht, hv, hw⟩
    have h1 := J_le.1 (le_refl (J x y z A)) t ht
    have h2 : ∀ v ∈ τ t, J x y z A (x t) v := by
      intro v hv
      rw [h t] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (J x y z A).refl _
      · exact h1.1
      · exact h1.2
    exact (J x y z A).trans ((J x y z A).symm (h2 v hv)) (h2 w hw)
  · refine J_le.2 fun t ht => ?_
    exact ⟨Relation.EqvGen.rel _ _ ⟨t, ht, by simp [h t], by simp [h t]⟩,
      Relation.EqvGen.rel _ _ ⟨t, ht, by simp [h t], by simp [h t]⟩⟩

/-- The space spanned by the pairs `xy, xz` of a set of triples. -/
lemma pairSpan_eq {𝕜 : Type*} [Field 𝕜] {V T : Type u} [Fintype V] [DecidableEq V] [Fintype T]
    [DecidableEq T] (x y z : T → V) (A : Finset T) :
    Parity.pairSpan 𝕜 (fun t => edF 𝕜 (x t) (y t)) (fun t => edF 𝕜 (x t) (z t)) (A : Set T) =
      ZF 𝕜 (J x y z A) := by
  apply le_antisymm
  · exact Parity.pairSpan_le fun t ht => ZJ_le.1 (le_refl (ZF 𝕜 (J x y z A))) t ht
  · exact ZJ_le.2 fun t ht => ⟨Parity.left_mem _ _ ht, Parity.right_mem _ _ ht⟩

/-- Over every field, a set of triples is a forest exactly when the vectors `e_x - e_y`,
`e_x - e_z` of its triples are independent. -/
lemma isMatching_iff_isForest {𝕜 : Type*} [Field 𝕜] {V T : Type u} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] {τ : T → Finset V} {x y z : T → V}
    (hτ : ∀ t, τ t = {x t, y t, z t}) (S : Finset T) :
    Parity.IsMatching 𝕜 (fun t => edF 𝕜 (x t) (y t)) (fun t => edF 𝕜 (x t) (z t)) S ↔
      IsForest τ S := by
  have h2 := dim_Z (𝕜 := 𝕜) (J x y z S)
  rw [Parity.isMatching_iff, pairSpan_eq]
  unfold IsForest classes
  rw [joinS_eq hτ, Nat.card_eq_fintype_card (α := V)]
  omega

/-- **Lovász's matroid parity formula for graphs**, both directions: every forest `S` of triples
and every pair of partitions satisfy `|S| ≤ |V| - |P| + ∑ᵢ ⌊rᵢ / 2⌋` (written without
subtraction), and some forest and some pair of partitions attain equality. -/
theorem graphic_parity {V T : Type u} [Finite V] [Fintype T] (τ : T → Finset V)
    (h3 : ∀ t, (τ t).card = 3) :
    (∀ S : Finset T, IsForest τ S → ∀ (P : Setoid V) (q : T → T), S.card + classes P ≤
      Nat.card V + ∑ i, (classes P - classes (P ⊔ joinS τ {t | q t = i})) / 2) ∧
    ∃ S : Finset T, IsForest τ S ∧ ∃ (P : Setoid V) (q : T → T), S.card + classes P =
      Nat.card V + ∑ i, (classes P - classes (P ⊔ joinS τ {t | q t = i})) / 2 := by
  classical
  have := Fintype.ofFinite V
  choose x y z _ _ _ hτ using fun t => Finset.card_eq_three.1 (h3 t)
  let a : T → (V → ℚ) := fun t => ed (x t) (y t)
  let b : T → (V → ℚ) := fun t => ed (x t) (z t)
  have hspan : ∀ A : Finset T, Parity.pairSpan ℚ a b (A : Set T) = Z (J x y z A) := by
    intro A
    apply le_antisymm
    · exact Parity.pairSpan_le fun t ht => ZJ_le.1 (le_refl (Z (J x y z A))) t ht
    · exact ZJ_le.2 fun t ht => ⟨Parity.left_mem a b ht, Parity.right_mem a b ht⟩
  have hfib : ∀ (p : T → T) c, ({t | p t = c} : Set T) =
      ((Finset.univ.filter fun t => p t = c : Finset T) : Set T) := by
    intro p c; ext t; simp
  have hval : ∀ K p, Parity.value a b K p = val x y z K p := by
    intro K p
    unfold Parity.value val
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show p ⁻¹' {c} = {t | p t = c} from rfl, hfib, hspan]; rfl
  have hfor : ∀ S : Finset T, Parity.IsMatching ℚ a b S ↔ IsForest τ S := by
    intro S
    have h2 := dim_Z (𝕜 := ℚ) (J x y z S)
    rw [Parity.isMatching_iff, hspan]
    unfold IsForest classes
    rw [joinS_eq hτ, Nat.card_eq_fintype_card (α := V)]
    omega
  have hsum : ∀ (P : Setoid V) (q : T → T), val x y z (Z P) q + classes P = Nat.card V +
      ∑ i, (classes P - classes (P ⊔ joinS τ {t | q t = i})) / 2 := by
    intro P q
    have h1 := dim_Z (𝕜 := ℚ) P
    have h4 : ∀ c, rk (Z P) (Z (col x y z q c)) =
        classes P - classes (P ⊔ joinS τ {t | q t = c}) := by
      intro c
      rw [hfib, joinS_eq hτ]
      have h6 := dim_Z (𝕜 := ℚ) (P ⊔ J x y z (Finset.univ.filter fun t => q t = c))
      unfold rk classes col
      rw [← Z_sup]
      omega
    unfold val
    rw [Finset.sum_congr rfl fun c _ => by rw [h4 c], Nat.card_eq_fintype_card (α := V)]
    unfold classes at *
    omega
  obtain ⟨hlow, S, K, p, hS, hv⟩ := Parity.matroid_parity (F := ℚ) a b
  refine ⟨fun S hS P q => ?_, S, (hfor S).1 hS, ?_⟩
  · rw [← hsum, ← hval]
    exact Nat.add_le_add_right (hlow S (Z P) q ((hfor S).2 hS)) _
  · obtain ⟨P, q, hq⟩ := exists_partition _ V rfl x y z S.card
      (fun K p => by rw [← hval]; exact hlow S K p hS) ⟨K, p, by rw [← hval, hv]⟩
    exact ⟨P, q, by rw [← hsum, hq]⟩

/-- The statement `HardCase.GraphicParity`, which other results use. -/
theorem graphicParity : GraphicParity.{u} := by
  intro V T _ _ τ h3
  obtain ⟨S, hS, P, q, h⟩ := (graphic_parity τ h3).2
  exact ⟨S, hS, P, q, by convert h.symm⟩

end Graphic
