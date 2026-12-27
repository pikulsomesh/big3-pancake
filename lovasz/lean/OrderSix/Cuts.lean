import OrderSix.Group

/-! Large cuts in the graph of points (`lovasz/order6/ORDER6.md`, Lemma 1 and Lemma 5). -/

namespace OrderSix

universe u

open Finset HardCase PathTheorem
open HardCase.Pts (cod cod_smul)
open Face (nZ FF zz n1 cr)
open FaceAny (Arc arcTr)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n l : ℕ}

/-- pairwise neighbours -/
def Clique (a : G) (D : Subgroup G) (K : Finset (G ⧸ D)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → Arc a D x y

/-- the ordered pairs of different points that are not neighbours -/
noncomputable def non (a : G) (D : Subgroup G) (A : Finset (G ⧸ D)) : Finset ((G ⧸ D) × (G ⧸ D)) :=
  A.offDiag.filter fun p => ¬ Arc a D p.1 p.2

variable [Fintype G]

/-- Few missing pairs leave a complete subgraph. -/
lemma exists_clique (H : Pts a b c D) (s : ℕ) (m : ℕ) : ∀ A : Finset (G ⧸ D), A.card = s + m →
    (non a D A).card ≤ 2 * m + 1 → ∃ K ⊆ A, K.card = s ∧ Clique a D K := by
  induction m with
  | zero =>
    intro A hA hN
    refine ⟨A, Subset.rfl, hA, fun x hx y hy hxy => ?_⟩
    by_contra h
    have h1 : ({(x, y), (y, x)} : Finset _) ⊆ non a D A := by
      intro p hp
      rw [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.2 ⟨mem_offDiag.2 ⟨hx, hy, hxy⟩, h⟩
      · exact mem_filter.2 ⟨mem_offDiag.2 ⟨hy, hx, hxy.symm⟩, fun h' => h (FaceAny.arc_symm H h')⟩
    have := card_le_card h1
    rw [card_pair (by simp [hxy])] at this
    omega
  | succ m ih =>
    intro A hA hN
    by_cases h0 : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ Arc a D x y
    · obtain ⟨x, hx, y, hy, hxy, h⟩ := h0
      have h1 : non a D (A.erase x) ⊆ ((non a D A).erase (x, y)).erase (y, x) := by
        intro p hp
        obtain ⟨hp, h2⟩ := mem_filter.1 hp
        obtain ⟨h3, h4, h5⟩ := mem_offDiag.1 hp
        refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, mem_filter.2 ⟨mem_offDiag.2
          ⟨mem_of_mem_erase h3, mem_of_mem_erase h4, h5⟩, h2⟩⟩⟩
        · rintro rfl; exact ne_of_mem_erase h4 rfl
        · rintro rfl; exact ne_of_mem_erase h3 rfl
      have h2 := card_le_card h1
      have m1 : (x, y) ∈ non a D A := mem_filter.2 ⟨mem_offDiag.2 ⟨hx, hy, hxy⟩, h⟩
      have m2 : (y, x) ∈ (non a D A).erase (x, y) := mem_erase.2 ⟨by simp [hxy],
        mem_filter.2 ⟨mem_offDiag.2 ⟨hy, hx, hxy.symm⟩, fun h' => h (FaceAny.arc_symm H h')⟩⟩
      rw [card_erase_of_mem m2, card_erase_of_mem m1] at h2
      obtain ⟨K, hK, h3⟩ := ih (A.erase x) (by rw [card_erase_of_mem hx]; omega) (by omega)
      exact ⟨K, hK.trans (erase_subset _ _), h3⟩
    · push Not at h0
      obtain ⟨K, hK, h1⟩ := exists_subset_card_eq (show s ≤ A.card by omega)
      exact ⟨K, hK, h1, fun x hx y hy hxy => h0 x (hK hx) y (hK hy) hxy⟩

variable (H : FaceG a b c D n l)
include H

/-- The triples that cross a set, from the missing pairs. -/
lemma FaceG.cr_non (A : Finset (G ⧸ D)) :
    Pts.cr a b D A + 3 * (A.card * A.card) = 6 * (A.card * n) + 3 * A.card + 3 * (non a D A).card := by
  have h1 : 2 * Pts.cr a b D A + ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q =
      2 * (A.card * (3 * Nat.card D)) := by convert H.cr_pairs A
  rw [H.cardD] at h1
  have h2 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q =
      6 * (A.offDiag.filter fun p => Arc a D p.1 p.2).card := by
    have e1 : ∑ p ∈ A, ∑ q ∈ A.erase p, cod a b D p q = ∑ p ∈ A.offDiag, cod a b D p.1 p.2 := by
      rw [sum_sigma']
      refine sum_bij' (fun p _ => (p.1, p.2)) (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        obtain ⟨h1, h2⟩ := mem_sigma.1 h
        obtain ⟨h2, h3⟩ := mem_erase.1 h2
        exact mem_offDiag.2 ⟨h1, h3, h2.symm⟩
      · rintro ⟨x, y⟩ h
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 h
        exact mem_sigma.2 ⟨h1, mem_erase.2 ⟨h3.symm, h2⟩⟩
      all_goals simp
    rw [e1, card_filter, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← cd_eq]
    split_ifs with h
    · rw [H.cod_arc h, mul_one]
    · rw [H.cod_not (mem_offDiag.1 hp).2.2 h, mul_zero]
  have h3 := card_filter_add_card_filter_not (s := A.offDiag) (fun p => Arc a D p.1 p.2)
  have h4 : A.offDiag.card + A.card = A.card * A.card := by
    rw [offDiag_card]; have := Nat.le_mul_self A.card; omega
  have h5 : A.card * (3 * (2 * n)) = 6 * (A.card * n) := by ring
  rw [h2, h5] at h1
  unfold non
  omega

/-- **Lemma 1.** The number of missing pairs in small sets bounds all large cuts. -/
lemma FaceG.cut {k φ : ℕ} (s : ℕ) (hk : 1 ≤ k) (hφ : φ ≤ 2 * (k * n))
    (hnum : ∀ i, k ≤ i → i + 2 ≤ 2 * k → i * i + φ ≤ 2 * (i * n) + i ∨
      (∀ K, Clique a D K → K.card ≠ s) ∧ s ≤ i ∧ i * i + φ + 2 * s ≤ 2 * (i * n) + i + 2 * i + 2)
    (A : Finset (G ⧸ D)) (h1 : k ≤ A.card) (h2 : k ≤ Aᶜ.card) : φ * 6 ≤ 2 * cr (tri a b D) A := by
  suffices 3 * φ ≤ Pts.cr a b D A by
    have e : Pts.cr a b D A = cr (tri a b D) A := by unfold Pts.cr cr; congr!
    omega
  refine H.cut_general (k := k) hk ?_ (fun B hB _ hB2 => ?_) A h1 (by convert h2)
  · rw [H.cardD, show k * (3 * (2 * n)) = 3 * (2 * (k * n)) by ring]; omega
  · have h3 := H.cr_non B
    rcases hnum B.card hB (by omega) with h4 | ⟨h4, h5, h6⟩
    · omega
    · have h7 : 2 * (B.card - s) + 2 ≤ (non a D B).card := by
        by_contra h
        obtain ⟨K, -, h8, h9⟩ := exists_clique H.toPts s (B.card - s) B (by omega) (by omega)
        exact h4 K h9 h8
      omega

omit H in
/-- The face as a set of points does not change under `⟨a, c⟩`. -/
lemma smul_ring {e : G} (he : e ∈ Subgroup.closure ({a, c} : Set G)) (p : G ⧸ D) :
    e • p ∈ ring a c D ↔ p ∈ ring a c D := by
  have key : ∀ f ∈ Subgroup.closure ({a, c} : Set G), ∀ p : G ⧸ D, p ∈ ring a c D → f • p ∈ ring a c D := by
    intro f hf p hp
    obtain ⟨x, hx, rfl⟩ := mem_ring.1 hp
    exact mem_ring.2 ⟨f * x, Subgroup.mul_mem _ hf hx, rfl⟩
  exact ⟨fun h => by simpa using key _ (Subgroup.inv_mem _ he) _ h, key e he p⟩

end OrderSix
