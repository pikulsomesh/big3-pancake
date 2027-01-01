import Parallel.Haxell

/-! Matroids with a transitive symmetry group: every set has at most the density of the whole, and a base without
adjacent elements exists if the degrees are small. -/

namespace Parallel

open Set

variable {α : Type*} [Finite α]

/-- A submodular function with a transitive symmetry group: no set is denser than everything. -/
theorem density (ρ : Set α → ℕ) (h0 : ρ ∅ = 0) (hsub : ∀ A B, ρ (A ∩ B) + ρ (A ∪ B) ≤ ρ A + ρ B)
    (P : Set (Equiv.Perm α)) (htr : ∀ x y, ∃ g ∈ P, g x = y)
    (hinv : ∀ g ∈ P, ∀ A : Set α, ρ (g '' A) = ρ A) (F : Set α) :
    F.ncard * ρ univ ≤ Nat.card α * ρ F := by
  by_contra hcon
  push Not at hcon
  set N := Nat.card α with hN
  set R := ρ univ with hR
  set f : Set α → ℤ := fun A => (A.ncard : ℤ) * R - N * ρ A with hf
  obtain ⟨F0, -, hmax⟩ := Set.exists_max_image (univ : Set (Set α))
    (fun A => f A * (N + 1) + A.ncard) (Set.toFinite _) ⟨F, trivial⟩
  have hle : ∀ A : Set α, (A.ncard : ℤ) ≤ N := fun A => by
    have := Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite _)
    rw [Set.ncard_univ] at this; exact_mod_cast this
  have h1 : ∀ A, f A ≤ f F0 := by
    intro A
    by_contra h
    push Not at h
    have h2 := hmax A trivial
    have h3 := hle F0
    have h4 : (f F0 + 1) * (N + 1) ≤ f A * (N + 1) := by
      apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have h5 : (0 : ℤ) ≤ A.ncard := by positivity
    linarith
  have hpos : 0 < f F0 := by
    refine lt_of_lt_of_le ?_ (h1 F)
    simp only [hf]
    have : ((N * ρ F : ℕ) : ℤ) < ((F.ncard * R : ℕ) : ℤ) := by exact_mod_cast hcon
    push_cast at this; linarith
  have h2 : ∀ g ∈ P, g '' F0 ⊆ F0 := by
    intro g hg
    have h3 : f (g '' F0) = f F0 := by
      simp only [hf]; rw [hinv g hg, Set.ncard_image_of_injective _ g.injective]
    have h4 : f F0 + f (g '' F0) ≤ f (F0 ∩ g '' F0) + f (F0 ∪ g '' F0) := by
      have h5 := Set.ncard_inter_add_ncard_union F0 (g '' F0) (Set.toFinite _) (Set.toFinite _)
      have h6 := hsub F0 (g '' F0)
      have h7 : ((F0 ∩ g '' F0).ncard : ℤ) + (F0 ∪ g '' F0).ncard = F0.ncard + (g '' F0).ncard := by
        exact_mod_cast h5
      have h8 : (ρ (F0 ∩ g '' F0) : ℤ) + ρ (F0 ∪ g '' F0) ≤ ρ F0 + ρ (g '' F0) := by exact_mod_cast h6
      have h9 := mul_le_mul_of_nonneg_left h8 (show (0 : ℤ) ≤ N by positivity)
      simp only [hf]
      have h10 := congrArg (· * (R : ℤ)) h7
      nlinarith
    have h5 := h1 (F0 ∩ g '' F0)
    have h6 : f F0 ≤ f (F0 ∪ g '' F0) := by linarith
    have h7 := hmax (F0 ∪ g '' F0) trivial
    have h8 : f F0 * (N + 1) ≤ f (F0 ∪ g '' F0) * (N + 1) :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    have h9 : (F0 ∪ g '' F0).ncard ≤ F0.ncard := by
      have : ((F0 ∪ g '' F0).ncard : ℤ) ≤ F0.ncard := by linarith
      exact_mod_cast this
    have h10 := Set.eq_of_subset_of_ncard_le (Set.subset_union_left (s := F0) (t := g '' F0)) h9
      (Set.toFinite _)
    exact Set.subset_union_right.trans (le_of_eq h10.symm)
  have h3 : F0.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h] at hpos
    simp [hf, h0] at hpos
  obtain ⟨x, hx⟩ := h3
  have h4 : F0 = univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨g, hg, rfl⟩ := htr x y
    exact h2 g hg ⟨x, hx, rfl⟩
  rw [h4] at hpos
  simp only [hf, Set.ncard_univ] at hpos
  rw [← hN, ← hR] at hpos
  linarith

/-- **A base without adjacent elements.** Let `M` be a matroid on a finite set with a transitive symmetry group. If every
element has at most `Δ` neighbours and there are at least `2 Δ n` elements, where `n` is at least the rank, some base
consists of pairwise nonadjacent elements. -/
theorem exists_apart_base [Nonempty α] (M : Matroid α) (hE : M.E = univ) {adj : α → α → Prop}
    (hs : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x) {Δ : ℕ}
    (hΔ : ∀ x, {y | adj x y}.ncard ≤ Δ) (P : Set (Equiv.Perm α)) (htr : ∀ x y, ∃ g ∈ P, g x = y)
    (hinv : ∀ g ∈ P, ∀ A : Set α, M.eRk (g '' A) = M.eRk A) {n : ℕ}
    (hn : ∀ B, M.IsBase B → B.ncard ≤ n) (hbig : 2 * Δ * n ≤ Nat.card α) :
    ∃ B, M.IsBase B ∧ Apart adj B := by
  classical
  by_contra hno
  obtain ⟨T, W, D, hI, hT, hW, hD, hdom⟩ := haxell M hs hirr hno
  have fin : ∀ A, M.eRk A ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top (Set.toFinite A).encard_lt_top.ne (M.eRk_le_encard A)
  set ρ : Set α → ℕ := fun A => (M.eRk A).toNat with hρ
  have cast : ∀ A, (ρ A : ℕ∞) = M.eRk A := fun A => ENat.natCast_toNat (fin A)
  have den := density ρ (by simp [hρ]) (fun A B => by
    have := M.eRk_inter_add_eRk_union_le A B
    rw [← cast, ← cast, ← cast, ← cast] at this
    exact_mod_cast this) P htr (fun g hg A => by simp only [hρ]; rw [hinv g hg])
    (M.closure (T \ W))
  -- the ranks
  have r1 : ρ (M.closure (T \ W)) + W.ncard = T.ncard := by
    have h1 : ρ (M.closure (T \ W)) = (T \ W).ncard := by
      have : (ρ (M.closure (T \ W)) : ℕ∞) = ((T \ W).ncard : ℕ∞) := by
        rw [cast, M.eRk_closure_eq, (hI.subset Set.sdiff_subset).eRk_eq_encard,
          (Set.toFinite _).cast_ncard_eq]
      exact_mod_cast this
    rw [h1, Set.ncard_sdiff_add_ncard_of_subset hW (Set.toFinite _)]
  obtain ⟨B, hB, hTB⟩ := hI.exists_isBase_superset
  have hne : T ≠ B := fun h => hT (h ▸ hB)
  have r2 : T.ncard < B.ncard := Set.ncard_lt_ncard (hTB.ssubset_of_ne hne) (Set.toFinite _)
  have r3 : ρ univ = B.ncard := by
    have : (ρ univ : ℕ∞) = (B.ncard : ℕ∞) := by
      rw [cast, M.eRk_univ_eq, ← hB.encard_eq_eRank, (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast this
  -- the elements outside the flat
  have r4 : (M.closure (T \ W))ᶜ.ncard ≤ D.ncard * Δ := by
    have h1 : (M.closure (T \ W))ᶜ ⊆ ⋃ d ∈ (Set.toFinite D).toFinset, {y | adj d y} := by
      intro y hy
      obtain ⟨d, hd, h⟩ := hdom y (by rw [hE]; trivial) hy
      exact Set.mem_iUnion₂.2 ⟨d, by simpa using hd, h⟩
    refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
    rw [Set.ncard_eq_toFinset_card D (Set.toFinite D)]
    generalize (Set.toFinite D).toFinset = D'
    induction D' using Finset.induction_on with
    | empty => simp
    | insert d D' hd ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hd, add_mul, one_mul, add_comm]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hΔ d) ih)
  have r5 := Set.ncard_add_ncard_compl (M.closure (T \ W)) (Set.toFinite _) (Set.toFinite _)
  have hNpos : 0 < Nat.card α := Nat.card_pos
  have hBn := hn B hB
  rw [r3] at den
  set N := Nat.card α
  set f := (M.closure (T \ W)).ncard
  set f' := (M.closure (T \ W))ᶜ.ncard
  set s := W.ncard
  set q := ρ (M.closure (T \ W))
  set b := B.ncard
  have h1 : f' * b ≤ N * s := by
    calc f' * b ≤ (2 * s * Δ) * n := Nat.mul_le_mul (r4.trans (Nat.mul_le_mul_right _ hD)) hBn
      _ = (2 * Δ * n) * s := by ring
      _ ≤ N * s := Nat.mul_le_mul_right _ hbig
  have h2 : N * b ≤ N * T.ncard := by
    calc N * b = f * b + f' * b := by rw [← r5]; ring
      _ ≤ N * q + N * s := Nat.add_le_add den h1
      _ = N * T.ncard := by rw [← r1]; ring
  have := Nat.le_of_mul_le_mul_left h2 hNpos
  omega

end Parallel
