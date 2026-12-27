import HardCase.Switch

/-! The graph version of Lovász's 1980 matroid parity formula, as an explicit statement, and its
normal form (`lovasz/PROOF.md`, section 5): blocks of parts, two of which share at most one part.

The formula is only stated here. It is proved in `Graphic/Main.lean` (`Graphic.graphicParity`). -/

namespace HardCase

universe u

section Defs
variable {V T : Type u}

/-- The equivalence relation "joined by the triples in `S`". -/
def joinS (τ : T → Finset V) (S : Set T) : Setoid V :=
  Relation.EqvGen.setoid fun x y => ∃ t ∈ S, x ∈ τ t ∧ y ∈ τ t

/-- The number of classes. -/
noncomputable def classes (R : Setoid V) : ℕ := Nat.card (Quotient R)

/-- `S` is a forest of triples: adding them one at a time always joins three different
components. In terms of numbers, `|V| - 2|S|` components are left. -/
def IsForest (τ : T → Finset V) (S : Finset T) : Prop :=
  classes (joinS τ (S : Set T)) + 2 * S.card = Nat.card V

end Defs

open Classical in
/-- **Lovász's matroid parity formula for graphs** (1980), for the pairs of edges `xy, xz` of
triples `{x, y, z}`:

`ν = min |V| - |P| + ∑ᵢ ⌊rᵢ / 2⌋`

over partitions `P` of the points and partitions of the triples (given as a colouring `q`), where
`rᵢ` is the rank of the triples of colour `i` after the parts of `P` are contracted. We state that
some forest and some pair of partitions attain equality. The proof is `Graphic.graphicParity`. -/
def GraphicParity : Prop :=
  ∀ (V T : Type u) [Finite V] [Fintype T] (τ : T → Finset V), (∀ t, (τ t).card = 3) →
    ∃ S : Finset T, IsForest τ S ∧ ∃ (P : Setoid V) (q : T → T),
      Nat.card V + ∑ i, (classes P - classes (P ⊔ joinS τ {t | q t = i})) / 2 =
        S.card + classes P

/-- The weight of a block with `n` parts: `n - 1` for `n` odd, `n - 2` for `n` even. -/
def wt (n : ℕ) : ℕ := 2 * ((n - 1) / 2)

lemma wt_merge {α : Type*} [DecidableEq α] {B C : Finset α} (h : 2 ≤ (B ∩ C).card) :
    wt (B ∪ C).card ≤ wt B.card + wt C.card := by
  have := Finset.card_union_add_card_inter B C
  have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := C))
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := B) (s₂ := C))
  unfold wt; omega

open Classical in
/-- Merging blocks until any two share at most one element. -/
lemma exists_merged {α : Type*} (good : Finset α → Prop) (𝓑 : Finset (Finset α))
    (h2 : ∀ B ∈ 𝓑, 2 ≤ B.card) (hg : ∀ s, good s → ∃ B ∈ 𝓑, s ⊆ B) :
    ∃ 𝓒 : Finset (Finset α), (∀ B ∈ 𝓒, 2 ≤ B.card) ∧ (∀ s, good s → ∃ B ∈ 𝓒, s ⊆ B) ∧
      (∀ B ∈ 𝓒, ∀ C ∈ 𝓒, B ≠ C → (B ∩ C).card ≤ 1) ∧
      ∑ B ∈ 𝓒, wt B.card ≤ ∑ B ∈ 𝓑, wt B.card := by
  induction hn : 𝓑.card using Nat.strong_induction_on generalizing 𝓑 with
  | _ n ih =>
    by_cases h : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → (B ∩ C).card ≤ 1
    · exact ⟨𝓑, h2, hg, h, le_rfl⟩
    push Not at h
    obtain ⟨B, hB, C, hC, hne, hBC⟩ := h
    have hC' : C ∈ 𝓑.erase B := Finset.mem_erase.2 ⟨hne.symm, hC⟩
    let 𝓓 := insert (B ∪ C) ((𝓑.erase B).erase C)
    have hc1 := Finset.card_erase_of_mem hB
    have hc2 := Finset.card_erase_of_mem hC'
    have hpos := Finset.card_pos.2 ⟨C, hC'⟩
    have hcard : 𝓓.card < n := by
      have := Finset.card_insert_le (B ∪ C) ((𝓑.erase B).erase C)
      change (insert (B ∪ C) ((𝓑.erase B).erase C)).card < n
      omega
    have hs1 := Finset.add_sum_erase 𝓑 (fun B => wt B.card) hB
    have hs2 := Finset.add_sum_erase (𝓑.erase B) (fun B => wt B.card) hC'
    have hsum : ∑ B ∈ 𝓓, wt B.card ≤ ∑ B ∈ 𝓑, wt B.card := by
      have h3 : ∑ B ∈ 𝓓, wt B.card ≤ wt (B ∪ C).card +
          ∑ B ∈ (𝓑.erase B).erase C, wt B.card := by
        by_cases h4 : B ∪ C ∈ (𝓑.erase B).erase C
        · simp only [𝓓, Finset.insert_eq_of_mem h4]; omega
        · simp only [𝓓]; rw [Finset.sum_insert h4]
      have := wt_merge hBC
      omega
    obtain ⟨𝓒, k1, k2, k3, k4⟩ := ih _ hcard 𝓓 (by
      intro E hE
      rcases Finset.mem_insert.1 hE with rfl | hE
      · exact (h2 B hB).trans (Finset.card_le_card Finset.subset_union_left)
      · exact h2 E (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hE))) (by
      intro s hs
      obtain ⟨E, hE, hsE⟩ := hg s hs
      by_cases e1 : E = B
      · exact ⟨B ∪ C, Finset.mem_insert_self _ _, e1 ▸ hsE.trans (e1 ▸ Finset.subset_union_left)⟩
      by_cases e2 : E = C
      · exact ⟨B ∪ C, Finset.mem_insert_self _ _, hsE.trans (e2 ▸ Finset.subset_union_right)⟩
      · exact ⟨E, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, hE⟩⟩),
          hsE⟩) rfl
    exact ⟨𝓒, k1, k2, k3, k4.trans hsum⟩

open Classical in
/-- The normal form: a partition of the points into the fibres of `π`, and blocks of parts. The
number `e` measures how far the formula is from a spanning forest; 3 is the first value that
excludes one. The number `o` stands for points that count once although they are not merged. -/
structure Normal {V T : Type u} [Fintype V] (τ : T → Finset V) (e : ℕ := 3)
    (o : ℕ := 0) where
  /-- the parts -/
  P : Type u
  [fin : Fintype P]
  /-- the part of a point -/
  π : V → P
  surj : Function.Surjective π
  /-- the blocks -/
  𝓑 : Finset (Finset P)
  two_le : ∀ B ∈ 𝓑, 2 ≤ B.card
  cover : ∀ t, 2 ≤ ((τ t).image π).card → ∃ B ∈ 𝓑, (τ t).image π ⊆ B
  inter : ∀ B ∈ 𝓑, ∀ C ∈ 𝓑, B ≠ C → (B ∩ C).card ≤ 1
  count : Fintype.card V + e + ∑ B ∈ 𝓑, wt B.card ≤ 2 * Fintype.card P + o

lemma sum_wt_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, wt (f i) ≤ 2 * ((∑ i ∈ s, (f i - 1)) / 2) := by
  classical
  have h1 : ∑ i ∈ s, wt (f i) = 2 * ∑ i ∈ s, (f i - 1) / 2 := by rw [Finset.mul_sum]; rfl
  have h2 : 2 * ∑ i ∈ s, (f i - 1) / 2 ≤ ∑ i ∈ s, (f i - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => by omega
  omega

lemma sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℕ) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    omega

open Classical in
/-- The parity formula gives a forest and a normal form that shows how many components are missing: with `S` the
forest, `|V| - 2|S|` components are left. -/
theorem forest_and_normal (hP : GraphicParity.{u}) {V T : Type u} [Fintype V] [Finite T]
    (τ : T → Finset V) (h3 : ∀ t, (τ t).card = 3) (hpos : 0 < Fintype.card V) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card < Fintype.card V ∧
      Nonempty (Normal τ (Fintype.card V - 2 * S.card)) := by
  have := Fintype.ofFinite T
  obtain ⟨S, hS, P, q, hv⟩ := hP V T τ h3
  have hcl : 0 < classes (joinS τ (S : Set T)) := by
    have : Nonempty V := Fintype.card_pos_iff.1 hpos
    have : Nonempty (Quotient (joinS τ (S : Set T))) := this.map (Quotient.mk _)
    exact Nat.card_pos
  have hS' := hS
  unfold IsForest at hS'
  rw [Nat.card_eq_fintype_card] at hS' hv
  have hdef : 2 * S.card < Fintype.card V := by omega
  refine ⟨S, hS, hdef, ?_⟩
  let R : T → Setoid V := fun i => P ⊔ joinS τ {t | q t = i}
  let Q := Quotient P
  let _ : DecidableEq Q := fun a b => Classical.propDecidable _
  have hle : ∀ i, P ≤ R i := fun i => le_sup_left
  let g : ∀ i, Q → Quotient (R i) := fun i => Quotient.map' id (fun x y h => hle i h)
  have hgs : ∀ i, Function.Surjective (g i) := by
    intro i y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk P x, rfl⟩
  let blk : ∀ i, Quotient (R i) → Finset Q := fun i C => Finset.univ.filter fun p => g i p = C
  have hblk : ∀ i, ∑ C, ((blk i C).card - 1) = classes P - classes (R i) := by
    intro i
    have h1 : ∑ C, (blk i C).card = Fintype.card Q := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g i) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    have h2 : ∀ C, 1 ≤ (blk i C).card := fun C => by
      obtain ⟨p, hp⟩ := hgs i C
      exact Finset.card_pos.2 ⟨p, by simp [blk, hp]⟩
    have h3 : ∑ C, ((blk i C).card - 1) + ∑ _C : Quotient (R i), 1 = ∑ C, (blk i C).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C _ => Nat.sub_add_cancel (h2 C)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, h1] at h3
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h3
    unfold classes
    exact Nat.eq_sub_of_add_eq h3
  let 𝓑₀ : Finset (Finset Q) :=
    (Finset.univ.biUnion fun i => Finset.univ.image (blk i)).filter fun B => 2 ≤ B.card
  have hsum : ∑ B ∈ 𝓑₀, wt B.card ≤ 2 * ∑ i, (classes P - classes (R i)) / 2 := by
    calc ∑ B ∈ 𝓑₀, wt B.card
        ≤ ∑ B ∈ Finset.univ.biUnion fun i => Finset.univ.image (blk i), wt B.card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ i, ∑ B ∈ Finset.univ.image (blk i), wt B.card := sum_biUnion_le' _ _ _
      _ ≤ ∑ i, ∑ C, wt (blk i C).card :=
          Finset.sum_le_sum fun i _ => Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ ≤ ∑ i, 2 * ((classes P - classes (R i)) / 2) :=
          Finset.sum_le_sum fun i _ => by rw [← hblk i]; exact sum_wt_le _ _
      _ = _ := by rw [Finset.mul_sum]
  obtain ⟨𝓒, k1, k2, k3, k4⟩ := exists_merged
    (fun s : Finset Q => ∃ t, s = (τ t).image (Quotient.mk P) ∧ 2 ≤ s.card) 𝓑₀
    (fun B hB => (Finset.mem_filter.1 hB).2) (by
      rintro s ⟨t, rfl, hs⟩
      obtain ⟨x, hx⟩ : (τ t).Nonempty := by rw [← Finset.card_pos, h3]; omega
      have hsub : (τ t).image (Quotient.mk P) ⊆ blk (q t) (Quotient.mk (R (q t)) x) := by
        intro p hp
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
        simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and]
        refine Quotient.sound ?_
        have : joinS τ {t' | q t' = q t} ≤ R (q t) := le_sup_right
        exact this (Relation.EqvGen.rel _ _ ⟨t, rfl, hy, hx⟩)
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨q t, Finset.mem_univ _,
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩, hs.trans (Finset.card_le_card hsub)⟩,
        hsub⟩)
  refine ⟨⟨Q, Quotient.mk P, Quotient.mk_surjective, 𝓒, k1,
    fun t ht => k2 _ ⟨t, rfl, ht⟩, k3, ?_⟩⟩
  have hc : classes P = Fintype.card Q := Nat.card_eq_fintype_card
  rw [← hc]
  change _ + ∑ i, (classes P - classes (R i)) / 2 = _ at hv
  omega

open Classical in
/-- The parity formula gives a spanning forest or the normal form, if `|V|` is odd. -/
theorem forest_or_normal (hP : GraphicParity.{u}) {V T : Type u} [Fintype V] [Finite T]
    (τ : T → Finset V) (h3 : ∀ t, (τ t).card = 3) (hodd : Odd (Fintype.card V)) :
    (∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V) ∨ Nonempty (Normal τ) := by
  obtain ⟨S, hS, hlt, ⟨N⟩⟩ := forest_and_normal hP τ h3 hodd.pos
  by_cases hfull : 2 * S.card + 1 = Fintype.card V
  · exact Or.inl ⟨S, hS, hfull⟩
  · refine Or.inr ⟨{ N with count := ?_ }⟩
    have := N.count
    obtain ⟨k, hk⟩ := hodd
    omega

end HardCase
