import NearSpanning.Merge
import Obstructions.SymmetryCuts
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Nearly spanning cycles in cubic graphs of large girth and in Cayley graphs
-/

set_option linter.unusedSectionVars false

namespace NearSpanning
open Finset SimpleGraph

section Family
variable {V : Type} [Fintype V] [DecidableEq V] {X : SimpleGraph V}

lemma isCyc_card {C : Finset V} (h : IsCyc X C) :
    ∃ a, ∃ w : X.Walk a a, w.IsCycle ∧ w.length = C.card := by
  obtain ⟨a, w, hw, rfl⟩ := h
  refine ⟨a, w, hw, ?_⟩
  have h1 : w.support.toFinset = w.support.tail.toFinset := by
    ext v
    simp only [List.mem_toFinset]
    refine ⟨fun hv => ?_, fun hv => List.mem_of_mem_tail hv⟩
    rw [Walk.mem_support_iff] at hv
    rcases hv with rfl | hv
    · exact Walk.end_mem_tail_support hw.not_nil
    · exact hv
  rw [h1, List.toFinset_card_of_nodup hw.support_nodup]
  simp

/-- The components of a spanning 2-regular subgraph are disjoint cycles covering everything. -/
lemma fam_of_two_regular {F : SimpleGraph V} (hle : F ≤ X)
    (h2 : ∀ v, (F.neighborSet v).ncard = 2) :
    ∃ 𝓒 : Finset (Finset V), Fam X 𝓒 ∧ total 𝓒 = Fintype.card V ∧
      ∀ C ∈ 𝓒, IsCyc F C ∧ ∃ v, (C : Set V) = (F.connectedComponentMk v).supp := by
  classical
  have hcyc : F.IsCycles := fun v _ => h2 v
  let s : V → Finset V := fun v => univ.filter fun u => F.connectedComponentMk u = F.connectedComponentMk v
  have hs : ∀ v, (s v : Set V) = (F.connectedComponentMk v).supp := by
    intro v; ext u; simp [s]
  have hF : ∀ v, IsCyc F (s v) := by
    intro v
    obtain ⟨p, hp, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := F.connectedComponentMk v) (v := v) rfl
      (Set.nonempty_of_ncard_ne_zero (by rw [h2 v]; norm_num))
    refine ⟨v, p, hp, ?_⟩
    apply Finset.coe_injective
    rw [hs, ← hpv]
    ext u; simp
  have hdis : ∀ C ∈ univ.image s, ∀ D ∈ univ.image s, C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    obtain ⟨u, -, rfl⟩ := mem_image.1 hC
    obtain ⟨v, -, rfl⟩ := mem_image.1 hD
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [s, mem_filter, mem_univ, true_and] at hw1 hw2
    apply hne
    simp only [s, ← hw1, ← hw2]
  refine ⟨univ.image s, ⟨?_, hdis⟩, ?_, ?_⟩
  · intro C hC
    obtain ⟨v, -, rfl⟩ := mem_image.1 hC
    obtain ⟨a, w, hw, hwC⟩ := hF v
    exact ⟨a, w.mapLe hle, hw.mapLe hle, by simpa using hwC⟩
  · unfold total
    rw [← card_biUnion hdis, ← card_univ]
    congr 1
    ext v
    simp only [mem_biUnion, mem_image, mem_univ, true_and, iff_true]
    exact ⟨s v, ⟨v, rfl⟩, by simp [s]⟩
  · intro C hC
    obtain ⟨v, -, rfl⟩ := mem_image.1 hC
    exact ⟨hF v, v, hs v⟩

lemma long_of_two_regular {C : ℝ} {ℓ : ℕ}
    (hN : ∀ F : Finset (Finset V), 1 ≤ ℓ → Fam X F → F.Nonempty → (∀ D ∈ F, ℓ ≤ D.card) →
      ∃ D, IsCyc X D ∧
        (total F : ℝ) - C * (ℓ : ℝ) ^ (-((1 : ℝ) / 80)) * Fintype.card V ≤ D.card)
    [Nonempty V] (hℓ : 1 ≤ ℓ) {F : SimpleGraph V} (hle : F ≤ X)
    (h2 : ∀ v, (F.neighborSet v).ncard = 2)
    (hlen : ∀ D, IsCyc F D → (∃ v, (D : Set V) = (F.connectedComponentMk v).supp) → ℓ ≤ D.card) :
    ∃ a, ∃ w : X.Walk a a, w.IsCycle ∧
      (1 - C * (ℓ : ℝ) ^ (-((1 : ℝ) / 80))) * Fintype.card V ≤ w.length := by
  obtain ⟨𝓒, h1, h3, h4⟩ := fam_of_two_regular hle h2
  have hne : 𝓒.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    have := Fintype.card_pos (α := V)
    simp [total] at h3
    omega
  obtain ⟨D, hD, hc⟩ := hN 𝓒 hℓ h1 hne fun D hD => hlen D (h4 D hD).1 (h4 D hD).2
  obtain ⟨a, w, hw, hwl⟩ := isCyc_card hD
  refine ⟨a, w, hw, ?_⟩
  rw [hwl, ← h3]
  rw [← h3] at hc
  linarith

end Family

section Cubic
variable {V : Type} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]

/-- A connected vertex-transitive cubic graph has a perfect matching (Petersen's theorem for these
graphs, from Tutte's theorem). -/
lemma exists_matching (hc : X.Connected) (hd : X.IsRegularOfDegree 3)
    (ht : SymmetryCuts.VertexTransitive X) : ∃ M : X.Subgraph, M.IsPerfectMatching := by
  classical
  rw [tutte]
  intro u hu
  unfold IsTutteViolator at hu
  set Y := ((⊤ : X.Subgraph).deleteVerts u).coe with hY
  let S : Finset V := u.toFinset
  let C : Y.oddComponents → Finset V := fun c => (Subtype.val '' c.1.supp).toFinset
  have hmem : ∀ c v, v ∈ C c ↔ ∃ h : v ∈ ((⊤ : X.Subgraph).deleteVerts u).verts,
      Y.connectedComponentMk ⟨v, h⟩ = c.1 := by
    intro c v; simp [C]
  have hne : ∀ c, (C c).Nonempty := by
    intro c
    obtain ⟨v, hv⟩ := c.1.nonempty_supp
    exact ⟨v.1, by simp only [C, Set.mem_toFinset]; exact ⟨v, hv, rfl⟩⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨h, e1⟩ := (hmem i v).1 h1
    obtain ⟨h', e2⟩ := (hmem j v).1 h2
    exact hij (Subtype.ext (e1.symm.trans e2))
  have hCS : ∀ i, Disjoint (C i) S := by
    intro i
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨h, -⟩ := (hmem i v).1 h1
    simp [S] at h h2
    exact h h2
  have hedge : ∀ i, ∀ a ∈ C i, ∀ v, X.Adj a v → v ∈ C i ∨ v ∈ S := by
    intro i a ha v hav
    by_cases hv : v ∈ u
    · right; simpa [S] using hv
    · left
      obtain ⟨h, e1⟩ := (hmem i a).1 ha
      have hv' : v ∈ ((⊤ : X.Subgraph).deleteVerts u).verts := by simp [hv]
      refine (hmem i v).2 ⟨hv', ?_⟩
      rw [← e1, ConnectedComponent.eq]
      apply Adj.reachable
      have hau : a ∉ u := by simpa using h
      simp [hY, hav.symm, hv, hau]
  have hcard : Fintype.card Y.oddComponents = Y.oddComponents.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hS : S.card = u.ncard := by rw [Set.ncard_eq_toFinset_card']
  by_cases hemp : S.Nonempty
  · have := SymmetryCuts.one_tough (by norm_num) hc hd ht S hemp C hne hdis hCS hedge
    omega
  · rw [not_nonempty_iff_eq_empty] at hemp
    have hpos : 0 < Fintype.card Y.oddComponents := by omega
    obtain ⟨c⟩ := Fintype.card_pos_iff.1 hpos
    have huniv : C c = univ := by
      by_contra hne'
      have h1 := SymmetryCuts.cut_pos hc (hne c) hne'
      have h2 : SymmetryCuts.cut X (C c) = 0 := by
        unfold SymmetryCuts.cut SymmetryCuts.e
        refine sum_eq_zero fun a ha => sum_eq_zero fun v hv => ?_
        rw [mem_compl] at hv
        have : ¬ X.Adj a v := fun hav => by
          rcases hedge c a ha v hav with h | h
          · exact hv h
          · simp [hemp] at h
        simp [this]
      omega
    have hodd : Odd (Fintype.card V) := by
      have h1 : Odd (c.1.supp.ncard) := c.2
      have h2 : (C c).card = c.1.supp.ncard := by
        simp only [C]
        rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [← h2, huniv, card_univ] at h1
      exact h1
    have hhs := X.sum_degrees_eq_twice_card_edges
    simp only [hd.degree_eq, sum_const, card_univ, smul_eq_mul] at hhs
    obtain ⟨m, hm⟩ := hodd
    omega

end Cubic

/-- **Theorem G.** There is an absolute constant `C` such that every connected cubic
vertex-transitive graph with `n` vertices and girth `g` has a cycle of length at least
`(1 - C g^(-1/80)) n`. -/
theorem cubic_girth (hM : PublishedMerging) (hD : PublishedDichotomy) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V)
      [DecidableRel X.Adj], X.Connected → X.IsRegularOfDegree 3 → VTrans X →
        ∃ a, ∃ w : X.Walk a a, w.IsCycle ∧
          (1 - C * (X.girth : ℝ) ^ (-((1 : ℝ) / 80))) * Fintype.card V ≤ w.length := by
  classical
  obtain ⟨C, hC, h⟩ := long_cycle hM hD
  refine ⟨C, hC, ?_⟩
  intro V _ _ X _ hc hd ht
  obtain ⟨M, hPM⟩ := exists_matching hc hd ht
  have := hc.nonempty
  have hdeg : ∀ v, (X.neighborSet v).ncard = 3 := by
    intro v
    rw [← hd v, Set.ncard_eq_toFinset_card', ← card_neighborFinset_eq_degree]; rfl
  let F := X \ M.spanningCoe
  have h2 : ∀ v, (F.neighborSet v).ncard = 2 := by
    intro v
    obtain ⟨w, hw, huniq⟩ := hPM.1 (hPM.2 v)
    have : F.neighborSet v = X.neighborSet v \ {w} := by
      ext y
      simp only [F, mem_neighborSet, sdiff_adj, Subgraph.spanningCoe_adj, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine and_congr_right fun _ => not_congr ⟨fun h => huniq y h, fun h => h ▸ hw⟩
    rw [this, Set.ncard_sdiff_singleton_of_mem (by exact hw.adj_sub), hdeg]
  have hnac : 1 ≤ X.girth := by
    have hcy : F.IsCycles := fun v _ => h2 v
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨p, hp, -⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := F.connectedComponentMk v) (v := v) rfl
      (Set.nonempty_of_ncard_ne_zero (by rw [h2 v]; norm_num))
    have : 3 ≤ X.girth := three_le_girth fun hac => hac _ (hp.mapLe sdiff_le)
    omega
  refine long_of_two_regular (h V X hc ht X.girth) hnac (F := F) sdiff_le h2 ?_
  intro D hD _
  obtain ⟨a, w, hw, hl⟩ := isCyc_card hD
  rw [← hl]
  simpa using (hw.mapLe (sdiff_le : F ≤ X)).girth_le_length

section Cayley
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

lemma cayley_trans (S : Set G) : VTrans (mulCayley S) := by
  intro u v
  refine ⟨⟨Equiv.mulLeft (v * u⁻¹), ?_⟩, by simp⟩
  intro a b
  simp [mulCayley_adj', mul_assoc]

/-- A component closed under right multiplication by `t` has at least `orderOf t` vertices. -/
lemma orderOf_le_of_closed {D : Finset G} (hne : D.Nonempty) (t : G)
    (h : ∀ g ∈ D, g * t ∈ D) : orderOf t ≤ D.card := by
  obtain ⟨g, hg⟩ := hne
  have hp : ∀ n : ℕ, g * t ^ n ∈ D := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact h _ ih
  have hinj : Set.InjOn (fun n => g * t ^ n) (range (orderOf t) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact pow_injOn_Iio_orderOf ha hb (mul_left_cancel hab)
  calc orderOf t = ((range (orderOf t)).image fun n => g * t ^ n).card := by
        rw [card_image_of_injOn hinj, card_range]
    _ ≤ D.card := card_le_card fun y hy => by
        obtain ⟨n, -, rfl⟩ := mem_image.1 hy; exact hp n

lemma supp_nonempty_closed {F : SimpleGraph G} {D : Finset G}
    (h : ∃ v, (D : Set G) = (F.connectedComponentMk v).supp) :
    D.Nonempty ∧ ∀ a ∈ D, ∀ b, F.Reachable a b → b ∈ D := by
  obtain ⟨v, hv⟩ := h
  have hm : ∀ a, a ∈ D ↔ F.connectedComponentMk a = F.connectedComponentMk v := by
    intro a; rw [← mem_coe, hv]; rfl
  refine ⟨⟨v, (hm v).2 rfl⟩, fun a ha b hab => (hm b).2 ?_⟩
  rw [← (hm a).1 ha]; exact (ConnectedComponent.eq.2 hab).symm

/-- **Theorem O.** There is an absolute constant `C` such that every connected Cayley graph with
`n` vertices, one of whose generators has order `m ≥ 3`, has a cycle of length at least
`(1 - C m^(-1/80)) n`. The same holds if two distinct generators of order 2 have a product of
order `m`. -/
theorem cayley_order (hM : PublishedMerging) (hD : PublishedDichotomy) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Set G),
      (mulCayley S).Connected → ∀ m : ℕ,
        ((∃ s ∈ S, orderOf s = m ∧ 3 ≤ m) ∨
          (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = m)) →
        ∃ v, ∃ w : (mulCayley S).Walk v v, w.IsCycle ∧
          (1 - C * (m : ℝ) ^ (-((1 : ℝ) / 80))) * Fintype.card G ≤ w.length := by
  classical
  obtain ⟨C, hC, h⟩ := long_cycle hM hD
  refine ⟨C, hC, ?_⟩
  intro G _ _ _ S hc m hm
  have hm1 : 1 ≤ m := by
    rcases hm with ⟨s, -, -, h3⟩ | ⟨a, -, b, -, -, -, -, rfl⟩
    · omega
    · exact orderOf_pos _
  rcases hm with ⟨s, hs, ho, h3⟩ | ⟨a, ha, b, hb, hab, ha2, hb2, ho⟩
  · have hle : mulCayley {s} ≤ mulCayley S := mulCayley_mono (by simpa using hs)
    have hs1 : s ≠ 1 := by rintro rfl; simp at ho; omega
    have hss : s ≠ s⁻¹ := by
      intro h'
      have : s ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h']; simp
      have := orderOf_le_of_pow_eq_one (by norm_num) this
      omega
    have hadj : ∀ g y, (mulCayley {s}).Adj g y ↔ y = g * s ∨ y = g * s⁻¹ := by
      intro g y
      rw [mulCayley_adj']
      constructor
      · rintro ⟨-, _, rfl, h | h⟩
        · exact Or.inl h.symm
        · right; rw [h]; group
      · rintro (rfl | rfl)
        · exact ⟨by simpa using hs1, s, rfl, Or.inl rfl⟩
        · exact ⟨by simpa using hs1, s, rfl, Or.inr (by group)⟩
    refine long_of_two_regular (h G _ hc (cayley_trans S) m) hm1 hle ?_ ?_
    · intro v
      have : (mulCayley {s}).neighborSet v = {v * s, v * s⁻¹} := by
        ext y; rw [mem_neighborSet, hadj]; simp
      rw [this, Set.ncard_pair (by simpa using hss)]
    · intro D _ hD
      obtain ⟨h1, h4⟩ := supp_nonempty_closed hD
      rw [← ho]
      exact orderOf_le_of_closed h1 s fun g hg => h4 g hg _ ((hadj _ _).2 (Or.inl rfl)).reachable
  · have hle : mulCayley {a, b} ≤ mulCayley S := mulCayley_mono (by
      rintro y (rfl | rfl) <;> assumption)
    have ha1 : a ≠ 1 := by rintro rfl; simp at ha2
    have hb1 : b ≠ 1 := by rintro rfl; simp at hb2
    have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← ha2, pow_orderOf_eq_one])
    have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← hb2, pow_orderOf_eq_one])
    have hadj : ∀ g y, (mulCayley {a, b}).Adj g y ↔ y = g * a ∨ y = g * b := by
      intro g y
      rw [mulCayley_adj']
      constructor
      · rintro ⟨-, _, rfl | rfl, h | h⟩
        · exact Or.inl h.symm
        · left; exact (eq_mul_inv_of_mul_eq h.symm).trans (by rw [hai])
        · exact Or.inr h.symm
        · right; exact (eq_mul_inv_of_mul_eq h.symm).trans (by rw [hbi])
      · rintro (rfl | rfl)
        · exact ⟨by simpa using ha1, a, by simp, Or.inl rfl⟩
        · exact ⟨by simpa using hb1, b, by simp, Or.inl rfl⟩
    refine long_of_two_regular (h G _ hc (cayley_trans S) m) hm1 hle ?_ ?_
    · intro v
      have : (mulCayley {a, b}).neighborSet v = {v * a, v * b} := by
        ext y; rw [mem_neighborSet, hadj]; simp
      rw [this, Set.ncard_pair (by simpa using hab)]
    · intro D _ hD
      obtain ⟨h1, h4⟩ := supp_nonempty_closed hD
      rw [← ho]
      refine orderOf_le_of_closed h1 (a * b) fun g hg => ?_
      rw [← mul_assoc]
      exact h4 _ (h4 g hg _ ((hadj _ _).2 (Or.inl rfl)).reachable) _
        ((hadj _ _).2 (Or.inr rfl)).reachable

end Cayley
end NearSpanning

#print axioms NearSpanning.long_cycle
#print axioms NearSpanning.cubic_girth
#print axioms NearSpanning.cayley_order
