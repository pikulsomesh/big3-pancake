import Obstructions.CliqueBlocks

/-!
# Hamilton cycle, or every comb inequality (Corollary 4)

* `blocks_of_small_cut`: a nontrivial cut with only `d` edges divides a vertex-transitive graph
  into `d`-cliques.
* `hamiltonian_or_combs`: a connected vertex-transitive graph of valency `d ≥ 3` has a Hamilton
  cycle or satisfies every comb inequality with equal weights. For `d ≥ 5` this uses the theorem of
  van den Heuvel and Jackson as an explicit hypothesis.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SymmetryCuts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma posimodular (A B : Finset V) :
    cut G (A \ B) + cut G (B \ A) ≤ cut G A + cut G B := by
  have h := submodular (G := G) A Bᶜ
  have h1 : A ∩ Bᶜ = A \ B := by ext; simp
  have h2 : A ∪ Bᶜ = (B \ A)ᶜ := by ext; simp; tauto
  rw [h1, h2, cut_compl, cut_compl] at h
  exact h

lemma cut_singleton {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) : cut G {v} = d := by
  have h := sum_adj hd v
  rw [← Finset.sum_add_sum_compl {v}] at h
  simp only [Finset.sum_singleton, SimpleGraph.irrefl, ite_false, zero_add] at h
  simpa only [cut, e, Finset.sum_singleton] using h

/-- A cut with `d` edges and at least two vertices on each side divides the graph into cliques of
`d` vertices, each vertex having exactly one neighbour outside its clique. -/
theorem blocks_of_small_cut {d : ℕ} (hd3 : 3 ≤ d) (hc : G.Connected)
    (hd : G.IsRegularOfDegree d) (ht : VertexTransitive G)
    (h : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ cut G S = d) :
    ∃ (K : Finset (Finset V)) (cl : V → K), CliqueBlocks.Blocks G cl ∧
      ∀ k, Nat.card {v // cl v = k} = d := by
  classical
  let F : Finset (Finset V) := univ.filter fun S => 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ cut G S = d
  obtain ⟨A, hA, hmin⟩ := F.exists_min_image (fun S => S.card) (by
    obtain ⟨S, hS⟩ := h; exact ⟨S, by simpa [F] using hS⟩)
  obtain ⟨a1, a2, a3⟩ : 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧ cut G A = d := by simpa [F] using hA
  have small : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → cut G S = d → A.card ≤ S.card :=
    fun S x y z => hmin S (by simp [F, x, y, z])
  have hhalf : A.card ≤ Aᶜ.card := small _ a2 (by rwa [compl_compl]) (by rw [cut_compl, a3])
  have hn : A.card + Aᶜ.card = Fintype.card V := card_add_card_compl A
  have ne_univ : ∀ S : Finset V, S.card < Fintype.card V → S ≠ univ := by
    rintro S hS rfl; simp at hS
  -- proper nonempty subsets of a translate with `d` edges leaving are single vertices
  have single : ∀ S : Finset V, S.card < A.card → cut G S = d → S.card ≤ 1 := by
    intro S h1 h2
    by_contra h3
    have h4 := card_add_card_compl S
    have := small S (by omega) (by omega) h2
    omega
  have hblock : ∀ g : G ≃g G, (A ∩ A.image g).Nonempty → A.image g = A := by
    intro g hne
    by_contra hneq
    have hci : (A.image g).card = A.card := card_image_of_injective A g.injective
    have i1 := card_union_add_card_inter A (A.image g)
    have i2 := card_inter_add_card_sdiff A (A.image g)
    have i3 := card_inter_add_card_sdiff (A.image g) A
    rw [inter_comm] at i3
    have hpos := hne.card_pos
    have hlt : (A ∩ A.image g).card < A.card := by
      refine lt_of_le_of_ne (card_le_card inter_subset_left) fun h => hneq ?_
      have h6 : A ∩ A.image g = A := eq_of_subset_of_card_le inter_subset_left h.ge
      have h7 : A ⊆ A.image g := fun x hx => (mem_inter.1 (h6.symm ▸ hx : x ∈ A ∩ A.image g)).2
      exact (eq_of_subset_of_card_le h7 hci.le).symm
    have m1 := mader hc hd ht hne (ne_univ _ (by omega))
    have m2 := mader hc hd ht (S := A ∪ A.image g) (card_pos.1 (by omega)) (ne_univ _ (by omega))
    have m3 := mader hc hd ht (S := A \ A.image g) (card_pos.1 (by omega)) (ne_univ _ (by omega))
    have m4 := mader hc hd ht (S := A.image g \ A) (card_pos.1 (by omega)) (ne_univ _ (by omega))
    have s1 := submodular (G := G) A (A.image g)
    have s2 := posimodular (G := G) A (A.image g)
    rw [cut_image, a3] at s1 s2
    have c1 := single _ hlt (by omega)
    have c2 := single (A \ A.image g) (by omega) (by omega)
    obtain ⟨x, y, -, hxy⟩ := card_eq_two.1 (by omega : A.card = 2)
    have hx : A ∩ {x} = {x} := by rw [hxy]; ext; simp
    have hy : A \ {x} = A \ {x} := rfl
    have s := cut_split (G := G) {x} A
    have q : (A \ {x}).card = 1 := by
      have := card_inter_add_card_sdiff A {x}; rw [hx, card_singleton] at this; omega
    obtain ⟨z, hz⟩ := card_eq_one.1 q
    rw [hx, hz, cut_singleton hd, cut_singleton hd, a3] at s
    have := e_singleton_le (G := G) x z
    omega
  let out : V → ℕ := fun u => ∑ v ∈ Aᶜ, if G.Adj u v then 1 else 0
  have hout : ∀ u ∈ A, ∀ w ∈ A, out u = out w := by
    intro u hu w hw
    obtain ⟨g, hg⟩ := ht u w
    have hgA := hblock g ⟨w, mem_inter.2 ⟨hw, mem_image.2 ⟨u, hu, hg⟩⟩⟩
    simp only [out]
    refine Finset.sum_bij (fun v _ => g v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [mem_compl] at hv ⊢
      rw [← hgA]; simpa using hv
    · intro a _ b _ h; exact g.injective h
    · intro b hb
      refine ⟨g.symm b, ?_, by simp⟩
      simp only [mem_compl] at hb ⊢
      intro h; apply hb; rw [← hgA]; exact mem_image.2 ⟨_, h, by simp⟩
    · intro v _
      have : G.Adj (g u) (g v) ↔ G.Adj u v := g.map_rel_iff
      rw [← hg]; simp only [this]
  have hsplit : ∀ a ∈ A, d = out a + ((A.erase a).filter fun v => G.Adj a v).card := by
    intro a ha
    rw [← sum_adj hd a, ← Finset.sum_add_sum_compl A, add_comm, ← Finset.add_sum_erase _ _ ha,
      Finset.card_filter]
    simp [out]
  have hcutA : ∀ a ∈ A, d = A.card * out a := by
    intro a ha
    rw [← a3]; unfold cut e
    rw [Finset.sum_congr rfl (fun u hu => hout u hu a ha)]; simp
  have hle : ∀ a ∈ A, ((A.erase a).filter fun v => G.Adj a v).card ≤ A.card - 1 := by
    intro a ha; rw [← card_erase_of_mem ha]; exact card_filter_le _ _
  have hone : ∀ a ∈ A, out a = 1 ∧ A.card = d := by
    intro a ha
    have h1 := hcutA a ha
    have h2 := hsplit a ha
    have h3 := hle a ha
    have ho : out a = 1 := by
      rcases Nat.lt_or_ge (out a) 2 with h4 | h4
      · have : out a ≠ 0 := by intro h5; rw [h5] at h1; omega
        omega
      · exfalso
        obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le h4
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le a1
        rw [ht', hm] at h1
        rw [hm] at h3
        rw [ht'] at h2
        have : (2 + m) * (2 + t) = 4 + 2 * m + 2 * t + m * t := by ring
        rw [this] at h1
        generalize m * t = z at *
        omega
    exact ⟨ho, by rw [ho] at h1; omega⟩
  have hcl : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨h1, h2⟩ := hone a ha
    have h3 := hsplit a ha
    have h4 : (A.erase a).filter (fun v => G.Adj a v) = A.erase a := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [card_erase_of_mem ha]; omega
    have : b ∈ (A.erase a).filter fun v => G.Adj a v := by rw [h4]; simp [hb, hab.symm]
    exact (mem_filter.1 this).2
  have hext : ∀ a ∈ A, ∃! w, G.Adj a w ∧ w ∉ A := by
    intro a ha
    have h1 := (hone a ha).1
    have h2 : (Aᶜ.filter fun v => G.Adj a v).card = 1 := by rw [Finset.card_filter]; exact h1
    obtain ⟨w, hw⟩ := card_eq_one.1 h2
    have hiff : ∀ x, x ∈ Aᶜ.filter (fun v => G.Adj a v) ↔ x = w := fun x => by rw [hw]; simp
    refine ⟨w, ?_, fun y hy => (hiff y).1 (by simp [hy.1, hy.2])⟩
    have := (hiff w).2 rfl
    simp at this; exact ⟨this.2, this.1⟩
  -- the blocks are the translates of A
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.1 (by omega)
  have htr : ∀ v, ∃ g : G ≃g G, v ∈ A.image g := fun v => by
    obtain ⟨g, hg⟩ := ht a0 v; exact ⟨g, mem_image.2 ⟨a0, ha0, hg⟩⟩
  have huniq : ∀ (g h : G ≃g G) v, v ∈ A.image g → v ∈ A.image h → A.image g = A.image h := by
    intro g h v hg hh
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    obtain ⟨y, hy, hxy⟩ := mem_image.1 hh
    have h1 := hblock (h.trans g.symm) ⟨x, mem_inter.2 ⟨hx, mem_image.2 ⟨y, hy, by
      simp [RelIso.trans_apply, hxy]⟩⟩⟩
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
      rw [← h1] at hu
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
      exact mem_image.2 ⟨w, hw, by simp [RelIso.trans_apply]⟩
    · intro hz
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
      have : (h.trans g.symm) u ∈ A := by rw [← h1]; exact mem_image.2 ⟨u, hu, rfl⟩
      exact mem_image.2 ⟨_, this, by simp [RelIso.trans_apply]⟩
  let K : Finset (Finset V) := univ.filter fun B => ∃ g : G ≃g G, B = A.image g
  choose γ hγ using htr
  let cl : V → K := fun v => ⟨A.image (γ v), by simp only [K, mem_filter, mem_univ, true_and]; exact ⟨γ v, rfl⟩⟩
  have hmem : ∀ (g : G ≃g G) v, v ∈ A.image g ↔ (cl v).1 = A.image g := fun g v =>
    ⟨fun h => huniq _ _ v (hγ v) h, fun h => h ▸ hγ v⟩
  have hsame : ∀ u v, cl v = cl u ↔ v ∈ A.image (γ u) := fun u v => by
    rw [hmem, Subtype.ext_iff]
  refine ⟨K, cl, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨g, rfl⟩ : ∃ g : G ≃g G, B = A.image g := by simpa [K] using hB
    exact ⟨g a0, Subtype.ext ((hmem g _).1 (mem_image.2 ⟨a0, ha0, rfl⟩))⟩
  · intro u v huv h
    obtain ⟨x, hx, hxu⟩ := mem_image.1 (hγ v)
    obtain ⟨y, hy, hyu⟩ := mem_image.1 ((hsame v u).1 h)
    rw [← hxu, ← hyu] at huv ⊢
    exact (γ v).map_rel_iff.2 (hcl y hy x hx fun h => huv (by rw [h]))
  · intro v
    obtain ⟨x, hx, hxv⟩ := mem_image.1 (hγ v)
    obtain ⟨w, ⟨w1, w2⟩, w3⟩ := hext x hx
    have hout : ∀ y, cl (γ v y) ≠ cl v ↔ y ∉ A := fun y => by
      rw [Ne, hsame]; simp
    refine ⟨γ v w, ⟨?_, (hout w).2 w2⟩, fun y ⟨y1, y2⟩ => ?_⟩
    · nth_rewrite 1 [← hxv]; exact (γ v).map_rel_iff.2 w1
    · obtain ⟨z, rfl⟩ := (γ v).surjective y
      have y1' : G.Adj (γ v x) (γ v z) := by rw [hxv]; exact y1
      rw [w3 z ⟨(γ v).map_rel_iff.1 y1', (hout z).1 y2⟩]
  · rintro ⟨B, hB⟩
    obtain ⟨g, rfl⟩ : ∃ g : G ≃g G, B = A.image g := by simpa [K] using hB
    have : univ.filter (fun v => cl v = ⟨A.image g, hB⟩) = A.image g := by
      ext v; simp only [mem_filter, mem_univ, true_and]; rw [hmem, Subtype.ext_iff]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, this,
      card_image_of_injective A g.injective]
    exact (hone a0 ha0).2

/-- **Published theorem, used as a hypothesis and not proved here** (van den Heuvel and Jackson,
J. Combin. Theory Ser. B 77, 1999). A connected vertex-transitive graph of valency `d ≥ 4` with a
cut of fewer than `(8d - 12)/5` edges and at least two vertices on each side has a Hamilton
cycle. -/
def SmallCutTheorem (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), 4 ≤ d → G.Connected →
    G.IsRegularOfDegree d → VertexTransitive G →
    (∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ 5 * cut G S + 12 < 8 * d) →
    ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle

/-- **Corollary 4.** A connected vertex-transitive graph of valency `d ≥ 3` has a Hamilton cycle, or
weight `2/d` on every edge satisfies every comb inequality. -/
theorem hamiltonian_or_combs (hHJ : SmallCutTheorem V) {d : ℕ} (hd3 : 3 ≤ d) (hc : G.Connected)
    (hd : G.IsRegularOfDegree d) (ht : VertexTransitive G) :
    (∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle) ∨
    ∀ k, 3 ≤ k → ∀ (H : Finset V) (T : Fin k → Finset V),
      (∀ i j, i ≠ j → Disjoint (T i) (T j)) → (∀ i, (T i ∩ H).Nonempty) →
      (∀ i, (T i \ H).Nonempty) →
      (3 * k + 1 : ℚ) ≤ (2 / d : ℚ) * (cut G H + ∑ i, cut G (T i) : ℕ) := by
  classical
  rcases Nat.eq_or_lt_of_le hd3 with rfl | hd4
  · exact Or.inr fun k hk H T a b c => by exact_mod_cast comb_cubic hc hd ht hk H T a b c
  by_cases h1 : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ 5 * cut G S + 12 < 8 * d
  · exact Or.inl (hHJ G d hd4 hc hd ht h1)
  by_cases h2 : ∃ S : Finset V, 2 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧ cut G S = d
  · left
    have h4 : d = 4 := by
      obtain ⟨S, s1, s2, s3⟩ := h2
      by_contra h
      exact h1 ⟨S, s1, s2, by omega⟩
    obtain ⟨K, cl, B, hB⟩ := blocks_of_small_cut hd3 hc hd ht h2
    obtain ⟨S, s1, s2, -⟩ := h2
    have := card_add_card_compl S
    exact CliqueBlocks.hamiltonian_of_even hc B (by omega) fun k => by rw [hB, h4]; decide
  · refine Or.inr fun k hk H T a b c => comb_general hd4 hc hd ht (fun S s1 s2 => ?_) hk H T a b c
    have hm := mader hc hd ht (S := S) (card_pos.1 (by omega)) fun h => by simp [h] at s2
    have n1 : ¬ (5 * cut G S + 12 < 8 * d) := fun h => h1 ⟨S, s1, s2, h⟩
    have n2 : cut G S ≠ d := fun h => h2 ⟨S, s1, s2, h⟩
    omega

end SymmetryCuts

#print axioms SymmetryCuts.blocks_of_small_cut
#print axioms SymmetryCuts.hamiltonian_or_combs
