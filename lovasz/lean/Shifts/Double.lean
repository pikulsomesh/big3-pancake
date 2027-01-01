import Shifts.Even
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Double transpositions

Let the alternating group of a set of at least five points act transitively on the vertices of a graph
so that each product of two disjoint transpositions moves each vertex to a neighbour or fixes it. Then
the graph has a Hamilton cycle, through any given edge made by such a product.

The ladder of `Shifts.Ladder` cannot start here: four points give the four-group, and the next step
fails its coset condition. Theorem 4′ takes that step.
-/

open Equiv

namespace Shifts

lemma orbit_top {G V : Type*} [Group G] [MulAction G V] [MulAction.IsPretransitive G V] (x : V) :
    MulAction.orbit (⊤ : Subgroup G) x = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  exact ⟨⟨g, trivial⟩, rfl⟩

/-! ### Five points -/

section five

/-- The elements of the alternating group on five points whose square is `1`. -/
def squares : Set (alternatingGroup (Fin 5)) := {g | g * g = 1}

lemma five_mul : ∀ g h : alternatingGroup (Fin 5), ((g : Perm (Fin 5)) 4 = 4 ∧ g * g = 1) →
    ((h : Perm (Fin 5)) 4 = 4 ∧ h * h = 1) → (g * h) * (g * h) = 1 := by
  decide +kernel

lemma five_cos : ∀ k : alternatingGroup (Fin 5), (k : Perm (Fin 5)) 4 ≠ 4 →
    ∃ h : alternatingGroup (Fin 5), ((h : Perm (Fin 5)) 4 = 4 ∧ h * h = 1) ∧ (h * k) * (h * k) = 1 := by
  decide +kernel

lemma five_conj : ∀ r : alternatingGroup (Fin 5), r * r = 1 →
    ∃ m : alternatingGroup (Fin 5), ((m * r * m⁻¹ : alternatingGroup (Fin 5)) : Perm (Fin 5)) 4 = 4 := by
  decide +kernel

lemma five_moves : ∃ k : alternatingGroup (Fin 5), (k : Perm (Fin 5)) 4 ≠ 4 := by
  decide +kernel

/-- The square roots of `1` that fix the last point: the four-group. -/
def four : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {g | (g : Perm (Fin 5)) 4 = 4 ∧ g * g = 1}
  one_mem' := ⟨rfl, mul_one 1⟩
  mul_mem' := fun {g h} hg hh => ⟨by
    show (g : Perm (Fin 5)) ((h : Perm (Fin 5)) 4) = 4
    rw [hh.1, hg.1], five_mul g h hg hh⟩
  inv_mem' := fun {g} hg => by
    have : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg.2
    rw [this]; exact hg

/-- Tours for five points, whatever the action is. -/
theorem squares_allEdges {V : Type*} [Finite V] [MulAction (alternatingGroup (Fin 5)) V]
    [MulAction.IsPretransitive (alternatingGroup (Fin 5)) V] : AllEdges squares V := by
  have hS1 : (1 : alternatingGroup (Fin 5)) ∈ squares := mul_one 1
  have hS : ∀ s ∈ squares, s⁻¹ ∈ squares := by
    intro s hs
    rw [inv_eq_of_mul_eq_one_left (show s * s = 1 from hs)]; exact hs
  have hconj : ∀ g, ∀ s ∈ squares, g * s * g⁻¹ ∈ squares := by
    intro g s hs
    show g * s * g⁻¹ * (g * s * g⁻¹) = 1
    have hs : s * s = 1 := hs
    calc g * s * g⁻¹ * (g * s * g⁻¹) = g * (s * s) * g⁻¹ := by group
      _ = 1 := by rw [hs]; group
  let M : Subgroup (alternatingGroup (Fin 5)) :=
    { carrier := {g | (g : Perm (Fin 5)) 4 = 4}
      one_mem' := rfl
      mul_mem' := fun {g h} hg hh => by
        show (g : Perm (Fin 5)) ((h : Perm (Fin 5)) 4) = 4
        rw [show (h : Perm (Fin 5)) 4 = 4 from hh]; exact hg
      inv_mem' := fun {g} hg => (Perm.inv_eq_iff_eq).2 (Eq.symm hg) }
  have hmem : ∀ k ∈ four, k ∈ squares := fun k hk => hk.2
  intro x r hr hrx
  obtain ⟨m, hm⟩ := five_conj r hr
  obtain ⟨σ, s1, s2⟩ := tour_of_parts (S := squares) (H := four) (M := M) (V := V) hS1 hS hconj
    (fun g hg => hg.1)
    (fun h => by
      obtain ⟨k, hk⟩ := five_moves
      exact hk (show k ∈ M from h ▸ Subgroup.mem_top k))
    (fun m hm h hh => ⟨M.mul_mem (M.mul_mem hm (show h ∈ M from hh.1)) (M.inv_mem hm), hconj m h hh.2⟩)
    (fun s hs hsM => Or.inl ⟨hsM, hs⟩)
    (fun k hk => Subgroup.subset_closure ⟨hk.2, hk⟩)
    (.of_subset hS1 hmem)
    (fun k hk => by
      obtain ⟨h, hh, e⟩ := five_cos k hk
      exact ⟨h * k, e, h, hh, rfl⟩)
    (x := m • x) (r := m * r * m⁻¹) (hconj m r hr) ⟨hm, hconj m r hr⟩ (by
      simp only [mul_smul, inv_smul_smul]
      exact fun h => hrx (MulAction.injective m h))
  rw [← orbit_top (G := alternatingGroup (Fin 5)) x] at s1
  have s1' := s1.move hconj (Subgroup.mem_top m⁻¹)
  rw [orbit_top (G := alternatingGroup (Fin 5)) x] at s1'
  refine ⟨_, s1', ?_⟩
  show m⁻¹ • σ (m⁻¹⁻¹ • x) = r • x
  rw [inv_inv, s2]; simp only [mul_smul, inv_smul_smul]

end five

/-! ### All larger sets -/

section all
variable {α : Type*} [DecidableEq α]

/-- The products of two disjoint transpositions, and `1`. -/
def doubles (α : Type*) [DecidableEq α] : Set (Perm α) :=
  {g | g = 1 ∨ ∃ a b c d : α, [a, b, c, d].Nodup ∧ g = swap a b * swap c d}

lemma double_comm {a b c d : α} (h : [a, b, c, d].Nodup) :
    swap a b * swap c d = swap c d * swap a b := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  rw [Equiv.mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (Ne.symm h.1.2.1) (Ne.symm h.2.1.1),
    swap_apply_of_ne_of_ne (Ne.symm h.1.2.2) (Ne.symm h.2.1.2)]

lemma doubles_inv : ∀ s ∈ doubles α, s⁻¹ ∈ doubles α := by
  rintro s (rfl | ⟨a, b, c, d, h, rfl⟩)
  · exact Or.inl inv_one
  · refine Or.inr ⟨a, b, c, d, h, ?_⟩
    rw [mul_inv_rev, swap_inv, swap_inv, double_comm h]

lemma doubles_conj : ∀ g : Perm α, ∀ s ∈ doubles α, g * s * g⁻¹ ∈ doubles α := by
  rintro g s (rfl | ⟨a, b, c, d, h, rfl⟩)
  · exact Or.inl (by simp)
  · refine Or.inr ⟨g a, g b, g c, g d, by simpa using h.map g.injective, ?_⟩
    have e : g * (swap a b * swap c d) * g⁻¹ = (g * swap a b * g⁻¹) * (g * swap c d * g⁻¹) := by
      group
    rw [e, Equiv.mul_swap_eq_swap_mul, Equiv.mul_swap_eq_swap_mul, mul_inv_cancel_right,
      mul_inv_cancel_right]

variable [Fintype α]

lemma doubles_even : ∀ s ∈ doubles α, s ∈ alternatingGroup α := by
  rintro s (rfl | ⟨a, b, c, d, h, rfl⟩)
  · exact one_mem _
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at h
    rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap h.1.1, Perm.sign_swap h.2.2]; rfl

lemma doubles_card : ∀ s ∈ doubles α, s.support.card ≤ 4 := by
  rintro s (rfl | ⟨a, b, c, d, h, rfl⟩)
  · simp
  · refine (Finset.card_le_card (Perm.support_mul_le _ _)).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at h
    rw [Perm.card_support_swap h.1.1, Perm.card_support_swap h.2.2]

lemma five_double : ∀ g : alternatingGroup (Fin 5), g * g = 1 → (g : Perm (Fin 5)) = 1 ∨
    ∃ a b c d : Fin 5, [a, b, c, d].Nodup ∧ (g : Perm (Fin 5)) = swap a b * swap c d := by
  decide +kernel

omit [Fintype α] in
lemma via_swap (ι : Fin 5 ↪ α) (a b : Fin 5) :
    Perm.viaEmbeddingHom ι (swap a b) = swap (ι a) (ι b) := by
  ext x
  rw [Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨y, rfl⟩ := hx
    rw [Perm.viaEmbedding_apply, ι.injective.swap_apply]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx, swap_apply_of_ne_of_ne]
    · rintro rfl; exact hx ⟨a, rfl⟩
    · rintro rfl; exact hx ⟨b, rfl⟩

lemma via_sign (ι : Fin 5 ↪ α) (g : Perm (Fin 5)) :
    Perm.sign (Perm.viaEmbeddingHom ι g) = Perm.sign g := by
  classical
  rw [Perm.viaEmbeddingHom_apply, Perm.viaEmbedding]
  convert Perm.sign_extendDomain g (ofInjective ι.1 ι.2)

/-- The alternating group on five of the points. -/
noncomputable def viaFive (ι : Fin 5 ↪ α) : alternatingGroup (Fin 5) →* Perm α :=
  (Perm.viaEmbeddingHom ι).comp (alternatingGroup (Fin 5)).subtype

lemma viaFive_range (ι : Fin 5 ↪ α) : (viaFive ι).range = evenFix (Finset.univ.map ι) := by
  ext g
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun x hx => Perm.viaEmbedding_apply_of_notMem _ _ _ fun h => hx ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := h
      exact Finset.mem_map_of_mem ι (Finset.mem_univ y)
    · exact Perm.mem_alternatingGroup.2
        ((via_sign ι g).trans (Perm.mem_alternatingGroup.1 g.2))
  · rintro ⟨hg, hs⟩
    have h1 : ∀ x, ∃ y, ι y = g (ι x) := fun x => by
      obtain ⟨y, -, h⟩ := Finset.mem_map.1 (apply_mem hg (Finset.mem_map_of_mem ι (Finset.mem_univ x)))
      exact ⟨y, h⟩
    have h2 : ∀ x, ∃ y, ι y = g⁻¹ (ι x) := fun x => by
      obtain ⟨y, -, h⟩ := Finset.mem_map.1
        (apply_mem (inv_mem hg) (Finset.mem_map_of_mem ι (Finset.mem_univ x)))
      exact ⟨y, h⟩
    choose f hf using h1
    choose f' hf' using h2
    let g' : Perm (Fin 5) := ⟨f, f', fun x => ι.injective (by rw [hf', hf]; exact g.symm_apply_apply _),
      fun x => ι.injective (by rw [hf, hf']; exact g.apply_symm_apply _)⟩
    have e : Perm.viaEmbeddingHom ι g' = g := by
      ext x
      rw [Perm.viaEmbeddingHom_apply]
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := hx
        rw [Perm.viaEmbedding_apply]; exact hf y
      · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
        refine (hg x fun h => hx ?_).symm
        obtain ⟨y, -, h⟩ := Finset.mem_map.1 h
        exact ⟨y, h⟩
    exact ⟨⟨g', by rw [Perm.mem_alternatingGroup, ← via_sign ι, e]; exact hs⟩, e⟩

omit [Fintype α] in
lemma viaFive_doubles (ι : Fin 5 ↪ α) : viaFive ι ⁻¹' doubles α = squares := by
  have hinj : Function.Injective (viaFive ι) :=
    (Perm.viaEmbeddingHom_injective ι).comp Subtype.val_injective
  ext g
  constructor
  · rintro (h | ⟨a, b, c, d, h, e⟩)
    · have : g = 1 := hinj (h.trans (map_one _).symm)
      rw [this]; exact mul_one 1
    · refine hinj ?_
      rw [map_mul, map_one, e]
      calc swap a b * swap c d * (swap a b * swap c d)
          = swap a b * swap c d * (swap c d * swap a b) := by rw [double_comm h]
        _ = swap a b * (swap c d * swap c d) * swap a b := by simp only [mul_assoc]
        _ = 1 := by rw [swap_mul_self, mul_one, swap_mul_self]
  · intro h
    rcases five_double g h with h | ⟨a, b, c, d, hn, e⟩
    · left
      show Perm.viaEmbeddingHom ι (g : Perm (Fin 5)) = 1
      rw [h, map_one]
    · refine Or.inr ⟨ι a, ι b, ι c, ι d, by simpa using hn.map ι.injective, ?_⟩
      show Perm.viaEmbeddingHom ι (g : Perm (Fin 5)) = _
      rw [e, map_mul, via_swap, via_swap]

/-- **Every edge.** The alternating group of at least five points, with double transpositions, acting
on any finite set. -/
theorem doubles_allEdges (h5 : 5 ≤ Fintype.card α) {X : Type*} [Finite X]
    [MulAction (alternatingGroup α) X] [MulAction.IsPretransitive (alternatingGroup α) X] :
    AllEdges {s : alternatingGroup α | (s : Perm α) ∈ doubles α} X ∧
      Subgroup.closure {s : alternatingGroup α | (s : Perm α) ∈ doubles α} = ⊤ := by
  obtain ⟨ι⟩ : Nonempty (Fin 5 ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have h1 : (1 : Perm α) ∈ doubles α := Or.inl rfl
  have hbottom : ∀ (V : Type _) [Finite V] [MulAction (Perm α) V],
      EdgeFull (doubles α) (evenFix (Finset.univ.map ι)) V := by
    intro V _ _
    rw [← viaFive_range]
    refine edgeFull_range (viaFive ι) fun A _ _ _ i _ _ => ?_
    rw [viaFive_doubles]; exact squares_allEdges
  let σ : Perm α := swap (ι 0) (ι 1) * swap (ι 2) (ι 3)
  have hσ : σ ∈ doubles α :=
    Or.inr ⟨ι 0, ι 1, ι 2, ι 3, by simp, rfl⟩
  have hin : ∀ a, ι a ∈ Finset.univ.map ι := fun a => Finset.mem_map_of_mem ι (Finset.mem_univ a)
  have hσA : σ ∈ fixOut (Finset.univ.map ι) :=
    mul_mem (swap_mem (hin 0) (hin 1)) (swap_mem (hin 2) (hin 3))
  have hσ1 : σ ≠ 1 := by
    intro h
    have h2 : σ (ι 0) = ι 0 := by rw [h]; rfl
    have h3 : σ (ι 0) = ι 1 := by
      show swap (ι 0) (ι 1) (swap (ι 2) (ι 3) (ι 0)) = ι 1
      rw [swap_apply_of_ne_of_ne (ι.injective.ne (by decide)) (ι.injective.ne (by decide)),
        swap_apply_left]
    exact absurd (ι.injective (h2.symm.trans h3)) (by decide)
  have hgen := gen_of_edgeFull (hbottom (Perm α)) ⟨σ, hσ, ⟨hσA, doubles_even _ hσ⟩, hσ1⟩
  have hup : ∀ (V : Type _) [Finite V] [MulAction (Perm α) V],
      alternatingGroup α ≤ Subgroup.closure (doubles α ∩ alternatingGroup α) ∧
        EdgeFull (doubles α) (alternatingGroup α) V := by
    intro V _ _
    have hcard : (Finset.univ.map ι).card = 5 := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have := even_up h1 doubles_inv doubles_conj doubles_even (by omega)
      (fun s hs => (doubles_card s hs).trans (by omega)) hσ hσA hσ1 hgen (hbottom V) Finset.univ
      (Finset.subset_univ _)
    rwa [evenFix_univ] at this
  exact ⟨even_allEdges fun L => (hup (Perm α ⧸ L)).2, closure_subtype (hup (Perm α)).1⟩

/-- **Theorem 13.** Let the alternating group of at least five points act transitively on the vertices
of a graph with at least three vertices, and suppose that each product of two disjoint transpositions
moves each vertex to a neighbour or fixes it. The graph has a Hamilton cycle, and every edge from `x`
to `r • x` with `r` such a product is on one. -/
theorem double_transpositions (h5 : 5 ≤ Fintype.card α) {X : Type*} [Fintype X] [DecidableEq X]
    [MulAction (alternatingGroup α) X] [MulAction.IsPretransitive (alternatingGroup α) X]
    (h3 : 3 ≤ Fintype.card X) {Γ : SimpleGraph X}
    (hadj : ∀ s : alternatingGroup α, (s : Perm α).cycleType = {2, 2} →
      ∀ x : X, s • x = x ∨ Γ.Adj x (s • x)) :
    Γ.IsHamiltonian ∧ ∀ r : alternatingGroup α, (r : Perm α).cycleType = {2, 2} →
      ∀ x : X, r • x ≠ x → ∃ p : Γ.Walk x x, p.IsHamiltonianCycle ∧ s(x, r • x) ∈ p.edges := by
  classical
  obtain ⟨hfull, hgen⟩ := doubles_allEdges h5 (X := X)
  have hadj' : ∀ s ∈ {s : alternatingGroup α | (s : Perm α) ∈ doubles α}, ∀ x : X,
      s • x = x ∨ Γ.Adj x (s • x) := by
    rintro s (hs | ⟨a, b, c, d, h, e⟩) x
    · rw [show s = 1 from Subtype.ext hs]; exact Or.inl (one_smul _ x)
    · exact hadj s (by rw [e, Perm.cycleType_swap_mul_swap_of_nodup h]) x
  refine ⟨hfull.isHamiltonian h3 hadj' ?_, fun r hr x hx => hfull.cycle h3 hadj' ?_ hx⟩
  · by_contra hc
    push Not at hc
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card X)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (alternatingGroup α) x y
    have hle : (⊤ : Subgroup (alternatingGroup α)) ≤ MulAction.stabilizer _ x := by
      rw [← hgen, Subgroup.closure_le]
      exact fun s hs => hc s hs x
    exact hxy (hle (Subgroup.mem_top g)).symm
  · -- `r` is conjugate to some product of two disjoint transpositions
    obtain ⟨ι⟩ : Nonempty (Fin 5 ↪ α) :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    have hn : [ι 0, ι 1, ι 2, ι 3].Nodup := by simp
    have hσ : swap (ι 0) (ι 1) * swap (ι 2) (ι 3) ∈ doubles α := Or.inr ⟨_, _, _, _, hn, rfl⟩
    obtain ⟨g, hg⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2 ((Perm.cycleType_swap_mul_swap_of_nodup hn).trans hr.symm))
    show (r : Perm α) ∈ doubles α
    rw [← hg]; exact doubles_conj g _ hσ

end all

end Shifts

#print axioms Shifts.double_transpositions
