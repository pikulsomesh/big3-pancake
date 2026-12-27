import VertexLink.TwinCount

/-! The graph of twin pairs. `π` sends each point to its pair, all pairs have two points, and two points are adjacent
exactly if their pairs are. -/

namespace VertexLink

open Finset
open Classical

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Type*} [Group G] [MulAction G V] [MulAction G V']
  {E : V → V → Prop} {E' : V' → V' → Prop} {π : V → V'} {n J J₁ : ℕ}

/-- The map to the graph of pairs. -/
structure Pairs (G : Type*) [Group G] [MulAction G V] [MulAction G V'] (E : V → V → Prop) (E' : V' → V' → Prop)
    (π : V → V') (n : ℕ) : Prop where
  eqv : ∀ (g : G) x, π (g • x) = g • π x
  adj : ∀ x y, E x y ↔ E' (π x) (π y)
  two : ∀ x', (univ.filter fun x => π x = x').card = 2
  rot : ∀ z, ∃ f, Rot E (2 * n) z f ∧ ∀ k, π (f (k + n)) = π (f k)

/-- The points whose pair is in `A`. -/
noncomputable def pre (π : V → V') (A : Finset V') : Finset V := univ.filter fun x => π x ∈ A

omit [Fintype V'] in
lemma mem_pre {A : Finset V'} {x : V} : x ∈ pre π A ↔ π x ∈ A := by simp [pre]

namespace Pairs
variable (Q : Pairs G E E' π n)
include Q

omit [Fintype V'] in
lemma card_pre (A : Finset V') : (pre π A).card = 2 * A.card := by
  have : pre π A = A.biUnion fun x' => univ.filter fun x => π x = x' := by
    ext x; simp [mem_pre]
  rw [this, card_biUnion fun x' _ y' _ hne => disjoint_left.2 fun x h h' =>
    hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2), sum_congr rfl fun x' _ => Q.two x', sum_const, smul_eq_mul,
    mul_comm]

omit [Fintype V'] in
lemma surj (x' : V') : ∃ x, π x = x' := by
  obtain ⟨x, hx⟩ := card_pos.1 (by rw [Q.two x']; norm_num : 0 < (univ.filter fun x => π x = x').card)
  exact ⟨x, (mem_filter.1 hx).2⟩

omit [Fintype V'] in
/-- Two different points of a pair are the whole pair. -/
lemma pair {x y z : V} (hxy : x ≠ y) (h : π x = π y) (hz : π z = π x) : z = x ∨ z = y := by
  have : ({x, y} : Finset V) = univ.filter fun u => π u = π x := by
    refine eq_of_subset_of_card_le (fun u hu => ?_) (by rw [Q.two, card_pair hxy])
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp [h]
  have hz : z ∈ univ.filter fun u => π u = π x := by simp [hz]
  rw [← this] at hz; simpa using hz

lemma nb_pre (x : V) : nb E x = pre π (nb E' (π x)) := by
  ext y; rw [mem_nb, mem_pre, mem_nb, Q.adj]

lemma common (x y : V) : (nb E x ∩ nb E y).card = 2 * (nb E' (π x) ∩ nb E' (π y)).card := by
  rw [← Q.card_pre, Q.nb_pre x, Q.nb_pre y]
  congr 1; ext z; simp [mem_pre]

/-- The graph of pairs is again a graph with cyclic links, of half the degree. -/
theorem surf {J₀ : ℕ} (hn : 0 < n) (H : Surf G E (2 * n) J₀ J₁)
    (hJ : ∀ x y, π x ≠ π y → ¬ E x y → (nb E x ∩ nb E y).card ≤ J) : Surf G E' n (J / 2) (J₁ / 2) := by
  have symm' : ∀ x y, E' x y → E' y x := fun x' y' h => by
    obtain ⟨x, rfl⟩ := Q.surj x'; obtain ⟨y, rfl⟩ := Q.surj y'
    exact (Q.adj _ _).1 (H.symm _ _ ((Q.adj _ _).2 h))
  have deg' : ∀ x', (univ.filter fun y => E' x' y).card = n := fun x' => by
    obtain ⟨x, rfl⟩ := Q.surj x'
    have h1 := H.deg x
    rw [Q.nb_pre, Q.card_pre] at h1
    have : (nb E' (π x)).card = n := by omega
    exact this
  exact {
    symm := symm'
    arc := {
      inv := fun g x' y' h => by
        obtain ⟨x, rfl⟩ := Q.surj x'; obtain ⟨y, rfl⟩ := Q.surj y'
        rw [← Q.eqv, ← Q.eqv, ← Q.adj]; exact H.arc.inv g _ _ ((Q.adj _ _).2 h)
      tr := fun x' y' u' v' h h' => by
        obtain ⟨x, rfl⟩ := Q.surj x'; obtain ⟨y, rfl⟩ := Q.surj y'
        obtain ⟨u, rfl⟩ := Q.surj u'; obtain ⟨v, rfl⟩ := Q.surj v'
        obtain ⟨g, h1, h2⟩ := H.arc.tr _ _ _ _ ((Q.adj _ _).2 h) ((Q.adj _ _).2 h')
        exact ⟨g, by rw [← Q.eqv, h1], by rw [← Q.eqv, h2]⟩
      out := deg'
      inn := fun x' => by
        rw [← deg' x']
        exact congrArg card (Finset.ext fun y => by simp only [mem_filter, mem_univ, true_and]; exact ⟨symm' _ _, symm' _ _⟩)
      irr := fun x' h => by
        obtain ⟨x, rfl⟩ := Q.surj x'
        exact H.arc.irr x ((Q.adj _ _).2 h)
      conn := fun N' h1 h2 => by
        obtain ⟨x', hx'⟩ := h1
        obtain ⟨x, rfl⟩ := Q.surj x'
        obtain ⟨y, hy⟩ := H.arc.conn (pre π N') ⟨x, mem_pre.2 hx'⟩ fun h => h2 (eq_univ_iff_forall.2 fun z' => by
          obtain ⟨z, rfl⟩ := Q.surj z'
          exact mem_pre.1 (h ▸ mem_univ z))
        obtain ⟨hy, z, hz, hzy⟩ := Tutte.mem_bdry.1 hy
        exact ⟨π y, Tutte.mem_bdry.2 ⟨fun h => hy (mem_pre.2 h), π z, mem_pre.1 hz, (Q.adj _ _).1 hzy⟩⟩ }
    cod₁ := fun x' y' h => by
      obtain ⟨x, rfl⟩ := Q.surj x'; obtain ⟨y, rfl⟩ := Q.surj y'
      have := H.cod₁ x y ((Q.adj _ _).2 h)
      rw [Q.common] at this; omega
    cod := fun x' y' hne h => by
      obtain ⟨x, rfl⟩ := Q.surj x'; obtain ⟨y, rfl⟩ := Q.surj y'
      have := hJ x y hne fun h' => h ((Q.adj _ _).1 h')
      rw [Q.common] at this; omega
    rot := fun z' => by
      obtain ⟨z, rfl⟩ := Q.surj z'
      obtain ⟨f, R, hf⟩ := Q.rot z
      refine ⟨fun k => π (f k), hf, fun k hk k' hk' h => ?_, fun k => (Q.adj _ _).1 (R.at' k), fun k => (Q.adj _ _).1 (R.next k)⟩
      have h1 : f k ≠ f (k + n) := fun h => by have := R.inj k (by omega) (k + n) (by omega) h; omega
      rcases Q.pair h1 (hf k).symm h.symm with h2 | h2
      · exact (R.inj k' (by omega) k (by omega) h2).symm
      · have := R.inj k' (by omega) (k + n) (by omega) h2; omega }

/-- **The condition for the forest**, from the graph of pairs: `K` contains two twins and their neighbours. -/
theorem parts_le (hn : 8 ≤ n) (h3 : n % 3 ≠ 0) (hJ : 4 * J ≤ n + 8) (hJ₁ : 4 * J₁ ≤ n + 8)
    (H : Surf G E' n J J₁) {w : V} {K : Finset V} {P : Finset (Finset V)} (hw : ∀ x, π x = π w → x ∈ K)
    (hN : nb E w ⊆ K) (hP : Parts E K P) (h2 : 2 * P.card + 3 ≤ K.card) : P.card + (2 * n + 2) ≤ K.card + 1 := by
  -- the pairs inside `K`
  let K' : Finset V' := univ.filter fun x' => ∀ x, π x = x' → x ∈ K
  have mK : ∀ {x'}, x' ∈ K' ↔ ∀ x, π x = x' → x ∈ K := fun {x'} => by simp [K']
  have sK : pre π K' ⊆ K := fun x hx => mK.1 (mem_pre.1 hx) x rfl
  -- points with all neighbours in `K`
  let iso : V → Prop := fun x => x ∉ K ∧ ∀ y, E x y → y ∈ K
  have isoπ : ∀ x, (∀ y, E x y → y ∈ K) → ∀ y', E' (π x) y' → y' ∈ K' := fun x hx y' h => by
    refine mK.2 fun y hy => ?_
    subst hy; exact hx y ((Q.adj _ _).2 h)
  let P₁ := P.filter fun C => ∃ x ∈ C, iso x
  let P₂ := P.filter fun C => ¬ ∃ x ∈ C, iso x
  have hc : P₁.card + P₂.card = P.card := card_filter_add_card_filter_not _
  let I : Finset V := (univ.filter iso)
  have hI : P₁.card ≤ I.card := by
    have : Nonempty V := ⟨w⟩
    choose! x hx using fun C (hC : C ∈ P₁) => (mem_filter.1 hC).2
    refine card_le_card_of_injOn x (fun C hC => ?_) fun C hC C' hC' h => ?_
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hx C hC).2⟩)
    · exact hP.disj C (mem_filter.1 hC).1 C' (mem_filter.1 hC').1 (x C) (hx C hC).1 (by rw [h]; exact (hx C' hC').1)
  let I' : Finset V' := I.image π
  -- half pairs of `K` count for the points without neighbours
  have hIK : 2 * I'.card + 2 * K'.card ≤ I.card + K.card := by
    have e : pre π I' ⊆ I ∪ (K \ pre π K') := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_image.1 (mem_pre.1 hx)
      obtain ⟨-, hyK, hy⟩ := mem_filter.1 hy
      by_cases hxK : x ∈ K
      · refine mem_union_right _ (mem_sdiff.2 ⟨hxK, fun h => hyK (mK.1 (mem_pre.1 h) y hxy)⟩)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, hxK, fun z hz => hy z ?_⟩)
        rw [Q.adj] at hz ⊢; rwa [hxy]
    have e1 := card_le_card e
    have e2 := card_union_le I (K \ pre π K')
    have e3 := card_sdiff_add_card_eq_card sK
    have e4 := card_le_card sK
    rw [Q.card_pre] at e1 e3 e4
    omega
  have hII : I.card ≤ 2 * I'.card := by
    rw [← Q.card_pre]
    exact card_le_card fun x hx => mem_pre.2 (mem_image_of_mem _ hx)
  -- the parts in the graph of pairs
  let P' : Finset (Finset V') := P₂.image (fun C => C.image π) ∪ I'.image fun x' => {x'}
  have out2 : ∀ C ∈ P₂, ∀ x ∈ C, ∃ y ∈ C, E x y := fun C hC x hx => by
    obtain ⟨hC, h⟩ := mem_filter.1 hC
    push Not at h
    have h1 := h x hx
    simp only [iso, not_and] at h1
    have := h1 (hP.out C hC x hx)
    push Not at this
    obtain ⟨y, hy, hyK⟩ := this
    exact ⟨y, (hP.closed C hC x hx y hy).resolve_right hyK, hy⟩
  have tw : ∀ C ∈ P₂, ∀ x ∈ C, ∀ C' ∈ P, ∀ x' ∈ C', π x = π x' → C = C' := by
    intro C hC x hx C' hC' x' hx' h
    obtain ⟨y, hy, hxy⟩ := out2 C hC x hx
    have hCP := (mem_filter.1 hC).1
    have h1 : E x' y := by rw [Q.adj, ← h, ← Q.adj]; exact hxy
    exact hP.disj C hCP C' hC' y hy ((hP.closed C' hC' x' hx' y h1).resolve_right (hP.out C hCP y hy))
  have single : ∀ x' ∈ I', ∀ C ∈ P₂, x' ∉ C.image π := by
    intro x' hx' C hC h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    obtain ⟨x, hx, hxy⟩ := mem_image.1 h
    obtain ⟨-, hyK, hy⟩ := mem_filter.1 hy
    obtain ⟨z, hz, hxz⟩ := out2 C hC x hx
    refine hP.out C (mem_filter.1 hC).1 z hz (hy z ?_)
    rw [Q.adj, ← hxy, ← Q.adj]; exact hxz
  have hP' : Parts E' K' P' := by
    refine ⟨fun C' hC' => ?_, fun C' hC' x' hx' hK => ?_, fun C' hC' C'' hC'' x' h h' => ?_, fun C' hC' x' hx' y' h => ?_⟩
    · rcases mem_union.1 hC' with h | h <;> obtain ⟨C, hC, rfl⟩ := mem_image.1 h
      · exact (hP.ne C (mem_filter.1 hC).1).image _
      · exact singleton_nonempty _
    · rcases mem_union.1 hC' with h | h <;> obtain ⟨C, hC, rfl⟩ := mem_image.1 h
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
        exact hP.out C (mem_filter.1 hC).1 x hx (mK.1 hK x rfl)
      · rw [mem_singleton] at hx'; subst hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hC
        exact (mem_filter.1 hy).2.1 (mK.1 hK y rfl)
    · rcases mem_union.1 hC' with h1 | h1 <;> rcases mem_union.1 hC'' with h2 | h2 <;>
        obtain ⟨C, hC, rfl⟩ := mem_image.1 h1 <;> obtain ⟨X, hX, rfl⟩ := mem_image.1 h2
      · obtain ⟨x, hx, e1⟩ := mem_image.1 h; obtain ⟨y, hy, e2⟩ := mem_image.1 h'
        rw [tw C hC x hx X (mem_filter.1 hX).1 y hy (e1.trans e2.symm)]
      · rw [mem_singleton] at h'; subst h'; exact absurd h (single _ hX _ hC)
      · rw [mem_singleton] at h; subst h; exact absurd h' (single _ hC _ hX)
      · rw [mem_singleton] at h h'; rw [← h, ← h']
    · rcases mem_union.1 hC' with h1 | h1 <;> obtain ⟨C, hC, rfl⟩ := mem_image.1 h1
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
        by_cases hy : y' ∈ K'
        · exact Or.inr hy
        · left
          rw [mK] at hy; push Not at hy
          obtain ⟨y, rfl, hyK⟩ := hy
          exact mem_image_of_mem _ ((hP.closed C (mem_filter.1 hC).1 x hx y ((Q.adj _ _).2 h)).resolve_right hyK)
      · rw [mem_singleton] at hx'; subst hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hC
        exact Or.inr (isoπ y (mem_filter.1 hy).2.2 y' h)
  have cI : (I'.image fun x' => ({x'} : Finset V')).card = I'.card := card_image_of_injective _ singleton_injective
  have c2 : (P₂.image fun C => C.image π).card = P₂.card := by
    refine card_image_of_injOn fun C hC C' hC' h => ?_
    obtain ⟨x, hx⟩ := hP.ne C (mem_filter.1 hC).1
    have h1 : π x ∈ C'.image π := by have h : C.image π = C'.image π := h; rw [← h]; exact mem_image_of_mem _ hx
    obtain ⟨y, hy, e⟩ := mem_image.1 h1
    exact tw C hC x hx C' (mem_filter.1 hC').1 y hy e.symm
  have cP : P'.card = P₂.card + I'.card := by
    rw [← cI, ← c2]
    refine card_union_of_disjoint (disjoint_left.2 fun X hX hX' => ?_)
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hX
    obtain ⟨x', hx', h⟩ := mem_image.1 hX'
    exact single x' hx' C hC (h ▸ mem_singleton_self x')
  have cS : I'.card ≤ (P'.filter fun C => C.card = 1).card := by
    rw [← cI]
    refine card_le_card fun X hX => mem_filter.2 ⟨mem_union_right _ hX, ?_⟩
    obtain ⟨x', -, rfl⟩ := mem_image.1 hX
    exact card_singleton _
  have w' : π w ∈ K' := mK.2 hw
  have N' : nb E' (π w) ⊆ K' := fun y' hy' => isoπ w (fun y hy => hN (mem_nb.2 hy)) y' (mem_nb.1 hy')
  have hK' := H.card_rest w' N'
  have key := H.parts_twin hn h3 hJ hJ₁ w' N' hP'
  by_contra hcon
  push Not at hcon
  have e4 := card_le_card sK
  rw [Q.card_pre] at e4
  have := key (by omega)
  omega

end Pairs
end VertexLink

#print axioms VertexLink.Pairs.parts_le
