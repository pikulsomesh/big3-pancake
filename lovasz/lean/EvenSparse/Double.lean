import EvenSparse.Count

/-! Lines and points that are doubled: over each line `t` there are two triples of vertices, over a point
one or two vertices, and a vertex consists of one or two points. The tree lemma for such a system. -/

namespace EvenSparse

open Finset Classical

attribute [-instance] Subtype.instDecidableEq

universe u

/-- `X` are the special points, `pts v` the points of the vertex `v`. A point `p` has two vertices if
`β p ≠ p`; these are the vertices of `β p`, too. The line `(t, σ)` has the vertex `vt t σ p` at `p`. -/
structure Dbl {Pt Ln V : Type u} [Fintype Pt] [Fintype Ln] [Fintype V] (tr₀ : Ln → Finset Pt) (X : Finset Pt)
    (β : Pt → Pt) (pts : V → Finset Pt) (vt : Ln → Bool → Pt → V) (M B : ℕ) : Prop where
  card3 : ∀ t, (tr₀ t).card = 3
  deg : ∀ p, (univ.filter fun t => p ∈ tr₀ t).card = M
  two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr₀ t ∧ q ∈ tr₀ t).card ≤ 2
  cut₀ : ∀ C : Finset Pt, M ≤ 100 * C.card → M ≤ 100 * Cᶜ.card →
    M * M ≤ 200 * (univ.filter fun t => (∃ p ∈ tr₀ t, p ∈ C) ∧ ∃ p ∈ tr₀ t, p ∉ C).card
  big : 2 * M + X.card ≤ Fintype.card Pt
  ne : ∀ v, (pts v).Nonempty
  off : ∀ v, ∀ p ∈ pts v, p ∉ X
  eq : ∀ v, ∀ p ∈ pts v, pts v = {p, β p}
  mem : ∀ t, Disjoint (tr₀ t) X → ∀ σ, ∀ p ∈ tr₀ t, p ∈ pts (vt t σ p)
  all : ∀ t, Disjoint (tr₀ t) X → ∀ p ∈ tr₀ t, ∀ v, p ∈ pts v → ∃ σ, vt t σ p = v
  circ : ∀ v w p, p ∈ pts v → p ∈ pts w → β p = p → v = w
  swap : ∀ t, Disjoint (tr₀ t) X → ∀ p ∈ tr₀ t, β p ≠ p → vt t true p ≠ vt t false p
  dis : ∀ t, Disjoint (tr₀ t) X → ∀ σ, ∀ p ∈ tr₀ t, ∀ q ∈ tr₀ t, p ≠ q → vt t σ p ≠ vt t σ q
  few : (univ.filter fun t => Disjoint (tr₀ t) X ∧ ∀ q ∈ tr₀ t, β q ≠ q).card ≤ B * M

section
variable {Pt Ln V : Type u} [Fintype Pt] [Fintype Ln] [Fintype V] {tr₀ : Ln → Finset Pt} {X : Finset Pt}
  {β : Pt → Pt} {pts : V → Finset Pt} {vt : Ln → Bool → Pt → V} {M B : ℕ}
  (N : Dbl tr₀ X β pts vt M B)

/-- The triples of vertices. -/
noncomputable def dtr (tr₀ : Ln → Finset Pt) (X : Finset Pt) (vt : Ln → Bool → Pt → V)
    (t : {t : Ln // Disjoint (tr₀ t) X} × Bool) : Finset V := (tr₀ t.1.1).image (vt t.1.1 t.2)

include N

lemma Dbl.mem_dtr {v : V} {t : {t : Ln // Disjoint (tr₀ t) X} × Bool} :
    v ∈ dtr tr₀ X vt t ↔ ∃ p ∈ tr₀ t.1.1, vt t.1.1 t.2 p = v ∧ p ∈ pts v := by
  unfold dtr
  rw [mem_image]
  exact exists_congr fun p => and_congr_right fun h => ⟨fun h1 => ⟨h1, h1 ▸ N.mem _ t.1.2 _ _ h⟩, And.left⟩

/-- Lines at `p` that meet `X`. -/
lemma Dbl.bad (p : Pt) (hp : p ∉ X) :
    (univ.filter fun t => p ∈ tr₀ t ∧ ¬ Disjoint (tr₀ t) X).card ≤ 2 * X.card := by
  have h : (univ.filter fun t => p ∈ tr₀ t ∧ ¬ Disjoint (tr₀ t) X) ⊆
      X.biUnion fun q => univ.filter fun t => p ∈ tr₀ t ∧ q ∈ tr₀ t := by
    intro t ht
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    obtain ⟨q, h3, h4⟩ := not_disjoint_iff.1 h2
    exact mem_biUnion.2 ⟨q, h4, mem_filter.2 ⟨mem_univ _, h1, h3⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq =>
    N.two p q fun h => hp (h ▸ hq)).trans (by rw [smul_eq_mul, mul_comm])))

lemma Dbl.good (p : Pt) (hp : p ∉ X) :
    M ≤ (univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X).card + 2 * X.card := by
  have h1 := N.bad p hp
  have h2 := card_filter_add_card_filter_not (s := univ.filter fun t => p ∈ tr₀ t) fun t => Disjoint (tr₀ t) X
  rw [filter_filter, filter_filter, N.deg] at h2
  omega

lemma Dbl.pc (v : V) : (pts v).card ≤ 2 := by
  obtain ⟨p, hp⟩ := N.ne v
  rw [N.eq v p hp]; exact card_le_two

lemma Dbl.at2 (hM : 2 * X.card < M) (p : Pt) : (univ.filter fun v => p ∈ pts v).card ≤ 2 := by
  by_cases hp : p ∈ X
  · rw [filter_eq_empty_iff.2 fun v _ h => N.off v p h hp]; simp
  have h1 := N.good p hp
  obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < (univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X).card)
  obtain ⟨-, h2, h3⟩ := mem_filter.1 ht
  refine (card_le_card fun v hv => ?_).trans (card_le_two (a := vt t true p) (b := vt t false p))
  obtain ⟨σ, h⟩ := N.all t h3 p h2 v (mem_filter.1 hv).2
  cases σ <;> simp [h]

lemma Dbl.dcard3 (t) : (dtr tr₀ X vt t).card = 3 := by
  unfold dtr
  rw [card_image_of_injOn, N.card3]
  intro p hp q hq h
  by_contra hne
  exact N.dis _ t.1.2 _ p hp q hq hne h

/-- For a vertex with two points a triple is known from the line and the point. -/
lemma Dbl.sig {v : V} {p : Pt} (hp : p ∈ pts v) (h : β p ≠ p) {q : Pt} (hq : q ∈ pts v)
    {t : Ln} (ht : Disjoint (tr₀ t) X) (hqt : q ∈ tr₀ t) {σ σ' : Bool} (h1 : vt t σ q = v) (h2 : vt t σ' q = v) :
    σ = σ' := by
  have hb : β q ≠ q := fun hb => by
    have h3 := N.eq v q hq
    rw [hb, pair_eq_singleton] at h3
    have h4 := N.eq v p hp
    have h5 : β p ∈ pts v := by rw [h4]; simp
    rw [h3, mem_singleton] at h5 hp
    exact h (h5.trans hp.symm)
  by_contra hne
  have := N.swap t ht q hqt hb
  cases σ <;> cases σ' <;> simp_all

lemma Dbl.degs (v : V) :
    (univ.filter fun t => v ∈ dtr tr₀ X vt t).card ≤ 2 * M ∧
    2 * M ≤ (univ.filter fun t => v ∈ dtr tr₀ X vt t).card + (4 * X.card + 4) := by
  obtain ⟨p, hp⟩ := N.ne v
  have hX := N.off v p hp
  by_cases hb : β p = p
  · have h0 : pts v = {p} := by rw [N.eq v p hp, hb, pair_eq_singleton]
    constructor
    · have : (univ.filter fun t => v ∈ dtr tr₀ X vt t).card ≤
          ((univ.filter fun t => p ∈ tr₀ t) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn (fun t => (t.1.1, t.2)) (fun t ht => ?_) fun t _ t' _ h => ?_
        · obtain ⟨q, h1, -, h2⟩ := N.mem_dtr.1 (mem_filter.1 (mem_coe.1 ht)).2
          rw [h0, mem_singleton] at h2
          subst h2
          exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_univ _⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Subtype.ext h1) h2
      rw [card_product, N.deg, card_univ, Fintype.card_bool] at this
      omega
    · have h1 := N.good p hX
      have : ((univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X) ×ˢ (univ : Finset Bool)).card ≤
          (univ.filter fun t => v ∈ dtr tr₀ X vt t).card := by
        refine card_le_card_of_surjOn (fun t => (t.1.1, t.2)) fun x hx => ?_
        obtain ⟨h2, -⟩ := mem_product.1 (mem_coe.1 hx)
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h2
        refine ⟨(⟨x.1, h4⟩, x.2), mem_coe.2 (mem_filter.2 ⟨mem_univ _, N.mem_dtr.2 ⟨p, h3, ?_, hp⟩⟩), rfl⟩
        exact N.circ _ _ p (N.mem _ h4 _ _ h3) hp hb
      rw [card_product, card_univ, Fintype.card_bool] at this
      omega
  · have h0 := N.eq v p hp
    have hc : (pts v).card = 2 := by rw [h0]; exact card_pair (Ne.symm hb)
    have hβ : β p ∈ pts v := by rw [h0]; simp
    constructor
    · have : (univ.filter fun t => v ∈ dtr tr₀ X vt t).card ≤
          ((pts v).sigma fun q => univ.filter fun t => q ∈ tr₀ t).card := by
        have hch : ∀ t, ∃ q, v ∈ dtr tr₀ X vt t → q ∈ tr₀ t.1.1 ∧ vt t.1.1 t.2 q = v ∧ q ∈ pts v := fun t => by
          by_cases h : v ∈ dtr tr₀ X vt t
          · obtain ⟨q, h1⟩ := N.mem_dtr.1 h; exact ⟨q, fun _ => h1⟩
          · exact ⟨p, fun h' => absurd h' h⟩
        choose q hq using hch
        refine card_le_card_of_injOn (fun t => ⟨q t, t.1.1⟩) (fun t ht => ?_) fun t ht t' ht' h => ?_
        · obtain ⟨h1, -, h2⟩ := hq t (mem_filter.1 (mem_coe.1 ht)).2
          exact mem_coe.2 (mem_sigma.2 ⟨h2, mem_filter.2 ⟨mem_univ _, h1⟩⟩)
        · obtain ⟨h1, h2, h3⟩ := hq t (mem_filter.1 (mem_coe.1 ht)).2
          obtain ⟨h1', h2', h3'⟩ := hq t' (mem_filter.1 (mem_coe.1 ht')).2
          obtain ⟨h4, h5⟩ := Sigma.mk.inj h
          have h5 := eq_of_heq h5
          rw [← h4, ← h5] at h2'
          exact Prod.ext (Subtype.ext h5) (N.sig hp hb h3 t.1.2 h1 h2 h2')
      rw [card_sigma, sum_congr rfl fun q _ => N.deg q, sum_const, hc] at this
      simpa using this
    · have h1 := N.good p hX
      have h2 := N.good _ (N.off v _ hβ)
      have h3 := N.two p (β p) (Ne.symm hb)
      set Y := univ.filter fun t => p ∈ tr₀ t ∧ β p ∈ tr₀ t with hY
      have key : ∀ q ∈ pts v, ∀ t : Ln, ∃ σ : Bool, q ∈ tr₀ t → Disjoint (tr₀ t) X → vt t σ q = v := by
        intro q hq t
        by_cases h : q ∈ tr₀ t ∧ Disjoint (tr₀ t) X
        · obtain ⟨σ, h4⟩ := N.all t h.2 q h.1 v hq; exact ⟨σ, fun _ _ => h4⟩
        · exact ⟨true, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      have h4 : ((univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X) \ Y).card +
          ((univ.filter fun t => β p ∈ tr₀ t ∧ Disjoint (tr₀ t) X) \ Y).card ≤
          (univ.filter fun t => v ∈ dtr tr₀ X vt t).card := by
        have mm : ∀ t q, t ∈ (univ.filter fun t => q ∈ tr₀ t ∧ Disjoint (tr₀ t) X) \ Y →
            q ∈ tr₀ t ∧ Disjoint (tr₀ t) X ∧ ¬ (p ∈ tr₀ t ∧ β p ∈ tr₀ t) := fun t q h => by
          obtain ⟨h5, h6⟩ := mem_sdiff.1 h
          exact ⟨(mem_filter.1 h5).2.1, (mem_filter.1 h5).2.2, fun h7 => h6 (mem_filter.2 ⟨mem_univ _, h7⟩)⟩
        rw [← card_union_of_disjoint (disjoint_left.2 fun t h5 h6 =>
          (mm t _ h5).2.2 ⟨(mm t _ h5).1, (mm t _ h6).1⟩)]
        refine card_le_card_of_surjOn (fun t => t.1.1) fun t ht => ?_
        have : ∃ q ∈ pts v, q ∈ tr₀ t ∧ Disjoint (tr₀ t) X := by
          rcases mem_union.1 (mem_coe.1 ht) with h | h
          exacts [⟨p, hp, (mm t _ h).1, (mm t _ h).2.1⟩, ⟨_, hβ, (mm t _ h).1, (mm t _ h).2.1⟩]
        obtain ⟨q, q1, q2, q3⟩ := this
        obtain ⟨σ, hσ⟩ := key q q1 t
        exact ⟨(⟨t, q3⟩, σ), mem_coe.2 (mem_filter.2 ⟨mem_univ _, N.mem_dtr.2 ⟨q, q2, hσ q2 q3, q1⟩⟩), rfl⟩
      have h5 := le_card_sdiff Y (univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X)
      have h6 := le_card_sdiff Y (univ.filter fun t => β p ∈ tr₀ t ∧ Disjoint (tr₀ t) X)
      omega

lemma Dbl.cod {v w : V} (hne : v ≠ w) :
    (univ.filter fun t => v ∈ dtr tr₀ X vt t ∧ w ∈ dtr tr₀ X vt t).card ≤ 8 := by
  -- the case that one vertex has two points
  have key : ∀ {v w : V}, v ≠ w → ∀ p ∈ pts v, β p ≠ p →
      (univ.filter fun t => v ∈ dtr tr₀ X vt t ∧ w ∈ dtr tr₀ X vt t).card ≤ 8 := by
    intro v w hne p hp hb
    have hch : ∀ t, ∃ q q', v ∈ dtr tr₀ X vt t ∧ w ∈ dtr tr₀ X vt t →
        (q ∈ tr₀ t.1.1 ∧ vt t.1.1 t.2 q = v ∧ q ∈ pts v) ∧ q' ∈ tr₀ t.1.1 ∧ vt t.1.1 t.2 q' = w ∧ q' ∈ pts w :=
      fun t => by
      by_cases h : v ∈ dtr tr₀ X vt t ∧ w ∈ dtr tr₀ X vt t
      · obtain ⟨q, h1⟩ := N.mem_dtr.1 h.1
        obtain ⟨q', h2⟩ := N.mem_dtr.1 h.2
        exact ⟨q, q', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨p, p, fun h' => absurd h' h⟩
    choose q q' hq using hch
    have : (univ.filter fun t => v ∈ dtr tr₀ X vt t ∧ w ∈ dtr tr₀ X vt t).card ≤
        ((pts v ×ˢ pts w).sigma fun x => univ.filter fun t => x.1 ≠ x.2 ∧ x.1 ∈ tr₀ t ∧ x.2 ∈ tr₀ t).card := by
      refine card_le_card_of_injOn (fun t => ⟨(q t, q' t), t.1.1⟩) (fun t ht => ?_) fun t ht t' ht' h => ?_
      · obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq t (mem_filter.1 (mem_coe.1 ht)).2
        refine mem_coe.2 (mem_sigma.2 ⟨mem_product.2 ⟨h3, h6⟩, mem_filter.2 ⟨mem_univ _, fun h => ?_, h1, h4⟩⟩)
        simp only at h
        exact hne (by rw [← h2, h, h5])
      · obtain ⟨⟨h1, h2, h3⟩, -⟩ := hq t (mem_filter.1 (mem_coe.1 ht)).2
        obtain ⟨⟨h1', h2', h3'⟩, -⟩ := hq t' (mem_filter.1 (mem_coe.1 ht')).2
        obtain ⟨h4, h5⟩ := Sigma.mk.inj h
        have h5 := eq_of_heq h5
        have h4 := (Prod.mk.inj h4).1
        rw [← h4, ← h5] at h2'
        exact Prod.ext (Subtype.ext h5) (N.sig hp hb h3 t.1.2 h1 h2 h2')
    refine this.trans ?_
    rw [card_sigma]
    refine (sum_le_card_nsmul _ _ 2 fun x _ => ?_).trans ?_
    · by_cases h : x.1 = x.2
      · simp [h]
      · exact (card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩).trans (N.two _ _ h)
    · have h1 := N.pc v
      have h2 := N.pc w
      rw [card_product, smul_eq_mul]
      have := Nat.mul_le_mul h1 h2
      omega
  obtain ⟨p, hp⟩ := N.ne v
  obtain ⟨q, hq⟩ := N.ne w
  by_cases hb : β p = p
  · by_cases hb' : β q = q
    · have hpq : p ≠ q := fun h => hne (N.circ v w p hp (h ▸ hq) hb)
      have h0 : pts v = {p} := by rw [N.eq v p hp, hb, pair_eq_singleton]
      have h0' : pts w = {q} := by rw [N.eq w q hq, hb', pair_eq_singleton]
      have : (univ.filter fun t => v ∈ dtr tr₀ X vt t ∧ w ∈ dtr tr₀ X vt t).card ≤
          ((univ.filter fun t => p ∈ tr₀ t ∧ q ∈ tr₀ t) ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn (fun t => (t.1.1, t.2)) (fun t ht => ?_) fun t _ t' _ h => ?_
        · obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 ht)).2
          obtain ⟨x, h3, -, h4⟩ := N.mem_dtr.1 h1
          obtain ⟨y, h5, -, h6⟩ := N.mem_dtr.1 h2
          rw [h0, mem_singleton] at h4
          rw [h0', mem_singleton] at h6
          subst h4; subst h6
          exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h3, h5⟩, mem_univ _⟩)
        · obtain ⟨h1, h2⟩ := Prod.mk.inj h
          exact Prod.ext (Subtype.ext h1) h2
      have h1 := N.two p q hpq
      rw [card_product, card_univ, Fintype.card_bool] at this
      omega
    · have := key hne.symm q hq hb'
      rwa [filter_congr fun t _ => and_comm] at this
  · exact key hne p hp hb

end

end EvenSparse
