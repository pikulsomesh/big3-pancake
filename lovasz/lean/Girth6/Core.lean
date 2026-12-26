import Girth6.Quad
import Girth6.Special
import Girth6.Factor
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! The theorem for graphs on pairs (hexagon, position). -/

open Finset Module

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- Neighbours on the same hexagon. -/
def nb (x y : H × Fin 6) : Prop := x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)

/-- The partners in the two matchings. -/
def mA (x : H × Fin 6) : H × Fin 6 := (x.1, ma x.2)
def mB (x : H × Fin 6) : H × Fin 6 := (x.1, mb x.2)

omit [DecidableEq H] [Fintype H] in
lemma nb_iff (x y : H × Fin 6) : nb x y ↔ y = mA x ∨ y = mB x := by
  have key : ∀ i j : Fin 6, (j = i + 1 ∨ i = j + 1) ↔ (j = ma i ∨ j = mb i) := by decide
  obtain ⟨h, i⟩ := x
  obtain ⟨k, j⟩ := y
  simp only [nb, mA, mB, Prod.mk.injEq, key i j, eq_comm (a := h)]
  tauto

omit [DecidableEq H] [Fintype H] in
lemma mA_mA (x : H × Fin 6) : mA (mA x) = x := by
  have h1 : ∀ i, ma (ma i) = i := by decide
  simp [mA, h1]

omit [DecidableEq H] [Fintype H] in
lemma mB_mB (x : H × Fin 6) : mB (mB x) = x := by
  have h1 : ∀ i, mb (mb i) = i := by decide
  simp [mB, h1]

omit [DecidableEq H] [Fintype H] in
lemma mA_ne_mB (x : H × Fin 6) : mA x ≠ mB x := by
  have h1 : ∀ i, ma i ≠ mb i := by decide
  intro h
  exact h1 _ (Prod.mk.inj h).2

/-- The partner of a vertex in the chosen matching. -/
def mate (c : H → Bool) (x : H × Fin 6) : H × Fin 6 := (x.1, if c x.1 then ma x.2 else mb x.2)

omit [DecidableEq H] [Fintype H] in
lemma mate_mate (c : H → Bool) (x : H × Fin 6) : mate c (mate c x) = x := by
  have h1 : ∀ i, ma (ma i) = i := by decide
  have h2 : ∀ i, mb (mb i) = i := by decide
  unfold mate
  cases c x.1 <;> simp [h1, h2]

omit [DecidableEq H] [Fintype H] in
lemma nb_mate (c : H → Bool) (x : H × Fin 6) : nb x (mate c x) := by
  have h1 : ∀ i, ma i = i + 1 ∨ i = ma i + 1 := by decide
  have h2 : ∀ i, mb i = i + 1 ∨ i = mb i + 1 := by decide
  refine ⟨rfl, ?_⟩
  unfold mate
  cases c x.1
  · exact h2 _
  · exact h1 _

omit [DecidableEq H] [Fintype H] in
lemma nb_ne {x y : H × Fin 6} (h : nb x y) : x ≠ y := by
  rintro rfl
  have : ∀ i : Fin 6, i ≠ i + 1 := by decide
  rcases h.2 with h | h <;> exact this _ h

/-- Links together with the chosen matchings. -/
def fac (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (c : H → Bool) : SimpleGraph (H × Fin 6) where
  Adj x y := y = τ x ∨ y = mate c x
  symm := ⟨by
    rintro x y (rfl | rfl)
    · left; rw [inv]
    · right; rw [mate_mate]⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact ne x h.symm
    · exact nb_ne (nb_mate c x) h⟩

/-- The number of cycles is at most the dimension. -/
lemma card_comp_le {F : Type*} [Field F] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    (c : H → Bool) : Nat.card (fac inv ne c).ConnectedComponent
      ≤ finrank F (Nf τ (fun h => if c h then (1 : F) else 0) (fun h => if c h then (0 : F) else 1)) := by
  classical
  let A := fac inv ne c
  haveI : Fintype A.ConnectedComponent := Fintype.ofFinite _
  let W := Nf τ (fun h => if c h then (1 : F) else 0) (fun h => if c h then (0 : F) else 1)
  have hmem : ∀ g : A.ConnectedComponent → F, (fun x => g (A.connectedComponentMk x)) ∈ W := by
    intro g
    refine ⟨fun x => ?_, fun h => ?_⟩
    · have : A.Adj x (τ x) := Or.inl rfl
      exact congrArg g (SimpleGraph.ConnectedComponent.sound this.reachable).symm
    · have hm : ∀ i, g (A.connectedComponentMk (h, i)) = g (A.connectedComponentMk (mate c (h, i))) :=
        fun i => by
          have : A.Adj (h, i) (mate c (h, i)) := Or.inr rfl
          exact congrArg g (SimpleGraph.ConnectedComponent.sound this.reachable)
      cases hc : c h
      · refine ⟨![g (A.connectedComponentMk (h, 3)), g (A.connectedComponentMk (h, 0)),
          g (A.connectedComponentMk (h, 1))], fun i => ?_⟩
        have h1 := hm 1; have h3 := hm 3; have h5 := hm 5
        simp only [mate, hc, Bool.false_eq_true, if_false, mb, Fin.isValue, Matrix.cons_val] at h1 h3 h5
        fin_cases i <;> simp [sb, hc, h1, h3, h5]
      · refine ⟨![g (A.connectedComponentMk (h, 0)), g (A.connectedComponentMk (h, 2)),
          g (A.connectedComponentMk (h, 4))], fun i => ?_⟩
        have h1 := hm 1; have h3 := hm 3; have h5 := hm 5
        simp only [mate, hc, if_true, ma, Fin.isValue, Matrix.cons_val] at h1 h3 h5
        fin_cases i <;> simp [sa, hc, h1, h3, h5]
  let L : (A.ConnectedComponent → F) →ₗ[F] W :=
    { toFun := fun g => ⟨_, hmem g⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    intro g g' h
    funext k
    induction k using SimpleGraph.ConnectedComponent.ind with
    | h x => exact congrFun (congrArg Subtype.val h) x
  have := LinearMap.finrank_le_finrank_of_injective hL
  rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at this

/-- A connected choice is a Hamilton cycle. -/
lemma fac_ham {X : SimpleGraph (H × Fin 6)} (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    (hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) (hτ : ∀ x, ¬ nb x (τ x)) (c : H → Bool)
    (v : H × Fin 6) (h : ∀ w, (fac inv ne c).Reachable v w) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  refine ham_cycle (A := fac inv ne c) ?_ ?_ (fun x => ⟨τ x, Or.inl rfl⟩) v h
  · rintro x y (h | rfl)
    · exact (hadj x y).2 (Or.inl h)
    · exact (hadj x _).2 (Or.inr (nb_mate c x))
  · intro x _
    have : (fac inv ne c).neighborSet x = {τ x, mate c x} := by ext y; exact Iff.rfl
    rw [this, Set.ncard_pair]
    intro h
    exact hτ x (h ▸ nb_mate c x)

/-- What is proved about a graph. -/
structure Concl {V : Type*} [DecidableEq V] (X : SimpleGraph V) : Prop where
  cycle : ¬ X.IsBipartite → ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle
  two : (∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle) ∨
    ∃ v w, ∃ p : X.Walk v v, ∃ q : X.Walk w w, p.IsCycle ∧ q.IsCycle ∧
      ∀ x, x ∈ p.support ↔ x ∉ q.support
  path : ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian

/-- The generic dimension is at most 1, or at most 2 and the graph is bipartite. -/
theorem core_dim (X : SimpleGraph (H × Fin 6)) (hX : X.Connected) (G : Good τ)
    (hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) :
    finrank (Rat2 (H × Bool)) (GSol τ) ≤ 1 ∨
      finrank (Rat2 (H × Bool)) (GSol τ) ≤ 2 ∧ X.IsBipartite := by
  classical
  obtain ⟨v₀⟩ := hX.nonempty
  have hne : Nonempty H := ⟨v₀.1⟩
  let κ := finrank (Rat2 (H × Bool)) (GSol τ)
  by_cases h2 : 2 ≤ κ
  · right
    obtain ⟨P, hP, hn⟩ := G.exists_nc hne h2
    refine ⟨G.finrank_le_two hP hn v₀.1, ?_⟩
    obtain ⟨x, hx⟩ := G.colouring hP hn hne
    refine ⟨SimpleGraph.Coloring.mk (fun y => (x y.1 + par y.2 : ZMod 2)) ?_⟩
    intro y z hyz he
    have two := two0 (F := ZMod 2)
    rcases (hadj y z).1 hyz with rfl | ⟨h1, h2⟩
    · have h3 := hx y
      have : (1 : ZMod 2) = 0 := by linear_combination -h3 + he + (x (τ y).1) * two
        - (x (τ y).1) * two + (x (τ y).1 + par (τ y).2 - par (τ y).2) * two - par y.2 * two
      exact one_ne_zero this
    · rw [h1] at he
      have he' : (x z.1 + par y.2 : ZMod 2) = x z.1 + par z.2 := he
      have h3 : par y.2 = par z.2 := by linear_combination he'
      have key : ∀ i : Fin 6, par i ≠ par (i + 1) := by decide
      rcases h2 with h2 | h2
      · rw [h2] at h3; exact key _ h3
      · rw [h2] at h3; exact key _ h3.symm
  · left; omega

/-- Some choice of matchings gives a 2-factor with at most two components. -/
theorem core_factor (X : SimpleGraph (H × Fin 6)) (hX : X.Connected) (G : Good τ)
    (hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) : ∃ c : H → Bool, ∀ u v w,
      (fac G.inv G.ne c).Reachable u v ∨ (fac G.inv G.ne c).Reachable u w ∨
        (fac G.inv G.ne c).Reachable v w := by
  classical
  have hκ := core_dim X hX G hadj
  obtain ⟨c, hc⟩ := exists_choice G.inv G.ne (gu : H → Rat2 (H × Bool)) gv gu_add_gv_ne
  let A := fac G.inv G.ne c
  have hcard : Nat.card A.ConnectedComponent ≤ finrank (Rat2 (H × Bool)) (GSol τ) :=
    (card_comp_le G.inv G.ne c).trans (hc.trans (finrank_Nf_le _ _))
  haveI : Fintype A.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  refine ⟨c, fun u v w => ?_⟩
  by_contra hcon
  push Not at hcon
  have h3 := Finset.card_le_univ ({A.connectedComponentMk u, A.connectedComponentMk v,
    A.connectedComponentMk w} : Finset A.ConnectedComponent)
  rw [Finset.card_insert_of_notMem, Finset.card_pair] at h3
  · omega
  · exact fun h => hcon.2.2 (SimpleGraph.ConnectedComponent.exact h)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hcon.1 (SimpleGraph.ConnectedComponent.exact h),
      fun h => hcon.2.1 (SimpleGraph.ConnectedComponent.exact h)⟩

/-- If the graph is not bipartite, some choice gives a connected 2-factor. -/
theorem core_factor_one (X : SimpleGraph (H × Fin 6)) (hX : X.Connected) (G : Good τ)
    (hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) (hb : ¬ X.IsBipartite) :
    ∃ c : H → Bool, ∀ u v, (fac G.inv G.ne c).Reachable u v := by
  classical
  have hκ := (core_dim X hX G hadj).resolve_right fun h => hb h.2
  obtain ⟨c, hc⟩ := exists_choice G.inv G.ne (gu : H → Rat2 (H × Bool)) gv gu_add_gv_ne
  let A := fac G.inv G.ne c
  have hcard : Nat.card A.ConnectedComponent ≤ 1 :=
    (card_comp_le G.inv G.ne c).trans ((hc.trans (finrank_Nf_le _ _)).trans hκ)
  haveI := Finite.card_le_one_iff_subsingleton.1 hcard
  exact ⟨c, fun u v => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩

theorem core (X : SimpleGraph (H × Fin 6)) (hX : X.Connected) (G : Good τ)
    (hadj : ∀ x y, X.Adj x y ↔ y = τ x ∨ nb x y) (hτ : ∀ x, ¬ nb x (τ x)) : Concl X := by
  classical
  obtain ⟨v₀⟩ := hX.nonempty
  let κ := finrank (Rat2 (H × Bool)) (GSol τ)
  have hκ : κ ≤ 1 ∨ κ ≤ 2 ∧ X.IsBipartite := core_dim X hX G hadj
  obtain ⟨c, hc⟩ := exists_choice G.inv G.ne (gu : H → Rat2 (H × Bool)) gv gu_add_gv_ne
  let A := fac G.inv G.ne c
  have hcard : Nat.card A.ConnectedComponent ≤ κ :=
    (card_comp_le G.inv G.ne c).trans (hc.trans (finrank_Nf_le _ _))
  have hle : A ≤ X := by
    rintro x y (h | rfl)
    · exact (hadj x y).2 (Or.inl h)
    · exact (hadj x _).2 (Or.inr (nb_mate c x))
  have hns : ∀ x, A.neighborSet x = {τ x, mate c x} := fun x => by
    ext y; exact Iff.rfl
  have hcyc : A.IsCycles := by
    intro x _
    rw [hns, Set.ncard_pair]
    intro h
    exact hτ x (h ▸ nb_mate c x)
  have hnn : ∀ x, (A.neighborSet x).Nonempty := fun x => ⟨τ x, Or.inl rfl⟩
  have hone : (∀ w, A.Reachable v₀ w) → ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle :=
    fun h => ⟨v₀, ham_cycle hle hcyc hnn v₀ h⟩
  haveI : Fintype A.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  by_cases hall : ∀ w, A.Reachable v₀ w
  · obtain ⟨v, p, hp⟩ := hone hall
    refine ⟨fun _ => ⟨v, p, hp⟩, Or.inl ⟨v, p, hp⟩, ⟨_, _, p.tail, fun z => ?_⟩⟩
    obtain ⟨p1, p2⟩ := tail_support hp.isCycle
    exact List.count_eq_one_of_mem p1 ((p2 z).2 (hp.mem_support z))
  · push Not at hall
    obtain ⟨w, hw⟩ := hall
    have hcne : A.connectedComponentMk v₀ ≠ A.connectedComponentMk w :=
      fun h => hw (SimpleGraph.ConnectedComponent.exact h)
    have h2 : 2 ≤ Fintype.card A.ConnectedComponent := by
      have := Finset.card_le_univ ({A.connectedComponentMk v₀, A.connectedComponentMk w} :
        Finset A.ConnectedComponent)
      rwa [Finset.card_pair hcne] at this
    have hb : κ ≤ 2 ∧ X.IsBipartite := hκ.resolve_left (by omega)
    have hcov : ∀ x, A.Reachable v₀ x ∨ A.Reachable w x := by
      intro x
      by_contra hcon
      push Not at hcon
      have h3 := Finset.card_le_univ ({A.connectedComponentMk v₀, A.connectedComponentMk w,
        A.connectedComponentMk x} : Finset A.ConnectedComponent)
      rw [Finset.card_insert_of_notMem, Finset.card_pair] at h3
      · omega
      · exact fun h => hcon.2 (SimpleGraph.ConnectedComponent.exact h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hcne, fun h => hcon.1 (SimpleGraph.ConnectedComponent.exact h)⟩
    refine ⟨fun h => absurd hb.2 h, Or.inr ?_, ham_path hle hcyc hnn hw hcov hX⟩
    obtain ⟨p, hp, hps⟩ := comp_cycle hle hcyc (hnn v₀)
    obtain ⟨q, hq, hqs⟩ := comp_cycle hle hcyc (hnn w)
    refine ⟨v₀, w, p, q, hp, hq, fun x => ?_⟩
    rw [hps, hqs]
    exact ⟨fun h h' => hw (h.trans h'.symm), fun h => (hcov x).resolve_right h⟩

end Girth6
