import Girth6.Graph
import Girth6.Sign
import Girth6.Orient

/-! The Remark in section 1 of `GIRTH6.md`: for a bipartite graph with one hexagon at each vertex,
the number of cycles has the same parity for every choice of matchings. -/

open Finset SimpleGraph

namespace Girth6

/-- A choice of a perfect matching in every hexagon, together with all edges outside the hexagons:
a set `F` of edges of `X` with two edges at every vertex that contains every edge of `X` that is not
on a 6-cycle. It is a union of disjoint cycles that cover all vertices. -/
structure IsChoice {V : Type*} (X F : SimpleGraph V) : Prop where
  le : F ≤ X
  two : ∀ v, (F.neighborSet v).ncard = 2
  out : ∀ u v, X.Adj u v → s(u, v) ∉ sixEdges X → F.Adj u v

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

omit [DecidableEq H] [Fintype H] in
/-- Every such set of edges comes from a choice of matchings. -/
lemma exists_choice_of {A : SimpleGraph (H × Fin 6)} (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x)
    (hτ : ∀ x, ¬ nb x (τ x)) (h1 : ∀ x y, A.Adj x y → y = τ x ∨ nb x y) (h2 : ∀ x, A.Adj x (τ x))
    (h3 : ∀ x, (A.neighborSet x).ncard = 2) : ∃ c, A = fac inv ne c := by
  classical
  have n1 : ∀ x, τ x ≠ mA x := fun x h => hτ x ((nb_iff _ _).2 (Or.inl h))
  have n2 : ∀ x, τ x ≠ mB x := fun x h => hτ x ((nb_iff _ _).2 (Or.inr h))
  have sub : ∀ x y, A.Adj x y → y = τ x ∨ y = mA x ∨ y = mB x := fun x y h =>
    (h1 x y h).imp id (nb_iff _ _).1
  -- at each vertex exactly one of the two hexagon edges is chosen
  have key : ∀ x, A.Adj x (mB x) ↔ ¬ A.Adj x (mA x) := by
    intro x
    constructor
    · intro hb ha
      have : A.neighborSet x = {τ x, mA x, mB x} := by
        ext y
        refine ⟨fun h => sub x y h, ?_⟩
        rintro (rfl | rfl | rfl)
        exacts [h2 x, ha, hb]
      have h4 := h3 x
      rw [this, Set.ncard_eq_three.2 ⟨_, _, _, n1 x, n2 x, mA_ne_mB x, rfl⟩] at h4
      omega
    · intro ha
      by_contra hb
      have : A.neighborSet x = {τ x} := by
        ext y
        constructor
        · intro h
          rcases sub x y h with h' | h' | h'
          · exact h'
          · exact absurd (h' ▸ h) ha
          · exact absurd (h' ▸ h) hb
        · rintro rfl; exact h2 x
      have h4 := h3 x
      rw [this, Set.ncard_singleton] at h4
      omega
  have sA : ∀ x, A.Adj (mA x) (mA (mA x)) ↔ A.Adj x (mA x) := fun x => by
    rw [mA_mA]; exact A.adj_comm _ _
  have sB : ∀ x, A.Adj (mB x) (mA (mB x)) ↔ A.Adj x (mA x) := fun x => by
    have h4 : A.Adj (mB x) (mB (mB x)) ↔ A.Adj x (mB x) := by rw [mB_mB]; exact A.adj_comm _ _
    rw [key, key] at h4
    exact not_iff_not.1 h4
  have hall : ∀ h i, A.Adj (h, i) (mA (h, i)) ↔ A.Adj (h, 0) (mA (h, 0)) := by
    intro h
    have e1 : A.Adj (h, 1) (mA (h, 1)) ↔ _ := sA (h, 0)
    have e2 : A.Adj (h, 2) (mA (h, 2)) ↔ _ := (sB (h, 1)).trans e1
    have e3 : A.Adj (h, 3) (mA (h, 3)) ↔ _ := (sA (h, 2)).trans e2
    have e4 : A.Adj (h, 4) (mA (h, 4)) ↔ _ := (sB (h, 3)).trans e3
    have e5 : A.Adj (h, 5) (mA (h, 5)) ↔ _ := (sA (h, 4)).trans e4
    intro i
    fin_cases i
    exacts [Iff.rfl, e1, e2, e3, e4, e5]
  refine ⟨fun h => decide (A.Adj (h, 0) (mA (h, 0))), ?_⟩
  ext x y
  have hm : ∀ d : H → Bool, mate d x = if d x.1 = true then mA x else mB x := fun d => by
    unfold mate mA mB; split <;> rfl
  change _ ↔ y = τ x ∨ y = mate _ x
  rw [hm]
  simp only [decide_eq_true_eq]
  have hx := hall x.1 x.2
  change A.Adj x (mA x) ↔ _ at hx
  by_cases h4 : A.Adj (x.1, 0) (mA (x.1, 0))
  · rw [if_pos h4]
    have ha := hx.2 h4
    have hb := mt (key x).1 (not_not.2 ha)
    constructor
    · intro h
      rcases sub x y h with h' | h' | h'
      exacts [Or.inl h', Or.inr h', absurd (h' ▸ h) hb]
    · rintro (rfl | rfl)
      exacts [h2 x, ha]
  · rw [if_neg h4]
    have ha := mt hx.1 h4
    have hb := (key x).2 ha
    constructor
    · intro h
      rcases sub x y h with h' | h' | h'
      exacts [Or.inl h', absurd (h' ▸ h) ha, Or.inr h']
    · rintro (rfl | rfl)
      exacts [h2 x, hb]

universe u

variable {V : Type u} [Finite V]

/-- The labels turn a choice in `X` into a choice of matchings with the same number of cycles. -/
lemma IsChoice.lift {K : Type*} [DecidableEq K] [Fintype K] {σ : K × Fin 6 → K × Fin 6}
    {X F : SimpleGraph V} (hF : IsChoice X F) (ee : K × Fin 6 ≃ V) (inv : ∀ x, σ (σ x) = x)
    (ne : ∀ x, σ x ≠ x) (hadj : ∀ x y, (X.comap ee).Adj x y ↔ y = σ x ∨ nb x y)
    (hn : ∀ x, ¬ nb x (σ x)) (hnb : ∀ x y, nb x y ↔ s(ee x, ee y) ∈ sixEdges X) :
    ∃ c, Nat.card F.ConnectedComponent = Nat.card (fac inv ne c).ConnectedComponent := by
  obtain ⟨c, hc⟩ := exists_choice_of (A := F.comap ee) inv ne hn
    (fun x y h => (hadj x y).1 (hF.le h))
    (fun x => hF.out _ _ ((hadj x _).2 (Or.inl rfl)) fun h => hn x ((hnb _ _).2 h)) (fun x => by
      rw [← hF.two (ee x), ← Set.ncard_image_of_injective _ ee.injective]
      congr 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy
        refine ⟨ee.symm y, ?_, ee.apply_symm_apply y⟩
        change F.Adj (ee x) (ee (ee.symm y))
        rw [ee.apply_symm_apply]; exact hy)
  refine ⟨c, ?_⟩
  rw [← hc]
  exact Nat.card_congr (SimpleGraph.Iso.comap ee F).connectedComponentEquiv.symm

/-- Remark in section 1 of `GIRTH6.md`: in a bipartite graph the number of cycles has the same
parity for all choices. -/
theorem parity_of_oneHexagon (X : SimpleGraph V) (hconn : X.Connected)
    (hcubic : ∀ v, (X.neighborSet v).ncard = 3) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hhex : OneHexagon X) (hbip : X.IsBipartite) {F F' : SimpleGraph V} (hF : IsChoice X F)
    (hF' : IsChoice X F') :
    Nat.card F.ConnectedComponent % 2 = Nat.card F'.ConnectedComponent % 2 := by
  obtain ⟨K, _, _, ee, σ, G, hadj, hn, hnb⟩ := OneHexagon.exists_good hconn hcubic htrans hhex
  obtain ⟨c, hc⟩ := hF.lift ee G.inv G.ne hadj hn hnb
  obtain ⟨d, hd⟩ := hF'.lift ee G.inv G.ne hadj hn hnb
  obtain ⟨col, hcol⟩ := exists_col hbip
  rw [hc, hd]
  exact parity G.inv G.ne hn (fun x => col (ee x)) (fun x => hcol _ _ ((hadj _ _).2 (Or.inl rfl)))
    (fun x y h => hcol _ _ ((hadj _ _).2 (Or.inr h))) c d

/-- An odd number of cycles for one choice gives a Hamilton cycle. -/
theorem hamilton_cycle_of_odd_choice [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X) {F : SimpleGraph V}
    (hF : IsChoice X F) (hodd : Nat.card F.ConnectedComponent % 2 = 1) :
    ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  by_cases hbip : X.IsBipartite
  swap
  · exact hamilton_cycle_of_oneHexagon X hconn hcubic htrans hhex hbip
  obtain ⟨K, _, _, ee, σ, G, hadj, hn, hnb⟩ := OneHexagon.exists_good hconn hcubic htrans hhex
  obtain ⟨d, hd⟩ := hF.lift ee G.inv G.ne hadj hn hnb
  obtain ⟨col, hcol⟩ := exists_col hbip
  let iso : X.comap ee ≃g X := SimpleGraph.Iso.comap ee X
  have hX := iso.connected_iff.2 hconn
  obtain ⟨c, hc⟩ := core_factor _ hX G hadj
  have hp := parity G.inv G.ne hn (fun x => col (ee x))
    (fun x => hcol _ _ ((hadj _ _).2 (Or.inl rfl)))
    (fun x y h => hcol _ _ ((hadj _ _).2 (Or.inr h))) c d
  rw [← hd, hodd] at hp
  obtain ⟨v⟩ := hX.nonempty
  obtain ⟨p, hp⟩ := fac_ham G.inv G.ne hadj hn c v (one_of_odd hc hp v)
  exact ⟨_, p.map iso.toHom, hp.map iso.bijective⟩

/-- An even number of cycles for one choice means that no choice is a Hamilton cycle. -/
theorem not_connected_of_even_choice (X : SimpleGraph V) (hconn : X.Connected)
    (hcubic : ∀ v, (X.neighborSet v).ncard = 3) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hhex : OneHexagon X) (hbip : X.IsBipartite) {F F' : SimpleGraph V} (hF : IsChoice X F)
    (heven : Nat.card F.ConnectedComponent % 2 = 0) (hF' : IsChoice X F') : ¬ F'.Connected := by
  intro h
  have h1 := parity_of_oneHexagon X hconn hcubic htrans hhex hbip hF hF'
  haveI := h.nonempty
  haveI := h.preconnected.subsingleton_connectedComponent
  haveI : Nonempty F'.ConnectedComponent := h.nonempty.map F'.connectedComponentMk
  rw [heven, Nat.card_unique] at h1
  omega

end Girth6
