import HardCase.TwoPoints

/-! Switching hexagons from any 2-factor. Here the cycles need not contain whole points, so the
functions that separate them live on the group and not on the points (`lovasz/SIX_POINTS.md`, section 5). -/

namespace ShortRel

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `f` takes one value on the triple of cycles at the hexagon of `e`. -/
def Flat {L : Type*} (a b : G) (f : G → L) (e : G) : Prop := f e = f (e * a) ∧ f e = f (e * b * a)

/-- After switching the hexagons of `T`: old cycles stay together, and only these hexagons changed. -/
structure After (a b c : G) (col₀ : G → G) (T : Finset G) (col : G → G) : Prop where
  valid : Valid a b c col
  old : ∀ u v, (fac a b c col₀).Reachable u v → (fac a b c col).Reachable u v
  join : ∀ e ∈ T, (fac a b c col).Reachable e (e * a) ∧ (fac a b c col).Reachable e (e * b * a)
  same : ∀ g, col g = col₀ g ∨ col g = b ∧ ∃ e ∈ T, g ∈ hexagon a b e

lemma mem_hex {e g : G} : g ∈ hexagon a b e ↔
    g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨ g = e * b * a * b := by
  rw [mem_hexagon]

/-- A function that is constant along the old cycles and flat at a hexagon is constant there. -/
lemma flat_a (H : Hex a b D) {L : Type*} {f : G → L} {e g : G}
    (hb : ∀ g ∈ hexagon a b e, f (g * b) = f g) (hf : Flat a b f e) (hg : g ∈ hexagon a b e) :
    f (g * a) = f g := by
  have b1 := hb e (mem_hex.2 (by simp))
  have b2 := hb (e * a) (mem_hex.2 (by simp))
  have b3 := hb (e * b * a) (mem_hex.2 (by simp))
  obtain ⟨h1, h2⟩ := hf
  rcases mem_hex.1 hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [H.aa, H.aba, H.bb, b1, b2, b3, ← h1, ← h2]

/-- **Switching a set of hexagons.** All of them alternate in `col₀` (the edge left out is always `a`),
and each of them can be separated from the others by a function. -/
theorem switch_all [Finite G] (H : Hex a b D) (I : Invs a b c) {col₀ : G → G}
    (hv₀ : Valid a b c col₀) (S : Finset G) (hS : ∀ e ∈ S, ∀ g ∈ hexagon a b e, col₀ g = a)
    (hf : ∀ e ∈ S, ∃ f : G → ℚ, (∀ u v, (fac a b c col₀).Adj u v → f u = f v) ∧
      (∀ e' ∈ S.erase e, Flat a b f e') ∧ f e ≠ f (e * a) ∧ f e ≠ f (e * b * a) ∧
      f (e * a) ≠ f (e * b * a)) :
    ∃ col, After a b c col₀ S col := by
  have key : ∀ T : Finset G, T ⊆ S → ∃ col, After a b c col₀ T col := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col₀, hv₀, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col, A⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have heS := hT (Finset.mem_insert_self _ _)
      obtain ⟨f, hf0, hfT, h1, h2, h3⟩ := hf e heS
      have hTS : ∀ e' ∈ T, e' ∈ S.erase e := fun e' he' =>
        Finset.mem_erase.2 ⟨fun h => he (h ▸ he'), hT (Finset.mem_insert_of_mem he')⟩
      -- b-edges of the hexagons are old
      have hfb : ∀ e' ∈ S, ∀ g ∈ hexagon a b e', f (g * b) = f g := fun e' he' g hg =>
        (hf0 _ _ (I.adj hv₀ (by simp) g (by rw [hS e' he' g hg]; exact I.ab.symm))).symm
      have hconst : ∀ u v, (fac a b c col).Adj u v → f u = f v := by
        intro u v huv
        obtain ⟨s, hs, rfl, h4, -⟩ := Invs.adj_iff huv
        rcases A.same u with h5 | ⟨h5, e', he', hu⟩
        · exact hf0 _ _ (I.adj hv₀ hs u (by rw [← h5]; exact h4))
        · have he'S := Finset.mem_of_mem_erase (hTS e' he')
          have hu0 := hS e' he'S u hu
          by_cases hsa : s = a
          · subst hsa
            exact (flat_a H (hfb e' he'S) (hfT e' (hTS e' he')) hu).symm
          · exact hf0 _ _ (I.adj hv₀ hs u (by rw [hu0]; exact hsa))
      set O := hexagon a b e with hOdef
      have hO : ∀ g, g ∈ O ↔ g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨
          g = e * b * a * b := fun g => mem_hex
      have hOb : ∀ g, g ∈ O → g * b ∈ O := by
        intro g hg
        rw [hO] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
      have hOa : ∀ g, g ∈ O → g * a ∈ O := by
        intro g hg
        rw [hO] at hg ⊢
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [H.aa, H.aba, H.bb, true_or, or_true]
      have b1 := hfb e heS e (mem_hex.2 (by simp))
      have b2 := hfb e heS (e * a) (mem_hex.2 (by simp))
      have b3 := hfb e heS (e * b * a) (mem_hex.2 (by simp))
      have hfO : ∀ g ∈ O, f g ≠ f (g * a) := by
        intro g hg
        rw [hO] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [H.aa, H.aba, H.bb, b1, b2, b3]) <;>
          first | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm
      have hcolO : ∀ g ∈ O, col g = a := by
        intro g hg
        rcases A.same g with h5 | ⟨-, e', he', hu⟩
        · rw [h5]; exact hS e heS g hg
        · exact absurd (flat_a H (hfb e' (Finset.mem_of_mem_erase (hTS e' he')))
            (hfT e' (hTS e' he')) hu).symm (hfO g hg)
      let col' : G → G := fun g => if g ∈ O then b else col g
      have hin : ∀ g ∈ O, col' g = b := fun g hg => by simp [col', hg]
      have hout : ∀ g, g ∉ O → col' g = col g := fun g hg => by simp [col', hg]
      have hv : Valid a b c col' := by
        intro g
        by_cases hg : g ∈ O
        · rw [hin g hg]
          exact ⟨by simp, hin _ (hOb g hg)⟩
        · rw [hout g hg]
          refine ⟨(A.valid g).1, ?_⟩
          by_cases hg' : g * col g ∈ O
          · exfalso
            have h3 := (A.valid g).2
            rw [hcolO _ hg'] at h3
            apply hg
            have := hOa _ hg'
            rwa [← h3, H.aa] at this
          · rw [hout _ hg', (A.valid g).2]
      have hlost : ∀ u v, (fac a b c col).Adj u v → ¬ (fac a b c col').Adj u v →
          u ∈ O ∧ v = u * b := by
        intro u v huv hn
        obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
        have h4 : s = col' u := by
          by_contra h
          exact hn (I.adj hv hs u h)
        by_cases hu : u ∈ O
        · rw [hin u hu] at h4; exact ⟨hu, by rw [h4]⟩
        · rw [hout u hu] at h4; exact absurd h4 h3
      have hsame : ∀ u ∈ O, ∀ u' ∈ O, f u = f u' → u' = u ∨ u' = u * b := by
        intro u hu u' hu' h
        rw [hO] at hu hu'
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [b1, b2, b3] at h) <;>
          first
            | exact absurd h h1
            | exact absurd h h2
            | exact absurd h h3
            | exact absurd h.symm h1
            | exact absurd h.symm h2
            | exact absurd h.symm h3
            | simp [H.bb]
      have hkeep : ∀ u v, (fac a b c col).Reachable u v → (fac a b c col').Reachable u v := by
        intro u v huv
        refine reach_of_toggle (I.isCycles A.valid) f hconst ?_ huv
        intro u v u' v' h3 h4 h5 h6 h7
        obtain ⟨hu, rfl⟩ := hlost u v h3 h4
        obtain ⟨hu', rfl⟩ := hlost u' v' h5 h6
        rcases hsame u hu u' hu' h7 with rfl | rfl
        · rfl
        · rw [H.bb]; exact Sym2.eq_swap
      have hnew : ∀ g ∈ O, (fac a b c col').Reachable g (g * a) := fun g hg =>
        (I.adj hv (by simp) g (by rw [hin g hg]; exact I.ab)).reachable
      have hbe : (fac a b c col').Reachable e (e * b) := hkeep _ _ (A.old _ _
        (I.adj hv₀ (by simp) e (by
          rw [hS e heS e (mem_hex.2 (by simp))]; exact I.ab.symm)).reachable)
      refine ⟨col', hv, fun u v h => hkeep _ _ (A.old u v h), ?_, ?_⟩
      · intro e' he'
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact ⟨hnew _ ((hO _).2 (by simp)), hbe.trans (hnew _ ((hO _).2 (by simp)))⟩
        · exact ⟨hkeep _ _ (A.join e' he').1, hkeep _ _ (A.join e' he').2⟩
      · intro g
        by_cases hg : g ∈ O
        · exact Or.inr ⟨hin g hg, e, Finset.mem_insert_self _ _, hg⟩
        · rw [hout g hg]
          exact (A.same g).imp id fun ⟨h, e', he', h'⟩ =>
            ⟨h, e', Finset.mem_insert_of_mem he', h'⟩
  exact key S subset_rfl

/-- If the old cycles and the switched hexagons join everything, there is a Hamilton cycle. -/
theorem hamilton_of_switch [Fintype G] [DecidableEq G] (I : Invs a b c) {col₀ col : G → G}
    {S : Finset G} (A : After a b c col₀ S col)
    (hj : ∀ R : Setoid G, (∀ u v, (fac a b c col₀).Adj u v → R u v) →
      (∀ e ∈ S, R e (e * a) ∧ R e (e * b * a)) → ∀ x y, R x y) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h := I.hamiltonian A.valid fun g =>
    hj (fac a b c col).reachableSetoid (fun u v h => A.old u v h.reachable) A.join 1 g
  convert h

end ShortRel
