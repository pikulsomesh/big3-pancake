import LoopSurface.Small
import HardCase.TheoremH

/-! The Corollary of `lovasz/LOOP_SURFACE.md`: a family of loops whose surface is connected and has a
nondegenerate intersection form, with an even number of visited points that is at least 4 and at most
`d/12`, gives a Hamilton cycle. -/

namespace LoopSurface

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop ShortRings Equiv Module HardCase

universe u
variable {G : Type u} [Group G] [Fintype G] {a b c : G}
variable {χ : G →* ℤˣ} (P : Odd3 a b c χ) {π : Perm G} (hπ : IsLoops a b c χ π)
include P hπ

/-- A `b`- or `c`-edge is kept, or its point is visited. -/
lemma kept_or_on {s : G} (hs : s = b ∨ s = c) (u : G) :
    (toggled a b c π).Adj u (u * s) ∨ OnLoop b c π (u : Pt b c) := by
  have key : ∀ u, χ u = -1 → (toggled a b c π).Adj u (u * s) ∨ OnLoop b c π (u : Pt b c) := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := sym2_parity P u hu
    rcases odd_edge P hπ hg hs with h | ⟨h, -⟩
    exacts [Or.inl h, Or.inr (onLoop_step P hπ h).2]
  have hs' := ss (invs P) (s := s) (by tauto)
  rcases Int.units_eq_one_or (χ u) with hu | hu
  · have := key (u * s) (by rw [odd_mul (chi P (by tauto)), hu])
    rw [hs', pt_mul hs] at this
    exact this.imp (fun h => h.symm) id
  · exact key u hu

/-- If one cycle is left on the visited points, it contains all their elements. -/
lemma reach_of_one (h1 : zCycles a b c π = 1) {u v : G} (hu : OnLoop b c π (u : Pt b c))
    (hv : OnLoop b c π (v : Pt b c)) : (toggled a b c π).Reachable u v := by
  have := (Nat.card_eq_one_iff_unique.1 h1).1
  have e := Subsingleton.elim
    (⟨_, (onZ_iff P hπ u).2 hu⟩ : {C // OnZ a b c π C}) ⟨_, (onZ_iff P hπ v).2 hv⟩
  exact SimpleGraph.ConnectedComponent.eq.1 (congrArg Subtype.val e)

/-- **Corollary** of `LOOP_SURFACE.md`. The graph is the bipartite Cayley graph of `a, b, c` with
`(ab)³ = 1` and `a ∉ ⟨b, c⟩`, and the number of points is even. Suppose the surface of a family of
disjoint loops is connected, its intersection form is nondegenerate, and the number `λ` of visited
points is even with `4 ≤ λ ≤ d/12`, where `d` is the number of neighbours of a point. Then there is a
Hamilton cycle. -/
theorem corollary [DecidableEq G] (h3 : (a * b) ^ 3 = 1) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (haD : a ∉ Subgroup.closure {b, c}) (hv : Even (Nat.card (Pt b c))) (hS : Conn a b c π)
    (hnd : ∀ x : H1 a b c π, (∀ y, interForm P hπ x y = 0) → x = 0)
    (hev : Even (visited b c π)) (h4 : 4 ≤ visited b c π)
    (hd : 12 * visited b c π ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have I := invs P
  have h1 := (one_cycle_iff P hπ hS).2 hnd
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hbraid : a * b * a = b * a * b := by
    have h : a * b * a * b * a * b = 1 := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h3
    have h5 : a * b * a = (b * a * b)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]; simpa only [mul_assoc] using h
    rw [h5, mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2,
      inv_eq_of_mul_eq_one_left I.b2, mul_assoc]
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, hbraid, hbD⟩, I.c2, rfl, hgen, haD⟩
  let Z : Finset (Pt b c) := Finset.univ.filter fun p => OnLoop b c π p
  have hZ : ∀ p, p ∈ Z ↔ OnLoop b c π p := fun p => by simp [Z]
  have hZc : Z.card = visited b c π := by
    rw [visited, Nat.card_eq_fintype_card, Fintype.card_subtype]
  obtain ⟨S, hS1, hS2⟩ := theoremH (Z := Z) H hv (by rwa [hZc]) (by rwa [hZc]) (by rwa [hZc])
  obtain ⟨col, hcol, e⟩ := (toggled_twoFactor P hπ).exists_col I
  have hedge : ∀ s, (s = b ∨ s = c) → ∀ g, (toggled a b c π).Reachable g (g * s) := by
    intro s hs g
    rcases kept_or_on P hπ hs g with h | h
    · exact h.reachable
    · exact reach_of_one P hπ h1 h (by rwa [pt_mul hs])
  have hG : HardCase.Good a b c (Z : Set (Pt b c)) ∅ col := by
    refine ⟨hcol, fun g => e ▸ hedge b (by simp) g, fun g => e ▸ hedge c (by simp) g,
      fun g g' hg hg' => e ▸ reach_of_one P hπ h1 ((hZ _).1 hg) ((hZ _).1 hg'), by simp,
      fun g => ?_⟩
    by_cases h : col g = a
    · exact Or.inl h
    · right
      intro R hR
      have hadj := (fac_iff I hcol (s := a) (by simp) g).2 (Ne.symm h)
      rw [← e] at hadj
      rcases edge_points P hπ hadj with h5 | ⟨h5, h6⟩
      · rw [h5]
      · exact hR.1 _ ((hZ _).2 h5) _ ((hZ _).2 h6)
  exact H.toHex.hamiltonian I rfl (Finset.card_pos.1 (by omega)) hG hS1 hS2

end LoopSurface
