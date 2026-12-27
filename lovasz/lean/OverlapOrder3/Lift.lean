import OverlapOrder3.Forced
import OverlapOrder3.Count

/-! A set `J` for a quotient of the map gives one for the map. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G G' : Type u} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

/-- `p` maps `G` onto `G'`, respects the two permutations and the walk, and all fibres have `n`
elements. -/
structure Cover (H : Zig G) (H' : Zig G') (p : G → G') (n : ℕ) : Prop where
  α : ∀ g, p (H.α g) = H'.α (p g)
  τ : ∀ g, p (H.τ g) = H'.τ (p g)
  V : ∀ g, g ∈ H.V ↔ p g ∈ H'.V
  fib : ∀ x, (Finset.univ.filter fun g => p g = x).card = n

/-- If every hexagon of `Q` has at least two edges of `L`, there is a flow on `L`. -/
lemma Zig.flow_pos (H : Zig G) {L Q : Finset G} (hL : Edges H L Q) (hQ : TC H Q) (hne : Q.Nonempty)
    (h2 : ∀ g ∈ Q, (H.τ g ∈ L ∨ H.τ (H.τ g) ∈ L)) : 0 < finrank ℚ (flow H L Q) := by
  classical
  have hcount : 2 * Q.card ≤ 3 * L.card := by
    have h1 : ∑ g, (((if g ∈ L then 1 else 0) + if (H.τ g) ∈ L then 1 else 0) +
        if (H.τ (H.τ g)) ∈ L then (1 : ℚ) else 0) = 3 * L.card := by
      simp only [Finset.sum_add_distrib]
      rw [H.sum_t (fun g => if (H.τ g) ∈ L then (1 : ℚ) else 0),
        H.sum_t (fun g => if g ∈ L then (1 : ℚ) else 0)]
      simp; ring
    have h2' : ∑ g, (if g ∈ Q then (2 : ℚ) else 0) = 2 * Q.card := by simp [mul_comm]
    have h3 : (2 * Q.card : ℚ) ≤ 3 * L.card := by
      rw [← h1, ← h2']
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : g ∈ Q
      · have t0 := h2 g hg
        have t1 := h2 _ (hQ _ hg)
        have t2 := h2 _ (hQ _ (hQ _ hg))
        rw [H.ttt] at t1 t2
        simp only [hg, ite_true]
        by_cases b0 : g ∈ L <;> by_cases b1 : (H.τ g) ∈ L <;>
          by_cases b2 : (H.τ (H.τ g)) ∈ L <;>
          simp only [b0, b1, b2, ite_true, ite_false, or_self, or_false, or_true] at t0 t1 t2 ⊢ <;>
          norm_num
      · simp only [hg, ite_false]
        split_ifs <;> norm_num
    exact_mod_cast h3
  by_cases ho : out H L Q = ∅
  · have := H.flow_lower' hL hQ hne ho
    omega
  · have := H.flow_lower hL hQ
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ho)
    omega

namespace Cover
variable {H : Zig G} {H' : Zig G'} {p : G → G'} {n : ℕ} (P : Cover H H' p n)
include P

lemma card_pre (A : Finset G') : (Finset.univ.filter fun g => p g ∈ A).card = n * A.card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun g => p g ∈ A) (f := p)
    (t := A) (fun g hg => (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2), Finset.sum_congr rfl (g := fun _ => n),
    Finset.sum_const, smul_eq_mul, mul_comm]
  intro x hx
  rw [← P.fib x]
  congr 1; ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩

lemma card_all : Fintype.card G = n * Fintype.card G' := by
  have := P.card_pre Finset.univ
  simpa using this

/-- The set `J` upstairs is the preimage. -/
theorem tree {S : Finset (Zig.Hex H')} (T : Tree H' (hexUnion H' S))
    (hc : 2 * S.card = finrank ℚ (flow H' H'.V H'.V)) :
    ∃ S₁ : Finset (Zig.Hex H), Tree H (hexUnion H S₁) ∧
      ∀ g, g ∈ hexUnion H S₁ ↔ p g ∈ hexUnion H' S := by
  classical
  let S₁ : Finset (Zig.Hex H) := Finset.univ.filter fun q => p q.out ∈ hexUnion H' S
  have pt : ∀ g, p (H.τ g) ∈ hexUnion H' S ↔ p g ∈ hexUnion H' S := fun g => by
    rw [P.τ]; exact H'.TC_iff T.tc
  have hm : ∀ g, g ∈ hexUnion H S₁ ↔ p g ∈ hexUnion H' S := by
    intro g
    rw [mem_hexUnion]
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases H.hex_cases (H.hx_out (H.hx g)) with h | h | h <;> rw [h]
    exacts [pt g, (pt _).trans (pt g)]
  have hcard : 3 * S₁.card = n * (3 * S.card) := by
    rw [← H.hexUnion_card, ← H'.hexUnion_card, ← P.card_pre]
    congr 1; ext g; rw [hm]; simp
  have b1 := H.finrank_flow
  have b2 := H'.finrank_flow
  have b3 := P.card_all
  refine ⟨S₁, H.tree_of_det S₁ (fun g hg => (P.V g).2 (T.sub ((hm g).1 hg))) ?_ ?_, hm⟩
  · intro φ hφ h0
    by_contra hne
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
    change φ g₀ ≠ 0 at hg₀
    let L : Finset G' := Finset.univ.filter fun x => ∃ g, p g = x ∧ φ g ≠ 0
    let Q : Finset G' := Finset.univ.filter fun x => x ∈ L ∨ H'.τ x ∈ L ∨ H'.τ (H'.τ x) ∈ L
    have mL : ∀ {x}, x ∈ L ↔ ∃ g, p g = x ∧ φ g ≠ 0 := by simp [L]
    have mQ : ∀ {x}, x ∈ Q ↔ x ∈ L ∨ H'.τ x ∈ L ∨ H'.τ (H'.τ x) ∈ L := by simp [Q]
    have hV : ∀ g, φ g ≠ 0 → g ∈ H.V := fun g h => by
      by_contra hv; exact h (hφ.1.1 g hv)
    have hLV : ∀ x ∈ L, x ∈ H'.V := by
      intro x hx
      obtain ⟨g, rfl, hg⟩ := mL.1 hx
      exact (P.V g).1 (hV g hg)
    have hQV : ∀ x ∈ Q, x ∈ H'.V := by
      intro x hx
      rcases mQ.1 hx with h | h | h
      · exact hLV _ h
      · exact (H'.TC_iff H'.TC_V).1 (hLV _ h)
      · exact (H'.TC_iff H'.TC_V).1 ((H'.TC_iff H'.TC_V).1 (hLV _ h))
    have two : ∀ x ∈ L, H'.τ x ∈ L ∨ H'.τ (H'.τ x) ∈ L := by
      intro x hx
      obtain ⟨g, rfl, hg⟩ := mL.1 hx
      by_contra hcon
      rw [not_or] at hcon
      have h1 : φ (H.τ g) = 0 := by
        by_contra h; exact hcon.1 (mL.2 ⟨_, P.τ g, h⟩)
      have h2 : φ (H.τ (H.τ g)) = 0 := by
        by_contra h; exact hcon.2 (mL.2 ⟨_, by rw [P.τ, P.τ], h⟩)
      have h3 := congrFun hφ.2 g
      rw [cst_apply, h1, h2] at h3
      exact hg (by simpa using h3)
    have hQ : TC H' Q := by
      intro x hx
      rw [mQ] at hx ⊢; rw [H'.ttt]; tauto
    have hE : Edges H' L Q := by
      refine ⟨fun x hx => mQ.2 (Or.inl hx), fun x hx hq => ?_⟩
      obtain ⟨g, rfl, hg⟩ := mL.1 hx
      have h1 : H.α g ∈ H.V := (P.V _).2 (by rw [P.α]; exact hQV _ hq)
      refine mL.2 ⟨_, P.α g, ?_⟩
      rw [hφ.1.2 g (hV g hg) h1]; exact neg_ne_zero.2 hg
    have h2 : ∀ x ∈ Q, H'.τ x ∈ L ∨ H'.τ (H'.τ x) ∈ L := by
      intro x hx
      rcases mQ.1 hx with h | h | h
      exacts [two x h, Or.inl h, Or.inr h]
    have hpos := H'.flow_pos hE hQ ⟨p g₀, mQ.2 (Or.inl (mL.2 ⟨g₀, rfl, hg₀⟩))⟩ h2
    obtain ⟨⟨ψ, hψ⟩, hne⟩ := finrank_pos_iff_exists_ne_zero.1 hpos
    apply hne
    refine Subtype.ext (T.det ψ ⟨⟨fun g hg => hψ.1.1 g fun h => hg (hLV _ h),
      fun g hg hga => ?_⟩, hψ.2⟩ fun g hg => hψ.1.1 g fun h => ?_)
    · by_cases hb : g ∈ L
      · by_cases hq : H'.α g ∈ Q
        · exact hψ.1.2 g hb hq
        · obtain ⟨k, rfl, hk⟩ := mL.1 hb
          have h1 : H.α k ∈ H.V := (P.V _).2 (by rwa [P.α])
          exact absurd (mQ.2 (Or.inl (mL.2 ⟨_, P.α k, by
            rw [hφ.1.2 k (hV k hk) h1]; exact neg_ne_zero.2 hk⟩))) hq
      · have hb' : H'.α g ∉ L := by
          intro h
          obtain ⟨k, hk, hk'⟩ := mL.1 h
          have e : p (H.α k) = g := by rw [P.α, hk, H'.aa]
          have h1 : H.α k ∈ H.V := (P.V _).2 (by rwa [e])
          exact hb (mL.2 ⟨_, e, by rw [hφ.1.2 k (hV k hk') h1]; exact neg_ne_zero.2 hk'⟩)
        rw [hψ.1.1 g hb, hψ.1.1 _ hb', neg_zero]
    · obtain ⟨k, rfl, hk⟩ := mL.1 h
      exact hk (h0 k ((hm k).2 hg))
  · rw [b3, ← b2, ← hc] at b1
    have e : n * (6 * (2 * S.card)) = 4 * (n * (3 * S.card)) := by ring
    omega

end Cover
end HexMap
