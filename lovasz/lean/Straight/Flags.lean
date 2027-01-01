import Straight.Main

/-! Graphs in which every vertex is on two hexagons (`STRAIGHT.md`, Theorem 10). A vertex is written
twice, once for each of its hexagons, and the two copies are joined by a link. On the point whose links
are left out, hexagons of two patterns alternate, so that every vertex is used once. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

section
variable {E V : Type u} [Fintype E] [Fintype V] {Z : Hexes E} {π : E → V}

/-- **From one circle to a Hamilton cycle, two hexagons at every vertex.** The map `π` forgets to which
of its two hexagons a vertex belongs. At a vertex of `P` both edges of the copy on a hexagon with `cr`
are used, at every other vertex one edge of each copy. -/
theorem ham_flags (hπ : ∀ x y, π x = π y ↔ y = x ∨ y = Z.τ x) (hsur : Function.Surjective π)
    {P cr : E → Prop} (W : Z.Good P cr) (hcr : ∀ x, P x → (cr (Z.τ x) ↔ ¬ cr x))
    {st : E → Fin 3} (hst : W.sys.Inv st) (h2 : ∀ x, Z.Free P x → st x ≠ 2)
    (h : W.sys.OC P st) (X : SimpleGraph V) (hXα : ∀ x, X.Adj (π x) (π (Z.α x)))
    (hXβ : ∀ x, X.Adj (π x) (π (Z.β x))) (hne : ∀ x, π (Z.α x) ≠ π (Z.β x))
    (hne4 : ∀ x, π (Z.α x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.α x) ≠ π (Z.β (Z.τ x)) ∧
      π (Z.β x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.β x) ≠ π (Z.β (Z.τ x))) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  have hπτ : ∀ x, π (Z.τ x) = π x := fun x => ((hπ x _).2 (Or.inr rfl)).symm
  -- the copy of a vertex that is used first
  have hs : ∀ v, ∃ x, π x = v ∧ (P x → cr x) := fun v => by
    obtain ⟨x, rfl⟩ := hsur v
    by_cases h1 : P x → cr x
    · exact ⟨x, rfl, h1⟩
    · push Not at h1
      exact ⟨Z.τ x, hπτ x, fun _ => (hcr x h1.1).2 h1.2⟩
  choose s hs1 hs2 using hs
  have hsP : ∀ x, P (s (π x)) ↔ P x := fun x => by
    rcases (hπ (s (π x)) x).1 (hs1 _) with h1 | h1
    · rw [← h1]
    · nth_rw 2 [h1]; exact W.Pτ_iff.symm
  -- the state at a free hexagon
  have free : ∀ x, ¬ P x → ¬ P (Z.α x) → ¬ P (Z.β x) →
      (W.sys.pair st x = Z.α x ∨ W.sys.pair st x = Z.β x) ∧ Z.Free P (W.sys.pair st x) := by
    intro x h1 h3 h4
    have hF : W.sys.Fr x := ⟨h1, h3, h4⟩
    rcases Sys.fin3 (st x) with h0 | h0 | h0
    · rw [Sys.pair_zero hF h0]; exact ⟨Or.inl rfl, W.sys.Frα _ hF⟩
    · rw [Sys.pair_one hF h0]; exact ⟨Or.inr rfl, W.sys.Frβ _ hF⟩
    · exact absurd h0 (h2 x hF)
  have out : ∀ x, ¬ Z.Free P x → W.sys.pair st x = Z.base P cr x := fun x hF =>
    Sys.pair_out (Y := W.sys) hF
  -- the partner on the hexagon
  let m : E → E := fun x =>
    if P (Z.α x) ∧ cr x then Z.α x else if P (Z.β x) ∧ cr x then Z.β x else W.sys.pair st x
  have m1 : ∀ {x}, P (Z.α x) → cr x → m x = Z.α x := fun h1 h3 => by simp only [m, h1, h3]; simp
  have m2 : ∀ {x}, P (Z.β x) → cr x → m x = Z.β x := fun {x} h1 h3 => by
    have h' : ¬ P (Z.α x) := fun h4 => W.not_both h4 h1
    simp only [m, h1, h3, h']; simp
  have m3 : ∀ {x}, ¬ cr x → m x = W.sys.pair st x := fun h1 => by simp only [m, h1]; simp
  have m4 : ∀ {x}, ¬ P (Z.α x) → ¬ P (Z.β x) → m x = W.sys.pair st x := fun h1 h3 => by
    simp only [m, h1, h3]; simp
  -- it is a neighbour, and the relation is symmetric off `P`
  have key : ∀ x, ¬ P x → (m x = Z.α x ∨ m x = Z.β x) ∧ (P (m x) → cr (m x)) ∧
      (¬ P (m x) → m (m x) = x) := by
    intro x h1
    by_cases h3 : P (Z.α x)
    · have h4 := W.not_both h3
      by_cases hc : cr x
      · rw [m1 h3 hc]
        exact ⟨Or.inl rfl, fun _ => W.crα _ hc, fun h5 => absurd h3 h5⟩
      · have e : ∀ y, P (Z.α y) → ¬ cr y → m y = Z.β y := fun y h5 h6 => by
          rw [m3 h6, out _ fun hF => hF.2.1 h5, W.base_α' h5 h6]
        rw [e x h3 hc]
        refine ⟨Or.inr rfl, fun h5 => absurd h5 h4, fun _ => ?_⟩
        rw [e _ (by rw [← Z.oα]; exact W.Po _ h3) fun h5 => hc (W.crβ_iff.1 h5), Z.ββ]
    by_cases h4 : P (Z.β x)
    · by_cases hc : cr x
      · rw [m2 h4 hc]
        exact ⟨Or.inr rfl, fun _ => W.crβ _ hc, fun h5 => absurd h4 h5⟩
      · have e : ∀ y, P (Z.β y) → ¬ cr y → m y = Z.α y := fun y h5 h6 => by
          rw [m3 h6, out _ fun hF => hF.2.2 h5, W.base_β' h5 h6]
        rw [e x h4 hc]
        refine ⟨Or.inl rfl, fun h5 => absurd h5 h3, fun _ => ?_⟩
        rw [e _ (by rw [← Z.oβ]; exact W.Po _ h4) fun h5 => hc (W.crα_iff.1 h5), Z.αα]
    · obtain ⟨h5, h6, h7, h8⟩ := free x h1 h3 h4
      rw [m4 h3 h4]
      exact ⟨h5, fun h9 => absurd h9 h6, fun _ => by rw [m4 h7 h8, Sys.pair_pair hst]⟩
  have mα : ∀ x, P x → cr x → m (Z.α x) = x := fun x h1 h3 => by
    rw [m1 (by rwa [Z.αα]) (W.crα _ h3), Z.αα]
  have mβ : ∀ x, P x → cr x → m (Z.β x) = x := fun x h1 h3 => by
    rw [m2 (by rwa [Z.ββ]) (W.crβ _ h3), Z.ββ]
  -- the two partners of a vertex
  let p₁ : V → V := fun v => if P (s v) then π (Z.α (s v)) else π (m (s v))
  let p₂ : V → V := fun v => if P (s v) then π (Z.β (s v)) else π (m (Z.τ (s v)))
  have u1 : ∀ {v}, P (s v) → p₁ v = π (Z.α (s v)) := fun h => by simp only [p₁, h, ite_true]
  have u2 : ∀ {v}, ¬ P (s v) → p₁ v = π (m (s v)) := fun h => by simp only [p₁, h, ite_false]
  have w1 : ∀ {v}, P (s v) → p₂ v = π (Z.β (s v)) := fun h => by simp only [p₂, h, ite_true]
  have w2 : ∀ {v}, ¬ P (s v) → p₂ v = π (m (Z.τ (s v))) := fun h => by
    simp only [p₂, h, ite_false]
  have hτP : ∀ {v}, ¬ P (s v) → ¬ P (Z.τ (s v)) := fun h h' => h (W.Pτ_iff.1 h')
  -- the partner of a copy off `P` is a partner of the vertex
  have off : ∀ y, ¬ P y → π (m y) = p₁ (π y) ∨ π (m y) = p₂ (π y) := fun y h1 => by
    have h3 : ¬ P (s (π y)) := fun h4 => h1 ((hsP y).1 h4)
    rw [u2 h3, w2 h3]
    rcases (hπ (s (π y)) y).1 (hs1 _) with h4 | h4
    · left; rw [← h4]
    · right; rw [← h4]
  have on : ∀ y, P y → cr y → s (π y) = y := fun y h1 h3 => by
    rcases (hπ (s (π y)) y).1 (hs1 _) with h4 | h4
    · exact h4.symm
    · have h5 := (hsP y).2 h1
      rw [h4] at h3
      exact absurd (hs2 _ h5) ((hcr _ h5).1 h3)
  have sym : ∀ x, ¬ P x → π x = p₁ (π (m x)) ∨ π x = p₂ (π (m x)) := fun x h1 => by
    obtain ⟨k1, k2, k3⟩ := key x h1
    by_cases h3 : P (m x)
    · have h4 := on _ h3 (k2 h3)
      rw [u1 (by rwa [h4]), w1 (by rwa [h4]), h4]
      rcases k1 with h5 | h5 <;> rw [h5]
      · left; rw [Z.αα]
      · right; rw [Z.ββ]
    · have := off _ h3
      rwa [k3 h3] at this
  refine ham_of_partners X p₁ p₂ (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_)
    (fun v => ?_) (fun f fu fw => ?_) v
  · by_cases h1 : P (s v)
    · rw [u1 h1]; have := hXα (s v); rwa [hs1] at this
    · rw [u2 h1]
      rcases (key _ h1).1 with h3 | h3 <;> rw [h3]
      · have := hXα (s v); rwa [hs1] at this
      · have := hXβ (s v); rwa [hs1] at this
  · by_cases h1 : P (s v)
    · rw [w1 h1]; have := hXβ (s v); rwa [hs1] at this
    · rw [w2 h1]
      rcases (key _ (hτP h1)).1 with h3 | h3 <;> rw [h3]
      · have := hXα (Z.τ (s v)); rwa [hπτ, hs1] at this
      · have := hXβ (Z.τ (s v)); rwa [hπτ, hs1] at this
  · by_cases h1 : P (s v)
    · rw [u1 h1, w1 h1]; exact hne _
    · rw [u2 h1, w2 h1]
      obtain ⟨n1, n2, n3, n4⟩ := hne4 (s v)
      rcases (key _ h1).1 with h3 | h3 <;> rcases (key _ (hτP h1)).1 with h4 | h4 <;> rw [h3, h4]
      exacts [n1, n2, n3, n4]
  · by_cases h1 : P (s v)
    · have h3 := off _ (W.Pα _ h1)
      rw [mα _ h1 (hs2 _ h1), hs1] at h3
      rwa [u1 h1]
    · have h3 := sym _ h1
      rw [hs1] at h3
      rwa [u2 h1]
  · by_cases h1 : P (s v)
    · have h3 := off _ (W.Pβ _ h1)
      rw [mβ _ h1 (hs2 _ h1), hs1] at h3
      rwa [w1 h1]
    · have h3 := sym _ (hτP h1)
      rw [hπτ, hs1] at h3
      rwa [w2 h1]
  · -- a function that respects the partners is constant
    have fm : ∀ x, ¬ P x → f (π (m x)) = f (π x) := fun x h1 => by
      rcases off x h1 with h3 | h3 <;> rw [h3]
      exacts [fu _, fw _]
    have fP : ∀ y, P y → cr y → f (π (Z.α y)) = f (π y) ∧ f (π (Z.β y)) = f (π y) :=
      fun y h1 h3 => by
        have h4 := fm _ (W.Pα _ h1)
        have h5 := fm _ (W.Pβ _ h1)
        rw [mα y h1 h3] at h4
        rw [mβ y h1 h3] at h5
        exact ⟨h4.symm, h5.symm⟩
    have h3 := h (fun x => if P x then 0 else f (π x)) (fun x => ?_) (fun x => ?_)
    · have h4 : ∀ v, ∃ y, ¬ P y ∧ f (π y) = f v := fun v => by
        by_cases h1 : P (s v)
        · refine ⟨_, W.Pα _ h1, ?_⟩
          rw [(fP _ h1 (hs2 _ h1)).1, hs1]
        · exact ⟨s v, h1, by rw [hs1]⟩
      intro x y
      obtain ⟨x', hx, hx'⟩ := h4 x
      obtain ⟨y', hy, hy'⟩ := h4 y
      have := h3 x' y' hx hy
      simp only [hx, hy, ite_false] at this
      rw [← hx', ← hy', this]
    · change (if P (Z.τ x) then 0 else f (π (Z.τ x))) = if P x then 0 else f (π x)
      simp only [W.Pτ_iff, hπτ]
    · by_cases h1 : P x
      · rw [out _ fun hF => hF.1 h1, Hexes.base_P h1]; simp only [h1, W.Po _ h1, ite_true]
      have h4 := fm x h1
      by_cases hm : m x = W.sys.pair st x
      · rw [hm] at h4
        have h5 : ¬ P (W.sys.pair st x) := by
          by_cases hF : Z.Free P x
          · exact (free x hF.1 hF.2.1 hF.2.2).2.1
          · rw [out _ hF]
            by_cases h6 : P (Z.α x)
            · by_cases hc : cr x
              · rw [W.base_α h6 hc]; exact W.Pβ _ h6
              · rw [W.base_α' h6 hc]; exact W.not_both h6
            by_cases h7 : P (Z.β x)
            · by_cases hc : cr x
              · rw [W.base_β h7 hc]; exact W.Pα _ h7
              · rw [W.base_β' h7 hc]; exact h6
            · exact absurd ⟨h1, h6, h7⟩ hF
        simp only [h1, h5, ite_false, h4]
      · have hc : cr x := by
          by_contra hc; exact hm (m3 hc)
        by_cases h6 : P (Z.α x)
        · rw [out _ fun hF => hF.2.1 h6, W.base_α h6 hc]
          obtain ⟨h7, h8⟩ := fP _ h6 (W.crα _ hc)
          rw [Z.αα] at h7
          simp only [h1, W.Pβ _ h6, ite_false, h7, h8]
        by_cases h7 : P (Z.β x)
        · rw [out _ fun hF => hF.2.2 h7, W.base_β h7 hc]
          obtain ⟨h8, h9⟩ := fP _ h7 (W.crβ _ hc)
          rw [Z.ββ] at h9
          simp only [h1, W.Pα _ h7, ite_false, h8, h9]
        · exact absurd (m4 h6 h7) hm

end

section
variable {E Q V : Type u} [Fintype E] [Fintype Q] [Fintype V] {Z : Hexes E} {pt : E → Q} {n : ℕ}
  {Γ : Type*} [Group Γ] [MulAction Γ Q] {π : E → V}

/-- The pattern on the hexagons of `P₀` for a two-colouring `c` of the vertices: the hexagons that
meet `P₀` in vertices of colour 0 get `cr`. -/
def altCr (Z : Hexes E) (pt : E → Q) (P₀ : Q) (c : E → ZMod 2) (x : E) : Prop :=
  (pt x = P₀ ∧ c x = 0) ∨ (pt (Z.α x) = P₀ ∧ c (Z.α x) = 0) ∨ (pt (Z.β x) = P₀ ∧ c (Z.β x) = 0)

lemma altCr_α {P₀ : Q} {c : E → ZMod 2} (hpo : ∀ x, pt (Z.o x) = pt x) (hco : ∀ x, c (Z.o x) = c x)
    (x : E) : altCr Z pt P₀ c (Z.α x) ↔ altCr Z pt P₀ c x := by
  have h1 : pt (Z.β (Z.α x)) = pt (Z.β x) := by rw [← Z.oβ, hpo]
  have h2 : c (Z.β (Z.α x)) = c (Z.β x) := by rw [← Z.oβ, hco]
  unfold altCr
  rw [Z.αα, h1, h2]
  tauto

lemma altCr_β {P₀ : Q} {c : E → ZMod 2} (hpo : ∀ x, pt (Z.o x) = pt x) (hco : ∀ x, c (Z.o x) = c x)
    (x : E) : altCr Z pt P₀ c (Z.β x) ↔ altCr Z pt P₀ c x := by
  have h1 : pt (Z.α (Z.β x)) = pt (Z.α x) := by rw [← Z.oα, hpo]
  have h2 : c (Z.α (Z.β x)) = c (Z.α x) := by rw [← Z.oα, hco]
  unfold altCr
  rw [Z.ββ, h1, h2]
  tauto

/-- **Two hexagons at every vertex, an odd number of points.** Two points may have several common
hexagons. -/
theorem Circles.cycle_flags (H : Circles Z pt n) (S : Symm Z pt (fun _ => True) n Γ)
    (hv : Odd (Fintype.card Q)) (hπ : ∀ x y, π x = π y ↔ y = x ∨ y = Z.τ x)
    (hsur : Function.Surjective π) (X : SimpleGraph V) (hXα : ∀ x, X.Adj (π x) (π (Z.α x)))
    (hXβ : ∀ x, X.Adj (π x) (π (Z.β x))) (hne : ∀ x, π (Z.α x) ≠ π (Z.β x))
    (hne4 : ∀ x, π (Z.α x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.α x) ≠ π (Z.β (Z.τ x)) ∧
      π (Z.β x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.β x) ≠ π (Z.β (Z.τ x))) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨st, h1, h2, h3⟩ := H.oc_odd S hv
  exact ham_flags (P := fun _ => False) hπ hsur _ (fun _ h => h.elim) h1 (fun x _ => h3 x) h2 X
    hXα hXβ hne hne4 v

/-- **Two hexagons at every vertex, an even number `n ≥ 6` of hexagons on every point**, and two points
on at most one hexagon. The colouring `c` tells the two patterns on a point apart. -/
theorem PS.cycle_flags (H : PS Z pt n) (S : Symm Z pt (fun _ => True) n Γ) (h6 : 6 ≤ n)
    (he : Even n) {c : E → ZMod 2} (hcτ : ∀ x, c (Z.τ x) = c x + 1) (hco : ∀ x, c (Z.o x) = c x)
    (hπ : ∀ x y, π x = π y ↔ y = x ∨ y = Z.τ x)
    (hsur : Function.Surjective π) (X : SimpleGraph V) (hXα : ∀ x, X.Adj (π x) (π (Z.α x)))
    (hXβ : ∀ x, X.Adj (π x) (π (Z.β x))) (hne : ∀ x, π (Z.α x) ≠ π (Z.β x))
    (hne4 : ∀ x, π (Z.α x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.α x) ≠ π (Z.β (Z.τ x)) ∧
      π (Z.β x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.β x) ≠ π (Z.β (Z.τ x))) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  by_cases hv : Odd (Fintype.card Q)
  · exact H.toCircles.cycle_flags S hv hπ hsur X hXα hXβ hne hne4 v
  obtain ⟨x₀, -⟩ := hsur v
  have W : Z.Good (fun x => pt x = pt x₀) (altCr Z pt (pt x₀) c) :=
    H.good (altCr_α H.po hco) (altCr_β H.po hco) (pt x₀)
  have hcP : ∀ x, pt x = pt x₀ → (altCr Z pt (pt x₀) c x ↔ c x = 0) := fun x hx => by
    have h1 : pt (Z.α x) ≠ pt x₀ := fun h => H.pα x (h.trans hx.symm)
    have h2 : pt (Z.β x) ≠ pt x₀ := fun h => H.pβ x (h.trans hx.symm)
    simp [altCr, hx, h1, h2]
  obtain ⟨T, h1, h2⟩ := exists_treeS H S (P₀ := pt x₀) h6 he (Nat.not_odd_iff_even.1 hv)
  obtain ⟨st, h3, h4, h5⟩ := H.oc_of_tree W h1 h2
  refine ham_flags hπ hsur W (fun x hx => ?_) h3 h5 h4 X hXα hXβ hne hne4 v
  rw [hcP _ ((H.pτ x).trans hx), hcP _ hx, hcτ]
  generalize c x = z
  revert z; decide

end

/-! ### Hamilton paths -/

/-- The graph of two partners `u x`, `w x` at every vertex `x`. -/
def partners {V : Type*} (u w : V → V) (hu : ∀ x, u x ≠ x) (hw : ∀ x, w x ≠ x)
    (hsu : ∀ x, x = u (u x) ∨ x = w (u x)) (hsw : ∀ x, x = u (w x) ∨ x = w (w x)) :
    SimpleGraph V where
  Adj x y := y = u x ∨ y = w x
  symm := ⟨by
    rintro x y (rfl | rfl)
    exacts [hsu x, hsw x]⟩
  loopless := ⟨by
    rintro x (h | h)
    exacts [hu x h.symm, hw x h.symm]⟩

/-- If every vertex has two partners and there are at most two components, a connected graph has a
Hamilton path. -/
theorem path_of_partners {V : Type*} [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hX : X.Connected) (u w : V → V) (hu : ∀ x, X.Adj x (u x)) (hw : ∀ x, X.Adj x (w x))
    (hne : ∀ x, u x ≠ w x) (hsu : ∀ x, x = u (u x) ∨ x = w (u x))
    (hsw : ∀ x, x = u (w x) ∨ x = w (w x))
    (h3 : ∀ x y z, (partners u w (fun x => (hu x).ne') (fun x => (hw x).ne') hsu hsw).Reachable x y ∨
      (partners u w (fun x => (hu x).ne') (fun x => (hw x).ne') hsu hsw).Reachable x z ∨
      (partners u w (fun x => (hu x).ne') (fun x => (hw x).ne') hsu hsw).Reachable y z) :
    ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian := by
  set A := partners u w (fun x => (hu x).ne') (fun x => (hw x).ne') hsu hsw with hA
  have hle : A ≤ X := by
    rintro x y (rfl | rfl)
    exacts [hu x, hw x]
  have hnb : ∀ x, A.neighborSet x = {u x, w x} := fun x => by
    ext y; simp [SimpleGraph.mem_neighborSet, hA, partners]
  have hc : A.IsCycles := fun x _ => by rw [hnb]; exact Set.ncard_pair (hne x)
  have hn : ∀ x, (A.neighborSet x).Nonempty := fun x => ⟨u x, Or.inl rfl⟩
  obtain ⟨v₀⟩ := hX.nonempty
  by_cases hall : ∀ y, A.Reachable v₀ y
  · obtain ⟨p, hp⟩ := Girth6.ham_cycle hle hc hn v₀ hall
    refine ⟨_, _, p.tail, fun z => ?_⟩
    obtain ⟨p1, p2⟩ := Girth6.tail_support hp.isCycle
    exact List.count_eq_one_of_mem p1 ((p2 z).2 (hp.mem_support z))
  · push Not at hall
    obtain ⟨y, hy⟩ := hall
    exact Girth6.ham_path hle hc hn hy (fun x => (h3 v₀ y x).resolve_left hy) hX

end Straight
