import Straight.Contract
import Straight.Pattern
import Straight.Join

/-! Closed chains of hexagons (`STRAIGHT.md`, section 6). A switch along a closed chain of `2c`
hexagons joins `3c` points to one circle and leaves the other points alone. If `c` and the number of
points are even, a tree of other hexagons gives one circle. -/

namespace Straight

universe u

open Finset SimpleGraph HardCase
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ}
  {C₀ C₁ : E → Prop}

/-- **A closed chain of hexagons.** `C₀` and `C₁` are the copies of vertices at which the chain enters
a hexagon, for the two kinds of hexagons, which alternate. From `x` the chain goes along an edge to
`Z.β x`, and there to the other hexagon of this vertex. The points at the vertices of the chain are
different (`d₁`). The third points of the hexagons of the second kind are different from them (`d₂`)
and from each other (`d₃`). -/
structure Chain (Z : Hexes E) (pt : E → Q) (C₀ C₁ : E → Prop) : Prop where
  s₀ : ∀ x, C₀ x → C₁ (Z.τ (Z.β x))
  s₁ : ∀ x, C₁ x → C₀ (Z.τ (Z.β x))
  r₀ : ∀ x, C₀ x → C₁ (Z.β (Z.τ x))
  r₁ : ∀ x, C₁ x → C₀ (Z.β (Z.τ x))
  dis : ∀ x, C₀ x → ¬ C₁ x
  two : ∀ x, C₀ x ∨ C₁ x → Z.τ (Z.β (Z.τ (Z.β x))) ≠ x
  d₁ : ∀ x y, C₀ x ∨ C₁ x → C₀ y ∨ C₁ y → pt x = pt y → x = y
  d₂ : ∀ x y, C₁ x → C₀ y ∨ C₁ y → pt (Z.α x) ≠ pt y
  d₃ : ∀ x y, C₁ x → C₁ y → pt (Z.α x) = pt (Z.α y) → x = y
  con : ∀ R : E → Prop, (∀ x, C₀ x ∨ C₁ x → (R x ↔ R (Z.τ (Z.β x)))) →
    ∀ x y, C₀ x ∨ C₁ x → C₀ y ∨ C₁ y → R x → R y

/-- Both copies of the vertices of the chain. -/
def Pc (Z : Hexes E) (C₀ C₁ : E → Prop) (x : E) : Prop :=
  (C₀ x ∨ C₁ x) ∨ (C₀ (Z.β x) ∨ C₁ (Z.β x))

/-- The hexagons that the chain enters in `C`. -/
def Ac (Z : Hexes E) (C : E → Prop) (z : E) : Prop := ∃ x, C x ∧ z ∈ Z.hex x

/-- The points that the switch joins. -/
noncomputable def big (Z : Hexes E) (pt : E → Q) (C₀ C₁ : E → Prop) : Finset Q :=
  univ.filter fun q => (∃ x, (C₀ x ∨ C₁ x) ∧ pt x = q) ∨ ∃ x, C₁ x ∧ pt (Z.α x) = q

lemma hexα {x z : E} (h : z ∈ Z.hex x) : Z.α z ∈ Z.hex x :=
  Sys.hex_α (Y := Z.full) (Z.full_Fr x) h

lemma hexβ {x z : E} (h : z ∈ Z.hex x) : Z.β z ∈ Z.hex x :=
  Sys.hex_β (Y := Z.full) (Z.full_Fr x) h

lemma hex_self (x : E) : x ∈ Z.hex x := Z.full.self_mem x

namespace Chain
variable (H : Circles Z pt n) (K : Chain Z pt C₀ C₁)
include H K

/-- Different hexagons of the chain have different points. -/
lemma uniq_tri {x y : E} (hx : C₀ x ∨ C₁ x) (hy : C₀ y ∨ C₁ y) (h : tri Z pt x = tri Z pt y) :
    x = y := by
  have hnx : ∀ x, pt (Z.τ (Z.β x)) = pt (Z.β x) := fun x => H.pτ _
  have hn : ∀ x, C₀ x ∨ C₁ x → C₀ (Z.τ (Z.β x)) ∨ C₁ (Z.τ (Z.β x)) := fun x h =>
    h.elim (fun h => Or.inr (K.s₀ x h)) fun h => Or.inl (K.s₁ x h)
  have hinj : ∀ x y, Z.τ (Z.β x) = Z.τ (Z.β y) → x = y := fun x y h => by
    have := congrArg (fun z => Z.β (Z.τ z)) h
    simpa only [Z.ττ, Z.ββ] using this
  have m1 : ∀ x, pt x ∈ tri Z pt x := fun x => by simp [tri]
  have m2 : ∀ x, pt (Z.τ (Z.β x)) ∈ tri Z pt x := fun x => by rw [hnx]; simp [tri]
  -- a hexagon of the second kind
  have key : ∀ x y, C₀ x ∨ C₁ x → C₁ y → tri Z pt x = tri Z pt y → x = y := by
    intro x y hx hy h
    by_contra hne
    have h1 := m1 x
    have h2 := m2 x
    rw [h] at h1 h2
    simp only [tri, mem_insert, mem_singleton] at h1 h2
    rw [← hnx y] at h1 h2
    have e1 : x = Z.τ (Z.β y) := by
      rcases h1 with h1 | h1 | h1
      · exact absurd (K.d₁ x y hx (Or.inr hy) h1) hne
      · exact absurd h1.symm (K.d₂ y x hy hx)
      · exact K.d₁ _ _ hx (hn y (Or.inr hy)) h1
    have e2 : Z.τ (Z.β x) = y := by
      rcases h2 with h2 | h2 | h2
      · exact K.d₁ _ _ (hn x hx) (Or.inr hy) h2
      · exact absurd h2.symm (K.d₂ y _ hy (hn x hx))
      · exact absurd (hinj _ _ (K.d₁ _ _ (hn x hx) (hn y (Or.inr hy)) h2)) hne
    rw [e1] at e2
    exact K.two y (Or.inr hy) e2
  rcases hy with hy | hy
  · rcases hx with hx | hx
    · by_contra hne
      have h1 := m1 x
      have h2 := m2 x
      rw [h] at h1 h2
      simp only [tri, mem_insert, mem_singleton] at h1 h2
      rw [← hnx y] at h1 h2
      have e1 : pt x = pt (Z.α y) := by
        rcases h1 with h1 | h1 | h1
        · exact absurd (K.d₁ x y (Or.inl hx) (Or.inl hy) h1) hne
        · exact h1
        · have h3 := K.d₁ _ _ (Or.inl hx) (hn y (Or.inl hy)) h1
          exact absurd (h3 ▸ K.s₀ y hy) (K.dis x hx)
      rcases h2 with h2 | h2 | h2
      · have h3 := K.d₁ _ _ (hn x (Or.inl hx)) (Or.inl hy) h2
        exact K.dis y hy (h3 ▸ K.s₀ x hx)
      · have h3 := K.d₁ _ _ (hn x (Or.inl hx)) (Or.inl hx) (h2.trans e1.symm)
        exact K.dis x hx (by have := K.s₀ x hx; rwa [h3] at this)
      · exact hne (hinj _ _ (K.d₁ _ _ (hn x (Or.inl hx)) (hn y (Or.inl hy)) h2))
    · exact (key y x (Or.inl hy) hx h.symm).symm
  · exact key x y hx hy h

lemma uniq {x y z : E} (hx : C₀ x ∨ C₁ x) (hy : C₀ y ∨ C₁ y) (h : z ∈ Z.hex x) (h' : z ∈ Z.hex y) :
    x = y :=
  K.uniq_tri H hx hy ((H.tri_hex h).symm.trans (H.tri_hex h'))

/-- The vertices and hexagons of the chain as in `Straight.Pattern`. -/
lemma pattern : Pattern Z (Pc Z C₀ C₁) (Ac Z C₀) (Ac Z C₁) := by
  have hn : ∀ x, C₀ x ∨ C₁ x → C₀ (Z.τ (Z.β x)) ∨ C₁ (Z.τ (Z.β x)) := fun x h =>
    h.elim (fun h => Or.inr (K.s₀ x h)) fun h => Or.inl (K.s₁ x h)
  have hr : ∀ x, C₀ x ∨ C₁ x → C₀ (Z.β (Z.τ x)) ∨ C₁ (Z.β (Z.τ x)) := fun x h =>
    h.elim (fun h => Or.inr (K.r₀ x h)) fun h => Or.inl (K.r₁ x h)
  have hβτ : ∀ z, Z.τ (Z.β (Z.β z)) = Z.τ z := fun z => by rw [Z.ββ]
  have hmem : ∀ z, z ∈ Z.hex (Z.β z) := fun z => by
    have := hexβ (hex_self (Z := Z) (Z.β z)); rwa [Z.ββ] at this
  -- the kind of the hexagon at a vertex of the chain
  have kind : ∀ {C : E → Prop}, (∀ x, C x → C₀ x ∨ C₁ x) → ∀ z, Pc Z C₀ C₁ z → Ac Z C z →
      C z ∨ C (Z.β z) := by
    rintro C hC z (h | h) ⟨x, hx, hzx⟩
    · left; rw [K.uniq H h (hC x hx) (hex_self z) hzx]; exact hx
    · right; rw [K.uniq H h (hC x hx) (hmem z) hzx]; exact hx
  refine ⟨fun x h => ?_, fun x h => ?_, fun x h h' => ?_, ?_, ?_, ?_, ?_, ?_, fun x h => ?_, ?_, ?_⟩
  · rcases h with h | h
    · exact Or.inr (hr x h)
    · left; rw [← hβτ]; exact hn _ h
  · rcases h with h | h
    · right; rwa [Z.ββ]
    · exact Or.inl h
  · obtain ⟨y, hy, h1⟩ : ∃ y, (C₀ y ∨ C₁ y) ∧ (y = x ∨ y = Z.β x) := by
      rcases h with h | h
      exacts [⟨x, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
    obtain ⟨y', hy', h1'⟩ : ∃ y, (C₀ y ∨ C₁ y) ∧ (y = Z.α x ∨ y = Z.β (Z.α x)) := by
      rcases h' with h | h
      exacts [⟨_, h, Or.inl rfl⟩, ⟨_, h, Or.inr rfl⟩]
    have m1 : x ∈ Z.hex y := by
      rcases h1 with rfl | rfl
      exacts [hex_self _, hmem _]
    have m2 : x ∈ Z.hex y' := by
      have : Z.α x ∈ Z.hex y' := by
        rcases h1' with rfl | rfl
        exacts [hex_self _, hmem _]
      have := hexα this; rwa [Z.αα] at this
    have h2 := K.uniq H hy hy' m1 m2
    have e1 : x ≠ Z.β (Z.α x) := fun h => by
      have h3 := congrArg Z.β h
      rw [Z.ββ] at h3; exact Z.αβ_ne x h3.symm
    rcases h1 with rfl | rfl <;> rcases h1' with rfl | rfl
    · exact Z.α_ne _ h2.symm
    · exact e1 h2
    · exact Z.αβ_ne x h2.symm
    · refine Z.α_ne x ?_
      have h3 := congrArg Z.β h2
      rw [Z.ββ, Z.ββ] at h3; exact h3.symm
  · rintro x ⟨y, h1, h2⟩; exact ⟨y, h1, hexα h2⟩
  · rintro x ⟨y, h1, h2⟩; exact ⟨y, h1, hexβ h2⟩
  · rintro x ⟨y, h1, h2⟩; exact ⟨y, h1, hexα h2⟩
  · rintro x ⟨y, h1, h2⟩; exact ⟨y, h1, hexβ h2⟩
  · rintro x ⟨y, h1, h2⟩ ⟨z, h3, h4⟩
    exact K.dis y h1 (K.uniq H (Or.inl h1) (Or.inr h3) h2 h4 ▸ h3)
  · rcases h with (h | h) | (h | h)
    exacts [Or.inl ⟨x, h, hex_self x⟩, Or.inr ⟨x, h, hex_self x⟩, Or.inl ⟨_, h, hmem x⟩,
      Or.inr ⟨_, h, hmem x⟩]
  · intro x h h1
    rcases kind (fun x h => Or.inl h) x h h1 with h2 | h2
    · exact ⟨_, K.r₀ x h2, hmem _⟩
    · refine ⟨_, K.s₀ _ h2, ?_⟩; rw [Z.ββ]; exact hex_self _
  · intro x h h1
    rcases kind (fun x h => Or.inr h) x h h1 with h2 | h2
    · exact ⟨_, K.r₁ x h2, hmem _⟩
    · refine ⟨_, K.s₁ _ h2, ?_⟩; rw [Z.ββ]; exact hex_self _

end Chain

/-! ### The circles after the switch -/

/-- A point with two exceptional vertices. Elsewhere on its circle `f` is constant on links and
diagonals. Then `f` is constant on the circle off `P`. -/
lemma Circles.two_ends (H : Circles Z pt n) {f : E → ZMod 2} (hτ : ∀ z, f (Z.τ z) = f z)
    {P : E → Prop} (hP : ∀ z, P (Z.τ z) ↔ P z) {q : Q} {e₁ e₂ : E} (h₁ : pt e₁ = q) (h₂ : pt e₂ = q)
    (p₁ : ¬ P e₁) (p₂ : ¬ P e₂)
    (ho : ∀ z, pt z = q → ¬ P z → z ≠ e₁ → z ≠ e₂ → ¬ P (Z.o z) ∧ f (Z.o z) = f z)
    (he₁ : Z.o e₁ = e₂ ∨ P (Z.o e₁)) (he₂ : Z.o e₂ = e₁ ∨ P (Z.o e₂)) :
    ∀ z, pt z = q → ¬ P z → f z = f e₁ := by
  have key : f e₂ = f e₁ := by
    by_contra hne
    let L := univ.filter fun z => (pt z = q ∧ ¬ P z) ∧ f z = f e₁
    have hL : ∀ z, z ∈ L ↔ (pt z = q ∧ ¬ P z) ∧ f z = f e₁ := fun z => by simp [L]
    have hx₀ : e₁ ∈ L := (hL _).2 ⟨⟨h₁, p₁⟩, rfl⟩
    have e1 : ∑ x ∈ L, (1 : ZMod 2) = 0 := by
      rw [half (σ := Z.τ) (c := 0) (g := fun _ => 1) (fun z hz => ?_) (fun z _ => Z.ττ z)
        (fun z _ => Z.τ_ne z) fun z _ => by rw [add_zero], zero_mul]
      rw [hL] at hz ⊢
      exact ⟨⟨(H.pτ z).trans hz.1.1, fun h => hz.1.2 ((hP z).1 h)⟩, (hτ z).trans hz.2⟩
    have e2 : ∑ x ∈ L.erase e₁, (1 : ZMod 2) = 0 := by
      rw [half (σ := Z.o) (c := 0) (g := fun _ => 1) (fun z hz' => ?_) (fun z _ => Z.oo z)
        (fun z _ => Z.o_ne z) fun z _ => by rw [add_zero], zero_mul]
      obtain ⟨n1, h3⟩ := mem_erase.1 hz'
      obtain ⟨⟨h4, h5⟩, h6⟩ := (hL _).1 h3
      have n2 : z ≠ e₂ := fun h => hne (h ▸ h6)
      obtain ⟨h7, h8⟩ := ho z h4 h5 n1 n2
      refine mem_erase.2 ⟨fun h => ?_, (hL _).2 ⟨⟨(H.po z).trans h4, h7⟩, h8.trans h6⟩⟩
      have h9 : z = Z.o e₁ := by rw [← h, Z.oo]
      rcases he₁ with h10 | h10
      · exact n2 (h9.trans h10)
      · rw [← h9] at h10; exact h5 h10
    rw [← add_sum_erase _ _ hx₀, e2, add_zero] at e1
    exact one_ne_zero e1
  intro z hz hzP
  have h3 := H.circ (fun z => if P z then f e₁ else f z) q (fun z _ => by simp only [hP, hτ])
    (fun w hw => ?_) z e₁ hz h₁
  · simpa only [hzP, p₁, ite_false] using h3
  · -- the values at opposite vertices
    have h5 : ∀ w, pt w = q → ¬ P w → ¬ P (Z.o w) → f (Z.o w) = f w := fun w hw h6 h7 => by
      by_cases n1 : w = e₁
      · subst n1
        rw [he₁.resolve_right h7]; exact key
      by_cases n2 : w = e₂
      · subst n2
        rw [he₂.resolve_right h7]; exact key.symm
      · exact (ho w hw h6 n1 n2).2
    have h6 : ∀ w, pt w = q → ¬ P w → P (Z.o w) → f w = f e₁ := fun w hw h6 h7 => by
      by_cases n1 : w = e₁
      · rw [n1]
      by_cases n2 : w = e₂
      · rw [n2]; exact key
      · exact absurd h7 (ho w hw h6 n1 n2).1
    by_cases h7 : P w <;> by_cases h8 : P (Z.o w) <;> simp only [h7, h8, ite_true, ite_false]
    · exact h6 _ ((H.po w).trans hw) h8 (by rwa [Z.oo])
    · exact (h6 w hw h7 h8).symm
    · exact h5 w hw h7 h8

/-- The vertices of a hexagon on one point. -/
lemma Circles.hex_pt (H : Circles Z pt n) {z w : E} (h : z ∈ Z.hex w) (hp : pt z = pt w) :
    z = w ∨ z = Z.o w := by
  rcases Z.mem_hex.1 h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd hp (H.pα w)
  · exact absurd hp (H.pβ w)
  · rw [H.pαβ'] at hp; exact absurd hp (H.pα w)
  · rw [H.pβα] at hp; exact absurd hp (H.pβ w)
  · exact Or.inr rfl

lemma mem_hex_β {y z : E} (h : z ∈ Z.hex y) : z ∈ Z.hex (Z.β y) := by
  have h1 : Z.β y ∈ Z.hex y := hexβ (hex_self y)
  have := Sys.hex_eq (Y := Z.full) (Z.full_Fr y) h1
  rw [Hexes.hex, this]; exact h

lemma mem_hex_α {y z : E} (h : z ∈ Z.hex y) : z ∈ Z.hex (Z.α y) := by
  have h1 : Z.α y ∈ Z.hex y := hexα (hex_self y)
  have := Sys.hex_eq (Y := Z.full) (Z.full_Fr y) h1
  rw [Hexes.hex, this]; exact h

namespace Chain
variable (H : Circles Z pt n) (K : Chain Z pt C₀ C₁)
include H K

omit H in
lemma next {x : E} (h : C₀ x ∨ C₁ x) : C₀ (Z.τ (Z.β x)) ∨ C₁ (Z.τ (Z.β x)) :=
  h.elim (fun h => Or.inr (K.s₀ x h)) fun h => Or.inl (K.s₁ x h)

omit K in
lemma pt_next (x : E) : pt (Z.τ (Z.β x)) = pt (Z.β x) := H.pτ _

/-- A copy of a vertex of the chain, on its point. -/
lemma P_cases {w : E} (h : Pc Z C₀ C₁ w) : ∃ x, (C₀ x ∨ C₁ x) ∧ pt x = pt w ∧ (w = x ∨ w = Z.τ x) := by
  rcases h with h | h
  · exact ⟨w, h, rfl, Or.inl rfl⟩
  · refine ⟨Z.τ w, ?_, H.pτ w, Or.inr (Z.ττ w).symm⟩
    have := K.next h
    rwa [Z.ββ] at this

lemma big_P {w : E} (h : Pc Z C₀ C₁ w) : pt w ∈ big Z pt C₀ C₁ := by
  obtain ⟨x, hx, h1, -⟩ := K.P_cases H h
  exact mem_filter.2 ⟨mem_univ _, Or.inl ⟨x, hx, h1⟩⟩

lemma big_next {x : E} (h : C₀ x ∨ C₁ x) : pt (Z.β x) ∈ big Z pt C₀ C₁ := by
  rw [← pt_next H]
  exact mem_filter.2 ⟨mem_univ _, Or.inl ⟨_, K.next h, rfl⟩⟩

/-- All points of a hexagon of the second kind are joined. -/
lemma big_B {z : E} (h : Ac Z C₁ z) : pt z ∈ big Z pt C₀ C₁ := by
  obtain ⟨x, hx, hz⟩ := h
  have h1 : pt z ∈ tri Z pt x := by rw [← H.tri_hex hz]; simp [tri]
  simp only [tri, mem_insert, mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · exact mem_filter.2 ⟨mem_univ _, Or.inl ⟨x, Or.inr hx, h1.symm⟩⟩
  · exact mem_filter.2 ⟨mem_univ _, Or.inr ⟨x, hx, h1.symm⟩⟩
  · rw [h1]; exact K.big_next H (Or.inr hx)

omit H K in
/-- The two vertices of a hexagon of the first kind that are not next to the chain. -/
lemma A_cases {z : E} (h : Ac Z C₀ z) (h1 : ¬ Pc Z C₀ C₁ z) (h2 : ¬ Pc Z C₀ C₁ (Z.α z)) :
    ∃ y, C₀ y ∧ (z = Z.o y ∨ z = Z.o (Z.β y)) := by
  obtain ⟨y, hy, hz⟩ := h
  have hP : Pc Z C₀ C₁ y := Or.inl (Or.inl hy)
  have hP' : Pc Z C₀ C₁ (Z.β y) := Or.inr (by rw [Z.ββ]; exact Or.inl hy)
  rcases Z.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hP h1
  · rw [Z.αα] at h2; exact absurd hP h2
  · exact absurd hP' h1
  · rw [Z.αα] at h2; exact absurd hP' h2
  · exact ⟨y, hy, Or.inr (Z.oβ y).symm⟩
  · exact ⟨y, hy, Or.inl rfl⟩

lemma big_A {z : E} (h : Ac Z C₀ z) (h1 : ¬ Pc Z C₀ C₁ z) (h2 : ¬ Pc Z C₀ C₁ (Z.α z)) :
    pt z ∈ big Z pt C₀ C₁ := by
  obtain ⟨y, hy, rfl | rfl⟩ := A_cases h h1 h2
  · rw [H.po]; exact mem_filter.2 ⟨mem_univ _, Or.inl ⟨y, Or.inl hy, rfl⟩⟩
  · rw [H.po]; exact K.big_next H (Or.inl hy)

/-- The pairing keeps the points apart, if the joined points are seen as one. -/
lemma base_proj (z : E) : proj (big Z pt C₀ C₁) (pt (cbase Z (Pc Z C₀ C₁) (Ac Z C₀) (Ac Z C₁) z)) =
    proj (big Z pt C₀ C₁) (pt z) := by
  have W := K.pattern H
  have key : ∀ {p q : Q}, p ∈ big Z pt C₀ C₁ → q ∈ big Z pt C₀ C₁ →
      proj (big Z pt C₀ C₁) p = proj (big Z pt C₀ C₁) q := fun hp hq => by
    rw [proj_none.2 hp, proj_none.2 hq]
  by_cases hB : Ac Z C₁ z
  · rw [W.base_B hB]; exact key (K.big_B H (W.Bβ _ hB)) (K.big_B H hB)
  by_cases hA : Ac Z C₀ z
  · by_cases h1 : Pc Z C₀ C₁ z
    · rw [W.base_AP hA h1]; exact key (K.big_P H (W.Pβ _ h1)) (K.big_P H h1)
    by_cases h2 : Pc Z C₀ C₁ (Z.α z)
    · rw [W.base_Ao hA h2, H.po]
    · rw [W.base_A hA h1 h2]
      exact key (K.big_A H (W.Aα _ hA) h2 (by rwa [Z.αα])) (K.big_A H hA h1 h2)
  · rw [Pattern.base_free hA hB, H.po]

/-- The opposite vertex of a copy of a vertex of the chain is not such a copy. -/
lemma P_o {x : E} (h : Pc Z C₀ C₁ x) : ¬ Pc Z C₀ C₁ (Z.o x) := by
  have W := K.pattern H
  rw [Z.o_eq, W.Pβ_iff]
  exact W.Pα _ (W.Pβ _ h)

section Const
variable {f : E → ZMod 2} (hτ : ∀ x, f (Z.τ x) = f x)
  (hb : ∀ x, f (cbase Z (Pc Z C₀ C₁) (Ac Z C₀) (Ac Z C₁) x) = f x)
include hτ hb

/-- The other points do not change. -/
lemma const_out {x y : E} (hq : pt x ∉ big Z pt C₀ C₁) (hxy : pt y = pt x) : f y = f x := by
  have W := K.pattern H
  refine H.circ f (pt x) (fun z _ => hτ z) (fun z hz => ?_) y x hxy rfl
  have h1 := hb z
  have hB : ¬ Ac Z C₁ z := fun h => hq (hz ▸ K.big_B H h)
  by_cases hA : Ac Z C₀ z
  · by_cases h2 : Pc Z C₀ C₁ (Z.α z)
    · rwa [W.base_Ao hA h2] at h1
    · exact absurd (hz ▸ K.big_A H hA (fun h => hq (hz ▸ K.big_P H h)) h2) hq
  · rwa [Pattern.base_free hA hB] at h1

/-- The point at a vertex of the chain. -/
lemma const_vertex {x : E} (hx : C₀ x ∨ C₁ x) {z : E} (hz : pt z = pt x) (hzP : ¬ Pc Z C₀ C₁ z) :
    f z = f (Z.o x) := by
  have W := K.pattern H
  have hP : Pc Z C₀ C₁ x := Or.inl hx
  have hat : ∀ w, Pc Z C₀ C₁ w → pt w = pt x → w = x ∨ w = Z.τ x := fun w hw h => by
    obtain ⟨y, hy, h1, h2⟩ := K.P_cases H hw
    obtain rfl := K.d₁ y x hy hx (h1.trans h)
    exact h2
  refine H.two_ends (q := pt x) (e₁ := Z.o x) (e₂ := Z.o (Z.τ x)) hτ (fun z => W.Pτ_iff) (H.po x)
    ((H.po _).trans (H.pτ x)) (K.P_o H hP) (K.P_o H (W.Pτ _ hP)) (fun w hw h1 h2 h3 => ?_)
    (Or.inr (by rw [Z.oo]; exact hP)) (Or.inr (by rw [Z.oo]; exact W.Pτ _ hP)) z hz hzP
  refine ⟨fun h4 => ?_, ?_⟩
  · rcases hat _ h4 ((H.po w).trans hw) with h5 | h5
    · exact h2 (by rw [← h5, Z.oo])
    · exact h3 (by rw [← h5, Z.oo])
  have h4 := hb w
  by_cases hB : Ac Z C₁ w
  · exfalso
    obtain ⟨y, hy, hwy⟩ := hB
    have h5 : pt w ∈ tri Z pt y := by rw [← H.tri_hex hwy]; simp [tri]
    simp only [tri, mem_insert, mem_singleton] at h5
    rw [hw] at h5
    rcases h5 with h5 | h5 | h5
    · obtain rfl := K.d₁ x y hx (Or.inr hy) h5
      rcases H.hex_pt hwy hw with rfl | rfl
      exacts [h1 hP, h2 rfl]
    · exact K.d₂ y x hy hx h5.symm
    · rw [← pt_next H] at h5
      have h6 := K.d₁ x _ hx (K.next (Or.inr hy)) h5
      have h7 : Z.β y = Z.τ x := by rw [h6, Z.ττ]
      have h8 := mem_hex_β hwy
      rw [h7] at h8
      rcases H.hex_pt h8 (hw.trans (H.pτ x).symm) with rfl | rfl
      exacts [h1 (W.Pτ _ hP), h3 rfl]
  by_cases hA : Ac Z C₀ w
  · by_cases h5 : Pc Z C₀ C₁ (Z.α w)
    · rwa [W.base_Ao hA h5] at h4
    · exfalso
      obtain ⟨y, hy, rfl | rfl⟩ := A_cases hA h1 h5
      · rw [H.po] at hw
        exact h2 (by rw [K.d₁ y x (Or.inl hy) hx hw])
      · rw [H.po, ← pt_next H] at hw
        have h6 := K.d₁ _ x (K.next (Or.inl hy)) hx hw
        exact h3 (by rw [← h6, Z.ττ])
  · rwa [Pattern.base_free hA hB] at h4

/-- The third point of a hexagon of the second kind. -/
lemma const_third {x : E} (hx : C₁ x) {z : E} (hz : pt z = pt (Z.α x)) : f z = f (Z.α x) := by
  have W := K.pattern H
  have hno : ∀ w, pt w = pt (Z.α x) → ¬ Pc Z C₀ C₁ w := fun w hw h => by
    obtain ⟨y, hy, h1, -⟩ := K.P_cases H h
    exact K.d₂ x y hx hy (hw.symm.trans h1.symm)
  refine H.two_ends (q := pt (Z.α x)) (e₁ := Z.α x) (e₂ := Z.o (Z.α x)) hτ (fun z => W.Pτ_iff) rfl
    (H.po _) (hno _ rfl) (hno _ (H.po _)) (fun w hw h1 h2 h3 => ⟨hno _ ((H.po w).trans hw), ?_⟩)
    (Or.inl rfl) (Or.inl (Z.oo _)) z hz (hno _ hz)
  have h4 := hb w
  by_cases hB : Ac Z C₁ w
  · exfalso
    obtain ⟨y, hy, hwy⟩ := hB
    have h5 : pt w ∈ tri Z pt y := by rw [← H.tri_hex hwy]; simp [tri]
    simp only [tri, mem_insert, mem_singleton] at h5
    rw [hw] at h5
    rcases h5 with h5 | h5 | h5
    · exact K.d₂ x y hx (Or.inr hy) h5
    · obtain rfl := K.d₃ x y hx hy h5
      rcases H.hex_pt (mem_hex_α hwy) hw with h6 | h6
      exacts [h2 h6, h3 h6]
    · rw [← pt_next H] at h5
      exact K.d₂ x _ hx (K.next (Or.inr hy)) h5
  by_cases hA : Ac Z C₀ w
  · by_cases h5 : Pc Z C₀ C₁ (Z.α w)
    · rwa [W.base_Ao hA h5] at h4
    · exfalso
      obtain ⟨y, hy, rfl | rfl⟩ := A_cases hA h1 h5
      · rw [H.po] at hw; exact K.d₂ x y hx (Or.inl hy) hw.symm
      · rw [H.po, ← pt_next H] at hw
        exact K.d₂ x _ hx (K.next (Or.inl hy)) hw.symm
  · rwa [Pattern.base_free hA hB] at h4

/-- One step along the chain. -/
lemma const_step {x : E} (hx : C₀ x ∨ C₁ x) : f (Z.o (Z.τ (Z.β x))) = f (Z.o x) := by
  have W := K.pattern H
  have hP : Pc Z C₀ C₁ x := Or.inl hx
  have h0 : ¬ Pc Z C₀ C₁ (Z.o (Z.β x)) := K.P_o H (W.Pβ _ hP)
  have h1 : f (Z.o (Z.β x)) = f (Z.o (Z.τ (Z.β x))) :=
    K.const_vertex H hτ hb (K.next hx) ((H.po _).trans (pt_next H x).symm) h0
  rw [← h1]
  have h2 := hb (Z.o x)
  have h3 : Z.α (Z.o x) = Z.o (Z.β x) := by rw [Z.αo, Z.oβ]
  rcases hx with hx | hx
  · rw [W.base_A (W.Ao_iff.2 ⟨x, hx, hex_self x⟩) (K.P_o H hP) (by rwa [h3]), h3] at h2
    exact h2
  · have hB : Ac Z C₁ x := ⟨x, hx, hex_self x⟩
    rw [W.base_B (W.Bo_iff.2 hB), Z.βo, ← Z.oα, K.const_third H hτ hb hx (H.po _)] at h2
    have h4 := hb (Z.α x)
    rw [W.base_B (W.Bα _ hB), ← Z.oβ] at h4
    exact h4.trans h2

/-- All joined points are on one circle. -/
lemma const_big {z w : E} (hz : pt z ∈ big Z pt C₀ C₁) (hw : pt w ∈ big Z pt C₀ C₁)
    (hzP : ¬ Pc Z C₀ C₁ z) (hwP : ¬ Pc Z C₀ C₁ w) : f z = f w := by
  have key : ∀ z, pt z ∈ big Z pt C₀ C₁ → ¬ Pc Z C₀ C₁ z → ∃ x, (C₀ x ∨ C₁ x) ∧ f z = f (Z.o x) := by
    intro z hz hzP
    rcases (mem_filter.1 hz).2 with ⟨x, hx, h⟩ | ⟨x, hx, h⟩
    · exact ⟨x, hx, K.const_vertex H hτ hb hx h.symm hzP⟩
    · refine ⟨x, Or.inr hx, ?_⟩
      have W := K.pattern H
      have h2 := hb (Z.o x)
      rw [W.base_B (W.Bo_iff.2 ⟨x, hx, hex_self x⟩), Z.βo, ← Z.oα,
        K.const_third H hτ hb hx (H.po _)] at h2
      rw [K.const_third H hτ hb hx h.symm, h2]
  obtain ⟨x, hx, h1⟩ := key z hz hzP
  obtain ⟨y, hy, h2⟩ := key w hw hwP
  have h3 := K.con (fun y => f (Z.o y) = f (Z.o x))
    (fun y hy => by rw [K.const_step H hτ hb hy]) x y hx hy rfl
  rw [h1, h2, h3]

end Const

/-- The hexagons of the chain have two joined points. -/
lemma fr_of_kept {x : E} (h : KeptB Z pt (big Z pt C₀ C₁) x) : ¬ Ac Z C₀ x ∧ ¬ Ac Z C₁ x := by
  have key : ∀ y, C₀ y ∨ C₁ y → x ∈ Z.hex y → False := fun y hy hx => by
    have h1 : 1 < ((tri Z pt x).filter fun p => p ∈ big Z pt C₀ C₁).card := by
      refine one_lt_card.2 ⟨pt y, mem_filter.2 ⟨?_, K.big_P H (Or.inl hy)⟩, pt (Z.β y),
        mem_filter.2 ⟨?_, K.big_next H hy⟩, (H.pβ y).symm⟩ <;> rw [H.tri_hex hx] <;> simp [tri]
    unfold KeptB at h; omega
  exact ⟨fun ⟨y, hy, hx⟩ => key y (Or.inl hy) hx, fun ⟨y, hy, hx⟩ => key y (Or.inr hy) hx⟩

/-- **From a tree to one circle.** A spanning tree of other hexagons, after the joined points are
merged, gives matchings of all other hexagons with one circle. -/
theorem oc_of_tree (hC : ∃ x, C₀ x ∨ C₁ x) {T : Finset {x : E // KeptB Z pt (big Z pt C₀ C₁) x}}
    (hT : IsForest (ctriB Z pt (big Z pt C₀ C₁)) T)
    (hcard : 2 * T.card + 1 = Fintype.card (Option {p // p ∉ big Z pt C₀ C₁})) :
    ∃ st, (K.pattern H).sys.Inv st ∧ (K.pattern H).sys.OC (Pc Z C₀ C₁) st ∧
      ∀ x, (K.pattern H).sys.Fr x → st x ≠ 2 := by
  have W := K.pattern H
  obtain ⟨x₀, hx₀⟩ := hC
  have hB0 : (big Z pt C₀ C₁).Nonempty := ⟨_, K.big_P H (Or.inl hx₀)⟩
  have htv : ∀ t, ctriB Z pt (big Z pt C₀ C₁) t = {proj (big Z pt C₀ C₁) (pt t.1),
      proj (big Z pt C₀ C₁) (pt (Z.α t.1)), proj (big Z pt C₀ C₁) (pt (Z.β t.1))} := fun t => by
    simp [ctriB, tri, image_insert]
  have hm := (Graphic.isMatching_iff_isForest (𝕜 := ZMod 2) htv T).2 hT
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => CharTwo.sub_eq_add x y
  have hFr : ∀ t ∈ T.image Subtype.val, (K.pattern H).sys.Fr t := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := mem_image.1 ht
    exact K.fr_of_kept H s.2
  have hind : ∀ R : Finset E, R ⊆ T.image Subtype.val → (K.pattern H).sys.Indep (fun _ => 0) R := by
    intro R hR
    refine indep_of_matching (RingHom.id (ZMod 2)) hm (fun _ _ _ _ h => Subtype.ext h)
      (fun A : Option {p // p ∉ big Z pt C₀ C₁} => LinearMap.proj A) (fun u hu => funext hu)
      (fun A x => if A = proj (big Z pt C₀ C₁) (pt x) then 1 else 0) (fun _ => 0)
      (fun A => ⟨fun x => ?_, fun x => ?_, fun x _ => by simp⟩) (fun t _ A => ?_)
      (fun t _ A => ?_) hR
    · change (if A = proj (big Z pt C₀ C₁) (pt (Z.τ x)) then (1 : ZMod 2) else 0) + _ = _
      rw [H.pτ]; simp
    · change (if A = proj (big Z pt C₀ C₁)
        (pt (cbase Z (Pc Z C₀ C₁) (Ac Z C₀) (Ac Z C₁) x)) then (1 : ZMod 2) else 0) + _ = _
      rw [K.base_proj H]; simp
    · simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub,
        RingHom.id_apply]
      rfl
    · simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub,
        RingHom.id_apply]
      rfl
  obtain ⟨R, hR1, hR2, hR3⟩ := (K.pattern H).sys.exists_reps (T.image Subtype.val) hFr
  have hRF : ∀ t ∈ R, (K.pattern H).sys.Fr t := fun t ht => hFr t (hR1 ht)
  have hP : ∀ x, (K.pattern H).sys.Fr x → ¬ Pc Z C₀ C₁ x := fun x h h' =>
    (W.PAB x h').elim h.1 h.2
  have hone := Sys.oc_on hRF hR3 (hind R hR1) (P := Pc Z C₀ C₁) fun f hτ hb hf x y hx hy => ?_
  · obtain ⟨st, h3, h4, h5⟩ := Sys.exists_state hP (Sys.inv_on hRF) hone
    exact ⟨st, h3, h4, h5⟩
  · -- the hexagons connect all circles
    have h1 : classes (joinS (ctriB Z pt (big Z pt C₀ C₁)) (T : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hT; omega
    have hsubs := (Nat.card_eq_one_iff_unique.1 h1).1
    have : Nonempty E := ⟨x₀⟩
    have hself : ∀ x y, ¬ Pc Z C₀ C₁ x → ¬ Pc Z C₀ C₁ y →
        proj (big Z pt C₀ C₁) (pt x) = proj (big Z pt C₀ C₁) (pt y) → f x = f y := by
      intro x y hx hy h
      by_cases h3 : pt y ∈ big Z pt C₀ C₁
      · refine K.const_big H hτ hb ?_ h3 hx hy
        rw [← proj_none, h]; exact proj_none.2 h3
      · rcases proj_inj h with h4 | h4
        · exact K.const_out H hτ hb h3 h4
        · exact absurd h4.2 h3
    have hrep : ∀ A, ∃ z, ¬ Pc Z C₀ C₁ z ∧ proj (big Z pt C₀ C₁) (pt z) = A := by
      intro A
      obtain ⟨p, rfl⟩ := proj_surj hB0 A
      by_cases h3 : p ∈ big Z pt C₀ C₁
      · refine ⟨Z.o x₀, K.P_o H (Or.inl hx₀), ?_⟩
        rw [H.po, proj_none.2 h3, proj_none.2 (K.big_P H (Or.inl hx₀))]
      · obtain ⟨z, rfl⟩ := H.exists_pt p
        exact ⟨z, fun h => h3 (K.big_P H h), rfl⟩
    let Rl : Setoid (Option {p // p ∉ big Z pt C₀ C₁}) :=
      { r := fun A B => ∀ x y, ¬ Pc Z C₀ C₁ x → ¬ Pc Z C₀ C₁ y → proj (big Z pt C₀ C₁) (pt x) = A →
          proj (big Z pt C₀ C₁) (pt y) = B → f x = f y
        iseqv := by
          refine ⟨fun A x y hx hy h h' => hself x y hx hy (h.trans h'.symm),
            fun h x y hx hy hA hB => (h y x hy hx hB hA).symm, fun {A B C} h h' x y hx hy hA hC => ?_⟩
          obtain ⟨z, hz, hB⟩ := hrep B
          exact (h x z hx hz hA hB).trans (h' z y hz hy hB hC) }
    have hle : joinS (ctriB Z pt (big Z pt C₀ C₁)) (T : Set _) ≤ Rl := by
      refine Setoid.eqvGen_le ?_
      rintro A B ⟨t, ht, hA, hB⟩
      obtain ⟨r, hr, htr⟩ := hR2 t.1 (mem_image_of_mem _ ht)
      have hr' := hRF r hr
      have hc : ∀ z ∈ (K.pattern H).sys.hex r, f z = f r := by
        obtain ⟨k1, k2⟩ := hf r hr
        intro z hz
        have hbα := hb ((K.pattern H).sys.α r)
        have hbβ := hb ((K.pattern H).sys.β r)
        change f ((K.pattern H).sys.b ((K.pattern H).sys.α r)) = _ at hbα
        change f ((K.pattern H).sys.b ((K.pattern H).sys.β r)) = _ at hbβ
        rw [Sys.bα hr'] at hbα
        rw [Sys.bβ hr'] at hbβ
        rcases (K.pattern H).sys.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact k1
        · exact k2
        · rw [hbα, k1]
        · rw [hbβ, k2]
        · exact hb r
      have hval : ∀ C ∈ ctriB Z pt (big Z pt C₀ C₁) t, ∃ z, ¬ Pc Z C₀ C₁ z ∧
          proj (big Z pt C₀ C₁) (pt z) = C ∧ f z = f r := by
        intro C hC
        have m1 : t.1 ∈ (K.pattern H).sys.hex r := htr
        have hF := hFr t.1 (mem_image_of_mem _ ht)
        rw [htv t] at hC
        simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact ⟨t.1, hP _ hF, rfl, hc _ m1⟩
        · exact ⟨Z.α t.1, hP _ ((K.pattern H).sys.Frα _ hF), rfl, hc _ (Sys.hex_α hr' m1)⟩
        · exact ⟨Z.β t.1, hP _ ((K.pattern H).sys.Frβ _ hF), rfl, hc _ (Sys.hex_β hr' m1)⟩
      obtain ⟨z, hz, hzA, hz'⟩ := hval A hA
      obtain ⟨w, hw, hwB, hw'⟩ := hval B hB
      intro x y hx hy hxA hyB
      rw [hself x z hx hz (hxA.trans hzA.symm), hself y w hy hw (hyB.trans hwB.symm), hz', hw']
    exact hle (Quotient.exact (Subsingleton.elim (Quotient.mk _ (proj (big Z pt C₀ C₁) (pt x)))
      (Quotient.mk _ (proj (big Z pt C₀ C₁) (pt y))))) x y hx hy rfl rfl

/-- The number of joined points. -/
lemma card_big : (big Z pt C₀ C₁).card = 3 * (univ.filter C₁).card := by
  have e1 : big Z pt C₀ C₁ = (univ.filter fun x => C₀ x ∨ C₁ x).image pt ∪
      (univ.filter C₁).image fun x => pt (Z.α x) := by
    ext q
    simp only [big, mem_filter, mem_univ, true_and, mem_union, mem_image]
  have e2 : (univ.filter C₀).card = (univ.filter C₁).card := by
    refine card_nbij' (fun x => Z.τ (Z.β x)) (fun x => Z.β (Z.τ x)) ?_ ?_ ?_ ?_
    · intro x hx; simpa using K.s₀ x (by simpa using hx)
    · intro x hx; simpa using K.r₁ x (by simpa using hx)
    · intro x _; simp only [Z.ττ, Z.ββ]
    · intro x _; simp only [Z.ττ, Z.ββ]
  have e3 : (univ.filter fun x => C₀ x ∨ C₁ x).card = (univ.filter C₀).card + (univ.filter C₁).card := by
    rw [filter_or, card_union_of_disjoint]
    exact disjoint_left.2 fun x h1 h2 => K.dis x (mem_filter.1 h1).2 (mem_filter.1 h2).2
  rw [e1, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, e3, e2]
  · ring
  · intro x hx y hy h
    exact K.d₃ x y (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 h
  · intro x hx y hy h
    exact K.d₁ x y (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 h
  · refine disjoint_left.2 fun q h1 h2 => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
    obtain ⟨y, hy, h⟩ := mem_image.1 h2
    exact K.d₂ y x (mem_filter.1 hy).2 (mem_filter.1 hx).2 h

end Chain

/-- **A switch along a closed chain of hexagons.** Every vertex is on two hexagons, two points are on
at most one hexagon, and the number of points is even. There is a closed chain of `2c` hexagons with
`c` even, and every point is on at least `12c` hexagons. Then there is a Hamilton cycle. -/
theorem PS.cycle_chain {V : Type u} [Fintype V] {Γ : Type*} [Group Γ] [MulAction Γ Q] {π : E → V}
    (H : PS Z pt n) (S : Symm Z pt (fun _ => True) n Γ) (K : Chain Z pt C₀ C₁)
    (hv : Even (Fintype.card Q)) (h0 : 0 < (univ.filter C₁).card) (he : Even (univ.filter C₁).card)
    (hn : 12 * (univ.filter C₁).card ≤ n) (hπ : ∀ x y, π x = π y ↔ y = x ∨ y = Z.τ x)
    (hsur : Function.Surjective π) (X : SimpleGraph V) (hXα : ∀ x, X.Adj (π x) (π (Z.α x)))
    (hXβ : ∀ x, X.Adj (π x) (π (Z.β x))) (hne : ∀ x, π (Z.α x) ≠ π (Z.β x))
    (hne4 : ∀ x, π (Z.α x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.α x) ≠ π (Z.β (Z.τ x)) ∧
      π (Z.β x) ≠ π (Z.α (Z.τ x)) ∧ π (Z.β x) ≠ π (Z.β (Z.τ x))) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  have hc := K.card_big H.toCircles
  obtain ⟨k, hk⟩ := he
  have hodd : Odd (Fintype.card (Option {p // p ∉ big Z pt C₀ C₁})) := by
    have e : Fintype.card {p // p ∉ big Z pt C₀ C₁} = Fintype.card Q - (big Z pt C₀ C₁).card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have := card_le_univ (big Z pt C₀ C₁)
    rw [Fintype.card_option, e]
    refine ((Nat.even_sub this).2 (iff_of_true hv ?_)).add_one
    rw [hc, hk]; exact ⟨3 * k, by ring⟩
  obtain ⟨T, h1, h2⟩ := H.exists_tree_contract S (B := big Z pt C₀ C₁) (by omega) (by omega) hodd
  obtain ⟨x, hx⟩ := card_pos.1 h0
  obtain ⟨st, h3, h4, h5⟩ := K.oc_of_tree H.toCircles ⟨x, Or.inr (mem_filter.1 hx).2⟩ h1 h2
  exact (K.pattern H.toCircles).ham hπ hsur h3 h5 h4 X hXα hXβ hne hne4 v

end Straight
