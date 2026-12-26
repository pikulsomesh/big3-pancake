import LoopSurface.Colour

/-! The intersection form of the surface, and Theorem P of `lovasz/LOOP_SURFACE.md`. -/

namespace LoopSurface

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop ShortRings Equiv Module

universe u
variable {G : Type u} [Group G] [Fintype G] {a b c : G}

/-! ### The statement -/

open Classical in
/-- The intersection number mod 2 of two curves `x`, `y`. Colour the regions of the discs cut by `x`.
Push `y` a little, so that it crosses each glued edge `{ga, π g}` next to the end `ga`. Inside a disc,
an arc of `y` crosses `x` an odd number of times exactly if its two ends have different colours. So
the number of crossings is the sum of the colours at the ends of the arcs of `y`: for each glued edge
of `y` one end in the disc of the loop, with colour `C g`, and one in the disc of the point, with
colour `Q (ga)`. The number does not depend on the colouring (`inter_eq`). -/
noncomputable def inter (a b c : G) (π : Perm G) (x y : G → ZMod 2) : ZMod 2 :=
  if h : ∃ C Q, Colour a b c π x C Q then
    ∑ g, y g * (h.choose g + h.choose_spec.choose (g * a)) else 0

/-- The surface is connected: elements of `π` are linked when they are on the same loop or when their
steps visit the same point. -/
def Conn (a b c : G) (π : Perm G) : Prop :=
  (∃ g, π g ≠ g) ∧ ∀ R : Setoid G, (∀ g, R g (π g)) →
    (∀ g h, π g ≠ g → π h ≠ h → ((g * a : G) : Pt b c) = (h * a : G) → R g h) →
    ∀ g h, π g ≠ g → π h ≠ h → R g h

/-- The cycles that are left on the visited points: the components of the toggled 2-factor that
contain an element of a visited point. -/
def OnZ (a b c : G) (π : Perm G) (C : (toggled a b c π).ConnectedComponent) : Prop :=
  ∃ g, (toggled a b c π).connectedComponentMk g = C ∧ OnLoop b c π (g : Pt b c)

/-- The number of cycles that are left on the visited points. -/
noncomputable def zCycles (a b c : G) (π : Perm G) : ℕ := Nat.card {C // OnZ a b c π C}

/-! ### The form -/

section
variable {χ : G →* ℤˣ} (P : Odd3 a b c χ) {π : Perm G} (hπ : IsLoops a b c χ π)

lemma Colour.add {x x' C C' Q Q' : G → ZMod 2} (h : Colour a b c π x C Q)
    (h' : Colour a b c π x' C' Q') : Colour a b c π (x + x') (C + C') (Q + Q') where
  loop g := by simp only [Pi.add_apply, h.loop, h'.loop]; ring
  jump g hg := by simp only [Pi.add_apply, h.jump g hg, h'.jump g hg]; ring
  flat u s hs hu := by simp only [Pi.add_apply, h.flat u s hs hu, h'.flat u s hs hu]

lemma Colour.smul {x C Q : G → ZMod 2} (h : Colour a b c π x C Q) (t : ZMod 2) :
    Colour a b c π (t • x) (t • C) (t • Q) where
  loop g := by simp only [Pi.smul_apply, smul_eq_mul, h.loop]; ring
  jump g hg := by simp only [Pi.smul_apply, smul_eq_mul, h.jump g hg]; ring
  flat u s hs hu := by simp only [Pi.smul_apply, h.flat u s hs hu]

include P hπ

/-- A function on the elements that is constant along the edges of the points is a function of the
point. -/
lemma const_of_edges {D : G → ZMod 2} (h : ∀ g, χ g = 1 → D (g * a * b) = D (g * a) ∧
    D (g * a * c) = D (g * a)) {u v : G} (e : (u : Pt b c) = v) : D u = D v := by
  have I := invs P
  have step : ∀ s ∈ ({b, c} : Set G), s⁻¹ = s ∧ ∀ u, D (u * s) = D u := by
    intro s hs
    have hs' : s = b ∨ s = c := by simpa using hs
    have h2 := (I.sq (s := s) (by tauto)).1
    refine ⟨inv_eq_of_mul_eq_one_left h2, fun u => ?_⟩
    have key : ∀ u, χ u = -1 → D (u * s) = D u := by
      intro u hu
      obtain ⟨g, hg, rfl⟩ := sym2_parity P u hu
      rcases hs' with rfl | rfl
      exacts [(h g hg).1, (h g hg).2]
    rcases Int.units_eq_one_or (χ u) with hu | hu
    · have := key (u * s) (by rw [odd_mul (chi P (by tauto)), hu])
      rwa [mul_assoc, h2, mul_one, eq_comm] at this
    · exact key u hu
  have key : ∀ d ∈ Subgroup.closure {b, c}, ∀ u, D (u * d) = D u := by
    intro d hd
    induction hd using Subgroup.closure_induction_right with
    | one => intro u; rw [mul_one]
    | mul_right x _ y hy ih => intro u; rw [← mul_assoc, (step y hy).2, ih]
    | mul_inv_cancel x _ y hy ih => intro u; rw [(step y hy).1, ← mul_assoc, (step y hy).2, ih]
  have := key _ (QuotientGroup.eq.1 e) u
  rw [mul_inv_cancel_left] at this
  exact this.symm

lemma const_point' {D : G → ZMod 2} (h : ∀ g, χ g = 1 → D (g * a * b) = D (g * a) ∧
    D (g * a * c) = D (g * a)) : ∃ d : Pt b c → ZMod 2, ∀ u : G, D u = d u :=
  ⟨fun p => D p.out, fun u => const_of_edges P hπ h (QuotientGroup.out_eq' _).symm⟩

/-- The intersection number can be computed with any colouring. -/
lemma inter_eq {x y C Q : G → ZMod 2} (h : Colour a b c π x C Q) (hy : y ∈ H1 a b c π) :
    inter a b c π x y = ∑ g, y g * (C g + Q (g * a)) := by
  have hex : ∃ C Q, Colour a b c π x C Q := ⟨C, Q, h⟩
  rw [inter, dif_pos hex]
  have h' := hex.choose_spec.choose_spec
  generalize hex.choose_spec.choose = Q' at *
  generalize hex.choose = C' at *
  have e : Colour a b c π 0 (C' + C) (Q' + Q) := by
    have := h'.add h
    have h0 : x + x = 0 := by ext g; exact two_smul' _
    rwa [h0] at this
  have e1 := sum_loop hy (C := C' + C) fun g => by rw [e.loop g]; simp
  obtain ⟨d, hd⟩ := const_point' P hπ (D := Q' + Q) fun g hg => by
    rcases e.odd P hπ hg with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      exact ⟨by simpa using h1, by simpa using h2⟩
  have e2 := sum_point hy d
  simp only [← hd] at e2
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← add_zero (0 : ZMod 2)]
  nth_rewrite 1 [← e1]
  rw [← e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Pi.add_apply]
  generalize C' g = p; generalize C g = q; generalize Q' (g * a) = r; generalize Q (g * a) = s
  generalize y g = t
  revert p q r s t; decide

/-- The intersection form on the first homology. -/
noncomputable def interForm : H1 a b c π →ₗ[ZMod 2] H1 a b c π →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun x y => inter a b c π x.1 y.1)
    (fun x x' y => by
      obtain ⟨C, Q, h⟩ := exists_colour P hπ x.2
      obtain ⟨C', Q', h'⟩ := exists_colour P hπ x'.2
      rw [inter_eq P hπ h y.2, inter_eq P hπ h' y.2, Submodule.coe_add,
        inter_eq P hπ (h.add h') y.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Pi.add_apply]; ring)
    (fun t x y => by
      obtain ⟨C, Q, h⟩ := exists_colour P hπ x.2
      rw [inter_eq P hπ h y.2, Submodule.coe_smul, inter_eq P hπ (h.smul t) y.2, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by
      obtain ⟨C, Q, h⟩ := exists_colour P hπ x.2
      rw [inter_eq P hπ h y.2, inter_eq P hπ h y'.2, inter_eq P hπ h (y + y').2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Submodule.coe_add, Pi.add_apply]; ring)
    (fun t x y => by
      obtain ⟨C, Q, h⟩ := exists_colour P hπ x.2
      rw [inter_eq P hπ h y.2, inter_eq P hπ h (t • y).2, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)

lemma interForm_apply (x y : H1 a b c π) : interForm P hπ x y = inter a b c π x.1 y.1 := rfl

open Classical in
/-- **Self-intersection**: `x · x` is the number of glued edges of `x` that carry the letter `c`,
mod 2. So it is odd exactly if a curve along `x` reverses the orientation. -/
theorem inter_self {x : G → ZMod 2} (hx : x ∈ H1 a b c π) :
    inter a b c π x x = ∑ g, if π g = g * a * c then x g else 0 := by
  obtain ⟨C, Q, h⟩ := exists_colour P hπ hx
  rw [inter_eq P hπ h hx]
  have I := invs P
  -- lift to integers
  let l : ZMod 2 → ℤ := fun t => t.val
  have l0 : ∀ t : ZMod 2, ((l t : ℤ) : ZMod 2) = t := by decide
  have lj : ∀ s t : ZMod 2, l (s + t) - l s = l t * (1 - 2 * l s) := by decide
  -- the loops
  have e1 : ∑ g, l (x g) * (1 - 2 * l (C g)) = 0 := by
    simp only [← lj, ← h.loop, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp π fun g => l (C g), sub_self]
  -- the points
  let ε : G → ℤ := fun g => if π g = g * a * c then 1 else 0
  have e2 : ∑ g, l (x g) * (1 - 2 * l (Q (g * a))) * (1 - 2 * ε g) = 0 := by
    have hshift : ∀ s, (s = b ∨ s = c) → ∑ g with χ g = 1, l (Q (g * a * s)) =
        ∑ g with χ g = 1, l (Q g) := by
      intro s hs
      have e1 : ∀ g : G, g * s * s = g := ss I (by tauto)
      have e2 : ∀ g : G, g * a * a = g := ss I (by simp)
      have e3 := chi P (s := s) (by tauto)
      refine Finset.sum_bij' (fun h _ => h * a * s) (fun w _ => w * s * a) ?_ ?_ ?_ ?_ ?_ <;>
        simp [e1, e2, P.xa, e3]
    have h3 : ∑ g, l (x g) * (1 - 2 * l (Q (g * a))) * (1 - 2 * ε g) =
        ∑ g with χ g = 1, (l (Q (g * a * b)) - l (Q (g * a * c))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with hg
      · have hbc : g * a * b ≠ g * a * c := fun h => P.bc (mul_left_cancel h)
        rcases h.odd P hπ hg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have : ε g = 0 := if_neg (by rw [h1]; exact hbc)
          rw [h2, h3, lj, this]; ring
        · have : ε g = 1 := if_pos h1
          rw [h2, h3, this]; linear_combination lj (Q (g * a)) (x g)
        · rw [h2, h3, hx.1 g h1]; simp [l]
      · have : π g = g := by by_contra h; exact hg (hπ g h).1
        rw [hx.1 g this]; simp [l]
    rw [h3, Finset.sum_sub_distrib, hshift b (by simp), hshift c (by simp), sub_self]
  -- combine
  have e3 : ∑ g, l (x g) * (l (C g) + l (Q (g * a)) + ε g) =
      2 * ∑ g, l (x g) * (l (C g) + l (Q (g * a)) * ε g) := by
    have h4 : 2 * ∑ g, l (x g) * (l (C g) + l (Q (g * a)) + ε g) -
        2 * (2 * ∑ g, l (x g) * (l (C g) + l (Q (g * a)) * ε g)) =
        ∑ g, l (x g) * (1 - 2 * l (C g)) -
          ∑ g, l (x g) * (1 - 2 * l (Q (g * a))) * (1 - 2 * ε g) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [e1, e2] at h4
    linarith
  have e4 := congrArg (Int.cast : ℤ → ZMod 2) e3
  push_cast at e4
  simp only [l0] at e4
  have two0 : (2 : ZMod 2) = 0 := rfl
  rw [two0, zero_mul] at e4
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) e4
  have hε : ((ε g : ℤ) : ZMod 2) = if π g = g * a * c then 1 else 0 := by
    simp only [ε]; split_ifs <;> simp
  rw [hε]
  generalize C g = p; generalize Q (g * a) = q; generalize x g = r
  split_ifs <;> revert p q r <;> decide

/-- The form is symmetric. -/
theorem inter_symm (x y : H1 a b c π) : interForm P hπ x y = interForm P hπ y x := by
  classical
  have h : ∀ z : H1 a b c π, interForm P hπ z z = ∑ g, if π g = g * a * c then z.1 g else 0 :=
    fun z => inter_self P hπ z.2
  have h1 := h (x + y)
  have e : (∑ g, if π g = g * a * c then (x + y).1 g else 0) =
      interForm P hπ x x + interForm P hπ y y := by
    rw [h, h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> simp
  rw [e] at h1
  simp only [map_add, LinearMap.add_apply] at h1
  revert h1
  generalize interForm P hπ x x = p; generalize interForm P hπ x y = q
  generalize interForm P hπ y x = r; generalize interForm P hπ y y = s
  revert p q r s; decide

/-! ### Theorem P -/

omit [Fintype G] P hπ in
/-- The point of the end of a step is on the loop. -/
lemma onLoop_step (P : Odd3 a b c χ) (hπ : IsLoops a b c χ π) [Finite G] {g : G} (hg : π g ≠ g) :
    OnLoop b c π (g : Pt b c) ∧ OnLoop b c π ((g * a : G) : Pt b c) :=
  ⟨⟨g, hg, rfl⟩, ⟨π g, moved π hg, pt_next P hπ hg⟩⟩

/-- Along an edge of the toggled 2-factor both ends are on visited points, or none. -/
lemma onLoop_adj {u v : G} (h : (toggled a b c π).Adj u v) :
    OnLoop b c π (u : Pt b c) ↔ OnLoop b c π (v : Pt b c) := by
  rcases edge_points P hπ h with h | ⟨h1, h2⟩
  · rw [h]
  · exact iff_of_true h1 h2

lemma onLoop_reach {u v : G} (h : (toggled a b c π).Reachable u v) :
    OnLoop b c π (u : Pt b c) ↔ OnLoop b c π (v : Pt b c) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih => exact (onLoop_adj P hπ h).trans ih

lemma onZ_iff (g : G) : OnZ a b c π ((toggled a b c π).connectedComponentMk g) ↔
    OnLoop b c π (g : Pt b c) := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact (onLoop_reach P hπ (SimpleGraph.ConnectedComponent.eq.1 hk)).1 h
  · exact fun h => ⟨g, rfl, h⟩

/-- Functions on the elements that are constant on the cycles that are left on the visited points,
and zero elsewhere. -/
def cycleFun (a b c : G) (π : Perm G) : Submodule (ZMod 2) (G → ZMod 2) where
  carrier := {h | (∀ u v, (toggled a b c π).Adj u v → h u = h v) ∧
    ∀ u : G, ¬ OnLoop b c π (u : Pt b c) → h u = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨k1, k2⟩
    exact ⟨fun u v h => by simp [h1 u v h, k1 u v h], fun u h => by simp [h2 u h, k2 u h]⟩
  smul_mem' := by
    rintro t x ⟨h1, h2⟩
    exact ⟨fun u v h => by simp [h1 u v h], fun u h => by simp [h2 u h]⟩

lemma finrank_cycleFun : finrank (ZMod 2) (cycleFun a b c π) = zCycles a b c π := by
  classical
  let F := toggled a b c π
  let _ : Fintype {C // OnZ a b c π C} := Fintype.ofFinite _
  let e : ({C // OnZ a b c π C} → ZMod 2) ≃ₗ[ZMod 2] cycleFun a b c π :=
    { toFun := fun f => ⟨fun g => if h : OnZ a b c π (F.connectedComponentMk g) then f ⟨_, h⟩ else 0,
        fun u v h => by
          have : F.connectedComponentMk u = F.connectedComponentMk v :=
            SimpleGraph.ConnectedComponent.eq.2 h.reachable
          simp only [this],
        fun u h => dif_neg fun h' => h ((onZ_iff P hπ u).1 h')⟩
      map_add' := fun f f' => by
        ext g; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun t f => by
        ext g; simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
      invFun := fun h C => h.1 C.1.out
      left_inv := fun f => by
        ext ⟨C, hC⟩
        have h : F.connectedComponentMk (Quot.out C) = C := Quot.out_eq C
        have h' : OnZ a b c π (F.connectedComponentMk (Quot.out C)) := by rw [h]; exact hC
        change (if h : OnZ a b c π (F.connectedComponentMk (Quot.out C)) then f ⟨_, h⟩ else 0) = _
        rw [dif_pos h']
        congr 1
        exact Subtype.ext h
      right_inv := fun h => by
        ext g
        change (if _ : OnZ a b c π (F.connectedComponentMk g) then
          h.1 (Quot.out (F.connectedComponentMk g)) else 0) = h.1 g
        split_ifs with hg
        · have h1 : F.Reachable (Quot.out (F.connectedComponentMk g)) g :=
            SimpleGraph.ConnectedComponent.eq.1 (Quot.out_eq (F.connectedComponentMk g))
          obtain ⟨w⟩ := h1
          generalize Quot.out (F.connectedComponentMk g) = o at w
          clear hg
          induction w with
          | nil => rfl
          | cons h' _ ih => rw [h.2.1 _ _ h', ih]
        · exact (h.2.2 g fun h' => hg ((onZ_iff P hπ g).2 h')).symm }
  rw [← e.finrank_eq, finrank_fintype_fun_eq_card, zCycles, Nat.card_eq_fintype_card]

/-- The `a`-edge of a step is in the toggled 2-factor. -/
lemma step_adj {g : G} (hg : π g ≠ g) : (toggled a b c π).Adj g (g * a) := by
  have h1 := (hπ g hg).1
  have h2 := (toggled_adj P hπ h1 (s := a) (by simp)).2 (by rwa [ss (invs P) (by simp)])
  rw [ss (invs P) (by simp)] at h2
  exact h2.symm

open Classical in
/-- The jumps of a function at the glued edges. -/
noncomputable def jumps (a : G) (π : Perm G) (h : G → ZMod 2) (g : G) : ZMod 2 :=
  if π g = g then 0 else h (g * a) + h (π g)

open Classical in
/-- The jumps of a function that is constant on the cycles form a cycle, and the function is a
colouring. -/
lemma jumps_colour {h : G → ZMod 2} (hh : h ∈ cycleFun a b c π) :
    Colour a b c π (jumps a π h) h h ∧ jumps a π h ∈ H1 a b c π := by
  have e : ∀ s t : ZMod 2, t = s + (s + t) := by decide
  have hC : Colour a b c π (jumps a π h) h h := by
    refine ⟨fun g => ?_, fun g hg => ?_, fun u s _ hu => (hh.1 _ _ hu).symm⟩
    · by_cases hg : π g = g
      · rw [jumps, if_pos hg, hg, add_zero]
      · rw [jumps, if_neg hg, hh.1 _ _ (step_adj P hπ hg)]; exact e _ _
    · rw [jumps, if_neg hg]; exact e _ _
  have h0 : ∀ g, π g = g → jumps a π h g = 0 := fun g hg => if_pos hg
  exact ⟨hC, h0, fun g => sum_loop_eq_zero P hπ hC.loop g,
    fun p => sum_point_eq_zero P hπ h0 hC.jump hC.flat p⟩

/-- What is orthogonal to the homology comes from a function on the loops and a function on the
points. -/
lemma split_of_orth {f : G → ZMod 2} (h : ∀ y ∈ H1 a b c π, ∑ g, y g * f g = 0) :
    ∃ (C : G → ZMod 2) (d : Pt b c → ZMod 2), (∀ g, C (π g) = C g) ∧
      ∀ g, π g ≠ g → f g = C g + d (g * a : G) := by
  classical
  let K : Submodule (ZMod 2) (G → ZMod 2) :=
    { carrier := {f | ∃ (C : G → ZMod 2) (d : Pt b c → ZMod 2), (∀ g, C (π g) = C g) ∧
        ∀ g, π g ≠ g → f g = C g + d (g * a : G)}
      zero_mem' := ⟨0, 0, fun _ => rfl, fun _ _ => by simp⟩
      add_mem' := by
        rintro f f' ⟨C, d, h1, h2⟩ ⟨C', d', h1', h2'⟩
        exact ⟨C + C', d + d', fun g => by simp [h1, h1'], fun g hg => by
          simp only [Pi.add_apply, h2 g hg, h2' g hg]; ring⟩
      smul_mem' := by
        rintro t f ⟨C, d, h1, h2⟩
        exact ⟨t • C, t • d, fun g => by simp [h1], fun g hg => by
          simp only [Pi.smul_apply, smul_eq_mul, h2 g hg]; ring⟩ }
  change f ∈ K
  refine mem_of_orth fun y hy => h y ⟨fun g hg => ?_, fun g => ?_, fun p => ?_⟩
  · have := hy (Pi.single g 1) ⟨0, 0, fun _ => rfl, fun k hk => by
      have : k ≠ g := fun h => hk (h ▸ hg)
      simp [this]⟩
    simpa [Pi.single_apply] using this
  · have := hy (fun k => if π.SameCycle g k then 1 else 0)
      ⟨fun k => if π.SameCycle g k then 1 else 0, 0, fun k => by
        simp [Perm.sameCycle_apply_right], fun k _ => by simp⟩
    simpa [Finset.sum_filter] using this
  · have := hy (fun k => if ((k * a : G) : Pt b c) = p then 1 else 0)
      ⟨0, fun q => if q = p then 1 else 0, fun _ => rfl, fun k _ => by simp⟩
    simpa [Finset.sum_filter] using this

/-- **Theorem P** of `LOOP_SURFACE.md`. Let the surface be connected. Then toggling the loops leaves
on the visited points `1 + corank` cycles, where the corank is the dimension of the radical of the
intersection form on the first homology of the surface. -/
theorem theorem_P (hS : Conn a b c π) :
    zCycles a b c π = 1 + finrank (ZMod 2) (LinearMap.ker (interForm P hπ)) := by
  classical
  rw [← finrank_cycleFun P hπ]
  let J : cycleFun a b c π →ₗ[ZMod 2] H1 a b c π :=
    { toFun := fun h => ⟨jumps a π h.1, (jumps_colour P hπ h.2).2⟩
      map_add' := fun h h' => by
        ext g
        simp only [jumps, Submodule.coe_add, Pi.add_apply]
        split_ifs
        · simp
        · ring
      map_smul' := fun t h => by
        ext g
        simp only [jumps, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp
        · ring }
  have hrange : LinearMap.range J = LinearMap.ker (interForm P hπ) := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      rw [LinearMap.mem_ker]
      ext y
      change inter a b c π (jumps a π h.1) y.1 = 0
      rw [inter_eq P hπ (jumps_colour P hπ h.2).1 y.2]
      refine Finset.sum_eq_zero fun g _ => ?_
      by_cases hg : π g = g
      · rw [y.2.1 g hg, zero_mul]
      · rw [h.2.1 _ _ (step_adj P hπ hg), two_smul', mul_zero]
    · intro x hx
      obtain ⟨C, Q, hC⟩ := exists_colour P hπ x.2
      obtain ⟨C', d, h1, h2⟩ := split_of_orth P hπ (f := fun g => C g + Q (g * a)) fun y hy => by
        rw [← inter_eq P hπ hC hy, ← interForm_apply P hπ x ⟨y, hy⟩, LinearMap.mem_ker.1 hx]; rfl
      -- on the visited points the corrected colouring is constant on the cycles
      let h : G → ZMod 2 := fun u => if OnLoop b c π (u : Pt b c) then Q u + d u else 0
      have hon : ∀ u : G, OnLoop b c π (u : Pt b c) → h u = Q u + d u := fun u hu => if_pos hu
      have hca : ∀ g, π g ≠ g → h (g * a) = C g + C' g := fun g hg => by
        rw [hon _ (onLoop_step P hπ hg).2]
        have := h2 g hg
        revert this
        generalize C g = p; generalize Q (g * a) = q; generalize C' g = r
        generalize d (g * a : G) = s
        revert p q r s; decide
      have hpi : ∀ g, π g ≠ g → h (π g) = h (g * a) + x.1 g := fun g hg => by
        rw [hon _ (onLoop_step P hπ (moved π hg)).1, hon _ (onLoop_step P hπ hg).2,
          pt_next P hπ hg, hC.jump g hg]; ring
      have hstep : ∀ g, π g ≠ g → h g = h (g * a) := by
        intro g hg
        obtain ⟨k, rfl⟩ := π.surjective g
        have hk : π k ≠ k := fun hk => hg (by rw [hk, hk])
        rw [hpi k hk, hca k hk, hca _ hg, hC.loop, h1]; ring
      have hmem : h ∈ cycleFun a b c π := by
        refine ⟨?_, fun u hu => if_neg hu⟩
        intro u v huv
        have I := invs P
        obtain ⟨s, hs, rfl⟩ := (cay_iff I).1 (toggled_le P hπ huv)
        by_cases hsa : s = a
        · subst hsa
          have key : ∀ g, χ g = 1 → (toggled s b c π).Adj (g * s) (g * s * s) → h g = h (g * s) := by
            intro g hg hadj
            have := (toggled_adj P hπ hg (by simp)).1 hadj
            rw [ss I (by simp)] at this
            exact hstep g this
          rcases Int.units_eq_one_or (χ u) with hu | hu
          · exact key u hu (by rw [ss I (by simp)]; exact huv.symm)
          · obtain ⟨g, hg, rfl⟩ := sym2_parity P u hu
            rw [ss I (by simp)]
            exact (key g hg huv).symm
        · have hs' := hs.resolve_left hsa
          simp only [h, pt_mul hs' u, hC.flat u s hs' huv]
      refine ⟨⟨h, hmem⟩, Subtype.ext (funext fun g => ?_)⟩
      change jumps a π h g = x.1 g
      by_cases hg : π g = g
      · rw [jumps, if_pos hg, x.2.1 g hg]
      · rw [jumps, if_neg hg, hpi g hg, ← add_assoc, two_smul', zero_add]
  have hker : finrank (ZMod 2) (LinearMap.ker J) = 1 := by
    obtain ⟨⟨o, ho⟩, hR⟩ := hS
    let one : cycleFun a b c π := ⟨fun u => if OnLoop b c π (u : Pt b c) then 1 else 0,
      fun u v h => by simp only [onLoop_adj P hπ h], fun u h => if_neg h⟩
    have hone : one.1 o = 1 := if_pos (onLoop_step P hπ ho).1
    have hne : one ≠ 0 := fun h => by
      rw [h] at hone; exact absurd hone (by simp)
    have : LinearMap.ker J = Submodule.span (ZMod 2) {one} := by
      apply le_antisymm
      · intro h hh
        have h0 : ∀ g, π g ≠ g → h.1 (g * a) = h.1 (π g) := by
          intro g hg
          have := congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hh)) g
          change jumps a π h.1 g = 0 at this
          rw [jumps, if_neg hg] at this
          exact ShortestLoop.eq_of_add this
        have hedge : ∀ g, χ g = 1 → h.1 (g * a * b) = h.1 (g * a) ∧
            h.1 (g * a * c) = h.1 (g * a) := by
          intro g hg
          refine ⟨?_, ?_⟩
          · rcases odd_edge P hπ hg (s := b) (by simp) with h1 | ⟨h1, h1'⟩
            exacts [(h.2.1 _ _ h1).symm, by rw [← h1', h0 g h1]]
          · rcases odd_edge P hπ hg (s := c) (by simp) with h1 | ⟨h1, h1'⟩
            exacts [(h.2.1 _ _ h1).symm, by rw [← h1', h0 g h1]]
        have hall : ∀ g, π g ≠ g → h.1 g = h.1 o := fun g hg =>
          hR (Setoid.ker h.1) (fun g => by
            by_cases hg : π g = g
            · rw [hg]
            · change h.1 g = h.1 (π g)
              rw [← h0 g hg]; exact h.2.1 _ _ (step_adj P hπ hg))
            (fun g k hg hk e => by
              change h.1 g = h.1 k
              rw [h.2.1 _ _ (step_adj P hπ hg), h.2.1 _ _ (step_adj P hπ hk)]
              exact const_of_edges P hπ hedge e) g o hg ho
        rw [Submodule.mem_span_singleton]
        refine ⟨h.1 o, Subtype.ext (funext fun u => ?_)⟩
        change h.1 o * (if OnLoop b c π (u : Pt b c) then 1 else 0) = h.1 u
        split_ifs with hu
        · obtain ⟨g, hg, e⟩ := hu
          rw [mul_one, ← hall g hg]; exact const_of_edges P hπ hedge e
        · rw [mul_zero, h.2.2 u hu]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        refine Subtype.ext (funext fun g => ?_)
        change jumps a π one.1 g = 0
        by_cases hg : π g = g
        · exact if_pos hg
        · rw [jumps, if_neg hg]
          simp only [one]
          rw [if_pos (onLoop_step P hπ hg).2, if_pos (onLoop_step P hπ (moved π hg)).1]
          exact two_smul' 1
    rw [this, finrank_span_singleton hne]
  have := J.finrank_range_add_finrank_ker
  rw [hrange, hker] at this
  omega

/-- One cycle is left exactly if the form is nondegenerate. -/
theorem one_cycle_iff (hS : Conn a b c π) :
    zCycles a b c π = 1 ↔ ∀ x : H1 a b c π, (∀ y, interForm P hπ x y = 0) → x = 0 := by
  rw [theorem_P P hπ hS, Nat.add_eq_left, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot']
  exact ⟨fun h x hx => h x (LinearMap.ext hx), fun h x hx => h x fun y => by rw [hx]; rfl⟩

end

end LoopSurface
