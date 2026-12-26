import HardCase.ColourSwitch
import HardCase.LoopGroup

/-! Theorem F of `lovasz/EDGE_TRANSITIVE.md`. The bound on the number of cycles is proved by the
symmetry argument of `PathTheorem/Bound.lean`, not by the case analysis of the written version. -/

open Module Parity PathTheorem
open scoped commutatorElement

namespace HardCase

universe u

namespace Coloured
variable {V : Type u} {a b c : Equiv.Perm V} (C : Coloured a b c)
include C

lemma swap : Coloured b a c :=
  ⟨C.b2, C.a2, C.c2, C.b1, C.a1, C.c1, fun v => (C.ab v).symm, C.bc, C.ac, fun v => by
    rw [← C.aba, C.a2, C.b2, C.a2]⟩

variable {H : Type*} [Group H] [MulAction H V]

omit C in
/-- `H` preserves the colours and moves every `b`-edge to every other. -/
structure EdgeTrans (H : Type*) [Group H] [MulAction H V] (a b c : Equiv.Perm V) : Prop where
  sa : ∀ (h : H) v, a (h • v) = h • a v
  sb : ∀ (h : H) v, b (h • v) = h • b v
  sc : ∀ (h : H) v, c (h • v) = h • c v
  trans : ∀ u v, ∃ h : H, h • u = v ∨ h • u = b v

variable (T : EdgeTrans H a b c)
include T

/-- Some element of `H` rotates the hexagon of `w`. -/
lemma exists_rot (w : V) : ∃ h : H, h • w = a (b w) := by
  obtain ⟨k, hk⟩ := T.trans w (a (b w))
  rcases hk with hk | hk
  · exact ⟨k, hk⟩
  obtain ⟨l, hl⟩ := T.trans w (a w)
  rcases hl with hl | hl
  · refine ⟨l * k, ?_⟩
    rw [mul_smul, hk, ← T.sb, ← T.sa, ← T.sb, hl, C.aba, C.b2]
  · refine ⟨l * l, ?_⟩
    rw [mul_smul, hl, ← T.sb, ← T.sa, hl, C.aba, C.b2]

lemma swap_trans : EdgeTrans H b a c := by
  refine ⟨T.sb, T.sa, T.sc, fun u v => ?_⟩
  obtain ⟨h, hh | hh⟩ := T.trans u v
  · exact ⟨h, Or.inl hh⟩
  · obtain ⟨k, hk⟩ := C.exists_rot T (b v)
    exact ⟨k * h, Or.inr (by rw [mul_smul, hh, hk, C.b2])⟩

omit C in
/-- The action on points. -/
def ptAct (T : EdgeTrans H a b c) (h : H) : BC b c ≃ BC b c := by
  have key : ∀ (h : H) u v, pt b c u = pt b c v → pt b c (h • u) = pt b c (h • v) := by
    intro h u v huv
    refine pt_ind (R := (Setoid.ker fun v => pt b c (h • v))) (fun v => ?_) (fun v => ?_) huv
    · change pt b c (h • v) = pt b c (h • b v)
      rw [← T.sb, pt_b]
    · change pt b c (h • v) = pt b c (h • c v)
      rw [← T.sc, pt_c]
  exact
    { toFun := Quotient.lift (fun v => pt b c (h • v)) fun u v huv => key h u v (Quotient.sound huv)
      invFun := Quotient.lift (fun v => pt b c (h⁻¹ • v)) fun u v huv =>
        key h⁻¹ u v (Quotient.sound huv)
      left_inv := by rintro ⟨v⟩; exact congrArg (pt b c) (inv_smul_smul h v)
      right_inv := by rintro ⟨v⟩; exact congrArg (pt b c) (smul_inv_smul h v) }

omit C in
lemma ptAct_pt (h : H) (v : V) : ptAct T h (pt b c v) = pt b c (h • v) := rfl

/-- If one hexagon meets a point twice, there is only one point. -/
lemma one_point {v : V} (hv : pt b c v = pt b c (a v)) (u : V) : pt b c u = pt b c (a u) := by
  have hb : pt b c (b v) = pt b c (a (b v)) := by
    obtain ⟨h, hh⟩ := C.exists_rot T v
    have h1 := congrArg (ptAct T h) hv
    rw [ptAct_pt, ptAct_pt, ← T.sa, hh, C.a2, pt_b] at h1
    rw [pt_b, h1]
  obtain ⟨h, hh | hh⟩ := T.trans v u
  · have h1 := congrArg (ptAct T h) hv
    rwa [ptAct_pt, ptAct_pt, ← T.sa, hh] at h1
  · have h1 := congrArg (ptAct T h) hb
    rwa [ptAct_pt, ptAct_pt, ← T.sa, ← T.sb, hh, C.b2] at h1

/-- The triples of points on the hexagons form a symmetric system. -/
lemma symSys [Fintype V] [DecidableEq V] [Fintype (BC b c)] [DecidableEq (BC b c)]
    {X : SimpleGraph V} (hX : ∀ u v, X.Adj u v ↔ v = a u ∨ v = b u ∨ v = c u)
    (hconn : X.Connected) (hne : ∀ v, pt b c v ≠ pt b c (a v)) :
    SymSys ℚ (pt b c) (fun v => pt b c (a v)) fun v => pt b c (a (b v)) := by
  refine ⟨hne, fun v => by rw [← pt_b b c v]; exact hne (b v), fun v => ?_, fun q q' => ?_, ?_, ?_⟩
  · have := hne (b (a v))
    rwa [C.pt_aba, pt_b] at this
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q'
    obtain ⟨h, hh⟩ := T.trans u v
    refine ⟨MulAction.toPerm h, ptAct T h, fun _ => rfl, fun i => ?_, fun i => ?_, ?_⟩
    · change pt b c (a (h • i)) = pt b c (h • a i)
      rw [T.sa]
    · change pt b c (a (b (h • i))) = pt b c (h • a (b i))
      rw [T.sb, T.sa]
    · change pt b c (h • u) = pt b c v
      rcases hh with hh | hh
      · rw [hh]
      · rw [hh, pt_b]
  · intro v p q hpq hv
    set α : V → Dual ℚ (BC b c → ℚ) := dl (pt b c) fun v => pt b c (a v) with hα
    set β : V → Dual ℚ (BC b c → ℚ) := dl (pt b c) fun v => pt b c (a (b v)) with hβ
    have αb : ∀ v, α (b v) = β v := fun v => by ext f; simp [hα, hβ]
    have βb : ∀ v, β (b v) = α v := fun v => by ext f; simp [hα, hβ, C.b2]
    have αa : ∀ v, α (a v) = - α v := fun v => by ext f; simp [hα, C.a2]
    have βa : ∀ v, β (a v) = β v - α v := fun v => by ext f; simp [hα, hβ, C.pt_aba]
    have tr : ∀ u w, ∃ w', (w' = w ∨ w' = b w) ∧ ∀ p q : ℚ,
        p • α u + q • β u ∈ PathTheorem.core α β → p • α w' + q • β w' ∈ PathTheorem.core α β := by
      intro u w
      obtain ⟨h, hh⟩ := T.trans u w
      refine ⟨h • u, hh, fun p q hu => ?_⟩
      have S := dl_sym (F := ℚ) (x := pt b c) (y := fun v => pt b c (a v))
        (z := fun v => pt b c (a (b v))) (MulAction.toPerm h⁻¹) (ptAct T h⁻¹) (fun _ => rfl)
        (fun i => by change pt b c (a (h⁻¹ • i)) = pt b c (h⁻¹ • a i); rw [T.sa])
        (fun i => by change pt b c (a (b (h⁻¹ • i))) = pt b c (h⁻¹ • a (b i)); rw [T.sb, T.sa])
      have h1 := S.core_mem hu
      convert h1 using 1
      refine LinearMap.ext fun f => ?_
      have e1 := S.left (h • u) f
      have e2 := S.right (h • u) f
      simp only [MulAction.toPerm_apply, inv_smul_smul] at e1 e2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [hα, hβ]
      erw [e1, e2]
    -- both functionals of one hexagon lie in the core
    have hD : p * p + p * q + q * q ≠ 0 := by
      intro h0
      have h1 : (p + q / 2) ^ 2 + 3 / 4 * q ^ 2 = 0 := by linear_combination h0
      have h2 : q ^ 2 = 0 := by nlinarith [sq_nonneg (p + q / 2), sq_nonneg q]
      have h3 : q = 0 := pow_eq_zero_iff two_ne_zero |>.1 h2
      rw [h3] at h1
      have h4 : p ^ 2 = 0 := by linear_combination h1
      exact hpq ⟨pow_eq_zero_iff two_ne_zero |>.1 h4, h3⟩
    have both : α v ∈ PathTheorem.core α β ∧ β v ∈ PathTheorem.core α β := by
      have fin : ∀ {m : Dual ℚ (BC b c → ℚ)} (r : ℚ), r ≠ 0 → r • m ∈ PathTheorem.core α β →
          m ∈ PathTheorem.core α β := fun r hr h => (Submodule.smul_mem_iff _ hr).1 h
      obtain ⟨w, hw, h1⟩ := tr v (a (b v))
      have h1 := h1 p q hv
      rcases hw with rfl | rfl
      · rw [αa, βa, αb, βb] at h1
        constructor
        · refine fin _ hD ?_
          have := Submodule.add_mem _ (Submodule.smul_mem _ (p + q) hv) (Submodule.smul_mem _ q h1)
          convert this using 1; module
        · refine fin _ hD ?_
          have := Submodule.sub_mem _ (Submodule.smul_mem _ q hv) (Submodule.smul_mem _ p h1)
          convert this using 1; module
      obtain ⟨w, hw, h2⟩ := tr v (b (a v))
      have h2 := h2 p q hv
      rcases hw with rfl | rfl
      · rw [αb, βb, αa, βa] at h2
        constructor
        · refine fin _ hD ?_
          have := Submodule.sub_mem _ (Submodule.smul_mem _ p hv) (Submodule.smul_mem _ q h2)
          convert this using 1; module
        · refine fin _ hD ?_
          have := Submodule.add_mem _ (Submodule.smul_mem _ (p + q) hv) (Submodule.smul_mem _ p h2)
          convert this using 1; module
      · rw [αb, βb, αa, βa, αb, βb] at h1
        rw [C.b2, αa, βa] at h2
        have k1 : (p + 2 * q) • β v ∈ PathTheorem.core α β := by
          have := Submodule.sub_mem _ hv h1
          convert this using 1; module
        have k2 : (2 * p + q) • α v ∈ PathTheorem.core α β := by
          have := Submodule.sub_mem _ hv h2
          convert this using 1; module
        by_cases e1 : p + 2 * q = 0
        · have hq : q ≠ 0 := fun h => hpq ⟨by rw [h] at e1; linarith, h⟩
          have k3 := fin _ (fun h => hq (by linarith)) k2
          refine ⟨k3, fin q hq ?_⟩
          have := Submodule.sub_mem _ hv (Submodule.smul_mem _ p k3)
          convert this using 1; module
        · have k3 := fin _ e1 k1
          by_cases hp : p = 0
          · exact ⟨fin _ (fun h => hpq ⟨hp, by rw [hp] at h; linarith⟩) k2, k3⟩
          · refine ⟨fin p hp ?_, k3⟩
            have := Submodule.sub_mem _ hv (Submodule.smul_mem _ q k3)
            convert this using 1; module
    intro w
    obtain ⟨w', hw, h1⟩ := tr v w
    have h2 := h1 1 0 (by simpa using both.1)
    have h3 := h1 0 1 (by simpa using both.2)
    simp only [one_smul, zero_smul, add_zero, zero_add] at h2 h3
    rcases hw with rfl | rfl
    · exact ⟨h2, h3⟩
    · rw [αb] at h2; rw [βb] at h3; exact ⟨h3, h2⟩
  · intro R hR q q'
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q'
    obtain ⟨w⟩ := hconn.preconnected u v
    change R (pt b c u) (pt b c v)
    induction w with
    | nil => exact R.refl _
    | cons h _ ih =>
      refine R.trans ?_ ih
      rcases (hX _ _).1 h with rfl | rfl | rfl
      · exact (hR _).1
      · rw [pt_b]
      · rw [pt_c]

/-- The 2-factor behind Theorem F. -/
lemma theoremF_aux [Fintype V] [DecidableEq V] {X : SimpleGraph V}
    (hX : ∀ u v, X.Adj u v ↔ v = a u ∨ v = b u ∨ v = c u) (hconn : X.Connected) :
    (∃ x y, ∃ p : X.Walk x y, p.IsHamiltonian) ∧
    (Odd (Nat.card (BC b c)) → ∃ x, ∃ p : X.Walk x x, p.IsHamiltonianCycle) := by
  classical
  have : Finite (BC b c) := Quotient.finite _
  have : Fintype (BC b c) := Fintype.ofFinite _
  by_cases hne : ∀ v, pt b c v ≠ pt b c (a v)
  · have S := C.symSys T hX hconn hne
    obtain ⟨t, ht, hk⟩ := S.exists_small_kernel
    obtain ⟨S, t', h1, h2, h3⟩ := exists_matching _ (BC b c → ℚ)
      (dl (pt b c) fun v => pt b c (a v)) (dl (pt b c) fun v => pt b c (a (b v))) rfl
    have h4 := h3 t
    obtain ⟨O, hO, hc⟩ := C.exists_factor S h1
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h2
    -- a function of the points that is constant on the chosen triples
    have h5 : Nat.card (BC b c) ≤ 2 * S.card + 2 := by omega
    have h6 := C.finish hX hconn hO (by omega)
    refine ⟨h6.1, fun hodd => h6.2 ?_⟩
    obtain ⟨k, hk⟩ := hodd
    omega
  · push Not at hne
    obtain ⟨v, hv⟩ := hne
    have h1 := C.one_point T hv
    have hO : Closed a b (∅ : Set V) := fun _ h => h.elim
    have hall : ∀ u w, (fac a b c ∅).Reachable u w := by
      intro u w
      obtain ⟨p⟩ := hconn.preconnected u w
      induction p with
      | nil => exact .refl _
      | cons h _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rcases (hX _ _).1 h with rfl | rfl | rfl
        · exact C.reach_pt C.good_start (h1 _)
        · exact C.reach_pt C.good_start (by rw [pt_b])
        · exact C.reach_pt C.good_start (by rw [pt_c])
    have h2 : Nat.card (fac a b c ∅).ConnectedComponent ≤ 1 := by
      have : Subsingleton (fac a b c ∅).ConnectedComponent := ⟨fun x y => by
        induction x using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
        induction y using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
        exact SimpleGraph.ConnectedComponent.sound (hall x y)⟩
      exact Finite.card_le_one_iff_subsingleton.2 this
    have h6 := C.finish hX hconn hO (h2.trans one_le_two)
    exact ⟨h6.1, fun _ => h6.2 h2⟩

end Coloured

/-- **Theorem F** of `EDGE_TRANSITIVE.md`. `X` is a finite connected cubic graph with a proper edge
colouring `a, b, c` (three involutions of the vertices without fixed points) in which every
`a`-`b` cycle is a hexagon, and a group `H` of colour-preserving automorphisms is transitive on the
`b`-edges. Then `X` has a Hamilton path, and a Hamilton cycle if the number of `b`-`c` cycles or the
number of `a`-`c` cycles is odd. -/
theorem edge_transitive {V : Type u} [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (a b c : Equiv.Perm V)
    (hX : ∀ u v, X.Adj u v ↔ v = a u ∨ v = b u ∨ v = c u) (C : Coloured a b c)
    {H : Type*} [Group H] [MulAction H V] (T : Coloured.EdgeTrans H a b c) :
    (∃ x y, ∃ p : X.Walk x y, p.IsHamiltonian) ∧
    (Odd (Nat.card (BC b c)) ∨ Odd (Nat.card (BC a c)) →
      ∃ x, ∃ p : X.Walk x x, p.IsHamiltonianCycle) := by
  refine ⟨(C.theoremF_aux T hX hconn).1, ?_⟩
  rintro (h | h)
  · exact (C.theoremF_aux T hX hconn).2 h
  · exact (C.swap.theoremF_aux (C.swap_trans T) (fun u v => by rw [hX]; tauto) hconn).2 h

/-! ### Corollary 1: Haar graphs -/

section Haar
variable {H : Type u} [Group H]

/-- The Haar graph of `H` for `S`: edges `(h, 0) – (hs, 1)` with `s ∈ S`. -/
def haarGraph (S : Set H) : SimpleGraph (H × Bool) where
  Adj u v := (u.2 = false ∧ v.2 = true ∧ u.1⁻¹ * v.1 ∈ S) ∨
    (v.2 = false ∧ u.2 = true ∧ v.1⁻¹ * u.1 ∈ S)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> simp [h.1] at h⟩

/-- The perfect matching `(h, 0) – (hs, 1)`. -/
def flip (s : H) : Equiv.Perm (H × Bool) :=
  Function.Involutive.toPerm (fun v => if v.2 then (v.1 * s⁻¹, false) else (v.1 * s, true)) (by
    rintro ⟨h, _ | _⟩ <;> simp)

@[simp] lemma flip_false (s h : H) : flip s (h, false) = (h * s, true) := rfl
@[simp] lemma flip_true (s h : H) : flip s (h, true) = (h * s⁻¹, false) := rfl

lemma card_BC_flip [Finite H] (s t : H) :
    Nat.card (BC (flip s) (flip t)) = Nat.card H / orderOf (s * t⁻¹) := by
  set D := Subgroup.zpowers (s * t⁻¹) with hD
  let f : H × Bool → H ⧸ D := fun v => if v.2 then ((v.1 * s⁻¹ : H) : H ⧸ D) else (v.1 : H ⧸ D)
  have hf : ∀ u v, pt (flip s) (flip t) u = pt (flip s) (flip t) v → f u = f v := by
    intro u v huv
    have key : t * s⁻¹ ∈ D := by
      have := D.inv_mem (Subgroup.mem_zpowers (s * t⁻¹))
      simpa using this
    refine pt_ind (R := Setoid.ker f) ?_ ?_ huv
    · rintro ⟨h, _ | _⟩ <;> change f _ = f _ <;> simp [f]
    · rintro ⟨h, _ | _⟩ <;> change f _ = f _ <;> simp only [f, flip_false, flip_true] <;>
        refine QuotientGroup.eq.2 ?_
      · simpa [mul_assoc] using key
      · simpa [mul_assoc] using D.inv_mem key
  have hsub : ∀ d ∈ D, ∀ h, pt (flip s) (flip t) (h * d, false) = pt (flip s) (flip t) (h, false) := by
    let K : Subgroup H :=
      { carrier := {d | ∀ h, pt (flip s) (flip t) (h * d, false) = pt (flip s) (flip t) (h, false)}
        one_mem' := fun h => by rw [mul_one]
        mul_mem' := fun {x y} hx hy h => by rw [← mul_assoc, hy, hx]
        inv_mem' := fun {x} hx h => by
          have := hx (h * x⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm }
    have : D ≤ K := by
      rw [hD, Subgroup.zpowers_le]
      intro h
      rw [← pt_c (flip s) (flip t) (h * (s * t⁻¹), false), ← pt_b (flip s) (flip t) (h, false)]
      simp [mul_assoc]
    exact this
  let e : BC (flip s) (flip t) → H ⧸ D := Quotient.lift f fun u v h => hf u v (Quotient.sound h)
  have he : Function.Bijective e := by
    constructor
    · have red : ∀ u, ∃ h : H, pt (flip s) (flip t) u = pt (flip s) (flip t) (h, false) := by
        rintro ⟨h, _ | _⟩
        · exact ⟨h, rfl⟩
        · exact ⟨h * s⁻¹, by rw [← pt_b (flip s) (flip t) (h, true)]; rfl⟩
      intro q q' h
      obtain ⟨u, rfl⟩ := Quotient.exists_rep q
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q'
      change pt (flip s) (flip t) u = pt (flip s) (flip t) v
      have h : f u = f v := h
      obtain ⟨x, hx⟩ := red u
      obtain ⟨y, hy⟩ := red v
      rw [hf _ _ hx, hf _ _ hy] at h
      have h1 := QuotientGroup.eq.1 (show ((x : H) : H ⧸ D) = y from h)
      rw [hx, hy, ← hsub _ h1 x, mul_inv_cancel_left]
    · intro q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨pt _ _ (h, false), rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective e he), ← Nat.card_zpowers,
    Subgroup.card_eq_card_quotient_mul_card_subgroup D, Nat.mul_div_cancel _ Nat.card_pos]

/-- **Corollary 1** of `EDGE_TRANSITIVE.md`. Let `H = ⟨y, z⟩` be finite with `y³ = 1` and `1, y, z`
distinct. The Haar graph of `H` for `{1, y, z}` has a Hamilton path. It has a Hamilton cycle if
`|H| / |z|` or `|H| / |y⁻¹z|` is odd. -/
theorem haar [Fintype H] [DecidableEq H] (y z : H) (hy : y ^ 3 = 1) (y1 : y ≠ 1) (z1 : z ≠ 1)
    (yz : y ≠ z) (hgen : Subgroup.closure {y, z} = ⊤) :
    (∃ u v, ∃ p : (haarGraph ({1, y, z} : Set H)).Walk u v, p.IsHamiltonian) ∧
    (Odd (Nat.card H / orderOf z) ∨ Odd (Nat.card H / orderOf (y⁻¹ * z)) →
      ∃ u, ∃ p : (haarGraph ({1, y, z} : Set H)).Walk u u, p.IsHamiltonianCycle) := by
  let _ : MulAction H (H × Bool) :=
    { smul := fun h v => (h * v.1, v.2)
      one_smul := fun v => Prod.ext (one_mul v.1) rfl
      mul_smul := fun g h v => Prod.ext (mul_assoc g h v.1) rfl }
  have hs : ∀ (h k : H) (e : Bool), h • (k, e) = (h * k, e) := fun _ _ _ => rfl
  have hX : ∀ u v, (haarGraph ({1, y, z} : Set H)).Adj u v ↔
      v = flip y u ∨ v = flip 1 u ∨ v = flip z u := by
    rintro ⟨h, _ | _⟩ ⟨k, _ | _⟩ <;>
      simp [haarGraph, inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm (a := h)] <;> tauto
  have hy3 : y * (y * y) = 1 := by rw [← hy, pow_succ, pow_two, mul_assoc]
  have hy3' : y⁻¹ * (y⁻¹ * y⁻¹) = 1 := by
    have := congrArg (·⁻¹) hy3
    simpa [mul_assoc] using this
  have C : Coloured (flip y) (flip 1) (flip z) := by
    constructor <;> rintro ⟨h, _ | _⟩ <;>
      simp [mul_assoc, hy3, hy3', y1, z1, yz]
  have T : Coloured.EdgeTrans H (flip y) (flip 1) (flip z) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro h ⟨k, _ | _⟩ <;> simp [hs, mul_assoc]
    · rintro h ⟨k, _ | _⟩ <;> simp [hs]
    · rintro h ⟨k, _ | _⟩ <;> simp [hs, mul_assoc]
    · rintro ⟨h, e⟩ ⟨k, e'⟩
      refine ⟨k * h⁻¹, ?_⟩
      cases e <;> cases e' <;> simp [hs]
  have hconn : (haarGraph ({1, y, z} : Set H)).Connected := by
    have hr : ∀ g : H, ∀ h, (haarGraph ({1, y, z} : Set H)).Reachable (h, false) (h * g, false) := by
      let K : Subgroup H :=
        { carrier := {g | ∀ h, (haarGraph ({1, y, z} : Set H)).Reachable (h, false) (h * g, false)}
          one_mem' := fun h => by rw [mul_one]
          mul_mem' := fun {a b} ha hb h => (ha h).trans (by rw [← mul_assoc]; exact hb _)
          inv_mem' := fun {a} ha h => by
            have := ha (h * a⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm }
      have hK : ∀ s ∈ ({y, z} : Set H), s ∈ K := by
        intro s hs h
        have h1 : (haarGraph ({1, y, z} : Set H)).Adj (h, false) (h * s, true) :=
          Or.inl ⟨rfl, rfl, by
            rcases hs with rfl | rfl <;> simp⟩
        have h2 : (haarGraph ({1, y, z} : Set H)).Adj (h * s, true) (h * s, false) :=
          Or.inr ⟨rfl, rfl, by simp⟩
        exact h1.reachable.trans h2.reachable
      have : K = ⊤ := by
        rw [eq_top_iff, ← hgen, Subgroup.closure_le]; exact hK
      intro g h
      have hg : g ∈ K := this ▸ Subgroup.mem_top g
      exact hg h
    have h0 : ∀ v, (haarGraph ({1, y, z} : Set H)).Reachable (1, false) v := by
      rintro ⟨h, _ | _⟩
      · simpa using hr h 1
      · have h1 : (haarGraph ({1, y, z} : Set H)).Adj (h, false) (h, true) :=
          Or.inl ⟨rfl, rfl, by simp⟩
        exact (by simpa using hr h 1 : (haarGraph _).Reachable _ _).trans h1.reachable
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  have F := edge_transitive _ hconn _ _ _ hX C T
  refine ⟨F.1, fun h => F.2 ?_⟩
  rw [card_BC_flip, card_BC_flip, one_mul, orderOf_inv]
  have e : orderOf (y * z⁻¹) = orderOf (y⁻¹ * z) := by
    rw [← orderOf_inv (y⁻¹ * z)]
    have h1 : (y⁻¹ * z)⁻¹ = z⁻¹ * (y * z⁻¹) * z⁻¹⁻¹ := by group
    rw [h1]
    exact (orderOf_injective (MulAut.conj z⁻¹).toMonoidHom (MulAut.conj z⁻¹).injective _).symm
  rwa [e]

end Haar

/-! ### Corollary 2: an involution and an element of order 6 -/

section Six
variable {G : Type u} [Group G]

/-- The matching `g – gs` for `χ g = 1`, that is `g – gs⁻¹` for `χ g = -1`. -/
def tilt (χ : G →* ℤˣ) (s : G) (hs : χ s = -1) : Equiv.Perm G :=
  Function.Involutive.toPerm (fun g => if χ g = 1 then g * s else g * s⁻¹) (by
    intro g
    rcases Int.units_eq_one_or (χ g) with h | h <;> simp [h, hs])

lemma tilt_one {χ : G →* ℤˣ} {s : G} {hs : χ s = -1} {g : G} (h : χ g = 1) :
    tilt χ s hs g = g * s := ite_eq_left h

lemma tilt_neg {χ : G →* ℤˣ} {s : G} {hs : χ s = -1} {g : G} (h : χ g = -1) :
    tilt χ s hs g = g * s⁻¹ :=
  ite_eq_right (by rw [h]; decide)

/-- A group generated by two elements `s, t` of order 2 has `2|st|` elements (also if `s = t`). -/
lemma card_two_involutions [Finite G] {s t : G} (s2 : s * s = 1) (t2 : t * t = 1) (s1 : s ≠ 1)
    (t1 : t ≠ 1) : Nat.card (Subgroup.closure {s, t}) = 2 * orderOf (s * t) := by
  let R := Subgroup.zpowers (s * t)
  have ht : t ∉ R := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    have hc : t * (s * t) = s * t * t := by
      have := (Commute.refl (s * t)).zpow_left n
      rw [hn] at this
      exact this.eq
    have h2 : (s * t) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, mul_assoc, hc, mul_assoc s t t, t2, mul_one, s2]
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at hn; exact t1 hn.symm
    · rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul] at hn
      exact s1 (mul_eq_right.1 hn)
  have hset : (Subgroup.closure {s, t} : Set G) = (R : Set G) ∪ (· * t) '' (R : Set G) := by
    ext g
    rw [SetLike.mem_coe, mem_dihedral s2 t2]
    constructor
    · rintro ⟨n, rfl | rfl⟩
      exacts [Or.inl ⟨n, rfl⟩, Or.inr ⟨_, ⟨n, rfl⟩, rfl⟩]
    · rintro (⟨n, rfl⟩ | ⟨_, ⟨n, rfl⟩, rfl⟩)
      exacts [⟨n, Or.inl rfl⟩, ⟨n, Or.inr rfl⟩]
  have hdisj : Disjoint (R : Set G) ((· * t) '' (R : Set G)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨y, hy, rfl⟩
    exact ht ((R.mul_mem_cancel_left hy).1 h)
  have h1 : (Subgroup.closure {s, t} : Set G).ncard = 2 * orderOf (s * t) := by
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (mul_left_injective t), ← two_mul]
    congr 1
    exact Nat.card_zpowers _
  exact h1

/-- The number of `b`-`c` cycles in Corollary 2. -/
lemma card_BC_tilt [Finite G] (χ : G →* ℤˣ) {x c : G} (hx : χ x = -1) (hc : χ c = 1)
    (c2 : c * c = 1) (c1 : c ≠ 1) :
    Nat.card (BC (tilt χ x hx) (Equiv.mulRight c)) = Nat.card G / (4 * orderOf ⁅x, c⁆) := by
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  let b := tilt χ x hx
  let r := Equiv.mulRight c
  let s := x * c * x⁻¹
  have s2 : s * s = 1 := by
    change x * c * x⁻¹ * (x * c * x⁻¹) = 1
    calc _ = x * (c * c) * x⁻¹ := by group
      _ = 1 := by rw [c2]; group
  have s1 : s ≠ 1 := fun h => c1 (by
    have : c = x⁻¹ * s * x := by change c = x⁻¹ * (x * c * x⁻¹) * x; group
    rw [this, h]; group)
  have hs : χ s = 1 := by simp [s, hc]
  let D := Subgroup.closure {s, c}
  have hD : Nat.card D = 2 * orderOf ⁅x, c⁆ := by
    rw [card_two_involutions s2 c2 s1 c1, commutatorElement_def, ic]
  have hDk : D ≤ χ.ker := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    exacts [hs, hc]
  have hsD : s ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  -- the number of cosets of `D` in the kernel
  let E := D.subgroupOf χ.ker
  have hE : Nat.card E = 2 * orderOf ⁅x, c⁆ := by
    rw [← hD]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDk).toEquiv
  have hker : Nat.card G = 2 * Nat.card χ.ker := by
    have h1 := Subgroup.card_mul_index χ.ker
    have h2 : χ.ker.index = 2 := by
      rw [Subgroup.index_ker]
      have : χ.range = ⊤ := by
        rw [eq_top_iff]
        rintro u -
        rcases Int.units_eq_one_or u with rfl | rfl
        exacts [⟨1, map_one χ⟩, ⟨x, hx⟩]
      rw [this, Subgroup.card_top]
      simp
    rw [h2] at h1; omega
  let f : G → G ⧸ D := fun g => if χ g = 1 then (g : G ⧸ D) else ((g * x⁻¹ : G) : G ⧸ D)
  have f1 : ∀ g, χ g = 1 → f g = (g : G ⧸ D) := fun g h => ite_eq_left h
  have f2 : ∀ g, χ g = -1 → f g = ((g * x⁻¹ : G) : G ⧸ D) := fun g h =>
    ite_eq_right (by rw [h]; decide)
  have hf : ∀ u v, pt b r u = pt b r v → f u = f v := by
    intro u v huv
    refine pt_ind (R := Setoid.ker f) (fun g => ?_) (fun g => ?_) huv
    · change f g = f (b g)
      rcases Int.units_eq_one_or (χ g) with h | h
      · rw [tilt_one h, f1 _ h, f2 _ (by simp [h, hx]), mul_inv_cancel_right]
      · rw [tilt_neg h, f2 _ h, f1 _ (by simp [h, hx])]
    · change f g = f (g * c)
      rcases Int.units_eq_one_or (χ g) with h | h
      · rw [f1 _ h, f1 _ (by simp [h, hc]), QuotientGroup.mk_mul_of_mem g hcD]
      · rw [f2 _ h, f2 _ (by simp [h, hc])]
        refine QuotientGroup.eq.2 ?_
        have : (g * x⁻¹)⁻¹ * (g * c * x⁻¹) = s := by
          change _ = x * c * x⁻¹; group
        rw [this]; exact hsD
  have hstep : ∀ d ∈ D, ∀ g, χ g = 1 → pt b r (g * d) = pt b r g := by
    have hc' : ∀ g, pt b r (g * c) = pt b r g := fun g => pt_c b r g
    have hs' : ∀ g, χ g = 1 → pt b r (g * s) = pt b r g := by
      intro g h
      have h1 : g * s = b (r (b g)) := by
        change _ = b (b g * c)
        rw [tilt_one h, tilt_neg (by simp [h, hx, hc])]
        change g * (x * c * x⁻¹) = _; group
      rw [h1, pt_b, pt_c, pt_b]
    have is : s⁻¹ = s := inv_eq_of_mul_eq_one_left s2
    intro d hd
    have hall : ∀ y ∈ ({s, c} : Set G), y⁻¹ = y ∧ χ y = 1 ∧
        ∀ g, χ g = 1 → pt b r (g * y) = pt b r g := by
      rintro y (rfl | rfl)
      exacts [⟨is, hs, hs'⟩, ⟨ic, hc, fun g _ => hc' g⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g _; rw [mul_one]
    | mul_right z hz y hy h =>
      intro g hg
      have hz : χ z = 1 := hDk hz
      rw [← mul_assoc, (hall y hy).2.2 _ (by simp [hg, hz]), h g hg]
    | mul_inv_cancel z hz y hy h =>
      intro g hg
      have hz : χ z = 1 := hDk hz
      rw [(hall y hy).1, ← mul_assoc, (hall y hy).2.2 _ (by simp [hg, hz]), h g hg]
  let e : χ.ker ⧸ E → BC b r := Quotient.lift (fun g : χ.ker => pt b r (g : G)) fun g h hgh => by
    have h0 : g⁻¹ * h ∈ E := QuotientGroup.leftRel_apply.1 hgh
    have h1 : (g : G)⁻¹ * h ∈ D := h0
    have := hstep _ h1 g g.2
    rw [mul_inv_cancel_left] at this
    exact this.symm
  have he : Function.Bijective e := by
    constructor
    · intro p q h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      have h1 : f g = f k := hf _ _ h
      rw [f1 _ g.2, f1 _ k.2] at h1
      have h2 : (g : G)⁻¹ * k ∈ D := QuotientGroup.eq.1 h1
      exact QuotientGroup.eq.2 h2
    · intro q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rcases Int.units_eq_one_or (χ g) with h | h
      · exact ⟨((⟨g, h⟩ : χ.ker) : χ.ker ⧸ E), rfl⟩
      · refine ⟨((⟨b g, by rw [MonoidHom.mem_ker, tilt_neg h]; simp [h, hx]⟩ : χ.ker) :
          χ.ker ⧸ E), pt_b b r g⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he), hker,
    Subgroup.card_eq_card_quotient_mul_card_subgroup E, hE]
  have h0 : 0 < 4 * orderOf ⁅x, c⁆ := Nat.mul_pos (by norm_num) (orderOf_pos _)
  rw [show 2 * (Nat.card (χ.ker ⧸ E) * (2 * orderOf ⁅x, c⁆)) =
    Nat.card (χ.ker ⧸ E) * (4 * orderOf ⁅x, c⁆) by ring, Nat.mul_div_cancel _ h0]

/-- **Corollary 2** of `EDGE_TRANSITIVE.md`. Let `G = ⟨x, c⟩` be finite with `|x| = 6` and
`c² = 1 ≠ c`, with a homomorphism `χ` to `{1, -1}` such that `χ x = -1` and `χ c = 1`. Then the
Cayley graph for `x, c` has a Hamilton path, and a Hamilton cycle if `|G| / (4·|[x, c]|)` is odd. -/
theorem order_six [Fintype G] [DecidableEq G] (x c : G) (hx6 : orderOf x = 6)
    (hc2 : c ^ 2 = 1) (c1 : c ≠ 1) (hgen : Subgroup.closure {x, c} = ⊤) (χ : G →* ℤˣ)
    (hx : χ x = -1) (hc : χ c = 1) :
    (∃ u v, ∃ p : (SimpleGraph.mulCayley ({x, c} : Set G)).Walk u v, p.IsHamiltonian) ∧
    (Odd (Nat.card G / (4 * orderOf ⁅x, c⁆)) →
      ∃ u, ∃ p : (SimpleGraph.mulCayley ({x, c} : Set G)).Walk u u, p.IsHamiltonianCycle) := by
  have c2 : c * c = 1 := by rw [← sq, hc2]
  have hx' : χ x⁻¹ = -1 := by simp [hx]
  have hp : ∀ n, 0 < n → n < 6 → x ^ n ≠ 1 := fun n h1 h2 h => by
    have := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h); omega
  have x1 : x ≠ 1 := by simpa using hp 1 (by norm_num) (by norm_num)
  have xx : x ≠ x⁻¹ := fun h => hp 2 (by norm_num) (by norm_num) (by
    rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel x)
  have xc : x ≠ c := fun h => by rw [h, hc] at hx; exact absurd hx (by decide)
  have xc' : x⁻¹ ≠ c := fun h => by rw [h, hc] at hx'; exact absurd hx' (by decide)
  have x6 : x * (x * (x * (x * (x * x)))) = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx6] at this
    rw [← this]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have x6' : x⁻¹ * (x⁻¹ * (x⁻¹ * (x⁻¹ * (x⁻¹ * x⁻¹)))) = 1 := by
    have := congrArg (·⁻¹) x6
    simpa [mul_assoc] using this
  let b := tilt χ x hx
  let a := tilt χ x⁻¹ hx'
  let r := Equiv.mulRight c
  have b1 : ∀ g, χ g = 1 → b g = g * x := fun g h => tilt_one h
  have b2 : ∀ g, χ g = -1 → b g = g * x⁻¹ := fun g h => tilt_neg h
  have a1 : ∀ g, χ g = 1 → a g = g * x⁻¹ := fun g h => tilt_one h
  have a2 : ∀ g, χ g = -1 → a g = g * x := fun g h => by
    have : a g = g * x⁻¹⁻¹ := tilt_neg h
    rwa [inv_inv] at this
  have r1 : ∀ g, r g = g * c := fun _ => rfl
  have p1 : ∀ g, χ g = 1 → χ (g * x) = -1 := fun g h => by simp [h, hx]
  have p2 : ∀ g, χ g = -1 → χ (g * x) = 1 := fun g h => by simp [h, hx]
  have q1 : ∀ g, χ g = 1 → χ (g * x⁻¹) = -1 := fun g h => by simp [h, hx]
  have q2 : ∀ g, χ g = -1 → χ (g * x⁻¹) = 1 := fun g h => by simp [h, hx]
  have C : Coloured a b r := by
    refine ⟨fun g => (a.symm_apply_apply g), fun g => (b.symm_apply_apply g),
      fun g => by rw [r1, r1, mul_assoc, c2, mul_one], fun g => ?_, fun g => ?_,
      fun g => by rw [r1]; simpa using c1, fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_⟩ <;>
      rcases Int.units_eq_one_or (χ g) with h | h
    · rw [a1 _ h]; simpa using x1
    · rw [a2 _ h]; simpa using x1
    · rw [b1 _ h]; simpa using x1
    · rw [b2 _ h]; simpa using x1
    · rw [a1 _ h, b1 _ h]; exact fun h => xx (mul_left_cancel h).symm
    · rw [a2 _ h, b2 _ h]; exact fun h => xx (mul_left_cancel h)
    · rw [a1 _ h, r1]; exact fun h => xc' (mul_left_cancel h)
    · rw [a2 _ h, r1]; exact fun h => xc (mul_left_cancel h)
    · rw [b1 _ h, r1]; exact fun h => xc (mul_left_cancel h)
    · rw [b2 _ h, r1]; exact fun h => xc' (mul_left_cancel h)
    · have h1 := p1 _ h; have h2 := p2 _ h1; have h3 := p1 _ h2; have h4 := p2 _ h3
      have h5 := p1 _ h4
      rw [b1 g h, a2 _ h1, b1 _ h2, a2 _ h3, b1 _ h4, a2 _ h5]
      simp only [mul_assoc, x6, mul_one]
    · have h1 := q2 _ h; have h2 := q1 _ h1; have h3 := q2 _ h2; have h4 := q1 _ h3
      have h5 := q2 _ h4
      rw [b2 g h, a1 _ h1, b2 _ h2, a1 _ h3, b2 _ h4, a1 _ h5]
      simp only [mul_assoc, x6', mul_one]
  have hact : ∀ (k : χ.ker) (g : G), k • g = (k : G) * g := fun _ _ => rfl
  have hk : ∀ (k : χ.ker) (g : G), χ ((k : G) * g) = χ g := fun k g => by
    have : χ (k : G) = 1 := k.2
    rw [map_mul, this, one_mul]
  have T : Coloured.EdgeTrans χ.ker a b r := by
    refine ⟨fun k g => ?_, fun k g => ?_, fun k g => mul_assoc _ _ _, fun u v => ?_⟩
    · rw [hact, hact]
      rcases Int.units_eq_one_or (χ g) with h | h
      · rw [a1 _ h, a1 _ (by rw [hk, h]), mul_assoc]
      · rw [a2 _ h, a2 _ (by rw [hk, h]), mul_assoc]
    · rw [hact, hact]
      rcases Int.units_eq_one_or (χ g) with h | h
      · rw [b1 _ h, b1 _ (by rw [hk, h]), mul_assoc]
      · rw [b2 _ h, b2 _ (by rw [hk, h]), mul_assoc]
    · have hb : χ (b v) = - χ v := by
        rcases Int.units_eq_one_or (χ v) with h | h
        · rw [b1 _ h]; simp [h, hx]
        · rw [b2 _ h]; simp [h, hx]
      by_cases h : χ u = χ v
      · exact ⟨⟨v * u⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]⟩,
          Or.inl (inv_mul_cancel_right v u)⟩
      · have h' : χ u = χ (b v) := by
          rw [hb]
          rcases Int.units_eq_one_or (χ u) with h1 | h1 <;>
            rcases Int.units_eq_one_or (χ v) with h2 | h2 <;> simp_all
        exact ⟨⟨b v * u⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h', mul_inv_cancel]⟩,
          Or.inr (inv_mul_cancel_right (b v) u)⟩
  have hX : ∀ u v, (SimpleGraph.mulCayley ({x, c} : Set G)).Adj u v ↔
      v = a u ∨ v = b u ∨ v = r u := by
    intro u v
    have h1 : (SimpleGraph.mulCayley ({x, c} : Set G)).Adj u v ↔
        v = u * x ∨ v = u * x⁻¹ ∨ v = u * c := by
      rw [SimpleGraph.mulCayley_adj]
      have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
      have e1 : u⁻¹ * v ∈ ({x, c} : Set G) ↔ v = u * x ∨ v = u * c := by
        simp [inv_mul_eq_iff_eq_mul]
      have e2 : v⁻¹ * u ∈ ({x, c} : Set G) ↔ v = u * x⁻¹ ∨ v = u * c := by
        have h2 : ∀ s, v⁻¹ * u = s ↔ v = u * s⁻¹ := fun s => by
          rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, h2, h2, ic]
      rw [e1, e2]
      constructor
      · tauto
      · intro h
        refine ⟨?_, by tauto⟩
        rintro rfl
        rcases h with h | h | h
        · exact x1 (left_eq_mul.1 h)
        · exact x1 (inv_eq_one.1 (left_eq_mul.1 h))
        · exact c1 (left_eq_mul.1 h)
    rw [h1, r1]
    rcases Int.units_eq_one_or (χ u) with h | h
    · rw [a1 _ h, b1 _ h]; tauto
    · rw [a2 _ h, b2 _ h]
  have hconn : (SimpleGraph.mulCayley ({x, c} : Set G)).Connected := by
    have hr : ∀ g ∈ Subgroup.closure {x, c}, ∀ h,
        (SimpleGraph.mulCayley ({x, c} : Set G)).Reachable h (h * g) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        intro h
        refine SimpleGraph.Adj.reachable ((SimpleGraph.mulCayley_adj _ _ _).2 ⟨fun e => ?_, ?_⟩)
        · rcases hs with rfl | rfl
          exacts [x1 (left_eq_mul.1 e), c1 (left_eq_mul.1 e)]
        · left; simpa using hs
      | one => intro h; rw [mul_one]
      | mul u v _ _ h1 h2 => intro h; rw [← mul_assoc]; exact (h1 h).trans (h2 _)
      | inv u _ h1 =>
        intro h
        have := h1 (h * u⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm
    have h0 : ∀ g, (SimpleGraph.mulCayley ({x, c} : Set G)).Reachable 1 g := fun g => by
      simpa using hr g (hgen ▸ Subgroup.mem_top g) 1
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  have F := edge_transitive _ hconn a b r hX C T
  refine ⟨F.1, fun h => F.2 (Or.inl ?_)⟩
  rwa [card_BC_tilt χ hx hc c2 c1]

end Six

end HardCase

#print axioms HardCase.edge_transitive
#print axioms HardCase.haar
#print axioms HardCase.order_six
