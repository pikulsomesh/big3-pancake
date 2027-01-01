import Straight.Haar
import Straight.Copies
import TwoGen.Six

/-! What the older method (`GIRTH6.md`) gives for the graphs of `Haar.lean` and `Copies.lean`, with no
condition on orders or overlaps: always a Hamilton path, and a Hamilton cycle if the graph is not
bipartite (`STRAIGHT.md`, Theorems 6 and 7). The method chooses one matching in every hexagon. -/

namespace Straight

universe u

open Finset SimpleGraph Girth6
open Classical

set_option linter.unusedSectionVars false

variable {K : Type u} [Group K] [Fintype K] {u r : K}

/-- The label of a vertex: its hexagon and its position. -/
noncomputable def label (u : K) (x : (K ⧸ Subgroup.zpowers u) × Fin 6) : K × Bool :=
  (x.1.out * u ^ (x.2 : ℕ), decide ((x.2 : ℕ) % 2 = 1))

lemma label_bij (hu : orderOf u = 3) : Function.Bijective (label u) := by
  have hinj : Function.Injective (label u) := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have h1 : q.out * u ^ (i : ℕ) = q'.out * u ^ (j : ℕ) := congrArg Prod.fst h
    have h2 : decide ((i : ℕ) % 2 = 1) = decide ((j : ℕ) % 2 = 1) := congrArg Prod.snd h
    have hq : q = q' := by
      have h3 := congrArg (fun z : K => (z : K ⧸ Subgroup.zpowers u)) h1
      have e : ∀ (q : K ⧸ Subgroup.zpowers u) (i : ℕ), ((q.out * u ^ i : K) : K ⧸ Subgroup.zpowers u) = q :=
        fun q i => by
          rw [QuotientGroup.mk_mul_of_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers u) i)]
          exact QuotientGroup.out_eq' q
      simpa only [e] using h3
    subst hq
    have h3 : (i : ℕ) % 3 = (j : ℕ) % 3 := by
      have := pow_inj_mod.1 (mul_left_cancel h1)
      rwa [hu] at this
    have key : ∀ i j : Fin 6, decide ((i : ℕ) % 2 = 1) = decide ((j : ℕ) % 2 = 1) →
        (i : ℕ) % 3 = (j : ℕ) % 3 → i = j := by decide
    rw [key i j h2 h3]
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers u)
  rw [Nat.card_zpowers, hu, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, h1]
  ring

/-- Neighbours on a hexagon. -/
lemma nb_label (hu : orderOf u = 3) (x y : (K ⧸ Subgroup.zpowers u) × Fin 6) :
    nb x y ↔ label u y = hstep u (label u x) ∨ label u y = hstep u⁻¹ (label u x) := by
  have h3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have h6 : ∀ i : Fin 6, u ^ ((i + 1 : Fin 6) : ℕ) = u ^ (i : ℕ) * u := by
    intro i
    rw [← pow_succ]
    refine pow_inj_mod.2 ?_
    rw [hu]; revert i; decide
  have hp : ∀ i : Fin 6, decide (((i + 1 : Fin 6) : ℕ) % 2 = 1) = !decide ((i : ℕ) % 2 = 1) := by decide
  -- one step forwards
  have up : ∀ (q : K ⧸ Subgroup.zpowers u) (i : Fin 6),
      label u (q, i + 1) = hstep (bif decide ((i : ℕ) % 2 = 1) then u⁻¹ else u) (label u (q, i)) := by
    intro q i
    unfold label hstep
    refine Prod.ext ?_ (hp i)
    change q.out * u ^ ((i + 1 : Fin 6) : ℕ) = q.out * u ^ (i : ℕ) * _
    rw [h6, ← mul_assoc]
    cases decide ((i : ℕ) % 2 = 1) <;> simp
  have inj := (label_bij hu).1
  obtain ⟨q, i⟩ := x
  obtain ⟨q', j⟩ := y
  have hi : ∀ i : Fin 6, i - 1 + 1 = i := by decide
  have hq : ∀ i : Fin 6, decide (((i - 1 : Fin 6) : ℕ) % 2 = 1) = !decide ((i : ℕ) % 2 = 1) := by decide
  -- the two steps are the two neighbours
  have e1 : hstep u (label u (q, i)) = label u (q, i + 1) ∧ hstep u⁻¹ (label u (q, i)) = label u (q, i - 1) ∨
      hstep u⁻¹ (label u (q, i)) = label u (q, i + 1) ∧ hstep u (label u (q, i)) = label u (q, i - 1) := by
    have h1 := up q i
    have h2 := up q (i - 1)
    rw [hi i, hq i] at h2
    cases hd : decide ((i : ℕ) % 2 = 1) <;> rw [hd] at h1 h2
    · left
      refine ⟨h1.symm, ?_⟩
      change label u (q, i) = hstep u⁻¹ _ at h2
      rw [h2, hstep_hstep]
    · right
      refine ⟨h1.symm, ?_⟩
      change label u (q, i) = hstep u _ at h2
      rw [h2, hstep_hstep]
  have hnb : nb (q, i) (q', j) ↔ (q', j) = (q, i + 1) ∨ (q', j) = (q, i - 1) := by
    have key : ∀ i j : Fin 6, i = j + 1 ↔ j = i - 1 := by decide
    simp only [nb, Prod.mk.injEq, key i j]
    constructor
    · rintro ⟨rfl, h | h⟩
      exacts [Or.inl ⟨rfl, h⟩, Or.inr ⟨rfl, h⟩]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [⟨rfl, Or.inl h⟩, ⟨rfl, Or.inr h⟩]
  rw [hnb]
  rcases e1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, inj.eq_iff, inj.eq_iff]
  exact or_comm

section
variable (hu : orderOf u = 3)

/-- The labels as a bijection. -/
noncomputable def lab : (K ⧸ Subgroup.zpowers u) × Fin 6 ≃ K × Bool := Equiv.ofBijective _ (label_bij hu)

lemma lab_apply (x : (K ⧸ Subgroup.zpowers u) × Fin 6) : lab hu x = label u x := rfl

/-- The links between labels. -/
noncomputable def lkH (r : K) (x : (K ⧸ Subgroup.zpowers u) × Fin 6) : (K ⧸ Subgroup.zpowers u) × Fin 6 :=
  (lab hu).symm (hstep r (lab hu x))

lemma lab_lkH (x : (K ⧸ Subgroup.zpowers u) × Fin 6) : lab hu (lkH hu r x) = hstep r (lab hu x) :=
  (lab hu).apply_symm_apply _

lemma nb_lab (x y : (K ⧸ Subgroup.zpowers u) × Fin 6) :
    nb x y ↔ lab hu y = hstep u (lab hu x) ∨ lab hu y = hstep u⁻¹ (lab hu x) := nb_label hu x y

/-- Multiplication on the left gives a symmetry. -/
lemma lab_sym (k : K) : ∃ g : Sym (lkH hu r), ∀ x,
    lab hu (g.app x) = (k * (lab hu x).1, (lab hu x).2) := by
  have hs : ∀ (g : K) (x : K × Bool), hstep g (k * x.1, x.2) = (k * (hstep g x).1, (hstep g x).2) :=
    fun g x => by simp only [hstep, mul_assoc]
  obtain ⟨g, hg⟩ := exists_sym (τ := lkH hu r)
    (fun x => (lab hu).symm (k * (lab hu x).1, (lab hu x).2))
    (fun x y h => (lab hu).injective (by
      have h := (lab hu).symm.injective h
      exact Prod.ext (mul_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2))
    (fun x => (lab hu).injective (by
      rw [lab_lkH, Equiv.apply_symm_apply, Equiv.apply_symm_apply, lab_lkH, hs]))
    (fun x y h => by
      rw [nb_lab hu] at *
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs, hs]
      exact h.imp (fun h => by rw [h]) fun h => by rw [h])
  exact ⟨g, fun x => by rw [hg, Equiv.apply_symm_apply]⟩

/-- The graph on the labels. -/
def UpH (r : K) : SimpleGraph ((K ⧸ Subgroup.zpowers u) × Fin 6) where
  Adj x y := y = lkH hu r x ∨ nb x y
  symm := ⟨by
    rintro x y (rfl | h)
    · left; exact (lab hu).injective (by rw [lab_lkH, lab_lkH, hstep_hstep])
    · right; exact nb_symm h⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact hstep_ne r (lab hu x) (by rw [← lab_lkH]; exact (congrArg (lab hu) h).symm)
    · exact nb_ne h rfl⟩

lemma UpH_conn (hgen : Subgroup.closure {u, r} = ⊤) : (UpH hu r).Connected := by
  have h3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hne : Nonempty ((K ⧸ Subgroup.zpowers u) × Fin 6) := ⟨(lab hu).symm (1, false)⟩
  refine ⟨fun x y => ?_⟩
  let R : K × Bool → Prop := fun z => (UpH hu r).Reachable x ((lab hu).symm z)
  have step : ∀ z w, (UpH hu r).Adj ((lab hu).symm z) ((lab hu).symm w) → R z → R w := fun z w h h' =>
    h'.trans h.reachable
  have r1 : ∀ z, R z → R (hstep r z) := fun z => step _ _ (Or.inl ((lab hu).injective (by
    rw [lab_lkH, Equiv.apply_symm_apply, Equiv.apply_symm_apply])))
  have r2 : ∀ z, R z → R (hstep u z) := fun z => step _ _ (Or.inr ((nb_lab hu _ _).2 (Or.inl (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))))
  have r3 : ∀ z, R z → R (hstep u⁻¹ z) := fun z => step _ _ (Or.inr ((nb_lab hu _ _).2 (Or.inr (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))))
  have ro : ∀ z : K × Bool, R z → R (z.1, !z.2) := fun z h => by
    rw [← (hstep_three h3 z).1]; exact r3 _ (r2 _ (r3 _ h))
  have e' : ∀ (z : K) s, R (z, s) ↔ R (z, false) := fun z s => by
    cases s
    · exact Iff.rfl
    · exact ⟨ro (z, true), ro (z, false)⟩
  have key : ∀ z w : K, R (z, false) → R (w, false) := by
    refine conn_of_gen hgen (fun z => R (z, false)) ?_ ?_
    · rintro z y (rfl | rfl) hz
      exacts [(e' _ true).1 (r2 (z, false) hz), (e' _ true).1 (r1 (z, false) hz)]
    · rintro z y (rfl | rfl) hz
      exacts [(e' _ true).1 (r3 (z, false) hz), r1 (z, true) ((e' z true).2 hz)]
  have h0 : R (lab hu x) := by
    change (UpH hu r).Reachable x _
    rw [Equiv.symm_apply_apply]
  have h1 : R (lab hu y) :=
    (e' (lab hu y).1 (lab hu y).2).2 (key (lab hu x).1 _ ((e' (lab hu x).1 (lab hu x).2).1 h0))
  change (UpH hu r).Reachable x _ at h1
  rwa [Equiv.symm_apply_apply] at h1

lemma goodH (hgen : Subgroup.closure {u, r} = ⊤) : Good (lkH hu r) where
  inv x := (lab hu).injective (by rw [lab_lkH, lab_lkH, hstep_hstep])
  ne x h := hstep_ne r (lab hu x) (by rw [← lab_lkH, h])
  rot h := by
    obtain ⟨g, hg⟩ := lab_sym (r := r) hu (h.out * u ^ 2 * h.out⁻¹)
    refine ⟨g, TwoGen.rot_of_add_two g h fun i => (lab hu).injective ?_⟩
    rw [hg, lab_apply, lab_apply]
    have hi : ∀ i : Fin 6, decide (((i + 2 : Fin 6) : ℕ) % 2 = 1) = decide ((i : ℕ) % 2 = 1) := by decide
    have hj : ∀ i : Fin 6, (2 + (i : ℕ)) % 3 = ((i + 2 : Fin 6) : ℕ) % 3 := by decide
    refine Prod.ext ?_ (hi i).symm
    change h.out * u ^ 2 * h.out⁻¹ * (h.out * u ^ (i : ℕ)) = h.out * u ^ ((i + 2 : Fin 6) : ℕ)
    rw [← mul_assoc, inv_mul_cancel_right, mul_assoc, ← pow_add]
    exact congrArg _ (pow_inj_mod.2 (by rw [hu]; exact hj i))
  conn := conn_of (UpH_conn hu hgen) fun _ _ => Iff.rfl
  trans x y := by
    by_cases h : (lab hu x).2 = (lab hu y).2
    · obtain ⟨g, hg⟩ := lab_sym (r := r) hu ((lab hu y).1 * (lab hu x).1⁻¹)
      refine ⟨g, Or.inl ((lab hu).injective ?_)⟩
      rw [hg]; exact Prod.ext (inv_mul_cancel_right _ _) h
    · obtain ⟨g, hg⟩ := lab_sym (r := r) hu ((lab hu (lkH hu r y)).1 * (lab hu x).1⁻¹)
      refine ⟨g, Or.inr ((lab hu).injective ?_)⟩
      rw [hg]
      refine Prod.ext (inv_mul_cancel_right _ _) ?_
      rw [lab_lkH]
      change (lab hu x).2 = !(lab hu y).2
      revert h; cases (lab hu x).2 <;> cases (lab hu y).2 <;> simp
  hex := Or.inl fun h k => by
    obtain ⟨g, hg⟩ := lab_sym (r := r) hu (k.out * h.out⁻¹)
    refine ⟨g, ?_⟩
    have h1 : g.app (h, 0) = (k, 0) := (lab hu).injective (by
      rw [hg, lab_apply, lab_apply]
      refine Prod.ext ?_ rfl
      change k.out * h.out⁻¹ * (h.out * u ^ 0) = k.out * u ^ 0
      rw [pow_zero, mul_one, mul_one, inv_mul_cancel_right])
    exact congrArg Prod.fst h1

end

/-- **Theorem 6** of `STRAIGHT.md`, the path. There is no condition on orders or overlaps. A finite group
`K` is generated by `u` of order 3 and `r`, with `r ≠ u` and `r ≠ u⁻¹`. Every graph on `K × {0, 1}` with
the edges from `(x, 0)` to `(xu, 1)`, `(xu⁻¹, 1)` and `(xr, 1)` has a Hamilton path. -/
theorem hamilton_path_haar [DecidableEq K] (u r : K) (hu : orderOf u = 3)
    (hgen : Subgroup.closure {u, r} = ⊤) (h1 : r ≠ u) (h2 : r ≠ u⁻¹) (X : SimpleGraph (K × Bool))
    (hX : ∀ x, X.Adj (x, false) (x * u, true) ∧ X.Adj (x, false) (x * u⁻¹, true) ∧
      X.Adj (x, false) (x * r, true)) :
    ∃ v w, ∃ p : X.Walk v w, p.IsHamiltonian := by
  obtain ⟨e1, e2, e3⟩ := haar_adj hX
  have hτ : ∀ x, ¬ nb x (lkH hu r x) := fun x h => by
    rw [nb_lab hu, lab_lkH] at h
    rcases h with h | h
    exacts [hstep_inj h1 _ h, hstep_inj h2 _ h]
  obtain ⟨a, b, p, hp⟩ := (core (UpH hu r) (UpH_conn hu hgen) (goodH hu hgen) (fun _ _ => Iff.rfl) hτ).path
  let f : UpH hu r →g X := ⟨lab hu, by
    rintro x y (rfl | h)
    · rw [lab_lkH]; exact e3 _
    · rcases (nb_lab hu x y).1 h with h | h <;> rw [h]
      exacts [e1 _, e2 _]⟩
  refine ⟨_, _, p.map f, ?_⟩
  have := (Walk.isHamiltonian_map (f := f) (lab hu).bijective).2 hp
  convert this

/-- A bipartite Cayley graph gives a homomorphism to `{1, -1}` that sends the generators to `-1`. -/
lemma exists_parity {S : Set K} (hS : (1 : K) ∉ S) (hgen : Subgroup.closure S = ⊤)
    (h : (mulCayley S).IsBipartite) : ∃ χ : K →* ℤˣ, ∀ s ∈ S, χ s = -1 := by
  obtain ⟨C⟩ := h
  let κ : K → ℤˣ := fun g => if C g = 0 then 1 else -1
  have h1 : ∀ x y, (mulCayley S).Adj x y → κ y = -κ x := fun x y h => by
    have h := C.valid h
    simp only [κ]
    by_cases h4 : C x = 0
    · have h5 : C y ≠ 0 := fun h5 => h (h4.trans h5.symm)
      simp [h4, h5]
    · have h5 : C y = 0 := by omega
      simp [h4, h5]
  have hs : ∀ s ∈ S, ∀ g, κ (g * s) = -κ g := fun s hs g =>
    h1 _ _ ((mulCayley_adj' _ _ _).2 ⟨fun h => hS (by
      have : s = 1 := mul_left_cancel (h.symm.trans (mul_one g).symm)
      rwa [this] at hs), s, hs, Or.inl rfl⟩)
  have hs' : ∀ s ∈ S, ∀ g, κ (g * s⁻¹) = -κ g := fun s h g => by
    have := hs s h (g * s⁻¹)
    rw [inv_mul_cancel_right] at this
    rw [this, neg_neg]
  have hsq : ∀ u : ℤˣ, u * u = 1 := Int.units_mul_self
  have hmul : ∀ x g : K, κ (g * x) = κ g * (κ 1 * κ x) := by
    intro x
    have hx : x ∈ Subgroup.closure S := by rw [hgen]; trivial
    induction hx using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one, hsq, mul_one]
    | mul_right x _ y hy ih => intro g; rw [← mul_assoc, hs y hy, hs y hy, ih]; simp
    | mul_inv_cancel x _ y hy ih => intro g; rw [← mul_assoc, hs' y hy, hs' y hy, ih]; simp
  refine ⟨⟨⟨fun g => κ 1 * κ g, hsq _⟩, fun x y => ?_⟩, fun s h => ?_⟩
  · change κ 1 * κ (x * y) = κ 1 * κ x * (κ 1 * κ y)
    rw [hmul, mul_assoc]
  · change κ 1 * κ s = -1
    have := hs s h 1
    rw [one_mul] at this
    rw [this, mul_neg, hsq]

/-- **Theorem 7** of `STRAIGHT.md`, the path and the case of a homomorphism. There is no condition on
orders or overlaps. A finite group `K` is generated by `a` and `b` of order 6. Every graph on `K × {0, 1}`
with the edges from `(x, 0)` to `(xa, 0)`, from `(x, 1)` to `(xb, 1)` and from `(x, 0)` to `(x, 1)` has a
Hamilton path. It has a Hamilton cycle if no homomorphism from `K` to `{1, -1}` sends both `a` and `b` to
`-1`. -/
theorem hamilton_path_copies [DecidableEq K] (a b : K) (ha : orderOf a = 6) (hb : orderOf b = 6)
    (hgen : Subgroup.closure {a, b} = ⊤) (X : SimpleGraph (K × Bool))
    (hXa : ∀ x, X.Adj (x, false) (x * a, false)) (hXb : ∀ x, X.Adj (x, true) (x * b, true))
    (hX : ∀ x, X.Adj (x, false) (x, true)) :
    (∃ v w, ∃ p : X.Walk v w, p.IsHamiltonian) ∧
    ((¬ ∃ χ : K →* ℤˣ, χ a = -1 ∧ χ b = -1) → ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle) := by
  have h6 := TwoGen.six_side ha hb
  have : Fintype (TwoGen.Hx a b) := Fintype.ofFinite _
  have hτ : ∀ x, ¬ nb x (TwoGen.lk h6 x) := fun x h => by
    have := ((TwoGen.nb_el h6 _ _).1 h).1
    rw [TwoGen.lk_side] at this
    exact Bool.not_ne_self _ this.symm
  have C := core (TwoGen.Up h6) (TwoGen.Up_conn h6 hgen) (TwoGen.good h6 hgen) (fun _ _ => Iff.rfl) hτ
  have hXg : ∀ x s, X.Adj (x, s) (x * TwoGen.gen a b s, s) := fun x s => by
    cases s; exacts [hXa x, hXb x]
  let f : TwoGen.Up h6 →g X := ⟨fun x => (TwoGen.el h6 x, x.1.1), by
    rintro x y (rfl | h)
    · rw [TwoGen.el_lk, TwoGen.lk_side]
      cases x.1.1
      exacts [hX _, (hX _).symm]
    · obtain ⟨h1, h2 | h2⟩ := (TwoGen.nb_el h6 x y).1 h
      · rw [h2, ← h1]; exact hXg _ _
      · rw [h2, ← h1]; exact (hXg _ _).symm⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => TwoGen.ext_el h6 (congrArg Prod.snd h) (congrArg Prod.fst h), ?_⟩
    rintro ⟨x, s⟩
    exact ⟨TwoGen.lift h6 s x, Prod.ext (TwoGen.el_lift h6 s x) rfl⟩
  constructor
  · obtain ⟨v, w, p, hp⟩ := C.path
    refine ⟨_, _, p.map f, ?_⟩
    have := (Walk.isHamiltonian_map (f := f) hf).2 hp
    convert this
  · intro hn
    obtain ⟨v, p, hp⟩ := C.cycle fun h => hn (by
      obtain ⟨χ, hχ⟩ := exists_parity (S := {a, b}) (by
        rintro (h | h)
        · rw [← h, orderOf_one] at ha; omega
        · rw [← (show (1 : K) = b from h), orderOf_one] at hb; omega) hgen (TwoGen.bip h6 h)
      exact ⟨χ, hχ a (by simp), hχ b (by simp)⟩)
    refine ⟨_, p.map f, ?_⟩
    have := hp.map hf
    convert this

end Straight
