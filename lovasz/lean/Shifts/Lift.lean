import Shifts.Main
import Mathlib.GroupTheory.Nilpotent

/-!
# Symmetries that may fix vertices: reduction to one conjugacy class, and nilpotent groups

`S` is a set of group elements closed under inverses and conjugation, and may now contain elements
that fix points. A tour is a cyclic order of the points in which each step is made by an element of
`S`. If `N` is a normal subgroup, tours of the orbits of `N` and a tour of the set of orbits give a
tour of all points. So everything reduces to the case where one conjugacy class generates the group.
In a nilpotent group this case is cyclic.
-/

open Equiv

namespace Shifts

universe u v

section lift
variable {G : Type u} {V : Type v} [Group G] [MulAction G V] {S : Set G} {N : Subgroup G}

/-- The image of a tour of an `N`-orbit under `s`. -/
lemma Tour.conj (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) [N.Normal] {A : Set V} {σ : Perm V}
    (h : Tour S N A σ) (s : G) :
    Tour S N ((fun x => s • x) '' A) (MulAction.toPerm s * σ * (MulAction.toPerm s)⁻¹) := by
  have hap : ∀ x, (MulAction.toPerm s * σ * (MulAction.toPerm s)⁻¹ : Perm V) (s • x) =
      s • σ x := fun x => by
    have : (MulAction.toPerm s : Perm V)⁻¹ (s • x) = x := inv_smul_smul s x
    simp only [Perm.mul_apply, this, MulAction.toPerm_apply]
  have hsm : ∀ x : V, x = s • (s⁻¹ • x) := fun x => (smul_inv_smul s x).symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have : s⁻¹ • x ∉ A := fun h' => hx ⟨_, h', smul_inv_smul s x⟩
    rw [hsm x, hap, h.out _ this]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, h1, h2, h3⟩ := h.arc x hx
    refine ⟨s * r * s⁻¹, hconj s r h1, ‹N.Normal›.conj_mem r h2 s, ?_⟩
    simp only [hap, h3, mul_smul, inv_smul_smul]
  · rintro _ ⟨x, hx, rfl⟩ y
    have e : (MulAction.toPerm s * σ * (MulAction.toPerm s)⁻¹ : Perm V).SameCycle (s • x) y ↔
        σ.SameCycle x (s⁻¹ • y) := by
      rw [Perm.sameCycle_conj]
      have : (MulAction.toPerm s : Perm V)⁻¹ (s • x) = x := inv_smul_smul s x
      rw [this]; rfl
    show y ∈ (fun x => s • x) '' A ↔ _
    rw [e, ← h.one x hx]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun h' => ⟨_, h', smul_inv_smul s y⟩⟩

/-- `s` maps orbits of a normal subgroup to orbits. -/
lemma image_orbit [N.Normal] (s : G) (x : V) :
    (fun y => s • y) '' MulAction.orbit N x = MulAction.orbit N (s • x) := by
  ext y
  constructor
  · rintro ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
    refine ⟨⟨s * n * s⁻¹, ‹N.Normal›.conj_mem n hn s⟩, ?_⟩
    simp [Subgroup.mk_smul, mul_smul]
  · rintro ⟨⟨n, hn⟩, rfl⟩
    refine ⟨(s⁻¹ * n * s) • x, ⟨⟨s⁻¹ * n * s, by simpa using ‹N.Normal›.conj_mem n hn s⁻¹⟩, rfl⟩, ?_⟩
    simp [Subgroup.mk_smul, mul_smul]

variable [Finite V]

/-- **Lifting.** `τ` is a cyclic order of the orbits of the normal subgroup `N` in which every step
is made by an element of `S`. Every orbit has at least two points and one of them has a tour.
Then the whole set has a tour. -/
theorem lift_tour (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) [N.Normal]
    (htwo : ∀ x : V, ∃ y ∈ MulAction.orbit N x, y ≠ x) {x₀ : V} {κ₀ : Perm V}
    (h₀ : Tour S N (MulAction.orbit N x₀) κ₀) (p : ℕ → V) (hp0 : p 0 = x₀) (m : ℕ)
    (hstep : ∀ i, i + 1 < m → ∃ s ∈ S, p (i + 1) ∈ MulAction.orbit N (s • p i))
    (hdis : ∀ i j, i < j → j < m → p j ∉ MulAction.orbit N (p i))
    (hall : ∀ x, ∃ i < m, x ∈ MulAction.orbit N (p i)) :
    ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ := by
  have horb : ∀ {x y : V}, y ∈ MulAction.orbit N x → MulAction.orbit N y = MulAction.orbit N x :=
    fun h => MulAction.orbit_eq_iff.2 h
  have key : ∀ k, k < m → ∃ σ κ : Perm V, Tour S ⊤ {x | ∃ i ≤ k, x ∈ MulAction.orbit N (p i)} σ ∧
      Tour S N (MulAction.orbit N (p k)) κ ∧ ∃ w ∈ MulAction.orbit N (p k), σ w = κ w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨κ₀, κ₀, ?_, hp0 ▸ h₀, p 0, MulAction.mem_orbit_self _, rfl⟩
      have : {x | ∃ i ≤ 0, x ∈ MulAction.orbit N (p i)} = MulAction.orbit N x₀ := by
        ext x; simp [hp0]
      rw [this]; exact h₀.mono le_top
    | succ k ih =>
      intro hk
      obtain ⟨σ, κ, h1, h2, w, hw, hwe⟩ := ih (by omega)
      obtain ⟨s, hs, hsp⟩ := hstep k hk
      have hB : (fun y => s • y) '' MulAction.orbit N (p k) = MulAction.orbit N (p (k + 1)) := by
        rw [image_orbit, horb hsp]
      have hν := (h2.inv hS).conj hconj s
      rw [hB] at hν
      set ν : Perm V := MulAction.toPerm s * κ⁻¹ * (MulAction.toPerm s)⁻¹ with hνd
      have hap : ∀ x, ν (s • x) = s • κ⁻¹ x := fun x => by
        have : (MulAction.toPerm s : Perm V)⁻¹ (s • x) = x := inv_smul_smul s x
        simp only [hνd, Perm.mul_apply, this, MulAction.toPerm_apply]
      have hd : ∀ z ∈ MulAction.orbit N (p (k + 1)),
          z ∉ {x | ∃ i ≤ k, x ∈ MulAction.orbit N (p i)} := by
        rintro z hz ⟨i, hi, hz'⟩
        apply hdis i (k + 1) (by omega) hk
        rw [← horb hz', horb hz]; exact MulAction.mem_orbit_self _
      have hκw : κ w ∈ MulAction.orbit N (p k) := h2.mem hw
      have hkk : κ⁻¹ (κ w) = w := κ.symm_apply_apply w
      have hb : s • κ w ∈ MulAction.orbit N (p (k + 1)) := hB ▸ ⟨_, hκw, rfl⟩
      obtain ⟨σ', g1, -, -, -, g5⟩ := h1.insert (hν.mono le_top) hd (e := w) (b := s • κ w)
        ⟨k, le_rfl, hw⟩ hb ⟨s, hs, trivial, by rw [hap, hkk]⟩
        ⟨s⁻¹, hS s hs, trivial, by rw [inv_smul_smul, hwe]⟩
      refine ⟨σ', ν, ?_, hν, ?_⟩
      · have : {x | ∃ i ≤ k, x ∈ MulAction.orbit N (p i)} ∪ MulAction.orbit N (p (k + 1)) =
            {x | ∃ i ≤ k + 1, x ∈ MulAction.orbit N (p i)} := by
          ext x
          constructor
          · rintro (⟨i, hi, hx⟩ | hx)
            · exact ⟨i, by omega, hx⟩
            · exact ⟨k + 1, le_rfl, hx⟩
          · rintro ⟨i, hi, hx⟩
            rcases Nat.lt_or_ge k i with h | h
            · obtain rfl : i = k + 1 := by omega
              exact Or.inr hx
            · exact Or.inl ⟨i, h, hx⟩
        rw [← this]; exact g1
      · obtain ⟨y, hy, hne⟩ := htwo (s • κ w)
        have hy' : y ∈ MulAction.orbit N (p (k + 1)) := by rw [← horb hb]; exact hy
        exact ⟨y, hy', g5 y hy' hne⟩
  obtain ⟨i, hi, -⟩ := hall x₀
  obtain ⟨σ, -, h1, -⟩ := key (m - 1) (by omega)
  have : {x | ∃ i ≤ m - 1, x ∈ MulAction.orbit N (p i)} = Set.univ := by
    ext x
    obtain ⟨i, hi, hx⟩ := hall x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨i, by omega, hx⟩
  rw [this] at h1
  exact ⟨σ, h1⟩

end lift

/-- All points have a tour with steps in `S`. -/
def HasTour {G : Type u} [Group G] (S : Set G) (V : Type v) [MulAction G V] : Prop :=
  ∃ σ : Perm V, Tour S ⊤ (Set.univ : Set V) σ

/-- The action of `G` on the orbits of a normal subgroup. -/
@[instance_reducible] def quotientAction {G : Type u} [Group G] (V : Type v) [MulAction G V] (N : Subgroup G) [N.Normal] :
    MulAction G (MulAction.orbitRel.Quotient N V) where
  smul g := Quotient.map' (fun x => g • x) (by
    rintro x y h
    have h' : x ∈ MulAction.orbit N y := h
    show g • x ∈ MulAction.orbit N (g • y)
    rw [← image_orbit]; exact ⟨x, h', rfl⟩)
  one_smul q := by
    induction q using Quotient.inductionOn' with | h x => exact congrArg _ (one_smul G x)
  mul_smul g h q := by
    induction q using Quotient.inductionOn' with | h x => exact congrArg _ (mul_smul g h x)

/-- The conditions on the set `S` of steps: it contains `1`, is closed under inverses and conjugation,
and generates the group. -/
structure Steps {G : Type u} [Group G] (S : Set G) : Prop where
  one : 1 ∈ S
  inv : ∀ s ∈ S, s⁻¹ ∈ S
  conj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S
  gen : Subgroup.closure S = ⊤

/-- Tours exist for all transitive actions of groups `G` with property `C` on sets `V` with
`|G| + |V| < n`. -/
def Below (C : ∀ (G : Type u) [Group G], Prop) (n : ℕ) : Prop :=
  ∀ (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [Nonempty V] [MulAction G V]
    [MulAction.IsPretransitive G V] (S : Set G), Nat.card G + Nat.card V < n → C G → Steps S →
    HasTour S V

/-- If `H` is generated by elements of `S`, so is `H` as a group of its own. -/
lemma closure_subtype {G : Type u} [Group G] {S : Set G} {H : Subgroup G}
    (h : H ≤ Subgroup.closure (S ∩ H)) : Subgroup.closure {x : H | (x : G) ∈ S} = ⊤ := by
  have h2 : H ≤ (Subgroup.closure {x : H | (x : G) ∈ S}).map H.subtype := by
    refine h.trans ((Subgroup.closure_le _).2 fun x hx => ?_)
    exact ⟨⟨x, hx.2⟩, Subgroup.subset_closure hx.1, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := h2 x.2
  rwa [← Subtype.ext (show (y : G) = x from hyx)]

/-- A tour of an orbit of `H`, seen as a set with an action of `H`, is a tour of the orbit in `V`. -/
lemma Tour.ofSubtype {G : Type u} {V : Type v} [Group G] [MulAction G V] {S : Set G}
    {H : Subgroup G} {o : V} [DecidablePred (· ∈ MulAction.orbit H o)]
    {κ : Perm (MulAction.orbit H o)}
    (hκ : Tour {x : H | (x : G) ∈ S} ⊤ (Set.univ : Set (MulAction.orbit H o)) κ) :
    Tour S H (MulAction.orbit H o) (Perm.ofSubtype κ) := by
  have e1 : ∀ x : MulAction.orbit H o, Perm.ofSubtype κ (x : V) = κ x :=
    fun x => Perm.ofSubtype_apply_coe κ x
  have e2 : ∀ (i : ℤ) (x : MulAction.orbit H o), ((Perm.ofSubtype κ) ^ i) (x : V) = (κ ^ i) x :=
    fun i x => by rw [← map_zpow]; exact Perm.ofSubtype_apply_coe _ x
  refine ⟨fun x hx => Perm.ofSubtype_apply_of_not_mem κ hx, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, h2, -, h3⟩ := hκ.arc ⟨x, hx⟩ trivial
    exact ⟨t, h2, t.2, by rw [e1 ⟨x, hx⟩, h3]; rfl⟩
  · intro x hx y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := (hκ.one ⟨x, hx⟩ trivial ⟨y, hy⟩).1 trivial
      exact ⟨i, by rw [e2 i ⟨x, hx⟩, hi]⟩
    · rintro ⟨i, hi⟩
      rw [e2 i ⟨x, hx⟩] at hi
      rw [← hi]; exact ((κ ^ i) ⟨x, hx⟩).2

lemma tour_of_hasTour {G : Type u} {V : Type v} [Group G] [MulAction G V] {S : Set G}
    {H : Subgroup G} {o : V} (h : HasTour {x : H | (x : G) ∈ S} (MulAction.orbit H o)) :
    ∃ κ : Perm V, Tour S H (MulAction.orbit H o) κ := by
  classical
  obtain ⟨κ, hκ⟩ := h
  exact ⟨_, hκ.ofSubtype⟩

/-- The conjugates of `r` are in `S`, and they generate the normal closure of `r`. -/
lemma normalClosure_le_closure {G : Type u} [Group G] {S : Set G}
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) {r : G} (hr : r ∈ S) :
    Subgroup.normalClosure {r} ≤
      Subgroup.closure (S ∩ (Subgroup.normalClosure {r} : Subgroup G)) := by
  have hrN : r ∈ Subgroup.normalClosure {r} := Subgroup.subset_normalClosure rfl
  conv_lhs => rw [show Subgroup.normalClosure {r} =
    Subgroup.closure (Group.conjugatesOfSet {r}) from rfl]
  rw [Subgroup.closure_le]
  intro x hx
  obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
  obtain ⟨g, rfl⟩ := isConj_iff.1 hax
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact Subgroup.subset_closure
    ⟨hconj g a hr, Subgroup.normalClosure_normal.conj_mem a hrN g⟩

/-- **Induction.** Let `C` be a property of groups that passes to normal subgroups. To prove that all
transitive actions of groups with property `C` have tours, one may assume that this holds for all
smaller actions, and that the conjugates of one element `r` of `S`, which moves some point, generate
the group. -/
theorem hasTour_induct (C : ∀ (G : Type u) [Group G], Prop)
    (hsub : ∀ (G : Type u) [Group G] (N : Subgroup G), N.Normal → C G → C N)
    (hbase : ∀ (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [Nonempty V]
      [MulAction G V] [MulAction.IsPretransitive G V] (S : Set G), C G → Steps S →
      Below.{u, v} C (Nat.card G + Nat.card V) → ∀ r ∈ S, Subgroup.normalClosure {r} = ⊤ →
      ∀ z : V, r • z ≠ z → HasTour S V) (n : ℕ) : Below.{u, v} C n := by
  classical
  induction n with
  | zero => intro G V _ _ _ _ _ _ S hn; omega
  | succ n ih' =>
  intro G V _ _ _ _ _ _ S hn hC hSt
  by_cases hlt : Nat.card G + Nat.card V < n
  · exact ih' G V S hlt hC hSt
  have ih : Below.{u, v} C (Nat.card G + Nat.card V) := by
    rwa [show Nat.card G + Nat.card V = n by omega]
  obtain ⟨h1, hS, hconj, hgen⟩ := id hSt
  obtain ⟨o⟩ := id ‹Nonempty V›
  by_cases htriv : ∀ r ∈ S, ∀ x : V, r • x = x
  · -- a single point
    have hall : ∀ x : V, x = o := by
      intro x
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G o x
      have hle : Subgroup.closure S ≤ MulAction.stabilizer G o :=
        (Subgroup.closure_le _).2 fun s hs => htriv s hs o
      exact hle (hgen ▸ Subgroup.mem_top g)
    refine ⟨1, fun x hx => absurd trivial hx, fun x _ => ⟨1, h1, trivial, by simp⟩,
      fun x _ y => ⟨fun _ => ?_, fun _ => trivial⟩⟩
    rw [hall x, hall y]
  push Not at htriv
  obtain ⟨r, hr, z, hz⟩ := htriv
  by_cases htop : Subgroup.normalClosure {r} = ⊤
  · exact hbase G V S hC hSt ih r hr htop z hz
  set N := Subgroup.normalClosure {r} with hN
  have hrN : r ∈ N := Subgroup.subset_normalClosure rfl
  have hcardN : Nat.card N < Nat.card G := by
    rw [← Subgroup.card_top (G := G)]
    exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 (lt_top_iff_ne_top.2 htop)) (Set.toFinite _)
  -- every orbit of `N` has at least two points
  have htwo : ∀ x : V, ∃ y ∈ MulAction.orbit N x, y ≠ x := by
    intro x
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G z x
    refine ⟨(g * r * g⁻¹) • g • z,
      ⟨⟨g * r * g⁻¹, Subgroup.normalClosure_normal.conj_mem r hrN g⟩, rfl⟩, fun h => hz ?_⟩
    simpa [mul_smul] using h
  -- the orbit of `o`
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ : Perm V, Tour S N (MulAction.orbit N o) κ := by
    have hcard : Nat.card (MulAction.orbit N o) ≤ Nat.card V :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have : Nonempty (MulAction.orbit N o) := ⟨⟨o, MulAction.mem_orbit_self o⟩⟩
    exact tour_of_hasTour (ih N (MulAction.orbit N o) {x | (x : G) ∈ S} (by omega)
      (hsub G N Subgroup.normalClosure_normal hC) ⟨h1, fun s hs => hS _ hs,
        fun g s hs => hconj g s hs, closure_subtype (normalClosure_le_closure hconj hr)⟩)
  -- the set of orbits
  let _ := quotientAction V N
  let Q := MulAction.orbitRel.Quotient N V
  let q : V → Q := Quotient.mk''
  have hq : ∀ x y, q x = q y ↔ x ∈ MulAction.orbit N y := fun x y => Quotient.eq''
  have hqs : ∀ (g : G) x, g • q x = q (g • x) := fun _ _ => rfl
  have hsurj : Function.Surjective q := Quotient.mk''_surjective
  have : Finite Q := Finite.of_surjective q hsurj
  have : Nonempty Q := ⟨q o⟩
  have : MulAction.IsPretransitive G Q := ⟨by
    intro a b
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact ⟨g, rfl⟩⟩
  have hcardQ : Nat.card Q < Nat.card V := by
    by_contra hle
    have hb := (Nat.bijective_iff_surjective_and_card q).2
      ⟨hsurj, le_antisymm (not_lt.1 hle) (Nat.card_le_card_of_surjective q hsurj)⟩
    obtain ⟨y, hy, hne⟩ := htwo o
    exact hne (hb.1 ((hq y o).2 hy))
  obtain ⟨τ, hτ⟩ := ih G Q S (by omega) hC hSt
  -- representatives along the cycle of orbits
  choose f hf using hsurj
  have hone : ∀ a b : Q, τ.SameCycle a b := fun a b => (hτ.one a trivial b).1 trivial
  let m := Function.minimalPeriod τ (q o)
  have hper : q o ∈ Function.periodicPts τ := by
    refine ⟨orderOf τ, orderOf_pos τ, ?_⟩
    show τ^[orderOf τ] (q o) = q o
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let p : ℕ → V := fun i => if i = 0 then o else f (τ^[i] (q o))
  have hpq : ∀ i, q (p i) = τ^[i] (q o) := by
    intro i
    by_cases h : i = 0
    · simp [p, h]
    · simp only [p, h, ite_false]; exact hf _
  refine lift_tour hS hconj htwo hκ₀ p (by simp [p]) m ?_ ?_ ?_
  · intro i _
    obtain ⟨s, hs, -, h2⟩ := hτ.arc (q (p i)) trivial
    refine ⟨s, hs, (hq _ _).1 ?_⟩
    rw [← hqs, ← h2, hpq, hpq, Function.iterate_succ_apply']
  · intro i j hij hj h
    have h2 := (hq _ _).2 h
    rw [hpq, hpq] at h2
    exact absurd (Function.iterate_injOn_Iio_minimalPeriod hj (hij.trans hj) h2) (by omega)
  · intro x
    obtain ⟨i, hi⟩ := (hone (q o) (q x)).exists_nat_pow_eq
    refine ⟨i % m, Nat.mod_lt _ hm, (hq _ _).1 ?_⟩
    rw [hpq, Function.iterate_mod_minimalPeriod_eq, ← hi, Perm.coe_pow]

/-- **Reduction to one conjugacy class.** Let `C` be a property of groups that passes to normal
subgroups. Suppose that tours exist for all transitive actions of groups with property `C` in which
the conjugates of one element of `S` generate the group. Then they exist for all transitive actions
of groups with property `C`. (`S` contains `1`, so that a single point has a tour.) -/
theorem hasTour_of_base (C : ∀ (G : Type u) [Group G], Prop)
    (hsub : ∀ (G : Type u) [Group G] (N : Subgroup G), N.Normal → C G → C N)
    (hbase : ∀ (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [MulAction G V]
      [MulAction.IsPretransitive G V] (S : Set G), C G → (∀ s ∈ S, s⁻¹ ∈ S) →
      (∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) → (∃ r ∈ S, Subgroup.normalClosure {r} = ⊤) →
      HasTour S V) (n : ℕ) :
    ∀ (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [Nonempty V] [MulAction G V]
      [MulAction.IsPretransitive G V] (S : Set G), Nat.card G + Nat.card V = n → C G → 1 ∈ S →
      (∀ s ∈ S, s⁻¹ ∈ S) → (∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) → Subgroup.closure S = ⊤ →
      HasTour S V := by
  intro G V _ _ _ _ _ _ S _ hC h1 hS hconj hgen
  exact hasTour_induct C hsub (fun G V _ _ _ _ _ _ S hC hSt _ r hr htop _ _ =>
    hbase G V S hC hSt.inv hSt.conj ⟨r, hr, htop⟩) _ G V S (Nat.lt_succ_self _) hC
    ⟨h1, hS, hconj, hgen⟩

/-- If the conjugates of `r` generate the group and `r` fixes no point, there is a tour whose steps
are made by conjugates of `r` and `r⁻¹`. -/
lemma hasTour_of_shift {G : Type u} {V : Type v} [Group G] [Finite G] [Finite V] [MulAction G V]
    [MulAction.IsPretransitive G V] {r : G} (htop : Subgroup.normalClosure {r} = ⊤)
    (hfix : ∀ x : V, r • x ≠ x) : HasTour {s : G | IsConj r s ∨ IsConj r s⁻¹} V := by
  classical
  by_cases hV : Nonempty V
  swap
  · exact ⟨1, fun x _ => rfl, fun x => absurd ⟨x⟩ hV, fun x => absurd ⟨x⟩ hV⟩
  obtain ⟨o⟩ := hV
  have := Fintype.ofFinite V
  have hcl : Subgroup.closure {s : G | IsConj r s} = ⊤ := by
    rw [← htop]
    apply le_antisymm
    · exact (Subgroup.closure_le _).2 fun s hs =>
        Subgroup.conjugatesOfSet_subset_normalClosure
          (Group.mem_conjugatesOfSet_iff.2 ⟨r, rfl, hs⟩)
    · exact (Subgroup.closure_le _).2 fun s hs => by
        obtain ⟨a, ha, h⟩ := Group.mem_conjugatesOfSet_iff.1 hs
        rw [Set.mem_singleton_iff] at ha
        subst ha
        exact Subgroup.subset_closure h
  obtain ⟨σ, -, h2, h3⟩ := exists_perm (V := V) {s : G | IsConj r s}
    (fun g s hs => (show IsConj r s from hs).trans (isConj_iff.2 ⟨g, rfl⟩))
    (fun s hs x h => by
      obtain ⟨g, rfl⟩ := isConj_iff.1 (show IsConj r s from hs)
      refine hfix (g⁻¹ • x) ?_
      rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]; exact h)
    (fun x y => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      exact ⟨g, hcl ▸ Subgroup.mem_top g, hg⟩) (IsConj.refl r) o
  refine ⟨σ, fun x hx => absurd trivial hx, fun x _ => ?_, fun x _ y => ⟨fun _ => h3 x y,
    fun _ => trivial⟩⟩
  obtain ⟨t, ht, h⟩ := h2 x
  exact ⟨t, ht, trivial, h⟩

/-- **What is left.** Suppose that tours exist for every transitive action of a finite group that is
generated by the conjugates of one element `r`, where `r` fixes a point, with steps made by
conjugates of `r` and `r⁻¹`. Then tours exist for every transitive action of a finite group and every
generating set `S` that contains `1` and is closed under inverses and conjugation. -/
theorem hasTour_of_fixing
    (hbase : ∀ (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [MulAction G V]
      [MulAction.IsPretransitive G V] (r : G), Subgroup.normalClosure {r} = ⊤ →
      (∃ x : V, r • x = x) → HasTour {s : G | IsConj r s ∨ IsConj r s⁻¹} V)
    (G : Type u) (V : Type v) [Group G] [Finite G] [Finite V] [Nonempty V] [MulAction G V]
    [MulAction.IsPretransitive G V] (S : Set G) (h1 : 1 ∈ S) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hgen : Subgroup.closure S = ⊤) : HasTour S V := by
  refine hasTour_of_base (fun _ _ => True) (fun _ _ _ _ _ => trivial) ?_ _ G V S rfl trivial h1 hS
    hconj hgen
  intro G V _ _ _ _ _ S _ hS hconj ⟨r, hr, htop⟩
  have hsub : {s : G | IsConj r s ∨ IsConj r s⁻¹} ⊆ S := by
    rintro s (h | h)
    · obtain ⟨g, rfl⟩ := isConj_iff.1 h
      exact hconj g r hr
    · obtain ⟨g, hg⟩ := isConj_iff.1 h
      have := hS _ (hconj g r hr)
      rwa [hg, inv_inv] at this
  by_cases hfix : ∃ x : V, r • x = x
  · obtain ⟨σ, h⟩ := hbase G V r htop hfix
    exact ⟨σ, h.out, fun x hx => by
      obtain ⟨t, h2, h3⟩ := h.arc x hx; exact ⟨t, hsub h2, h3⟩, h.one⟩
  push Not at hfix
  obtain ⟨σ, h⟩ := hasTour_of_shift htop hfix
  exact ⟨σ, h.out, fun x hx => by
    obtain ⟨t, h2, h3⟩ := h.arc x hx; exact ⟨t, hsub h2, h3⟩, h.one⟩

/-- If the conjugates of `r` generate a finite nilpotent group, then `r` does. -/
lemma zpowers_eq_top {G : Type u} [Group G] [Finite G] [Group.IsNilpotent G] {r : G}
    (h : Subgroup.normalClosure {r} = ⊤) : Subgroup.zpowers r = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (Subgroup.zpowers r)).resolve_left hne
  have hn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have : Subgroup.normalClosure {r} ≤ M :=
    Subgroup.normalClosure_le_normal (by simpa using hle (Subgroup.mem_zpowers r))
  rw [h, top_le_iff] at this
  exact hM.1 this

/-- **From tours to Hamilton cycles.** `S` is closed under conjugation and generates `G`, and its
elements move each vertex to a neighbour or leave it where it is. If tours exist, for the set made of
`1`, `S` and the inverses of `S`, then the graph has a Hamilton cycle. -/
theorem isHamiltonian_of_hasTour {G : Type u} {V : Type v} [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (h3 : 3 ≤ Fintype.card V) {X : SimpleGraph V} (S : Set G)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hgen : Subgroup.closure S = ⊤)
    (hadj : ∀ s ∈ S, ∀ x : V, s • x = x ∨ X.Adj x (s • x))
    (htour : ∀ T : Set G, Steps T → HasTour T V) : X.IsHamiltonian := by
  let T : Set G := {s | s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S}
  have hTi : ∀ s ∈ T, s⁻¹ ∈ T := by
    rintro s (rfl | hs | hs)
    · exact Or.inl inv_one
    · exact Or.inr (Or.inr (by simpa using hs))
    · exact Or.inr (Or.inl hs)
  have hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T := by
    rintro g s (rfl | hs | hs)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (hconj g s hs))
    · exact Or.inr (Or.inr (by simpa [mul_assoc] using hconj g _ hs))
  have hTg : Subgroup.closure T = ⊤ := by
    rw [eq_top_iff, ← hgen]; exact Subgroup.closure_mono fun s hs => Or.inr (Or.inl hs)
  have hTa : ∀ s ∈ T, ∀ x : V, s • x = x ∨ X.Adj x (s • x) := by
    rintro s (rfl | hs | hs) x
    · exact Or.inl (one_smul _ _)
    · exact hadj s hs x
    · rcases hadj _ hs (s • x) with h | h
      · rw [inv_smul_smul] at h; exact Or.inl h.symm
      · rw [inv_smul_smul] at h; exact Or.inr h.symm
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨σ, hσ⟩ := htour T ⟨Or.inl rfl, hTi, hTc, hTg⟩
  have hall : ∀ x y, σ.SameCycle x y := fun x y => (hσ.one x trivial y).1 trivial
  obtain ⟨o⟩ := this
  have hmove : ∀ x, X.Adj x (σ x) := by
    intro x
    obtain ⟨s, hs, -, h⟩ := hσ.arc x trivial
    rcases hTa s hs x with h' | h'
    · exfalso
      have h1 : σ x = x := h.trans h'
      have h2 : ∀ y, y = x := fun y => by
        obtain ⟨i, hi⟩ := hall x y
        rw [← hi]; exact Function.IsFixedPt.perm_zpow h1 i
      have := Fintype.card_le_one_iff.2 fun a b => (h2 a).trans (h2 b).symm
      omega
    · rw [h]; exact h'
  obtain ⟨p, hp, -⟩ := cycle_of_perm h3 σ hmove hall o
  exact fun _ => ⟨o, p, hp⟩

/-- **Theorem.** Let a finite nilpotent group act on a graph with at least three vertices. Suppose it
is generated by a set `S`, closed under conjugation, whose elements move each vertex to a neighbour
or leave it where it is, and that it is transitive. Then the graph has a Hamilton cycle. -/
theorem isHamiltonian_of_nilpotent {G : Type u} {V : Type v} [Group G] [Finite G]
    [Group.IsNilpotent G] [Fintype V] [DecidableEq V] [MulAction G V]
    [MulAction.IsPretransitive G V] (h3 : 3 ≤ Fintype.card V) {X : SimpleGraph V} (S : Set G)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hgen : Subgroup.closure S = ⊤)
    (hadj : ∀ s ∈ S, ∀ x : V, s • x = x ∨ X.Adj x (s • x)) : X.IsHamiltonian := by
  refine isHamiltonian_of_hasTour h3 S hconj hgen hadj fun T hT => ?_
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact hasTour_of_base (fun G _ => Group.IsNilpotent G)
    (fun G _ N _ h => by have := h; infer_instance)
    (fun G V _ _ _ _ _ S hC _ _ ⟨r, hr, h⟩ => by
      have := hC
      have h1 := zpowers_eq_top h
      by_cases hV : Nonempty V
      · obtain ⟨o⟩ := hV
        obtain ⟨σ, h2, -⟩ := tour_zpowers hr o
        have : MulAction.orbit (Subgroup.zpowers r) o = Set.univ := by
          ext y
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G o y
          simp only [Set.mem_univ, iff_true]
          exact ⟨⟨g, h1 ▸ Subgroup.mem_top g⟩, rfl⟩
        rw [this] at h2
        exact ⟨σ, h2.mono le_top⟩
      · exact ⟨1, fun x _ => rfl, fun x => absurd ⟨x⟩ hV, fun x => absurd ⟨x⟩ hV⟩)
    _ G V T rfl ‹_› hT.one hT.inv hT.conj hT.gen

end Shifts

#print axioms Shifts.hasTour_of_base
#print axioms Shifts.hasTour_of_fixing
#print axioms Shifts.isHamiltonian_of_nilpotent
