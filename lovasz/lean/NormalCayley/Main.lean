import NormalCayley.Abelian
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Cayley graphs whose connection set is closed under conjugation

`N` acts by conjugation on `S`. A Hamilton cycle of the quotient by `⁅⊤, N⁆` then lifts, if `N` is a
normal p-subgroup (of a suitable kind). Repeating this removes `⁅⊤, L⁆` for every solvable normal
subgroup `L` under which `S` is invariant.
-/

open Relation Equiv
open scoped commutatorElement

namespace NormalCayley

universe u

section lift
variable {G : Type u} [Group G] {S : Set G} {N M : Subgroup G}

/-- The arcs of the Cayley digraph that follow the cycle `τ` of the quotient. -/
def Arc (S : Set G) (M : Subgroup G) (τ : Perm (G ⧸ M)) (x y : G) : Prop :=
  x⁻¹ * y ∈ S ∧ (y : G ⧸ M) = τ x

variable [M.Normal]

lemma mk_eq (x y : G) : (x : G ⧸ M) = y ↔ ∃ a : M, a • x = y := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨⟨y * x⁻¹, ?_⟩, by simp [Subgroup.smul_def]⟩
    have := ‹M.Normal›.conj_mem _ h x
    simpa [mul_assoc] using this
  · rintro ⟨a, rfl⟩
    have := ‹M.Normal›.conj_mem _ a.2 x⁻¹
    simpa [Subgroup.smul_def, mul_assoc] using this

lemma arc_weak {τ : Perm (G ⧸ M)} (hτ : ∀ x : G, ∃ s ∈ S, ((x * s : G) : G ⧸ M) = τ x)
    (ht : ∀ x y, τ.SameCycle x y) [Finite G] :
    Weak M (Arc S M τ) (fun x : G => (x : G ⧸ M)) τ where
  inv := by
    rintro a x y ⟨h1, h2⟩
    refine ⟨by simpa [Subgroup.smul_def, mul_assoc] using h1, ?_⟩
    rw [← (mk_eq y _).2 ⟨a, rfl⟩, ← (mk_eq x _).2 ⟨a, rfl⟩, h2]
  fib := mk_eq
  step := fun x y h => h.2
  out := by
    intro x
    obtain ⟨s, hs, h⟩ := hτ x
    exact ⟨x * s, by simpa using hs, h⟩
  trans := by
    intro x y
    obtain ⟨n, hn⟩ := (ht x y).exists_nat_pow_eq
    exact ⟨n, by rw [← hn, Perm.iterate_eq_pow]⟩

/-- **Connection lemma.** -/
theorem arc_conn [Finite G] [N.Normal] (hS : ∀ n ∈ N, ∀ s ∈ S, n * s * n⁻¹ ∈ S)
    (hM : M = ⁅N, ⊤⁆) (hc : ∀ m ∈ M, ∀ n ∈ N, ⁅m, n⁆ ∈ Subgroup.center G)
    (hMN : M = N ∨ ∀ m ∈ M, ∀ n ∈ N, ⁅m, n⁆ = 1)
    {τ : Perm (G ⧸ M)} (hτ : ∀ x : G, ∃ s ∈ S, ((x * s : G) : G ⧸ M) = τ x)
    (ht : ∀ x y, τ.SameCycle x y) (x y : G) : ReflTransGen (Arc S M τ) x y := by
  have W := arc_weak hτ ht
  have comm : ∀ (g : G), ∀ n ∈ N, ⁅g, n⁆ ∈ M := by
    intro g n hn
    rw [hM, Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hn
  have hMleN : M ≤ N := by rw [hM]; exact Subgroup.commutator_le_left _ _
  -- the elements that fix the class of `y`, written on the right
  let Q : G → Subgroup G := fun y =>
    { carrier := {a | a ∈ M ∧ ReflTransGen (Arc S M τ) y (y * a)}
      one_mem' := ⟨M.one_mem, by rw [mul_one]⟩
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨M.mul_mem ha hb, ha'.trans ?_⟩
        have := W.reach_smul ⟨y * a * y⁻¹, ‹M.Normal›.conj_mem _ ha y⟩ hb'
        simpa [Subgroup.smul_def, mul_assoc] using this
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨M.inv_mem ha, ?_⟩
        have := W.reach_smul ⟨y * a⁻¹ * y⁻¹, ‹M.Normal›.conj_mem _ (M.inv_mem ha) y⟩ (W.symm ha')
        simpa [Subgroup.smul_def, mul_assoc] using this }
  have hQ : ∀ y a, a ∈ Q y ↔ a ∈ M ∧ ReflTransGen (Arc S M τ) y (y * a) := fun _ _ => Iff.rfl
  -- translating the class along an arc
  have move : ∀ y z, Arc S M τ y z → ∀ a, a ∈ Q y ↔ (y⁻¹ * z)⁻¹ * a * (y⁻¹ * z) ∈ Q z := by
    intro y z hyz a
    have h1 : (y⁻¹ * z)⁻¹ * a * (y⁻¹ * z) ∈ M ↔ a ∈ M := by
      have := ‹M.Normal›.mem_comm_iff (a := (y⁻¹ * z)⁻¹ * a) (b := y⁻¹ * z)
      rw [this, mul_assoc y⁻¹ z, mul_inv_rev, inv_inv]; simp [mul_assoc]
    rw [hQ, hQ, h1]
    refine and_congr_right fun ha => ?_
    have hc' : Arc S M τ (y * a) (z * ((y⁻¹ * z)⁻¹ * a * (y⁻¹ * z))) := by
      have := W.inv ⟨y * a * y⁻¹, ‹M.Normal›.conj_mem _ ha y⟩ _ _ hyz
      simpa [Subgroup.smul_def, mul_assoc] using this
    constructor
    · intro h; exact ((W.symm (.single hyz)).trans h).tail hc'
    · intro h; exact ((ReflTransGen.single hyz).trans h).trans (W.symm (.single hc'))
  -- the effect of conjugating a generator
  have gen1 : ∀ y z, Arc S M τ y z → ∀ n ∈ N, ⁅y⁻¹ * z, n⁆ ∈ Q y := by
    rintro y z ⟨h1, h2⟩ n hn
    have hm := comm (y⁻¹ * z) n hn
    refine ⟨hm, (ReflTransGen.single ⟨h1, h2⟩).trans (W.symm (.single ⟨?_, ?_⟩))⟩
    · have := hS n hn _ h1
      convert this using 1
      rw [commutatorElement_def]; group
    · rw [h2]
      congr 1
      rw [QuotientGroup.eq]; simpa using hm
  have gen2 : ∀ y z, Arc S M τ y z → ∀ n ∈ N, ⁅(y⁻¹ * z)⁻¹, n⁆ ∈ Q z := by
    intro y z hyz n hn
    have h1 := (move y z hyz _).1 ((Q y).inv_mem (gen1 y z hyz n hn))
    convert h1 using 1
    simp only [commutatorElement_def]; group
  -- the class is the same along the component of `1`
  have main : ∀ y, ReflTransGen (Arc S M τ) 1 y →
      (∀ a, a ∈ Q y ↔ a ∈ Q 1) ∧ (∀ a ∈ Q 1, y * a * y⁻¹ ∈ Q 1) ∧ ∀ n ∈ N, ⁅y, n⁆ ∈ Q 1 := by
    intro y hy
    induction hy with
    | refl => exact ⟨fun a => Iff.rfl, fun a ha => by simpa using ha, fun n _ => by simp⟩
    | @tail y z _ hyz ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set s := y⁻¹ * z with hs
      have hz : z = y * s := by simp [hs]
      have g1 := gen1 y z hyz
      have g2 := gen2 y z hyz
      have mv := move y z hyz
      rw [← hs] at g1 g2 mv
      have hQM : ∀ w, ∀ a ∈ Q w, a ∈ N := fun w a ha => hMleN ha.1
      have k1 : ∀ a, a ∈ Q z ↔ a ∈ Q y := by
        intro a
        constructor
        · intro ha
          have e1 : s * a * s⁻¹ ∈ Q y := (mv _).2 (by convert ha using 1; group)
          have e2 := g1 a (hQM _ _ ha)
          have := (Q y).mul_mem ((Q y).inv_mem e2) e1
          convert this using 1
          rw [commutatorElement_def]; group
        · intro ha
          have e1 := (mv a).1 ha
          have e2 := g2 a (hQM _ _ ha)
          have := (Q z).mul_mem ((Q z).inv_mem e2) e1
          convert this using 1
          rw [commutatorElement_def]; group
      have k2 : ∀ a ∈ Q 1, s * a * s⁻¹ ∈ Q 1 := by
        intro a ha
        rw [← h1]
        exact (mv _).2 (by convert (k1 a).2 ((h1 a).2 ha) using 1; group)
      refine ⟨fun a => (k1 a).trans (h1 a), fun a ha => ?_, fun n hn => ?_⟩
      · have := h2 _ (k2 a ha)
        convert this using 1
        rw [hz]; group
      · have e1 := h2 _ ((h1 _).1 (g1 n hn))
        have := (Q 1).mul_mem e1 (h3 n hn)
        convert this using 1
        rw [hz]; simp only [commutatorElement_def]; group
  -- every element is `y * m` with `y` in the component of `1`
  have rep : ∀ g : G, ∃ y, ReflTransGen (Arc S M τ) 1 y ∧ ∃ m ∈ M, g = y * m := by
    intro g
    obtain ⟨a, ha⟩ := W.meets 1 g
    refine ⟨a • g, ha, (a • g)⁻¹ * g, ?_, by simp⟩
    have := ‹M.Normal›.conj_mem _ (M.inv_mem a.2) g⁻¹
    simpa [Subgroup.smul_def, mul_assoc] using this
  have split : ∀ g : G, ∀ n ∈ N, ∃ m ∈ M, ∃ q ∈ Q 1, ⁅g, n⁆ = ⁅m, n⁆ * q := by
    intro g n hn
    obtain ⟨y, hy, m, hm, rfl⟩ := rep g
    refine ⟨m, hm, _, (main y hy).2.2 n hn, ?_⟩
    have h1 := Subgroup.mem_center_iff.1 (hc m hm n hn) y
    have h2 : ⁅y * m, n⁆ = y * ⁅m, n⁆ * y⁻¹ * ⁅y, n⁆ := by
      simp only [commutatorElement_def]; group
    rw [h2, h1, mul_inv_cancel_right]
  have hMQ : ∀ (hh : ∀ m ∈ M, ∀ n ∈ N, ⁅m, n⁆ ∈ Q 1), M ≤ Q 1 := by
    intro hh
    conv_lhs => rw [hM, Subgroup.commutator_comm]
    rw [Subgroup.commutator_le]
    intro g _ n hn
    obtain ⟨m, hm, q, hq, he⟩ := split g n hn
    rw [he]; exact (Q 1).mul_mem (hh m hm n hn) hq
  have hle : M ≤ Q 1 := by
    apply hMQ
    rcases hMN with h | h
    · have hsup : M ≤ Q 1 ⊔ Subgroup.center G := by
        conv_lhs => rw [hM, Subgroup.commutator_comm]
        rw [Subgroup.commutator_le]
        intro g _ n hn
        obtain ⟨m, hm, q, hq, he⟩ := split g n hn
        rw [he]
        exact Subgroup.mul_mem _ ((le_sup_right : _ ≤ Q 1 ⊔ _) (hc m hm n hn))
          ((le_sup_left : Q 1 ≤ _) hq)
      intro m hm n hn
      obtain ⟨q, hq, c, hc1, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hsup hm)
      obtain ⟨q', hq', c', hc2, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hsup (h ▸ hn))
      have e : ⁅q * c, q' * c'⁆ = ⁅q, q'⁆ := by
        have c1 := Subgroup.mem_center_iff.1 hc1
        have c2 := Subgroup.mem_center_iff.1 hc2
        have c1' := Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ hc1)
        simp only [commutatorElement_def, mul_inv_rev]
        calc q * c * (q' * c') * (c⁻¹ * q⁻¹) * (c'⁻¹ * q'⁻¹)
            = q * (c * (q' * c' * c⁻¹)) * q⁻¹ * (c'⁻¹ * q'⁻¹) := by group
          _ = q * (q' * c') * q⁻¹ * (c'⁻¹ * q'⁻¹) := by rw [← c1 (q' * c' * c⁻¹)]; group
          _ = q * q' * (c' * (q⁻¹ * c'⁻¹)) * q'⁻¹ := by group
          _ = q * q' * q⁻¹ * q'⁻¹ := by rw [← c2 (q⁻¹ * c'⁻¹)]; group
      rw [e, commutatorElement_def]
      exact (Q 1).mul_mem ((Q 1).mul_mem ((Q 1).mul_mem hq hq') ((Q 1).inv_mem hq))
        ((Q 1).inv_mem hq')
    · intro m hm n hn; rw [h m hm n hn]; exact (Q 1).one_mem
  have all : ∀ g, ReflTransGen (Arc S M τ) 1 g := by
    intro g
    obtain ⟨y, hy, m, hm, rfl⟩ := rep g
    exact hy.trans (((main y hy).1 m).2 (hle hm)).2
  exact (W.symm (all x)).trans (all y)

/-- **Lifting lemma.** -/
theorem lift [Finite G] [N.Normal] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p N)
    (hS : ∀ n ∈ N, ∀ s ∈ S, n * s * n⁻¹ ∈ S)
    (hM : M = ⁅N, ⊤⁆) (hc : ∀ m ∈ M, ∀ n ∈ N, ⁅m, n⁆ ∈ Subgroup.center G)
    (hMN : M = N ∨ ∀ m ∈ M, ∀ n ∈ N, ⁅m, n⁆ = 1)
    (h : Cyc fun x y : G ⧸ M => x⁻¹ * y ∈ ((↑) : G → G ⧸ M) '' S) :
    Cyc fun x y : G => x⁻¹ * y ∈ S := by
  obtain ⟨τ, h1, ht⟩ := h
  have hτ : ∀ x : G, ∃ s ∈ S, ((x * s : G) : G ⧸ M) = τ x := by
    intro x
    obtain ⟨s, hs, he⟩ := h1 x
    exact ⟨s, hs, by rw [QuotientGroup.mk_mul, he, mul_inv_cancel_left]⟩
  have W := arc_weak hτ ht
  have L : Layered M (Arc S M τ) (fun x : G => (x : G ⧸ M)) τ :=
    ⟨W.inv, W.fib, W.step, W.out, QuotientGroup.mk_surjective, arc_conn hS hM hc hMN hτ ht,
      fun a x hx => by
        have : (a : G) * x = x := hx
        exact Subtype.ext (by simpa using this)⟩
  have hMleN : M ≤ N := by rw [hM]; exact Subgroup.commutator_le_left _ _
  obtain ⟨σ, hσ, hs⟩ := L.cyc (hp.to_le hMleN)
  exact ⟨σ, fun x => (hσ x).1, hs⟩

end lift

/-- A solvable normal subgroup that is not central contains a normal p-subgroup that is not
central, but all of whose proper `G`-normal subgroups are. -/
lemma exists_small {G : Type u} [Group G] [Finite G] (L : Subgroup G) [L.Normal]
    (hL : Group.IsSolvable L) (hne : ⁅L, (⊤ : Subgroup G)⁆ ≠ ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ L ∧ ⁅N, (⊤ : Subgroup G)⁆ ≠ ⊥ ∧ (∃ p, p.Prime ∧ IsPGroup p N) ∧
      ∀ K : Subgroup G, K.Normal → K ≤ N → K ≠ N → ⁅K, (⊤ : Subgroup G)⁆ = ⊥ := by
  let P : Set (Subgroup G) := {N | N.Normal ∧ N ≤ L ∧ ⁅N, (⊤ : Subgroup G)⁆ ≠ ⊥}
  obtain ⟨N, ⟨hN, hNL, hN0⟩, hmin⟩ := (Set.toFinite P).exists_minimal ⟨L, ‹_›, le_rfl, hne⟩
  have hsm : ∀ K : Subgroup G, K.Normal → K ≤ N → K ≠ N → ⁅K, (⊤ : Subgroup G)⁆ = ⊥ := by
    intro K hK hKN hKne
    by_contra hc
    exact hKne (le_antisymm hKN (hmin ⟨hK, hKN.trans hNL, hc⟩ hKN))
  refine ⟨N, hN, hNL, hN0, ?_, hsm⟩
  have hNs : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hNL) (Subgroup.inclusion_injective hNL)
  have hNb : N ≠ ⊥ := by rintro rfl; exact hN0 (Subgroup.commutator_bot_left _)
  have hNN : ⁅N, N⁆ ≠ N := by
    intro h
    have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).2 hNb
    have := Group.IsSolvable.commutator_lt_top_of_nontrivial N
    apply this.ne
    apply Subgroup.map_injective N.subtype_injective
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, h]
  have hcen := hsm ⁅N, N⁆ inferInstance (Subgroup.commutator_le_left _ _) hNN
  rw [Subgroup.commutator_top_right_eq_bot_iff_le_center] at hcen
  have hnil : Group.IsNilpotent N := by
    have hab : ∀ a b : N ⧸ Subgroup.center N, a * b = b * a := by
      intro a b
      induction a using QuotientGroup.induction_on with | _ a
      induction b using QuotientGroup.induction_on with | _ b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq,
        Subgroup.mem_center_iff]
      intro g
      have h1 : ⁅(a : G)⁻¹, (b : G)⁻¹⁆ ∈ Subgroup.center G :=
        hcen (Subgroup.commutator_mem_commutator (N.inv_mem a.2) (N.inv_mem b.2))
      have h2 := Subgroup.mem_center_iff.1 h1 g
      apply Subtype.ext
      simpa [commutatorElement_def, mul_assoc] using h2
    apply Group.of_quotient_center_nilpotent
    have : IsMulCommutative (N ⧸ Subgroup.center N) := ⟨⟨hab⟩⟩
    infer_instance
  -- some Sylow subgroup is not central
  by_contra hcon
  apply hN0
  rw [Subgroup.commutator_top_right_eq_bot_iff_le_center]
  have hsyl : ∀ p : ℕ, ∀ _ : Fact p.Prime, ∀ P : Sylow p N,
      (P : Subgroup N).map N.subtype ≤ Subgroup.center G := by
    intro p hp P
    have hPn : (P : Subgroup N).Normal := by
      have h := ((Group.isNilpotent_of_finite_tfae (G := N)).out 1 4 rfl rfl).1 hnil
      exact h p hp P
    have hPc := P.characteristic_of_normal hPn
    have hP1 : ((P : Subgroup N).map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
    have hP2 : (P : Subgroup N).map N.subtype ≤ N := Subgroup.map_subtype_le _
    rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center]
    apply hsm _ hP1 hP2
    intro h
    exact hcon ⟨p, hp.out, h ▸ P.isPGroup'.map _⟩
  let Z : Subgroup N := (Subgroup.center G).comap N.subtype
  have hZ : Z = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card Z)
    rw [← Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
    intro p hp
    have := Fact.mk hp
    obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
    rw [← hp.pow_dvd_iff_le_factorization Nat.card_pos.ne', ← P.card_eq_multiplicity]
    exact Subgroup.card_dvd_of_le (Subgroup.map_le_iff_le_comap.1 (hsyl p this P))
  intro x hx
  have : (⟨x, hx⟩ : N) ∈ Z := hZ ▸ Subgroup.mem_top _
  exact this

/-- Hamilton cycles are carried along isomorphisms. -/
lemma cyc_of_bijective {G Q : Type*} [Group G] [Group Q] {S : Set G} (f : G →* Q)
    (hf : Function.Bijective f) (h : Cyc fun x y : Q => x⁻¹ * y ∈ f '' S) :
    Cyc fun x y : G => x⁻¹ * y ∈ S := by
  obtain ⟨σ, h1, h2⟩ := h
  let e : G ≃ Q := Equiv.ofBijective f hf
  have he : ∀ x, e x = f x := fun _ => rfl
  have hc : ∀ x, f (e.symm.permCongr σ x) = σ (f x) := fun x => by
    rw [Equiv.permCongr_apply, Equiv.symm_symm, ← he, Equiv.apply_symm_apply, he]
  refine ⟨e.symm.permCongr σ, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨s, hs, hh⟩ := h1 (f x)
    have : x⁻¹ * e.symm.permCongr σ x = s := by
      apply hf.1
      rw [map_mul, map_inv, hc, hh]
    rw [this]; exact hs
  · obtain ⟨n, hn⟩ := h2 (f x) (f y)
    have hpow : ∀ n : ℕ, ∀ x, f ((e.symm.permCongr σ ^ n) x) = (σ ^ n) (f x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, hc]
    refine ⟨n, hf.1 ?_⟩
    rw [← hn]
    cases n with
    | ofNat n => simpa using hpow n x
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc, Perm.eq_inv_iff_eq, ← hpow]; simp

/-- **Reduction theorem.** Let `L` be a solvable normal subgroup of the finite group `G`, let `S` be
invariant under conjugation by `L`, and let `f : G → Q` be the quotient by `⁅L, G⁆`. If the Cayley
digraph of `Q` for `f(S)` has a directed Hamilton cycle, so has the Cayley digraph of `G` for `S`. -/
theorem reduction {Q : Type*} [Group Q] (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G]
    (S : Set G) (L : Subgroup G) [L.Normal] (f : G →* Q), Nat.card G = n → Group.IsSolvable L →
    (∀ l ∈ L, ∀ s ∈ S, l * s * l⁻¹ ∈ S) → Function.Surjective f → f.ker = ⁅L, ⊤⁆ →
    (Cyc fun x y : Q => x⁻¹ * y ∈ f '' S) → Cyc fun x y : G => x⁻¹ * y ∈ S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ S L _ f hn hL hS hf hker hQ
  by_cases h0 : ⁅L, (⊤ : Subgroup G)⁆ = ⊥
  · exact cyc_of_bijective f ⟨(MonoidHom.ker_eq_bot_iff f).1 (hker.trans h0), hf⟩ hQ
  obtain ⟨N, hN, hNL, hN0, ⟨p, hp, hNp⟩, hsm⟩ := exists_small L hL h0
  have := Fact.mk hp
  let M : Subgroup G := ⁅N, ⊤⁆
  have hMN : M ≤ N := Subgroup.commutator_le_left _ _
  have hML : M ≤ ⁅L, ⊤⁆ := Subgroup.commutator_mono hNL le_rfl
  have hcenM : ∀ K : Subgroup G, ⁅K, (⊤ : Subgroup G)⁆ = ⊥ → ∀ m ∈ K, ∀ g : G, ⁅m, g⁆ = 1 := by
    intro K hK m hm g
    have : ⁅m, g⁆ ∈ ⁅K, (⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator hm (Subgroup.mem_top g)
    rwa [hK, Subgroup.mem_bot] at this
  have hsolvN : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hNL) (Subgroup.inclusion_injective hNL)
  have hNN : ⁅N, N⁆ ≤ Subgroup.center G := by
    rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center]
    apply hsm _ inferInstance (Subgroup.commutator_le_left _ _)
    intro h
    have hNb : N ≠ ⊥ := by rintro rfl; exact hN0 (Subgroup.commutator_bot_left _)
    have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).2 hNb
    apply (Group.IsSolvable.commutator_lt_top_of_nontrivial N).ne
    apply Subgroup.map_injective N.subtype_injective
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, h]
  apply lift (N := N) (M := M) hNp (fun n hn s hs => hS n (hNL hn) s hs) rfl
    (fun m hm n hn => hNN (Subgroup.commutator_mem_commutator (hMN hm) hn))
  · by_cases h : M = N
    · exact Or.inl h
    · exact Or.inr fun m hm n _ => hcenM M (hsm M inferInstance hMN h) m hm n
  -- the quotient
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hlt : Nat.card (G ⧸ M) < n := by
    rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup M]
    exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot M).2 hN0)
  have hMf : M ≤ f.ker := hker ▸ hML
  have hLn : (L.map π).Normal := Subgroup.Normal.map ‹_› π hπ
  have hcomp : ∀ x, QuotientGroup.lift M f hMf (π x) = f x := fun x => rfl
  refine ih _ hlt (G ⧸ M) (((↑) : G → G ⧸ M) '' S) (L.map π) (QuotientGroup.lift M f hMf) rfl
    ?_ ?_ ?_ ?_ ?_
  · exact Group.isSolvable_of_surjective (π.subgroupMap_surjective L)
  · rintro _ ⟨l, hl, rfl⟩ _ ⟨s, hs, rfl⟩
    exact ⟨_, hS l hl s hs, by simp [π]⟩
  · intro q
    obtain ⟨g, rfl⟩ := hf q
    exact ⟨π g, rfl⟩
  · have h1 : (⊤ : Subgroup (G ⧸ M)) = (⊤ : Subgroup G).map π :=
      (Subgroup.map_top_of_surjective π hπ).symm
    rw [h1, ← Subgroup.map_commutator, ← hker]
    ext q
    obtain ⟨g, rfl⟩ := hπ q
    rw [MonoidHom.mem_ker, hcomp]
    constructor
    · intro h; exact ⟨g, h, rfl⟩
    · rintro ⟨k, hk, he⟩; rw [← hcomp, ← he, hcomp]; exact hk
  · have : (QuotientGroup.lift M f hMf) '' (((↑) : G → G ⧸ M) '' S) = f '' S := by
      rw [Set.image_image]; rfl
    rw [this]; exact hQ

/-- From permutations to mathlib's Hamilton cycles. -/
lemma isHamiltonian_of_cyc {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    (h3 : 3 ≤ Fintype.card G) (h : Cyc fun x y : G => x⁻¹ * y ∈ S) :
    (SimpleGraph.mulCayley S).IsHamiltonian := by
  obtain ⟨σ, h1, h2⟩ := h
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3]
  have hmove : ∀ x, σ x ≠ x := by
    intro x hx
    have : ∀ y, y = x := fun y => by
      obtain ⟨n, hn⟩ := h2 x y
      rw [← hn]; exact Function.IsFixedPt.perm_zpow hx n
    have := Fintype.card_le_one_iff.2 fun a b => (this a).trans (this b).symm
    omega
  have hadj : ∀ x, (SimpleGraph.mulCayley S).Adj x (σ x) := fun x =>
    (SimpleGraph.mulCayley_adj _ _ _).2 ⟨(hmove x).symm, Or.inl (h1 x)⟩
  have hcyc : σ.IsCycle := ⟨1, hmove 1, fun y _ => h2 1 y⟩
  have hord : orderOf σ = Fintype.card G := by
    rw [hcyc.orderOf]
    have : σ.support = Finset.univ := by
      ext x; simp [hmove x]
    rw [this, Finset.card_univ]
  have hinj : ∀ i j : ℕ, i < Fintype.card G → j < Fintype.card G → (σ ^ i) 1 = (σ ^ j) 1 → i = j := by
    intro i j hi hj hij
    have : σ ^ i = σ ^ j := by
      ext x
      obtain ⟨n, rfl⟩ := h2 1 x
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_natCast, ← zpow_natCast,
        zpow_mul_comm, zpow_mul_comm σ j, Perm.mul_apply, Perm.mul_apply, zpow_natCast,
        zpow_natCast, hij]
    exact pow_injOn_Iio_orderOf (by simpa [hord] using hi) (by simpa [hord] using hj) this
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card G = m + 2 := ⟨Fintype.card G - 2, by omega⟩
  rw [hm] at hinj hord ⊢
  have hsucc : ∀ i : Fin (m + 2), (σ ^ ((i + 1 : Fin (m + 2)) : ℕ)) 1 = σ ((σ ^ (i : ℕ)) 1) := by
    intro i
    have := pow_mod_orderOf σ (i + 1)
    rw [hord] at this
    rw [← Perm.mul_apply, ← pow_succ', Fin.val_add, Fin.val_one, this]
  refine ⟨⟨⟨fun i => (σ ^ (i : ℕ)) 1, ?_⟩, fun i j hij => Fin.ext (hinj _ _ i.2 j.2 hij)⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj] at hij
  rcases hij with h | h
  · obtain rfl : i = j + 1 := by rw [← h]; abel
    simp only [hsucc]; exact (hadj _).symm
  · obtain rfl : j = i + 1 := by rw [← h]; abel
    simp only [hsucc]; exact hadj _

/-- **Main theorem.** Let `S` generate the finite group `G`, `|G| ≥ 3`. If `S` is invariant under
conjugation by a solvable normal subgroup `L` with `G ⧸ ⁅L, G⁆` abelian, that is
`⁅G, G⁆ ≤ ⁅L, G⁆`, the Cayley graph of `G` for `S` has a Hamilton cycle. -/
theorem isHamiltonian_of_invariant {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (h3 : 3 ≤ Fintype.card G) (S : Set G) (hgen : Subgroup.closure S = ⊤)
    (L : Subgroup G) [L.Normal] (hL : Group.IsSolvable L) (hS : ∀ l ∈ L, ∀ s ∈ S, l * s * l⁻¹ ∈ S)
    (hab : commutator G ≤ ⁅L, ⊤⁆) : (SimpleGraph.mulCayley S).IsHamiltonian := by
  -- pass to `S ∪ S⁻¹`
  have hU : SimpleGraph.mulCayley (S ∪ S⁻¹) = SimpleGraph.mulCayley S := by
    ext x y
    simp only [SimpleGraph.mulCayley_adj, Set.mem_union, Set.mem_inv, mul_inv_rev, inv_inv]
    tauto
  rw [← hU]
  apply isHamiltonian_of_cyc h3
  have hab' : ⁅L, (⊤ : Subgroup G)⁆ = commutator G :=
    le_antisymm (Subgroup.commutator_mono le_top le_rfl) hab
  let f : G →* Abelianization G := Abelianization.of
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hker : f.ker = ⁅L, ⊤⁆ := by rw [hab']; exact Abelianization.ker_of G
  refine reduction _ G (S ∪ S⁻¹) L f rfl hL ?_ hf hker ?_
  · rintro l hl s (hs | hs)
    · exact Or.inl (hS l hl s hs)
    · right
      have := hS l hl _ hs
      simpa [mul_assoc] using this
  · have hnt : Nontrivial (Abelianization G) := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      have h1 : commutator G = ⊤ := by
        rw [← Abelianization.ker_of G, eq_top_iff]
        intro x _
        exact Subsingleton.elim _ _
      have hLt : L = ⊤ := by
        rw [eq_top_iff, ← h1, ← hab']; exact Subgroup.commutator_le_left _ _
      have hGs : Group.IsSolvable G := by
        rw [hLt] at hL
        exact Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
          (fun x => ⟨⟨x, trivial⟩, rfl⟩)
      have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne h1
    have hfin : Finite (Abelianization G) := Finite.of_surjective f hf
    apply cyc_of_comm
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨s⁻¹, ?_, map_inv f s⟩
      rcases hs with hs | hs
      · exact Or.inr (by simpa using hs)
      · exact Or.inl hs
    · rw [← MonoidHom.map_closure, eq_top_iff, ← Subgroup.map_top_of_surjective f hf, ← hgen]
      exact Subgroup.map_mono (Subgroup.closure_mono Set.subset_union_left)

/-- **Corollary.** Every connected Cayley graph on at least three vertices of a finite solvable group,
whose connection set is closed under conjugation, has a Hamilton cycle. -/
theorem isHamiltonian_of_solvable {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    [hG : Group.IsSolvable G] (h3 : 3 ≤ Fintype.card G) (S : Set G) (hgen : Subgroup.closure S = ⊤)
    (hS : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) : (SimpleGraph.mulCayley S).IsHamiltonian :=
  isHamiltonian_of_invariant h3 S hgen ⊤
    (Group.isSolvable_of_isSolvable_injective (f := (⊤ : Subgroup G).subtype) Subtype.val_injective)
    (fun l _ => hS l) le_rfl

/-- **Corollary.** It is enough that `S` is invariant under a solvable normal subgroup `L` with
cyclic quotient. -/
theorem isHamiltonian_of_isCyclic_quotient {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (h3 : 3 ≤ Fintype.card G) (S : Set G) (hgen : Subgroup.closure S = ⊤)
    (L : Subgroup G) [L.Normal] (hL : Group.IsSolvable L)
    (hS : ∀ l ∈ L, ∀ s ∈ S, l * s * l⁻¹ ∈ S) [hc : IsCyclic (G ⧸ L)] :
    (SimpleGraph.mulCayley S).IsHamiltonian := by
  refine isHamiltonian_of_invariant h3 S hgen L hL hS ?_
  obtain ⟨t, ht⟩ := hc.exists_generator
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
  have hrep : ∀ x : G, ∃ l ∈ L, ∃ n : ℤ, x = l * t ^ n := by
    intro x
    obtain ⟨n, hn⟩ := ht x
    refine ⟨x * (t ^ n)⁻¹, ?_, n, by simp⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← hn]; simp
  let K : Subgroup G := ⁅L, ⊤⁆
  have key : ∀ l ∈ L, ∀ g : G, (l : G ⧸ K) * g = g * l := by
    intro l hl g
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq]
    have : ⁅l⁻¹, g⁻¹⁆ ∈ K :=
      Subgroup.commutator_mem_commutator (L.inv_mem hl) (Subgroup.mem_top _)
    simpa [commutatorElement_def, mul_assoc] using this
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨l, hl, n, rfl⟩ := hrep x
  obtain ⟨k, hk, m, rfl⟩ := hrep y
  change _ ∈ K
  have h1 : ((l * t ^ n : G) : G ⧸ K) * (k * t ^ m : G) = (k * t ^ m : G) * (l * t ^ n : G) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    calc (l : G ⧸ K) * (t ^ n : G) * (k * (t ^ m : G))
        = l * ((t ^ n : G) * k) * (t ^ m : G) := by simp only [mul_assoc]
      _ = l * k * ((t ^ n : G) * (t ^ m : G)) := by rw [← key k hk]; simp only [mul_assoc]
      _ = k * l * ((t ^ m : G) * (t ^ n : G)) := by
          rw [key l hl k, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, ← zpow_add, ← zpow_add,
            add_comm]
      _ = k * (l * (t ^ m : G)) * (t ^ n : G) := by simp only [mul_assoc]
      _ = k * (t ^ m : G) * (l * (t ^ n : G)) := by rw [key l hl]; simp only [mul_assoc]
  rw [← QuotientGroup.eq_one_iff, commutatorElement_def, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul K (l * t ^ n * (k * t ^ m)), QuotientGroup.mk_mul K (l * t ^ n), h1,
    QuotientGroup.mk_inv, QuotientGroup.mk_inv, mul_inv_cancel_right, mul_inv_cancel]

/-- **A smallest counterexample.** Let `S` be closed under conjugation in the finite group `G`.
Suppose that the Cayley digraph of `G` for `S` has no Hamilton cycle, but the one of every proper
nontrivial quotient has. Then every solvable normal subgroup of `G` is central. -/
theorem le_center_of_minimal {G : Type u} [Group G] [Finite G] [Nontrivial G] {S : Set G}
    (hS : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hG : ¬ Cyc fun x y : G => x⁻¹ * y ∈ S)
    (hmin : ∀ (K : Subgroup G) [K.Normal], K ≠ ⊥ → K ≠ ⊤ →
      Cyc fun x y : G ⧸ K => x⁻¹ * y ∈ (QuotientGroup.mk' K) '' S)
    (L : Subgroup G) [L.Normal] (hL : Group.IsSolvable L) : L ≤ Subgroup.center G := by
  rw [← Subgroup.commutator_top_right_eq_bot_iff_le_center]
  by_contra h0
  apply hG
  refine reduction _ G S L (QuotientGroup.mk' ⁅L, ⊤⁆) rfl hL (fun l _ => hS l)
    (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) (hmin _ h0 fun h => ?_)
  have hLt : L = ⊤ := by
    rw [eq_top_iff, ← h]; exact Subgroup.commutator_le_left _ _
  subst hLt
  have hGs : Group.IsSolvable G := Group.isSolvable_of_surjective
    (f := (⊤ : Subgroup G).subtype) (fun x => ⟨⟨x, trivial⟩, rfl⟩)
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne h

end NormalCayley

#print axioms NormalCayley.isHamiltonian_of_invariant
#print axioms NormalCayley.isHamiltonian_of_solvable
#print axioms NormalCayley.reduction
#print axioms NormalCayley.isHamiltonian_of_isCyclic_quotient
#print axioms NormalCayley.le_center_of_minimal
