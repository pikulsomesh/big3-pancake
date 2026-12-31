import PairLine.Tree
import PairLine.Graph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.Coset.Card

/-! From a matching on the graph of the blocks to a Hamilton cycle. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

/-- A connected spanning 2-factor is a Hamilton cycle (as in `Zigzag/Glue.lean`). -/
lemma ham_of_factor [Fintype G] (F K : SimpleGraph G) (hle : F ≤ K)
    (hdeg : ∀ g, (F.neighborSet g).ncard = 2) (hconn : ∀ g, F.Reachable 1 g) :
    ∃ g, ∃ w : K.Walk g g, w.IsHamiltonianCycle := by
  have hcyc : F.IsCycles := fun g _ => hdeg g
  have hne : (F.neighborSet 1).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; rw [hdeg]; norm_num
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk 1) rfl hne
  refine ⟨1, p.mapLe hle, ?_⟩
  have hall : ∀ g, g ∈ p.support := by
    intro g
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact (hconn g).symm
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  have hcyc := hp.mapLe hle
  refine ⟨hcyc, fun g => ?_⟩
  have hs : (p.mapLe hle).support = p.support := by simp [SimpleGraph.Walk.mapLe]
  apply List.count_eq_one_of_mem hcyc.support_nodup
  rw [hs]
  have := hall g
  rw [SimpleGraph.Walk.mem_support_iff] at this
  rcases this with rfl | h
  · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
  · exact h

namespace Plan
variable (P : Plan a b z E) (H : Base a b c z E)
include H

/-- The 2-factor of a plan. -/
def factor (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) : SimpleGraph G where
  Adj u v := ((u : G ⧸ E) ∈ P.Z ∧ (v = u * a ∨ v = u * b)) ∨
    ((u : G ⧸ E) ∉ P.Z ∧ (((v : G ⧸ E) ∈ P.Z ∧ v = u * a) ∨ ((v : G ⧸ E) ∉ P.Z ∧
      (v = u * c ∨ (P.Tog u ∧ v = u * a) ∨ (¬ P.Tog u ∧ v = u * b)))))
  symm := ⟨by
    have mc : ∀ u : G, ((u * c : G) : G ⧸ E) = u := fun u => H.mk_mul (by
      have := E.mul_mem H.bE H.rE
      rwa [← mul_assoc, H.bb, one_mul] at this) u
    have mb : ∀ u : G, ((u * b : G) : G ⧸ E) = u := fun u => H.mk_mul H.bE u
    rintro u v (⟨h, rfl | rfl⟩ | ⟨h, ⟨h1, rfl⟩ | ⟨h1, rfl | ⟨h2, rfl⟩ | ⟨h2, rfl⟩⟩⟩)
    · exact Or.inr ⟨P.ZZ u h, Or.inl ⟨h, (H.ra u).symm⟩⟩
    · exact Or.inl ⟨by rwa [mb], Or.inr (H.rb u).symm⟩
    · exact Or.inl ⟨h1, Or.inl (H.ra u).symm⟩
    · exact Or.inr ⟨h1, Or.inr ⟨h, Or.inl (H.rc u).symm⟩⟩
    · refine Or.inr ⟨h1, Or.inr ⟨h, Or.inr (Or.inl ⟨?_, (H.ra u).symm⟩)⟩⟩
      have := P.tog_v4 H (t := b) (by simp [V4]) (P.tog_ab H h2 h1)
      rwa [H.rb] at this
    · refine Or.inr ⟨h1, Or.inr ⟨h, Or.inr (Or.inr ⟨?_, (H.rb u).symm⟩)⟩⟩
      exact P.tog_v4' H (by simp [V4]) h2⟩
  loopless := ⟨fun u h => by
    have n1 : u ≠ u * a := fun h => ha (by simpa using h.symm)
    have n2 : u ≠ u * b := fun h => hb (by simpa using h.symm)
    have n3 : u ≠ u * c := fun h => hc (by simpa using h.symm)
    tauto⟩

include P in
/-- The 2-factor of a plan is a Hamilton cycle. -/
theorem ham [Fintype G] (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have mc : ∀ u : G, ((u * c : G) : G ⧸ E) = u := fun u => H.mk_mul (by
    have := E.mul_mem H.bE H.rE
    rwa [← mul_assoc, H.bb, one_mul] at this) u
  have mb : ∀ u : G, ((u * b : G) : G ⧸ E) = u := fun u => H.mk_mul H.bE u
  set F := P.factor H ha hb hc with hF
  have ncard : ∀ (u x y : G), x ≠ y → ({u * x, u * y} : Set G).ncard = 2 := fun u x y h =>
    Set.ncard_pair fun h' => h (mul_left_cancel h')
  have nb : ∀ u v : G, F.Adj u v ↔ ((u : G ⧸ E) ∈ P.Z ∧ (v = u * a ∨ v = u * b)) ∨
    ((u : G ⧸ E) ∉ P.Z ∧ ((P.Tog u ∧ (v = u * c ∨ v = u * a)) ∨
      (¬ P.Tog u ∧ (v = u * c ∨ v = u * b)))) := by
    intro u v
    constructor
    · rintro (h | ⟨h, ⟨h1, rfl⟩ | ⟨h1, h2 | h2 | h2⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, Or.inl ⟨Or.inr h1, Or.inr rfl⟩⟩
      · by_cases ht : P.Tog u
        · exact Or.inr ⟨h, Or.inl ⟨ht, Or.inl h2⟩⟩
        · exact Or.inr ⟨h, Or.inr ⟨ht, Or.inl h2⟩⟩
      · exact Or.inr ⟨h, Or.inl ⟨h2.1, Or.inr h2.2⟩⟩
      · exact Or.inr ⟨h, Or.inr ⟨h2.1, Or.inr h2.2⟩⟩
    · rintro (h | ⟨h, ⟨h1, rfl | rfl⟩ | ⟨h1, rfl | rfl⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h, Or.inr ⟨by rwa [mc], Or.inl rfl⟩⟩
      · by_cases hz : ((u * a : G) : G ⧸ E) ∈ P.Z
        · exact Or.inr ⟨h, Or.inl ⟨hz, rfl⟩⟩
        · exact Or.inr ⟨h, Or.inr ⟨hz, Or.inr (Or.inl ⟨h1, rfl⟩)⟩⟩
      · exact Or.inr ⟨h, Or.inr ⟨by rwa [mc], Or.inl rfl⟩⟩
      · exact Or.inr ⟨h, Or.inr ⟨by rwa [mb], Or.inr (Or.inr ⟨h1, rfl⟩)⟩⟩
  refine ham_of_factor F _ ?_ ?_ ?_
  · intro u v h
    have hne := h.ne
    refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, ?_⟩
    have : v = u * a ∨ v = u * b ∨ v = u * c := by have := (nb u v).1 h; tauto
    rcases this with h | h | h
    exacts [⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩, ⟨c, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases hz : (u : G ⧸ E) ∈ P.Z
    · have : F.neighborSet u = {u * a, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, nb, hz]
      rw [this, ncard u a b hab]
    by_cases hu : P.Tog u
    · have : F.neighborSet u = {u * c, u * a} := by
        ext v; simp [SimpleGraph.mem_neighborSet, nb, hz, hu]
      rw [this, ncard u c a hac.symm]
    · have : F.neighborSet u = {u * c, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, nb, hz, hu]
      rw [this, ncard u c b hbc.symm]
  · intro v
    have step : ∀ u w, F.Adj u w → F.Reachable 1 w = F.Reachable 1 u := by
      intro u w h
      exact propext ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
    obtain ⟨u, hu⟩ := P.const H (f := fun u => F.Reachable 1 u)
      ⟨fun x hx => step _ _ ((nb _ _).2 (by tauto)), fun x hx ht => step _ _ ((nb _ _).2 (by tauto)),
        fun x hx ht => step _ _ ((nb _ _).2 (by tauto)), fun x hx => step _ _ ((nb _ _).2 (by tauto)),
        fun x hx => step _ _ ((nb _ _).2 (by tauto))⟩ (orderOf_pos _)
    have h1 := hu 1
    have h2 := hu v
    rw [h2, ← h1]

end Plan

/-- The graph of the blocks. -/
def blocks (a : G) (E : Subgroup G) (aa : a * a = 1) (aE : a ∉ E) : SimpleGraph (G ⧸ E) where
  Adj u v := ∃ x : G, (x : G ⧸ E) = u ∧ ((x * a : G) : G ⧸ E) = v
  symm := ⟨by
    rintro u v ⟨x, h1, h2⟩
    exact ⟨x * a, h2, by rw [mul_assoc, aa, mul_one, h1]⟩⟩
  loopless := ⟨by
    rintro u ⟨x, h1, h2⟩
    rw [← h1, eq_comm, QuotientGroup.eq] at h2
    exact aE (by simpa using h2)⟩

section
variable (H : Base a b c z E)
include H

lemma blocks_trans (u v : G ⧸ E) :
    ∃ φ : blocks a E H.aa H.aE ≃g blocks a E H.aa H.aE, φ u = v := by
  induction u using QuotientGroup.induction_on with | _ x =>
  induction v using QuotientGroup.induction_on with | _ y =>
  have key : ∀ (g : G) (u v : G ⧸ E), (blocks a E H.aa H.aE).Adj u v →
      (blocks a E H.aa H.aE).Adj (g • u) (g • v) := by
    rintro g u v ⟨x, rfl, rfl⟩
    exact ⟨g * x, rfl, by rw [mul_assoc]; rfl⟩
  refine ⟨⟨MulAction.toPerm (y * x⁻¹), fun {u v} => ⟨fun h => ?_, key _ _ _⟩⟩, ?_⟩
  · have := key (y * x⁻¹)⁻¹ _ _ h
    simp only [MulAction.toPerm_apply] at this
    rwa [smul_smul, smul_smul, inv_mul_cancel, one_smul, one_smul] at this
  · change (((y * x⁻¹) * x : G) : G ⧸ E) = y
    simp

lemma blocks_conn (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) :
    (blocks a E H.aa H.aE).Connected := by
  have cE : c ∈ E := by
    have := E.mul_mem H.bE H.rE
    rwa [← mul_assoc, H.bb, one_mul] at this
  have key : ∀ y : G, ∀ x : G, (blocks a E H.aa H.aE).Reachable (x : G ⧸ E) ((x * y : G) : G ⧸ E) := by
    intro y
    have hy : y ∈ Subgroup.closure ({a, b, c} : Set G) := hg ▸ Subgroup.mem_top y
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      intro x
      rcases hy with rfl | rfl | rfl
      · exact SimpleGraph.Adj.reachable ⟨x, rfl, rfl⟩
      · rw [H.mk_mul H.bE]
      · rw [H.mk_mul cE]
    | one => intro x; rw [mul_one]
    | mul y w _ _ h1 h2 => intro x; rw [← mul_assoc]; exact (h1 x).trans (h2 _)
    | inv y _ h => intro x; have := h (x * y⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm
  refine (SimpleGraph.connected_iff _).2 ⟨fun u v => ?_, ⟨((1 : G) : G ⧸ E)⟩⟩
  induction u using QuotientGroup.induction_on with | _ x =>
  induction v using QuotientGroup.induction_on with | _ y =>
  have := key (x⁻¹ * y) x
  rwa [mul_inv_cancel_left] at this

/-- `v` has a neighbour in `Z`. -/
def Near (a : G) (E : Subgroup G) (Z : Finset (G ⧸ E)) (v : G ⧸ E) : Prop :=
  ∃ x : G, (x : G ⧸ E) = v ∧ ((x * a : G) : G ⧸ E) ∈ Z

/-- **From a matching to a Hamilton cycle.** `Z` is a set of exploded blocks. -/
theorem ham_of_matching [Fintype G] (Z : Finset (G ⧸ E))
    (hZZ : ∀ x : G, (x : G ⧸ E) ∈ Z → ((x * a : G) : G ⧸ E) ∉ Z)
    (hZ1 : ∀ x y : G, (x : G ⧸ E) = y → ((x * a : G) : G ⧸ E) ∈ Z → ((y * a : G) : G ⧸ E) ∈ Z →
      ∃ t, V4 b z t ∧ y = x * t)
    (M : G ⧸ E → G ⧸ E)
    (hM1 : ∀ v ∉ Z, Near a E Z v → M v = v)
    (hM2 : ∀ v ∉ Z, ¬ Near a E Z v → M v ∉ Z ∧ M (M v) = v ∧ (blocks a E H.aa H.aE).Adj v (M v))
    (r : G ⧸ E) (hr : r ∉ Z)
    (hc : ∀ U : Finset (G ⧸ E), r ∈ U → (∀ v ∈ U, v ∉ Z) → (∃ v, v ∉ Z ∧ v ∉ U) →
      ∃ u ∈ U, ∃ v, v ∉ Z ∧ v ∉ U ∧ (blocks a E H.aa H.aE).Adj v u)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc' : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨par, rk, t1, t2⟩ := exists_tree Z r hr M (fun v hv => by
    by_cases h : Near a E Z v
    · have := hM1 v hv h
      simp [this, hv]
    · exact ⟨(hM2 v hv h).1, (hM2 v hv h).2.1, fun _ => (hM2 v hv h).2.2⟩) hc
  have hrep : ∀ v, ∃ x : G, v ∉ Z → v ≠ r → (x : G ⧸ E) = v ∧ ((x * a : G) : G ⧸ E) = par v := by
    intro v
    by_cases h : v ∉ Z ∧ v ≠ r
    · obtain ⟨x, hx⟩ := (t2 v h.1 h.2).2.1
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose rep hrep using hrep
  have invol : ∀ v ∉ Z, M v ∉ Z ∧ M (M v) = v := fun v hv => by
    by_cases h : Near a E Z v
    · have := hM1 v hv h
      simp [this, hv]
    · exact ⟨(hM2 v hv h).1, (hM2 v hv h).2.1⟩
  let P : Plan a b z E :=
    { Z := {v | v ∈ Z}
      r := r
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      A := {v | v ≠ r ∧ par v = M v}
      hr := hr
      rep1 := fun v h1 h2 => (hrep v h1 h2).1
      rep2 := fun v h1 h2 => (hrep v h1 h2).2
      parZ := fun v h1 h2 => (t2 v h1 h2).1
      rkl := fun v h1 h2 => (t2 v h1 h2).2.2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      ZZ := hZZ
      spec := by
        intro v hv hA
        by_cases hn : Near a E Z v
        · obtain ⟨g, hg, hgZ⟩ := hn
          have mv := hM1 v hv ⟨g, hg, hgZ⟩
          refine ⟨g, hg, Or.inr hgZ, ?_, fun x hx hxZ => hZ1 g x (hg.trans hx.symm) hgZ hxZ⟩
          rintro u h1 h2 ⟨-, h3⟩ h4
          exfalso
          have e : M u = v := h3 ▸ h4
          have : u = v := by rw [← (invol u h1).2, e, mv]
          have l := (t2 u h1 h2).2.2.1
          rw [h4, this] at l
          omega
        · obtain ⟨m1, m2, m3⟩ := hM2 v hv hn
          have hu : M v ≠ r ∧ par (M v) = v := by
            by_cases hvr : v = r
            · subst hvr; exact ⟨m3.ne', t1 m3.ne'⟩
            · have p1 : par v ≠ M v := fun e => hA ⟨hvr, e⟩
              have p2 := ((t2 v hv hvr).2.2.2.resolve_left p1).resolve_right m3.ne'
              refine ⟨fun e => p1 ?_, p2⟩
              have e2 : M r = v := by rw [← e, m2]
              rw [e, ← e2]; exact t1 (by rw [e2]; exact hvr)
          refine ⟨rep (M v) * a * b, ?_, Or.inl ⟨M v, m1, hu.1, ⟨hu.1, by rw [hu.2, m2]⟩, hu.2, rfl⟩,
            ?_, fun x hx hxZ => absurd ⟨x, hx, hxZ⟩ hn⟩
          · rw [H.mk_mul H.bE, (hrep _ m1 hu.1).2, hu.2]
          · rintro u h1 h2 ⟨-, h3⟩ h4
            have e : u = M v := by rw [← (invol u h1).2, ← h3, h4]
            exact ⟨1, by simp [V4], by rw [e, mul_one]⟩
      wait := by
        rintro v hv ⟨h1, h2⟩
        have l := (t2 v hv h1).2.2.1
        refine ⟨h1, ?_, fun x hx hxZ => ?_⟩
        · rintro u k1 k2 k3 ⟨-, k4⟩
          have e : u = M v := by rw [← (invol u k1).2, ← k4, k3]
          have l' := (t2 u k1 k2).2.2.1
          rw [k3] at l'
          rw [h2, ← e] at l
          omega
        · rw [h2, hM1 v hv ⟨x, hx, hxZ⟩] at l
          omega }
  exact P.ham H ha hb hc' hab hac hbc

end
end PairLine
