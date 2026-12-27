import FaceOverlap.Cycles
import FaceOverlap.Group
import FaceOverlap.Main

/-! Theorem 4 of `lovasz/FACE_OVERLAP.md` for a face of a group: the face leaves one or more cycles
on its points, and these cycles look alike. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem NormalLift
open HardCase.Pts (Kept card_kept)
open FaceAny (np μ K μ_card np_pos Arc μ_congr μ_sum μ_add μ_le)
open FaceSmall (unit unit_mul)
open TheoremD (Invs Valid fac)
open Face (KK Rep0)
open Face.Rep0 (cyc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {u : ℤ}

/-- `Z` is the set of points on the face `⟨a, c⟩`. -/
def IsFace (a c : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop :=
  ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p

/-- the number of flags of triples with exactly one point in `Z` -/
noncomputable def single [Fintype G] (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g => Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card

variable [Fintype G] {Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G))}
  (R : Rep0 a b c u) (hZ : IsFace a c (Subgroup.closure {b, c}) Z)
include R hZ

omit [Fintype G] R in
lemma out_a {g : G} (hg : (g : G ⧸ Subgroup.closure ({b, c} : Set G)) ∉ Z) : gadget a c g = a := by
  rw [gadget, ite_eq_right]
  exact fun h => hg ((hZ _).2 ⟨g, h, rfl⟩)

omit [Fintype G] in
/-- the cycles merge the points of the face, and nothing else -/
lemma merge_cyc : Merge Z (cyc a b c) where
  out g g' hg := by
    have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
    have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
    obtain ⟨hv, -, -⟩ := gadget_edges R.I
    constructor
    · intro h
      obtain ⟨w⟩ := pt_eq.1 h
      clear h
      induction w with
      | nil => rfl
      | cons hadj _ ih =>
        obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
        rw [out_a hZ hg] at h1
        have h2 : ∀ {g s : G}, s ∈ Subgroup.closure ({b, c} : Set G) →
            ((g * s : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = g := QuotientGroup.mk_mul_of_mem _
        rcases hs with rfl | rfl | rfl
        · exact absurd rfl h1
        · rw [h2 hb] at ih; exact ih hg
        · rw [h2 hc] at ih; exact ih hg
    · intro h
      have h1 : g⁻¹ * g' ∈ Subgroup.closure ({b, c} : Set G) := QuotientGroup.eq.1 h
      have key : ∀ x ∈ Subgroup.closure ({b, c} : Set G), cyc a b c (g * x) = cyc a b c g := by
        intro x hx
        induction hx using Subgroup.closure_induction_right with
        | one => rw [mul_one]
        | mul_right x hx y hy ih =>
          have hx' : ((g * x : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∉ Z := by
            rwa [QuotientGroup.mk_mul_of_mem _ hx]
          rw [← ih, ← mul_assoc]
          refine pt_step R.I hv ?_ ?_
          · rcases hy with rfl | rfl <;> simp
          · rw [out_a hZ hx']; rcases hy with rfl | rfl
            exacts [R.I.ab.symm, R.I.ac.symm]
        | mul_inv_cancel x hx y hy ih =>
          have hx' : ((g * x : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∉ Z := by
            rwa [QuotientGroup.mk_mul_of_mem _ hx]
          have hy2 : y⁻¹ = y := by
            rcases hy with rfl | rfl
            exacts [inv_eq_of_mul_eq_one_left R.I.b2, inv_eq_of_mul_eq_one_left R.I.c2]
          rw [← ih, ← mul_assoc, hy2]
          refine pt_step R.I hv ?_ ?_
          · rcases hy with rfl | rfl <;> simp
          · rw [out_a hZ hx']; rcases hy with rfl | rfl
            exacts [R.I.ab.symm, R.I.ac.symm]
      have := key _ h1
      rw [mul_inv_cancel_left] at this
      exact this.symm
  surj x := by obtain ⟨g, hg⟩ := x.exists_rep; exact ⟨g, hg⟩

lemma mem_new_cyc [Fintype (Pt a b c (gadget a c))] (x : Pt a b c (gadget a c)) :
    x ∈ new Z (cyc a b c) ↔ ∃ i : ℤ, x = cyc a b c ((a * c) ^ i) := by
  simp only [new, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := R.exists_arc ((hZ _).1 hg)
    exact ⟨i, R.cyc_arc hi⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (hZ _).2 ⟨_, R.t_mem i, rfl⟩, rfl⟩

section shift
variable (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
include hgen

omit [Fintype G] hZ in
lemma shift_pt {x : G} (hx : x ∈ KK a b c) (g : G) :
    ((x * g : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = g := by
  refine QuotientGroup.eq.2 ?_
  have h1 := (normal_K hgen R.I).conj_mem _ (Subgroup.inv_mem _ hx) g⁻¹
  obtain ⟨i, hi⟩ := h1.2
  refine R.mem_D.2 ⟨i, Or.inl ?_⟩
  rw [show (b * c) ^ i = g⁻¹ * x⁻¹ * g⁻¹⁻¹ from hi]
  group

omit [Fintype G] hZ hgen in
/-- multiplication by `x ∈ K` permutes the cycles -/
lemma shift_cyc {x : G} (hx : x ∈ KK a b c) {g h : G} (e : cyc a b c g = cyc a b c h) :
    cyc a b c (x * g) = cyc a b c (x * h) := by
  obtain ⟨hv, -, -⟩ := gadget_edges R.I
  have hxE : x ∈ Subgroup.closure ({a, c} : Set G) := by
    obtain ⟨i, rfl⟩ := hx.1; exact R.t_mem i
  obtain ⟨w⟩ := pt_eq.1 e
  clear e
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    rw [← ih, ← mul_assoc]
    refine (pt_step R.I hv hs ?_).symm
    rw [gadget, Subgroup.mul_mem_cancel_left _ hxE]; exact h1

omit [Fintype G] hZ in
lemma shift_kept {x : G} (hx : x ∈ KK a b c) {g : G} :
    Kept a b (Subgroup.closure ({b, c} : Set G)) Z (x * g) ↔ Kept a b (Subgroup.closure ({b, c} : Set G)) Z g := by
  unfold Kept tri
  rw [mul_assoc x g a, mul_assoc x g b, mul_assoc x _ a, shift_pt R hgen hx, shift_pt R hgen hx,
    shift_pt R hgen hx]

/-- the shift of an unblocked triple -/
noncomputable def shift {x : G} (hx : x ∈ KK a b c)
    (t : {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g}) :
    {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g} :=
  ⟨x * t.1, (shift_kept R hgen hx).2 t.2⟩

omit [Fintype G] hZ in
lemma shift_mem {x : G} (hx : x ∈ KK a b c)
    {t : {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g}} {h : G}
    (hh : cyc a b c h ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) t) :
    cyc a b c (x * h) ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) (shift R hgen hx t) := by
  simp only [trip, mem_insert, mem_singleton, shift] at hh ⊢
  rw [mul_assoc x _ a, mul_assoc x _ b, mul_assoc x _ a]
  exact hh.imp (shift_cyc R hx) (Or.imp (shift_cyc R hx) (shift_cyc R hx))

/-- **1.7: the cycles look alike.** -/
lemma alike [Fintype (Pt a b c (gadget a c))] {i k : Pt a b c (gadget a c)}
    (hi : i ∈ new Z (cyc a b c)) (hk : k ∈ new Z (cyc a b c)) :
    ∃ e : Equiv.Perm {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g}, ∀ t,
      (i ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) t ↔
        k ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) (e t)) ∧
      ∀ y ∉ new Z (cyc a b c), (y ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) t ↔
        y ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) (e t)) := by
  obtain ⟨p, rfl⟩ := (mem_new_cyc R hZ _).1 hi
  obtain ⟨q, rfl⟩ := (mem_new_cyc R hZ _).1 hk
  have M := merge_cyc R hZ
  have hx : (a * c) ^ (u * (q - p)) ∈ KK a b c := by
    refine ⟨⟨_, rfl⟩, ((orderOf (b * c) / Nat.card (KK a b c) : ℕ) : ℤ) * (q - p), ?_⟩
    change (b * c) ^ _ = _
    rw [zpow_mul, zpow_natCast, R.hu, ← zpow_mul]
  set x := (a * c) ^ (u * (q - p)) with hxd
  have hx' := Subgroup.inv_mem _ hx
  have e1 : cyc a b c (x * (a * c) ^ p) = cyc a b c ((a * c) ^ q) := by
    rw [← R.cyc_turn q (q - p), hxd, ← zpow_add]
    have := R.cyc_turn (u * (q - p) + p) 0
    congr 2; ring
  have e2 : cyc a b c (x⁻¹ * (a * c) ^ q) = cyc a b c ((a * c) ^ p) := by
    have := shift_cyc R hx' e1
    rwa [inv_mul_cancel_left, eq_comm] at this
  have fix : ∀ {x : G}, x ∈ KK a b c → ∀ h : G, cyc a b c h ∉ new Z (cyc a b c) →
      cyc a b c (x * h) = cyc a b c h := fun hx h hh => by
    rw [M.mem_new] at hh
    exact ((M.out h _ hh).2 (shift_pt R hgen hx h).symm).symm
  refine ⟨⟨shift R hgen hx, shift R hgen hx', fun t => Subtype.ext (inv_mul_cancel_left _ _),
    fun t => Subtype.ext (mul_inv_cancel_left _ _)⟩, fun t => ⟨⟨fun h => ?_, fun h => ?_⟩, fun y hy => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · rw [← e1]; exact shift_mem R hgen hx h
  · have := shift_mem R hgen hx' h
    rw [e2] at this
    convert this
    exact Subtype.ext (inv_mul_cancel_left _ _).symm
  · obtain ⟨h', rfl⟩ := M.surj y
    rw [← fix hx h' hy]; exact shift_mem R hgen hx h
  · obtain ⟨h', rfl⟩ := M.surj y
    have := shift_mem R hgen hx' h
    rw [fix hx' h' hy] at this
    convert this
    exact Subtype.ext (inv_mul_cancel_left _ _).symm

end shift

end FaceOverlap
