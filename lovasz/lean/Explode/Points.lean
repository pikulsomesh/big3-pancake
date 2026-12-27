import FaceSmall.Group
import Explode.Count

/-! The point `P = D`, the pairs `xaD, xbaD` of its neighbours, and the case of two large sets
(`EXPLODE.md`). `D ∩ aDa` is normalised by `b`; this holds if it has only rotations. -/

namespace Explode

universe u

open Finset HardCase
open HardCase.Pts (cod cr cod_smul smul_mk mem_tri_smul count_smul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `D ∩ aDa` is normalised by `b`. -/
def BNorm (a b : G) (D : Subgroup G) : Prop := ∀ x ∈ D, a * x * a ∈ D → a * (b * x * b) * a ∈ D

/-- `p, q` are the two other points of a triple at the point `D`. -/
def Pr (a b : G) (D : Subgroup G) (p q : G ⧸ D) : Prop :=
  ∃ x ∈ D, p = (x * a : G) ∧ q = (x * b * a : G)

section
variable (H : Pts a b c D) (hK : BNorm a b D)
include H

lemma Pr.symm {p q : G ⧸ D} (h : Pr a b D p q) : Pr a b D q p := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact ⟨x * b, D.mul_mem hx H.b_mem, rfl, by rw [H.bb]⟩

lemma mk_one {x : G} (hx : x ∈ D) : (x : G ⧸ D) = (1 : G) :=
  QuotientGroup.eq.2 (by simpa using hx)

lemma Pr.ne {p q : G ⧸ D} (h : Pr a b D p q) : p ≠ q ∧ p ≠ (1 : G) := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact ⟨H.ne3 x, by rw [← mk_one H hx]; exact (H.ne1 x).symm⟩

lemma Pr.exTri {p q : G ⧸ D} (h : Pr a b D p q) : ∃ g, tri a b D g = {((1 : G) : G ⧸ D), p, q} := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact ⟨x, by ext r; simp only [tri, mk_one H hx, mem_insert, mem_singleton]⟩

/-- A flag of a pair of points of a triple. -/
lemma flag2 {g : G} {p q : G ⧸ D} (hp : p ∈ tri a b D g) (hq : q ∈ tri a b D g) (h : p ≠ q) :
    ∃ e : G, (e : G ⧸ D) = p ∧ ((e * a : G) : G ⧸ D) = q ∧ tri a b D e = tri a b D g := by
  obtain ⟨e, rfl, ht⟩ := H.exists_flag hp
  rw [← ht] at hq
  simp only [tri, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact absurd rfl h
  · exact ⟨e, rfl, rfl, ht⟩
  · exact ⟨e * b, H.pb e, rfl, by rw [H.tri_b, ht]⟩

include hK

/-- Two points are on at most one triple. -/
lemma tri_unique {g g' : G} {p q : G ⧸ D} (h : p ≠ q) (hp : p ∈ tri a b D g) (hq : q ∈ tri a b D g)
    (hp' : p ∈ tri a b D g') (hq' : q ∈ tri a b D g') : tri a b D g = tri a b D g' := by
  obtain ⟨e, h1, h2, h3⟩ := flag2 H hp hq h
  obtain ⟨e', h1', h2', h3'⟩ := flag2 H hp' hq' h
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have k1 := QuotientGroup.eq.1 (h1.trans h1'.symm)
  have k2 := QuotientGroup.eq.1 (h2.trans h2'.symm)
  have k3 : a * (e⁻¹ * e') * a ∈ D := by
    rwa [show (e * a)⁻¹ * (e' * a) = a * (e⁻¹ * e') * a by rw [mul_inv_rev, ia]; group] at k2
  have k4 := hK _ k1 k3
  have k5 : ((e * b * a : G) : G ⧸ D) = (e' * b * a : G) := QuotientGroup.eq.2 (by
    rwa [show (e * b * a)⁻¹ * (e' * b * a) = a * (b * (e⁻¹ * e') * b) * a by
      rw [mul_inv_rev, mul_inv_rev, ia, ib]; group])
  rw [← h3, ← h3', tri, tri, h1, h1', h2, h2', k5]

lemma Pr.unique {p q q' : G ⧸ D} (h : Pr a b D p q) (h' : Pr a b D p q') : q = q' := by
  obtain ⟨g, hg⟩ := h.exTri H
  obtain ⟨g', hg'⟩ := h'.exTri H
  have := tri_unique H hK (g := g) (g' := g') (h.ne H).2 (by simp [hg]) (by simp [hg])
    (by simp [hg']) (by simp [hg'])
  rw [hg, hg'] at this
  have h1 : q ∈ ({((1 : G) : G ⧸ D), p, q'} : Finset (G ⧸ D)) := by rw [← this]; simp
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · exact absurd h1 ((h.symm H).ne H).2
  · exact absurd h1.symm (h.ne H).1
  · exact h1

/-- A triple with both points of a pair contains `P`. -/
lemma Pr.one_mem {p q : G ⧸ D} (h : Pr a b D p q) {g : G} (hp : p ∈ tri a b D g)
    (hq : q ∈ tri a b D g) : ((1 : G) : G ⧸ D) ∈ tri a b D g := by
  obtain ⟨g', hg'⟩ := h.exTri H
  rw [tri_unique H hK (g' := g') (h.ne H).1 hp hq (by simp [hg']) (by simp [hg']), hg']; simp

end

section
variable [Fintype G] (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H

omit H in
/-- The flags whose triples have one or three points in `A`. -/
noncomputable def bad (a b : G) (A : Finset (G ⧸ D)) : Finset G :=
  univ.filter fun g => ((tri a b D g).filter fun p => p ∈ A).card = 1 ∨
    ((tri a b D g).filter fun p => p ∈ A).card = 3

local notation "un" => FaceSmall.unit a D

lemma cod_tri {g : G} {p q : G ⧸ D} (h : p ≠ q) (hp : p ∈ tri a b D g) (hq : q ∈ tri a b D g) :
    cod a b D p q = un := by
  obtain ⟨e, rfl, rfl, -⟩ := flag2 H hp hq h
  exact FaceSmall.cod_eq H e

omit H in
lemma cod_def (p q : G ⧸ D) :
    cod a b D p q = (univ.filter fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g).card := by
  unfold cod; congr!

omit H in
lemma cod_zero {p q : G ⧸ D} (h : ∀ g, p ∈ tri a b D g → q ∉ tri a b D g) : cod a b D p q = 0 := by
  rw [cod_def, card_eq_zero, filter_eq_empty_iff]
  rintro g - ⟨h1, h2⟩; exact h g h1 h2

omit H in
lemma cod_sum (A B : Finset (G ⧸ D)) : ∑ p ∈ A, ∑ q ∈ B, cod a b D p q =
    ∑ g : G, ((tri a b D g).filter fun p => p ∈ A).card * ((tri a b D g).filter fun p => p ∈ B).card := by
  simp only [cod_def, card_filter]
  rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  refine sum_congr rfl fun g _ => ?_
  have e : ∀ A : Finset (G ⧸ D), (∑ p ∈ tri a b D g, if p ∈ A then 1 else 0) =
      ∑ p ∈ A, if p ∈ tri a b D g then 1 else 0 := fun A => by
    rw [← card_filter, ← card_filter]; congr 1; ext p; simp [and_comm]
  rw [e, e, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h1 : p ∈ tri a b D g <;> by_cases h2 : q ∈ tri a b D g <;> simp [h1, h2]

include hd in
lemma deg_un : 3 * Nat.card D = n * un := by
  have := FaceSmall.unit_mul (a := a) (D := D)
  rw [hd] at this
  have e : 2 * n * un = 2 * (n * un) := by ring
  omega

include hd hK in
/-- **Two large sets.** There are no two disjoint sets of neighbours of a point, closed under the
pairs, with about `n` points each, such that almost every triple has none or two of its points in
each. -/
lemma no_two (hn : 1000 ≤ n) {A : Bool → Finset (G ⧸ D)} (hdis : Disjoint (A true) (A false))
    (hs : ∀ i p q, Pr a b D p q → p ∈ A i → q ∈ A i) (hnb : ∀ i, ∀ p ∈ A i, ∃ q, Pr a b D p q)
    (hc : ∀ i, n ≤ (A i).card + 5) (hb : ∀ i, (bad a b (A i)).card ≤ 100 * un) : False := by
  have hu : 0 < un := by
    have h1 := deg_un H hd
    have : 0 < Nat.card D := Nat.card_pos
    exact Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
  -- the size
  have hA1 : (A true).card ≤ n + 5 := by
    have h1 : (A true ∪ A false).card ≤ 2 * n := by
      rw [← hd, Set.ncard_eq_toFinset_card']
      refine card_le_card fun p hp => ?_
      have : ∃ i, p ∈ A i := (mem_union.1 hp).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨i, hi⟩ := this
      obtain ⟨q, x, hx, rfl, -⟩ := hnb i p hi
      exact Set.mem_toFinset.2 ⟨x, hx, rfl⟩
    rw [card_union_of_disjoint hdis] at h1
    have := hc false
    omega
  -- a point of `A₁` on good triples only
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A true, ∀ g, x ∈ tri a b D g → g ∉ bad a b (A true) := by
    by_contra hcon
    push Not at hcon
    have h1 : (A true).card * un ≤ ∑ p ∈ A true, ((bad a b (A true)).filter fun g => p ∈ tri a b D g).card := by
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun p hp => ?_
      obtain ⟨g, hg, hgb⟩ := hcon p hp
      obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by rw [H.tri_card g]; omega : 1 < (tri a b D g).card) p
      rw [← cod_tri H hqp.symm hg hq, cod_def]
      refine card_le_card fun g' hg' => ?_
      obtain ⟨-, h2, h3⟩ := mem_filter.1 hg'
      refine mem_filter.2 ⟨?_, h2⟩
      unfold bad at hgb ⊢
      rw [mem_filter] at hgb ⊢
      rw [tri_unique H hK hqp.symm h2 h3 hg hq]
      exact ⟨mem_univ _, hgb.2⟩
    have h2 : ∑ p ∈ A true, ((bad a b (A true)).filter fun g => p ∈ tri a b D g).card ≤
        (bad a b (A true)).card * 3 := by
      simp only [card_filter]
      rw [sum_comm, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun g _ => ?_
      rw [← card_filter, ← H.tri_card g]
      exact card_le_card fun p hp => (mem_filter.1 hp).2
    have h3 : (A true).card * un ≤ 300 * un := by have := hb true; omega
    have h4 := Nat.le_of_mul_le_mul_right h3 hu
    have := hc true
    omega
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x
  -- the two sets at `x`
  let B : Bool → Finset (G ⧸ D) := fun i => univ.filter fun p => g₀⁻¹ • p ∈ A i
  have hB : ∀ i p, p ∈ B i ↔ g₀⁻¹ • p ∈ A i := fun i p => by simp [B]
  have hBc : ∀ i, (B i).card = (A i).card := fun i => by
    refine card_bij (fun p _ => g₀⁻¹ • p) (fun p hp => (hB i p).1 hp)
      (fun p _ q _ h => MulAction.injective _ h) fun p hp => ⟨g₀ • p, (hB i _).2 ?_, ?_⟩
    · rwa [inv_smul_smul]
    · rw [inv_smul_smul]
  have hBb : ∀ i, (bad a b (B i)).card ≤ 100 * un := fun i => by
    refine le_trans (le_of_eq ?_) (hb i)
    refine card_bij (fun g _ => g₀⁻¹ * g) (fun g hg => ?_) (fun _ _ _ _ h => mul_left_cancel h)
      fun g hg => ⟨g₀ * g, ?_, by simp⟩
    all_goals
      unfold bad at hg ⊢
      rw [mem_filter] at hg ⊢
      refine ⟨mem_univ _, ?_⟩
    · have : ((tri a b D (g₀⁻¹ * g)).filter fun p => p ∈ A i).card =
          ((tri a b D g).filter fun p => p ∈ B i).card := by
        refine (card_bij (fun p _ => g₀⁻¹ • p) (fun p hp => ?_)
          (fun p _ q _ h => MulAction.injective _ h) fun p hp => ⟨g₀ • p, ?_, inv_smul_smul _ _⟩).symm
        · obtain ⟨h1, h2⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨(mem_tri_smul _ _ _).2 h1, (hB i p).1 h2⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 hp
          refine mem_filter.2 ⟨(mem_tri_smul g₀⁻¹ _ _).1 (by rwa [inv_smul_smul]), (hB i _).2 ?_⟩
          rwa [inv_smul_smul]
      rw [this]; exact hg.2
    · have : ((tri a b D (g₀ * g)).filter fun p => p ∈ B i).card =
          ((tri a b D g).filter fun p => p ∈ A i).card := by
        refine (card_bij (fun p _ => g₀ • p) (fun p hp => ?_)
          (fun p _ q _ h => MulAction.injective _ h) fun p hp => ⟨g₀⁻¹ • p, ?_, smul_inv_smul _ _⟩).symm
        · obtain ⟨h1, h2⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨(mem_tri_smul _ _ _).2 h1, (hB i _).2 (by rwa [inv_smul_smul])⟩
        · obtain ⟨h1, h2⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨(mem_tri_smul g₀ _ _).1 (by rwa [smul_inv_smul]), (hB i _).1 h2⟩
      rw [this]; exact hg.2
  let U : Bool → Finset (G ⧸ D) := fun i => (B i).filter fun p => p ∈ A true
  have hU : ∀ i, n ≤ 2 * (U i).card + 5 := fun i => by
    have h1 : ((B i).filter fun p => p ∉ A true).card ≤ (U i).card := by
      refine card_le_card_of_forall_subsingleton (fun p q => Pr a b D (g₀⁻¹ • p) (g₀⁻¹ • q)) ?_ ?_
      · intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        have h1 := (hB i p).1 h1
        obtain ⟨q, hq⟩ := hnb i _ h1
        obtain ⟨g, hg⟩ := hq.exTri H
        have h3 : ∀ r, r ∈ tri a b D (g₀ * g) ↔ r = (g₀ : G) ∨ r = p ∨ r = g₀ • q := by
          intro r
          have h4 : r ∈ tri a b D (g₀ * g) ↔ g₀⁻¹ • r ∈ tri a b D g := by
            have := mem_tri_smul (a := a) (b := b) g₀ g (g₀⁻¹ • r)
            rwa [smul_inv_smul] at this
          rw [h4, hg]
          simp only [mem_insert, mem_singleton]
          rw [inv_smul_eq_iff, inv_smul_eq_iff, inv_smul_eq_iff, smul_inv_smul, smul_mk, mul_one]
        have h4 := hx (g₀ * g) ((h3 _).2 (Or.inl rfl))
        have h5 : g₀ • q ∈ A true := by
          by_contra h5
          apply h4
          unfold bad
          refine mem_filter.2 ⟨mem_univ _, Or.inl (card_eq_one.2 ⟨(g₀ : G), ?_⟩)⟩
          ext r
          rw [mem_filter, h3, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            exacts [rfl, absurd h h2, absurd h h5]
          · rintro rfl; exact ⟨Or.inl rfl, hxA⟩
        refine ⟨g₀ • q, mem_filter.2 ⟨(hB i _).2 ?_, h5⟩, ?_⟩
        · rw [inv_smul_smul]; exact hs i _ _ hq h1
        · rw [inv_smul_smul]; exact hq
      · intro q _ p hp p' hp'
        exact MulAction.injective g₀⁻¹ ((hp.2.symm H).unique H hK (hp'.2.symm H))
    have h2 := card_filter_add_card_filter_not (s := B i) (fun p => p ∈ A true)
    have h3 := hBc i
    have h4 := hc i
    change (U i).card + _ = _ at h2
    omega
  -- few triples meet both
  have hfew : ∑ p ∈ U true, ∑ q ∈ U false, cod a b D p q ≤ 1800 * un := by
    rw [cod_sum]
    calc _ ≤ ∑ g : G, if g ∈ bad a b (B true) ∪ bad a b (B false) then 9 else 0 := by
          refine sum_le_sum fun g _ => ?_
          have k1 : ∀ i, ((tri a b D g).filter fun p => p ∈ U i).card ≤
              ((tri a b D g).filter fun p => p ∈ B i).card := fun i =>
            card_le_card fun p hp => mem_filter.2
              ⟨(mem_filter.1 hp).1, (mem_filter.1 (mem_filter.1 hp).2).1⟩
          have k2 : ((tri a b D g).filter fun p => p ∈ B true).card +
              ((tri a b D g).filter fun p => p ∈ B false).card ≤ 3 := by
            rw [← H.tri_card g, ← card_union_of_disjoint]
            · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
            · exact disjoint_left.2 fun p hp hp' => disjoint_left.1 hdis
                ((hB _ p).1 (mem_filter.1 hp).2) ((hB _ p).1 (mem_filter.1 hp').2)
          have k3 := k1 true
          have k4 := k1 false
          split_ifs with h
          · exact (Nat.mul_le_mul (show _ ≤ 3 by omega) (show _ ≤ 3 by omega))
          · rw [mem_union, bad, bad, mem_filter, mem_filter] at h
            simp only [mem_univ, true_and] at h
            have : ((tri a b D g).filter fun p => p ∈ U true).card = 0 ∨
              ((tri a b D g).filter fun p => p ∈ U false).card = 0 := by omega
            rcases this with h | h <;> simp [h]
      _ = (bad a b (B true) ∪ bad a b (B false)).card * 9 := by
          rw [← sum_filter, sum_const, smul_eq_mul]
          congr 2; ext g; simp
      _ ≤ _ := by
          have := card_union_le (bad a b (B true)) (bad a b (B false))
          have := hBb true
          have := hBb false
          omega
  -- `A₁` is almost complete
  have h1 : (A true).card * (n * un) ≤ ∑ p ∈ A true, ∑ q ∈ (A true).erase p, cod a b D p q + 100 * un := by
    have e1 : ∑ p ∈ A true, ∑ q ∈ A true, cod a b D p q =
        ∑ p ∈ A true, ∑ q ∈ (A true).erase p, cod a b D p q + (A true).card * (n * un) := by
      rw [← deg_un H hd, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      have : cod a b D p p = 3 * Nat.card D := by
        rw [cod_def, ← H.deg_eq p]; congr 1; ext g; simp
      rw [← sum_erase_add _ _ hp, this]
    have e2 : 2 * ((A true).card * (n * un)) ≤ ∑ p ∈ A true, ∑ q ∈ A true, cod a b D p q +
        (bad a b (A true)).card := by
      rw [cod_sum, ← deg_un H hd, ← smul_eq_mul (A true).card, ← sum_const,
        ← sum_congr rfl fun p _ => H.deg_eq p, bad]
      simp only [card_filter _ (univ : Finset G)]
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      have e : (∑ p ∈ A true, if p ∈ tri a b D g then 1 else 0) =
          ((tri a b D g).filter fun p => p ∈ A true).card := by
        rw [← card_filter]; congr 1; ext p; simp [and_comm]
      refine le_trans (Nat.mul_le_mul_left 2 (le_of_eq (Eq.trans (by congr!) e))) ?_
      have : ((tri a b D g).filter fun p => p ∈ A true).card ≤ 3 := by
        rw [← H.tri_card g]; exact card_filter_le _ _
      interval_cases ((tri a b D g).filter fun p => p ∈ A true).card <;> simp
    have := hb true
    omega
  have h2 : ∑ p ∈ A true, ∑ q ∈ (A true).erase p, cod a b D p q + (U true).card * ((U false).card * un) ≤
      (A true).card * (((A true).card - 1) * un) + 1800 * un := by
    refine le_trans ?_ (Nat.add_le_add_left hfew _)
    have k1 : ∀ i, (A true).filter (fun p => p ∈ U i) = U i := fun i => by
      ext p; simp only [U, mem_filter]; tauto
    have k2 : ∀ p ∈ U true, ((A true).erase p).filter (fun q => q ∈ U false) = U false := fun p hp => by
      ext q
      simp only [U, mem_filter, mem_erase]
      refine ⟨fun h => h.2, fun h => ⟨⟨?_, h.2⟩, h⟩⟩
      rintro rfl
      exact disjoint_left.1 hdis ((hB _ q).1 (mem_filter.1 hp).1) ((hB _ q).1 h.1)
    have e : ∀ f : G ⧸ D → G ⧸ D → ℕ, ∑ p ∈ U true, ∑ q ∈ U false, f p q =
        ∑ p ∈ A true, ∑ q ∈ (A true).erase p, if p ∈ U true ∧ q ∈ U false then f p q else 0 := by
      intro f
      rw [← k1 true, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      rw [k1 true]
      split_ifs with h
      · simp only [h, true_and]
        rw [← sum_filter, k2 p h]
      · simp only [h, false_and, ite_false, sum_const_zero]
    have e1 : (U true).card * ((U false).card * un) = ∑ p ∈ U true, ∑ q ∈ U false, un := by simp
    have e2 : (A true).card * (((A true).card - 1) * un) = ∑ p ∈ A true, ∑ q ∈ (A true).erase p, un := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_const, card_erase_of_mem hp, smul_eq_mul]
    rw [e1, e2, e, e, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have := FaceSmall.cod_le H p q (ne_of_mem_erase hq).symm
    rw [← cod_def] at this
    split_ifs <;> omega
  have h3 : (A true).card * n + (U true).card * (U false).card ≤
      (A true).card * ((A true).card - 1) + 1900 := by
    refine Nat.le_of_mul_le_mul_right ?_ hu
    nlinarith
  have h4 := hU true
  have h5 := hU false
  have h6 : 495 * 495 ≤ 0 + (U true).card * (U false).card := by
    have : 495 ≤ (U true).card := by omega
    have : 495 ≤ (U false).card := by omega
    rw [zero_add]; exact Nat.mul_le_mul ‹_› ‹_›
  have h7 : (A true).card * ((A true).card - 1) ≤ (A true).card * (n + 4) := Nat.mul_le_mul_left _ (by omega)
  have h8 : (U true).card * (U false).card ≤ 4 * (A true).card + 1900 := by nlinarith
  have h9 : 495 * (U false).card ≤ (U true).card * (U false).card := Nat.mul_le_mul_right _ (by omega)
  omega

end

end Explode
