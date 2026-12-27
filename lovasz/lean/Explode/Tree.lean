import Explode.Points

/-! The tree of hexagons away from the exploded point (`EXPLODE.md`). The vertices are the
points other than `P = D`, with the two points `xaD, xbaD` of each triple at `P` merged. -/

namespace Explode

universe u

open Finset HardCase
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- The points of the vertex of `p`. -/
noncomputable def cls (a b : G) (D : Subgroup G) (p : G ⧸ D) : Finset (G ⧸ D) :=
  univ.filter fun q => q = p ∨ Pr a b D p q

/-- The vertices: the points other than `D`, with pairs merged. -/
@[ext] structure VV (a b : G) (D : Subgroup G) : Type u where
  /-- the points of the vertex -/
  pts : Finset (G ⧸ D)
  ex : ∃ p, p ≠ ((1 : G) : G ⧸ D) ∧ pts = cls a b D p

noncomputable instance : Fintype (VV a b D) :=
  @Fintype.ofFinite _ (Finite.of_injective VV.pts fun _ _ h => VV.ext h)

/-- The hexagons (flags) that do not meet `D`. -/
@[ext] structure TT (a b : G) (D : Subgroup G) : Type u where
  /-- the flag -/
  fl : G
  out : ((1 : G) : G ⧸ D) ∉ tri a b D fl

noncomputable instance : Fintype (TT a b D) :=
  @Fintype.ofFinite _ (Finite.of_injective TT.fl fun _ _ h => TT.ext h)

/-- The vertices of a hexagon. -/
noncomputable def tv (t : TT a b D) : Finset (VV a b D) :=
  univ.filter fun A => ∃ p ∈ tri a b D t.1, p ∈ A.1

/-- the number of points of a vertex -/
def ww (A : VV a b D) : ℕ := A.1.card

lemma mem_cls {p q : G ⧸ D} : q ∈ cls a b D p ↔ q = p ∨ Pr a b D p q := by simp [cls]

lemma mem_cls_self (p : G ⧸ D) : p ∈ cls a b D p := mem_cls.2 (Or.inl rfl)

lemma cardT (P : G → Prop) (i : DecidablePred fun t : TT a b D => P t.1)
    (j : DecidablePred fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ P g) :
    (@filter _ _ i univ).card =
    (@filter _ _ j univ).card :=
  card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨mem_univ _, t.2, (mem_filter.1 ht).2⟩)
    (fun _ _ _ _ h => TT.ext h)
    fun g hg => ⟨⟨g, (mem_filter.1 hg).2.1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩, rfl⟩

lemma cr_def (B : Finset (G ⧸ D)) : cr a b D B =
    (univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card := by
  unfold cr; congr!

section
variable (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H hK

local notation "un" => FaceSmall.unit a D

lemma cls_eq {p q : G ⧸ D} (h : q ∈ cls a b D p) : cls a b D q = cls a b D p := by
  rcases mem_cls.1 h with rfl | h
  · rfl
  ext r
  rw [mem_cls, mem_cls]
  constructor
  · rintro (rfl | h')
    · exact Or.inr h
    · exact Or.inl (h'.unique H hK (h.symm H))
  · rintro (rfl | h')
    · exact Or.inr (h.symm H)
    · exact Or.inl (h'.unique H hK h)

lemma mem_V {A : VV a b D} {q : G ⧸ D} (h : q ∈ A.1) : q ≠ (1 : G) ∧ A.1 = cls a b D q := by
  obtain ⟨A, p, hp, rfl⟩ := A
  refine ⟨?_, (cls_eq H hK h).symm⟩
  rcases mem_cls.1 h with rfl | h
  · exact hp
  · exact ((h.symm H).ne H).2

lemma V_eq {A B : VV a b D} {q : G ⧸ D} (h : q ∈ A.1) (h' : q ∈ B.1) : A = B :=
  VV.ext ((mem_V H hK h).2.trans (mem_V H hK h').2.symm)

lemma V_nonempty (A : VV a b D) : ∃ p, p ∈ A.1 := by
  obtain ⟨A, p, hp, rfl⟩ := A
  exact ⟨p, mem_cls_self p⟩

/-- A vertex is one point that is not a neighbour of `D`, or a pair of neighbours. -/
lemma V_cases (A : VV a b D) : (ww A = 1 ∧ ∀ p ∈ A.1, ¬ ∃ q, Pr a b D p q) ∨
    (ww A = 2 ∧ ∀ p ∈ A.1, ∃ q, Pr a b D p q) := by
  obtain ⟨p, hp⟩ := V_nonempty H hK A
  have hA := (mem_V H hK hp).2
  unfold ww
  by_cases h : ∃ q, Pr a b D p q
  · obtain ⟨q, hq⟩ := h
    have h1 : A.1 = {p, q} := by
      rw [hA]; ext r
      rw [mem_cls, mem_insert, mem_singleton]
      exact or_congr_right ⟨fun h => h.unique H hK hq, fun h => h ▸ hq⟩
    refine Or.inr ⟨by rw [h1, card_pair (hq.ne H).1], fun r hr => ?_⟩
    rw [h1, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    exacts [⟨_, hq⟩, ⟨_, hq.symm H⟩]
  · have h1 : A.1 = {p} := by
      rw [hA]; ext r
      rw [mem_cls, mem_singleton]
      exact ⟨fun h' => h'.resolve_right fun h' => h ⟨r, h'⟩, Or.inl⟩
    refine Or.inl ⟨by rw [h1, card_singleton], fun r hr => ?_⟩
    rw [h1, mem_singleton] at hr
    rwa [hr]

lemma Pr.mem_V {A : VV a b D} {p q : G ⧸ D} (h : Pr a b D p q) (hp : p ∈ A.1) : q ∈ A.1 := by
  rw [(Explode.mem_V H hK hp).2, mem_cls]; exact Or.inr h

/-- An outer triple has at most one point on a vertex. -/
lemma V_inj {A : VV a b D} {g : G} (hg : ((1 : G) : G ⧸ D) ∉ tri a b D g) {p q : G ⧸ D}
    (hp : p ∈ tri a b D g) (hq : q ∈ tri a b D g) (hpA : p ∈ A.1) (hqA : q ∈ A.1) : p = q := by
  rw [(mem_V H hK hpA).2, mem_cls] at hqA
  rcases hqA with h | h
  · exact h.symm
  · exact absurd (h.one_mem H hK hp hq) hg

/-- the vertex of a point -/
noncomputable def vt {p : G ⧸ D} (hp : p ≠ ((1 : G) : G ⧸ D)) : VV a b D := ⟨cls a b D p, p, hp, rfl⟩

omit H hK in
lemma mem_vt {p : G ⧸ D} (hp : p ≠ ((1 : G) : G ⧸ D)) : p ∈ (vt (a := a) (b := b) hp).1 :=
  mem_cls_self p

/-- Points of a triple in a union of vertices, and vertices of the triple. -/
lemma card_tv (t : TT a b D) (A : Finset (VV a b D)) :
    ((tri a b D t.1).filter fun p => p ∈ A.biUnion VV.pts).card =
      ((tv t).filter fun x => x ∈ A).card := by
  have hne : ∀ p ∈ tri a b D t.1, p ≠ ((1 : G) : G ⧸ D) := fun p hp h => t.2 (h ▸ hp)
  refine card_bij (fun p hp => vt (hne p (mem_filter.1 hp).1)) (fun p hp => ?_)
    (fun p hp q hq h => ?_) fun x hx => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨B, hB, hpB⟩ := mem_biUnion.1 h2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, p, h1, mem_vt _⟩, ?_⟩
    rwa [V_eq H hK (mem_vt _) hpB]
  · exact V_inj H hK t.2 (mem_filter.1 hp).1 (mem_filter.1 hq).1 (mem_vt _)
      (by have h' : (vt (hne q (mem_filter.1 hq).1)).1 = _ := congrArg VV.pts h.symm
          rw [← h']; exact mem_vt _)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨-, p, hp, hpx⟩ := mem_filter.1 h1
    exact ⟨p, mem_filter.2 ⟨hp, mem_biUnion.2 ⟨x, h2, hpx⟩⟩, V_eq H hK (mem_vt _) hpx⟩

lemma union_univ : (univ : Finset (VV a b D)).biUnion VV.pts = univ.erase ((1 : G) : G ⧸ D) := by
  ext p
  rw [mem_biUnion, mem_erase]
  exact ⟨fun ⟨A, _, h⟩ => ⟨(mem_V H hK h).1, mem_univ _⟩, fun h => ⟨vt h.1, mem_univ _, mem_vt _⟩⟩

lemma tv_card (t : TT a b D) : (tv t).card = 3 := by
  have h1 := card_tv H hK t univ
  have h2 : (tv t).filter (fun x => x ∈ univ) = tv t := filter_true_of_mem fun _ _ => mem_univ _
  have h3 : (tri a b D t.1).filter (fun p => p ∈ (univ : Finset (VV a b D)).biUnion VV.pts) =
      tri a b D t.1 := filter_true_of_mem fun p hp => by
    rw [union_univ H hK]
    refine mem_erase.2 ⟨fun h => t.2 ?_, mem_univ _⟩
    rw [← h]; exact hp
  rw [h2, h3, H.tri_card] at h1
  exact h1.symm

lemma card_union_V (A : Finset (VV a b D)) : (A.biUnion VV.pts).card = ∑ x ∈ A, ww x :=
  card_biUnion fun _ _ _ _ h => disjoint_left.2 fun _ h1 h2 => h (V_eq H hK h1 h2)

include hd in
/-- The outer triples at a point. -/
lemma deg_out {q : G ⧸ D} (hq : q ≠ ((1 : G) : G ⧸ D)) :
    (univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card +
      (if ∃ r, Pr a b D q r then un else 0) = n * un := by
  have h1 := H.deg_eq q
  rw [← card_filter_add_card_filter_not (fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g), filter_filter,
    filter_filter, deg_un H hd] at h1
  have h2 : (univ.filter fun g => q ∈ tri a b D g ∧ ((1 : G) : G ⧸ D) ∈ tri a b D g).card =
      if ∃ r, Pr a b D q r then un else 0 := by
    rw [← cod_def]
    split_ifs with h
    · obtain ⟨r, hr⟩ := h
      obtain ⟨g, hg⟩ := hr.exTri H
      exact cod_tri H hq (g := g) (by simp [hg]) (by simp [hg])
    · refine cod_zero fun g hg h1 => h ?_
      obtain ⟨e, he, he', -⟩ := flag2 H h1 hg hq.symm
      have heD : e ∈ D := by have := QuotientGroup.eq.1 he.symm; simpa using this
      exact ⟨_, e, heD, he'.symm, rfl⟩
  have h3 : (univ.filter fun g => q ∈ tri a b D g ∧ ¬ ((1 : G) : G ⧸ D) ∈ tri a b D g).card =
      (univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card := by
    congr 1; ext g; simp [and_comm]
  have h4 : (univ.filter fun g => q ∈ tri a b D g ∧ ((1 : G) : G ⧸ D) ∈ tri a b D g).card +
      (univ.filter fun g => q ∈ tri a b D g ∧ ¬ ((1 : G) : G ⧸ D) ∈ tri a b D g).card = n * un := by
    rw [← h1]; congr!
  rw [← h2, ← h3]; omega

include hd in
lemma sum_two : 2 * (univ.filter fun A : VV a b D => ww A = 2).card = 2 * n := by
  have h1 : ((univ.filter fun A : VV a b D => ww A = 2).biUnion VV.pts).card = 2 * n := by
    rw [← hd, Set.ncard_eq_toFinset_card']
    congr 1; ext p
    rw [mem_biUnion, Set.mem_toFinset]
    constructor
    · rintro ⟨A, hA, hp⟩
      have hA := (mem_filter.1 hA).2
      rcases V_cases H hK A with h | h
      · omega
      · obtain ⟨q, x, hx, h1, -⟩ := h.2 p hp
        exact ⟨x, hx, h1⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 : Pr a b D (x * a : G) (x * b * a : G) := ⟨x, hx, rfl, rfl⟩
      refine ⟨vt (h1.ne H).2, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_vt _⟩
      rcases V_cases H hK (vt (h1.ne H).2) with h | h
      · exact absurd ⟨_, h1⟩ (h.2 _ (mem_vt _))
      · exact h.1
  rw [card_union_V H hK, sum_congr rfl fun A hA => (mem_filter.1 hA).2, sum_const, smul_eq_mul] at h1
  omega

lemma sum_ww : ∑ A : VV a b D, ww A + 1 = Nat.card (G ⧸ D) := by
  rw [← card_union_V H hK, union_univ H hK, card_erase_of_mem (mem_univ _), card_univ,
    Nat.card_eq_fintype_card]
  have : 0 < Fintype.card (G ⧸ D) := Fintype.card_pos
  omega

include hd in
/-- The number of vertices. -/
lemma card_V : Fintype.card (VV a b D) + n + 1 = Nat.card (G ⧸ D) := by
  rw [← sum_ww H hK]
  have h1 := sum_two H hK hd
  have h2 : Fintype.card (VV a b D) + (univ.filter fun A : VV a b D => ww A = 2).card =
      ∑ A : VV a b D, ww A := by
    rw [← card_univ, card_eq_sum_ones, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rcases V_cases H hK A with h | h <;> simp [h.1]
  omega

include hd in
/-- The cut bound. -/
lemma cr_large (hn : 21000 ≤ n) (B : Finset (G ⧸ D)) (h1 : n ≤ 100 * B.card)
    (h2 : n ≤ 100 * Bᶜ.card) : un * (101 * n) ≤ cr a b D B := by
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 100 * B.card → B.card ≤ n → un * (101 * n) ≤ cr a b D B := by
    intro B h1 h2
    have h3 := H.cr_ge B
    rw [hd, deg_un H hd] at h3
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * k * (n * un) ≤ (k + 1) * n * (n * un) := by
      gcongr; omega
    have h5 : (k + 1) * (n * un) * (2 * n) = 2 * ((k + 1) * n * (n * un)) := by ring
    have h6 : (k + 1) * n * (n * un) ≤ 2 * n * cr a b D B := by
      have : cr a b D B * (2 * n) = 2 * n * cr a b D B := by ring
      omega
    have h7 : n * ((k + 1) * (n * un)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * un) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : 210 * (n * un) ≤ (k + 1) * (n * un) := Nat.mul_le_mul_right _ (by omega)
    have h10 : un * (101 * n) = 101 * (n * un) := by ring
    omega
  by_cases h3 : B.card ≤ n
  · exact key B h1 h3
  by_cases h4 : Bᶜ.card ≤ n
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := H.cut_ninth (by omega) B (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  rw [hd, deg_un H hd] at h5
  have h6 : 909 * (n * un) ≤ 2 * (2 * n) * (n * un) := Nat.mul_le_mul_right _ (by omega)
  have h10 : un * (101 * n) = 101 * (n * un) := by ring
  omega

include hd in
/-- The conditions of the abstract theorem. -/
lemma toSysX (hn : 21000 ≤ n) : SysX (tv (a := a) (b := b) (D := D)) ww n un := by
  have hu : 0 < un := by
    have h1 := deg_un H hd
    have : 0 < Nat.card D := Nat.card_pos
    exact Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
  have hmem : ∀ (A : VV a b D) (t : TT a b D), A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  refine ⟨tv_card H hK, hu, by omega, fun A => (V_cases H hK A).imp (·.1) (·.1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- degrees
    intro A
    simp only [hmem]
    rw [cardT (P := fun g => ∃ p ∈ tri a b D g, p ∈ A.1) _ inferInstance]
    have h1 : (univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧
        ∃ p ∈ tri a b D g, p ∈ A.1).card = ∑ q ∈ A.1, (univ.filter fun g : G =>
          ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card := by
      rw [← card_biUnion]
      · congr 1; ext g
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h2, h, h1⟩, fun ⟨p, h2, h, h1⟩ => ⟨h, p, h1, h2⟩⟩
      · intro p hp q hq hpq
        refine disjoint_left.2 fun g h1 h2 => hpq ?_
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        exact V_inj H hK h3 h4 (mem_filter.1 h2).2.2 hp hq
    rw [h1]
    rcases V_cases H hK A with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : G =>
          ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card = n * un := fun q hq => by
        have := deg_out H hK hd (mem_V H hK hq).1
        rwa [ite_eq_right (h3 q hq), add_zero] at this
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]; ring
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : G =>
          ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card = n * un - un := fun q hq => by
        have := deg_out H hK hd (mem_V H hK hq).1
        rw [ite_eq_left (h3 q hq)] at this
        omega
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]
      have : 1 * un ≤ n * un := Nat.mul_le_mul_right _ (by omega)
      have h5 : un * (n * 2) = 2 * (n * un) := by ring
      rw [h5]; omega
  · -- two vertices
    intro A B hAB
    simp only [hmem]
    rw [cardT (P := fun g => (∃ p ∈ tri a b D g, p ∈ A.1) ∧ ∃ p ∈ tri a b D g, p ∈ B.1) _ inferInstance]
    calc _ ≤ ∑ p ∈ A.1, ∑ q ∈ B.1, cod a b D p q := by
          simp only [cod_def]
          refine le_trans (card_le_card (t := A.1.biUnion fun p => B.1.biUnion fun q =>
            univ.filter fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g) fun g hg => ?_)
            (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
          obtain ⟨-, -, ⟨p, hp, hpA⟩, q, hq, hqB⟩ := mem_filter.1 hg
          exact mem_biUnion.2 ⟨p, hpA, mem_biUnion.2 ⟨q, hqB, mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩⟩
      _ ≤ A.1.card * (B.1.card * un) := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun p hp => ?_
          rw [← smul_eq_mul (B.1.card)]
          refine sum_le_card_nsmul _ _ _ fun q hq => ?_
          rw [cod_def]
          exact FaceSmall.cod_le H p q fun h => hAB (V_eq H hK hp (h ▸ hq))
      _ = _ := by unfold ww; ring
  · have := sum_two H hK hd; omega
  · -- the total
    have h1 := sum_two H hK hd
    calc 2 * n = ∑ A ∈ univ.filter fun A : VV a b D => ww A = 2, ww A := by
          rw [sum_congr rfl fun A hA => (mem_filter.1 hA).2, sum_const, smul_eq_mul]; omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  · -- cuts
    intro A h1 h2
    rw [← card_union_V H hK] at h1 h2
    have h3 := cr_large H hK hd hn _ h1 (h2.trans (Nat.mul_le_mul_left _ (card_le_card fun p hp => by
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      rw [mem_compl, mem_biUnion]
      rintro ⟨y, hy, hpy⟩
      exact mem_compl.1 hx (V_eq H hK hpx hpy ▸ hy))))
    simp only [hmem]
    rw [cardT (P := fun g => (∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
      ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
    set F := univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧
      ((∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
      ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A)
    have h4 : cr a b D (A.biUnion VV.pts) ≤
        (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card + F.card := by
      rw [cr_def]
      refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
      obtain ⟨-, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 hg
      by_cases h : ((1 : G) : G ⧸ D) ∈ tri a b D g
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
        have hq1 : q ≠ ((1 : G) : G ⧸ D) := fun h' => h (h' ▸ hq)
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
          vt hq1, ⟨q, hq, mem_vt _⟩, fun h' => hqA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)
    have h5 : (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card = n * un := by
      rw [← deg_un H hd, ← H.deg_eq ((1 : G) : G ⧸ D)]; congr!
    rw [h5] at h4
    have h6 : un * (101 * n) = un * (100 * n) + n * un := by ring
    omega
  · -- two large sets
    intro A₁ A₂ hdis hw h1 h2 h3 h4
    have hbad : ∀ A : Finset (VV a b D), (bad a b (A.biUnion VV.pts)).card ≤
        (univ.filter fun t : TT a b D => ((tv t).filter fun x => x ∈ A).card = 1 ∨
          ((tv t).filter fun x => x ∈ A).card = 3).card := by
      intro A
      simp only [← card_tv H hK]
      rw [cardT (P := fun g => ((tri a b D g).filter fun p => p ∈ A.biUnion VV.pts).card = 1 ∨
        ((tri a b D g).filter fun p => p ∈ A.biUnion VV.pts).card = 3) _ inferInstance]
      refine card_le_card fun g hg => ?_
      have hg := (mem_filter.1 hg).2
      refine mem_filter.2 ⟨mem_univ _, fun h => ?_, hg⟩
      obtain ⟨e, he, ht⟩ := H.exists_flag h
      have heD : e ∈ D := by have := QuotientGroup.eq.1 he.symm; simpa using this
      have hpr : Pr a b D (e * a : G) (e * b * a : G) := ⟨e, heD, rfl, rfl⟩
      have h1 : ((1 : G) : G ⧸ D) ∉ A.biUnion VV.pts := fun h => by
        obtain ⟨x, -, hx⟩ := mem_biUnion.1 h
        exact (mem_V H hK hx).1 rfl
      have h2 : ((e * a : G) : G ⧸ D) ∈ A.biUnion VV.pts ↔
          ((e * b * a : G) : G ⧸ D) ∈ A.biUnion VV.pts := by
        simp only [mem_biUnion]
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, hpr.mem_V H hK h⟩,
          fun ⟨x, hx, h⟩ => ⟨x, hx, (hpr.symm H).mem_V H hK h⟩⟩
      have h3 : tri a b D g = {((1 : G) : G ⧸ D), ((e * a : G) : G ⧸ D), ((e * b * a : G) : G ⧸ D)} := by
        rw [← ht]; ext r; simp only [tri, he, mem_insert, mem_singleton]
      rw [h3, filter_insert, ite_eq_right h1, filter_insert, filter_singleton] at hg
      by_cases h4 : ((e * a : G) : G ⧸ D) ∈ A.biUnion VV.pts
      · rw [ite_eq_left h4, ite_eq_left (h2.1 h4), insert_eq, ← insert_eq, card_pair (hpr.ne H).1] at hg
        omega
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h2.2 h), card_empty] at hg
        omega
    refine no_two H hK hd (by omega) (A := fun i => (if i then A₁ else A₂).biUnion VV.pts)
      ?_ ?_ ?_ ?_ ?_
    · refine disjoint_left.2 fun p h1 h2 => ?_
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 h1
      obtain ⟨y, hy, hpy⟩ := mem_biUnion.1 h2
      obtain rfl := V_eq H hK hpx hpy
      exact disjoint_left.1 hdis hx hy
    · intro i p q hpq hp
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      exact mem_biUnion.2 ⟨x, hx, hpq.mem_V H hK hpx⟩
    · intro i p hp
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      have hx2 : ww x = 2 := hw x (by cases i <;> simp at hx <;> simp [hx])
      rcases V_cases H hK x with h | h
      · omega
      · exact h.2 p hpx
    · intro i
      beta_reduce
      rw [card_union_V H hK]
      cases i
      · simpa using h2
      · simpa using h1
    · intro i
      refine (hbad _).trans ?_
      cases i
      · exact h4
      · exact h3

include hd in
/-- **The tree**, for the points `D` and `D ∩ aDa` normalised by `b`. The neighbours of `D` are `2n`
points. If the number `v` of points and `n` are even and `n ≥ 21000`, then hexagons that do not meet
`D` form a tree on the `v - 1 - n` vertices. -/
theorem exists_treeX (hn : 21000 ≤ n) (hne : Even n) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest tv S ∧ 2 * S.card + 1 = Fintype.card (VV a b D) := by
  refine SysX.exists_forest (toSysX H hK hd hn) ?_
  have := card_V H hK hd
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - i - 1, by omega⟩

end

end Explode
