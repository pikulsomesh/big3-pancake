import FaceAny.Count
import Order4.Forest
import HardCase.Cuts
import Tutte.Connectivity
import PathTheorem.CyclesA

/-! Merging any set of at most `d/2` points of a group, for `d ≥ 12` (`lovasz/FACE_ALL.md`,
Theorem A, and `lovasz/FACE_SMALL.md`, Theorem 2), and the 2-factor of a face that visits different
points. -/

namespace FaceAny

universe u

open Finset HardCase
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `q` is a neighbour of `p` -/
def Arc (a : G) (D : Subgroup G) (p q : G ⧸ D) : Prop :=
  ∃ g : G, (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) = q

section
variable [Fintype G] (H : Pts a b c D)
include H

omit [Fintype G] in
lemma arc_symm {p q : G ⧸ D} (h : Arc a D p q) : Arc a D q p := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨g * a, h2, by rw [H.aa]; exact h1⟩

omit [Fintype G] H in
lemma arc_smul (x : G) {p q : G ⧸ D} (h : Arc a D p q) : Arc a D (x • p) (x • q) := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨x * g, rfl, by rw [mul_assoc]; rfl⟩

omit H in
lemma arc_out (p : G ⧸ D) : (univ.filter fun q => Arc a D p q).card = (nbrs a D).ncard := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine card_bij (fun q _ => x • q) (fun q hq => ?_) (fun _ _ _ _ h => MulAction.injective x h) fun q hq => ?_
  · obtain ⟨y, hy, rfl⟩ := Set.mem_toFinset.1 hq
    exact mem_filter.2 ⟨mem_univ _, x * y, QuotientGroup.mk_mul_of_mem x hy, by rw [mul_assoc]; rfl⟩
  · obtain ⟨g, h1, rfl⟩ := (mem_filter.1 hq).2
    exact ⟨((x⁻¹ * g * a : G) : G ⧸ D), Set.mem_toFinset.2 ⟨x⁻¹ * g, QuotientGroup.eq.1 h1.symm, rfl⟩, by
      change ((x * (x⁻¹ * g * a) : G) : G ⧸ D) = _; congr 1; group⟩

/-- The graph of points is arc-transitive and connected. -/
lemma arcTr : Tutte.ArcTr G (Arc a D) (nbrs a D).ncard where
  inv g x y h := arc_smul g h
  tr x y x' y' h h' := by
    obtain ⟨g, rfl, rfl⟩ := h
    obtain ⟨g', rfl, rfl⟩ := h'
    refine ⟨g' * g⁻¹, ?_, ?_⟩
    · change ((g' * g⁻¹ * g : G) : G ⧸ D) = _; rw [inv_mul_cancel_right]
    · change ((g' * g⁻¹ * (g * a) : G) : G ⧸ D) = _
      congr 1; group
  out x := by convert arc_out x
  inn x := by
    rw [← arc_out (a := a) x]
    refine congrArg card (filter_congr fun y _ => ⟨arc_symm H, arc_symm H⟩)
  irr x h := by
    obtain ⟨g, h1, h2⟩ := h
    exact H.ne1 g (h1.trans h2.symm)
  conn N h1 h2 := by
    by_contra h
    obtain ⟨p, hp⟩ := h1
    refine h2 (eq_univ_of_forall fun q => H.all_of_closed (· ∈ N) (fun g hg => ?_) hp q)
    by_contra hn
    exact h ⟨_, Tutte.mem_bdry.2 ⟨hn, _, hg, g, rfl, rfl⟩⟩

/-- **Lemma B** of `FACE_SMALL.md`: fewer than `d` points do not separate the others. -/
lemma not_separated {A Z : Finset (G ⧸ D)} (hZ : Z.card < (nbrs a D).ncard) (hA : A.Nonempty)
    (hx : ∃ x, x ∉ A ∧ x ∉ Z) : ∃ g : G, (g : G ⧸ D) ∈ A ∧ ((g * a : G) : G ⧸ D) ∉ A ∧
      ((g * a : G) : G ⧸ D) ∉ Z := by
  by_contra hcon
  push Not at hcon
  have hb : Tutte.bdry (Arc a D) A ⊆ Z := fun q hq => by
    obtain ⟨h1, p, hp, g, rfl, rfl⟩ := Tutte.mem_bdry.1 hq
    exact hcon g hp h1
  obtain ⟨x, hxA, hxZ⟩ := hx
  have hfar : (Tutte.far (Arc a D) A).Nonempty := ⟨x, Tutte.mem_far.2 ⟨hxA, fun p hp h =>
    hxZ (hb (Tutte.mem_bdry.2 ⟨hxA, p, hp, h⟩))⟩⟩
  have := (arcTr H).connectivity A hA hfar
  have := card_le_card hb
  omega

/-- If `A` and its complement have at least `d/3` points, at least `(2d + 3)m/9` triples cross. This
is a little more than `HardCase.Pts.cut_ninth`. -/
lemma cut_more (hd : 3 ≤ (nbrs a D).ncard) (A : Finset (G ⧸ D))
    (hA : (nbrs a D).ncard ≤ 3 * A.card) (hA' : (nbrs a D).ncard ≤ 3 * Aᶜ.card) :
    (2 * (nbrs a D).ncard + 3) * (3 * Nat.card D) ≤ 9 * Pts.cr a b D A := by
  have hge := fun A => H.cr_ge (A := A)
  set d := (nbrs a D).ncard with hdd
  set m := 3 * Nat.card D with hm
  have key : ((2 * d + 3) * m + 8) / 9 ≤ Pts.cr a b D A := by
    refine H.cut_general (k := (d + 2) / 3) (t := ((2 * d + 3) * m + 8) / 9) (by omega) ?_ ?_ A
      (by omega) (by
        have h : (d + 2) / 3 ≤ Aᶜ.card := by omega
        convert h)
    · rw [← hm]
      have h2 := Nat.mul_le_mul_right m (by omega : 2 * d + 3 ≤ 9 * ((d + 2) / 3))
      have h3 : 9 * ((d + 2) / 3) * m = 9 * ((d + 2) / 3 * m) := by ring
      omega
    · intro A h1 h2 h3
      have h4 := hge A
      have h5 : d ≤ 3 * A.card := by omega
      have h6 : 3 * A.card + 2 ≤ 2 * d := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ A.card)
      rw [hn] at h4 h5 h6
      rw [Nat.add_sub_cancel_left] at h4
      have h8 : (2 * d + 3) * d ≤ 9 * ((1 + n) * (d - n)) := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show n ≤ d by omega)
        rw [he] at h5 h6 ⊢
        rw [Nat.add_sub_cancel_left]
        zify at h5 h6 ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]
      have h9 : (1 + n) * (d - n) * m ≤ Pts.cr a b D A * d := by
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show n ≤ d by omega)
        rw [he] at h4 ⊢
        rw [Nat.add_sub_cancel_left]
        nlinarith
      have h10 : (2 * d + 3) * m ≤ 9 * Pts.cr a b D A := by
        refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < d)
        calc (2 * d + 3) * m * d = (2 * d + 3) * d * m := by ring
          _ ≤ 9 * ((1 + n) * (d - n)) * m := Nat.mul_le_mul_right m h8
          _ = 9 * ((1 + n) * (d - n) * m) := by ring
          _ ≤ 9 * (Pts.cr a b D A * d) := Nat.mul_le_mul_left 9 h9
          _ = _ := by ring
      omega
  omega

/-- The triples of a group satisfy the conditions of the count. -/
lemma toSys {Z : Finset (G ⧸ D)} {s : G ⧸ D} (hs : s ∈ Z) (hd : 12 ≤ (nbrs a D).ncard)
    (h2 : 2 ≤ Z.card) (h4 : 4 ≤ Z.card ∨ 40 ≤ (nbrs a D).ncard) (hZ : 2 * Z.card ≤ (nbrs a D).ncard) :
    Sys (tri a b D) s ((nbrs a D).ncard / (2 * (3 * Nat.card D)) : ℚ) ((nbrs a D).ncard / 2 : ℚ) Z := by
  set d := (nbrs a D).ncard with hdd
  have hD : (0 : ℚ) < Nat.card D := by exact_mod_cast (Nat.card_pos : 0 < Nat.card D)
  have hdq : (12 : ℚ) ≤ d := by exact_mod_cast hd
  have hw : (0 : ℚ) < d / (2 * (3 * Nat.card D)) := by positivity
  exact
    { card3 := H.tri_card
      wpos := hw
      hn := by linarith
      int := ⟨d, by ring⟩
      deg := fun x => by
        have h1 : (univ.filter fun g => x ∈ tri a b D g).card = 3 * Nat.card D := by convert H.deg_eq x
        have : ((univ.filter fun g => x ∈ tri a b D g).card : ℚ) = 3 * Nat.card D := by exact_mod_cast h1
        convert congrArg (fun q : ℚ => (d / (2 * (3 * Nat.card D)) : ℚ) * q) this using 1
        field_simp
      cod := fun x y h => by
        have h1 : d * (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤ 2 * (3 * Nat.card D) := by
          have := H.codeg_le x y h
          unfold Pts.cod at this
          convert this
        have h2 : (d : ℚ) * (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤
            2 * (3 * Nat.card D) := by
          exact_mod_cast h1
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        exact h2
      cut := fun A h1 h2 => by
        have h1' : d ≤ 3 * A.card := by unfold Lg at h1; have : (d : ℚ) ≤ 3 * A.card := by linarith
                                        exact_mod_cast this
        have h2' : d ≤ 3 * Aᶜ.card := by unfold Lg at h2; have : (d : ℚ) ≤ 3 * Aᶜ.card := by linarith
                                         exact_mod_cast this
        have h3 := cut_more H (by omega) A h1' (by convert h2')
        have h4 : K (tri a b D) (d / (2 * (3 * Nat.card D)) : ℚ) A Aᶜ =
            (d / (2 * (3 * Nat.card D)) : ℚ) * Pts.cr a b D A := by
          have h7 : Pts.cr a b D A = (univ.filter fun g =>
              (∃ p ∈ tri a b D g, p ∈ A) ∧ ∃ p ∈ tri a b D g, p ∉ A).card := by
            unfold Pts.cr; congr
          rw [K, μ_card, h7]
          congr 3
          refine filter_congr fun t _ => ?_
          rw [np_pos, np_pos]; simp only [mem_compl]
        have h5 : ((2 * d + 3) * (3 * Nat.card D) : ℚ) ≤ 9 * Pts.cr a b D A := by exact_mod_cast h3
        have h6 := mul_le_mul_of_nonneg_left h5 hw.le
        rw [h4]
        calc (4 * (d / 2) ^ 2 + 3 * (d / 2) : ℚ) =
              d / (2 * (3 * Nat.card D)) * ((2 * d + 3) * (3 * Nat.card D)) := by field_simp; ring
          _ ≤ _ := h6
          _ = _ := by ring
      mem := hs
      two := h2
      four := h4.imp id fun h => by
        have : (40 : ℚ) ≤ d := by exact_mod_cast h
        linarith
      hl := by
        have : (2 * Z.card : ℚ) ≤ d := by exact_mod_cast hZ
        linarith
      conn := fun A hA hne hx => by
        obtain ⟨g, h1, h2, h3⟩ := not_separated H (by omega : Z.card < (nbrs a D).ncard) hne hx
        refine μ_pos hw (t := g) ?_
        rw [ite_eq_left ⟨np_pos.2 ⟨_, by simp [tri], h1⟩, np_pos.2 ⟨((g * a : G) : G ⧸ D), by simp [tri],
          mem_compl.2 fun h => (mem_union.1 h).elim h2 h3⟩⟩]
        exact Nat.one_pos }

/-- **Merging any set of points.** Let `d ≥ 12` be the number of neighbours of a point, and let `Z` be
any set of points with `4 ≤ |Z| ≤ d/2` whose size has the parity of the number of all points. Then
there is a forest of triples that joins all points to `Z`, when `Z` is merged. If `d ≥ 40`, also
`|Z| = 2` and `|Z| = 3` are allowed. -/
theorem forest_all {Z : Finset (G ⧸ D)} (hd : 12 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D) + Z.card))
    (h2 : 2 ≤ Z.card) (h4 : 4 ≤ Z.card ∨ 40 ≤ (nbrs a D).ncard) (hZ : 2 * Z.card ≤ (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  rcases Order4.forest_or_part' H hv hs with h | ⟨N, hN⟩
  · exact h
  · exact (no_normal (toSys H hs hd h2 h4 hZ) hN).elim

/-- **Theorem 2** of `lovasz/FACE_SMALL.md`. Let `d ≥ 40` be the number of neighbours of a point, let
the number of points be even, and let `Z` be any even set of points with `2 ≤ |Z| ≤ d/2`. Then there is
a forest of triples that joins all points to `Z`, when `Z` is merged. -/
theorem forest {Z : Finset (G ⧸ D)} (hd : 40 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D)))
    (hZe : Even Z.card) (h2 : 2 ≤ Z.card) (hZ : 2 * Z.card ≤ (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) :=
  forest_all H (by omega) (hv.add hZe) h2 (Or.inr hd) hZ

end

section
open PathTheorem TheoremD
open HardCase (Good)

/-- If no nontrivial power of `ac` lies in `D`, then `⟨a, c⟩ ∩ D = {1, c}`. -/
lemma inter_c (I : Invs a b c) (hc : c ∈ D) (h : ∀ r ∈ Subgroup.zpowers (a * c), r ∈ D → r = 1) :
    ∀ x ∈ Subgroup.closure {a, c}, x ∈ D → x = 1 ∨ x = c := by
  intro x hx hxD
  have I' : Invs b a c := ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  rcases ((dihedral I').2.2 x).1 hx with h' | h'
  · exact Or.inl (h x h' hxD)
  · right
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
    have h1 : x * c = (a * (a * x) * a) * (a * c) := by
      simp only [mul_assoc]
      rw [← mul_assoc a a, I.a2, one_mul, ← mul_assoc a a, I.a2, one_mul]
    have h2 : x * c ∈ Subgroup.zpowers (a * c) := by
      rw [h1]
      exact Subgroup.mul_mem _ ((dihedral I').2.1 _ h') (Subgroup.mem_zpowers _)
    have h3 := h _ h2 (D.mul_mem hxD hc)
    rw [eq_inv_of_mul_eq_one_left h3, inv_eq_of_mul_eq_one_left I.c2]

/-- Then `⟨a, c⟩` visits `|ac|` different points. -/
lemma card_visited [Fintype G] (I : Invs a b c) (hc : c ∈ D)
    (h : ∀ r ∈ Subgroup.zpowers (a * c), r ∈ D → r = 1) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) :
    Z.card = orderOf (a * c) := by
  have I' : Invs b a c := ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  rw [← Nat.card_zpowers, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (r : Subgroup.zpowers (a * c)) _ => ((r.1 : G) : G ⧸ D))
    (fun r _ => (hZ _).2 ⟨r.1, ((dihedral I').2.2 _).2 (Or.inl r.2), rfl⟩) (fun r _ r' _ h' => ?_)
    (fun p hp => ?_)
  · have h1 := h _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ r.2) r'.2) (QuotientGroup.eq.1 h')
    exact Subtype.ext (inv_mul_eq_one.1 h1)
  · obtain ⟨e, he, rfl⟩ := (hZ p).1 hp
    rcases ((dihedral I').2.2 e).1 he with h | h
    · exact ⟨⟨e, h⟩, Finset.mem_univ _, rfl⟩
    · have h1 : e * c = (a * (a * e) * a) * (a * c) := by
        simp only [mul_assoc]
        rw [← mul_assoc a a, I.a2, one_mul, ← mul_assoc a a, I.a2, one_mul]
      refine ⟨⟨e * c, ?_⟩, Finset.mem_univ _, QuotientGroup.mk_mul_of_mem e hc⟩
      rw [h1]
      exact Subgroup.mul_mem _ ((dihedral I').2.1 _ h) (Subgroup.mem_zpowers _)

/-- Switching the face `⟨a, c⟩` joins the cycles of its points into one, if they are different. -/
lemma gadget_good [Finite G] (I : Invs a b c) (hD : D = Subgroup.closure {b, c})
    (h : ∀ r ∈ Subgroup.zpowers (a * c), r ∈ D → r = 1) {Z : Set (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) :
    HardCase.Good a b c Z ∅ (gadget a c) := by
  have hb : b ∈ D := hD ▸ Subgroup.subset_closure (by simp)
  have hc : c ∈ D := hD ▸ Subgroup.subset_closure (by simp)
  obtain ⟨-, hrb, hcout⟩ := gadget_edges I
  refine gadget_good_of I hD hZ fun g hg => ?_
  set E := Subgroup.closure ({a, c} : Set G) with hE
  -- go around the cycle of `gD` the other way
  have hpos := orderOf_pos (b * c)
  have step : ∀ i : ℕ, i + 1 ≤ orderOf (b * c) →
      (fac a b c (gadget a c)).Reachable g (g * (b * c) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero, mul_one]
    | succ i ih =>
      intro hi
      have h1 := (ih (by omega)).trans (hrb _)
      have h2 : g * (b * c) ^ i * b ∉ E := by
        intro h'
        rw [mul_assoc, Subgroup.mul_mem_cancel_left _ hg] at h'
        have hbc : (b * c) ^ i * b ∈ D := D.mul_mem (D.pow_mem (D.mul_mem hb hc) i) hb
        rcases inter_c I hc h _ h' hbc with h | h
        · have h3 : (b * c) ^ i = b := by
            rw [eq_inv_of_mul_eq_one_left h, inv_eq_of_mul_eq_one_left I.b2]
          have h4 := Subgroup.pow_mem (Subgroup.zpowers (b * c)) (Subgroup.mem_zpowers _) i
          rw [h3] at h4
          exact (dihedral I).1 h4
        · have h3 : (b * c) ^ (i + 1) = 1 := by
            rw [pow_succ, ← mul_assoc, h, I.c2]
          have := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h3)
          omega
      have h3 := h1.trans (hcout _ h2)
      rwa [mul_assoc, mul_assoc, ← pow_succ] at h3
  have h1 := (step (orderOf (b * c) - 1) (by omega)).trans (hrb _)
  have h2 : (b * c) ^ (orderOf (b * c) - 1) * b = c := by
    have h3 : (b * c) ^ (orderOf (b * c) - 1) * (b * c) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [← mul_assoc] at h3
    rw [eq_inv_of_mul_eq_one_left h3, inv_eq_of_mul_eq_one_left I.c2]
  rwa [mul_assoc, h2] at h1

end

end FaceAny
