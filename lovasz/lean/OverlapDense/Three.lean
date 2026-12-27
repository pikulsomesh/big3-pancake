import OverlapDense.Del
import OverlapDense.Curve3
import Dense.TreeMain

/-! 3-chains in a group with `D ∩ aDa = 1`: a Hamilton cycle with twin ears, or a normal partition of
the bags that remain when the two bags of the leaf hexagon are deleted. The two ends are those of
`Dense.TreeEnd`. -/

namespace OverlapDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders Dense
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

/-- The points to avoid: the dirty points and the two bags of the leaf hexagon. -/
noncomputable abbrev X₁ [Fintype G] (H : Pts a b c D) {e : Sp a b c D g i neg l₀ σ → G}
    (K : Chx a b c D g i neg l₀ σ e) (z₀ : Sp a b c D g i neg l₀ σ) (f : G) : Finset (G ⧸ D) :=
  grow a b (Xd a b c D g i neg) (bag3 K H z₀) f

/-- The bags that remain. -/
noncomputable abbrev bag₁ [Fintype G] (H : Pts a b c D) {e : Sp a b c D g i neg l₀ σ → G}
    (K : Chx a b c D g i neg l₀ σ e) (z₀ : Sp a b c D g i neg l₀ σ) {f : G}
    (A : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f) : G ⧸ D → Rest a b (bag3 K H z₀) f :=
  rbag (A.base H)

/-- The usable hexagons. -/
abbrev U₁ [Fintype G] (H : Pts a b c D) {e : Sp a b c D g i neg l₀ σ → G}
    (K : Chx a b c D g i neg l₀ σ e) (z₀ : Sp a b c D g i neg l₀ σ) {f : G}
    (A : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f) : Type u :=
  {t : ManyNeighbours.Hx a b // Usable (trh a b D) (X₁ H K z₀ f) (bag₁ H K z₀ A) t}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
  (z₀ : Sp a b c D g i neg l₀ σ) {n : ℕ} {f : G}
  (Af : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f)
  (BB : BagL (fun t : U₁ H K z₀ Af => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ Af)
    (orderOf (c * b)) n (∑ k, i k))
  (N : Normal (bagsOf (fun t : U₁ H K z₀ Af => trh a b D t.1) (bag₁ H K z₀ Af)))
include H xb xc T B K BB N

omit xb xc T B BB N in
/-- Two remaining points in one bag. -/
lemma bag_of_bag₁ {p q : G ⧸ D} (hp : p ∉ X₁ H K z₀ f) (hq : q ∉ X₁ H K z₀ f) :
    bag₁ H K z₀ Af p = bag₁ H K z₀ Af q ↔ bag3 K H z₀ p = bag3 K H z₀ q := by
  rw [← rbag_val (Af.base H) hp, ← rbag_val (Af.base H) hq]; exact Subtype.ext_iff

/-- **The end for few common neighbours**: there is no normal partition. -/
theorem end_A {L : ℕ} (hL : ColCommon a D L) (hLn : L ≤ n) (hF : BagTree.Free a D)
    (hD : Nat.card D = 2 * orderOf (c * b)) (hexact : ExactSet a b D (orderOf (c * b))) :
    False := by
  have Γ := geoL H xb xc T
  obtain ⟨Z, z1, z2, z3, z4, z5, z6⟩ := Dense.almost Γ (deg_hx H xb xc) (ManyNeighbours.cut_hx H hF hD)
    BB N hLn (com_le H hL)
  obtain ⟨Z', e1, e2⟩ := hexact Z z2 z3 z4 z5
  have one : ∀ t, ((trh a b D t).filter fun p => p ∈ Z').card = 1 := by
    intro t
    by_contra h
    have : t ∈ badL a b D Z' := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [e1] at this; simp at this
  -- the points of the bands are not in `Z`
  have hband : ∀ {p q}, Bd a b c D g i p q → p ∉ Z := by
    intro p q h hp
    obtain ⟨h1', h2⟩ := z1 p hp
    obtain ⟨h1, k1, k2⟩ := grow_not.1 h1'
    rw [mem_Xd] at h1
    have h3 := clean_band h h1
    have h4 := bag3_of_cl K H z₀ h1 h3 (cl_band h h1)
    have hq : q ∉ X₁ H K z₀ f := grow_not.2 ⟨fun h => h3 (mem_Xd.1 h), h4 ▸ k1, h4 ▸ k2⟩
    have h5 : q = p := Finset.card_le_one.1 h2.le q
      (mem_bp.2 ⟨hq, (bag_of_bag₁ H K z₀ Af hq h1').2 h4.symm⟩) p (mem_bp.2 ⟨h1', rfl⟩)
    obtain ⟨k, j, s, -, -, e1, e2⟩ := h
    exact nb_ne' H _ s (by rw [← e1, ← e2, h5])
  -- the exploded hexagons at a point `P_k` off `Z'`
  have few : ∀ k, (g k : G ⧸ D) ∉ Z' → i k ≤ (Z' \ Z).card := by
    intro k hk
    have t := B.turn k
    have ex : ∀ j : Fin (i k), ∃ s,
        ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D) ∈ Z' \ Z := by
      intro j
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [one (hx a b (g k * (c * b) ^ (j.1 + 1)))]; omega)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      obtain ⟨s, rfl⟩ := on_nb H (mem_trh.1 h1) (by
        rw [p_pow H]; rintro rfl; exact hk h2)
      exact ⟨s, Finset.mem_sdiff.2 ⟨h2, hband ⟨k, j.1 + 1, s, by omega, j.2, rfl, rfl⟩⟩⟩
    choose s hs using ex
    have h1 := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Z' \ Z)
      (fun j : Fin (i k) => ((nb a b (g k * (c * b) ^ (j.1 + 1)) (s j) : G) : G ⧸ D))
      (fun j _ => Finset.mem_coe.2 (hs j)) fun j _ j' _ h => by
        simp only at h
        have hne : (g k : G ⧸ D) ≠ (nb a b (g k * (c * b) ^ (j.1 + 1)) (s j) : G) := fun h =>
          hk (h ▸ (Finset.mem_sdiff.1 (hs j)).1)
        have h2 := T hne (onP3 H xb xc B k _) (On.nb H _ _) (onP3 H xb xc B k (j'.1 + 1))
          (by rw [h]; exact On.nb H _ _)
        have := hx_num H xb xc (by have := j.2; omega) (by have := j'.2; omega) h2
        exact Fin.ext (by omega)
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  -- at most one point `P_k` is in `Z'`
  have uni : ∀ k l, k ≠ l → (g k : G ⧸ D) ∈ Z' → (g l : G ⧸ D) ∈ Z' → False := by
    intro k l hkl hk hl
    obtain ⟨n, h1, h2⟩ := join3 H xb xc B hkl
    have h3 := (Finset.card_le_one.1 (one (ShortChains.hk a b c g i n)).le) _
      (Finset.mem_filter.2 ⟨mem_trh.2 h1, hk⟩) _ (Finset.mem_filter.2 ⟨mem_trh.2 h2, hl⟩)
    exact pne3 H xb xc B hkl h3
  have hsum : ∑ k, i k = i 0 + i 1 + i 2 := Fin.sum_univ_three i
  rw [hsum] at z6
  have t0 := B.turn 0
  have t1 := B.turn 1
  have t2 := B.turn 2
  have hnm := BB.hnm
  have hm := BB.H.hm
  by_cases h0 : (g 0 : G ⧸ D) ∈ Z'
  · have f1 := few 1 fun h => uni 0 1 (by decide) h0 h
    have f2 := few 2 fun h => uni 0 2 (by decide) h0 h
    omega
  · have f0 := few 0 h0
    by_cases h1 : (g 1 : G ⧸ D) ∈ Z'
    · have f2 := few 2 fun h => uni 1 2 (by decide) h1 h
      omega
    · have f1 := few 1 h1
      omega

/-- **The end for a small mixed value**: with small turns at `P_0` and `P_1` some point has almost all its lines
in the bands of `P_2`. -/
theorem end_B {x : ℕ} (h0 : i 0 < x) (h1 : i 1 < x) (hx : x ≤ n)
    (cS : Fintype.card (Sp a b c D g i neg l₀ σ) ≤ n) :
    ∃ p q, Nb a D p q ∧
      96 * orderOf (c * b) ≤ 100 * {r | Nb a D p r ∧ Nb a D q r}.ncard := by
  obtain ⟨n1, n2, -, -, n5, -, n7⟩ := numbers BB N
  have hm := BB.H.hm
  have hnm := BB.hnm
  have hn1 := BB.n1
  have K0 := host_hF BB N
  set m := orderOf (c * b) with hmdef
  set A := hA N (X₁ H K z₀ f) m with hAdef
  set A₃ := A.filter fun p => Nb a D (g 2 : G ⧸ D) p with hA3
  let bnd : Finset (G ⧸ D) := Finset.univ.image fun t : (Bool × Fin x) × Bool =>
    ((nb a b (g (if t.1.1 then 0 else 1) * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D)
  have hbnd : bnd.card ≤ 4 * x := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  have cY := card_Yc H xb xc T B (e := e)
  -- all but few points of `A` are neighbours of `P_2`
  have hsub : A ⊆ (A₃ ∪ (A.filter fun p => wt' (X₁ H K z₀ f) (bag₁ H K z₀ Af)
      (bag₁ H K z₀ Af p) = 1)) ∪ (Yc e ∪ bnd) := by
    intro p hp
    obtain ⟨-, hpX, -⟩ := Finset.mem_filter.1 hp
    have hpc : ¬ Dirty a b c D g i neg p := fun h => (grow_not.1 hpX).1 (mem_Xd.2 h)
    by_cases h2 : wt' (X₁ H K z₀ f) (bag₁ H K z₀ Af) (bag₁ H K z₀ Af p) = 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, h2⟩))
    have hpm : p ∈ bp (X₁ H K z₀ f) (bag₁ H K z₀ Af) (bag₁ H K z₀ Af p) := mem_bp.2 ⟨hpX, rfl⟩
    have h3 : 1 < (bp (X₁ H K z₀ f) (bag₁ H K z₀ Af) (bag₁ H K z₀ Af p)).card := by
      have := Finset.card_pos.2 ⟨p, hpm⟩
      have h2' : (bp (X₁ H K z₀ f) (bag₁ H K z₀ Af) (bag₁ H K z₀ Af p)).card ≠ 1 := h2
      omega
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne h3 p
    obtain ⟨hqX, hqb⟩ := mem_bp.1 hq
    rcases bag3_eq K H hpc (fun h => (grow_not.1 hqX).1 (mem_Xd.2 h))
        ((bag_of_bag₁ H K z₀ Af hpX hqX).1 hqb.symm) with ⟨z, s, -, h4, -⟩ | h4
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, s, h4⟩))
    · obtain ⟨k, hk⟩ := (cl_eq h4).resolve_left hqp
      by_cases hk2 : k = 2
      · subst hk2
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hp, BK3.nbr H xb xc T B hk⟩))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ?_))
        obtain ⟨j, s, -, hj, e1, -⟩ := hk
        rcases (show k = 0 ∨ k = 1 by rcases z3b k with h | h | h; exacts [Or.inl h, Or.inr h, absurd h hk2]) with rfl | rfl
        · exact ⟨((true, ⟨j, by omega⟩), s), Finset.mem_univ _, e1.symm⟩
        · exact ⟨((false, ⟨j, by omega⟩), s), Finset.mem_univ _, e1.symm⟩
  have hAc : A.card ≤ A₃.card + 3020 * n := by
    have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le A₃ (A.filter fun p => wt' (X₁ H K z₀ f) (bag₁ H K z₀ Af)
      (bag₁ H K z₀ Af p) = 1)
    have h4 := Finset.card_union_le (Yc e) bnd
    omega
  -- the average
  have hsumF := ManyNeighbours.sum_dF K0
  obtain ⟨S, hS, hSd⟩ : ∃ S ∈ A₃, 99 * m ≤ 100 * ManyNeighbours.dF (hF N m) (hp N) S := by
    by_contra hcon
    push Not at hcon
    have h2 : 100 * ∑ v ∈ A, ManyNeighbours.dF (hF N m) (hp N) v + A₃.card * m ≤
        100 * (A.card * m) := by
      have h3 : ∑ v ∈ A, (100 * ManyNeighbours.dF (hF N m) (hp N) v +
          if v ∈ A₃ then m else 0) ≤ A.card * (100 * m) := by
        refine le_of_le_of_eq (Finset.sum_le_card_nsmul _ _ (100 * m) fun v _ => ?_)
          (smul_eq_mul _ _)
        have h4 := dF_le BB.Γ K0 v
        split_ifs with h
        · have := hcon v h; omega
        · omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.filter_subset _ _),
        Finset.sum_const, smul_eq_mul] at h3
      refine h3.trans (le_of_eq ?_)
      ring
    rw [hsumF] at h2
    have h5 : A₃.card * m ≤ 300000 * n * m := by
      have e1 : m * A.card = A.card * m := mul_comm _ _
      have e2 : 300000 * n * m = 100 * (3000 * n * m) := by ring
      omega
    have h6 := Nat.le_of_mul_le_mul_right h5 (by omega)
    omega
  obtain ⟨hSA, hSn⟩ := Finset.mem_filter.1 hS
  refine ⟨g 2, S, hSn, ?_⟩
  have h2 : (ManyNeighbours.nF (hF N m) (hp N) S).card ≤
      {r | Nb a D (g 2 : G ⧸ D) r ∧ Nb a D S r}.ncard + (A \ A₃).card := by
    rw [BagTree.ncard_setOf]
    refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
    have hrA := ManyNeighbours.nF_sub K0 S hr
    by_cases h3 : r ∈ A₃
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 h3).2, ?_⟩)
      obtain ⟨t, t1, t2, t3, t4⟩ := ManyNeighbours.mem_nF.1 hr
      exact nb_of_on H t4.symm (mem_trh.1 (K0.sub t t1 t2)) (mem_trh.1 (K0.sub t t1 t3))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hrA, h3⟩)
  rw [nF_card BB.Γ K0] at h2
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p =>
    Nb a D (g 2 : G ⧸ D) p) A)
  rw [← hA3] at h3
  omega

end

/-! ### The tree or a normal partition -/

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) {sg : ZMod 3 → Bool}
  (hE : ∀ k, neg k ↔ sg k = false) (hB : Best a b c (fun k => i k + 1) sg) (I : Invs a b c)
  [Fintype G]
include H hF xa xb xc T B hE hB I

/-- **Twin ears, or a normal partition of the remaining bags.** -/
theorem ears_or_normal (hl : neg l₀) (hx : (∀ k, sg k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) {n : ℕ} (hn : 20 * dn a b c D g i neg + 8 ≤ n)
    (hm : 10 ^ 30 * n ≤ orderOf (c * b)) :
    (∃ col f, Ears a b c D col f) ∨
    ∃ (σ : Prop) (e : Sp a b c D g i neg l₀ σ → G) (K : Chx a b c D g i neg l₀ σ e)
      (z₀ : Sp a b c D g i neg l₀ σ) (f : G)
      (A : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f),
      BagL (fun t : U₁ H K z₀ A => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ A)
        (orderOf (c * b)) n (∑ k, i k) ∧
      Nonempty (Normal (bagsOf (fun t : U₁ H K z₀ A => trh a b D t.1) (bag₁ H K z₀ A))) ∧
      Fintype.card (Sp a b c D g i neg l₀ σ) ≤ n := by
  have d1 := dn_pos H xb xc T B
  have main : ∀ σ : Prop, Odd (Nat.card (Vt a b c D g i neg l₀ σ)) →
      (∃ col f, Ears a b c D col f) ∨
      ∃ (e : Sp a b c D g i neg l₀ σ → G) (K : Chx a b c D g i neg l₀ σ e)
        (z₀ : Sp a b c D g i neg l₀ σ) (f : G)
        (A : Fit a b D (Xd a b c D g i neg) (bag3 K H z₀) f),
        BagL (fun t : U₁ H K z₀ A => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ A)
          (orderOf (c * b)) n (∑ k, i k) ∧
        Nonempty (Normal (bagsOf (fun t : U₁ H K z₀ A => trh a b D t.1) (bag₁ H K z₀ A))) ∧
        Fintype.card (Sp a b c D g i neg l₀ σ) ≤ n := by
    intro σ hodd
    have cS : Nat.card (Sp a b c D g i neg l₀ σ) ≤ dn a b c D g i neg + 1 :=
      card_sp' H hF xa xb xc T B hE hB I ⟨l₀, hl⟩
    rw [Nat.card_eq_fintype_card] at cS
    obtain ⟨e, K⟩ := exists_chx_clean (l₀ := l₀) (σ := σ) H hF xa xb xc T B hE hB I hl hx (by omega)
    have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
      rw [rep_not (not_inner H xb xc T B fun k => third3 H xb xc T B hl)]
      exact dirtyU H xb xc T B hl
    let z₀ : Sp a b c D g i neg l₀ σ := ⟨_, _, dU, rfl⟩
    have BB := bagL_curve H xb xc T B K z₀ hF hD cS (n := 20 * dn a b c D g i neg) le_rfl (by omega)
    have cY := card_Yc H xb xc T B (e := e)
    have cX : (Xd a b c D g i neg).card = dn a b c D g i neg := card_Xd
    -- the leaf hexagon
    obtain ⟨f, L, A⟩ := exists_leaf3 H xb xc T B K hF z₀ (Xd a b c D g i neg ∪ Yc e)
      (by have := Finset.card_union_le (Xd a b c D g i neg) (Yc e); omega)
      (fun p h => Finset.mem_union_left _ (mem_Xd.2 h))
      (fun p z s h => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, z, s, h⟩))
      (X₀ := Xd a b c D g i neg) Finset.subset_union_left
    have four : ∀ x, {p | p ∉ Xd a b c D g i neg ∧ bag3 K H z₀ p = x}.ncard ≤ 4 := fun x => by
      have := bag_four H xb xc T B K z₀ x
      rwa [bp, ← BagTree.ncard_setOf] at this
    have BB' : BagL (fun t : U₁ H K z₀ A => trh a b D t.1) (X₁ H K z₀ f) (bag₁ H K z₀ A)
        (orderOf (c * b)) n (∑ k, i k) := by
      refine bagL_del (geoL H xb xc T) (deg_hx H xb xc) ?_ (ManyNeighbours.cut_hx H hF hD) BB
        (by omega) (φ := Subtype.val) Subtype.val_injective (fun p hp => rbag_val _ hp)
        Finset.subset_union_left (grow_card four) ?_ (by omega) hm
      · have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
          rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
        rwa [BagTree.nbrs_card' H hF hD] at h1
      · rintro ⟨w, h1, h2⟩
        obtain ⟨p, hp⟩ := Finset.card_pos.1 (BB.H.w14 w).1
        obtain ⟨h3, rfl⟩ := mem_bp.1 hp
        have h4 : p ∉ X₁ H K z₀ f := grow_not.2 ⟨h3, h1, h2⟩
        exact ⟨p, h4, Subtype.ext (rbag_val _ h4)⟩
    have hodd' : Odd (Fintype.card (Rest a b (bag3 K H z₀) f)) := by
      rw [← Nat.card_eq_fintype_card]
      have h1 := card_bags3 K H
      have h2 := A.card_rest H
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - Nat.card (Sp a b c D g i neg l₀ σ) - 1, by omega⟩
    rcases forest_or_normal Graphic.graphicParity
      (bagsOf (fun t : U₁ H K z₀ A => trh a b D t.1) (bag₁ H K z₀ A)) BB'.H.card3 hodd' with
      ⟨S, s1, s2⟩ | h
    · left
      obtain ⟨S', t1, t2, t3⟩ := ManyNeighbours.joins_of_forest H s1 s2
      obtain ⟨col, h⟩ := ears3 H I xa xb xc T B K hl z₀ L A (fun p h => mem_Xd.2 h) t1 t2 t3
      exact ⟨col, f, h⟩
    · exact Or.inr ⟨e, K, z₀, f, A, BB', h, by omega⟩
  have h1 := SmallTurns.card_split H I xa xb xc T B hl
  rcases Nat.even_or_odd (Nat.card (Vt a b c D g i neg l₀ False)) with h | h
  · exact (main True (by rw [h1]; exact h.add_one)).imp id fun h => ⟨True, h⟩
  · exact (main False h).imp id fun h => ⟨False, h⟩

end

end OverlapDense
