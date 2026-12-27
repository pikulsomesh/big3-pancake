import OverlapDense.Count
import OverlapDense.Curve4
import ManyNeighbours.Main

/-! 4-chains in a group with `D ∩ aDa = 1` and without 3-chains: a Hamilton cycle with twin ears.
No condition on common neighbours. -/

namespace OverlapDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ManyNeighbours
open OddShort.Four (Dirty Bd clean_iff)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (hZ : Fintype.card Z ≤ 2)
  (K : Clu a b c D g i neg f e)
include H xb xc T B hZ K

/-- Lines through a point that are not usable (as in `ManyNeighbours.bagged`). -/
lemma near4 {p : G ⧸ D} (hp : p ∉ Xf a b c D g i neg e) :
    (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D) (Xf a b c D g i neg e)
      (bagOf a b c D g i neg f e) t).card ≤ 20 := by
  have G0 := geo H xb xc T
  have cX : (Xf a b c D g i neg e).card ≤ 16 := by
    rw [Xf, ← Set.ncard_eq_toFinset_card (X0 a b c D g i neg e)]; exact card_X0 H xb xc T B hZ
  set Y := (Xf a b c D g i neg e ∪ (Finset.univ.image (tp a b D e))).erase p with hY
  have hYc : Y.card ≤ 20 := by
    refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ((Finset.card_union_le _ _).trans ?_)
    have := (Finset.card_image_le (s := (Finset.univ : Finset (Z × Bool))) (f := tp a b D e))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at this
    omega
  have h1 : (Finset.univ.filter fun t => p ∈ trh a b D t ∧ ¬ Usable (trh a b D)
      (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) t) ⊆
      Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
    intro t ht
    obtain ⟨-, hpt, hu⟩ := Finset.mem_filter.1 ht
    have key : ∀ q ∈ trh a b D t, q ≠ p → (q ∈ Xf a b c D g i neg e ∨ q ∈ Set.range (tp a b D e)) →
        t ∈ Y.biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro q hq hqp h
      refine Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨hqp, Finset.mem_union.2 (h.imp id ?_)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hpt, hq⟩⟩
      rintro ⟨r, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    by_cases hx : ∃ q ∈ trh a b D t, q ∈ Xf a b c D g i neg e
    · obtain ⟨q, hq, h⟩ := hx
      exact key q hq (fun h' => hp (h' ▸ h)) (Or.inl h)
    push Not at hx
    have hxn := hx
    clear hx
    obtain ⟨q, hq, r, hr, hqr, hne⟩ : ∃ q ∈ trh a b D t, ∃ r ∈ trh a b D t,
        bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e r ∧ q ≠ r := by
      by_contra hcon
      push Not at hcon
      exact hu ⟨hxn, hcon⟩
    rcases bag_eq K (fun h => hxn q hq (mem_Xf.2 h)) (fun h => hxn r hr (mem_Xf.2 h)) hqr with
      ⟨h2, h3⟩ | h2
    · by_cases hqp : q = p
      · exact key r hr (fun h => hne (hqp.trans h.symm)) (Or.inr h3)
      · exact key q hq hqp (Or.inr h2)
    · -- an exploded hexagon contains a point of the curve
      exfalso
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
      refine sep H xb xc T B (e := x) (fun k j h0 hj h4 => ?_) hne (mem_trh.1 hq) (mem_trh.1 hr) h2
      refine hxn (g k : G ⧸ D) (mem_trh.2 ?_) (mem_Xf.2 (Or.inl (Or.inl ⟨k, rfl⟩)))
      change On a b D _ (hx a b x)
      rw [h4]; exact onP H xb xc B k j
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le.trans
    (Finset.sum_le_card_nsmul _ _ 1 fun q hq => ?_)).trans (by rw [smul_eq_mul]; omega))
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ht
  obtain ⟨-, a3, a4⟩ := Finset.mem_filter.1 ht'
  exact G0.two (Finset.mem_erase.1 hq).1.symm a1 a2 a3 a4

/-- **There is a leaf hexagon.** -/
lemma exists_leaf4 (hm : 1000000 ≤ orderOf (c * b))
    (h3 : 1000 * ∑ x, ((bp (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) x).card - 2) ≤
      514 * orderOf (c * b)) :
    ∃ y, Leaf4 a b c D g i neg e y ∧ Fit a b D (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) y := by
  set X := Xf a b c D g i neg e with hXdef
  set bag := bagOf a b c D g i neg f e with hbag
  have cX : X.card ≤ 16 := by
    rw [hXdef, Xf, ← Set.ncard_eq_toFinset_card (X0 a b c D g i neg e)]; exact card_X0 H xb xc T B hZ
  -- the points in bags of at least three points
  let L : Finset (G ⧸ D) := Finset.univ.filter fun p => p ∉ X ∧ 3 ≤ (bp X bag (bag p)).card
  have cL : L.card ≤ 3 * ∑ x, ((bp X bag x).card - 2) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := bag) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : 3 ≤ (bp X bag x).card
    · have : (L.filter fun p => bag p = x) ⊆ bp X bag x := fun p hp =>
        mem_bp.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1, (Finset.mem_filter.1 hp).2⟩
      have := Finset.card_le_card this
      omega
    · have : (L.filter fun p => bag p = x) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun p hp hx => h ?_
        rw [← hx]; exact (Finset.mem_filter.1 hp).2.2
      rw [this]; simp
  let R : Finset (G ⧸ D) := Finset.univ.image (tp a b D e)
  have cR : R.card ≤ 4 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    omega
  have cA : (X ∪ (R ∪ L)).card ≤ X.card + (R.card + L.card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  obtain ⟨t, ht⟩ := exists_line (geo H xb xc T) (deg_hx H xb xc) (hx a b (1 : G)) (X ∪ (R ∪ L))
    (by omega)
  obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective t
  change ∀ p ∈ trh a b D (hx a b y₀), _ at ht
  rw [trh_hx H] at ht
  have t₁ : tri a b D (y₀ * a) = tri a b D y₀ := tri_hx H (hx_a H _)
  have t₂ : tri a b D (y₀ * b * a) = tri a b D y₀ := tri_hx H (by rw [hx_a H, hx_b H])
  let kd : G ⧸ D → Prop := fun p => ∃ q, Bd a b c D g i p q
  obtain ⟨y, hy, htw⟩ : ∃ y, tri a b D y = tri a b D y₀ ∧
      (kd (y * a : G) ↔ kd (y * b * a : G)) := by
    by_cases k0 : kd (y₀ : G) <;> by_cases k1 : kd (y₀ * a : G) <;>
      by_cases k2 : kd (y₀ * b * a : G)
    all_goals first
      | exact ⟨y₀, rfl, iff_of_true k1 k2⟩
      | exact ⟨y₀, rfl, iff_of_false k1 k2⟩
      | exact ⟨y₀ * a, t₁, by rw [H.aa, H.aba, H.pb]; exact iff_of_true k0 k2⟩
      | exact ⟨y₀ * a, t₁, by rw [H.aa, H.aba, H.pb]; exact iff_of_false k0 k2⟩
      | exact ⟨y₀ * b * a, t₂, by
          rw [H.aa, H.pb, ← H.aba, H.aa, H.pb]; exact iff_of_true k0 k1⟩
      | exact ⟨y₀ * b * a, t₂, by
          rw [H.aa, H.pb, ← H.aba, H.aa, H.pb]; exact iff_of_false k0 k1⟩
  rw [← hy] at ht
  have o1 : ∀ p ∈ tri a b D y, p ∉ X := fun p hp h => ht p hp (Finset.mem_union_left _ h)
  have o1' : ∀ p ∈ tri a b D y, p ∉ X0 a b c D g i neg e := fun p hp h => o1 p hp (mem_Xf.2 h)
  have o2 : ∀ p ∈ tri a b D y, p ∉ Set.range (tp a b D e) := by
    rintro p hp ⟨q, rfl⟩
    exact ht _ hp (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ q))))
  have o3 : ∀ p ∈ tri a b D y, (bp X bag (bag p)).card ≤ 2 := by
    intro p hp
    by_contra h
    exact ht p hp (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, o1 p hp, by omega⟩)))
  -- the component of `p` lies in its bag
  have comp : ∀ p ∈ tri a b D y, ∀ q, (Bs a b c D g i) p q → q ∈ bp X bag (bag p) := by
    intro p hp q h
    have op : ¬ OnC a b c D g i neg p := fun h => o1' p hp (Or.inl h)
    have oq : ¬ OnC a b c D g i neg q := by
      rcases (bs_iff H xb xc T B).1 h with rfl | h | ⟨r, -, h⟩
      · exact op
      · exact Bnd.off H xb xc T B h.symm
      · exact Bnd.off H xb xc T B h.symm
    refine mem_bp.2 ⟨fun h1 => ?_, bag_same H xb xc T B oq op ((Bs a b c D g i).symm h)⟩
    rcases mem_Xf.1 h1 with h1 | ⟨s, h1, -⟩
    · exact oq h1
    · exact o1' p hp (Or.inr ⟨s, (Bs a b c D g i).trans h h1, fun h2 => o2 p hp ⟨s, h2.symm⟩⟩)
  have o4 : ∀ p ∈ tri a b D y, ∀ q r, (Bs a b c D g i) p q → (Bs a b c D g i) p r → p ≠ q →
      p ≠ r → r = q := by
    intro p hp q r h1 h2 n1 n2
    by_contra n3
    have : ({p, q, r} : Finset (G ⧸ D)) ⊆ bp X bag (bag p) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      exacts [comp _ hp _ ((Bs a b c D g i).refl _), comp _ hp _ h1, comp _ hp _ h2]
    have h3 := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨p, q, r, n1, n2, fun h => n3 h.symm, rfl⟩] at h3
    have := o3 p hp
    omega
  have bs1 : ∀ {p q}, Bd a b c D g i p q → (Bs a b c D g i) p q := fun h =>
    (bs_iff H xb xc T B).2 (Or.inr (Or.inl h))
  refine ⟨y, ⟨o1', o2, fun p hp => clean_iff.2 ⟨fun h => o1' p hp (Or.inl h), fun q hq =>
    ⟨Bnd.off H xb xc T B (Bnd.symm hq), fun r hr => ?_, fun r hr => ?_⟩⟩, htw⟩, o1,
    fun p hp q hq hpq => ?_⟩
  · exact o4 p hp q r (bs1 hq) (bs1 hr) (Bnd.ne H xb xc T B hq) (Bnd.ne H xb xc T B hr)
  · by_contra h
    exact Bnd.ne H xb xc T B hr
      (o4 p hp q r (bs1 hq) ((Bs a b c D g i).trans (bs1 hq) (bs1 hr)) (Bnd.ne H xb xc T B hq)
        (Ne.symm h)).symm
  · by_contra hne
    rcases bag_eq K (o1' p hp) (o1' q hq) hpq with h | h
    · exact o2 p hp h.1
    · refine sep H xb xc T B (e := y) (fun k j h0 hj h4 => ?_) hne ((mem_tri_hx H).1 hp)
        ((mem_tri_hx H).1 hq) h
      refine o1' (g k : G ⧸ D) ((mem_tri_hx H).2 ?_) (Or.inl (Or.inl ⟨k, rfl⟩))
      rw [h4]; exact onP H xb xc B k j

/-- **A tree with a leaf**, on an odd number of bags. -/
theorem tree4 (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 1000000000000000000 ≤ orderOf (c * b)) {k₀ k₁ : ZMod 4} (hkk : k₀ ≠ k₁)
    (hk : ∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁)
    (h2 : ∑ k, i k ≤ 2 * orderOf (c * b))
    (h3 : 1000 * (i k₀ + i k₁ + 4) ≤ 514 * orderOf (c * b))
    (hodd : Odd (Nat.card (BagT a b c D g i neg f e))) :
    ∃ y, ∃ _ : Leaf4 a b c D g i neg e y, ∃ A : Fit a b D (Xf a b c D g i neg e)
      (bagOf a b c D g i neg f e) y, ∃ S : Finset G,
      (∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ grow a b (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) y) ∧
      JoinsV a b (fun x : G => rbag (A.base H) (x : G ⧸ D)) S ∧
      2 * S.card + 1 ≤ Nat.card (Rest a b (bagOf a b c D g i neg f e) y) := by
  have BB := bagged H xb xc T B hZ K hF hD (by omega) hkk hk h2 h3
  have cX : (Xf a b c D g i neg e).card ≤ 16 := by
    rw [Xf, ← Set.ncard_eq_toFinset_card (X0 a b c D g i neg e)]; exact card_X0 H xb xc T B hZ
  obtain ⟨y, L, A⟩ := exists_leaf4 H xb xc T B hZ K (by omega) BB.c3
  refine ⟨y, L, A, ?_⟩
  have hv := fun (p : G ⧸ D) (hp : p ∉ grow a b (Xf a b c D g i neg e) (bagOf a b c D g i neg f e) y) =>
    rbag_val (A.base H) hp
  have four : ∀ x, {p | p ∉ Xf a b c D g i neg e ∧ bagOf a b c D g i neg f e p = x}.ncard ≤ 4 := by
    intro x
    rw [BagTree.ncard_setOf]
    exact (Finset.card_le_card fun p hp => mem_bp.2 (Finset.mem_filter.1 hp).2).trans (BB.H.w14 x).2
  have G0 := geo H xb xc T
  have G1 : Dense.GeoL (trh a b D) (orderOf (c * b)) := ⟨G0.card3, G0.deg, G0.two⟩
  have hP : 2 * orderOf (c * b) ≤ Fintype.card (G ⧸ D) := by
    have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rwa [BagTree.nbrs_card' H hF hD] at h1
  have BB' := bagged_del G0 G1 (by omega) (deg_hx H xb xc) hP (cut_hx H hF hD) BB cX
    (fun p hp => near4 H xb xc T B hZ K hp) (φ := Subtype.val) Subtype.val_injective hv
    Finset.subset_union_left (grow_card four) (by
      rintro ⟨w, h1, h2⟩
      obtain ⟨p, h3, h4⟩ : ∃ p, p ∉ Xf a b c D g i neg e ∧ bagOf a b c D g i neg f e p = w := by
        have := (BB.H.w14 w).1
        obtain ⟨p, hp⟩ := Finset.card_pos.1 this
        exact ⟨p, mem_bp.1 hp⟩
      subst h4
      have h4 := grow_not.2 ⟨h3, h1, h2⟩
      exact ⟨p, h4, Subtype.ext (hv p h4)⟩)
  have c1 : Nat.card (Rest a b (bagOf a b c D g i neg f e) y) + 2 =
      Nat.card (BagT a b c D g i neg f e) := A.card_rest H
  have c2 : Odd (Nat.card (Rest a b (bagOf a b c D g i neg f e) y)) := by
    rw [← c1] at hodd
    exact (Nat.odd_add.1 hodd).2 (by decide)
  rw [Nat.card_eq_fintype_card] at c2
  obtain ⟨S, s1, s2⟩ := BB'.exists_forest hm c2
  exact joins_of_forest H s1 s2

end

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (T : Lin (On a b D))
include H I xa xb xc T

/-- **Twin ears** for a chain as in `ManyNeighbours.exists_good` (as `ManyNeighbours.one_cycle`). -/
theorem ears_of_good (B : Bas a b c D χ 4 g i neg)
    (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 1000000000000000000 ≤ orderOf (c * b)) (hn : ∃ k, neg k)
    (h2 : ∑ k, (i k + 1) ≤ 2 * orderOf (c * b)) {k₀ k₁ : ZMod 4} (hkk : k₀ ≠ k₁)
    (hk : ∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁)
    (h3 : 1000 * (i k₀ + i k₁ + 4) ≤ 514 * orderOf (c * b)) :
    ∃ col f, Ears a b c D col f := by
  have h2' : ∑ k, i k ≤ 2 * orderOf (c * b) :=
    (Finset.sum_le_sum fun k _ => Nat.le_succ _).trans h2
  obtain ⟨k', hk'⟩ := hn
  obtain ⟨k, hk3⟩ : ∃ k, i k + 3 ≤ orderOf (c * b) := by
    by_contra hcon
    push Not at hcon
    have a0 := hcon 0
    have a1 := hcon 1
    have a2 := hcon 2
    have a3 := hcon 3
    rw [sum4] at h2
    omega
  -- the hexagon at `U`
  set Y : Set (G ⧸ D) := ⋃ s : Bool, {q | (Bs a b c D g i)
    ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D) q} with hY
  have hYc : Y.ncard ≤ 6 := by
    have := ncard_iUnion_le' (n := 3) (s := fun s : Bool => {q | (Bs a b c D g i)
      ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D) q})
      fun s => three_points H xb xc T B _
    rwa [Fintype.card_bool] at this
  obtain ⟨j, j0, jm, hj⟩ := clu_U2 H xb xc T B (k := k') Y hYc (by omega)
  have cU := clu_unit_U2 H xb xc T B hk' j0 jm fun s => (hj s).1
  rcases Nat.even_or_odd (Nat.card (VT a b c D g i neg fun _ => ())) with hp | hp
  · have cB := clu_bool2 H xb xc T B hk3 hk' cU fun s s' h =>
      (hj s).2 (Set.mem_iUnion.2 ⟨s', h⟩)
    have e1 := card_VT cU
    have e2 := card_VT cB
    rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
    have e3 := card_bags cB
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e3
    obtain ⟨y, L, A, S, s1, s2, s3⟩ := tree4 H xb xc T B (by simp) cB hF hD hm hkk hk h2' h3 (by
      obtain ⟨n, hn⟩ := hp
      exact ⟨n - 2, by omega⟩)
    obtain ⟨col, h⟩ := ears4 H I xa xb xc T B cB L A (fun p hp => mem_Xf.2 hp) s1 s2 s3
      fun S t1 t2 t3 => done_bool H I xa xb xc T B cB t1 t2 t3
    exact ⟨col, y, h⟩
  · have e3 := card_bags cU
    rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e3
    obtain ⟨y, L, A, S, s1, s2, s3⟩ := tree4 H xb xc T B (by simp) cU hF hD hm hkk hk h2' h3 (by
      obtain ⟨n, hn⟩ := hp
      exact ⟨n - 1, by omega⟩)
    obtain ⟨col, h⟩ := ears4 H I xa xb xc T B cU L A (fun p hp => mem_Xf.2 hp) s1 s2 s3
      fun S t1 t2 t3 => done_unit H I xa xb xc T B cU t1 t2 t3
    exact ⟨col, y, h⟩

/-- **4-chains, many common neighbours.** -/
theorem ears_of_many (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 10 ^ 18 ≤ orderOf (c * b)) (hJ : ¬ Common a D 500000) : ∃ col f, Ears a b c D col f := by
  unfold Common at hJ
  push Not at hJ
  obtain ⟨p, q, hpq, hJ⟩ := hJ
  obtain ⟨g, i, neg, B, hn, h2, k₀, k₁, hkk, hk, h4⟩ :=
    exists_good H xa xb xc T (by omega) hpq hJ
  exact ears_of_good H I xa xb xc T B hF hD (by omega) hn h2 hkk hk h4

end

end OverlapDense
