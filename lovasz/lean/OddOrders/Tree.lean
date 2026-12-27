import OddOrders.Points

/-! The tree of usable hexagons (`ODD_ORDERS.md`): the conditions of the abstract theorem
hold for the vertices of the 2-factor of a curve. -/

namespace OddOrders

open HardCase PathTheorem CoreLoop Finset
open HardCase.Pts (cod cr)
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type} {f : G ⧸ D → Z}
  {rz : Z → G ⧸ D} {l : Finset Z}

/-- The usable hexagons, by their elements. -/
abbrev TU (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    {Z : Type} (f : G ⧸ D → Z) (rz : Z → G ⧸ D) : Type u := {e : G // Us a b c D g i neg f rz e}

/-- The vertices of a usable hexagon. -/
noncomputable def tv (t : TU a b c D g i neg f rz) : Finset (Ver a b c D g i neg Z) :=
  (tri a b D t.1).image (lab f)

lemma cardU [Fintype G] [Fintype (TU a b c D g i neg f rz)] (P : G → Prop)
    [DecidablePred fun t : TU a b c D g i neg f rz => P t.1]
    [DecidablePred fun e : G => Us a b c D g i neg f rz e ∧ P e] :
    (univ.filter fun t : TU a b c D g i neg f rz => P t.1).card =
      (univ.filter fun e : G => Us a b c D g i neg f rz e ∧ P e).card :=
  card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨mem_univ _, t.2, (mem_filter.1 ht).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    fun g hg => ⟨⟨g, (mem_filter.1 hg).2.1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩, rfl⟩

section
variable [Fintype G] [Fintype (TU a b c D g i neg f rz)] [Fintype (Ver a b c D g i neg Z)]
  (H : Pts a b c D) (hG : NoShort a b D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (C : Curve a b c D χ L g i neg)
  (R : Reps a b c D g i neg f rz l)
include H C R

lemma mem_tv {t : TU a b c D g i neg f rz} {x : Ver a b c D g i neg Z} :
    x ∈ tv t ↔ ∃ p ∈ pts rz x, p ∈ tri a b D t.1 := by
  rw [tv, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p, pts_lab H C t.2 hp, hp⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, h, lab_pts H C R hp⟩

include hG I xa xb xc in
lemma tv_card (t : TU a b c D g i neg f rz) : (tv t).card = 3 := by
  rw [tv, card_image_of_injOn, H.tri_card]
  exact fun p hp q hq h => lab_inj H C xa xb xc hG I t.2 hp hq h

include hG I xa xb xc in
/-- The degree of a vertex is the sum over its points. -/
lemma tv_deg (x : Ver a b c D g i neg Z) :
    (univ.filter fun t : TU a b c D g i neg f rz => x ∈ tv t).card =
      ∑ p ∈ pts rz x, (univ.filter fun e => Us a b c D g i neg f rz e ∧ p ∈ tri a b D e).card := by
  have h1 : (univ.filter fun t : TU a b c D g i neg f rz => x ∈ tv t) =
      univ.filter fun t : TU a b c D g i neg f rz => ∃ p ∈ pts rz x, p ∈ tri a b D t.1 :=
    filter_congr fun t _ => mem_tv H C R
  rw [h1, cardU (fun e => ∃ p ∈ pts rz x, p ∈ tri a b D e), ← card_biUnion]
  · congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h1, h, h2⟩, fun ⟨p, h1, h, h2⟩ => ⟨h, p, h1, h2⟩⟩
  · intro p hp q hq hpq
    refine disjoint_left.2 fun e h1 h2 => hpq ?_
    obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
    exact lab_inj H C xa xb xc hG I h3 h4 (mem_filter.1 h2).2.2
      ((lab_pts H C R hp).trans (lab_pts H C R hq).symm)

/-- A set of vertices has at least as many points as vertices. -/
lemma card_pts (A : Finset (Ver a b c D g i neg Z)) : A.card ≤ (A.biUnion (pts rz)).card := by
  refine (card_le_card (t := (A.biUnion (pts rz)).image (lab f)) fun x hx => ?_).trans card_image_le
  have h : 0 < (pts rz x).card := by rcases pts_card H C (rz := rz) x with h | h <;> omega
  obtain ⟨p, hp⟩ := card_pos.1 h
  exact mem_image.2 ⟨p, mem_biUnion.2 ⟨x, hx, hp⟩, lab_pts H C R hp⟩

variable (hD : Nat.card D = 2 * orderOf (c * b))
include hG I xa xb xc hD

/-- (F3) for vertices. -/
lemma few_tv (hm : 5000 * L ≤ orderOf (c * b)) (x : Ver a b c D g i neg Z) :
    1000 * (univ.filter fun t : TU a b c D g i neg f rz =>
      x ∈ tv t ∧ ∃ y ∈ tv t, y ≠ x ∧ (pts rz y).card = 2).card ≤ orderOf (c * b) * 6 := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have hw : ∀ x : Ver a b c D g i neg Z, (pts rz x).card = 1 ∨ (pts rz x).card = 2 := fun x =>
    (pts_card H C x).imp (·.1) (·.1)
  have h1 : (univ.filter fun t : TU a b c D g i neg f rz =>
      x ∈ tv t ∧ ∃ y ∈ tv t, y ≠ x ∧ (pts rz y).card = 2).card ≤ ∑ p ∈ pts rz x, ∑ k : ZMod L, (fewS a b c D g i neg f rz p k).card := by
    refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    obtain ⟨-, h1, y, hy, hyx, hy2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨p, hp, h1⟩ := (mem_tv H C R).1 h1
    obtain ⟨q, hq, h2⟩ := (mem_tv H C R).1 hy
    obtain ⟨⟨k, j⟩, rfl⟩ : ∃ q, y = Sum.inr (Sum.inl q) := by
      rcases pts_card H C (rz := rz) y with h | h
      · omega
      · exact h.2
    have hs : ∃ s : Bool, (lab f p : Ver a b c D g i neg Z) ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
        ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D) ∈ tri a b D t.1 := by
      rw [lab_pts H C R hp]
      rw [pts, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      exacts [⟨false, hyx.symm, h2⟩, ⟨true, hyx.symm, h2⟩]
    have hf : t.1 ∈ fewS a b c D g i neg f rz p k := mem_fewS.2 ⟨t.2, h1, j, hs⟩
    exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨k, mem_univ _, hf⟩⟩)
  have h2 : ∀ p ∈ pts rz x, ∑ k : ZMod L, (fewS a b c D g i neg f rz p k).card ≤ L * 6 := by
    intro p _
    refine (sum_le_card_nsmul _ _ 6 fun k _ => few_one H C hG I.ac p k).trans ?_
    rw [card_univ, ZMod.card, smul_eq_mul]
  have h3 : ∑ p ∈ pts rz x, ∑ k : ZMod L, (fewS a b c D g i neg f rz p k).card ≤
      (pts rz x).card * (L * 6) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h2
  have h5 := h1.trans h3
  have h4 : (pts rz x).card * (L * 6) ≤ 2 * (L * 6) :=
    Nat.mul_le_mul_right _ (by rcases hw x with h | h <;> omega)
  omega

/-- The number of vertices. -/
lemma tot_tv (hm : 5000 * L ≤ orderOf (c * b)) :
    orderOf (c * b) ≤ 25 * Fintype.card (Ver a b c D g i neg Z) := by
  have hw : ∀ x : Ver a b c D g i neg Z, (pts rz x).card = 1 ∨ (pts rz x).card = 2 := fun x =>
    (pts_card H C x).imp (·.1) (·.1)
  have h1 : (nbrs a D).ncard ≤ Fintype.card (G ⧸ D) := by
    rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
  rw [nbrs_card H hD hG, ← card_univ] at h1
  have h2 : (univ : Finset (G ⧸ D)) ⊆ cur a b c D g i neg ∪
      (univ : Finset (Ver a b c D g i neg Z)).biUnion (pts rz) := by
    intro p _
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) p with h | ⟨q, s, h⟩ | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨Sum.inr (Sum.inl q), mem_univ _, ?_⟩)
      rw [h, pts, mem_insert, mem_singleton]
      cases s <;> simp
    · refine mem_union_right _ (mem_biUnion.2 ⟨Sum.inr (Sum.inr ⟨p, h⟩), mem_univ _, ?_⟩)
      rw [pts, mem_singleton]
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_cur H C
  have h6 : ((univ : Finset (Ver a b c D g i neg Z)).biUnion (pts rz)).card ≤
      Fintype.card (Ver a b c D g i neg Z) * 2 := by
    rw [← card_univ]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun x _ => by
      rcases hw x with h | h <;> omega)
  omega

/-- The cut bound for vertices. -/
lemma cut_tv (h5 : 5 ≤ L) (hm : 5000 * L ≤ orderOf (c * b)) (A : Finset (Ver a b c D g i neg Z))
    (h1 : orderOf (c * b) ≤ 50 * A.card) (h2 : orderOf (c * b) ≤ 100 * Aᶜ.card) :
    100 * (orderOf (c * b) * 6) ≤ (univ.filter fun t : TU a b c D g i neg f rz =>
      (∃ x ∈ tv t, x ∈ A) ∧ ∃ x ∈ tv t, x ∉ A).card := by
  set m := orderOf (c * b) with hmdef
  set B := A.biUnion (pts rz)
  have k1 : A.card ≤ B.card := card_pts H C R A
  have k2 : Aᶜ.card ≤ Bᶜ.card := by
    refine (card_pts H C R Aᶜ).trans (card_le_card fun p hp => ?_)
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    refine mem_compl.1 hx ?_
    rwa [← lab_pts H C R hpx, lab_pts H C R hpy]
  have h3 : m * (m * 6) ≤ 200 * cr a b D B := cr_big H hD hG B (by omega) (by omega)
  set F := univ.filter fun t : TU a b c D g i neg f rz => (∃ x ∈ tv t, x ∈ A) ∧ ∃ x ∈ tv t, x ∉ A
  have h4 : cr a b D B ≤ F.card + 2 * L * (m * 6) := by
    have h6 : (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ B) ∧ ∃ p ∈ tri a b D e, p ∉ B) ⊆
        F.image Subtype.val ∪ (cur a b c D g i neg).biUnion fun p =>
          univ.filter fun e => p ∈ tri a b D e := by
      intro e he
      obtain ⟨-, ⟨p, hp, hpB⟩, q, hq, hqB⟩ := mem_filter.1 he
      by_cases h : ∃ q ∈ tri a b D e, OnC a b c D g i neg q
      · obtain ⟨q, hq, h⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, h⟩,
          mem_filter.2 ⟨mem_univ _, hq⟩⟩)
      · push Not at h
        have hU : Us a b c D g i neg f rz e := us_off H C h
        refine mem_union_left _ (mem_image.2 ⟨⟨e, hU⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩)
        · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpB
          exact ⟨x, (mem_tv H C R).2 ⟨p, hpx, hp⟩, hx⟩
        · refine ⟨lab f q, mem_image_of_mem _ hq, fun h' => hqB ?_⟩
          exact mem_biUnion.2 ⟨_, h', pts_lab H C hU hq⟩
    rw [Explode.cr_def]
    refine (le_of_eq (by congr!)).trans ((card_le_card h6).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le ?_)))
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (m * 6) fun q _ => ?_).trans ?_)
    · exact (deg_six H hD q).le
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_cur H C)
  have h6 : (20000 + 400 * L) * (m * 6) ≤ m * (m * 6) := Nat.mul_le_mul_right _ (by omega)
  have h7 : (20000 + 400 * L) * (m * 6) = 200 * (100 * (m * 6)) + 200 * (2 * L * (m * 6)) := by ring
  omega

/-- **The conditions of the abstract theorem.** -/
theorem toSysO (h5 : 5 ≤ L) (hm : 5000 * L ≤ orderOf (c * b)) :
    SysO (tv (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f) (rz := rz))
      (fun x => (pts rz x).card) (l.image Sum.inl) (orderOf (c * b) * 6) (orderOf (c * b)) := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have hw : ∀ x : Ver a b c D g i neg Z, (pts rz x).card = 1 ∨ (pts rz x).card = 2 := fun x =>
    (pts_card H C x).imp (·.1) (·.1)
  have hdeg : ∀ p : G ⧸ D, (univ.filter fun e => Us a b c D g i neg f rz e ∧ p ∈ tri a b D e).card ≤
      orderOf (c * b) * 6 := fun p => by
    rw [← deg_six H hD p]
    exact card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  set m := orderOf (c * b) with hmdef
  refine ⟨tv_card H hG I xa xb xc C R, by omega, by omega, hw, fun x => ?_, fun x hx => ?_,
    card_image_le.trans R.one, fun x hx => ?_, fun x y hxy => ?_,
    few_tv H hG I xa xb xc C R hD hm, tot_tv H hG I xa xb xc C R hD hm,
    cut_tv H hG I xa xb xc C R hD h5 hm⟩
  · -- degrees
    rw [tv_deg H hG I xa xb xc C R, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => hdeg p
  · -- (F1)
    rw [tv_deg H hG I xa xb xc C R, mul_sum, show 19 * (m * 6 * (pts rz x).card) =
      (pts rz x).card * (19 * (m * 6)) by ring, ← smul_eq_mul (pts rz x).card]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    rcases x with z | q | ⟨p', hp'⟩
    · rw [pts, mem_singleton] at hp
      subst hp
      have := us_deg_U H C R xa xb xc hD fun hz => hx (mem_image_of_mem _ hz)
      omega
    · have hoff : ¬ OnC a b c D g i neg p := by
        rw [pts, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        exacts [pair_off H C (Nat.succ_pos _) q.2.2 false, pair_off H C (Nat.succ_pos _) q.2.2 true]
      have := us_deg H C (f := f) (rz := rz) hG hD hoff
      omega
    · rw [pts, mem_singleton] at hp
      subst hp
      have := us_deg H C (f := f) (rz := rz) hG hD hp'.1
      omega
  · -- the light vertex
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    obtain ⟨k, hk, hzk⟩ := R.light z hz
    have h1 := us_P H C R xa xb xc (z := z) hzk (j := i k + 2) (by omega) (by omega)
    refine card_pos.2 ⟨⟨_, h1⟩, mem_filter.2 ⟨mem_univ _, (mem_tv H C R).2 ⟨rz z, ?_, ?_⟩⟩⟩
    · rw [pts, mem_singleton]
    · rw [hzk]; exact (mem_tri_hx H).2 ⟨_, rfl, p_pow H _ _⟩
  · -- two vertices
    have h1 : (univ.filter fun t : TU a b c D g i neg f rz => x ∈ tv t ∧ y ∈ tv t).card ≤
        ∑ p ∈ pts rz x, ∑ q ∈ pts rz y,
          (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card := by
      refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
      refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨p, hp, h1⟩ := (mem_tv H C R).1 h1
      obtain ⟨q, hq, h2⟩ := (mem_tv H C R).1 h2
      exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩⟩)
    have h2 : ∑ p ∈ pts rz x, ∑ q ∈ pts rz y,
          (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 2 * (2 * 6) := by
      refine (sum_le_card_nsmul _ _ (2 * 6) fun p hp => ?_).trans
        (Nat.mul_le_mul_right _ (by rcases hw x with h | h <;> omega))
      refine (sum_le_card_nsmul _ _ 6 fun q hq => ?_).trans
        (Nat.mul_le_mul_right _ (by rcases hw y with h | h <;> omega))
      refine card_two H hG fun h => hxy ?_
      rw [← lab_pts H C R hp, ← lab_pts H C R hq, h]
    calc _ ≤ m * (2 * (2 * 6)) := Nat.mul_le_mul_left _ (h1.trans h2)
      _ = _ := by ring
/-- **Proposition 5**, as it is used: a set of untouched hexagons that joins all vertices. -/
theorem exists_treeO (h5 : 5 ≤ L) (hm : 5000 * L ≤ orderOf (c * b))
    (hodd : Odd (Nat.card (Ver a b c D g i neg Z))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (ver f : G → Ver a b c D g i neg Z) S ∧
      2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Z) := by
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hS, hcard⟩ := SysO.exists_forest (toSysO H hG I xa xb xc C R hD h5 hm) hodd
  refine ⟨S.image Subtype.val, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact t.2.1
  · intro Q hQ
    have h1 : classes (joinS (tv (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
        (f := f) (rz := rz)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (tv (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
        (f := f) (rz := rz)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨e, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ e.1 (mem_image_of_mem _ he)
      have hv : ∀ y : G, hx a b y = hx a b e.1 →
          (ver f y : Ver a b c D g i neg Z) = lab f (y : G ⧸ D) := fun y hy =>
        ver_free H C xa xb xc f I.ac (e.2.1 y ((hx_iff H).2 hy))
      rw [hv _ rfl, hv _ (hx_a H _)] at q1
      rw [hv _ rfl, hv _ (by rw [hx_a H, hx_b H])] at q2
      have key : ∀ x ∈ tv e, Q (lab f (e.1 : G ⧸ D)) x := by
        intro x hxe
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hxe
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        exacts [Q.refl _, q1, q2]
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · have : (S.image Subtype.val).card ≤ S.card := card_image_le
    omega

end

end OddOrders
