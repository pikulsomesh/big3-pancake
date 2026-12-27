import NoChainLarge.Sys
import OddOverlap.Main

/-! The tree for the quotient by an overlap of odd order, for a long curve that is a local geodesic
(`NO_CHAIN_LARGE.md`). As `NoChainLarge/Sys.lean`, with the smaller set `OddOverlap.Us'` of usable
hexagons. -/

namespace NoChainLarge

open HardCase PathTheorem CoreLoop OddOrders OddOverlap Finset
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

section
variable [Fintype G] (H : Pts a b c D) (hG : NoShort a b D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (C : Curve a b c D χ L g i neg)
  (R : Reps a b c D g i neg f rz l)
include H C R

variable (hD : Nat.card D = 2 * orderOf (c * b))

include hG hD in
/-- (F1): the usable hexagons at a point. -/
lemma us_degA_near (nr : Near4 a b D g) {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) : orderOf (c * b) * 6 ≤
      (univ.filter fun e => Us' a b c D g i neg f rz l e ∧ p ∈ tri a b D e).card + 18 * 6 := by
  have : NeZero L := ⟨C.pos.ne'⟩
  rw [← deg_six H hD p]
  have h1 : (univ.filter fun e => p ∈ tri a b D e) ⊆
      (univ.filter fun e => Us' a b c D g i neg f rz l e ∧ p ∈ tri a b D e) ∪
        (cN a b c D g i neg p).biUnion fun q => univ.filter fun e =>
          p ∈ tri a b D e ∧ q ∈ tri a b D e := by
    intro e he
    have he := (mem_filter.1 he).2
    by_cases h : ∃ q ∈ tri a b D e, OnC a b c D g i neg q
    · obtain ⟨q, hq, h⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, h, e, he, hq⟩,
        mem_filter.2 ⟨mem_univ _, he, hq⟩⟩)
    · push Not at h
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, us_offA H C R h, he⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun q hq => ?_).trans ?_)
  · exact card_two H hG fun h => hp (h ▸ (mem_filter.1 hq).2.1)
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_cN H nr p)

include xa xb xc hG I hD in
/-- The same for `U_k`. -/
lemma us_deg_UA_near (nr : Near4 a b D g) {z : Z} (hz : z ∉ l) : orderOf (c * b) * 6 ≤
      (univ.filter fun e => Us' a b c D g i neg f rz l e ∧ rz z ∈ tri a b D e).card + 6 + 9 * 6 := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have h0 := us_deg_U H C R xa xb xc hD hz
  have h1 : (univ.filter fun e => Us a b c D g i neg f rz e ∧ rz z ∈ tri a b D e) ⊆
      (univ.filter fun e => Us' a b c D g i neg f rz l e ∧ rz z ∈ tri a b D e) ∪
        (univ.filter fun k => k ∈ Kp a b D g (rz z)).biUnion fun k => fewS a b c D g i neg f rz (rz z) k := by
    intro e he
    obtain ⟨-, he, hp⟩ := mem_filter.1 he
    by_cases h : Us' a b c D g i neg f rz l e
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, hp⟩)
    refine mem_union_right _ ?_
    unfold Us' at h
    push Not at h
    obtain ⟨z', -, hz2, p, hp2, hne, hno⟩ := h he
    have hzz := he.2.2 _ hz2 _ hp (R.on z') (R.on z)
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) p with h3 | ⟨q, s, h3⟩ | h3
    · exact absurd (he.2.2 _ hp2 _ hz2 h3 (R.on z')) hne
    · have hf : e ∈ fewS a b c D g i neg f rz (rz z) q.1 :=
        mem_fewS.2 ⟨he, hp, q.2, s, by rw [lab_on f (R.on z)]; simp, h3 ▸ hp2⟩
      exact mem_biUnion.2 ⟨q.1, mem_filter.2 ⟨mem_univ _, few_Kp H C hG hf⟩, hf⟩
    · exact absurd h3 hno
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((univ.filter fun k => k ∈ Kp a b D g (rz z)).biUnion fun k => fewS a b c D g i neg f rz (rz z) k).card ≤
      9 * 6 := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun k _ => few_one H C hG I.ac _ k).trans ?_)
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_Kp nr _)
  omega

end

section
variable [Fintype G] [Fintype (TU' a b c D g i neg f rz l)] [Fintype (Ver a b c D g i neg Z)]
  (H : Pts a b c D) (hG : NoShort a b D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (C : Curve a b c D χ L g i neg)
  (R : Reps a b c D g i neg f rz l)
include H C R

variable (hD : Nat.card D = 2 * orderOf (c * b))
include hG I xa xb xc hD

/-- (F3) for vertices. -/
lemma few_nearA (nr : Near4 a b D g) (hm : 10 ^ 6 ≤ orderOf (c * b)) (x : Ver a b c D g i neg Z) :
    1000 * (univ.filter fun t : TU' a b c D g i neg f rz l =>
      x ∈ tw t ∧ ∃ y ∈ tw t, y ≠ x ∧ (OddOrders.pts rz y).card = 2).card ≤ orderOf (c * b) * 6 := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have hw : ∀ x : Ver a b c D g i neg Z, (OddOrders.pts rz x).card = 1 ∨ (OddOrders.pts rz x).card = 2 := fun x =>
    (pts_card H C x).imp (·.1) (·.1)
  have h1 : (univ.filter fun t : TU' a b c D g i neg f rz l =>
      x ∈ tw t ∧ ∃ y ∈ tw t, y ≠ x ∧ (OddOrders.pts rz y).card = 2).card ≤ ∑ p ∈ OddOrders.pts rz x, ∑ k ∈ univ.filter (fun k => k ∈ Kp a b D g p), (fewS a b c D g i neg f rz p k).card := by
    refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    obtain ⟨-, h1, y, hy, hyx, hy2⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨p, hp, h1⟩ := (mem_tw H C R).1 h1
    obtain ⟨q, hq, h2⟩ := (mem_tw H C R).1 hy
    obtain ⟨⟨k, j⟩, rfl⟩ : ∃ q, y = Sum.inr (Sum.inl q) := by
      rcases pts_card H C (rz := rz) y with h | h
      · omega
      · exact h.2
    have hs : ∃ s : Bool, (lab f p : Ver a b c D g i neg Z) ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
        ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D) ∈ tri a b D t.1 := by
      rw [lab_pts H C R hp]
      rw [OddOrders.pts, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      exacts [⟨false, hyx.symm, h2⟩, ⟨true, hyx.symm, h2⟩]
    have hf : t.1 ∈ fewS a b c D g i neg f rz p k := mem_fewS.2 ⟨t.2.1, h1, j, hs⟩
    exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, few_Kp H C hG hf⟩, hf⟩⟩)
  have h2 : ∀ p ∈ OddOrders.pts rz x, ∑ k ∈ univ.filter (fun k => k ∈ Kp a b D g p), (fewS a b c D g i neg f rz p k).card ≤ 9 * 6 := by
    intro p _
    refine (sum_le_card_nsmul _ _ 6 fun k _ => few_one H C hG I.ac p k).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_Kp nr p)
  have h3 : ∑ p ∈ OddOrders.pts rz x, ∑ k ∈ univ.filter (fun k => k ∈ Kp a b D g p), (fewS a b c D g i neg f rz p k).card ≤
      (OddOrders.pts rz x).card * (9 * 6) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h2
  have h5 := h1.trans h3
  have h4 : (OddOrders.pts rz x).card * (9 * 6) ≤ 2 * (9 * 6) :=
    Nat.mul_le_mul_right _ (by rcases hw x with h | h <;> omega)
  omega

/-- The number of vertices. -/
lemma tot_nearA (nr : Near4 a b D g) (hm : 10 ^ 6 ≤ orderOf (c * b)) :
    orderOf (c * b) ≤ 25 * Fintype.card (Ver a b c D g i neg Z) := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have hw : ∀ x : Ver a b c D g i neg Z, (OddOrders.pts rz x).card = 1 ∨ (OddOrders.pts rz x).card = 2 := fun x =>
    (pts_card H C x).imp (·.1) (·.1)
  let N : Finset (G ⧸ D) := (univ.filter fun d : G => d ∈ D).image fun d => ((g 0 * d * a : G) : G ⧸ D)
  have h1 : N.card = 2 * orderOf (c * b) := by
    rw [card_image_of_injOn, ← hD]
    · rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]; congr 1; simp
    · intro x hx y hy h
      have hx := (mem_filter.1 (mem_coe.1 hx)).2
      have hy := (mem_filter.1 (mem_coe.1 hy)).2
      refine mul_left_cancel (inj_a H hG (x := g 0 * x) (y := g 0 * y) ?_ h)
      rw [QuotientGroup.mk_mul_of_mem _ hx, QuotientGroup.mk_mul_of_mem _ hy]
  have h2 : N ⊆ cN a b c D g i neg (g 0) ∪
      (univ : Finset (Ver a b c D g i neg Z)).biUnion (OddOrders.pts rz) := by
    intro p hp
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) p with h | ⟨q, s, h⟩ | h
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
      refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, h, g 0 * d, ?_, by simp [tri]⟩)
      rw [← QuotientGroup.mk_mul_of_mem (g 0) (mem_filter.1 hd).2]; simp [tri]
    · refine mem_union_right _ (mem_biUnion.2 ⟨Sum.inr (Sum.inl q), mem_univ _, ?_⟩)
      rw [h, OddOrders.pts, mem_insert, mem_singleton]
      cases s <;> simp
    · refine mem_union_right _ (mem_biUnion.2 ⟨Sum.inr (Sum.inr ⟨p, h⟩), mem_univ _, ?_⟩)
      rw [OddOrders.pts, mem_singleton]
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_cN H (c := c) (i := i) (neg := neg) nr (g 0)
  have h6 : ((univ : Finset (Ver a b c D g i neg Z)).biUnion (OddOrders.pts rz)).card ≤
      Fintype.card (Ver a b c D g i neg Z) * 2 := by
    rw [← card_univ]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun x _ => by
      rcases hw x with h | h <;> omega)
  omega

/-- The cut bound for vertices. -/
lemma cut_nearA (nr : Near4 a b D g) (hZ : Nat.card Z ≤ 2) (hm : 10 ^ 6 ≤ orderOf (c * b))
    (hL : orderOf (c * b) < 5000 * L)
    (hE : ∀ y L' k, Ech a b c D (orderOf (c * b) / 4) y L' k → L ≤ L')
    (A : Finset (Ver a b c D g i neg Z))
    (h1 : orderOf (c * b) ≤ 50 * A.card) (h2 : orderOf (c * b) ≤ 100 * Aᶜ.card) :
    100 * (orderOf (c * b) * 6) ≤ (univ.filter fun t : TU' a b c D g i neg f rz l =>
      (∃ x ∈ tw t, x ∈ A) ∧ ∃ x ∈ tw t, x ∉ A).card := by
  set m := orderOf (c * b) with hmdef
  set B := A.biUnion (OddOrders.pts rz)
  have fZ : Finite Z := Finite.of_injective (fun z => (Sum.inl z : Ver a b c D g i neg Z)) Sum.inl_injective
  have : Fintype Z := Fintype.ofFinite Z
  rw [Nat.card_eq_fintype_card] at hZ
  -- points off the curve
  have off : ∀ A : Finset (Ver a b c D g i neg Z),
      A.card ≤ ((A.biUnion (OddOrders.pts rz)).filter fun p => ¬ OnC a b c D g i neg p).card + 2 := by
    intro A
    have e1 : A ⊆ (A.filter fun x => ∀ z, x ≠ Sum.inl z) ∪ univ.image Sum.inl := by
      intro x hx
      by_cases h : ∀ z, x ≠ Sum.inl z
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · push Not at h
        obtain ⟨z, rfl⟩ := h
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    have e2 := (card_le_card e1).trans (card_union_le _ _)
    have e3 : (univ.image (Sum.inl : Z → Ver a b c D g i neg Z)).card ≤ 2 :=
      card_image_le.trans (by rwa [card_univ])
    have e4 := card_ptsA H C R (A.filter fun x => ∀ z, x ≠ Sum.inl z)
    have e5 : (A.filter fun x => ∀ z, x ≠ Sum.inl z).biUnion (OddOrders.pts rz) ⊆
        (A.biUnion (OddOrders.pts rz)).filter fun p => ¬ OnC a b c D g i neg p := by
      intro p hp
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      obtain ⟨hx, hz⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_biUnion.2 ⟨x, hx, hpx⟩, fun h => ?_⟩
      have e6 := lab_pts H C R hpx
      rw [lab_on f h] at e6
      exact hz _ e6.symm
    have e6 := e4.trans ((le_of_eq (by congr!)).trans (card_le_card e5))
    exact e2.trans (Nat.add_le_add e6 e3)
  have k1 := off A
  have k2 : ((Aᶜ.biUnion (OddOrders.pts rz)).filter fun p => ¬ OnC a b c D g i neg p).card ≤
      (Bᶜ.filter fun p => ¬ OnC a b c D g i neg p).card := by
    refine card_le_card (filter_subset_filter _ fun p hp => ?_)
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    refine mem_compl.1 hx ?_
    rwa [← lab_pts H C R hpx, lab_pts H C R hpy]
  have k3 := off Aᶜ
  by_contra hF
  have k4 : 2400 ≤ A.card - 2 := by omega
  have k5 : 2400 ≤ Aᶜ.card - 2 := by omega
  refine no_cut H hG C hD nr hm hL (B := B)
    (lt_of_le_of_lt ?_ ((not_le.1 hF).trans_le (by omega : 100 * (m * 6) ≤ 600 * m)))
    (k4.trans ((Nat.sub_le_of_le_add k1).trans (le_of_eq (by congr!))))
    (k5.trans ((Nat.sub_le_of_le_add k3).trans ((le_of_eq (by congr!)).trans
      (k2.trans (le_of_eq (by congr!)))))) hE
  refine (card_le_card (t := (univ.filter fun t : TU' a b c D g i neg f rz l =>
    (∃ x ∈ tw t, x ∈ A) ∧ ∃ x ∈ tw t, x ∉ A).image Subtype.val) fun e he => ?_).trans card_image_le
  obtain ⟨-, h, ⟨p, hp, hpB⟩, q, hq, hqB⟩ := mem_filter.1 he
  have hU : Us' a b c D g i neg f rz l e := us_offA H C R h
  refine mem_image.2 ⟨⟨e, hU⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, rfl⟩
  · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpB
    exact ⟨x, (mem_tw H C R).2 ⟨p, hpx, hp⟩, hx⟩
  · refine ⟨lab f q, mem_image_of_mem _ hq, fun h' => hqB ?_⟩
    exact mem_biUnion.2 ⟨_, h', pts_lab H C hU.1 hq⟩

/-- **The conditions of the abstract theorem.** -/
theorem toSysA_near (nr : Near4 a b D g) (hZ : Nat.card Z ≤ 2) (hm : 10 ^ 6 ≤ orderOf (c * b))
    (hL : orderOf (c * b) < 5000 * L)
    (hE : ∀ y L' k, Ech a b c D (orderOf (c * b) / 4) y L' k → L ≤ L') :
    SysO (tw (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f) (rz := rz) (l := l))
      (fun x => (OddOrders.pts rz x).card) (l.image Sum.inl) (orderOf (c * b) * 6) (orderOf (c * b)) := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have hw : ∀ x : Ver a b c D g i neg Z, (OddOrders.pts rz x).card = 1 ∨ (OddOrders.pts rz x).card = 2 := fun x =>
    (pts_card H C x).imp (·.1) (·.1)
  have hdeg : ∀ p : G ⧸ D, (univ.filter fun e => Us' a b c D g i neg f rz l e ∧ p ∈ tri a b D e).card ≤
      orderOf (c * b) * 6 := fun p => by
    rw [← deg_six H hD p]
    exact card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.2⟩
  set m := orderOf (c * b) with hmdef
  refine ⟨tw_card H hG I xa xb xc C R, by omega, by omega, hw, fun x => ?_, fun x hx => ?_,
    card_image_le.trans R.one, fun x hx => ?_, fun x y hxy => ?_,
    few_nearA H hG I xa xb xc C R hD nr hm, tot_nearA H hG I xa xb xc C R hD nr hm,
    cut_nearA H hG I xa xb xc C R hD nr hZ hm hL hE⟩
  · -- degrees
    rw [tw_deg H hG I xa xb xc C R, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => hdeg p
  · -- (F1)
    rw [tw_deg H hG I xa xb xc C R, mul_sum, show 19 * (m * 6 * (OddOrders.pts rz x).card) =
      (OddOrders.pts rz x).card * (19 * (m * 6)) by ring, ← smul_eq_mul (OddOrders.pts rz x).card]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    rcases x with z | q | ⟨p', hp'⟩
    · rw [OddOrders.pts, mem_singleton] at hp
      subst hp
      have := us_deg_UA_near H hG I xa xb xc C R hD nr (z := z) fun hz => hx (mem_image_of_mem _ hz)
      omega
    · have hoff : ¬ OnC a b c D g i neg p := by
        rw [OddOrders.pts, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        exacts [pair_off H C (Nat.succ_pos _) q.2.2 false, pair_off H C (Nat.succ_pos _) q.2.2 true]
      have := us_degA_near H hG C R hD nr hoff
      omega
    · rw [OddOrders.pts, mem_singleton] at hp
      subst hp
      have := us_degA_near H hG C R hD nr hp'.1
      omega
  · -- the light vertex
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    obtain ⟨k, hk, hzk⟩ := R.light z hz
    have h1 := us_PA H xa xb xc C R hz hzk (j := i k + 2) (by omega) (by omega)
    refine card_pos.2 ⟨⟨_, h1⟩, mem_filter.2 ⟨mem_univ _, (mem_tw H C R).2 ⟨rz z, ?_, ?_⟩⟩⟩
    · rw [OddOrders.pts, mem_singleton]
    · rw [hzk]; exact (mem_tri_hx H).2 ⟨_, rfl, p_pow H _ _⟩
  · -- two vertices
    have h1 : (univ.filter fun t : TU' a b c D g i neg f rz l => x ∈ tw t ∧ y ∈ tw t).card ≤
        ∑ p ∈ OddOrders.pts rz x, ∑ q ∈ OddOrders.pts rz y,
          (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card := by
      refine le_trans ?_ (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
      refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨p, hp, h1⟩ := (mem_tw H C R).1 h1
      obtain ⟨q, hq, h2⟩ := (mem_tw H C R).1 h2
      exact mem_coe.2 (mem_biUnion.2 ⟨p, hp, mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩⟩)
    have h2 : ∑ p ∈ OddOrders.pts rz x, ∑ q ∈ OddOrders.pts rz y,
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
theorem tree_of_sysA
    (hS : SysO (tw (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg) (f := f)
      (rz := rz) (l := l)) (fun x => (OddOrders.pts rz x).card) (l.image Sum.inl)
      (orderOf (c * b) * 6) (orderOf (c * b)))
    (hodd : Odd (Nat.card (Ver a b c D g i neg Z))) :
    ∃ S : Finset G, (∀ e ∈ S, Us' a b c D g i neg f rz l e) ∧
      (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (ver f : G → Ver a b c D g i neg Z) S ∧
      2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Z) := by
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hF, hcard⟩ := SysO.exists_forest hS hodd
  refine ⟨S.image Subtype.val, fun e he => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact t.2
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact t.2.1.1
  · intro Q hQ
    have h1 : classes (joinS (tw (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
        (f := f) (rz := rz) (l := l)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hF; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (tw (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
        (f := f) (rz := rz) (l := l)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨e, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ e.1 (mem_image_of_mem _ he)
      have hv : ∀ y : G, hx a b y = hx a b e.1 →
          (ver f y : Ver a b c D g i neg Z) = lab f (y : G ⧸ D) := fun y hy =>
        ver_free H C xa xb xc f I.ac (e.2.1.1 y ((hx_iff H).2 hy))
      rw [hv _ rfl, hv _ (hx_a H _)] at q1
      rw [hv _ rfl, hv _ (by rw [hx_a H, hx_b H])] at q2
      have key : ∀ x ∈ tw e, Q (lab f (e.1 : G ⧸ D)) x := by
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

end NoChainLarge
