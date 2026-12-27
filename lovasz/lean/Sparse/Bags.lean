import Sparse.Local
import Sparse.Parts
import NoChainLarge.Local
import LargeOdd.Growth

/-! The bags of `SPARSE.md`, section 4, and the numbers of free hexagons at them (Lemma 1 (iv), (v), (vi)). -/

namespace Sparse

open HardCase PathTheorem OddOrders NoChainLarge Finset
open TheoremD (Invs)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type}

/-- The points of a bag that is not special. -/
noncomputable def ps : Ver a b c D g i neg Z → Finset (G ⧸ D)
  | Sum.inl _ => ∅
  | Sum.inr (Sum.inl q) => {((nb a b (swe b c g i q) false : G) : G ⧸ D), ((nb a b (swe b c g i q) true : G) : G ⧸ D)}
  | Sum.inr (Sum.inr p) => {p.1}

/-- The number of points of a bag, 1 for a special one. -/
def wt : Ver a b c D g i neg Z → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr _) => 1

/-- The free hexagons, by their elements. -/
abbrev TF (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Type u :=
  {e : G // Fr a b c g i neg e}

/-- The bags of a free hexagon. -/
noncomputable def tf (f : G ⧸ D → Z) (t : TF a b c g i neg) : Finset (Ver a b c D g i neg Z) :=
  (tri a b D t.1).image (lab f)

namespace Cu

variable (K : Cu a b c D χ L y g i neg) (f : G ⧸ D → Z)
include K

lemma nb_inc (q : Σ k, Fin (i k)) (s : Bool) :
    Inc (a := a) (b := b) ((nb a b (swe b c g i q) s : G) : G ⧸ D) (hx a b (swe b c g i q)) :=
  ⟨_, rfl, hx_nb K.H _ _⟩

lemma mem_pair {q : Σ k, Fin (i k)} {p : G ⧸ D} :
    p ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z) ↔ ∃ s, p = (nb a b (swe b c g i q) s : G) := by
  rw [ps, mem_insert, mem_singleton]
  exact ⟨fun h => h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩, fun ⟨s, h⟩ => by cases s <;> simp [h]⟩

lemma ps_off {x : Ver a b c D g i neg Z} {p : G ⧸ D} (h : p ∈ ps x) : ¬ OnC a b c D g i neg p := by
  rcases x with z | q | ⟨p', hp'⟩
  · simp [ps] at h
  · obtain ⟨s, rfl⟩ := K.mem_pair.1 h
    exact pair_off K.H K.C (Nat.succ_pos _) q.2.2 s
  · rw [ps, mem_singleton] at h
    subst h; exact hp'.1

lemma ps_lab {x : Ver a b c D g i neg Z} {p : G ⧸ D} (h : p ∈ ps x) : lab f p = x := by
  rcases x with z | q | ⟨p', hp'⟩
  · simp [ps] at h
  · obtain ⟨s, rfl⟩ := K.mem_pair.1 h
    exact lab_pair K.H K.C f q s
  · rw [ps, mem_singleton] at h
    subst h; exact lab_out f hp'

lemma lab_ps {p : G ⧸ D} (h : ¬ OnC a b c D g i neg p) : p ∈ ps (lab f p : Ver a b c D g i neg Z) := by
  rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) p with h' | ⟨q, s, h'⟩ | h'
  · exact absurd h' h
  · rw [h', lab_pair K.H K.C f q s]; exact K.mem_pair.2 ⟨s, rfl⟩
  · rw [lab_out f h', ps, mem_singleton]

lemma ps_card (x : Ver a b c D g i neg Z) (hx : ¬ ∃ z, x = Sum.inl z) : (ps x).card = wt x := by
  rcases x with z | q | p
  · exact absurd ⟨z, rfl⟩ hx
  · exact card_pair (pair_ne K.H K.C q)
  · exact card_singleton _

lemma lab_inl_iff {p : G ⧸ D} : (∃ z, (lab f p : Ver a b c D g i neg Z) = Sum.inl z) ↔ OnC a b c D g i neg p := by
  refine ⟨fun ⟨z, h⟩ => ?_, fun h => ⟨f p, lab_on f h⟩⟩
  by_contra h'
  have := K.lab_ps f h'
  rw [h] at this; simp [ps] at this

/-- Two points of one bag. -/
lemma ps_two {x : Ver a b c D g i neg Z} {p p' : G ⧸ D} (h : p ∈ ps x) (h' : p' ∈ ps x) (hne : p ≠ p') :
    ∃ q, x = Sum.inr (Sum.inl q) ∧ Inc p (hx a b (swe b c g i q)) ∧ Inc p' (hx a b (swe b c g i q)) := by
  rcases x with z | q | ⟨p₀, hp₀⟩
  · simp [ps] at h
  · obtain ⟨s, rfl⟩ := K.mem_pair.1 h
    obtain ⟨s', rfl⟩ := K.mem_pair.1 h'
    exact ⟨q, rfl, K.nb_inc q s, K.nb_inc q s'⟩
  · rw [ps, mem_singleton] at h h'
    exact absurd (h.trans h'.symm) hne

variable [Finite G]

/-- **Lemma 1 (vi).** -/
lemma cod_hx (f : G ⧸ D → Z) {x x' : Ver a b c D g i neg Z} (hxx : x ≠ x') {p p' q q' : G ⧸ D} (h1 : p ∈ ps x) (h2 : p' ∈ ps x)
    (h3 : q ∈ ps x') (h4 : q' ∈ ps x') {e e' : G} (he : Fr a b c g i neg e) (he' : Fr a b c g i neg e')
    (j1 : Inc p (hx a b e)) (j2 : Inc q (hx a b e)) (j3 : Inc p' (hx a b e')) (j4 : Inc q' (hx a b e')) :
    hx a b e = hx a b e' := by
  have pq : ∀ {p q}, p ∈ ps x → q ∈ ps x' → p ≠ q := fun h h' h'' => hxx (by
    rw [← K.ps_lab f h, h'', K.ps_lab f h'])
  have ns : ∀ {e : G} (q), Fr a b c g i neg e → hx a b e ≠ hx a b (swe b c g i q) := fun q h h' =>
    K.fr_not_sw h ⟨q, h'⟩
  by_contra hee
  by_cases hp : p = p' <;> by_cases hq : q = q'
  · subst hp hq
    exact hee (inc2 K.H K.hG (pq h1 h3) j1 j2 j3 j4)
  · subst hp
    obtain ⟨r, -, k1, k2⟩ := K.ps_two h3 h4 hq
    exact inc3 K.H K.hG (pq h1 h3).symm (pq h1 h4) (Ne.symm hq) j2 j1 j3 j4 k2 k1 hee (ns r he') (ns r he).symm
  · subst hq
    obtain ⟨r, -, k1, k2⟩ := K.ps_two h1 h2 hp
    exact inc3 K.H K.hG (pq h1 h3) (pq h2 h3).symm (Ne.symm hp) j1 j2 j4 j3 k2 k1 hee (ns r he') (ns r he).symm
  · obtain ⟨r, r1, k1, k2⟩ := K.ps_two h3 h4 hq
    obtain ⟨r', r2, k3, k4⟩ := K.ps_two h1 h2 hp
    refine inc4 K.H K.hG (pq h1 h3) hq (pq h2 h4).symm (Ne.symm hp) j1 j2 k1 k2 j4 j3 k4 k3 (ns r he)
      (ns r he').symm (ns r' he') (ns r' he).symm

/-- **Lemma 1 (v)**, the main step: free hexagons at `p` with a point of a pair of `P_k`. -/
lemma few_hx (f : G ⧸ D → Z) {x : Ver a b c D g i neg Z} {p : G ⧸ D} (h1 : p ∈ ps x) {k : ZMod L} {j j' : Fin (i k)}
    (hj : x ≠ Sum.inr (Sum.inl ⟨k, j⟩)) (hj' : x ≠ Sum.inr (Sum.inl ⟨k, j'⟩)) {q q' : G ⧸ D}
    (h3 : q ∈ ps (Sum.inr (Sum.inl ⟨k, j⟩) : Ver a b c D g i neg Z))
    (h4 : q' ∈ ps (Sum.inr (Sum.inl ⟨k, j'⟩) : Ver a b c D g i neg Z)) {e e' : G}
    (he : Fr a b c g i neg e) (he' : Fr a b c g i neg e')
    (j1 : Inc p (hx a b e)) (j2 : Inc q (hx a b e)) (j3 : Inc p (hx a b e')) (j4 : Inc q' (hx a b e')) :
    hx a b e = hx a b e' := by
  by_cases hjj : j = j'
  · subst hjj; exact K.cod_hx f hj h1 h1 h3 h4 he he' j1 j2 j3 j4
  by_contra hee
  have ns : ∀ {e : G} (q), Fr a b c g i neg e → hx a b e ≠ hx a b (swe b c g i q) := fun q h h' =>
    K.fr_not_sw h ⟨q, h'⟩
  have ny : ∀ {x : Ver a b c D g i neg Z} {p}, p ∈ ps x → p ≠ y k := fun h h' => K.ps_off h (h' ▸ K.on_y k)
  have k1 : Inc q (hx a b (swe b c g i ⟨k, j⟩)) := by
    obtain ⟨s, rfl⟩ := K.mem_pair.1 h3; exact K.nb_inc _ s
  have k2 : Inc q' (hx a b (swe b c g i ⟨k, j'⟩)) := by
    obtain ⟨s, rfl⟩ := K.mem_pair.1 h4; exact K.nb_inc _ s
  refine inc4 K.H K.hG (fun h => hj ?_) (ny h3) (ny h4).symm (fun h => hj' ?_) j1 j2 k1 (K.inc_sw ⟨k, j⟩)
    (K.inc_sw ⟨k, j'⟩) k2 j4 j3 (ns _ he) (fun h => hjj ?_) (ns _ he').symm (Ne.symm hee)
  · rw [← K.ps_lab f h1, h, K.ps_lab f h3]
  · rw [← K.ps_lab f h1, ← h, K.ps_lab f h4]
  · have := K.sw_inj h
    simpa using this

omit [Finite G] in
/-- Different points of a free hexagon have different bags. -/
lemma lab_inj {e : G} (he : Fr a b c g i neg e) {p q : G ⧸ D} (hp : p ∈ tri a b D e) (hq : q ∈ tri a b D e)
    (h : (lab f p : Ver a b c D g i neg Z) = lab f q) : p = q := by
  by_contra hne
  by_cases hon : OnC a b c D g i neg p ∧ OnC a b c D g i neg q
  · exact hne (K.ch_uniq (K.fr_not_cvx he) (K.inc_tri.2 hp) (K.inc_tri.2 hq) (K.on_ch hon.1) (K.on_ch hon.2))
  have key : ∀ {p q : G ⧸ D}, ¬ OnC a b c D g i neg p → (lab f p : Ver a b c D g i neg Z) = lab f q → p ≠ q →
      p ∈ tri a b D e → q ∈ tri a b D e → False := by
    intro p q h1 h hne hp hq
    have h2 := K.lab_ps f h1
    have h3 : ¬ OnC a b c D g i neg q := fun h3 => h1 ((K.lab_inl_iff f).1 (h ▸ (K.lab_inl_iff f).2 h3))
    have h4 := K.lab_ps f h3
    rw [← h] at h4
    obtain ⟨r, -, k1, k2⟩ := K.ps_two h2 h4 hne
    exact K.fr_not_sw he ⟨r, inc2 K.H K.hG hne (K.inc_tri.2 hp) (K.inc_tri.2 hq) k1 k2⟩
  by_cases h1 : OnC a b c D g i neg p
  · exact key (fun h2 => hon ⟨h1, h2⟩) h.symm (Ne.symm hne) hq hp
  · exact key h1 h hne hp hq

omit [Finite G] in
lemma mem_tf {t : TF a b c g i neg} {x : Ver a b c D g i neg Z} (hx' : ¬ ∃ z, x = Sum.inl z) :
    x ∈ tf f t ↔ ∃ p ∈ ps x, p ∈ tri a b D t.1 := by
  rw [tf, mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, K.lab_ps f fun h => hx' ((K.lab_inl_iff f).2 h), hp⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, h, K.ps_lab f hp⟩

omit K [Finite G] in
lemma mem_tf_inl {t : TF a b c g i neg} {z : Z} {p : G ⧸ D} (h : p ∈ tri a b D t.1) (hp : OnC a b c D g i neg p)
    (hz : f p = z) : (Sum.inl z : Ver a b c D g i neg Z) ∈ tf f t :=
  mem_image.2 ⟨p, h, by rw [lab_on f hp, hz]⟩

omit [Finite G] in
lemma tf_card (t : TF a b c g i neg) : (tf f t : Finset (Ver a b c D g i neg Z)).card = 3 := by
  rw [tf, card_image_of_injOn, K.H.tri_card]
  exact fun p hp q hq h => K.lab_inj f t.2 hp hq h

end Cu

/-! ### Numbers -/

/-- The free hexagons at a point. -/
noncomputable def fd [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) (p : G ⧸ D) : ℕ :=
  (univ.filter fun e : G => Fr a b c g i neg e ∧ p ∈ tri a b D e).card

namespace Cu

variable (K : Cu a b c D χ L y g i neg) (f : G ⧸ D → Z) [Fintype G]
include K

/-- A hexagon has 6 elements. -/
lemma six_hx (e : G) : 6 ≤ (univ.filter fun x => hx a b x = hx a b e).card := by
  have h1 : ∀ x ∈ univ.filter (fun x => hx a b x = hx a b e), (x : G ⧸ D) ∈ tri a b D e := fun x hx =>
    (mem_tri_hx K.H).2 ⟨x, (mem_filter.1 hx).2, rfl⟩
  rw [card_eq_sum_card_fiberwise h1]
  have h2 := card_nsmul_le_sum (tri a b D e) (fun p => ((univ.filter fun x => hx a b x = hx a b e).filter
    fun x : G => (x : G ⧸ D) = p).card) 2 fun p hp => by
      obtain ⟨x, h1, rfl⟩ := (mem_tri_hx K.H).1 hp
      rw [← card_pair (show x ≠ x * b from fun h => K.I.b1 (by simpa using h))]
      refine card_le_card fun z hz => ?_
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [h1, hx_b K.H, K.H.pb]
  rw [K.H.tri_card] at h2
  exact h2

lemma fd_add (p : G ⧸ D) : fd a b c D g i neg p +
    (univ.filter fun e : G => ¬ Fr a b c g i neg e ∧ p ∈ tri a b D e).card = 6 * orderOf (c * b) := by
  have h := deg_six K.H K.hD p
  rw [mul_comm, ← h, fd, ← card_filter_add_card_filter_not (s := univ.filter fun e => p ∈ tri a b D e)
    fun e => Fr a b c g i neg e, filter_filter, filter_filter]
  simp only [and_comm]

lemma fd_le (p : G ⧸ D) : fd a b c D g i neg p ≤ 6 * orderOf (c * b) := by
  have := K.fd_add p; omega

lemma fd_ge {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) : 6 * (orderOf (c * b) - 1) ≤ fd a b c D g i neg p := by
  have h1 := K.fd_add p
  have h2 := card_one_hx K.H (P := fun e => ¬ Fr a b c g i neg e ∧ p ∈ tri a b D e) fun e e' h h' =>
    K.one_bad hp (K.inc_tri.2 h.2) (K.inc_tri.2 h'.2) h.1 h'.1
  omega

/-- A point in a hexagon that is not free. -/
lemma fd_le' {p : G ⧸ D} {e : G} (he : ¬ Fr a b c g i neg e) (h : Inc p (hx a b e)) :
    fd a b c D g i neg p ≤ 6 * (orderOf (c * b) - 1) := by
  have h1 := K.fd_add p
  have h2 : (univ.filter fun x => hx a b x = hx a b e).card ≤
      (univ.filter fun e : G => ¬ Fr a b c g i neg e ∧ p ∈ tri a b D e).card := by
    refine card_le_card fun x hx => ?_
    have hx := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_univ _, fun h' => he (K.fr_hx hx.symm h'), K.inc_tri.1 (hx ▸ h)⟩
  have := K.six_hx e
  omega

/-- A point in free hexagons only. -/
lemma fd_eq {p : G ⧸ D} (h : ∀ e, Inc p (hx a b e) → Fr a b c g i neg e) :
    fd a b c D g i neg p = 6 * orderOf (c * b) := by
  have h1 := K.fd_add p
  have h2 : (univ.filter fun e : G => ¬ Fr a b c g i neg e ∧ p ∈ tri a b D e) = ∅ :=
    filter_eq_empty_iff.2 fun e _ h' => h'.1 (h e (K.inc_tri.2 h'.2))
  rw [h2, card_empty] at h1
  exact h1

lemma cardF [Fintype (TF a b c g i neg)] (P : G → Prop)
    [DecidablePred fun t : TF a b c g i neg => P t.1]
    [DecidablePred fun e : G => Fr a b c g i neg e ∧ P e] :
    (univ.filter fun t : TF a b c g i neg => P t.1).card =
      (univ.filter fun e : G => Fr a b c g i neg e ∧ P e).card :=
  card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨mem_univ _, t.2, (mem_filter.1 ht).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    fun g hg => ⟨⟨g, (mem_filter.1 hg).2.1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩, rfl⟩

/-- The degree of a bag is the sum over its points. -/
lemma dg_eq [Fintype (TF a b c g i neg)] {x : Ver a b c D g i neg Z} (hx' : ¬ ∃ z, x = Sum.inl z) :
    dg (tf f) x = ∑ p ∈ ps x, fd a b c D g i neg p := by
  have h1 : (univ.filter fun t : TF a b c g i neg => x ∈ tf f t) =
      univ.filter fun t : TF a b c g i neg => ∃ p ∈ ps x, p ∈ tri a b D t.1 :=
    filter_congr fun t _ => K.mem_tf f hx'
  unfold dg fd
  rw [h1, K.cardF (fun e => ∃ p ∈ ps x, p ∈ tri a b D e), ← card_biUnion]
  · congr 1; ext e
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h1, h, h2⟩, fun ⟨p, h1, h, h2⟩ => ⟨h, p, h1, h2⟩⟩
  · intro p hp q hq hpq
    refine disjoint_left.2 fun e h1 h2 => hpq ?_
    obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
    exact K.lab_inj f h3 h4 (mem_filter.1 h2).2.2 ((K.ps_lab f hp).trans (K.ps_lab f hq).symm)

/-- The free hexagons at `p` with a point on the curve. -/
noncomputable def _root_.Sparse.zd (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) (p : G ⧸ D) : Finset G :=
  univ.filter fun e : G => Fr a b c g i neg e ∧ p ∈ tri a b D e ∧ ∃ q ∈ tri a b D e, OnC a b c D g i neg q

/-- The part with a point `P_k`. -/
lemma zd_P {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) : (univ.filter fun e : G => Fr a b c g i neg e ∧
    p ∈ tri a b D e ∧ ∃ k, (y k : G ⧸ D) ∈ tri a b D e).card ≤ 6 := by
  refine card_one_hx K.H (P := fun e => Fr a b c g i neg e ∧ p ∈ tri a b D e ∧ ∃ k, (y k : G ⧸ D) ∈ tri a b D e) ?_
  rintro e e' ⟨h1, h2, k, h3⟩ ⟨h1', h2', k', h3'⟩
  rw [← K.inc_tri] at h2 h3 h2' h3'
  obtain rfl := K.two_P hp (K.fr_not_cvx h1) (K.fr_not_cvx h1') h2 h2' h3 h3'
  exact inc2 K.H K.hG (by rintro rfl; exact hp (K.on_y _)) h2 h3 h2' h3'

/-- The part with a point `U_k`. -/
lemma zd_U {p : G ⧸ D} (hp : ¬ Ch a b D y p) : (univ.filter fun e : G => Fr a b c g i neg e ∧
    p ∈ tri a b D e ∧ ∃ k, ((y k * b * a : G) : G ⧸ D) ∈ tri a b D e).card ≤ 18 := by
  have : NeZero L := ⟨K.C.pos.ne'⟩
  let S : Finset (ZMod L) := univ.filter fun k => ∃ e, Fr a b c g i neg e ∧ p ∈ tri a b D e ∧
    ((y k * b * a : G) : G ⧸ D) ∈ tri a b D e
  have hS : S.card ≤ 3 := by
    refine card_three K.hL fun k hk l hl hkl => ?_
    obtain ⟨-, e, h1, h2, h3⟩ := mem_filter.1 hk
    obtain ⟨-, e', h1', h2', h3'⟩ := mem_filter.1 hl
    rw [← K.inc_tri] at h2 h3 h2' h3'
    exact K.two_U hp (K.fr_not_cvx h1) (K.fr_not_cvx h1') h2 h2' hkl h3 h3'
  have h1 : (univ.filter fun e : G => Fr a b c g i neg e ∧
      p ∈ tri a b D e ∧ ∃ k, ((y k * b * a : G) : G ⧸ D) ∈ tri a b D e) ⊆
      S.biUnion fun k => univ.filter fun e => p ∈ tri a b D e ∧ ((y k * b * a : G) : G ⧸ D) ∈ tri a b D e := by
    intro e he
    obtain ⟨-, h1, h2, k, h3⟩ := mem_filter.1 he
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, e, h1, h2, h3⟩, mem_filter.2 ⟨mem_univ _, h2, h3⟩⟩
  refine (le_of_eq (by congr!)).trans ((card_le_card h1).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun k _ => ?_).trans (c := 3 * 6) ?_)))
  · exact card_two K.H K.hG fun h => hp (Or.inr ⟨k, h⟩)
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right 6 hS

lemma zd_sub (p : G ⧸ D) : zd a b c D g i neg p ⊆ (univ.filter fun e : G => Fr a b c g i neg e ∧
    p ∈ tri a b D e ∧ ∃ k, (y k : G ⧸ D) ∈ tri a b D e) ∪ univ.filter fun e : G => Fr a b c g i neg e ∧
    p ∈ tri a b D e ∧ ∃ k, ((y k * b * a : G) : G ⧸ D) ∈ tri a b D e := by
  intro e he
  obtain ⟨-, h1, h2, q, h3, h4⟩ := mem_filter.1 he
  rcases K.on_cases h4 with ⟨k, rfl⟩ | ⟨k, -, rfl⟩
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h2, k, h3⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2, k, h3⟩)

lemma zd_ch {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) (h : Ch a b D y p) : zd a b c D g i neg p = ∅ := by
  refine filter_eq_empty_iff.2 ?_
  rintro e - ⟨h1, h2, q, h3, h4⟩
  exact hp (K.ch_uniq (K.fr_not_cvx h1) (K.inc_tri.2 h2) (K.inc_tri.2 h3) h (K.on_ch h4) ▸ h4)

lemma zd_le {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) : (zd a b c D g i neg p).card ≤ 24 := by
  by_cases h : Ch a b D y p
  · rw [K.zd_ch hp h]; simp
  · have := (card_le_card (K.zd_sub p)).trans (card_union_le _ _)
    have h1 := K.zd_P hp
    have h2 := K.zd_U h
    omega

/-- A point of a pair. -/
lemma zd_le' {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) {q : Σ k, Fin (i k)} (hq : Inc p (hx a b (swe b c g i q))) :
    (zd a b c D g i neg p).card ≤ 18 := by
  by_cases h : Ch a b D y p
  · rw [K.zd_ch hp h]; simp
  · have := (card_le_card (K.zd_sub p)).trans (card_union_le _ _)
    have h2 := K.zd_U h
    rw [show (univ.filter fun e : G => Fr a b c g i neg e ∧ p ∈ tri a b D e ∧ ∃ k, (y k : G ⧸ D) ∈ tri a b D e) = ∅
      from filter_eq_empty_iff.2 ?_, card_empty] at this
    · omega
    rintro e - ⟨h1, h2, k, h3⟩
    rw [← K.inc_tri] at h2 h3
    obtain rfl := K.two_P hp (K.fr_not_cvx h1) (K.sw_not_cvx q) h2 hq h3 (K.inc_sw q)
    exact K.fr_not_sw h1 ⟨q, inc2 K.H K.hG (by rintro rfl; exact hp (K.on_y _)) h2 h3 hq (K.inc_sw q)⟩

/-- **Lemma 1 (v)**, in numbers. -/
lemma few_card (f : G ⧸ D → Z) {x : Ver a b c D g i neg Z} {p : G ⧸ D} (h1 : p ∈ ps x) :
    (univ.filter fun e : G => Fr a b c g i neg e ∧ p ∈ tri a b D e ∧ ∃ q, x ≠ Sum.inr (Sum.inl q) ∧
      ∃ r ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z), r ∈ tri a b D e).card ≤ 54 := by
  have : NeZero L := ⟨K.C.pos.ne'⟩
  have h2 : (univ.filter fun e : G => Fr a b c g i neg e ∧ p ∈ tri a b D e ∧ ∃ q, x ≠ Sum.inr (Sum.inl q) ∧
      ∃ r ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z), r ∈ tri a b D e) ⊆
      (univ.filter fun k => k ∈ Kp a b D y p).biUnion fun k => univ.filter fun e : G => Fr a b c g i neg e ∧
        p ∈ tri a b D e ∧ ∃ j : Fin (i k), x ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
          ∃ r ∈ ps (Sum.inr (Sum.inl ⟨k, j⟩) : Ver a b c D g i neg Z), r ∈ tri a b D e := by
    intro e he
    obtain ⟨-, k1, k2, ⟨k, j⟩, k3, r, k4, k5⟩ := mem_filter.1 he
    refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, r, ⟨p, rfl, Or.inr ⟨_, K.inc_tri.2 k2, K.inc_tri.2 k5⟩⟩,
      Or.inr ⟨hx a b (swe b c g i ⟨k, j⟩), ?_, K.inc_sw ⟨k, j⟩⟩⟩, mem_filter.2 ⟨mem_univ _, k1, k2, j, k3, r, k4, k5⟩⟩
    obtain ⟨s, rfl⟩ := K.mem_pair.1 k4; exact K.nb_inc _ s
  refine (le_of_eq (by congr!)).trans ((card_le_card h2).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun k _ => ?_).trans ?_)))
  · refine card_one_hx K.H (P := fun e => Fr a b c g i neg e ∧
        p ∈ tri a b D e ∧ ∃ j : Fin (i k), x ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
          ∃ r ∈ ps (Sum.inr (Sum.inl ⟨k, j⟩) : Ver a b c D g i neg Z), r ∈ tri a b D e) ?_
    rintro e e' ⟨k1, k2, j, k3, r, k4, k5⟩ ⟨k1', k2', j', k3', r', k4', k5'⟩
    rw [← K.inc_tri] at k2 k2' k5 k5'
    exact K.few_hx f h1 k3 k3' k4 k4' k1 k1' k2 k5 k2' k5'
  · have := card_Kp K.geo.near4 p
    rw [smul_eq_mul]; omega

/-- A free hexagon at `U_k` that avoids a small set of points. -/
lemma free_at_U {k : ZMod L} (hk : neg k) (A : Finset (G ⧸ D)) (hA : ∀ p ∈ A, ¬ OnC a b c D g i neg p)
    (h8 : A.card + 2 ≤ orderOf (c * b)) : ∃ e, Fr a b c g i neg e ∧ ((nxt a b c g i k : G) : G ⧸ D) ∈ tri a b D e ∧
      ∀ p ∈ tri a b D e, p ∉ A := by
  set u : G ⧸ D := ((nxt a b c g i k : G) : G ⧸ D) with hu
  have hU : u = (y k * b * a : G) := K.U_eq hk
  have hon : OnC a b c D g i neg u := Or.inr ⟨k, hk, rfl⟩
  by_contra hno
  push Not at hno
  have h1 : (univ.filter fun e => u ∈ tri a b D e) ⊆ (univ.filter fun e => hx a b e = hx a b (y k)) ∪
      A.biUnion fun p => univ.filter fun e => u ∈ tri a b D e ∧ p ∈ tri a b D e := by
    intro e he
    have he := (mem_filter.1 he).2
    by_cases hf : Fr a b c g i neg e
    · obtain ⟨p, h1, h2⟩ := hno e hf he
      exact mem_union_right _ (mem_biUnion.2 ⟨p, h2, mem_filter.2 ⟨mem_univ _, he, h1⟩⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have hi := K.inc_tri.2 he
      by_cases h1 : Cvx a b y e
      · obtain ⟨n, h1⟩ := h1
        rw [h1] at hi ⊢
        rcases K.pts_cvx hi with h | h | h
        · exact absurd (hU.symm.trans h) (K.ring.pu0 _ _)
        · exact absurd (hU.symm.trans h) (K.ring.pu0 _ _)
        · rw [K.ring.uu0 _ _ (hU.symm.trans h)]
      · by_cases h2 : Swt a b c g i e
        · obtain ⟨q, h2⟩ := h2
          have h3 := K.inc_sw q
          rw [← h2] at h3
          exact absurd (hU.symm.trans (K.ch_uniq h1 hi h3 (K.on_ch hon) (Or.inl ⟨_, rfl⟩))) (K.ring.pu0 _ _)
        · exact absurd (K.fr_of h1 h2) hf
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [deg_six K.H K.hD u] at h2
  have h3 := card_hx K.H (y k)
  have h4 : (A.biUnion fun p => univ.filter fun e => u ∈ tri a b D e ∧ p ∈ tri a b D e).card ≤ A.card * 6 := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun p hp => ?_).trans (by rw [smul_eq_mul]))
    exact card_two K.H K.hG (by rintro rfl; exact hA _ hp hon)
  have := K.hm
  omega

/-- A free hexagon at `P_k`. -/
lemma free_at_P {k : ZMod L} (hk : i k + 3 ≤ orderOf (c * b)) :
    ∃ e, Fr a b c g i neg e ∧ (g k : G ⧸ D) ∈ tri a b D e :=
  ⟨_, free_P K.H K.C K.xa K.xb K.xc (k := k) (j := i k + 2) (by omega) (by omega), by simp [tri, p_pow K.H]⟩

end Cu

end Sparse
