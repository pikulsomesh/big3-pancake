import EvenFour.Cut
import EvenSmall.Main

/-! The hexagons as corners of a cubic graph whose edges are the points, when a point has four neighbours
and `D ∩ aDa` contains only rotations. -/

namespace EvenFour

universe u

open Finset HardCase TheoremD PathTheorem Explode VertexLink
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- the sets of points of the hexagons -/
def Fc (a b : G) (D : Subgroup G) : Type u := {f : Finset (G ⧸ D) // ∃ g, tri a b D g = f}

noncomputable def fc (a b : G) (D : Subgroup G) (g : G) : Fc a b D := ⟨tri a b D g, g, rfl⟩

lemma fc_eq {g h : G} : fc a b D g = fc a b D h ↔ tri a b D g = tri a b D h := Subtype.ext_iff

lemma fc_surj (f : Fc a b D) : ∃ g, fc a b D g = f := by
  obtain ⟨f, g, h⟩ := f; exact ⟨g, Subtype.ext h⟩

lemma tri_smul (x g : G) : (tri a b D g).image (fun p => x • p) = tri a b D (x * g) := by
  simp only [tri, image_insert, image_singleton, ← Pts.smul_mk, mul_assoc]; congr!

noncomputable instance : MulAction G (Fc a b D) where
  smul x f := ⟨f.1.image fun p => x • p, by
    obtain ⟨f, g, rfl⟩ := f; exact ⟨x * g, (tri_smul x g).symm⟩⟩
  one_smul f := Subtype.ext (by change f.1.image (fun p => (1 : G) • p) = _; simp)
  mul_smul x y f := Subtype.ext (by
    change f.1.image (fun p => (x * y) • p) = (f.1.image fun p => y • p).image fun p => x • p
    rw [image_image]; congr 1; ext p; simp [mul_smul])

lemma smul_fc (x g : G) : x • fc a b D g = fc a b D (x * g) := Subtype.ext (tri_smul x g)

/-- two hexagons with a common point -/
def Ed (a b : G) (D : Subgroup G) (f f' : Fc a b D) : Prop := f ≠ f' ∧ ∃ p, p ∈ f.1 ∧ p ∈ f'.1

noncomputable instance [Fintype G] : Fintype (Fc a b D) :=
  @Fintype.ofFinite _ (Finite.of_surjective (fc a b D) fc_surj)

lemma tri_K (H : Pts a b c D) (hK : BNorm a b D) {x : G} (hx : x ∈ D) (hx' : a * x * a ∈ D) (g : G) : tri a b D (g * x) = tri a b D g := by
  have h1 := hK x hx hx'
  have e1 : ((g * x : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g hx
  have e2 : ((g * x * a : G) : G ⧸ D) = (g * a : G) := by
    rw [show g * x * a = g * a * (a * x * a) by rw [show g * a * (a * x * a) = g * (a * a) * x * a by group, H.a2]; group]
    exact QuotientGroup.mk_mul_of_mem _ hx'
  have e3 : ((g * x * b * a : G) : G ⧸ D) = (g * b * a : G) := by
    rw [show g * x * b * a = g * b * a * (a * (b * x * b) * a) by
      rw [show g * b * a * (a * (b * x * b) * a) = g * b * (a * a) * b * x * b * a by group, H.a2,
        mul_one, H.bb]]
    exact QuotientGroup.mk_mul_of_mem _ h1
  rw [tri, tri, e1, e2, e3]

/-- The four neighbours of a point: every point is on two hexagons. -/
structure Four (a b c : G) (D : Subgroup G) : Prop extends Pts a b c D where
  nrm : BNorm a b D
  turn : ∀ g, tri a b D (g * b * c) = tri a b D (g * c)
  deg4 : (nbrs a D).ncard = 4

/-- `(bc)²` in the overlap is enough. -/
lemma turn_of_rot2 (H : Pts a b c D) (hK : BNorm a b D) (h : a * (c * b) ^ 2 * a ∈ D) (g : G) :
    tri a b D (g * b * c) = tri a b D (g * c) := by
  have hcb : (c * b) ^ 2 ∈ D := D.pow_mem (D.mul_mem H.c_mem H.b_mem) 2
  rw [show g * b * c = g * c * (c * b) ^ 2 * b by
    rw [pow_two, show g * c * (c * b * (c * b)) * b = g * (c * c) * b * c * (b * b) by group, H.c2, H.b2]; group,
    H.tri_b, tri_K H hK hcb h]

variable (H : Four a b c D)
include H

lemma tri_y {y : G} (hy : y ∈ D) : ∀ g, tri a b D (g * y) = tri a b D g ∨ tri a b D (g * y) = tri a b D (g * c) := by
  have key := H.turn
  rw [H.D_eq] at hy
  induction hy using Subgroup.closure_induction_left with
  | one => intro g; left; rw [mul_one]
  | mul_left x hx y _ ih =>
    intro g
    rw [← mul_assoc]
    rcases hx with rfl | rfl
    · have := ih (g * x); rwa [H.tri_b, key] at this
    · have := ih (g * x); rw [mul_assoc g x x, H.c2, mul_one] at this; exact this.symm
  | inv_mul_cancel x hx y _ ih =>
    intro g
    rw [← mul_assoc]
    rcases hx with rfl | rfl
    · rw [inv_eq_of_mul_eq_one_left H.b2]
      have := ih (g * x); rwa [H.tri_b, key] at this
    · rw [inv_eq_of_mul_eq_one_left H.c2]
      have := ih (g * x); rw [mul_assoc g x x, H.c2, mul_one] at this; exact this.symm

lemma tri_ne (g : G) : tri a b D g ≠ tri a b D (g * c) := by
  intro h
  have h1 : tri a b D (1 : G) = tri a b D c := by
    have := congrArg (fun f => f.image fun p => g⁻¹ • p) h
    simp only [tri_smul] at this
    simpa using this
  have h2 : nbrs a D ⊆ ((tri a b D (1 : G)).erase ((1 : G) : G ⧸ D) : Finset (G ⧸ D)) := by
    rintro p ⟨x, hx, rfl⟩
    have h3 : tri a b D x = tri a b D (1 : G) := by
      have := tri_y H hx 1
      rw [one_mul, one_mul] at this
      exact this.elim id fun h => h.trans h1.symm
    rw [mem_coe, mem_erase]
    refine ⟨fun h => H.ne1 x (by rw [h]; exact mk_one H.toPts hx), ?_⟩
    rw [← h3]; simp [tri]
  have h3 := Set.ncard_le_ncard h2 (finite_toSet _)
  rw [H.deg4, Set.ncard_coe_finset, card_erase_of_mem (by simp [tri]), H.tri_card] at h3
  omega

/-- The hexagons at a point. -/
lemma at_pt {e h : G} (hp : (e : G ⧸ D) ∈ tri a b D h) :
    tri a b D h = tri a b D e ∨ tri a b D h = tri a b D (e * c) := by
  obtain ⟨e', h1, h2⟩ := H.exists_flag hp
  have h3 := QuotientGroup.eq.1 h1.symm
  have := tri_y H h3 e
  rwa [mul_inv_cancel_left, h2] at this

lemma ed_iff {f f' : Fc a b D} : Ed a b D f f' ↔ ∃ e, fc a b D e = f ∧ fc a b D (e * c) = f' := by
  constructor
  · rintro ⟨hne, p, h1, h2⟩
    obtain ⟨g, rfl⟩ := fc_surj f
    obtain ⟨g', rfl⟩ := fc_surj f'
    obtain ⟨e, rfl, h3⟩ := H.exists_flag h1
    refine ⟨e, fc_eq.2 h3, ?_⟩
    rcases at_pt H h2 with h | h
    · exact absurd (fc_eq.2 (h3.symm.trans h.symm)) hne
    · exact fc_eq.2 h.symm
  · rintro ⟨e, rfl, rfl⟩
    refine ⟨fun h => tri_ne H e (fc_eq.1 h), e, by simp [fc, tri], ?_⟩
    have : ((e * c : G) : G ⧸ D) = e := QuotientGroup.mk_mul_of_mem e H.c_mem
    simp [fc, tri, this]

lemma ed_symm (f f' : Fc a b D) (h : Ed a b D f f') : Ed a b D f' f := by
  obtain ⟨h1, p, h2, h3⟩ := h; exact ⟨h1.symm, p, h3, h2⟩

lemma ed_deg [Fintype G] (f : Fc a b D) : (univ.filter fun f' => Ed a b D f f').card = 3 := by
  obtain ⟨g, rfl⟩ := fc_surj f
  have key : ∀ g, ((g : G) : G ⧸ D) ∈ tri a b D (g * c) := fun g => by
    have : ((g * c : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.c_mem
    simp [tri, this]
  have t1 : tri a b D (g * a) = tri a b D g := H.tri_a g
  have t2 : tri a b D (g * b * a) = tri a b D g := by rw [H.tri_a, H.tri_b]
  have nn : ∀ e e' : G, tri a b D e = tri a b D g → tri a b D e' = tri a b D g → (e : G ⧸ D) ≠ e' →
      fc a b D (e * c) ≠ fc a b D (e' * c) := fun e e' h h' hne h1 => by
    have h1 := fc_eq.1 h1
    have h2 := tri_unique H.toPts H.nrm (g := e * c) (g' := e) hne (key e) (h1 ▸ key e') (by simp [tri])
      (by rw [h, ← h']; simp [tri])
    exact tri_ne H e h2.symm
  have e : (univ.filter fun f' => Ed a b D (fc a b D g) f') =
      {fc a b D (g * c), fc a b D (g * a * c), fc a b D (g * b * a * c)} := by
    ext f'
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, p, h1, h2⟩
      obtain ⟨g', rfl⟩ := fc_surj f'
      simp only [fc, tri, mem_insert, mem_singleton] at h1
      have h3 : ∀ e : G, tri a b D e = tri a b D g → p = (e : G ⧸ D) → fc a b D g' = fc a b D (e * c) := by
        rintro e he rfl
        rcases at_pt H h2 with h | h
        · exact absurd (fc_eq.2 (he.symm.trans h.symm)) hne
        · exact fc_eq.2 h
      rcases h1 with h1 | h1 | h1
      · exact Or.inl (h3 g rfl h1)
      · exact Or.inr (Or.inl (h3 _ t1 h1))
      · exact Or.inr (Or.inr (h3 _ t2 h1))
    · rintro (rfl | rfl | rfl)
      · exact (ed_iff H).2 ⟨g, rfl, rfl⟩
      · exact (ed_iff H).2 ⟨_, fc_eq.2 t1, rfl⟩
      · exact (ed_iff H).2 ⟨_, fc_eq.2 t2, rfl⟩
  rw [e, card_eq_three]
  exact ⟨_, _, _, nn _ _ rfl t1 (H.ne1 g), nn _ _ rfl t2 (H.ne2 g), nn _ _ t1 t2 (H.ne3 g), rfl⟩

/-- The graph is arc-transitive. -/
lemma cubic [Fintype G] : AT G (Ed a b D) 3 where
  symm := ed_symm H
  arc := {
    inv := fun g x y h => by
      obtain ⟨e, rfl, rfl⟩ := (ed_iff H).1 h
      exact (ed_iff H).2 ⟨g * e, (smul_fc _ _).symm, by rw [smul_fc, mul_assoc]⟩
    tr := fun x y x' y' h h' => by
      obtain ⟨e, rfl, rfl⟩ := (ed_iff H).1 h
      obtain ⟨e', rfl, rfl⟩ := (ed_iff H).1 h'
      exact ⟨e' * e⁻¹, by rw [smul_fc]; congr 1; group, by rw [smul_fc]; congr 1; group⟩
    out := ed_deg H
    inn := fun x => by
      rw [← ed_deg H x]; congr 1; ext y; simp only [mem_filter, mem_univ, true_and]
      exact ⟨ed_symm H _ _, ed_symm H _ _⟩
    irr := fun x h => h.1 rfl
    conn := fun A hA hA' => by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      obtain ⟨f, hf⟩ := hA
      obtain ⟨g₀, rfl⟩ := fc_surj f
      have step : ∀ g, fc a b D g ∈ A → fc a b D (g * c) ∈ A := fun g hg => by
        by_contra h
        have : fc a b D (g * c) ∈ Tutte.bdry (Ed a b D) A :=
          Tutte.mem_bdry.2 ⟨h, _, hg, (ed_iff H).2 ⟨g, rfl, rfl⟩⟩
        rw [hcon] at this; exact notMem_empty _ this
      have hs : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ ∀ g : G, fc a b D g ∈ A → fc a b D (g * y) ∈ A := by
        rintro y (rfl | rfl | rfl)
        · exact ⟨inv_eq_of_mul_eq_one_left H.a2, fun g hg => by rwa [fc_eq.2 (H.tri_a g)]⟩
        · exact ⟨inv_eq_of_mul_eq_one_left H.b2, fun g hg => by rwa [fc_eq.2 (H.tri_b g)]⟩
        · exact ⟨inv_eq_of_mul_eq_one_left H.c2, step⟩
      have all : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G), fc a b D (g₀ * x) ∈ A := by
        intro x hx
        induction hx using Subgroup.closure_induction_right with
        | one => simpa using hf
        | mul_right x _ y hy h => rw [← mul_assoc]; exact (hs y hy).2 _ h
        | mul_inv_cancel x _ y hy h => rw [(hs y hy).1, ← mul_assoc]; exact (hs y hy).2 _ h
      refine hA' (eq_univ_iff_forall.2 fun f => ?_)
      obtain ⟨g, rfl⟩ := fc_surj f
      have := all (g₀⁻¹ * g) (by rw [H.gen]; trivial)
      rwa [mul_inv_cancel_left] at this }

/-- **The cut bound for sets of hexagons that do not meet `P`.** -/
lemma cut_pts [Fintype G] (R : Finset (Fc a b D)) (hR : 2 ≤ R.card)
    (hP : ∀ f ∈ R, ((1 : G) : G ⧸ D) ∉ f.1) : 3 * R.card + 4 ≤ 2 * (R.biUnion fun f => f.1).card := by
  set W := R.biUnion fun f => f.1 with hW
  have hc : 2 ≤ Rᶜ.card := by
    have h1 : ({fc a b D 1, fc a b D c} : Finset (Fc a b D)) ⊆ Rᶜ := by
      intro f hf
      rw [mem_compl]; intro hfR
      refine hP f hfR ?_
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl
      · simp [fc, tri]
      · have : ((c : G) : G ⧸ D) = (1 : G) := mk_one H.toPts H.c_mem
        simp [fc, tri, this]
    refine le_trans ?_ (card_le_card h1)
    rw [card_pair fun h => tri_ne H 1 (by rw [one_mul]; exact fc_eq.1 h)]
  have h4 := (cubic H).cut_four R hR hc
  -- hexagons of `R` at a point
  let n : G ⧸ D → ℕ := fun p => (R.filter fun f => p ∈ f.1).card
  have h5 : 3 * R.card = ∑ p ∈ W, n p := by
    simp only [n, card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨g, rfl⟩ := fc_surj f
    rw [← card_filter, ← H.tri_card g]
    congr 1; ext p; simp only [mem_filter]
    exact ⟨fun h => ⟨mem_biUnion.2 ⟨_, hf, h⟩, h⟩, fun h => h.2⟩
  have hn : ∀ e : G, n (e : G ⧸ D) ≤ 2 ∧ (fc a b D e ∈ R → fc a b D (e * c) ∉ R → n (e : G ⧸ D) ≤ 1) := by
    intro e
    have h6 : (R.filter fun f => (e : G ⧸ D) ∈ f.1) ⊆ {fc a b D e, fc a b D (e * c)} := by
      intro f hf
      obtain ⟨g, rfl⟩ := fc_surj f
      simp only [mem_insert, mem_singleton, fc_eq]
      exact at_pt H (mem_filter.1 hf).2
    refine ⟨(card_le_card h6).trans (card_le_two), fun _ h7 => ?_⟩
    have h8 : (R.filter fun f => (e : G ⧸ D) ∈ f.1) ⊆ {fc a b D e} := by
      intro f hf
      have := h6 hf
      simp only [mem_insert, mem_singleton] at this ⊢
      exact this.resolve_right fun h => h7 (h ▸ (mem_filter.1 hf).1)
    exact (card_le_card h8).trans (card_singleton _).le
  have h6 : out (Ed a b D) R ≤ (W.filter fun p => n p ≤ 1).card := by
    rw [out_eq]
    let F : Fc a b D × Fc a b D → G ⧸ D := fun q =>
      if h : ∃ p, p ∈ q.1.1 ∧ p ∈ q.2.1 then h.choose else ((1 : G) : G ⧸ D)
    have hF : ∀ q, Ed a b D q.1 q.2 → F q ∈ q.1.1 ∧ F q ∈ q.2.1 := fun q hq => by
      have h : ∃ p, p ∈ q.1.1 ∧ p ∈ q.2.1 := hq.2
      simp only [F, dif_pos h]; exact h.choose_spec
    refine card_le_card_of_injOn F (fun q hq => ?_) fun q hq q' hq' h => ?_
    · obtain ⟨h7, h8⟩ := mem_filter.1 hq
      obtain ⟨h9, h10⟩ := mem_product.1 h7
      rw [mem_compl] at h10
      obtain ⟨m1, m2⟩ := hF q h8
      refine mem_coe.2 (mem_filter.2 ⟨mem_biUnion.2 ⟨_, h9, m1⟩, ?_⟩)
      obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (F q)
      obtain ⟨⟨f, hf⟩, ⟨f', hf'⟩⟩ := q
      obtain ⟨g, rfl⟩ := hf
      obtain ⟨g', rfl⟩ := hf'
      rw [← he] at m1 m2 ⊢
      have hne : tri a b D g ≠ tri a b D g' := fun h => h8.1 (Subtype.ext h)
      refine (card_le_card (t := {fc a b D g}) fun f hf => ?_).trans (card_singleton _).le
      obtain ⟨hfR, hfe⟩ := mem_filter.1 hf
      obtain ⟨g'', rfl⟩ := fc_surj f
      rw [mem_singleton]
      refine Subtype.ext ?_
      change tri a b D g'' = tri a b D g
      have k : tri a b D g'' ≠ tri a b D g' := fun h => h10 (by
        have : fc a b D g'' = ⟨tri a b D g', g', rfl⟩ := Subtype.ext h
        rw [← this]; exact hfR)
      rcases at_pt H m1 with i1 | i1 <;> rcases at_pt H m2 with i2 | i2 <;> rcases at_pt H hfe with i3 | i3 <;>
        first
        | exact i3.trans i1.symm
        | exact absurd (i1.trans i2.symm) hne
        | exact absurd (i3.trans i2.symm) k
    · obtain ⟨h7, h8⟩ := mem_filter.1 hq
      obtain ⟨h9, h10⟩ := mem_product.1 h7
      obtain ⟨h7', h8'⟩ := mem_filter.1 hq'
      obtain ⟨h9', h10'⟩ := mem_product.1 h7'
      rw [mem_compl] at h10 h10'
      obtain ⟨m1, m2⟩ := hF q h8
      obtain ⟨m1', m2'⟩ := hF q' h8'
      have h : F q = F q' := h
      rw [← h] at m1' m2'
      obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (F q)
      rw [← he] at m1 m2 m1' m2'
      have at' : ∀ f : Fc a b D, (e : G ⧸ D) ∈ f.1 → f = fc a b D e ∨ f = fc a b D (e * c) := fun f hf => by
        obtain ⟨g, rfl⟩ := fc_surj f
        exact (at_pt H hf).imp fc_eq.2 fc_eq.2
      have hne := h8.1
      have hne' := h8'.1
      have n1 : q.1 ≠ q'.2 := fun h => h10' (h ▸ h9)
      have n2 : q'.1 ≠ q.2 := fun h => h10 (h ▸ h9')
      refine Prod.ext ?_ ?_
      · rcases at' _ m1 with i1 | i1 <;> rcases at' _ m2 with i2 | i2 <;> rcases at' _ m1' with i3 | i3 <;>
          first
          | exact i1.trans i3.symm
          | exact absurd (i1.trans i2.symm) hne
          | exact absurd (i3.trans i2.symm) n2
      · rcases at' _ m1 with i1 | i1 <;> rcases at' _ m2 with i2 | i2 <;> rcases at' _ m2' with i3 | i3 <;>
          first
          | exact i2.trans i3.symm
          | exact absurd (i1.trans i2.symm) hne
          | exact absurd (i1.trans i3.symm) n1
  have h7 : ∑ p ∈ W, n p + (W.filter fun p => n p ≤ 1).card ≤ ∑ _p ∈ W, 2 := by
    rw [card_filter, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective p
    have := (hn e).1
    change n (e : G ⧸ D) + _ ≤ 2
    split_ifs with h
    · exact Nat.add_le_add_right h 1
    · simpa using this
  rw [sum_const, smul_eq_mul] at h7
  omega

end EvenFour
