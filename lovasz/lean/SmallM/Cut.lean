import SmallM.ToSysM
import SmallM.Window
import Explicit.Small

/-! **Few edges leave a large set, and it is dense** (`SMALL_M.md`, section 7). `A` is a set of points off the curve cycle
`C₀`, and `cr` free hexagons lead from `A` to points that are neither in `A` nor in `C₀`. -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open FaceAny (Arc)
open LargeOdd
open NoChainLarge hiding cs
open Tiling (esc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- `A` contains none or both points of each pair. -/
def Cld (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (A : Finset (G ⧸ D)) : Prop :=
  ∀ (q : Σ k, Fin (i k)) (s s' : Bool), ((nb a b (swe b c g i q) s : G) : G ⧸ D) ∈ A →
      ((nb a b (swe b c g i q) s' : G) : G ⧸ D) ∈ A

variable (K : Cu a b c D χ L y g i neg)
include K

/-- The points of a switched hexagon off the curve cycle. -/
lemma sw_pts {q : Σ k, Fin (i k)} {p : G ⧸ D} (h : Inc p (hx a b (swe b c g i q))) (hp : ¬ OnC a b c D g i neg p) :
    ∃ s, p = (nb a b (swe b c g i q) s : G) := by
  rw [K.inc_tri] at h
  simp only [tri, mem_insert, mem_singleton] at h
  rcases h with h | h | h
  · refine absurd (h ▸ ?_) hp
    have h1 : ((swe b c g i q : G) : G ⧸ D) = g q.1 :=
      QuotientGroup.mk_mul_of_mem _ (pow_mem (mul_mem K.H.c_mem K.H.b_mem) _)
    rw [h1, K.hg]; exact K.on_y _
  · first | exact ⟨true, h⟩ | exact ⟨false, h⟩
  · first | exact ⟨false, h⟩ | exact ⟨true, h⟩

/-- An edge between two points off the curve cycle, in a hexagon that is not free, is in a pair. -/
lemma nf_edge [Finite G] {x : G} (hx' : ¬ Fr a b c g i neg x) (h1 : ¬ OnC a b c D g i neg (x : G ⧸ D))
    (h2 : ¬ OnC a b c D g i neg ((x * a : G) : G ⧸ D)) :
    ∃ q s s', (x : G ⧸ D) = (nb a b (swe b c g i q) s : G) ∧ ((x * a : G) : G ⧸ D) = (nb a b (swe b c g i q) s' : G) := by
  have i1 : Inc (x : G ⧸ D) (hx a b x) := inc_mk x
  have i2 : Inc ((x * a : G) : G ⧸ D) (hx a b x) := inc_a K.H x
  by_cases hc : Cvx a b y x
  · obtain ⟨k, hk⟩ := hc
    rw [hk] at i1 i2
    refine absurd ?_ (K.H.ne1 x)
    rcases K.pts_cvx i1 with h | h | h
    · exact absurd (h ▸ K.on_y k) h1
    · exact absurd (h ▸ K.on_y (k + 1)) h1
    · rcases K.pts_cvx i2 with h' | h' | h'
      · exact absurd (h' ▸ K.on_y k) h2
      · exact absurd (h' ▸ K.on_y (k + 1)) h2
      · exact h.trans h'.symm
  · obtain ⟨q, hq⟩ : Swt a b c g i x := by by_contra h; exact hx' (K.fr_of hc h)
    rw [hq] at i1 i2
    obtain ⟨s, hs⟩ := sw_pts K i1 h1
    obtain ⟨s', hs'⟩ := sw_pts K i2 h2
    exact ⟨q, s, s', hs, hs'⟩

variable [Fintype G]

/-- At most two edges per hexagon lead from `A` to points neither in `A` nor on the curve cycle. -/
lemma out_cr {A : Finset (G ⧸ D)} (hA : ∀ p ∈ A, ¬ OnC a b c D g i neg p) (hcl : Cld a b c D g i A) :
    fi a D (cur a b c D g i neg) A ≤ 2 * crP a b c D g i neg A := by
  unfold fi out crP
  refine card_le_mul_card_image_of_maps_to (f := fun x => hx a b x) (fun x hx' => ?_) 2 fun h hh => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx'
    rw [mem_compl, mem_union, not_or, K.mem_cur] at h2
    refine mem_filter.2 ⟨mem_univ _, ⟨x, rfl, ?_⟩, ⟨_, h1, inc_mk x⟩, _, h2.1, h2.2, inc_a K.H x⟩
    by_contra hf
    obtain ⟨q, s, s', e1, e2⟩ := nf_edge K hf (hA _ h1) h2.2
    exact h2.1 (e2 ▸ hcl q s s' (e1 ▸ h1))
  · set T := (univ.filter fun x : G => (x : G ⧸ D) ∈ A ∧ ((x * a : G) : G ⧸ D) ∈ (A ∪ cur a b c D g i neg)ᶜ).filter
      fun x => hx a b x = h with hT
    have mT : ∀ {x}, x ∈ T ↔ ((x : G ⧸ D) ∈ A ∧ ((x * a : G) : G ⧸ D) ∉ A ∧ ((x * a : G) : G ⧸ D) ∉ cur a b c D g i neg) ∧ hx a b x = h := by
      intro x; simp only [hT, mem_filter, mem_univ, true_and, mem_compl, mem_union, not_or]
    rcases T.eq_empty_or_nonempty with h0 | ⟨x₀, h0⟩
    · rw [h0]; simp
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := mT.1 h0
    have H := K.H
    have hex : ∀ x ∈ T, x = x₀ ∨ x = x₀ * b ∨ x = x₀ * a * b * a := by
      intro x hx'
      obtain ⟨⟨b1, b2, b3⟩, b4⟩ := mT.1 hx'
      have h1 : (x : G ⧸ D) ∈ tri a b D x₀ := (mem_tri_hx H).2 ⟨x, b4.trans a4.symm, rfl⟩
      simp only [tri, mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1 | h1
      · rcases same H (a4.trans b4.symm) h1.symm with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact absurd (h1 ▸ b1) a2
      · have h2 : hx a b (x₀ * b * a) = hx a b x := by rw [hx_a H, hx_b H, a4, b4]
        rcases same H h2 h1.symm with h | h
        · refine absurd a1 ?_
          rw [h, H.aa, H.pb] at b2; exact b2
        · right; right
          rw [h, H.aba]
    by_cases hr : ((x₀ * b * a : G) : G ⧸ D) ∈ A
    · refine (card_le_card (t := {x₀, x₀ * a * b * a}) fun x hx' => ?_).trans card_le_two
      rcases hex x hx' with h | h | h
      · simp [h]
      · exact absurd hr (h ▸ (mT.1 hx').1.2.1)
      · simp [h]
    · refine (card_le_card (t := {x₀, x₀ * b}) fun x hx' => ?_).trans card_le_two
      rcases hex x hx' with h | h | h
      · simp [h]
      · simp [h]
      · refine absurd (mT.1 hx').1.1 ?_
        rw [h, H.paba]; exact hr

/-- The edges at the points of the curve cycle. -/
lemma out_cur : out a D (cur a b c D g i neg) (cur a b c D g i neg)ᶜ ≤ 2 * L * (2 * orderOf (c * b) - 2) := by
  refine (out_compl_le K.hD fun p hp => ?_).trans (Nat.mul_le_mul_right _ (card_cur K.H K.C))
  have two : ∀ {q q' : G ⧸ D}, q ≠ q' → q ∈ cur a b c D g i neg → q' ∈ cur a b c D g i neg → Arc a D p q → Arc a D p q' →
      2 ≤ ((cur a b c D g i neg).filter fun q => Arc a D p q).card := fun {q q'} hne h1 h2 h3 h4 => by
    rw [← card_pair hne]
    refine card_le_card fun r hr => ?_
    rw [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    exacts [mem_filter.2 ⟨h1, h3⟩, mem_filter.2 ⟨h2, h4⟩]
  have hL := K.hL
  have fwd : ∀ k, Arc a D (y k : G ⧸ D) (y (k + 1) : G) := fun k => ⟨y k, rfl, K.geo.adj k⟩
  have n01 : ∀ k : ZMod L, k ≠ k + 1 := fun k h => by
    have : (1 : ZMod L) = 0 := by simpa using h.symm
    have := (ZMod.natCast_eq_zero_iff 1 L).1 (by simpa using this)
    have := Nat.le_of_dvd one_pos this; omega
  have n02 : ∀ k : ZMod L, k - 1 ≠ k + 1 := fun k h => by
    have : (2 : ZMod L) = 0 := by linear_combination -h
    have := (ZMod.natCast_eq_zero_iff 2 L).1 (by simpa using this)
    have := Nat.le_of_dvd two_pos this; omega
  rcases K.on_cases (K.mem_cur.1 hp) with ⟨k, rfl⟩ | ⟨k, -, rfl⟩
  · refine two (fun h => n02 k (K.geo.pinj _ _ h)) (K.mem_cur.2 (K.on_y (k - 1))) (K.mem_cur.2 (K.on_y (k + 1))) ?_ (fwd k)
    obtain ⟨z, h1, h2⟩ := fwd (k - 1)
    exact ⟨z * a, by rw [h2, sub_add_cancel], by rw [K.H.aa, h1]⟩
  · refine two (fun h => n01 k (K.geo.pinj _ _ h)) (K.mem_cur.2 (K.on_y k)) (K.mem_cur.2 (K.on_y (k + 1)))
      ⟨y k * b * a, rfl, by rw [K.H.aa, K.H.pb]⟩ ⟨y k * b * a * b, by rw [K.H.pb], ?_⟩
    rw [← K.H.aba (y k), K.H.aa, K.H.pb, K.geo.adj]

/-- **`A` or `A ∪ C₀` has few leaving edges.** -/
lemma cut_small {A : Finset (G ⧸ D)} (hA : ∀ p ∈ A, ¬ OnC a b c D g i neg p) (hcl : Cld a b c D g i A) :
    esc D A a ≤ 2 * crP a b c D g i neg A + L * (2 * orderOf (c * b) - 2) ∨
      esc D (A ∪ cur a b c D g i neg)ᶜ a ≤ 2 * crP a b c D g i neg A + L * (2 * orderOf (c * b) - 2) := by
  set Z := cur a b c D g i neg with hZ
  have d1 : Disjoint A Z := disjoint_left.2 fun p hp h => hA p hp (K.mem_cur.1 h)
  have d2 : Disjoint (A ∪ Z)ᶜ Z := disjoint_left.2 fun p hp h => (mem_compl.1 hp) (mem_union_right _ h)
  have h1 := out_cr K hA hcl
  have h2 := out_cur K
  rw [← hZ] at h1 h2
  have h3 : fi a D Z (A ∪ Z)ᶜ = fi a D Z A := by
    rw [← fi_compl K.H.a2 d1]; congr 1; ext p; simp only [mem_compl, mem_union, mem_sdiff]; tauto
  have h4 : out a D Z A + out a D Z (A ∪ Z)ᶜ ≤ out a D Z Zᶜ := by
    unfold out
    rw [← card_union_of_disjoint (disjoint_left.2 fun x h h' => by
      simp only [mem_filter, mem_compl, mem_union] at h h'; exact h'.2.2 (Or.inl h.2.2))]
    refine card_le_card fun x hx' => ?_
    simp only [mem_filter, mem_compl, mem_union, mem_univ, true_and] at hx' ⊢
    rcases hx' with h | h
    · exact ⟨h.1, fun h' => disjoint_left.1 d1 h.2 h'⟩
    · exact ⟨h.1, fun h' => h.2 (Or.inr h')⟩
  rw [esc_split d1, esc_split d2, h3, out_symm K.H.a2 A, out_symm K.H.a2 _ Z]
  have h5 : 2 * L * (2 * orderOf (c * b) - 2) = 2 * (L * (2 * orderOf (c * b) - 2)) := by ring
  omega

/-- The free hexagons at a point: all but one, or all. -/
lemma free_deg {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) (hw : Wind a b D y) :
    4 * orderOf (c * b) ≤ 4 * ((univ.filter fun h : G ⧸ Subgroup.closure {a, b} => ∃ e, hx a b e = h ∧ Fr a b c g i neg e).filter
      fun h => Inc p h).card + (5 - (iC a b c D g i neg p).card) := by
  set F := univ.filter fun h : G ⧸ Subgroup.closure {a, b} => ∃ e, hx a b e = h ∧ Fr a b c g i neg e with hF
  have h1 : (univ.filter fun h : G ⧸ Subgroup.closure {a, b} => Inc p h).card = orderOf (c * b) := by
    have h2 := deg_six K.H K.hD p
    have h3 : (univ.filter fun e : G => p ∈ tri a b D e).card =
        ∑ h ∈ univ.filter (fun h : G ⧸ Subgroup.closure {a, b} => Inc p h), 6 := by
      rw [card_eq_sum_card_fiberwise (f := fun e : G => hx a b e)
        (t := univ.filter fun h : G ⧸ Subgroup.closure {a, b} => Inc p h) (fun e he => by
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, K.inc_tri.2 (mem_filter.1 (mem_coe.1 he)).2⟩))]
      refine sum_congr rfl fun h hh => ?_
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
      rw [← six_of K.H e]
      congr 1; ext x
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨K.inc_tri.1 ?_, h⟩⟩
      rw [h]; exact (mem_filter.1 hh).2
    rw [sum_const, smul_eq_mul] at h3
    omega
  have hle := (table K hw hp).1
  by_cases hb : ∃ e, Inc p (hx a b e) ∧ ¬ Fr a b c g i neg e
  · obtain ⟨e, h2, h3⟩ := hb
    have h4 : (univ.filter fun h : G ⧸ Subgroup.closure {a, b} => Inc p h) ⊆ insert (hx a b e) (F.filter fun h => Inc p h) := by
      intro h hh
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective h
      have hh := (mem_filter.1 hh).2
      rw [mem_insert]
      by_cases hz : Fr a b c g i neg z
      · exact Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, z, rfl, hz⟩, hh⟩)
      · exact Or.inl (K.one_bad hp hh h2 hz h3)
    have h5 := (card_le_card h4).trans (card_insert_le _ _)
    have h6 : (iC a b c D g i neg p).card ≤ 1 := by
      by_cases hc : Cvx a b y e
      · obtain ⟨k, hk⟩ := hc
        rw [table' K hw hp (hk ▸ h2)]; simp
      · obtain ⟨q, hq⟩ : Swt a b c g i e := by by_contra h; exact h3 (K.fr_of hc h)
        have := (table K hw hp).2 ⟨q, hq ▸ h2⟩
        omega
    omega
  · have h4 : (univ.filter fun h : G ⧸ Subgroup.closure {a, b} => Inc p h) ⊆ F.filter fun h => Inc p h := by
      intro h hh
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective h
      have hh := (mem_filter.1 hh).2
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, z, rfl, ?_⟩, hh⟩
      by_contra hz; exact hb ⟨z, hh, hz⟩
    have h5 := card_le_card h4
    omega

/-- **A large set is dense.** -/
theorem rich (hw : Wind a b D y) {A : Finset (G ⧸ D)} (hA : ∀ p ∈ A, ¬ OnC a b c D g i neg p) :
    (4 * orderOf (c * b) - 5) * A.card ≤ Tiling.X a b D A + 4 * crP a b c D g i neg A := by
  set F := univ.filter fun h : G ⧸ Subgroup.closure {a, b} => ∃ e, hx a b e = h ∧ Fr a b c g i neg e with hF
  set F' := F.filter fun h => ∃ r, OnC a b c D g i neg r ∧ Inc r h with hF'
  set n : G ⧸ Subgroup.closure {a, b} → ℕ := fun h => (A.filter fun p => Inc p h).card with hn
  set Q : G ⧸ Subgroup.closure {a, b} → Prop := fun h => (∃ p ∈ A, Inc p h) ∧ ∃ p, p ∉ A ∧ ¬ OnC a b c D g i neg p ∧ Inc p h with hQ
  have H := K.H
  -- one hexagon
  have one : ∀ h ∈ F, 4 * n h ≤ (if Q h then 4 else 0) + 6 * (n h - 1) + if (∃ r, OnC a b c D g i neg r ∧ Inc r h) then n h else 0 := by
    intro h hh
    obtain ⟨-, e, rfl, he⟩ := mem_filter.1 hh
    have hT : (A.filter fun p => Inc p (hx a b e)) = (tri a b D e).filter fun p => p ∈ A := by
      ext p; simp only [mem_filter, K.inc_tri]; tauto
    have hn3 : n (hx a b e) ≤ 3 := by
      simp only [hn]; rw [hT, ← H.tri_card (g := e)]; exact card_filter_le _ _
    have hq : ∀ {p q}, p ∈ A → Inc p (hx a b e) → q ∉ A → ¬ OnC a b c D g i neg q → Inc q (hx a b e) → Q (hx a b e) :=
      fun h1 h2 h3 h4 h5 => ⟨⟨_, h1, h2⟩, _, h3, h4, h5⟩
    by_cases h0 : n (hx a b e) = 0
    · rw [h0]; omega
    obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨p1, p2⟩ := mem_filter.1 hp
    by_cases h3 : n (hx a b e) = 3
    · rw [h3]; split_ifs <;> omega
    -- the points outside of `A`
    set O := (tri a b D e).filter fun p => p ∉ A with hO
    have hc : n (hx a b e) + O.card = 3 := by
      simp only [hn]; rw [hT, hO, card_filter_add_card_filter_not, H.tri_card]
    by_cases hr : ∃ r, OnC a b c D g i neg r ∧ Inc r (hx a b e)
    · obtain ⟨r, r1, r2⟩ := hr
      rw [ite_eq_left (show ∃ r, OnC a b c D g i neg r ∧ Inc r (hx a b e) from ⟨r, r1, r2⟩)]
      by_cases h1 : n (hx a b e) = 1
      · obtain ⟨q, hq1, hq2⟩ := exists_mem_ne (show 1 < O.card by omega) r
        obtain ⟨q1, q2⟩ := mem_filter.1 hq1
        rw [ite_eq_left (hq p1 p2 q2 (fun h => hq2 (K.ch_uniq (K.fr_not_cvx he) (K.inc_tri.2 q1) r2 (K.on_ch h) (K.on_ch r1)))
          (K.inc_tri.2 q1))]
        omega
      · omega
    · obtain ⟨q, hq1⟩ := card_pos.1 (show 0 < O.card by omega)
      obtain ⟨q1, q2⟩ := mem_filter.1 hq1
      rw [ite_eq_left (hq p1 p2 q2 (fun h => hr ⟨q, h, K.inc_tri.2 q1⟩) (K.inc_tri.2 q1))]
      omega
  have s1 := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at s1
  -- the four sums
  have e1 : ∑ h ∈ F, n h = ∑ p ∈ A, (F.filter fun h => Inc p h).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : G ⧸ D) (h : G ⧸ Subgroup.closure {a, b}) => Inc p h)).symm
  have e2 : ∑ h ∈ F, (if Q h then 4 else 0) ≤ 4 * crP a b c D g i neg A := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ (card_le_card fun h hh => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hh
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2, h2⟩
  have e3 : 6 * ∑ h ∈ F, (n h - 1) ≤ Tiling.X a b D A := by
    have h1 : Tiling.X a b D A = ∑ h : G ⧸ Subgroup.closure {a, b}, 6 * (n h - 1) := by
      unfold Tiling.X
      rw [← sum_fiberwise_of_maps_to (g := fun e : G => hx a b e) (t := univ) fun _ _ => mem_univ _]
      refine sum_congr rfl fun h _ => ?_
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
      rw [← six_of H e, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx' => ?_
      have h2 := (mem_filter.1 hx').2
      simp only [hn]
      rw [show ((e : G) : G ⧸ Subgroup.closure {a, b}) = hx a b x from h2.symm]
      congr 2; ext p; simp only [mem_filter, K.inc_tri]; tauto
    rw [h1, mul_sum]
    exact sum_le_sum_of_subset (subset_univ _)
  have e4 : ∑ h ∈ F, (if (∃ r, OnC a b c D g i neg r ∧ Inc r h) then n h else 0) ≤ ∑ p ∈ A, (iC a b c D g i neg p).card := by
    have e6 : ∑ h ∈ F', n h = ∑ p ∈ A, (F'.filter fun h => Inc p h).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : G ⧸ D) (h : G ⧸ Subgroup.closure {a, b}) => Inc p h)).symm
    rw [← sum_filter, ← hF', e6]
    refine sum_le_sum fun p hp => ?_
    refine (card_le_card fun h hh => ?_).trans (card_image_le (f := fun x => hx a b x))
    obtain ⟨h1, h2⟩ := mem_filter.1 hh
    obtain ⟨h3, r, r1, r2⟩ := mem_filter.1 h1
    obtain ⟨-, e, rfl, he⟩ := mem_filter.1 h3
    obtain ⟨x, x1, x2, x3⟩ := stp H h2 r2 (by rintro rfl; exact hA _ hp r1)
    exact mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, x1, K.fr_hx x2 he, x3 ▸ r1⟩, x2⟩
  have e5 : (4 * orderOf (c * b) - 5) * A.card + ∑ p ∈ A, (iC a b c D g i neg p).card ≤
      4 * ∑ p ∈ A, (F.filter fun h => Inc p h).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h1 := free_deg K (hA p hp) hw
    have h2 := (table K hw (hA p hp)).1
    have h3 := K.hm
    rw [← hF] at h1
    omega
  rw [e1] at s1
  omega

end SmallM
