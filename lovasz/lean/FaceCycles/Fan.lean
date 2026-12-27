import FaceCycles.Merged
import FaceOverlap.Group

/-! The umbrellas around the cosets of `D = ⟨b, c⟩`, when `D` and `aDa` share a reflection. -/

namespace FaceCycles

universe u

open Finset HardCase
open FaceAny (Arc arc_out not_separated)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G]

/-- the subgroup of `D` that moves a neighbour of the point `D` along its umbrella -/
def turn (a b : G) (D : Subgroup G) : Subgroup G := Subgroup.closure ({b} ∪ {x | x ∈ D ∧ a * x * a ∈ D})

/-- Two neighbours `D` and `aD` lie on two triples only, with third points `baD` and `rbaD`, and there are at most
two umbrellas. -/
structure Fan (a b : G) (D : Subgroup G) (r : G) : Prop where
  mem : r ∈ D
  mem' : a * r * a ∈ D
  third : ∀ x ∈ D, a * x * a ∈ D → ((x * b * a : G) : G ⧸ D) = (b * a : G) ∨ ((x * b * a : G) : G ⧸ D) = (r * b * a : G)
  index : ∀ x ∈ D, ∀ y ∈ D, x ∉ turn a b D → y ∉ turn a b D → x⁻¹ * y ∈ turn a b D

variable {a b c : G} {D : Subgroup G} {r : G}

lemma turn_b : b ∈ turn a b D := Subgroup.subset_closure (Or.inl rfl)
lemma turn_lap {x : G} (h : x ∈ D) (h' : a * x * a ∈ D) : x ∈ turn a b D := Subgroup.subset_closure (Or.inr ⟨h, h'⟩)

/-- the triples with their points in order -/
def Lk (a b : G) (D : Subgroup G) (p q s : G ⧸ D) : Prop :=
  ∃ g : G, (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) = q ∧ ((g * b * a : G) : G ⧸ D) = s

/-- the umbrella of `q` at `p` -/
noncomputable def uu (a b : G) (D : Subgroup G) (p q : G ⧸ D) : Bool :=
  decide (∃ x ∈ turn a b D, ((p.out * x * a : G) : G ⧸ D) = q)

section
variable (H : Pts a b c D)
include H

lemma turn_le : turn a b D ≤ D := by
  rw [turn, Subgroup.closure_le]
  rintro x (rfl | h)
  · exact H.b_mem
  · exact h.1

lemma ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2

/-- equal neighbours -/
lemma nb_eq {g x y : G} : ((g * x * a : G) : G ⧸ D) = (g * y * a : G) ↔ a * (x⁻¹ * y) * a ∈ D := by
  rw [QuotientGroup.eq, show (g * x * a)⁻¹ * (g * y * a) = a⁻¹ * (x⁻¹ * y) * a by group, ia H]

omit H in
lemma arc_rep {p q : G ⧸ D} (h : Arc a D p q) : ∃ x ∈ D, ((p.out * x * a : G) : G ⧸ D) = q := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨p.out⁻¹ * g, QuotientGroup.eq.1 ((QuotientGroup.out_eq' p).trans h1.symm), ?_⟩
  rw [mul_inv_cancel_left]; exact h2

lemma uu_iff {p : G ⧸ D} {y : G} (hy : y ∈ D) : uu a b D p ((p.out * y * a : G) : G ⧸ D) = true ↔ y ∈ turn a b D := by
  rw [uu, decide_eq_true_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    have := (turn a b D).mul_mem hx (turn_lap (D.mul_mem (D.inv_mem (turn_le H hx)) hy) ((nb_eq H).1 h))
    rwa [mul_inv_cancel_left] at this
  · intro h; exact ⟨y, h, rfl⟩

omit H in
lemma lk_arc {p q : G ⧸ D} : (∃ s, Lk a b D p q s) ↔ Arc a D p q :=
  ⟨fun ⟨_, g, h1, h2, _⟩ => ⟨g, h1, h2⟩, fun ⟨g, h1, h2⟩ => ⟨_, g, h1, h2, rfl⟩⟩

lemma lk_swap {p q s : G ⧸ D} (h : Lk a b D p q s) : Lk a b D q p s := by
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g * a, h2, by rwa [H.aa], ?_⟩
  rw [H.paba]; exact h3

lemma lk_sym {p q s : G ⧸ D} (h : Lk a b D p q s) : Lk a b D p s q := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g * b, by rwa [H.pb], h3, by rwa [H.bb]⟩

/-- the third points of a triple -/
lemma lk_third (F : Fan a b D r) {g : G} {s : G ⧸ D} (h : Lk a b D g (g * a : G) s) :
    s = (g * b * a : G) ∨ s = (g * r * b * a : G) := by
  obtain ⟨h', h1, h2, rfl⟩ := h
  have k1 : g⁻¹ * h' ∈ D := QuotientGroup.eq.1 h1.symm
  have k2 : a * (g⁻¹ * h') * a ∈ D := by
    have := QuotientGroup.eq.1 h2.symm
    rwa [show (g * a)⁻¹ * (h' * a) = a⁻¹ * (g⁻¹ * h') * a by group, ia H] at this
  have e : ∀ z : G, ((g * z : G) : G ⧸ D) = g • ((z : G) : G ⧸ D) := fun _ => rfl
  have e1 : h' * b * a = g * (g⁻¹ * h' * b * a) := by group
  rcases F.third _ k1 k2 with h | h
  · left; rw [e1, e, h, ← e, mul_assoc]
  · right; rw [e1, e, h, ← e]; simp only [mul_assoc]

lemma lk_r (F : Fan a b D r) (g : G) : Lk a b D g (g * a : G) (g * r * b * a : G) := by
  refine ⟨g * r, QuotientGroup.mk_mul_of_mem g F.mem, ?_, rfl⟩
  rw [QuotientGroup.eq, show (g * r * a)⁻¹ * (g * a) = (a⁻¹ * r * a)⁻¹ by group, ia H]
  exact D.inv_mem F.mem'

lemma uu_cls {p q s : G ⧸ D} (h : Lk a b D p q s) : uu a b D p q = uu a b D p s := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have hy : p.out⁻¹ * g ∈ D := QuotientGroup.eq.1 ((QuotientGroup.out_eq' p).trans h1.symm)
  have e1 : q = ((p.out * (p.out⁻¹ * g) * a : G) : G ⧸ D) := by rw [mul_inv_cancel_left]; exact h2.symm
  have e2 : s = ((p.out * (p.out⁻¹ * g * b) * a : G) : G ⧸ D) := by
    rw [← h3]; congr 1; group
  rw [Bool.eq_iff_iff, e1, e2, uu_iff H hy, uu_iff H (D.mul_mem hy H.b_mem)]
  exact ((turn a b D).mul_mem_cancel_right turn_b).symm

lemma uu_conn (F : Fan a b D r) {p q : G ⧸ D} (R : Finset (G ⧸ D)) (hq : Arc a D p q)
    (hR : ∀ y z, Lk a b D p y z → y ∈ R → z ∈ R) (hqR : q ∈ R) (q' : G ⧸ D) (hq' : Arc a D p q')
    (hu : uu a b D p q' = uu a b D p q) : q' ∈ R := by
  obtain ⟨x, hx, rfl⟩ := arc_rep hq
  obtain ⟨y, hy, rfl⟩ := arc_rep hq'
  have hm : x⁻¹ * y ∈ turn a b D := by
    rw [Bool.eq_iff_iff, uu_iff H hx, uu_iff H hy] at hu
    by_cases h : x ∈ turn a b D
    · exact (turn a b D).mul_mem ((turn a b D).inv_mem h) (hu.2 h)
    · exact F.index x hx y hy h fun h' => h (hu.1 h')
  have key : ∀ w ∈ turn a b D, ∀ x ∈ D, (((p.out * x * a : G) : G ⧸ D) ∈ R ↔ ((p.out * (x * w) * a : G) : G ⧸ D) ∈ R) := by
    intro w hw
    have hD : turn a b D ≤ D := turn_le H
    unfold turn at hw hD
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      intro x hx
      rcases hw with rfl | ⟨h1, h2⟩
      · have e : Lk a w D p (p.out * x * a : G) (p.out * (x * w) * a : G) :=
          ⟨p.out * x, by rw [QuotientGroup.mk_mul_of_mem _ hx]; exact QuotientGroup.out_eq' p, rfl, by rw [mul_assoc p.out]⟩
        exact ⟨hR _ _ e, hR _ _ (lk_sym H e)⟩
      · rw [(nb_eq H (g := p.out) (x := x) (y := x * w)).2 (by rwa [inv_mul_cancel_left])]
    | one => intro x _; rw [mul_one]
    | mul v w hv hw h1 h2 => intro x hx; rw [h1 x hx, h2 _ (D.mul_mem hx (hD hv)), mul_assoc x v w]
    | inv w hw h => intro x hx; rw [h _ (D.mul_mem hx (D.inv_mem (hD hw))), inv_mul_cancel_right]
  have := (key _ hm x hx).1 hqR
  rwa [mul_inv_cancel_left] at this

variable [Fintype G]

/-- umbrellas have the same size -/
lemma uu_half (F : Fan a b D r) {p q : G ⧸ D} (hq : Arc a D p q) :
    (nbrs a D).ncard ≤ 2 * (univ.filter fun q' => Arc a D p q' ∧ uu a b D p q' = uu a b D p q).card := by
  have hsum : (univ.filter fun q' => Arc a D p q' ∧ uu a b D p q' = true).card +
      (univ.filter fun q' => Arc a D p q' ∧ uu a b D p q' = false).card = (nbrs a D).ncard := by
    rw [← arc_out (a := a) p, ← card_union_of_disjoint (disjoint_filter.2 fun _ _ h h' => by simp [h.2] at h')]
    congr 1; ext q'
    simp only [mem_union, mem_filter, mem_univ, true_and]
    cases uu a b D p q' <;> simp
  by_cases ht : ∃ t ∈ D, t ∉ turn a b D
  · obtain ⟨t, ht, ht'⟩ := ht
    have hle : ∀ i, (univ.filter fun q' => Arc a D p q' ∧ uu a b D p q' = i).card ≤
        (univ.filter fun q' => Arc a D p q' ∧ uu a b D p q' = !i).card := fun i => by
      refine card_le_card_of_injOn (fun q' => (p.out * t * p.out⁻¹) • q') (fun q' h => ?_)
        fun _ _ _ _ h => MulAction.injective _ h
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 h)
      obtain ⟨x, hx, rfl⟩ := arc_rep h1
      have e : (p.out * t * p.out⁻¹) • ((p.out * x * a : G) : G ⧸ D) = ((p.out * (t * x) * a : G) : G ⧸ D) := by
        change ((p.out * t * p.out⁻¹ * (p.out * x * a) : G) : G ⧸ D) = _
        congr 1; group
      simp only [e]
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨p.out * (t * x), ?_, rfl⟩, ?_⟩)
      · rw [QuotientGroup.mk_mul_of_mem _ (D.mul_mem ht hx)]; exact QuotientGroup.out_eq' p
      · have k1 := uu_iff (p := p) H hx
        have k2 := uu_iff (p := p) H (D.mul_mem ht hx)
        have k3 : t * x ∈ turn a b D ↔ x ∉ turn a b D := by
          constructor
          · intro h h'
            exact ht' (by simpa using (turn a b D).mul_mem h ((turn a b D).inv_mem h'))
          · intro h
            have := F.index t⁻¹ (D.inv_mem ht) x hx (fun h' => ht' (by simpa using (turn a b D).inv_mem h')) h
            rwa [inv_inv] at this
        rw [h2] at k1
        rw [k3, ← k1] at k2
        cases i
        · simpa using k2
        · simpa using k2
    have h1 := hle true
    have h2 := hle false
    simp only [Bool.not_true, Bool.not_false] at h1 h2
    cases uu a b D p q <;> omega
  · push Not at ht
    have : ∀ q', Arc a D p q' → uu a b D p q' = true := fun q' h => by
      obtain ⟨x, hx, rfl⟩ := arc_rep h
      exact (uu_iff H hx).2 (ht x hx)
    rw [← arc_out (a := a) p, this q hq]
    refine (card_le_card fun q' h => ?_).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    have h := (mem_filter.1 h).2
    exact mem_filter.2 ⟨mem_univ _, h, this q' h⟩

/-- the two third points differ -/
lemma third_ne (F : Fan a b D r) (hd : 5 ≤ (nbrs a D).ncard) (g : G) :
    ((g * b * a : G) : G ⧸ D) ≠ (g * r * b * a : G) := by
  intro e
  have e1 : ((b * a : G) : G ⧸ D) = (r * b * a : G) := by
    have := congrArg (fun p => g⁻¹ • p) e
    simpa only [Pts.smul_mk, mul_assoc, inv_mul_cancel_left] using this
  have h1 : a * (b * r * b) * a ∈ D := by
    have := QuotientGroup.eq.1 e1
    rwa [show (b * a)⁻¹ * (r * b * a) = a⁻¹ * (b⁻¹ * r * b) * a by group, ia H, inv_eq_of_mul_eq_one_left H.b2] at this
  have hq : Arc a D ((1 : G) : G ⧸ D) (a : G) := ⟨1, rfl, by rw [one_mul]⟩
  have key : ∀ y z, Lk a b D ((1 : G) : G ⧸ D) y z → y ∈ ({((a : G) : G ⧸ D), ((b * a : G) : G ⧸ D)} : Finset _) →
      z ∈ ({((a : G) : G ⧸ D), ((b * a : G) : G ⧸ D)} : Finset _) := by
    intro y z hl hy
    simp only [mem_insert, mem_singleton] at hy ⊢
    rcases hy with rfl | rfl
    · have := lk_third H F (g := 1) (s := z) (by simpa using hl)
      simp only [one_mul] at this
      rw [← e1] at this
      right; tauto
    · left
      have h3 : ((1 : G) : G ⧸ D) = (b : G) := QuotientGroup.eq.2 (by simpa using H.b_mem)
      have := lk_third H F (g := b) (s := z) (by rw [← h3]; exact hl)
      have h4 : ((b * b * a : G) : G ⧸ D) = a := by rw [H.b2, one_mul]
      have h5 : ((b * r * b * a : G) : G ⧸ D) = a := by
        rw [eq_comm, QuotientGroup.eq, ia H, ← mul_assoc a (b * r * b) a]; exact h1
      rw [h4, h5] at this
      tauto
  have h2 := (uu_half H F hq).trans (Nat.mul_le_mul_left 2 (card_le_card fun q' hq' => ?_))
    (c := 2 * ({((a : G) : G ⧸ D), ((b * a : G) : G ⧸ D)} : Finset _).card)
  · have := card_le_two (a := ((a : G) : G ⧸ D)) (b := ((b * a : G) : G ⧸ D)); omega
  · obtain ⟨-, a1, a2⟩ := mem_filter.1 hq'
    exact uu_conn H F _ hq key (by simp) q' a1 a2

/-- **The umbrellas of a group.** -/
noncomputable def umb (F : Fan a b D r) (hd : 5 ≤ (nbrs a D).ncard) : Umb (G ⧸ D) (nbrs a D).ncard where
  L := Lk a b D
  u := uu a b D
  rot h := lk_sym H (lk_swap H h)
  sym h := lk_sym H h
  ne := by rintro _ _ _ ⟨g, rfl, rfl, -⟩; exact H.ne1 g
  two := by
    rintro _ _ _ ⟨g, rfl, rfl, -⟩
    refine card_eq_two.2 ⟨_, _, third_ne H F hd g, ?_⟩
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨lk_third H F, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨g, rfl, rfl, rfl⟩
    · exact lk_r H F g
  deg p := by simp only [lk_arc]; exact arc_out p
  cls h := uu_cls H h
  conn R hq hR hqR q' hq' hu := uu_conn H F R ((lk_arc).1 hq) hR hqR q' ((lk_arc).1 hq') hu
  half hq := by simp only [lk_arc]; exact uu_half H F ((lk_arc).1 hq)
  sep T p hT hp hp' := by
    simp only [lk_arc] at hp' ⊢
    by_contra h
    push Not at h
    obtain ⟨g, h1, h2, h3⟩ := not_separated H h hT ⟨p, hp, fun h => by
      obtain ⟨-, -, t, ht, h4⟩ := mem_filter.1 h; exact hp' t ht h4⟩
    exact h3 (mem_filter.2 ⟨mem_univ _, h2, _, h1, g, rfl, rfl⟩)

/-- a normal form with the points of `Z` in one part as a normal form over the umbrellas -/
noncomputable def toBad (F : Fan a b D r) (hd : 5 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)} {s : G ⧸ D}
    {e k : ℕ}
    (N : Normal (tri a b D) e k) (hN : ∀ z ∈ Z, N.π z = N.π s) : letI := N.fin; Bad (umb H F hd) Z N.P := by
  letI := N.fin
  exact
  { π := N.π
    o := N.π s
    surj := N.surj
    hS := hN
    𝓑 := N.𝓑
    cover := by
      rintro _ _ _ ⟨g, rfl, rfl, rfl⟩ hne
      have h1 : N.π (g : G ⧸ D) ∈ (tri a b D g).image N.π := mem_image_of_mem _ (by simp [tri])
      have h2 : N.π ((g * a : G) : G ⧸ D) ∈ (tri a b D g).image N.π := mem_image_of_mem _ (by simp [tri])
      have h3 : N.π ((g * b * a : G) : G ⧸ D) ∈ (tri a b D g).image N.π := mem_image_of_mem _ (by simp [tri])
      obtain ⟨B, hB, h⟩ := N.cover g (one_lt_card.2 ⟨_, by convert h1, _, by convert h2, hne⟩)
      exact ⟨B, hB, h (by convert h1), h (by convert h2), h (by convert h3)⟩
    inter := fun {B C} hB hC X Y hne h1 h2 h3 h4 => by
      by_contra h
      have := N.inter B hB C hC h
      exact absurd (one_lt_card.2 ⟨X, mem_inter.2 ⟨h1, h3⟩, Y, mem_inter.2 ⟨h2, h4⟩, hne⟩) (by convert not_lt.2 this) }

/-- With the conditions of Theorem C' there is no normal form with the points of `Z` in one part. -/
lemma no_normal_of_fan (F : Fan a b D r) (hd : 8 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)} {s : G ⧸ D} (hs : s ∈ Z)
    (h1 : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ x ∈ turn a b D, ((g * x * a : G) : G ⧸ D) ∈ Z)
    (h2 : ∑ z ∈ Z, FaceOverlap.zeta a Z z < 2 * (nbrs a D).ncard) (N : Normal (tri a b D) 4 Z.card)
    (hN : ∀ z ∈ Z, N.π z = N.π s) : False := by
  let _ := N.fin
  refine Bad.no_bad (N := toBad H F (by omega) N hN) hd ⟨s, hs⟩ (fun z hz y hy => ?_) ?_ (by
    have := N.count; unfold Bad.Cnt; convert this; rfl)
  · have hy' : Arc a D z y := (lk_arc).1 (Umb.mem_nb.1 hy)
    obtain ⟨g, rfl, rfl⟩ := hy'
    obtain ⟨x, hx, h⟩ := h1 g hz
    refine ⟨_, h, Umb.mem_um.2 ⟨Umb.mem_nb.2 ((lk_arc).2 ⟨g * x, QuotientGroup.mk_mul_of_mem g (turn_le H hx), rfl⟩), ?_⟩⟩
    change uu a b D _ _ = uu a b D _ _
    set p : G ⧸ D := (g : G ⧸ D) with hp
    have hy : p.out⁻¹ * g ∈ D := QuotientGroup.eq.1 (QuotientGroup.out_eq' p)
    rw [show g * a = p.out * (p.out⁻¹ * g) * a by group, show g * x * a = p.out * (p.out⁻¹ * g * x) * a by group,
      Bool.eq_iff_iff, uu_iff H hy, uu_iff H (D.mul_mem hy (turn_le H hx))]
    exact (turn a b D).mul_mem_cancel_right hx
  · refine lt_of_le_of_lt (sum_le_sum fun z _ => card_le_card fun y hy => ?_) h2
    obtain ⟨h3, h4⟩ := mem_inter.1 hy
    exact mem_filter.2 ⟨h4, (lk_arc).1 (Umb.mem_nb.1 h3)⟩

/-- **Theorem C'** of `lovasz/FACE_CYCLES.md`. Let `d ≥ 8`, let `D ∩ aDa` contain a reflection `r`, and let there be
at most two umbrellas at a point. Let `Z` be a set of points, with the parity of the number of all points, so that
every umbrella at a point of `Z` contains a point of `Z`, and the points of `Z` have together less than `2d`
neighbours in `Z`. Then there is a forest of triples that joins all points to `Z`, when `Z` is merged. `Z` may have
more than `d` points. -/
theorem forest_of_fan (F : Fan a b D r) (hd : 8 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)} (hZ : Z.Nonempty)
    (hv : Even (Nat.card (G ⧸ D) + Z.card))
    (h1 : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ x ∈ turn a b D, ((g * x * a : G) : G ⧸ D) ∈ Z)
    (h2 : ∑ z ∈ Z, FaceOverlap.zeta a Z z < 2 * (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := hZ
  exact (Order4.forest_or_part' H (by convert hv) hs).resolve_right fun ⟨N, hN⟩ => no_normal_of_fan H F hd hs h1 h2 N hN

omit [Group G] [Fintype G] H in
/-- a normal form that misses more also misses less -/
lemma normal_le {V T : Type u} [Fintype V] {τ : T → Finset V} {e e' o : ℕ} (h : e' ≤ e) (N : Normal τ e o) :
    ∃ N' : Normal τ e' o, ∀ x y, N.π x = N.π y → N'.π x = N'.π y := by
  refine ⟨{ N with count := ?_ }, fun x y h => h⟩
  have := N.count
  omega

/-- **Theorem C'** of `lovasz/FACE_CYCLES.md` for the other parity: `|U|`, the number of points outside `Z`, is odd. Then
`(|U| - 1)/2` triples with at most one point in `Z` form a forest, when `Z` is merged. Two components are left. -/
theorem forest_of_fan_odd (F : Fan a b D r) (hd : 8 ≤ (nbrs a D).ncard) {Z : Finset (G ⧸ D)} (hZ : Z.Nonempty)
    (hv : Odd (Nat.card (G ⧸ D) + Z.card))
    (h1 : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ x ∈ turn a b D, ((g * x * a : G) : G ⧸ D) ∈ Z)
    (h2 : ∑ z ∈ Z, FaceOverlap.zeta a Z z < 2 * (nbrs a D).ncard) :
    ∃ S : Finset {g : G // Pts.Kept a b D Z g}, IsForest (Pts.ctri a b D Z) S ∧
      2 * S.card + Z.card + 1 = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := hZ
  obtain ⟨S, e, hS, h0, hc, N, hN⟩ := Order4.forest_and_part H hs
  refine ⟨S, hS, ?_⟩
  by_contra hne
  rw [Nat.odd_iff] at hv
  obtain ⟨M, hM⟩ := normal_le (e' := 4) (by omega) N
  exact no_normal_of_fan H F hd hs h1 h2 M fun z hz => hM z s (hN z hz)

end
end FaceCycles
#print axioms FaceCycles.forest_of_fan
#print axioms FaceCycles.forest_of_fan_odd
