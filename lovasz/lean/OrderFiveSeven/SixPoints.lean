import OrderFiveSeven.SixLoop
import NormalLift.Loops

/-! The six points of the closed walk `(abacac)² = 1`: they are different, and only two triples have two of them and one
other point. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (X : Odd3 χ a b c)

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "𝕋" => (Subgroup.closure {a, b} : Subgroup G)

lemma tri_T (O : OkS a b c 7 7) (H : Pts a b c 𝔻) (g : G) {y : G} (hy : y ∈ 𝕋) : tri a b 𝔻 (g * y) = tri a b 𝔻 g := by
  induction hy using Subgroup.closure_induction_right with
  | one => rw [mul_one]
  | mul_right x _ y hy h =>
    rw [← mul_assoc]
    rcases hy with rfl | rfl
    · rw [H.tri_a, h]
    · rw [H.tri_b, h]
  | mul_inv_cancel x _ y hy h =>
    rw [← mul_assoc]
    rcases hy with rfl | rfl
    · rw [inv_eq_of_mul_eq_one_left O.I.a2, H.tri_a, h]
    · rw [inv_eq_of_mul_eq_one_left O.I.b2, H.tri_b, h]

/-- the six points -/
noncomputable def sixPts (a b c : G) : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G)) := (range 6).image fun i => ((ev a b c (sixPt i) : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G))

omit [Fintype G] in
lemma mem_sixPts {p : G ⧸ 𝔻} : p ∈ sixPts a b c ↔ ∃ i < 6, ((ev a b c (sixPt i) : G) : G ⧸ 𝔻) = p := by
  simp only [sixPts, mem_image, mem_range]

/-- the numbers of the first elements of the four triples -/
def sixT (i : ℕ) : Prop := i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5

variable (hw : ev a b c sixW = 1) (C : SixC)

omit [Fintype G] in
lemma sixE_T (O : OkS a b c 7 7) (hw : ev a b c sixW = 1) {i j y : ℕ} (h : (i, j, y) ∈ sixE) :
    ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * (ev a b c (sixPt i) * ev a b c (dw y)) ∈ 𝕋 := by
  have ma : a ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have mb : b ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have I := O.I
  have e0 : ev a b c (dw 0) = 1 := by simp [ev_dw]
  have e1 : ev a b c (dw 1) = b := by simp [ev_dw]
  simp only [sixE, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨0, Or.inl rfl, by rw [e0, mul_one, inv_mul_cancel]; exact one_mem _⟩
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [e0, mul_one]; simpa [sixPt, sixWs, ev_cons] using mul_mem ma mb
  · exact ⟨2, Or.inr (Or.inl rfl), by rw [e0, mul_one, inv_mul_cancel]; exact one_mem _⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), by rw [e0, mul_one, inv_mul_cancel]; exact one_mem _⟩
  · refine ⟨3, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    have : (ev a b c (sixPt 3))⁻¹ * (ev a b c (sixPt 4) * ev a b c (dw 0)) = a * b := by
      rw [e0]; simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2]; group
    rw [this]; exact mul_mem ma mb
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [e1]; simpa [sixPt, sixWs, ev_cons] using mb
  · refine ⟨5, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    have h1 : ev a b c (sixPt 5) * (a * c) = 1 := by
      rw [← hw]; simp only [sixW, sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one]
    have h2 : ev a b c (dw 13) = c := by
      have h3 : (b * c) ^ 7 = 1 := by rw [← O.hm]; exact pow_orderOf_eq_one _
      have h4 : ev a b c (dw 13) = (b * c) ^ 6 * b := by rw [ev_dw]; simp
      rw [h4]
      have h5 : (b * c) ^ 6 * b * c = 1 := by rw [mul_assoc, ← pow_succ, h3]
      exact (eq_inv_of_mul_eq_one_left h5).trans (inv_eq_of_mul_eq_one_left I.c2)
    rw [h2, inv_eq_of_mul_eq_one_right h1]
    have : a * c * (ev a b c (sixPt 0) * c) = a := by simp [sixPt, sixWs, mul_assoc, I.c2]
    rw [this]; exact ma
  · refine ⟨3, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rw [e1, inv_mul_cancel_left]; exact mb

include O X hw C

lemma edge_T {h : G} (h1 : (h : G ⧸ 𝔻) ∈ sixPts a b c) (h2 : ((h * a : G) : G ⧸ 𝔻) ∈ sixPts a b c) (hne : (h : G ⧸ 𝔻) ≠ (h * a : G)) :
    ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * h ∈ 𝕋 := by
  have ma : a ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have key : ∀ (h : G) (i j : ℕ), j < 6 → i < j → ((ev a b c (sixPt i) : G) : G ⧸ 𝔻) = h →
      ((ev a b c (sixPt j) : G) : G ⧸ 𝔻) = (h * a : G) → ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * h ∈ 𝕋 := by
    intro h i j hj hij h1 h2
    obtain ⟨y, hy, e⟩ := exists_dw O.I (by rw [O.hm]; norm_num) (QuotientGroup.eq.1 h1)
    rw [O.hm] at hy
    have e' : ev a b c (sixPt i) * ev a b c (dw y) = h := by rw [e, mul_inv_cancel_left]
    have := sixE_T O hw (six_edge O X hw C hj hij hy (by rw [e']; exact h2.symm))
    rwa [e'] at this
  obtain ⟨i, hi, e1⟩ := mem_sixPts.1 h1
  obtain ⟨j, hj, e2⟩ := mem_sixPts.1 h2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key h i j hj hij e1 e2
  · exact (hne (e1.symm.trans e2)).elim
  · obtain ⟨e, he, h3⟩ := key (h * a) j i hi hij e2 (by rw [e1, mul_assoc, O.I.a2, mul_one])
    refine ⟨e, he, ?_⟩
    have := mul_mem h3 ma
    rwa [mul_assoc, mul_assoc h, O.I.a2, mul_one] at this

lemma two_T (H : Pts a b c 𝔻) {g : G} (hg : g ∈ twoZ (tri a b 𝔻) (sixPts a b c)) :
    ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * g ∈ 𝕋 := by
  have ma : a ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have mb : b ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have pb : ∀ g : G, ((g * b : G) : G ⧸ 𝔻) = g := fun g =>
    QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))
  have ba : ∀ g : G, ((g * a * b * a : G) : G ⧸ 𝔻) = (g * b * a : G) := fun g => by
    rw [show g * a * b * a = g * b * a * b by rw [mul_assoc g, mul_assoc g, mul_assoc g, mul_assoc g, H.braid], pb]
  rw [mem_twoZ'] at hg
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hg
  obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
  obtain ⟨hq, hqZ⟩ := mem_filter.1 hq
  have c1 : (g : G ⧸ 𝔻) ∈ sixPts a b c → ((g * a : G) : G ⧸ 𝔻) ∈ sixPts a b c → ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * g ∈ 𝕋 :=
    fun h1 h2 => edge_T O X hw C h1 h2 (H.ne1 g)
  have c2 : (g : G ⧸ 𝔻) ∈ sixPts a b c → ((g * b * a : G) : G ⧸ 𝔻) ∈ sixPts a b c → ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * g ∈ 𝕋 := by
    intro h1 h2
    obtain ⟨e, he, h⟩ := edge_T O X hw C (h := g * b) (by rwa [pb]) h2 (H.ne1 _)
    refine ⟨e, he, ?_⟩
    have := mul_mem h mb
    rwa [mul_assoc, mul_assoc g, O.I.b2, mul_one] at this
  have c3 : ((g * a : G) : G ⧸ 𝔻) ∈ sixPts a b c → ((g * b * a : G) : G ⧸ 𝔻) ∈ sixPts a b c → ∃ e, sixT e ∧ (ev a b c (sixPt e))⁻¹ * g ∈ 𝕋 := by
    intro h1 h2
    obtain ⟨e, he, h⟩ := edge_T O X hw C (h := g * a * b) (by rwa [pb]) (by rwa [ba]) (H.ne1 _)
    refine ⟨e, he, ?_⟩
    have := mul_mem (mul_mem h mb) ma
    rwa [mul_assoc, mul_assoc, mul_assoc (g * a), ← mul_assoc b, O.I.b2, one_mul, mul_assoc g, O.I.a2, mul_one] at this
  simp only [tri, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  exacts [(hpq rfl).elim, c1 hpZ hqZ, c2 hpZ hqZ, c1 hqZ hpZ, (hpq rfl).elim, c3 hpZ hqZ, c2 hqZ hpZ, c3 hqZ hpZ, (hpq rfl).elim]

/-- at most four triples have two of the six points -/
lemma two_card (H : Pts a b c 𝔻) : (twoZ (tri a b 𝔻) (sixPts a b c)).card ≤ 24 := by
  have I := O.I
  have hcT : Nat.card 𝕋 = 6 := by
    have := PathTheorem.card_dihedral (a := c) (b := a) (c := b) ⟨I.c2, I.a2, I.b2, I.c1, I.a1, I.b1, I.ac.symm, I.bc.symm, I.ab⟩
    rw [this, orderOf_eq_prime O.h3 fun h => I.ab (mul_eq_one_iff_eq_inv.1 h |>.trans (inv_eq_of_mul_eq_one_left I.b2))]
  have h1 : twoZ (tri a b 𝔻) (sixPts a b c) ⊆ (({0, 2, 3, 5} : Finset ℕ) ×ˢ (univ.filter fun y : G => y ∈ 𝕋)).image fun x => ev a b c (sixPt x.1) * x.2 := by
    intro g hg
    obtain ⟨e, he, h⟩ := two_T O X hw C H hg
    refine mem_image.2 ⟨(e, (ev a b c (sixPt e))⁻¹ * g), mem_product.2 ⟨?_, mem_filter.2 ⟨mem_univ _, h⟩⟩, mul_inv_cancel_left _ _⟩
    rcases he with rfl | rfl | rfl | rfl <;> simp
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [card_product, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change 4 * Nat.card 𝕋 ≤ 24
  rw [hcT]

/-- **The six points.** -/
theorem six_points (H : Pts a b c 𝔻) : SixZ a b 𝔻 (sixPts a b c) (ev a b c (sixPt 6) : G) (ev a b c (sixPt 7) : G) := by
  have I := O.I
  have pb : ∀ g : G, ((g * b : G) : G ⧸ 𝔻) = g := fun g => QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))
  have pc : ∀ g : G, ((g * c : G) : G ⧸ 𝔻) = g := fun g => QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))
  have hP : ∀ i < 6, ((ev a b c (sixPt i) : G) : G ⧸ 𝔻) ∈ sixPts a b c := fun i hi => mem_sixPts.2 ⟨i, hi, rfl⟩
  have out : ∀ j, 6 ≤ j → j < 8 → ((ev a b c (sixPt j) : G) : G ⧸ 𝔻) ∉ sixPts a b c := by
    intro j h1 h2 h
    obtain ⟨i, hi, h⟩ := mem_sixPts.1 h
    exact six_ne O X hw C h2 (by omega) h
  have u6 : ev a b c (sixPt 6) = ev a b c (sixPt 2) * b * a := by
    simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one]
  have u7 : ev a b c (sixPt 7) = ev a b c (sixPt 5) * b * a := by
    simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one]
  have v3 : ev a b c (sixPt 3) = ev a b c (sixPt 2) * a * c := by
    simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one]
  have v0 : (1 : G) = ev a b c (sixPt 5) * a * c := by
    rw [← hw]; simp only [sixW, sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one]
  have v1 : ev a b c (sixPt 1) = ev a b c (sixPt 0) * a * b := by
    simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one, one_mul]
  have v4 : ev a b c (sixPt 4) = ev a b c (sixPt 3) * a * b := by
    simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one, one_mul]
  have v2 : ev a b c (sixPt 2) = ev a b c (sixPt 0) * b * a * b * c := by
    have : ev a b c (sixPt 2) = a * b * a * c := by
      simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one, one_mul]
    rw [this, H.braid]; simp [sixPt, sixWs, mul_assoc]
  have v5 : ev a b c (sixPt 5) = ev a b c (sixPt 3) * b * a * b * c := by
    have : ev a b c (sixPt 5) = ev a b c (sixPt 3) * (a * b * a) * c := by
      simp only [sixPt, sixWs, List.getD_cons_succ, List.getD_cons_zero, ev_cons, ev_nil, let0, let1, let2, mul_assoc, mul_one, one_mul]
    rw [this, H.braid]; simp only [mul_assoc]
  have z0 : ((ev a b c (sixPt 0) : G) : G ⧸ 𝔻) = ((1 : G) : G ⧸ 𝔻) := by simp [sixPt, sixWs]
  -- the points of the four triples
  have t0 : ∀ p ∈ tri a b 𝔻 (ev a b c (sixPt 0)), p ∈ sixPts a b c := by
    intro p hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hP 0 (by norm_num)
    · have := hP 1 (by norm_num); rwa [v1, pb] at this
    · have := hP 2 (by norm_num); rwa [v2, pc, pb] at this
  have t3 : ∀ p ∈ tri a b 𝔻 (ev a b c (sixPt 3)), p ∈ sixPts a b c := by
    intro p hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hP 3 (by norm_num)
    · have := hP 4 (by norm_num); rwa [v4, pb] at this
    · have := hP 5 (by norm_num); rwa [v5, pc, pb] at this
  have t2 : ∀ p ∈ tri a b 𝔻 (ev a b c (sixPt 2)), p ∈ sixPts a b c ∨ p = (ev a b c (sixPt 6) : G) := by
    intro p hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (hP 2 (by norm_num))
    · have := hP 3 (by norm_num); rw [v3, pc] at this; exact Or.inl this
    · exact Or.inr (by rw [u6])
  have t5 : ∀ p ∈ tri a b 𝔻 (ev a b c (sixPt 5)), p ∈ sixPts a b c ∨ p = (ev a b c (sixPt 7) : G) := by
    intro p hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (hP 5 (by norm_num))
    · have := hP 0 (by norm_num); rw [z0, v0, pc] at this; exact Or.inl this
    · exact Or.inr (by rw [u7])
  have hne : ((ev a b c (sixPt 6) : G) : G ⧸ 𝔻) ≠ (ev a b c (sixPt 7) : G) := six_ne O X hw C (by norm_num) (by norm_num)
  have hT : ∀ {e g : G}, e⁻¹ * g ∈ 𝕋 → tri a b 𝔻 g = tri a b 𝔻 e := fun {e g} h => by
    rw [← tri_T O H e h, mul_inv_cancel_left]
  have hcT : Nat.card 𝕋 = 6 := by
    have := PathTheorem.card_dihedral (a := c) (b := a) (c := b) ⟨I.c2, I.a2, I.b2, I.c1, I.a1, I.b1, I.ac.symm, I.bc.symm, I.ab⟩
    rw [this, orderOf_eq_prime O.h3 fun h => I.ab (mul_eq_one_iff_eq_inv.1 h |>.trans (inv_eq_of_mul_eq_one_left I.b2))]
  have cc : ∀ (e : G) (w : G ⧸ 𝔻), e ∈ pairAt a b 𝔻 (sixPts a b c) w → (∀ g ∈ pairAt a b 𝔻 (sixPts a b c) w, e⁻¹ * g ∈ 𝕋) →
      (pairAt a b 𝔻 (sixPts a b c) w).card = 6 := by
    intro e w he h
    rw [← hcT, Nat.card_eq_fintype_card, Fintype.card_subtype]
    symm
    refine card_bij (fun y _ => e * y) (fun y hy => ?_) (fun _ _ _ _ h => mul_left_cancel h) fun g hg =>
      ⟨e⁻¹ * g, mem_filter.2 ⟨mem_univ _, h g hg⟩, mul_inv_cancel_left _ _⟩
    rw [mem_pairAt, mem_twoZ'] at he ⊢
    rw [tri_T O H e (mem_filter.1 hy).2]; exact he
  have tm1 : ∀ g : G, (g : G ⧸ 𝔻) ∈ tri a b 𝔻 g := fun g => by simp [tri]
  have tm2 : ∀ g : G, ((g * a : G) : G ⧸ 𝔻) ∈ tri a b 𝔻 g := fun g => by simp [tri]
  have tm3 : ∀ g : G, ((g * b * a : G) : G ⧸ 𝔻) ∈ tri a b 𝔻 g := fun g => by simp [tri]
  have tw : ∀ e : G, (e : G ⧸ 𝔻) ∈ sixPts a b c → ((e * a : G) : G ⧸ 𝔻) ∈ sixPts a b c → e ∈ twoZ (tri a b 𝔻) (sixPts a b c) := by
    intro e h1 h2
    rw [mem_twoZ', ← card_pair (H.ne1 e)]
    refine card_le_card fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨tm1 e, h1⟩
    · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨tm2 e, h2⟩
  have two : ∀ g ∈ twoZ (tri a b 𝔻) (sixPts a b c), ∀ p ∈ tri a b 𝔻 g, p ∉ sixPts a b c →
      (p = (ev a b c (sixPt 6) : G) ∧ (ev a b c (sixPt 2))⁻¹ * g ∈ 𝕋) ∨ (p = (ev a b c (sixPt 7) : G) ∧ (ev a b c (sixPt 5))⁻¹ * g ∈ 𝕋) := by
    intro g hg p hp hpZ
    obtain ⟨e, he, h⟩ := two_T O X hw C H hg
    rw [hT h] at hp
    rcases he with rfl | rfl | rfl | rfl
    · exact (hpZ (t0 p hp)).elim
    · exact Or.inl ⟨(t2 p hp).resolve_left hpZ, h⟩
    · exact (hpZ (t3 p hp)).elim
    · exact Or.inr ⟨(t5 p hp).resolve_left hpZ, h⟩
  refine ⟨?_, out 6 le_rfl (by norm_num), out 7 (by norm_num) (by norm_num), hne, ?_, ?_, fun g hg p hp h => (two g hg p hp h).imp And.left And.left⟩
  · rw [sixPts, card_image_of_injOn, card_range]
    intro i hi j hj h
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (six_ne O X hw C (by omega) h' h).elim
    · exact h'
    · exact (six_ne O X hw C (by omega) h' h.symm).elim
  · refine cc (ev a b c (sixPt 2)) _ (mem_pairAt.2 ⟨tw _ (hP 2 (by norm_num)) ?_, by rw [u6]; exact tm3 _⟩) fun g hg => ?_
    · have := hP 3 (by norm_num); rwa [v3, pc] at this
    · obtain ⟨h1, h2⟩ := mem_pairAt.1 hg
      exact ((two g h1 _ h2 (out 6 le_rfl (by norm_num))).resolve_right fun h => hne h.1).2
  · refine cc (ev a b c (sixPt 5)) _ (mem_pairAt.2 ⟨tw _ (hP 5 (by norm_num)) ?_, by rw [u7]; exact tm3 _⟩) fun g hg => ?_
    · have := hP 0 (by norm_num); rwa [z0, v0, pc] at this
    · obtain ⟨h1, h2⟩ := mem_pairAt.1 hg
      exact ((two g h1 _ h2 (out 7 (by norm_num) (by norm_num))).resolve_left fun h => hne h.1.symm).2

end OrderFiveSeven
