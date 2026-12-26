import Zigzag.Algebra

/-! Edge cuts of the hexagon graph. A set of hexagons is a subset `A` of `G` closed under right
multiplication by `t = ax`; the edges leaving it are the `g ∈ A` with `ga ∉ A`. -/

set_option linter.unusedSectionVars false

namespace Zigzag

universe u
variable {G : Type u} [Group G] [DecidableEq G] {a x : G}

/-- A fixed-point-free involution forces even size. -/
lemma even_of_invol {α : Type*} [DecidableEq α] (A : Finset α) (σ : α → α)
    (h1 : ∀ g ∈ A, σ g ∈ A) (h2 : ∀ g ∈ A, σ (σ g) = g) (h3 : ∀ g ∈ A, σ g ≠ g) :
    2 ∣ A.card := by
  have h : ∑ _g ∈ A, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun g _ => σ g) (fun _ _ => by decide) (fun g hg _ => h3 g hg)
      (fun g hg => h1 g hg) (fun g hg => h2 g hg)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

/-- `A` is a union of hexagons. -/
def TC (a x : G) (A : Finset G) : Prop := ∀ g ∈ A, g * (a * x) ∈ A

/-- The edges from `A` to `V \ A`. -/
def cut (a : G) (V A : Finset G) : Finset G := A.filter (fun g => g * a ∈ V ∧ g * a ∉ A)

lemma mem_cut {V A : Finset G} {g : G} : g ∈ cut a V A ↔ g ∈ A ∧ g * a ∈ V ∧ g * a ∉ A := by
  simp [cut]

/-- Left translate. -/
def tr (d : G) (A : Finset G) : Finset G := A.image (fun g => d * g)

lemma mem_tr {d g : G} {A : Finset G} : g ∈ tr d A ↔ d⁻¹ * g ∈ A := by
  simp only [tr, Finset.mem_image]
  exact ⟨by rintro ⟨h, hh, rfl⟩; simpa using hh, fun h => ⟨_, h, by simp⟩⟩

lemma card_tr (d : G) (A : Finset G) : (tr d A).card = A.card :=
  Finset.card_image_of_injective _ (mul_right_injective d)

lemma tr_TC {d : G} {A : Finset G} (h : TC a x A) : TC a x (tr d A) := by
  intro g hg
  rw [mem_tr] at hg ⊢
  rw [← mul_assoc]; exact h _ hg

lemma cut_tr (d : G) (V A : Finset G) (hV : tr d V = V) : cut a V (tr d A) = tr d (cut a V A) := by
  ext g
  have : g * a ∈ V ↔ d⁻¹ * (g * a) ∈ V := by rw [← mem_tr, hV]
  simp only [mem_cut, mem_tr, mul_assoc, this]

lemma TC.inter {A B : Finset G} (h : TC a x A) (h' : TC a x B) : TC a x (A ∩ B) := fun g hg => by
  rw [Finset.mem_inter] at hg ⊢; exact ⟨h g hg.1, h' g hg.2⟩

lemma TC.union {A B : Finset G} (h : TC a x A) (h' : TC a x B) : TC a x (A ∪ B) := fun g hg => by
  rw [Finset.mem_union] at hg ⊢; exact hg.imp (h g) (h' g)

lemma cut_inter_union (V A B : Finset G) :
    (cut a V (A ∩ B)).card + (cut a V (A ∪ B)).card ≤ (cut a V A).card + (cut a V B).card := by
  have e : ∀ X, X ⊆ A ∪ B → (cut a V X).card
      = ∑ g ∈ A ∪ B, if g ∈ X ∧ g * a ∈ V ∧ g * a ∉ X then 1 else 0 := by
    intro X hX
    rw [← Finset.card_filter]
    congr 1
    ext g
    simp only [mem_cut, Finset.mem_filter]
    exact ⟨fun h => ⟨hX h.1, h⟩, fun h => h.2⟩
  rw [e _ (Finset.inter_subset_left.trans Finset.subset_union_left), e _ subset_rfl,
    e _ Finset.subset_union_left, e _ Finset.subset_union_right, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases h1 : g ∈ A <;> by_cases h2 : g ∈ B <;> by_cases h3 : g * a ∈ A <;>
    by_cases h4 : g * a ∈ B <;> by_cases h5 : g * a ∈ V <;> simp [h1, h2, h3, h4, h5]

namespace Setup
variable (H : Setup a x)
include H

omit [DecidableEq G] in
lemma TC_iff {A : Finset G} (h : TC a x A) {g : G} : g * (a * x) ∈ A ↔ g ∈ A :=
  ⟨fun hg => by have := h _ (h _ hg); rwa [H.ttt] at this, h g⟩

lemma TC.sdiff {A B : Finset G} (h : TC a x A) (h' : TC a x B) : TC a x (A \ B) := fun g hg => by
  rw [Finset.mem_sdiff] at hg ⊢; exact ⟨h g hg.1, fun hh => hg.2 ((H.TC_iff h').1 hh)⟩

omit [DecidableEq G] in
lemma order_t : orderOf (a * x) = 3 :=
  orderOf_eq_prime (by rw [pow_succ, pow_two]; exact H.t3) H.t1

lemma card_three {A : Finset G} (h : TC a x A) : 3 ∣ A.card := by
  classical
  let T := Subgroup.zpowers (a * x)
  have hz : ∀ n : ℕ, ∀ g ∈ A, g * (a * x) ^ n ∈ A := by
    intro n
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih => intro g hg; rw [pow_succ, ← mul_assoc]; exact h _ (ih g hg)
  have hfin : IsOfFinOrder (a * x) := by
    rw [← orderOf_pos_iff, H.order_t]; norm_num
  have hT : ∀ y ∈ T, ∀ g ∈ A, g * y ∈ A := by
    intro y hy g hg
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (hfin.mem_powers_iff_mem_zpowers.2 hy)
    exact hz n g hg
  let π : G → G ⧸ T := fun g => (g : G ⧸ T)
  have hc : A.card = ∑ q ∈ A.image π, 3 := by
    rw [Finset.card_eq_sum_card_image π A]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq
    have h1 : A.filter (fun g' => π g' = π g) = (Finset.range 3).image
        (fun n => g * (a * x) ^ n) := by
      ext g'
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨-, h2⟩
        have h3 : g⁻¹ * g' ∈ T := QuotientGroup.eq.1 h2.symm
        obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 (hfin.mem_powers_iff_mem_zpowers.2 h3)
        refine ⟨n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
        rw [← H.order_t, pow_mod_orderOf, hn]; simp
      · rintro ⟨n, -, rfl⟩
        exact ⟨hz _ _ hg, QuotientGroup.mk_mul_of_mem _ (Subgroup.npow_mem_zpowers _ _)⟩
    rw [h1, Finset.card_image_of_injOn, Finset.card_range]
    intro n hn m hm hnm
    have := mul_left_cancel hnm
    simp only [Finset.coe_range, Set.mem_Iio] at hn hm
    exact pow_injOn_Iio_orderOf (by rw [H.order_t]; exact hn) (by rw [H.order_t]; exact hm) this
  rw [hc, Finset.sum_const, smul_eq_mul]
  exact Dvd.intro_left _ rfl

variable [Fintype G]

/-- A set whose translates agree or are disjoint has many leaving edges. -/
lemma cut_block {A : Finset G} (h : TC a x A) (hA : A ≠ Finset.univ)
    (hb : ∀ d, (A ∩ tr d A).Nonempty → tr d A = A) :
    (cut a Finset.univ A).card = A.card := by
  congr 1
  refine Finset.filter_true_of_mem fun g hg => ⟨Finset.mem_univ _, fun hga => hA ?_⟩
  have hmul : ∀ d, tr d A = A → ∀ y ∈ A, d * y ∈ A := fun d hd y hy => by
    rw [← hd, mem_tr]; simpa using hy
  have key : ∀ y : G, y ∈ {y : G | g * y ∈ A} := by
    refine H.univ ⟨1, by simpa using hg⟩ (fun y hy => ?_) fun y hy => ?_
    · have hd : tr (g * y * g⁻¹) A = A := hb _ ⟨g * y, by
        rw [Finset.mem_inter, mem_tr]
        refine ⟨hy, ?_⟩
        have : (g * y * g⁻¹)⁻¹ * (g * y) = g := by group
        rwa [this]⟩
      have := hmul _ hd _ hga
      simpa [mul_assoc] using this
    · have := h _ hy
      simpa [mul_assoc] using this
  rw [Finset.eq_univ_iff_forall]
  intro y
  have := key (g⁻¹ * y)
  simpa using this

lemma cut_compl (A : Finset G) :
    (cut a Finset.univ Aᶜ).card = (cut a Finset.univ A).card := by
  refine Finset.card_bij (fun g _ => g * a) ?_ (fun g _ g' _ h => mul_right_cancel h) ?_
  · intro g hg
    simp only [mem_cut, Finset.mem_compl, not_not, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.2, by rw [H.aa]; exact hg.1⟩
  · intro g hg
    simp only [mem_cut, Finset.mem_univ, true_and] at hg
    exact ⟨g * a, by
      simp only [mem_cut, Finset.mem_compl, not_not, H.aa, Finset.mem_univ, true_and]
      exact ⟨hg.2, hg.1⟩, H.aa g⟩

/-- `|A|` and the number of leaving edges have the same parity. -/
lemma cut_parity (A : Finset G) : 2 ∣ A.card + (cut a Finset.univ A).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := A)
    (fun g => g * a ∈ Finset.univ ∧ g * a ∉ A)
  have h2 : 2 ∣ (A.filter (fun g => ¬ (g * a ∈ Finset.univ ∧ g * a ∉ A))).card := by
    refine even_of_invol _ (fun g => g * a) ?_ (fun g _ => H.aa g) (fun g _ h => H.a1 ?_)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, H.aa] at hg ⊢
      exact ⟨hg.2, hg.1⟩
    · simpa using h
  change (cut a Finset.univ A).card + _ = _ at h1
  omega

lemma cut_diff (A B : Finset G) :
    (cut a Finset.univ (A \ B)).card + (cut a Finset.univ (B \ A)).card
      ≤ (cut a Finset.univ A).card + (cut a Finset.univ B).card := by
  have h := cut_inter_union (a := a) Finset.univ A Bᶜ
  have e : A ∪ Bᶜ = (B \ A)ᶜ := by ext g; simp; tauto
  rw [e, H.cut_compl, H.cut_compl, ← Finset.sdiff_eq_inter_compl] at h
  exact h

omit H in
lemma tr_univ (d : G) : tr d (Finset.univ : Finset G) = Finset.univ := by
  ext g; simp [mem_tr]

omit H in
lemma union_ne {A : Finset G} {d : G} (h2 : 2 * A.card ≤ Fintype.card G)
    (hne : (A ∩ tr d A).Nonempty) : A ∪ tr d A ≠ Finset.univ := by
  intro h
  have h3 := Finset.card_union_add_card_inter A (tr d A)
  rw [h, card_tr, Finset.card_univ] at h3
  have := hne.card_pos
  omega

omit H [Fintype G] in
lemma inter_lt {A : Finset G} {d : G} (hne : tr d A ≠ A) : (A ∩ tr d A).card < A.card := by
  apply Finset.card_lt_card
  refine (Finset.inter_subset_left).ssubset_of_ne fun h => hne ?_
  have h1 : A ⊆ tr d A := Finset.inter_eq_left.1 h
  exact (Finset.eq_of_subset_of_card_le h1 (card_tr d A).le).symm

omit H in
/-- A set of the given kind with the fewest leaving edges, and then of least size. -/
lemma exists_least (P : Finset G → Prop) {A₀ : Finset G} (h₀ : P A₀) : ∃ A, P A ∧
    (cut a Finset.univ A).card ≤ (cut a Finset.univ A₀).card ∧
    ∀ B, P B → (cut a Finset.univ A).card ≤ (cut a Finset.univ B).card ∧
      ((cut a Finset.univ B).card ≤ (cut a Finset.univ A).card → A.card ≤ B.card) := by
  classical
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P)
    (fun B => (cut a Finset.univ B).card * (Fintype.card G + 1) + B.card) ⟨A₀, by simpa using h₀⟩
  have hcard : ∀ B : Finset G, B.card ≤ Fintype.card G := fun B => Finset.card_le_univ B
  have key : ∀ B, P B → (cut a Finset.univ A).card ≤ (cut a Finset.univ B).card := by
    intro B hB
    have h1 := hmin B (by simpa using hB)
    by_contra hlt
    have h2 : ((cut a Finset.univ B).card + 1) * (Fintype.card G + 1)
        ≤ (cut a Finset.univ A).card * (Fintype.card G + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 := hcard B
    rw [add_mul, one_mul] at h2
    omega
  refine ⟨A, by simpa using hA, key _ h₀, fun B hB => ⟨key B hB, fun h => ?_⟩⟩
  have h1 := hmin B (by simpa using hB)
  rw [le_antisymm (key B hB) h] at h1
  omega

lemma cut3 {A : Finset G} (h : TC a x A) (hne : A.Nonempty) (hA : A ≠ Finset.univ) :
    3 ≤ (cut a Finset.univ A).card := by
  obtain ⟨A, ⟨h, hne, hA⟩, hle, hmin⟩ := exists_least (a := a)
    (fun A => TC a x A ∧ A.Nonempty ∧ A ≠ Finset.univ) ⟨h, hne, hA⟩
  refine le_trans ?_ hle
  have hc : TC a x Aᶜ := fun g hg => by
    rw [Finset.mem_compl] at hg ⊢; exact fun hh => hg ((H.TC_iff h).1 hh)
  have h2 : 2 * A.card ≤ Fintype.card G := by
    have h3 := (hmin Aᶜ ⟨hc, by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hA (by simpa using h), by
      intro h; exact hne.ne_empty (by simpa using h)⟩).2 (H.cut_compl A).le
    have := Finset.card_compl_add_card A
    omega
  have hb : ∀ d, (A ∩ tr d A).Nonempty → tr d A = A := by
    intro d hd
    by_contra hn
    have hu := union_ne h2 hd
    have hlt := inter_lt hn
    have hT := tr_TC (d := d) h
    have h3 := cut_inter_union (a := a) Finset.univ A (tr d A)
    rw [cut_tr d _ A (tr_univ d), card_tr] at h3
    have h4 := (hmin _ ⟨h.union hT, hne.mono Finset.subset_union_left, hu⟩).1
    have h5 := (hmin _ ⟨h.inter hT, hd, fun h => by
      rw [h, Finset.card_univ] at hlt
      exact absurd (Finset.card_le_univ A) (not_le.2 hlt)⟩).2
    omega
  rw [H.cut_block h hA hb]
  exact Nat.le_of_dvd hne.card_pos (H.card_three h)

lemma cut4 {A : Finset G} (h : TC a x A) (h6 : 6 ≤ A.card) (h6' : A.card + 6 ≤ Fintype.card G) :
    4 ≤ (cut a Finset.univ A).card := by
  have big : ∀ B : Finset G, B.card < Fintype.card G → B ≠ Finset.univ := fun B hB h => by
    rw [h, Finset.card_univ] at hB; omega
  obtain ⟨A, ⟨h, h6, h6'⟩, hle, hmin⟩ := exists_least (a := a)
    (fun A => TC a x A ∧ 6 ≤ A.card ∧ A.card + 6 ≤ Fintype.card G) ⟨h, h6, h6'⟩
  refine le_trans ?_ hle
  by_contra hlt
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hc3 := H.cut3 h hne (big A (by omega))
  have hc : TC a x Aᶜ := fun g hg => by
    rw [Finset.mem_compl] at hg ⊢; exact fun hh => hg ((H.TC_iff h).1 hh)
  have h2 : 2 * A.card ≤ Fintype.card G := by
    have h4 := Finset.card_compl_add_card A
    have h3 := (hmin Aᶜ ⟨hc, by omega, by omega⟩).2 (H.cut_compl A).le
    omega
  have hb : ∀ d, (A ∩ tr d A).Nonempty → tr d A = A := by
    intro d hd
    by_contra hn
    have hu := union_ne h2 hd
    have hl := inter_lt hn
    have hT := tr_TC (d := d) h
    have h3 := cut_inter_union (a := a) Finset.univ A (tr d A)
    rw [cut_tr d _ A (tr_univ d), card_tr] at h3
    have h4 := H.cut3 (h.union hT) (hne.mono Finset.subset_union_left) hu
    have h5 := H.cut3 (h.inter hT) hd (big _ (by omega))
    have h7 : (A ∩ tr d A).card < 6 := by
      by_contra h8
      have := (hmin _ ⟨h.inter hT, by omega, by omega⟩).2 (by omega)
      omega
    have h8 := H.card_three (h.inter hT)
    have h9 := hd.card_pos
    have h10 : (A \ tr d A).card + (A ∩ tr d A).card = A.card := Finset.card_sdiff_add_card_inter _ _
    have h11 : (tr d A \ A).card + (tr d A ∩ A).card = (tr d A).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, card_tr] at h11
    have p0 := H.cut_parity A
    have p1 := H.cut_parity (A \ tr d A)
    have p2 := H.cut_parity (tr d A \ A)
    have q1 := H.cut3 (TC.sdiff H h hT) (Finset.card_pos.1 (by omega)) (big _ (by omega))
    have q2 := H.cut3 (TC.sdiff H hT h) (Finset.card_pos.1 (by omega)) (big _ (by omega))
    have q3 := H.cut_diff A (tr d A)
    rw [cut_tr d _ A (tr_univ d), card_tr] at q3
    omega
  have := H.cut_block h (big A (by omega)) hb
  omega

open Classical in
/-- The part of `G` off the zigzag. -/
noncomputable def V (H : Setup a x) : Finset G := Finset.univ.filter (fun g => g ∉ H.C)

omit [DecidableEq G] in
lemma mem_V {g : G} : g ∈ H.V ↔ g ∉ H.C := by simp [V]

lemma tr_V {d : G} (hd : d ∈ H.D) : tr d H.V = H.V := by
  ext g
  rw [mem_tr, H.mem_V, H.mem_V, H.D_C_iff (H.D.inv_mem hd)]

omit [DecidableEq G] in
lemma TC_V : TC a x H.V := fun g hg => by
  rw [H.mem_V] at hg ⊢; rwa [H.C_t_iff]

lemma cut_remove {A X : Finset G} (hA : A ⊆ H.V) (hX : X ⊆ A) (h0 : (cut a H.V X).card = 0) :
    cut a H.V (A \ X) = cut a H.V A := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
  ext g
  simp only [mem_cut, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨h1, h3, fun h5 => ?_⟩
    have h6 : g * a ∈ X := by by_contra h6; exact h4 ⟨h5, h6⟩
    exact h0 (g * a) (mem_cut.2 ⟨h6, by rw [H.aa]; exact hA h1, by rw [H.aa]; exact h2⟩)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun h4 => h0 g (mem_cut.2 ⟨h4, h2, fun h5 => h3 (hX h5)⟩)⟩, h2, fun h4 => h3 h4.1⟩

lemma cut_compl_V {A : Finset G} (hA : A ⊆ H.V) :
    (cut a H.V (H.V \ A)).card = (cut a H.V A).card := by
  refine Finset.card_bij (fun g _ => g * a) ?_ (fun g _ g' _ h => mul_right_cancel h) ?_
  · intro g hg
    simp only [mem_cut, Finset.mem_sdiff, not_and, not_not] at hg ⊢
    exact ⟨hg.2.2 hg.2.1, by rw [H.aa]; exact hg.1⟩
  · intro g hg
    simp only [mem_cut] at hg
    exact ⟨g * a, by
      simp only [mem_cut, Finset.mem_sdiff, not_and, not_not, H.aa]
      exact ⟨hg.2, hA hg.1, fun _ => hg.1⟩, H.aa g⟩

lemma cut_diff_V {A B : Finset G} (hA : A ⊆ H.V) (hB : B ⊆ H.V) :
    (cut a H.V (A \ B)).card + (cut a H.V (B \ A)).card
      ≤ (cut a H.V A).card + (cut a H.V B).card := by
  have h := cut_inter_union (a := a) H.V A (H.V \ B)
  have e : A ∪ (H.V \ B) = H.V \ (B \ A) := by
    ext g
    have := @hA g
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have e' : A ∩ (H.V \ B) = A \ B := by
    ext g
    have := @hA g
    simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [e, e', H.cut_compl_V hB, H.cut_compl_V (Finset.sdiff_subset.trans hB)] at h
  exact h

/-- Lemma 5: no bridge off the zigzag. -/
lemma no_bridge {A : Finset G} (h : TC a x A) (hAV : A ⊆ H.V) : (cut a H.V A).card ≠ 1 := by
  classical
  intro h1
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun A : Finset G =>
    TC a x A ∧ A ⊆ H.V ∧ (cut a H.V A).card = 1) Finset.card ⟨A, by simpa using ⟨h, hAV, h1⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hmin
  obtain ⟨h, hAV, h1⟩ := hA
  have hsmall : ∀ X, TC a x X → X ⊆ A → X.card < A.card → 0 < X.card →
      2 ≤ (cut a H.V X).card := by
    intro X hT hX hlt hpos
    have h2 : (cut a H.V X).card ≠ 1 := fun h2 => by
      have := hmin X ⟨hT, hX.trans hAV, h2⟩; omega
    have h3 : (cut a H.V X).card ≠ 0 := fun h3 => by
      have h4 := hmin (A \ X) ⟨TC.sdiff H h hT, Finset.sdiff_subset.trans hAV, by
        rw [H.cut_remove hAV hX h3, h1]⟩
      rw [Finset.card_sdiff_of_subset hX] at h4
      omega
    omega
  have hb : ∀ d ∈ H.D, (A ∩ tr d A).Nonempty → tr d A = A := by
    intro d hd hne
    by_contra hn
    have hl := inter_lt hn
    have hT := tr_TC (d := d) h
    have hV := H.tr_V hd
    have h3 := cut_inter_union (a := a) H.V A (tr d A)
    have hcd : (cut a H.V (tr d A)).card = 1 := by rw [cut_tr d _ A hV, card_tr, h1]
    have h4 := hsmall _ (h.inter hT) Finset.inter_subset_left hl hne.card_pos
    have h10 : (A \ tr d A).card + (A ∩ tr d A).card = A.card := Finset.card_sdiff_add_card_inter _ _
    have h9 := hne.card_pos
    have h5 := hsmall _ (TC.sdiff H h hT) Finset.sdiff_subset (by omega) (by omega)
    have h11 : (tr d A \ A).card + (tr d A ∩ A).card = (tr d A).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, card_tr] at h11
    have h6 := hsmall (tr d⁻¹ (tr d A \ A)) (tr_TC (TC.sdiff H hT h)) (by
      intro g hg
      rw [mem_tr, Finset.mem_sdiff, mem_tr] at hg
      simpa using hg.1) (by rw [card_tr]; omega) (by rw [card_tr]; omega)
    rw [cut_tr d⁻¹ _ _ (H.tr_V (H.D.inv_mem hd)), card_tr] at h6
    have h7 := H.cut_diff_V hAV (B := tr d A) (by
      intro g hg
      rw [← hV, mem_tr]; exact hAV (mem_tr.1 hg))
    omega
  have hC : (1 : G) ∈ H.C := H.D_mem_C H.D.one_mem
  have hne : A.Nonempty := by
    obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 h1
    have : g₀ ∈ cut a H.V A := by rw [hg₀]; simp
    exact ⟨g₀, (mem_cut.1 this).1⟩
  have h3 := H.cut3 h hne (fun h => by
    have := hAV (h ▸ Finset.mem_univ (1 : G))
    exact (H.mem_V.1 this) hC)
  have h4 : 1 < (cut a Finset.univ A \ cut a H.V A).card := by
    have := Finset.le_card_sdiff (cut a H.V A) (cut a Finset.univ A)
    omega
  obtain ⟨g₁, h5, g₂, h6, h7⟩ := Finset.one_lt_card.1 h4
  have hs : ∀ g ∈ cut a Finset.univ A \ cut a H.V A, g ∈ A ∧ ∃ d ∈ H.D, g = d * x⁻¹ := by
    intro g hg
    simp only [Finset.mem_sdiff, mem_cut, Finset.mem_univ, true_and] at hg
    refine ⟨hg.1.1, (H.site_iff (H.mem_V.1 (hAV hg.1.1))).1 ?_⟩
    by_contra h8
    exact hg.2 ⟨hg.1.1, H.mem_V.2 h8, hg.1.2⟩
  obtain ⟨m1, d₁, hd₁, e1⟩ := hs g₁ h5
  obtain ⟨m2, d₂, hd₂, e2⟩ := hs g₂ h6
  have hd : d₂ * d₁⁻¹ ∈ H.D := H.D.mul_mem hd₂ (H.D.inv_mem hd₁)
  have h8 := hb _ hd ⟨g₂, by
    rw [Finset.mem_inter, mem_tr]
    refine ⟨m2, ?_⟩
    have : (d₂ * d₁⁻¹)⁻¹ * g₂ = g₁ := by rw [e1, e2]; group
    rwa [this]⟩
  obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 h1
  have h9 := cut_tr (a := a) (d₂ * d₁⁻¹) H.V A (H.tr_V hd)
  rw [h8, hg₀] at h9
  have h10 : g₀ ∈ tr (d₂ * d₁⁻¹) {g₀} := by rw [← h9]; simp
  rw [mem_tr, Finset.mem_singleton] at h10
  apply h7
  have h11 : d₁ = d₂ := mul_inv_eq_one.1 (by simpa using h10)
  rw [e1, e2, h11]

end Setup
end Zigzag
