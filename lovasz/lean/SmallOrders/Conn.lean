import SmallOrders.Far
import NoShort.TheoremR

/-! The loop does not separate the points, if the group expands.

Suppose the points outside the loop fall into several components. By expansion the small components have
together at most a constant times as many points as the loop (`small_le`). They are invariant under
`abac`, so all their points near the loop lie in a bounded number of layers, and some layer has nothing
behind it (`exists_layer`). But each point has a neighbour that is farther away from the loop, measured with
the function `fa` in the triangle group. This is a contradiction (`connected`). -/

open Finset
open Classical

namespace SmallOrders

open NoShort

universe u

/-! ### Closed sets -/

section Closed
variable {G : Type u} [Group G] {a : G} {D : Subgroup G}

/-- `X` has no neighbours outside `X` and `Z`. -/
def Closed (a : G) (D : Subgroup G) (Z X : Finset (G ⧸ D)) : Prop :=
  Disjoint X Z ∧ ∀ g : G, (g : G ⧸ D) ∈ X → ((g * a : G) : G ⧸ D) ∈ X ∨ ((g * a : G) : G ⧸ D) ∈ Z

/-- Sets with at most half of the points have large boundary. -/
def Exp [Fintype G] (a : G) (D : Subgroup G) (ε : ℝ) : Prop :=
  ∀ X : Finset (G ⧸ D), 2 * X.card ≤ Nat.card (G ⧸ D) →
    ε * X.card ≤ (univ.filter fun g : G => (g : G ⧸ D) ∈ X ∧ ((g * a : G) : G ⧸ D) ∉ X).card

variable {Z X Y : Finset (G ⧸ D)}

lemma Closed.union (h : Closed a D Z X) (h' : Closed a D Z Y) : Closed a D Z (X ∪ Y) := by
  refine ⟨disjoint_union_left.2 ⟨h.1, h'.1⟩, fun g hg => ?_⟩
  rcases mem_union.1 hg with hg | hg
  · exact (h.2 g hg).imp (mem_union_left _) id
  · exact (h'.2 g hg).imp (mem_union_right _) id

lemma Closed.smul (h : Closed a D Z X) {t : G} (ht : ∀ p, t • p ∈ Z ↔ p ∈ Z) :
    Closed a D Z (X.image fun p => t • p) := by
  constructor
  · rw [disjoint_left]
    intro p hp hpZ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact disjoint_left.1 h.1 hq ((ht q).1 hpZ)
  · intro g hg
    obtain ⟨q, hq, h1⟩ := mem_image.1 hg
    have h2 : ((t⁻¹ * g : G) : G ⧸ D) = q := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ← h1, inv_smul_smul]
    have h3 := h.2 (t⁻¹ * g) (by rw [h2]; exact hq)
    have h4 : t • ((t⁻¹ * g * a : G) : G ⧸ D) = ((g * a : G) : G ⧸ D) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]; congr 1; group
    rcases h3 with h3 | h3
    · exact Or.inl (mem_image.2 ⟨_, h3, h4⟩)
    · right; rw [← h4]; exact (ht _).2 h3

lemma Closed.compl [Fintype G] (h : Closed a D Z X) (ha : a * a = 1) : Closed a D Z (Zᶜ \ X) := by
  constructor
  · rw [disjoint_left]; intro p hp
    exact mem_compl.1 (mem_sdiff.1 hp).1
  · intro g hg
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hg
    by_cases h3 : ((g * a : G) : G ⧸ D) ∈ Z
    · exact Or.inr h3
    · left
      refine mem_sdiff.2 ⟨mem_compl.2 h3, fun h4 => ?_⟩
      have := h.2 _ h4
      rw [mul_assoc, ha, mul_one] at this
      exact this.elim h2 (mem_compl.1 h1)

variable [Fintype G]

lemma card_over (Z : Finset (G ⧸ D)) :
    (univ.filter fun g : G => (g : G ⧸ D) ∈ Z).card = Z.card * Nat.card D := by
  rw [card_eq_sum_card_fiberwise (f := fun g : G => (g : G ⧸ D)) (t := Z) (fun x hx => by simpa using hx)]
  rw [← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine (card_bij (fun (x : D) _ => g * x.1) ?_ ?_ ?_).symm
  · intro x _
    have : ((g * x.1 : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem _ x.2
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [this]; exact hp, this⟩
  · intro x _ y _ h; exact Subtype.ext (mul_left_cancel h)
  · intro x hx
    have h1 := QuotientGroup.eq.1 (mem_filter.1 hx).2.symm
    exact ⟨⟨g⁻¹ * x, h1⟩, mem_univ _, by group⟩

lemma card_over' (Z : Finset (G ⧸ D)) (ha : a * a = 1) :
    (univ.filter fun g : G => ((g * a : G) : G ⧸ D) ∈ Z).card = Z.card * Nat.card D := by
  rw [← card_over]
  refine card_bij (fun g _ => g * a) ?_ ?_ ?_
  · intro g hg; simpa using hg
  · intro x _ y _ h; exact mul_right_cancel h
  · intro g hg; exact ⟨g * a, by simpa [mul_assoc, ha] using hg, by rw [mul_assoc, ha, mul_one]⟩

lemma Closed.card_le (h : Closed a D Z X) (ha : a * a = 1) {ε : ℝ} (hE : Exp a D ε)
    (hX : 2 * X.card ≤ Nat.card (G ⧸ D)) : ε * X.card ≤ Z.card * Nat.card D := by
  refine (hE X hX).trans ?_
  rw [← Nat.cast_mul, ← card_over' Z ha]
  norm_cast
  refine card_le_card fun g hg => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
  exact mem_filter.2 ⟨mem_univ _, (h.2 g h1).resolve_left h2⟩

/-- The points in small closed sets. -/
noncomputable def Sm (a : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Finset (G ⧸ D) :=
  univ.filter fun p => ∃ X, Closed a D Z X ∧ p ∈ X ∧ 2 * X.card ≤ Nat.card (G ⧸ D)

lemma Sm_closed : Closed a D Z (Sm a D Z) := by
  constructor
  · rw [disjoint_left]; intro p hp
    obtain ⟨-, X, h1, h2, -⟩ := mem_filter.1 hp
    exact disjoint_left.1 h1.1 h2
  · intro g hg
    obtain ⟨-, X, h1, h2, h3⟩ := mem_filter.1 hg
    exact (h1.2 g h2).imp (fun h => mem_filter.2 ⟨mem_univ _, X, h1, h, h3⟩) id

lemma Sm_smul {t : G} (ht : ∀ p, t • p ∈ Z ↔ p ∈ Z) {p : G ⧸ D} (hp : p ∈ Sm a D Z) : t • p ∈ Sm a D Z := by
  obtain ⟨-, X, h1, h2, h3⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨mem_univ _, _, h1.smul ht, mem_image_of_mem _ h2,
    by rwa [card_image_of_injective _ (MulAction.injective t)]⟩

lemma small_le (ha : a * a = 1) {ε : ℝ} (hε : 0 < ε) (hE : Exp a D ε) :
    ε * (Sm a D Z).card ≤ 4 * (Z.card * Nat.card D) := by
  let F : Finset (Finset (G ⧸ D)) := univ.filter fun X => Closed a D Z X ∧ 2 * X.card ≤ Nat.card (G ⧸ D)
  have hF : F.Nonempty := ⟨∅, mem_filter.2 ⟨mem_univ _, ⟨disjoint_empty_left _, fun g hg => absurd hg (notMem_empty _)⟩, by simp⟩⟩
  obtain ⟨X, hX, hmax⟩ := exists_max_image F card hF
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hX
  have e1 := h1.card_le ha hE h2
  have h0 : (0 : ℝ) ≤ Z.card * Nat.card D := by positivity
  by_cases hs : Sm a D Z ⊆ X
  · have : ((Sm a D Z).card : ℝ) ≤ X.card := by exact_mod_cast card_le_card hs
    have := mul_le_mul_of_nonneg_left this hε.le
    linarith
  · obtain ⟨p, hp, hpX⟩ := not_subset.1 hs
    obtain ⟨-, Y, h3, h4, h5⟩ := mem_filter.1 hp
    have e2 := h3.card_le ha hE h5
    have h6 : Nat.card (G ⧸ D) < 2 * (X ∪ Y).card := by
      by_contra h7
      have h8 := hmax (X ∪ Y) (mem_filter.2 ⟨mem_univ _, h1.union h3, not_lt.1 h7⟩)
      have h9 : X.card < (X ∪ Y).card := card_lt_card
        ⟨subset_union_left, fun h => hpX (h (mem_union_right _ h4))⟩
      omega
    have h7 := card_union_le X Y
    have h8 : (Sm a D Z).card ≤ 2 * (X.card + Y.card) := by
      have := card_le_univ (Sm a D Z)
      rw [← Nat.card_eq_fintype_card] at this
      omega
    have h9 : ((Sm a D Z).card : ℝ) ≤ 2 * (X.card + Y.card) := by exact_mod_cast h8
    have := mul_le_mul_of_nonneg_left h9 hε.le
    linarith

lemma Sm_nonempty (ha : a * a = 1) (h : Closed a D Z X) (h0 : X.Nonempty) (h1 : X ≠ Zᶜ) :
    (Sm a D Z).Nonempty := by
  by_cases h2 : 2 * X.card ≤ Nat.card (G ⧸ D)
  · obtain ⟨p, hp⟩ := h0
    exact ⟨p, mem_filter.2 ⟨mem_univ _, X, h, hp, h2⟩⟩
  · have hs : X ⊆ Zᶜ := fun p hp => mem_compl.2 (disjoint_left.1 h.1 hp)
    have h3 : (Zᶜ \ X).Nonempty := by
      rw [sdiff_nonempty]; exact fun h4 => h1 (subset_antisymm hs h4)
    obtain ⟨p, hp⟩ := h3
    refine ⟨p, mem_filter.2 ⟨mem_univ _, _, h.compl ha, hp, ?_⟩⟩
    have h4 : (Zᶜ \ X).card + X.card ≤ Nat.card (G ⧸ D) := by
      rw [← card_union_of_disjoint sdiff_disjoint, Nat.card_eq_fintype_card]; exact card_le_univ _
    omega

/-- An orbit of a cyclic group on the points is not small. -/
lemma orbit_card (t : G) (p : G ⧸ D) :
    orderOf t ≤ ((univ : Finset (Subgroup.zpowers t)).image fun x => (x.1 : G) • p).card * Nat.card D := by
  rw [← Nat.card_zpowers, Nat.card_eq_fintype_card, ← card_univ, mul_comm]
  refine card_le_mul_card_image _ _ fun q hq => ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have key : ∀ x ∈ (univ : Finset (Subgroup.zpowers t)).filter (fun x => (x.1 : G) • ((g : G) : G ⧸ D) = x₀.1 • ((g : G) : G ⧸ D)),
      g⁻¹ * (x₀.1⁻¹ * x.1) * g ∈ D := by
    intro x hx
    have := (mem_filter.1 hx).2
    rw [MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk] at this
    have := QuotientGroup.eq.1 this.symm
    simp only [smul_eq_mul, mul_inv_rev] at this
    convert this using 1; group
  refine card_le_card_of_injOn (fun x => if h : g⁻¹ * (x₀.1⁻¹ * x.1) * g ∈ D then ⟨_, h⟩ else 1)
    (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro x hx y hy hxy
  simp only [dif_pos (key x hx), dif_pos (key y hy)] at hxy
  have := congrArg Subtype.val hxy
  simp only [mul_left_inj, mul_right_inj] at this
  exact Subtype.ext this

end Closed

/-! ### Near the loop -/

variable {m l N : ℕ} {G : Type u} [Group G] {f : Tri m l →* G} {χ : G →* ℤˣ}

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l
local notation "τ" => tau m l
local notation "DT" => Subgroup.closure {tb m l, tc m l}

/-- The distance from the loop is a function of the point. -/
lemma fa_uniq (Q : Quot m l N f χ) (d : Data m l) {K : ℕ} (hK : 4 * K + 4 ≤ N) {w w' : Tri m l}
    (hw : w ∈ Al m l K) (hw' : w' ∈ Al m l K) {i j : ℤ}
    (h : ((f τ ^ i * f w : G) : G ⧸ DD f b' c') = (f τ ^ j * f w' : G)) :
    fa d Q.hm Q.hl w = fa d Q.hm Q.hl w' := by
  have h1 := QuotientGroup.eq.1 h.symm
  rw [← map_D, Subgroup.mem_map] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  have h2 : f (w * (w' * δ)⁻¹) = f τ ^ (j - i) := by
    rw [map_mul, map_inv, map_mul, h1, zpow_sub]
    group
  have h3 := Al_mul hw (Al_inv (Al_mul hw' (Al_D hδ)))
  obtain ⟨e, he⟩ := Q.lift h3 (by omega) _ h2
  have h4 : w = τ ^ e * (w' * δ) := by rw [← he, inv_mul_cancel_right]
  rw [h4, fa_tau]
  exact (fa_SP d Q.hm Q.hl (SP.of_mul w' hδ)).symm

/-- The layers around the loop. -/
def Lay (f : Tri m l →* G) (K : ℕ) (p : G ⧸ DD f b' c') : Prop :=
  ∃ i : ℤ, ∃ w ∈ Al m l K, p = (f τ ^ i * f w : G)

lemma Lay.mono {K K' : ℕ} (h : K ≤ K') {p : G ⧸ DD f b' c'} (hp : Lay f K p) : Lay f K' p := by
  obtain ⟨i, w, hw, h1⟩ := hp; exact ⟨i, w, Al_mono h hw, h1⟩

lemma Lay.smul {K : ℕ} {p : G ⧸ DD f b' c'} (hp : Lay f K p) (j : ℤ) : Lay f K (f τ ^ j • p) := by
  obtain ⟨i, w, hw, rfl⟩ := hp
  exact ⟨j + i, w, hw, by rw [zpow_add, mul_assoc]; rfl⟩

lemma Lay.of_smul {K : ℕ} {p : G ⧸ DD f b' c'} {j : ℤ} (hp : Lay f K (f τ ^ j • p)) : Lay f K p := by
  have := hp.smul (-j)
  rwa [zpow_neg, inv_smul_smul] at this

variable [Fintype G]

/-- Among many layers of an invariant set two are equal. -/
lemma exists_layer (S : Finset (G ⧸ DD f b' c')) (hS : ∀ p ∈ S, ∀ j : ℤ, f τ ^ j • p ∈ S) {J : ℕ}
    (hJ : S.card * Nat.card (DD f b' c') < J * orderOf (f τ)) :
    ∃ K, 2 ≤ K ∧ K < J + 2 ∧ ∀ p ∈ S, Lay f (K + 1) p → Lay f K p := by
  by_contra hc
  push Not at hc
  have key : ∀ n ≤ J, n * orderOf (f τ) ≤ (S.filter (Lay f (n + 2))).card * Nat.card (DD f b' c') := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨p, hp, h1, h2⟩ := hc (n + 2) (by omega) (by omega)
      have h3 := orbit_card (D := DD f b' c') (f τ) p
      set O := (univ : Finset (Subgroup.zpowers (f τ))).image fun x => (x.1 : G) • p with hO
      have h4 : Disjoint (S.filter (Lay f (n + 2))) O := by
        rw [disjoint_left]
        rintro q hq hq'
        obtain ⟨⟨_, j, rfl⟩, -, rfl⟩ := mem_image.1 hq'
        exact h2 (Lay.of_smul (mem_filter.1 hq).2)
      have h5 : S.filter (Lay f (n + 2)) ∪ O ⊆ S.filter (Lay f (n + 1 + 2)) := by
        intro q hq
        rcases mem_union.1 hq with hq | hq
        · exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.mono (by omega)⟩
        · obtain ⟨⟨_, j, rfl⟩, -, rfl⟩ := mem_image.1 hq
          exact mem_filter.2 ⟨hS p hp j, h1.smul j⟩
      have h6 := card_le_card h5
      rw [card_union_of_disjoint h4] at h6
      have h7 := ih (by omega)
      calc (n + 1) * orderOf (f τ) = n * orderOf (f τ) + orderOf (f τ) := by ring
        _ ≤ (S.filter (Lay f (n + 2))).card * Nat.card (DD f b' c') + O.card * Nat.card (DD f b' c') :=
            Nat.add_le_add h7 h3
        _ = ((S.filter (Lay f (n + 2))).card + O.card) * Nat.card (DD f b' c') := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h6
  have h1 := key J le_rfl
  have h2 := Nat.mul_le_mul_right (Nat.card (DD f b' c')) (card_le_card (filter_subset (Lay f (J + 2)) S))
  omega

/-- **The points outside the loop are connected.** -/
theorem connected (Q : Quot m l N f χ) (H : HardCase.Pts (f a') (f b') (f c') (DD f b' c'))
    {ε : ℝ} (hε : 0 < ε) (hE : Exp (f a') (DD f b' c') ε) {J : ℕ}
    (hJ : 8 * (Nat.card (DD f b' c') : ℝ) ^ 2 < ε * J) (hJN : 4 * J + 12 ≤ N)
    (Z : Finset (G ⧸ DD f b' c'))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ HardCase.loopPoints (f a') (f b') (f c') (DD f b' c'))
    (X : Finset (G ⧸ DD f b' c')) (hX : Closed (f a') (DD f b' c') Z X) (hX0 : X.Nonempty) : X = Zᶜ := by
  obtain ⟨d⟩ := Q.data
  by_contra hne
  have ha2 : f a' * f a' = 1 := by rw [← map_mul, ta2, map_one]
  have hZt : ∀ (j : ℤ) p, f τ ^ j • p ∈ Z ↔ p ∈ Z := by
    have key : ∀ (i : ℤ) p, p ∈ Z → f τ ^ i • p ∈ Z := by
      intro i p hp
      rw [hZ, Quot.mem_loop] at hp ⊢
      obtain ⟨j, s, hs, rfl⟩ := hp
      exact ⟨i + j, s, hs, by rw [zpow_add, mul_assoc]; rfl⟩
    refine fun j p => ⟨fun h => ?_, key j p⟩
    have := key (-j) _ h
    rwa [zpow_neg, inv_smul_smul] at this
  have hZc : Z.card = 2 * orderOf (f τ) := by
    have := Q.two_k
    rw [Quot.turn_eq] at this
    rw [← this, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
  set S := Sm (f a') (DD f b' c') Z with hS
  have hS0 : S.Nonempty := Sm_nonempty ha2 hX hX0 hne
  have hSc : Closed (f a') (DD f b' c') Z S := Sm_closed
  have hSs : ∀ p ∈ S, ∀ j : ℤ, f τ ^ j • p ∈ S := fun p hp j => Sm_smul (hZt j) hp
  -- a layer with nothing behind it
  obtain ⟨K, hK2, hKJ, hK⟩ := exists_layer S hSs (J := J) (by
    have h1 := small_le (Z := Z) ha2 hε hE
    rw [← hS, hZc] at h1
    have hk : (0 : ℝ) < orderOf (f τ) := by exact_mod_cast orderOf_pos _
    have hD : (0 : ℝ) < Nat.card (DD f b' c') := by exact_mod_cast Nat.card_pos
    have h2 : ε * (S.card * Nat.card (DD f b' c')) < ε * (J * orderOf (f τ)) := by
      push_cast at h1
      calc ε * (S.card * Nat.card (DD f b' c')) = ε * S.card * Nat.card (DD f b' c') := by ring
        _ ≤ 4 * (2 * orderOf (f τ) * Nat.card (DD f b' c')) * Nat.card (DD f b' c') :=
            mul_le_mul_of_nonneg_right h1 hD.le
        _ = 8 * (Nat.card (DD f b' c') : ℝ) ^ 2 * orderOf (f τ) := by ring
        _ < ε * J * orderOf (f τ) := mul_lt_mul_of_pos_right hJ hk
        _ = _ := by ring
    have h3 := lt_of_mul_lt_mul_left h2 hε.le
    exact_mod_cast h3)
  -- a point of `S` next to the loop
  obtain ⟨g₀, h1, h2⟩ : ∃ g₀ : G, (g₀ : G ⧸ DD f b' c') ∈ S ∧ ((g₀ * f a' : G) : G ⧸ DD f b' c') ∈ Z := by
    by_contra hc
    push Not at hc
    have h1 : ∀ g : G, (g : G ⧸ DD f b' c') ∈ S := by
      obtain ⟨p, hp⟩ := hS0
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective p
      have h2 : ∀ x ∈ Subgroup.closure ({f a', f b', f c'} : Set G), ∀ g : G, (g : G ⧸ DD f b' c') ∈ S →
          ((g * x : G) : G ⧸ DD f b' c') ∈ S := by
        have hs : ∀ s ∈ ({f a', f b', f c'} : Set G), ∀ g : G, (g : G ⧸ DD f b' c') ∈ S →
            ((g * s : G) : G ⧸ DD f b' c') ∈ S := by
          rintro s (rfl | rfl | rfl) g hg
          · exact (hSc.2 g hg).resolve_right (hc g hg)
          · rwa [Quot.mk_D g bD]
          · rwa [Quot.mk_D g cD]
        intro x hx
        induction hx using Subgroup.closure_induction_right with
        | one => intro g hg; rwa [mul_one]
        | mul_right x _ s h ih => intro g hg; rw [← mul_assoc]; exact hs s h _ (ih g hg)
        | mul_inv_cancel x _ s h ih =>
          intro g hg
          have : s⁻¹ = s := by
            rcases h with rfl | rfl | rfl <;> rw [← map_inv]
            exacts [by rw [inv_eq_of_mul_eq_one_left ta2], by rw [inv_eq_of_mul_eq_one_left tb2],
              by rw [inv_eq_of_mul_eq_one_left tc2]]
          rw [this, ← mul_assoc]; exact hs s h _ (ih g hg)
      intro g
      have := h2 (g₁⁻¹ * g) (by rw [H.gen]; trivial) g₁ hp
      rwa [mul_inv_cancel_left] at this
    have h2 : ((1 : G) : G ⧸ DD f b' c') ∈ Z := by
      rw [hZ, Quot.mem_loop]; exact ⟨0, 1, Or.inl rfl, by simp⟩
    exact disjoint_left.1 hSc.1 (h1 1) h2
  obtain ⟨i₀, s₀, δ₀, hs₀, hδ₀, h3⟩ := Q.overL ((hZ _).1 h2)
  have h4 : g₀ = f τ ^ i₀ * f (s₀ * δ₀ * a') := by
    rw [map_mul, ← mul_assoc, ← h3, mul_assoc, ha2, mul_one]
  have hw₀ : s₀ * δ₀ * a' ∈ Al m l 2 := Al_mul (Al_mul (Q.s_mem hs₀) (Al_D hδ₀)) Al_a
  have hon : ¬ On (s₀ * δ₀ * a') := by
    rintro ⟨n, s, hs, h5⟩
    have h6 : (g₀ : G ⧸ DD f b' c') = (f τ ^ (i₀ + n) * f s : G) := by
      have h7 := f_mem f h5
      rw [h4]
      refine QuotientGroup.eq.2 ?_
      convert h7 using 1
      rw [map_mul f (s₀ * δ₀ * a')⁻¹, map_inv, map_mul f (τ ^ n), map_zpow, zpow_add]; group
    exact disjoint_left.1 hSc.1 h1 ((hZ _).2 (Quot.mem_loop.2 ⟨_, s, hs, h6⟩))
  -- the point of the layer that is farthest from the loop
  let φ : G ⧸ DD f b' c' → ℝ := fun p => if h : Lay f K p then fa d Q.hm Q.hl h.choose_spec.choose else 0
  have hφ : ∀ (i : ℤ) (w : Tri m l), w ∈ Al m l K → φ (f τ ^ i * f w : G) = fa d Q.hm Q.hl w := by
    intro i w hw
    have h : Lay f K ((f τ ^ i * f w : G) : G ⧸ DD f b' c') := ⟨i, w, hw, rfl⟩
    simp only [φ, dif_pos h]
    obtain ⟨h5, h6⟩ := h.choose_spec.choose_spec
    exact fa_uniq Q d (by omega) h5 hw h6.symm
  have hp₀ : (g₀ : G ⧸ DD f b' c') ∈ S.filter (Lay f K) :=
    mem_filter.2 ⟨h1, i₀, _, Al_mono hK2 hw₀, by rw [h4]⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image (S.filter (Lay f K)) φ ⟨_, hp₀⟩
  obtain ⟨hpS, i, w, hw, rfl⟩ := mem_filter.1 hp
  obtain ⟨δ, hδ, hlt⟩ := grow d Q.hm Q.hl w
  have hw1 : w * δ * a' ∈ Al m l (K + 1) := Al_mul (Al_mul hw (Al_D hδ)) Al_a
  have e1 : ((f τ ^ i * f (w * δ) : G) : G ⧸ DD f b' c') = (f τ ^ i * f w : G) := by
    rw [map_mul, ← mul_assoc]; exact Quot.mk_D _ hδ
  have e2 : f τ ^ i * f (w * δ) * f a' = f τ ^ i * f (w * δ * a') := by rw [map_mul f (w * δ), mul_assoc]
  have hq := hSc.2 (f τ ^ i * f (w * δ)) (by rw [e1]; exact hpS)
  rw [e2] at hq
  have hm0 := hmax _ hp₀
  rw [h4, hφ _ _ (Al_mono hK2 hw₀), hφ _ _ hw] at hm0
  rcases hq with hq | hq
  · obtain ⟨i', w', hw', h6⟩ := hK _ hq ⟨i, _, hw1, rfl⟩
    have h7 := hmax _ (mem_filter.2 ⟨hq, i', w', hw', h6⟩)
    rw [h6, hφ _ _ hw', hφ _ _ hw] at h7
    have h8 := fa_uniq Q d (K := K + 1) (by omega) hw1 (Al_mono (by omega) hw') h6
    linarith
  · obtain ⟨i', s, hs, h6⟩ := Quot.mem_loop.1 ((hZ _).1 hq)
    have h8 := fa_uniq Q d (K := K + 1) (by omega) hw1 (Al_mono (by omega) (Q.s_mem hs)) h6
    have h9 := far d Q.hm Q.hl hs₀ hδ₀ hon (g := s) ⟨0, s, hs, by simpa using SP.refl _⟩
    linarith

end SmallOrders
