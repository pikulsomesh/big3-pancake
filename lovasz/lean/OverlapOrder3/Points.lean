import Order3.Cuts

/-! Small cuts of the hexagon graph when the faces are long and a face has many neighbours. A point
is a coset of `⟨a, c⟩`. If few edges leave a set of hexagons, the set or its complement contains no
whole face, and then it is small. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable (T : Trio G)

/-- The stabiliser of a point. -/
def Dp : Subgroup G := Subgroup.closure {T.a, T.c}

lemma a_mem : T.a ∈ T.Dp := Subgroup.subset_closure (by simp)
lemma c_mem : T.c ∈ T.Dp := Subgroup.subset_closure (by simp)

noncomputable instance : DecidableEq (G ⧸ T.Dp) := Classical.decEq _

/-- The point of a dart. -/
def pt (g : G) : G ⧸ T.Dp := QuotientGroup.mk g

lemma pt_eq {x y : G} : T.pt x = T.pt y ↔ x⁻¹ * y ∈ T.Dp := QuotientGroup.eq

lemma pt_mul (x : G) {d : G} (hd : d ∈ T.Dp) : T.pt (x * d) = T.pt x := by
  rw [eq_comm, pt_eq]; simpa using hd

lemma pt_left (g : G) {x y : G} : T.pt (g * x) = T.pt (g * y) ↔ T.pt x = T.pt y := by
  rw [pt_eq, pt_eq]; group

/-- What is needed about the overlap of `⟨a, c⟩` and `b⟨a, c⟩b`, and about the closed walk. -/
structure Big (T : Trio G) (m : ℕ) : Prop where
  far : ∀ j : ℤ, T.b * (T.a * T.c) ^ j * T.b ∈ T.Dp → (m : ℤ) ∣ j
  refl : ∀ d ∈ T.Dp, T.b * d * T.b ∈ T.Dp → T.χ d = 1
  ring1 : ∀ i : ℤ, T.t ^ i ∈ T.Dp → T.t ^ i = 1
  ring2 : ∀ i : ℤ, T.b * T.t ^ i ∉ T.Dp
  ring3 : ∀ i : ℤ, T.b * T.t ^ i * T.b ∈ T.Dp → T.t ^ i = 1

variable {T}

lemma φ_e {g : G} (h : T.χ g = 1) : T.zig.φ g = g * T.c := T.tau_b_e h
lemma φ_o {g : G} (h : T.χ g = -1) : T.zig.φ g = g * T.a := T.tau_b_o h

lemma pt_φ (g : G) : T.pt (T.zig.φ g) = T.pt g := by
  rcases T.x1 g with h | h
  · rw [φ_e h]; exact T.pt_mul g T.c_mem
  · rw [φ_o h]; exact T.pt_mul g T.a_mem

/-- Closed under the two steps of the face. -/
lemma face_closed {S : Finset G} (h : ∀ g ∈ S, T.zig.φ g ∈ S) :
    (∀ g ∈ S, g * T.a ∈ S) ∧ ∀ g ∈ S, g * T.c ∈ S := by
  have h1 : S.image T.zig.φ = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 h) (Finset.card_image_of_injective _ fun _ _ => T.zig.φ_inj).ge
  have h2 : ∀ g ∈ S, T.zig.ψ g ∈ S := by
    intro g hg
    rw [← h1] at hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hg
    rwa [T.zig.ψφ]
  have hψ : ∀ g, T.χ g = 1 → T.zig.ψ g = g * T.a := fun g hg => by
    apply T.zig.φ_inj
    rw [T.zig.φψ, φ_o (by rw [T.x_a, hg]), mul_assoc, T.a2, mul_one]
  have hψ' : ∀ g, T.χ g = -1 → T.zig.ψ g = g * T.c := fun g hg => by
    apply T.zig.φ_inj
    rw [T.zig.φψ, φ_e (by rw [T.x_c, hg, neg_neg]), mul_assoc, T.c2, mul_one]
  constructor <;> intro g hg <;> rcases T.x1 g with hx | hx
  · rw [← hψ g hx]; exact h2 g hg
  · rw [← φ_o hx]; exact h g hg
  · rw [← φ_e hx]; exact h g hg
  · rw [← hψ' g hx]; exact h2 g hg

open Classical in
/-- The points whose face lies in `A`. -/
noncomputable def whole (T : Trio G) (A : Finset G) : Finset (G ⧸ T.Dp) :=
  Finset.univ.filter fun p => ∀ y, T.pt y = p → y ∈ A

/-- The points at the edges that leave `A`. -/
noncomputable def cross (T : Trio G) (A : Finset G) : Finset (G ⧸ T.Dp) :=
  (cut T.zig Finset.univ A).image T.pt

lemma mem_whole {A : Finset G} {p : G ⧸ T.Dp} : p ∈ whole T A ↔ ∀ y, T.pt y = p → y ∈ A := by
  simp [whole]

lemma card_cross (A : Finset G) : (cross T A).card ≤ (cut T.zig Finset.univ A).card :=
  Finset.card_image_le

/-- A point with a dart in `A` is whole or lies at a leaving edge. -/
lemma whole_of {A : Finset G} (hA : TC T.zig A) {x : G} (hx : x ∈ A) (hc : T.pt x ∉ cross T A) :
    T.pt x ∈ whole T A := by
  classical
  have h1 := face_closed (T := T) (S := A.filter fun y => T.pt y = T.pt x) (by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨?_, by rw [pt_φ, hg.2]⟩
    refine hA _ ?_
    by_contra h
    exact hc (Finset.mem_image.2 ⟨g, mem_cut.2 ⟨hg.1, Finset.mem_univ _, h⟩, hg.2⟩))
  have key : ∀ d ∈ T.Dp, x * d ∈ A.filter fun y => T.pt y = T.pt x := by
    intro d hd
    induction hd using Subgroup.closure_induction_right with
    | one => simpa using hx
    | mul_right y _ s hs ih =>
      rw [← mul_assoc]
      rcases hs with rfl | rfl
      exacts [h1.1 _ ih, h1.2 _ ih]
    | mul_inv_cancel y _ s hs ih =>
      rw [← mul_assoc]
      rcases hs with rfl | rfl
      · rw [T.ai]; exact h1.1 _ ih
      · rw [T.ci]; exact h1.2 _ ih
  rw [mem_whole]
  intro y hy
  have := key (x⁻¹ * y) (T.pt_eq.1 hy.symm)
  rw [mul_inv_cancel_left] at this
  exact (Finset.mem_filter.1 this).1

lemma whole_b {A : Finset G} (hA : TC T.zig A) {x : G} (hx : T.pt x ∈ whole T A) : x * T.b ∈ A := by
  have h1 := mem_whole.1 hx _ (pt_φ x)
  exact (T.zig.TC_iff hA).1 h1

lemma compl_TC {A : Finset G} (h : TC T.zig A) : TC T.zig Aᶜ := fun g hg => by
  rw [Finset.mem_compl] at hg ⊢; exact fun hh => hg ((T.zig.TC_iff h).1 hh)

section
variable {m : ℕ} (B : Big T m)
include B

/-- Neighbours of a point, `m` of each kind, are different. -/
lemma nbr_inj (x : G) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : T.pt (x * (T.a * T.c) ^ (i : ℤ) * T.b) = T.pt (x * (T.a * T.c) ^ (j : ℤ) * T.b)) : i = j := by
  rw [pt_eq] at h
  have h2 := B.far (-(i : ℤ) + j) (by
    rw [show T.b * (T.a * T.c) ^ (-(i : ℤ) + j) * T.b =
      (x * (T.a * T.c) ^ (i : ℤ) * T.b)⁻¹ * (x * (T.a * T.c) ^ (j : ℤ) * T.b) by
        rw [zpow_add, mul_inv_rev, mul_inv_rev, T.bi, zpow_neg]; group]
    exact h)
  obtain ⟨q, hq⟩ := h2
  have hq0 : q = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have : (m : ℤ) * q ≤ m * (-1) := by gcongr; omega
      omega
    · have : (m : ℤ) * 1 ≤ m * q := by gcongr; omega
      omega
  subst hq0; omega

/-- Many neighbours avoid a small set of points. -/
lemma nbr_many (x : G) (S : Finset (G ⧸ T.Dp)) :
    m ≤ ((Finset.range m).image fun j : ℕ => T.pt (x * (T.a * T.c) ^ (j : ℤ) * T.b)).card ∧
    m ≤ (((Finset.range m).image fun j : ℕ => T.pt (x * (T.a * T.c) ^ (j : ℤ) * T.b)) \ S).card
      + S.card := by
  have h1 : ((Finset.range m).image fun j : ℕ => T.pt (x * (T.a * T.c) ^ (j : ℤ) * T.b)).card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact nbr_inj B x (by simpa using hi) (by simpa using hj) h
  have h2 := Finset.le_card_sdiff S
    ((Finset.range m).image fun j : ℕ => T.pt (x * (T.a * T.c) ^ (j : ℤ) * T.b))
  omega

lemma rot_mem (j : ℤ) : (T.a * T.c) ^ j ∈ T.Dp :=
  Subgroup.zpow_mem _ (Subgroup.mul_mem _ T.a_mem T.c_mem) j

omit B in
lemma evenAut {g : G} (hg : T.χ g = 1) : Aut T.zig (Equiv.mulLeft g) := by
  refine ⟨fun h => (mul_assoc _ _ _).symm, fun h => ?_⟩
  change g * T.tau h = T.tau (g * h)
  have : T.χ (g * h) = T.χ h := by rw [map_mul, hg, one_mul]
  rw [tau, tau, this]
  split_ifs <;> simp only [mul_assoc]

/-- **Small cuts.** A set of hexagons with few leaving edges does not have a whole face on both
sides. -/
theorem no_big_cut {A₀ : Finset G} (h₀ : TC T.zig A₀)
    (hc : 4 * (cut T.zig Finset.univ A₀).card < m) (h1 : (whole T A₀).Nonempty)
    (h2 : (whole T A₀ᶜ).Nonempty) : False := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (G ⧸ T.Dp) := ⟨_, rfl⟩
  have hle : ∀ S : Finset (G ⧸ T.Dp), S.card ≤ N := fun S => hN ▸ Finset.card_le_univ S
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun A : Finset G =>
      TC T.zig A ∧ (whole T A).Nonempty ∧ (whole T Aᶜ).Nonempty)
    (fun B => (cut T.zig Finset.univ B).card * (N + 1) + (whole T B).card)
    ⟨A₀, by simpa using ⟨h₀, h1, h2⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hmin
  obtain ⟨hA, hw, hw'⟩ := hA
  have key : ∀ B : Finset G, TC T.zig B → (whole T B).Nonempty → (whole T Bᶜ).Nonempty →
      (cut T.zig Finset.univ A).card ≤ (cut T.zig Finset.univ B).card ∧
      ((cut T.zig Finset.univ B).card ≤ (cut T.zig Finset.univ A).card →
        (whole T A).card ≤ (whole T B).card) := by
    intro B hB h3 h4
    have h5 := hmin B ⟨hB, h3, h4⟩
    have h6 : (cut T.zig Finset.univ A).card ≤ (cut T.zig Finset.univ B).card := by
      by_contra hlt
      have h7 : ((cut T.zig Finset.univ B).card + 1) * (N + 1)
          ≤ (cut T.zig Finset.univ A).card * (N + 1) := Nat.mul_le_mul_right _ (by omega)
      have h8 := hle (whole T B)
      rw [add_mul, one_mul] at h7
      omega
    refine ⟨h6, fun h => ?_⟩
    rw [le_antisymm h h6] at h5
    omega
  have hcA : 4 * (cut T.zig Finset.univ A).card < m := by
    have := (key A₀ h₀ h1 h2).1; omega
  obtain ⟨c, hcd⟩ : ∃ c, c = (cut T.zig Finset.univ A).card := ⟨_, rfl⟩
  have hhalf : 2 * (whole T A).card ≤ N := by
    have h3 := (key Aᶜ (compl_TC hA) hw' (by rwa [compl_compl])).2 (T.zig.cut_compl A).le
    have h4 : Disjoint (whole T A) (whole T Aᶜ) := by
      rw [Finset.disjoint_left]
      intro p h5 h6
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
      exact Finset.mem_compl.1 (mem_whole.1 h6 y rfl) (mem_whole.1 h5 y rfl)
    have h5 := hle (whole T A ∪ whole T Aᶜ)
    rw [Finset.card_union_of_disjoint h4] at h5
    omega
  -- rotations at a whole point preserve the whole points
  have rot : ∀ x, T.pt x ∈ whole T A → ∀ k : ℤ, ∀ y,
      T.pt y ∈ whole T A → T.pt (x * (T.a * T.c) ^ (-k) * x⁻¹ * y) ∈ whole T A := by
    intro x hx k
    set g := x * (T.a * T.c) ^ k * x⁻¹ with hg
    have hgi : g⁻¹ = x * (T.a * T.c) ^ (-k) * x⁻¹ := by rw [hg, zpow_neg]; group
    have hxg : T.χ g = 1 := by
      rw [hg, map_mul, map_mul, map_zpow, map_mul, T.xa, T.xc, map_inv]; simp
    set A' := tr (Equiv.mulLeft g) A with hA'
    have mA' : ∀ y, y ∈ A' ↔ g⁻¹ * y ∈ A := fun y => mem_tr
    have tA' : TC T.zig A' := tr_TC (evenAut hxg) hA
    have cA' : (cut T.zig Finset.univ A').card = c := by
      rw [hA', cut_tr (evenAut hxg) _ A (Zig.tr_univ _), card_tr, hcd]
    have wA' : ∀ y, T.pt y ∈ whole T A' ↔ T.pt (g⁻¹ * y) ∈ whole T A := by
      intro y
      rw [mem_whole, mem_whole]
      constructor
      · intro h z hz
        have := h (g * z) (by rw [← T.pt_left g⁻¹, inv_mul_cancel_left]; exact hz)
        rwa [mA', inv_mul_cancel_left] at this
      · intro h z hz
        rw [mA']; exact h _ ((T.pt_left _).2 hz)
    have wc : (whole T A').card = (whole T A).card := by
      have : whole T A' = (whole T A).image (fun p => g • p) := by
        ext p
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
        rw [Finset.mem_image]
        refine (wA' y).trans ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
        · change T.pt (g * (g⁻¹ * y)) = T.pt y; rw [mul_inv_cancel_left]
        · rintro ⟨q, hq, h⟩
          obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
          have h : T.pt (g * z) = T.pt y := h
          have h' : T.pt (g⁻¹ * y) = T.pt z := by
            rw [← T.pt_left g, mul_inv_cancel_left]; exact h.symm
          rw [h']; exact hq
      rw [this, Finset.card_image_of_injective _ (MulAction.injective g)]
    have hx' : T.pt x ∈ whole T A' := by
      rw [wA', hgi, inv_mul_cancel_right, T.pt_mul _ (rot_mem B _)]; exact hx
    -- many common whole points
    have hI : 2 * c < (whole T A ∩ whole T A').card := by
      have h3 := (nbr_many B x (cross T A ∪ cross T A')).2
      have h4 := Finset.card_union_le (cross T A) (cross T A')
      have h5 := card_cross (T := T) A
      have h6 := card_cross (T := T) A'
      have h7 := Finset.card_le_card (s := ((Finset.range m).image fun j : ℕ =>
          T.pt (x * (T.a * T.c) ^ (j : ℤ) * T.b)) \ (cross T A ∪ cross T A'))
        (t := whole T A ∩ whole T A') (by
          intro p hp
          rw [Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_image] at hp
          obtain ⟨⟨j, -, rfl⟩, h8, h9⟩ := hp
          have e := T.pt_mul x (rot_mem B (j : ℤ))
          exact Finset.mem_inter.2 ⟨whole_of hA (whole_b hA (by rw [e]; exact hx)) h8,
            whole_of tA' (whole_b tA' (by rw [e]; exact hx')) h9⟩)
      omega
    have wi : whole T (A ∩ A') = whole T A ∩ whole T A' := by
      ext p; simp only [Finset.mem_inter, mem_whole]
      exact ⟨fun h => ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩, fun h y hy =>
        ⟨h.1 y hy, h.2 y hy⟩⟩
    have ni : (whole T (A ∩ A')).Nonempty := by
      rw [wi, ← Finset.card_pos]; omega
    have nu : (whole T (A ∪ A')ᶜ).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h3 : (Finset.univ : Finset (G ⧸ T.Dp)) ⊆
          (whole T A ∪ whole T A') ∪ (cross T A ∪ cross T A') := by
        intro p _
        by_contra hp
        simp only [Finset.mem_union, not_or] at hp
        have : p ∈ whole T (A ∪ A')ᶜ := by
          rw [mem_whole]
          rintro y rfl
          rw [Finset.mem_compl, Finset.mem_union, not_or]
          exact ⟨fun h => hp.1.1 (whole_of hA h hp.2.1), fun h => hp.1.2 (whole_of tA' h hp.2.2)⟩
        rw [hem] at this; simp at this
      have h4 := Finset.card_le_card h3
      rw [Finset.card_univ, ← hN] at h4
      have h5 := Finset.card_union_le (whole T A ∪ whole T A') (cross T A ∪ cross T A')
      have h6 := Finset.card_union_le (cross T A) (cross T A')
      have h7 := Finset.card_union_add_card_inter (whole T A) (whole T A')
      have h8 := card_cross (T := T) A
      have h9 := card_cross (T := T) A'
      omega
    have h3 := cut_inter_union (H := T.zig) Finset.univ A A'
    have h4 := (key _ (hA.union tA') (hw.mono fun p hp => by
      rw [mem_whole] at hp ⊢; exact fun y hy => Finset.mem_union_left _ (hp y hy)) nu).1
    have h5 := (key _ (hA.inter tA') ni (hw'.mono fun p hp => by
      rw [mem_whole] at hp ⊢
      intro y hy
      have := hp y hy
      rw [Finset.mem_compl] at this ⊢
      exact fun h => this (Finset.mem_inter.1 h).1)).2 (by omega)
    rw [wi] at h5
    have h6 : whole T A ∩ whole T A' = whole T A :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left h5
    have h7 : whole T A = whole T A' :=
      Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h6) wc.le
    intro y hy
    rw [← hgi, ← wA', ← h7]; exact hy
  obtain ⟨p, hp⟩ := hw
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  have hall := T.mul_closed (A := {y | T.pt y ∈ whole T A})
    (fun y hy => by simpa [T.pt_mul y T.a_mem] using hy)
    (fun y hy => by
      have h3 := (nbr_many B y (cross T A)).2
      have h5 := card_cross (T := T) A
      obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < (((Finset.range m).image fun j : ℕ =>
          T.pt (y * (T.a * T.c) ^ (j : ℤ) * T.b)) \ cross T A).card by omega)
      rw [Finset.mem_sdiff, Finset.mem_image] at hp
      obtain ⟨⟨j, -, rfl⟩, h8⟩ := hp
      have e := T.pt_mul y (rot_mem B (j : ℤ))
      have h9 := rot y hy j _ (whole_of hA (whole_b hA (by rw [e]; exact hy)) h8)
      rwa [show y * (T.a * T.c) ^ (-(j : ℤ)) * y⁻¹ * (y * (T.a * T.c) ^ (j : ℤ) * T.b) = y * T.b by
        rw [zpow_neg]; group] at h9)
    (fun y hy => by simpa [T.pt_mul y T.c_mem] using hy) ⟨x, hp⟩
  obtain ⟨q, hq⟩ := hw'
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  exact Finset.mem_compl.1 (mem_whole.1 hq z rfl) (mem_whole.1 (hall z) z rfl)

omit B in
lemma φ2_e {g : G} (h : T.χ g = 1) (n : ℕ) : T.zig.φ^[2 * n] g = g * (T.a * T.c) ^ (-(n : ℤ)) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply,
      Function.iterate_succ_apply, φ_e h, φ_o (by rw [T.x_c, h]), ih (by rw [T.x_a, T.x_c, h, neg_neg])]
    rw [show (-((n + 1 : ℕ) : ℤ)) = -1 + -(n : ℤ) by push_cast; ring, zpow_add, zpow_neg_one,
      mul_inv_rev, T.ai, T.ci]
    simp only [mul_assoc]

omit B in
lemma φ2_o {g : G} (h : T.χ g = -1) (n : ℕ) : T.zig.φ^[2 * n] g = g * (T.a * T.c) ^ (n : ℤ) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Function.iterate_succ_apply,
      Function.iterate_succ_apply, φ_o h, φ_e (by rw [T.x_a, h, neg_neg]), ih (by rw [T.x_c, T.x_a, h, neg_neg])]
    rw [show ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) by push_cast; ring, zpow_add, zpow_one]
    simp only [mul_assoc]

/-- A set with few leaving edges that contains a long piece of a face contains a whole face. -/
lemma whole_of_arc {X : Finset G} (hX : TC T.zig X) {c : ℕ}
    (hc : (cut T.zig Finset.univ X).card ≤ c) (hm : c < m) {x : G}
    (hx : ∀ i ≤ 2 * c + 1, T.zig.φ^[i] x ∈ X) : (whole T X).Nonempty := by
  classical
  have key : ∀ f : ℕ → G ⧸ T.Dp, (∀ i, f i = T.pt (T.zig.φ^[2 * i] x * T.b)) →
      (∀ i < m, ∀ j < m, f i = f j → i = j) → (whole T X).Nonempty := by
    intro f hf hinj
    have h1 : ((Finset.range (c + 1)).image f).card = c + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj h
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hinj i (by omega) j (by omega) h
    have h2 := Finset.le_card_sdiff (cross T X) ((Finset.range (c + 1)).image f)
    have h3 := card_cross (T := T) X
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (show 0 < ((Finset.range (c + 1)).image f \ cross T X).card by
      omega)
    rw [Finset.mem_sdiff, Finset.mem_image] at hp
    obtain ⟨⟨i, hi, rfl⟩, h4⟩ := hp
    rw [Finset.mem_range] at hi
    rw [hf] at h4
    refine ⟨_, whole_of hX ?_ h4⟩
    have h5 := hx (2 * i + 1) (by omega)
    rw [Function.iterate_succ_apply'] at h5
    exact (T.zig.TC_iff hX).1 h5
  rcases T.x1 x with h | h
  · refine key _ (fun _ => rfl) fun i hi j hj h1 => ?_
    rw [φ2_e h, φ2_e h, pt_eq] at h1
    refine (nbr_inj B 1 hj hi ?_).symm
    rw [pt_eq]
    convert h1 using 1
    simp only [mul_inv_rev, zpow_neg]; group
  · refine key _ (fun _ => rfl) fun i hi j hj h1 => ?_
    rw [φ2_o h, φ2_o h] at h1
    exact nbr_inj B x hi hj h1

/-- A set with few leaving edges and no whole face is small. -/
lemma card_of_no_whole {X : Finset G} (hX : TC T.zig X) {c : ℕ}
    (hc : (cut T.zig Finset.univ X).card ≤ c) (hm : c < m) (hw : ¬ (whole T X).Nonempty) :
    X.card ≤ c * (2 * c + 2) := by
  classical
  have h1 : ∀ x ∈ X, ∃ i < 2 * c + 2, T.zig.φ^[i] x ∈ cut T.zig Finset.univ X := by
    intro x hx
    by_contra hno
    push Not at hno
    apply hw
    refine whole_of_arc B hX hc hm (x := x) fun i hi => ?_
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      refine hX _ ?_
      by_contra h
      exact hno i (by omega) (mem_cut.2 ⟨ih (by omega), Finset.mem_univ _, h⟩)
  choose! f hf hf' using h1
  have h2 := Finset.card_le_card_of_injOn (s := X)
    (t := cut T.zig Finset.univ X ×ˢ Finset.range (2 * c + 2)) (fun x => (T.zig.φ^[f x] x, f x))
    (fun x hx => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact ⟨hf' x hx, hf x hx⟩) (by
      intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      rw [h.2] at h
      exact (Function.Injective.iterate (fun _ _ => T.zig.φ_inj) _) h.1)
  rw [Finset.card_product, Finset.card_range] at h2
  exact h2.trans (Nat.mul_le_mul_right _ hc)

end

end Trio
end Order3
