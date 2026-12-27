import OverlapOrder3.Count2
import OverlapOrder3.Seven
import OverlapOrder3.Split2

/-! A hexagon far from the closed walk, and a set `J` that contains the four hexagons at distance 2
from it. -/

set_option linter.unusedSectionVars false

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

/-- The hexagons at distance at most `n` from the hexagon of `h`. -/
def ball (H : Zig G) (h : G) : ℕ → Finset G
  | 0 => H.hex3 h
  | n + 1 => ball H h n ∪ (ball H h n).biUnion fun g => H.hex3 (H.α g)

namespace Zig
variable (H : Zig G)
include H

lemma ball_card (h : G) (n : ℕ) : (ball H h n).card ≤ 3 * 4 ^ n := by
  induction n with
  | zero => simp [ball, H.hex3_card]
  | succ n ih =>
    have h1 := Finset.card_union_le (ball H h n) ((ball H h n).biUnion fun g => H.hex3 (H.α g))
    have h2 : ((ball H h n).biUnion fun g => H.hex3 (H.α g)).card ≤ (ball H h n).card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun g _ => (H.hex3_card _).le
    rw [ball, pow_succ]
    omega

lemma ball_TC (h : G) (n : ℕ) : TC H (ball H h n) := by
  induction n with
  | zero => exact H.hex3_TC h
  | succ n ih =>
    refine ih.union fun g hg => ?_
    obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
    exact Finset.mem_biUnion.2 ⟨x, hx, H.hex3_TC _ _ hg⟩

/-- A small connected set lies in a ball. -/
lemma sub_ball {h : G} {A : Finset G} (hA : TC H A) (hc : Con H h A) (n : ℕ) :
    A ⊆ ball H h n ∨ 3 * (n + 1) ≤ (A ∩ ball H h n).card := by
  induction n with
  | zero =>
    right
    have h1 : H.hex3 h ⊆ A ∩ ball H h 0 :=
      Finset.subset_inter (H.hex3_sub hA hc.1) (by rw [ball])
    have := Finset.card_le_card h1
    rw [H.hex3_card] at this; omega
  | succ n ih =>
    have hs : ball H h n ⊆ ball H h (n + 1) := Finset.subset_union_left
    rcases ih with h1 | h1
    · exact Or.inl (h1.trans hs)
    by_cases e : A ∩ ball H h (n + 1) ⊆ ball H h n
    · left
      refine (hc.2 _ (H.ball_TC h n) ?_ fun g h2 h3 h4 => e (Finset.mem_inter.2 ⟨h4, ?_⟩)).trans hs
      · have : ∀ k, h ∈ ball H h k := fun k => by
          induction k with
          | zero => exact H.mem_hex3.2 rfl
          | succ k ih => exact Finset.mem_union_left _ ih
        exact this n
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, h2, H.mem_hex3.2 rfl⟩)
    · right
      obtain ⟨g, h2, h3⟩ := Finset.not_subset.1 e
      have h4 : A ∩ ball H h n ⊂ A ∩ ball H h (n + 1) :=
        (Finset.ssubset_iff_of_subset (Finset.inter_subset_inter_left hs)).2
          ⟨g, h2, fun h => h3 (Finset.mem_inter.1 h).2⟩
      have h5 := Finset.card_lt_card h4
      have h6 := H.card_three (hA.inter (H.ball_TC h n))
      have h7 := H.card_three (hA.inter (H.ball_TC h (n + 1)))
      omega

end Zig
end HexMap

namespace Order3

open HexMap Parity

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable {T : Trio G}

open Classical in
lemma F7_eq (h : G) : F7 T h = hexUnion T.zig (four T h ∪ {T.zig.hx h} ∪
    (Finset.univ : Finset Bool).image fun s => T.zig.hx (T.zig.α (two T h s))) := by
  classical
  ext g
  rw [mem_F7, mem_hexUnion, Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
  have e4 : T.zig.hx g ∈ four T h ↔ ∃ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) = T.zig.hx g := by
    simp [four]
  rw [e4]
  constructor
  · rintro (⟨s, h1⟩ | ⟨s, w, h1, h2⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨s, Finset.mem_univ _, h1.symm⟩)
    · left
      rcases mid_cases h1 with rfl | ⟨i, rfl⟩
      · right; rw [h2, T.zig.aa, hx_two]
      · exact Or.inl ⟨s, i, h2.symm⟩
  · rintro ((⟨s, i, h1⟩ | h1) | h1)
    · exact Or.inr ⟨s, _, hx_st _ _, h1.symm⟩
    · exact Or.inr ⟨true, T.zig.α h, rfl, by rw [T.zig.aa]; exact h1⟩
    · obtain ⟨s, -, h1⟩ := Finset.mem_image.1 h1
      exact Or.inl ⟨s, h1.symm⟩

lemma F7_con (h : G) : Con T.zig h (F7 T h) := by
  refine ⟨h_mem h, fun B hB hh hc g hg => ?_⟩
  have hx : ∀ {x y : G}, T.zig.hx x = T.zig.hx y → y ∈ B → x ∈ B := fun {x y} e hy =>
    T.zig.hex3_sub hB hy (T.zig.mem_hex3.2 e)
  have h2 : ∀ s, T.zig.α (two T h s) ∈ B := fun s =>
    hc _ (hx (hx_two h s) hh) (T.zig.hex3_sub (F7_TC h) (h_mem h) (T.zig.mem_hex3.2 (hx_two h s)))
      (mem_F7.2 (Or.inl ⟨s, rfl⟩))
  rcases mem_F7.1 hg with ⟨s, h1⟩ | ⟨s, w, h1, h3⟩
  · exact hx h1 (h2 s)
  · exact hx h3 (hc w (hx h1 (h2 s)) (mem_F7.2 (Or.inl ⟨s, h1⟩))
      (mem_F7.2 (Or.inr ⟨s, w, h1, rfl⟩)))

/-- Edges at the seven hexagons lie in every subspace that contains the edges at the four. -/
lemma F7_ev {h : G} (W : Submodule ℚ (Module.Dual ℚ (flow T.zig T.zig.V T.zig.V)))
    (hW : pairSpan ℚ T.zig.e1 T.zig.e2 (four T h) ≤ W) (hV : F7 T h ⊆ T.zig.V) :
    ∀ g ∈ F7 T h, T.zig.ev g ∈ W := by
  classical
  have ha : ∀ {g}, g ∈ F7 T h → T.zig.α g ∈ F7 T h → T.zig.ev (T.zig.α g) ∈ W → T.zig.ev g ∈ W := by
    intro g h1 h2 h3
    rw [T.zig.ev_a (hV h1) (hV h2)] at h3
    exact neg_mem_iff.1 h3
  -- the third edge of a hexagon
  have tri : ∀ x : G, T.zig.ev x ∈ W → T.zig.ev (T.zig.τ x) ∈ W →
      T.zig.ev (T.zig.τ (T.zig.τ x)) ∈ W := by
    intro x h1 h2
    have := T.zig.ev_t x
    rw [eq_neg_of_add_eq_zero_right this]
    exact W.neg_mem (W.add_mem h1 h2)
  have m4 : ∀ s i, T.zig.ev (T.zig.α (T.st i (two T h s))) ∈ W := by
    intro s i
    refine hW (pairSpan_mono _ _ ?_ (T.zig.ev_mem _))
    rintro _ rfl
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩)
  have inM : ∀ s w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) → w ∈ F7 T h := fun s w e =>
    mem_F7.2 (Or.inl ⟨s, e⟩)
  have inN : ∀ s w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) → T.zig.α w ∈ F7 T h := fun s w e =>
    mem_F7.2 (Or.inr ⟨s, w, e, rfl⟩)
  have mst : ∀ s i, T.zig.ev (T.st i (two T h s)) ∈ W := fun s i =>
    ha (inM s _ (hx_st _ _)) (inN s _ (hx_st _ _)) (m4 s i)
  have ma : ∀ s, T.zig.ev (T.zig.α (two T h s)) ∈ W := by
    intro s
    have := tri (T.st true (two T h s)) (mst s true) (mst s false)
    change T.zig.ev (T.zig.τ (T.zig.τ (T.zig.τ (T.zig.α (two T h s))))) ∈ W at this
    rwa [T.zig.ttt] at this
  have mt : ∀ s, T.zig.ev (two T h s) ∈ W := by
    intro s
    refine ha (by simpa [T.zig.aa] using inN s _ rfl) (inM s _ rfl) (ma s)
  have mh : ∀ g, T.zig.hx g = T.zig.hx h → T.zig.ev g ∈ W := by
    intro g hg
    rcases T.zig.hex_cases hg with rfl | rfl | rfl
    exacts [mt true, mt false, tri _ (mt true) (mt false)]
  have mm : ∀ s w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) → T.zig.ev w ∈ W := by
    intro s w hw
    rcases mid_cases hw with rfl | ⟨i, rfl⟩
    exacts [ma s, mst s i]
  intro g hg
  rcases mem_F7.1 hg with ⟨s, h1⟩ | ⟨s, w, h1, h2⟩
  · exact mm s g h1
  · rcases mid_cases h1 with rfl | ⟨i, rfl⟩
    · exact mh g (by rw [h2, T.zig.aa, hx_two])
    · refine hW (pairSpan_mono _ _ ?_ (T.zig.ev_mem _))
      rintro _ rfl
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, h2.symm⟩)

section
variable {m : ℕ} (B : Big T m)
include B

lemma F7_card (hm : 3 ≤ m) (ht : 2 < orderOf T.t) (h : G) : (F7 T h).card = 21 := by
  classical
  rw [F7_eq, T.zig.hexUnion_card]
  have odd : ∀ {x y : G}, T.χ x = - T.χ y → T.zig.hx x ≠ T.zig.hx y := by
    intro x y h e
    rw [x_hx e] at h
    rcases T.x1 y with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have h1 : T.zig.hx h ∉ four T h := by
    intro h1
    obtain ⟨⟨s, i⟩, -, h2⟩ := Finset.mem_image.1 h1
    refine hx2 B hm i true (two T h s) ?_
    rw [hx_st, hx_two]; exact h2
  have h2 : ((Finset.univ : Finset Bool).image fun s => T.zig.hx (T.zig.α (two T h s))).card = 2 := by
    rw [Finset.card_image_of_injective]
    · rfl
    · intro s s' e
      have := nb_inj B hm (by rw [hx_two, hx_two]) e
      cases s <;> cases s' <;>
        first | rfl | exact absurd this (two_ne h) | exact absurd this.symm (two_ne h)
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, card_four B hm ht, h2]
  · rfl
  · exact Finset.disjoint_singleton_right.2 h1
  · rw [Finset.disjoint_right]
    intro q hq h3
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_union.1 h3 with h3 | h3
    · obtain ⟨⟨s', i⟩, -, h4⟩ := Finset.mem_image.1 h3
      exact odd (by rw [x_α, x_st, x_α, x_two, x_two, neg_neg]) h4
    · exact odd (by rw [x_α, x_two]) (Finset.mem_singleton.1 h3)

lemma D_le : T.zig.D.card ≤ 2 * orderOf T.t := by
  classical
  have h1 : T.zig.D ⊆ (Finset.range (orderOf T.t)).image (fun i : ℕ => T.t ^ i) ∪
      (Finset.range (orderOf T.t)).image fun i : ℕ => T.t ^ i * T.b := by
    intro d hd
    have key : ∀ i : ℤ, ∃ j ∈ Finset.range (orderOf T.t), T.t ^ j = T.t ^ i := by
      intro i
      have hp : (0 : ℤ) < orderOf T.t := by exact_mod_cast orderOf_pos T.t
      refine ⟨(i % orderOf T.t).toNat, Finset.mem_range.2 ?_, ?_⟩
      · have := Int.emod_lt_of_pos i hp
        have := Int.emod_nonneg i hp.ne'
        omega
      · rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i hp.ne'), zpow_mod_orderOf]
    obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hd
    · obtain ⟨j, hj, e⟩ := key i
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, e⟩)
    · obtain ⟨j, hj, e⟩ := key i
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, by rw [e]⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_image_le (s := Finset.range (orderOf T.t)) (f := fun i : ℕ => T.t ^ i)
  have h4 := Finset.card_image_le (s := Finset.range (orderOf T.t)) (f := fun i : ℕ => T.t ^ i * T.b)
  rw [Finset.card_range] at h3 h4
  omega

lemma ord_le_D : orderOf T.t ≤ T.zig.D.card := by
  classical
  rw [← Finset.card_range (orderOf T.t)]
  refine Finset.card_le_card_of_injOn (fun i : ℕ => T.t ^ i)
    (fun i _ => T.mem_D.2 ⟨i, Or.inl (zpow_natCast _ _).symm⟩) fun i hi j hj h => ?_
  exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) h

/-- The group is large compared to the walk. -/
lemma mul_le : orderOf T.t * m ≤ Fintype.card G := by
  classical
  rw [← Finset.card_range (orderOf T.t), ← Finset.card_range m, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => T.t ^ p.1 * (T.a * T.c) ^ p.2)
    (fun _ _ => Finset.mem_univ _) ?_
  rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 e
  obtain ⟨h1, h1'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 h1)
  obtain ⟨h2, h2'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 h2)
  simp only [Finset.mem_range] at h1 h1' h2 h2'
  have e : T.t ^ i * (T.a * T.c) ^ j = T.t ^ i' * (T.a * T.c) ^ j' := e
  have hr : ∀ j : ℕ, (T.a * T.c) ^ j ∈ T.Dp := fun j => pow_mem (mul_mem T.a_mem T.c_mem) j
  have h3 : T.t ^ (i : ℤ) = T.t ^ (i' : ℤ) := by
    refine pt_walk B (d := 1) (ε := 1) (Or.inl ⟨rfl, rfl⟩) ?_
    rw [mul_one, mul_one, zpow_natCast, zpow_natCast, ← T.pt_mul _ (hr j), e, T.pt_mul _ (hr j')]
  rw [zpow_natCast, zpow_natCast] at h3
  have h4 : i = i' := pow_injOn_Iio_orderOf h1 h2 h3
  subst h4
  have h5 : j = j' := pow_injOn_Iio_orderOf (h1'.trans_le (le_ord B)) (h2'.trans_le (le_ord B))
    (mul_left_cancel e)
  rw [h5]

/-- There is an even dart far from the walk. -/
lemma exists_far (n : ℕ) (hn' : 1457 < n) (hm : 64 * 4 ^ n ≤ m) : ∃ h : G, T.χ h = 1 ∧
    ∀ A : Finset G, TC T.zig A → Con T.zig h A → A.card ≤ 4374 → A ⊆ T.zig.V := by
  classical
  by_contra hno
  push Not at hno
  have hb := T.zig.ball_card 1 n
  generalize (4 : ℕ) ^ n = P at hm hb
  set K := ball T.zig 1 n with hK
  let C := Finset.univ.filter fun g => g ∈ T.zig.C
  have hC : C.card = 3 * T.zig.D.card := by
    rw [← T.zig.ncard_C, ← Set.ncard_coe_finset]; congr 1; ext g; simp [C]
  let S := (C ×ˢ K).image fun p => p.1 * p.2⁻¹
  have hS : S.card ≤ C.card * K.card := by
    rw [← Finset.card_product]; exact Finset.card_image_le
  have he : ∀ g, T.χ g = 1 → g ∈ S := by
    intro g hg
    obtain ⟨A, hA, hc, hcard, hn⟩ := hno g hg
    obtain ⟨x, hx, hxC⟩ := Finset.not_subset.1 hn
    have hxC : x ∈ T.zig.C := by
      by_contra h; exact hxC (T.zig.mem_V.2 h)
    -- move `g` to `1`
    have au := evenAut (T := T) hg
    let A' := Finset.univ.filter fun y => g * y ∈ A
    have mA : ∀ {y}, y ∈ A' ↔ g * y ∈ A := by simp [A']
    have ha : ∀ y, g * T.zig.α y = T.zig.α (g * y) := fun y => au.1 y
    have ht : ∀ y, g * T.zig.τ y = T.zig.τ (g * y) := fun y => au.2 y
    have hA' : TC T.zig A' := fun y hy => by
      rw [mA] at hy ⊢; rw [ht]; exact hA _ hy
    have hc' : Con T.zig 1 A' := by
      refine ⟨mA.2 (by rw [mul_one]; exact hc.1), fun E hE h1 hcl y hy => ?_⟩
      have := hc.2 (Finset.univ.filter fun y => g⁻¹ * y ∈ E) (fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have := hE _ hy
          rwa [show T.zig.τ (g⁻¹ * y) = g⁻¹ * T.zig.τ y by
            rw [eq_inv_mul_iff_mul_eq, ht, mul_inv_cancel_left]] at this)
        (by simpa using h1) (fun y hy h2 h3 => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          have e : T.zig.α (g⁻¹ * y) = g⁻¹ * T.zig.α y := by
            rw [eq_inv_mul_iff_mul_eq, ha, mul_inv_cancel_left]
          rw [← e]
          refine hcl _ hy (mA.2 (by rwa [mul_inv_cancel_left])) (mA.2 ?_)
          rwa [e, mul_inv_cancel_left]) (mA.1 hy)
      simpa using this
    have hcard' : A'.card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun y => g * y) (fun y hy => mA.1 hy)
        fun _ _ _ _ e => mul_left_cancel e
    have h5 : A' ⊆ K := (T.zig.sub_ball hA' hc' n).resolve_right fun h => by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := A') (s₂ := ball T.zig 1 n))
      omega
    refine Finset.mem_image.2 ⟨(x, g⁻¹ * x), Finset.mem_product.2 ⟨by simpa [C] using hxC, h5 (mA.2 ?_)⟩, ?_⟩
    · rwa [mul_inv_cancel_left]
    · simp
  have hU : Fintype.card G ≤ S.card + S.card := by
    have h1 : (Finset.univ : Finset G) ⊆ S ∪ S.image (fun g => g * T.b) := by
      intro g _
      rcases T.x1 g with h | h
      · exact Finset.mem_union_left _ (he g h)
      · exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨g * T.b, he _ (by rw [T.x_b, h, neg_neg]), by rw [mul_assoc, T.b2, mul_one]⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_image_le (s := S) (f := fun g => g * T.b)
    rw [Finset.card_univ] at h2; omega
  have h1 := D_le B
  have h2 := mul_le B
  have hk : 0 < orderOf T.t := orderOf_pos _
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · have : (1 : G) ∈ K := by
        have : ∀ k, (1 : G) ∈ ball T.zig 1 k := fun k => by
          induction k with
          | zero => exact T.zig.mem_hex3.2 rfl
          | succ k ih => exact Finset.mem_union_left _ ih
        exact this _
      have := Finset.card_pos.2 ⟨_, this⟩
      omega
    · exact h
  have h3 : C.card * K.card ≤ (6 * orderOf T.t) * (3 * P) := Nat.mul_le_mul (by omega) hb
  have h4 : orderOf T.t * (64 * P) ≤ orderOf T.t * m := Nat.mul_le_mul_left _ hm
  have h5 : 0 < orderOf T.t * P := Nat.mul_pos hk hP
  have e1 : (6 * orderOf T.t) * (3 * P) = 18 * (orderOf T.t * P) := by ring
  have e2 : orderOf T.t * (64 * P) = 64 * (orderOf T.t * P) := by ring
  omega

/-- A set `J` that contains the four hexagons at distance 2 from a hexagon far from the walk. -/
theorem exists_tree (hm : 4 ^ 1461 ≤ m) (hk : 181 ≤ orderOf T.t) : ∃ h : G, T.χ h = 1 ∧
    F7 T h ⊆ T.zig.V ∧ (∀ g ∈ F7 T h, T.zig.α g ∈ T.zig.V) ∧
    (∀ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) ≠ T.zig.hx h) ∧
    ∃ S, four T h ⊆ S ∧ Tree T.zig (hexUnion T.zig S) ∧
      2 * S.card = Module.finrank ℚ (flow T.zig T.zig.V T.zig.V) := by
  classical
  obtain ⟨h, hh, hf⟩ := exists_far B 1458 (by norm_num) (by
    rwa [show 1461 = 1458 + 3 from rfl, pow_add, mul_comm, show (4 : ℕ) ^ 3 = 64 by norm_num] at hm)
  have hm' : 2953 ≤ m := by
    exact le_trans (by norm_num : 2953 ≤ 4 ^ 6)
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num : 6 ≤ 1461)).trans hm)
  clear hm
  have hD := ord_le_D B
  have hG : 3 * T.zig.D.card ≤ Fintype.card G := by have := T.cards; omega
  have hc21 := F7_card B (by omega) (by omega) h
  have good : Good T.zig h (F7 T h) :=
    { cuts := T.cuts
      cut6 := cut6 B (by omega) (by omega) (by omega)
      conn := fun A hA hAV hc => V_conn B hm' (by omega) hA hAV hc
      big := by omega
      cutV := fun A hA hAV hc => V_cut B hm' (by omega) hA hAV hc
      small := by
        intro A hA hc
        by_cases h1 : (whole T A).Nonempty
        · right
          have h2 : ¬ (whole T Aᶜ).Nonempty := fun h2 => no_big_cut B hA (by omega) h1 h2
          have e := T.zig.cut_compl A
          exact card_of_no_whole B (compl_TC hA) e.le (by omega) h2
        · exact Or.inl (card_of_no_whole B hA le_rfl (by omega) h1)
      tc := F7_TC h
      con := F7_con h
      card := hc21
      cut9 := nine B (by omega) (by omega) h
      cut8 := fun y hy X hX => eight B (by omega) (by omega) h hy hX
      far := hf }
  have hV : F7 T h ⊆ T.zig.V := hf _ (F7_TC h) (F7_con h) (by omega)
  refine ⟨h, hh, hV, fun g hg => ?_, fun s i e => ?_, ?_⟩
  · refine hf _ ((F7_TC h).union (T.zig.hex3_TC _)) ((F7_con h).hex hg) ?_
      (Finset.mem_union_right _ ((T.zig.mem_hex3 (y := T.zig.α g)).2 rfl))
    have := Finset.card_union_le (F7 T h) (T.zig.hex3 (T.zig.α g))
    rw [T.zig.hex3_card] at this; omega
  · refine hx2 B (by omega) i true (two T h s) ?_
    rw [hx_st, hx_two]; exact e
  rcases T.zig.forced T.cuts.card4 (four T h) (card_four B (by omega) (by omega) h) with h1 | ⟨W, p, h1, h2⟩
  · exact h1
  · exact (T.zig.no_tight good W (F7_ev W h1 hV) (T.zig.sum_classes W p h2)).elim

end
end Trio
end Order3
