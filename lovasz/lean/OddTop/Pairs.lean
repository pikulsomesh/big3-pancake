import ChainsMod.Path
import ChainsMod.Tight
import ChainsMod.Runs

/-! Sites of the closed walk: the hexagons of two sites are never neighbours, and from a site of a small
set of hexagons a short way leads to an edge that leaves the set and does not end on the walk. -/

set_option linter.unusedSectionVars false

namespace OddTop

open HexMap Order3 Order3.Trio

universe u

section
variable {G : Type u} [Fintype G] [DecidableEq G] (H : Zig G)

lemma ball_symm {h x : G} {n : ℕ} (hx : x ∈ ball H h n) : h ∈ ball H x n := by
  induction n generalizing x with
  | zero => exact H.mem_hex3.2 (H.mem_hex3.1 hx).symm
  | succ n ih =>
    rcases Finset.mem_union.1 hx with h1 | h1
    · exact ChainsMod.ball_le H (Nat.le_succ n) (ih h1)
    · obtain ⟨z, hz, h2⟩ := Finset.mem_biUnion.1 h1
      have h3 : H.α z ∈ ball H x 0 := H.mem_hex3.2 (H.mem_hex3.1 h2).symm
      have h4 := ChainsMod.ball_a H h3
      rw [H.aa] at h4
      have h5 := ChainsMod.ball_trans H h4 n (ih hz)
      rwa [show 0 + 1 + n = n + 1 by omega] at h5

/-- A connected set that contains `F`, by balls. -/
lemma grow_ball {h : G} {A F : Finset G} (hA : TC H A) (hc : Con H h A) (hF : F ⊆ A) {r : ℕ}
    (hr : F ⊆ ball H h r) (j : ℕ) :
    A ⊆ ball H h (r + j) ∨ F.card + 3 * j ≤ (A ∩ ball H h (r + j)).card := by
  induction j with
  | zero => exact Or.inr (Finset.card_le_card (Finset.subset_inter hF hr))
  | succ j ih =>
    have hmono := ChainsMod.ball_le H (h := h) (show r + j ≤ r + (j + 1) by omega)
    rcases ih with h1 | h1
    · exact Or.inl (h1.trans hmono)
    by_cases hall : A ⊆ ball H h (r + j)
    · exact Or.inl (hall.trans hmono)
    right
    obtain ⟨g, g1, g2, g3⟩ : ∃ g ∈ ball H h (r + j), g ∈ A ∧ H.α g ∈ A \ ball H h (r + j) := by
      by_contra hno
      push Not at hno
      refine hall (hc.2 _ (H.ball_TC h _) (ChainsMod.ball_le H (Nat.zero_le _)
        (H.mem_hex3.2 rfl)) fun g h2 h3 h4 => ?_)
      by_contra h5
      exact hno g h2 h3 (Finset.mem_sdiff.2 ⟨h4, h5⟩)
    obtain ⟨g4, g5⟩ := Finset.mem_sdiff.1 g3
    have hd : Disjoint (A ∩ ball H h (r + j)) (H.hex3 (H.α g)) := by
      rw [Finset.disjoint_left]
      intro x h2 h3
      exact g5 (H.hex3_sub (H.ball_TC h _) (Finset.mem_inter.1 h2).2
        (H.mem_hex3.2 (H.mem_hex3.1 h3).symm))
    have hsub : (A ∩ ball H h (r + j)) ∪ H.hex3 (H.α g) ⊆ A ∩ ball H h (r + (j + 1)) := by
      refine Finset.union_subset (Finset.inter_subset_inter_left hmono) fun x hx => ?_
      exact Finset.mem_inter.2 ⟨H.hex3_sub hA g4 hx,
        H.hex3_sub (H.ball_TC h _) (ChainsMod.ball_a H g1) hx⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, H.hex3_card] at this
    omega

lemma sub_ball_of {h : G} {A F : Finset G} (hA : TC H A) (hc : Con H h A) (hF : F ⊆ A) {r : ℕ}
    (hr : F ⊆ ball H h r) {j : ℕ} (hj : A.card ≤ F.card + 3 * j) : A ⊆ ball H h (r + j) := by
  rcases grow_ball H hA hc hF hr j with h1 | h1
  · exact h1
  · rw [← Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := A))
      (hj.trans h1)]
    exact Finset.inter_subset_right

lemma hx_ne (y : G) : H.hx (H.α y) ≠ H.hx y := by
  intro h
  have h1 := H.mem_hex3.2 h
  simp only [Zig.hex3, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · exact H.a1 y h1
  · refine H.f1 (H.α y) ?_
    rw [H.aa]; exact h1.symm
  · refine H.f1 y ?_
    rw [h1, H.ttt]

end

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G} {m : ℕ}

/-- The two kinds of sites. -/
lemma site_form {s : G} (h1 : s ∈ T.zig.V) (h2 : T.zig.α s ∉ T.zig.V) :
    ∃ i : ℤ, s = T.t ^ i * T.a ∨ s = T.t ^ i * T.b * T.c := by
  rw [Zig.mem_V, not_not] at h2
  obtain ⟨d, hd, rfl⟩ := (T.zig.site_iff (T.zig.mem_V.1 h1)).1 h2
  obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hd
  · refine ⟨i, Or.inl ?_⟩
    have h3 : T.χ (T.t ^ i) = 1 := T.xti i
    change T.tau (T.tau (T.t ^ i)) * T.b = _
    rw [tau_e (by rw [T.x_tau, h3]), tau_e h3]
    word T
  · refine ⟨i, Or.inr ?_⟩
    have h3 : T.χ (T.t ^ i * T.b) = -1 := T.x_tb i
    change T.tau (T.tau (T.t ^ i * T.b)) * T.b = _
    rw [tau_o (by rw [T.x_tau, h3]), tau_o h3]
    word T

lemma site_odd (i : ℤ) : T.t ^ i * T.b * T.c ∈ T.zig.V ∧ T.zig.α (T.t ^ i * T.b * T.c) ∉ T.zig.V := by
  have hd : T.t ^ i * T.b ∈ T.zig.D := T.mem_D.2 ⟨i, Or.inr rfl⟩
  have e : T.t ^ i * T.b * T.c = T.zig.ψ (T.t ^ i * T.b) := by
    have h3 : T.χ (T.t ^ i * T.b) = -1 := T.x_tb i
    change _ = T.tau (T.tau (T.t ^ i * T.b)) * T.b
    rw [tau_o (by rw [T.x_tau, h3]), tau_o h3]
    word T
  rw [e]
  have h1 := T.zig.ψ_notMem hd
  exact ⟨T.zig.mem_V.2 h1, fun h => T.zig.mem_V.1 h ((T.zig.site_iff h1).2 ⟨_, hd, rfl⟩)⟩

lemma mirror (i j : ℤ) (x : G) : T.t ^ i * (T.b * T.a * T.b) * T.t ^ (-i) * (T.t ^ j * x) =
    T.t ^ (2 * i - j) * (T.b * T.a * T.b * x) := by
  have h1 := T.bab_t (j - i)
  calc _ = T.t ^ i * ((T.b * T.a * T.b) * (T.t ^ (-i) * T.t ^ j)) * x := by group
    _ = T.t ^ i * ((T.b * T.a * T.b) * T.t ^ (j - i)) * x := by
        rw [← zpow_add, show -i + j = j - i by ring]
    _ = T.t ^ i * T.t ^ (-(j - i)) * (T.b * T.a * T.b * x) := by rw [h1]; group
    _ = _ := by rw [← zpow_add]; congr 2; ring

section
variable (B : Big T m) (hm : 3 ≤ m) (ho : 11 < orderOf (T.a * T.c))
include B hm ho

/-- Two sites are never at one hexagon. -/
lemma one_site {s s' : G} (h1 : s ∈ T.zig.V) (h2 : T.zig.α s ∉ T.zig.V) (h3 : T.zig.α s' ∉ T.zig.V)
    (h : T.zig.hx s' = T.zig.hx s) : s' = s := by
  classical
  by_contra hne
  have hV := T.zig.hex3_sub T.zig.TC_V h1
  have hle := OddSharp.sites_le B (T.zig.hex3_TC s) hV (by rw [T.zig.hex3_card]; omega)
  have h4 : ({s', s} : Finset G) ⊆ T.zig.sites (T.zig.hex3 s) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_filter.2 ⟨T.zig.mem_hex3.2 h, h3⟩
    · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_filter.2 ⟨T.zig.mem_hex3.2 rfl, h2⟩
  have h5 := Finset.card_le_card h4
  rw [Finset.card_pair hne] at h5
  have h6 : T.zig.sites (T.zig.hex3 s) ∪ cut T.zig T.zig.V (T.zig.hex3 s) ⊆ T.zig.hex3 s :=
    Finset.union_subset (Finset.filter_subset _ _) fun x hx => (mem_cut.1 hx).1
  have h7 := Finset.card_le_card h6
  rw [T.zig.hex3_card, Finset.card_union_of_disjoint] at h7
  · omega
  · rw [Finset.disjoint_left]
    intro x h8 h9
    exact (Finset.mem_filter.1 h8).2 (mem_cut.1 h9).2.1

lemma no_pair_a {i : ℤ} {s y : G} (h1 : T.t ^ i * T.a ∈ T.zig.V) (h1' : T.zig.α (T.t ^ i * T.a) ∉ T.zig.V)
    (h2 : s ∈ T.zig.V) (h2' : T.zig.α s ∉ T.zig.V)
    (e1 : T.zig.hx y = T.zig.hx (T.t ^ i * T.a)) (e2 : T.zig.hx (T.zig.α y) = T.zig.hx s) : False := by
  classical
  have x0 : T.χ (T.t ^ i * T.a) = -1 := by rw [T.x_a, T.xti]
  have xs : T.χ s = 1 := by rw [← x_hx e2, x_α, x_hx e1, x0, neg_neg]
  obtain ⟨j, hs | hs⟩ := site_form h2 h2'
  · rw [hs, T.x_a, T.xti] at xs; exact absurd xs (by decide)
  have ne1 : y ≠ T.t ^ i * T.a := by
    rintro rfl
    exact h1' (T.zig.hex3_sub T.zig.TC_V h2 (T.zig.mem_hex3.2 e2))
  set s1 := T.t ^ i * T.a with hs1
  set y' := T.t ^ i * (T.b * T.a * T.b) * T.t ^ (-i) * y * T.b with hy'
  set s3 := T.t ^ (2 * i - j + 1) * T.b * T.c with hs3
  obtain ⟨h3, h3'⟩ := site_odd (T := T) (2 * i - j + 1)
  have t1 : T.zig.τ s1 = s1 * T.b * T.c := tau_o x0
  have t2 : T.zig.τ (T.zig.τ s1) = s1 * T.b * T.c * T.b * T.c := by
    rw [t1]; exact tau_o (by rw [T.x_bc, x0])
  have e4 : ∀ (k : ℤ) w, y = T.t ^ k * w → y' = T.t ^ (2 * i - k) * (T.b * T.a * T.b * w) * T.b := by
    intro k w hw
    rw [hy', hw, mirror]
  -- the mirror image of `y` is the third dart at the hexagon of `s1`
  have k1 : y' ≠ y ∧ y' ≠ s1 ∧ T.zig.hx y' = T.zig.hx s1 := by
    have h4 := T.zig.mem_hex3.2 e1
    simp only [Zig.hex3, Finset.mem_insert, Finset.mem_singleton] at h4
    have g1 := T.zig.gt_ne s1
    rcases h4 with h4 | h4 | h4
    · exact absurd h4 ne1
    · have e : y' = T.zig.τ (T.zig.τ s1) := by
        rw [e4 i (T.a * T.b * T.c) (by rw [h4, t1, hs1]; group), t2, hs1,
          show 2 * i - i = i by ring]
        word T
      refine ⟨by rw [e, h4]; exact T.zig.t1 _, by rw [e]; exact g1.2, by rw [e, T.zig.hex_t, T.zig.hex_t]⟩
    · have e : y' = T.zig.τ s1 := by
        rw [e4 i (T.a * T.b * T.c * T.b * T.c) (by rw [h4, t2, hs1]; group), t1, hs1,
          show 2 * i - i = i by ring]
        word T
      refine ⟨by rw [e, h4]; exact (T.zig.t1 _).symm, by rw [e]; exact g1.1, by rw [e, T.zig.hex_t]⟩
  -- it leads to the hexagon of `s3`
  have k2 : T.zig.hx (T.zig.α y') = T.zig.hx s3 := by
    have x3 : T.χ s3 = 1 := by rw [hs3, T.x_c, T.x_tb, neg_neg]
    have u1 : T.zig.τ s = s * T.b * T.a := tau_e xs
    have u2 : T.zig.τ (T.zig.τ s) = s * T.b * T.a * T.b * T.a := by
      rw [u1]; exact tau_e (by rw [T.x_ba, xs])
    have v1 : T.zig.τ s3 = s3 * T.b * T.a := tau_e x3
    have v2 : T.zig.τ (T.zig.τ s3) = s3 * T.b * T.a * T.b * T.a := by
      rw [v1]; exact tau_e (by rw [T.x_ba, x3])
    have yb : ∀ z, T.zig.α y = z → y = z * T.b := fun z h => by
      rw [← h]; exact (T.zig.aa y).symm
    have e6 : ∀ w, y = T.t ^ j * w → T.zig.α y' = T.t ^ (2 * i - j) * (T.b * T.a * T.b * w) := by
      intro w hw
      change y' * T.b = _
      rw [e4 j w hw, mul_assoc, T.b2, mul_one]
    have e5 : ∀ w, s3 * w = T.t ^ (2 * i - j) * (T.b * T.a * T.b * T.c * (T.b * (T.c * w))) := by
      intro w; rw [hs3, zpow_add_one]
      change T.t ^ (2 * i - j) * (T.b * T.a * T.b * T.c) * T.b * T.c * w = _
      simp only [mul_assoc]
    have h4 := T.zig.mem_hex3.2 e2
    simp only [Zig.hex3, Finset.mem_insert, Finset.mem_singleton] at h4
    rcases h4 with h4 | h4 | h4
    · have e : T.zig.α y' = s3 := by
        rw [e6 (T.b * T.c * T.b) (by rw [yb _ h4, hs]; group), ← mul_one s3, e5]; word T
      rw [e]
    · have e : T.zig.α y' = T.zig.τ (T.zig.τ s3) := by
        rw [e6 (T.b * T.c * T.b * T.a * T.b) (by rw [yb _ h4, u1, hs]; group), v2, mul_assoc s3,
          mul_assoc s3, mul_assoc s3, e5]; word T
      rw [e, T.zig.hex_t, T.zig.hex_t]
    · have e : T.zig.α y' = T.zig.τ s3 := by
        rw [e6 (T.b * T.c * T.b * T.a * T.b * T.a * T.b) (by rw [yb _ h4, u2, hs]; group), v1,
          mul_assoc s3, e5]; word T
      rw [e, T.zig.hex_t]
  obtain ⟨n1, n2, n3⟩ := k1
  -- the two outer hexagons are different
  have n4 : T.zig.hx s3 ≠ T.zig.hx s := fun h =>
    n1 (nb_inj B hm (n3.trans e1.symm) ((k2.trans h).trans e2.symm))
  have n5 : ∀ {z}, T.χ z = 1 → T.zig.hx s1 ≠ T.zig.hx z := fun hz h => by
    have := x_hx h; rw [x0, hz] at this; exact absurd this (by decide)
  have x3 : T.χ s3 = 1 := by rw [hs3, T.x_c, T.x_tb, neg_neg]
  set X := T.zig.hex3 s1 ∪ (T.zig.hex3 s ∪ T.zig.hex3 s3) with hX
  have hXV : X ⊆ T.zig.V := Finset.union_subset (T.zig.hex3_sub T.zig.TC_V h1)
    (Finset.union_subset (T.zig.hex3_sub T.zig.TC_V h2) (T.zig.hex3_sub T.zig.TC_V h3))
  have hXc : X.card ≤ 9 := by
    have c1 := Finset.card_union_le (T.zig.hex3 s1) (T.zig.hex3 s ∪ T.zig.hex3 s3)
    have c2 := Finset.card_union_le (T.zig.hex3 s) (T.zig.hex3 s3)
    rw [← hX] at c1
    simp only [T.zig.hex3_card] at c1 c2
    omega
  have hXt : TC T.zig X :=
    (T.zig.hex3_TC s1).union ((T.zig.hex3_TC s).union (T.zig.hex3_TC s3))
  have hle := OddSharp.sites_le B hXt hXV (by omega)
  have hs3c : 3 ≤ (T.zig.sites X).card := by
    have h4 : ({s1, s, s3} : Finset G) ⊆ T.zig.sites X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (T.zig.mem_hex3.2 rfl), h1'⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_union_left _
          (T.zig.mem_hex3.2 rfl)), h2'⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_union_right _
          (T.zig.mem_hex3.2 rfl)), h3'⟩
    refine le_trans (le_of_eq ?_) (Finset.card_le_card h4)
    exact (Finset.card_eq_three.2 ⟨s1, s, s3, fun h => n5 xs (by rw [h]), fun h => n5 x3 (by rw [h]),
      fun h => n4 (by rw [h]), rfl⟩).symm
  have hin : ∀ z, T.zig.hx z = T.zig.hx s1 → z ∈ X := fun z hz =>
    Finset.mem_union_left _ (T.zig.mem_hex3.2 hz)
  have third : ∀ p q r : G, T.zig.hx p = T.zig.hx r → T.zig.hx q = T.zig.hx r → p ≠ q →
      (T.zig.hex3 r \ {p, q}).card ≤ 1 := by
    intro p q r hp hq hpq
    rw [Finset.card_sdiff_of_subset, T.zig.hex3_card, Finset.card_pair hpq]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact T.zig.mem_hex3.2 hp
    · rw [Finset.mem_singleton.1 hx]; exact T.zig.mem_hex3.2 hq
  have ay : ∀ z w, T.zig.hx z = T.zig.hx s1 → T.zig.α w ∉ T.zig.V → w ≠ T.zig.α z := by
    rintro z w hz hw rfl
    rw [T.zig.aa] at hw
    exact hw (hXV (hin z hz))
  have hcut : cut T.zig T.zig.V X ⊆ (T.zig.hex3 s \ {s, T.zig.α y}) ∪
      (T.zig.hex3 s3 \ {s3, T.zig.α y'}) := by
    intro x hx
    obtain ⟨c1, c2, c3⟩ := mem_cut.1 hx
    have nx : ∀ z, T.zig.hx z = T.zig.hx s1 → x ≠ T.zig.α z := by
      rintro z hz rfl
      exact c3 (by rw [T.zig.aa]; exact hin z hz)
    rcases Finset.mem_union.1 c1 with c1 | c1
    · exfalso
      have h4 := T.zig.mem_hex3.1 c1
      have nxs : x ≠ s1 := by rintro rfl; exact h1' c2
      have c5 := third s1 y s1 rfl e1 ne1.symm
      by_cases h5 : x = y
      · subst h5
        exact c3 (Finset.mem_union_right _ (Finset.mem_union_left _ (T.zig.mem_hex3.2 e2)))
      · have h6 : x ∈ T.zig.hex3 s1 \ {s1, y} := by simp [c1, nxs, h5]
        have h7 : y' ∈ T.zig.hex3 s1 \ {s1, y} := by
          simp [T.zig.mem_hex3.2 n3, n1, n2]
        have h8 := Finset.card_le_one.1 c5 _ h6 _ h7
        subst h8
        exact c3 (Finset.mem_union_right _ (Finset.mem_union_right _ (T.zig.mem_hex3.2 k2)))
    · rcases Finset.mem_union.1 c1 with c1 | c1
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨c1, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by rintro rfl; exact h2' c2, nx y e1⟩
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨c1, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by rintro rfl; exact h3' c2, nx y' n3⟩
  have c4 := (Finset.card_le_card hcut).trans (Finset.card_union_le _ _)
  have c5 := third s (T.zig.α y) s rfl e2 (ay y s e1 h2')
  have c6 := third s3 (T.zig.α y') s3 rfl k2 (ay y' s3 n3 h3')
  omega

/-- **The hexagons of two sites are not neighbours.** -/
theorem no_pair {s s' y : G} (h1 : s ∈ T.zig.V) (h1' : T.zig.α s ∉ T.zig.V)
    (h2 : s' ∈ T.zig.V) (h2' : T.zig.α s' ∉ T.zig.V)
    (e1 : T.zig.hx y = T.zig.hx s) (e2 : T.zig.hx (T.zig.α y) = T.zig.hx s') : False := by
  obtain ⟨i, hi | hi⟩ := site_form h1 h1'
  · subst hi; exact no_pair_a B hm ho h1 h1' h2 h2' e1 e2
  obtain ⟨j, hj | hj⟩ := site_form h2 h2'
  · subst hj
    exact no_pair_a B hm ho h2 h2' h1 h1' (y := T.zig.α y) e2 (by rw [T.zig.aa]; exact e1)
  · have h3 := x_hx e2
    rw [x_α, x_hx e1, hi, hj, T.x_c, T.x_c, T.x_tb, T.x_tb] at h3
    exact absurd h3 (by decide)

omit hm ho in
/-- **A short way from a site** along a face of the closed walk to an edge that leaves the set and does
not end on the walk. -/
theorem run_out {R : Finset G} (hR : TC T.zig R) (hRV : R ⊆ T.zig.V) {n : ℕ} (hn : R.card ≤ n)
    (hm : n + 4 < m) (he : 2 * (cut T.zig T.zig.V R).card < m) {s : G} (hs : s ∈ T.zig.sites R) :
    ∃ i, ∃ y ∈ cut T.zig T.zig.V R, y ∈ ball T.zig s i ∧ i + 3 ≤ 2 * (cut T.zig T.zig.V R).card := by
  classical
  have ho := le_ord B
  have h1 := OddSharp.sites_le B hR hRV (by omega)
  have h2 : (cut T.zig Finset.univ R).card ≤ 2 * (cut T.zig T.zig.V R).card := by
    have hsub : cut T.zig Finset.univ R ⊆ cut T.zig T.zig.V R ∪ T.zig.sites R := by
      intro g hg
      rw [mem_cut] at hg
      by_cases hv : T.zig.α g ∈ T.zig.V
      · exact Finset.mem_union_left _ (mem_cut.2 ⟨hg.1, hv, hg.2.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg.1, hv⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have h3 : ¬ (whole T R).Nonempty := by
    rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have h4 : (Finset.range (orderOf (T.a * T.c))).card ≤ R.card := by
      refine Finset.card_le_card_of_injOn (fun j : ℕ => x * (T.a * T.c) ^ j) (fun j _ => ?_)
        fun j hj j' hj' h => ?_
      · exact mem_whole.1 hp _ (T.pt_mul x (pow_mem (mul_mem T.a_mem T.c_mem) j))
      · exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hj') (mul_left_cancel h)
    rw [Finset.card_range] at h4
    omega
  obtain ⟨hsR, hsV⟩ := Finset.mem_filter.1 hs
  -- the dart of the walk behind the site
  obtain ⟨d, hd, hsd⟩ : ∃ d ∈ T.zig.D, T.zig.α s = T.zig.φ (T.zig.φ d) := by
    have hsC := T.zig.mem_V.1 (hRV hsR)
    rw [Zig.mem_V, not_not] at hsV
    obtain ⟨d, hd, h | h | h⟩ := hsV
    · exact absurd (by rw [← T.zig.aa s, h]; exact T.zig.D_mem_C (T.zig.Da hd)) hsC
    · exact absurd (by
        rw [← T.zig.aa s, h, T.zig.φp hd]; exact ⟨_, T.zig.Dp hd, Or.inr (Or.inl rfl)⟩) hsC
    · exact ⟨d, hd, h⟩
  have ex : T.zig.φ^[3] d = T.zig.τ s := by
    change T.zig.φ (T.zig.φ (T.zig.φ d)) = _
    rw [← hsd, T.zig.φa]
  obtain ⟨i, hi, hy⟩ := ChainsMod.run_short B hR (by omega) h3 (hR s hsR)
  set y := T.zig.φ^[i] (T.zig.τ s) with hydef
  obtain ⟨hyR, -, hyn⟩ := mem_cut.1 hy
  have it : ∀ k, T.zig.φ^[k] (T.zig.τ s) ∈ ball T.zig s k := by
    intro k
    induction k with
    | zero => exact T.zig.mem_hex3.2 (T.zig.hex_t s)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact T.zig.ball_TC s _ _ (ChainsMod.ball_a T.zig ih)
  refine ⟨i, y, mem_cut.2 ⟨hyR, ?_, hyn⟩, it i, by omega⟩
  -- the face does not meet the walk again soon
  by_contra hv
  set o := orderOf (T.a * T.c) with hodef
  have full : ∀ z, T.zig.φ^[2 * o] z = z := by
    intro z
    have h5 := ChainsMod.pt_iter (T := T) (2 * o) z
    have key : ∀ k, T.zig.φ^[2 * k] z = if T.χ z = 1 then z * (T.c * T.a) ^ k else z * (T.a * T.c) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have xk := ChainsMod.x_iter (T := T) (2 * k) z
        rw [pow_mul, show ((-1 : ℤˣ) ^ 2) = 1 by decide, one_pow, one_mul] at xk
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        rcases T.x1 z with h | h
        · rw [h] at xk
          rw [φ_e xk, φ_o (by rw [T.x_c, xk]), ih, ite_eq_left h, ite_eq_left h, pow_succ]
          simp only [mul_assoc]
        · rw [h] at xk
          have hn : ¬ T.χ z = 1 := by rw [h]; decide
          rw [φ_o xk, φ_e (by rw [T.x_a, xk, neg_neg]), ih, ite_eq_right hn, ite_eq_right hn, pow_succ]
          simp only [mul_assoc]
    rw [key]
    have e1 : (T.a * T.c) ^ o = 1 := pow_orderOf_eq_one _
    have e2 : (T.c * T.a) ^ o = 1 := by
      rw [show T.c * T.a = (T.a * T.c)⁻¹ by rw [mul_inv_rev, T.ai, T.ci], inv_pow, e1, inv_one]
    rw [e1, e2]; simp
  have hback : ∀ k z, T.zig.ψ^[k] (T.zig.φ^[k] z) = z := by
    intro k
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.zig.ψφ, ih]
  have h6 : T.zig.ψ^[2 * o - (i + 4)] d = T.zig.φ y := by
    have e1 : T.zig.φ y = T.zig.φ^[i + 4] d := by
      rw [hydef, ← ex, ← Function.iterate_add_apply]
      exact (Function.iterate_succ_apply' _ _ _).symm
    have e2 : d = T.zig.φ^[2 * o - (i + 4)] (T.zig.φ y) := by
      rw [e1, ← Function.iterate_add_apply, show 2 * o - (i + 4) + (i + 4) = 2 * o by omega, full]
    nth_rw 1 [e2]
    exact hback _ _
  have h7 := (OddSharp.run B hd).2 (2 * o - (i + 4)) (by omega) (by omega)
  rw [h6] at h7
  exact hv ((T.zig.TC_iff T.zig.TC_V).1 h7)

end

end

end OddTop
