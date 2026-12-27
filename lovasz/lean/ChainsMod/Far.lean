import ChainsMod.Runs
import ChainsMod.Tight
import OddSharp.Far

/-! A hexagon whose ball of radius 31 misses the closed walk, and a set `J` that contains the four
hexagons at distance 2 from it, for `m ≥ 2 ^ 38`. -/

set_option linter.unusedSectionVars false

namespace ChainsMod

open HexMap

universe u

open Order3 Order3.Trio

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G} {m : ℕ} (B : Big T m)
include B

/-- **There is an even dart far from the walk.** -/
lemma exists_far (n : ℕ) (hm : 128 * 2 ^ n ≤ m) : ∃ h : G, T.χ h = 1 ∧ ball T.zig h n ⊆ T.zig.V := by
  classical
  by_contra hno
  push Not at hno
  have hb := T.zig.ball_card_two 1 n
  have hP : 0 < 2 ^ n := pow_pos two_pos n
  generalize (2 : ℕ) ^ n = P at hm hb hP
  set K := ball T.zig 1 n with hK
  let C := Finset.univ.filter fun g => g ∈ T.zig.C
  have hC : C.card = 3 * T.zig.D.card := by
    rw [← T.zig.ncard_C, ← Set.ncard_coe_finset]; congr 1; ext g; simp [C]
  let S := (C ×ˢ K).image fun p => p.1 * p.2⁻¹
  have hS : S.card ≤ C.card * K.card := by
    rw [← Finset.card_product]; exact Finset.card_image_le
  have he : ∀ g, T.χ g = 1 → g ∈ S := by
    intro g hg
    obtain ⟨x, hx, hxC⟩ := Finset.not_subset.1 (hno g hg)
    have hxC : x ∈ T.zig.C := by
      by_contra h; exact hxC (T.zig.mem_V.2 h)
    -- move `g` to `1`
    have au := evenAut (T := T) hg
    have ha : ∀ y, g * T.zig.α y = T.zig.α (g * y) := fun y => au.1 y
    have ht : ∀ y, g * T.zig.τ y = T.zig.τ (g * y) := fun y => au.2 y
    have h3 : ∀ y z, z ∈ T.zig.hex3 (g * y) → g⁻¹ * z ∈ T.zig.hex3 y := by
      intro y z hz
      simp only [HexMap.Zig.hex3, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      simpa only [inv_mul_eq_iff_eq_mul, ht] using hz
    have key : ∀ k, ∀ z ∈ ball T.zig g k, g⁻¹ * z ∈ ball T.zig 1 k := by
      intro k
      induction k with
      | zero => intro z hz; exact h3 1 z (by rwa [mul_one])
      | succ k ih =>
        intro z hz
        rcases Finset.mem_union.1 hz with h | h
        · exact Finset.mem_union_left _ (ih z h)
        · obtain ⟨y, hy, h1⟩ := Finset.mem_biUnion.1 h
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, ih y hy, h3 _ z ?_⟩)
          rwa [ha, mul_inv_cancel_left]
    exact Finset.mem_image.2 ⟨(x, g⁻¹ * x), Finset.mem_product.2 ⟨by simpa [C] using hxC,
      key n x hx⟩, by simp⟩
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
  have h3 : C.card * K.card ≤ (6 * orderOf T.t) * (9 * P) := Nat.mul_le_mul (by omega) hb
  have h4 : orderOf T.t * (128 * P) ≤ orderOf T.t * m := Nat.mul_le_mul_left _ hm
  have h5 : 0 < orderOf T.t * P := Nat.mul_pos hk hP
  have e1 : (6 * orderOf T.t) * (9 * P) = 54 * (orderOf T.t * P) := by ring
  have e2 : orderOf T.t * (128 * P) = 128 * (orderOf T.t * P) := by ring
  omega

/-- A set `J` that contains the four hexagons at distance 2 from a hexagon far from the walk. -/
theorem exists_tree (hm : 2 ^ 38 ≤ m) (hk : 181 ≤ orderOf T.t) : ∃ h : G, T.χ h = 1 ∧
    F7 T h ⊆ T.zig.V ∧ (∀ g ∈ F7 T h, T.zig.α g ∈ T.zig.V) ∧
    (∀ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) ≠ T.zig.hx h) ∧
    ∃ S, four T h ⊆ S ∧ Tree T.zig (hexUnion T.zig S) ∧
      2 * S.card = Module.finrank ℚ (flow T.zig T.zig.V T.zig.V) := by
  classical
  obtain ⟨h, hh, hf⟩ := exists_far B 31 (le_trans (by norm_num) hm)
  have hm' : 5000 ≤ m := le_trans (by norm_num) hm
  clear hm
  have hD := ord_le_D B
  have hG : 3 * T.zig.D.card ≤ Fintype.card G := by have := T.cards; omega
  have hc21 := F7_card B (by omega) (by omega) h
  have hV840 : 840 < T.zig.V.card := by
    have h1 := T.zig.card_V
    have h2 := D_le B
    have h3 := mul_le B
    have h4 : orderOf T.t * 5000 ≤ orderOf T.t * m := Nat.mul_le_mul_left _ hm'
    omega
  have near : ChainsMod.Near T.zig h (F7 T h) :=
    { cuts := T.cuts
      cut6 := cut6 B (by omega) (by omega) (by omega)
      conn := fun A hA hAV hc => V_conn B (by omega) (by omega) hA hAV hc
      big := by omega
      bigV := hV840
      cutV := by
        intro A hA hAV hc
        have c1 := T.zig.cut_compl_V hAV
        rcases V_cut B (by omega) (by omega) hA hAV hc with h1 | h1
        · exact Or.inl (card_small B hA hAV h1 (by omega) (by omega))
        · right
          have h2 := card_small B (Zig.TC.sdiff T.zig T.zig.TC_V hA) Finset.sdiff_subset h1
            (by omega) (by omega)
          rwa [c1] at h2
      small := by
        intro A hA hc
        by_cases h1 : (whole T A).Nonempty
        · right
          have h2 : ¬ (whole T Aᶜ).Nonempty := fun h2 => no_big_cut B hA (by omega) h1 h2
          have e := T.zig.cut_compl A
          have h3 := card_runs B (compl_TC hA) (by omega) h2
          rwa [e] at h3
        · exact Or.inl (card_runs B hA (by omega) h1)
      path := fun R hR hRV x hc hx hs => near_site B (by omega) (by omega) hR hRV hc hx hs
      tc := F7_TC h
      con := F7_con h
      card := hc21
      cut9 := nine B (by omega) (by omega) h
      cut8 := fun y hy X hX => eight B (by omega) (by omega) h hy hX
      far := hf }
  have hfar : ∀ A : Finset G, TC T.zig A → Con T.zig h A → A.card ≤ 96 → A ⊆ T.zig.V :=
    fun A h1 h2 h3 => (sub_ball' T.zig h1 h2 (n := 31) h3).trans hf
  have hV : F7 T h ⊆ T.zig.V := hfar _ (F7_TC h) (F7_con h) (by omega)
  refine ⟨h, hh, hV, fun g hg => ?_, fun s i e => ?_, ?_⟩
  · refine hfar _ ((F7_TC h).union (T.zig.hex3_TC _)) ((F7_con h).hex hg) ?_
      (Finset.mem_union_right _ ((T.zig.mem_hex3 (y := T.zig.α g)).2 rfl))
    have := Finset.card_union_le (F7 T h) (T.zig.hex3 (T.zig.α g))
    rw [T.zig.hex3_card] at this; omega
  · refine hx2 B (by omega) i true (two T h s) ?_
    rw [hx_st, hx_two]; exact e
  rcases T.zig.forced T.cuts.card4 (four T h) (card_four B (by omega) (by omega) h) with h1 | ⟨W, p, h1, h2⟩
  · exact h1
  · exact (no_tight_near T.zig near W (F7_ev W h1 hV) (T.zig.sum_classes W p h2)).elim


end

section
variable {G G' : Type u} [Group G] [Fintype G] [DecidableEq G] [Group G'] [Fintype G'] [DecidableEq G']
variable {T : Trio G} {T' : Trio G'} {p : G →* G'}

/-- A Hamilton cycle upstairs with known edges near one hexagon. -/
theorem cycle_above (P : Above T T' p) {m : ℕ} (B : Big T' m) (hm : 2 ^ 38 ≤ m) (hk : 181 ≤ orderOf T'.t)
    (K : SimpleGraph G) (hα : ∀ g, K.Adj g (T.zig.α g)) (hφ : ∀ g, K.Adj g (T.zig.φ g)) :
    ∃ (F : SimpleGraph G) (h x : G) (w : K.Walk x x), T.χ h = 1 ∧ Order3.Trio.Near T F h ∧
      w.IsHamiltonianCycle ∧ ∀ u v, s(u, v) ∈ w.edges ↔ F.Adj u v := by
  classical
  obtain ⟨h', hx', hV, hV', hn, S, hS, Tr, hc⟩ := exists_tree B hm hk
  obtain ⟨n, Q⟩ := P.cover
  obtain ⟨S₁, Tr₁, hm₁⟩ := Q.tree Tr hc
  obtain ⟨h, rfl⟩ := P.surj h'
  have hxh : T.χ h = 1 := by rw [← P.χ, hx']
  have e : ∀ s i, p (T.zig.α (T.st i (Trio.two T h s))) =
      T'.zig.α (T'.st i (Trio.two T' (p h) s)) := fun s i => by rw [P.α, P.st, P.two]
  have N := near (h := h) hxh Tr₁ (fun g hg => (P.V g).2 (hV (P.F7 hg)))
    (fun g hg => (P.V _).2 (by rw [P.α]; exact hV' _ (P.F7 hg)))
    (fun s i => (hm₁ _).2 (by
      rw [e, mem_hexUnion]
      exact hS (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩)))
    (fun s i h1 => hn s i (by rw [← e]; exact P.hx h1))
  obtain ⟨x, w, hw, he⟩ := ham_edges (factor T.zig (hexUnion T.zig S₁)) K (by
    intro u v huv
    rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hα _, hφ _, (hφ _).symm]) (T.zig.factor_deg Tr₁) T.zig.base (T.zig.factor_conn Tr₁)
  exact ⟨_, h, x, w, hxh, N, hw, he⟩

end
end ChainsMod
