import OddSharp.Sites
import OddSharp.Tight
import OverlapOrder3.Large

/-! A hexagon far from the closed walk, and a set `J` that contains the four hexagons at distance 2
from it, for `m ≥ 2 ^ 133`. A ball in the cubic hexagon graph grows by the factor 2 only. -/

set_option linter.unusedSectionVars false

namespace OddSharp

open HexMap

universe u

section
variable {G : Type u} [Fintype G] [DecidableEq G] (H : Zig G)
include H

/-- The size of a ball. -/
lemma _root_.HexMap.Zig.ball_card_two (h : G) (n : ℕ) : (ball H h n).card ≤ 9 * 2 ^ n := by
  classical
  have key : ∀ n, (ball H h n).card + 9 ≤ 12 * 2 ^ n - 0 ∧
      (cut H Finset.univ (ball H h n)).card ≤ 3 * 2 ^ n ∧ (ball H h n).card + 6 ≤ 9 * 2 ^ n := by
    intro n
    induction n with
    | zero =>
      have h1 : (cut H Finset.univ (ball H h 0)).card ≤ (ball H h 0).card :=
        Finset.card_le_card fun g hg => (mem_cut.1 hg).1
      have h2 : (ball H h 0).card = 3 := H.hex3_card h
      rw [h2] at h1 ⊢; omega
    | succ n ih =>
      obtain ⟨-, i2, i3⟩ := ih
      set K := ball H h n with hK
      set C := cut H Finset.univ K with hC
      have hKt : TC H K := H.ball_TC h n
      set N := ball H h (n + 1) \ K with hN
      have hsub : N ⊆ C.biUnion fun g => H.hex3 (H.α g) := by
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
        rcases Finset.mem_union.1 h1 with h1 | h1
        · exact absurd h1 h2
        · obtain ⟨g, hg, h3⟩ := Finset.mem_biUnion.1 h1
          refine Finset.mem_biUnion.2 ⟨g, mem_cut.2 ⟨hg, Finset.mem_univ _, fun h4 => h2 ?_⟩, h3⟩
          exact H.hex3_sub hKt h4 h3
      have hNc : N.card ≤ C.card * 3 := (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le_card_mul _ _ _ fun g _ => (H.hex3_card _).le)
      -- one dart of each edge that leaves `K` is in the new part
      have hCN : C.image H.α ⊆ N := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
        have h1 := mem_cut.1 hg
        exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨g, h1.1, H.mem_hex3.2 rfl⟩), h1.2.2⟩
      have hcut : cut H Finset.univ (ball H h (n + 1)) ⊆ N \ C.image H.α := by
        intro x hx
        have h1 := mem_cut.1 hx
        have h2 : x ∉ K := fun h2 => h1.2.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨x, h2, H.mem_hex3.2 rfl⟩))
        refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨h1.1, h2⟩, fun h3 => h1.2.2 ?_⟩
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h3
        rw [H.aa]
        exact Finset.mem_union_left _ (mem_cut.1 hg).1
      have e1 := Finset.card_le_card hcut
      rw [Finset.card_sdiff_of_subset hCN, Finset.card_image_of_injective _ fun _ _ e => H.a_inj e] at e1
      have e2 : N.card + K.card = (ball H h (n + 1)).card :=
        Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
      rw [pow_succ]
      omega
  have := (key n).2.2
  omega

end

open Order3 Order3.Trio

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G} {m : ℕ} (B : Big T m)
include B

/-- There is an even dart far from the walk. -/
lemma exists_far (n : ℕ) (hn' : 125 < n) (hm : 128 * 2 ^ n ≤ m) : ∃ h : G, T.χ h = 1 ∧
    ∀ A : Finset G, TC T.zig A → Con T.zig h A → A.card ≤ 378 → A ⊆ T.zig.V := by
  classical
  by_contra hno
  push Not at hno
  have hb := T.zig.ball_card_two 1 n
  generalize (2 : ℕ) ^ n = P at hm hb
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
  have h3 : C.card * K.card ≤ (6 * orderOf T.t) * (9 * P) := Nat.mul_le_mul (by omega) hb
  have h4 : orderOf T.t * (128 * P) ≤ orderOf T.t * m := Nat.mul_le_mul_left _ hm
  have h5 : 0 < orderOf T.t * P := Nat.mul_pos hk hP
  have e1 : (6 * orderOf T.t) * (9 * P) = 54 * (orderOf T.t * P) := by ring
  have e2 : orderOf T.t * (128 * P) = 128 * (orderOf T.t * P) := by ring
  omega

/-- A set `J` that contains the four hexagons at distance 2 from a hexagon far from the walk. -/
theorem exists_tree (hm : 2 ^ 133 ≤ m) (hk : 181 ≤ orderOf T.t) : ∃ h : G, T.χ h = 1 ∧
    F7 T h ⊆ T.zig.V ∧ (∀ g ∈ F7 T h, T.zig.α g ∈ T.zig.V) ∧
    (∀ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) ≠ T.zig.hx h) ∧
    ∃ S, four T h ⊆ S ∧ Tree T.zig (hexUnion T.zig S) ∧
      2 * S.card = Module.finrank ℚ (flow T.zig T.zig.V T.zig.V) := by
  classical
  obtain ⟨h, hh, hf⟩ := exists_far B 126 (by norm_num) (by
    rwa [show 133 = 126 + 7 from rfl, pow_add, mul_comm, show (2 : ℕ) ^ 7 = 128 by norm_num] at hm)
  have hm' : 5000 ≤ m := by
    exact le_trans (by norm_num : 5000 ≤ 2 ^ 13)
      ((Nat.pow_le_pow_right (by norm_num) (by norm_num : 13 ≤ 133)).trans hm)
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
  have near : HexMap.Near T.zig h (F7 T h) :=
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
  · exact (T.zig.no_tight_near near W (F7_ev W h1 hV) (T.zig.sum_classes W p h2)).elim


end

section
variable {G G' : Type u} [Group G] [Fintype G] [DecidableEq G] [Group G'] [Fintype G'] [DecidableEq G']
variable {T : Trio G} {T' : Trio G'} {p : G →* G'}

/-- A Hamilton cycle upstairs with known edges near one hexagon. -/
theorem cycle_above (P : Above T T' p) {m : ℕ} (B : Big T' m) (hm : 2 ^ 133 ≤ m) (hk : 181 ≤ orderOf T'.t)
    (K : SimpleGraph G) (hα : ∀ g, K.Adj g (T.zig.α g)) (hφ : ∀ g, K.Adj g (T.zig.φ g)) :
    ∃ (F : SimpleGraph G) (h x : G) (w : K.Walk x x), T.χ h = 1 ∧ Near T F h ∧
      w.IsHamiltonianCycle ∧ ∀ u v, s(u, v) ∈ w.edges ↔ F.Adj u v := by
  classical
  obtain ⟨h', hx', hV, hV', hn, S, hS, Tr, hc⟩ := OddSharp.exists_tree B hm hk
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
end OddSharp
