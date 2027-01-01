import ChainsMod.Far
import OddTop.Count

/-! A set `J` that contains the four hexagons at distance 2 from a hexagon far from the closed walk, for
`m ≥ 2 ^ 22`. As `ChainsMod.Far`, with the count of `OddTop.Count`. -/

set_option linter.unusedSectionVars false

namespace OddTop

open HexMap

universe u

open Order3 Order3.Trio

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G}

/-- The seven hexagons are at distance at most 2. -/
lemma F7_ball (h : G) : F7 T h ⊆ ball T.zig h 2 := by
  have h1 : ∀ s, T.zig.α (two T h s) ∈ ball T.zig h 1 := fun s =>
    ChainsMod.ball_a T.zig (n := 0) (T.zig.mem_hex3.2 (hx_two h s))
  have cl : ∀ {n x y}, y ∈ ball T.zig h n → T.zig.hx x = T.zig.hx y → x ∈ ball T.zig h n :=
    fun hy e => T.zig.hex3_sub (T.zig.ball_TC h _) hy (T.zig.mem_hex3.2 e)
  intro g hg
  rcases mem_F7.1 hg with ⟨s, hs⟩ | ⟨s, w, hw, hgw⟩
  · exact ChainsMod.ball_le T.zig (by omega) (cl (h1 s) hs)
  · exact cl (ChainsMod.ball_a T.zig (cl (h1 s) hw)) hgw

variable {m : ℕ} (B : Big T m)
include B

/-- A set `J` that contains the four hexagons at distance 2 from a hexagon far from the walk. -/
theorem exists_tree (hm : 2 ^ 22 ≤ m) (hk : 181 ≤ orderOf T.t) : ∃ h : G, T.χ h = 1 ∧
    F7 T h ⊆ T.zig.V ∧ (∀ g ∈ F7 T h, T.zig.α g ∈ T.zig.V) ∧
    (∀ s i, T.zig.hx (T.zig.α (T.st i (two T h s))) ≠ T.zig.hx h) ∧
    ∃ S, four T h ⊆ S ∧ Tree T.zig (hexUnion T.zig S) ∧
      2 * S.card = Module.finrank ℚ (flow T.zig T.zig.V T.zig.V) := by
  classical
  obtain ⟨h, hh, hf⟩ := ChainsMod.exists_far B 15 (le_trans (by norm_num) hm)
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
  have near : OddTop.Near T.zig h (F7 T h) :=
    { cuts := T.cuts
      cut6 := cut6 B (by omega) (by omega) (by omega)
      conn := fun A hA hAV hc => V_conn B (by omega) (by omega) hA hAV hc
      big := by omega
      bigV := hV840
      cutV := by
        intro A hA hAV hc
        have c1 := T.zig.cut_compl_V hAV
        rcases V_cut B (by omega) (by omega) hA hAV hc with h1 | h1
        · exact Or.inl (ChainsMod.card_small B hA hAV h1 (by omega) (by omega))
        · right
          have h2 := ChainsMod.card_small B (Zig.TC.sdiff T.zig T.zig.TC_V hA) Finset.sdiff_subset h1
            (by omega) (by omega)
          rwa [c1] at h2
      small := by
        intro A hA hc
        by_cases h1 : (whole T A).Nonempty
        · right
          have h2 : ¬ (whole T Aᶜ).Nonempty := fun h2 => no_big_cut B hA (by omega) h1 h2
          have e := T.zig.cut_compl A
          have h3 := ChainsMod.card_runs B (compl_TC hA) (by omega) h2
          rwa [e] at h3
        · exact Or.inl (ChainsMod.card_runs B hA (by omega) h1)
      path := fun R hR hRV x hc hx hs => ChainsMod.near_site B (by omega) (by omega) hR hRV hc hx hs
      tc := F7_TC h
      con := F7_con h
      card := hc21
      cut9 := nine B (by omega) (by omega) h
      cut8 := fun y hy X hX => eight B (by omega) (by omega) h hy hX
      sub2 := F7_ball h
      few := fun R hR hRV hc => OddSharp.sites_le B hR hRV (by have := le_ord B; omega)
      one := fun s s' h1 h2 h3 h4 => one_site B (by omega) (by have := le_ord B; omega) h1 h2 h3 h4
      pair := fun s s' y h1 h1' h2 h2' h3 h4 =>
        no_pair B (by omega) (by have := le_ord B; omega) h1 h1' h2 h2' h3 h4
      run := fun R hR hRV hc he s hs => run_out B hR hRV hc (by omega) (by omega) hs
      far := hf }
  have hV : F7 T h ⊆ T.zig.V :=
    (F7_ball h).trans ((ChainsMod.ball_le T.zig (by omega)).trans hf)
  refine ⟨h, hh, hV, fun g hg => ?_, fun s i e => ?_, ?_⟩
  · exact hf (ChainsMod.ball_le T.zig (by omega) (ChainsMod.ball_a T.zig (F7_ball h hg)))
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
theorem cycle_above (P : Above T T' p) {m : ℕ} (B : Big T' m) (hm : 2 ^ 22 ≤ m) (hk : 181 ≤ orderOf T'.t)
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
end OddTop
