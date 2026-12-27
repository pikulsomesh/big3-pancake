import Reflection.Main
import Reflection.MultiSplit
import SmallTurns.Main

/-! Theorem B of `ODD_OVERLAP.md` for 3-chains, first part: the 2-factor of the quotient. All special
vertices but the one that is split off get a hexagon with two free points. -/

namespace OddShort

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders SmallTurns
open ShortChains hiding Wt cv wz ph bag3 ph_false ph_other card_bags3 bag3_eq bags3 vt_surj bag3_ph
  joins3 hamilton3 card_split
open OddOverlap (OddNormal Ker pull pull_valid pull_iff pull_same pull_ker pull_down Circle)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}

section
variable {e : ZMod 3 → Bool}
  (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : Best a b c (fun k => i k + 1) e) (I : Invs a b c)
variable [Finite G]
include H xb xc T B hF xa hE hB I

/-- `SmallTurns.exists_chx`, where the hexagons of the vertices that are not split off have two free
points. -/
theorem exists_chx_free {J : ℕ} (hJ : Common a D J) (hn : neg l₀)
    (hx : (∀ k, e k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
    (hm : 2 * Nat.card (Sp a b c D g i neg l₀ σ) + 6 * J + 20 ≤ orderOf (c * b)) :
    ∃ f, Chx a b c D g i neg l₀ σ f ∧
      ∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = false → ∀ s, Fr a b c D g i neg (nb a b (f z) s : G) := by
  have := Fintype.ofFinite (Sp a b c D g i neg l₀ σ)
  -- the split vertex first
  have uniq : ∀ z z' : Sp a b c D g i neg l₀ σ, z.1.2 = true → z'.1.2 = true → z = z' := by
    have key : ∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = true →
        z.1 = (cyl a b c g i neg (nxt a b c g i l₀), true) := by
      rintro ⟨z, y, h1, h2⟩ h3
      simp only at h3 ⊢
      rw [h2] at h3 ⊢
      exact Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 h3).2.1) h3
    exact fun z z' h h' => Subtype.ext ((key z h).trans (key z' h').symm)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = true →
      Hx a b c D g i neg l₀ σ z x₀ ∧
      cl a b c D g i (nb a b x₀ false : G) ≠ cl a b c D g i (nb a b x₀ true : G) := by
    by_cases h : ∃ z : Sp a b c D g i neg l₀ σ, z.1.2 = true
    · obtain ⟨z, hz⟩ := h
      obtain ⟨x, h1⟩ := exists_split H hF xa xb xc T B hE hB I hJ (by omega) hx z hz
      exact ⟨x, fun z' hz' => uniq z z' hz hz' ▸ h1⟩
    · push Not at h
      exact ⟨1, fun z hz => absurd hz (h z)⟩
  let Y₀ : Set (G ⧸ D) := cl a b c D g i (nb a b x₀ false : G) ∪ cl a b c D g i (nb a b x₀ true : G)
  have hY₀ : Y₀.ncard ≤ 8 := by
    have h1 := Set.ncard_union_le (cl a b c D g i (nb a b x₀ false : G))
      (cl a b c D g i (nb a b x₀ true : G))
    have h2 := card_cl H xb xc T B ((nb a b x₀ false : G) : G ⧸ D)
    have h3 := card_cl H xb xc T B ((nb a b x₀ true : G) : G ⧸ D)
    exact h1.trans (by omega)
  have inY : ∀ s q, q ∈ cl a b c D g i (nb a b x₀ s : G) → q ∈ Y₀ := fun s q h => by
    cases s
    exacts [Or.inl h, Or.inr h]
  have hZ : Fintype.card {z : Sp a b c D g i neg l₀ σ // z.1.2 = false} ≤
      Nat.card (Sp a b c D g i neg l₀ σ) := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
  obtain ⟨f, h1, h2⟩ := greedy (fun x s => ((nb a b x s : G) : G ⧸ D))
    (fun (z : {z : Sp a b c D g i neg l₀ σ // z.1.2 = false}) x => Ho a b c D g i neg l₀ σ z.1 x ∧
      ∀ s, ((nb a b x s : G) : G ⧸ D) ∉ Y₀)
    fun z Y hY => by
      have h3 := Set.ncard_union_le Y Y₀
      obtain ⟨x, h4, h5⟩ := exists_far H hF xa xb xc T B hE hB I hJ hn z.1 z.2 (Y ∪ Y₀) (by omega)
      exact ⟨x, ⟨h4, fun s h => h5 s (Or.inr h)⟩, fun s h => h5 s (Or.inl h)⟩
  have nf : ∀ z : Sp a b c D g i neg l₀ σ, ¬ z.1.2 = false → z.1.2 = true := fun z =>
    Bool.eq_true_of_not_eq_false
  let F : Sp a b c D g i neg l₀ σ → G := fun z => if h : z.1.2 = false then f ⟨z, h⟩ else x₀
  have F1 : ∀ z (h : z.1.2 = false), F z = f ⟨z, h⟩ := fun z h => dite_eq_left h
  have F2 : ∀ z, ¬ z.1.2 = false → F z = x₀ := fun z h => dite_eq_right h
  -- a hexagon of another vertex and the one of the split vertex
  have mix : ∀ z s s', cl a b c D g i (nb a b x₀ s : G) ≠ cl a b c D g i (nb a b (f z) s' : G) := by
    intro z s s' h
    have h3 := cl_fr ((h1 z).1.fr s') h
    exact (h1 z).2 s' (by rw [← h3]; exact inY s _ (Or.inl rfl))
  refine ⟨F, ⟨fun z => ?_, fun {z z' s s'} h => ?_⟩, fun z hz s => by
    rw [F1 z hz]; exact (h1 ⟨z, hz⟩).1.fr s⟩
  · by_cases h : z.1.2 = false
    · rw [F1 z h]; exact hx_of_ho (h1 ⟨z, h⟩).1
    · rw [F2 z h]; exact (hx₀ z (nf z h)).1
  · by_cases hz : z.1.2 = false <;> by_cases hz' : z'.1.2 = false
    · rw [F1 z hz, F1 z' hz'] at h
      have h3 := cl_fr ((h1 _).1.fr s') h
      by_cases hzz : z = z'
      · subst hzz
        refine ⟨rfl, ?_⟩
        by_contra hs
        obtain rfl := bool_not hs
        exact nb_ne' H _ s h3
      · exact absurd h3 (h2 _ _ s s' fun h => hzz (Subtype.ext_iff.1 h))
    · rw [F1 z hz, F2 z' hz'] at h
      exact absurd h.symm (mix _ _ _)
    · rw [F2 z hz, F1 z' hz'] at h
      exact absurd h (mix _ _ _)
    · refine ⟨uniq z z' (nf z hz) (nf z' hz'), ?_⟩
      rw [F2 z hz, F2 z' hz'] at h
      have h3 := (hx₀ z (nf z hz)).2
      cases s <;> cases s'
      exacts [rfl, absurd h h3, absurd h.symm h3, rfl]

end

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  {e : Sp a b c D g i neg l₀ σ → G} (K : Chx a b c D g i neg l₀ σ e)
include H I xa xb xc T B

/-- The 2-factor is not changed at free points. -/
lemma fr_col {x : G} (h : Fr a b c D g i neg (x : G ⧸ D)) : col0 a b c g i neg x = a := by
  have C := B.cv3 H xb xc T
  refine ShortChains.col_a (fun h1 => ?_) fun h1 => ?_
  · exact h.1 (Or.inl (InC.on H C h1))
  · obtain ⟨u, hu, h2, -⟩ := InB.pt H C h1
    obtain ⟨k, j, s, h0, hj, h3, -⟩ := cut_bd H hu (by rw [← h2]; exact h.1)
    exact h.2 _ ⟨k, j, s, h0, hj, h2.trans h3, rfl⟩

/-- The 2-factor at a clean point with a cut edge. -/
lemma cut_col {u w : G} (hu : Cut a b c g i neg u) (hc : ¬ Dirty a b c D g i neg (u : G ⧸ D))
    (hw : w ∈ D) : col0 a b c g i neg (u * w) = a ∨
      col0 a b c g i neg (u * w) = b ∧ (w = 1 ∨ w = b) := by
  have C := B.cv3 H xb xc T
  have hx' : ((u * w : G) : G ⧸ D) = u := QuotientGroup.mk_mul_of_mem u hw
  by_cases h1 : InB a b c g i neg (u * w)
  · refine Or.inr ⟨ShortChains.col_b H C h1, ?_⟩
    obtain ⟨u', hu', h2, h3⟩ := InB.pt H C h1
    rw [hx'] at h2
    obtain rfl := clean_cut H xa xb xc T B hu hu' h2 hc
    rcases h3 with h3 | h3
    · exact Or.inl (by simpa using h3)
    · exact Or.inr (mul_left_cancel h3)
  · refine Or.inl (ShortChains.col_a (fun h2 => ?_) h1)
    obtain ⟨l, hl⟩ := InC.on H C h2
    exact hc (Or.inl (Or.inl ⟨l, by rw [← hx', hl]⟩))

include K

/-- The vertices at the hexagons of the special vertices. -/
lemma vt_nb [Finite G] {z : Sp a b c D g i neg l₀ σ} {s : Bool} {x : G}
    (h : (x : G ⧸ D) = (nb a b (e z) s : G)) :
    vt a b c D g i neg l₀ σ x = Sum.inl (cv K z s) := by
  have h1 := (K.ho z).cln s
  have hr : rep a b c D g i x = ((nb a b (e z) s : G) : G ⧸ D) := by
    rw [← h]
    exact rep_not (not_inner H xb xc T B fun k h' => h1 (by
      rw [← h, h']; exact dirtyP H xb xc T B k))
  rw [vt_clean (by rw [hr]; exact h1)]
  exact congrArg Sum.inl (Subtype.ext (by simp only [hr, cv]))

lemma vt_hex [Finite G] {z : Sp a b c D g i neg l₀ σ}
    (hb : vt a b c D g i neg l₀ σ (e z * b) = vt a b c D g i neg l₀ σ (e z)) {x : G}
    (hx' : x ∈ hexagon a b (e z)) : (vt a b c D g i neg l₀ σ x = Sum.inr z ∧ (x : G ⧸ D) = e z) ∨
      ∃ s, vt a b c D g i neg l₀ σ x = Sum.inl (cv K z s) ∧
        (x : G ⧸ D) = (nb a b (e z) s : G) := by
  rw [hx_iff H] at hx'
  rcases hx_pts H hx' with (rfl | rfl) | ⟨s, h⟩
  · exact Or.inl ⟨(K.ho z).val, rfl⟩
  · exact Or.inl ⟨hb.trans (K.ho z).val, H.pb _⟩
  · exact Or.inr ⟨s, vt_nb H I xa xb xc T B K h, h⟩

/-- The split of the cycle of the curve into two vertices, taken from the proof of
`SmallTurns.hamilton3`. -/
theorem split3 [Fintype G] [Fintype (Sp a b c D g i neg l₀ σ)] (hσ : σ) (hn : neg l₀)
    {S : Finset G} (hX : ∀ s ∈ S, ∀ p ∈ tri a b D s, ¬ Dirty a b c D g i neg p)
    (h1 : ∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, col0 a b c g i neg x = a) :
    ∃ z₁ z₂ : Sp a b c D g i neg l₀ σ, z₁.1.2 = false ∧ z₂.1.2 = true ∧
      (∀ z : Sp a b c D g i neg l₀ σ, z.1.2 = true → z = z₂) ∧
      Split a b c (col0 a b c g i neg) (vt a b c D g i neg l₀ σ) (Sum.inr z₁) (Sum.inr z₂)
        (fun x => ¬ ∃ k, (x : G ⧸ D) = g k) (S ∪ Finset.univ.image e) := by
  have C := B.cv3 H xb xc T
  -- the two parts of the split cycle
  have nU : ∀ k, ((nxt a b c g i l₀ : G) : G ⧸ D) ≠ g k := fun k => third3 H xb xc T B hn
  have rU : rep a b c D g i (nxt a b c g i l₀) = ((nxt a b c g i l₀ : G) : G ⧸ D) :=
    rep_not (not_inner H xb xc T B nU)
  have hIP : ¬ Inner b c g i (g l₀) := by
    rintro ⟨k', j, h0, hj, h2⟩
    have h3 : hx a b (g l₀) = hx a b (g k' * (c * b) ^ j) := by
      rcases h2 with h2 | h2 <;> rw [h2]
      rw [hx_b H]
    have h4 := on_self H (g l₀)
    have t := B.turn k'
    rw [h3] at h4
    obtain rfl := exP H xb xc T B h0 (by omega) (by omega) h4
    have := hx_num0 H xb xc (by omega) h3.symm
    omega
  have rP : rep a b c D g i (g l₀) = (g l₀ : G ⧸ D) := rep_not hIP
  have sU : spl a b c D g i neg l₀ σ (nxt a b c g i l₀) = false := by
    refine spl_false.2 ?_
    rintro ⟨-, -, k, hk⟩; exact nU k hk
  have hPU : Re a b c g i neg (g l₀) (nxt a b c g i l₀) := to_nxt H I xa xb xc C l₀
  have sP : spl a b c D g i neg l₀ σ (g l₀) = true := by
    exact spl_true.2 ⟨hσ, hPU, l₀, rfl⟩
  have dU : Dirty a b c D g i neg (rep a b c D g i (nxt a b c g i l₀)) := by
    rw [rU]; exact dirtyU H xb xc T B hn
  have dP : Dirty a b c D g i neg (rep a b c D g i (g l₀)) := by
    rw [rP]; exact dirtyP H xb xc T B l₀
  let z₁ : Sp a b c D g i neg l₀ σ := ⟨(cyl a b c g i neg (nxt a b c g i l₀), false), _, dU, by
    rw [sU]⟩
  let z₂ : Sp a b c D g i neg l₀ σ := ⟨(cyl a b c g i neg (nxt a b c g i l₀), true), _, dP, by
    rw [sP]; exact Prod.ext (SimpleGraph.ConnectedComponent.sound hPU.symm) rfl⟩
  have hdir : ∀ x, Dirty a b c D g i neg (rep a b c D g i x) →
      Re a b c g i neg x (nxt a b c g i l₀) →
      vt a b c D g i neg l₀ σ x = Sum.inr z₁ ∨ vt a b c D g i neg l₀ σ x = Sum.inr z₂ := by
    intro x h4 h5
    have h6 : cyl a b c g i neg (nxt a b c g i l₀) = cyl a b c g i neg x :=
      SimpleGraph.ConnectedComponent.sound h5.symm
    cases hs : spl a b c D g i neg l₀ σ x
    · exact Or.inl (inr_vt h4 (by rw [hs, ← h6]))
    · exact Or.inr (inr_vt h4 (by rw [hs, ← h6]))
  -- a vertex with the mark `true` lies at the points `P_k`, the others of this cycle do not
  have hat : ∀ {x z}, vt a b c D g i neg l₀ σ x = Sum.inr z → z.1.2 = true →
      ∃ k, (x : G ⧸ D) = g k := by
    intro x z h hz
    have h4 := congrArg Prod.snd (vt_inr h).2
    rw [hz] at h4
    exact (spl_true.1 h4.symm).2.2
  have P : Split a b c (col0 a b c g i neg) (vt a b c D g i neg l₀ σ) (Sum.inr z₁) (Sum.inr z₂)
      (fun x => ¬ ∃ k, (x : G ⧸ D) = g k) (S ∪ Finset.univ.image e) := by
    refine ⟨fun x y h => reach_of_vt H I xa xb xc T B h, fun x y h => ?_, fun x _ => by rw [H.pb],
      fun x _ => by rw [pc H], fun x hx => ?_, ?_, fun x h => ?_, fun x h => ?_,
      fun s hs s' hs' x hx y hy h => ?_, h1⟩
    · rcases vt_reach (l₀ := l₀) (σ := σ) H xb xc T B h with h4 | ⟨h4, h5, -, h6⟩
      · exact Or.inl h4
      · exact Or.inr ⟨hdir x h4 h6, hdir y h5 (h.symm.trans h6)⟩
    · by_cases h1 : InC b c g i x
      · rw [col_c H C h1]
        simpa [I.bc.symm] using InC.on H C h1
      · by_cases h2 : InB a b c g i neg x
        · rw [col_b H C h2]
          obtain ⟨u, hu, h3, -⟩ := InB.pt H C h2
          simpa [h3] using Cut.not_P H C hu
        · exact absurd (ShortChains.col_a h1 h2) hx
    · exact ⟨nxt a b c g i l₀, g l₀, inr_vt dU (by rw [sU]), inr_vt dP (by
        rw [sP]; exact Prod.ext (SimpleGraph.ConnectedComponent.sound hPU.symm) rfl), hPU.symm⟩
    · rintro hk
      obtain ⟨h4, h5⟩ := vt_inr h
      have h6 := congrArg Prod.snd h5
      have h7 : Re a b c g i neg (nxt a b c g i l₀) x :=
        SimpleGraph.ConnectedComponent.exact (congrArg Prod.fst h5)
      exact spl_false.1 h6.symm ⟨hσ, h7.symm, hk⟩
    · exact not_not.2 (hat h rfl)
    · -- an element of an untouched hexagon of the tree at a point `P_k` is that of the split vertex
      have key : ∀ s ∈ S ∪ Finset.univ.image e, ∀ x ∈ hexagon a b s, (∃ k, (x : G ⧸ D) = g k) →
          ∃ z, vt a b c D g i neg l₀ σ x = Sum.inr z ∧ z.1.2 = true := by
        rintro s hs x hx ⟨k, hk⟩
        rw [hx_iff H] at hx
        rcases Finset.mem_union.1 hs with hs | hs
        · exact absurd (dirtyP H xb xc T B k)
            (hX s hs _ ((mem_tri_hx H).2 ⟨x, hx, hk⟩))
        · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
          have hf := (K.ho z).free
          rcases hx_pts H hx with h4 | ⟨s, h4⟩
          · have h5 : (e z : G ⧸ D) = g k := by
              rw [← hk]; rcases h4 with rfl | rfl
              · rfl
              · exact (H.pb _).symm
            refine ⟨z, ?_, (K.ho z).atP k h5⟩
            rcases h4 with rfl | rfl
            · exact (K.ho z).val
            · rw [← (K.ho z).val]
              have hI : ∀ y ∈ hexagon a b (e z), ¬ Inner b c g i y := fun y hy h' => by
                have := hf y hy
                rw [col_c H C (Inner.inC H h')] at this; exact I.ac this.symm
              have h6 : Re a b c g i neg (e z * b) (e z) := by
                have h7 := step H I C (x := e z) (s := b) (by simp) (by
                  rw [hf _ (mem_hexagon_self _)]; exact I.ab.symm)
                exact h7.symm
              have r1 : rep a b c D g i (e z * b) = (e z : G ⧸ D) := by
                rw [rep_not (hI _ ((hx_iff H).2 (hx_b H _))), H.pb]
              have r2 : rep a b c D g i (e z) = (e z : G ⧸ D) := rep_not (hI _ (mem_hexagon_self _))
              have d : Dirty a b c D g i neg (e z : G ⧸ D) := by
                rw [h5]; exact dirtyP H xb xc T B k
              rw [vt_dirty (by rw [r1]; exact d), vt_dirty (by rw [r2]; exact d)]
              refine congrArg Sum.inr (Subtype.ext (Prod.ext
                (SimpleGraph.ConnectedComponent.sound h6) ?_))
              unfold spl
              refine decide_eq_decide.2 ?_
              rw [H.pb]
              exact and_congr_right fun _ => and_congr_left fun _ =>
                ⟨fun h => h6.symm.trans h, fun h => h6.trans h⟩
          · exact absurd (dirtyP H xb xc T B k) (by
              rw [← hk, h4]; exact (K.ho z).cln s)
      refine not_congr ⟨fun hk => ?_, fun hk => ?_⟩
      · obtain ⟨z, h4, h5⟩ := key s hs x hx hk
        exact hat (h.symm.trans h4) h5
      · obtain ⟨z, h4, h5⟩ := key s' hs' y hy hk
        exact hat (h.trans h4) h5
  refine ⟨z₁, z₂, rfl, rfl, ?_, P⟩
  rintro ⟨z, y, k1, k2⟩ k3
  refine Subtype.ext ?_
  simp only at k3 ⊢
  rw [k2] at k3 ⊢
  exact Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 k3).2.1) k3

end

end

/-! ### In `G` -/

section lift
variable {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G} {D : Subgroup G}
  {n : ℕ} {π : G →* Q} {χ : G →* ℤˣ} {χq : Q →* ℤˣ}
  {g : ZMod 3 → Q} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
  (hker : π.ker = Ker b c n)
  (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (T : Two (π a) (π b) (D.map π)) (Bq : Bas (π a) (π b) (π c) (D.map π) χq 3 g i neg)
include O H I xb xc hπ hker Hq Iq ya yb yc T Bq

/-- The cycles of clean points are single in `G`. -/
lemma single_cl {x : G} {A : Cl (π a) (π b) (π c) (D.map π) g i neg}
    (h : vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (π x) = Sum.inl A) :
    ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c (col0 (π a) (π b) (π c) g i neg))).Reachable x (κ * x) := by
  have C := Bq.cv3 Hq yb yc T
  have h0 := ShortChains.col0_valid Hq C
  have hv := pull_valid Iq h0
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c (col0 (π a) (π b) (π c) g i neg) (κ * x) =
      pull π a b c (col0 (π a) (π b) (π c) g i neg) x := fun κ hκ x =>
    pull_ker (by rw [← hker] at hκ; exact hκ) x
  -- an element of a clean point on this cycle
  obtain ⟨q, q1, q2, q3⟩ := rep_reach Hq Iq ya yb yc T Bq (π x)
  obtain ⟨y, rfl⟩ := hπ q
  have hc : ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg (π y : Q ⧸ D.map π) := fun h1 => by
    rw [vt_dirty (by rw [← q2]; exact h1)] at h; cases h
  have h2 := pull_same Iq h0 I q3
  rw [hker] at h2
  refine OddOverlap.single_transfer hinv h2 ?_
  by_cases hf : ∀ q, ¬ Bd (π a) (π b) (π c) (D.map π) g i (π y : Q ⧸ D.map π) q
  · -- a single circle
    have hF : Fr (π a) (π b) (π c) (D.map π) g i neg (π y : Q ⧸ D.map π) :=
      ⟨fun h => hc (Or.inl h), hf⟩
    have h3 : Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg) (π y) := fun d hd =>
      fr_col Hq Iq ya yb yc T Bq (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact hF)
    exact fun κ hκ => (OddOverlap.pull_circle Iq h0 I h3).single O H I hv hκ
  · -- a pair
    push Not at hf
    obtain ⟨p, hp⟩ := hf
    have hc' := clean_band hp hc
    obtain ⟨k, j, s, j0, hj, e1, e2⟩ := hp
    obtain ⟨z, hz⟩ := hπ (g k * (π c * π b) ^ j)
    have hcl : ∀ s, ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg
        (nb (π a) (π b) (g k * (π c * π b) ^ j) s : Q) := fun s' => by
      by_cases hs : s = s'
      · subst hs; rwa [← e1]
      · obtain rfl := bool_not hs; rwa [← e2]
    obtain ⟨b0, b1, b2⟩ := band_ends Hq Iq ya yb yc C j0 hj
    have hin : ∀ q, q = π z ∨ q = π z * π b → col0 (π a) (π b) (π c) g i neg q = π c := fun q hq =>
      ShortChains.col_c Hq C (Inner.inC Hq ⟨k, j, j0, hj, by rwa [hz] at hq⟩)
    have hk : ∀ w : G, π w = 1 → w ∈ Ker b c n := fun w hw => by rw [← hker]; exact hw
    have hk' : ∀ w : G, π w = π b → w * b ∈ Ker b c n := fun w hw => hk _ (by
      rw [map_mul, hw, Iq.b2])
    -- the inner edge is on the cycle
    have hzy : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable (π y) (π z) := by
      have s0 := step_a Hq Iq C (x := π z) (Or.inl (Inner.inC Hq ⟨k, j, j0, hj, by
        rw [hz]; exact Or.inl rfl⟩))
      have s1 : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable
          (nb (π a) (π b) (g k * (π c * π b) ^ j) false) (π z) := by
        rw [← hz]; exact s0.symm
      have s2 := full_clean Hq Iq ya yb yc T Bq hc e1.symm
      refine s2.trans ?_
      cases s
      · exact s1
      · exact b1.symm.trans s1
    have h4 := pull_same Iq h0 I hzy
    rw [hker] at h4
    refine OddOverlap.single_transfer hinv h4
      (OddOverlap.pair_single O H I hv xb xc hinv ?_ ?_ ?_ ?_)
    · rw [pull_iff Iq h0 I (by simp)]; exact hin _ (Or.inl rfl)
    · rw [pull_iff Iq h0 I (by simp), map_mul]; exact hin _ (Or.inr rfl)
    · intro w hw
      rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp)]
      have hu : Cut (π a) (π b) (π c) g i neg (π z * π a * π b) :=
        Or.inl ⟨k, j, j0, hj, Or.inr (by rw [hz])⟩
      have h3 := cut_col Hq Iq ya yb yc T Bq hu (by rw [Hq.pb, hz]; exact hcl false)
        (mul_mem Hq.b_mem (Subgroup.mem_map_of_mem π hw))
      rw [show π z * π a * π b * (π b * π w) = π (z * a * w) by
        rw [← mul_assoc, Hq.bb]; simp] at h3
      refine h3.imp id (And.imp id fun h4 => ?_)
      rcases h4 with h4 | h4
      · refine Or.inr (hk' w ?_)
        rw [← mul_one (π b), ← h4, ← mul_assoc, Iq.b2, one_mul]
      · exact Or.inl (hk w (by simpa using h4))
    · intro w hw
      rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp)]
      have hu : Cut (π a) (π b) (π c) g i neg (π z * π b * π a) :=
        Or.inl ⟨k, j, j0, hj, Or.inl (by rw [hz])⟩
      have h3 := cut_col Hq Iq ya yb yc T Bq hu (by rw [hz]; exact hcl true)
        (Subgroup.mem_map_of_mem π hw)
      rw [show π z * π b * π a * π w = π (z * b * a * w) by simp] at h3
      exact h3.imp id (And.imp id (Or.imp (hk w) (hk' w)))

include xa

/-- **The lift for 3-chains.** -/
theorem lift3 {e : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ → Q}
    (K : Chx (π a) (π b) (π c) (D.map π) g i neg l₀ σ e)
    (hfr : ∀ z : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ, z.1.2 = false →
      ∀ s, Fr (π a) (π b) (π c) (D.map π) g i neg (nb (π a) (π b) (e z) s : Q))
    (hn : neg l₀) (z₀ : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ)
    {S : Finset Q}
    (hX : ∀ s ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) s, ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg p)
    (hS : JoinsV (π a) (π b) (fun x : Q => bag3 K Hq z₀ (x : Q ⧸ D.map π)) S)
    (hcard : 2 * S.card + 1 ≤ Nat.card (Wt (π a) (π b) (π c) (D.map π) g i neg l₀ σ e)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have C := Bq.cv3 Hq yb yc T
  have h0 := ShortChains.col0_valid Hq C
  have := Fintype.ofFinite (Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ)
  have := Fintype.ofFinite (Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ)
  obtain ⟨h1, h2, h3⟩ := joins3 Hq yb yc T Bq K z₀ hX hS hcard
  rw [Nat.card_eq_fintype_card] at h3
  have hsurj : Function.Surjective (vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ) :=
    vt_surj Hq yb yc T Bq
  set F : Finset (Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ) :=
    Finset.univ.filter fun z => z.1.2 = false with hFd
  have hT : ∀ f ∈ F.image e, ∃ z, z.1.2 = false ∧ f = e z := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨z, (Finset.mem_filter.1 hz).2, rfl⟩
  have hTm : ∀ z, z.1.2 = false → e z ∈ F.image e := fun z hz =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
  have hTS : F.image e ⊆ S ∪ Finset.univ.image e :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans Finset.subset_union_right
  have hcirc : ∀ f ∈ F.image e, ∀ s, Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg)
      (nb (π a) (π b) f s) := by
    intro f hf s d hd
    obtain ⟨z, hz, rfl⟩ := hT f hf
    exact fr_col Hq Iq ya yb yc T Bq (by
      rw [QuotientGroup.mk_mul_of_mem _ hd]; exact hfr z hz s)
  have reb : ∀ z, Re (π a) (π b) (π c) g i neg (e z) (e z * π b) := fun z =>
    ShortChains.step Hq Iq C (by simp) (by
      rw [(K.ho z).free _ (mem_hexagon_self _)]; exact Iq.ab.symm)
  -- the hexagons of `T` meet different vertices
  have dis : (∀ z, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z * π b) =
      vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z)) →
      ∀ f ∈ F.image e, ∀ f' ∈ F.image e, f ≠ f' → ∀ x ∈ hexagon (π a) (π b) f,
      ∀ y ∈ hexagon (π a) (π b) f', vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ x ≠
        vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ y := by
    intro hb f hf f' hf' hne x hx y hy h
    obtain ⟨z, -, rfl⟩ := hT f hf
    obtain ⟨z', -, rfl⟩ := hT f' hf'
    have hz : z ≠ z' := fun h => hne (by rw [h])
    rcases vt_hex Hq Iq ya yb yc T Bq K (hb z) hx with ⟨h4, -⟩ | ⟨s, h4, -⟩ <;>
      rcases vt_hex Hq Iq ya yb yc T Bq K (hb z') hy with ⟨h5, -⟩ | ⟨s', h5, -⟩ <;> rw [h4, h5] at h
    · exact hz (Sum.inr.inj h)
    · cases h
    · cases h
    · exact hz (K.inj (Subtype.ext_iff.1 (Sum.inl.inj h))).1
  by_cases hσ : σ
  swap
  · -- no cycle is split
    have hiff : ∀ x y, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ x =
        vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ y ↔ Re (π a) (π b) (π c) g i neg x y :=
      fun x y => ⟨reach_of_vt Hq Iq ya yb yc T Bq, fun h =>
        (vt_reach Hq yb yc T Bq h).resolve_right fun h => hσ h.2.2.1⟩
    have all : ∀ z : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ, z.1.2 = false := by
      rintro ⟨z, y, k1, k2⟩
      simp only; rw [k2]; exact spl_false.2 fun h => hσ h.1
    refine Reflection.lift_many O H I xb xc hπ hker Iq ⟨h0, hsurj, hiff, h1, h2, h3⟩ hTS
      (fun f hf => hcirc f hf false) (fun f hf => hcirc f hf true)
      (dis fun z => ((hiff _ _).2 (reb z)).symm) fun x hx => ?_
    rcases hv : vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (π x) with A | z
    · exact single_cl O H I xb xc hπ hker Hq Iq ya yb yc T Bq hv
    · exact absurd (hv.trans (K.ho z).val.symm) (hx _ (hTm z (all z)))
  obtain ⟨z₁, z₂, k1, k2, k3, P⟩ := split3 Hq Iq ya yb yc T Bq K hσ hn hX h1
  have hb : ∀ z, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z * π b) =
      vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (e z) := fun z =>
    P.vb Iq h0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
      (mem_hexagon_self _)
  refine Reflection.lift_many_split O H I xa xb xc hπ hker Iq h0 P hsurj h2 h3 hTS (hTm z₁ k1)
    (K.ho z₁).val (fun f hf x hx h => ?_) (fun f hf x hx => ?_)
    (fun f hf => hcirc f hf false) (fun f hf => hcirc f hf true) (fun x hx _ => ?_) (dis hb)
    fun x hx hx' => ?_
  · obtain ⟨z, hz, rfl⟩ := hT f hf
    rcases vt_hex Hq Iq ya yb yc T Bq K (hb z) hx with ⟨h4, -⟩ | ⟨s, h4, -⟩ <;> rw [h4] at h
    · rw [Sum.inr.inj h, k2] at hz; cases hz
    · cases h
  · obtain ⟨z, hz, rfl⟩ := hT f hf
    rintro ⟨k, hk⟩
    rcases vt_hex Hq Iq ya yb yc T Bq K (hb z) hx with ⟨-, h4⟩ | ⟨s, -, h4⟩
    · have := (K.ho z).atP k (h4.symm.trans hk)
      rw [hz] at this; cases this
    · exact (K.ho z).cln s (by rw [← h4, hk]; exact dirtyP Hq yb yc T Bq k)
  · rintro ⟨k, hk⟩
    have key : ∀ s, vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ x =
        vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (nb (π a) (π b) (e z₁) s) → False := by
      intro s h
      have h4 := (hcirc _ (hTm z₁ k1) s).stay Iq Hq.b_mem Hq.c_mem h0
        (reach_of_vt Hq Iq ya yb yc T Bq h.symm)
      exact (K.ho z₁).cln s (by rw [h4, hk]; exact dirtyP Hq yb yc T Bq k)
    rcases hx with h | h
    exacts [key false h, key true h]
  · rcases hv : vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ (π x) with A | z
    · exact single_cl O H I xb xc hπ hker Hq Iq ya yb yc T Bq hv
    · cases hz : z.1.2
      · exact absurd (hv.trans (K.ho z).val.symm) (hx' _ (hTm z hz))
      · exact absurd (by rw [hv, k3 z hz]) hx

/-- **From the chosen 3-chain of the quotient to a tree on bags.** -/
theorem bags_of_curve3_lift {sg : ZMod 3 → Bool}
    (hF : ∀ x ∈ D.map π, π a * x * π a ∈ D.map π → x = 1) (hE : ∀ k, neg k ↔ sg k = false)
    (hB : Best (π a) (π b) (π c) (fun k => i k + 1) sg)
    (hx : (∀ k, sg k = false) → ∀ k, i k + 3 ≤ orderOf (π c * π b)) {J : ℕ}
    (hJ : Common (π a) (D.map π) J)
    (hm : 200000 * J ≤ orderOf (π c * π b)) (hn : ∃ l, neg l) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := one_le_J Hq yb yc Bq hJ
  obtain ⟨l₀, hl⟩ := hn
  have main : ∀ σ : Prop, Odd (Nat.card (Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ)) →
      ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
    intro σ hodd
    have cS := (card_sp' (l₀ := l₀) (σ := σ) Hq hF ya yb yc T Bq hE hB Iq ⟨l₀, hl⟩).trans
      (Nat.succ_le_succ (card_dirty Hq yb yc T Bq hJ))
    obtain ⟨e, K, hfr⟩ := exists_chx_free (l₀ := l₀) (σ := σ) Hq hF ya yb yc T Bq hE hB Iq hJ hl hx (by omega)
    have dU : Dirty (π a) (π b) (π c) (D.map π) g i neg (rep (π a) (π b) (π c) (D.map π) g i (nxt (π a) (π b) (π c) g i l₀)) := by
      rw [rep_not (not_inner Hq yb yc T Bq fun k => third3 Hq yb yc T Bq hl)]
      exact dirtyU Hq yb yc T Bq hl
    let z₀ : Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ := ⟨_, _, dU, rfl⟩
    refine ⟨Wt (π a) (π b) (π c) (D.map π) g i neg l₀ σ e, inferInstance, _, bag3 K Hq z₀,
      bags3 Hq Iq ya yb yc T Bq K hJ hm z₀ cS, ?_, fun S h1 h2 h3 => ?_⟩
    · have h1 := card_bags3 K Hq
      obtain ⟨n, hn⟩ := hodd
      exact ⟨n - Nat.card (Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ), by omega⟩
    · exact lift3 O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K hfr hl z₀
        (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3
  have h1 := card_split Hq Iq ya yb yc T Bq hl
  rcases Nat.even_or_odd (Nat.card (Vt (π a) (π b) (π c) (D.map π) g i neg l₀ False)) with h | h
  · exact main True (by rw [h1]; exact h.add_one)
  · exact main False h

end lift

end OddShort
