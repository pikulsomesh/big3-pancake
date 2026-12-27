import NoChainLarge.OverlapSys
import NoChainLarge.Main
import OverlapDense.Main

/-! An overlap `K = D ∩ aDa` of odd order and large `|bc| / |K|`, whatever the number of points is
(`NO_CHAIN_LARGE.md`). The proofs are those of `OddOverlap/Main.lean` with the trees of
`NoChainLarge`. -/

namespace NoChainLarge

open HardCase PathTheorem CoreLoop OddOrders OddOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

section main
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {n : ℕ} {χ : G →* ℤˣ}

/-- **The last step.** A curve in the quotient `Q = G/K` as in `OddOrders`, and the tree for it, give
a 2-factor of `G` that is one cycle. -/
theorem one_cycle_of_sys {Q : Type u} [Group Q] [Fintype Q] {π : G →* Q}
    (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
    (hker : π.ker = Ker b c n)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c)) {χq : Q →* ℤˣ}
    (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    (hG : NoShort (π a) (π b) (D.map π)) {L : ℕ}
    {g : ZMod L → Q} {i : ZMod L → ℕ} {neg : ZMod L → Prop}
    (C : Curve (π a) (π b) (π c) (D.map π) χq L g i neg)
    (hT : ∀ (Z : Type) (f : Q ⧸ D.map π → Z) (rz : Z → Q ⧸ D.map π) (l : Finset Z)
      [Fintype (TU' (π a) (π b) (π c) (D.map π) g i neg f rz l)]
      [Fintype (Ver (π a) (π b) (π c) (D.map π) g i neg Z)], Nat.card Z ≤ 2 →
      Reps (π a) (π b) (π c) (D.map π) g i neg f rz l →
      SysO (tw (a := π a) (b := π b) (c := π c) (D := D.map π) (g := g) (i := i) (neg := neg)
        (f := f) (rz := rz) (l := l)) (fun x => (OddOrders.pts rz x).card) (l.image Sum.inl)
        (orderOf (π c * π b) * 6) (orderOf (π c * π b)))
    (hm1 : 1000 ≤ orderOf (π c * π b))
    (hD : Nat.card (D.map π) = 2 * orderOf (π c * π b))
    (hv : Even (Nat.card (Q ⧸ D.map π)))
    {k₀ k₁ : ZMod L} (hk₀ : neg k₀) (hk₁ : i k₁ + 2 < orderOf (π c * π b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have e1 := card_ver (Z := Unit) Hq C
  have e2 := card_ver (Z := Bool) Hq C
  rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
  have : Fintype (Ver (π a) (π b) (π c) (D.map π) g i neg Unit) := Fintype.ofFinite _
  have : Fintype (Ver (π a) (π b) (π c) (D.map π) g i neg Bool) := Fintype.ofFinite _
  -- a hexagon of the tree at a third point, given by its element at this point
  have hex : ∀ {Z : Type} {f : Q ⧸ D.map π → Z} {rz : Z → Q ⧸ D.map π} {l : Finset Z}
      (R : Reps (π a) (π b) (π c) (D.map π) g i neg f rz l) {S : Finset Q}
      (hU : ∀ e ∈ S, Us' (π a) (π b) (π c) (D.map π) g i neg f rz l e)
      (hfree : ∀ e ∈ S, ∀ x ∈ hexagon (π a) (π b) e, col0 (π a) (π b) (π c) g i neg x = π a)
      (hJ : JoinsV (π a) (π b) (ver f : Q → Ver (π a) (π b) (π c) (D.map π) g i neg Z) S)
      (z : Z) (_ : z ∉ l) (w : Ver (π a) (π b) (π c) (D.map π) g i neg Z) (_ : w ≠ Sum.inl z),
      ∃ (S' : Finset Q) (e₀ : Q), e₀ ∈ S' ∧ S'.card ≤ S.card ∧
        (∀ e ∈ S', ∀ x ∈ hexagon (π a) (π b) e, col0 (π a) (π b) (π c) g i neg x = π a) ∧
        JoinsV (π a) (π b) (ver f : Q → Ver (π a) (π b) (π c) (D.map π) g i neg Z) S' ∧
        (ver f e₀ : Ver (π a) (π b) (π c) (D.map π) g i neg Z) = Sum.inl z ∧
        Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg) (e₀ * π a) ∧
        Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg) (e₀ * π b * π a) := by
    intro Z f rz l R S hU hfree hJ z hz w hw
    obtain ⟨e, he, y, hy, hyv⟩ := exists_touch hJ hw.symm
    have vf : ∀ x, col0 (π a) (π b) (π c) g i neg x = π a →
        (ver f x : Ver (π a) (π b) (π c) (D.map π) g i neg Z) = lab f (x : Q ⧸ D.map π) :=
      fun x hx => ver_free Hq C ya yb yc f Iq.ac hx
    obtain ⟨S', h1, h2, h3, h4⟩ := rebase Hq.toHex (fun e he x hx => by
      have hxb : x * π b ∈ hexagon (π a) (π b) e := by
        rw [hx_iff Hq] at hx ⊢; rw [hx_b Hq, hx]
      rw [vf _ (hfree e he _ hxb), vf _ (hfree e he _ hx), Hq.pb]) hJ he hy
    have hyon : (y : Q ⧸ D.map π) = rz z := by
      have h5 := hyv
      rw [vf y (hfree e he y hy)] at h5
      have h6 := lab_inl f h5
      rw [lab_on f h6] at h5
      have h7 : (y : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) e := by
        rw [← tri_hexagon Hq hy]; simp [tri]
      rw [(hU e he).1.2.1 _ h7 h6, Sum.inl.inj h5]
    have hout : ∀ p ∈ tri (π a) (π b) (D.map π) y, p ≠ (y : Q ⧸ D.map π) →
        Outer (π a) (π b) (π c) (D.map π) g i neg p := by
      intro p hp hne
      have h7 : (y : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) e := by
        rw [← tri_hexagon Hq hy]; simp [tri]
      rw [tri_hexagon Hq hy] at hp
      exact ((hU e he).2 z hz (hyon ▸ h7) p hp).resolve_left (hyon ▸ hne)
    refine ⟨S', y, h1, h2, fun e' he' x hx => ?_, h3, hyv,
      outer_circle Hq C (hout _ (by simp [tri]) (Hq.ne1 y).symm),
      outer_circle Hq C (hout _ (by simp [tri]) (Hq.ne2 y).symm)⟩
    obtain ⟨e'', he'', h6⟩ := h4 e' he'
    exact hfree e'' he'' x (h6 x hx)
  rcases Nat.even_or_odd (Nat.card (Ver (π a) (π b) (π c) (D.map π) g i neg Unit)) with hp | hp
  · -- an even number of cycles
    have R : Reps (π a) (π b) (π c) (D.map π) g i neg
        (fun p => decide (¬ ∃ k, p = (g k : Q ⧸ D.map π)))
        (fun z : Bool => if z then ((nxt (π a) (π b) (π c) g i k₀ : Q) : Q ⧸ D.map π) else (g k₁ : Q))
        {false} := by
      refine ⟨fun z => ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_, by simp⟩
      · cases z
        · exact Or.inl ⟨k₁, rfl⟩
        · exact Or.inr ⟨k₀, hk₀, rfl⟩
      · cases z
        · simpa using ⟨k₁, rfl⟩
        · simpa using fun k => C.third k₀ k hk₀
      · cases z
        · simp at hz
        · exact ⟨k₀, hk₀, rfl⟩
      · obtain rfl := mem_singleton.1 hz
        exact ⟨k₁, by omega, rfl⟩
    have : Fintype (TU' (π a) (π b) (π c) (D.map π) g i neg
        (fun p => decide (¬ ∃ k, p = (g k : Q ⧸ D.map π)))
        (fun z : Bool => if z then ((nxt (π a) (π b) (π c) g i k₀ : Q) : Q ⧸ D.map π) else (g k₁ : Q))
        {false}) := Fintype.ofFinite _
    obtain ⟨S, hU, h1, h2, h4⟩ := tree_of_sysA Hq hG Iq ya yb yc C R hD (hT _ _ _ _ (by simp) R) (by
      obtain ⟨n, hn⟩ := hp; exact ⟨n, by omega⟩)
    obtain ⟨S', e₀, k1, k2, k3, k4, k5, k6, k7⟩ := hex R hU h1 h2 true (by simp) (Sum.inl false)
      (by simp)
    have hf : ver₂ (π a) (π b) (π c) (D.map π) g i neg =
        ver fun p => decide (¬ ∃ k, p = (g k : Q ⧸ D.map π)) := by
      unfold ver₂; congr!
    rw [Nat.card_eq_fintype_card] at h4
    refine lift_split_quot O H I xa xb xc hπ hker Iq (col0_valid Hq C)
      (OddOrders.split Hq Iq ya yb yc C ⟨k₀, hk₀⟩ k3) (ver₂_surj Hq ya yb yc C ⟨k₀, hk₀⟩) (by simp)
      (by rw [hf]; exact k4) (by omega) k1 (by rw [hf]; exact k5) k6 k7 fun x n1 n2 => ?_
    rw [hf] at n1 n2
    exact single_ver O H I xb xc hπ hker Hq Iq ya yb yc C _ fun (z : Bool) => by
      cases z
      exacts [n2, n1]
  · -- an odd number of cycles
    have R : Reps (π a) (π b) (π c) (D.map π) g i neg (fun _ => ())
        (fun _ : Unit => ((nxt (π a) (π b) (π c) g i k₀ : Q) : Q ⧸ D.map π)) ∅ :=
      ⟨fun _ => Or.inr ⟨k₀, hk₀, rfl⟩, fun _ => rfl, fun _ _ => ⟨k₀, hk₀, rfl⟩,
        fun _ h => absurd h (notMem_empty _), by simp⟩
    have : Fintype (TU' (π a) (π b) (π c) (D.map π) g i neg (fun _ => ())
        (fun _ : Unit => ((nxt (π a) (π b) (π c) g i k₀ : Q) : Q ⧸ D.map π)) ∅) := Fintype.ofFinite _
    obtain ⟨S, hU, h1, h2, h4⟩ := tree_of_sysA Hq hG Iq ya yb yc C R hD (hT _ _ _ _ (by simp) R) hp
    -- there is another vertex
    have hw : ∃ w : Ver (π a) (π b) (π c) (D.map π) g i neg Unit, w ≠ Sum.inl () := by
      by_contra hcon
      push Not at hcon
      have h6 := (hT _ _ _ _ (by simp) R).tot
      have h7 : Fintype.card (Ver (π a) (π b) (π c) (D.map π) g i neg Unit) ≤ 1 :=
        Fintype.card_le_one_iff.2 fun x y => (hcon x).trans (hcon y).symm
      omega
    obtain ⟨w, hw⟩ := hw
    obtain ⟨S', e₀, k1, k2, k3, k4, k5, k6, k7⟩ := hex R hU h1 h2 () (by simp) w hw
    rw [Nat.card_eq_fintype_card] at h4
    refine lift_tree_quot O H I xb xc hπ hker Iq (col0_valid Hq C)
      (ver₁_surj Hq ya yb yc C) (ver₁_iff Hq Iq ya yb yc C) k3 k4 (by omega) k1 k6 k7 fun x n1 => ?_
    exact single_ver O H I xb xc hπ hker Hq Iq ya yb yc C _ fun z h => n1 (h.trans k5.symm)

end main

/-- **Theorem A, for any normal subgroup `K = ⟨(bc)ⁿ⟩` of odd order.** `G` is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`, `D = ⟨b, c⟩`, `v` is the number of cosets of `D`. There is no
relation `a x₁ ⋯ a x_s ∈ K` with `1 ≤ s ≤ 4` and all `xᵢ ∈ D \ (K ∪ Kb)`. If
`n ≥ 10 ^ 6`, where `n = |bc| / |K|`, there is a Hamilton cycle. There is no
condition on `|K|` other than that it is odd. -/
theorem hamilton_cycle_of_noShortMod {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {n : ℕ}
    (O : OddNormal a b c n)
    (hG : NoShortMod a b (Subgroup.closure {b, c}) (Subgroup.zpowers ((b * c) ^ n)))
    (hm : 10 ^ 6 ≤ n) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  -- the quotient
  have hN := O.normal
  let π : G →* G ⧸ Ker b c n := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = Ker b c n := QuotientGroup.ker_mk' _
  have hKD : π.ker ≤ Subgroup.closure {b, c} := by
    rw [hker, Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (mul_mem H.b_mem H.c_mem) n
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ Ker b c n := fun x => by
    rw [← MonoidHom.mem_ker, hker]
  have hKχ : ∀ x ∈ Ker b c n, χ x = 1 := fun x hx => sign_K xb xc hx
  have hne : ∀ x y : G, y * y = 1 → π x = π y → x * y ∈ Ker b c n := fun x y hy h => by
    rw [← hK1, map_mul, h, ← map_mul, hy, map_one]
  have h1ne : ∀ s : G, χ s = -1 → π s ≠ 1 := fun s hs h => by
    have := hKχ s ((hK1 s).1 h)
    rw [hs] at this; exact absurd this (by decide)
  have aD : ∀ s ∈ Subgroup.closure {b, c}, s * s = 1 → π a ≠ π s := fun s hs h2 h => by
    have h4 := hKD (hker ▸ hne a s h2 h)
    have := mul_mem h4 hs
    rw [mul_assoc, h2, mul_one] at this
    exact haD this
  have Iq : Invs (π a) (π b) (π c) := by
    refine ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one],
      by rw [← map_mul, I.c2, map_one], h1ne a xa, h1ne b xb, h1ne c xc, aD b H.b_mem I.b2,
      aD c H.c_mem I.c2, fun h => ?_⟩
    have h4 := least O.dvd 1 (by rw [pow_one]; exact hne b c I.c2 h)
    have := Nat.le_of_dvd one_pos h4
    omega
  have Hq : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) := by
    refine ⟨⟨Iq.a2, Iq.b2, ?_, Subgroup.mem_map_of_mem π H.b_mem⟩, Iq.c2, ?_, ?_, ?_⟩
    · simp only [← map_mul, braid]
    · rw [MonoidHom.map_closure, Set.image_pair]
    · rw [show ({π a, π b, π c} : Set _) = π '' {a, b, c} by
        rw [Set.image_insert_eq, Set.image_pair], ← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective _ hπ]
    · rintro ⟨d, hd, h⟩
      have h4 : d⁻¹ * a ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
      have := mul_mem hd (hKD h4)
      rw [mul_inv_cancel_left] at this
      exact haD this
  let χq : G ⧸ Ker b c n →* ℤˣ := QuotientGroup.lift _ χ hKχ
  have ya : χq (π a) = -1 := xa
  have yb : χq (π b) = -1 := xb
  have yc : χq (π c) = -1 := xc
  have hGq : NoShort (π a) (π b) ((Subgroup.closure {b, c}).map π) :=
    noShort_quot hπ hKD I.b2 (by rw [hker]; exact hG)
  have hord : orderOf (π b * π c) = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (least O.dvd _ ?_)
    · rw [← map_mul, ← map_pow, hK1]; exact Subgroup.mem_zpowers _
    · rw [← hK1, map_pow, map_mul]; exact pow_orderOf_eq_one _
  have hidx : Nat.card ((G ⧸ Ker b c n) ⧸ (Subgroup.closure {b, c}).map π) =
      Nat.card (G ⧸ Subgroup.closure {b, c}) := Subgroup.index_map_eq _ hπ hKD
  have : Fintype (G ⧸ Ker b c n) := Fintype.ofFinite _
  have hDcard : Nat.card ((Subgroup.closure {b, c}).map π) = 2 * orderOf (π b * π c) := by
    rw [Hq.D_eq]; exact card_dihedral Iq
  have hcb : orderOf (π b * π c) = orderOf (π c * π b) := by
    rw [← orderOf_inv (π b * π c), mul_inv_rev, inv_eq_of_mul_eq_one_left Hq.b2,
      inv_eq_of_mul_eq_one_left Hq.c2]
  rw [hcb] at hDcard hord
  rw [← hord] at hm
  have hvq : Even (Nat.card ((G ⧸ Ker b c n) ⧸ (Subgroup.closure {b, c}).map π)) := by
    rw [hidx]; exact hv
  by_cases hcase : ∃ l, Cyc (π a) (π b) ((Subgroup.closure {b, c}).map π) l ∧
      l.length ≤ orderOf (π c * π b) / 5000 ∧ Wide (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) 2 l
  · obtain ⟨L, g, i, neg, C, h5, hL, ⟨k₀, hk₀⟩, k₁, hk₁⟩ := short_curve Hq hGq ya yb yc hcase
    refine one_cycle_of_sys O H I xa xb xc hπ hker Hq Iq ya yb yc hGq C
      (fun Z f rz l _ _ _ R => ?_) (by omega) hDcard hvq hk₀ (k₁ := k₁) (by omega)
    exact toSysA Hq hGq Iq ya yb yc C R hDcard h5 (by omega)
  · push Not at hcase
    obtain ⟨S, hS, hE⟩ := exists_shortest Hq hGq (τ := orderOf (π c * π b) / 4)
      (M := orderOf (π c * π b) / 5000) (by omega) (by omega) (by omega) hcase
    obtain ⟨L, y, hL, geo, hT⟩ := geo_of_shortest Hq hS
    have hl := hS.big.1
    obtain ⟨g, i, neg, C, nr, ⟨k₀, hk₀⟩, k₁, hk₁⟩ := curve_of_geo Hq ya yb yc hGq (by omega) geo hT
    refine one_cycle_of_sys O H I xa xb xc hπ hker Hq Iq ya yb yc hGq C
      (fun Z f rz l _ _ hZ R => ?_) (by omega) hDcard hvq hk₀ (k₁ := k₁) (by omega)
    exact toSysA_near Hq hGq Iq ya yb yc C R hDcard nr hZ hm (by omega) fun y L' k h => by
      have := hE y L' k h; omega

/-- **Overlap of odd order, no short relations.** `G` is generated by distinct involutions `a, b, c` with
`(ab)³ = 1`, `D = ⟨b, c⟩`, and `K = D ∩ aDa` has odd order and contains only powers of `bc`. There
is no relation `a x₁ ⋯ a x_s ∈ K` with `1 ≤ s ≤ 4` and all `xᵢ ∈ D \ (K ∪ Kb)`. If
`|bc| / |K| ≥ 10 ^ 6`, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_noShort_overlap {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hG : NoShortMod a b (Subgroup.closure {b, c}) K)
    (hm : 10 ^ 6 ≤ orderOf (b * c) / Nat.card K) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  -- `K = ⟨(bc)ⁿ⟩`
  have m0 : 0 < orderOf (b * c) := orderOf_pos _
  have hdvd : Nat.card K ∣ orderOf (b * c) := by
    rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hrot
  obtain ⟨n, hn⟩ := hdvd
  have hq : 0 < Nat.card K := Nat.card_pos
  have hn' : orderOf (b * c) / Nat.card K = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have hKn : ∀ K' : Subgroup G, K' ≤ Subgroup.zpowers (b * c) → Nat.card K' = Nat.card K →
      K' = Subgroup.zpowers ((b * c) ^ n) := by
    intro K' h1 h2
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) ?_
    · obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (h1 hx)
      have h4 : (b * c) ^ (j * Nat.card K) = 1 := by
        have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hx⟩ : K')))
        rw [pow_mul, ← h2]
        exact this
      have h5 := orderOf_dvd_of_pow_eq_one h4
      rw [hn, mul_comm j] at h5
      obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left hq h5
      beta_reduce
      rw [ht, pow_mul]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [Nat.card_zpowers, h2, orderOf_pow_of_dvd n0.ne' ⟨_, by rw [hn, mul_comm]⟩, hn,
        Nat.mul_div_cancel _ n0]
  have e := hKn K hrot rfl
  have hnorm : K.Normal := by
    have key : ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ K, s * x * s⁻¹ ∈ K := by
      have inv : ∀ s, (∀ k : ℕ, s * (b * c) ^ k * s = ((b * c) ^ k)⁻¹) → s⁻¹ = s →
          ∀ x ∈ K, s * x * s⁻¹ ∈ K := by
        intro s h1 h2 x hx
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hrot hx)
        rw [h2]
        have := K.inv_mem hx
        rwa [← h1 k] at this
      rintro s (rfl | rfl | rfl)
      · intro x hx
        rw [inv_eq_of_mul_eq_one_left I.a2]
        obtain ⟨h1, h2⟩ := (hK x).1 hx
        refine (hK _).2 ⟨h2, ?_⟩
        rwa [show s * (s * x * s) * s = (s * s) * x * (s * s) by group, I.a2, one_mul, mul_one]
      · exact inv s (fun k => CoreWalk.conj_b (n := k) I) (inv_eq_of_mul_eq_one_left I.b2)
      · exact inv s (fun k => CoreWalk.conj_c (n := k) I) (inv_eq_of_mul_eq_one_left I.c2)
    have hs : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s := by
      rintro s (rfl | rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2,
        inv_eq_of_mul_eq_one_left I.c2]
    refine ⟨fun x hx y => ?_⟩
    have hy : y ∈ Subgroup.closure {a, b, c} := by rw [hgen]; trivial
    induction hy using Subgroup.closure_induction_right generalizing x with
    | one => simpa using hx
    | mul_right y _ s hs' ih =>
      have := ih _ (key s hs' x hx)
      rwa [show y * (s * x * s⁻¹) * y⁻¹ = y * s * x * (y * s)⁻¹ by group] at this
    | mul_inv_cancel y _ s hs' ih =>
      have := ih _ (key s hs' x hx)
      rw [hs s hs']
      rwa [show y * (s * x * s⁻¹) * y⁻¹ = y * s * x * (y * s)⁻¹ by group] at this
  rw [hn'] at hm
  subst e
  refine hamilton_cycle_of_noShortMod ha hb hc hab hac hbc hgen h3
    ⟨n0, ⟨_, by rw [hn, mul_comm]⟩, hnorm, by rwa [Nat.card_zpowers] at hodd⟩ hG hm

/-- **All large `|bc| / |K|`, overlap of odd order.** `G` is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`, `D = ⟨b, c⟩`, and `K = D ∩ aDa` has odd order and contains only powers of `bc`. If
`(ac)³ ∈ K`, then `(ac)³ = 1`. If `|bc| / |K| ≥ 10 ^ 836`, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_odd_overlap_large {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (h3' : (a * c) ^ 3 ∈ K → (a * c) ^ 3 = 1)
    (hm : 10 ^ 836 ≤ orderOf (b * c) / Nat.card K) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hC : NoShortMod a b (Subgroup.closure {b, c}) K
  · exact hamilton_cycle_of_noShort_overlap ha hb hc hab hac hbc hgen h3 hK hrot hodd hC
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hm)
  · exact OverlapDense.hamilton_cycle_of_chain_mod ha hb hc hab hac hbc hgen h3 hK hrot hodd hC h3' hm

end NoChainLarge
