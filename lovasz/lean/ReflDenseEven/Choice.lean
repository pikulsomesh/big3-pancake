import ReflDense.Extend
import ReflEven.Choice

/-! The hexagon for the long cycle, if points on a common hexagon have few common neighbours. It
exists without any further condition. A second one, at another point of the first, exists if the turns
are a little smaller than half of the hexagons at a point. -/

namespace ReflDenseEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2 exists_red
open ReflDense (Cho3 nb_P card_dirty2 card_spc exists_choice3)
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R I xa

variable [Finite G]

/-- A hexagon for the long cycle. -/
lemma exists_h0 {J : ℕ} (hJ : ColCommon a D J) (hm : 100 * (J + 1) ≤ orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = g 0 ∧ ¬ Inner b c g i e ∧ cyl a b c g i neg e = cyl a b c g i neg (g 0) ∧
      (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      (∀ s, ¬ Dirty a b c D g i neg (nb a b e s : G)) ∧
      ∀ s s', Sm a b c D g i (nb a b e s : G) (nb a b e s' : G) → s = s' := by
  have w := R.wide 0
  have n2 := E.n2
  have nm := E.nm
  have h00 := E.n0
  let X : Set (G ⧸ D) := {p | Dirty a b c D g i neg p} ∪
    {q | Nb a D (g (0 + 1) : G ⧸ D) q ∧ Nb a D (g 0 : G ⧸ D) q}
  have hX : X.ncard ≤ 4 + 4 * J := by
    have h1 := Set.ncard_union_le {p | Dirty a b c D g i neg p}
      {q | Nb a D (g (0 + 1) : G ⧸ D) q ∧ Nb a D (g 0 : G ⧸ D) q}
    have h2 := card_dirty2 H xb xc E R hJ
    have h3 := hJ _ _ (nb_P H R 0)
    exact h1.trans (by omega)
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := g 0)
    (N := Finset.Ico (i 0 + 2) (orderOf (c * b))) (fun j hj => (Finset.mem_Ico.1 hj).2) X
    (by rw [Nat.card_Ico]; omega)
  have hj := Finset.mem_Ico.1 hj
  -- the hexagon is none of the changed ones
  have key : ∀ k l, l ≤ i k + 1 → hx a b (g k * (c * b) ^ l) ≠ hx a b (g 0 * (c * b) ^ j) := by
    intro k l hl h
    have t := R.turn k
    rcases t2 0 k with rfl | rfl
    · have := hx_num H xb xc (by omega) hj.2 h
      omega
    · have h1 := onP2 (a := a) (b := b) (c := c) (g := g) H (0 + 1) l
      rw [h] at h1
      rcases both H xb xc E R hj.2 h1 with h2 | h2 <;> omega
  have hI : ¬ Inner b c g i (g 0 * (c * b) ^ j) := by
    rintro ⟨k, l, h0, hl, h⟩
    refine key k l (by omega) ?_
    rcases h with h | h <;> rw [h]
    rw [hx_b H]
  refine ⟨g 0 * (c * b) ^ j, p_pow H _ _, hI, cyl_eq.2 ?_, ?_, fun s h => f s (Or.inl h), ?_⟩
  · refine (long_reach H I xa xb xc E R ?_ 0).symm
    rw [rep_not hI, p_pow H]; exact Or.inl ⟨0, rfl⟩
  · intro x hx0
    rw [hx_iff H] at hx0
    refine ShortChains.col_a ?_ ?_
    · rintro ⟨k, l, hl, rfl | rfl⟩
      · exact key k l (by omega) hx0
      · rw [← pow_b H, hx_b H] at hx0
        exact key k (l + 1) (by omega) hx0
    · rintro ⟨u, hu, h⟩
      have h3 : hx a b u = hx a b (g 0 * (c * b) ^ j) := by
        rcases h with rfl | rfl
        · exact hx0
        · rwa [hx_b H] at hx0
      rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
      · rw [nxt, hx_a H, hx_b H] at h3
        exact key k _ le_rfl h3
      · exact key k l (by omega) (h4.symm.trans h3)
  · intro s s' h
    by_contra hs
    obtain rfl := bnot_of_ne hs
    rcases h with h | ⟨k, hB⟩
    · exact nb_ne' H _ s h.symm
    · rcases t2 0 k with rfl | rfl
      · obtain ⟨l, t, h0, hl, e1, e2⟩ := hB
        by_cases hst : s = t
        · subst hst
          have := E.num H xb xc hj.2 (by omega) _ e1
          omega
        · obtain rfl := bnot_of_ne hst
          have hl' : l < orderOf (c * b) := by omega
          cases s
          · have h1 := E.flip H xb xc hj.2 hl' e1
            have h2 := E.flip H xb xc hl' hj.2 e2.symm
            omega
          · have h1 := E.flip H xb xc hl' hj.2 e1.symm
            have h2 := E.flip H xb xc hj.2 hl' e2
            omega
      · refine f s (Or.inr ⟨hB.nbr H xb xc E R, ?_⟩)
        refine nb_of_on H (fun h => ?_) (onP2 H 0 j) (On.nb H _ _)
        exact nb_neP H 0 j s h.symm

/-- The hexagons for all special cycles, without the second one for the long cycle. -/
theorem exists_red {J : ℕ} (hJ : ColCommon a D J) (hm : 200 * (J + 1) ≤ orderOf (c * b)) :
    ∃ E₀ Rm, Red a b c D g i neg E₀ Rm ∧ (∀ x ∈ E₀, cyl a b c g i neg x ∈ Rm) ∧
      {p | Av a b c D g i neg Rm p}.ncard ≤ 38 + 27 * J := by
  obtain ⟨e₀, -, -, w1, w2, w3, w4⟩ := exists_h0 H I xa xb xc E R hJ (by omega)
  obtain ⟨e, e1, e2, e3, -, e5, -⟩ := exists_choice3 H I xa xb xc E R hJ hm w1 w2 w3 w4
  have := Fintype.ofFinite {z // Spc a b c D g i neg z}
  have cS := card_spc H I xa xb xc E R hJ
  rw [Nat.card_eq_fintype_card] at cS
  have einj : Function.Injective e := fun z z' h => Subtype.ext (by rw [← e1, ← e1, h])
  let A : Set (Cyl a b c g i neg) := {z | Spc a b c D g i neg z}
  let B : Set (Cyl a b c g i neg) := Set.range fun z => cyl a b c g i neg (nb a b (e z) false)
  have cy' : ∀ z s z' s', cyl a b c g i neg (nb a b (e z) s) = cyl a b c g i neg (nb a b (e z') s') →
      z = z' ∧ s = s' := fun z s z' s' h =>
    e5 z z' s s' ((reach_iff H I xa xb xc E R (e3 z s) (e3 z' s')).1 (cyl_eq.1 h))
  have hT' : ∀ z, cyl a b c g i neg (nb a b (e z) true) ∉ A ∪ B := by
    rintro z (h | ⟨z', h⟩)
    · exact not_spc H I xa xb xc E R (e3 z true) h
    · exact absurd (cy' _ _ _ _ h).2 (by decide)
  refine ⟨Finset.univ.image e, A ∪ B, ⟨?_, fun z hz => Or.inl hz, fun x hx' => ?_, fun Q hQ z hz => ?_⟩,
    fun x hx' => ?_, ?_⟩
  · rw [Set.ncard_union_eq, Finset.card_image_of_injective _ einj, Finset.card_univ, two_mul]
    · congr 1
      · rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq A).symm
      · rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
        exact (Nat.card_congr (Equiv.ofInjective _ fun z z' h => (cy' _ _ _ _ h).1)).symm
    · rw [Set.disjoint_left]
      rintro _ h ⟨z, rfl⟩
      exact not_spc H I xa xb xc E R (e3 z false) h
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx'
    exact e2 z
  · rcases hz with hz | ⟨z, rfl⟩
    · have h := (hQ (e ⟨z, hz⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))).2
      rw [e1] at h
      exact ⟨_, hT' ⟨z, hz⟩, h⟩
    · have h := hQ (e z) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact ⟨_, hT' z, Q.trans (Q.symm h.1) h.2⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx'
    rw [e1]; exact Or.inl z.2
  · have h : {p | Av a b c D g i neg (A ∪ B) p} ⊆ {p | Dirty a b c D g i neg p} ∪
        ⋃ z, {p | Sm a b c D g i (nb a b (e z) false : G) p} := by
      rintro p hp
      by_cases hd : Dirty a b c D g i neg p
      · exact Or.inl hd
      have hp := hp.resolve_left hd
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      rw [cy_eq H I xa xb xc E R hd] at hp
      rcases hp with h | ⟨z, h⟩
      · exact absurd h (not_spc H I xa xb xc E R hd)
      · exact Or.inr (Set.mem_iUnion.2 ⟨z,
          (reach_iff H I xa xb xc E R (e3 z false) hd).1 (cyl_eq.1 h)⟩)
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := ncard_iUnion_le' (n := 2)
      (s := fun z => {p | Sm a b c D g i (nb a b (e z) false : G) p}) fun z => by
      have hs : ∃ q₀, {q | Sm a b c D g i (nb a b (e z) false : G) q} ⊆
          {((nb a b (e z) false : G) : G ⧸ D), q₀} := by
        by_cases h1 : ∃ q₀, Bd a b c D g i (nb a b (e z) false : G) q₀
        · obtain ⟨q₀, h1⟩ := h1
          exact ⟨q₀, fun q hq => hq.imp id fun h => clean_uniq H xb xc E R (e3 z false) h1 h⟩
        · push Not at h1
          exact ⟨((nb a b (e z) false : G) : G ⧸ D), fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
      obtain ⟨q₀, hs⟩ := hs
      have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
      have h2 := Set.ncard_insert_le ((nb a b (e z) false : G) : G ⧸ D) {q₀}
      rw [Set.ncard_singleton] at h2
      omega
    have h3 := card_dirty2 H xb xc E R hJ
    omega

/-- A hexagon with two free points at a neighbour of `P_0`, if few points of the bands at `P_1` are
neighbours of it. -/
lemma exists_near {L B : ℕ} (hL : ColCommon a D L) {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v)
    (h0 : Nb a D (g 0 : G ⧸ D) (v : G ⧸ D))
    (hB : {q | q ∈ ReflEven.Bp a b c D g i (0 + 1) ∧ Nb a D (v : G ⧸ D) q}.ncard ≤ B)
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + L + B + Y.ncard) < orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = v ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y := by
  let X : Set (G ⧸ D) := (({p | OnC a b c D g i neg p} ∪
    {q | Nb a D (g 0 : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}) ∪
    {q | q ∈ ReflEven.Bp a b c D g i (0 + 1) ∧ Nb a D (v : G ⧸ D) q}) ∪ Y
  have hX : X.ncard ≤ 4 + L + B + Y.ncard := by
    have h1 := Set.ncard_union_le (({p | OnC a b c D g i neg p} ∪
      {q | Nb a D (g 0 : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}) ∪
      {q | q ∈ ReflEven.Bp a b c D g i (0 + 1) ∧ Nb a D (v : G ⧸ D) q}) Y
    have h2 := Set.ncard_union_le ({p | OnC a b c D g i neg p} ∪
      {q | Nb a D (g 0 : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q})
      {q | q ∈ ReflEven.Bp a b c D g i (0 + 1) ∧ Nb a D (v : G ⧸ D) q}
    have h3 := Set.ncard_union_le {p | OnC a b c D g i neg p}
      {q | Nb a D (g 0 : G ⧸ D) q ∧ Nb a D (v : G ⧸ D) q}
    have h4 := card_onC2 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    have h5 := hL _ _ h0
    exact h1.trans (by omega)
  obtain ⟨j, hj, f⟩ := pick2 H xb xc E (u := v) (N := Finset.range (orderOf (c * b)))
    (fun j hj => Finset.mem_range.1 hj) X (by rw [Finset.card_range]; omega)
  have hnb : ∀ s, Nb a D (v : G ⧸ D) (nb a b (v * (c * b) ^ j) s : G) := fun s =>
    nb_of_on H (fun h => nb_ne H (v * (c * b) ^ j) s (by rw [← h, p_pow H]))
      ⟨_, rfl, p_pow H _ _⟩ (On.nb H _ _)
  refine ⟨v * (c * b) ^ j, p_pow H _ _, untouched_of H R fun k hk => ?_, fun s =>
    ⟨⟨fun h => f s (Or.inl (Or.inl (Or.inl h))), ?_⟩, fun h => f s (Or.inr h)⟩⟩
  · obtain ⟨s, hs⟩ := on_nb H hk (by rw [p_pow H]; exact nP k)
    exact f s (Or.inl (Or.inl (Or.inl (Or.inl ⟨k, hs.symm⟩))))
  · rintro q ⟨k, hq⟩
    rcases t2 0 k with rfl | rfl
    · exact f s (Or.inl (Or.inl (Or.inr ⟨hq.nbr H xb xc E R, hnb s⟩)))
    · exact f s (Or.inl (Or.inr ⟨⟨q, hq⟩, hnb s⟩))

/-- The two hexagons for the long cycle. -/
lemma exists_h0' {L : ℕ} (hL : ColCommon a D L) (hm : 100 * (L + 1) ≤ orderOf (c * b)) :
    ∃ e : G, cyl a b c g i neg e = cyl a b c g i neg (g 0) ∧
      (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      (∀ s, ¬ Dirty a b c D g i neg (nb a b e s : G)) ∧
      (∀ s s', Sm a b c D g i (nb a b e s : G) (nb a b e s' : G) → s = s') ∧
      Nb a D (g 0 : G ⧸ D) (nb a b e true : G) ∧
      2 * {q | q ∈ ReflEven.Bp a b c D g i (0 + 1) ∧
        Nb a D ((nb a b e true : G) : G ⧸ D) q}.ncard ≤ 2 * i 0 + L := by
  obtain ⟨e, e0, e1, e2, e3, e4, e5⟩ := exists_h0 H I xa xb xc E R hL hm
  have hP : ∀ s, Nb a D (g 0 : G ⧸ D) (nb a b e s : G) := fun s =>
    nb_of_on H (fun h => nb_ne H e s (by rw [← h, e0])) ⟨_, rfl, e0⟩ (On.nb H _ _)
  let F : Bool → Set (G ⧸ D) := fun s =>
    {q | q ∈ ReflEven.Bp a b c D g i (0 + 1) ∧ Nb a D ((nb a b e s : G) : G ⧸ D) q}
  have h1 : (F false ∪ F true).ncard ≤ 2 * i 0 :=
    (Set.ncard_le_ncard (Set.union_subset (fun q h => h.1) fun q h => h.1) (Set.toFinite _)).trans
      (ReflEven.card_Bp (fun k => by rcases t2 0 k with rfl | rfl; exacts [le_rfl, (R.si 0).le]) _)
  have h2 : (F false ∩ F true).ncard ≤ L :=
    (Set.ncard_le_ncard (t := {q | Nb a D ((nb a b e false : G) : G ⧸ D) q ∧
      Nb a D ((nb a b e true : G) : G ⧸ D) q}) (fun q h => ⟨h.1.2, h.2.2⟩) (Set.toFinite _)).trans
      (hL _ _ (nb_of_on H (nb_ne' H e false) (On.nb H e false) (On.nb H e true)))
  have h3 := Set.ncard_union_add_ncard_inter (F false) (F true) (Set.toFinite _) (Set.toFinite _)
  by_cases h4 : 2 * (F true).ncard ≤ 2 * i 0 + L
  · exact ⟨e, e2, e3, e4, e5, hP _, h4⟩
  -- the same hexagon from the other side
  have n1 : ∀ s, ((nb a b (e * b) s : G) : G ⧸ D) = (nb a b e (!s) : G) := by
    rintro (_ | _)
    · rfl
    · change ((e * b * b * a : G) : G ⧸ D) = (e * a : G)
      rw [H.bb]
  have hI : ¬ Inner b c g i (e * b) := by
    rintro ⟨k, l, h0, hl, h | h⟩
    · exact e1 ⟨k, l, h0, hl, Or.inr (by rw [← h, H.bb])⟩
    · exact e1 ⟨k, l, h0, hl, Or.inl (mul_right_cancel h)⟩
  refine ⟨e * b, cyl_eq.2 ?_, fun x hx' => e3 x ?_, fun s => ?_, fun s s' h => ?_, ?_, ?_⟩
  · refine (long_reach H I xa xb xc E R ?_ 0).symm
    rw [rep_not hI, H.pb, e0]; exact Or.inl ⟨0, rfl⟩
  · rw [hx_iff H] at hx' ⊢; rw [hx', hx_b H]
  · rw [n1]; exact e4 _
  · rw [n1, n1] at h
    have := e5 _ _ h
    simpa using this
  · rw [n1]; exact hP _
  · rw [n1]
    change 2 * (F false).ncard ≤ _
    omega

/-- **The hexagons of `Cho3`**, if the turns are a little smaller than half of the hexagons at a
point. -/
theorem exists_cho3 {L : ℕ} (hL : ColCommon a D L) (hm : 200 * (L + 1) ≤ orderOf (c * b))
    (hi : 2 * i 0 + 100 * (L + 2) ≤ orderOf (c * b)) :
    ∃ e z₀ e₁, Cho3 a b c D g i neg e z₀ e₁ := by
  obtain ⟨e₀, w1, w2, w3, w4, w5, w6⟩ := exists_h0' H I xa xb xc E R hL (by omega)
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := exists_choice3 H I xa xb xc E R hL hm w1 w2 w3 w4
  let z₀ : {z // Spc a b c D g i neg z} := ⟨_, spc_long H I xa xb xc E R⟩
  have := Fintype.ofFinite {z // Spc a b c D g i neg z}
  have cS := card_spc H I xa xb xc E R hL
  rw [Nat.card_eq_fintype_card] at cS
  let Y : Set (G ⧸ D) := ⋃ t : {z // Spc a b c D g i neg z} × Bool,
    {q | Sm a b c D g i (nb a b (e t.1) t.2 : G) q}
  have hY := ncard_iUnion_le' (n := 2) (s := fun t : {z // Spc a b c D g i neg z} × Bool =>
    {q | Sm a b c D g i (nb a b (e t.1) t.2 : G) q}) fun t => card_sm H xb xc E R (h3 t.1 t.2)
  rw [Fintype.card_prod, Fintype.card_bool] at hY
  have hY' : Y.ncard ≤ 68 + 48 * L := hY.trans (by omega)
  have hz : e z₀ = e₀ := h6 z₀ rfl
  obtain ⟨e₁, k1, k2, k3⟩ := exists_near H I xa xb xc E R hL (v := nb a b e₀ true)
    (fun k h => w3 true (by rw [← h]; exact dirtyP k)) w5 le_rfl Y (by omega)
  refine ⟨e, z₀, e₁, h1, h2, h3, fun z hz => h4 z fun h => hz (Subtype.ext h), h5,
    Or.inl (cyl_eq.2 (full_clean H I xa xb xc E R (h3 z₀ true) ?_).symm), k2, fun s => (k3 s).1,
    fun z s s' h => (k3 s').2 (Set.mem_iUnion.2 ⟨(z, s), h⟩)⟩
  rw [k1, hz]

end

end ReflDenseEven
