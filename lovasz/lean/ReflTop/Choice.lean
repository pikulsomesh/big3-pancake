import ReflTop.Special
import EvenLast.Twin

/-! The hexagons for all special cycles, and one more hexagon with two points of the same kind, if at most
`J` points are in a band at `P_0` and in one at `P_1`. -/

namespace ReflTop

set_option linter.unusedSectionVars false

open EvenLast (card_sm' sm_clean pick_base)
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2 exists_red
  tree_of_red
open ReflDense hiding exists_cho3 card_cm card_dirty2 card_spc exists_at exists_he exists_choice3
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
include H I xa xb xc E R

/-- **All special cycles get hexagons**, whose other points are clean and on different cycles. For
the special cycles but the long one these points are free. -/
theorem exists_choice3 [Finite G] {L J : ℕ} (hL : ColCommon a D L) (hC : {p | Cm a b c D g i p}.ncard ≤ J)
    (hm : 20 * (J + L + 2) ≤ orderOf (c * b))
    {e₀ : G} (h1 : cyl a b c g i neg e₀ = cyl a b c g i neg (g 0))
    (h2 : ∀ x ∈ hexagon a b e₀, col0 a b c g i neg x = a)
    (h3 : ∀ s, ¬ Dirty a b c D g i neg (nb a b e₀ s : G))
    (h4 : ∀ s s', Sm a b c D g i (nb a b e₀ s : G) (nb a b e₀ s' : G) → s = s') :
    ∃ e : {z // Spc a b c D g i neg z} → G, (∀ z, cyl a b c g i neg (e z) = z.1) ∧
      (∀ z, ∀ x ∈ hexagon a b (e z), col0 a b c g i neg x = a) ∧
      (∀ z s, ¬ Dirty a b c D g i neg (nb a b (e z) s : G)) ∧
      (∀ z, z.1 ≠ cyl a b c g i neg (g 0) → ∀ s, Fre a b c D g i neg (nb a b (e z) s : G)) ∧
      (∀ z z' s s', Sm a b c D g i (nb a b (e z) s : G) (nb a b (e z') s' : G) → z = z' ∧ s = s') ∧
      ∀ z, z.1 = cyl a b c g i neg (g 0) → e z = e₀ := by
  let Y₀ : Set (G ⧸ D) := ⋃ s, {q | Sm a b c D g i (nb a b e₀ s : G) q}
  have hY₀ : Y₀.ncard ≤ 4 := by
    have := ncard_iUnion_le' (n := 2)
      (s := fun s => {q | Sm a b c D g i (nb a b e₀ s : G) q}) fun s => by
      have hs : ∃ q₀, {q | Sm a b c D g i (nb a b e₀ s : G) q} ⊆ {((nb a b e₀ s : G) : G ⧸ D), q₀} := by
        by_cases h1 : ∃ q₀, Bd a b c D g i (nb a b e₀ s : G) q₀
        · obtain ⟨q₀, h1⟩ := h1
          exact ⟨q₀, fun q hq => hq.imp id fun h => clean_uniq H xb xc E R (h3 s) h1 h⟩
        · push Not at h1
          exact ⟨((nb a b e₀ s : G) : G ⧸ D), fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
      obtain ⟨q₀, hs⟩ := hs
      have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
      have h2 := Set.ncard_insert_le ((nb a b e₀ s : G) : G ⧸ D) {q₀}
      rw [Set.ncard_singleton] at h2
      omega
    rwa [Fintype.card_bool] at this
  let Z := {z // Spc a b c D g i neg z ∧ z ≠ cyl a b c g i neg (g 0)}
  have := Fintype.ofFinite Z
  have hZ : Fintype.card Z ≤ 1 + J := by
    rw [← Nat.card_eq_fintype_card]
    refine le_trans ?_ (card_spc H I xa xb xc E R hC)
    exact Nat.card_le_card_of_injective (fun z : Z => (⟨z.1, z.2.1⟩ : {z // Spc a b c D g i neg z}))
      fun z z' h => Subtype.ext (congrArg (fun w => w.1) h)
  obtain ⟨e, k1, k2⟩ := ShortChains.greedy (Z := Z) (fun e s => ((nb a b e s : G) : G ⧸ D))
    (fun z e => cyl a b c g i neg e = z.1 ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y₀)
    fun z Y hY => by
      have := Set.ncard_union_le Y₀ Y
      obtain ⟨e, f1, f2, f3⟩ := exists_he H I xa xb xc E R hL z.2.1 z.2.2 (Y₀ ∪ Y) (by omega)
      exact ⟨e, ⟨f1, f2, fun s => ⟨(f3 s).1, fun h => (f3 s).2 (Or.inl h)⟩⟩,
        fun s h => (f3 s).2 (Or.inr h)⟩
  let F : {z // Spc a b c D g i neg z} → G := fun z =>
    if h : z.1 = cyl a b c g i neg (g 0) then e₀ else e ⟨z.1, z.2, h⟩
  have F0 : ∀ z, z.1 = cyl a b c g i neg (g 0) → F z = e₀ := fun z h => by
    simp only [F]; rw [dite_eq_left h]
  have F1 : ∀ z (h : z.1 ≠ cyl a b c g i neg (g 0)), F z = e ⟨z.1, z.2, h⟩ := fun z h => by
    simp only [F]; rw [dite_eq_right h]
  refine ⟨F, fun z => ?_, fun z => ?_, fun z s => ?_, fun z hz s => ?_, fun z z' s s' h => ?_, F0⟩
  · by_cases hz : z.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz, h1, hz]
    · rw [F1 z hz]; exact (k1 _).1
  · by_cases hz : z.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz]; exact h2
    · rw [F1 z hz]; exact (k1 _).2.1
  · by_cases hz : z.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz]; exact h3 s
    · rw [F1 z hz]; exact ((k1 _).2.2 s).1.clean
  · rw [F1 z hz]; exact ((k1 _).2.2 s).1
  · by_cases hz : z.1 = cyl a b c g i neg (g 0) <;> by_cases hz' : z'.1 = cyl a b c g i neg (g 0)
    · rw [F0 z hz, F0 z' hz'] at h
      exact ⟨Subtype.ext (hz.trans hz'.symm), h4 s s' h⟩
    · rw [F0 z hz, F1 z' hz'] at h
      exact absurd (Set.mem_iUnion.2 ⟨s, h⟩) ((k1 _).2.2 s').2
    · rw [F1 z hz, F0 z' hz'] at h
      exact absurd (Set.mem_iUnion.2 ⟨s', h.symm⟩) ((k1 _).2.2 s).2
    · rw [F1 z hz, F1 z' hz'] at h
      have h5 := ((k1 ⟨z.1, z.2, hz⟩).2.2 s).1.sm h
      by_cases hzz : z = z'
      · subst hzz
        refine ⟨rfl, ?_⟩
        by_contra hs
        obtain rfl := bnot_of_ne hs
        exact nb_ne' H _ s h5.symm
      · exact absurd h5.symm (k2 _ _ s s' fun h => hzz (Subtype.ext (congrArg (fun w => w.1) h)))

/-- The hexagons for all special cycles, without the second one for the long cycle. -/
theorem exists_red [Finite G] {L J : ℕ} (hL : ColCommon a D L) (hC : {p | Cm a b c D g i p}.ncard ≤ J)
    (hm : 20 * (J + L + 2) ≤ orderOf (c * b)) :
    ∃ E₀ Rm, Red a b c D g i neg E₀ Rm ∧ (∀ x ∈ E₀, cyl a b c g i neg x ∈ Rm) ∧
      {p | Av a b c D g i neg Rm p}.ncard ≤ 6 + 5 * J := by
  obtain ⟨e₀, -, -, w1, w2, w3, w4⟩ := exists_h0 H I xa xb xc E R hL hC hm
  obtain ⟨e, e1, e2, e3, -, e5, -⟩ := exists_choice3 H I xa xb xc E R hL hC hm w1 w2 w3 w4
  have := Fintype.ofFinite {z // Spc a b c D g i neg z}
  have cS := card_spc H I xa xb xc E R hC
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
    have h3 := card_dirty H xb xc E R hC
    omega

/-- **One more hexagon**, with two points of the same kind on cycles that no hexagon of `E₀` meets;
the third point is on a cycle that stays. -/
lemma extend_twin [Fintype G] {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {M J : ℕ} (hC : {p | Cm a b c D g i p}.ncard ≤ J)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M) (hm : 40 * (M + J + 10) < orderOf (c * b)) :
    ∃ (e₁ : G) (R₁ : Set (Cyl a b c g i neg)), Red a b c D g i neg (insert e₁ E₀) R₁ ∧
      {p | Av a b c D g i neg R₁ p}.ncard ≤ M + 4 ∧ (∀ z ∈ Rm, z ∈ R₁) ∧
      ¬ Dirty a b c D g i neg (e₁ : G ⧸ D) ∧ (∀ s, ¬ Dirty a b c D g i neg (nb a b e₁ s : G)) ∧
      (∀ s, cyl a b c g i neg (nb a b e₁ s) ∈ R₁) ∧
      (∀ s, ¬ Sm a b c D g i (e₁ : G ⧸ D) (nb a b e₁ s : G)) ∧
      ¬ Sm a b c D g i (nb a b e₁ false : G) (nb a b e₁ true : G) ∧
      ((∃ q, Bd a b c D g i (nb a b e₁ false : G) q) ↔ ∃ q, Bd a b c D g i (nb a b e₁ true : G) q) ∧
      ∀ e ∈ E₀, ∀ x ∈ hexagon a b e, ∀ s, ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e₁ s : G) := by
  -- the number of hexagons
  have cE : 2 * E₀.card ≤ 1 + J + M := by
    rw [← K.card]
    have h : Rm ⊆ {z | Spc a b c D g i neg z} ∪ cy a b c D g i neg '' {p | Av a b c D g i neg Rm p} := by
      intro z hz
      by_cases h : Spc a b c D g i neg z
      · exact Or.inl h
      · obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R h
        exact Or.inr ⟨p, Or.inr (by rw [h2]; exact hz), h2⟩
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_image_le (f := cy a b c D g i neg) (Set.toFinite {p | Av a b c D g i neg Rm p})
    have h3 := card_spc H I xa xb xc E R hC
    have h4 : {z | Spc a b c D g i neg z}.ncard = Nat.card {z // Spc a b c D g i neg z} :=
      (Nat.card_coe_set_eq _).symm
    omega
  -- the points that are avoided
  let leg : Fin 3 → G → G := fun t e => if t = 0 then e else if t = 1 then e * a else e * b * a
  let Y : Set (G ⧸ D) := ⋃ t : E₀ × Fin 3, {q | ¬ Dirty a b c D g i neg q ∧
    Sm a b c D g i (leg t.2 t.1 : G) q}
  have cY : Y.ncard ≤ 6 * E₀.card := by
    have := ncard_iUnion_le' (n := 2) (s := fun t : E₀ × Fin 3 => {q | ¬ Dirty a b c D g i neg q ∧
      Sm a b c D g i (leg t.2 t.1 : G) q}) fun t => card_sm' H I xa xb xc E R _
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this
    exact this.trans (by omega)
  let X : Set (G ⧸ D) := {q | Av a b c D g i neg Rm q} ∪ Y
  have cX : X.ncard ≤ M + 6 * E₀.card :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add hM cY)
  -- a first point
  obtain ⟨j₀, -, f₀⟩ := pick2 (a := a) (D := D) H xb xc E (u := g 0)
    (N := Finset.range (orderOf (c * b))) (fun j hj => Finset.mem_range.1 hj) X
    (by rw [Finset.card_range]; omega)
  obtain ⟨v, hv⟩ : ∃ v, v = nb a b (g 0 * (c * b) ^ j₀) true := ⟨_, rfl⟩
  have vX : (v : G ⧸ D) ∉ X := by rw [hv]; exact f₀ true
  have cl : ∀ {q : G ⧸ D}, q ∉ X → ¬ Dirty a b c D g i neg q := fun h h' => h (Or.inl (Or.inl h'))
  have nP : ∀ k, (g k : G ⧸ D) ≠ v := fun k h => cl vX (by rw [← h]; exact dirtyP k)
  have hhalf := half H xa xb xc E R nP
  let X' : Set (G ⧸ D) := X ∪ {q | Sm a b c D g i (v : G ⧸ D) q}
  have cX' : X'.ncard ≤ M + 6 * E₀.card + 2 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add cX (card_sm H xb xc E R (cl vX)))
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := v)
    (N := Finset.range (orderOf (c * b)) \ Nn a b c D g i v)
    (fun j hj => Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1) X' (by
      have h1 := Finset.le_card_sdiff (Nn a b c D g i v) (Finset.range (orderOf (c * b)))
      rw [Finset.card_range] at h1
      omega)
  obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
  have ev : ((v * (c * b) ^ j : G) : G ⧸ D) = v := p_pow H _ _
  obtain ⟨e₁, c0, c1, n0, n1, hk⟩ := pick_base (a := a) (b := b) (c := c) (D := D) H
    (C := fun q => q ∉ X) (B := fun p => ∃ q, Bd a b c D g i p q)
    (N := fun p q => ¬ Sm a b c D g i p q) (fun p q h h' => h h'.symm) (e := v * (c * b) ^ j)
    (by beta_reduce; rw [ev]; exact vX) (fun s h => f s (Or.inl h))
    (fun s h => f s (Or.inr (by rw [ev] at h; exact h))) (fun h => by
      rcases h with h | h
      · exact nb_ne' H _ true h
      · exact hj2 (Finset.mem_filter.2 ⟨hj1, h⟩))
  have re : ∀ {x y : G}, ¬ Dirty a b c D g i neg (x : G ⧸ D) → ¬ Dirty a b c D g i neg (y : G ⧸ D) →
      cyl a b c g i neg x = cyl a b c g i neg y → Sm a b c D g i (x : G ⧸ D) (y : G ⧸ D) :=
    fun hx' hy h => (reach_iff H I xa xb xc E R hx' hy).1 (cyl_eq.1 h)
  have nr : ∀ x : G, (x : G ⧸ D) ∉ X → cyl a b c g i neg x ∉ Rm := fun x hx' h => hx' (Or.inl (Or.inr (by
    rw [cy_eq H I xa xb xc E R (cl hx')]; exact h)))
  let R₁ := insert (cyl a b c g i neg (nb a b e₁ false)) (insert (cyl a b c g i neg (nb a b e₁ true)) Rm)
  have hE : ∀ e ∈ E₀, ∀ x ∈ hexagon a b e, ∀ s, ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e₁ s : G) := by
    intro e he x hx' s h
    refine c1 s (Or.inr ?_)
    have key : ∀ t : Fin 3, (x : G ⧸ D) = (leg t e : G) → ((nb a b e₁ s : G) : G ⧸ D) ∈ Y := fun t ht =>
      Set.mem_iUnion.2 ⟨(⟨e, he⟩, t), cl (c1 s), by rw [← ht]; exact h⟩
    rw [mem_hexagon] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key 0 rfl
    · exact key 0 (H.pb _)
    · exact key 1 rfl
    · exact key 1 (H.pb _)
    · exact key 2 rfl
    · exact key 2 (H.pb _)
  have e1E : e₁ ∉ E₀ := fun h => hE e₁ h (nb a b e₁ false)
    (mem_hexagon.2 (by simp [nb])) false (Or.inl rfl)
  have hw : cyl a b c g i neg e₁ ∉ R₁ := by
    rintro (h | h | h)
    exacts [n0 _ (re (cl c0) (cl (c1 _)) h), n0 _ (re (cl c0) (cl (c1 _)) h), nr _ c0 h]
  refine ⟨e₁, R₁, ⟨?_, fun z hz => Or.inr (Or.inr (K.spc z hz)), ?_, ?_⟩, ?_,
    fun z hz => Or.inr (Or.inr hz), cl c0, fun s => cl (c1 s), ?_, n0, n1, hk, hE⟩
  · rw [Finset.card_insert_of_notMem e1E, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem (nr _ (c1 _)),
      K.card]
    · ring
    · rintro (h | h)
      exacts [n1 (re (cl (c1 _)) (cl (c1 _)) h), nr _ (c1 _) h]
  · intro x hx'
    rcases Finset.mem_insert.1 hx' with rfl | hx'
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨s, hs⟩ := on_nb H hk (fun h => cl c0 (by rw [← h]; exact dirtyP k))
      exact cl (c1 s) (by rw [← hs]; exact dirtyP k)
    · exact K.free x hx'
  · intro Q hQ
    have q := hQ e₁ (Finset.mem_insert_self _ _)
    rintro z (rfl | rfl | hz)
    · exact ⟨_, hw, Q.symm q.1⟩
    · exact ⟨_, hw, Q.symm q.2⟩
    · obtain ⟨w, h1, h2⟩ := K.join Q (fun e he => hQ e (Finset.mem_insert_of_mem he)) z hz
      by_cases h3 : w = cyl a b c g i neg (nb a b e₁ false)
      · subst h3; exact ⟨_, hw, Q.trans h2 (Q.symm q.1)⟩
      by_cases h4 : w = cyl a b c g i neg (nb a b e₁ true)
      · subst h4; exact ⟨_, hw, Q.trans h2 (Q.symm q.2)⟩
      refine ⟨w, ?_, h2⟩
      rintro (h | h | h)
      exacts [h3 h, h4 h, h1 h]
  · have h : {q | Av a b c D g i neg R₁ q} ⊆ {q | Av a b c D g i neg Rm q} ∪
        ({q | Sm a b c D g i (nb a b e₁ false : G) q} ∪ {q | Sm a b c D g i (nb a b e₁ true : G) q}) := by
      rintro q hq
      by_cases hd : Dirty a b c D g i neg q
      · exact Or.inl (Or.inl hd)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hq.resolve_left hd with h | h | h
      · rw [cy_eq H I xa xb xc E R hd] at h
        exact Or.inr (Or.inl (re (cl (c1 _)) hd h.symm))
      · rw [cy_eq H I xa xb xc E R hd] at h
        exact Or.inr (Or.inr (re (cl (c1 _)) hd h.symm))
      · exact Or.inl (Or.inr h)
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_union_le {q | Sm a b c D g i (nb a b e₁ false : G) q}
      {q | Sm a b c D g i (nb a b e₁ true : G) q}
    have h3 := card_sm H xb xc E R (cl (c1 false))
    have h4 := card_sm H xb xc E R (cl (c1 true))
    omega
  · rintro (_ | _)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]

end

end ReflTop
