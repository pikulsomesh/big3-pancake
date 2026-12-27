import ReflDense.Long

/-! The hexagons for the lifting: as in `Reflection`, for few common neighbours of the points of a
hexagon. The second hexagon for the long cycle `z₀` is on that cycle or at the point `e z₀ b a D`. -/

namespace ReflDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The hexagons `e z` for the special cycles `z`, among them the long cycle `z₀`, and the hexagon
`e₁` on the cycle `z₀` or on that of the point `e z₀ b a D`. -/
structure Cho3 (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (e : {z // Spc a b c D g i neg z} → G) (z₀ : {z // Spc a b c D g i neg z}) (e₁ : G) : Prop where
  val : ∀ z, cyl a b c g i neg (e z) = z.1
  free : ∀ z, ∀ x ∈ hexagon a b (e z), col0 a b c g i neg x = a
  clean : ∀ z s, ¬ Dirty a b c D g i neg (nb a b (e z) s : G)
  fre : ∀ z, z ≠ z₀ → ∀ s, Fre a b c D g i neg (nb a b (e z) s : G)
  dis : ∀ z z' s s', Sm a b c D g i (nb a b (e z) s : G) (nb a b (e z') s' : G) → z = z' ∧ s = s'
  val₁ : cyl a b c g i neg e₁ = cyl a b c g i neg (nb a b (e z₀) true) ∨
    cyl a b c g i neg e₁ = cyl a b c g i neg (e z₀)
  free₁ : ∀ x ∈ hexagon a b e₁, col0 a b c g i neg x = a
  fre₁ : ∀ s, Fre a b c D g i neg (nb a b e₁ s : G)
  dis₁ : ∀ z s s', ¬ Sm a b c D g i (nb a b (e z) s : G) (nb a b e₁ s' : G)

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R I xa

variable [Finite G]

/-- **All special cycles get hexagons**, whose other points are clean and on different cycles. For
the special cycles but the long one these points are free. -/
theorem exists_choice3 {J : ℕ} (hJ : ColCommon a D J) (hm : 200 * (J + 1) ≤ orderOf (c * b))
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
  have hZ : Fintype.card Z ≤ 17 + 12 * J := by
    rw [← Nat.card_eq_fintype_card]
    refine le_trans ?_ (card_spc H I xa xb xc E R hJ)
    exact Nat.card_le_card_of_injective (fun z : Z => (⟨z.1, z.2.1⟩ : {z // Spc a b c D g i neg z}))
      fun z z' h => Subtype.ext (congrArg (fun w => w.1) h)
  obtain ⟨e, k1, k2⟩ := ShortChains.greedy (Z := Z) (fun e s => ((nb a b e s : G) : G ⧸ D))
    (fun z e => cyl a b c g i neg e = z.1 ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y₀)
    fun z Y hY => by
      have := Set.ncard_union_le Y₀ Y
      obtain ⟨e, f1, f2, f3⟩ := exists_he H I xa xb xc E R hJ z.2.1 z.2.2 (Y₀ ∪ Y) (by omega)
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

theorem exists_cho3 {J : ℕ} (hJ : ColCommon a D J) (hm : 200 * (J + 1) ≤ orderOf (c * b))
    (n3 : ¬ Sol (c * b) (a * r) (-(3 * n : ℤ))) :
    ∃ e z₀ e₁, Cho3 a b c D g i neg e z₀ e₁ := by
  obtain ⟨e₀, w, w1, w2, w3, w4, w5, w6, w7⟩ := exists_long H I xa xb xc E R hJ (by omega) n3
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := exists_choice3 H I xa xb xc E R hJ hm w1 w2 w3 w4
  let z₀ : {z // Spc a b c D g i neg z} := ⟨_, spc_long H I xa xb xc E R⟩
  have := Fintype.ofFinite {z // Spc a b c D g i neg z}
  have cS := card_spc H I xa xb xc E R hJ
  rw [Nat.card_eq_fintype_card] at cS
  let Y : Set (G ⧸ D) := ⋃ t : {z // Spc a b c D g i neg z} × Bool,
    {q | Sm a b c D g i (nb a b (e t.1) t.2 : G) q}
  have hY := ncard_iUnion_le' (n := 2) (s := fun t : {z // Spc a b c D g i neg z} × Bool =>
    {q | Sm a b c D g i (nb a b (e t.1) t.2 : G) q}) fun t => card_sm H xb xc E R (h3 t.1 t.2)
  rw [Fintype.card_prod, Fintype.card_bool] at hY
  have hY' : Y.ncard ≤ 68 + 48 * J := hY.trans (by omega)
  obtain ⟨e₁, k1, k2, k3⟩ := exists_col H xb xc E R hJ w5 w6 Y (by omega)
  refine ⟨e, z₀, e₁, h1, h2, h3, fun z hz => h4 z fun h => hz (Subtype.ext h), h5, ?_, k2,
    fun s => (k3 s).1, fun z s s' h => (k3 s').2 (Set.mem_iUnion.2 ⟨(z, s), h⟩)⟩
  rcases w7 with h | h
  · refine Or.inl (cyl_eq.2 (full_clean H I xa xb xc E R (h3 z₀ true) ?_).symm)
    rw [k1, h, h6 z₀ rfl]
  · exact Or.inr ((h e₁ k1).trans (h1 z₀).symm)

variable {e : {z // Spc a b c D g i neg z} → G} {z₀ : {z // Spc a b c D g i neg z}} {e₁ : G}
  (K : Cho3 a b c D g i neg e z₀ e₁)
include K

/-- The cycles of the points of the hexagons are different. -/
lemma Cho3.cy {z s z' s'} (h : cyl a b c g i neg (nb a b (e z) s) =
    cyl a b c g i neg (nb a b (e z') s')) : z = z' ∧ s = s' :=
  K.dis z z' s s' ((reach_iff H I xa xb xc E R (K.clean z s) (K.clean z' s')).1 (cyl_eq.1 h))

lemma Cho3.cy₁ {z s s'} : cyl a b c g i neg (nb a b (e z) s) ≠ cyl a b c g i neg (nb a b e₁ s') :=
  fun h => K.dis₁ z s s'
    ((reach_iff H I xa xb xc E R (K.clean z s) (K.fre₁ s').clean).1 (cyl_eq.1 h))

lemma Cho3.red {J : ℕ} (hJ : ColCommon a D J) [Fintype {z // Spc a b c D g i neg z}] :
    ∃ Rm, Red a b c D g i neg (insert e₁ (Finset.univ.image e)) Rm ∧
      (∀ x ∈ insert e₁ (Finset.univ.image e), cyl a b c g i neg x ∈ Rm) ∧
      {p | Av a b c D g i neg Rm p}.ncard ≤ 42 + 27 * J := by
  have cS := card_spc H I xa xb xc E R hJ
  rw [Nat.card_eq_fintype_card] at cS
  have einj : Function.Injective e := fun z z' h => Subtype.ext (by rw [← K.val, ← K.val, h])
  let A : Set (Cyl a b c g i neg) := {z | Spc a b c D g i neg z}
  let f : {z // Spc a b c D g i neg z} → Cyl a b c g i neg := fun z =>
    cyl a b c g i neg (nb a b (e z) false)
  let B : Set (Cyl a b c g i neg) := Set.range f
  let x₁ := cyl a b c g i neg (nb a b (e z₀) true)
  let y₁ := cyl a b c g i neg (nb a b e₁ false)
  have nA : ∀ z s, cyl a b c g i neg (nb a b (e z) s) ∉ A := fun z s =>
    not_spc H I xa xb xc E R (K.clean z s)
  have nA₁ : ∀ s, cyl a b c g i neg (nb a b e₁ s) ∉ A := fun s =>
    not_spc H I xa xb xc E R (K.fre₁ s).clean
  have hx1 : x₁ ∉ A ∪ B := by
    rintro (h | ⟨z, h⟩)
    · exact nA _ _ h
    · exact absurd (K.cy H I xa xb xc E R h).2 (by decide)
  have hy1 : y₁ ∉ insert x₁ (A ∪ B) := by
    rintro (h | h | ⟨z, h⟩)
    · exact K.cy₁ H I xa xb xc E R h.symm
    · exact nA₁ _ h
    · exact K.cy₁ H I xa xb xc E R h
  let Rm := insert y₁ (insert x₁ (A ∪ B))
  -- the last cycles of the clusters
  have w1 : cyl a b c g i neg (nb a b e₁ true) ∉ Rm := by
    rintro (h | h | h | ⟨z, h⟩)
    · have h3 := (K.fre₁ true).sm ((reach_iff H I xa xb xc E R (K.fre₁ true).clean
        (K.fre₁ false).clean).1 (cyl_eq.1 h))
      exact nb_ne' H e₁ false h3
    · exact K.cy₁ H I xa xb xc E R h.symm
    · exact nA₁ _ h
    · exact K.cy₁ H I xa xb xc E R h
  have w2 : ∀ z, z ≠ z₀ → cyl a b c g i neg (nb a b (e z) true) ∉ Rm := by
    rintro z hz (h | h | h | ⟨z', h⟩)
    · exact K.cy₁ H I xa xb xc E R h
    · exact hz (K.cy H I xa xb xc E R h).1
    · exact nA _ _ h
    · exact absurd (K.cy H I xa xb xc E R h).2 (by decide)
  have he1 : e₁ ∉ Finset.univ.image e := by
    intro h
    obtain ⟨z, -, h⟩ := Finset.mem_image.1 h
    exact K.dis₁ z true true (by rw [h]; exact Or.inl rfl)
  refine ⟨Rm, ⟨?_, fun z hz => Or.inr (Or.inr (Or.inl hz)), fun x hx' => ?_, fun Q hQ => ?_⟩, fun x hx' => ?_, ?_⟩
  · have c1 : (A ∪ B).ncard = 2 * Fintype.card {z // Spc a b c D g i neg z} := by
      rw [Set.ncard_union_eq, two_mul]
      · congr 1
        · rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq A).symm
        · rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
          exact (Nat.card_congr (Equiv.ofInjective f fun z z' h =>
            (K.cy H I xa xb xc E R h).1)).symm
      · rw [Set.disjoint_left]
        rintro _ h ⟨z, rfl⟩
        exact nA z false h
    rw [Set.ncard_insert_of_notMem hy1, Set.ncard_insert_of_notMem hx1, c1,
      Finset.card_insert_of_notMem he1, Finset.card_image_of_injective _ einj, Finset.card_univ]
    ring
  · rcases Finset.mem_insert.1 hx' with rfl | hx'
    · exact K.free₁
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx'
      exact K.free z
  · have q1 := hQ e₁ (Finset.mem_insert_self _ _)
    have q := fun z => hQ (e z) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have q0 : Q x₁ (cyl a b c g i neg e₁) := by
      rcases K.val₁ with h | h <;> rw [h]
      exact Q.symm (q z₀).2
    have t1 : Q x₁ (cyl a b c g i neg (nb a b e₁ true)) := Q.trans q0 q1.2
    have t2 : Q y₁ (cyl a b c g i neg (nb a b e₁ true)) := Q.trans (Q.symm q1.1) q1.2
    have key : ∀ z, ∃ w, w ∉ Rm ∧ Q (cyl a b c g i neg (e z)) w := fun z => by
      by_cases hz : z = z₀
      · subst hz; exact ⟨_, w1, Q.trans (q z).2 t1⟩
      · exact ⟨_, w2 z hz, (q z).2⟩
    rintro z (rfl | rfl | hz | ⟨z, rfl⟩)
    · exact ⟨_, w1, t2⟩
    · exact ⟨_, w1, t1⟩
    · obtain ⟨w, hw, h⟩ := key ⟨z, hz⟩
      rw [K.val] at h
      exact ⟨w, hw, h⟩
    · obtain ⟨w, hw, h⟩ := key z
      exact ⟨w, hw, Q.trans (Q.symm (q z).1) h⟩
  · rcases Finset.mem_insert.1 hx' with rfl | hx'
    · rcases K.val₁ with h | h
      · exact Or.inr (Or.inl h)
      · rw [h, K.val]; exact Or.inr (Or.inr (Or.inl z₀.2))
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hx'
      rw [K.val]; exact Or.inr (Or.inr (Or.inl z.2))
  · let F : {z // Spc a b c D g i neg z} ⊕ Bool → G := fun t => match t with
      | Sum.inl z => nb a b (e z) false
      | Sum.inr true => nb a b (e z₀) true
      | Sum.inr false => nb a b e₁ false
    have hF : ∀ t, ¬ Dirty a b c D g i neg (F t : G ⧸ D) := by
      rintro (z | _ | _)
      exacts [K.clean _ _, (K.fre₁ _).clean, K.clean _ _]
    have h : {p | Av a b c D g i neg Rm p} ⊆ {p | Dirty a b c D g i neg p} ∪
        ⋃ t, {p | Sm a b c D g i (F t : G) p} := by
      rintro p hp
      by_cases hd : Dirty a b c D g i neg p
      · exact Or.inl hd
      have hp := hp.resolve_left hd
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      rw [cy_eq H I xa xb xc E R hd] at hp
      have key : ∀ t, cyl a b c g i neg (F t) = cyl a b c g i neg x →
          ((x : G) : G ⧸ D) ∈ {p | Dirty a b c D g i neg p} ∪
            ⋃ t, {p | Sm a b c D g i (F t : G) p} := fun t h =>
        Or.inr (Set.mem_iUnion.2 ⟨t, (reach_iff H I xa xb xc E R (hF t) hd).1 (cyl_eq.1 h)⟩)
      rcases hp with h | h | h | ⟨z, h⟩
      · exact key (Sum.inr false) h.symm
      · exact key (Sum.inr true) h.symm
      · exact absurd h (not_spc H I xa xb xc E R hd)
      · exact key (Sum.inl z) h
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := ncard_iUnion_le' (n := 2) (s := fun t => {p | Sm a b c D g i (F t : G) p})
      fun t => card_sm H xb xc E R (hF t)
    have h3 := card_dirty2 H xb xc E R hJ
    rw [Fintype.card_sum, Fintype.card_bool] at h2
    omega

end

end ReflDense
