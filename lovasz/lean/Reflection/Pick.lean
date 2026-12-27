import Reflection.One

/-! The hexagons for the lifting: as in `Choice`, with a second hexagon for the long cycle
(`ODD_OVERLAP.md`, 5.5, with a change: the first hexagon of the long cycle is switched in all lifts,
and the second one is at one of its other points). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The hexagons `e z` for the special cycles `z`, among them the long cycle `z₀`, and the hexagon
`e₁` at the point `e z₀ b a D`. -/
structure Cho2 (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (e : {z // Spc a b c D g i neg z} → G) (z₀ : {z // Spc a b c D g i neg z}) (e₁ : G) : Prop where
  val : ∀ z, cyl a b c g i neg (e z) = z.1
  free : ∀ z, ∀ x ∈ hexagon a b (e z), col0 a b c g i neg x = a
  clean : ∀ z s, ¬ Dirty a b c D g i neg (nb a b (e z) s : G)
  fre : ∀ z, z ≠ z₀ → ∀ s, Fre a b c D g i neg (nb a b (e z) s : G)
  dis : ∀ z z' s s', Sm a b c D g i (nb a b (e z) s : G) (nb a b (e z') s' : G) → z = z' ∧ s = s'
  val₁ : cyl a b c g i neg e₁ = cyl a b c g i neg (nb a b (e z₀) true)
  free₁ : ∀ x ∈ hexagon a b e₁, col0 a b c g i neg x = a
  fre₁ : ∀ s, Fre a b c D g i neg (nb a b e₁ s : G)
  dis₁ : ∀ z s s', ¬ Sm a b c D g i (nb a b (e z) s : G) (nb a b e₁ s' : G)

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

variable [Finite G]

/-- At most two points on a clean cycle. -/
lemma card_sm {p : G ⧸ D} (hp : ¬ Dirty a b c D g i neg p) : {q | Sm a b c D g i p q}.ncard ≤ 2 := by
  have hs : ∃ q₀, {q | Sm a b c D g i p q} ⊆ {p, q₀} := by
    by_cases h1 : ∃ q₀, Bd a b c D g i p q₀
    · obtain ⟨q₀, h1⟩ := h1
      exact ⟨q₀, fun q hq => hq.imp id fun h => clean_uniq H xb xc E R hp h1 h⟩
    · push Not at h1
      exact ⟨p, fun q hq => Or.inl (hq.resolve_right (h1 q))⟩
  obtain ⟨q₀, hs⟩ := hs
  have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
  have h2 := Set.ncard_insert_le p {q₀}
  rw [Set.ncard_singleton] at h2
  omega

include I xa

omit [Finite G] in
lemma spc_long : Spc a b c D g i neg (cyl a b c g i neg (g 0)) := by
  refine ⟨g 0, rfl, ?_⟩
  have hI : ¬ Inner b c g i (g 0) := by
    rintro ⟨k, l, h0, hl, h⟩
    have h1 : hx a b (g k * (c * b) ^ l) = hx a b (g 0 * (c * b) ^ 0) := by
      rw [pow_zero, mul_one]
      rcases h with h | h <;> rw [h]
      rw [hx_b H]
    have := R.turn k
    have := ex_inj2 H xb xc E R h0 hl (by omega) h1
    omega
  rw [rep_not hI]; exact dirtyP 0

theorem exists_cho2 {J : ℕ} (hJ : Common a D J) (hm : 200 * (J + 1) ≤ orderOf (c * b)) :
    ∃ e z₀ e₁, Cho2 a b c D g i neg e z₀ e₁ := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_choice2 H I xa xb xc E R hJ hm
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
  obtain ⟨e₁, k1, k2, k3⟩ := exists_at H xb xc E R hJ (v := nb a b (e z₀) true)
    (fun k h => h3 z₀ true (by rw [← h]; exact dirtyP k)) Y (by omega)
  exact ⟨e, z₀, e₁, h1, h2, h3, fun z hz => h4 z fun h => hz (Subtype.ext h), h5,
    cyl_eq.2 (full_clean H I xa xb xc E R (h3 z₀ true) k1).symm, k2, fun s => (k3 s).1,
    fun z s s' h => (k3 s').2 (Set.mem_iUnion.2 ⟨(z, s), h⟩)⟩

variable {e : {z // Spc a b c D g i neg z} → G} {z₀ : {z // Spc a b c D g i neg z}} {e₁ : G}
  (K : Cho2 a b c D g i neg e z₀ e₁)
include K

/-- The cycles of the points of the hexagons are different. -/
lemma Cho2.cy {z s z' s'} (h : cyl a b c g i neg (nb a b (e z) s) =
    cyl a b c g i neg (nb a b (e z') s')) : z = z' ∧ s = s' :=
  K.dis z z' s s' ((reach_iff H I xa xb xc E R (K.clean z s) (K.clean z' s')).1 (cyl_eq.1 h))

lemma Cho2.cy₁ {z s s'} : cyl a b c g i neg (nb a b (e z) s) ≠ cyl a b c g i neg (nb a b e₁ s') :=
  fun h => K.dis₁ z s s'
    ((reach_iff H I xa xb xc E R (K.clean z s) (K.fre₁ s').clean).1 (cyl_eq.1 h))

lemma Cho2.red {J : ℕ} (hJ : Common a D J) [Fintype {z // Spc a b c D g i neg z}] :
    ∃ Rm, Red a b c D g i neg (insert e₁ (Finset.univ.image e)) Rm ∧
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
    have h3 := K.val₁
    rw [← h, K.val] at h3
    exact nA z₀ true (h3 ▸ z.2)
  refine ⟨Rm, ⟨?_, fun z hz => Or.inr (Or.inr (Or.inl hz)), fun x hx' => ?_, fun Q hQ => ?_⟩, ?_⟩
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
    rw [K.val₁] at q1
    have q := fun z => hQ (e z) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have t1 : Q x₁ (cyl a b c g i neg (nb a b e₁ true)) := q1.2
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

end Reflection
