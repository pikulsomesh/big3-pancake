import ReflEvenCore.Ring
import ReflEven.Choice

/-! Two untouched hexagons for each cycle through a changed point, with different outer points. -/

namespace ReflEvenCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection (BK Bd Cm Cyl cyl cyl_eq t2 u1 nxt_nb Fre rep_not rep_inner)
open ReflEven (card_bad)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The points `u(cb)^j aD` with `j < M` are different, and the third points as well. -/
def Num (a b c : G) (D : Subgroup G) (M : ℕ) : Prop := ∀ (u : G) (j l : ℕ) (s : Bool), j < M → l < M →
  ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) = (nb a b (u * (c * b) ^ l) s : G) → j = l

/-- A cycle through a point that is changed. -/
def Inn (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (z : Cyl a b c g i neg) : Prop :=
  ∃ x : G, cyl a b c g i neg x = z ∧ ¬ Fre a b c D g i neg (x : G ⧸ D)

/-- An untouched hexagon at the cycle `z`; its two other points are not changed and not in `Y`. -/
def Slo (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (z : Cyl a b c g i neg) (Y : Set (G ⧸ D)) (e : G) : Prop :=
  cyl a b c g i neg e = z ∧ ¬ Fre a b c D g i neg (e : G ⧸ D) ∧
    (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
    ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Wk a b c D χ g i neg)
include H R

lemma not_fre_P (k : ZMod 2) : ¬ Fre a b c D g i neg (g k : G ⧸ D) := fun h => h.1 (Or.inl ⟨k, rfl⟩)

/-- Hexagons that miss `P_0` and `P_1` are untouched. -/
lemma untouched_of {e : G} (h : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b e)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  intro x hx0
  rw [hx_iff H] at hx0
  refine ShortChains.col_a ?_ ?_
  · rintro ⟨k, j, hj, rfl | rfl⟩
    · exact h k ⟨_, hx0, p_pow H _ _⟩
    · exact h k ⟨_, hx0, by rw [pc H, p_pow H]⟩
  · rintro ⟨u, hu, h1⟩
    have h3 : hx a b u = hx a b e := by
      rcases h1 with rfl | rfl
      · exact hx0
      · rwa [hx_b H] at hx0
    rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, j, -, -, -, -, -, x', h4, h5⟩
    · refine h k ⟨g k * (c * b) ^ (i k + 1), ?_, p_pow H _ _⟩
      rw [← h3, nxt, hx_a H, hx_b H]
    · refine h k ⟨x' * a, ?_, h5⟩
      rw [hx_a H, ← h3]
      rcases h4 with rfl | rfl
      exacts [rfl, hx_b H _]

include xb xc

lemma fre_col {x : G} (h : Fre a b c D g i neg (x : G ⧸ D)) : col0 a b c g i neg x = a := by
  refine ShortChains.col_a (fun h1 => ?_) fun h1 => ?_
  · obtain ⟨k, hk⟩ := InC.on H (cv H xb xc R) h1
    exact h.1 (Or.inl ⟨k, hk⟩)
  · obtain ⟨u, hu, h2, -⟩ := InB.pt H (cv H xb xc R) h1
    rcases cut_form H hu with ⟨k, hk, rfl⟩ | ⟨k, j, s, h0, hj, e, -⟩
    · exact h.1 (Or.inr ⟨k, hk, h2⟩)
    · exact h.2 _ ⟨k, j, s, h0, hj, h2.trans e, rfl⟩

lemma fre_circle {x : G} (h : Fre a b c D g i neg (x : G ⧸ D)) :
    OddOverlap.Circle a D (col0 a b c g i neg) x := fun d hd =>
  fre_col H xb xc R (by rwa [QuotientGroup.mk_mul_of_mem _ hd])

include I in
/-- A cycle through a point that is not changed stays there. -/
lemma fre_stay {x y : G} (h : Fre a b c D g i neg (x : G ⧸ D)) (h' : Re a b c g i neg x y) :
    (x : G ⧸ D) = y :=
  (fre_circle H xb xc R h).stay I H.b_mem H.c_mem (ShortChains.col0_valid H (cv H xb xc R)) h'

variable [Finite G]
include I xa

/-- The long cycle passes `P_0` and `P_1`. -/
lemma P_reach (k : ZMod 2) : Re a b c g i neg (g 0) (g k) := by
  rcases t2 0 k with rfl | rfl
  exacts [.refl _, to_succ H I xa xb xc R _]

/-- A cycle through a changed point is the long one, or it contains all of a changed point. -/
lemma inn_cases {z : Cyl a b c g i neg} (hz : Inn a b c D g i neg z) :
    ∃ u : G, cyl a b c g i neg u = z ∧ ¬ Fre a b c D g i neg (u : G ⧸ D) ∧
      (u = g 0 ∨ ∀ k, (u : G ⧸ D) ≠ g k) := by
  obtain ⟨x, rfl, hx1⟩ := hz
  obtain ⟨y, y1, y2, y3⟩ := rep_reach H I xa xb xc R x
  by_cases h : ∃ k, (y : G ⧸ D) = g k
  · obtain ⟨k, hk⟩ := h
    refine ⟨g 0, cyl_eq.2 ?_, not_fre_P H R 0, Or.inl rfl⟩
    exact ((P_reach H I xa xb xc R k).trans (full_P H I xa xb xc (cv H xb xc R) hk y1)).trans y3.symm
  · push Not at h
    refine ⟨y, cyl_eq.2 y3.symm, fun h1 => hx1 ?_, Or.inr h⟩
    rwa [← fre_stay H I xb xc R h1 y3.symm]

/-- There are not more such cycles than changed points. -/
lemma card_inn {J : ℕ} (hJ : ∀ k, i k ≤ J) :
    {p | ¬ Fre a b c D g i neg p}.ncard ≤ 4 + 4 * J ∧
    Nat.card {z // Inn a b c D g i neg z} ≤ 4 + 4 * J := by
  have h1 : {p | ¬ Fre a b c D g i neg p}.ncard ≤ 4 + 4 * J := by
    have h := card_bad (a := a) (b := b) (c := c) (D := D) (g := g) (neg := neg) hJ ∅
    rw [Set.ncard_empty, add_zero] at h
    refine le_trans (Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)) h
    refine Or.inl ?_
    by_contra h2
    refine hp ⟨fun h3 => h2 (Or.inl h3), ?_⟩
    rintro q ⟨k, hq⟩
    exact h2 (Or.inr (Set.mem_iUnion.2 ⟨k, q, hq⟩))
  refine ⟨h1, le_trans ?_ h1⟩
  choose u u1 u2 u3 using fun z : {z // Inn a b c D g i neg z} => inn_cases H I xa xb xc R z.2
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun z => (⟨(u z : G ⧸ D), u2 z⟩ : {p | ¬ Fre a b c D g i neg p}))
    fun z z' h => ?_
  have h := congrArg Subtype.val h
  refine Subtype.ext ?_
  rw [← u1 z, ← u1 z']
  rcases u3 z with h3 | h3
  · rcases u3 z' with h4 | h4
    · rw [h3, h4]
    · exact absurd (h.symm.trans (congrArg (fun x : G => (x : G ⧸ D)) h3)) (h4 0)
  · exact cyl_eq.2 (full_off2 H I xa xb xc R h3 h.symm)

/-- A free hexagon for each such cycle. -/
lemma exists_slo {M : ℕ} (hn : Num a b c D M) (hM : M ≤ orderOf (c * b)) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    {z : Cyl a b c g i neg} (hz : Inn a b c D g i neg z) (Y : Set (G ⧸ D))
    (hm : 2 * (4 + 4 * J + Y.ncard) + J + 2 < M) : ∃ e, Slo a b c D g i neg z Y e := by
  obtain ⟨u, hu, hu1, hu2⟩ := inn_cases H I xa xb xc R hz
  have hX := card_bad (a := a) (b := b) (c := c) (D := D) (g := g) (neg := neg) hJ Y
  set X := ({p | OnC a b c D g i neg p} ∪ ⋃ k, ReflEven.Bp a b c D g i k) ∪ Y with hXd
  obtain ⟨j, hj, f⟩ : ∃ j ∈ Finset.Ico (J + 2) M, ∀ s, ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ X := by
    by_contra hcon
    have hbad : ∀ t : Finset.Ico (J + 2) M, ∃ s, ((nb a b (u * (c * b) ^ t.1) s : G) : G ⧸ D) ∈ X := by
      rintro ⟨j, hj⟩
      by_contra ht
      push Not at ht
      exact hcon ⟨j, hj, ht⟩
    choose s hs using hbad
    have hinj : Function.Injective fun t : Finset.Ico (J + 2) M => ((⟨_, hs t⟩ : X), s t) := by
      intro t t' h
      have h2 : s t = s t' := congrArg Prod.snd h
      have h1 : ((nb a b (u * (c * b) ^ t.1) (s t) : G) : G ⧸ D) =
        (nb a b (u * (c * b) ^ t'.1) (s t') : G) := Subtype.ext_iff.1 (congrArg Prod.fst h)
      rw [← h2] at h1
      exact Subtype.ext (hn u _ _ _ (Finset.mem_Ico.1 t.2).2 (Finset.mem_Ico.1 t'.2).2 h1)
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_Ico] at h1
    omega
  have hj := Finset.mem_Ico.1 hj
  have pe : ((u * (c * b) ^ j : G) : G ⧸ D) = u := p_pow H _ _
  have hfre : ∀ s, Fre a b c D g i neg (nb a b (u * (c * b) ^ j) s : G) ∧
      ((nb a b (u * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y := fun s =>
    ⟨⟨fun h => f s (Or.inl (Or.inl h)), fun q ⟨k, hq⟩ =>
      f s (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, q, hq⟩)))⟩, fun h => f s (Or.inr h)⟩
  have noP : ∀ k, (u : G ⧸ D) ≠ g k → ¬ On a b D (g k : G ⧸ D) (hx a b (u * (c * b) ^ j)) := by
    intro k hk h
    obtain ⟨s, hs⟩ := on_nb H h (by rw [pe]; exact hk.symm)
    exact not_fre_P H R k (by rw [hs]; exact (hfre s).1)
  refine ⟨u * (c * b) ^ j, ?_, by rwa [pe], ?_, hfre⟩
  · rcases hu2 with rfl | hu2
    · rw [← hu]
      refine cyl_eq.2 (full_P H I xa xb xc (cv H xb xc R) pe ?_).symm
      rintro ⟨k, l, h0, hl, h⟩
      have h1 : hx a b (g 0 * (c * b) ^ j) = hx a b (g k * (c * b) ^ l) := by
        rcases h with h | h <;> rw [h]
        rw [hx_b H]
      have t := R.turn k
      have i0 := hJ k
      rcases t2 0 k with rfl | rfl
      · have := hx_num H xb xc (by omega) (by omega) h1; omega
      · exact noP _ (fun h2 => (u1 0).1 (R.inj _ _ h2.symm)) ⟨_, h1.symm, p_pow H _ _⟩
    · rw [← hu]
      exact cyl_eq.2 (full_off2 H I xa xb xc R hu2 pe).symm
  · rcases hu2 with rfl | hu2
    · -- the hexagon is none of the changed ones
      have key : ∀ k l, l ≤ i k + 1 → hx a b (g k * (c * b) ^ l) ≠ hx a b (g 0 * (c * b) ^ j) := by
        intro k l hl h
        have t := R.turn k
        have i0 := hJ k
        rcases t2 0 k with rfl | rfl
        · have := hx_num H xb xc (by omega) (by omega) h; omega
        · exact noP _ (fun h2 => (u1 0).1 (R.inj _ _ h2.symm)) ⟨_, h, p_pow H _ _⟩
      intro x hx0
      rw [hx_iff H] at hx0
      refine ShortChains.col_a ?_ ?_
      · rintro ⟨k, l, hl, rfl | rfl⟩
        · exact key k l (by omega) hx0
        · rw [← pow_b H, hx_b H] at hx0
          exact key k (l + 1) (by omega) hx0
      · rintro ⟨v, hv, h⟩
        have h3 : hx a b v = hx a b (g 0 * (c * b) ^ j) := by
          rcases h with rfl | rfl
          · exact hx0
          · rwa [hx_b H] at hx0
        rcases cut_form H hv with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
        · rw [nxt, hx_a H, hx_b H] at h3
          exact key k _ le_rfl h3
        · exact key k l (by omega) (h4.symm.trans h3)
    · exact untouched_of H R fun k => noP k (hu2 k)

/-- **Two hexagons for each cycle through a changed point.** All their outer points are different. -/
theorem exists_slots {M : ℕ} (hn : Num a b c D M) (hM : M ≤ orderOf (c * b)) {J : ℕ}
    (hJ : ∀ k, i k ≤ J) (hm : 100 * (J + 1) ≤ M) :
    ∃ f : {z // Inn a b c D g i neg z} × Bool → G, (∀ o, Slo a b c D g i neg o.1.1 ∅ (f o)) ∧
      ∀ o o' s s', ((nb a b (f o) s : G) : G ⧸ D) = (nb a b (f o') s' : G) → o = o' ∧ s = s' := by
  have : Fintype {z // Inn a b c D g i neg z} := Fintype.ofFinite _
  have hc : (Finset.univ : Finset ({z // Inn a b c D g i neg z} × Bool)).card ≤ 2 * (4 + 4 * J) := by
    have := (card_inn H I xa xb xc R hJ).2
    rw [Nat.card_eq_fintype_card] at this
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; omega
  have key : ∀ A : Finset ({z // Inn a b c D g i neg z} × Bool),
      ∃ f : {z // Inn a b c D g i neg z} × Bool → G, (∀ o ∈ A, Slo a b c D g i neg o.1.1 ∅ (f o)) ∧
        ∀ o ∈ A, ∀ o' ∈ A, ∀ s s',
          ((nb a b (f o) s : G) : G ⧸ D) = (nb a b (f o') s' : G) → o = o' ∧ s = s' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp⟩
    | insert o A ho ih =>
      obtain ⟨f, f1, f2⟩ := ih
      let Y : Finset (G ⧸ D) := (A ×ˢ (Finset.univ : Finset Bool)).image fun t =>
        ((nb a b (f t.1) t.2 : G) : G ⧸ D)
      have cY : Y.card ≤ 2 * (2 * (4 + 4 * J)) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
        have := (Finset.card_le_univ A).trans hc
        omega
      obtain ⟨e, e1, e2, e3, e4⟩ := exists_slo H I xa xb xc R hn hM hJ o.1.2 (Y : Set (G ⧸ D))
        (by rw [Set.ncard_coe_finset]; omega)
      have hY : ∀ o' ∈ A, ∀ s s', ((nb a b e s : G) : G ⧸ D) ≠ (nb a b (f o') s' : G) :=
        fun o' ho' s s' h => (e4 s).2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(o', s'),
          Finset.mem_product.2 ⟨ho', Finset.mem_univ _⟩, h.symm⟩))
      have g1 : Function.update f o e o = e := Function.update_self ..
      have g2 : ∀ o' ∈ A, Function.update f o e o' = f o' := fun o' ho' =>
        Function.update_of_ne (by rintro rfl; exact ho ho') ..
      refine ⟨Function.update f o e, fun o' ho' => ?_, fun o' ho' o'' ho'' s s' h => ?_⟩
      · rcases Finset.mem_insert.1 ho' with rfl | ho'
        · rw [g1]; exact ⟨e1, e2, e3, fun s => ⟨(e4 s).1, by simp⟩⟩
        · rw [g2 _ ho']; exact f1 _ ho'
      · rcases Finset.mem_insert.1 ho' with rfl | h1 <;> rcases Finset.mem_insert.1 ho'' with rfl | h2
        · rw [g1] at h
          refine ⟨rfl, ?_⟩
          cases s <;> cases s'
          exacts [rfl, absurd h (H.ne3 _), absurd h.symm (H.ne3 _), rfl]
        · rw [g1, g2 _ h2] at h; exact absurd h (hY _ h2 _ _)
        · rw [g1, g2 _ h1] at h; exact absurd h.symm (hY _ h1 _ _)
        · rw [g2 _ h1, g2 _ h2] at h; exact f2 _ h1 _ h2 _ _ h
  obtain ⟨f, f1, f2⟩ := key Finset.univ
  exact ⟨f, fun o => f1 o (Finset.mem_univ _), fun o o' => f2 o (Finset.mem_univ _) o' (Finset.mem_univ _)⟩

end

end ReflEvenCore
