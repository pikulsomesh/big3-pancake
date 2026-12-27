import EvenFull.Cyc
import ReflEvenCore.Slots

/-! Two untouched hexagons for each cycle through a point of the curve or of a band, with different
outer points. -/

namespace EvenFull

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Uc Rx Ord Cy cy fre cy_iff)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G}
  {y n M : ℕ} {od : ℕ → Prop}

/-- A cycle through a point of the curve or of a band. -/
def Inn (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (z : Cy a b c g y) : Prop :=
  ∃ x : G, cy a b c g y x = z ∧ ¬ Ord a b c D g y (x : G ⧸ D)

/-- An untouched hexagon at the cycle `z`; its two other points are ordinary and not in `Y`. -/
def Slo (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (z : Cy a b c g y) (Y : Finset (G ⧸ D))
    (e : G) : Prop :=
  cy a b c g y e = z ∧ ¬ Ord a b c D g y (e : G ⧸ D) ∧
    (∀ x ∈ hexagon a b e, col0 a b c g (fun _ => y - 1) (fun _ => False) x = a) ∧
    ∀ s, Ord a b c D g y (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y

/-- The start of a long run. -/
def Sta (a b c : G) (g : ZMod 3 → G) (y : ℕ) (od : ℕ → Prop) (u : G) : Prop :=
  u = g 0 ∨ ∃ k j s, 0 < j ∧ j < y ∧ Fat od j s ∧ u = Uc a b c g k j s

/-- The points of the curve and of the bands. -/
noncomputable def T0 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) : Finset (G ⧸ D) :=
  Finset.univ.image (fun k : ZMod 3 => (g k : G ⧸ D)) ∪
    (Finset.univ : Finset (ZMod 3 × Fin y × Bool)).image
      (fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D))

lemma T0_card : (T0 a b c D g y).card ≤ 6 * y + 3 := by
  unfold T0
  refine (Finset.card_union_le _ _).trans ?_
  have h2 := Finset.card_image_le (s := Finset.univ) (f := fun k : ZMod 3 => (g k : G ⧸ D))
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (ZMod 3 × Fin y × Bool)))
    (f := fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    at h2 h3
  omega

lemma T0_g (k : ZMod 3) : (g k : G ⧸ D) ∈ T0 a b c D g y :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

lemma T0_ord {p : G ⧸ D} (h : p ∉ T0 a b c D g y) : Ord a b c D g y p :=
  ⟨fun k e => h (e ▸ T0_g k), fun k j s _ hj e => h (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(k, ⟨j, hj⟩, s), Finset.mem_univ _, e.symm⟩))⟩

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y n M od) [Finite G]
include H xa xb xc R

/-- A hexagon without a point of the curve is not used. -/
lemma fre_of {e : G} (h1 : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b e)) : fre a b c g y e := by
  refine untouched3 H R.B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
  · rw [h]; exact on3 H xb xc R.B k
  · rw [h]; exact onP3 H xb xc R.B k j

/-- Different hexagons at a point with close numbers have different other points. -/
lemma far_inj {u : G} {l l' : ℕ} (hl : l + y ≤ n) (hl' : l' + y ≤ n)
    (ml : l + n + y ≤ M) (ml' : l' + n + y ≤ M) {t t' : Bool}
    (h : ((nb a b (u * (c * b) ^ l) t : G) : G ⧸ D) = nb a b (u * (c * b) ^ l') t') : l = l' := by
  have t1' := R.y2
  cases t <;> cases t'
  · exact R.num _ _ _ _ (by omega) (by omega) h
  · have := R.flip _ _ _ (by omega) (by omega) h; omega
  · have := R.flip _ _ _ (by omega) (by omega) h.symm; omega
  · exact R.num _ _ _ _ (by omega) (by omega) h

include I

/-- A cycle through a point of the curve or of a band contains a long run. -/
lemma inn_cases {z : Cy a b c g y} (hz : Inn a b c D g y z) :
    ∃ u : G, cy a b c g y u = z ∧ Sta a b c g y od u := by
  obtain ⟨x, rfl, hx1⟩ := hz
  rcases cyc_cases H I xa xb xc R x with h | ⟨k, j, s, h0, hj, hf, h⟩ | ⟨x', h1, h⟩
  · exact ⟨_, (cy_iff.2 h).symm, Or.inl rfl⟩
  · exact ⟨_, (cy_iff.2 h).symm, Or.inr ⟨k, j, s, h0, hj, hf, rfl⟩⟩
  · refine absurd ?_ hx1
    rw [ord_eq H xa xb xc R h1 h.symm]; exact h1

omit I in
lemma sta_not {u : G} (h : Sta a b c g y od u) : ¬ Ord a b c D g y (u : G ⧸ D) := by
  rcases h with rfl | ⟨k, j, s, h0, hj, -, rfl⟩
  · exact fun h => h.1 0 rfl
  · exact fun h => h.2 k j s h0 hj rfl

/-- There are not more such cycles than cut edges and one. -/
lemma card_inn : {p | ¬ Ord a b c D g y p}.ncard ≤ 6 * y + 3 ∧
    Nat.card {z // Inn a b c D g y z} ≤ 6 * y + 1 := by
  have hc := T0_card (a := a) (b := b) (c := c) (D := D) (g := g) (y := y)
  refine ⟨le_trans ?_ hc, ?_⟩
  · rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _)
    by_contra h
    exact hp (T0_ord h)
  choose u u1 u2 using fun z : {z // Inn a b c D g y z} => inn_cases H I xa xb xc R z.2
  let F : Finset G := insert (g 0) ((Finset.univ : Finset (ZMod 3 × Fin y × Bool)).image
    fun w => Uc a b c g w.1 w.2.1 w.2.2)
  have hF : ∀ z, u z ∈ F := fun z => by
    rcases u2 z with h | ⟨k, j, s, h0, hj, -, h⟩
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, ⟨j, hj⟩, s), Finset.mem_univ _, h.symm⟩)
  have cF : F.card ≤ 6 * y + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) _)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    omega
  refine le_trans (Nat.card_le_card_of_injective (fun z => (⟨u z, hF z⟩ : F)) fun z z' h => ?_)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact cF)
  refine Subtype.ext ?_
  have h : u z = u z' := congrArg Subtype.val h
  rw [← u1 z, ← u1 z', h]

omit I in
/-- At an ordinary point no edge is changed. -/
lemma ord_circle {x : G} (h : Ord a b c D g y (x : G ⧸ D)) :
    OddOverlap.Circle a D (col0 a b c g (fun _ => y - 1) (fun _ => False)) x := by
  intro d hd
  have h' : Ord a b c D g y ((x * d : G) : G ⧸ D) := by rwa [QuotientGroup.mk_mul_of_mem _ hd]
  refine ShortChains.col_a (fun h1 => ?_) fun h1 => ?_
  · obtain ⟨k, hk⟩ := InC.on H (R.cv H) h1
    exact h'.1 k hk
  · obtain ⟨u, hu, h2, -⟩ := InB.pt H (R.cv H) h1
    obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc' H R hu
    exact h'.2 k j s h0 hj h2

lemma sta_run {u : G} (hu : Sta a b c g y od u) {l : ℕ} (h1 : y < l) (h2 : l + y ≤ n)
    (h3 : l + n + y ≤ M) : Rx a b c g y u (u * (c * b) ^ l) := by
  have := R.mo
  rcases hu with rfl | ⟨k, j, s, h0, hj, hf, rfl⟩
  · exact curve_run H I xa xb xc R h1 (by omega)
  · exact run_fat H I xa xb xc R h0 hj hf h2 h3

lemma sta_fre {u : G} (hu : Sta a b c g y od u) {l : ℕ} (h1 : y < l) (h2 : l + y < M)
    (h3 : ∀ t, ((nb a b (u * (c * b) ^ l) t : G) : G ⧸ D) ∉ T0 a b c D g y) :
    fre a b c g y (u * (c * b) ^ l) := by
  have := R.mo
  have key : ∀ k, (g k : G ⧸ D) ≠ u → ¬ On a b D (g k : G ⧸ D) (hx a b (u * (c * b) ^ l)) := by
    rintro k hk ⟨x, e1, e2⟩
    rcases hx_pts H e1 with e | ⟨s, e⟩
    · refine hk ?_
      rw [← e2]
      rcases e with rfl | rfl
      exacts [p_pow H _ _, by rw [H.pb, p_pow H]]
    · refine h3 s ?_
      rw [← e, e2]; exact T0_g k
  rcases hu with rfl | ⟨k, j, s, h0, hj, hf, rfl⟩
  · have hP : ∀ k j, j ≤ y → hx a b (g 0 * (c * b) ^ l) ≠ hx a b (g k * (c * b) ^ j) := by
      intro k j hj e
      by_cases hk : k = 0
      · subst hk
        have := hx_num H xb xc (by omega) (by omega) e
        omega
      · refine key k (fun e' => hk (R.B.inj _ _ e')) ?_
        rw [e]; exact onP3 H xb xc R.B k j
    refine untouched3 H R.B (fun k e => ?_) (fun k j _ hj e => ?_)
    · rw [hk_eq H] at e
      exact hP k _ (by have := R.y2; omega) e
    · have hj : j ≤ y - 1 := hj
      exact hP k j (by omega) e
  · exact fre_of H xa xb xc R fun k' => key k' (Uc_notP' H R s h0 hj k').symm

/-- A free hexagon for each such cycle. -/
lemma exists_slo {z : Cy a b c g y} (hz : Inn a b c D g y z) (Y : Finset (G ⧸ D))
    (hm : Y.card ≤ 24 * y + 4) : ∃ e, Slo a b c D g y z Y e := by
  obtain ⟨u, hu, hu1⟩ := inn_cases H I xa xb xc R hz
  have t1' := R.nl
  have t2' := R.nh
  have hc := T0_card (a := a) (b := b) (c := c) (D := D) (g := g) (y := y)
  set X := T0 a b c D g y ∪ Y with hXd
  have hX : X.card ≤ 30 * y + 7 := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨l, hl, f⟩ : ∃ l ∈ Finset.Ico (y + 1) (99 * y + 101),
      ∀ s, ((nb a b (u * (c * b) ^ l) s : G) : G ⧸ D) ∉ X := by
    by_contra hcon
    have hbad : ∀ t : Finset.Ico (y + 1) (99 * y + 101), ∃ s,
        ((nb a b (u * (c * b) ^ t.1) s : G) : G ⧸ D) ∈ X := by
      rintro ⟨j, hj⟩
      by_contra ht
      push Not at ht
      exact hcon ⟨j, hj, ht⟩
    choose s hs using hbad
    have hinj : Function.Injective fun t : Finset.Ico (y + 1) (99 * y + 101) => ((⟨_, hs t⟩ : X), s t) := by
      intro t t' h
      have h2 : s t = s t' := congrArg Prod.snd h
      have h1 : ((nb a b (u * (c * b) ^ t.1) (s t) : G) : G ⧸ D) =
        (nb a b (u * (c * b) ^ t'.1) (s t') : G) := Subtype.ext_iff.1 (congrArg Prod.fst h)
      rw [← h2] at h1
      have r1 := (Finset.mem_Ico.1 t.2).2
      have r2 := (Finset.mem_Ico.1 t'.2).2
      exact Subtype.ext (R.num u _ _ _ (by omega) (by omega) h1)
    have h1 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_bool, Nat.card_Ico] at h1
    omega
  have hl := Finset.mem_Ico.1 hl
  refine ⟨u * (c * b) ^ l, ?_, by rw [p_pow H]; exact sta_not H xa xb xc R hu1, ?_, fun s =>
    ⟨T0_ord fun h => f s (Finset.mem_union_left _ h), fun h => f s (Finset.mem_union_right _ h)⟩⟩
  · rw [← hu]
    exact (cy_iff.2 (sta_run H I xa xb xc R hu1 (by omega) (by omega) (by omega))).symm
  · exact sta_fre H I xa xb xc R hu1 (by omega) (by omega)
      fun t h => f t (Finset.mem_union_left _ h)

/-- **Two hexagons for each cycle through a point of the curve or of a band.** All their outer points
are different. -/
theorem exists_slots : ∃ f : {z // Inn a b c D g y z} × Bool → G, (∀ o, Slo a b c D g y o.1.1 ∅ (f o)) ∧
      ∀ o o' s s', ((nb a b (f o) s : G) : G ⧸ D) = (nb a b (f o') s' : G) → o = o' ∧ s = s' := by
  have : Fintype {z // Inn a b c D g y z} := Fintype.ofFinite _
  have hc : (Finset.univ : Finset ({z // Inn a b c D g y z} × Bool)).card ≤ 2 * (6 * y + 1) := by
    have := (card_inn H I xa xb xc R).2
    rw [Nat.card_eq_fintype_card] at this
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool]; omega
  have key : ∀ A : Finset ({z // Inn a b c D g y z} × Bool),
      ∃ f : {z // Inn a b c D g y z} × Bool → G, (∀ o ∈ A, Slo a b c D g y o.1.1 ∅ (f o)) ∧
        ∀ o ∈ A, ∀ o' ∈ A, ∀ s s',
          ((nb a b (f o) s : G) : G ⧸ D) = (nb a b (f o') s' : G) → o = o' ∧ s = s' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp⟩
    | insert o A ho ih =>
      obtain ⟨f, f1, f2⟩ := ih
      let Y : Finset (G ⧸ D) := (A ×ˢ (Finset.univ : Finset Bool)).image fun t =>
        ((nb a b (f t.1) t.2 : G) : G ⧸ D)
      have cY : Y.card ≤ 24 * y + 4 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
        have := (Finset.card_le_univ A).trans hc
        omega
      obtain ⟨e, e1, e2, e3, e4⟩ := exists_slo H I xa xb xc R o.1.2 Y cY
      have hY : ∀ o' ∈ A, ∀ s s', ((nb a b e s : G) : G ⧸ D) ≠ (nb a b (f o') s' : G) :=
        fun o' ho' s s' h => (e4 s).2 (Finset.mem_image.2 ⟨(o', s'),
          Finset.mem_product.2 ⟨ho', Finset.mem_univ _⟩, h.symm⟩)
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


end EvenFull
