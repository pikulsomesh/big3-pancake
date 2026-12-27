import Dense.RingLine
import Dense.RingMerge

/-! After some joins of three cycles each, almost every point is alone in its class, and every class
contains such a point. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- The cycles of the 2-factor. -/
abbrev Cy (a b c : G) (g : ZMod 3 → G) (y : ℕ) : Type u :=
  Cyl a b c g (fun _ => y - 1) (fun _ => False)

/-- The cycle of an element. -/
noncomputable abbrev cy (a b c : G) (g : ZMod 3 → G) (y : ℕ) (x : G) : Cy a b c g y :=
  cyl a b c g (fun _ => y - 1) (fun _ => False) x

/-- The hexagon of `e` is not used by the 2-factor. -/
def fre (a b c : G) (g : ZMod 3 → G) (y : ℕ) (e : G) : Prop :=
  ∀ x ∈ hexagon a b e, col0 a b c g (fun _ => y - 1) (fun _ => False) x = a

lemma cy_iff {x x' : G} : cy a b c g y x = cy a b c g y x' ↔ Rx a b c g y x x' :=
  SimpleGraph.ConnectedComponent.eq

/-- The free numbers at the point of the ring value `k`. -/
noncomputable def Nk (a b c : G) (y k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun l => 0 < l ∧ ¬ Od a b c y l ∧ ¬ Od a b c y (k - l)

/-- The ring values. -/
noncomputable def RS (a b c : G) (y : ℕ) : Finset ℕ := (Finset.range y).filter (Rv a b c y)

lemma mem_RS {k : ℕ} : k ∈ RS a b c y ↔ Rv a b c y k := by
  rw [RS, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.o1.2.1, h⟩⟩

lemma fr_of {k l : ℕ} (h : Rv a b c y k) (hl : l ∈ Nk a b c y k) : Fr a b c y k l := by
  rw [Nk, Finset.mem_filter, Finset.mem_range] at hl
  exact ⟨h.o1, h.o2, hl.2.1, hl.1, hl.2.2.1, hl.2.2.2⟩

/-- The exceptional points: the curve, the bands and the points of the first joins. -/
noncomputable def T0 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (f : ℕ → ℕ) :
    Finset (G ⧸ D) :=
  Finset.univ.image (fun k : ZMod 3 => (g k : G ⧸ D)) ∪
    (Finset.univ : Finset (ZMod 3 × Fin y × Bool)).image
      (fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D)) ∪
    (Finset.univ : Finset (Fin y × Bool)).image
      (fun w => ((nb a b (Xl a b c g 0 w.1 (f w.1)) w.2 : G) : G ⧸ D))

lemma T0_card (f : ℕ → ℕ) : (T0 a b c D g y f).card ≤ 8 * y + 3 := by
  unfold T0
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le (Finset.univ.image (fun k : ZMod 3 => (g k : G ⧸ D)))
    ((Finset.univ : Finset (ZMod 3 × Fin y × Bool)).image
      (fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D)))
  have h2 := Finset.card_image_le (s := Finset.univ) (f := fun k : ZMod 3 => (g k : G ⧸ D))
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (ZMod 3 × Fin y × Bool)))
    (f := fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D))
  have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin y × Bool)))
    (f := fun w => ((nb a b (Xl a b c g 0 w.1 (f w.1)) w.2 : G) : G ⧸ D))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    at h2 h3 h4
  omega

lemma T0_g (f : ℕ → ℕ) (k : ZMod 3) : (g k : G ⧸ D) ∈ T0 a b c D g y f :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))

lemma T0_U (f : ℕ → ℕ) (k : ZMod 3) {j : ℕ} (hj : j < y) (s : Bool) :
    ((Uc a b c g k j s : G) : G ⧸ D) ∈ T0 a b c D g y f :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(k, ⟨j, hj⟩, s), Finset.mem_univ _, rfl⟩))

lemma T0_X (f : ℕ → ℕ) {k : ℕ} (hk : k < y) (t : Bool) :
    ((nb a b (Xl a b c g 0 k (f k)) t : G) : G ⧸ D) ∈ T0 a b c D g y f :=
  Finset.mem_union_right _ (Finset.mem_image.2 ⟨(⟨k, hk⟩, t), Finset.mem_univ _, rfl⟩)

lemma T0_ord (f : ℕ → ℕ) {p : G ⧸ D} (h : p ∉ T0 a b c D g y f) : Ord a b c D g y p :=
  ⟨fun k e => h (e ▸ T0_g f k), fun k j s _ hj e => h (e ▸ T0_U f k hj s)⟩

/-- The elements from which the second joins start. -/
noncomputable def us (a b c : G) (g : ZMod 3 → G) (y : ℕ) : Option (ZMod 3 × Fin y × Bool) → G
  | none => g 0
  | some (k, j, s) => if 0 < (j : ℕ) ∧ Fat a b c y j s then Uc a b c g k j s else g 0

lemma us_cases (i : Option (ZMod 3 × Fin y × Bool)) : us a b c g y i = g 0 ∨
    ∃ k j s, 0 < j ∧ j < y ∧ Fat a b c y j s ∧ us a b c g y i = Uc a b c g k j s := by
  rcases i with _ | ⟨k, j, s⟩
  · exact Or.inl rfl
  · by_cases h : 0 < (j : ℕ) ∧ Fat a b c y j s
    · exact Or.inr ⟨k, j, s, h.1, j.2, h.2, ite_eq_left h⟩
    · exact Or.inl (ite_eq_right h)

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (R : Rg a b c D χ g y) [Finite G]
include H xa xb xc T R

/-- A hexagon without a point of the curve is not used. -/
lemma fre_of {e : G} (h1 : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b e)) : fre a b c g y e := by
  refine untouched3 H R.B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
  · rw [h]; exact on3 H xb xc R.B k
  · rw [h]; exact onP3 H xb xc R.B k j

lemma od_facts {x : ℕ} (h : Od a b c y x) : 3 ≤ x ∧ x < y ∧ Odd x := by
  obtain ⟨h0, h1, h2⟩ := h
  have h3 : Odd x := Nat.not_even_iff_odd.1 fun h => R.hmin x h0 h1 h h2
  have h4 : x ≠ 1 := fun h => R.one (by rw [h] at h2; exact_mod_cast h2)
  obtain ⟨n, hn⟩ := h3
  exact ⟨by omega, h1, ⟨n, hn⟩⟩

lemma ring_count {k : ℕ} (hk : k ∈ RS a b c y) :
    2 * ((RS a b c y).filter fun k' => k' < k).card < (Nk a b c y k).card := by
  have hr := mem_RS.1 hk
  have h := free_count R.ev (O := Od a b c y) (fun x hx => od_facts H xa xb xc T R hx)
    (fun x x' h1 h2 h3 h4 => pair_two H R.od R.hmin h1 h2 h3 h4) hr.o1 hr.o2 hr.le
  have e : ((RS a b c y).filter fun k' => k' < k) = (Finset.range k).filter fun k' =>
      Od a b c y k' ∧ Od a b c y (y - k') ∧ y ≤ 2 * k' := by
    ext x
    rw [Finset.mem_filter, mem_RS, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.2, h.1.o1, h.1.o2, h.1.le⟩, fun h => ⟨⟨h.2.1, h.2.2.1, h.2.2.2⟩, h.1⟩⟩
  rw [e]
  exact h

/-- A cycle meets at most two of the points of the free hexagons at one ring point. -/
lemma fibre {k : ℕ} (hk : k ∈ RS a b c y) (z : Cy a b c g y) :
    ((Nk a b c y k ×ˢ (Finset.univ : Finset Bool)).filter fun w =>
      cy a b c g y (nb a b (Xl a b c g 0 k w.1) w.2) = z).card ≤ 2 := by
  have hr := mem_RS.1 hk
  set A := (Nk a b c y k ×ˢ (Finset.univ : Finset Bool)).filter fun w =>
      cy a b c g y (nb a b (Xl a b c g 0 k w.1) w.2) = z with hA
  let P : ℕ × Bool → G ⧸ D := fun w => (nb a b (Xl a b c g 0 k w.1) w.2 : G)
  have mA : ∀ w ∈ A, Fr a b c y k w.1 ∧ cy a b c g y (nb a b (Xl a b c g 0 k w.1) w.2) = z :=
    fun w hw => by
      rw [hA, Finset.mem_filter, Finset.mem_product] at hw
      exact ⟨fr_of hr hw.1.1, hw.2⟩
  rcases A.eq_empty_or_nonempty with h | ⟨w₀, h₀⟩
  · rw [h]; simp
  obtain ⟨F₀, e₀⟩ := mA w₀ h₀
  have key : ∃ p : G ⧸ D, ∀ w ∈ A, P w = P w₀ ∨ P w = p := by
    have h1 : ∀ w ∈ A, P w = P w₀ ∨ ∃ j s, 0 < j ∧ j < y ∧ P w₀ = Uc a b c g (0 + 2) j s ∧
        P w = Uc a b c g (0 + 2) j (!s) := fun w hw => by
      obtain ⟨F, e⟩ := mA w hw
      exact only_reach H xa xb xc T R (Xl_only H xa xb xc T R F₀ 0 w₀.2)
        (Xl_only H xa xb xc T R F 0 w.2) (cy_iff.1 (e₀.trans e.symm))
    by_cases h2 : ∃ j s, 0 < j ∧ j < y ∧ P w₀ = (Uc a b c g (0 + 2) j s : G)
    · obtain ⟨j, s, j0, j1, e⟩ := h2
      refine ⟨(Uc a b c g (0 + 2) j (!s) : G), fun w hw => ?_⟩
      rcases h1 w hw with h | ⟨j', s', j0', j1', e', e''⟩
      · exact Or.inl h
      · obtain ⟨rfl, rfl⟩ := Uc_same H xa xb xc T R j0 j1 j0' j1' (e.symm.trans e')
        exact Or.inr e''
    · refine ⟨P w₀, fun w hw => ?_⟩
      rcases h1 w hw with h | ⟨j', s', j0', j1', e', e''⟩
      · exact Or.inl h
      · exact absurd ⟨j', s', j0', j1', e'⟩ h2
  obtain ⟨p, hp⟩ := key
  have h3 := Finset.card_le_card_of_injOn (s := A) (t := {P w₀, p}) P
    (fun w hw => by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact hp w hw)
    (fun w hw w' hw' h => by
      obtain ⟨F, -⟩ := mA w hw
      obtain ⟨F', -⟩ := mA w' hw'
      obtain ⟨h1, h2⟩ := Xl_inj H xa xb xc T R hr.o1 F.l1 F'.l1 h
      exact Prod.ext h1 h2)
  exact h3.trans Finset.card_le_two

/-- Different hexagons at a point have different other points. -/
lemma far_inj {u : G} {l l' : ℕ} (hl : l < orderOf (c * b)) (hl' : l' < orderOf (c * b)) {t t' : Bool}
    (h : ((nb a b (u * (c * b) ^ l) t : G) : G ⧸ D) = nb a b (u * (c * b) ^ l') t') : l = l' := by
  have o : ∀ l, On a b D (u : G ⧸ D) (hx a b (u * (c * b) ^ l)) := fun l => ⟨_, rfl, p_pow H _ _⟩
  have h1 := T (by rw [← p_pow H u l]; exact nb_ne H _ t) (On.nb H _ _) (o l)
    (by rw [h]; exact On.nb H _ _) (o l')
  exact hx_num H xb xc hl hl' h1

include I

lemma us_run (i : Option (ZMod 3 × Fin y × Bool)) {l : ℕ} (h1 : y < l) (h2 : l + y < orderOf (c * b)) :
    Rx a b c g y (us a b c g y i) (us a b c g y i * (c * b) ^ l) := by
  rcases us_cases (a := a) (b := b) (c := c) (g := g) i with h | ⟨k, j, s, h0, hj, hf, h⟩ <;> rw [h]
  · exact curve_run H I xa xb xc T R h1 (by omega)
  · exact run_fat H I xa xb xc T R h0 hj hf h2

lemma us_fre (f : ℕ → ℕ) (i : Option (ZMod 3 × Fin y × Bool)) {l : ℕ} (h1 : y < l)
    (h2 : l + y < orderOf (c * b))
    (h3 : ∀ t, ((nb a b (us a b c g y i * (c * b) ^ l) t : G) : G ⧸ D) ∉ T0 a b c D g y f) :
    fre a b c g y (us a b c g y i * (c * b) ^ l) := by
  have t := R.big
  have key : ∀ k, (g k : G ⧸ D) ≠ us a b c g y i →
      ¬ On a b D (g k : G ⧸ D) (hx a b (us a b c g y i * (c * b) ^ l)) := by
    rintro k hk ⟨x, e1, e2⟩
    rcases hx_pts H e1 with e | ⟨s, e⟩
    · refine hk ?_
      rw [← e2]
      rcases e with rfl | rfl
      exacts [p_pow H _ _, by rw [H.pb, p_pow H]]
    · refine h3 s ?_
      rw [← e, e2]; exact T0_g f k
  rcases us_cases (a := a) (b := b) (c := c) (g := g) i with h | ⟨k, j, s, h0, hj, hf, h⟩
  · rw [h] at key ⊢
    have hP : ∀ k j, j ≤ y → hx a b (g 0 * (c * b) ^ l) ≠ hx a b (g k * (c * b) ^ j) := by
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
  · refine fre_of H xa xb xc T R fun k' => key k' ?_
    rw [h]
    exact (Uc_notP H xa xb xc T R s h0 hj k').symm

/-- **The first joins and the second joins.** -/
theorem exists_clean (hm : 23 * y + 10 < orderOf (c * b)) :
    ∃ (S : Finset G) (Q : Setoid (Cy a b c g y)) (Z : Finset (G ⧸ D)),
      Mg a b (cy a b c g y) (fre a b c g y) S Q ∧ Z.card ≤ 20 * y + 5 ∧
      (∀ x : G, (x : G ⧸ D) ∉ Z → Ord a b c D g y (x : G ⧸ D) ∧
        ∀ z, Q (cy a b c g y x) z → z = cy a b c g y x) ∧
      ∀ z, ∃ x : G, Ord a b c D g y (x : G ⧸ D) ∧ Q z (cy a b c g y x) := by
  have t := R.big
  obtain ⟨f, S, Q, M, f1, f2, f3⟩ := choose_rings (a := a) (b := b) (v := cy a b c g y)
    (fr := fre a b c g y) (RS := RS a b c y) (cy := fun k => cy a b c g y (Uc a b c g (0 + 1) k true))
    (N := Nk a b c y) (X := Xl a b c g 0)
    (fun k hk l hl => by
      have F := fr_of (mem_RS.1 hk) hl
      exact ⟨(cy_iff.2 (run_thin H I xa xb xc T R F.k0 F.l1)).symm, Xl_free H xa xb xc T R F 0⟩)
    (fun k hk k' hk' h => ring_reach H xa xb xc T R (mem_RS.1 hk) (mem_RS.1 hk') (cy_iff.1 h))
    (fun k hk l hl t k' hk' h => only_ring H xa xb xc T R (mem_RS.1 hk')
      (Xl_only H xa xb xc T R (fr_of (mem_RS.1 hk) hl) 0 t) (cy_iff.1 h))
    (fun k hk l hl h => Xl_two H xa xb xc T R (fr_of (mem_RS.1 hk) hl) 0 (cy_iff.1 h))
    (fun k hk z => fibre H xa xb xc T R hk z)
    (fun k hk => ring_count H xa xb xc T R hk)
  have hc := T0_card (a := a) (b := b) (c := c) (D := D) (g := g) (y := y) f
  have hι : Fintype.card (Option (ZMod 3 × Fin y × Bool)) = 6 * y + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    ring
  obtain ⟨S', Q', Z, M', r1, r2, r3, r4⟩ := choose_long (D := D)
    (ok := fun x => Ord a b c D g y (x : G ⧸ D)) (u := us a b c g y)
    (N := fun _ => Finset.Ico (y + 1) (orderOf (c * b) - y))
    (Y := fun i l => us a b c g y i * (c * b) ^ l) (T₀ := T0 a b c D g y f)
    (fun x x' h h' e => (ord_eq H xa xb xc T R h h'.1 (cy_iff.1 e)).symm)
    (fun i l hl => by
      rw [Finset.mem_Ico] at hl
      exact (cy_iff.2 (us_run H I xa xb xc T R i (by omega) (by omega))).symm)
    (fun i l hl h => by
      rw [Finset.mem_Ico] at hl
      exact us_fre H I xa xb xc T R f i (by omega) (by omega) h)
    (fun i l hl l' hl' t t' h => by
      rw [Finset.mem_Ico] at hl hl'
      exact far_inj H xa xb xc T R (by omega) (by omega) h)
    (fun i l hl => nb_ne' H _ _)
    (fun i => by rw [hι, Nat.card_Ico]; omega) M
    (fun x hx => by
      have hx1 := T0_ord f hx
      refine ⟨hx1, fun z hz => ?_⟩
      by_contra hne
      obtain ⟨k, hk, h | ⟨t, h⟩⟩ := f3 _ _ hz (Ne.symm hne)
      · refine only_ring H xa xb xc T R (q := 0) (mem_RS.1 hk) ⟨hx1.1, fun j s h0 hj =>
          ⟨hx1.2 _ j s h0 hj, hx1.2 _ j s h0 hj⟩⟩ (cy_iff.1 h)
      · have F := fr_of (mem_RS.1 hk) (f1 k hk)
        have := ord_eq H xa xb xc T R hx1 (Xl_only H xa xb xc T R F 0 t).1 (cy_iff.1 h)
        exact hx (this ▸ T0_X f (mem_RS.1 hk).o1.2.1 t))
  refine ⟨S', Q', Z, M', by omega, r3, fun z => ?_⟩
  -- the three simple cases
  have key : ∀ x : G, (∃ κ, Rv a b c y κ ∧ Rx a b c g y x (Uc a b c g (0 + 1) κ true)) ∨
      ∃ x' : G, Ord a b c D g y (x' : G ⧸ D) ∧ Q' (cy a b c g y x) (cy a b c g y x') := by
    intro x
    rcases cyc_cases H I xa xb xc T R 0 x with h | ⟨k, j, s, h0, hj, hf, h⟩ | ⟨κ, h1, h2, h3, h⟩ |
      ⟨x', h1, h⟩
    · obtain ⟨x', h1, h2⟩ := r4 none
      refine Or.inr ⟨x', h1, ?_⟩
      rw [cy_iff.2 h]; exact h2
    · obtain ⟨x', h1, h2⟩ := r4 (some (k, ⟨j, hj⟩, s))
      refine Or.inr ⟨x', h1, ?_⟩
      rw [cy_iff.2 h]
      have e : us a b c g y (some (k, ⟨j, hj⟩, s)) = Uc a b c g k j s := ite_eq_left ⟨h0, hf⟩
      rw [← e]; exact h2
    · exact Or.inl ⟨κ, ⟨h1, h2, h3⟩, h⟩
    · exact Or.inr ⟨x', h1, by rw [cy_iff.2 h]⟩
  induction z using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
  rcases key x with ⟨κ, hκ, h⟩ | h
  · have hk := mem_RS.2 hκ
    have F := fr_of hκ (f1 κ hk)
    have h1 := r1 _ _ (M.rel _ (f2 κ hk)).1
    have h2 : cy a b c g y (Xl a b c g 0 κ (f κ)) = cy a b c g y x :=
      (cy_iff.2 (h.trans (run_thin H I xa xb xc T R F.k0 F.l1))).symm
    rw [h2] at h1
    rcases key (Xl a b c g 0 κ (f κ) * a) with ⟨κ', hκ', h'⟩ | ⟨x', h3, h4⟩
    · exact absurd h' (only_ring H xa xb xc T R hκ' (Xl_only H xa xb xc T R F 0 false))
    · exact ⟨x', h3, Q'.trans h1 h4⟩
  · exact h

end

end Dense
