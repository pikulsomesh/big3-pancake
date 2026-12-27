import OverlapOrder3.Short

/-! Seven hexagons: one hexagon, two of its neighbours, and their other neighbours. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable {T : Trio G}

/-- The two starting edges at the middle hexagon `h`. -/
noncomputable def two (T : Trio G) (h : G) (s : Bool) : G := if s then h else T.zig.τ h

/-- The four hexagons at distance 2. -/
noncomputable def four (T : Trio G) (h : G) : Finset (Zig.Hex T.zig) := by
  classical
  exact (Finset.univ : Finset (Bool × Bool)).image fun p => T.zig.hx (T.zig.α (T.st p.2 (two T h p.1)))

/-- The darts of the seven hexagons. -/
def InF (T : Trio G) (h g : G) : Prop :=
  (∃ s, T.zig.hx g = T.zig.hx (T.zig.α (two T h s))) ∨
  ∃ s w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) ∧ T.zig.hx g = T.zig.hx (T.zig.α w)

open Classical in
noncomputable def F7 (T : Trio G) (h : G) : Finset G := Finset.univ.filter (InF T h)

lemma mem_F7 {h g : G} : g ∈ F7 T h ↔ InF T h g := by simp [F7]

lemma F7_TC (h : G) : TC T.zig (F7 T h) := fun g hg => by
  rw [mem_F7] at hg ⊢; unfold InF at hg ⊢; rwa [T.zig.hex_t]

lemma hx_two (h : G) (s : Bool) : T.zig.hx (two T h s) = T.zig.hx h := by
  cases s
  · exact T.zig.hex_t h
  · rfl

lemma h_mem (h : G) : h ∈ F7 T h :=
  mem_F7.2 (Or.inr ⟨true, T.zig.α h, rfl, by rw [T.zig.aa]⟩)

lemma x_two (h : G) (s : Bool) : T.χ (two T h s) = T.χ h := x_hx (hx_two h s)

lemma x_α (g : G) : T.χ (T.zig.α g) = - T.χ g := T.x_b g

section
variable {m : ℕ} (B : Big T m) (hm : 3 ≤ m) (ht : 2 < orderOf T.t)
include B hm

/-- Different edges at a hexagon lead to different hexagons. -/
lemma nb_inj {z z' : G} (h : T.zig.hx z = T.zig.hx z') (e : T.zig.hx (T.zig.α z) = T.zig.hx (T.zig.α z')) :
    z = z' := by
  rcases st_of e with h1 | ⟨i, h1⟩
  · exact (T.zig.a_inj h1).symm
  · exfalso
    refine hx2 B hm i true z ?_
    rw [hx_st, ← h1, T.zig.aa]; exact h.symm

include ht

/-- Two hexagons with two common neighbours are equal. -/
lemma common {z z' w w' : G} (hz : T.zig.hx z = T.zig.hx z') (hw : T.zig.hx w = T.zig.hx w')
    (hzz : z ≠ z') (hne : T.zig.hx z ≠ T.zig.hx w) (e : T.zig.hx (T.zig.α z) = T.zig.hx (T.zig.α w))
    (e' : T.zig.hx (T.zig.α z') = T.zig.hx (T.zig.α w')) : False := by
  by_cases h : w = w'
  · subst h; exact hzz (nb_inj B hm hz (e.trans e'.symm))
  -- `z → α z ~ α w → w ~ w' → α w' ~ α z' → z'`
  rcases st_of e with h1 | ⟨i, h1⟩
  · exact hne (by rw [T.zig.a_inj h1])
  have h2 : T.zig.hx (T.zig.α (T.zig.α w)) = T.zig.hx w' := by rw [T.zig.aa]; exact hw
  rcases st_of h2 with h3 | ⟨j, h3⟩
  · rw [T.zig.aa] at h3; exact h h3.symm
  rcases st_of e'.symm with h4 | ⟨k, h4⟩
  · have := T.zig.a_inj h4
    rw [← this, ← hz] at hw; exact hne hw.symm
  refine hx4 B hm ht i j k true z ?_
  rw [hx_st, ← h1, ← h3, ← h4, T.zig.aa]; exact hz.symm

omit B hm ht in
lemma two_ne (h : G) : two T h true ≠ two T h false := (T.zig.gt_ne h).1.symm

omit B hm ht in
lemma st_ne (g : G) : T.st true g ≠ T.st false g := (T.zig.t1 _).symm

omit B hm ht in
lemma st_hx_ne (i : Bool) (g : G) : T.st i g ≠ T.zig.α g := by
  cases i
  · exact (T.zig.gt_ne _).2
  · exact (T.zig.gt_ne _).1

/-- The four hexagons are different. -/
lemma four_inj (h : G) {s s' i i' : Bool}
    (e : T.zig.hx (T.zig.α (T.st i (two T h s))) = T.zig.hx (T.zig.α (T.st i' (two T h s')))) :
    s = s' ∧ i = i' := by
  by_cases hs : s = s'
  · subst hs
    refine ⟨rfl, ?_⟩
    have := nb_inj B hm (by rw [hx_st, hx_st]) e
    cases i <;> cases i' <;> first | rfl | exact absurd this (st_ne _) | exact absurd this.symm (st_ne _)
  · exfalso
    have hd : two T h s ≠ two T h s' := by
      cases s <;> cases s' <;> first | exact absurd rfl hs | exact two_ne h | exact (two_ne h).symm
    -- the two middle hexagons have the common neighbours `h` and the given one
    refine common B hm ht (z := T.zig.α (two T h s)) (z' := T.st i (two T h s))
      (w := T.zig.α (two T h s')) (w' := T.st i' (two T h s')) (hx_st _ _).symm (hx_st _ _).symm
      (st_hx_ne _ _).symm (fun h' => hd (nb_inj B hm (by rw [hx_two, hx_two]) h')) ?_ e
    rw [T.zig.aa, T.zig.aa, hx_two, hx_two]

lemma card_four (h : G) : (four T h).card = 4 := by
  classical
  rw [four, Finset.card_image_of_injective, Finset.card_univ]
  · rfl
  · rintro ⟨s, i⟩ ⟨s', i'⟩ e
    obtain ⟨rfl, rfl⟩ := four_inj B hm ht h e
    rfl

omit B hm ht in
/-- A dart at a middle hexagon points to `h` or to one of the four. -/
lemma mid_cases {h w : G} {s : Bool} (hw : T.zig.hx w = T.zig.hx (T.zig.α (two T h s))) :
    w = T.zig.α (two T h s) ∨ ∃ i, w = T.st i (two T h s) := st_of hw.symm

/-- Nine edges leave the seven hexagons. -/
lemma nine (h : G) : 9 ≤ (cut T.zig Finset.univ (F7 T h)).card := by
  classical
  let f : Option (Bool × Bool × Bool) → G := fun o => match o with
    | none => T.zig.τ (T.zig.τ h)
    | some (s, i, k) => T.st k (T.st i (two T h s))
  have x1 : ∀ s, T.χ (two T h s) = T.χ h := x_two h
  have hodd : ∀ {x y : G}, T.χ x = - T.χ y → T.zig.hx x ≠ T.zig.hx y := by
    intro x y h e
    rw [x_hx e] at h
    rcases T.x1 y with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
  have hinj : Function.Injective f := by
    have hn : ∀ s i k, T.st k (T.st i (two T h s)) ≠ T.zig.τ (T.zig.τ h) := by
      intro s i k e
      refine hx2 B hm i k (two T h s) ?_
      rw [e, T.zig.hex_t, T.zig.hex_t, hx_two]
    rintro (_ | ⟨s, i, k⟩) (_ | ⟨s', i', k'⟩) e
    · rfl
    · exact absurd e.symm (hn _ _ _)
    · exact absurd e (hn _ _ _)
    · have e : T.st k (T.st i (two T h s)) = T.st k' (T.st i' (two T h s')) := e
      obtain ⟨rfl, rfl⟩ : s = s' ∧ i = i' := four_inj B hm ht h (by
        have := congrArg T.zig.hx e
        rwa [hx_st, hx_st] at this)
      cases k <;> cases k' <;> first | rfl | exact absurd e (st_ne _) | exact absurd e.symm (st_ne _)
  have hmem : ∀ o, f o ∈ cut T.zig Finset.univ (F7 T h) := by
    intro o
    -- a neighbour in the seven would be a middle hexagon
    have key : ∀ g, T.χ g = T.χ h → g ∈ F7 T h →
        (∀ s, T.zig.hx (T.zig.α g) ≠ T.zig.hx (T.zig.α (two T h s))) →
        g ∈ cut T.zig Finset.univ (F7 T h) := by
      intro g hx hg hno
      refine mem_cut.2 ⟨hg, Finset.mem_univ _, fun hc => ?_⟩
      rcases mem_F7.1 hc with ⟨s, h1⟩ | ⟨s, w, h1, h2⟩
      · exact hno s h1
      · refine hodd ?_ h2
        rw [x_α, x_α, x_hx h1, x_α, x1, hx, neg_neg]
    have hh := h_mem (T := T) h
    rcases o with _ | ⟨s, i, k⟩
    · refine key _ (by rw [x_hx (T.zig.hex_t _), x_hx (T.zig.hex_t _)]) (F7_TC h _ (F7_TC h _ hh))
        fun s e => ?_
      have := nb_inj B hm (by rw [T.zig.hex_t, T.zig.hex_t, hx_two]) e
      cases s
      · exact T.zig.t1 _ this
      · exact (T.zig.gt_ne h).2 this
    · refine key _ (by rw [x_st, x_st, neg_neg, x1]) (mem_F7.2 (Or.inr ⟨s, T.st i (two T h s),
        hx_st _ _, hx_st _ _⟩)) fun s' e => ?_
      by_cases hs : s' = s
      · subst hs
        refine hx2 B hm k true (T.st i (two T h s')) ?_
        rw [hx_st, e, hx_st]
      · refine hx4 B hm ht (!s) i k true (T.zig.α (two T h s')) ?_
        have h3 : T.st (!s) (T.zig.α (two T h s')) = two T h s := by
          cases s <;> cases s' <;> try exact absurd rfl hs
          · change T.zig.τ (T.zig.α (T.zig.α h)) = T.zig.τ h
            rw [T.zig.aa]
          · change T.zig.τ (T.zig.τ (T.zig.α (T.zig.α (T.zig.τ h)))) = h
            rw [T.zig.aa, T.zig.ttt]
        rw [h3, hx_st, e]
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Option (Bool × Bool × Bool))))
    (t := cut T.zig Finset.univ (F7 T h)) f (fun o _ => hmem o) hinj.injOn
  simpa using this

/-- One more hexagon has an edge that leaves. -/
lemma eight (h : G) {y : G} (hy : y ∉ F7 T h) {X : Finset G} (hX : ∀ g, g ∈ X ↔ T.zig.hx g = T.zig.hx y) :
    8 ≤ (cut T.zig Finset.univ (F7 T h ∪ X)).card := by
  classical
  have yF : ∀ z ∈ X, z ∉ F7 T h := by
    intro z hz hzF
    apply hy
    rw [mem_F7] at hzF ⊢
    unfold InF at hzF ⊢
    rwa [← (hX z).1 hz]
  -- the darts of `X` that point to `F`
  let P : Finset G := X.filter fun z : G => T.zig.α z ∈ F7 T h
  have hP : P.card ≤ 2 := by
    -- to each such dart belongs a middle hexagon, and different darts have different ones
    have hs : ∀ z ∈ P, ∃ s : Bool, T.zig.hx (T.zig.α z) = T.zig.hx (T.zig.α (two T h s)) ∨
        ∃ w, T.zig.hx w = T.zig.hx (T.zig.α (two T h s)) ∧ T.zig.hx (T.zig.α z) = T.zig.hx (T.zig.α w) := by
      intro z hz
      rcases mem_F7.1 (Finset.mem_filter.1 hz).2 with ⟨s, h1⟩ | ⟨s, w, h1, h2⟩
      exacts [⟨s, Or.inl h1⟩, ⟨s, Or.inr ⟨w, h1, h2⟩⟩]
    choose! s hs using hs
    have hin : ∀ z ∈ P, ∀ z' ∈ P, s z = s z' → z = z' := by
      intro z hz z' hz' e
      have hz1 := Finset.mem_filter.1 hz
      have hz1' := Finset.mem_filter.1 hz'
      have hzz : T.zig.hx z = T.zig.hx z' := ((hX z).1 hz1.1).trans ((hX z').1 hz1'.1).symm
      have a1 := hs z hz
      have a2 := hs z' hz'
      rw [← e] at a2
      have xx := x_hx hzz
      rcases a1 with a1 | ⟨w, a1, b1⟩ <;> rcases a2 with a2 | ⟨w', a2, b2⟩
      · exact nb_inj B hm hzz (a1.trans a2.symm)
      · exfalso
        have q1 := x_hx a1
        have q2 := x_hx b2
        rw [x_α, x_α] at q1 q2
        rw [x_hx a2, x_α, ← xx, neg_inj.1 q1, neg_neg] at q2
        rcases T.x1 (two T h (s z)) with h' | h' <;> rw [h'] at q2 <;> exact absurd q2 (by decide)
      · exfalso
        have q1 := x_hx a2
        have q2 := x_hx b1
        rw [x_α, x_α] at q1 q2
        rw [x_hx a1, x_α, xx, neg_inj.1 q1, neg_neg] at q2
        rcases T.x1 (two T h (s z)) with h' | h' <;> rw [h'] at q2 <;> exact absurd q2 (by decide)
      · by_contra hne
        refine common B hm ht hzz (a1.trans a2.symm) hne (fun h' => ?_) b1 b2
        exact yF z hz1.1 (mem_F7.2 (Or.inl ⟨_, h'.trans a1⟩))
    have := Finset.card_le_card_of_injOn (s := P) (t := (Finset.univ : Finset Bool)) s
      (fun _ _ => Finset.mem_univ _) (fun z hz z' hz' e => hin z hz z' hz' e)
    simpa using this
  have hXc : X.card = 3 := by
    obtain ⟨n1, n2⟩ := T.zig.gt_ne y
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, n1.symm, n2.symm, (T.zig.t1 _).symm, ?_⟩
    ext g
    rw [hX, hx_iff B hm ht, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  have h9 := nine B hm ht h
  let R := (cut T.zig Finset.univ (F7 T h)).filter fun g : G => T.zig.α g ∈ X
  have hR : R.card ≤ P.card := by
    refine Finset.card_le_card_of_injOn T.zig.α (fun g hg => ?_) (fun _ _ _ _ e => T.zig.a_inj e)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    exact Finset.mem_filter.2 ⟨h2, by rw [T.zig.aa]; exact (mem_cut.1 h1).1⟩
  have hsub : (cut T.zig Finset.univ (F7 T h) \ R) ∪ (X \ P) ⊆ cut T.zig Finset.univ (F7 T h ∪ X) := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hg
      have h3 := mem_cut.1 h1
      refine mem_cut.2 ⟨Finset.mem_union_left _ h3.1, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union, not_or]
      exact ⟨h3.2.2, fun h4 => h2 (Finset.mem_filter.2 ⟨h1, h4⟩)⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hg
      refine mem_cut.2 ⟨Finset.mem_union_right _ h1, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union, not_or]
      refine ⟨fun h4 => h2 (Finset.mem_filter.2 ⟨h1, h4⟩), fun h4 => ?_⟩
      have := x_hx (((hX _).1 h4).trans ((hX _).1 h1).symm)
      rw [x_α] at this
      rcases T.x1 g with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro g h2 h3
    exact yF g (Finset.mem_sdiff.1 h3).1 (mem_cut.1 (Finset.mem_sdiff.1 h2).1).1)] at h1
  have h2 := Finset.le_card_sdiff R (cut T.zig Finset.univ (F7 T h))
  have h3 := Finset.le_card_sdiff P X
  omega

end
end Trio
end Order3
