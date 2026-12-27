import OverlapDense.Ears

/-! The theorems on switching a tree of hexagons (`CoreLoop.one_cycle_of_tree`,
`CoreLoop.Split.one_cycle`) with more information on the final 2-factor: it is known off the hexagons
of `S`, and all hexagons of `S` but at most one are switched. The proofs are the same. -/

namespace OverlapDense

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap

universe u

/-- `col` is one cycle, obtained from `col₀` by switching hexagons of `S`. -/
structure Done {G : Type u} [Group G] (a b c : G) (col₀ : G → G) (S : Finset G) (col : G → G) :
    Prop where
  valid : Valid a b c col
  one : ∀ x, (fac a b c col).Reachable 1 x
  off : ∀ x, (∀ e ∈ S, x ∉ hexagon a b e) → col x = col₀ x
  on : ∀ e ∈ S, (∀ x ∈ hexagon a b e, col x = b) ∨
    ∀ x ∈ hexagon a b e, (∀ e' ∈ S, e' ≠ e → x ∉ hexagon a b e') → col x = a

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

open Classical in
/-- The last switch, with the final 2-factor. -/
theorem last_switch [Finite G] {col ν : G → G} (C : Directed a b c col ν) (I : Invs a b c) (H : Hex a b D) {g : G} (hO : ∀ x ∈ PathTheorem.hexagon a b g, col x = a)
    (h0 : ν g = b) (h0' : ν (g * a) = b)
    (h1 : (fac a b c col).Reachable g (g * a)) (h2 : ¬ (fac a b c col).Reachable g (g * b * a))
    (hall : ∀ x, (fac a b c col).Reachable g x ∨ (fac a b c col).Reachable (g * b * a) x) :
    ∃ col', Valid a b c col' ∧ (∀ x, (fac a b c col').Reachable 1 x) ∧
      (∀ x ∈ hexagon a b g, col' x = b) ∧ ∀ x, x ∉ hexagon a b g → col' x = col x := by
  let O := PathTheorem.hexagon a b g
  have hOm : ∀ x, x ∈ O ↔ _ := fun x => PathTheorem.mem_hexagon (a := a) (b := b) (g := g)
  have hOb : ∀ x, x ∈ O → x * b ∈ O := by
    intro x hx
    rw [hOm] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have hOa : ∀ x, x ∈ O → x * a ∈ O := by
    intro x hx
    rw [hOm] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [H.aa, H.aba, H.bb, true_or, or_true]
  let col' : G → G := fun x => if x ∈ O then b else col x
  have hin : ∀ x ∈ O, col' x = b := fun x hx => by simp [col', hx]
  have hout : ∀ x, x ∉ O → col' x = col x := fun x hx => by simp [col', hx]
  have hv : Valid a b c col' := by
    intro x
    by_cases hx : x ∈ O
    · rw [hin x hx]
      exact ⟨by simp, hin _ (hOb x hx)⟩
    · rw [hout x hx]
      refine ⟨(C.valid x).1, ?_⟩
      by_cases hx' : x * col x ∈ O
      · exfalso
        have h3 := (C.valid x).2
        rw [hO _ hx'] at h3
        apply hx
        have := hOa _ hx'
        rwa [← h3, H.aa] at this
      · rw [hout _ hx', (C.valid x).2]
  have ra : ∀ x ∈ O, (fac a b c col').Reachable x (x * a) := fun x hx =>
    (I.adj hv (by simp) x (by rw [hin x hx]; exact I.ab)).reachable
  have e1 : (fac a b c col').Reachable (g * b) (g * a) :=
    C.reach_opposite I H h0 h0' h1 h2 hv hout hin
  -- the same for `ga` in place of `g`
  have hsub : ∀ x, x ∈ PathTheorem.hexagon a b (g * a) ↔ x ∈ O := by
    intro x
    rw [hOm, PathTheorem.mem_hexagon]
    simp only [H.aa, H.aba, H.bb]
    tauto
  have hgab : (fac a b c col).Reachable (g * b * a) (g * a * b * a) := by
    rw [H.aba]
    exact (I.adj C.valid (by simp) _ (by
      rw [hO _ ((hOm _).2 (by simp))]; exact I.ab.symm)).reachable
  have e2 : (fac a b c col').Reachable (g * a * b) g := by
    have := C.reach_opposite I H (g := g * a) h0' (by rw [H.aa, h0])
      (by rw [H.aa]; exact h1.symm)
      (fun h => h2 ((h1.trans h).trans hgab.symm)) hv
      (fun x hx => hout x fun h => hx ((hsub x).2 h))
      (fun x hx => hin x ((hsub x).1 hx))
    rwa [H.aa] at this
  have e3 := ra g ((hOm _).2 (by simp))
  have e4 := ra (g * b) ((hOm _).2 (by simp))
  have e5 := ra (g * a * b) ((hOm _).2 (by simp))
  rw [H.aba] at e5
  have hOr : ∀ x ∈ O, (fac a b c col').Reachable g x := by
    intro x hx
    rcases (hOm x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl _
    · exact e3.trans e1.symm
    · exact e3
    · exact e2.symm
    · exact (e3.trans e1.symm).trans e4
    · exact e2.symm.trans e5
  have hstep : ∀ x y, (fac a b c col).Reachable x y → (fac a b c col').Reachable x y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons x z y hadj _ ih =>
      refine .trans ?_ ih
      obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
      by_cases h4 : s = col' x
      · by_cases hx : x ∈ O
        · rw [hin x hx] at h4
          rw [h4]
          exact (hOr x hx).symm.trans (hOr _ (hOb x hx))
        · rw [hout x hx] at h4; exact absurd h4 h3
      · exact (I.adj hv hs x h4).reachable
  have hg : ∀ x, (fac a b c col').Reachable g x := by
    intro x
    rcases hall x with h | h
    · exact hstep _ _ h
    · exact (hOr _ ((hOm _).2 (by simp))).trans (hstep _ _ h)
  exact ⟨col', hv, fun x => (hg 1).symm.trans (hg x), hin, hout⟩

open Classical in
/-- `CoreLoop.one_cycle_of_tree`; here all hexagons are switched. -/
theorem done_of_tree {V : Type*} {v : G → V} {S : Finset G} [Fintype G] [Fintype V] (H : Hex a b D) (I : Invs a b c)
    {col₀ : G → G} (h0 : Valid a b c col₀) (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ (fac a b c col₀).Reachable x y)
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col, Done a b c col₀ S col := by
  have hne : Nonempty V := ⟨v 1⟩
  have key : ∀ T : Finset G, T ⊆ S → ∃ col, Sw a b c col₀ T col ∧
      (∀ e ∈ T, ∀ x ∈ hexagon a b e, col x = b) ∧
      ∀ x, (∀ e ∈ T, x ∉ hexagon a b e) → col x = col₀ x := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col₀, ⟨h0, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩, by simp,
      fun _ _ => rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col, h', hb', ho'⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have heS := hT (Finset.mem_insert_self _ _)
      obtain ⟨f, hf⟩ := h.free hS (fun e' => if e' = e then 1 else 0)
        (fun e' => if e' = e then 2 else 0)
      have h3 := hf e heS
      simp only [ite_true] at h3
      have hfT : ∀ e' ∈ T, f (v e') = f (v (e' * a)) ∧ f (v e') = f (v (e' * b * a)) := by
        intro e' he'
        have h4 := hf e' (hT (Finset.mem_insert_of_mem he'))
        have hne : e' ≠ e := fun h => he (h ▸ he')
        simp only [hne, ite_false] at h4
        exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩
      obtain ⟨col', h4, hb'', ho''⟩ := h'.insert_col H I h0 e (hfree e heS) (fun x => f (v x))
        ⟨fun x y hxy => congrArg f ((hv x y).2 hxy), hfT⟩
        (by intro h; linarith [h3.1, h3.2]) (by intro h; linarith [h3.1, h3.2])
        (by intro h; linarith [h3.1, h3.2])
      refine ⟨col', h4, fun e' he' x hx => ?_, fun x hx => ?_⟩
      · by_cases hx' : x ∈ hexagon a b e
        · exact hb'' x hx'
        · rcases Finset.mem_insert.1 he' with rfl | he'
          · exact absurd hx hx'
          · rw [ho'' x hx']; exact hb' e' he' x hx
      · rw [ho'' x (hx e (Finset.mem_insert_self _ _))]
        exact ho' x fun e' he' => hx e' (Finset.mem_insert_of_mem he')
  obtain ⟨col, hG, hin, hout⟩ := key S subset_rfl
  obtain ⟨Q, hQ⟩ := exists_relV hsurj fun x y hxy => hG.keep x y ((hv x y).1 hxy)
  exact ⟨col, hG.valid, fun x => (hQ _ _).1 (h Q (fun e he =>
    ⟨(hQ _ _).2 (hG.rT e he).1, (hQ _ _).2 (hG.rT e he).2⟩) _ _), hout,
    fun e he => Or.inl (hin e he)⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- `CoreLoop.Split.one_cycle`; here all hexagons but at most one are switched. -/
theorem done_of_split {V : Type*} {v : G → V} {S : Finset G} {col₀ : G → G} {z₁ z₂ : V}
    {l : G → Prop} (P : Split a b c col₀ v z₁ z₂ l S) (I : Invs a b c) (h0 : Valid a b c col₀)
    [Fintype G] [Fintype V] (H : Hex a b D) (hsurj : Function.Surjective v)
    (hz : z₁ ≠ z₂) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col', Done a b c col₀ S col' := by
  obtain ⟨e, he, θ, hθ, h01, h1, h2⟩ := h.exists_separating hz hS
  obtain ⟨col₁, hG₁, hin, hout⟩ := P.switch I h0 H h hS hθ h1 h2
  obtain ⟨Q, hQ⟩ := exists_relV hsurj fun x y hxy => hG₁.keep x y (P.same x y hxy)
  have vb : ∀ x ∈ hexagon a b e, v (x * b) = v x := fun x hx => P.vb I h0 he hx
  have hQT : ∀ e' ∈ S.erase e, Q (v e') (v (e' * a)) ∧ Q (v e') (v (e' * b * a)) :=
    fun e' he' => ⟨(hQ _ _).2 (hG₁.rT e' he').1, (hQ _ _).2 (hG₁.rT e' he').2⟩
  have hexb : ∀ x ∈ hexagon a b e, x * b ∈ hexagon a b e := fun x hx => by
    rw [mem_hexagon] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  -- a function that is constant on the triple of `e` too is constant
  have hconst : ∀ F : V → ℚ, Flat a b v (S.erase e) F → ∀ g ∈ hexagon a b e,
      F (v g) = F (v (g * a)) → F (v g) = F (v (g * b * a)) → ∀ x y, F x = F y := by
    intro F hF g hg h3 h4
    refine h.const fun e' he' => ?_
    by_cases hee : e' = e
    · subst hee
      have c1 := vb g hg
      have c2 := vb _ (hexagon_a H hg)
      have c3 := vb _ (hexagon_a H (hexb _ hg))
      have hall : ∀ y ∈ hexagon a b g, F (v y) = F (v g) := by
        intro y hy
        rw [mem_hexagon] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [c1, c2, c3, h3.symm, h4.symm]
      have h5 := hexagon_symm' H hg
      have h8 : e' * b * a ∈ hexagon a b g := hexagon_a H (hexagon_eq H h5
        (mem_hexagon.2 (by simp)))
      exact ⟨(hall _ h5).trans (hall _ (hexagon_a H h5)).symm, (hall _ h5).trans (hall _ h8).symm⟩
    · exact hF e' (Finset.mem_erase.2 ⟨hee, he'⟩)
  have hflat : ∀ F : V → ℚ, (∀ x y, Q x y → F x = F y) → Flat a b v (S.erase e) F :=
    fun F hF => fun e' he' => ⟨hF _ _ (hQT e' he').1, hF _ _ (hQT e' he').2⟩
  have hQz : Q z₁ z₂ := by
    obtain ⟨x, y, rfl, rfl, hxy⟩ := P.split
    exact (hQ _ _).2 (hG₁.keep _ _ hxy)
  -- `θ` cannot be corrected by such a function
  have hθne : ∀ F : V → ℚ, (∀ x y, Q x y → F x = F y) → ∀ g ∈ hexagon a b e,
      ¬ (θ (v g) = F (v g) ∧ θ (v (g * a)) = F (v (g * a)) ∧
        θ (v (g * b * a)) = F (v (g * b * a))) := by
    rintro F hF g hg ⟨h3, h4, h5⟩
    have h6 := hflat F hF
    have h7 := hconst (fun p => θ p - F p) (fun e' he' =>
        ⟨congrArg₂ (· - ·) (hθ e' he').1 (h6 e' he').1,
          congrArg₂ (· - ·) (hθ e' he').2 (h6 e' he').2⟩) g hg (by simp [h3, h4]) (by simp [h3, h5]) z₁ z₂
    have h8 := hF _ _ hQz
    simp only [h1, h2, h8] at h7
    linarith
  let cl : V → V → ℚ := fun p x => if Q p x then 1 else 0
  have hcl : ∀ p x y, Q x y → cl p x = cl p y := by
    intro p x y hxy
    have : Q p x ↔ Q p y := ⟨fun h => Q.trans h hxy, fun h => Q.trans h (Q.symm hxy)⟩
    simp only [cl, this]
  have hself : ∀ p, cl p p = 1 := fun p => by simp only [cl, Q.refl p, ite_true]
  by_cases hall : Q (v e) (v (e * a)) ∧ Q (v e) (v (e * b * a))
  · refine ⟨col₁, hG₁.valid, fun x => (hQ _ _).1 (h Q (fun e' he' => ?_) _ _),
      fun x hx => hout x fun e' he' => hx e' (Finset.mem_of_mem_erase he'), fun e' he' => ?_⟩
    by_cases hee : e' = e
    · rw [hee]; exact hall
    · exact hQT e' (Finset.mem_erase.2 ⟨hee, he'⟩)
    by_cases hee : e' = e
    · subst hee
      refine Or.inr fun x hx h3 => ?_
      rw [hout x fun e₁ h4 => h3 e₁ (Finset.mem_of_mem_erase h4) (Finset.ne_of_mem_erase h4)]
      exact P.free e' he x hx
    · exact Or.inl (hin e' (Finset.mem_erase.2 ⟨hee, he'⟩))
  have m0 := mem_hexagon_self (a := a) (b := b) e
  have ma := hexagon_a H m0
  have mb := hexb _ m0
  -- two of the three vertices are on one cycle
  obtain ⟨g, hge, hg1, hg2⟩ : ∃ g ∈ hexagon a b e, Q (v g) (v (g * a)) ∧
      ¬ Q (v g) (v (g * b * a)) := by
    by_cases h3 : Q (v e) (v (e * a))
    · exact ⟨e, m0, h3, fun h4 => hall ⟨h3, h4⟩⟩
    by_cases h4 : Q (v e) (v (e * b * a))
    · refine ⟨e * b, mb, by rwa [vb _ m0], fun h5 => h3 ?_⟩
      rwa [vb _ m0, H.bb] at h5
    by_cases h5 : Q (v (e * a)) (v (e * b * a))
    · refine ⟨e * a * b, hexb _ ma, ?_, fun h6 => h3 ?_⟩
      · rwa [vb _ ma, H.aba, vb _ (hexagon_a H mb)]
      · rw [vb _ ma, H.bb, H.aa] at h6
        exact Q.symm h6
    exfalso
    refine hθne (fun p => θ (v e) * cl (v e) p + θ (v (e * a)) * cl (v (e * a)) p +
      θ (v (e * b * a)) * cl (v (e * b * a)) p) (fun x y hxy => by
        simp only [hcl _ x y hxy]) e m0 ⟨?_, ?_, ?_⟩
    all_goals
      have h3' : ¬ Q (v (e * a)) (v e) := fun h => h3 (Q.symm h)
      have h4' : ¬ Q (v (e * b * a)) (v e) := fun h => h4 (Q.symm h)
      have h5' : ¬ Q (v (e * b * a)) (v (e * a)) := fun h => h5 (Q.symm h)
      simp only [hself]
      simp only [cl, h3, h4, h5, h3', h4', h5', ite_false]
      ring
  have hθg : θ (v g) ≠ θ (v (g * a)) := by
    intro h3
    refine hθne (fun p => θ (v g) * cl (v g) p + θ (v (g * b * a)) * cl (v (g * b * a)) p)
      (fun x y hxy => by simp only [hcl _ x y hxy]) g hge ⟨?_, ?_, ?_⟩
    · have h4 : ¬ Q (v (g * b * a)) (v g) := fun h => hg2 (Q.symm h)
      rw [hself]
      simp only [cl, h4, ite_false]
      ring
    · have h4 : ¬ Q (v (g * b * a)) (v (g * a)) := fun h => hg2 (Q.symm (Q.trans h (Q.symm hg1)))
      simp [cl, h4, hg1, h3]
    · simp [cl, hg2]
  have htwo : ∀ x : G, Q (v g) (v x) ∨ Q (v (g * b * a)) (v x) := by
    intro x
    have h3 := hconst (fun p => if Q (v g) p ∨ Q (v (g * b * a)) p then 1 else 0)
      (hflat _ fun x y hxy => by
        have h4 : ∀ p, Q p x ↔ Q p y := fun p =>
          ⟨fun h => Q.trans h hxy, fun h => Q.trans h (Q.symm hxy)⟩
        simp only [h4]) g hge (by simp [hg1]) (by simp) (v g) (v x)
    by_contra h4
    simp [h4] at h3
  -- the hexagon of `e` is untouched
  have hθhex : ∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', θ (v x) = θ (v e') :=
    fun e' he' x hx => P.hex_const I h0 (Finset.mem_of_mem_erase he') hx (hθ e' he').1
      (hθ e' he').2
  have hOe : ∀ x ∈ hexagon a b g, col₁ x = a := by
    intro x hx
    have hx' := hexagon_eq H hge hx
    rw [hout x ?_]
    · exact P.free e he x hx'
    · intro e' he' hxe
      have hge' : g ∈ hexagon a b e' := hexagon_eq H hxe (hexagon_symm' H hx)
      have h3 := hθhex e' he' g hge'
      have h4 := hθhex e' he' (g * a) (hexagon_a H hge')
      exact hθg (h3.trans h4.symm)
  -- the direction of the cycles
  obtain ⟨ψ, ψb, ψc, ψa, ψθ⟩ := P.exists_sign I h0 h1 h2
  have haa : ∀ x : G, x * a * a = x := H.aa
  have hcolne : ∀ x s, (s = b ∨ s = c) → col₁ x ≠ s → (ψ (x * s) ↔ ψ x) := by
    intro x s hs hx
    by_cases h3 : ∃ e' ∈ S.erase e, x ∈ hexagon a b e'
    · obtain ⟨e', he', h4⟩ := h3
      have h5 := P.free e' (Finset.mem_of_mem_erase he') x h4
      rcases hs with rfl | rfl
      · exact ψb x (by rw [h5]; exact I.ab)
      · exact ψc x (by rw [h5]; exact I.ac)
    · push Not at h3
      rw [hout x h3] at hx
      rcases hs with rfl | rfl
      exacts [ψb x hx, ψc x hx]
  have hstep : ∀ x, col₁ x ≠ a → (((χ x = 1 ↔ ψ x) ↔ col₁ x = b) ↔
      ¬ ((χ (x * a) = 1 ↔ ψ (x * a)) ↔ col₁ (x * a) = b)) := by
    intro x hx
    rw [sign_flip xa]
    by_cases h3 : ∃ e' ∈ S.erase e, x ∈ hexagon a b e'
    · obtain ⟨e', he', h4⟩ := h3
      have h5 := hexagon_a H h4
      have h6 := Finset.mem_of_mem_erase he'
      rw [hin e' he' x h4, hin e' he' _ h5, ψθ e' h6 x h4, ψθ e' h6 _ h5, hθhex e' he' x h4,
        hθhex e' he' _ h5]
      tauto
    · push Not at h3
      have h4 : ∀ e' ∈ S.erase e, x * a ∉ hexagon a b e' := fun e' he' h5 =>
        h3 e' he' (by have := hexagon_a H h5; rwa [haa] at this)
      rw [hout x h3] at hx ⊢
      rw [hout _ h4]
      exact step_iff (ψa x hx)
  have fin : ∀ up : G → Prop, (∀ x, col₁ x ≠ b → (up (x * b) ↔ ¬ up x)) →
      (∀ x, col₁ x ≠ c → (up (x * c) ↔ ¬ up x)) →
      (∀ x, col₁ x ≠ a → ((up x ↔ col₁ x = b) ↔ ¬ (up (x * a) ↔ col₁ (x * a) = b))) →
      up g → up (g * a) → ∃ col', Done a b c col₀ S col' := by
    intro up u1 u2 u3 u4 u5
    have h3 := hOe g (mem_hexagon_self g)
    have h4 := hOe (g * a) (hexagon_a H (mem_hexagon_self g))
    obtain ⟨col', r1, r2, r3, r4⟩ := last_switch (directed_of_up' I hG₁.valid up u1 u2 u3) I H hOe
      (by simp only [h3, u4, ite_true, I.ab.symm, ite_false])
      (by simp only [h4, u5, ite_true, I.ab.symm, ite_false]) ((hQ _ _).1 hg1) (fun h => hg2 ((hQ _ _).2 h))
      fun x => (htwo x).imp (hQ _ _).1 (hQ _ _).1
    · refine ⟨col', r1, r2, fun x hx => ?_, fun e' he' => Or.inl fun x hx => ?_⟩
      · rw [r4 x fun h => hx e he (hexagon_eq H hge h)]
        exact hout x fun e' he' => hx e' (Finset.mem_of_mem_erase he')
      · by_cases h3 : x ∈ hexagon a b g
        · exact r3 x h3
        · rw [r4 x h3]
          have hee : e' ≠ e := by
            rintro rfl
            exact h3 (hexagon_eq H (hexagon_symm' H hge) hx)
          exact hin e' (Finset.mem_erase.2 ⟨hee, he'⟩) x hx
  have hflip : (χ g = 1 ↔ ψ g) ↔ (χ (g * a) = 1 ↔ ψ (g * a)) := by
    rw [sign_flip xa, ψθ e he g hge, ψθ e he _ (hexagon_a H hge)]
    rcases h01 (v g) with h3 | h3 <;> rcases h01 (v (g * a)) with h4 | h4 <;>
      first
        | exact absurd (h3.trans h4.symm) hθg
        | (rw [h3, h4]; norm_num)
  by_cases hup : χ g = 1 ↔ ψ g
  · refine fin (fun x => χ x = 1 ↔ ψ x) (fun x hx => ?_) (fun x hx => ?_) hstep hup (hflip.1 hup)
    · rw [sign_flip xb, hcolne x b (Or.inl rfl) hx]; exact flip_one
    · rw [sign_flip xc, hcolne x c (Or.inr rfl) hx]; exact flip_one
  · refine fin (fun x => ¬ (χ x = 1 ↔ ψ x)) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) hup (fun h => hup (hflip.2 h))
    · rw [sign_flip xb, hcolne x b (Or.inl rfl) hx]; exact not_congr flip_one
    · rw [sign_flip xc, hcolne x c (Or.inr rfl) hx]; exact not_congr flip_one
    · exact flip_props (hstep x hx)

/-- One hexagon of the tree, both of whose other points are untouched circles that no other hexagon of
`S` meets, is an ear. -/
theorem Done.ear {col₀ col : G → G} {S : Finset G} (R : Done a b c col₀ S col) (H : Pts a b c D)
    (I : Invs a b c) {e : G} (he : e ∈ S) (h1 : Circle a D col₀ (e * a))
    (h2 : Circle a D col₀ (e * b * a))
    (hS : ∀ e' ∈ S, e' ≠ e → ∀ x ∈ hexagon a b e', ((e * a : G) : G ⧸ D) ≠ x ∧
      ((e * b * a : G) : G ⧸ D) ≠ x) : Ear a b c D col e := by
  have s₁ : ∀ d ∈ D, e * a * d ∉ hexagon a b e → col (e * a * d) = a := fun d hd h => by
    rw [R.off _ fun e' he' h3 => ?_]
    · exact h1 d hd
    · by_cases hee : e' = e
      · exact h (hee ▸ h3)
      · exact (hS e' he' hee _ h3).1 (QuotientGroup.eq.2 (by simpa [mul_assoc] using hd))
  refine ⟨R.valid, R.one, ?_, s₁, fun d hd h => ?_⟩
  · rcases R.on e he with h3 | h3
    · exact h3
    · exfalso
      have h4 : ∀ x ∈ hexagon a b e, col x = a := fun x hx => h3 x hx fun e' he' hee hx' =>
        (hS e' he' hee _ (hexagon_eq H.toHex hx' (hexagon_symm' H.toHex hx |> fun h =>
          hexagon_a H.toHex h))).1 rfl
      have h5 : Circle a D col (e * a) := fun d hd => by
        by_cases h : e * a * d ∈ hexagon a b e
        exacts [h4 _ h, s₁ d hd h]
      exact H.ne1 e (h5.stay I H.b_mem H.c_mem R.valid ((R.one _).symm.trans (R.one e))).symm
  · rw [R.off _ fun e' he' h3 => ?_]
    · exact h2 d hd
    · by_cases hee : e' = e
      · exact h (hee ▸ h3)
      · exact (hS e' he' hee _ h3).2 (QuotientGroup.eq.2 (by simpa [mul_assoc] using hd))

/-- One hexagon of the tree whose other two points lie on bands, and no other hexagon of `S` meets one
of the four points of these bands: twin ears. -/
theorem Done.ears_band {col₀ col : G → G} {S : Finset G} (R : Done a b c col₀ S col) (H : Pts a b c D)
    (I : Invs a b c) (hf : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a) {e y₁ y₂ : G} (he : e ∈ S)
    (B1 : Band a b c D col₀ y₁) (B2 : Band a b c D col₀ y₂)
    (e1 : ((y₁ * a : G) : G ⧸ D) = (e * a : G)) (e2 : ((y₂ * a : G) : G ⧸ D) = (e * b * a : G))
    (d1 : ((y₁ * b * a : G) : G ⧸ D) ≠ e) (d2 : ((y₁ * b * a : G) : G ⧸ D) ≠ (e * b * a : G))
    (d3 : ((y₂ * b * a : G) : G ⧸ D) ≠ e) (d4 : ((y₂ * b * a : G) : G ⧸ D) ≠ (e * a : G))
    (hS : ∀ e' ∈ S, e' ≠ e → ∀ x ∈ hexagon a b e', (x : G ⧸ D) ≠ (e * a : G) ∧
      (x : G ⧸ D) ≠ (e * b * a : G) ∧ (x : G ⧸ D) ≠ (y₁ * b * a : G) ∧
      (x : G ⧸ D) ≠ (y₂ * b * a : G)) : Ears a b c D col e := by
  have hpt : ∀ (y w : G), w ∈ D → ((y * w : G) : G ⧸ D) = y := fun y w hw =>
    QuotientGroup.mk_mul_of_mem _ hw
  -- nothing is changed off the hexagon of `e`
  have same : ∀ x : G, (∀ e' ∈ S, e' ≠ e → x ∉ hexagon a b e') → undo a b col e x = col₀ x := by
    intro x hx
    by_cases h : x ∈ hexagon a b e
    · rw [undo_in h, hf e he x h]
    · rw [undo_out h]
      refine R.off x fun e' he' => ?_
      by_cases hee : e' = e
      exacts [hee ▸ h, hx e' he' hee]
  have sy : ∀ x : G, col₀ x = c → undo a b col e x = c := fun x hx => by
    rw [same x fun e' he' _ h => I.ac (by rw [← hf e' he' x h, hx]), hx]
  have band : ∀ y, Band a b c D col₀ y →
      (∀ e' ∈ S, e' ≠ e → ∀ x ∈ hexagon a b e', (x : G ⧸ D) ≠ (y * a : G) ∧
        (x : G ⧸ D) ≠ (y * b * a : G)) → Band a b c D (undo a b col e) y := by
    intro y B hy
    refine ⟨sy _ B.y₁, sy _ B.y₂, fun w hw => ?_, fun w hw => ?_⟩
    · rw [same _ fun e' he' hee h => (hy e' he' hee _ h).1 (hpt _ _ hw)]; exact B.p₁ w hw
    · rw [same _ fun e' he' hee h => (hy e' he' hee _ h).2 (hpt _ _ hw)]; exact B.p₂ w hw
  have b1 := band y₁ B1 fun e' he' hee x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hS e' he' hee x hx
    exact ⟨by rw [e1]; exact h1, h3⟩
  have b2 := band y₂ B2 fun e' he' hee x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hS e' he' hee x hx
    exact ⟨by rw [e2]; exact h2, h4⟩
  refine ⟨R.valid, R.one, ?_, Or.inr ⟨y₁, y₂, b1, b2, e1, e2, d1, d2, d3, d4⟩⟩
  rcases R.on e he with h3 | h3
  · exact h3
  · exfalso
    have h4 : ∀ x ∈ hexagon a b e, col x = a := fun x hx => h3 x hx fun e' he' hee hx' =>
      (hS e' he' hee _ (hexagon_eq H.toHex hx' (hexagon_a H.toHex (hexagon_symm' H.toHex hx)))).1 rfl
    have h5 : undo a b col e = col := by
      funext x
      by_cases h : x ∈ hexagon a b e
      · rw [undo_in h, h4 x h]
      · rw [undo_out h]
    rw [h5] at b1
    have qe := h4 e (mem_hexagon_self e)
    rcases b1.stay H I ((R.one (e * a)).symm.trans (R.one e)) (Or.inl e1.symm) with h1 | h1 | h1 | h1
    · exact H.ne1 e (h1.trans e1)
    · exact d1 h1.symm
    · rw [h1, b1.y₁] at qe; exact I.ac qe.symm
    · rw [h1, b1.y₂] at qe; exact I.ac qe.symm

end OverlapDense
