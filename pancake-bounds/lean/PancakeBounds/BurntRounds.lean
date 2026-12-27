import PancakeBounds.BurntMove

/-!
# Bounded many rounds
-/

namespace Pancake.FT
open Pancake.Rows
open scoped Classical

variable {α : Type} {P : Par} {G H X₀ E₀ X E : Links α} {Q : Stack α} {n₀ : ℕ} {v₀ : ℤ} {U F T W D : List (Stack α)}
  {c₁ c₂ : List (Row α)} {j : ℕ}

/-- the waiting pieces are few -/
theorem waits_card [Fintype α] (hH : Matching H) {B : ℕ} (V : List (Stack α)) : ∀ (L : List (Stack α)), (nm L).Nodup →
    (∀ p ∈ L, al (Al H X) p ≤ B) → (∀ p ∈ L, 0 < al (Al H X) p → Waits H X V p) →
    Sm (al (Al H X)) L ≤
      B * (Finset.univ.filter fun e : End α => (e ∈ Al H X ∧ e.1 ∈ nm V) ∧ ∃ z : End α, s(z, e) ∈ H ∧ z.1 ∈ nm L).card := by
  intro L
  induction L with
  | nil => intro _ _ _; simp [Sm]
  | cons p L ih =>
    intro hn h1 h2
    have e : nm (p :: L) = p.map Prod.fst ++ nm L := by simp [nm]
    rw [e] at hn
    have ih := ih (List.nodup_append.1 hn).2.1 (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
      fun q hq => h2 q (List.mem_cons_of_mem _ hq)
    rw [Sm_cons]
    set S := Finset.univ.filter fun e : End α => (e ∈ Al H X ∧ e.1 ∈ nm V) ∧ ∃ z : End α, s(z, e) ∈ H ∧ z.1 ∈ nm L with hS
    rcases Nat.eq_zero_or_pos (al (Al H X) p) with h0 | h0
    · rw [h0, zero_add]
      refine ih.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      intro y hy
      obtain ⟨-, h3, z, h4, h5⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, z, h4, by rw [e]; exact List.mem_append_right _ h5⟩
    · obtain ⟨y, h3, h4, z, h5, h6⟩ := h2 p List.mem_cons_self h0
      have hy : y ∉ S := by
        intro h
        obtain ⟨-, -, z', h7, h8⟩ := Finset.mem_filter.1 h
        have : z = z' := hH y _ _ (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
        exact app_disj hn _ h6 (this ▸ h8)
      have h9 : (insert y S).card ≤ (Finset.univ.filter fun e : End α => (e ∈ Al H X ∧ e.1 ∈ nm V) ∧
          ∃ z : End α, s(z, e) ∈ H ∧ z.1 ∈ nm (p :: L)).card := by
        refine Finset.card_le_card ?_
        intro y' hy'
        rw [e]
        rcases Finset.mem_insert.1 hy' with rfl | hy'
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h3, h4⟩, z, h5, List.mem_append_left _ h6⟩
        · obtain ⟨-, h3, z, h4, h5⟩ := Finset.mem_filter.1 hy'
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, z, h4, List.mem_append_right _ h5⟩
      rw [Finset.card_insert_of_notMem hy] at h9
      calc _ ≤ B + B * S.card := Nat.add_le_add (h1 p List.mem_cons_self) ih
        _ = B * (S.card + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h9

/-- the end of a round -/
theorem Game.finish [Fintype α] (C : Ctx G H Q) (hc : 4 * P.a + 4 * P.b + 1 ≤ P.b * (P.s - 6)) : ∀ (n : ℕ) {U F T W D : List (Stack α)}
    {c₁ c₂ : List (Row α)} {X E : Links α} {j : ℕ}, U.length ≤ n → Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j →
    ∃ U F T W D c₁ c₂ X E j, Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j ∧
      ∀ p ∈ U, 0 < al (Al H X) p → Waits H X (F ++ D) p := by
  intro n
  induction n with
  | zero =>
    intro U F T W D c₁ c₂ X E j h g
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    exact ⟨_, _, _, _, _, _, _, _, _, _, g, by simp⟩
  | succ n ih =>
    intro U F T W D c₁ c₂ X E j h g
    by_cases h1 : ∀ p ∈ U, 0 < al (Al H X) p → Waits H X (F ++ D) p
    · exact ⟨_, _, _, _, _, _, _, _, _, _, g, h1⟩
    · push Not at h1
      obtain ⟨p, hp, h2, h3⟩ := h1
      obtain ⟨U', F', T', W', D', c₁', c₂', X', E', g', h4⟩ := (g.move C hc hp h2).resolve_left h3
      exact ih (by omega) g'

/-- a state between two rounds -/
structure Sta (G H : Links α) (C : List (List (Row α))) (X E : Links α) (Ps : List (Stack α)) (B Λ m : ℕ) : Prop where
  pl : Pl G H C X E
  pcs : Pcs Ps (X ∪ E)
  bal : ∀ p ∈ Ps, al (Al H X) p ≤ B
  len : ∀ p ∈ Ps, p.length ≤ Λ
  num : C.length ≤ m

/-- **A round.** -/
theorem Sta.round [Fintype α] (C : Ctx G H Q) (hM : Matching G) (P : Par)
    (hc : 4 * P.a + 4 * P.b + 1 ≤ P.b * (P.s - 6)) {K : List (List (Row α))} {Ps : List (Stack α)} {m : ℕ}
    (S : Sta G H K X₀ E₀ Ps P.B P.Λ m) :
    ∃ K' X E Ps' j, Sta G H K' X E Ps' (2 * P.B) (2 * P.Λ) (m + 2) ∧
      pot P.a P.b P.c P.d Ps (Al H X₀) E₀ + (j : ℕ) ≤ pot P.a P.b P.c P.d Ps' (Al H X) E ∧
      Sm (al (Al H X₀)) Ps ≤ (2 * P.B * (P.B + 1) + 6) * j := by
  have g₀ : Game P G H X₀ E₀ (Sm (al (Al H X₀)) Ps) (pot P.a P.b P.c P.d Ps (Al H X₀) E₀) Ps [] [] [] [] [] [] X₀ E₀ 0 :=
    ⟨Rnd.start S.pcs, S.pl.sub, S.pl.mem, by simp, by simp, by simp,
      fun p hp => by simp at hp; exact ⟨S.bal p hp, S.len p hp⟩, by simp⟩
  obtain ⟨U, F, T, W, D, c₁, c₂, X, E, j, g, hw⟩ := Game.finish C hc _ le_rfl g₀
  have hA : Al H X ⊆ Al H X₀ := Al.anti g.R.subX
  refine ⟨_, X, E, U ++ F ++ D, j, ⟨g.R.pl hM S.pl, g.R.pcs, ?_, ?_, ?_⟩, g.gain, ?_⟩
  · intro p hp
    rw [List.append_assoc, List.mem_append] at hp
    rcases hp with hp | hp
    · have := (al_mono hA p).trans (g.bT p (List.mem_append_left _ hp)).1; omega
    · exact (g.bD p hp).1
  · intro p hp
    rw [List.append_assoc, List.mem_append] at hp
    rcases hp with hp | hp
    · have := (g.bT p (List.mem_append_left _ hp)).2; omega
    · exact (g.bD p hp).2
  · have := S.num; simp only [List.length_append, List.length_singleton]; omega
  · have e1 : Sm (al (Al H X)) (F ++ D) = Sm (al (Al H X)) T := by
      have h1 := g.R.full₂.card (A := Al H X)
      have h2 := g.R.full₀.card (A := Al H X)
      rw [← h2, List.append_assoc, Sm_append, Sm_append (L := U) (L' := T)] at h1
      omega
    have e2 : Sm (al (Al H X)) T ≤ 2 * j * P.B := by
      have := List.sum_le_length_nsmul (T.map (al (Al H X))) P.B (by
        intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact (al_mono hA p).trans (g.bT p (List.mem_append_right _ hp)).1)
      rw [List.length_map, smul_eq_mul] at this
      exact this.trans (Nat.mul_le_mul_right _ g.len)
    have hnU : (nm U).Nodup := by
      have := g.R.full₀.1; rw [nm_append, List.nodup_append] at this; exact this.1
    have hnF : (nm (F ++ D)).Nodup := by
      have := g.R.full₂.1; rw [List.append_assoc, nm_append, List.nodup_append] at this; exact this.2.1
    have e3 := waits_card (X := X) C.mH (B := P.B) (F ++ D) U hnU
      (fun p hp => (al_mono hA p).trans (g.bT p (List.mem_append_left _ hp)).1) hw
    have e4 : (Finset.univ.filter fun e : End α => (e ∈ Al H X ∧ e.1 ∈ nm (F ++ D)) ∧
        ∃ z : End α, s(z, e) ∈ H ∧ z.1 ∈ nm U).card ≤ Sm (al (Al H X)) (F ++ D) := by
      rw [Sm_card hnF]
      refine Finset.card_le_card fun e he => ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩
    have e5 := g.alive
    rw [List.append_assoc, Sm_append] at e5
    have e6 : Sm (al (Al H X)) U ≤ P.B * (2 * j * P.B) := e3.trans (Nat.mul_le_mul_left _ (e4.trans (e1.le.trans e2)))
    calc _ ≤ P.B * (2 * j * P.B) + 2 * j * P.B + 6 * j := by omega
      _ = _ := by ring

/-! ### Long pieces are cut -/

theorem cross {A : Set (End α)} : ∀ {p : Stack α} {t : ℕ}, 0 < t → t ≤ al A p →
    ∃ A₁ z B₁, p = A₁ ++ z :: B₁ ∧ al A A₁ < t ∧ t ≤ al A A₁ + ew A z.1 := by
  intro p
  induction p with
  | nil => intro t h h'; simp [al] at h'; omega
  | cons z p ih =>
    intro t h h'
    rw [al_cons] at h'
    by_cases h1 : t ≤ ew A z.1
    · exact ⟨[], z, p, rfl, by simpa [al] using h, by simpa [al] using h1⟩
    · obtain ⟨A₁, y, B₁, rfl, h2, h3⟩ := ih (t := t - ew A z.1) (by omega) (by omega)
      exact ⟨z :: A₁, y, B₁, rfl, by rw [al_cons]; omega, by rw [al_cons]; omega⟩

/-- a long piece has a cut in its middle -/
theorem Rnd.middle {p : Stack α} (R : Rnd H X₀ E₀ (p :: U) F T W D c₁ c₂ X E) {c : ℕ}
    (h : 2 * c + 3 ≤ al (Al H X) p) : ∃ A₀ x y B₀, p = A₀ ++ [x] ++ y :: B₀ ∧ s(lower x, y) ∈ X ∧
      c ≤ al (Al H X) (A₀ ++ [x]) ∧ c ≤ al (Al H X) (y :: B₀) := by
  obtain ⟨A₁, z, B₁, rfl, h1, h2⟩ := cross (A := Al H X) (p := p) (t := c + 2) (by omega) (by omega)
  have hm : A₁ ++ z :: B₁ ∈ (A₁ ++ z :: B₁) :: U ++ F ++ D := by simp
  have h3 := ew_le_two (A := Al H X) z.1
  rw [al_append, al_cons] at h
  have hz : z ∈ Al H X ∨ lower z ∈ Al H X := by
    by_contra h4
    push Not at h4
    rw [ew_pos] at h2
    simp only [h4.1, h4.2, ite_false] at h2; omega
  rcases hz with hz | hz
  · obtain ⟨⟨f, hf⟩, -⟩ := hz
    obtain ⟨A₀, a, rfl, rfl⟩ := nbr_left (R.pnd hm) (R.piece hm (.inl hf) (by simp))
    exact ⟨A₀, a, z, B₁, rfl, by rwa [Sym2.eq_swap], by omega, by rw [al_cons]; omega⟩
  · obtain ⟨⟨f, hf⟩, -⟩ := hz
    obtain ⟨V, rfl⟩ := nbr_right (R.pnd hm) (R.piece hm (.inl hf) (by simp [lower]))
    exact ⟨A₁, z, f, V, by simp, hf, by rw [al_append, al_cons, al_nil]; omega, by omega⟩

/-- one cut in every long piece -/
theorem cap_one [Fintype α] (C : Ctx G H Q) {a b c d B Λ M : ℕ} (hc : 4 * a + 4 * b ≤ c) (hc0 : 1 ≤ c)
    (hB : 2 * c + 3 ≤ B) (hXG : X₀ ⊆ G) (hEH : E₀ ⊆ H) (hM : B < M) : ∀ (U : List (Stack α)) {F T W D : List (Stack α)}
      {c₁ c₂ : List (Row α)} {X E : Links α},
      Rnd H X₀ E₀ U F T W D c₁ c₂ X E → (∀ p ∈ U, al (Al H X) p ≤ M ∧ p.length ≤ Λ) →
      (∀ p ∈ F ++ D, al (Al H X) p ≤ M - 1 ∧ p.length ≤ Λ) →
      ∃ F' T' W' D' c₁' c₂' X' E', Rnd H X₀ E₀ [] F' T' W' D' c₁' c₂' X' E' ∧
        (∀ p ∈ F' ++ D', al (Al H X') p ≤ M - 1 ∧ p.length ≤ Λ) ∧
        pot a b c d (U ++ F ++ D) (Al H X) E ≤ pot a b c d ([] ++ F' ++ D') (Al H X') E' := by
  intro U
  induction U with
  | nil => intro F T W D c₁ c₂ X E R _ h; exact ⟨F, T, W, D, c₁, c₂, X, E, R, h, le_rfl⟩
  | cons p U ih =>
    intro F T W D c₁ c₂ X E R h1 h2
    by_cases hp : al (Al H X) p ≤ B
    · obtain ⟨F', T', W', D', c₁', c₂', X', E', R', h3, h4⟩ := ih R.mark (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨by omega, (h1 q List.mem_cons_self).2⟩
        · exact h2 q hq)
      refine ⟨F', T', W', D', c₁', c₂', X', E', R', h3, le_trans (le_of_eq ?_) h4⟩
      have h5 : (p :: U ++ F ++ D).Perm (U ++ p :: F ++ D) := (List.perm_middle.append_right D).symm
      unfold pot
      rw [Sm_perm _ h5, Sm_perm _ h5, Sm_perm _ h5]
    · obtain ⟨A₀, x, y, B₀, rfl, hl, h3, h4⟩ := R.middle (c := c) (by omega)
      have hd : Disjoint X E := by
        refine C.dis.mono (R.subX.trans hXG) ?_
        rw [R.hE]; exact Set.union_subset hEH R.h₂
      have R1 := R.sac hl hd
      have hA' : Al H (X \ {s(lower x, y)}) ⊆ Al H X := Al.anti Set.sdiff_subset
      have q0 := h1 _ List.mem_cons_self
      have q1 := q0.1
      rw [al_append] at q1
      have q2 := al_mono hA' (A₀ ++ [x])
      have q3 := al_mono hA' (y :: B₀)
      have q4 := q0.2
      rw [List.length_append] at q4
      obtain ⟨F', T', W', D', c₁', c₂', X', E', R', h5, h6⟩ := ih R1
        (fun q hq => ⟨(al_mono hA' q).trans (h1 q (List.mem_cons_of_mem _ hq)).1, (h1 q (List.mem_cons_of_mem _ hq)).2⟩) (by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨by omega, by omega⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨by omega, by omega⟩
          · exact ⟨(al_mono hA' q).trans (h2 q hq).1, (h2 q hq).2⟩)
      refine ⟨F', T', W', D', c₁', c₂', X', E', R', h5, le_trans ?_ h6⟩
      have key := pot_step (a := a) (b := b) (c := c) (d := d) (k := 4) (g := 0) (t := -(c : ℤ)) (E := E) (E' := E)
        (L := (A₀ ++ [x] ++ y :: B₀) :: U ++ F ++ D) (L' := U ++ (A₀ ++ [x]) :: (y :: B₀) :: F ++ D)
        (I := [A₀ ++ [x] ++ y :: B₀]) (O := [A₀ ++ [x], y :: B₀]) (R := U ++ F ++ D)
        R.full₂ (by simp) (by
          have := (List.perm_middle (a := A₀ ++ [x]) (l₁ := U) (l₂ := (y :: B₀) :: (F ++ D))).trans
            (List.Perm.cons _ (List.perm_middle (a := y :: B₀) (l₁ := U) (l₂ := F ++ D)))
          simpa using this) (by simp [nm]) hA' _ (Al.kill_one C.mH) (card_four _ _ _ _) (by
          simp only [Sm_cons, Sm_nil, add_zero]
          by_cases h : Mono (Al H X) (A₀ ++ [x] ++ y :: B₀)
          · rw [mu_eq h, mo_eq ((h.anti hA').sub fun z hz => List.mem_append_left _ hz),
              mo_eq ((h.anti hA').sub fun z hz => List.mem_append_right _ hz),
              al_append]
          · rw [mu_zero h]; omega) (by
          simp only [Sm_cons, Sm_nil, add_zero, big]
          rw [al_append _ (A₀ ++ [x]) (y :: B₀)]
          omega)
      have hc' : 4 * (a : ℤ) + 4 * b ≤ c := by exact_mod_cast hc
      push_cast at key
      linarith

theorem Sta.cap [Fintype α] (C : Ctx G H Q) (hM : Matching G) {a b c d B Λ : ℕ} (hc : 4 * a + 4 * b ≤ c) (hc0 : 1 ≤ c)
    (hB : 2 * c + 3 ≤ B) : ∀ {i m : ℕ} {K : List (List (Row α))} {X E : Links α} {Ps : List (Stack α)},
    Sta G H K X E Ps (B + i) Λ m → ∃ K' X' E' Ps', Sta G H K' X' E' Ps' B Λ (m + 2 * i) ∧
      pot a b c d Ps (Al H X) E ≤ pot a b c d Ps' (Al H X') E' := by
  intro i
  induction i with
  | zero => intro m K X E Ps S; exact ⟨K, X, E, Ps, S, le_rfl⟩
  | succ i ih =>
    intro m K X E Ps S
    obtain ⟨F', T', W', D', c₁', c₂', X', E', R', h3, h4⟩ := cap_one (Λ := Λ) (M := B + (i + 1)) (d := d) C hc hc0 hB
      S.pl.sub S.pl.mem (by omega) Ps (Rnd.start S.pcs) (fun p hp => ⟨S.bal p hp, S.len p hp⟩) (by simp)
    have S' : Sta G H (K ++ [c₁'] ++ [c₂']) X' E' ([] ++ F' ++ D') (B + i) Λ (m + 2) :=
      ⟨R'.pl hM S.pl, R'.pcs, fun p hp => (h3 p hp).1, fun p hp => (h3 p hp).2, by
        have := S.num; simp only [List.length_append, List.length_singleton]; omega⟩
    obtain ⟨K₂, X₂, E₂, Ps₂, S₂, h5⟩ := ih S'
    refine ⟨K₂, X₂, E₂, Ps₂, by convert S₂ using 1; ring, le_trans (le_trans (le_of_eq (by simp)) h4) h5⟩

theorem Sta.weaken {K : List (List (Row α))} {Ps : List (Stack α)} {B Λ Λ' m m' : ℕ} (S : Sta G H K X E Ps B Λ m)
    (h : Λ ≤ Λ') (h' : m ≤ m') : Sta G H K X E Ps B Λ' m' :=
  ⟨S.pl, S.pcs, S.bal, fun p hp => (S.len p hp).trans h, S.num.trans h'⟩

/-- **Many rounds.** -/
theorem Sta.rounds [Fintype α] (C : Ctx G H Q) (hM : Matching G) (P : Par)
    (hs : 4 * P.a + 4 * P.b + 1 ≤ P.b * (P.s - 6)) (hc : 4 * P.a + 4 * P.b ≤ P.c) (hc0 : 1 ≤ P.c)
    (hB : 2 * P.c + 3 ≤ P.B) (t : ℕ) {K : List (List (Row α))} {Ps : List (Stack α)} {m : ℕ}
    (S : Sta G H K X₀ E₀ Ps P.B P.Λ m) : ∀ r : ℕ,
    ∃ K' X E Ps', Sta G H K' X E Ps' P.B (2 ^ r * P.Λ) (m + r * (2 * P.B + 2)) ∧
      pot P.a P.b P.c P.d Ps (Al H X₀) E₀ ≤ pot P.a P.b P.c P.d Ps' (Al H X) E ∧
      (t * Sm (al (Al H X)) Ps' < Fintype.card α ∨ (r : ℤ) * Fintype.card α ≤ ((2 * P.B * (P.B + 1) + 6) * t : ℕ) *
        (pot P.a P.b P.c P.d Ps' (Al H X) E - pot P.a P.b P.c P.d Ps (Al H X₀) E₀)) := by
  intro r
  induction r with
  | zero => exact ⟨K, X₀, E₀, Ps, by simpa using S, le_rfl, .inr (by simp)⟩
  | succ r ih =>
    obtain ⟨K₁, X₁, E₁, Ps₁, S₁, h1, h2⟩ := ih
    have w1 : 2 ^ r * P.Λ ≤ 2 ^ (r + 1) * P.Λ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    have w2 : m + r * (2 * P.B + 2) ≤ m + (r + 1) * (2 * P.B + 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    by_cases h3 : t * Sm (al (Al H X₁)) Ps₁ < Fintype.card α
    · exact ⟨K₁, X₁, E₁, Ps₁, S₁.weaken w1 w2, h1, .inl h3⟩
    · have h2 := h2.resolve_left h3
      obtain ⟨K₂, X₂, E₂, Ps₂, j, S₂, h4, h5⟩ := Sta.round C hM { P with Λ := 2 ^ r * P.Λ } hs S₁
      have S₂ : Sta G H K₂ X₂ E₂ Ps₂ (P.B + P.B) (2 ^ (r + 1) * P.Λ) (m + r * (2 * P.B + 2) + 2) := by
        convert S₂ using 1
        · simp only; ring
        · simp only; ring
      obtain ⟨K₃, X₃, E₃, Ps₃, S₃, h6⟩ := Sta.cap C hM (a := P.a) (b := P.b) (c := P.c) (d := P.d) hc hc0 hB S₂
      refine ⟨K₃, X₃, E₃, Ps₃, by convert S₃ using 1; ring, ?_, .inr ?_⟩
      · have h4 : pot P.a P.b P.c P.d Ps₁ (Al H X₁) E₁ + (j : ℕ) ≤ pot P.a P.b P.c P.d Ps₂ (Al H X₂) E₂ := h4
        have : (0 : ℤ) ≤ (j : ℕ) := by positivity
        linarith
      · have h4 : pot P.a P.b P.c P.d Ps₁ (Al H X₁) E₁ + (j : ℕ) ≤ pot P.a P.b P.c P.d Ps₂ (Al H X₂) E₂ := h4
        have h7 : Fintype.card α ≤ (2 * P.B * (P.B + 1) + 6) * t * j := by
          have := Nat.mul_le_mul_left t h5
          simp only at this
          calc _ ≤ t * Sm (al (Al H X₁)) Ps₁ := not_lt.1 h3
            _ ≤ _ := this
            _ = _ := by ring
        have h7 : (Fintype.card α : ℤ) ≤ ((2 * P.B * (P.B + 1) + 6) * t : ℕ) * (j : ℤ) := by exact_mod_cast h7
        set κ : ℤ := (((2 * P.B * (P.B + 1) + 6) * t : ℕ) : ℤ)
        have hκ : 0 ≤ κ := by positivity
        have h8 : κ * (pot P.a P.b P.c P.d Ps₁ (Al H X₁) E₁ + (j : ℕ)) ≤ κ * pot P.a P.b P.c P.d Ps₃ (Al H X₃) E₃ :=
          mul_le_mul_of_nonneg_left (h4.trans h6) hκ
        push_cast
        linarith

end Pancake.FT
