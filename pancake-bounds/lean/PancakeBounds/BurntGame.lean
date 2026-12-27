import PancakeBounds.BurntPot

/-!
# Every piece with an end that is alive has a move
-/

namespace Pancake.FT
open Pancake.Rows
open scoped Classical

variable {α : Type}

/-! ### Positions in a stack -/

theorem pos_uniq : ∀ {A₁ A₂ B₁ B₂ : Stack α} {x y : End α}, A₁ ++ x :: B₁ = A₂ ++ y :: B₂ →
    ((A₁ ++ x :: B₁).map Prod.fst).Nodup → x.1 = y.1 → A₁ = A₂ ∧ x = y ∧ B₁ = B₂
  | [], [], _, _, _, _, h, _, _ => by simpa using h
  | [], c :: A₂, B₁, B₂, x, y, h, hn, hxy => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hn
    exact absurd (by rw [show B₁ = A₂ ++ y :: B₂ from h', hxy]; simp) hn.1
  | c :: A₁, [], B₁, B₂, x, y, h, hn, hxy => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    exact absurd (by rw [← hxy]; simp) hn.1
  | c :: A₁, d :: A₂, B₁, B₂, x, y, h, hn, hxy => by
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    obtain ⟨rfl, h1, h2⟩ := pos_uniq h' hn.2 hxy
    exact ⟨rfl, h1, h2⟩

theorem nbr_left {P₀ B : Stack α} {z f : End α} (hn : ((P₀ ++ z :: B).map Prod.fst).Nodup)
    (h : s(z, f) ∈ links (P₀ ++ z :: B)) : ∃ A₀ a, P₀ = A₀ ++ [a] ∧ f = lower a := by
  obtain ⟨U, x, y, V, h1, h2⟩ := links_iff.1 h
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨-, h5, -⟩ := pos_uniq h1 hn (by rw [h3]; rfl)
    rw [h5] at h3
    exact absurd h3.symm (lower_ne x)
  · have h1' : P₀ ++ z :: B = (U ++ [x]) ++ y :: V := by simpa using h1
    obtain ⟨h5, -, -⟩ := pos_uniq h1' hn (by rw [h3])
    exact ⟨U, x, h5, h4⟩

theorem nbr_right {M V₀ : Stack α} {u f : End α} (hn : ((M ++ u :: V₀).map Prod.fst).Nodup)
    (h : s(lower u, f) ∈ links (M ++ u :: V₀)) : ∃ V, V₀ = f :: V := by
  obtain ⟨U, x, y, V, h1, h2⟩ := links_iff.1 h
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 : u = x := by have := congrArg lower h3; rwa [lower_lower_end, lower_lower_end] at this
    obtain ⟨-, -, h6⟩ := pos_uniq h1 hn (by rw [h5])
    exact ⟨V, by rw [h6, h4]⟩
  · have h1' : M ++ u :: V₀ = (U ++ [x]) ++ y :: V := by simpa using h1
    obtain ⟨-, h5, -⟩ := pos_uniq h1' hn (by rw [← h3]; rfl)
    rw [h5] at h3
    exact absurd h3 (lower_ne y)

theorem last_split {q : End α → Prop} : ∀ {p : Stack α}, (∃ z ∈ p, q z) →
    ∃ P₀ z B, p = P₀ ++ z :: B ∧ q z ∧ ∀ x ∈ B, ¬ q x := by
  intro p
  induction p with
  | nil => simp
  | cons c p ih =>
    intro h
    by_cases h1 : ∃ z ∈ p, q z
    · obtain ⟨P₀, z, B, rfl, h2, h3⟩ := ih h1
      exact ⟨c :: P₀, z, B, rfl, h2, h3⟩
    · obtain ⟨z, hz, h2⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨[], z, p, rfl, h2, fun x hx h3 => h1 ⟨x, hx, h3⟩⟩
      · exact absurd ⟨z, hz, h2⟩ h1

theorem first_split {q : End α → Prop} : ∀ {p : Stack α}, (∃ z ∈ p, q z) →
    ∃ P₀ z B, p = P₀ ++ z :: B ∧ q z ∧ ∀ x ∈ P₀, ¬ q x := by
  intro p
  induction p with
  | nil => simp
  | cons c p ih =>
    intro h
    by_cases h1 : q c
    · exact ⟨[], c, p, rfl, h1, by simp⟩
    · obtain ⟨z, hz, h2⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact absurd h2 h1
      · obtain ⟨P₀, z, B, rfl, h2, h3⟩ := ih ⟨z, hz, h2⟩
        refine ⟨c :: P₀, z, B, rfl, h2, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1
        · exact h3 x hx

/-- the links of a stack do not close a ring -/
theorem no_ring {Q : Stack α} (hQ : Full Q) {N N₁ N₂ : Stack α} {z u : End α} (h1 : N = z :: N₁) (h2 : N = N₂ ++ [u])
    (hN : links N ⊆ links Q) : s(z, lower u) ∉ links Q := by
  intro h
  have key : ∀ w ∈ N, (∃ f, s(w, f) ∈ links Q ∧ f.1 ∈ N.map Prod.fst) ∧
      ∃ f, s(lower w, f) ∈ links Q ∧ f.1 ∈ N.map Prod.fst := by
    intro w hw
    obtain ⟨C, D, h3⟩ := List.append_of_mem hw
    constructor
    · rcases List.eq_nil_or_concat C with rfl | ⟨C', c, rfl⟩
      · have : w = z := by rw [h1] at h3; exact (List.cons.inj h3).1.symm
        rw [this]
        exact ⟨_, h, by rw [h2]; simp [lower]⟩
      · refine ⟨lower c, hN ?_, by rw [h3]; simp [lower]⟩
        rw [Sym2.eq_swap]
        exact links_iff.2 ⟨C', c, w, D, by rw [h3]; simp, rfl⟩
    · cases D with
      | nil =>
        have : w = u := by
          rw [h2] at h3
          exact (List.cons.inj (List.append_inj' h3 rfl).2).1.symm
        rw [this]
        exact ⟨z, by rwa [Sym2.eq_swap], by rw [h1]; simp⟩
      | cons d D =>
        exact ⟨d, hN (links_iff.2 ⟨C, w, d, D, h3, rfl⟩), by rw [h3]; simp⟩
  obtain ⟨x₀, hx₀, h0⟩ : ∃ x ∈ Q, x.1 ∈ N.map Prod.fst := by
    obtain ⟨x, hx, h3⟩ := List.mem_map.1 (hQ.2 z.1)
    exact ⟨x, hx, by rw [h3, h1]; simp⟩
  obtain ⟨R₁, x, R₂, hR, h3, h4⟩ := first_split (q := fun x => x.1 ∈ N.map Prod.fst) ⟨x₀, hx₀, h0⟩
  obtain ⟨w, hw, h5⟩ := List.mem_map.1 h3
  have : ∃ f, s(x, f) ∈ links Q ∧ f.1 ∈ N.map Prod.fst := by
    rcases eq_or_lower_end h5.symm with h6 | h6
    · rw [h6]; exact (key w hw).1
    · rw [h6]; exact (key w hw).2
  obtain ⟨f, h6, h7⟩ := this
  rw [hR] at h6
  obtain ⟨A₀, a, rfl, rfl⟩ := nbr_left (by rw [← hR]; exact hQ.1) h6
  exact h4 a (by simp) h7

/-! ### The inequalities -/

variable {A A' : Set (End α)}

theorem not_mono {p : Stack α} {z u : End α} (h1 : z ∈ p) (h2 : z ∈ A) (h3 : u ∈ p) (h4 : lower u ∈ A) :
    ¬ Mono A p := by
  rintro (h | h)
  · exact h z h1 h2
  · exact h u h3 h4

theorem touch_mu {A₀ M B : Stack α} {z u v : End α} {V : Stack α} (hA : A' ⊆ A) (hz : z ∈ A) (hu : lower u ∈ A)
    (hz' : z ∉ A') (hB : ∀ x ∈ B, x ∉ A) :
    mu A A' (A₀ ++ z :: B) + mu A A' (M ++ [u] ++ v :: V) ≤
      mo A' A₀ + (mo A' (M ++ [u] ++ z :: B) + mo A' (v :: V)) := by
  have e1 : mu A A' (A₀ ++ z :: B) ≤ mo A' A₀ := by
    by_cases h : Mono A (A₀ ++ z :: B)
    · rw [mu_eq h, mo_eq ((h.anti hA).sub (by simp +contextual))]
      have h1 : ∀ x ∈ A₀ ++ z :: B, lower x ∉ A := h.resolve_left fun h => h z (by simp) hz
      rw [al_append, al_zero (p := z :: B)]; · simp
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hz'
        · exact fun h2 => hB x hx (hA h2)
      · intro x hx h2
        exact h1 x (List.mem_append_right _ hx) (hA h2)
    · rw [mu_zero h]; omega
  have e2 : mu A A' (M ++ [u] ++ v :: V) ≤ mo A' (M ++ [u] ++ z :: B) + mo A' (v :: V) := by
    by_cases h : Mono A (M ++ [u] ++ v :: V)
    · have h1 : ∀ x ∈ M ++ [u] ++ v :: V, x ∉ A := h.resolve_right fun h => h u (by simp) hu
      rw [mu_eq h, mo_eq (p := v :: V) ((h.anti hA).sub (by simp +contextual)), mo_eq (p := M ++ [u] ++ z :: B), al_append,
        al_append (q := z :: B)]
      · omega
      · refine .inl fun x hx h2 => ?_
        rcases List.mem_append.1 hx with hx | hx
        · exact h1 x (List.mem_append_left _ hx) (hA h2)
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact hz' h2
          · exact hB x hx (hA h2)
    · rw [mu_zero h]; omega
  omega

theorem turn_mu {M N B : Stack α} {z : End α} (hA : A' ⊆ A) (hz : z ∈ A) (hz' : z ∉ A') (hB : ∀ x ∈ B, x ∉ A) :
    mu A A' (M ++ (N ++ z :: B)) ≤ mo A' M + mo A' (rv N ++ z :: B) := by
  by_cases h : Mono A (M ++ (N ++ z :: B))
  · have h1 : ∀ x ∈ M ++ (N ++ z :: B), lower x ∉ A := h.resolve_left fun h => h z (by simp) hz
    rw [mu_eq h, mo_eq (p := M) ((h.anti hA).sub (by simp +contextual)), mo_eq (p := rv N ++ z :: B), al_append, al_append,
      al_append, al_rv]
    refine .inl fun x hx h2 => ?_
    rcases List.mem_append.1 hx with hx | hx
    · simp only [rv, List.mem_reverse, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h1 y (by simp [hy]) (hA h2)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hz' h2
      · exact hB x hx (hA h2)
  · rw [mu_zero h]; omega

/-! ### The state of a round -/

structure Par where
  (a b c s B Λ : ℕ)
  hs : 4 * a + 4 * b + 1 + 6 * b ≤ b * s
  hs' : 7 ≤ s

def Par.d (P : Par) : ℕ := 6 * P.a + 6 * P.b + P.s + 1

/-- what does not change during the plan -/
structure Ctx (G H : Links α) (Q : Stack α) : Prop where
  hQ : Full Q
  sub : H ⊆ links Q
  dis : Disjoint G H

/-- after `j` moves of a round -/
structure Game (P : Par) (G H X₀ E₀ : Links α) (n₀ : ℕ) (v₀ : ℤ) (U F T W D : List (Stack α)) (c₁ c₂ : List (Row α))
    (X E : Links α) (j : ℕ) : Prop where
  R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E
  hXG : X₀ ⊆ G
  hEH : E₀ ⊆ H
  len : T.length ≤ 2 * j
  gain : v₀ + j ≤ pot P.a P.b P.c P.d (U ++ F ++ D) (Al H X) E
  alive : n₀ ≤ Sm (al (Al H X)) (U ++ F ++ D) + 6 * j
  bT : ∀ p ∈ U ++ T, al (Al H X₀) p ≤ P.B ∧ p.length ≤ P.Λ
  bD : ∀ p ∈ F ++ D, al (Al H X) p ≤ 2 * P.B ∧ p.length ≤ 2 * P.Λ

variable {P : Par} {G H X₀ E₀ X E : Links α} {Q : Stack α} {n₀ : ℕ} {v₀ : ℤ} {U F T W D : List (Stack α)}
  {c₁ c₂ : List (Row α)} {j : ℕ}

theorem Rnd.subX (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) : X ⊆ X₀ := by
  rw [R.hX]; exact Set.sdiff_subset.trans Set.sdiff_subset

theorem Game.dis (g : Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j) (C : Ctx G H Q) : Disjoint X E := by
  refine C.dis.mono (g.R.subX.trans g.hXG) ?_
  rw [g.R.hE]; exact Set.union_subset g.hEH g.R.h₂

theorem Rnd.real (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) : X ∪ E ⊆ links (U ++ F ++ D).flatten := by
  rw [← R.link₂]; exact lkS_real

theorem Rnd.mat (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) : Matching (X ∪ E) :=
  (Full.matching (T := (U ++ F ++ D).flatten) R.full₂).mono R.real

theorem Rnd.piece (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) {p : Stack α} (hp : p ∈ U ++ F ++ D) {e f : End α}
    (h : s(e, f) ∈ X ∪ E) (he : e.1 ∈ p.map Prod.fst) : s(e, f) ∈ links p := by
  have h1 := h
  rw [← R.link₂] at h1
  obtain ⟨p', hp', h2⟩ := h1
  have : Full (U ++ F ++ D).flatten := R.full₂
  rwa [piece_uniq this hp hp' he (links_mem h2).1]

theorem Rnd.pnd (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) {p : Stack α} (hp : p ∈ U ++ F ++ D) :
    (p.map Prod.fst).Nodup := by
  have h := R.full₂.1
  obtain ⟨L, L', h1⟩ := List.append_of_mem hp
  rw [h1, nm_append, List.nodup_append, show p :: L' = [p] ++ L' from rfl, nm_append, List.nodup_append] at h
  simpa [nm] using h.2.1.1

theorem Rnd.pieceX (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) {p : Stack α} (hp : p ∈ U ++ F ++ D) : links p ⊆ X ∪ E := by
  intro l hl
  rw [← R.link₂]; exact ⟨p, hp, hl⟩

theorem Al.gone {X Z : Links α} (hM : Matching X) {x y : End α} (h1 : s(x, y) ∈ X) (h2 : s(x, y) ∈ Z) :
    x ∉ Al H (X \ Z) := by
  rintro ⟨⟨f, h3⟩, -⟩
  rw [hM _ _ _ h1 h3.1] at h2
  exact h3.2 h2

theorem Game.perm {U' : List (Stack α)} (g : Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j) (h : U.Perm U') :
    Game P G H X₀ E₀ n₀ v₀ U' F T W D c₁ c₂ X E j := by
  have h1 : (U ++ F ++ D).Perm (U' ++ F ++ D) := (h.append_right F).append_right D
  refine ⟨g.R.congr h (.refl _), g.hXG, g.hEH, g.len, ?_, ?_, ?_, g.bD⟩
  · have := g.gain
    unfold pot at this ⊢
    rwa [Sm_perm _ h1, Sm_perm _ h1, Sm_perm _ h1] at this
  · have := g.alive
    rwa [Sm_perm _ h1] at this
  · intro p hp
    exact g.bT p ((h.append_right T).mem_iff.2 hp)

theorem mo_rv (p : Stack α) : mo A (rv p) = mo A p := mu_rv (A' := A) p

theorem Game.flip {p : Stack α} (g : Game P G H X₀ E₀ n₀ v₀ (p :: U) F T W D c₁ c₂ X E j) :
    Game P G H X₀ E₀ n₀ v₀ (rv p :: U) F T W D c₁ c₂ X E j := by
  refine ⟨g.R.flipU, g.hXG, g.hEH, g.len, ?_, ?_, ?_, g.bD⟩
  · have := g.gain
    unfold pot at this ⊢
    simpa only [List.cons_append, Sm_cons, al_rv, mo_rv, big_rv] using this
  · have := g.alive
    simpa only [List.cons_append, Sm_cons, al_rv] using this
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · have := g.bT p (by simp)
      rw [al_rv]
      exact ⟨this.1, by simpa [rv] using this.2⟩
    · exact g.bT q (List.mem_cons_of_mem _ hq)

theorem Sm_single {f : Stack α → ℕ} {L : List (Stack α)} {p : Stack α} (h : p ∈ L) : f p ≤ Sm f L :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem h)

theorem nm_length (L : List (Stack α)) : (nm L).length = Sm List.length L := by simp [nm, Sm, List.length_flatten, Function.comp_def]

/-- **One move of the round.** -/
theorem Game.step [Fintype α] {U' F' T' W' D' I O Z : List (Stack α)} {c₁' c₂' : List (Row α)} {X' E' : Links α}
    {k g' t : ℕ} (g : Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j)
    (R' : Rnd H X₀ E₀ U' F' T' W' D' c₁' c₂' X' E') (hX : X' ⊆ X)
    (h1 : (U ++ F ++ D).Perm (I ++ Z)) (h2 : (U' ++ F' ++ D').Perm (O ++ Z)) (hn : (nm O).Perm (nm I))
    (hI : ∀ p ∈ I, p ∈ U) (hI2 : I.length ≤ 2) (hT : ∀ p ∈ U' ++ T', p ∈ U ++ T) (hT2 : T'.length ≤ T.length + 2)
    (hD : ∀ p ∈ F' ++ D', p ∈ O ∨ p ∈ F ++ D) (S : Finset (End α))
    (hS : ∀ e ∈ Al H X, e ∉ Al H X' → e ∈ S) (hk : S.card ≤ k) (hk6 : k ≤ 6)
    (hg : Sm (mu (Al H X) (Al H X')) I + g' ≤ Sm (mo (Al H X')) O)
    (ht : Sm (big P.c (Al H X')) O ≤ Sm (big P.c (Al H X)) I + t)
    (hv : ((P.a : ℤ) + P.b) * k + t + 1 ≤ P.b * g' + P.d * ((E'.ncard : ℤ) - E.ncard)) :
    Game P G H X₀ E₀ n₀ v₀ U' F' T' W' D' c₁' c₂' X' E' (j + 1) := by
  have hA : Al H X' ⊆ Al H X := Al.anti hX
  have hA0 : Al H X ⊆ Al H X₀ := Al.anti g.R.subX
  have two : ∀ (f : Stack α → ℕ) (m : ℕ), (∀ p ∈ I, f p ≤ m) → Sm f I ≤ 2 * m := by
    intro f m h
    have := List.sum_le_length_nsmul (I.map f) m (by
      intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact h p hp)
    rw [List.length_map, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right _ hI2)
  refine ⟨R', g.hXG, g.hEH, ?_, ?_, ?_, fun p hp => g.bT p (hT p hp), ?_⟩
  · have := g.len; omega
  · have := pot_step (a := P.a) (b := P.b) (c := P.c) (d := P.d) (E := E) (E' := E') g.R.full₂ h1 h2 hn hA S hS hk hg
      (t := t) (by exact_mod_cast ht)
    have := g.gain
    push_cast
    linarith
  · have := drop (A := Al H X) (A' := Al H X') R'.full₂.1 S hS
    have h3 : Sm (al (Al H X)) (U' ++ F' ++ D') = Sm (al (Al H X)) (U ++ F ++ D) := by
      rw [Sm_al, Sm_al]
      refine (List.Perm.map _ ?_).sum_eq
      refine (nm_perm h2).trans (.trans ?_ (nm_perm h1).symm)
      rw [nm_append, nm_append]; exact hn.append_right _
    have := g.alive
    omega
  · intro p hp
    rcases hD p hp with hp | hp
    · constructor
      · refine (Sm_single hp).trans ?_
        rw [Sm_al, (hn.map _).sum_eq, ← Sm_al]
        refine two _ _ fun q hq => ?_
        exact (al_mono (hA.trans hA0) q).trans (g.bT q (List.mem_append_left _ (hI q hq))).1
      · refine (Sm_single (f := List.length) hp).trans ?_
        rw [← nm_length, hn.length_eq, nm_length]
        exact two _ _ fun q hq => (g.bT q (List.mem_append_left _ (hI q hq))).2
    · exact ⟨(al_mono hA p).trans (g.bD p hp).1, (g.bD p hp).2⟩

/-- the result of a move -/
def Moved (P : Par) (G H X₀ E₀ : Links α) (n₀ : ℕ) (v₀ : ℤ) (n j : ℕ) : Prop :=
  ∃ U F T W D c₁ c₂ X E, Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E (j + 1) ∧ U.length < n

theorem Rnd.new (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) (hd : Disjoint X H) {z e f : End α}
    (h1 : s(z, e) ∈ X) (h2 : s(z, f) ∈ H) : (E ∪ {s(z, f)}).ncard = E.ncard + 1 := by
  have h3 : s(z, f) ∉ E := by
    intro h
    have := R.mat _ _ _ (.inl h1) (.inr h)
    exact Set.disjoint_left.1 hd h1 (this ▸ h2)
  rw [Set.union_singleton]
  exact Set.ncard_insert_of_notMem h3 ((links_finite _).subset (Set.subset_union_right.trans R.real))

end Pancake.FT
