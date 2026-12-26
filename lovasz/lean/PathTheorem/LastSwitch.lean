import PathTheorem.Main

/-! The last switch for graphs that are not bipartite. Two of the three points of the triple lie on
one cycle, and the vertices `g`, `ga` have the same colour in the 2-colouring of this cycle. Then
switching the hexagon joins its two cycles into one. -/

namespace PathTheorem

open TheoremD (fac Valid)

universe u v
variable {F : Type v} [Field F] [CharP F 2] {G : Type u} [Group G] [Finite G] {a b c : G}
  {D : Subgroup G}

/-- The vertices of the hexagon of `g`. -/
def hexagon (a b g : G) : Set G := {g, g * b, g * a, g * a * b, g * b * a, g * b * a * b}

omit [Finite G] in
lemma mem_hexagon {a b g x : G} : x ∈ hexagon a b g ↔
    x = g ∨ x = g * b ∨ x = g * a ∨ x = g * a * b ∨ x = g * b * a ∨ x = g * b * a * b := by
  simp [hexagon]

/-- `col` only uses the colours `a` and `b`, and `φ` is a 2-colouring along the 2-factor. -/
structure Coloured (a b c : G) (col : G → G) (φ : G → F) : Prop where
  valid : Valid a b c col
  ab : ∀ g, col g = a ∨ col g = b
  step : ∀ g h, (fac a b c col).Adj g h → φ h = φ g + 1

lemma add_one_add_one (x : F) : x + 1 + 1 = x := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

omit [CharP F 2] in
lemma add_one_ne (x : F) : x + 1 ≠ x := fun h => one_ne_zero (add_eq_left.1 h)

omit [Finite G] in
lemma Base.cc (B : Base a b c D) (g : G) : g * c * c = g := by rw [mul_assoc, B.I.c2, mul_one]

namespace Coloured
variable {col : G → G} {φ : G → F} (C : Coloured a b c col φ) (B : Base a b c D)
include C B

omit [CharP F 2] [Finite G] in
/-- The colour other than `c` used at `g`. -/
lemma exists_other (g : G) : ∃ s, (s = a ∨ s = b) ∧ s ≠ col g ∧ s ≠ col (g * s) := by
  have key : ∀ s, (s = a ∨ s = b) → s ≠ col g → s ≠ col (g * s) := by
    intro s hs h h'
    have h1 := (C.valid (g * s)).2
    have h2 : s * s = 1 := by rcases hs with rfl | rfl; exacts [B.I.a2, B.I.b2]
    rw [← h', mul_assoc, h2, mul_one] at h1
    exact h h1.symm
  rcases C.ab g with h | h
  · have : b ≠ col g := h ▸ B.I.ab.symm
    exact ⟨b, Or.inr rfl, this, key b (Or.inr rfl) this⟩
  · have : a ≠ col g := h ▸ B.I.ab
    exact ⟨a, Or.inl rfl, this, key a (Or.inl rfl) this⟩

omit [CharP F 2] [Finite G] in
lemma c_adj (g : G) : (fac a b c col).Adj g (g * c) := by
  refine B.I.adj C.valid (by simp) g ?_
  rcases C.ab g with h | h <;> rw [h]
  exacts [B.I.ac.symm, B.I.bc.symm]

/-- The heart: along the cycle from `gb`, starting with the `c`-edge, `ga` comes before `gab`. -/
lemma reach_opposite {g : G} (hO : ∀ x ∈ hexagon a b g, col x = a) (hφ : φ (g * a) = φ g)
    (h1 : (fac a b c col).Reachable g (g * a)) (h2 : ¬ (fac a b c col).Reachable g (g * b * a))
    {col' : G → G} (hv' : Valid a b c col') (hcol : ∀ x, x ∉ hexagon a b g → col' x = col x)
    (hcol' : ∀ x, col' x ≠ c) :
    (fac a b c col').Reachable (g * b) (g * a) := by
  classical
  have H := B.hex
  choose τ hτ hτ1 hτ2 using C.exists_other B
  have hτsq : ∀ x, τ x * τ x = 1 := fun x => by
    rcases hτ x with h | h <;> rw [h]
    exacts [B.I.a2, B.I.b2]
  have huniq : ∀ x s, (s = a ∨ s = b) → s ≠ col x → s = τ x := by
    intro x s hs hs'
    have h3 := hτ1 x
    rcases C.ab x with h | h <;> rw [h] at hs' h3 <;> rcases hs with rfl | rfl <;>
      rcases hτ x with h4 | h4 <;> first | exact h4.symm | exact absurd rfl hs' | exact absurd h4 h3
  let σ : G → G := fun x => x * τ x
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x
    have h3 : τ (x * τ x) = τ x := (huniq _ _ (hτ x) (hτ2 x)).symm
    show x * τ x * τ (x * τ x) = x
    rw [h3, mul_assoc, hτsq, mul_one]
  have hσadj : ∀ x, (fac a b c col).Adj x (σ x) := fun x =>
    B.I.adj C.valid (by rcases hτ x with h | h <;> simp [h]) x (hτ1 x)
  let N : Equiv.Perm G :=
    { toFun := fun x => σ (x * c)
      invFun := fun x => σ x * c
      left_inv := fun x => by show σ (σ (x * c)) * c = x; rw [hσσ, B.cc]
      right_inv := fun x => by show σ (σ x * c * c) = x; rw [B.cc, hσσ] }
  have hNdef : ∀ x, N x = σ (x * c) := fun _ => rfl
  let u : ℕ → G := fun i => (N ^ i) (g * b)
  have hu0 : u 0 = g * b := rfl
  have hus : ∀ i, u (i + 1) = σ (u i * c) := fun i => by
    show (N ^ (i + 1)) (g * b) = _
    rw [pow_succ', Equiv.Perm.mul_apply]; rfl
  have hgO : g ∈ hexagon a b g := mem_hexagon.2 (Or.inl rfl)
  have hσg : σ g = g * b := by
    show g * τ g = g * b
    rw [← huniq g b (Or.inr rfl) (by rw [hO g hgO]; exact B.I.ab.symm)]
  have hφb : φ (g * b) = φ g + 1 := by rw [← hσg]; exact C.step _ _ (hσadj g)
  have hφu : ∀ i, φ (u i) = φ g + 1 ∧ φ (u i * c) = φ g := by
    intro i
    have hc : ∀ x, φ x = φ g + 1 → φ (x * c) = φ g := fun x hx => by
      rw [C.step _ _ (C.c_adj B x), hx, add_one_add_one]
    induction i with
    | zero => exact ⟨hφb, hc _ hφb⟩
    | succ i ih =>
      have : φ (u (i + 1)) = φ g + 1 := by rw [hus, C.step _ _ (hσadj _), ih.2]
      exact ⟨this, hc _ this⟩
  have hgu : ∀ i, (fac a b c col).Reachable g (u i) ∧ (fac a b c col).Reachable g (u i * c) := by
    intro i
    induction i with
    | zero =>
      have h3 : (fac a b c col).Reachable g (g * b) := hσg ▸ (hσadj g).reachable
      exact ⟨h3, h3.trans (C.c_adj B _).reachable⟩
    | succ i ih =>
      have h3 : (fac a b c col).Reachable g (u (i + 1)) := by
        rw [hus]; exact ih.2.trans (hσadj _).reachable
      exact ⟨h3, h3.trans (C.c_adj B _).reachable⟩
  -- the `u i` and `u i * c` are the whole cycle
  have hpre : ∀ i, ∃ j, u (j + 1) = u i := by
    intro i
    obtain ⟨n, hn, hn'⟩ : ∃ n, 0 < n ∧ N ^ n = 1 := ⟨orderOf N, orderOf_pos N, pow_orderOf_eq_one N⟩
    refine ⟨i + (n - 1), ?_⟩
    show (N ^ (i + (n - 1) + 1)) (g * b) = (N ^ i) (g * b)
    rw [add_assoc, Nat.sub_add_cancel hn, pow_add, hn', mul_one]
  have hall : ∀ x, (fac a b c col).Reachable (g * b) x → ∃ i, x = u i ∨ x = u i * c := by
    intro x hx
    obtain ⟨w⟩ := hx.symm
    have key : ∀ y z, (fac a b c col).Walk y z → (∃ i, z = u i ∨ z = u i * c) →
        ∃ i, y = u i ∨ y = u i * c := by
      intro y z w
      induction w with
      | nil => exact id
      | @cons y y' z hadj _ ih =>
        intro hz
        obtain ⟨i, hi⟩ := ih hz
        obtain ⟨s, hs, hy, -, hs'⟩ := TheoremD.Invs.adj_iff hadj
        have hss : s * s = 1 := (B.I.sq hs).1
        have hy' : y = y' * s := by rw [hy, mul_assoc, hss, mul_one]
        have hsc : s = c ∨ s = τ y' := by
          rcases hs with h | h | h
          · exact Or.inr (huniq _ _ (Or.inl h) hs')
          · exact Or.inr (huniq _ _ (Or.inr h) hs')
          · exact Or.inl h
        rcases hsc with rfl | h
        · rcases hi with rfl | rfl
          · exact ⟨i, Or.inr hy'⟩
          · exact ⟨i, Or.inl (by rw [hy', B.cc])⟩
        · have hyσ : y = σ y' := by rw [hy', h]
          rcases hi with rfl | rfl
          · obtain ⟨j, hj⟩ := hpre i
            exact ⟨j, Or.inr (by rw [hyσ, ← hj, hus, hσσ])⟩
          · exact ⟨i + 1, Or.inl (by rw [hyσ, hus])⟩
    exact key x _ w ⟨0, Or.inl rfl⟩
  have hφne : φ g + 1 ≠ φ g := add_one_ne _
  -- `ga` is met
  obtain ⟨m, hm⟩ : ∃ m, u m * c = g * a := by
    obtain ⟨m, hm | hm⟩ := hall (g * a) ((hgu 0).1.symm.trans h1)
    · exact absurd (by rw [← (hφu m).1, ← hm, hφ]) hφne
    · exact ⟨m, hm.symm⟩
  have hex : ∃ n, u n * c = g ∨ u n * c = g * a := ⟨m, Or.inr hm⟩
  let n := Nat.find hex
  have hn : u n * c = g ∨ u n * c = g * a := Nat.find_spec hex
  have hmin : ∀ i, i < n → ¬ (u i * c = g ∨ u i * c = g * a) := fun i hi => Nat.find_min hex hi
  have hna : u n * c = g * a := by
    refine hn.resolve_left fun h => ?_
    -- otherwise the sequence closes up before it meets `ga`
    have hper : u (n + 1) = u 0 := by rw [hus, h, hσg, hu0]
    have hp : ∀ i, u (i + (n + 1)) = u i := by
      intro i
      show (N ^ (i + (n + 1))) (g * b) = (N ^ i) (g * b)
      rw [pow_add, Equiv.Perm.mul_apply]
      exact congrArg _ hper
    have hq : ∀ k i, u (i + (n + 1) * k) = u i := by
      intro k i
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, ← add_assoc, hp, ih]
    have h3 : u (m % (n + 1)) * c = g * a := by
      rw [← hq (m / (n + 1)), Nat.mod_add_div, hm]
    have h4 : m % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | h5
    · exact hmin _ h5 (Or.inr h3)
    · rw [h5, h] at h3
      exact B.I.a1 (by simpa using h3.symm)
  -- the edges used are kept
  have hkeep : ∀ i, i < n → u i * c ∉ hexagon a b g := by
    intro i hi h
    have h3 := (hφu i).2
    have h4 := (hgu i).2
    have hbadj : ∀ x ∈ hexagon a b g, (fac a b c col).Adj x (x * b) := fun x hx =>
      B.I.adj C.valid (by simp) x (by rw [hO x hx]; exact B.I.ab.symm)
    rcases mem_hexagon.1 h with h | h | h | h | h | h
    · exact hmin i hi (Or.inl h)
    · rw [h, hφb] at h3; exact hφne h3
    · exact hmin i hi (Or.inr h)
    · rw [h, C.step _ _ (hbadj (g * a) (mem_hexagon.2 (by simp))), hφ] at h3; exact hφne h3
    · rw [h] at h4; exact h2 h4
    · rw [h] at h4
      exact h2 (h4.trans (hbadj (g * b * a) (mem_hexagon.2 (by simp))).reachable.symm)
  have hcadj' : ∀ x, (fac a b c col').Reachable x (x * c) := fun x =>
    (B.I.adj hv' (by simp) x (hcol' x).symm).reachable
  have hreach : ∀ i, i ≤ n → (fac a b c col').Reachable (g * b) (u i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl _
    | succ i ih =>
      intro hi
      refine ((ih (by omega)).trans (hcadj' _)).trans ?_
      rw [hus]
      refine (B.I.adj hv' ?_ (u i * c) ?_).reachable
      · rcases hτ (u i * c) with h | h <;> simp [h]
      · rw [hcol _ (hkeep i (by omega))]; exact hτ1 _
  rw [← hna]
  exact (hreach n le_rfl).trans (hcadj' _)

open Classical in
/-- The last switch. -/
theorem last_switch {g : G} (hO : ∀ x ∈ hexagon a b g, col x = a) (hφ : φ (g * a) = φ g)
    (h1 : (fac a b c col).Reachable g (g * a)) (h2 : ¬ (fac a b c col).Reachable g (g * b * a))
    (hall : ∀ x, (fac a b c col).Reachable g x ∨ (fac a b c col).Reachable (g * b * a) x) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  have H := B.hex
  let O := hexagon a b g
  have hOm : ∀ x, x ∈ O ↔ _ := fun x => mem_hexagon (a := a) (b := b) (g := g)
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
  have hnc : ∀ x, col' x ≠ c := by
    intro x
    by_cases hx : x ∈ O
    · rw [hin x hx]; exact B.I.bc
    · rw [hout x hx]
      rcases C.ab x with h | h <;> rw [h]
      exacts [B.I.ac, B.I.bc]
  have ra : ∀ x ∈ O, (fac a b c col').Reachable x (x * a) := fun x hx =>
    (B.I.adj hv (by simp) x (by rw [hin x hx]; exact B.I.ab)).reachable
  have e1 : (fac a b c col').Reachable (g * b) (g * a) :=
    C.reach_opposite B hO hφ h1 h2 hv hout hnc
  -- the same for `ga` in place of `g`
  have hsub : ∀ x, x ∈ hexagon a b (g * a) ↔ x ∈ O := by
    intro x
    rw [hOm, mem_hexagon]
    simp only [H.aa, H.aba, H.bb]
    tauto
  have hgab : (fac a b c col).Reachable (g * b * a) (g * a * b * a) := by
    rw [H.aba]
    exact (B.I.adj C.valid (by simp) _ (by
      rw [hO _ ((hOm _).2 (by simp))]; exact B.I.ab.symm)).reachable
  have e2 : (fac a b c col').Reachable (g * a * b) g := by
    have := C.reach_opposite B (g := g * a) (fun x hx => hO x ((hsub x).1 hx))
      (by rw [H.aa, hφ]) (by rw [H.aa]; exact h1.symm)
      (fun h => h2 ((h1.trans h).trans hgab.symm)) hv
      (fun x hx => hout x fun h => hx ((hsub x).2 h)) hnc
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
      obtain ⟨s, hs, rfl, h3, -⟩ := TheoremD.Invs.adj_iff hadj
      by_cases h4 : s = col' x
      · by_cases hx : x ∈ O
        · rw [hin x hx] at h4
          rw [h4]
          exact (hOr x hx).symm.trans (hOr _ (hOb x hx))
        · rw [hout x hx] at h4; exact absurd h4 h3
      · exact (B.I.adj hv hs x h4).reachable
  have hg : ∀ x, (fac a b c col').Reachable g x := by
    intro x
    rcases hall x with h | h
    · exact hstep _ _ h
    · exact (hOr _ ((hOm _).2 (by simp))).trans (hstep _ _ h)
  exact ⟨col', hv, fun x => (hg 1).symm.trans (hg x)⟩

end Coloured

end PathTheorem
