import OddOverlap.Step

/-! The lifting lemma (`ODD_OVERLAP.md`, Lemma L): if one cycle of the quotient 2-factor has several
lifts, one hexagon of the tree is switched in several lifts, and the rest of the tree in one lift. -/

namespace OddOverlap

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}
variable {V : Type*} {v : G → V} {S : Finset G}

/-- `V` after `B` and `B'` are contracted into a third element. -/
abbrev Con (B B' : V) : Type _ := {p : V // p ≠ B ∧ p ≠ B'}

open Classical in
/-- The contraction of `B`, `B'` into `A`. -/
noncomputable def con {A B B' : V} (hB : A ≠ B) (hB' : A ≠ B') (p : V) : Con B B' :=
  if h : p ≠ B ∧ p ≠ B' then ⟨p, h⟩ else ⟨A, hB, hB'⟩

section
variable {A B B' : V} (hB : A ≠ B) (hB' : A ≠ B')

lemma con_of {p : V} (h : p ≠ B ∧ p ≠ B') : con hB hB' p = ⟨p, h⟩ := by
  unfold con; rw [dite_eq_left h]

lemma con_self (p : Con B B') : con hB hB' p.1 = p := con_of hB hB' p.2

lemma con_A : con hB hB' A = ⟨A, hB, hB'⟩ := con_of hB hB' ⟨hB, hB'⟩

lemma con_B : con hB hB' B = ⟨A, hB, hB'⟩ := by unfold con; rw [dite_eq_right (by simp)]

lemma con_B' : con hB hB' B' = ⟨A, hB, hB'⟩ := by unfold con; rw [dite_eq_right (by simp)]

lemma con_eq {p : V} {q : Con B B'} (h : con hB hB' p = q) :
    p = q.1 ∨ (p = B ∨ p = B') ∧ q.1 = A := by
  by_cases h' : p ≠ B ∧ p ≠ B'
  · rw [con_of hB hB' h'] at h; subst h; exact Or.inl rfl
  · unfold con at h; rw [dite_eq_right h'] at h; subst h; exact Or.inr ⟨by tauto, rfl⟩

open Classical in
lemma card_con [Fintype V] (h : B ≠ B') : Fintype.card (Con B B') + 2 = Fintype.card V := by
  have h1 : Fintype.card (Con B B') = (Finset.univ.filter fun p : V => p ≠ B ∧ p ≠ B').card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun p : V => p ≠ B ∧ p ≠ B') = Finset.univ \ {B, B'} := by
    ext p; simp
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({B, B'} : Finset V))
  rw [Finset.card_pair h, Finset.card_univ] at h3
  rw [h1, h2]
  omega
end

section tree
variable [Fintype V] [DecidableEq G] {e : G}

omit [DecidableEq G] in
/-- The three vertices of a triple of the tree are different. -/
lemma tree_ne (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) (he : e ∈ S) :
    v e ≠ v (e * a) ∧ v e ≠ v (e * b * a) ∧ v (e * a) ≠ v (e * b * a) := by
  have : Nonempty V := ⟨v e⟩
  obtain ⟨f, hf⟩ := h.free hS (fun _ => 1) (fun _ => 2)
  obtain ⟨h1, h2⟩ := hf e he
  refine ⟨?_, ?_, ?_⟩ <;> intro h3 <;> have h4 := congrArg f h3 <;> linarith

omit [Fintype V] in
lemma con_joins (h : JoinsV a b v S)
    (hB : v e ≠ v (e * a)) (hB' : v e ≠ v (e * b * a)) :
    JoinsV a b (fun x => con hB hB' (v x)) (S.erase e) := by
  intro R hR x y
  have := h (R.comap (con hB hB')) (fun e' he' => ?_) x.1 y.1
  · have h2 : R (con hB hB' x.1) (con hB hB' y.1) := this
    rwa [con_self, con_self] at h2
  · by_cases hee : e' = e
    · subst hee
      show R _ _ ∧ R _ _
      rw [con_A, con_B, con_B']
      exact ⟨R.refl _, R.refl _⟩
    · exact hR e' (Finset.mem_erase.2 ⟨hee, he'⟩)

omit [DecidableEq G] in
/-- No other hexagon of the tree meets a lift of the hexagon of `e`. -/
lemma tree_disjoint (H : Hex a b D) (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V)
    {ζ : G} (hinv : ∀ x, v (ζ * x) = v x)
    (hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x)
    (he : e ∈ S) {e' : G} (he' : e' ∈ S) (hne : e' ≠ e) {x : G} (hx : x ∈ hexagon a b e') (i : ℕ) :
    x ∉ hexagon a b (ζ ^ i * e) := by
  classical
  intro hx'
  have : Nonempty V := ⟨v e⟩
  obtain ⟨f, hf⟩ := h.free hS (fun g => if g = e then 1 else 0) (fun g => if g = e then 2 else 0)
  have h1 := hf e he
  have h2 := hf e' he'
  simp only [ite_true] at h1
  simp only [hne, ite_false] at h2
  have hinv' : ∀ y, v (ζ ^ i * y) = v y := by
    intro y
    clear hx'
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, hinv, ih]
  have hexb : ∀ e x, x ∈ hexagon a b e → x * b ∈ hexagon a b e := fun e x hx => by
    rw [mem_hexagon] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have m0 := fun e => mem_hexagon_self (a := a) (b := b) e
  have m1 := fun e => hexagon_a H (m0 e)
  have m2 := fun e => hexagon_a H (hexb _ _ (m0 e))
  have hc : ∀ y ∈ hexagon a b e', f (v y) = f (v e') := by
    intro y hy
    have b1 := hvb e' he' _ (m0 e')
    have b2 := hvb e' he' _ (m1 e')
    have b3 := hvb e' he' _ (m2 e')
    rw [mem_hexagon] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [b1, b2, b3]) <;>
      linarith [h2.1, h2.2]
  have h3 : f (v x) = f (v (x * a)) := (hc x hx).trans (hc _ (hexagon_a H hx)).symm
  have b1 := hvb e he _ (m0 e)
  have b2 := hvb e he _ (m1 e)
  have b3 := hvb e he _ (m2 e)
  rcases Lifts.mem_hex hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_assoc (ζ ^ i), hinv'] at h3 <;>
    (try simp only [H.aa, H.aba, H.bb, b1, b2, b3] at h3) <;> linarith [h1.1, h1.2]

end tree

section final
variable [Fintype G] [Fintype V] {col₀ : G → G} {χ : G →* ℤˣ} {ζ e : G} {g : ℕ}

open Classical in
/-- **The lifting lemma, tree case.** `v` numbers the cycles of the quotient 2-factor. All of them
but `v e` are one cycle of `col₀`; `v e` consists of the cycles of `ζ^i e`, `i < g`. The hexagons of
`S` form a tree. Then switching the `g` lifts of `e` and one lift of every other hexagon of `S`
leaves one cycle. -/
theorem one_cycle_of_lifts (H : Hex a b D) (I : Invs a b c)
    (h0 : Valid a b c col₀) (hsurj : Function.Surjective v) (xb : χ b = -1)
    (hinv : ∀ x, v (ζ * x) = v x)
    (hreach : ∀ x y, (fac a b c col₀).Reachable x y → v x = v y)
    (hsame : ∀ x y, v x = v y → v x ≠ v e → (fac a b c col₀).Reachable x y)
    (hcover : ∀ x, v x = v e → ∃ i < g, (fac a b c col₀).Reachable x (ζ ^ i * e))
    (W : Lifts a b c col₀ χ ζ e g) (he : e ∈ S)
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨n1, n2, n3⟩ := tree_ne h hS he
  obtain ⟨col, hv, hin, hout, keep, hE, hB, hB'⟩ := W.switch H I h0 xb
  have hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x := fun e he x hx =>
    (hreach _ _ (I.adj h0 (by simp) x (by rw [hfree e he x hx]; exact I.ab.symm)).reachable).symm
  have hinv' : ∀ (i : ℕ) y, v (ζ ^ i * y) = v y := by
    intro i y
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, hinv, ih]
  have hU : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e), con n1 n2 (v x) = con n1 n2 (v e) := by
    intro i x hx
    have b1 := hvb e he _ (mem_hexagon_self e)
    have b2 := hvb e he (e * a) (mem_hexagon.2 (by simp))
    have b3 := hvb e he (e * b * a) (mem_hexagon.2 (by simp))
    rcases Lifts.mem_hex hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mul_assoc (ζ ^ i), hinv', b1, b2, b3, con_A, con_B, con_B']
  have hM : ∀ x, con n1 n2 (v x) = con n1 n2 (v e) → (fac a b c col).Reachable e x := by
    intro x hx
    rw [con_A] at hx
    rcases con_eq n1 n2 hx with h1 | ⟨h1 | h1, -⟩
    · obtain ⟨i, hi, h2⟩ := hcover x h1
      exact (hE i hi).trans (keep _ _ h2).symm
    · exact hB.trans (keep _ _ (hsame x _ h1 (by rw [h1]; exact n1.symm))).symm
    · exact hB'.trans (keep _ _ (hsame x _ h1 (by rw [h1]; exact n2.symm))).symm
  have : Fintype (Con (v (e * a)) (v (e * b * a))) := Fintype.ofFinite _
  refine one_cycle_of_tree (V := Con (v (e * a)) (v (e * b * a)))
    (v := fun x => con n1 n2 (v x)) (S := S.erase e) H I hv (fun p => ?_) (fun x y => ?_)
    (fun e' he' x hx => ?_) (con_joins h n1 n2) ?_
  · obtain ⟨x, hx⟩ := hsurj p.1
    exact ⟨x, by show con n1 n2 (v x) = p; rw [hx, con_self]⟩
  · constructor
    · intro hxy
      by_cases h1 : con n1 n2 (v x) = con n1 n2 (v e)
      · exact (hM x h1).symm.trans (hM y (hxy.symm.trans h1))
      · refine keep _ _ (hsame x y ?_ fun h2 => h1 (by rw [h2]))
        have h2 : v x ≠ v (e * a) ∧ v x ≠ v (e * b * a) :=
          ⟨fun h3 => h1 (by rw [h3, con_A, con_B]), fun h3 => h1 (by rw [h3, con_A, con_B'])⟩
        have hxy' : con n1 n2 (v y) = ⟨v x, h2⟩ := by rw [← con_of n1 n2 h2]; exact hxy.symm
        rcases con_eq n1 n2 hxy' with h3 | ⟨-, h3⟩
        · exact h3.symm
        · exact absurd (by rw [show v x = v e from h3]) h1
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons x z y hadj _ ih =>
        refine Eq.trans ?_ ih
        obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
        by_cases hx : ∃ i < g, x ∈ hexagon a b (ζ ^ i * e)
        · obtain ⟨i, hi, hx⟩ := hx
          rw [hin i hi x hx] at h1
          rcases hs with rfl | rfl | rfl
          · exact (hU i _ hx).trans (hU i _ (hexagon_a H hx)).symm
          · exact absurd rfl h1
          · have := hreach _ _ (I.adj h0 (by simp) x (s := s)
              (by rw [W.free i x hx]; exact I.ac.symm)).reachable
            beta_reduce; rw [this]
        · push Not at hx
          rw [hout x hx] at h1
          have := hreach _ _ (I.adj h0 hs x h1).reachable
          beta_reduce; rw [this]
  · have h1 := Finset.mem_erase.1 he'
    rw [hout x fun i _ => tree_disjoint H h hS hinv hvb he h1.2 h1.1 hx i]
    exact hfree e' h1.2 x hx
  · have h1 := card_con n3
    have h2 := Finset.card_erase_add_one he
    have h3 : Fintype.card (Con (v (e * a)) (v (e * b * a))) + 2 = Fintype.card V := by
      rw [← h1]; congr!
    omega

/-- The hypotheses of the lifting lemma when one cycle of the quotient 2-factor is split into `z₁`,
`z₂` as in `CoreLoop.Split`. The lifts of that cycle are the cycles of `ζ^i e`, `i < g`. -/
structure LiftSplit (a b c : G) (col₀ : G → G) (v : G → V) (z₁ z₂ : V) (l : G → Prop)
    (S : Finset G) (ζ e : G) (g : ℕ) : Prop where
  same : ∀ x y, v x = v y → v x ≠ z₁ → v x ≠ z₂ → (fac a b c col₀).Reachable x y
  cover : ∀ x, v x = z₁ ∨ v x = z₂ → ∃ i < g, (fac a b c col₀).Reachable x (ζ ^ i * e)
  reach : ∀ x y, (fac a b c col₀).Reachable x y →
    v x = v y ∨ (v x = z₁ ∨ v x = z₂) ∧ (v y = z₁ ∨ v y = z₂)
  inv : ∀ x, v (ζ * x) = v x
  mem : e ∈ S
  at₁ : v e = z₁
  at₂ : v (e * a) ≠ z₂ ∧ v (e * b * a) ≠ z₂
  lb : ∀ x, col₀ x ≠ b → (l (x * b) ↔ l x)
  lc : ∀ x, col₀ x ≠ c → (l (x * c) ↔ l x)
  la : ∀ x, col₀ x ≠ a → (l x ↔ col₀ x = b)
  l₁ : ∀ x, v x = z₁ → l x
  l₂ : ∀ x, v x = z₂ → ¬ l x
  lB : ∀ x, v x = v (e * a) ∨ v x = v (e * b * a) → col₀ x ≠ a → l x
  agree : ∀ e ∈ S, ∀ e' ∈ S, ∀ x ∈ hexagon a b e, ∀ y ∈ hexagon a b e', v x = v y → (l x ↔ l y)
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a

open Classical in
/-- **The lifting lemma, split case.** -/
theorem LiftSplit.one_cycle {z₁ z₂ : V} {l : G → Prop} (P : LiftSplit a b c col₀ v z₁ z₂ l S ζ e g)
    (H : Hex a b D) (I : Invs a b c)
    (h0 : Valid a b c col₀) (hsurj : Function.Surjective v) (hz : z₁ ≠ z₂)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (W : Lifts a b c col₀ χ ζ e g)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have he := P.mem
  obtain ⟨n1, n2, n3⟩ := tree_ne h hS he
  obtain ⟨col, hv, hin, hout, keep, hE, hB, hB'⟩ := W.switch H I h0 xb
  have hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x := by
    intro e he x hx
    have h1 := P.free e he x hx
    have h2 := (I.adj h0 (s := b) (by simp) x (by rw [h1]; exact I.ab.symm)).reachable
    have h3 := P.lb x (by rw [h1]; exact I.ab)
    rcases P.reach _ _ h2 with h | ⟨h4 | h4, h5 | h5⟩
    · exact h.symm
    · rw [h4, h5]
    · exact absurd (h3.2 (P.l₁ _ h4)) (P.l₂ _ h5)
    · exact absurd (h3.1 (P.l₁ _ h5)) (P.l₂ _ h4)
    · rw [h4, h5]
  have hinv' : ∀ (i : ℕ) y, v (ζ ^ i * y) = v y := by
    intro i y
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, P.inv, ih]
  have h2z : z₂ ≠ v (e * a) ∧ z₂ ≠ v (e * b * a) := ⟨P.at₂.1.symm, P.at₂.2.symm⟩
  have hU : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e),
      v x = z₁ ∨ v x = v (e * a) ∨ v x = v (e * b * a) := by
    intro i x hx
    have b1 := hvb e he _ (mem_hexagon_self e)
    have b2 := hvb e he (e * a) (mem_hexagon.2 (by simp))
    have b3 := hvb e he (e * b * a) (mem_hexagon.2 (by simp))
    rcases Lifts.mem_hex hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mul_assoc (ζ ^ i), hinv', b1, b2, b3, P.at₁, true_or, or_true]
  have cz : ∀ x, v x = z₁ ∨ v x = v (e * a) ∨ v x = v (e * b * a) →
      con n1 n2 (v x) = con n1 n2 z₁ := by
    rw [← P.at₁]
    rintro x (h1 | h1 | h1) <;> simp only [h1, con_A, con_B, con_B']
  have zc : ∀ x, con n1 n2 (v x) = con n1 n2 z₁ →
      v x = z₁ ∨ v x = v (e * a) ∨ v x = v (e * b * a) := by
    intro x hx
    rw [← P.at₁, con_A] at hx
    rcases con_eq n1 n2 hx with h1 | ⟨h1, -⟩
    · exact Or.inl (h1.trans P.at₁)
    · exact Or.inr h1
  have zc2 : ∀ x, con n1 n2 (v x) = con n1 n2 z₂ → v x = z₂ := by
    intro x hx
    rw [con_of n1 n2 h2z] at hx
    rcases con_eq n1 n2 hx with h1 | ⟨-, h1⟩
    · exact h1
    · exact absurd (P.at₁.symm.trans h1.symm) hz
  have ceq : ∀ x y, con n1 n2 (v x) = con n1 n2 (v y) → con n1 n2 (v x) ≠ con n1 n2 z₁ →
      v x = v y := by
    intro x y hxy h1
    have h2 : v x ≠ v (e * a) ∧ v x ≠ v (e * b * a) :=
      ⟨fun h3 => h1 (cz x (by tauto)), fun h3 => h1 (cz x (by tauto))⟩
    rw [con_of n1 n2 h2] at hxy
    rcases con_eq n1 n2 hxy.symm with h3 | ⟨-, h3⟩
    · exact h3.symm
    · exact absurd (cz x (Or.inl (h3.trans P.at₁))) h1
  have hsameB : ∀ x y, v x = v y → (v y = v (e * a) ∨ v y = v (e * b * a)) →
      (fac a b c col₀).Reachable x y := by
    intro x y hxy h1
    refine P.same x y hxy ?_ ?_ <;> rw [hxy] <;> rcases h1 with h1 | h1 <;> rw [h1]
    exacts [P.at₁ ▸ n1.symm, P.at₁ ▸ n2.symm, P.at₂.1, P.at₂.2]
  have hM : ∀ x, v x = z₂ ∨ v x = z₁ ∨ v x = v (e * a) ∨ v x = v (e * b * a) →
      (fac a b c col).Reachable e x := by
    have hc : ∀ x, v x = z₁ ∨ v x = z₂ → (fac a b c col).Reachable e x := fun x hx => by
      obtain ⟨i, hi, h2⟩ := P.cover x hx
      exact (hE i hi).trans (keep _ _ h2).symm
    rintro x (h1 | h1 | h1 | h1)
    · exact hc x (Or.inr h1)
    · exact hc x (Or.inl h1)
    · exact hB.trans (keep _ _ (hsameB x _ h1 (Or.inl rfl))).symm
    · exact hB'.trans (keep _ _ (hsameB x _ h1 (Or.inr rfl))).symm
  have : Fintype (Con (v (e * a)) (v (e * b * a))) := Fintype.ofFinite _
  have hsurj' : Function.Surjective fun x => con n1 n2 (v x) := fun p => by
    obtain ⟨x, hx⟩ := hsurj p.1
    exact ⟨x, by show con n1 n2 (v x) = p; rw [hx, con_self]⟩
  have hz' : con n1 n2 z₁ ≠ con n1 n2 z₂ := by
    intro h1
    obtain ⟨x, hx⟩ := hsurj z₁
    have := zc2 x (by rw [hx]; exact h1)
    exact hz (hx.symm.trans this)
  let l' : G → Prop := fun x => l x ∨ v x = v (e * a) ∨ v x = v (e * b * a)
  -- edges of `col₀` do not leave `B`, `B'`
  have stay : ∀ x y, (fac a b c col₀).Reachable x y →
      ((v x = v (e * a) ∨ v x = v (e * b * a)) ↔ (v y = v (e * a) ∨ v y = v (e * b * a))) := by
    intro x y hxy
    rcases P.reach x y hxy with h1 | ⟨h1, h2⟩
    · rw [h1]
    · have k : ∀ w, w = z₁ ∨ w = z₂ → ¬ (w = v (e * a) ∨ w = v (e * b * a)) := by
        rintro w (rfl | rfl)
        · rw [← P.at₁]; exact not_or.2 ⟨n1, n2⟩
        · exact not_or.2 h2z
      exact iff_of_false (k _ h1) (k _ h2)
  have Q : Split a b c col (fun x => con n1 n2 (v x)) (con n1 n2 z₁) (con n1 n2 z₂) l'
      (S.erase e) := by
    refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_,
      fun x hx => ?_, fun x hx => ?_, fun e₁ h₁ e₂ h₂ x hx y hy hxy => ?_, fun e' he' x hx => ?_⟩
    · by_cases h1 : con n1 n2 (v x) = con n1 n2 z₁
      · exact (hM x (Or.inr (zc x h1))).symm.trans (hM y (Or.inr (zc y (hxy.symm.trans h1))))
      · have h2 := ceq x y hxy h1
        by_cases h3 : v x = z₂
        · exact (hM x (Or.inl h3)).symm.trans (hM y (Or.inl (h2 ▸ h3)))
        · exact keep _ _ (P.same x y h2 (fun h => h1 (by rw [h])) h3)
    · obtain ⟨w⟩ := hxy
      induction w with
      | nil => exact Or.inl rfl
      | @cons x z y hadj _ ih =>
        have h0' : con n1 n2 (v x) = con n1 n2 (v z) ∨
            (con n1 n2 (v x) = con n1 n2 z₁ ∨ con n1 n2 (v x) = con n1 n2 z₂) ∧
              (con n1 n2 (v z) = con n1 n2 z₁ ∨ con n1 n2 (v z) = con n1 n2 z₂) := by
          have red : (fac a b c col₀).Reachable x z → _ := fun hr => (P.reach x z hr).imp
            (congrArg (con n1 n2)) (And.imp (Or.imp (congrArg (con n1 n2)) (congrArg (con n1 n2)))
              (Or.imp (congrArg (con n1 n2)) (congrArg (con n1 n2))))
          obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
          by_cases hx : ∃ i < g, x ∈ hexagon a b (ζ ^ i * e)
          · obtain ⟨i, hi, hx⟩ := hx
            rw [hin i hi x hx] at h1
            rcases hs with rfl | rfl | rfl
            · exact Or.inl ((cz _ (hU i _ hx)).trans (cz _ (hU i _ (hexagon_a H hx))).symm)
            · exact absurd rfl h1
            · exact red (I.adj h0 (by simp) x (s := s)
                (by rw [W.free i x hx]; exact I.ac.symm)).reachable
          · push Not at hx
            rw [hout x hx] at h1
            exact red (I.adj h0 hs x h1).reachable
        beta_reduce at ih ⊢
        rcases h0' with h1 | ⟨h1, h2⟩
        · rw [h1]; exact ih
        · rcases ih with h3 | h3
          · exact Or.inr ⟨h1, h3 ▸ h2⟩
          · exact Or.inr ⟨h1, h3.2⟩
    · have hx' : ∀ i < g, x ∉ hexagon a b (ζ ^ i * e) := fun i hi h => hx (hin i hi x h)
      rw [hout x hx'] at hx
      have h1 := stay _ _ (I.adj h0 (s := b) (by simp) x (Ne.symm hx)).reachable
      simp only [l', P.lb x hx, h1]
    · have hx' : col₀ x ≠ c := by
        by_cases h1 : ∃ i < g, x ∈ hexagon a b (ζ ^ i * e)
        · obtain ⟨i, hi, h1⟩ := h1
          rw [W.free i x h1]; exact I.ac
        · push Not at h1; rwa [hout x h1] at hx
      have h1 := stay _ _ (I.adj h0 (s := c) (by simp) x (Ne.symm hx')).reachable
      simp only [l', P.lc x hx', h1]
    · by_cases h1 : ∃ i < g, x ∈ hexagon a b (ζ ^ i * e)
      · obtain ⟨i, hi, h1⟩ := h1
        exact iff_of_true ((hU i x h1).imp (P.l₁ x) id) (hin i hi x h1)
      · push Not at h1
        rw [hout x h1] at hx ⊢
        rw [← P.la x hx]
        exact ⟨fun h => h.elim id fun h => P.lB x h hx, Or.inl⟩
    · obtain ⟨x, hx⟩ := hsurj z₁
      obtain ⟨y, hy⟩ := hsurj z₂
      exact ⟨x, y, by rw [hx], by rw [hy], (hM x (Or.inr (Or.inl hx))).symm.trans (hM y (Or.inl hy))⟩
    · exact (zc x hx).imp (P.l₁ x) id
    · have h1 := zc2 x hx
      rintro (h2 | h2)
      · exact P.l₂ x h1 h2
      · rw [h1] at h2; exact h2.elim h2z.1 h2z.2
    · by_cases h1 : con n1 n2 (v x) = con n1 n2 z₁
      · exact iff_of_true ((zc x h1).imp (P.l₁ x) id)
          ((zc y (hxy.symm.trans h1)).imp (P.l₁ y) id)
      · have h2 := ceq x y hxy h1
        have h3 := P.agree e₁ (Finset.mem_of_mem_erase h₁) e₂ (Finset.mem_of_mem_erase h₂) x hx y hy h2
        simp only [l', h3, h2]
    · have h1 := Finset.mem_erase.1 he'
      rw [hout x fun i _ => tree_disjoint H h hS P.inv hvb he h1.2 h1.1 hx i]
      exact P.free e' h1.2 x hx
  refine Q.one_cycle I hv H hsurj' hz' xa xb xc (con_joins h n1 n2) ?_
  have h1 := card_con n3
  have h2 := Finset.card_erase_add_one he
  have h3 : Fintype.card (Con (v (e * a)) (v (e * b * a))) + 2 = Fintype.card V := by
    rw [← h1]; congr!
  omega

end final

end OddOverlap
