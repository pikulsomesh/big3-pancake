import OddOverlap.Quot

/-! The lifting lemma (`ODD_OVERLAP.md`, Lemma L) when several cycles of the quotient 2-factor have
more than one lift: each of them has its own hexagon, which is switched in several lifts. -/

namespace Reflection

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap
open Classical

universe u w

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-! ### Two 2-factors that agree on some cycles -/

section transfer
variable {col col' : G → G} {P : G → Prop} (I : Invs a b c) (h0 : Valid a b c col)
  (h0' : Valid a b c col') (hP : ∀ x y, (fac a b c col).Reachable x y → P x → P y)
  (he : ∀ x, P x → col' x = col x)
include I h0 h0' hP he

lemma adj_transfer {x y : G} (hx : P x) (h : (fac a b c col).Adj x y) :
    (fac a b c col').Adj x y := by
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
  exact I.adj h0' hs x (by rwa [he x hx])

lemma reach_transfer {x y : G} (hx : P x) (h : (fac a b c col).Reachable x y) :
    (fac a b c col').Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | cons h _ ih =>
    exact (adj_transfer I h0 h0' hP he hx h).reachable.trans (ih (hP _ _ h.reachable hx))

lemma reach_back {x y : G} (hx : P x) (h : (fac a b c col').Reachable x y) :
    (fac a b c col).Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons x z y h _ ih =>
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
    have h2 := (I.adj h0 hs x (by rwa [← he x hx])).reachable
    exact h2.trans (ih (hP _ _ h2 hx))

lemma lifts_transfer {ζ e : G} {g : ℕ} (W : Lifts a b c col χ ζ e g)
    (hh : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e), P x) : Lifts a b c col' χ ζ e g := by
  have m1 : ∀ i : ℕ, ζ ^ i * (e * a) ∈ hexagon a b (ζ ^ i * e) := fun i =>
    mem_hexagon.2 (by simp [mul_assoc])
  have m2 : ∀ i : ℕ, ζ ^ i * (e * b * a * b) ∈ hexagon a b (ζ ^ i * e) := fun i =>
    mem_hexagon.2 (by simp [mul_assoc])
  have cut : ∀ {x y : G}, P x → (cutFac a b c col (liftSet a b ζ e)).Reachable x y →
      (cutFac a b c col' (liftSet a b ζ e)).Reachable x y := by
    rintro x y hx ⟨w⟩
    induction w with
    | nil => exact .refl _
    | cons h _ ih =>
      have h1 : (cutFac a b c col' (liftSet a b ζ e)).Adj _ _ :=
        ⟨adj_transfer I h0 h0' hP he hx h.1, h.2⟩
      exact h1.reachable.trans (ih (hP _ _ h.1.reachable hx))
  have bk := fun {x y} hx => reach_back I h0 h0' hP he (x := x) (y := y) hx
  exact ⟨W.odd, W.le, W.sign, fun i x hx => by rw [he x (hh i x hx)]; exact W.free i x hx,
    fun i hi j hj h => W.distinct i hi j hj (bk (hh i _ (mem_hexagon_self _)) h),
    fun i j h => W.ne₁ i j (bk (hh i _ (mem_hexagon_self _)) h),
    fun i j h => W.ne₂ i j (bk (hh i _ (mem_hexagon_self _)) h),
    fun i j h => W.ne₃ i j (bk (hh i _ (m1 i)) h),
    fun i => cut (hh i _ (m1 i)) (W.arc₁ i), fun i => cut (hh i _ (m2 i)) (W.arc₂ i)⟩

end transfer

/-- A tree `S` of untouched hexagons on the vertices `v`; the vertex of each `e ∈ T ⊆ S` consists of
the `g e` cycles of `(ζ e)^i e`, `i < g e`, the others are one cycle. -/
structure Mul (a b c : G) (χ : G →* ℤˣ) (ζ : G → G) (g : G → ℕ) {V : Type w} [Fintype V]
    (col : G → G) (v : G → V) (S T : Finset G) : Prop where
  valid : Valid a b c col
  surj : Function.Surjective v
  sub : T ⊆ S
  inv : ∀ e ∈ T, ∀ x, v (ζ e * x) = v x
  reach : ∀ x y, (fac a b c col).Reachable x y → v x = v y
  same : ∀ x y, v x = v y → (∀ e ∈ T, v x ≠ v e) → (fac a b c col).Reachable x y
  cover : ∀ e ∈ T, ∀ x, v x = v e → ∃ i < g e, (fac a b c col).Reachable x (ζ e ^ i * e)
  lifts : ∀ e ∈ T, Lifts a b c col χ (ζ e) e (g e)
  dis : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ hexagon a b e, ∀ y ∈ hexagon a b e', v x ≠ v y
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a
  joins : JoinsV a b v S
  card : 2 * S.card + 1 ≤ Fintype.card V

section
variable [Fintype G] {V : Type w} [Fintype V] {ζ : G → G} {g : G → ℕ} {col : G → G} {v : G → V}
  {S T : Finset G}

lemma Mul.step (M : Mul a b c χ ζ g col v S T) (H : Hex a b D) (I : Invs a b c) (xb : χ b = -1)
    {e : G} (he : e ∈ T) : ∃ (V' : Type w) (_ : Fintype V') (col' : G → G) (v' : G → V'),
      Mul a b c χ ζ g col' v' (S.erase e) (T.erase e) := by
  have heS := M.sub he
  obtain ⟨n1, n2, n3⟩ := tree_ne M.joins M.card heS
  obtain ⟨col', hv, hin, hout, keep, hE, hB, hB'⟩ := (M.lifts e he).switch H I M.valid xb
  have hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x := fun e he x hx =>
    (M.reach _ _ (I.adj M.valid (by simp) x (by
      rw [M.free e he x hx]; exact I.ab.symm)).reachable).symm
  have hinv' : ∀ e ∈ T, ∀ (i : ℕ) y, v (ζ e ^ i * y) = v y := by
    intro e he i y
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, M.inv e he, ih]
  -- the vertices of the lifts are those of the hexagon
  have hlift : ∀ e ∈ T, ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e ^ i * e), ∃ y ∈ hexagon a b e, v x = v y := by
    intro e he i x hx
    refine ⟨(ζ e ^ i)⁻¹ * x, ?_, ?_⟩
    · rw [mem_hexagon] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mul_assoc, inv_mul_cancel_left,
        true_or, or_true]
    · have := hinv' e he i ((ζ e ^ i)⁻¹ * x)
      rwa [mul_inv_cancel_left] at this
  have b1 := hvb e heS _ (mem_hexagon_self e)
  have b2 := hvb e heS (e * a) (mem_hexagon.2 (by simp))
  have b3 := hvb e heS (e * b * a) (mem_hexagon.2 (by simp))
  have trip : ∀ y ∈ hexagon a b e, v y = v e ∨ v y = v (e * a) ∨ v y = v (e * b * a) := by
    intro y hy
    rw [mem_hexagon] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [b1, b2, b3, true_or, or_true]
  let P : G → Prop := fun x => v x ≠ v e ∧ v x ≠ v (e * a) ∧ v x ≠ v (e * b * a)
  have hPr : ∀ x y, (fac a b c col).Reachable x y → P x → P y := fun x y h hx => by
    have := M.reach _ _ h
    simp only [P] at hx ⊢
    rwa [← this]
  have hPU : ∀ x, P x → ∀ i : ℕ, x ∉ hexagon a b (ζ e ^ i * e) := fun x hx i h => by
    obtain ⟨y, hy, h1⟩ := hlift e he i x h
    rcases trip y hy with h2 | h2 | h2
    exacts [hx.1 (h1.trans h2), hx.2.1 (h1.trans h2), hx.2.2 (h1.trans h2)]
  have hPc : ∀ x, P x → col' x = col x := fun x hx => hout x fun i _ => hPU x hx i
  have cP : ∀ x (hx : P x), con n1 n2 (v x) = ⟨v x, hx.2⟩ := fun x hx => con_of n1 n2 hx.2
  have cN : ∀ x, ¬ P x → con n1 n2 (v x) = con n1 n2 (v e) := by
    intro x hx
    rw [con_A]
    by_cases h1 : v x = v e
    · rw [h1, con_A]
    by_cases h2 : v x = v (e * a)
    · rw [h2, con_B]
    · have h3 : v x = v (e * b * a) := by
        by_contra h3; exact hx ⟨h1, h2, h3⟩
      rw [h3, con_B']
  have cPP : ∀ x y, P x → con n1 n2 (v x) = con n1 n2 (v y) → v x = v y := by
    intro x y hx h
    rw [cP x hx] at h
    rcases con_eq n1 n2 h.symm with h1 | ⟨-, h1⟩
    · exact h1.symm
    · exact absurd h1 hx.1
  have cPe : ∀ x, P x → con n1 n2 (v x) ≠ con n1 n2 (v e) := fun x hx h => hx.1 (cPP x e hx h)
  have hexP : ∀ e' ∈ T.erase e, ∀ x ∈ hexagon a b e', P x := by
    intro e' he' x hx
    have h1 := Finset.mem_erase.1 he'
    have h2 := M.dis e' h1.2 e he h1.1 x hx
    exact ⟨h2 _ (mem_hexagon_self e), h2 _ (mem_hexagon.2 (by simp)), h2 _ (mem_hexagon.2 (by simp))⟩
  have hexP' : ∀ e' ∈ T.erase e, ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e' ^ i * e'), P x := by
    intro e' he' i x hx
    obtain ⟨y, hy, h⟩ := hlift e' (Finset.mem_erase.1 he').2 i x hx
    have := hexP e' he' y hy
    simp only [P] at this ⊢
    rwa [h]
  have hM : ∀ x, ¬ P x → (fac a b c col').Reachable e x := by
    intro x hx
    have ns : ∀ y ∈ hexagon a b e, v y ≠ v e → v x = v y → (fac a b c col').Reachable x y := by
      intro y hy hye h1
      refine keep _ _ (M.same x _ h1 fun e' he' h2 => ?_)
      by_cases hee : e' = e
      · subst hee; exact hye (h1.symm.trans h2)
      · exact M.dis e he e' he' (Ne.symm hee) y hy e' (mem_hexagon_self e') (h1.symm.trans h2)
    by_cases h1 : v x = v e
    · obtain ⟨i, hi, h2⟩ := M.cover e he x h1
      exact (hE i hi).trans (keep _ _ h2).symm
    by_cases h2 : v x = v (e * a)
    · exact hB.trans (ns _ (mem_hexagon.2 (by simp)) n1.symm h2).symm
    · have h3 : v x = v (e * b * a) := by
        by_contra h3; exact hx ⟨h1, h2, h3⟩
      exact hB'.trans (ns _ (mem_hexagon.2 (by simp)) n2.symm h3).symm
  have hUb : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e ^ i * e), ¬ P x := fun i x hx h => hPU x h i hx
  have fT : Fintype (Con (v (e * a)) (v (e * b * a))) := Fintype.ofFinite _
  refine ⟨Con (v (e * a)) (v (e * b * a)), fT, col', fun x => con n1 n2 (v x), hv, fun p => ?_,
    Finset.erase_subset_erase _ M.sub, fun e' he' x => ?_, fun x y h => ?_, fun x y hxy hx => ?_,
    fun e' he' x hx => ?_, fun e' he' => ?_, fun e₁ h1 e₂ h2 h x hx y hy h3 => ?_,
    fun e' he' x hx => ?_, con_joins M.joins n1 n2, ?_⟩
  · obtain ⟨x, hx⟩ := M.surj p.1
    exact ⟨x, by show con n1 n2 (v x) = p; rw [hx, con_self]⟩
  · beta_reduce; rw [M.inv e' (Finset.mem_erase.1 he').2]
  · beta_reduce
    by_cases hx : P x
    · rw [M.reach x y (reach_back I M.valid hv hPr hPc hx h)]
    · by_cases hy : P y
      · have := hPr _ _ (reach_back I M.valid hv hPr hPc hy h.symm) hy
        exact absurd this hx
      · rw [cN x hx, cN y hy]
  · by_cases hP : P x
    · refine keep _ _ (M.same x y (cPP x y hP hxy) fun e' he' h => ?_)
      by_cases hee : e' = e
      · subst hee; exact hP.1 h
      · exact hx e' (Finset.mem_erase.2 ⟨hee, he'⟩) (by beta_reduce; rw [h])
    · have hy : ¬ P y := fun hy => cPe y hy (hxy.symm.trans (cN x hP))
      exact (hM x hP).symm.trans (hM y hy)
  · have h1 := hexP e' he' e' (mem_hexagon_self e')
    obtain ⟨i, hi, h2⟩ := M.cover e' (Finset.mem_erase.1 he').2 x (cPP _ _ h1 hx.symm).symm
    exact ⟨i, hi, keep _ _ h2⟩
  · exact lifts_transfer I M.valid hv hPr hPc (M.lifts e' (Finset.mem_erase.1 he').2) (hexP' e' he')
  · exact M.dis e₁ (Finset.mem_erase.1 h1).2 e₂ (Finset.mem_erase.1 h2).2 h x hx y hy
      (cPP _ _ (hexP e₁ h1 x hx) h3)
  · have h1 := Finset.mem_erase.1 he'
    rw [hout x fun i _ => tree_disjoint H M.joins M.card (M.inv e he) hvb heS h1.2 h1.1 hx i]
    exact M.free e' h1.2 x hx
  · have h1 := card_con n3
    have h2 := Finset.card_erase_add_one heS
    have h3 := M.card
    have h4 : Fintype.card (Con (v (e * a)) (v (e * b * a))) + 2 = Fintype.card V := by
      rw [← h1]; congr!
    omega

/-- **The lifting lemma for several cycles.** -/
theorem Mul.one_cycle (H : Hex a b D) (I : Invs a b c) (xb : χ b = -1) :
    ∀ (k : ℕ) (V : Type w) (_ : Fintype V) (col : G → G) (v : G → V) (S T : Finset G),
      Mul a b c χ ζ g col v S T → T.card = k →
      ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  intro k
  induction k with
  | zero =>
    intro V _ col v S T M hT
    rw [Finset.card_eq_zero] at hT
    subst hT
    exact one_cycle_of_tree H I M.valid M.surj
      (fun x y => ⟨fun h => M.same x y h (by simp), M.reach x y⟩) M.free M.joins M.card
  | succ k ih =>
    intro V _ col v S T M hT
    obtain ⟨e, he⟩ : T.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨V', hV', col', v', M'⟩ := M.step H I xb he
    exact ih V' hV' col' v' _ _ M' (by rw [Finset.card_erase_of_mem he]; omega)

end

/-! ### Switching one hexagon of a tree -/

/-- `S` is a tree of untouched hexagons on the cycles of `col`, numbered by `v`. -/
structure TreeOn (a b c : G) {V : Type w} [Fintype V] (col : G → G) (v : G → V) (S : Finset G) :
    Prop where
  valid : Valid a b c col
  surj : Function.Surjective v
  iff : ∀ x y, v x = v y ↔ (fac a b c col).Reachable x y
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a
  joins : JoinsV a b v S
  card : 2 * S.card + 1 ≤ Fintype.card V

lemma TreeOn.switch [Fintype G] {V : Type w} [Fintype V] {col : G → G} {v : G → V} {S : Finset G}
    (M : TreeOn a b c col v S) (H : Hex a b D) (I : Invs a b c) {e : G} (he : e ∈ S) :
    ∃ (V' : Type w) (_ : Fintype V') (col' : G → G) (v' : G → V'),
      TreeOn a b c col' v' (S.erase e) ∧ (∀ x, x ∉ hexagon a b e → col' x = col x) ∧
      (∀ x, v x = v e ∨ v x = v (e * a) ∨ v x = v (e * b * a) → v' x = v' e) ∧
      (∀ x y, v' x = v' y → v x ≠ v e → v x ≠ v (e * a) → v x ≠ v (e * b * a) → v x = v y) ∧
      ∀ x y, v x = v y → v' x = v' y := by
  obtain ⟨n1, n2, n3⟩ := tree_ne M.joins M.card he
  have h00 : Sw a b c col ∅ col := ⟨M.valid, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩
  obtain ⟨col', S', -, hout⟩ := h00.insert_col H I M.valid e (M.free e he) v
    ⟨fun x y h => (M.iff x y).2 h, by simp⟩ n1 n2 n3
  have hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x := fun e he x hx =>
    ((M.iff _ _).2 (I.adj M.valid (by simp) x (by
      rw [M.free e he x hx]; exact I.ab.symm)).reachable).symm
  have cc : ∀ x, v x = v e ∨ v x = v (e * a) ∨ v x = v (e * b * a) →
      con n1 n2 (v x) = con n1 n2 (v e) := by
    rintro x (h | h | h) <;> rw [h]
    · rw [con_A, con_B]
    · rw [con_A, con_B']
  have cP : ∀ x y, con n1 n2 (v x) = con n1 n2 (v y) → v x ≠ v e → v x ≠ v (e * a) →
      v x ≠ v (e * b * a) → v x = v y := by
    intro x y h h1 h2 h3
    rw [con_of n1 n2 ⟨h2, h3⟩] at h
    rcases con_eq n1 n2 h.symm with h4 | ⟨-, h4⟩
    · exact h4.symm
    · exact absurd h4 h1
  have hr := S'.rT e (by simp)
  have hM : ∀ x, v x = v e ∨ v x = v (e * a) ∨ v x = v (e * b * a) →
      (fac a b c col').Reachable e x := by
    rintro x (h | h | h)
    · exact (S'.keep _ _ ((M.iff _ _).1 h)).symm
    · exact hr.1.trans (S'.keep _ _ ((M.iff _ _).1 h)).symm
    · exact hr.2.trans (S'.keep _ _ ((M.iff _ _).1 h)).symm
  have hgl : Glue a b c col (insert e ∅) (Setoid.ker fun x => con n1 n2 (v x)) := by
    refine ⟨fun x y h => congrArg (con n1 n2) ((M.iff x y).2 h), fun e' he' => ?_⟩
    obtain rfl : e' = e := by simpa using he'
    exact ⟨(cc _ (by simp)).symm, (cc _ (by simp)).symm⟩
  have fT : Fintype (Con (v (e * a)) (v (e * b * a))) := Fintype.ofFinite _
  refine ⟨Con (v (e * a)) (v (e * b * a)), fT, col', fun x => con n1 n2 (v x),
    ⟨S'.valid, fun p => ?_, fun x y => ⟨fun h => ?_, ?_⟩, fun e' he' x hx => ?_,
      con_joins M.joins n1 n2, ?_⟩, hout, cc, cP,
      fun x y h => congrArg (con n1 n2) h⟩
  · obtain ⟨x, hx⟩ := M.surj p.1
    exact ⟨x, by show con n1 n2 (v x) = p; rw [hx, con_self]⟩
  · by_cases hx : v x = v e ∨ v x = v (e * a) ∨ v x = v (e * b * a)
    · by_cases hy : v y = v e ∨ v y = v (e * a) ∨ v y = v (e * b * a)
      · exact (hM x hx).symm.trans (hM y hy)
      · push Not at hy
        exact absurd (cP y e (h.symm.trans (cc x hx)) hy.1 hy.2.1 hy.2.2) hy.1
    · push Not at hx
      exact S'.keep _ _ ((M.iff _ _).1 (cP x y h hx.1 hx.2.1 hx.2.2))
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (S'.const I M.valid hgl h).trans ih
  · have h1 := Finset.mem_erase.1 he'
    have := tree_disjoint H M.joins M.card (ζ := 1) (fun x => by rw [one_mul]) hvb he h1.2 h1.1 hx 0
    rw [pow_zero, one_mul] at this
    rw [hout x this]
    exact M.free e' h1.2 x hx
  · have h1 := card_con n3
    have h2 := Finset.card_erase_add_one he
    have h3 := M.card
    have h4 : Fintype.card (Con (v (e * a)) (v (e * b * a))) + 2 = Fintype.card V := by
      rw [← h1]; congr!
    omega

/-! ### Input in the quotient -/

section quot
variable {Q : Type u} [Group Q] [Fintype G] {n : ℕ} {π : G →* Q} {cq : Q → Q}
  {V : Type w} [Fintype V] {v : Q → V} {S T : Finset Q}

/-- **The lifting lemma for a quotient, several cycles.** `S` is a tree of untouched hexagons on the
cycles of a 2-factor of `Q = G/K`. The two other points of each `e ∈ T ⊆ S` are untouched circles; no
two hexagons of `T` meet a common cycle; all cycles other than those of `e ∈ T` are single in `G`. -/
theorem lift_many (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π) (hker : π.ker = Ker b c n)
    (Iq : Invs (π a) (π b) (π c)) (M : TreeOn (π a) (π b) (π c) cq v S) (hT : T ⊆ S)
    (h1 : ∀ e ∈ T, Circle (π a) (D.map π) cq (e * π a))
    (h2 : ∀ e ∈ T, Circle (π a) (D.map π) cq (e * π b * π a))
    (hdis : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ hexagon (π a) (π b) e, ∀ y ∈ hexagon (π a) (π b) e',
      v x ≠ v y)
    (hsingle : ∀ x : G, (∀ e ∈ T, v (π x) ≠ v e) → ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable x (κ * x)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have h0 := M.valid
  let σ : Q → G := Function.surjInv hπ
  have hσ : ∀ q, π (σ q) = q := Function.surjInv_eq hπ
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c cq (κ * x) = pull π a b c cq x :=
    fun κ hκ x => pull_ker (hk κ hκ) x
  have hS2 : ∀ q ∈ S, ∃ x ∈ S.image σ, π x = q := fun q hq =>
    ⟨σ q, Finset.mem_image_of_mem _ hq, hσ q⟩
  have hfree : ∀ e ∈ S.image σ, ∀ x ∈ hexagon a b e, pull π a b c cq x = a := by
    intro e he x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    rw [pull_iff Iq h0 I (by simp)]
    exact M.free q hq _ (by have := map_hexagon (π := π) hx; rwa [hσ] at this)
  have hsub : T.image σ ⊆ S.image σ := Finset.image_subset_image hT
  have hTq : ∀ e ∈ T.image σ, π e ∈ T := fun e he => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he; rwa [hσ]
  have hL : ∀ e : G, ∃ (ζ : G) (g : ℕ), e ∈ T.image σ → ζ ∈ Ker b c n ∧
      Lifts a b c (pull π a b c cq) χ ζ e g ∧ ∀ κ ∈ Ker b c n, ∃ i < g,
        (fac a b c (pull π a b c cq)).Reachable (κ * e) (ζ ^ i * e) := by
    intro e
    by_cases he : e ∈ T.image σ
    · obtain ⟨ζ, hz, g, W, hc⟩ := exists_lifts O H I (pull_valid Iq h0) xb xc hinv
        (hfree e (hsub he)) (pull_circle Iq h0 I (by simpa using h1 _ (hTq e he)))
        (pull_circle Iq h0 I (by simpa using h2 _ (hTq e he)))
      exact ⟨ζ, g, fun _ => ⟨hz, W, hc⟩⟩
    · exact ⟨1, 0, fun h => absurd h he⟩
  choose ζ g hL using hL
  have hsame : ∀ x y, v (π x) = v (π y) → ∃ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable (κ * x) y := fun x y h => by
    have := pull_same Iq h0 I ((M.iff _ _).1 h)
    rwa [hker] at this
  refine Mul.one_cycle (χ := χ) (ζ := ζ) (g := g) H.toHex I xb _ V inferInstance (pull π a b c cq)
    (fun x => v (π x)) (S.image σ) (T.image σ) ⟨pull_valid Iq h0, M.surj.comp hπ, hsub,
      fun e he x => ?_, fun x y h => (M.iff _ _).2 (pull_down Iq h0 h), fun x y hxy hx => ?_,
      fun e he x hx => ?_, fun e he => (hL e he).2.1, fun e he e' he' hne x hx y hy => ?_, hfree,
      joins_pull hS2 M.joins, ?_⟩ rfl
  · beta_reduce; rw [map_mul, hk _ (hL e he).1, one_mul]
  · obtain ⟨κ, hκ, h3⟩ := hsame x y hxy
    refine (hsingle x (fun e he => ?_) κ hκ).trans h3
    have := hx (σ e) (Finset.mem_image_of_mem _ he)
    rwa [hσ] at this
  · obtain ⟨κ, hκ, h3⟩ := hsame x e hx
    obtain ⟨i, hi, h4⟩ := (hL e he).2.2 κ⁻¹ (inv_mem hκ)
    refine ⟨i, hi, SimpleGraph.Reachable.trans ?_ h4⟩
    have := OddOverlap.reach_mul (hinv κ⁻¹ (inv_mem hκ)) h3
    rwa [inv_mul_cancel_left] at this
  · refine hdis _ (hTq e he) _ (hTq e' he') (fun h => hne ?_) _ (map_hexagon hx) _ (map_hexagon hy)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 he'
    rw [hσ, hσ] at h; rw [h]
  · have := M.card
    have h3 : (S.image σ).card ≤ S.card := Finset.card_image_le
    omega

end quot

end Reflection
