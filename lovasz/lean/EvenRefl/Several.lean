import EvenRefl.Lifts

/-! The lifting lemma for several cycles: a vertex of the tree may consist of an odd number of lifts of
one cycle that are not all of its lifts. -/

namespace EvenRefl

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Reflection
open Classical

universe u w

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

section
variable {V : Type*} [Fintype V] {v : G → V} {S : Finset G} {e : G}

/-- No other hexagon of the tree meets a lift of the hexagon of `e`. -/
lemma tree_disjointN (H : Hex a b D) (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V)
    {ζ : G} (hinv : ∀ x ∈ hexagon a b e, v (ζ * x) = v x)
    (hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x)
    (he : e ∈ S) {e' : G} (he' : e' ∈ S) (hne : e' ≠ e) {x : G} (hx : x ∈ hexagon a b e') :
    x ∉ hexagon a b (ζ * e) := by
  classical
  intro hx'
  have : Nonempty V := ⟨v e⟩
  obtain ⟨f, hf⟩ := h.free hS (fun g => if g = e then 1 else 0) (fun g => if g = e then 2 else 0)
  have h1 := hf e he
  have h2 := hf e' he'
  simp only [ite_true] at h1
  simp only [hne, ite_false] at h2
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
  have m3 := fun e => hexb e _ (m0 e)
  have m4 := fun e => hexb e _ (m1 e)
  have m5 := fun e => hexb e _ (m2 e)
  have hx'' : x = ζ * e ∨ x = ζ * (e * b) ∨ x = ζ * (e * a) ∨ x = ζ * (e * a * b) ∨
      x = ζ * (e * b * a) ∨ x = ζ * (e * b * a * b) := by
    simpa only [mem_hexagon, mul_assoc] using hx'
  have m0' := m0 e
  have m1' := m1 e
  have m2' := m2 e
  have m3' := m3 e
  have m4' := m4 e
  have m5' := m5 e
  have e4 : e * a * b * a = e * b * a * b := by rw [H.aba]
  have e5 : e * b * a * b * a = e * a * b := by rw [← e4, H.aa]
  rcases hx'' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_assoc ζ, H.aa, e4, e5, hinv _ m0', hinv _ m1', hinv _ m2', hinv _ m3', hinv _ m4',
      hinv _ m5', b1, b2, b3] at h3 <;> linarith [h1.1, h1.2]

end

/-- A tree `S` of untouched hexagons on the vertices `v`; the vertex of each `e ∈ T ⊆ S` consists of
the `g e` cycles of `(ζ e)^i e`, `i < g e`, the others are one cycle. -/
structure MulN (a b c : G) (χ : G →* ℤˣ) (ζ : G → G) (g : G → ℕ) {V : Type w} [Fintype V]
    (col : G → G) (v : G → V) (S T : Finset G) : Prop where
  valid : Valid a b c col
  surj : Function.Surjective v
  sub : T ⊆ S
  inv : ∀ e ∈ T, ∀ i < g e, ∀ x ∈ hexagon a b e, v (ζ e ^ i * x) = v x
  reach : ∀ x y, (fac a b c col).Reachable x y → v x = v y
  same : ∀ x y, v x = v y → (∀ e ∈ T, v x ≠ v e) → (fac a b c col).Reachable x y
  cover : ∀ e ∈ T, ∀ x, v x = v e → ∃ i < g e, (fac a b c col).Reachable x (ζ e ^ i * e)
  lifts : ∀ e ∈ T, Lifts a b c col χ (ζ e) e (g e)
  dis : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ hexagon a b e, ∀ i : ℕ, ∀ y ∈ hexagon a b (ζ e' ^ i * e'),
    v x ≠ v y
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a
  joins : JoinsV a b v S
  card : 2 * S.card + 1 ≤ Fintype.card V

section
variable [Fintype G] {V : Type w} [Fintype V] {ζ : G → G} {g : G → ℕ} {col : G → G} {v : G → V}
  {S T : Finset G}

lemma MulN.step (M : MulN a b c χ ζ g col v S T) (H : Hex a b D) (I : Invs a b c) (xb : χ b = -1)
    {e : G} (he : e ∈ T) : ∃ (V' : Type w) (_ : Fintype V') (col' : G → G) (v' : G → V'),
      MulN a b c χ ζ g col' v' (S.erase e) (T.erase e) := by
  have heS := M.sub he
  obtain ⟨n1, n2, n3⟩ := tree_ne M.joins M.card heS
  obtain ⟨col', hv, hin, hout, keep, hE, hB, hB'⟩ := (M.lifts e he).switch H I M.valid xb
  have hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x := fun e he x hx =>
    (M.reach _ _ (I.adj M.valid (by simp) x (by
      rw [M.free e he x hx]; exact I.ab.symm)).reachable).symm
  -- the vertices of the lifts are those of the hexagon
  have hlift : ∀ i < g e, ∀ x ∈ hexagon a b (ζ e ^ i * e), ∃ y ∈ hexagon a b e, v x = v y := by
    intro i hi x hx
    have hy : (ζ e ^ i)⁻¹ * x ∈ hexagon a b e := by
      rw [mem_hexagon] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mul_assoc, inv_mul_cancel_left,
        true_or, or_true]
    refine ⟨_, hy, ?_⟩
    have := M.inv e he i hi _ hy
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
  have hPU : ∀ x, P x → ∀ i < g e, x ∉ hexagon a b (ζ e ^ i * e) := fun x hx i hi h => by
    obtain ⟨y, hy, h1⟩ := hlift i hi x h
    rcases trip y hy with h2 | h2 | h2
    exacts [hx.1 (h1.trans h2), hx.2.1 (h1.trans h2), hx.2.2 (h1.trans h2)]
  have hPc : ∀ x, P x → col' x = col x := fun x hx => hout x fun i hi => hPU x hx i hi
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
  have hexP' : ∀ e' ∈ T.erase e, ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e' ^ i * e'), P x := by
    intro e' he' i x hx
    have h1 := Finset.mem_erase.1 he'
    have h2 := fun y hy => (M.dis e he e' h1.2 (Ne.symm h1.1) y hy i x hx).symm
    exact ⟨h2 _ (mem_hexagon_self e), h2 _ (mem_hexagon.2 (by simp)), h2 _ (mem_hexagon.2 (by simp))⟩
  have hexP : ∀ e' ∈ T.erase e, ∀ x ∈ hexagon a b e', P x := by
    intro e' he' x hx
    exact hexP' e' he' 0 x (by rwa [pow_zero, one_mul])
  have hM : ∀ x, ¬ P x → (fac a b c col').Reachable e x := by
    intro x hx
    have ns : ∀ y ∈ hexagon a b e, v y ≠ v e → v x = v y → (fac a b c col').Reachable x y := by
      intro y hy hye h1
      refine keep _ _ (M.same x _ h1 fun e' he' h2 => ?_)
      by_cases hee : e' = e
      · subst hee; exact hye (h1.symm.trans h2)
      · exact M.dis e he e' he' (Ne.symm hee) y hy 0 e'
          (by rw [pow_zero, one_mul]; exact mem_hexagon_self e') (h1.symm.trans h2)
    by_cases h1 : v x = v e
    · obtain ⟨i, hi, h2⟩ := M.cover e he x h1
      exact (hE i hi).trans (keep _ _ h2).symm
    by_cases h2 : v x = v (e * a)
    · exact hB.trans (ns _ (mem_hexagon.2 (by simp)) n1.symm h2).symm
    · have h3 : v x = v (e * b * a) := by
        by_contra h3; exact hx ⟨h1, h2, h3⟩
      exact hB'.trans (ns _ (mem_hexagon.2 (by simp)) n2.symm h3).symm
  have fT : Fintype (Con (v (e * a)) (v (e * b * a))) := Fintype.ofFinite _
  refine ⟨Con (v (e * a)) (v (e * b * a)), fT, col', fun x => con n1 n2 (v x), hv, fun p => ?_,
    Finset.erase_subset_erase _ M.sub, fun e' he' i hi x hx => ?_, fun x y h => ?_, fun x y hxy hx => ?_,
    fun e' he' x hx => ?_, fun e' he' => ?_, fun e₁ h1 e₂ h2 h x hx i y hy h3 => ?_,
    fun e' he' x hx => ?_, con_joins M.joins n1 n2, ?_⟩
  · obtain ⟨x, hx⟩ := M.surj p.1
    exact ⟨x, by show con n1 n2 (v x) = p; rw [hx, con_self]⟩
  · beta_reduce; rw [M.inv e' (Finset.mem_erase.1 he').2 i hi x hx]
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
  · exact M.dis e₁ (Finset.mem_erase.1 h1).2 e₂ (Finset.mem_erase.1 h2).2 h x hx i y hy
      (cPP _ _ (hexP e₁ h1 x hx) h3)
  · have h1 := Finset.mem_erase.1 he'
    rw [hout x fun i hi => tree_disjointN H M.joins M.card (M.inv e he i hi) hvb heS h1.2 h1.1 hx]
    exact M.free e' h1.2 x hx
  · have h1 := card_con n3
    have h2 := Finset.card_erase_add_one heS
    have h3 := M.card
    have h4 : Fintype.card (Con (v (e * a)) (v (e * b * a))) + 2 = Fintype.card V := by
      rw [← h1]; congr!
    omega

/-- **The lifting lemma for several cycles.** -/
theorem MulN.one_cycle (H : Hex a b D) (I : Invs a b c) (xb : χ b = -1) :
    ∀ (k : ℕ) (V : Type w) (_ : Fintype V) (col : G → G) (v : G → V) (S T : Finset G),
      MulN a b c χ ζ g col v S T → T.card = k →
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

end EvenRefl
