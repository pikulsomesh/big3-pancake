import Reflection.Multi

/-! The lifting lemma for several cycles (`Reflection.Multi`) in the split case: one cycle of the
quotient 2-factor is split into two vertices `z₁`, `z₂`, as in `CoreLoop.Split`. -/

namespace Reflection

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap
open Classical

universe u w

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- As `Mul`, but one cycle modulo `K` is split into the vertices `z₁` and `z₂`. The hexagon of
`e₁ ∈ T` is at `z₁`, and no hexagon of `T` touches `z₂`. The letters `l` are as in
`CoreLoop.Split`. -/
structure MulS (a b c : G) (χ : G →* ℤˣ) (ζ : G → G) (g : G → ℕ) {V : Type w} [Fintype V]
    (col : G → G) (v : G → V) (l : G → Prop) (z₁ z₂ : V) (S T : Finset G) (e₁ : G) : Prop where
  valid : Valid a b c col
  surj : Function.Surjective v
  sub : T ⊆ S
  mem : e₁ ∈ T
  at₁ : v e₁ = z₁
  at₂ : ∀ e ∈ T, ∀ x ∈ hexagon a b e, v x ≠ z₂
  inv : ∀ e ∈ T, ∀ x, v (ζ e * x) = v x
  reach : ∀ x y, (fac a b c col).Reachable x y →
    v x = v y ∨ (v x = z₁ ∨ v x = z₂) ∧ (v y = z₁ ∨ v y = z₂)
  same : ∀ x y, v x = v y → v x ≠ z₂ → (∀ e ∈ T, v x ≠ v e) → (fac a b c col).Reachable x y
  cover : ∀ e ∈ T, ∀ x, v x = v e → ∃ i < g e, (fac a b c col).Reachable x (ζ e ^ i * e)
  cover₂ : ∀ x, v x = z₂ → ∃ i < g e₁, (fac a b c col).Reachable x (ζ e₁ ^ i * e₁)
  lifts : ∀ e ∈ T, Lifts a b c col χ (ζ e) e (g e)
  dis : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ hexagon a b e, ∀ y ∈ hexagon a b e', v x ≠ v y
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a
  joins : JoinsV a b v S
  card : 2 * S.card + 1 ≤ Fintype.card V
  lb : ∀ x, col x ≠ b → (l (x * b) ↔ l x)
  lc : ∀ x, col x ≠ c → (l (x * c) ↔ l x)
  la : ∀ x, col x ≠ a → (l x ↔ col x = b)
  l₁ : ∀ x, v x = z₁ → l x
  l₂ : ∀ x, v x = z₂ → ¬ l x
  agree : ∀ e ∈ S, ∀ e' ∈ S, ∀ x ∈ hexagon a b e, ∀ y ∈ hexagon a b e', v x = v y → (l x ↔ l y)
  lT : ∀ e ∈ T, ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e ^ i * e), l x
  lB : ∀ x, v x = v (e₁ * a) ∨ v x = v (e₁ * b * a) → col x ≠ a → l x

section
variable [Fintype G] {V : Type w} [Fintype V] {ζ : G → G} {g : G → ℕ} {col : G → G} {v : G → V}
  {S T : Finset G} {l : G → Prop} {z₁ z₂ : V} {e₁ : G}

lemma MulS.step (M : MulS a b c χ ζ g col v l z₁ z₂ S T e₁) (H : Hex a b D) (I : Invs a b c)
    (xb : χ b = -1) {e : G} (he : e ∈ T) (hee₁ : e ≠ e₁) :
    ∃ (V' : Type w) (_ : Fintype V') (col' : G → G) (v' : G → V') (z₁' z₂' : V'),
      MulS a b c χ ζ g col' v' l z₁' z₂' (S.erase e) (T.erase e) e₁ := by
  have heS := M.sub he
  obtain ⟨n1, n2, n3⟩ := tree_ne M.joins M.card heS
  obtain ⟨col', hv, hin, hout, keep, hE, hB, hB'⟩ := (M.lifts e he).switch H I M.valid xb
  have hvb : ∀ e ∈ S, ∀ x ∈ hexagon a b e, v (x * b) = v x := by
    intro e he x hx
    have h1 := M.free e he x hx
    have h2 := (I.adj M.valid (s := b) (by simp) x (by rw [h1]; exact I.ab.symm)).reachable
    have h3 := M.lb x (by rw [h1]; exact I.ab)
    rcases M.reach _ _ h2 with h | ⟨h4 | h4, h5 | h5⟩
    · exact h.symm
    · rw [h4, h5]
    · exact absurd (h3.2 (M.l₁ _ h4)) (M.l₂ _ h5)
    · exact absurd (h3.1 (M.l₁ _ h5)) (M.l₂ _ h4)
    · rw [h4, h5]
  have hinv' : ∀ e ∈ T, ∀ (i : ℕ) y, v (ζ e ^ i * y) = v y := by
    intro e he i y
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', mul_assoc, M.inv e he, ih]
  have hlift : ∀ e ∈ T, ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e ^ i * e), ∃ y ∈ hexagon a b e, v x = v y := by
    intro e he i x hx
    refine ⟨(ζ e ^ i)⁻¹ * x, ?_, ?_⟩
    · rw [mem_hexagon] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [mul_assoc, inv_mul_cancel_left,
        true_or, or_true]
    · have := hinv' e he i ((ζ e ^ i)⁻¹ * x)
      rwa [mul_inv_cancel_left] at this
  have ma : e * a ∈ hexagon a b e := mem_hexagon.2 (by simp)
  have mb : e * b * a ∈ hexagon a b e := mem_hexagon.2 (by simp)
  have b1 := hvb e heS _ (mem_hexagon_self e)
  have b2 := hvb e heS (e * a) ma
  have b3 := hvb e heS (e * b * a) mb
  have trip : ∀ y ∈ hexagon a b e, v y = v e ∨ v y = v (e * a) ∨ v y = v (e * b * a) := by
    intro y hy
    rw [mem_hexagon] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [b1, b2, b3, true_or, or_true]
  let P : G → Prop := fun x => v x ≠ v e ∧ v x ≠ v (e * a) ∧ v x ≠ v (e * b * a)
  -- the split cycle is not touched
  have Pz₁ : ∀ x, v x = z₁ → P x := fun x hx => by
    have h1 := fun y hy => M.dis e₁ M.mem e he hee₁.symm e₁ (mem_hexagon_self _) y hy
    simp only [P]; rw [hx, ← M.at₁]
    exact ⟨h1 _ (mem_hexagon_self e), h1 _ ma, h1 _ mb⟩
  have Pz₂ : ∀ x, v x = z₂ → P x := fun x hx => by
    have h1 := M.at₂ e he
    simp only [P]; rw [hx]
    exact ⟨(h1 _ (mem_hexagon_self e)).symm, (h1 _ ma).symm, (h1 _ mb).symm⟩
  have hPr : ∀ x y, (fac a b c col).Reachable x y → P x → P y := fun x y h hx => by
    rcases M.reach _ _ h with h1 | ⟨-, h1 | h1⟩
    · simp only [P] at hx ⊢; rwa [← h1]
    · exact Pz₁ _ h1
    · exact Pz₂ _ h1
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
    exact ⟨h2 _ (mem_hexagon_self e), h2 _ ma, h2 _ mb⟩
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
      refine keep _ _ (M.same x _ h1 (fun h2 => M.at₂ e he y hy (h1.symm.trans h2)) fun e' he' h2 => ?_)
      by_cases hee : e' = e
      · subst hee; exact hye (h1.symm.trans h2)
      · exact M.dis e he e' he' (Ne.symm hee) y hy e' (mem_hexagon_self e') (h1.symm.trans h2)
    by_cases h1 : v x = v e
    · obtain ⟨i, hi, h2⟩ := M.cover e he x h1
      exact (hE i hi).trans (keep _ _ h2).symm
    by_cases h2 : v x = v (e * a)
    · exact hB.trans (ns _ ma n1.symm h2).symm
    · have h3 : v x = v (e * b * a) := by
        by_contra h3; exact hx ⟨h1, h2, h3⟩
      exact hB'.trans (ns _ mb n2.symm h3).symm
  obtain ⟨y₁, hy₁⟩ := M.surj z₁
  obtain ⟨y₂, hy₂⟩ := M.surj z₂
  have cz₁ : ∀ x, con n1 n2 (v x) = con n1 n2 z₁ → v x = z₁ := fun x hx => by
    rw [← hy₁] at hx ⊢; exact (cPP _ _ (Pz₁ _ hy₁) hx.symm).symm
  have cz₂ : ∀ x, con n1 n2 (v x) = con n1 n2 z₂ → v x = z₂ := fun x hx => by
    rw [← hy₂] at hx ⊢; exact (cPP _ _ (Pz₂ _ hy₂) hx.symm).symm
  have lhex : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e ^ i * e), l x := M.lT e he
  have lhex0 : ∀ x ∈ hexagon a b e, l x := fun x hx => lhex 0 x (by rwa [pow_zero, one_mul])
  have he₁' : e₁ ∈ T.erase e := Finset.mem_erase.2 ⟨hee₁.symm, M.mem⟩
  have fT : Fintype (Con (v (e * a)) (v (e * b * a))) := Fintype.ofFinite _
  refine ⟨Con (v (e * a)) (v (e * b * a)), fT, col', fun x => con n1 n2 (v x), con n1 n2 z₁,
    con n1 n2 z₂, ?_⟩
  refine
    { valid := hv
      surj := fun p => ?_
      sub := Finset.erase_subset_erase _ M.sub
      mem := he₁'
      at₁ := by rw [M.at₁]
      at₂ := fun e' he' x hx h => M.at₂ e' (Finset.mem_erase.1 he').2 x hx (cz₂ x h)
      inv := fun e' he' x => ?_
      reach := fun x y h => ?_
      same := fun x y hxy h2 hx => ?_
      cover := fun e' he' x hx => ?_
      cover₂ := fun x hx => ?_
      lifts := fun e' he' => ?_
      dis := fun e₁ h1 e₂ h2 h x hx y hy h3 => ?_
      free := fun e' he' x hx => ?_
      joins := con_joins M.joins n1 n2
      card := ?_
      lb := fun x hx => ?_
      lc := fun x hx => ?_
      la := fun x hx => ?_
      l₁ := fun x hx => M.l₁ x (cz₁ x hx)
      l₂ := fun x hx => M.l₂ x (cz₂ x hx)
      agree := fun e₁ h1 e₂ h2 x hx y hy h => ?_
      lT := fun e' he' => M.lT e' (Finset.mem_erase.1 he').2
      lB := fun x hx hc => ?_ }
  · obtain ⟨x, hx⟩ := M.surj p.1
    exact ⟨x, by show con n1 n2 (v x) = p; rw [hx, con_self]⟩
  · beta_reduce; rw [M.inv e' (Finset.mem_erase.1 he').2]
  · beta_reduce
    by_cases hx : P x
    · exact (M.reach x y (reach_back I M.valid hv hPr hPc hx h)).imp (congrArg _)
        (And.imp (Or.imp (congrArg _) (congrArg _)) (Or.imp (congrArg _) (congrArg _)))
    · by_cases hy : P y
      · have := hPr _ _ (reach_back I M.valid hv hPr hPc hy h.symm) hy
        exact absurd this hx
      · left; rw [cN x hx, cN y hy]
  · by_cases hP : P x
    · refine keep _ _ (M.same x y (cPP x y hP hxy) (fun h => h2 (by beta_reduce; rw [h]))
        fun e' he' h => ?_)
      by_cases hee : e' = e
      · subst hee; exact hP.1 h
      · exact hx e' (Finset.mem_erase.2 ⟨hee, he'⟩) (by beta_reduce; rw [h])
    · have hy : ¬ P y := fun hy => cPe y hy (hxy.symm.trans (cN x hP))
      exact (hM x hP).symm.trans (hM y hy)
  · have h1 := hexP e' he' e' (mem_hexagon_self e')
    obtain ⟨i, hi, h2⟩ := M.cover e' (Finset.mem_erase.1 he').2 x (cPP _ _ h1 hx.symm).symm
    exact ⟨i, hi, keep _ _ h2⟩
  · obtain ⟨i, hi, h2⟩ := M.cover₂ x (cz₂ x hx)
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
  · have h1 : ∀ i < g e, x ∉ hexagon a b (ζ e ^ i * e) := fun i hi h => hx (hin i hi x h)
    exact M.lb x (by rwa [hout x h1] at hx)
  · by_cases h1 : ∃ i < g e, x ∈ hexagon a b (ζ e ^ i * e)
    · obtain ⟨i, hi, h1⟩ := h1
      exact M.lc x (by rw [(M.lifts e he).free i x h1]; exact I.ac)
    · push Not at h1
      exact M.lc x (by rwa [hout x h1] at hx)
  · by_cases h1 : ∃ i < g e, x ∈ hexagon a b (ζ e ^ i * e)
    · obtain ⟨i, hi, h1⟩ := h1
      exact iff_of_true (lhex i x h1) (hin i hi x h1)
    · push Not at h1
      rw [hout x h1] at hx ⊢
      exact M.la x hx
  · have k1 := Finset.mem_erase.1 h1
    have k2 := Finset.mem_erase.1 h2
    by_cases hP : P x
    · exact M.agree e₁ k1.2 e₂ k2.2 x hx y hy (cPP x y hP h)
    · have hPy : ¬ P y := fun hy => cPe y hy (h.symm.trans (cN x hP))
      have all : ∀ e' ∈ S, ∀ x ∈ hexagon a b e', ¬ P x → l x := by
        intro e' he' x hx hP
        have : ∃ y ∈ hexagon a b e, v x = v y := by
          by_contra hcon
          push Not at hcon
          exact hP ⟨hcon _ (mem_hexagon_self e), hcon _ ma, hcon _ mb⟩
        obtain ⟨y, hy, h⟩ := this
        exact (M.agree e' he' e heS x hx y hy h).2 (lhex0 y hy)
      exact iff_of_true (all e₁ k1.2 x hx hP) (all e₂ k2.2 y hy hPy)
  · have h1 : P x ∧ (v x = v (e₁ * a) ∨ v x = v (e₁ * b * a)) := by
      have p1 := hexP e₁ he₁' (e₁ * a) (mem_hexagon.2 (by simp))
      have p2 := hexP e₁ he₁' (e₁ * b * a) (mem_hexagon.2 (by simp))
      rcases hx with hx | hx
      · have h := cPP _ _ p1 hx.symm
        exact ⟨by simp only [P] at p1 ⊢; rwa [← h], Or.inl h.symm⟩
      · have h := cPP _ _ p2 hx.symm
        exact ⟨by simp only [P] at p2 ⊢; rwa [← h], Or.inr h.symm⟩
    exact M.lB x h1.2 (by rwa [hPc x h1.1] at hc)

/-- **The lifting lemma for several cycles, split case.** -/
theorem MulS.one_cycle (H : Hex a b D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) : ∀ (k : ℕ) (V : Type w) (_ : Fintype V) (col : G → G) (v : G → V) (z₁ z₂ : V)
      (S T : Finset G), MulS a b c χ ζ g col v l z₁ z₂ S T e₁ → T.card = k + 1 →
      ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  intro k
  induction k with
  | zero =>
    intro V _ col v z₁ z₂ S T M hT
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hT
    obtain rfl := Finset.mem_singleton.1 M.mem
    have hz : z₁ ≠ z₂ := by
      rw [← M.at₁]; exact M.at₂ _ M.mem _ (mem_hexagon_self _)
    have Q : LiftSplit a b c col v z₁ z₂ l S (ζ e₁) e₁ (g e₁) :=
      ⟨fun x y h h1 h2 => M.same x y h h2 (by simpa [M.at₁] using h1),
        fun x hx => hx.elim (fun h => M.cover _ M.mem x (h.trans M.at₁.symm)) (M.cover₂ x),
        M.reach, M.inv _ M.mem, M.sub M.mem, M.at₁,
        ⟨M.at₂ _ M.mem _ (mem_hexagon.2 (by simp)), M.at₂ _ M.mem _ (mem_hexagon.2 (by simp))⟩,
        M.lb, M.lc, M.la, M.l₁, M.l₂, M.lB, M.agree, M.free⟩
    exact Q.one_cycle H I M.valid M.surj hz xa xb xc (M.lifts _ M.mem) M.joins M.card
  | succ k ih =>
    intro V _ col v z₁ z₂ S T M hT
    obtain ⟨e, he⟩ : (T.erase e₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem M.mem]; omega
    have h1 := Finset.mem_erase.1 he
    obtain ⟨V', hV', col', v', z₁', z₂', M'⟩ := M.step H I xb h1.2 h1.1
    exact ih V' hV' col' v' _ _ _ _ M' (by rw [Finset.card_erase_of_mem h1.2]; omega)

end

/-! ### Input in the quotient -/

section quot
variable {Q : Type u} [Group Q] [Fintype G] {n : ℕ} {π : G →* Q} {cq : Q → Q}
  {V : Type w} [Fintype V] {v : Q → V} {S T : Finset Q}

/-- **The lifting lemma for a quotient, several cycles, split case.** As `lift_many`, but one cycle
of the 2-factor of `Q = G/K` is split into the vertices `z₁`, `z₂`, as in `CoreLoop.Split`. The
hexagon of `e₁ ∈ T` is at `z₁`. -/
theorem lift_many_split (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
    (hker : π.ker = Ker b c n) (Iq : Invs (π a) (π b) (π c)) (h0 : Valid (π a) (π b) (π c) cq)
    {z₁ z₂ : V} {l : Q → Prop} (P : Split (π a) (π b) (π c) cq v z₁ z₂ l S)
    (hsurj : Function.Surjective v)
    (hj : JoinsV (π a) (π b) v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) (hT : T ⊆ S)
    {e₁ : Q} (he₁ : e₁ ∈ T) (hez : v e₁ = z₁)
    (hz₂ : ∀ e ∈ T, ∀ x ∈ hexagon (π a) (π b) e, v x ≠ z₂)
    (hl : ∀ e ∈ T, ∀ x ∈ hexagon (π a) (π b) e, l x)
    (h1 : ∀ e ∈ T, Circle (π a) (D.map π) cq (e * π a))
    (h2 : ∀ e ∈ T, Circle (π a) (D.map π) cq (e * π b * π a))
    (hB : ∀ x, v x = v (e₁ * π a) ∨ v x = v (e₁ * π b * π a) → cq x ≠ π a → l x)
    (hdis : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → ∀ x ∈ hexagon (π a) (π b) e, ∀ y ∈ hexagon (π a) (π b) e',
      v x ≠ v y)
    (hsingle : ∀ x : G, v (π x) ≠ z₂ → (∀ e ∈ T, v (π x) ≠ v e) → ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable x (κ * x)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  let σ : Q → G := Function.surjInv hπ
  have hσ : ∀ q, π (σ q) = q := Function.surjInv_eq hπ
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c cq (κ * x) = pull π a b c cq x :=
    fun κ hκ x => pull_ker (hk κ hκ) x
  have hi := fun {s} hs x => pull_iff (cq := cq) Iq h0 I (s := s) hs x
  have hS2 : ∀ q ∈ S, ∃ x ∈ S.image σ, π x = q := fun q hq =>
    ⟨σ q, Finset.mem_image_of_mem _ hq, hσ q⟩
  have hSq : ∀ e ∈ S.image σ, π e ∈ S := fun e he => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he; rwa [hσ]
  have hfree : ∀ e ∈ S.image σ, ∀ x ∈ hexagon a b e, pull π a b c cq x = a := by
    intro e he x hx
    rw [pull_iff Iq h0 I (by simp)]
    exact P.free _ (hSq e he) _ (map_hexagon hx)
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
  have hR : ∀ x y, (fac (π a) (π b) (π c) cq).Reachable (π x) (π y) → ∃ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable (κ * x) y := fun x y h => by
    have := pull_same Iq h0 I h
    rwa [hker] at this
  have hsame : ∀ x y, v (π x) = v (π y) → ∃ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable (κ * x) y := fun x y h => hR x y (P.same _ _ h)
  have hcov : ∀ e ∈ T.image σ, ∀ x, (∃ κ ∈ Ker b c n,
      (fac a b c (pull π a b c cq)).Reachable (κ * x) e) →
      ∃ i < g e, (fac a b c (pull π a b c cq)).Reachable x (ζ e ^ i * e) := by
    rintro e he x ⟨κ, hκ, h3⟩
    obtain ⟨i, hi, h4⟩ := (hL e he).2.2 κ⁻¹ (inv_mem hκ)
    refine ⟨i, hi, SimpleGraph.Reachable.trans ?_ h4⟩
    have := OddOverlap.reach_mul (hinv κ⁻¹ (inv_mem hκ)) h3
    rwa [inv_mul_cancel_left] at this
  have he₁' : σ e₁ ∈ T.image σ := Finset.mem_image_of_mem _ he₁
  have hpos : 0 < (T.image σ).card := Finset.card_pos.2 ⟨_, he₁'⟩
  refine MulS.one_cycle (χ := χ) (ζ := ζ) (g := g) (l := fun x => l (π x)) (e₁ := σ e₁) H.toHex I
    xa xb xc ((T.image σ).card - 1) V inferInstance (pull π a b c cq)
    (fun x => v (π x)) z₁ z₂ (S.image σ) (T.image σ) ?_ (by omega)
  refine
    { valid := pull_valid Iq h0
      surj := hsurj.comp hπ
      sub := hsub
      mem := he₁'
      at₁ := by rw [hσ, hez]
      at₂ := fun e he x hx => hz₂ _ (hTq e he) _ (map_hexagon hx)
      inv := fun e he x => by rw [map_mul, hk _ (hL e he).1, one_mul]
      reach := fun x y h => P.reach _ _ (pull_down Iq h0 h)
      same := fun x y hxy h2 hx => ?_
      cover := fun e he x hx => hcov e he x (hsame x e hx)
      cover₂ := fun x hx => hcov _ he₁' x (hR _ _ ?_)
      lifts := fun e he => (hL e he).2.1
      dis := fun e he e' he' hne x hx y hy => ?_
      free := hfree
      joins := joins_pull hS2 hj
      card := ?_
      lb := fun x hx => by rw [map_mul]; exact P.lb _ fun h => hx ((hi (by simp) x).2 h)
      lc := fun x hx => by rw [map_mul]; exact P.lc _ fun h => hx ((hi (by simp) x).2 h)
      la := fun x hx => by rw [hi (by simp)]; exact P.la _ fun h => hx ((hi (by simp) x).2 h)
      l₁ := fun x hx => P.l₁ _ hx
      l₂ := fun x hx => P.l₂ _ hx
      agree := fun e he e' he' x hx y hy hxy => P.agree _ (hSq e he) _ (hSq e' he') _
        (map_hexagon hx) _ (map_hexagon hy) hxy
      lT := fun e he i x hx => hl _ (hTq e he) _ ?_
      lB := fun x hx hc => hB _ (by simpa [hσ] using hx) fun h => hc ((hi (by simp) x).2 h) }
  · obtain ⟨κ, hκ, h3⟩ := hsame x y hxy
    refine (hsingle x h2 (fun e he => ?_) κ hκ).trans h3
    have := hx (σ e) (Finset.mem_image_of_mem _ he)
    rwa [hσ] at this
  · obtain ⟨p, q, hp, hq, h3⟩ := P.split
    exact ((P.same _ _ (hx.trans hq.symm)).trans h3.symm).trans
      (P.same _ _ (hp.trans (by rw [hσ, hez])))
  · refine hdis _ (hTq e he) _ (hTq e' he') (fun h => hne ?_) _ (map_hexagon hx) _ (map_hexagon hy)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 he'
    rw [hσ, hσ] at h; rw [h]
  · have h3 : (S.image σ).card ≤ S.card := Finset.card_image_le
    omega
  · have := map_hexagon (π := π) hx
    rwa [map_mul, map_pow, hk _ (hL e he).1, one_pow, one_mul] at this

end quot

end Reflection
