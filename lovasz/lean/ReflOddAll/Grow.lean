import ReflOddAll.Switch

/-! A tree of hexagons on the cycles, where each cycle has a weight: 2 for the cycle of `o`, and 1, 2 or 3
for the others. Connected parts of the tree at the cycle of `o` are found whose weight is not 2 modulo a
given prime. -/

namespace ReflOddAll

open HardCase PathTheorem CoreLoop OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {Q V : Type u} [Group Q] [Fintype V] {a b o : Q} {v : Q → V} {S T : Finset Q} {wt : V → ℕ}

/-- All classes but that of `o` are single cycles. -/
def Cn (a b : Q) (v : Q → V) (o : Q) (T : Finset Q) : Prop :=
  ∀ x y, ¬ rl a b v T o x → rl a b v T x y → v x = v y

/-- the cycles in the class of `o` -/
noncomputable def Zs (a b : Q) (v : Q → V) (o : Q) (T : Finset Q) : Finset V :=
  univ.filter fun z => ∃ y, v y = z ∧ rl a b v T o y

lemma mem_Zs {y : Q} : v y ∈ Zs a b v o T ↔ rl a b v T o y := by
  simp only [Zs, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨x, h1, h2⟩ => Setoid.trans' _ h2 (rl_v h1), fun h => ⟨y, rfl, h⟩⟩

lemma cn_empty : Cn a b v o ∅ := fun _ _ _ h =>
  rl_le (s := Setoid.ker v) (fun _ _ h => h) (by simp) h

/-- One more hexagon at the class of `o`. -/
lemma cn_insert {e : Q} (hC : Cn a b v o T) {y₀ y₁ y₂ : Q} (h0 : rl a b v T o y₀)
    (h1 : ¬ rl a b v T o y₁) (h2 : ¬ rl a b v T o y₂) (h12 : v y₁ ≠ v y₂)
    (hm : ∀ x, x = e ∨ x = e * a ∨ x = e * b * a → x = y₀ ∨ x = y₁ ∨ x = y₂)
    (hm' : ∀ x, x = y₀ ∨ x = y₁ ∨ x = y₂ → x = e ∨ x = e * a ∨ x = e * b * a) :
    Cn a b v o (insert e T) ∧ Zs a b v o (insert e T) = insert (v y₁) (insert (v y₂) (Zs a b v o T)) ∧
      v y₁ ∉ insert (v y₂) (Zs a b v o T) ∧ v y₂ ∉ Zs a b v o T := by
  let K : Q → Prop := fun x => rl a b v T o x ∨ v x = v y₁ ∨ v x = v y₂
  have Kv : ∀ {x y}, v x = v y → K x → K y := fun {x y} h hx => by
    rcases hx with hx | hx | hx
    exacts [Or.inl (Setoid.trans' _ hx (rl_v h)), Or.inr (Or.inl (h ▸ hx)), Or.inr (Or.inr (h ▸ hx))]
  let s : Setoid Q :=
    { r := fun x y => (K x ∧ K y) ∨ v x = v y
      iseqv := ⟨fun x => Or.inr rfl, fun h => h.elim (fun h => Or.inl ⟨h.2, h.1⟩) fun h => Or.inr h.symm,
        fun {x y z} h h' => by
          rcases h with h | h <;> rcases h' with h' | h'
          exacts [Or.inl ⟨h.1, h'.2⟩, Or.inl ⟨h.1, Kv h' h.2⟩, Or.inl ⟨Kv h.symm h'.1, h'.2⟩,
            Or.inr (h.trans h')]⟩ }
  have Ke : ∀ x, x = e ∨ x = e * a ∨ x = e * b * a → K x := fun x hx => by
    rcases hm x hx with rfl | rfl | rfl
    exacts [Or.inl h0, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  have le : ∀ {x y}, rl a b v (insert e T) x y → s x y := by
    intro x y h
    have hT : ∀ x y, rl a b v T x y → s x y := fun x y h => by
      by_cases hx : rl a b v T o x
      · exact Or.inl ⟨Or.inl hx, Or.inl (Setoid.trans' _ hx h)⟩
      · exact Or.inr (hC x y hx h)
    refine rl_le (fun _ _ h => Or.inr h) (fun e' he' => ?_) h
    rcases mem_insert.1 he' with rfl | he'
    · exact ⟨Or.inl ⟨Ke _ (by simp), Ke _ (by simp)⟩, Or.inl ⟨Ke _ (by simp), Ke _ (by simp)⟩⟩
    · exact ⟨hT _ _ (rl_e he').1, hT _ _ (rl_e he').2⟩
  have all : ∀ x y, (x = e ∨ x = e * a ∨ x = e * b * a) → (y = e ∨ y = e * a ∨ y = e * b * a) →
      rl a b v (insert e T) x y := by
    have h3 := rl_e (a := a) (b := b) (v := v) (mem_insert_self e T)
    have h4 : ∀ x, (x = e ∨ x = e * a ∨ x = e * b * a) → rl a b v (insert e T) e x := by
      rintro x (rfl | rfl | rfl)
      exacts [Setoid.refl' _ _, h3.1, h3.2]
    exact fun x y hx hy => Setoid.trans' _ (Setoid.symm' _ (h4 x hx)) (h4 y hy)
  have Kr : ∀ {x}, K x → rl a b v (insert e T) o x := by
    have h5 : rl a b v (insert e T) o y₀ := rl_mono (subset_insert _ _) h0
    rintro x (h | h | h)
    · exact rl_mono (subset_insert _ _) h
    · exact Setoid.trans' _ h5 (Setoid.trans' _ (all _ _ (hm' _ (by simp)) (hm' _ (by simp))) (rl_v h.symm))
    · exact Setoid.trans' _ h5 (Setoid.trans' _ (all _ _ (hm' _ (by simp)) (hm' _ (by simp))) (rl_v h.symm))
  have Ko : K o := Or.inl (Setoid.refl' _ _)
  have hK : ∀ {x}, rl a b v (insert e T) o x ↔ K x :=
    ⟨fun h => (le h).elim And.right fun h => Kv h Ko, Kr⟩
  refine ⟨fun x y hx hxy => (le hxy).elim (fun h => absurd (Kr h.1) hx) id, ?_, ?_, by rwa [mem_Zs]⟩
  · ext z
    simp only [Zs, mem_filter, mem_univ, true_and, mem_insert, hK]
    constructor
    · rintro ⟨y, rfl, h | h | h⟩
      exacts [Or.inr (Or.inr ⟨y, rfl, h⟩), Or.inl h, Or.inr (Or.inl h)]
    · rintro (rfl | rfl | ⟨y, rfl, h⟩)
      exacts [⟨_, rfl, Or.inr (Or.inl rfl)⟩, ⟨_, rfl, Or.inr (Or.inr rfl)⟩, ⟨_, rfl, Or.inl h⟩]
  · rw [mem_insert, mem_Zs, not_or]; exact ⟨h12, h1⟩

variable (hJ : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V)
include hJ hS

/-- There is such a hexagon, unless all cycles are in the class. -/
lemma cn_step (hT : T ⊆ S) (hC : Cn a b v o T) (hall : ¬ ∀ y, rl a b v T o y) :
    ∃ e ∈ S, e ∉ T ∧ ∃ y₁ y₂ : Q, Cn a b v o (insert e T) ∧
      Zs a b v o (insert e T) = insert (v y₁) (insert (v y₂) (Zs a b v o T)) ∧
      v y₁ ∉ insert (v y₂) (Zs a b v o T) ∧ v y₂ ∉ Zs a b v o T := by
  obtain ⟨e, he, heT, x, hx, hox⟩ : ∃ e ∈ S, e ∉ T ∧ ∃ x, (x = e ∨ x = e * a ∨ x = e * b * a) ∧
      rl a b v T o x := by
    by_contra hcon
    push Not at hcon
    refine hall fun y => ?_
    let s : Setoid Q := ⟨fun x y => rl a b v T o x ↔ rl a b v T o y, fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    have tr : ∀ {x y}, rl a b v T x y → s x y := fun h =>
      ⟨fun h1 => Setoid.trans' _ h1 h, fun h1 => Setoid.trans' _ h1 (Setoid.symm' _ h)⟩
    have h1 : s o y := rl_le (T := S) (fun x y h => tr (rl_v h)) (fun e he => by
      by_cases heT : e ∈ T
      · exact ⟨tr (rl_e heT).1, tr (rl_e heT).2⟩
      · have h2 := hcon e he heT
        exact ⟨iff_of_false (h2 _ (by simp)) (h2 _ (by simp)), iff_of_false (h2 _ (by simp)) (h2 _ (by simp))⟩)
      (rl_all hJ o y)
    exact h1.1 (Setoid.refl' _ _)
  have : Nonempty V := ⟨v o⟩
  obtain ⟨F, hF⟩ := hJ.free hS (fun e' => if e' = e then 1 else 0) (fun e' => if e' = e then 2 else 0)
  have F0 : ∀ {x y}, rl a b v T x y → F (v x) = F (v y) := fun {x y} h =>
    rl_le (s := Setoid.ker fun z => F (v z)) (fun x y h => congrArg F h) (fun e' he' => by
      have h4 := hF e' (hT he')
      have hne : e' ≠ e := fun h => heT (h ▸ he')
      simp only [hne, ite_false] at h4
      exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩) h
  have Fe := hF e he
  simp only [ite_true] at Fe
  have hox' := F0 hox
  have F2 : ∀ {y}, rl a b v T o y → F (v y) = F (v x) := fun h => (F0 h).symm.trans hox'
  have F3 : ∀ {y z}, v y = v z → F (v y) = F (v z) := fun h => congrArg F h
  refine ⟨e, he, heT, ?_⟩
  rcases hx with rfl | rfl | rfl
  · exact ⟨_, _, cn_insert hC (y₁ := x * a) (y₂ := x * b * a) hox (fun h => by linarith [F2 h, Fe.1])
      (fun h => by linarith [F2 h, Fe.2]) (fun h => by linarith [F3 h, Fe.1, Fe.2]) (fun _ h => h)
      fun _ h => h⟩
  · exact ⟨_, _, cn_insert hC (y₁ := e) (y₂ := e * b * a) hox (fun h => by linarith [F2 h, Fe.1])
      (fun h => by linarith [F2 h, Fe.1, Fe.2]) (fun h => by linarith [F3 h, Fe.2])
      (fun _ h => by tauto) fun _ h => by tauto⟩
  · exact ⟨_, _, cn_insert hC (y₁ := e) (y₂ := e * a) hox (fun h => by linarith [F2 h, Fe.2])
      (fun h => by linarith [F2 h, Fe.1, Fe.2]) (fun h => by linarith [F3 h, Fe.1])
      (fun _ h => by tauto) fun _ h => by tauto⟩

/-- **The parts of the tree.** -/
theorem exists_parts (hsurj : Function.Surjective v) {L : ℕ} (ho : wt (v o) = 2) (hw : ∀ z, z ≠ v o → 1 ≤ wt z ∧ wt z ≤ 3)
    (hL : (univ.filter fun z => wt z = 3).card ≤ L) (hv : 5 * L + 2 < ∑ z, wt z) :
    ∃ T₁ T₂ : Finset Q, T₁ ⊆ T₂ ∧ T₂ ⊆ S ∧ Cn a b v o T₁ ∧ Cn a b v o T₂ ∧
      (∀ p : ℕ, p.Prime → 7 ≤ p → ¬ (p : ℤ) ∣ 2 - ∑ z ∈ Zs a b v o T₁, (wt z : ℤ)) ∧
      ¬ (5 : ℤ) ∣ 2 - ∑ z ∈ Zs a b v o T₂, (wt z : ℤ) := by
  let ch : Finset Q → ℕ := fun T => ((Zs a b v o T).filter fun z => wt z = 3).card
  let W : Finset Q → ℕ := fun T => ∑ z ∈ Zs a b v o T, wt z
  have W' : ∀ T, ∑ z ∈ Zs a b v o T, (wt z : ℤ) = W T := fun T => by simp [W]
  have oZ : ∀ T, v o ∈ Zs a b v o T := fun T => mem_Zs.2 (Setoid.refl' _ _)
  have nall : ∀ T, W T ≤ 5 * ch T + 2 → ¬ ∀ y, rl a b v T o y := fun T h hall => by
    have h1 : ch T ≤ L := (card_le_card (filter_subset_filter _ (subset_univ _))).trans hL
    have h2 : W T = ∑ z, wt z := by
      refine sum_subset (subset_univ _) fun z _ hz => ?_
      obtain ⟨y, rfl⟩ := hsurj z
      exact absurd (mem_Zs.2 (hall y)) hz
    omega
  have step : ∀ T, T ⊆ S → Cn a b v o T → W T ≤ 5 * ch T + 2 → ∃ e ∈ S, e ∉ T ∧ Cn a b v o (insert e T) ∧
      ∃ s : ℕ, 2 ≤ s ∧ s ≤ 6 ∧ W (insert e T) = W T + s ∧ (s = 5 → W (insert e T) ≤ 5 * ch (insert e T) + 2) := by
    intro T hT hC hW
    obtain ⟨e, he, heT, y₁, y₂, h1, h2, h3, h4⟩ := cn_step hJ hS hT hC (nall T hW)
    have w1 := hw (v y₁) fun h => h3 (by rw [h]; exact mem_insert_of_mem (oZ T))
    have w2 := hw (v y₂) fun h => h4 (by rw [h]; exact oZ T)
    have h5 : W (insert e T) = W T + (wt (v y₁) + wt (v y₂)) := by
      simp only [W]; rw [h2, sum_insert h3, sum_insert h4]; ring
    refine ⟨e, he, heT, h1, _, by omega, by omega, h5, fun h6 => ?_⟩
    have h7 : ch T + 1 ≤ ch (insert e T) := by
      simp only [ch]
      rw [h2, filter_insert, filter_insert]
      have h8 : wt (v y₁) = 3 ∨ wt (v y₂) = 3 := by omega
      rcases h8 with h8 | h8
      · have h9 : wt (v y₂) ≠ 3 := by omega
        rw [ite_eq_left h8, ite_eq_right h9, card_insert_of_notMem fun h => h3 (mem_insert_of_mem (mem_filter.1 h).1)]
      · have h9 : wt (v y₁) ≠ 3 := by omega
        rw [ite_eq_left h8, ite_eq_right h9, card_insert_of_notMem fun h => h4 (mem_filter.1 h).1]
    omega
  have grow : ∀ (n : ℕ) T, (S \ T).card = n → T ⊆ S → Cn a b v o T → W T ≤ 5 * ch T + 2 →
      (5 : ℤ) ∣ 2 - W T → ∃ T', T ⊆ T' ∧ T' ⊆ S ∧ Cn a b v o T' ∧ ¬ (5 : ℤ) ∣ 2 - W T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T hn hT hC hW h5
      obtain ⟨e, he, heT, h1, s, s2, s6, h2, h3⟩ := step T hT hC hW
      have hT' := insert_subset he hT
      by_cases h6 : (5 : ℤ) ∣ 2 - W (insert e T)
      · have h7 : s = 5 := by rw [h2] at h6; push_cast at h6; omega
        obtain ⟨T', q1, q2⟩ := ih (S \ insert e T).card (by
          rw [← hn]
          refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl (subset_insert _ _), fun h => ?_⟩
          have := h (mem_sdiff.2 ⟨he, heT⟩)
          simp at this) _ rfl hT' h1 (h3 h7) h6
        exact ⟨T', (subset_insert _ _).trans q1, q2⟩
      · exact ⟨_, subset_insert _ _, hT', h1, h6⟩
  have W0 : W ∅ = 2 := by
    have : Zs a b v o ∅ = {v o} := by
      ext z
      simp only [Zs, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨y, rfl, h⟩
        exact (rl_le (s := Setoid.ker v) (fun _ _ h => h) (by simp) h).symm
      · rintro rfl; exact ⟨o, rfl, Setoid.refl' _ _⟩
    simp only [W]; rw [this, sum_singleton, ho]
  obtain ⟨e, he, heT, h1, s, s2, s6, h2, h3⟩ := step ∅ (by simp) cn_empty (by omega)
  have hT' : insert e ∅ ⊆ S := insert_subset he (by simp)
  have h7 : ∀ p : ℕ, p.Prime → 7 ≤ p → ¬ (p : ℤ) ∣ 2 - W (insert e ∅) := fun p _ hp h => by
    rw [h2, W0] at h
    have h8 : (p : ℤ) ∣ s := by
      have := (dvd_neg (α := ℤ)).2 h
      push_cast at this
      rwa [show -(2 - (2 + (s : ℤ))) = s by ring] at this
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h8)
    omega
  simp only [W']
  by_cases h6 : (5 : ℤ) ∣ 2 - W (insert e ∅)
  · have h8 : s = 5 := by rw [h2, W0] at h6; push_cast at h6; omega
    obtain ⟨T', q1, q2, q3, q4⟩ := grow _ _ rfl hT' h1 (h3 h8) h6
    exact ⟨_, T', q1, q2, h1, q3, h7, q4⟩
  · exact ⟨_, _, subset_rfl, hT', h1, h1, h7, h6⟩

end ReflOddAll
