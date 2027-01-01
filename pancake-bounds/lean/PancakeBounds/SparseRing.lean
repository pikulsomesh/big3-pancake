import PancakeBounds.ScatterThm

/-!
# Alternating cycles of two stacks, with signs

A stack, closed up to a ring, gives a matching `m` of the ends of its pancakes without fixed points (`exists_ring`). For two such matchings `mp`, `mq`
the ends can be given two sides so that both matchings change the side (`exists_side`). So every alternating cycle of the two stacks gets one direction.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset

theorem exists_side {β : Type*} [Finite β] {mp mq : β → β} (hp : ∀ x, mp (mp x) = x) (hp' : ∀ x, mp x ≠ x) (hq : ∀ x, mq (mq x) = x)
    (hq' : ∀ x, mq x ≠ x) : ∃ σ : β → Bool, (∀ x, σ (mp x) = !σ x) ∧ ∀ x, σ (mq x) = !σ x := by
  classical
  let r : Equiv.Perm β := ⟨fun x => mq (mp x), fun x => mp (mq x), fun x => by simp only [hq, hp],
    fun x => by simp only [hp, hq]⟩
  let s := Equiv.Perm.SameCycle.setoid r
  obtain ⟨φ, hφ⟩ := Countable.exists_injective_nat (Quotient s)
  have h1 : ∀ x, (⟦mp x⟧ : Quotient s) ≠ ⟦x⟧ := by
    intro x h
    obtain ⟨k, -, h2⟩ := (Quotient.exact h.symm : r.SameCycle x (mp x)).exists_pow_eq'
    refine no_return (m := mp) (f := mq) hp hq hq' k x (fun i _ => hp' _) ?_
    rw [← h2, Equiv.Perm.coe_pow]; rfl
  have h2 : ∀ x, (⟦mq x⟧ : Quotient s) = ⟦mp x⟧ := by
    intro x
    refine Quotient.sound ?_
    have : r (mp x) = mq x := by change mq (mp (mp x)) = _; rw [hp]
    rw [← this]
    exact (Equiv.Perm.SameCycle.refl r (mp x)).apply_left
  have h3 : ∀ x, (⟦mp (mq x)⟧ : Quotient s) = ⟦x⟧ := by
    intro x
    rw [← h2, hq]
  refine ⟨fun x => decide (φ ⟦x⟧ < φ ⟦mp x⟧), fun x => ?_, fun x => ?_⟩
  · have h4 : φ ⟦x⟧ ≠ φ ⟦mp x⟧ := fun h => h1 x (hφ h).symm
    simp only [hp]
    by_cases h5 : φ ⟦x⟧ < φ ⟦mp x⟧
    · simp [h5, Nat.not_lt.2 h5.le]
    · have : φ ⟦mp x⟧ < φ ⟦x⟧ := by omega
      simp [h5, this]
  · have h4 : φ ⟦x⟧ ≠ φ ⟦mp x⟧ := fun h => h1 x (hφ h).symm
    simp only [h2, h3]
    by_cases h5 : φ ⟦x⟧ < φ ⟦mp x⟧
    · simp [h5, Nat.not_lt.2 h5.le]
    · have : φ ⟦mp x⟧ < φ ⟦x⟧ := by omega
      simp [h5, this]

variable {α : Type}

/-- the ends without a link are the top end and the bottom end -/
theorem end_cases {P : Stack α} (hP : Full P) {x₀ : End α} {P₀ : Stack α} (h0 : P = x₀ :: P₀) (e : End α) :
    (∃ f, s(e, f) ∈ links P) ∨ e = x₀ ∨ e = lower (P.getLast (by rw [h0]; simp)) := by
  obtain ⟨y, hy, h1⟩ := exists_entry hP e.1
  obtain ⟨A, B, h2⟩ := List.append_of_mem hy
  have h3 : e = y ∨ e = lower y := by
    rcases e with ⟨a, _ | _⟩ <;> rcases y with ⟨b, _ | _⟩ <;> simp_all [lower]
  rcases h3 with rfl | rfl
  · rcases List.eq_nil_or_concat A with rfl | ⟨A, z, rfl⟩
    · right; left
      rw [h0] at h2; exact (List.cons.inj h2).1.symm
    · left
      refine ⟨lower z, ?_⟩
      rw [Sym2.eq_swap]
      exact links_iff.2 ⟨A, z, e, B, by rw [h2]; simp, rfl⟩
  · cases B with
    | nil =>
      right; right
      congr 1
      simp [h2]
    | cons z B => exact .inl ⟨z, links_iff.2 ⟨A, y, z, B, h2, rfl⟩⟩

theorem links_top {P : Stack α} (hP : Full P) {x₀ : End α} {P₀ : Stack α} (h0 : P = x₀ :: P₀) (f : End α) : s(x₀, f) ∉ links P := by
  intro h
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
  have hn := List.Nodup.of_map _ hP.1
  have hf := hP.1
  rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
  · -- the lower end of `x` is the top end
    have h4 : x = x₀ := by
      refine entry_unique hP (by rw [h1]; simp) (by rw [h0]; simp) ?_
      rw [h3]; rfl
    rw [h4] at h3
    exact lower_ne x₀ h3.symm
  · rw [h3] at h0
    rw [h1] at hn
    cases A with
    | nil =>
      rw [h0] at h1
      have := (List.cons.inj h1).1
      rw [this] at hn; simp at hn
    | cons z A =>
      rw [h0] at h1
      have := (List.cons.inj h1).1
      rw [this] at hn; simp at hn

theorem links_bottom {P : Stack α} (hP : Full P) (h0 : P ≠ []) (f : End α) : s(lower (P.getLast h0), f) ∉ links P := by
  intro h
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
  have hn := List.Nodup.of_map _ hP.1
  have hl : P.getLast h0 ∈ P := List.getLast_mem h0
  rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
  · have h4 : P.getLast h0 = x := by
      have := congrArg lower h3
      rwa [lower_lower_end, lower_lower_end] at this
    have h5 : P.getLast h0 = (y :: B).getLast (by simp) := by simp [h1]
    have h6 : x ∈ y :: B := by rw [← h4, h5]; exact List.getLast_mem _
    rw [h1, List.nodup_append, List.nodup_cons] at hn
    exact hn.2.1.1 h6
  · have h4 : y = P.getLast h0 := entry_unique hP (by rw [h1]; simp) hl (by rw [← h3]; rfl)
    rw [← h4] at h3
    exact lower_ne y h3

/-- **A stack as a ring.** -/
theorem exists_ring {P : Stack α} (hP : Full P) (h0 : P ≠ []) : ∃ m : End α → End α, (∀ x, m (m x) = x) ∧ (∀ x, m x ≠ x) ∧
    (∀ e f, s(e, f) ∈ links P → m e = f) ∧ {x | s(x, m x) ∉ links P}.ncard ≤ 2 := by
  classical
  obtain ⟨x₀, P₀, e0⟩ := List.exists_cons_of_ne_nil h0
  set b := lower (P.getLast h0) with hb
  have hM := hP.matching
  have ha : ∀ f, s(x₀, f) ∉ links P := links_top hP e0
  have hb' : ∀ f, s(b, f) ∉ links P := links_bottom hP h0
  have hab : x₀ ≠ b := by
    intro h
    have h1 : P.getLast h0 = x₀ := entry_unique hP (List.getLast_mem h0) (by rw [e0]; simp) (by rw [h]; rfl)
    rw [hb, h1] at h
    exact lower_ne x₀ h.symm
  have hf : ∀ x, x ≠ x₀ → x ≠ b → s(x, pt (links P) x) ∈ links P := by
    intro x h1 h2
    rcases end_cases hP e0 x with ⟨f, h⟩ | h | h
    · rwa [pt_eq hM h]
    · exact absurd h h1
    · exact absurd h h2
  have hself : ∀ x, s(x, x) ∉ links P := fun x h => link_ne hP h rfl
  let m : End α → End α := fun x => if x = x₀ then b else if x = b then x₀ else pt (links P) x
  have m1 : m x₀ = b := by simp [m]
  have m2 : m b = x₀ := by simp [m, hab.symm]
  have m3 : ∀ x, x ≠ x₀ → x ≠ b → m x = pt (links P) x := fun x h1 h2 => by simp [m, h1, h2]
  refine ⟨m, fun x => ?_, fun x => ?_, fun e f h => ?_, ?_⟩
  · by_cases h1 : x = x₀
    · rw [h1, m1, m2]
    · by_cases h2 : x = b
      · rw [h2, m2, m1]
      · have h3 := hf x h1 h2
        rw [m3 x h1 h2, m3 _ (fun h => ?_) (fun h => ?_), pt_pt hM]
        · rw [h, Sym2.eq_swap] at h3; exact ha _ h3
        · rw [h, Sym2.eq_swap] at h3; exact hb' _ h3
  · by_cases h1 : x = x₀
    · rw [h1, m1]; exact hab.symm
    · by_cases h2 : x = b
      · rw [h2, m2]; exact hab
      · have h3 := hf x h1 h2
        rw [m3 x h1 h2]
        intro h; rw [h] at h3; exact hself x h3
  · rw [m3 e (fun h' => ha f (h' ▸ h)) (fun h' => hb' f (h' ▸ h)), pt_eq hM h]
  · refine (Set.ncard_le_ncard (t := {x₀, b}) ?_ (Set.toFinite _)).trans (Set.ncard_pair hab).le
    intro x hx
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    refine hx ?_
    rw [m3 x h.1 h.2]; exact hf x h.1 h.2

end Pancake.FT.Scat
