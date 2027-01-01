import PancakeBounds.ThreeLay
import PancakeBounds.AdaptBound

/-!
# The layout is fair, and the number of its blocks
-/

namespace Pancake.Three
open Pancake.FT Pancake.FT.Long Pancake.FT.Adapt

namespace Dat
variable {D : Dat} {n K : ℕ} {d : Line (Fin n) n K} {p : Equiv.Perm ℤ}

section
variable (hF : D.Fine n p)
include hF

/-- a base pair that meets a shape lies in it -/
theorem BE.rl {e : ℤ} (h : D.BE n e) : D.RL e ↔ D.RL (e + 1) := by
  constructor
  · rintro ⟨m, hm, i, hi, rfl⟩
    obtain ⟨i', hi', h1⟩ := (hF.ins m hm).one i hi h.2.2.1
    exact ⟨m, hm, i', hi', h1⟩
  · rintro ⟨m, hm, i, hi, h1⟩
    obtain ⟨i', hi', h2⟩ := (hF.ins m hm).two i hi (by rw [h1]; exact h.2.2.2)
    exact ⟨m, hm, i', hi', by omega⟩

/-- the letters that are in no block -/
theorem no_block {z : ℤ} (h : ¬ ∃ j, D.Op n p j z) : D.Fr n z ∨ ∃ e, D.DE n p e ∧ (z = e ∨ z = e + 1) := by
  have h0 : ¬ D.RL z := by rintro ⟨m, hm, i, hi, e⟩; exact h ⟨m, .inl ⟨hm, i, hi, e⟩⟩
  by_cases h1 : D.BE n z
  · right
    have hP : D.PP n z := ⟨h1, h0, fun h2 => h0 ((BE.rl hF h1).2 h2)⟩
    refine ⟨z, ?_, .inl rfl⟩
    by_contra h2; exact h ⟨z, .inr ⟨hP, h2, .inl rfl⟩⟩
  by_cases h2 : D.BE n (z - 1)
  · right
    have hP : D.PP n (z - 1) := ⟨h2, fun h3 => h0 (by have := (BE.rl hF h2).1 h3; rwa [sub_add_cancel] at this), by rwa [sub_add_cancel]⟩
    refine ⟨z - 1, ?_, .inr (by omega)⟩
    by_contra h3; exact h ⟨z - 1, .inr ⟨hP, h3, .inr (.inl (by omega))⟩⟩
  exact .inl ⟨h0, h1, h2⟩

theorem gl_same {j j' x : ℤ} (h : D.Gl n p j x) (h' : D.Gl n p j' (x + 1)) : j = j' :=
  Op.uniq hF (Gl.op hF h).2 (Gl.op hF h').1

/-- along a block of a shape all letters are listed in the same direction -/
theorem dir_const {m : ℤ} (hm : m ∈ D.Cen) : ∀ B ∈ (D.S m).blk, ∀ i ∈ B, ∀ i' ∈ B, D.dir m i = D.dir m i' := by
  intro B hB
  have key : ∀ (C : List ℕ), (∀ i i', [i, i'] <:+: C → D.dir m i' = D.dir m i) → ∀ i ∈ C, ∀ j, C.head? = some j → D.dir m i = D.dir m j := by
    intro C
    induction C with
    | nil => intro _ i hi; simp at hi
    | cons a C ih =>
      intro h i hi j hj
      simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
      rcases List.mem_cons.1 hi with rfl | hi
      · rfl
      · cases C with
        | nil => simp at hi
        | cons b C =>
          rw [ih (fun i i' h1 => h i i' (h1.trans (List.suffix_cons a _).isInfix)) i hi b rfl]
          exact h a b ⟨[], C, by simp⟩
  intro i hi i' hi'
  obtain ⟨j, hj⟩ : ∃ j, B.head? = some j := by cases B with
    | nil => simp at hi
    | cons a B => exact ⟨a, rfl⟩
  have h1 := key B fun i i' h => ((hF.ins m hm).run B hB i i' h).1
  rw [h1 i hi j hj, h1 i' hi' j hj]

/-- a letter of a shape that is not glued to the next one is at the right end of its block -/
theorem right_end {m : ℤ} (hm : m ∈ D.Cen) {B : List ℕ} (hB : B ∈ (D.S m).blk) {i : ℕ} (hi : i ∈ B) (h : ¬ D.Gl n p m (D.g m i)) :
    (D.dir m i = true ∧ B.getLast? = some i) ∨ (D.dir m i = false ∧ B.head? = some i) := by
  cases hd : D.dir m i with
  | true =>
    refine .inl ⟨rfl, (last_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    exact h (.inl ⟨hm, B, hB, i, k, hk, .inl ⟨hd, rfl⟩⟩)
  | false =>
    refine .inr ⟨rfl, (head_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    exact h (.inl ⟨hm, B, hB, k, i, hk, .inr ⟨((hF.ins m hm).run B hB k i hk).1 ▸ hd, rfl⟩⟩)
theorem left_end {m : ℤ} (hm : m ∈ D.Cen) {B : List ℕ} (hB : B ∈ (D.S m).blk) {i : ℕ} (hi : i ∈ B) (h : ¬ D.Gl n p m (D.g m i - 1)) :
    (D.dir m i = true ∧ B.head? = some i) ∨ (D.dir m i = false ∧ B.getLast? = some i) := by
  have hI := hF.ins m hm
  cases hd : D.dir m i with
  | true =>
    refine .inl ⟨rfl, (head_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := hI.run B hB k i hk
    rw [hd] at h1
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h (.inl ⟨hm, B, hB, k, i, hk, .inl ⟨h1.symm, by omega⟩⟩)
    · rw [h2] at h1; simp at h1
  | false =>
    refine .inr ⟨rfl, (last_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := hI.run B hB i k hk
    rcases h2 with ⟨h2, -⟩ | ⟨-, h2⟩
    · rw [hd] at h2; simp at h2
    · exact h (.inl ⟨hm, B, hB, i, k, hk, .inr ⟨hd, by omega⟩⟩)

/-- **No block is crossed.** -/
theorem uncrossed {A E : ℤ} (hA : ¬ ∃ j, D.Op n p j A) (hE : ¬ ∃ j, D.Op n p j E) (h0 : 0 ≤ A) (h1 : E + 1 < n) (hAE : A + 3 ≤ E)
    (hg : ∀ x, A < x → x + 1 < E → ∃ j, D.Gl n p j x) (h2 : p (E - 1) = A) : p (A + 1) ≠ E := by
  intro h3
  obtain ⟨j, hj⟩ := hg (A + 1) (by omega) (by omega)
  have hall : ∀ k : ℕ, A + 1 + k + 1 < E → D.Gl n p j (A + 1 + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hj
    | succ k ih =>
      intro h
      have h4 := ih (by push_cast at h; omega)
      obtain ⟨j', h5⟩ := hg (A + 1 + (k + 1 : ℕ)) (by omega) (by omega)
      have h6 : A + 1 + ((k + 1 : ℕ) : ℤ) = A + 1 + k + 1 := by push_cast; ring
      rw [h6] at h5 ⊢
      rwa [gl_same hF h4 h5]
  have hgl : ∀ x, A < x → x + 1 < E → D.Gl n p j x := fun x hx hx' => by
    have := hall (x - A - 1).toNat (by omega)
    rwa [show A + 1 + ((x - A - 1).toNat : ℤ) = x by omega] at this
  have hop : ∀ x, A < x → x < E → D.Op n p j x := fun x hx hx' => by
    by_cases h4 : x + 1 < E
    · exact (Gl.op hF (hgl x hx h4)).1
    · have := (Gl.op hF (hgl (x - 1) (by omega) (by omega))).2
      rwa [sub_add_cancel] at this
  by_cases hjC : j ∈ D.Cen
  · have hI := hF.ins j hjC
    obtain ⟨i, hi, e⟩ := cen_op hF hjC (hop (A + 1) (by omega) (by omega))
    obtain ⟨B, hB, hiB⟩ := hI.ok.2 i hi
    have walk : ∀ k : ℕ, A + 1 + k < E → ∃ i' ∈ B, D.g j i' = A + 1 + k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨i, hiB, by simpa using e⟩
      | succ k ih =>
        intro h
        obtain ⟨i', hi', e'⟩ := ih (by push_cast at h; omega)
        have h4 := hgl (A + 1 + k) (by omega) (by push_cast at h; omega)
        rcases h4 with ⟨-, B', hB', k₁, k₂, hk, h5⟩ | ⟨h5, -⟩
        swap; · exact absurd hjC (PP.not_cen hF h5)
        have a1 : k₁ ∈ B' := hk.subset (by simp)
        have a2 : k₂ ∈ B' := hk.subset (by simp)
        have hi'k := hI.ok.1 B hB i' hi'
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · obtain rfl : k₁ = i' := hI.inj _ (hI.ok.1 B' hB' _ a1) _ hi'k (by omega)
          obtain rfl := hI.inn.2.2.1 B hB B' hB' _ hi' a1
          refine ⟨k₂, a2, ?_⟩
          rcases (hI.run B hB _ _ hk).2 with ⟨-, h7⟩ | ⟨h7, -⟩
          · push_cast; omega
          · rw [h5] at h7; simp at h7
        · obtain rfl : k₂ = i' := hI.inj _ (hI.ok.1 B' hB' _ a2) _ hi'k (by omega)
          obtain rfl := hI.inn.2.2.1 B hB B' hB' _ hi' a2
          refine ⟨k₁, a1, ?_⟩
          rcases (hI.run B hB _ _ hk).2 with ⟨h7, -⟩ | ⟨-, h7⟩
          · rw [h5] at h7; simp at h7
          · push_cast; omega
    obtain ⟨i', hi', e'⟩ := walk (E - 1 - A - 1).toNat (by omega)
    have e' : D.g j i' = E - 1 := by omega
    have l1 := left_end hF hjC hB hiB fun h => hA ⟨j, by have := (Gl.op hF h).1; rwa [e, add_sub_cancel_right] at this⟩
    have l2 := right_end hF hjC hB hi' fun h => hE ⟨j, by have := (Gl.op hF h).2; rwa [e', sub_add_cancel] at this⟩
    have l3 := dir_const hF hjC B hB i hiB i' hi'
    have bA : Ball p 16 j A := by
      have := (hI.ball i hi).sub1
      rw [e, add_sub_cancel_right] at this
      exact this.mono (by omega)
    have bE : Ball p 16 j E := by
      have := (hI.ball i' (hI.ok.1 B hB i' hi')).add1
      rw [e', sub_add_cancel] at this
      exact this.mono (by omega)
    have sA : Sgl D.ψ (D.S j) (D.g j) A := by
      by_contra h; obtain ⟨k, hk, -⟩ := near_block hF hjC bA h; exact hA ⟨k, hk⟩
    have sE : Sgl D.ψ (D.S j) (D.g j) E := by
      by_contra h; obtain ⟨k, hk, -⟩ := near_block hF hjC bE h; exact hE ⟨k, hk⟩
    rcases l1 with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> rcases l2 with ⟨m3, m4⟩ | ⟨m3, m4⟩
    · refine hI.uncr B hB i i' (A + 1) (E - 1) m2 m4 (.inl ⟨m1, e.symm, e'.symm⟩) (by rwa [add_sub_cancel_right]) (by rwa [sub_add_cancel]) (by omega) (by omega)
    · rw [l3, m3] at m1; simp at m1
    · rw [l3, m3] at m1; simp at m1
    · refine hI.uncr B hB i' i (A + 1) (E - 1) m4 m2 (.inr ⟨m3, e.symm, e'.symm⟩) (by rwa [add_sub_cancel_right]) (by rwa [sub_add_cancel]) (by omega) (by omega)
  · have hl : ∀ x, D.Gl n p j x → D.PP n j ∧ ¬ D.DE n p j ∧ (x = j ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 1)) := by
      rintro x (⟨h, -⟩ | h)
      · exact absurd h hjC
      · exact h
    obtain ⟨hP, hD, h4⟩ := hl _ hj
    have hPj : ∀ x, x = j ∨ x = j + 1 ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 2) → D.Op n p j x := fun x h => .inr ⟨hP, hD, h⟩
    by_cases hX : D.XE n p j
    · have h5 : A + 2 = j := by
        by_contra h5
        exact hA ⟨j, hPj _ (by simp only [hX, true_and] at h4 ⊢; omega)⟩
      have h6 : E = j + 3 := by
        have a1 : ∀ x, D.Op n p j x → x ≤ j + 2 := by
          rintro x (⟨h, -⟩ | ⟨-, -, h⟩)
          · exact absurd h hjC
          · omega
        have a2 := a1 (E - 1) (hop _ (by omega) (by omega))
        by_contra h6
        exact hE ⟨j, hPj _ (by simp only [hX, true_and]; omega)⟩
      have hC := hX.1
      obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := hC
      refine hX.2 ⟨hX.1, ?_, ?_⟩
      · rcases no_block hF hA with h7 | ⟨e, h7, h8 | h8⟩
        · rwa [show j - 2 = A by omega]
        · exact absurd h7.1.1.1 (by rw [← h8, show A = j - 1 - 1 by omega]; exact c3.2.2)
        · have h9 := h7.1.2.2.2.2.2.2
          rw [show e + 2 = j - 1 by omega, ← c5] at h9
          have := p.injective h9; omega
      · rcases no_block hF hE with h7 | ⟨e, h7, h8 | h8⟩
        · rwa [show j + 3 = E by omega]
        · have h9 := h7.1.2.2.2.2.2.1
          rw [show e - 1 = j + 2 by omega, ← c6] at h9
          have := p.injective h9; omega
        · exact absurd h7.1.1.1 (by rw [show e = j + 2 by omega]; exact c4.2.1)
    · have h5 : j = A + 1 := by simp only [hX, false_and, or_false] at h4; omega
      have h6 : E = A + 3 := by
        by_contra h6
        have := (hl _ (hgl (A + 2) (by omega) (by omega))).2.2
        simp only [hX, false_and, or_false] at this; omega
      have hC : D.CE n p j := by
        refine ⟨hP, by omega, by omega, ?_, ?_, by rw [show j + 1 = E - 1 by omega, h2]; omega, by rw [h5, h3]; omega⟩
        · rw [show j - 1 = A by omega]
          rcases no_block hF hA with h7 | ⟨e, h7, h8 | h8⟩
          · exact h7
          · have a1 := h7.1.1.1.2.2.2; have a2 := hP.1.2.2.1
            rw [show e + 1 = j by omega, a2] at a1; omega
          · exact absurd hP.1 (by have := h7.1.2.2.2.2.1.2.1; rwa [show e + 2 = j by omega] at this)
        · rw [show j + 2 = E by omega]
          rcases no_block hF hE with h7 | ⟨e, h7, h8 | h8⟩
          · exact h7
          · exact absurd hP.1 (by have := h7.1.2.2.2.1.2.2; rwa [show e - 1 - 1 = j by omega] at this)
          · have a1 := h7.1.1.1.2.2.1; have a2 := hP.1.2.2.2
            rw [show e = j + 1 by omega, a2] at a1; omega
      exact hX ⟨hC, hD⟩
end
end Dat
end Pancake.Three
