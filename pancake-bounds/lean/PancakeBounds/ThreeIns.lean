import PancakeBounds.ThreeLay

/-!
# Shapes from blocks

A shape at `m` is given by its blocks `Bk`: first index, number of letters, first letter and direction. `Ins.of` collects what has to be checked.
-/

namespace Pancake.Three
open Pancake.FT

/-- a block: the indices `i₀, …, i₀ + len - 1` are the letters `a, a + δ, a + 2 δ, …` -/
structure Bk where
  i₀ : ℕ
  len : ℕ
  a : ℤ
  δ : ℤ

namespace Bk
/-- the letter number `j` -/
def at' (b : Bk) (j : ℕ) : ℤ := b.a + b.δ * j
/-- `x` is a letter of the block -/
def In (b : Bk) (x : ℤ) : Prop := (b.δ = 1 ∧ b.a ≤ x ∧ x < b.a + b.len) ∨ (b.δ = -1 ∧ b.a - b.len < x ∧ x ≤ b.a)

theorem at_in {b : Bk} (h : b.δ = 1 ∨ b.δ = -1) {j : ℕ} (hj : j < b.len) : b.In (b.at' j) := by
  unfold In at'; rcases h with h | h <;> rw [h] <;> omega
theorem in_at {b : Bk} {x : ℤ} (h : b.In x) : ∃ j < b.len, b.at' j = x := by
  rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · exact ⟨(x - b.a).toNat, by omega, by unfold at'; rw [h]; omega⟩
  · exact ⟨(b.a - x).toNat, by omega, by unfold at'; rw [h]; omega⟩
end Bk

/-- what is asked of one block; `Out`: the letters outside the shape -/
structure Blk (p : Equiv.Perm ℤ) (ψ : ℤ → ℤ) (Out : ℤ → Prop) (b : Bk) : Prop where
  dir : b.δ = 1 ∨ b.δ = -1
  len : 2 ≤ b.len
  one : ∀ x, b.In x → rr ψ x = 1 → b.In (x + 1)
  two : ∀ x, b.In x → rr ψ x = 2 → b.In (x - 1)
  base : ∃ x, b.In x ∧ rr ψ x = 1
  uncr : Out (b.a - b.δ) → Out (b.a + b.δ * b.len) → rr ψ (b.a - b.δ) = 0 → rr ψ (b.a + b.δ * b.len) = 0 →
    p (b.at' (b.len - 1)) = b.a - b.δ → p b.a ≠ b.a + b.δ * b.len

theorem infix_range {s n i i' : ℕ} (h : [i, i'] <:+: List.range' s n) : ∃ j, j + 1 < n ∧ i = s + j ∧ i' = s + (j + 1) := by
  obtain ⟨u, v, e⟩ := h
  have h0 := congrArg List.length e
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_range'] at h0
  have h1 : (List.range' s n)[u.length]? = some i := by rw [← e]; simp
  have h2 : (List.range' s n)[u.length + 1]? = some i' := by rw [← e]; simp
  rw [List.getElem?_range' (by omega)] at h1 h2
  simp only [Option.some.injEq] at h1 h2
  exact ⟨u.length, by omega, by omega, by omega⟩

/-- **Shapes from blocks.** -/
theorem Ins.of {p : Equiv.Perm ℤ} {ψ : ℤ → ℤ} {m : ℤ} {S : Shape} (bks : List Bk) (g : ℕ → ℤ) (good : S.Good) (ok : S.Ok) (inn : S.Inn) (size : S.k ≤ 13)
    (hS : S.blk = bks.map fun b => List.range' b.i₀ b.len) (hg : ∀ b ∈ bks, ∀ j < b.len, g (b.i₀ + j) = b.at' j)
    (hdis : bks.Pairwise fun b b' => ∀ x, b.In x → b'.In x → False) (hB : ∀ b ∈ bks, Blk p ψ (fun x => ∀ b ∈ bks, ¬ b.In x) b)
    (mid : ∃ i < S.k, g i = m) (right : ∃ i < S.k, g i = m + 1) (up : ∀ q ∈ S.up, p (g q.1) = g q.2) (ball : ∀ i < S.k, Ball p 12 m (g i))
    (excl : ∀ pat ∈ S.stuck, ∃ x y, (x, y, true) ∈ pat ∧ x < S.k ∧ y < S.k ∧ Ex p (Sgl ψ S g) (g x) (g y)) :
    ∃ dir, Ins p ψ m S g dir := by
  classical
  have hmem : ∀ b ∈ bks, List.range' b.i₀ b.len ∈ S.blk := fun b hb => by rw [hS]; exact List.mem_map.2 ⟨b, hb, rfl⟩
  have hk : ∀ b ∈ bks, ∀ j < b.len, b.i₀ + j < S.k := fun b hb j hj => ok.1 _ (hmem b hb) _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hidx : ∀ i < S.k, ∃ b ∈ bks, ∃ j < b.len, i = b.i₀ + j := fun i hi => by
    obtain ⟨B, hB', hiB⟩ := ok.2 i hi
    rw [hS] at hB'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB'
    have := List.mem_range'_1.1 hiB
    exact ⟨b, hb, i - b.i₀, by omega, by omega⟩
  have hd : ∀ b ∈ bks, ∀ b' ∈ bks, ∀ x, b.In x → b'.In x → b = b' := fun b hb b' hb' x h h' => by
    by_contra hne
    haveI : Std.Symm fun b b' : Bk => ∀ x, b.In x → b'.In x → False := ⟨fun b b' h x h1 h2 => h x h2 h1⟩
    exact hdis.forall hb hb' hne x h h'
  have hin : ∀ b ∈ bks, ∀ j < b.len, b.In (g (b.i₀ + j)) := fun b hb j hj => by rw [hg b hb j hj]; exact Bk.at_in (hB b hb).dir hj
  have hsame : ∀ b ∈ bks, ∀ b' ∈ bks, ∀ i, b.i₀ ≤ i → i < b.i₀ + b.len → b'.i₀ ≤ i → i < b'.i₀ + b'.len → b = b' := fun b hb b' hb' i h1 h2 h3 h4 => by
    have a1 := hin b hb (i - b.i₀) (by omega); have a2 := hin b' hb' (i - b'.i₀) (by omega)
    rw [show b.i₀ + (i - b.i₀) = i by omega] at a1; rw [show b'.i₀ + (i - b'.i₀) = i by omega] at a2
    exact hd b hb b' hb' _ a1 a2
  let dir : ℕ → Bool := fun i => decide (∃ b ∈ bks, b.i₀ ≤ i ∧ i < b.i₀ + b.len ∧ b.δ = 1)
  have hdir : ∀ b ∈ bks, ∀ j < b.len, (dir (b.i₀ + j) = true ↔ b.δ = 1) := fun b hb j hj => by
    simp only [dir, decide_eq_true_eq]
    constructor
    · rintro ⟨b', hb', h1, h2, h3⟩
      rwa [hsame b hb b' hb' _ (by omega) (by omega) h1 h2]
    · intro h; exact ⟨b, hb, by omega, by omega, h⟩
  have hdir' : ∀ b ∈ bks, ∀ j < b.len, b.δ = -1 → dir (b.i₀ + j) = false := fun b hb j hj h => by
    rw [← Bool.not_eq_true, hdir b hb j hj, h]; decide
  have hfind : ∀ b ∈ bks, ∀ x, b.In x → ∃ j < b.len, g (b.i₀ + j) = x := fun b hb x h => by
    obtain ⟨j, hj, e⟩ := Bk.in_at h; exact ⟨j, hj, by rw [hg b hb j hj, e]⟩
  have hout : ∀ x, (∀ i < S.k, g i ≠ x) → ∀ b ∈ bks, ¬ b.In x := fun x h b hb h1 => by
    obtain ⟨j, hj, e⟩ := hfind b hb x h1; exact h _ (hk b hb j hj) e
  refine ⟨dir, good, ok, inn, size, mid, right, ?_, ?_, up, ball, ?_, ?_, ?_, ?_, excl⟩
  · intro i hi i' hi' h
    obtain ⟨b, hb, j, hj, rfl⟩ := hidx i hi; obtain ⟨b', hb', j', hj', rfl⟩ := hidx i' hi'
    have h1 := hin b hb j hj; have h2 := hin b' hb' j' hj'
    rw [← h] at h2
    obtain rfl := hd b hb b' hb' _ h1 h2
    rw [hg b hb j hj, hg b hb j' hj'] at h
    unfold Bk.at' at h
    rcases (hB b hb).dir with h3 | h3 <;> rw [h3] at h <;> omega
  · intro B hB' i i' h
    rw [hS] at hB'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB'
    obtain ⟨j, hj, rfl, rfl⟩ := infix_range h
    have a1 := hg b hb j (by omega); have a2 := hg b hb (j + 1) hj
    unfold Bk.at' at a1 a2
    rcases (hB b hb).dir with h3 | h3
    · have b1 := (hdir b hb j (by omega)).2 h3; have b2 := (hdir b hb (j + 1) hj).2 h3
      refine ⟨b2.trans b1.symm, .inl ⟨b1, ?_⟩⟩
      rw [a1, a2, h3]; push_cast; ring
    · have b1 := hdir' b hb j (by omega) h3; have b2 := hdir' b hb (j + 1) hj h3
      refine ⟨b2.trans b1.symm, .inr ⟨b1, ?_⟩⟩
      rw [a1, a2, h3]; push_cast; ring
  · intro i hi h
    obtain ⟨b, hb, j, hj, rfl⟩ := hidx i hi
    obtain ⟨j', hj', e⟩ := hfind b hb _ ((hB b hb).one _ (hin b hb j hj) h)
    exact ⟨_, hk b hb j' hj', e⟩
  · intro i hi h
    obtain ⟨b, hb, j, hj, rfl⟩ := hidx i hi
    obtain ⟨j', hj', e⟩ := hfind b hb _ ((hB b hb).two _ (hin b hb j hj) h)
    exact ⟨_, hk b hb j' hj', e⟩
  · intro B hB'
    rw [hS] at hB'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB'
    obtain ⟨x, hx, h1⟩ := (hB b hb).base
    obtain ⟨j, hj, e1⟩ := Bk.in_at hx; obtain ⟨j', hj', e2⟩ := Bk.in_at ((hB b hb).one x hx h1)
    have hinf : ∀ j, j + 1 < b.len → [b.i₀ + j, b.i₀ + (j + 1)] <:+: List.range' b.i₀ b.len := fun j hj => by
      refine ⟨List.range' b.i₀ j, List.range' (b.i₀ + (j + 2)) (b.len - (j + 2)), ?_⟩
      have e1 : [b.i₀ + j, b.i₀ + (j + 1)] = List.range' (b.i₀ + j) 2 := by simp [List.range'_succ]; omega
      rw [e1, List.range'_append_1, show b.i₀ + (j + 2) = b.i₀ + (j + 2) from rfl, List.range'_append_1]
      congr 1; omega
    unfold Bk.at' at e1 e2
    rcases (hB b hb).dir with h3 | h3
    · rw [h3] at e1 e2
      have h4 : j' = j + 1 := by omega
      subst h4
      refine ⟨_, _, hinf j hj', .inl ⟨(hdir b hb j hj).2 h3, ?_⟩⟩
      rw [hg b hb j hj]; unfold Bk.at'; rw [h3, e1]; exact h1
    · rw [h3] at e1 e2
      have h4 : j = j' + 1 := by omega
      subst h4
      refine ⟨_, _, hinf j' hj, .inr ⟨hdir' b hb j' hj' h3, ?_⟩⟩
      rw [hg b hb _ hj]; unfold Bk.at'; rw [h3, e1]; exact h1
  · intro B hB' i i' u w h1 h2 h3 h4 h5 h6 h7
    rw [hS] at hB'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB'
    have hl := (hB b hb).len
    have e1 : i = b.i₀ := by
      rw [List.head?_range'] at h1
      simp only [show b.len ≠ 0 by omega, ite_false, Option.some.injEq] at h1; exact h1.symm
    have e2 : i' = b.i₀ + (b.len - 1) := by
      rw [List.getLast?_range'] at h2
      simp only [show b.len ≠ 0 by omega, ite_false, Option.some.injEq] at h2; omega
    have e0 : b.i₀ = b.i₀ + 0 := rfl
    have v1 : g i = b.a := by rw [e1, e0, hg b hb 0 (by omega)]; simp [Bk.at']
    have v2 : g i' = b.at' (b.len - 1) := by rw [e2, hg b hb _ (by omega)]
    have v3 : b.at' (b.len - 1) = b.a + b.δ * b.len - b.δ := by unfold Bk.at'; push_cast [show 1 ≤ b.len by omega]; ring
    have hU := (hB b hb).uncr
    rcases h3 with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩
    · have hδ : b.δ = 1 := by
        rw [e1, e0] at h3; exact (hdir b hb 0 (by omega)).1 h3
      have a1 : b.a - b.δ = g i - 1 := by rw [v1, hδ]
      have a2 : b.a + b.δ * b.len = g i' + 1 := by rw [v2, v3, hδ]; ring
      refine hU (by rw [a1]; exact hout _ h4.2) (by rw [a2]; exact hout _ h5.2) (by rw [a1]; exact h4.1) (by rw [a2]; exact h5.1) (by rw [← v2, a1]; exact h6) ?_
      rw [a2, ← v1]; exact h7
    · have hδ : b.δ = -1 := by
        refine (hB b hb).dir.resolve_left fun h => ?_
        have := (hdir b hb 0 (by omega)).2 h
        rw [← e0, ← e1, h3] at this; simp at this
      have a1 : b.a - b.δ = g i + 1 := by rw [v1, hδ]; ring
      have a2 : b.a + b.δ * b.len = g i' - 1 := by rw [v2, v3, hδ]; ring
      refine hU (by rw [a1]; exact hout _ h5.2) (by rw [a2]; exact hout _ h4.2) (by rw [a1]; exact h5.1) (by rw [a2]; exact h4.1) (by rw [← v2, a1]; exact h7) ?_
      rw [a2, ← v1]; exact h6
end Pancake.Three
