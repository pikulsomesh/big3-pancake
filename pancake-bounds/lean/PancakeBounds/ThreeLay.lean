import PancakeBounds.AdaptShape
import PancakeBounds.ThreeRules

/-!
# The layout with all its groups

Letters are integers `0 ≤ x < n`, `p x` is the letter directly above `x`, and the letter `n - 1` is the bottom of the stack. `ψ` is the phase:
`rr ψ x = 0` for a single, `1` for the first and `2` for the second letter of a pair. At finitely many centres `m` there is a shape (`Ins`). The blocks are those of the
shapes, and the pairs that meet no shape. If such a pair is crossed by two letters that are in no block, these two are added to it; if the block of four
would be crossed again (this happens only where the phase is irregular), the pair is given up.
-/

namespace Pancake.FT

theorem infix_pair {B : List ℕ} {i j : ℕ} : [i, j] <:+: B ↔ (i, j) ∈ B.zip B.tail := by
  induction B with
  | nil => simp
  | cons a B ih =>
    cases B with
    | nil => simp [List.infix_cons_iff]
    | cons b B =>
      rw [List.infix_cons_iff, ih]
      simp [List.cons_prefix_cons]

/-- for each letter with two neighbours in its block, the letter above it is in the shape; the blocks are disjoint and have at least two letters -/
def Shape.Inn (S : Shape) : Prop :=
  (∀ B ∈ S.blk, ∀ B' ∈ S.blk, ∀ q ∈ B.zip B.tail, ∀ q' ∈ B'.zip B'.tail, q.2 = q'.1 → ∃ x < S.k, (q.2, x) ∈ S.up) ∧
  (∀ i < S.k, ∃ B ∈ S.blk, ∃ q ∈ B.zip B.tail, i = q.1 ∨ i = q.2) ∧ (∀ B ∈ S.blk, ∀ B' ∈ S.blk, ∀ i ∈ B, i ∈ B' → B = B') ∧
  ∀ q ∈ S.up, q.1 < S.k ∧ q.2 < S.k

end Pancake.FT

namespace Pancake.Three
open Pancake.FT Pancake.FT.Long Pancake.FT.Adapt

/-- `0`: single, `1`: first letter of a pair, `2`: second letter -/
def rr (ψ : ℤ → ℤ) (x : ℤ) : ℤ := (x - ψ x) % 3

theorem rr_cases (ψ : ℤ → ℤ) (x : ℤ) : rr ψ x = 0 ∨ rr ψ x = 1 ∨ rr ψ x = 2 := by unfold rr; omega

/-- a single that the shape does not release -/
def Sgl (ψ : ℤ → ℤ) (S : Shape) (g : ℕ → ℤ) (x : ℤ) : Prop := rr ψ x = 0 ∧ ∀ i < S.k, g i ≠ x

/-- the shape `S` lies at `m`, with the letters `g i` -/
structure Ins (p : Equiv.Perm ℤ) (ψ : ℤ → ℤ) (m : ℤ) (S : Shape) (g : ℕ → ℤ) (dir : ℕ → Bool) : Prop where
  good : S.Good
  ok : S.Ok
  inn : S.Inn
  size : S.k ≤ 13
  mid : ∃ i < S.k, g i = m
  right : ∃ i < S.k, g i = m + 1
  inj : ∀ i < S.k, ∀ i' < S.k, g i = g i' → i = i'
  run : ∀ B ∈ S.blk, ∀ i i', [i, i'] <:+: B → dir i' = dir i ∧ ((dir i = true ∧ g i' = g i + 1) ∨ (dir i = false ∧ g i = g i' + 1))
  up : ∀ q ∈ S.up, p (g q.1) = g q.2
  ball : ∀ i < S.k, Ball p 12 m (g i)
  one : ∀ i < S.k, rr ψ (g i) = 1 → ∃ i' < S.k, g i' = g i + 1
  two : ∀ i < S.k, rr ψ (g i) = 2 → ∃ i' < S.k, g i' = g i - 1
  base : ∀ B ∈ S.blk, ∃ i i', [i, i'] <:+: B ∧ ((dir i = true ∧ rr ψ (g i) = 1) ∨ (dir i = false ∧ rr ψ (g i') = 1))
  uncr : ∀ B ∈ S.blk, ∀ i i' u w, B.head? = some i → B.getLast? = some i' → ((dir i = true ∧ u = g i ∧ w = g i') ∨ (dir i = false ∧ u = g i' ∧ w = g i)) →
    Sgl ψ S g (u - 1) → Sgl ψ S g (w + 1) → p w = u - 1 → p u ≠ w + 1
  excl : ∀ pat ∈ S.stuck, ∃ x y, (x, y, true) ∈ pat ∧ x < S.k ∧ y < S.k ∧ Ex p (Sgl ψ S g) (g x) (g y)

theorem Ball.mono {p : Equiv.Perm ℤ} {x y : ℤ} {k l : ℕ} (h : k ≤ l) (hb : Ball p k x y) : Ball p l x y := by
  induction l, h using Nat.le_induction with
  | base => exact hb
  | succ l _ ih => exact ⟨y, ih, .inl rfl⟩
theorem Ball.step {p : Equiv.Perm ℤ} {x y z : ℤ} {k : ℕ} (hb : Ball p k x y) (h : Step p y z) : Ball p (k + 1) x z := ⟨y, hb, .inr h⟩
theorem Ball.zero {p : Equiv.Perm ℤ} (x : ℤ) : Ball p 0 x x := rfl
theorem Ball.add1 {p : Equiv.Perm ℤ} {x y : ℤ} {k : ℕ} (hb : Ball p k x y) : Ball p (k + 1) x (y + 1) := hb.step (.inl rfl)
theorem Ball.sub1 {p : Equiv.Perm ℤ} {x y : ℤ} {k : ℕ} (hb : Ball p k x y) : Ball p (k + 1) x (y - 1) := hb.step (.inr (.inl rfl))

theorem Step.symm {p : Equiv.Perm ℤ} {x y : ℤ} (h : Step p x y) : Step p y x := by
  rcases h with h | h | h | h
  · exact .inr (.inl (by omega))
  · exact .inl (by omega)
  · exact .inr (.inr (.inr h.symm))
  · exact .inr (.inr (.inl h.symm))
theorem Ball.trans {p : Equiv.Perm ℤ} {x y z : ℤ} {k l : ℕ} (h : Ball p k x y) (h' : Ball p l y z) : Ball p (k + l) x z := by
  induction l generalizing z with
  | zero => obtain rfl : y = z := h'; exact h
  | succ l ih => obtain ⟨w, h1, h2⟩ := h'; exact ⟨w, ih h1, h2⟩
theorem Ball.symm {p : Equiv.Perm ℤ} {x y : ℤ} {k : ℕ} (h : Ball p k x y) : Ball p k y x := by
  induction k generalizing y with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨w, h1, h2⟩ := h
    have h3 : Ball p 1 y w := ⟨y, rfl, h2.imp Eq.symm Step.symm⟩
    have := h3.trans (ih h1)
    rwa [Nat.add_comm] at this

/-- the centres with their shapes -/
structure Dat where
  ψ : ℤ → ℤ
  Cen : Set ℤ
  S : ℤ → Shape
  g : ℤ → ℕ → ℤ
  dir : ℤ → ℕ → Bool

namespace Dat
variable (D : Dat) (n : ℕ) (p : Equiv.Perm ℤ)

/-- What is asked of the centres: the shapes are disjoint, the ball of radius 20 around a centre with a stuck pattern meets no other ball, no ball
reaches the ends of the line, and the phase is regular in the balls. -/
structure Fine : Prop where
  ins : ∀ m ∈ D.Cen, Ins p D.ψ m (D.S m) (D.g m) (D.dir m)
  disj : ∀ m ∈ D.Cen, ∀ m' ∈ D.Cen, ∀ i < (D.S m).k, ∀ i' < (D.S m').k, D.g m i = D.g m' i' → m = m'
  apart : ∀ m ∈ D.Cen, (D.S m).stuck ≠ [] → ∀ m' ∈ D.Cen, ∀ x, Ball p 20 m x → Ball p 20 m' x → m = m'
  inside : ∀ m ∈ D.Cen, ∀ x, Ball p 20 m x → 2 ≤ x ∧ x + 4 < n
  reg0 : ∀ m ∈ D.Cen, ∀ x, Ball p 20 m x → rr D.ψ x = 0 → rr D.ψ (x - 1) = 2
  reg1 : ∀ m ∈ D.Cen, ∀ x, Ball p 20 m x → rr D.ψ x = 1 → rr D.ψ (x + 1) = 2
  reg2 : ∀ m ∈ D.Cen, ∀ x, Ball p 20 m x → rr D.ψ x = 2 → rr D.ψ (x - 1) = 1 ∨ x - 1 ∈ D.Cen

/-- a letter of a shape -/
def RL (x : ℤ) : Prop := ∃ m ∈ D.Cen, ∃ i < (D.S m).k, D.g m i = x
/-- the first letter of a base pair -/
def BE (e : ℤ) : Prop := 0 ≤ e ∧ e + 2 < n ∧ rr D.ψ e = 1 ∧ rr D.ψ (e + 1) = 2
/-- a pair that meets no shape -/
def PP (e : ℤ) : Prop := D.BE n e ∧ ¬ D.RL e ∧ ¬ D.RL (e + 1)
/-- a letter that is in no pair and in no shape -/
def Fr (x : ℤ) : Prop := ¬ D.RL x ∧ ¬ D.BE n x ∧ ¬ D.BE n (x - 1)
/-- a pair that is crossed by two such letters -/
def CE (e : ℤ) : Prop := D.PP n e ∧ 1 ≤ e ∧ e + 3 < n ∧ D.Fr n (e - 1) ∧ D.Fr n (e + 2) ∧ p (e + 1) = e - 1 ∧ p e = e + 2
/-- a pair that is given up -/
def DE (e : ℤ) : Prop := D.CE n p e ∧ D.Fr n (e - 2) ∧ D.Fr n (e + 3)
/-- a pair that gets two more letters -/
def XE (e : ℤ) : Prop := D.CE n p e ∧ ¬ D.DE n p e

/-- the letter `x` belongs to the operation `j` -/
def Op (j x : ℤ) : Prop := (j ∈ D.Cen ∧ ∃ i < (D.S j).k, D.g j i = x) ∨
  (D.PP n j ∧ ¬ D.DE n p j ∧ (x = j ∨ x = j + 1 ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 2)))
/-- the operation `j` glues `x` to `x + 1` -/
def Gl (j x : ℤ) : Prop := (j ∈ D.Cen ∧ ∃ B ∈ (D.S j).blk, ∃ i i', [i, i'] <:+: B ∧ ((D.dir j i = true ∧ D.g j i = x) ∨ (D.dir j i = false ∧ D.g j i' = x))) ∨
  (D.PP n j ∧ ¬ D.DE n p j ∧ (x = j ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 1)))

variable {D n p} (hF : D.Fine n p)
include hF

theorem Op.uniq {j j' x : ℤ} (h : D.Op n p j x) (h' : D.Op n p j' x) : j = j' := by
  rcases h with ⟨h1, i, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨g1, i', g2, g3⟩ | ⟨g1, g2, g3⟩
  · exact hF.disj j h1 j' g1 i h2 i' g2 (h3.trans g3.symm)
  · have hr : D.RL x := ⟨j, h1, i, h2, h3⟩
    rcases g3 with rfl | rfl | ⟨g3, rfl | rfl⟩
    · exact absurd hr g1.2.1
    · exact absurd hr g1.2.2
    · exact absurd hr g3.1.2.2.2.1.1
    · exact absurd hr g3.1.2.2.2.2.1.1
  · have hr : D.RL x := ⟨j', g1, i', g2, g3⟩
    rcases h3 with rfl | rfl | ⟨h3, rfl | rfl⟩
    · exact absurd hr h1.2.1
    · exact absurd hr h1.2.2
    · exact absurd hr h3.1.2.2.2.1.1
    · exact absurd hr h3.1.2.2.2.2.1.1
  · have key : ∀ {j j' : ℤ}, D.PP n j → D.XE n p j' → ∀ x, (x = j ∨ x = j + 1) → (x = j' - 1 ∨ x = j' + 2) → False := by
      intro j j' h1 h2 x h3 h4
      have h5 : D.Fr n x := by rcases h4 with rfl | rfl; exacts [h2.1.2.2.2.1, h2.1.2.2.2.2.1]
      rcases h3 with rfl | rfl
      · exact h5.2.1 h1.1
      · exact h5.2.2 (by rw [add_sub_cancel_right]; exact h1.1)
    rcases h3 with h3 | h3 | ⟨h3, h4⟩ <;> rcases g3 with g3 | g3 | ⟨g3, g4⟩
    · omega
    · exfalso
      have a1 := h1.1.2.2.1; have a2 := g1.1.2.2.2
      rw [← h3, g3, a2] at a1; omega
    · exact (key h1 g3 x (.inl h3) g4).elim
    · exfalso
      have a1 := g1.1.2.2.1; have a2 := h1.1.2.2.2
      rw [← g3, h3, a2] at a1; omega
    · omega
    · exact (key h1 g3 x (.inr h3) g4).elim
    · exact (key g1 h3 x (.inl g3) h4).elim
    · exact (key g1 h3 x (.inr g3) h4).elim
    · have a1 := h3.1.2.2.2.2.2; have a2 := g3.1.2.2.2.2.2
      rcases h4 with h4 | h4 <;> rcases g4 with g4 | g4
      · omega
      · have : j + 1 = j' := p.injective (by rw [a1.1, a2.2]; omega)
        omega
      · have : j' + 1 = j := p.injective (by rw [a2.1, a1.2]; omega)
        omega
      · omega

theorem Op.range {j x : ℤ} (h : D.Op n p j x) : (0 ≤ j ∧ j + 1 < n) ∧ 0 ≤ x ∧ x + 1 < n := by
  rcases h with ⟨h1, i, h2, h3⟩ | ⟨h1, -, h3⟩
  · have h4 := hF.inside j h1 j ((Ball.zero j).mono (by omega))
    have h5 := hF.inside j h1 x (((hF.ins j h1).ball i h2).mono (by omega) |> (h3 ▸ ·))
    omega
  · have h4 := h1.1.1; have h5 := h1.1.2.1
    rcases h3 with h3 | h3 | ⟨h3, h6⟩
    · omega
    · omega
    · have := h3.1.2.1; have := h3.1.2.2.1; omega

theorem Gl.op {j x : ℤ} (h : D.Gl n p j x) : D.Op n p j x ∧ D.Op n p j (x + 1) := by
  rcases h with ⟨h1, B, hB, i, i', h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hO := (hF.ins j h1).ok.1 B hB
    have hi := hO i (h2.subset (by simp)); have hi' := hO i' (h2.subset (by simp))
    rcases h3 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;> rcases ((hF.ins j h1).run B hB i i' h2).2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨.inl ⟨h1, i, hi, rfl⟩, .inl ⟨h1, i', hi', h5⟩⟩
    · rw [h3] at h4; simp at h4
    · rw [h3] at h4; simp at h4
    · exact ⟨.inl ⟨h1, i', hi', rfl⟩, .inl ⟨h1, i, hi, h5⟩⟩
  · rcases h3 with rfl | ⟨h3, rfl | rfl⟩
    · exact ⟨.inr ⟨h1, h2, .inl rfl⟩, .inr ⟨h1, h2, .inr (.inl rfl)⟩⟩
    · exact ⟨.inr ⟨h1, h2, .inr (.inr ⟨h3, .inl rfl⟩)⟩, .inr ⟨h1, h2, .inl (by omega)⟩⟩
    · exact ⟨.inr ⟨h1, h2, .inr (.inl rfl)⟩, .inr ⟨h1, h2, .inr (.inr ⟨h3, .inr (by omega)⟩)⟩⟩

theorem Op.gl {j x : ℤ} (h : D.Op n p j x) : D.Gl n p j x ∨ D.Gl n p j (x - 1) := by
  rcases h with ⟨h1, i, h2, rfl⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨B, hB, ⟨i₁, i₂⟩, hq, h4⟩ := (hF.ins j h1).inn.2.1 i h2
    have hq := infix_pair.2 hq
    have hr := ((hF.ins j h1).run B hB i₁ i₂ hq).2
    rcases h4 with rfl | rfl <;> rcases hr with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact .inl (.inl ⟨h1, B, hB, _, _, hq, .inl ⟨h5, rfl⟩⟩)
    · exact .inr (.inl ⟨h1, B, hB, _, _, hq, .inr ⟨h5, by omega⟩⟩)
    · exact .inr (.inl ⟨h1, B, hB, _, _, hq, .inl ⟨h5, by omega⟩⟩)
    · exact .inl (.inl ⟨h1, B, hB, _, _, hq, .inr ⟨h5, rfl⟩⟩)
  · rcases h3 with rfl | rfl | ⟨h3, rfl | rfl⟩
    · exact .inl (.inr ⟨h1, h2, .inl rfl⟩)
    · exact .inr (.inr ⟨h1, h2, .inl (by omega)⟩)
    · exact .inl (.inr ⟨h1, h2, .inr ⟨h3, .inl rfl⟩⟩)
    · exact .inr (.inr ⟨h1, h2, .inr ⟨h3, .inr (by omega)⟩⟩)

/-- a letter with two neighbours in its block: the letter above it belongs to the same operation -/
theorem Gl.above {j x : ℤ} (h : D.Gl n p j x) (h' : D.Gl n p j (x - 1)) : D.Op n p j (p x) := by
  rcases h with ⟨h1, B, hB, i, i', h2, h3⟩ | ⟨h1, h2, h3⟩
  · rcases h' with ⟨-, B', hB', k, k', g2, g3⟩ | ⟨g1, -, -⟩
    swap
    · obtain ⟨i, hi, e⟩ := (hF.ins j h1).mid
      exact absurd ⟨j, h1, i, hi, e⟩ g1.2.1
    have hI := hF.ins j h1
    have hi := hI.ok.1 B hB i (h2.subset (by simp)); have hi' := hI.ok.1 B hB i' (h2.subset (by simp))
    have hk := hI.ok.1 B' hB' k (g2.subset (by simp)); have hk' := hI.ok.1 B' hB' k' (g2.subset (by simp))
    have hr := (hI.run B' hB' k k' g2)
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases g3 with ⟨g3, g4⟩ | ⟨g3, g4⟩
    · rcases hr.2 with ⟨-, h5⟩ | ⟨h5, -⟩
      · obtain rfl : k' = i := hI.inj _ hk' _ hi (by omega)
        obtain ⟨y, hy, hu⟩ := hI.inn.1 B' hB' B hB _ (infix_pair.1 g2) _ (infix_pair.1 h2) rfl
        refine .inl ⟨h1, y, hy, ?_⟩
        rw [← hI.up _ hu, h4]
      · rw [g3] at h5; simp at h5
    · rcases hr.2 with ⟨h5, -⟩ | ⟨-, h5⟩
      · rw [g3] at h5; simp at h5
      · obtain rfl : k = i := hI.inj _ hk _ hi (by omega)
        rw [g3] at h3; simp at h3
    · rcases hr.2 with ⟨-, h5⟩ | ⟨h5, -⟩
      · obtain rfl : k' = i' := hI.inj _ hk' _ hi' (by omega)
        have h6 := (hI.run B hB _ _ h2).1
        rw [hr.1, h3, g3] at h6; simp at h6
      · rw [g3] at h5; simp at h5
    · rcases hr.2 with ⟨h5, -⟩ | ⟨-, h5⟩
      · rw [g3] at h5; simp at h5
      · obtain rfl : k = i' := hI.inj _ hk _ hi' (by omega)
        obtain ⟨y, hy, hu⟩ := hI.inn.1 B hB B' hB' _ (infix_pair.1 h2) _ (infix_pair.1 g2) rfl
        refine .inl ⟨h1, y, hy, ?_⟩
        rw [← hI.up _ hu, h4]
  · rcases h' with ⟨g1, -⟩ | ⟨-, -, g3⟩
    · obtain ⟨i, hi, e⟩ := (hF.ins j g1).mid
      exact absurd ⟨j, g1, i, hi, e⟩ h1.2.1
    rcases h3 with h3 | ⟨h3, h4⟩
    · rcases g3 with g3 | ⟨g3, g4⟩
      · omega
      · subst h3; exact .inr ⟨h1, h2, .inr (.inr ⟨g3, .inr g3.1.2.2.2.2.2.2⟩)⟩
    · rcases h4 with h4 | h4
      · rcases g3 with g3 | ⟨-, g3⟩ <;> omega
      · subst h4; exact .inr ⟨h1, h2, .inr (.inr ⟨h3, .inl h3.1.2.2.2.2.2.1⟩)⟩
end Dat

/-! ### The stack -/

/-- `d` is the stack, cut nowhere. Its bottom letter is the last letter of the line. -/
structure Stk (n K : ℕ) (d : Line (Fin n) n K) (p : Equiv.Perm ℤ) : Prop where
  pos : 0 < n
  kept : ∀ a, a ∈ d.kept ↔ (d.pos a : ℕ) + 1 < n
  bot : ∀ a : Fin n, (d.pos a : ℕ) + 1 = n → (a : ℕ) + 1 = n
  above : ∀ a : Fin n, (d.pos a : ℕ) + 1 < n → p ((d.nx a : ℕ) : ℤ) = ((a : ℕ) : ℤ)

/-- integers as letters -/
def fz {n : ℕ} (hn : 0 < n) (x : ℤ) : Fin n := ⟨x.toNat % n, Nat.mod_lt _ hn⟩
theorem fz_val {n : ℕ} (hn : 0 < n) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < n) : ((fz hn x : ℕ) : ℤ) = x := by
  have : x.toNat % n = x.toNat := Nat.mod_eq_of_lt (by omega)
  simp only [fz, this]; omega
theorem fz_coe {n : ℕ} (hn : 0 < n) (a : Fin n) : fz hn ((a : ℕ) : ℤ) = a := Fin.ext (by
  have := fz_val hn (x := ((a : ℕ) : ℤ)) (by omega) (by have := a.2; omega)
  exact_mod_cast this)

namespace Stk
variable {n K : ℕ} {d : Line (Fin n) n K} {p : Equiv.Perm ℤ} (hd : Stk n K d p)
include hd

theorem mem_kept {a : Fin n} (h : (a : ℕ) + 1 < n) : a ∈ d.kept := by
  rw [hd.kept]
  by_contra h1
  have h2 := (d.pos a).2
  have := hd.bot a (by omega)
  omega
theorem nx {a w : Fin n} (h : (a : ℕ) + 1 < n) (h1 : p ((w : ℕ) : ℤ) = ((a : ℕ) : ℤ)) : d.nx a = w := by
  have h2 := hd.above a ((hd.kept a).1 (hd.mem_kept h))
  have h3 : ((d.nx a : ℕ) : ℤ) = ((w : ℕ) : ℤ) := p.injective (h2.trans h1.symm)
  exact Fin.ext (by exact_mod_cast h3)
theorem pos_nx {a w : Fin n} (h : (a : ℕ) + 1 < n) (h1 : p ((w : ℕ) : ℤ) = ((a : ℕ) : ℤ)) : (d.pos w : ℕ) = d.pos a + 1 := by
  rw [← hd.nx h h1]; exact d.pos_nx (hd.mem_kept h)
end Stk

namespace Dat
variable {D : Dat} {n K : ℕ} {d : Line (Fin n) n K} {p : Equiv.Perm ℤ}

open Classical in
variable (D n p) in
/-- the operation of a letter -/
noncomputable def own (x : ℤ) : ℤ := if h : ∃ j, D.Op n p j x then h.choose else x
theorem own_op (hF : D.Fine n p) {j x : ℤ} (h : D.Op n p j x) : D.own n p x = j := by
  have h1 : ∃ j, D.Op n p j x := ⟨j, h⟩
  rw [own, dite_eq_left h1]
  exact Op.uniq hF h1.choose_spec h

/-- **The layout.** -/
noncomputable def lay (hF : D.Fine n p) (hd : Stk n K d p) : Lay d n where
  gl := {x | ∃ j, D.Gl n p j ((x : ℕ) : ℤ)}
  own x := fz hd.pos (D.own n p ((x : ℕ) : ℤ))
  own_eq := by
    rintro x ⟨j, hj⟩ y hy
    obtain ⟨h1, h2⟩ := Gl.op hF hj
    have e : ((y : ℕ) : ℤ) = (x : ℕ) + 1 := by exact_mod_cast hy
    rw [e, own_op hF h1, own_op hF h2]
  kept := by
    have key : ∀ (x : Fin n) j, D.Op n p j ((x : ℕ) : ℤ) → x ∈ d.kept := fun x j h => by
      have := Op.range hF h; exact hd.mem_kept (by omega)
    rintro x (⟨j, hj⟩ | ⟨x', ⟨j, hj⟩, hx⟩)
    · exact key x j (Gl.op hF hj).1
    · refine key x j ?_
      have e : ((x : ℕ) : ℤ) = (x' : ℕ) + 1 := by exact_mod_cast hx
      rw [e]; exact (Gl.op hF hj).2
  above := by
    rintro w ⟨j, hj⟩ ⟨x, ⟨j', hj'⟩, hx⟩
    have e : ((w : ℕ) : ℤ) - 1 = (x : ℕ) := by omega
    rw [← e] at hj'
    obtain rfl : j' = j := Op.uniq hF (by have := (Gl.op hF hj').2; rwa [sub_add_cancel] at this) (Gl.op hF hj).1
    have h1 := Gl.above hF hj hj'
    have h2 := Op.range hF h1
    have h3 := fz_val hd.pos h2.2.1 (by omega : p ((w : ℕ) : ℤ) < n)
    refine ⟨fz hd.pos (p ((w : ℕ) : ℤ)), ?_, hd.nx (by omega) h3.symm, ?_⟩
    · rcases Op.gl hF h1 with h4 | h4
      · exact .inl ⟨j', by rw [h3]; exact h4⟩
      · refine .inr ⟨fz hd.pos (p ((w : ℕ) : ℤ) - 1), ⟨j', ?_⟩, ?_⟩
        · have h5 := Op.range hF (Gl.op hF h4).1
          rw [fz_val hd.pos h5.2.1 (by omega)]; exact h4
        · have h5 := Op.range hF (Gl.op hF h4).1
          have h6 := fz_val hd.pos h5.2.1 (by omega : p ((w : ℕ) : ℤ) - 1 < n)
          omega
    · rw [h3, own_op hF h1, own_op hF (Gl.op hF hj).1]

section
variable (hF : D.Fine n p) (hd : Stk n K d p)

theorem lay_Bl {x : Fin n} : (D.lay hF hd).Bl x ↔ ∃ j, D.Op n p j ((x : ℕ) : ℤ) := by
  constructor
  · rintro (⟨j, hj⟩ | ⟨x', ⟨j, hj⟩, hx⟩)
    · exact ⟨j, (Gl.op hF hj).1⟩
    · have e : ((x : ℕ) : ℤ) = (x' : ℕ) + 1 := by exact_mod_cast hx
      exact ⟨j, by rw [e]; exact (Gl.op hF hj).2⟩
  · rintro ⟨j, h1⟩
    rcases Op.gl hF h1 with h4 | h4
    · exact .inl ⟨j, h4⟩
    · have h5 := Op.range hF (Gl.op hF h4).1
      have h6 := fz_val hd.pos h5.2.1 (by omega : ((x : ℕ) : ℤ) - 1 < n)
      exact .inr ⟨fz hd.pos (((x : ℕ) : ℤ) - 1), ⟨j, by rw [h6]; exact h4⟩, by omega⟩
theorem lay_own {x : Fin n} {j : ℤ} (h : D.Op n p j ((x : ℕ) : ℤ)) : (D.lay hF hd).own x = fz hd.pos j := by
  show fz hd.pos (D.own n p _) = _; rw [own_op hF h]
theorem fz_inj {x y : ℤ} (h0 : 0 ≤ x ∧ x < n) (h1 : 0 ≤ y ∧ y < n) (h : fz hd.pos x = fz hd.pos y) : x = y := by
  rw [← fz_val hd.pos h0.1 h0.2, ← fz_val hd.pos h1.1 h1.2, h]
theorem lay_mem {x : Fin n} {j : ℤ} (hj : 0 ≤ j ∧ j < n) (h : (D.lay hF hd).Bl x) (h1 : (D.lay hF hd).own x = fz hd.pos j) :
    D.Op n p j ((x : ℕ) : ℤ) := by
  obtain ⟨j', h2⟩ := (lay_Bl hF hd).1 h
  rw [lay_own hF hd h2] at h1
  have h3 := Op.range hF h2
  rwa [← fz_inj hd (by omega) hj h1]
theorem gl_op {x : Fin n} {j : ℤ} (hj : 0 ≤ j ∧ j < n) (h : x ∈ (D.lay hF hd).gl) (h1 : (D.lay hF hd).own x = fz hd.pos j) :
    D.Gl n p j ((x : ℕ) : ℤ) := by
  obtain ⟨j', h2⟩ := h
  rwa [Op.uniq hF (lay_mem hF hd hj (.inl ⟨j', h2⟩) h1) (Gl.op hF h2).1]

/-- the operation of a centre is its shape -/
theorem inst_cen {m : ℤ} (hm : m ∈ D.Cen) : (D.lay hF hd).Inst (fz hd.pos m) (D.S m) (fun i => fz hd.pos (D.g m i)) (D.dir m) := by
  have hI := hF.ins m hm
  have hO : ∀ i < (D.S m).k, D.Op n p m (D.g m i) := fun i hi => .inl ⟨hm, i, hi, rfl⟩
  have hv : ∀ i < (D.S m).k, ((fz hd.pos (D.g m i) : ℕ) : ℤ) = D.g m i := fun i hi => by
    have := Op.range hF (hO i hi); exact fz_val hd.pos (by omega) (by omega)
  have hm0 : 0 ≤ m ∧ m < n := by
    obtain ⟨i, hi, -⟩ := hI.mid; have := Op.range hF (hO i hi); omega
  have hnP : ¬ D.PP n m := fun h => by
    obtain ⟨i, hi, e⟩ := hI.mid; exact h.2.1 ⟨m, hm, i, hi, e⟩
  have hk : ∀ B ∈ (D.S m).blk, ∀ i i', [i, i'] <:+: B → i < (D.S m).k ∧ i' < (D.S m).k := fun B hB i i' h =>
    ⟨hI.ok.1 B hB i (h.subset (by simp)), hI.ok.1 B hB i' (h.subset (by simp))⟩
  refine ⟨fun i hi i' hi' h => hI.inj i hi i' hi' (by rw [← hv i hi, ← hv i' hi', h]), fun i hi => ?_, fun x h1 h2 => ?_, fun q hq => ?_, fun B hB i i' h => ?_,
    fun x hx h1 => ?_⟩
  · have h1 := hO i hi
    rw [← hv i hi] at h1
    exact ⟨(lay_Bl hF hd).2 ⟨m, h1⟩, lay_own hF hd h1⟩
  · rcases lay_mem hF hd hm0 h1 h2 with ⟨-, i, hi, h3⟩ | ⟨h3, -⟩
    · exact ⟨i, hi, by simp only [h3, fz_coe]⟩
    · exact absurd h3 hnP
  · obtain ⟨h1, h2⟩ := hI.inn.2.2.2 q hq
    have h3 := Op.range hF (hO _ h2); have h4 := hv _ h2
    exact hd.nx (by omega) (by rw [hv _ h1, hv _ h2]; exact hI.up q hq)
  · obtain ⟨h1, h2⟩ := hk B hB i i' h
    have h3 := hv i h1; have h4 := hv i' h2
    obtain ⟨h5, h6⟩ := hI.run B hB i i' h
    refine ⟨h5, h6.imp (fun h6 => ⟨h6.1, ⟨m, ?_⟩, by omega⟩) fun h6 => ⟨h6.1, ⟨m, ?_⟩, by omega⟩⟩
    · rw [h3]; exact .inl ⟨hm, B, hB, i, i', h, .inl ⟨h6.1, rfl⟩⟩
    · rw [h4]; exact .inl ⟨hm, B, hB, i, i', h, .inr ⟨h6.1, rfl⟩⟩
  · rcases gl_op hF hd hm0 hx h1 with ⟨-, B, hB, i, i', h2, h3⟩ | ⟨h3, -⟩
    · refine ⟨B, hB, i, i', h2, h3.imp (fun h3 => ⟨h3.1, ?_⟩) fun h3 => ⟨h3.1, ?_⟩⟩ <;> simp only [h3.2, fz_coe]
    · exact absurd h3 hnP

include hF in
theorem PP.not_cen {e : ℤ} (h : D.PP n e) : e ∉ D.Cen := fun he => by
  obtain ⟨i, hi, e'⟩ := (hF.ins e he).mid; exact h.2.1 ⟨e, he, i, hi, e'⟩

/-- the operation of a pair -/
theorem inst_pair {e : ℤ} (he : D.PP n e) (h1 : ¬ D.DE n p e) (h2 : ¬ D.XE n p e) :
    (D.lay hF hd).Inst (fz hd.pos e) Shape.pair (fun i => fz hd.pos (e + i)) (fun _ => true) := by
  have hr := he.1.1; have hr' := he.1.2.1
  have hv : ∀ i < 2, ((fz hd.pos (e + (i : ℕ)) : ℕ) : ℤ) = e + (i : ℕ) := fun i hi => fz_val hd.pos (by omega) (by omega)
  have hO : ∀ i < 2, D.Op n p e (e + (i : ℕ)) := fun i hi => .inr ⟨he, h1, by interval_cases i <;> simp⟩
  have hnC := PP.not_cen hF he
  have e0 : 0 ≤ e ∧ e < n := by omega
  have g0 : D.Gl n p e e := .inr ⟨he, h1, .inl rfl⟩
  refine ⟨fun i hi i' hi' h => ?_, fun i hi => ?_, fun x h3 h4 => ?_, fun q hq => by simp [Shape.pair] at hq, fun B hB i i' h => ?_,
    fun x hx h3 => ?_⟩
  · have a1 := hv i hi; have a2 := hv i' hi'; rw [h] at a1; omega
  · have h3 := hO i hi
    rw [← hv i hi] at h3
    exact ⟨(lay_Bl hF hd).2 ⟨e, h3⟩, lay_own hF hd h3⟩
  · rcases lay_mem hF hd e0 h3 h4 with ⟨h5, -⟩ | ⟨-, -, h5 | h5 | ⟨h5, -⟩⟩
    · exact absurd h5 hnC
    · exact ⟨0, by simp [Shape.pair], by simp only [Nat.cast_zero, add_zero, ← h5, fz_coe]⟩
    · exact ⟨1, by simp [Shape.pair], by simp only [Nat.cast_one, ← h5, fz_coe]⟩
    · exact absurd h5 h2
  · simp only [Shape.pair, List.mem_singleton] at hB
    subst hB
    rw [infix_pair] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have a1 := hv 0 (by omega); have a2 := hv 1 (by omega)
    refine ⟨rfl, .inl ⟨rfl, ⟨e, by rw [a1]; simpa using g0⟩, by omega⟩⟩
  · rcases gl_op hF hd e0 hx h3 with ⟨h5, -⟩ | ⟨-, -, h5 | ⟨h5, -⟩⟩
    · exact absurd h5 hnC
    · refine ⟨[0, 1], by simp [Shape.pair], 0, 1, List.infix_rfl, .inl ⟨rfl, by simp only [Nat.cast_zero, add_zero, ← h5, fz_coe]⟩⟩
    · exact absurd h5 h2

/-- the operation of a pair with two more letters -/
theorem inst_cpair {e : ℤ} (h2 : D.XE n p e) :
    (D.lay hF hd).Inst (fz hd.pos e) Shape.cpair (fun i => fz hd.pos (e - 1 + i)) (fun _ => true) := by
  have he := h2.1.1; have h1 := h2.2
  have hr := h2.1.2.1; have hr' := h2.1.2.2.1
  have hv : ∀ i < 4, ((fz hd.pos (e - 1 + (i : ℕ)) : ℕ) : ℤ) = e - 1 + (i : ℕ) := fun i hi => fz_val hd.pos (by omega) (by omega)
  have hO : ∀ i < 4, D.Op n p e (e - 1 + (i : ℕ)) := fun i hi => .inr ⟨he, h1, by
    interval_cases i
    · exact .inr (.inr ⟨h2, .inl (by simp)⟩)
    · exact .inl (by simp)
    · exact .inr (.inl (by push_cast; omega))
    · exact .inr (.inr ⟨h2, .inr (by push_cast; omega)⟩)⟩
  have hnC := PP.not_cen hF he
  have e0 : 0 ≤ e ∧ e < n := by omega
  have g0 : ∀ i < 3, D.Gl n p e (e - 1 + (i : ℕ)) := fun i hi => .inr ⟨he, h1, by
    interval_cases i
    · exact .inr ⟨h2, .inl (by simp)⟩
    · exact .inl (by simp)
    · exact .inr ⟨h2, .inr (by push_cast; omega)⟩⟩
  refine ⟨fun i hi i' hi' h => ?_, fun i hi => ?_, fun x h3 h4 => ?_, fun q hq => ?_, fun B hB i i' h => ?_, fun x hx h3 => ?_⟩
  · have a1 := hv i hi; have a2 := hv i' hi'; rw [h] at a1; omega
  · have h3 := hO i hi
    rw [← hv i hi] at h3
    exact ⟨(lay_Bl hF hd).2 ⟨e, h3⟩, lay_own hF hd h3⟩
  · have key : ∀ i < 4, ((x : ℕ) : ℤ) = e - 1 + (i : ℕ) → ∃ i < Shape.cpair.k, fz hd.pos (e - 1 + (i : ℕ)) = x := fun i hi h5 =>
      ⟨i, hi, by rw [← h5, fz_coe]⟩
    rcases lay_mem hF hd e0 h3 h4 with ⟨h5, -⟩ | ⟨-, -, h5 | h5 | ⟨-, h5 | h5⟩⟩
    · exact absurd h5 hnC
    · exact key 1 (by omega) (by push_cast; omega)
    · exact key 2 (by omega) (by push_cast; omega)
    · exact key 0 (by omega) (by push_cast; omega)
    · exact key 3 (by omega) (by push_cast; omega)
  · simp only [Shape.cpair, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨-, -, -, -, -, h6, h7⟩ := h2.1
    have a0 := hv 0 (by omega); have a1 := hv 1 (by omega); have a2 := hv 2 (by omega); have a3 := hv 3 (by omega)
    rcases hq with rfl | rfl
    · show d.nx (fz hd.pos (e - 1 + ((3 : ℕ) : ℤ))) = fz hd.pos (e - 1 + ((1 : ℕ) : ℤ))
      refine hd.nx (by omega) ?_
      rw [a1, a3]; push_cast; rw [show e - 1 + 1 = e by ring, h7]; ring
    · show d.nx (fz hd.pos (e - 1 + ((0 : ℕ) : ℤ))) = fz hd.pos (e - 1 + ((2 : ℕ) : ℤ))
      refine hd.nx (by omega) ?_
      rw [a2, a0]; push_cast; rw [show e - 1 + 2 = e + 1 by ring, h6]; ring
  · simp only [Shape.cpair, List.mem_singleton] at hB
    subst hB
    rw [infix_pair] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    have h3 : i < 3 ∧ i' = i + 1 := by omega
    obtain ⟨h3, rfl⟩ := h3
    have a1 := hv i (by omega); have a2 := hv (i + 1) (by omega)
    exact ⟨rfl, .inl ⟨rfl, ⟨e, by rw [a1]; exact g0 i h3⟩, by omega⟩⟩
  · have key : ∀ i < 3, ((x : ℕ) : ℤ) = e - 1 + (i : ℕ) → ∃ B ∈ Shape.cpair.blk, ∃ i i', [i, i'] <:+: B ∧
        (((fun _ => true) i = true ∧ fz hd.pos (e - 1 + (i : ℕ)) = x) ∨ ((fun _ : ℕ => true) i = false ∧ fz hd.pos (e - 1 + (i' : ℕ)) = x)) := fun i hi h5 =>
      ⟨[0, 1, 2, 3], by simp [Shape.cpair], i, i + 1, by rw [infix_pair]; interval_cases i <;> simp, .inl ⟨rfl, by rw [← h5, fz_coe]⟩⟩
    rcases gl_op hF hd e0 hx h3 with ⟨h5, -⟩ | ⟨-, -, h5 | ⟨-, h5 | h5⟩⟩
    · exact absurd h5 hnC
    · exact key 1 (by omega) (by push_cast; omega)
    · exact key 0 (by omega) (by push_cast; omega)
    · exact key 2 (by omega) (by push_cast; omega)
end

/-! ### Every operation can be carried out -/

theorem _root_.Pancake.Three.Ball.near {m x y : ℤ} {k : ℕ} (h : Ball p k m x) (h1 : x - 3 ≤ y) (h2 : y ≤ x + 3) : Ball p (k + 3) m y := by
  have h3 : y = x ∨ y = x + 1 ∨ y = x + 1 + 1 ∨ y = x + 1 + 1 + 1 ∨ y = x - 1 ∨ y = x - 1 - 1 ∨ y = x - 1 - 1 - 1 := by omega
  rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.mono (by omega)
  · exact h.add1.mono (by omega)
  · exact h.add1.add1.mono (by omega)
  · exact h.add1.add1.add1
  · exact h.sub1.mono (by omega)
  · exact h.sub1.sub1.mono (by omega)
  · exact h.sub1.sub1.sub1

open Classical in
variable (D n p) in
/-- the group of an operation: all blocks that meet the ball of radius 16 around a centre go with this centre -/
noncomputable def grp (j : ℤ) : ℤ := if h : ∃ m ∈ D.Cen, ∃ x, Ball p 16 m x ∧ D.Op n p j x then h.choose else j

section
variable (hF : D.Fine n p)
include hF

theorem cen_op {m x : ℤ} (hm : m ∈ D.Cen) (h : D.Op n p m x) : ∃ i < (D.S m).k, D.g m i = x := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd hm (PP.not_cen hF h)
theorem cen_ball {m x : ℤ} (hm : m ∈ D.Cen) (h : D.Op n p m x) : Ball p 12 m x := by
  obtain ⟨i, hi, rfl⟩ := cen_op hF hm h; exact (hF.ins m hm).ball i hi

omit hF in
theorem op_near {j x y : ℤ} (hj : j ∉ D.Cen) (h : D.Op n p j x) (h' : D.Op n p j y) : x - 3 ≤ y ∧ y ≤ x + 3 := by
  have key : ∀ x, D.Op n p j x → j - 1 ≤ x ∧ x ≤ j + 2 := by
    rintro x (⟨h2, -⟩ | ⟨-, -, h2⟩)
    · exact absurd h2 hj
    · omega
  have a1 := key x h; have a2 := key y h'
  omega

theorem grp_eq {m j x : ℤ} (hm : m ∈ D.Cen) (hs : (D.S m).stuck ≠ []) (hx : Ball p 16 m x) (h : D.Op n p j x) : D.grp n p j = m := by
  have h1 : ∃ m ∈ D.Cen, ∃ x, Ball p 16 m x ∧ D.Op n p j x := ⟨m, hm, x, hx, h⟩
  rw [grp, dite_eq_left h1]
  obtain ⟨hm', x', hx', h'⟩ := h1.choose_spec
  refine (?_ : m = h1.choose).symm
  by_cases hj : j ∈ D.Cen
  · obtain rfl := hF.apart m hm hs j hj x (hx.mono (by omega)) ((cen_ball hF hj h).mono (by omega))
    exact hF.apart m hm hs _ hm' x' ((cen_ball hF hj h').mono (by omega)) (hx'.mono (by omega))
  · have := op_near hj h h'
    exact hF.apart m hm hs _ hm' x' ((hx.near (by omega) (by omega)).mono (by omega)) (hx'.mono (by omega))

/-- a base pair that meets a shape lies in it -/
theorem BE.rl {e : ℤ} (h : D.BE n e) : D.RL e ↔ D.RL (e + 1) := by
  constructor
  · rintro ⟨m, hm, i, hi, rfl⟩
    obtain ⟨i', hi', h1⟩ := (hF.ins m hm).one i hi h.2.2.1
    exact ⟨m, hm, i', hi', h1⟩
  · rintro ⟨m, hm, i, hi, h1⟩
    obtain ⟨i', hi', h2⟩ := (hF.ins m hm).two i hi (by rw [h1]; exact h.2.2.2)
    exact ⟨m, hm, i', hi', by omega⟩

theorem cen_right {m : ℤ} (hm : m ∈ D.Cen) : D.RL (m + 1) := by
  obtain ⟨i, hi, hr⟩ := (hF.ins m hm).right; exact ⟨m, hm, i, hi, hr⟩

theorem no_DE {m e : ℤ} (hm : m ∈ D.Cen) (he : Ball p 17 m e) : ¬ D.DE n p e := by
  rintro ⟨⟨⟨hb, -⟩, -, -, h1, -⟩, h2, -⟩
  have r1 : Ball p 18 m (e - 1) := he.sub1
  have r2 : Ball p 19 m (e - 2) := by have := r1.sub1; rwa [sub_sub] at this
  have i1 := hF.inside m hm _ (r1.mono (by omega)); have i2 := hF.inside m hm _ (r2.mono (by omega))
  rcases rr_cases D.ψ (e - 1) with h3 | h3 | h3
  · have h4 := hF.reg0 m hm _ (r1.mono (by omega)) h3
    rw [show e - 1 - 1 = e - 2 by ring] at h4
    rcases hF.reg2 m hm _ (r2.mono (by omega)) h4 with h5 | h5
    · refine h2.2.2 ⟨by omega, by omega, h5, by rw [sub_add_cancel]; exact h4⟩
    · exact h2.1 (by have := cen_right hF h5; rwa [sub_add_cancel] at this)
  · have h4 := hF.reg1 m hm _ (r1.mono (by omega)) h3
    rw [sub_add_cancel, hb.2.2.1] at h4; omega
  · rcases hF.reg2 m hm _ (r1.mono (by omega)) h3 with h5 | h5
    · exact h1.2.2 ⟨by omega, by omega, h5, by rw [sub_add_cancel]; exact h3⟩
    · exact h1.1 (by have := cen_right hF h5; rwa [sub_add_cancel] at this)

/-- near a centre every letter that is not a single lies in a block -/
theorem near_block {m z : ℤ} (hm : m ∈ D.Cen) (hz : Ball p 16 m z) (h : ¬ Sgl D.ψ (D.S m) (D.g m) z) :
    ∃ j, D.Op n p j z ∧ (j ∈ D.Cen → (D.S m).stuck ≠ [] → j = m) := by
  by_cases hs : D.RL z
  · obtain ⟨m', hm', i, hi, rfl⟩ := hs
    exact ⟨m', .inl ⟨hm', i, hi, rfl⟩, fun _ h1 => (hF.apart m hm h1 m' hm' _ (hz.mono (by omega)) (((hF.ins m' hm').ball i hi).mono (by omega))).symm⟩
  have hs' : ∀ i < (D.S m).k, D.g m i ≠ z := fun i hi e => hs ⟨m, hm, i, hi, e⟩
  have hin := hF.inside m hm z (hz.mono (by omega))
  rcases rr_cases D.ψ z with h1 | h1 | h1
  · exact absurd ⟨h1, hs'⟩ h
  · have hB : D.BE n z := ⟨by omega, by omega, h1, hF.reg1 m hm z (hz.mono (by omega)) h1⟩
    have hP : D.PP n z := ⟨hB, hs, fun h2 => hs ((BE.rl hF hB).2 h2)⟩
    exact ⟨z, .inr ⟨hP, no_DE hF hm (hz.mono (by omega)), .inl rfl⟩, fun h2 => absurd h2 (PP.not_cen hF hP)⟩
  · rcases hF.reg2 m hm z (hz.mono (by omega)) h1 with h2 | h2
    · have hB : D.BE n (z - 1) := ⟨by omega, by omega, h2, by rw [sub_add_cancel]; exact h1⟩
      have hP : D.PP n (z - 1) := ⟨hB, fun h3 => hs (by have := (BE.rl hF hB).1 h3; rwa [sub_add_cancel] at this), by rwa [sub_add_cancel]⟩
      exact ⟨z - 1, .inr ⟨hP, no_DE hF hm hz.sub1, .inr (.inl (by omega))⟩, fun h2 => absurd h2 (PP.not_cen hF hP)⟩
    · exact absurd (cen_right hF h2) (by rwa [sub_add_cancel])
end

open Classical in
/-- **Every group can be carried out in every state of the others.** -/
theorem poss (hF : D.Fine n p) (hd : Stk n K d p) (h2 : Shape.pair.Good) (h4 : Shape.cpair.Good) :
    ((D.lay hF hd).coarse fun i => fz hd.pos (D.grp n p ((i : ℕ) : ℤ))).Poss := by
  refine Lay.coarse_poss _ (fun i => if ((i : ℕ) : ℤ) ∈ D.Cen then 1 else 0) ?_
  rintro i ⟨a, ha, rfl⟩ P σ hσ hiP hpre
  obtain ⟨j, hj⟩ := (lay_Bl hF hd).1 ha
  have hjr := (Op.range hF hj).1
  have hjv := fz_val hd.pos hjr.1 (by omega)
  rw [lay_own hF hd hj] at hiP hpre ⊢
  by_cases hjC : j ∈ D.Cen
  swap
  · rcases hj with ⟨h1, -⟩ | ⟨h1, h3, -⟩
    · exact absurd h1 hjC
    by_cases hX : D.XE n p j
    · exact (inst_cpair hF hd hX).poss (by unfold Shape.Ok; decide) h4 hσ hiP fun pat hp => by simp [Shape.cpair] at hp
    · exact (inst_pair hF hd h1 h3 hX).poss (by unfold Shape.Ok; decide) h2 hσ hiP fun pat hp => by simp [Shape.pair] at hp
  have hI := hF.ins j hjC
  refine (inst_cen hF hd hjC).poss hI.ok hI.good hσ hiP fun pat hp => ?_
  have hne : (D.S j).stuck ≠ [] := List.ne_nil_of_mem hp
  obtain ⟨x, y, h5, hx, hy, hex⟩ := hI.excl pat hp
  refine ⟨x, y, h5, hy, fun hst => ?_⟩
  set X := D.g j x
  set Y := D.g j y
  have bX : Ball p 12 j X := hI.ball x hx
  have bY : Ball p 12 j Y := hI.ball y hy
  have v : ∀ z, Ball p 16 j z → ((fz hd.pos z : ℕ) : ℤ) = z ∧ (fz hd.pos z : ℕ) + 1 < n := fun z hz => by
    have h6 := hF.inside j hjC z (hz.mono (by omega))
    have h7 := fz_val hd.pos (by omega : 0 ≤ z) (by omega)
    exact ⟨h7, by omega⟩
  have inj : ∀ z z', Ball p 16 j z → Ball p 16 j z' → fz hd.pos z = fz hd.pos z' → z = z' := fun z z' hz hz' h => by
    rw [← (v z hz).1, ← (v z' hz').1, h]
  -- letters near the centre that are no singles lie in blocks that are made, or in the shape
  have hA : ∀ z, Ball p 16 j z → ¬ Sgl D.ψ (D.S j) (D.g j) z → fz hd.pos z ∈ (D.lay hF hd).R (insert (fz hd.pos j) P) := by
    intro z hz h
    obtain ⟨k, hk, hk''⟩ := near_block hF hjC hz h
    have hk2 := hk
    rw [← (v z hz).1] at hk2
    refine .inr ⟨(lay_Bl hF hd).2 ⟨k, hk2⟩, ?_⟩
    rw [lay_own hF hd hk2]
    by_cases hk' : k ∈ D.Cen
    · rw [hk'' hk' hne]; exact .inl rfl
    · have hkr := (Op.range hF hk).1
      have hkv := fz_val hd.pos hkr.1 (by omega)
      refine .inr (hpre _ ⟨fz hd.pos z, (lay_Bl hF hd).2 ⟨k, hk2⟩, lay_own hF hd hk2⟩ ?_ ?_)
      · show fz hd.pos (D.grp n p _) = fz hd.pos (D.grp n p _)
        obtain ⟨i₀, hi₀, e₀⟩ := hI.mid
        rw [hkv, hjv, grp_eq hF hjC hne hz hk, grp_eq hF hjC hne ((Ball.zero j).mono (by omega)) (.inl ⟨hjC, i₀, hi₀, e₀⟩)]
      · simp only [hkv, hjv, hk', hjC, ite_true, ite_false]; omega
  have hs : ∀ z, Sgl D.ψ (D.S j) (D.g j) z → X ≠ z ∧ Y ≠ z := fun z hz => ⟨hz.2 x hx, hz.2 y hy⟩
  have hself : ∀ z, Ball p 16 j z → ¬ Sgl D.ψ (D.S j) (D.g j) z → d.Stop ((D.lay hF hd).R (insert (fz hd.pos j) P)) (fz hd.pos z) (fz hd.pos Y) → z = Y :=
    fun z hz h h6 => inj z Y hz (bY.mono (by omega)) ((Line.Stop.self (hA z hz h)).unique h6)
  have hnx : ∀ a w, Ball p 16 j a → Ball p 16 j w → p w = a → d.nx (fz hd.pos a) = fz hd.pos w := fun a w ha hw h =>
    hd.nx (v a ha).2 (by rw [(v a ha).1, (v w hw).1, h])
  have hpos : ∀ a w, Ball p 16 j a → Ball p 16 j w → p w = a → (d.pos (fz hd.pos w) : ℕ) = d.pos (fz hd.pos a) + 1 := fun a w ha hw h =>
    hd.pos_nx (v a ha).2 (by rw [(v a ha).1, (v w hw).1, h])
  have bX' := bX.mono (by omega : 12 ≤ 16); have bY' := bY.mono (by omega : 12 ≤ 16)
  rcases hex with ⟨e, ⟨h6, h7⟩, h8⟩ | ⟨e, ⟨h6, h7⟩, h8⟩
  · rcases h7 with h7 | ⟨u, hu, h7, h9⟩
    · have be : Ball p 13 j e := bX.step (.inr (.inr (.inr h7)))
      rw [hnx X e bX' (be.mono (by omega)) h7] at hst
      exact h8 (hself e (be.mono (by omega)) h6 hst)
    · have bu : Ball p 13 j u := bX.step (.inr (.inr (.inr h7)))
      have be : Ball p 14 j e := bu.step (.inr (.inr (.inr h9)))
      rw [hnx X u bX' (bu.mono (by omega)) h7] at hst
      by_cases h10 : fz hd.pos u ∈ (D.lay hF hd).R (insert (fz hd.pos j) P)
      · exact (hs u hu).2 (inj u Y (bu.mono (by omega)) bY' ((Line.Stop.self h10).unique hst)).symm
      · have h11 := hst.nx h10 (hd.mem_kept (v u (bu.mono (by omega))).2)
        rw [hnx u e (bu.mono (by omega)) (be.mono (by omega)) h9] at h11
        exact h8 (hself e (be.mono (by omega)) h6 h11)
  · obtain ⟨-, h10, h11⟩ := hst
    have h12 := d.pos_nx (hd.mem_kept (v X bX').2)
    have same : ∀ z, Ball p 16 j z → (d.pos (fz hd.pos X) : ℕ) = d.pos (fz hd.pos z) → X = z := fun z hz h => inj X z bX' hz (d.pos_inj h)
    rcases h7 with rfl | ⟨hu, rfl⟩
    · have be : Ball p 13 j (p Y) := bY.step (.inr (.inr (.inl rfl)))
      have h13 := hpos _ Y (be.mono (by omega)) bY' rfl
      have h14 : (d.pos (fz hd.pos X) : ℕ) ≠ d.pos (fz hd.pos (p Y)) := fun h => h8 (same _ (be.mono (by omega)) h).symm
      exact h11 _ (by omega) (by omega) (hA _ (be.mono (by omega)) h6)
    · have bu : Ball p 13 j (p Y) := bY.step (.inr (.inr (.inl rfl)))
      have be : Ball p 14 j (p (p Y)) := bu.step (.inr (.inr (.inl rfl)))
      have h13 := hpos _ Y (bu.mono (by omega)) bY' rfl
      have h15 := hpos _ (p Y) (be.mono (by omega)) (bu.mono (by omega)) rfl
      have h14 : (d.pos (fz hd.pos X) : ℕ) ≠ d.pos (fz hd.pos (p (p Y))) := fun h => h8 (same _ (be.mono (by omega)) h).symm
      have h16 : (d.pos (fz hd.pos X) : ℕ) ≠ d.pos (fz hd.pos (p Y)) := fun h => (hs _ hu).1 (same _ (bu.mono (by omega)) h)
      exact h11 _ (by omega) (by omega) (hA _ (be.mono (by omega)) h6)
end Dat
end Pancake.Three
