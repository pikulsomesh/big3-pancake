import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Groups of three: the rules, and what has to be counted

Interface between two parts of the proof of a bound below `4n/3` (words: SHORT.md). Letters are integers, the stack has the
letters `0 ≤ x < n`, and `p x` is the letter directly above `x` (the top letter is sent to the bottom letter). The line
is cut into intervals of length `H`, and interval `j` has the phase `φ j`.

`Rules` lists when a group at `m`, a double group, or a direct place can be made. It follows from the finite lists in
`ShapeList.lean` and the theory of plans. `ManyPlaces` is the counting part (sections 3 to 6 of SHORT.md): it only uses `Rules`.
Both are statements here, not theorems.
-/

namespace Pancake.Three

/-- one step: to a neighbour in the target or in the stack -/
def Step (p : Equiv.Perm ℤ) (x y : ℤ) : Prop := y = x + 1 ∨ y = x - 1 ∨ y = p x ∨ p y = x

/-- `y` is reached from `x` by at most `k` steps -/
def Ball (p : Equiv.Perm ℤ) : ℕ → ℤ → ℤ → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, Ball p k x z ∧ (z = y ∨ Step p z y)

/-- no letter within `W` steps of `m` lies near a border, at the end of the stack, or directly above a neighbour -/
def Clean (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (W : ℕ) (m : ℤ) : Prop :=
  ∀ x, Ball p W m x → 9 ≤ x ∧ x + 9 < n ∧ (x - 9) / H = (x + 9) / H ∧ x ≠ top ∧ p x ≠ top ∧ p x ≠ x + 1 ∧ p x ≠ x - 1

/-- the kept singles in the picture of a group at `m` -/
def Kp (H : ℤ) (φ : ℤ → ZMod 3) (m x : ℤ) : Prop :=
  (x / H = m / H ∧ ((x < m ∧ (x : ZMod 3) = m + 1) ∨ (m < x ∧ (x : ZMod 3) = m + 2))) ∨
    (x / H ≠ m / H ∧ (x : ZMod 3) = φ (x / H))

/-- kept, and not released by the shape -/
def Rl (κ : ℤ → Prop) (l : List ℤ) (x : ℤ) : Prop := κ x ∧ x ∉ l

/-- going down from `X`, past at most one kept single, the first letter that is not kept is `e` -/
def Dn (p : Equiv.Perm ℤ) (κ : ℤ → Prop) (X e : ℤ) : Prop :=
  ¬ κ e ∧ (p e = X ∨ ∃ u, κ u ∧ p u = X ∧ p e = u)
/-- going up from `Y`, past at most one kept single, the first letter that is not kept is `e` -/
def Up (p : Equiv.Perm ℤ) (κ : ℤ → Prop) (Y e : ℤ) : Prop :=
  ¬ κ e ∧ (e = p Y ∨ κ (p Y) ∧ e = p (p Y))
/-- the relation `X > Y` is excluded -/
def Ex (p : Equiv.Perm ℤ) (κ : ℤ → Prop) (X Y : ℤ) : Prop :=
  (∃ e, Dn p κ X e ∧ e ≠ Y) ∨ ∃ e, Up p κ Y e ∧ e ≠ X

/-- both neighbours of `m` lie crosswise below the letters two places away -/
def Cr (p : Equiv.Perm ℤ) (m : ℤ) : Prop := p (m + 1) = m - 2 ∧ p (m - 1) = m + 2

/-- the kept single `q` may be released in direction `d`: towards `m` if it is near, both ways if it is far -/
def Dir (H m q d : ℤ) : Prop := (d = 1 ∨ d = -1) ∧ (q / H = m / H → (q < m ∧ d = 1) ∨ (m < q ∧ d = -1))

/-- **The rules.** `Gd φ m`: the group at `m` can be made at the phases `φ`. `Gd₂ x x'`: the double group at `x < x'` can be made
(for all phases). `Dp m`: there is a direct place at `m`, in base phase `m`. In all rules `e` is `1` or `-1`, and `y = m - e`,
`z = m + e`, so each rule contains its mirror image. -/
structure Rules (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (Dp : ℤ → Prop) : Prop where
  /-- S0 -/
  s0 : ∀ φ m, Clean n H p top 50 m → ¬ Cr p m → ¬ Kp H φ m (p m) → Gd φ m
  /-- S1, `s` new or `s = m` -/
  s1 : ∀ φ m q d, Clean n H p top 50 m → ¬ Cr p m → p m = q → Kp H φ m q → q ≠ m - 2 → q ≠ m + 2 → Dir H m q d →
    ¬ Kp H φ m (p (q + d)) → p (q + d) ≠ m - 1 → p (q + d) ≠ m + 1 → Gd φ m
  /-- S1, `s = y`, first set of excluded relations -/
  s1y : ∀ φ m q d e, Clean n H p top 50 m → ¬ Cr p m → p m = q → Kp H φ m q → q ≠ m - 2 → q ≠ m + 2 → Dir H m q d →
    (e = 1 ∨ e = -1) → p (q + d) = m - e →
    Ex p (Rl (Kp H φ m) [q]) (q + d) (m + e) → Ex p (Rl (Kp H φ m) [q]) (q + d) q → Ex p (Rl (Kp H φ m) [q]) (q + d) (q + 2 * d) →
    Ex p (Rl (Kp H φ m) [q]) (m + e) (m - e) → Gd φ m
  /-- S1, `s = y`, second set -/
  s1y' : ∀ φ m q d e, Clean n H p top 50 m → ¬ Cr p m → p m = q → Kp H φ m q → q ≠ m - 2 → q ≠ m + 2 → Dir H m q d →
    (e = 1 ∨ e = -1) → p (q + d) = m - e →
    Ex p (Rl (Kp H φ m) [q]) (q + d) (m + e) → Ex p (Rl (Kp H φ m) [q]) m (q + 2 * d) →
    Ex p (Rl (Kp H φ m) [q]) (q + d) (q + 2 * d) → Ex p (Rl (Kp H φ m) [q]) (m + e) (m - e) → Gd φ m
  /-- S1, `s = y`, third set -/
  s1y'' : ∀ φ m q d e, Clean n H p top 50 m → ¬ Cr p m → p m = q → Kp H φ m q → q ≠ m - 2 → q ≠ m + 2 → Dir H m q d →
    (e = 1 ∨ e = -1) → p (q + d) = m - e →
    Ex p (Rl (Kp H φ m) [q]) (q + d) (m + e) → Ex p (Rl (Kp H φ m) [q]) (q + d) q → Ex p (Rl (Kp H φ m) [q]) (m + e) (m - e) →
    Ex p (Rl (Kp H φ m) [q]) (q + 2 * d) q → Ex p (Rl (Kp H φ m) [q]) m (m + e) → Gd φ m
  /-- S1t, `s` new or `s = z` -/
  s1t : ∀ φ m e, Clean n H p top 50 m → ¬ Cr p m → (e = 1 ∨ e = -1) → p m = m - 2 * e → ¬ Kp H φ m (p (m - e)) → Gd φ m
  /-- S2, `s` new or `s = m`; the second single is near -/
  s2 : ∀ φ m q₁ d₁ q₂ d₂, Clean n H p top 50 m → ¬ Cr p m → p m = q₁ → Kp H φ m q₁ → q₁ ≠ m - 2 → q₁ ≠ m + 2 → Dir H m q₁ d₁ →
    p (q₁ + d₁) = q₂ → Kp H φ m q₂ → q₂ / H = m / H → q₂ ≠ m - 2 → q₂ ≠ m + 2 → Dir H m q₂ d₂ →
    ¬ Kp H φ m (p (q₂ + d₂)) → p (q₂ + d₂) ≠ m - 1 → p (q₂ + d₂) ≠ m + 1 → p (q₂ + d₂) ≠ q₁ + d₁ → p (q₂ + d₂) ≠ q₁ + 2 * d₁ →
    Gd φ m
  /-- S2, `s = f₁`, nothing comes down from `r₂` -/
  s2f : ∀ φ m q₁ d₁ q₂ d₂, Clean n H p top 50 m → ¬ Cr p m → p m = q₁ → Kp H φ m q₁ → q₁ ≠ m - 2 → q₁ ≠ m + 2 → Dir H m q₁ d₁ →
    p (q₁ + d₁) = q₂ → Kp H φ m q₂ → q₂ / H = m / H → q₂ ≠ m - 2 → q₂ ≠ m + 2 → Dir H m q₂ d₂ →
    p (q₂ + d₂) = q₁ + 2 * d₁ →
    Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₂ + d₂) q₁ → Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₂ + d₂) q₂ →
    Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₂ + d₂) (q₂ + 2 * d₂) → Gd φ m
  /-- S2, `s = f₁`, nothing comes down from `r₁` -/
  s2f' : ∀ φ m q₁ d₁ q₂ d₂, Clean n H p top 50 m → ¬ Cr p m → p m = q₁ → Kp H φ m q₁ → q₁ ≠ m - 2 → q₁ ≠ m + 2 → Dir H m q₁ d₁ →
    p (q₁ + d₁) = q₂ → Kp H φ m q₂ → q₂ / H = m / H → q₂ ≠ m - 2 → q₂ ≠ m + 2 → Dir H m q₂ d₂ →
    p (q₂ + d₂) = q₁ + 2 * d₁ →
    Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₁ + d₁) (q₂ + 2 * d₂) → Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₁ + d₁) q₁ →
    Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₁ + d₁) (m + 1) → Ex p (Rl (Kp H φ m) [q₁, q₂]) (q₁ + d₁) (m - 1) → Gd φ m
  /-- S2t, `s` new -/
  s2t : ∀ φ m q₁ d₁ e, Clean n H p top 50 m → ¬ Cr p m → p m = q₁ → Kp H φ m q₁ → q₁ ≠ m - 2 → q₁ ≠ m + 2 → Dir H m q₁ d₁ →
    (e = 1 ∨ e = -1) → p (q₁ + d₁) = m - 2 * e → ¬ Kp H φ m (p (m - e)) → p (m - e) ≠ m + e → p (m - e) ≠ q₁ + d₁ →
    p (m - e) ≠ q₁ + 2 * d₁ → Gd φ m
  /-- S2t, `s = f₁`, first set -/
  s2tf : ∀ φ m q₁ d₁ e, Clean n H p top 50 m → ¬ Cr p m → p m = q₁ → Kp H φ m q₁ → q₁ ≠ m - 2 → q₁ ≠ m + 2 → Dir H m q₁ d₁ →
    (e = 1 ∨ e = -1) → p (q₁ + d₁) = m - 2 * e → p (m - e) = q₁ + 2 * d₁ →
    Ex p (Rl (Kp H φ m) [q₁, m - 2 * e]) m (m - 2 * e) → Ex p (Rl (Kp H φ m) [q₁, m - 2 * e]) (q₁ + d₁) q₁ → Gd φ m
  /-- S2t, `s = f₁`, second set -/
  s2tf' : ∀ φ m q₁ d₁ e, Clean n H p top 50 m → ¬ Cr p m → p m = q₁ → Kp H φ m q₁ → q₁ ≠ m - 2 → q₁ ≠ m + 2 → Dir H m q₁ d₁ →
    (e = 1 ∨ e = -1) → p (q₁ + d₁) = m - 2 * e → p (m - e) = q₁ + 2 * d₁ →
    Ex p (Rl (Kp H φ m) [q₁, m - 2 * e]) (m - e) (m + e) → Ex p (Rl (Kp H φ m) [q₁, m - 2 * e]) (m - e) q₁ →
    Ex p (Rl (Kp H φ m) [q₁, m - 2 * e]) (q₁ + d₁) q₁ → Gd φ m
  /-- S2s, `s` new or `s = m` -/
  s2s : ∀ φ m q₂ d₂ e, Clean n H p top 50 m → ¬ Cr p m → (e = 1 ∨ e = -1) → p m = m - 2 * e → p (m - e) = q₂ → Kp H φ m q₂ →
    q₂ / H = m / H → q₂ ≠ m + 2 * e → Dir H m q₂ d₂ → ¬ Kp H φ m (p (q₂ + d₂)) → p (q₂ + d₂) ≠ m - 1 → p (q₂ + d₂) ≠ m + 1 → Gd φ m
  /-- S2tt, `s` new -/
  s2tt : ∀ φ m e, Clean n H p top 50 m → ¬ Cr p m → (e = 1 ∨ e = -1) → p m = m - 2 * e → p (m - e) = m + 2 * e →
    ¬ Kp H φ m (p (m + e)) → p (m + e) ≠ m - e → Gd φ m
  /-- S0x, for crossed `m` -/
  s0x : ∀ φ m, Clean n H p top 50 m → Cr p m → ¬ Kp H φ m (p m) → (∀ x, p x = m - 1 → ¬ Kp H φ m x ∧ x ≠ p m) →
    (∀ x, p x = m + 1 → ¬ Kp H φ m x ∧ x ≠ p m) → Gd φ m
  /-- the double group: groups at `x` and `x'`, and between them the pairs `(t, t+1)` and `(t+2, t+3)` side by side -/
  dg : ∀ x t x' : ℤ, Clean n H p top 50 x → Clean n H p top 50 x' → ¬ Cr p x → ¬ Cr p x' → (x : ZMod 3) = t → (x' : ZMod 3) = t →
    x < t → t + 3 < x' → x / H = x' / H → p x = t + 2 → p x' = t + 1 → Gd₂ x x'
  /-- the direct place at a crossed `m`, shape D -/
  dp : ∀ m e q d, Clean n H p top 50 m → (e = 1 ∨ e = -1) → (d = 1 ∨ d = -1) → Cr p m → p m = q → (q : ZMod 3) = m → q / H = m / H →
    6 ≤ |q - m| → p q = m - e → p (m - 2 * e) = q + d → ((p (q + d) : ℤ) : ZMod 3) ≠ m → p (q + d) / H = m / H →
    p (q + d) ≠ m - 2 * e → p (q + d) ≠ m - e → p (q + d) ≠ m + e → p (q + d) ≠ m + 2 * e →
    ((p (m + 2 * e) : ℤ) : ZMod 3) ≠ m → p (m + 2 * e) / H = m / H → p (m + 2 * e) ≠ m + e → Dp m

/-- a group of class `c` at the phases `φ`, with centres `x ≤ x'` (`x = x'`: a single group) -/
def Grp (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (φ : ℤ → ZMod 3) (c : ZMod 3) (x x' : ℤ) : Prop :=
  (x : ZMod 3) = c ∧ (x' : ZMod 3) = c ∧ ((x = x' ∧ Gd φ x) ∨ (x < x' ∧ Gd₂ x x'))

/-- letters of the same interval that are within `W` steps of `x` lie strictly between `l` and `r` -/
def Within (H : ℤ) (p : Equiv.Perm ℤ) (W : ℕ) (x l r : ℤ) : Prop := ∀ u, Ball p W x u → u / H = x / H → l + 9 < u ∧ u + 9 < r

/-- **A place** with its window `[a, a + R]`: three groups one after another, or a direct place. It saves one flip. -/
def Place (H : ℤ) (p : Equiv.Perm ℤ) (Gd : (ℤ → ZMod 3) → ℤ → Prop) (Gd₂ : ℤ → ℤ → Prop) (Dp : ℤ → Prop) (φ : ℤ → ZMod 3) (R a : ℤ) : Prop :=
  a / H = (a + R) / H ∧
  ((∃ m, Dp m ∧ (m : ZMod 3) = φ (a / H) ∧ Within H p 50 m a (a + R)) ∨
   ∃ x₁ x₁' x₂ x₂' x₃ x₃', Grp Gd Gd₂ φ (φ (a / H) - 1) x₁ x₁' ∧ Grp Gd Gd₂ φ (φ (a / H)) x₂ x₂' ∧
    Grp Gd Gd₂ φ (φ (a / H) + 1) x₃ x₃' ∧
    Within H p 50 x₁ a x₂ ∧ Within H p 50 x₁' a x₂ ∧ Within H p 50 x₂ x₁' x₃ ∧ Within H p 50 x₂' x₁' x₃ ∧
    Within H p 50 x₃ x₂' (a + R) ∧ Within H p 50 x₃' x₂' (a + R))

/-- **The counting part.** If few letters lie directly above a neighbour (share at most `θ`), then for a suitable interval length `H` and suitable
phases a fixed share `q R` of the letters `a` starts a place. The length `R` of the windows is bounded, and `H` is as large as we
like compared with `R` (`F` is given in advance). `p` is the cycle of the stack, closed at the top letter. -/
def ManyPlaces : Prop := ∃ (θ : ℚ) (q : ℤ → ℚ), 0 < θ ∧ (∀ R, 0 < q R) ∧ ∀ F : ℤ → ℤ, ∃ R₁ H₁ n₀ : ℤ, ∀ n, n₀ ≤ n →
  ∀ (p : Equiv.Perm ℤ) (top : ℤ), (∀ x, 0 ≤ x ∧ x < n ↔ 0 ≤ p x ∧ p x < n) → 0 ≤ top → top < n →
    (∀ x, 0 ≤ x → x < n → ∀ k : ℕ, 0 < k → k ≤ 100 → (p ^ k) x ≠ x) →
    ({x : ℤ | 0 ≤ x ∧ x < n ∧ (p x = x + 1 ∨ p x = x - 1)}.ncard : ℚ) ≤ θ * n →
    ∃ R H, 0 < R ∧ R ≤ R₁ ∧ F R ≤ H ∧ H ≤ H₁ ∧ ∀ Gd Gd₂ Dp, Rules n H p top Gd Gd₂ Dp →
      ∃ φ : ℤ → ZMod 3, q R * n ≤ ({a : ℤ | 0 ≤ a ∧ a < n ∧ Place H p Gd Gd₂ Dp φ R a}.ncard : ℚ)

end Pancake.Three
