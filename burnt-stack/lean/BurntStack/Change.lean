import Mathlib.Tactic

/-!
# The arithmetic behind Cibulka's lower bound

One flip turns the top part `p0, p1, ..., m, l` of a burnt stack upside down on top of `q, ...`.
The three lemmas below bound the change of three times Cibulka's potential in the three cases:
top part of two or more pancakes, of one pancake, and the whole stack. The numbers `x, y, f, k, h`
say which neighbours are consecutive, `s` that `q` is the largest pancake and lies at the bottom,
and `t` is the change of the special term for pancake 1. Primes mark the falling versions.
-/

namespace BurntStack

/-- `x` is `1` if `c` holds and `0` otherwise -/
def Ind (x : ℤ) (c : Prop) : Prop := (c ∧ x = 1) ∨ (¬ c ∧ x = 0)
/-- `x, y` is `1, 2` or `-2, -1` (for `e = 1`), or the same with signs changed (`e = -1`) -/
def Pr (e x y : ℤ) : Prop := (x = e ∧ y = 2 * e) ∨ (x = -(2 * e) ∧ y = -e)
/-- the change of the term for pancake 1 -/
def T (e p0 p1 m l q t : ℤ) : Prop := t = 0 ∨
  (t = 1 ∧ (Pr e (-p0) q ∨ (l = e ∧ m ≠ 2 * e)) ∧ ¬ (p0 = -e ∧ p1 ≠ -(2 * e))) ∨
  (t = -1 ∧ (Pr e l q ∨ (p0 = -e ∧ p1 ≠ -(2 * e))) ∧ ¬ (l = e ∧ m ≠ 2 * e))
/-- top part of at least two pancakes, something below it -/
theorem change_mid {p0 p1 m l q x x' y y' f f' k k' h h' s s' t t' : ℤ}
  (d1 : p0 ≠ 0 ∧ p0 ≠ l ∧ p0 ≠ -l ∧ q ≠ l ∧ q ≠ -l ∧ q ≠ p0 ∧ q ≠ -p0 ∧ q ≠ p1 ∧ q ≠ -p1 ∧ q ≠ m ∧ q ≠ -m ∧ l ≠ 0)
  (d3 : p1 ≠ 0 ∧ m ≠ 0 ∧ q ≠ 0)
  (hx : Ind x (q = l + 1)) (hx' : Ind x' (q = l - 1)) (hy : Ind y (q = -p0 + 1)) (hy' : Ind y' (q = -p0 - 1))
  (hf : Ind f (p1 = p0 + 1)) (hf' : Ind f' (p1 = p0 - 1)) (hk : Ind k (l = m + 1)) (hk' : Ind k' (l = m - 1))
  (hh : h = 0 ∨ (h = 1 ∧ q + 1 ≠ 0 ∧ q + 1 ≠ p0 ∧ q + 1 ≠ -p0 ∧ q + 1 ≠ l ∧ q + 1 ≠ -l))
  (hh' : h' = 0 ∨ (h' = 1 ∧ q - 1 ≠ 0 ∧ q - 1 ≠ p0 ∧ q - 1 ≠ -p0 ∧ q - 1 ≠ l ∧ q - 1 ≠ -l))
  (hs : s = 0 ∨ (s = 1 ∧ h = 0 ∧ p0 < q ∧ -p0 < q ∧ l < q ∧ -l < q))
  (hs' : s' = 0 ∨ (s' = 1 ∧ h' = 0 ∧ p0 < -q ∧ -p0 < -q ∧ l < -q ∧ -l < -q))
  (hT : T 1 p0 p1 m l q t) (hT' : T (-1) p0 p1 m l q t') :
  (y * (2 + f + h) - x * (2 + k + h) + k - f + s * (y - x) + t)
  - (y' * (2 + f' + h') - x' * (2 + k' + h') + k' - f' + s' * (y' - x') + t') ≤ 4 := by
  have b (z : ℤ) (c : Prop) (hz : Ind z c) : 0 ≤ z ∧ z ≤ 1 := by unfold Ind at hz; omega
  have bt (e u : ℤ) (hu : T e p0 p1 m l q u) : -1 ≤ u ∧ u ≤ 1 := by
    unfold T at hu; rcases hu with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have bf := b _ _ hf
  have bf' := b _ _ hf'
  have bk := b _ _ hk
  have bk' := b _ _ hk'
  have b1 := bt _ _ hT
  have b2 := bt _ _ hT'
  have b3 : 0 ≤ h ∧ 0 ≤ s ∧ h + s ≤ 1 := by
    rcases hh with rfl | ⟨rfl, _⟩ <;> rcases hs with rfl | ⟨rfl, _, _⟩ <;> simp_all
  have b4 : 0 ≤ h' ∧ 0 ≤ s' ∧ h' + s' ≤ 1 := by
    rcases hh' with rfl | ⟨rfl, _⟩ <;> rcases hs' with rfl | ⟨rfl, _, _⟩ <;> simp_all
  clear b bt
  have nf' : q = -p0 + 1 → f' = 0 := by
    intro g; rcases hf' with ⟨g', _⟩ | ⟨_, g'⟩
    · exact absurd (by omega) d1.2.2.2.2.2.2.2.2.1
    · exact g'
  have nk' : q = l - 1 → k = 0 := by
    intro g; rcases hk with ⟨g', _⟩ | ⟨_, g'⟩
    · exact absurd (by omega) d1.2.2.2.2.2.2.2.2.2.1
    · exact g'
  have key1 : q = -p0 + 1 → 2 + h + s + k - k' + t - t' ≤ 4 := by
    intro g
    clear hx hx' hy hy' hf hf' hh' hs' b4
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := d1
    clear nf' nk'
    unfold T Pr at hT hT'
    rcases hT with rfl | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases hT' with rfl | ⟨rfl, _, _⟩ | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩, _⟩ <;>
    first
    | omega
    | (rcases hh with rfl | ⟨rfl, _⟩ <;> rcases hs with rfl | ⟨rfl, _⟩ <;> unfold Ind at hk hk' <;> omega)
  have key2 : q = l - 1 → 2 + h' + s' + f' - f + t - t' ≤ 4 := by
    intro g
    clear hx hx' hy hy' hk hk' hh hs b3
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := d1
    clear nf' nk'
    unfold T Pr at hT hT'
    rcases hT with rfl | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases hT' with rfl | ⟨rfl, _, _⟩ | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩, _⟩ <;>
    first
    | omega
    | (rcases hh' with rfl | ⟨rfl, _⟩ <;> rcases hs' with rfl | ⟨rfl, _⟩ <;> unfold Ind at hf hf' <;> omega)
  have key3 : q = l - 1 → q = -p0 + 1 → 4 + h + h' + s + s' + t - t' ≤ 4 := by
    intro g g'
    clear hx hx' hy hy' hk hk' hf hf'
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := d1
    clear nf' nk'
    unfold T Pr at hT hT'
    have : h = 0 ∧ s = 0 := by
      rcases hh with rfl | ⟨rfl, _⟩ <;> rcases hs with rfl | ⟨rfl, _⟩ <;> omega
    have : h' = 0 ∧ s' = 0 := by
      rcases hh' with rfl | ⟨rfl, _⟩ <;> rcases hs' with rfl | ⟨rfl, _⟩ <;> omega
    clear hh hh' hs hs' b3 b4
    rcases hT with rfl | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases hT' with rfl | ⟨rfl, _, _⟩ | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩, _⟩ <;> omega
  clear hf hf' hk hk' hh hh' hs hs' hT hT'
  rcases hx with ⟨x1, rfl⟩ | ⟨x1, rfl⟩ <;> rcases hx' with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ <;>
  rcases hy with ⟨y1, rfl⟩ | ⟨y1, rfl⟩ <;> rcases hy' with ⟨y2, rfl⟩ | ⟨y2, rfl⟩ <;> omega

/-- top part of one pancake `p` -/
theorem change_one {p q x x' y y' h h' s s' t t' : ℤ} (d : p ≠ 0 ∧ q ≠ 0 ∧ q ≠ p ∧ q ≠ -p)
  (hx : Ind x (q = p + 1)) (hx' : Ind x' (q = p - 1)) (hy : Ind y (q = -p + 1)) (hy' : Ind y' (q = -p - 1))
  (hh : h = 0 ∨ (h = 1 ∧ q + 1 ≠ 0)) (hh' : h' = 0 ∨ (h' = 1 ∧ q - 1 ≠ 0))
  (hs : s = 0 ∨ (s = 1 ∧ h = 0 ∧ p < q ∧ -p < q))
  (hs' : s' = 0 ∨ (s' = 1 ∧ h' = 0 ∧ p < -q ∧ -p < -q))
  (hT : t = 0 ∨ (t = 1 ∧ (Pr 1 (-p) q ∨ p = 1) ∧ ¬ (p = -1 ∧ q ≠ -2)) ∨ (t = -1 ∧ (Pr 1 p q ∨ p = -1)))
  (hT' : t' = 0 ∨ (t' = 1 ∧ (Pr (-1) (-p) q ∨ p = -1)) ∨ (t' = -1 ∧ (Pr (-1) p q ∨ p = 1) ∧ ¬ (p = -1 ∧ q ≠ 2))) :
  ((y - x) * (3 + h + s) + t) - ((y' - x') * (3 + h' + s') + t') ≤ 4 := by
  obtain ⟨d1, d2, d3, d4⟩ := d
  have b3 : 0 ≤ h ∧ 0 ≤ s ∧ h + s ≤ 1 := by
    rcases hh with rfl | ⟨rfl, _⟩ <;> rcases hs with rfl | ⟨rfl, _, _⟩ <;> simp_all
  have b4 : 0 ≤ h' ∧ 0 ≤ s' ∧ h' + s' ≤ 1 := by
    rcases hh' with rfl | ⟨rfl, _⟩ <;> rcases hs' with rfl | ⟨rfl, _, _⟩ <;> simp_all
  unfold Pr at hT hT'
  have b1 : -1 ≤ t ∧ t ≤ 1 := by rcases hT with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have b2 : -1 ≤ t' ∧ t' ≤ 1 := by rcases hT' with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have key1 : q = -p + 1 → h + s + t - t' ≤ 1 := by
    intro g
    clear hx hx' hy hy' hh' hs' b4
    rcases hT with rfl | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | _, _⟩ | ⟨rfl, _⟩ <;>
    rcases hT' with rfl | ⟨rfl, _⟩ | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | _, _⟩ <;>
    omega
  have key2 : q = p - 1 → h' + s' + t - t' ≤ 1 := by
    intro g
    clear hx hx' hy hy' hh hs b3
    rcases hT with rfl | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | _, _⟩ | ⟨rfl, _⟩ <;>
    rcases hT' with rfl | ⟨rfl, _⟩ | ⟨rfl, (⟨_, _⟩ | ⟨_, _⟩) | _, _⟩ <;>
    omega
  clear hh hh' hs hs' hT hT'
  rcases hx with ⟨x1, rfl⟩ | ⟨x1, rfl⟩ <;> rcases hx' with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ <;>
  rcases hy with ⟨y1, rfl⟩ | ⟨y1, rfl⟩ <;> rcases hy' with ⟨y2, rfl⟩ | ⟨y2, rfl⟩ <;> omega

/-- the whole stack is turned; `n` is the largest pancake -/
theorem change_all {n p0 p1 m l f f' k k' b b' c c' t t' : ℤ}
  (d : p0 ≠ l ∧ p1 ≠ 0 ∧ m ≠ 0 ∧ p0 ≤ n ∧ -p0 ≤ n ∧ p1 ≤ n ∧ -p1 ≤ n ∧ m ≤ n ∧ -m ≤ n ∧ l ≤ n ∧ -l ≤ n ∧ 2 ≤ n)
  (hf : Ind f (p1 = p0 + 1)) (hf' : Ind f' (p1 = p0 - 1)) (hk : Ind k (l = m + 1)) (hk' : Ind k' (l = m - 1))
  (hb : Ind b (l = n)) (hb' : Ind b' (l = -n)) (hc : Ind c (-p0 = n)) (hc' : Ind c' (-p0 = -n))
  (hT : t = 0 ∨ (t = 1 ∧ l = 1) ∨ (t = -1 ∧ p0 = -1))
  (hT' : t' = 0 ∨ (t' = 1 ∧ l = -1) ∨ (t' = -1 ∧ p0 = 1)) :
  (k - f + c * (3 + f) - b * (3 + k) + t) - (k' - f' + c' * (3 + f') - b' * (3 + k') + t') ≤ 4 := by
  obtain ⟨d1, d2, d3, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := d
  unfold Ind at *
  have b1 : -1 ≤ t ∧ t ≤ 1 := by rcases hT with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have b2 : -1 ≤ t' ∧ t' ≤ 1 := by rcases hT' with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have bf : 0 ≤ f ∧ f ≤ 1 := by rcases hf with h | h <;> omega
  have bf' : 0 ≤ f' ∧ f' ≤ 1 := by rcases hf' with h | h <;> omega
  have bk : 0 ≤ k ∧ k ≤ 1 := by rcases hk with h | h <;> omega
  have bk' : 0 ≤ k' ∧ k' ≤ 1 := by rcases hk' with h | h <;> omega
  have key1 : -p0 = n → f' = 0 ∧ k + t - t' ≤ 1 := by
    intro g
    constructor
    · rcases hf' with h | h <;> omega
    · clear hf hf' hb hb' hc hc'
      rcases hT with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hT' with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        omega
  have key2 : l = -n → k = 0 ∧ f' + t - t' ≤ 1 := by
    intro g
    constructor
    · rcases hk with h | h <;> omega
    · clear hk hk' hb hb' hc hc'
      rcases hT with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hT' with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        omega
  clear hf hf' hk hk' hT hT'
  rcases hb with ⟨x1, rfl⟩ | ⟨x1, rfl⟩ <;> rcases hb' with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ <;>
  rcases hc with ⟨y1, rfl⟩ | ⟨y1, rfl⟩ <;> rcases hc' with ⟨y2, rfl⟩ | ⟨y2, rfl⟩ <;> omega

end BurntStack
