import TwoFaces.Toggle

/-! Two faces `⟨a, c⟩` and `x⟨a, c⟩`, `x = (ab)·c(ba)c`, joined by the grid of a relation
`ab · c(ab)c = c(ab)c · ab` (`TWO_FACES.md`). -/

namespace TwoFaces

universe u

open HardCase
open TheoremD hiding Good Good.const Good.connected

variable {G : Type u} [Group G]

/-- where the second face starts -/
def x₀ (a b c : G) : G := a * b * (c * (b * a) * c)

/-- The points: `l` on the first face, `l - 1` more on the second, and three others. -/
def pts (a b c : G) (l i : ℕ) : G :=
  if i < l then (a * c) ^ i else if i < 2 * l - 1 then x₀ a b c * (a * c) ^ (i - l)
  else if i = 2 * l - 1 then b * a else if i = 2 * l then c * b * a else x₀ a b c * c * b * a

/-- The touched elements. -/
def Ls (a b c : G) (l i : ℕ) : Set G :=
  if i = 0 then {1, b, c, c * b}
  else if i = 1 then {a * c, a, a * b, a * b * c, x₀ a b c * c * a, x₀ a b c * c * a * c}
  else if i < l then {(a * c) ^ i, (a * c) ^ i * c}
  else if i = l then {x₀ a b c, x₀ a b c * b, x₀ a b c * c, x₀ a b c * c * b}
  else if i < 2 * l - 1 then {x₀ a b c * (a * c) ^ (i - l), x₀ a b c * (a * c) ^ (i - l) * c}
  else if i = 2 * l - 1 then {b * a, b * a * b}
  else if i = 2 * l then {c * b * a, c * b * a * c}
  else {x₀ a b c * c * b * a, x₀ a b c * c * b * a * b}

/-- The letters that are left out. -/
def lt (b c : G) (l i : ℕ) : G := if i = 0 ∨ i = l ∨ i = 2 * l - 1 ∨ i = 2 * l + 1 then b else c

section
variable {a b c : G} {l : ℕ}

lemma L0 : Ls a b c l 0 = {1, b, c, c * b} := by simp [Ls]
lemma L1 : Ls a b c l 1 =
    {a * c, a, a * b, a * b * c, x₀ a b c * c * a, x₀ a b c * c * a * c} := by simp [Ls]
lemma LF {i : ℕ} (h : 2 ≤ i) (h' : i < l) : Ls a b c l i = {(a * c) ^ i, (a * c) ^ i * c} := by
  rw [Ls, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h']
lemma Ll (h : 3 ≤ l) : Ls a b c l l = {x₀ a b c, x₀ a b c * b, x₀ a b c * c, x₀ a b c * c * b} := by
  rw [Ls, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
lemma LG {j : ℕ} (h : 1 ≤ j) (h' : j + 1 < l) : Ls a b c l (l + j) =
    {x₀ a b c * (a * c) ^ j, x₀ a b c * (a * c) ^ j * c} := by
  rw [Ls, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
lemma La (h : 3 ≤ l) : Ls a b c l (2 * l - 1) = {b * a, b * a * b} := by
  rw [Ls, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
lemma Lb (h : 3 ≤ l) : Ls a b c l (2 * l) = {c * b * a, c * b * a * c} := by
  rw [Ls, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
lemma Lc (h : 3 ≤ l) : Ls a b c l (2 * l + 1) = {x₀ a b c * c * b * a, x₀ a b c * c * b * a * b} := by
  rw [Ls, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma units_ne : ∀ e : ℤˣ, e ≠ -e := by decide

/-- The kinds of points. -/
lemma kinds (h : 3 ≤ l) {i : ℕ} (hi : i < 2 * l + 2) : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < l) ∨ i = l ∨
    (∃ j, 1 ≤ j ∧ j + 1 < l ∧ i = l + j) ∨ i = 2 * l - 1 ∨ i = 2 * l ∨ i = 2 * l + 1 := by
  by_cases h1 : l < i ∧ i < 2 * l - 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i - l, by omega, by omega, by omega⟩))))
  · omega

variable (I : Invs a b c)
include I

lemma s2 : (∀ g : G, g * a * a = g) ∧ (∀ g : G, g * b * b = g) ∧ ∀ g : G, g * c * c = g :=
  ⟨fun g => by rw [mul_assoc, I.a2, mul_one], fun g => by rw [mul_assoc, I.b2, mul_one],
    fun g => by rw [mul_assoc, I.c2, mul_one]⟩

/-- `x c a b = a b c` -/
lemma x_cab : x₀ a b c * c * a * b = a * b * c := by
  obtain ⟨ha, hb, hc⟩ := s2 I
  simp only [x₀, ← mul_assoc, ha, hb, hc]

lemma x_ca : x₀ a b c * c * a = a * b * c * b := by rw [← x_cab I, (s2 I).2.1]

/-- `x b a = c b a c`, from the relation -/
lemma x_ba (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b)) :
    x₀ a b c * b * a = c * b * a * c := by
  obtain ⟨ha, hb, hc⟩ := s2 I
  have h1 : c * (b * a) * c = (c * (a * b) * c)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    simp only [← mul_assoc, ha, hb, hc, I.c2]
  have h2 : b * a = (a * b)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    simp only [← mul_assoc, ha, I.b2]
  have h3 : a * b * (c * (a * b) * c)⁻¹ * (a * b)⁻¹ = (c * (a * b) * c)⁻¹ := by
    have : Commute (a * b) (c * (a * b) * c) := hr
    rw [this.inv_right.eq, mul_assoc, mul_inv_cancel, mul_one]
  calc _ = a * b * (c * (b * a) * c) * (b * a) := by rw [x₀]; simp only [mul_assoc]
    _ = c * (b * a) * c := by rw [h1, h2]; exact h3
    _ = _ := by simp only [mul_assoc]

lemma pow_ca (g : G) (i : ℕ) : g * (a * c) ^ (i + 1) * c * a = g * (a * c) ^ i := by
  obtain ⟨ha, hb, hc⟩ := s2 I
  rw [pow_succ]; simp only [← mul_assoc, ha, hc]

omit I in
lemma pow_a (I : Invs a b c) (g : G) (i : ℕ) : g * (a * c) ^ i * a = g * (a * c) ^ (i + 1) * c := by
  obtain ⟨ha, hb, hc⟩ := s2 I
  rw [pow_succ]; simp only [← mul_assoc, hc]

/-- `(ac)^(l-1) = ca` -/
lemma pow_last (hl : (a * c) ^ l = 1) (h : 3 ≤ l) : (a * c) ^ (l - 1) = c * a := by
  have h1 : (a * c) ^ (l - 1) * (a * c) = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hl]
  rw [eq_inv_of_mul_eq_one_left h1]
  exact inv_eq_of_mul_eq_one_left (by
    obtain ⟨ha, hb, hc⟩ := s2 I
    simp only [← mul_assoc, ha, I.c2])

variable (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b)) (braid : a * b * a = b * a * b)
  (hl : (a * c) ^ l = 1) (h3 : 3 ≤ l)
include hr braid hl h3

/-- The missing edges, without a condition on the points. -/
theorem fields {D : Subgroup G} (hb : b ∈ D) (hc : c ∈ D) :
    (∀ i < 2 * l + 2, ∀ g ∈ Ls a b c l i, (g : G ⧸ D) = pts a b c l i) ∧
    (∀ i, lt b c l i = b ∨ lt b c l i = c) ∧
    (∀ i < 2 * l + 2, ∀ g ∈ Ls a b c l i, g * lt b c l i ∈ Ls a b c l i) ∧
    (∀ i < 2 * l + 2, ∀ g ∈ Ls a b c l i, ∃ j < 2 * l + 2, g * a ∈ Ls a b c l j) ∧
    ∀ i < 2 * l + 2, (Ls a b c l i).Nonempty := by
  obtain ⟨ha2, hb2, hc2⟩ := s2 I
  have pb : ∀ g : G, ((g * b : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g hb
  have pc : ∀ g : G, ((g * c : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g hc
  have e1 := x_ca I
  have e2 := x_ba I hr
  have e3 := pow_last I hl h3
  have baba : ∀ g : G, g * b * a * b * a = g * a * b := fun g => by
    have : b * a * b * a = a * b := by rw [← braid, mul_assoc, I.a2, mul_one]
    simpa only [mul_assoc] using congrArg (g * ·) this
  have baba' : b * a * b * a = a * b := by simpa using baba 1
  have aba : ∀ g : G, g * a * b * a = g * b * a * b := fun g => by
    simpa only [mul_assoc] using congrArg (g * ·) braid
  refine ⟨?_, fun i => ?_, ?_, ?_, ?_⟩
  · -- points
    intro i hi g hg
    rcases kinds h3 hi with rfl | rfl | ⟨h, h'⟩ | rfl | ⟨j, h, h', rfl⟩ | rfl | rfl | rfl
    · rw [L0] at hg
      rw [pts, ite_eq_left (by omega), pow_zero]
      rcases hg with rfl | rfl | rfl | rfl
      · rfl
      · simpa using pb 1
      · simpa using pc 1
      · rw [pb]; simpa using pc 1
    · rw [L1, e1] at hg
      rw [pts, ite_eq_left (by omega), pow_one]
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [pb, pc]
    · rw [LF h h'] at hg
      rw [pts, ite_eq_left h']
      rcases hg with rfl | rfl <;> simp only [pc]
    · rw [Ll h3] at hg
      rw [pts, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self, pow_zero, mul_one]
      rcases hg with rfl | rfl | rfl | rfl <;> simp only [pb, pc]
    · rw [LG h h'] at hg
      rw [pts, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      rcases hg with rfl | rfl <;> simp only [pc]
    · rw [La h3] at hg
      rw [pts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rcases hg with rfl | rfl <;> simp only [pb]
    · rw [Lb h3] at hg
      rw [pts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      rcases hg with rfl | rfl <;> simp only [pc]
    · rw [Lc h3] at hg
      rw [pts, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      rcases hg with rfl | rfl <;> simp only [pb]
  · unfold lt; split_ifs <;> simp
  · -- the missing edges
    intro i hi g hg
    rcases kinds h3 hi with rfl | rfl | ⟨h, h'⟩ | rfl | ⟨j, h, h', rfl⟩ | rfl | rfl | rfl
    · rw [L0] at hg ⊢
      rw [lt, ite_eq_left (by omega)]
      rcases hg with rfl | rfl | rfl | rfl <;> simp [hb2, I.b2]
    · rw [L1] at hg ⊢
      rw [lt, ite_eq_right (by omega)]
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc2]
    · rw [LF h h'] at hg ⊢
      rw [lt, ite_eq_right (by omega)]
      rcases hg with rfl | rfl <;> simp [hc2]
    · rw [Ll h3] at hg ⊢
      rw [lt, ite_eq_left (by omega)]
      rcases hg with rfl | rfl | rfl | rfl <;> simp [hb2]
    · rw [LG h h'] at hg ⊢
      rw [lt, ite_eq_right (by omega)]
      rcases hg with rfl | rfl <;> simp [hc2]
    · rw [La h3] at hg ⊢
      rw [lt, ite_eq_left (by omega)]
      rcases hg with rfl | rfl <;> simp [hb2]
    · rw [Lb h3] at hg ⊢
      rw [lt, ite_eq_right (by omega)]
      rcases hg with rfl | rfl <;> simp [hc2]
    · rw [Lc h3] at hg ⊢
      rw [lt, ite_eq_left (by omega)]
      rcases hg with rfl | rfl <;> simp [hb2]
  · -- the `a`-edges
    intro i hi g hg
    rcases kinds h3 hi with rfl | rfl | ⟨h, h'⟩ | rfl | ⟨j, h, h', rfl⟩ | rfl | rfl | rfl
    · rw [L0] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by rw [L1]; simp⟩
      · exact ⟨2 * l - 1, by omega, by rw [La h3]; simp⟩
      · exact ⟨l - 1, by omega, by rw [LF (by omega) (by omega), e3]; simp⟩
      · exact ⟨2 * l, by omega, by rw [Lb h3]; simp⟩
    · rw [L1] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, by omega, by rw [LF le_rfl (by omega)]; right; simpa using pow_a I 1 1⟩
      · exact ⟨0, by omega, by rw [L0]; simp [I.a2]⟩
      · exact ⟨2 * l - 1, by omega, by rw [La h3]; right; exact braid⟩
      · exact ⟨2 * l + 1, by omega, by rw [Lc h3, ← x_cab I]; right; exact aba _⟩
      · exact ⟨l, by omega, by rw [Ll h3, ha2]; simp⟩
      · refine ⟨l + (l - 2), by omega, ?_⟩
        rw [LG (by omega) (by omega)]
        left
        have h4 := pow_ca I (x₀ a b c) (l - 2)
        rw [show l - 2 + 1 = l - 1 by omega, e3] at h4
        rw [← h4]; simp only [mul_assoc]
    · rw [LF h h'] at hg
      rcases hg with rfl | rfl
      · have h4 := pow_a I 1 i
        rw [one_mul, one_mul] at h4
        by_cases h5 : i + 1 = l
        · exact ⟨0, by omega, by rw [L0, h4, h5, hl]; simp⟩
        · exact ⟨i + 1, by omega, by rw [LF (by omega) (by omega), h4]; simp⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h4 := pow_ca I 1 j
        rw [one_mul, one_mul] at h4
        by_cases h5 : j = 1
        · exact ⟨1, by omega, by rw [L1, h4, h5]; simp⟩
        · exact ⟨j, by omega, by rw [LF (by omega) (by omega), h4]; simp⟩
    · rw [Ll h3] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · refine ⟨i + 1, by omega, ?_⟩
        rw [LG le_rfl (by omega)]
        right; simpa using pow_a I (x₀ a b c) 0
      · exact ⟨2 * i, by omega, by rw [Lb h3, e2]; simp⟩
      · exact ⟨1, by omega, by rw [L1]; simp⟩
      · exact ⟨2 * i + 1, by omega, by rw [Lc h3]; simp⟩
    · rw [LG h h'] at hg
      rcases hg with rfl | rfl
      · rw [pow_a I]
        by_cases h5 : j + 2 = l
        · refine ⟨1, by omega, ?_⟩
          rw [L1, show j + 1 = l - 1 by omega, e3]; simp [mul_assoc]
        · exact ⟨l + (j + 1), by omega, by rw [LG (by omega) (by omega)]; simp⟩
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_ca I]
        by_cases h5 : j = 0
        · exact ⟨l, by omega, by rw [Ll h3, h5]; simp⟩
        · exact ⟨l + j, by omega, by rw [LG (by omega) (by omega)]; simp⟩
    · rw [La h3] at hg
      rcases hg with rfl | rfl
      · exact ⟨0, by omega, by rw [L0, ha2]; simp⟩
      · exact ⟨1, by omega, by rw [L1, baba']; simp⟩
    · rw [Lb h3] at hg
      rcases hg with rfl | rfl
      · exact ⟨0, by omega, by rw [L0, ha2]; simp⟩
      · exact ⟨l, by omega, by rw [Ll h3, ← e2, ha2]; simp⟩
    · rw [Lc h3] at hg
      rcases hg with rfl | rfl
      · exact ⟨l, by omega, by rw [Ll h3, ha2]; simp⟩
      · exact ⟨1, by omega, by rw [L1, baba, x_cab I]; simp⟩
  · intro i hi
    unfold Ls
    split_ifs <;> exact ⟨_, Or.inl rfl⟩

theorem tog {D : Subgroup G} (hb : b ∈ D) (hc : c ∈ D)
    (inj : ∀ i < 2 * l + 2, ∀ j < 2 * l + 2, ((pts a b c l i : G) : G ⧸ D) = (pts a b c l j : G) → i = j) :
    Tog a b c D (Ls a b c l) (lt b c l) (pts a b c l) (2 * l + 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fields I hr braid hl h3 hb hc
  exact ⟨fun i hi j hj h => by rw [inj i hi j hj h]; exact ⟨rfl, rfl⟩, h1, h2, h3, h4, h5⟩

/-- The part of the cycle around the grid: from `(ac)^(l-1)` to `x`, and round the point `aD`. -/
theorem middle [Finite G] {D : Subgroup G} (hb : b ∈ D) (hc : c ∈ D) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (hbc : b * c ≠ c * b) {L : ℕ → Set G}
    (W : Tog a b c D L (lt b c l) (pts a b c l) (2 * l + 2))
    (hE : ∀ i, i = 0 ∨ i = 1 ∨ i = l ∨ i = 2 * l - 1 ∨ i = 2 * l ∨ i = 2 * l + 1 →
      L i = Ls a b c l i)
    (hlast : (fac a b c W.col).Reachable (a * c) ((a * c) ^ (l - 1))) :
    ∀ i, i = 0 ∨ i = 1 ∨ i = l ∨ i = 2 * l - 1 ∨ i = 2 * l ∨ i = 2 * l + 1 →
      ∀ g ∈ Ls a b c l i, (fac a b c W.col).Reachable (a * c) g := by
  obtain ⟨ha2, hb2, hc2⟩ := s2 I
  have e1 := x_ca I
  have e2 := x_ba I hr
  have e3 := pow_last I hl h3
  have e4 := x_cab I
  have braid' : ∀ g : G, g * a * b * a = g * b * a * b := fun g => by
    simpa only [mul_assoc] using congrArg (g * ·) braid
  have xx : χ (x₀ a b c) = 1 := by simp [x₀, xa, xb, xc]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hne' : (-1 : ℤˣ) ≠ 1 := by decide
  -- a point that loses one edge
  have single : ∀ i < 2 * l + 2, ∀ y, L i = {y, y * lt b c l i} →
      (fac a b c W.col).Reachable y (y * lt b c l i) := by
    intro i hi y hy
    obtain ⟨s, hs, hst⟩ : ∃ s, (s = b ∨ s = c) ∧ s ≠ lt b c l i := by
      rcases W.letter i with h | h <;> rw [h]
      exacts [⟨c, Or.inr rfl, I.bc.symm⟩, ⟨b, Or.inl rfl, I.bc⟩]
    obtain ⟨z, hz, h1, h2, -⟩ := W.arc I hb hc xb xc hi (y := y) (by rw [hy]; exact Or.inl rfl) hs hst
    rw [hy] at hz
    rcases hz with rfl | rfl
    · exact absurd h2 (units_ne _)
    · exact h1
  have t0 : lt b c l 0 = b := by rw [lt, ite_eq_left (by omega)]
  have t1 : lt b c l 1 = c := by rw [lt, ite_eq_right (by omega)]
  have tl : lt b c l l = b := by rw [lt, ite_eq_left (by omega)]
  have ta : lt b c l (2 * l - 1) = b := by rw [lt, ite_eq_left (by omega)]
  have tb : lt b c l (2 * l) = c := by rw [lt, ite_eq_right (by omega)]
  have tc : lt b c l (2 * l + 1) = b := by rw [lt, ite_eq_left (by omega)]
  have tF : ∀ i, 2 ≤ i → i < l → lt b c l i = c := fun i h h' => by rw [lt, ite_eq_right (by omega)]
  have tG : ∀ j, 1 ≤ j → j + 1 < l → lt b c l (l + j) = c := fun i h h' => by
    rw [lt, ite_eq_right (by omega)]
  have M0 := (hE 0 (by omega)).trans L0
  have M1 := (hE 1 (by omega)).trans L1
  have Ml := (hE l (by omega)).trans (Ll h3)
  have Ma := (hE (2 * l - 1) (by omega)).trans (La h3)
  have Mb := (hE (2 * l) (by omega)).trans (Lb h3)
  have Mc := (hE (2 * l + 1) (by omega)).trans (Lc h3)
  -- round the point `D`
  have r1 : (fac a b c W.col).Reachable (a * c) c := by
    have k := W.ra I (g := c) (i := 0) (by omega) (by rw [M0]; simp)
    exact (e3 ▸ hlast).trans k.symm
  have r2 : (fac a b c W.col).Reachable (a * c) 1 := by
    have k := W.rs I (g := 1) (s := c) (i := 0) (by omega) (by rw [M0]; simp) (Or.inr rfl)
      (by rw [t0]; exact I.bc.symm)
    rw [one_mul] at k
    exact r1.trans k.symm
  have r3 : (fac a b c W.col).Reachable (a * c) a := by
    have k := W.ra I (g := 1) (i := 0) (by omega) (by rw [M0]; simp)
    rw [one_mul] at k
    exact r2.trans k
  have r4 : (fac a b c W.col).Reachable (a * c) (a * b) :=
    r3.trans (W.rs I (g := a) (s := b) (i := 1) (by omega) (by rw [M1]; simp) (Or.inl rfl)
      (by rw [t1]; exact I.bc))
  have r5 : (fac a b c W.col).Reachable (a * c) (b * a * b) := by
    have k := W.ra I (g := a * b) (i := 1) (by omega) (by rw [M1]; simp)
    rw [braid] at k
    exact r4.trans k
  have r6 : (fac a b c W.col).Reachable (a * c) (b * a) := by
    have k := single (2 * l - 1) (by omega) (b * a) (by rw [Ma, ta])
    rw [ta] at k
    exact r5.trans k.symm
  have r7 : (fac a b c W.col).Reachable (a * c) b := by
    have k := W.ra I (g := b) (i := 0) (by omega) (by rw [M0]; simp)
    exact r6.trans k.symm
  have r8 : (fac a b c W.col).Reachable (a * c) (c * b) := by
    obtain ⟨z, hz, k1, k2, k3⟩ := W.arc I hb hc xb xc (i := 0) (by omega) (y := b) (s := c)
      (by rw [M0]; simp) (Or.inr rfl) (by rw [t0]; exact I.bc.symm)
    rw [M0] at hz k3
    rcases hz with rfl | rfl | rfl | rfl
    · exfalso
      rcases k3 with k3 | k3
      · exact I.bc (by rw [← hc2 b, ← k3, one_mul])
      · exact k3 (by simp)
    · exact absurd k2 (units_ne _)
    · rw [xb, xc] at k2; exact absurd k2 (by decide)
    · exact r7.trans k1
  have r9 : (fac a b c W.col).Reachable (a * c) (c * b * a) :=
    r8.trans (W.ra I (g := c * b) (i := 0) (by omega) (by rw [M0]; simp))
  have r10 : (fac a b c W.col).Reachable (a * c) (c * b * a * c) := by
    have k := single (2 * l) (by omega) (c * b * a) (by rw [Mb, tb])
    rw [tb] at k
    exact r9.trans k
  -- the second face
  have s1 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * b) := by
    have k := W.ra I (g := x₀ a b c * b) (i := l) (by omega) (by rw [Ml]; simp)
    rw [e2] at k
    exact r10.trans k.symm
  have s2' : (fac a b c W.col).Reachable (a * c) (x₀ a b c * c * b) := by
    obtain ⟨z, hz, k1, k2, k3⟩ := W.arc I hb hc xb xc (i := l) (by omega) (y := x₀ a b c * b) (s := c)
      (by rw [Ml]; simp) (Or.inr rfl) (by rw [tl]; exact I.bc.symm)
    rw [Ml] at hz k3
    rcases hz with rfl | rfl | rfl | rfl
    · exfalso
      rcases k3 with k3 | k3
      · refine I.bc ?_
        have := mul_left_cancel ((mul_one _).trans (k3.trans (mul_assoc _ _ _)))
        rw [← hc2 b, ← this, one_mul]
      · exact k3 (by simp)
    · exact absurd k2 (units_ne _)
    · rw [map_mul, map_mul, xx, xb, xc] at k2; exact absurd k2 (by decide)
    · exact s1.trans k1
  have s3 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * c * b * a) :=
    s2'.trans (W.ra I (i := l) (by omega) (by rw [Ml]; simp))
  have s4 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * c * b * a * b) := by
    have k := single (2 * l + 1) (by omega) (x₀ a b c * c * b * a) (by rw [Mc, tc])
    rw [tc] at k
    exact s3.trans k
  have s5 : (fac a b c W.col).Reachable (a * c) (a * b * c) := by
    have k := W.ra I (g := a * b * c) (i := 1) (by omega) (by rw [M1]; simp)
    rw [show a * b * c * a = x₀ a b c * c * b * a * b by rw [← e4]; exact braid' _] at k
    exact s4.trans k.symm
  have s6 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * c * a) := by
    have k := W.rs I (g := a * b * c) (s := b) (i := 1) (by omega) (by rw [M1]; simp) (Or.inl rfl)
      (by rw [t1]; exact I.bc)
    rw [← e1] at k
    exact s5.trans k
  have s7 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * c) := by
    have k := W.ra I (g := x₀ a b c * c) (i := l) (by omega) (by rw [Ml]; simp)
    exact s6.trans k.symm
  have s8 : (fac a b c W.col).Reachable (a * c) (x₀ a b c) := by
    have k := W.rs I (g := x₀ a b c) (s := c) (i := l) (by omega) (by rw [Ml]; simp) (Or.inr rfl)
      (by rw [tl]; exact I.bc.symm)
    exact s7.trans k.symm
  -- round the point `aD`
  have s9 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * c * a * c) := by
    obtain ⟨z, hz, k1, k2, k3⟩ := W.arc I hb hc xb xc (i := 1) (by omega) (y := a * c) (s := b)
      (by rw [M1]; simp) (Or.inl rfl) (by rw [t1]; exact I.bc)
    rw [M1] at hz k3
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd k2 (units_ne _)
    · exfalso
      rcases k3 with k3 | k3
      · refine I.bc ?_
        have := mul_left_cancel ((mul_one _).trans (k3.trans (mul_assoc _ _ _)))
        have h5 := hb2 c
        rw [← this, one_mul] at h5
        exact h5
      · exact k3 (by simp)
    · rw [map_mul, map_mul, xa, xb, xc] at k2; exact absurd k2 (by decide)
    · exfalso
      rcases k3 with k3 | k3
      · exact hbc (mul_left_cancel (by rw [← mul_assoc, ← mul_assoc]; exact k3))
      · exact k3 (by rw [← e1]; simp)
    · rw [map_mul, map_mul, map_mul, xx, xa, xc] at k2; exact absurd k2 (by decide)
    · exact k1
  intro i hi g hg
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [L0] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption
  · rw [L1] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | rfl
  · rw [Ll h3] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption
  · rw [La h3] at hg
    rcases hg with rfl | rfl <;> assumption
  · rw [Lb h3] at hg
    rcases hg with rfl | rfl <;> assumption
  · rw [Lc h3] at hg
    rcases hg with rfl | rfl <;> assumption

/-- **One cycle** passes through all the points. -/
theorem connected [Finite G] {D : Subgroup G} (hb : b ∈ D) (hc : c ∈ D) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (hbc : b * c ≠ c * b)
    (W : Tog a b c D (Ls a b c l) (lt b c l) (pts a b c l) (2 * l + 2)) :
    ∀ i < 2 * l + 2, ∀ g ∈ Ls a b c l i, (fac a b c W.col).Reachable (a * c) g := by
  obtain ⟨ha2, hb2, hc2⟩ := s2 I
  have e1 := x_ca I
  have e2 := x_ba I hr
  have e3 := pow_last I hl h3
  have e4 := x_cab I
  have braid' : ∀ g : G, g * a * b * a = g * b * a * b := fun g => by
    simpa only [mul_assoc] using congrArg (g * ·) braid
  have xx : χ (x₀ a b c) = 1 := by simp [x₀, xa, xb, xc]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have hne' : (-1 : ℤˣ) ≠ 1 := by decide
  -- a point that loses one edge
  have single : ∀ i < 2 * l + 2, ∀ y, Ls a b c l i = {y, y * lt b c l i} →
      (fac a b c W.col).Reachable y (y * lt b c l i) := by
    intro i hi y hy
    obtain ⟨s, hs, hst⟩ : ∃ s, (s = b ∨ s = c) ∧ s ≠ lt b c l i := by
      rcases W.letter i with h | h <;> rw [h]
      exacts [⟨c, Or.inr rfl, I.bc.symm⟩, ⟨b, Or.inl rfl, I.bc⟩]
    obtain ⟨z, hz, h1, h2, -⟩ := W.arc I hb hc xb xc hi (y := y) (by rw [hy]; exact Or.inl rfl) hs hst
    rw [hy] at hz
    rcases hz with rfl | rfl
    · exact absurd h2 (units_ne _)
    · exact h1
  have t0 : lt b c l 0 = b := by rw [lt, ite_eq_left (by omega)]
  have t1 : lt b c l 1 = c := by rw [lt, ite_eq_right (by omega)]
  have tl : lt b c l l = b := by rw [lt, ite_eq_left (by omega)]
  have ta : lt b c l (2 * l - 1) = b := by rw [lt, ite_eq_left (by omega)]
  have tb : lt b c l (2 * l) = c := by rw [lt, ite_eq_right (by omega)]
  have tc : lt b c l (2 * l + 1) = b := by rw [lt, ite_eq_left (by omega)]
  have tF : ∀ i, 2 ≤ i → i < l → lt b c l i = c := fun i h h' => by rw [lt, ite_eq_right (by omega)]
  have tG : ∀ j, 1 ≤ j → j + 1 < l → lt b c l (l + j) = c := fun i h h' => by
    rw [lt, ite_eq_right (by omega)]
  -- the first face
  have F : ∀ i, 1 ≤ i → i < l → (fac a b c W.col).Reachable (a * c) ((a * c) ^ i) := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base => intro _; rw [pow_one]
    | succ i h1 ih =>
      intro hi
      have k1 := W.ra I (g := (a * c) ^ (i + 1) * c) (i := i + 1) (by omega)
        (by rw [LF (by omega) hi]; exact Or.inr rfl)
      have k2 := pow_ca I 1 i
      rw [one_mul, one_mul] at k2
      rw [k2] at k1
      have k3 := single (i + 1) (by omega) ((a * c) ^ (i + 1)) (by
        rw [LF (by omega) hi, tF _ (by omega) hi])
      rw [tF _ (by omega) hi] at k3
      exact ((ih (by omega)).trans k1.symm).trans k3.symm
  have F' : ∀ i, 2 ≤ i → i < l → (fac a b c W.col).Reachable (a * c) ((a * c) ^ i * c) := by
    intro i h1 hi
    have k3 := single i (by omega) ((a * c) ^ i) (by rw [LF (by omega) hi, tF _ (by omega) hi])
    rw [tF _ (by omega) hi] at k3
    exact (F i (by omega) hi).trans k3
  have mid := middle I hr braid hl h3 hb hc xa xb xc hbc W (fun _ _ => rfl) (F (l - 1) (by omega) (by omega))
  have s8 := mid l (by omega) (x₀ a b c) (by rw [Ll h3]; simp)
  have Gf : ∀ j, j + 1 < l → (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, mul_one]; exact s8
    | succ j ih =>
      intro hj
      have k1 : (fac a b c W.col).Reachable (x₀ a b c * (a * c) ^ j)
          (x₀ a b c * (a * c) ^ j * a) := by
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · exact W.ra I (i := l) (by omega) (by rw [Ll h3]; simp)
        · exact W.ra I (i := l + j) (by omega) (by rw [LG h0 (by omega)]; simp)
      rw [pow_a I] at k1
      have k3 := single (l + (j + 1)) (by omega) (x₀ a b c * (a * c) ^ (j + 1)) (by
        rw [LG (by omega) hj, tG _ (by omega) hj])
      rw [tG _ (by omega) hj] at k3
      exact ((ih (by omega)).trans k1).trans k3.symm
  intro i hi g hg
  rcases kinds h3 hi with h | h | ⟨h, h'⟩ | h | ⟨j, h, h', rfl⟩ | h | h | h
  · exact mid i (by omega) g hg
  · exact mid i (by omega) g hg
  · rw [LF h h'] at hg
    rcases hg with rfl | rfl
    exacts [F i (by omega) h', F' i h h']
  · exact mid i (by omega) g hg
  · have k3 := single (l + j) hi (x₀ a b c * (a * c) ^ j) (by rw [LG h h', tG _ h h'])
    rw [tG _ h h'] at k3
    rw [LG h h'] at hg
    rcases hg with rfl | rfl
    exacts [Gf j h', (Gf j h').trans k3]
  all_goals exact mid i (by omega) g hg

end

end TwoFaces
