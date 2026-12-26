import ShortRings.Count

/-! Rings, Lemma 1 and Lemma 2 of `lovasz/SHORT_RINGS.md`. -/

namespace ShortRings

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop Equiv

universe u
variable {G : Type u} [Group G] {a b c : G}

/-! ### Definitions -/

/-- The products `c s₀ c s₁ ⋯ c sₙ₋₁`. -/
def ringPt (c : G) (s : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => ringPt c s n * c * s n

/-- The hexagons are the cosets of `⟨a, b⟩`. -/
abbrev Hx (a b : G) := G ⧸ Subgroup.closure {a, b}

/-- A ring: a relation `c s₀ c s₁ ⋯ c sᵣ₋₁ = 1` with every `sᵢ` in `{a, b, aba}`, that visits `r`
different hexagons. Its `i`-th `c`-edge runs from `yᵢ = ringPt c s i` to `yᵢc`. -/
structure Ring (a b c : G) (r : ℕ) (s : ℕ → G) : Prop where
  pos : 0 < r
  letters : ∀ i < r, s i = a ∨ s i = b ∨ s i = a * b * a
  closed : ringPt c s r = 1
  distinct : ∀ i < r, ∀ j < r, ((ringPt c s i : G) : Hx a b) = ringPt c s j → i = j

/-- `F` is the result of toggling the ring in the 2-factor of all `c`-edges and all `x`-edges,
where `x` is `a` or `b`: `F` is a 2-factor, it leaves out the `c`-edges of the ring and no others,
and it keeps the `x`-edges of all hexagons that are not on the ring. -/
structure Toggles (a b c x : G) (r : ℕ) (s : ℕ → G) (F : SimpleGraph G) : Prop where
  factor : TwoFactor a b c F
  cEdge : ∀ g, F.Adj g (g * c) ↔ ∀ i < r, s(g, g * c) ≠ s(ringPt c s i, ringPt c s i * c)
  away : ∀ g : G, (∀ i < r, (g : Hx a b) ≠ ringPt c s i) → F.Adj g (g * x)

open Classical in
/-- The number of `sᵢ` in `{a, b}`. -/
noncomputable def shortSteps (a b : G) (r : ℕ) (s : ℕ → G) : ℕ :=
  ((Finset.range r).filter fun i => s i = a ∨ s i = b).card

open Classical in
/-- The number of `a`-edges of a step, when the loop is walked with every second edge an `a`-edge:
one for `s = a`, two for `s = aba`, three for `s = b`. -/
noncomputable def aEdges (a b s : G) : ℕ := if s = a then 1 else if s = b then 3 else 2

/-! ### One hexagon -/

/-- `a` and `b` are different, odd, and `(ab)³ = 1`. -/
structure Hexa (a b c : G) (χ : G →* ℤˣ) : Prop extends Odd3 a b c χ where
  h3 : (a * b) ^ 3 = 1

namespace Hexa
variable {χ : G →* ℤˣ} (H : Hexa a b c χ)
include H

lemma I : Invs a b c := invs H.toOdd3
lemma aa (g : G) : g * a * a = g := by rw [mul_assoc, H.a2, mul_one]
lemma bb (g : G) : g * b * b = g := by rw [mul_assoc, H.b2, mul_one]
lemma cc (g : G) : g * c * c = g := by rw [mul_assoc, H.c2, mul_one]
lemma braid : a * b * a * b = b * a := by
  have h : a * b * a * b * a * b = 1 := by
    have := H.h3; simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
  calc a * b * a * b = a * b * a * b * a * b * b * a := by rw [H.bb, H.aa]
    _ = b * a := by rw [h, one_mul]
lemma abab (g : G) : g * a * b * a * b = g * b * a := by
  simpa only [mul_assoc] using congrArg (g * ·) H.braid
lemma baba (g : G) : g * b * a * b = g * a * b * a := by
  have := H.abab (g * b)
  rw [H.bb] at this
  rw [← H.abab g, H.bb]

lemma mem {d : G} : d ∈ Subgroup.closure {a, b} ↔
    d = 1 ∨ d = a ∨ d = a * b ∨ d = a * b * a ∨ d = b * a ∨ d = b := by
  have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  constructor
  · intro hd
    have key : ∀ x, (x = 1 ∨ x = a ∨ x = a * b ∨ x = a * b * a ∨ x = b * a ∨ x = b) →
        ∀ y ∈ ({a, b} : Set G), (x * y = 1 ∨ x * y = a ∨ x * y = a * b ∨ x * y = a * b * a ∨
          x * y = b * a ∨ x * y = b) := by
      have e1 := H.aa
      have e2 := H.bb
      have e3 := H.braid
      have e4 : b * a * b = a * b * a := by simpa using H.baba 1
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl) y (rfl | rfl) <;>
        simp [H.a2, H.b2, e1, e2, e3, e4]
    induction hd using Subgroup.closure_induction_right with
    | one => simp
    | mul_right x _ y hy ih => exact key x ih y hy
    | mul_inv_cancel x _ y hy ih =>
      have : y⁻¹ = y := by
        rcases hy with rfl | rfl
        exacts [inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2]
      rw [this]; exact key x ih y hy
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [Subgroup.one_mem _, hA, mul_mem hA hB, mul_mem (mul_mem hA hB) hA, mul_mem hB hA, hB]

lemma abn1 : a * b ≠ 1 := fun h => H.ab (by
  rw [← mul_one a, ← H.b2, ← mul_assoc, h, one_mul])
lemma ban1 : b * a ≠ 1 := fun h => H.ab (by
  symm; rw [← mul_one b, ← H.a2, ← mul_assoc, h, one_mul])
lemma abba : a * b ≠ b * a := fun h => H.abn1 (by
  have h1 := H.braid
  rw [h, mul_assoc b a a, H.a2, mul_one, H.b2] at h1
  rw [h, ← h1])

end Hexa

/-! ### The left-out matching of a ring, starting from the `b`-edges -/

open Classical in
/-- The letter left out at the element `yd` of a hexagon that the ring leaves at `y` and enters at
`ys`. -/
noncomputable def tab (a b c s d : G) : G :=
  if d = 1 ∨ d = s then c else
    if s = b then b else if s = a * b * a ∧ (d = a ∨ d = a * b) then b else a

namespace Hexa
variable {χ : G →* ℤˣ} (H : Hexa a b c χ)
include H

/-- All inequalities between the six elements of the hexagon, for `simp`. -/
lemma ineq : (a ≠ 1 ∧ b ≠ 1 ∧ a * b ≠ 1 ∧ b * a ≠ 1 ∧ a * b * a ≠ 1) ∧
    (b ≠ a ∧ a * b ≠ a ∧ b * a ≠ a ∧ a * b * a ≠ a) ∧
    (a * b ≠ b ∧ b * a ≠ b ∧ a * b * a ≠ b) ∧ (b * a ≠ a * b ∧ a * b * a ≠ a * b ∧
    a * b * a ≠ b * a) := by
  have I := H.I
  refine ⟨⟨I.a1, I.b1, H.abn1, H.ban1, fun h => ?_⟩, ⟨I.ab.symm, by simpa using I.b1,
    by simpa using I.b1, fun h => ?_⟩, ⟨by simpa using I.a1, by simpa using I.a1, fun h => ?_⟩,
    H.abba.symm, by simpa using I.a1, fun h => ?_⟩
  · have := congrArg χ h
    simp [H.xa, H.xb] at this
  · have : a * b = 1 := mul_right_cancel (b := a) (by rw [h, one_mul])
    exact H.abn1 this
  · refine H.abba ?_
    calc a * b = a * b * a * a := (H.aa _).symm
      _ = b * a := by rw [h]
  · exact I.a1 (mul_right_cancel (b := b * a) (by rw [one_mul, ← mul_assoc, h]))

/-- The table is a matching inside the hexagon, away from the two ends. -/
lemma tab_inner {s d : G} (hs : s = a ∨ s = b ∨ s = a * b * a)
    (hd : d ∈ Subgroup.closure {a, b}) (h1 : d ≠ 1) (h2 : d ≠ s) :
    (tab a b c s d = a ∨ tab a b c s d = b) ∧
      tab a b c s (d * tab a b c s d) = tab a b c s d := by
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨m1, m2, m3, m4⟩, ⟨k1, k2, k3⟩, l1, l2, l3⟩ := H.ineq
  have e1 := H.aa
  have e2 := H.bb
  have e3 := H.braid
  have e4 : b * a * b = a * b * a := by simpa using H.baba 1
  rw [H.mem] at hd
  rcases hs with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (simp [tab, H.a2, H.b2, e1, e2, e3, e4, n1, n2, n3, n4, n5, m1, m2, m3, m4, k1, k2, k3, l1,
          l2, l3, n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, m1.symm, m2.symm, m3.symm, m4.symm,
          k1.symm, k2.symm, k3.symm, l1.symm, l2.symm, l3.symm])

lemma s_mem {s : G} (hs : s = a ∨ s = b ∨ s = a * b * a) : s ∈ Subgroup.closure {a, b} ∧
    s * s = 1 ∧ s ≠ 1 ∧ χ s = -1 := by
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, -⟩ := H.ineq
  refine ⟨H.mem.2 (by tauto), ?_⟩
  rcases hs with rfl | rfl | rfl
  · exact ⟨H.a2, n1, H.xa⟩
  · exact ⟨H.b2, n2, H.xb⟩
  · exact ⟨by rw [← mul_assoc, ← mul_assoc, H.aa, H.bb, H.a2], n5, by simp [H.xa, H.xb]⟩

lemma tab_c {s d : G} : tab a b c s d = c ↔ d = 1 ∨ d = s := by
  unfold tab
  split_ifs with h1 h2 h3 <;> simp_all [H.ac, H.bc]

lemma mk_mul (g : G) {d : G} (hd : d ∈ Subgroup.closure {a, b}) :
    ((g * d : G) : Hx a b) = g := QuotientGroup.mk_mul_of_mem g hd

end Hexa

namespace Ring
variable {χ : G →* ℤˣ} (H : Hexa a b c χ) {r : ℕ} {s : ℕ → G} (R : Ring a b c r s)
include H R

omit H R in
/-- The step before step `i`, cyclically. -/
def prev (r i : ℕ) : ℕ := if i = 0 then r - 1 else i - 1

omit H in
lemma prev_lt {i : ℕ} (hi : i < r) : prev r i < r := by unfold prev; split_ifs <;> omega

omit H in
lemma prev_pt {i : ℕ} (hi : i < r) : ringPt c s (prev r i + 1) = ringPt c s i := by
  unfold prev
  split_ifs with h
  · rw [Nat.sub_add_cancel R.pos, R.closed, h, ringPt]
  · rw [Nat.sub_add_cancel (by omega)]

omit H in
lemma exists_prev {j : ℕ} (hj : j < r) : ∃ i < r, prev r i = j := by
  by_cases h : j + 1 = r
  · exact ⟨0, R.pos, by simp [prev]; omega⟩
  · exact ⟨j + 1, by omega, by simp [prev]⟩

/-- The entry of the hexagon after step `i`. -/
lemma entry (i : ℕ) (hi : i < r) : ringPt c s (i + 1) * s i = ringPt c s i * c := by
  rw [ringPt, mul_assoc, (H.s_mem (R.letters i hi)).2.1, mul_one]

omit H in
lemma hex_inj {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : ((ringPt c s (i + 1) : G) : Hx a b) = ringPt c s (j + 1)) : i = j := by
  have key : ∀ i < r, ∃ i' < r, prev r i' = i ∧ ringPt c s (i + 1) = ringPt c s i' := fun i hi => by
    obtain ⟨i', h1, h2⟩ := R.exists_prev hi
    exact ⟨i', h1, h2, by rw [← h2, R.prev_pt h1]⟩
  obtain ⟨i', h1, rfl, e1⟩ := key i hi
  obtain ⟨j', h2, rfl, e2⟩ := key j hj
  rw [e1, e2] at h
  rw [R.distinct i' h1 j' h2 h]

/-- Where the ring's `c`-edges end in the hexagon after step `i`. -/
lemma cEnd {i : ℕ} (hi : i < r) {d : G} (hd : d ∈ Subgroup.closure {a, b}) :
    (∃ j < r, s(ringPt c s (i + 1) * d, ringPt c s (i + 1) * d * c) =
      s(ringPt c s j, ringPt c s j * c)) ↔ d = 1 ∨ d = s i := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · left
      have h2 : ((ringPt c s (i + 1) : G) : Hx a b) = ringPt c s (prev r j + 1) := by
        rw [R.prev_pt hj, ← h1, H.mk_mul _ hd]
      rw [← R.prev_pt hj, ← R.hex_inj hi (R.prev_lt hj) h2] at h1
      simpa using h1
    · right
      rw [← R.entry H j hj] at h1
      have h2 : ((ringPt c s (i + 1) : G) : Hx a b) = ringPt c s (j + 1) := by
        rw [← H.mk_mul (ringPt c s (i + 1)) hd, h1,
          H.mk_mul _ (H.s_mem (R.letters j hj)).1]
      obtain rfl := R.hex_inj hi hj h2
      exact mul_left_cancel h1
  · rintro (rfl | rfl)
    · by_cases h : i + 1 < r
      · exact ⟨i + 1, h, by rw [mul_one]⟩
      · refine ⟨0, R.pos, ?_⟩
        rw [mul_one, show i + 1 = r by omega, R.closed]; rfl
    · refine ⟨i, hi, ?_⟩
      rw [R.entry H i hi, H.cc]; exact Sym2.eq_swap

omit H in
lemma off_iff {g : G} : (∀ i < r, (g : Hx a b) ≠ ringPt c s i) ↔
    ∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1) := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := R.exists_prev hi
    rw [R.prev_pt hj]; exact h j hj
  · intro h i hi
    rw [← R.prev_pt hi]; exact h _ (R.prev_lt hi)

/-- A `c`-edge of the ring does not start on a hexagon that is off the ring. -/
lemma cEnd_off {g : G} (hg : ∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)) {j : ℕ} (hj : j < r) :
    s(g, g * c) ≠ s(ringPt c s j, ringPt c s j * c) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact (R.off_iff.2 hg) j hj (by rw [h1])
  · rw [← R.entry H j hj] at h1
    exact hg j hj (by rw [h1, H.mk_mul _ (H.s_mem (R.letters j hj)).1])

omit H R in
/-- Every element is off the ring or on the hexagon after a step. -/
lemma cases_hex (g : G) : (∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)) ∨
    ∃ i < r, ∃ d ∈ Subgroup.closure {a, b}, g = ringPt c s (i + 1) * d := by
  by_cases h : ∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨i, hi, h⟩ := h
    exact ⟨i, hi, _, QuotientGroup.eq.1 h.symm, by group⟩

/-- The left-out matching. -/
lemma exists_matching : ∃ col : G → G, Valid a b c col ∧
    (∀ i < r, ∀ d ∈ Subgroup.closure {a, b}, col (ringPt c s (i + 1) * d) = tab a b c (s i) d) ∧
    ∀ g : G, (∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)) → col g = a := by
  classical
  let col : G → G := fun g => if h : ∃ i, i < r ∧ (g : Hx a b) = ringPt c s (i + 1) then
    tab a b c (s h.choose) ((ringPt c s (h.choose + 1))⁻¹ * g) else a
  have c1 : ∀ i < r, ∀ d ∈ Subgroup.closure {a, b},
      col (ringPt c s (i + 1) * d) = tab a b c (s i) d := by
    intro i hi d hd
    have h : ∃ j, j < r ∧ ((ringPt c s (i + 1) * d : G) : Hx a b) = ringPt c s (j + 1) :=
      ⟨i, hi, H.mk_mul _ hd⟩
    have h1 : i = h.choose := R.hex_inj hi h.choose_spec.1 (by
      rw [← h.choose_spec.2, H.mk_mul _ hd])
    change (if h : _ then _ else _) = _
    rw [dif_pos h, ← h1, inv_mul_cancel_left]
  have c2 : ∀ g : G, (∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)) → col g = a := by
    intro g hg
    exact dif_neg fun ⟨i, hi, h⟩ => hg i hi h
  refine ⟨col, fun g => ?_, c1, c2⟩
  have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  rcases cases_hex (a := a) (b := b) (c := c) (r := r) (s := s) g with hg | ⟨i, hi, d, hd, rfl⟩
  · rw [c2 g hg]
    exact ⟨Or.inl rfl, c2 _ fun i hi => by rw [H.mk_mul _ hA]; exact hg i hi⟩
  · rw [c1 i hi d hd]
    by_cases h : d = 1 ∨ d = s i
    · rw [H.tab_c.2 h]
      refine ⟨by simp, ?_⟩
      obtain ⟨j, hj, h1⟩ := (R.cEnd H hi hd).2 h
      have e1 : col (ringPt c s j) = c := by
        have := c1 _ (R.prev_lt hj) 1 (Subgroup.one_mem _)
        rwa [mul_one, R.prev_pt hj, H.tab_c.2 (Or.inl rfl)] at this
      have e2 : col (ringPt c s j * c) = c := by
        rw [← R.entry H j hj, c1 j hj _ (H.s_mem (R.letters j hj)).1, H.tab_c.2 (Or.inr rfl)]
      rcases Sym2.eq_iff.1 h1 with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2, e2]
      · rw [h2, e1]
    · push Not at h
      obtain ⟨h1, h2⟩ := H.tab_inner (R.letters i hi) hd h.1 h.2
      refine ⟨by tauto, ?_⟩
      have h3 : d * tab a b c (s i) d ∈ Subgroup.closure {a, b} :=
        mul_mem hd (by rcases h1 with h1 | h1 <;> rw [h1] <;> assumption)
      rw [mul_assoc, c1 i hi _ h3, h2]

/-- The toggled 2-factors, by their left-out matching. -/
lemma toggles_iff {col : G → G} (hv : Valid a b c col) :
    Toggles a b c b r s (fac a b c col) ↔
    (∀ i < r, ∀ d ∈ Subgroup.closure {a, b}, col (ringPt c s (i + 1) * d) = tab a b c (s i) d) ∧
    ∀ g : G, (∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)) → col g = a := by
  have I := H.I
  have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  constructor
  · intro T
    have hc : ∀ i < r, ∀ d ∈ Subgroup.closure {a, b},
        (col (ringPt c s (i + 1) * d) = c ↔ d = 1 ∨ d = s i) := by
      intro i hi d hd
      rw [← R.cEnd H hi hd]
      have := T.cEdge (ringPt c s (i + 1) * d)
      rw [fac_iff I hv (by simp)] at this
      constructor
      · intro h
        by_contra h'
        exact this.2 (fun j hj h1 => h' ⟨j, hj, h1⟩) h.symm
      · rintro ⟨j, hj, h⟩
        by_contra h'
        exact this.1 (Ne.symm h') j hj h
    refine ⟨fun i hi => ?_, fun g hg => ?_⟩
    · set y := ringPt c s (i + 1)
      have hs := R.letters i hi
      -- the two rules: a partner has the same letter, and only the ends have the letter `c`
      have rule : ∀ d ∈ Subgroup.closure {a, b}, ∀ x, (x = a ∨ x = b) →
          col (y * d) = x → col (y * (d * x)) = x := fun d hd x hx h => by
        have := (hv (y * d)).2
        rwa [h, mul_assoc] at this
      have rest : ∀ d ∈ Subgroup.closure {a, b}, d ≠ 1 → d ≠ s i →
          (col (y * d) = a ∨ col (y * d) = b) := fun d hd h1 h2 => by
        rcases (hv (y * d)).1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rcases (hc i hi d hd).1 h with h | h
          exacts [absurd h h1, absurd h h2]
      have one : col (y * 1) = c := (hc i hi 1 (Subgroup.one_mem _)).2 (Or.inl rfl)
      have one' : col y = c := by rwa [mul_one] at one
      have two : col (y * s i) = c := (hc i hi _ (H.s_mem hs).1).2 (Or.inr rfl)
      obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨m1, m2, m3, m4⟩, ⟨k1, k2, k3⟩, l1, l2, l3⟩ := H.ineq
      have e1 := H.aa
      have e2 := H.bb
      have e3 := H.braid
      have e4 : b * a * b = a * b * a := by simpa using H.baba 1
      have mAB := mul_mem hA hB
      have mBA := mul_mem hB hA
      have mABA := mul_mem mAB hA
      have hac := I.ac
      have hbc := I.bc
      have hab := I.ab
      intro d hd
      rw [H.mem] at hd
      rcases hs with h | h | h <;> rw [h] at rest two ⊢
      · have x1 : col (y * (a * b)) = a := (rest _ mAB n3 m2).resolve_right fun h => by
          have := rule _ mAB b (by simp) h
          rw [e2, two] at this; exact hbc this.symm
        have x2 : col (y * (a * b * a)) = a := rule _ mAB a (by simp) x1
        have x3 : col (y * b) = a := (rest _ hB n2 m1).resolve_right fun h => by
          have := rule _ hB b (by simp) h
          rw [H.b2, one] at this; exact hbc this.symm
        have x4 : col (y * (b * a)) = a := rule _ hB a (by simp) x3
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [tab, *, Ne.symm]
      · have x1 : col (y * a) = b := (rest _ hA n1 m1.symm).resolve_left fun h => by
          have := rule _ hA a (by simp) h
          rw [H.a2, one] at this; exact hac this.symm
        have x2 : col (y * (a * b)) = b := rule _ hA b (by simp) x1
        have x3 : col (y * (b * a)) = b := (rest _ mBA n4 k2).resolve_left fun h => by
          have := rule _ mBA a (by simp) h
          rw [e1, two] at this; exact hac this.symm
        have x4 : col (y * (a * b * a)) = b := by rw [← e4]; exact rule _ mBA b (by simp) x3
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [tab, *, Ne.symm]
      · have x1 : col (y * a) = b := (rest _ hA n1 m4.symm).resolve_left fun h => by
          have := rule _ hA a (by simp) h
          rw [H.a2, one] at this; exact hac this.symm
        have x2 : col (y * (a * b)) = b := rule _ hA b (by simp) x1
        have x3 : col (y * b) = a := (rest _ hB n2 k3.symm).resolve_right fun h => by
          have := rule _ hB b (by simp) h
          rw [H.b2, one] at this; exact hbc this.symm
        have x4 : col (y * (b * a)) = a := rule _ hB a (by simp) x3
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [tab, *, Ne.symm]
    · have h1 := T.away g (R.off_iff.2 hg)
      have h2 := (T.cEdge g).2 fun j hj => R.cEnd_off H hg hj
      rw [fac_iff I hv (by simp)] at h1 h2
      exact ((hv g).1.resolve_right fun h => h.elim h1.symm h2.symm)
  · rintro ⟨c1, c2⟩
    refine ⟨twoFactor_fac I hv, fun g => ?_, fun g hg => ?_⟩
    · rw [fac_iff I hv (by simp)]
      rcases cases_hex (a := a) (b := b) (c := c) (r := r) (s := s) g with hg | ⟨i, hi, d, hd, rfl⟩
      · rw [c2 g hg]
        exact iff_of_true I.ac.symm fun j hj => R.cEnd_off H hg hj
      · rw [c1 i hi d hd, ne_comm, Ne, H.tab_c, ← R.cEnd H hi hd]
        push Not
        exact Iff.rfl
    · rw [fac_iff I hv (by simp), c2 g (R.off_iff.1 hg)]
      exact I.ab.symm

/-- Lemma 1, starting from the `b`-edges. -/
lemma lemma_1b : ∃! F, Toggles a b c b r s F := by
  obtain ⟨col, hv, h⟩ := R.exists_matching H
  refine ⟨_, (R.toggles_iff H hv).2 h, fun F hF => ?_⟩
  obtain ⟨col', hv', rfl⟩ := hF.factor.exists_col H.I
  have h' := (R.toggles_iff H hv').1 hF
  congr 1
  ext g
  rcases cases_hex (a := a) (b := b) (c := c) (r := r) (s := s) g with hg | ⟨i, hi, d, hd, rfl⟩
  · rw [h.2 g hg, h'.2 g hg]
  · rw [h.1 i hi d hd, h'.1 i hi d hd]

omit R in
lemma swap_hexa : Hexa b a c χ where
  a2 := H.b2
  b2 := H.a2
  c2 := H.c2
  ab := H.ab.symm
  ac := H.bc
  bc := H.ac
  xa := H.xb
  xb := H.xa
  xc := H.xc
  h3 := by
    have h1 : b * a = (a * b)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2]
    rw [h1, inv_pow, H.h3, inv_one]

lemma swap : Ring b a c r s where
  pos := R.pos
  letters i hi := by
    have e : b * a * b = a * b * a := by simpa using H.baba 1
    rw [e]; have := R.letters i hi; tauto
  closed := R.closed
  distinct i hi j hj h := R.distinct i hi j hj (by
    rw [QuotientGroup.eq] at h ⊢
    rwa [Set.pair_comm] at h)

omit H R in
lemma _root_.ShortRings.TwoFactor.swap {F : SimpleGraph G} (h : TwoFactor a b c F) :
    TwoFactor b a c F := ⟨by rw [cay, Set.insert_comm]; exact h.le, h.two⟩

omit H R in
lemma _root_.ShortRings.Toggles.swap {F : SimpleGraph G} {x : G} (h : Toggles a b c x r s F) :
    Toggles b a c x r s F where
  factor := h.factor.swap
  cEdge := h.cEdge
  away g hg := h.away g fun i hi h' => hg i hi (by
    rw [QuotientGroup.eq] at h' ⊢
    rwa [Set.pair_comm] at h')

/-- **Lemma 1** of `SHORT_RINGS.md`: toggling a ring gives a 2-factor, starting from the `a`-edges or
from the `b`-edges. More precisely there is exactly one 2-factor that leaves out the `c`-edges of
the ring and no others, and agrees with the start on all hexagons off the ring. -/
theorem lemma_1 {x : G} (hx : x = a ∨ x = b) : ∃! F, Toggles a b c x r s F := by
  rcases hx with rfl | rfl
  · obtain ⟨F, h1, h2⟩ := (R.swap H).lemma_1b (swap_hexa H)
    exact ⟨F, h1.swap, fun F' h => h2 F' h.swap⟩
  · exact R.lemma_1b H

end Ring

end ShortRings
