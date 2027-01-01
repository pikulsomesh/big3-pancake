import TwoFaces.Mod

/-! Two faces that meet in two further points (`TWO_FACES.md`, Theorem 3). -/

namespace TwoFaces

universe u

open HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- The touched elements at the point of index `i`, when points may coincide. -/
def Ps {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (l i : ℕ) : Set G :=
  {g | ∃ j < 2 * l + 2, ((pts a b c l i : G) : G ⧸ D) = pts a b c l j ∧ g ∈ Ls a b c l j}

/-- The points of the two faces coincide only in two pairs, in the same order on both faces. -/
structure TwoMeet {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (l i₁ i₂ j₁ j₂ : ℕ) : Prop where
  i1 : 2 ≤ i₁
  i12 : i₁ < i₂
  i2 : i₂ < l
  j1 : 1 ≤ j₁
  j12 : j₁ < j₂
  j2 : j₂ + 1 < l
  m1 : ((pts a b c l i₁ : G) : G ⧸ D) = pts a b c l (l + j₁)
  m2 : ((pts a b c l i₂ : G) : G ⧸ D) = pts a b c l (l + j₂)
  only : ∀ i < 2 * l + 2, ∀ j < 2 * l + 2, i < j → ((pts a b c l i : G) : G ⧸ D) = pts a b c l j →
    (i = i₁ ∧ j = l + j₁) ∨ (i = i₂ ∧ j = l + j₂)

section
variable {G : Type u} [Group G] {a b c : G} {l i₁ i₂ j₁ j₂ : ℕ} {D : Subgroup G}
  (M : TwoMeet a b c D l i₁ i₂ j₁ j₂)
include M

/-- Equal points have equal indices or are one of the two pairs. -/
lemma TwoMeet.cases {i j : ℕ} (hi : i < 2 * l + 2) (hj : j < 2 * l + 2)
    (h : ((pts a b c l i : G) : G ⧸ D) = pts a b c l j) : i = j ∨
      (i = i₁ ∧ j = l + j₁) ∨ (i = i₂ ∧ j = l + j₂) ∨ (j = i₁ ∧ i = l + j₁) ∨ (j = i₂ ∧ i = l + j₂) := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := M.only i hi j hj h1 h; tauto
  · exact Or.inl h1
  · have := M.only j hj i hi h1 h.symm; tauto

lemma TwoMeet.ps_one {i : ℕ} (hi : i < 2 * l + 2) (h : i ≠ i₁) (h' : i ≠ i₂) (h'' : i ≠ l + j₁)
    (h3 : i ≠ l + j₂) : Ps a b c D l i = Ls a b c l i := by
  ext g
  constructor
  · rintro ⟨j, hj, h4, hg⟩
    rcases M.cases hi hj h4 with rfl | h5 | h5 | h5 | h5
    · exact hg
    all_goals omega
  · exact fun hg => ⟨i, hi, rfl, hg⟩

omit M in
lemma ps_congr {i j : ℕ} (h : ((pts a b c l i : G) : G ⧸ D) = pts a b c l j) :
    Ps a b c D l i = Ps a b c D l j := by
  ext g; simp only [Ps, h]

omit M in
lemma ps_two {i j : ℕ} (hi : 2 ≤ i) (hi' : i < l) (hj : 1 ≤ j) (hj' : j + 1 < l)
    (hm : ((pts a b c l i : G) : G ⧸ D) = pts a b c l (l + j))
    (ho : ∀ k < 2 * l + 2, ((pts a b c l i : G) : G ⧸ D) = pts a b c l k → k = i ∨ k = l + j) :
    Ps a b c D l i = {(a * c) ^ i, (a * c) ^ i * c, x₀ a b c * (a * c) ^ j, x₀ a b c * (a * c) ^ j * c} := by
  ext g
  constructor
  · rintro ⟨k, hk, h4, hg⟩
    rcases ho k hk h4 with rfl | rfl
    · rw [LF hi hi'] at hg
      rcases hg with rfl | rfl <;> simp
    · rw [LG hj hj'] at hg
      rcases hg with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨i, by omega, rfl, by rw [LF hi hi']; simp⟩
    · exact ⟨i, by omega, rfl, by rw [LF hi hi']; simp⟩
    · exact ⟨l + j, by omega, hm, by rw [LG hj hj']; simp⟩
    · exact ⟨l + j, by omega, hm, by rw [LG hj hj']; simp⟩

variable (I : Invs a b c) (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b))
  (braid : a * b * a = b * a * b) (hl : (a * c) ^ l = 1)
include I hr braid hl

theorem TwoMeet.tog (hb : b ∈ D) (hc : c ∈ D) :
    Tog a b c D (Ps a b c D l) (lt b c l) (pts a b c l) (2 * l + 2) := by
  have h3 : 3 ≤ l := by have := M.i1; have := M.i12; have := M.i2; omega
  obtain ⟨h1, h2, h4, h5, h6⟩ := fields I hr braid hl h3 hb hc
  have := M.i1; have := M.i12; have := M.i2; have := M.j1; have := M.j12; have := M.j2
  have ht : ∀ i < 2 * l + 2, ∀ j < 2 * l + 2, ((pts a b c l i : G) : G ⧸ D) = pts a b c l j →
      lt b c l i = lt b c l j := by
    intro i hi j hj h
    rcases M.cases hi hj h with rfl | h | h | h | h
    · rfl
    all_goals
      unfold lt
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun i hi j hj h => ⟨ps_congr h, ht i hi j hj h⟩, ?_, h2, ?_, ?_, fun i hi => ?_⟩
  · rintro i hi g ⟨j, hj, h, hg⟩
    rw [h1 j hj g hg, h]
  · rintro i hi g ⟨j, hj, h, hg⟩
    exact ⟨j, hj, h, by rw [ht i hi j hj h]; exact h4 j hj g hg⟩
  · rintro i hi g ⟨j, hj, h, hg⟩
    obtain ⟨k, hk, hg'⟩ := h5 j hj g hg
    exact ⟨k, hk, k, hk, rfl, hg'⟩
  · obtain ⟨g, hg⟩ := h6 i hi
    exact ⟨g, i, hi, rfl, hg⟩

/-- **One cycle** passes through all the points: the two extra points exchange the two faces, and the
second exchange undoes the first. -/
theorem TwoMeet.connected [Finite G] (hD : D = Subgroup.closure {b, c}) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (hbc : b * c ≠ c * b)
    (W : Tog a b c D (Ps a b c D l) (lt b c l) (pts a b c l) (2 * l + 2)) :
    ∀ i < 2 * l + 2, ∀ g ∈ Ps a b c D l i, (fac a b c W.col).Reachable (a * c) g := by
  have hb : b ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hc : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have q1 := M.i1; have q2 := M.i12; have q3 := M.i2; have q4 := M.j1; have q5 := M.j12
  have q6 := M.j2
  have h3 : 3 ≤ l := by omega
  have xx : χ (x₀ a b c) = 1 := by simp [x₀, xa, xb, xc]
  have xt : ∀ i, χ ((a * c) ^ i) = 1 := fun i => by simp [xa, xc]
  have own : ∀ i < 2 * l + 2, ∀ g ∈ Ls a b c l i, g ∈ Ps a b c D l i := fun i hi g hg =>
    ⟨i, hi, rfl, hg⟩
  have tF : ∀ i, 2 ≤ i → i < l → lt b c l i = c := fun i h h' => by rw [lt, ite_eq_right (by omega)]
  have tG : ∀ j, 1 ≤ j → j + 1 < l → lt b c l (l + j) = c := fun i h h' => by
    rw [lt, ite_eq_right (by omega)]
  -- the faces are different
  have hne : ∀ i < l, ∀ j, 1 ≤ j → j + 1 < l → x₀ a b c * (a * c) ^ j ≠ (a * c) ^ i := by
    intro i hi j hj hj' h
    have e1 : x₀ a b c = (a * c) ^ (i + (l - j)) := by
      rw [pow_add, ← h, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), hl, mul_one]
    have e2 : (a * c) ^ (i + (l - j)) = (a * c) ^ ((i + (l - j)) % l) := by
      conv_lhs => rw [← Nat.mod_add_div (i + (l - j)) l, pow_add, pow_mul, hl, one_pow, mul_one]
    have hlt := Nat.mod_lt (i + (l - j)) (by omega : l > 0)
    set r := (i + (l - j)) % l
    have := M.only r (by omega) l (by omega) hlt (by
      rw [pts, ite_eq_left hlt, pts, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self,
        pow_zero, mul_one, e1, e2])
    omega
  -- a point that loses one edge
  have single : ∀ i < 2 * l + 2, ∀ y, Ps a b c D l i = {y, y * lt b c l i} →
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
  have sA : ∀ i, 2 ≤ i → i < l → i ≠ i₁ → i ≠ i₂ →
      (fac a b c W.col).Reachable ((a * c) ^ i) ((a * c) ^ i * c) := by
    intro i h h' n1 n2
    have := single i (by omega) ((a * c) ^ i) (by
      rw [M.ps_one (by omega) n1 n2 (by omega) (by omega), LF h h', tF _ h h'])
    rwa [tF _ h h'] at this
  have sB : ∀ j, 1 ≤ j → j + 1 < l → j ≠ j₁ → j ≠ j₂ →
      (fac a b c W.col).Reachable (x₀ a b c * (a * c) ^ j) (x₀ a b c * (a * c) ^ j * c) := by
    intro j h h' n1 n2
    have := single (l + j) (by omega) (x₀ a b c * (a * c) ^ j) (by
      rw [M.ps_one (by omega) (by omega) (by omega) (by omega) (by omega), LG h h', tG _ h h'])
    rwa [tG _ h h'] at this
  -- a common point exchanges the faces
  have sw : ∀ i j, 2 ≤ i → i < l → 1 ≤ j → j + 1 < l →
      ((pts a b c l i : G) : G ⧸ D) = pts a b c l (l + j) →
      (∀ k < 2 * l + 2, ((pts a b c l i : G) : G ⧸ D) = pts a b c l k → k = i ∨ k = l + j) →
      (fac a b c W.col).Reachable ((a * c) ^ i) (x₀ a b c * (a * c) ^ j * c) ∧
      (fac a b c W.col).Reachable (x₀ a b c * (a * c) ^ j) ((a * c) ^ i * c) := by
    intro i j hi hi' hj hj' hm ho
    have hP := ps_two hi hi' hj hj' hm ho
    have t := tF i hi hi'
    have k1 := W.swap I hD xb xc (i := i) (by omega) (y := (a * c) ^ i) (y' := x₀ a b c * (a * c) ^ j)
      (by rw [hP, t]) (hne i hi' j hj hj') (by rw [map_mul, xx, xt, xt, one_mul])
    have k2 := W.swap I hD xb xc (i := i) (by omega) (y := x₀ a b c * (a * c) ^ j) (y' := (a * c) ^ i)
      (by rw [hP, t]; ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
      (hne i hi' j hj hj').symm (by rw [map_mul, xx, xt, xt, one_mul])
    rw [t] at k1 k2
    exact ⟨k1, k2⟩
  obtain ⟨u1, u2⟩ := sw i₁ j₁ q1 (by omega) q4 (by omega) M.m1 fun k hk h => by
    rcases M.cases (by omega) hk h with h | h | h | h | h <;> omega
  obtain ⟨v1, v2⟩ := sw i₂ j₂ (by omega) q3 (by omega) q6 M.m2 fun k hk h => by
    rcases M.cases (by omega) hk h with h | h | h | h | h <;> omega
  -- the `a`-edges
  have eA : ∀ i, 1 ≤ i → i + 1 < l →
      (fac a b c W.col).Reachable ((a * c) ^ i) ((a * c) ^ (i + 1) * c) := by
    intro i h h'
    have k := W.ra I (g := (a * c) ^ (i + 1) * c) (i := i + 1) (by omega)
      (own _ (by omega) _ (by rw [LF (by omega) h']; exact Or.inr rfl))
    have k2 := pow_ca I 1 i
    rw [one_mul, one_mul] at k2
    rw [k2] at k
    exact k.symm
  have eB : ∀ j, j + 2 < l →
      (fac a b c W.col).Reachable (x₀ a b c * (a * c) ^ j) (x₀ a b c * (a * c) ^ (j + 1) * c) := by
    intro j h
    have k := W.ra I (g := x₀ a b c * (a * c) ^ (j + 1) * c) (i := l + (j + 1)) (by omega)
      (own _ (by omega) _ (by rw [LG (by omega) (by omega)]; exact Or.inr rfl))
    rw [pow_ca I] at k
    exact k.symm
  -- along a face without common points
  have lA : ∀ p, 1 ≤ p → (fac a b c W.col).Reachable (a * c) ((a * c) ^ p) → ∀ q, p ≤ q → q < l →
      (∀ i, p < i → i ≤ q → i ≠ i₁ ∧ i ≠ i₂) → (fac a b c W.col).Reachable (a * c) ((a * c) ^ q) := by
    intro p hp h q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ _ => h
    | succ q hq ih =>
      intro hql hn
      obtain ⟨n1, n2⟩ := hn (q + 1) (by omega) le_rfl
      exact ((ih (by omega) fun i h h' => hn i h (by omega)).trans (eA q (by omega) hql)).trans
        (sA (q + 1) (by omega) hql n1 n2).symm
  have lB : ∀ p, (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ p) → ∀ q, p ≤ q →
      q + 1 < l → (∀ i, p < i → i ≤ q → i ≠ j₁ ∧ i ≠ j₂) →
      (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ q) := by
    intro p h q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ _ => h
    | succ q hq ih =>
      intro hql hn
      obtain ⟨n1, n2⟩ := hn (q + 1) (by omega) le_rfl
      exact ((ih (by omega) fun i h h' => hn i h (by omega)).trans (eB q (by omega))).trans
        (sB (q + 1) (by omega) hql n1 n2).symm
  -- the walk
  have A0 : ∀ i, 1 ≤ i → i < i₁ → (fac a b c W.col).Reachable (a * c) ((a * c) ^ i) := fun i h h' =>
    lA 1 le_rfl (by rw [pow_one]) i h (by omega) fun k _ _ => by omega
  have w1 : (fac a b c W.col).Reachable (a * c) ((a * c) ^ i₁ * c) := by
    have := (A0 (i₁ - 1) (by omega) (by omega)).trans (eA (i₁ - 1) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  have B1 : ∀ j, j₁ ≤ j → j < j₂ → (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j) :=
    fun j h h' => lB j₁ (w1.trans u2.symm) j h (by omega) fun k _ _ => by omega
  have w2 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j₂ * c) := by
    have := (B1 (j₂ - 1) (by omega) (by omega)).trans (eB (j₂ - 1) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  have A2 : ∀ i, i₂ ≤ i → i < l → (fac a b c W.col).Reachable (a * c) ((a * c) ^ i) := fun i h h' =>
    lA i₂ (by omega) (w2.trans v1.symm) i h h' fun k _ _ => by omega
  have mid := middle I hr braid hl h3 hb hc xa xb xc hbc W
    (fun i hi => M.ps_one (by omega) (by omega) (by omega) (by omega) (by omega))
    (A2 (l - 1) (by omega) (by omega))
  have B0 : ∀ j, j < j₁ → (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j) := fun j h =>
    lB 0 (by rw [pow_zero, mul_one]; exact mid l (by omega) _ (by rw [Ll h3]; simp)) j (by omega)
      (by omega) fun k _ _ => by omega
  have w3 : (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j₁ * c) := by
    have := (B0 (j₁ - 1) (by omega)).trans (eB (j₁ - 1) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  have A1 : ∀ i, i₁ ≤ i → i < i₂ → (fac a b c W.col).Reachable (a * c) ((a * c) ^ i) := fun i h h' =>
    lA i₁ (by omega) (w3.trans u1.symm) i h (by omega) fun k _ _ => by omega
  have w4 : (fac a b c W.col).Reachable (a * c) ((a * c) ^ i₂ * c) := by
    have := (A1 (i₂ - 1) (by omega) (by omega)).trans (eA (i₂ - 1) (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at this
  have B2 : ∀ j, j₂ ≤ j → j + 1 < l → (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j) :=
    fun j h h' => lB j₂ (w4.trans v2.symm) j h h' fun k _ _ => by omega
  have A : ∀ i, 1 ≤ i → i < l → (fac a b c W.col).Reachable (a * c) ((a * c) ^ i) := fun i h h' => by
    rcases lt_or_ge i i₁ with k | k
    · exact A0 i h k
    rcases lt_or_ge i i₂ with k' | k'
    exacts [A1 i k k', A2 i k' h']
  have B : ∀ j, j + 1 < l → (fac a b c W.col).Reachable (a * c) (x₀ a b c * (a * c) ^ j) := fun j h => by
    rcases lt_or_ge j j₁ with k | k
    · exact B0 j k
    rcases lt_or_ge j j₂ with k' | k'
    exacts [B1 j k k', B2 j k' h]
  rintro i₀ - g ⟨i, hi, -, hg⟩
  rcases kinds h3 hi with h | h | ⟨h, h'⟩ | h | ⟨j, h, h', rfl⟩ | h | h | h
  · exact mid i (by omega) g hg
  · exact mid i (by omega) g hg
  · rw [LF h h'] at hg
    rcases hg with rfl | rfl
    · exact A i (by omega) h'
    · have := (A (i - 1) (by omega) (by omega)).trans (eA (i - 1) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this
  · exact mid i (by omega) g hg
  · rw [LG h h'] at hg
    rcases hg with rfl | rfl
    · exact B j h'
    · have := (B (j - 1) (by omega)).trans (eB (j - 1) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at this
  all_goals exact mid i (by omega) g hg

end

/-- **Theorem 3 of `TWO_FACES.md`.** As Theorem 2, but the `2l + 2` points are different except for two
coincidences `(ac)^i₁ D = x(ac)^j₁ D` and `(ac)^i₂ D = x(ac)^j₂ D` with `2 ≤ i₁ < i₂ < l` and
`1 ≤ j₁ < j₂ < l - 1`. Then `d ≥ 4l` is enough. -/
theorem hamilton_cycle_of_two_meet {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b))
    (hodd : Odd (Nat.card (Subgroup.closure {b, c} ⊓
      (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom : Subgroup G)))
    {l i₁ i₂ j₁ j₂ : ℕ} (hlD : (a * c) ^ l ∈ Subgroup.closure {b, c})
    (hd : 4 * l ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard)
    (M : TwoMeet a b c (Subgroup.closure {b, c}) l i₁ i₂ j₁ j₂) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have q1 := M.i1; have q2 := M.i12; have q3 := M.i2; have q4 := M.j1; have q5 := M.j12
  have q6 := M.j2
  set N := ((Finset.range (2 * l + 2)).erase (l + j₁)).erase (l + j₂) with hN
  have hNm : ∀ i, i ∈ N ↔ i ≠ l + j₂ ∧ i ≠ l + j₁ ∧ i < 2 * l + 2 := fun i => by
    rw [hN, Finset.mem_erase, Finset.mem_erase, Finset.mem_range]
  set Z := N.image fun i => ((pts a b c l i : G) : G ⧸ Subgroup.closure {b, c}) with hZ
  have hcard : Z.card = 2 * l := by
    rw [hZ, Finset.card_image_of_injOn, hN, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_range]
    · omega
    · exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
    · intro i hi j hj h
      have hi := (hNm i).1 hi
      have hj := (hNm j).1 hj
      rcases M.cases hi.2.2 hj.2.2 h with h | h | h | h | h <;> omega
  refine of_good a b c ha hb hc hab hac hbc hgen h3 hr hodd hlD (Z := Z)
    (fun p => ?_) (by rw [hcard]; exact even_two_mul l) (by omega) (by rw [hcard]; omega)
    fun {Q} _ _ a' b' c' D' χ Iq hrq brq hlq hD' ya yb yc hcq hiff => ?_
  · rw [hZ, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, ((hNm i).1 hi).2.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases k1 : i = l + j₁
      · exact ⟨i₁, (hNm _).2 ⟨by omega, by omega, by omega⟩, by rw [k1]; exact M.m1⟩
      by_cases k2 : i = l + j₂
      · exact ⟨i₂, (hNm _).2 ⟨by omega, by omega, by omega⟩, by rw [k2]; exact M.m2⟩
      exact ⟨i, (hNm _).2 ⟨k2, k1, hi⟩, rfl⟩
  have hb' : b' ∈ D' := by rw [hD']; exact Subgroup.subset_closure (by simp)
  have hc' : c' ∈ D' := by rw [hD']; exact Subgroup.subset_closure (by simp)
  have M' : TwoMeet a' b' c' D' l i₁ i₂ j₁ j₂ :=
    ⟨q1, q2, q3, q4, q5, q6, (hiff _ _).2 M.m1, (hiff _ _).2 M.m2, fun i hi j hj hij h =>
      M.only i hi j hj hij ((hiff i j).1 h)⟩
  have W := M'.tog Iq hrq brq hlq hb' hc'
  exact ⟨_, W.good Iq hD' (a' * c') (M'.connected Iq hrq brq hlq hD' ya yb yc hcq W)⟩

/-- The two relations with `a` and `b` exchanged. -/
lemma exchange {G : Type u} [Group G] {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (h3 : (a * b) ^ 3 = 1)
    (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b)) :
    (b * a) ^ 3 = 1 ∧ b * a * (c * (b * a) * c) = c * (b * a) * c * (b * a) := by
  have i2 : ∀ y : G, orderOf y = 2 → y⁻¹ = y := fun y h =>
    inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← h]; exact pow_orderOf_eq_one y)
  have e : b * a = (a * b)⁻¹ := by rw [mul_inv_rev, i2 a ha, i2 b hb]
  have e' : c * (b * a) * c = (c * (a * b) * c)⁻¹ := by
    rw [e]; simp only [mul_inv_rev, i2 c hc, mul_assoc]
  have hr' : Commute (a * b) (c * (a * b) * c) := hr
  exact ⟨by rw [e, inv_pow, h3, inv_one], by rw [e', e]; exact hr'.inv_inv.eq⟩

/-- `hamilton_cycle_of_odd_overlap` with `a` and `b` exchanged. -/
theorem hamilton_cycle_of_odd_overlap' {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b))
    (hodd : Odd (Nat.card (Subgroup.closure {a, c} ⊓
      (Subgroup.closure {a, c}).map (MulAut.conj b).toMonoidHom : Subgroup G)))
    {l : ℕ} (hl : 3 ≤ l) (hlD : (b * c) ^ l ∈ Subgroup.closure {a, c})
    (hd : 2 * (2 * l + 2) ≤
      {p : G ⧸ Subgroup.closure {a, c} | ∃ x ∈ Subgroup.closure {a, c}, p = (x * b : G)}.ncard)
    (hinj : ∀ i < 2 * l + 2, ∀ j < 2 * l + 2,
      ((pts b a c l i : G) : G ⧸ Subgroup.closure {a, c}) = (pts b a c l j : G) → i = j) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  obtain ⟨e1, e2⟩ := exchange ha hb hc h3 hr
  rw [hs] at hgen ⊢
  exact hamilton_cycle_of_odd_overlap b a c hb ha hc hab.symm hbc hac hgen e1 e2 hodd hl hlD hd hinj

/-- `hamilton_cycle_of_two_meet` with `a` and `b` exchanged. -/
theorem hamilton_cycle_of_two_meet' {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b))
    (hodd : Odd (Nat.card (Subgroup.closure {a, c} ⊓
      (Subgroup.closure {a, c}).map (MulAut.conj b).toMonoidHom : Subgroup G)))
    {l i₁ i₂ j₁ j₂ : ℕ} (hlD : (b * c) ^ l ∈ Subgroup.closure {a, c})
    (hd : 4 * l ≤
      {p : G ⧸ Subgroup.closure {a, c} | ∃ x ∈ Subgroup.closure {a, c}, p = (x * b : G)}.ncard)
    (M : TwoMeet b a c (Subgroup.closure {a, c}) l i₁ i₂ j₁ j₂) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  obtain ⟨e1, e2⟩ := exchange ha hb hc h3 hr
  rw [hs] at hgen ⊢
  exact hamilton_cycle_of_two_meet b a c hb ha hc hab.symm hbc hac hgen e1 e2 hodd hlD hd M

end TwoFaces

#print axioms TwoFaces.hamilton_cycle_of_two_meet
#print axioms TwoFaces.hamilton_cycle_of_odd_overlap'
#print axioms TwoFaces.hamilton_cycle_of_two_meet'
