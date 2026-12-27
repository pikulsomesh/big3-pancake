import NoChainLarge.Lists

/-! A shortest cycle whose turns have a large sum is a local geodesic (`NO_CHAIN_LARGE.md`). -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- More than `M` hexagons, and the sum of the turns is at least `τ (L - 8)`, where `2 L` is the
number of nodes. -/
def Big (c : G) (τ M : ℕ) (l : List (Nd a b D)) : Prop :=
  2 * M < l.length ∧ τ * l.length ≤ 2 * cs c l + 16 * τ

/-- `C` is a shortest cycle with a large sum of turns; all cycles with at most `M` hexagons
have a small sum. -/
structure Shortest (c : G) (τ M : ℕ) (C : List (Nd a b D)) : Prop where
  nc : NC C
  big : Big c τ M C
  min : ∀ l : List (Nd a b D), NC l → Big c τ M l → C.length ≤ l.length
  small : ∀ l : List (Nd a b D), NC l → l.length ≤ 2 * M → cs c l ≤ M * l.length
  hM : 0 < M
  hτ : 34 * M ≤ τ
  long' : 40 ≤ C.length

section
variable [Finite G] (H : Pts a b c D) {τ M : ℕ} {C : List (Nd a b D)} (S : Shortest c τ M C)
include H S

/-- **There are no short chords.** -/
lemma no_chord {A B X : List (Nd a b D)} {u w : Nd a b D} (hr : C ~r u :: (A ++ w :: B))
    (hX : Seg Ed u X w) (hn : X.Nodup) (hd : ∀ v ∈ X, v ∉ C) (h8 : X.length + 1 ≤ 8)
    (hA : X.length < A.length) (hB : X.length < B.length) : False := by
  obtain ⟨h1, h2, h3⟩ := split H (S.nc.rot hr) hX hn (fun v hv h => hd v hv (hr.mem_iff.2 h))
    (by omega) (by omega)
  have hl := hr.perm.length_eq
  have h0 := S.big.2
  rw [← cs_rot hr] at h3
  have k1 : ∀ l : List (Nd a b D), NC l → l.length < C.length →
      (l.length ≤ 2 * M ∧ cs c l ≤ M * l.length) ∨ 2 * cs c l + 16 * τ < τ * l.length := by
    intro l h h'
    by_cases hs : l.length ≤ 2 * M
    · exact Or.inl ⟨hs, S.small l h hs⟩
    · refine Or.inr ?_
      by_contra hc
      exact absurd (S.min l h ⟨not_le.1 hs, not_lt.1 hc⟩) (by omega)
  have l1 : (u :: (A ++ w :: X.reverse)).length = A.length + X.length + 2 := by simp; omega
  have l2 : (u :: (X ++ w :: B)).length = B.length + X.length + 2 := by simp; omega
  have l0 : C.length = A.length + B.length + 2 := by rw [hl]; simp; omega
  have q1 := k1 _ h1 (by rw [l1]; omega)
  have q2 := k1 _ h2 (by rw [l2]; omega)
  rw [l1] at q1
  rw [l2] at q2
  generalize cs c (u :: (A ++ w :: X.reverse)) = s1 at *
  generalize cs c (u :: (X ++ w :: B)) = s2 at *
  have hM := S.hM
  have hτ := S.hτ
  have hlong := S.long'
  rw [l0] at h0 hlong
  generalize A.length = α at *
  generalize B.length = β at *
  generalize X.length = x at *
  generalize cs c C = s0 at *
  -- one small and one large cycle
  have mix : ∀ α β s1 s2 : ℕ, x < α → s0 ≤ s1 + s2 → τ * (α + β + 2) ≤ 2 * s0 + 16 * τ →
      s1 ≤ M * (α + x + 2) → 2 * s2 + 16 * τ < τ * (β + x + 2) → False := by
    intro α β s1 s2 h1 h2 h3 h4 h5
    have e1 : τ * (α + x + 2) ≤ τ * (17 * (α - x)) := Nat.mul_le_mul_left _ (by omega)
    have e2 : 34 * M * (α + x + 2) ≤ τ * (α + x + 2) := Nat.mul_le_mul_right _ hτ
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h1
    rw [show x + d + 1 - x = d + 1 by omega] at e1
    nlinarith
  rcases q1 with ⟨-, q1⟩ | q1 <;> rcases q2 with ⟨-, q2⟩ | q2
  · have e2 : 34 * M * (α + β + 2 - 16) ≤ τ * (α + β + 2 - 16) := Nat.mul_le_mul_right _ hτ
    obtain ⟨d, hd⟩ : ∃ d, α + β + 2 = d + 40 := ⟨α + β + 2 - 40, by omega⟩
    rw [hd] at e2 h0
    rw [show d + 40 - 16 = d + 24 by omega] at e2
    have e3 : M * (α + x + 2) + M * (β + x + 2) ≤ M * (d + 56) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · exact mix α β s1 s2 hA h3 h0 q1 q2
  · exact mix β α s2 s1 hB (by omega) (by rw [show β + α + 2 = α + β + 2 by omega]; exact h0) q2 q1
  · have e : τ * (α + x + 2) + τ * (β + x + 2) ≤ τ * (α + β + 2) + τ * 16 := by
      rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega

end

/-! ### The nodes of a cycle, numbered by integers -/

/-- The node number `i`. -/
def nu (C : List (Nd a b D)) (hC : 0 < C.length) (i : ℤ) : Nd a b D :=
  C[(i % C.length).toNat]'(by
    have := Int.emod_lt_of_pos i (b := C.length) (by omega)
    have := Int.emod_nonneg i (b := C.length) (by omega)
    omega)

section
variable {C : List (Nd a b D)} (hC : 0 < C.length)

lemma nu_mem (i : ℤ) : nu C hC i ∈ C := List.getElem_mem _

lemma nu_nat {i : ℕ} (hi : i < C.length) : nu C hC i = C[i] := by
  have h : ((i : ℤ) % C.length).toNat = i := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  simp only [nu, h]

lemma nu_dvd {i j : ℤ} (h : (C.length : ℤ) ∣ i - j) : nu C hC i = nu C hC j := by
  have h : i % C.length = j % C.length := (Int.modEq_iff_dvd.2 h).symm
  simp only [nu, h]

lemma nu_inj (hn : C.Nodup) {i j : ℤ} (h : nu C hC i = nu C hC j) : (C.length : ℤ) ∣ i - j := by
  have h1 := (List.Nodup.getElem_inj_iff hn).1 h
  have := Int.emod_nonneg i (b := C.length) (by omega)
  have := Int.emod_nonneg j (b := C.length) (by omega)
  exact Int.ModEq.dvd (show j % C.length = i % C.length by omega)

lemma nu_add (hn : C.Nodup) {i j : ℤ} (h : nu C hC i = nu C hC j) (s : ℤ) :
    nu C hC (i + s) = nu C hC (j + s) :=
  nu_dvd hC (by have := nu_inj hC hn h; rwa [show i + s - (j + s) = i - j by ring])

lemma mem_nu {v : Nd a b D} (h : v ∈ C) : ∃ i, v = nu C hC i := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, (nu_nat hC hi).symm⟩

lemma nu_rot {n : ℕ} {l : List (Nd a b D)} (h : C.rotate n = l) {t : ℕ} (ht : t < l.length) :
    l[t] = nu C hC (n + t) := by
  subst h
  rw [List.getElem_rotate]
  have : (((n : ℤ) + t) % C.length).toNat = (t + n) % C.length := by
    rw [add_comm]; norm_cast
  simp only [nu, this]

end

lemma dup_split {α : Type*} {l : List α} (h : ¬ l.Nodup) : ∃ A v B E, l = A ++ v :: (B ++ v :: E) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x ∈ l
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      exact ⟨[], x, s, t, rfl⟩
    · obtain ⟨A, v, B, E, rfl⟩ := ih fun h' => h (List.nodup_cons.2 ⟨hx, h'⟩)
      exact ⟨x :: A, v, B, E, rfl⟩

lemma seg_app {α : Type*} {R : α → α → Prop} {x y z : α} {A B : List α} :
    Seg R x (A ++ z :: B) y ↔ Seg R x A z ∧ Seg R z B y := by
  induction A generalizing x with
  | nil => simp
  | cons w A ih => simp [ih, and_assoc]

section
variable [Finite G] (H : Pts a b c D) {τ M : ℕ} {C : List (Nd a b D)} (S : Shortest c τ M C)
  (hC : 0 < C.length)
include H S

/-- **The cycle is a local geodesic**: a path of at most 8 edges between two of its nodes is not
shorter than the way on the cycle. -/
theorem iso {X : List (Nd a b D)} : ∀ {i j : ℤ}, X.length + 1 ≤ 8 →
    Seg Ed (nu C hC i) X (nu C hC j) →
    ∃ s : ℤ, s.natAbs ≤ X.length + 1 ∧ nu C hC j = nu C hC (i + s) := by
  have nd := S.nc.nd
  induction h : X.length using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  subst h
  intro i j h8 hX
  by_cases h1 : ∃ v ∈ X, v ∈ C
  · obtain ⟨v, hv, hvC⟩ := h1
    obtain ⟨X₁, X₂, rfl⟩ := List.append_of_mem hv
    obtain ⟨k, rfl⟩ := mem_nu hC hvC
    rw [seg_app] at hX
    simp only [List.length_append, List.length_cons] at h8 ih ⊢
    obtain ⟨s, hs, e⟩ := ih _ (by omega) rfl (by omega) hX.1
    obtain ⟨t, ht, e'⟩ := ih _ (by omega) rfl (by omega) hX.2
    exact ⟨s + t, by omega, by rw [e', nu_add hC nd e, add_assoc]⟩
  push Not at h1
  by_cases h2 : X.Nodup
  swap
  · obtain ⟨A, v, B, E, rfl⟩ := dup_split h2
    rw [seg_app, seg_app] at hX
    simp only [List.length_append, List.length_cons] at h8 ih ⊢
    obtain ⟨s, hs, e⟩ := ih (A ++ v :: E).length (by simp) rfl (by simp; omega)
      (seg_app.2 ⟨hX.1, hX.2.2⟩)
    exact ⟨s, by simp at hs; omega, e⟩
  by_cases h3 : nu C hC i = nu C hC j
  · exact ⟨0, by simp, by rw [add_zero, h3]⟩
  obtain ⟨A, B, hr⟩ := exists_rot (nu_mem hC i) (nu_mem hC j) h3
  have hl := hr.perm.length_eq
  simp only [List.length_append, List.length_cons] at hl
  obtain ⟨n, hn⟩ := id hr
  have e1 := nu_rot hC hn (t := 0) (by simp)
  have e2 := nu_rot hC hn (t := A.length + 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_append_right (le_refl _),
    Nat.sub_self] at e1 e2
  rcases (by
    by_contra hcon
    push Not at hcon
    exact no_chord H S hr hX h2 h1 h8 hcon.1 hcon.2 : A.length ≤ X.length ∨ B.length ≤ X.length)
    with h | h
  · refine ⟨A.length + 1, by omega, ?_⟩
    rw [e2, nu_add hC nd e1]; push_cast; ring_nf
  · refine ⟨-(B.length + 1), by omega, ?_⟩
    rw [e2, nu_add hC nd e1]
    exact nu_dvd hC ⟨1, by push_cast; omega⟩

end

end NoChainLarge
