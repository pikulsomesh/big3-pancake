import PancakeBounds.ThreeNear8

/-!
# The counting part, near half: the count in one zone

`zone_false`: in a zone with few exceptional letters the situation `Zn` is impossible (Lemma 1 of SHORT.md).
-/

namespace Pancake.Three
open Finset Classical
section
variable {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
  {V : ℤ → Prop} {c : ℤ} {A : (ℤ → ZMod 3) → Prop}

/-- the number of letters of `Z` with the property `P` (used to bring all counts into one form) -/
noncomputable def cnt (Z : Finset ℤ) (P : ℤ → Prop) : ℕ := #(@filter ℤ P (fun _ => Classical.propDecidable _) Z)
theorem ncnt (Z : Finset ℤ) (P : ℤ → Prop) [i : DecidablePred P] : #{x ∈ Z | P x} = cnt Z P := by
  unfold cnt; congr

theorem card_four (Z T B : Finset ℤ) (f₁ f₂ f₃ f₄ : ℤ → ℤ) (h : Z ⊆ B ∪ T.image f₁ ∪ T.image f₂ ∪ T.image f₃ ∪ T.image f₄) : #Z ≤ #B + 4 * #T := by
  have h0 := card_le_card h
  have h1 := card_union_le (B ∪ T.image f₁ ∪ T.image f₂ ∪ T.image f₃) (T.image f₄)
  have h2 := card_union_le (B ∪ T.image f₁ ∪ T.image f₂) (T.image f₃)
  have h3 := card_union_le (B ∪ T.image f₁) (T.image f₂)
  have h4 := card_union_le B (T.image f₁)
  have i1 := card_image_le (s := T) (f := f₁)
  have i2 := card_image_le (s := T) (f := f₂)
  have i3 := card_image_le (s := T) (f := f₃)
  have i4 := card_image_le (s := T) (f := f₄)
  omega

/-- few letters are near exceptional ones -/
theorem nz_count (Z : Finset ℤ) (hV : ∀ x y, V x → Step p x y → y / H = x / H → y ∈ Z) (k : ℕ) :
    #{x ∈ Z | ¬ Nz H p V k x} ≤ 6 ^ k * #{x ∈ Z | ¬ V x} := by
  induction k with
  | zero => simp only [Nz, pow_zero, one_mul]; exact le_of_eq (by congr)
  | succ k ih =>
    have h := card_four {x ∈ Z | ¬ Nz H p V (k + 1) x} {x ∈ Z | ¬ Nz H p V k x} {x ∈ Z | ¬ V x} (· - 1) (· + 1) p.symm p (by
      intro x hx
      simp only [mem_filter, Nz, not_and, not_forall] at hx
      obtain ⟨h1, h2⟩ := hx
      by_cases h3 : V x
      · obtain ⟨y, h4, h5, h6⟩ := h2 h3
        have h7 : y ∈ ({x ∈ Z | ¬ Nz H p V k x} : Finset ℤ) := mem_filter.2 ⟨hV x y h3 h4 h5, h6⟩
        simp only [mem_union, mem_image]
        rcases h4 with h4 | h4 | h4 | h4
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨y, h7, by omega⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨y, h7, by omega⟩))
        · exact Or.inl (Or.inr ⟨y, h7, by simp [h4]⟩)
        · exact Or.inr ⟨y, h7, h4⟩
      · simp only [mem_union, mem_filter]
        exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h3⟩))))
    have h1 : 6 ^ (k + 1) * #{x ∈ Z | ¬ V x} = 6 * (6 ^ k * #{x ∈ Z | ¬ V x}) := by ring
    have h2 : #{x ∈ Z | ¬ V x} ≤ 6 ^ k * #{x ∈ Z | ¬ V x} := Nat.le_mul_of_pos_left _ (by positivity)
    omega

theorem Zn.mono {V' : ℤ → Prop} (hZ : Zn n H p top Gd Gd₂ Dp V c A) (h : ∀ x, V' x → V x) : Zn n H p top Gd Gd₂ Dp V' c A :=
  ⟨hZ.rules, fun x hx => hZ.clean x (h x hx), hZ.ne, fun x w hx => hZ.far x w (h x hx), fun x hx => hZ.bad x (h x hx),
    fun x x' hx hx' => hZ.bad2 x x' (h x hx) (h x' hx'), fun x hx => hZ.dp x (h x hx)⟩

/-- the first letter of the domino of `x` is this plus one -/
def dom (c x : ℤ) : ℤ := x - (x - c) % 3

theorem card_class (s c : ℤ) (l : ℕ) : #{x ∈ Ico s (s + 3 * l) | (x - c) % 3 = 0} = l := by
  have h : ({x ∈ Ico s (s + 3 * l) | (x - c) % 3 = 0} : Finset ℤ) = (range l).image (fun i : ℕ => s + (c - s) % 3 + 3 * i) := by
    ext x
    simp only [mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨((x - s) / 3).toNat, by omega, by omega⟩
    · rintro ⟨i, h1, rfl⟩
      omega
  rw [h, card_image_of_injective _ (fun a b h => by simpa using h), card_range]

/-- the letters in `Z` that are not in the class `c` -/
theorem card_others (s c : ℤ) (l : ℕ) : #{x ∈ Ico s (s + 3 * l) | (x - c) % 3 ≠ 0} = 2 * l := by
  have h := card_filter_add_card_filter_not (s := Ico s (s + 3 * l)) (fun x => (x - c) % 3 = 0)
  rw [card_class, Int.card_Ico] at h
  simp only [ne_eq]
  omega

theorem split_bad (Z : Finset ℤ) (V W : ℤ → Prop) : #{x ∈ Z | ¬ (V x ∧ W x)} ≤ #{x ∈ Z | ¬ V x} + #{x ∈ Z | V x ∧ ¬ W x} := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_union] at *
  tauto

/-- the letters of the class `c` with a property, counted through the exceptions -/
theorem class_good (s c : ℤ) (l : ℕ) (W : ℤ → Prop) :
    l ≤ #{x ∈ Ico s (s + 3 * l) | (x - c) % 3 = 0 ∧ W x} + #{x ∈ Ico s (s + 3 * l) | ¬ W x} := by
  conv_lhs => rw [← card_class s c l]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  simp only [mem_filter, mem_union] at *
  tauto

noncomputable def g₁ (p : Equiv.Perm ℤ) (m : ℤ) : ℤ := if Cr p m then m + 1 else m
noncomputable def g₂ (p : Equiv.Perm ℤ) (c m : ℤ) : ℤ := if Cr p m then m - 1 else if (p m - c) % 3 = 1 then p m + 1 else p m - 1

/-- **Step 2, the count**: nearly all letters are units -/
theorem units_count (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (s : ℤ) (l : ℕ)
    (hV : ∀ x y, V x → Step p x y → y / H = x / H → y ∈ Ico s (s + 3 * l)) :
    #{u ∈ Ico s (s + 3 * l) | (u - c) % 3 ≠ 0 ∧ ¬ (Q1 H p c u ∨ Q2 H p c u ∨ Qx p c u)} ≤ 2 * #{x ∈ Ico s (s + 3 * l) | ¬ Nz H p V 4 x} := by
  set Z := Ico s (s + 3 * l)
  set M : Finset ℤ := {x ∈ Z | (x - c) % 3 = 0 ∧ Nz H p V 4 x}
  have hM : l ≤ #M + #{x ∈ Z | ¬ Nz H p V 4 x} := by convert class_good s c l (Nz H p V 4)
  have hS := card_others s c l
  set U : Finset ℤ := {u ∈ Z | (u - c) % 3 ≠ 0 ∧ (Q1 H p c u ∨ Q2 H p c u ∨ Qx p c u)}
  have hsp : #U + #{u ∈ Z | (u - c) % 3 ≠ 0 ∧ ¬ (Q1 H p c u ∨ Q2 H p c u ∨ Qx p c u)} = 2 * l := by
    rw [← hS, ← card_filter_add_card_filter_not (s := {x ∈ Z | (x - c) % 3 ≠ 0}) (fun u => Q1 H p c u ∨ Q2 H p c u ∨ Qx p c u),
      filter_filter, filter_filter]
  have cr : ∀ m, Nz H p V 4 m → ∀ {d : ℤ}, -9 ≤ d → d ≤ 9 → (m + d) / H = m / H := fun m hm _ h1 h2 => hZ.nb hH hm.self h1 h2
  have h1 : M.image (fun m => p (g₁ p m)) ⊆ U := by
    intro u hu
    simp only [mem_image] at hu
    obtain ⟨m, hm, rfl⟩ := hu
    obtain ⟨hm0, hm1, hm2⟩ := mem_filter.1 hm
    by_cases hx : Cr p m
    · rw [g₁, ite_eq_left hx, hx.1]
      refine mem_filter.2 ⟨hV (m + 1) _ (hm2.go (Or.inl rfl) (cr m hm2 (by omega) (by omega))).self (Or.inr (Or.inr (Or.inl hx.1.symm)))
        ((cr m hm2 (d := -2) (by omega) (by omega)).trans (cr m hm2 (by omega) (by omega)).symm), by omega, Or.inr (Or.inr ⟨m, -1, hm1, hx, Or.inr rfl, by ring⟩)⟩
    · rw [g₁, ite_eq_right hx]
      obtain ⟨e, he, h⟩ := v1 hZ hm2.self hm1 hx
      have h3 := h.2.2
      exact mem_filter.2 ⟨hV m _ hm2.self (stepP p m) h.1, by rcases he with rfl | rfl <;> omega, Or.inl ⟨m, hm1, hx, h.1.symm, rfl⟩⟩
  have g2 : ∀ m ∈ M, ¬ Cr p m → ∀ e, (e = 1 ∨ e = -1) → Kn H m (p m) e → g₂ p c m = p m + e := by
    intro m hm hx e he h
    have h3 := h.2.2
    have hm1 := (mem_filter.1 hm).2.1
    rw [g₂, ite_eq_right hx]
    rcases he with rfl | rfl
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]; ring
  have h2 : M.image (fun m => p (g₂ p c m)) ⊆ U := by
    intro u hu
    simp only [mem_image] at hu
    obtain ⟨m, hm, rfl⟩ := hu
    obtain ⟨hm0, hm1, hm2⟩ := mem_filter.1 hm
    by_cases hx : Cr p m
    · rw [g₂, ite_eq_left hx, hx.2]
      exact mem_filter.2 ⟨hV (m - 1) _ (hm2.go (Or.inr (Or.inl rfl)) (cr m hm2 (d := -1) (by omega) (by omega))).self (Or.inr (Or.inr (Or.inl hx.2.symm)))
        ((cr m hm2 (d := 2) (by omega) (by omega)).trans (cr m hm2 (d := -1) (by omega) (by omega)).symm), by omega,
        Or.inr (Or.inr ⟨m, 1, hm1, hx, Or.inl rfl, by ring⟩)⟩
    · obtain ⟨e, he, h⟩ := v1 hZ hm2.self hm1 hx
      rw [g2 m hm hx e he h]
      have hq := hm2.go (stepP p m) h.1
      have hri := hZ.nb hH hq.self (d := e) (by omega) (by omega)
      have hr := hq.go (Ball.near _ he) hri
      have h3 : p (p m + e) / H = m / H ∧ (p (p m + e) - m) % 3 ≠ 0 := by
        rcases v2 hZ hH (hm2.le (by omega)) hm1 hx he h with ⟨e', he', h4, -, h5⟩ | ⟨-, h4 | h4⟩
        · exact ⟨h4, by rcases he' with rfl | rfl <;> omega⟩
        · rw [h4]; exact ⟨cr m hm2 (d := -1) (by omega) (by omega), by omega⟩
        · rw [h4]; exact ⟨cr m hm2 (d := 1) (by omega) (by omega), by omega⟩
      exact mem_filter.2 ⟨hV _ _ hr.self (stepP p _) (h3.1.trans (hri.trans h.1).symm), by omega, Or.inr (Or.inl ⟨m, e, hm1, hx, he, h, h3.1.symm, rfl⟩)⟩
  have i1 : Set.InjOn (fun m => p (g₁ p m)) M := by
    intro m hm m' hm' h
    have hm1 := (mem_filter.1 hm).2.1
    have hm1' := (mem_filter.1 hm').2.1
    have h := p.injective h
    simp only [g₁] at h
    split_ifs at h <;> omega
  have up : ∀ {m : ℤ}, Cr p m → ∀ e, (e = 1 ∨ e = -1) → p (m - e) = m + 2 * e := fun hx e he => hx.up he
  have key : ∀ m ∈ M, ∀ m' ∈ M, Cr p m → ¬ Cr p m' → ∀ d, (d = 1 ∨ d = -1) → m - d ≠ g₂ p c m' := by
    intro m hm m' hm' hx hx' d hd h
    have hm1 := (mem_filter.1 hm).2.1
    obtain ⟨-, hm1', hm2'⟩ := mem_filter.1 hm'
    obtain ⟨e, he, h3⟩ := v1 hZ hm2'.self hm1' hx'
    rw [g2 m' hm' hx' e he h3] at h
    have h4 := h3.2.2
    obtain rfl : e = d := by rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> omega
    have h5 : p m' = m + 2 * -e := by omega
    rw [← up hx (-e) (by omega)] at h5
    have := p.injective h5
    rcases he with rfl | rfl <;> omega
  have i2 : Set.InjOn (fun m => p (g₂ p c m)) M := by
    intro m hm m' hm' h
    have h := p.injective h
    have hm1 := (mem_filter.1 hm).2.1
    have hm1' := (mem_filter.1 hm').2.1
    by_cases hx : Cr p m <;> by_cases hx' : Cr p m'
    · rw [g₂, ite_eq_left hx, g₂, ite_eq_left hx'] at h; omega
    · refine absurd ?_ (key m hm m' hm' hx hx' 1 (Or.inl rfl)); rw [← h, g₂, ite_eq_left hx]
    · refine absurd ?_ (key m' hm' m hm hx' hx 1 (Or.inl rfl)); rw [h, g₂, ite_eq_left hx']
    · obtain ⟨e, he, h3⟩ := v1 hZ (mem_filter.1 hm).2.2.self hm1 hx
      obtain ⟨e', he', h3'⟩ := v1 hZ (mem_filter.1 hm').2.2.self hm1' hx'
      rw [g2 m hm hx e he h3, g2 m' hm' hx' e' he' h3'] at h
      have h4 := h3.2.2
      have h4' := h3'.2.2
      exact p.injective (by rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega)
  have dj : Disjoint (M.image (fun m => p (g₁ p m))) (M.image (fun m => p (g₂ p c m))) := by
    rw [disjoint_left]
    intro u hu hu'
    simp only [mem_image] at hu hu'
    obtain ⟨m, hm, h3⟩ := hu
    obtain ⟨m', hm', h4⟩ := hu'
    have h := p.injective (h3.trans h4.symm)
    have hm1 := (mem_filter.1 hm).2.1
    have hm1' := (mem_filter.1 hm').2.1
    by_cases hx : Cr p m <;> by_cases hx' : Cr p m'
    · rw [g₁, ite_eq_left hx, g₂, ite_eq_left hx'] at h; omega
    · refine key m hm m' hm' hx hx' (-1) (Or.inr rfl) ?_; rw [← h, g₁, ite_eq_left hx]; ring
    · rw [g₁, ite_eq_right hx, g₂, ite_eq_left hx'] at h; omega
    · obtain ⟨e, he, h5⟩ := v1 hZ (mem_filter.1 hm').2.2.self hm1' hx'
      rw [g₁, ite_eq_right hx, g2 m' hm' hx' e he h5] at h
      have := h5.2.2
      rcases he with rfl | rfl <;> omega
  have hc := card_le_card (union_subset h1 h2)
  rw [card_union_of_disjoint dj, card_image_of_injOn i1, card_image_of_injOn i2] at hc
  simp only [ncnt] at *
  omega

/-- **Step 7, the count**: nearly all dominoes have a `q₁` -/
theorem dom_count (hZ : Zn n H p top Gd Gd₂ Dp V c A) (hH : 0 < H) (hU : AllU H p V c) (s : ℤ) (l : ℕ)
    (hV : ∀ x y, V x → Step p x y → y / H = x / H → y ∈ Ico s (s + 3 * l)) (hV0 : ∀ x, V x → x ∈ Ico s (s + 3 * l)) :
    #{u ∈ Ico s (s + 3 * l) | Nz H p V 2 u ∧ ¬ ∀ e, (e = 1 ∨ e = -1) → (u - c - e) % 3 = 0 → Q1 H p c u ∨ Q1 H p c (u + e)} ≤
      2 * #{x ∈ Ico s (s + 3 * l) | ¬ Nz H p V 20 x} := by
  set Z := Ico s (s + 3 * l)
  set M : Finset ℤ := {x ∈ Z | (x - c) % 3 = 0 ∧ Nz H p V 20 x}
  have hM : l ≤ #M + #{x ∈ Z | ¬ Nz H p V 20 x} := by convert class_good s c l (Nz H p V 20)
  set C : Finset ℤ := {x ∈ Z | (x - c) % 3 = 0}
  have hC : #C = l := by convert card_class s c l
  have domZ : ∀ u, Nz H p V 2 u → dom c u ∈ C := by
    intro u hu
    have h1 := hu.go (Or.inr (Or.inl rfl)) (hZ.nb hH hu.self (d := -1) (by omega) (by omega))
    have i2 : (u - 1 - 1) / H = (u - 1) / H := hZ.nb hH h1.self (d := -1) (by omega) (by omega)
    have h2 := h1.go (Or.inr (Or.inl rfl)) i2
    have a0 := hV0 _ hu.self
    have a1 := hV0 _ h1.self
    have a2 := hV0 _ h2.self
    refine mem_filter.2 ⟨?_, by unfold dom; omega⟩
    have : dom c u = u ∨ dom c u = u - 1 ∨ dom c u = u - 1 - 1 := by unfold dom; omega
    rcases this with h | h | h <;> rwa [h]
  have val : ∀ m ∈ M, ∃ e, (e = 1 ∨ e = -1) ∧ (p m - c - e) % 3 = 0 ∧ Q1 H p c (p m) ∧ Nz H p V 19 (p m) := by
    intro m hm
    obtain ⟨hm0, hm1, hm2⟩ := mem_filter.1 hm
    have hx := w6 hZ hH hU (hm2.le (by omega)) hm1
    obtain ⟨e, he, h⟩ := v1 hZ hm2.self hm1 hx
    have := h.2.2
    exact ⟨e, he, by omega, ⟨m, hm1, hx, h.1.symm, rfl⟩, hm2.go (stepP p m) h.1⟩
  have hI : M.image (fun m => dom c (p m)) ⊆ C := by
    intro u hu
    simp only [mem_image] at hu
    obtain ⟨m, hm, rfl⟩ := hu
    obtain ⟨e, he, -, -, h⟩ := val m hm
    exact domZ _ (h.le (by omega))
  have inj : Set.InjOn (fun m => dom c (p m)) M := by
    intro m hm m' hm' h
    obtain ⟨e, he, h1, h2, h3⟩ := val m hm
    obtain ⟨e', he', h1', h2', h3'⟩ := val m' hm'
    simp only [dom] at h
    by_cases h4 : p m = p m'
    · exact p.injective h4
    · exfalso
      have : p m' = p m + e := by rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
      rw [this] at h2'
      exact w4 hZ hH hU (h3.le (by omega)) he h1 h2 h2'
  have hc := card_sdiff_add_card_eq_card hI
  rw [card_image_of_injOn inj, hC] at hc
  set D := C \ M.image (fun m => dom c (p m))
  have hs : ({u ∈ Z | Nz H p V 2 u ∧ ¬ ∀ e, (e = 1 ∨ e = -1) → (u - c - e) % 3 = 0 → Q1 H p c u ∨ Q1 H p c (u + e)} : Finset ℤ) ⊆
      D.image (· + 1) ∪ D.image (· + 2) := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hu
    push Not at h3
    obtain ⟨e, he, h4, h5, h6⟩ := h3
    have h7 : dom c u ∈ D := by
      refine mem_sdiff.2 ⟨domZ u h2, ?_⟩
      intro h7
      simp only [mem_image] at h7
      obtain ⟨m, hm, h8⟩ := h7
      obtain ⟨e', he', h1', h2', h3'⟩ := val m hm
      simp only [dom] at h8
      have : p m = u ∨ p m = u + e := by rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
      rcases this with h | h <;> rw [h] at h2' <;> contradiction
    simp only [mem_union, mem_image]
    rcases he with rfl | rfl
    · exact Or.inl ⟨_, h7, by unfold dom; omega⟩
    · exact Or.inr ⟨_, h7, by unfold dom; omega⟩
  have h1 := card_le_card hs
  have h2 := card_union_le (D.image (· + 1)) (D.image (· + 2))
  have h3 := card_image_le (s := D) (f := (· + 1))
  have h4 := card_image_le (s := D) (f := (· + 2))
  simp only [ncnt] at *
  omega

/-- **Lemma 1**: in a zone with few exceptional letters the situation `Zn` is impossible. -/
theorem zone_false : ∃ K : ℕ, ∀ {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop}
    {V : ℤ → Prop} {c : ℤ} {A : (ℤ → ZMod 3) → Prop}, Zn n H p top Gd Gd₂ Dp V c A → 0 < H → ∀ (s : ℤ) (l : ℕ),
    (∀ x y, V x → Step p x y → y / H = x / H → y ∈ Ico s (s + 3 * l)) → (∀ x, V x → x ∈ Ico s (s + 3 * l)) →
    K * #{x ∈ Ico s (s + 3 * l) | ¬ V x} < l → False := by
  refine ⟨6 ^ 30 * ((6 ^ 2 + 2 * 6 ^ 20) * (1 + 2 * 6 ^ 4)), ?_⟩
  intro n H p top Gd Gd₂ Dp V c A hZ hH s l hV hV0 hK
  have h1 := units_count hZ hH s l hV
  have h2 := nz_count (Ico s (s + 3 * l)) hV 4
  let V₁ : ℤ → Prop := fun x => V x ∧ ((x - c) % 3 ≠ 0 → Q1 H p c x ∨ Q2 H p c x ∨ Qx p c x)
  have hZ1 : Zn n H p top Gd Gd₂ Dp V₁ c A := hZ.mono fun x h => h.1
  have hU1 : AllU H p V₁ c := fun u h => h.2
  have hV1 : ∀ x y, V₁ x → Step p x y → y / H = x / H → y ∈ Ico s (s + 3 * l) := fun x y h => hV x y h.1
  have b1 : #{x ∈ Ico s (s + 3 * l) | ¬ V₁ x} ≤ (1 + 2 * 6 ^ 4) * #{x ∈ Ico s (s + 3 * l) | ¬ V x} := by
    have h3 := split_bad (Ico s (s + 3 * l)) V (fun x => (x - c) % 3 ≠ 0 → Q1 H p c x ∨ Q2 H p c x ∨ Qx p c x)
    have h4 : #{x ∈ Ico s (s + 3 * l) | V x ∧ ¬ ((x - c) % 3 ≠ 0 → Q1 H p c x ∨ Q2 H p c x ∨ Qx p c x)} ≤
        #{u ∈ Ico s (s + 3 * l) | (u - c) % 3 ≠ 0 ∧ ¬ (Q1 H p c u ∨ Q2 H p c u ∨ Qx p c u)} := card_le_card fun x hx => by
      obtain ⟨a1, a2, a3⟩ := mem_filter.1 hx
      rw [Classical.not_imp] at a3
      exact mem_filter.2 ⟨a1, a3⟩
    change #{x ∈ Ico s (s + 3 * l) | ¬ (V x ∧ _)} ≤ _
    simp only [ncnt] at *
    omega
  have h5 := dom_count hZ1 hH hU1 s l hV1 (fun x h => hV0 x h.1)
  have h6 := nz_count (Ico s (s + 3 * l)) hV1 20
  have h6' := nz_count (Ico s (s + 3 * l)) hV1 2
  let V₂ : ℤ → Prop := fun x => Nz H p V₁ 2 x ∧ ∀ e, (e = 1 ∨ e = -1) → (x - c - e) % 3 = 0 → Q1 H p c x ∨ Q1 H p c (x + e)
  have b2 : #{x ∈ Ico s (s + 3 * l) | ¬ V₂ x} ≤ (6 ^ 2 + 2 * 6 ^ 20) * #{x ∈ Ico s (s + 3 * l) | ¬ V₁ x} := by
    have h3 := split_bad (Ico s (s + 3 * l)) (Nz H p V₁ 2) (fun x => ∀ e, (e = 1 ∨ e = -1) → (x - c - e) % 3 = 0 → Q1 H p c x ∨ Q1 H p c (x + e))
    change #{x ∈ Ico s (s + 3 * l) | ¬ (Nz H p V₁ 2 x ∧ _)} ≤ _
    simp only [ncnt] at *
    omega
  have hV2 : ∀ x y, V₂ x → Step p x y → y / H = x / H → y ∈ Ico s (s + 3 * l) := fun x y h => hV x y h.1.self.1
  have b3 := nz_count (Ico s (s + 3 * l)) hV2 30
  have h7 := class_good s c l (Nz H p V₂ 30)
  have h8 : 0 < #{x ∈ Ico s (s + 3 * l) | (x - c) % 3 = 0 ∧ Nz H p V₂ 30 x} := by
    have := Nat.mul_le_mul_left (6 ^ 30) (b2.trans (Nat.mul_le_mul_left (6 ^ 2 + 2 * 6 ^ 20) b1))
    rw [← mul_assoc, ← mul_assoc] at this
    rw [← mul_assoc] at hK
    simp only [ncnt] at *
    omega
  obtain ⟨m, hm⟩ := card_pos.1 h8
  obtain ⟨-, a1, a2⟩ := mem_filter.1 hm
  exact w8 (hZ.mono fun x h => h.1.self.1) hH (fun u h => h.1.self.2) (fun u e h => h.2 e) a2 a1
end
end Pancake.Three
