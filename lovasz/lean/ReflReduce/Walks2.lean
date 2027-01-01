import ReflReduce.Hol

/-! The walks of `ReflReduce.Walks` after the switch of one hexagon `u`. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Finite G] [Group Q] {a b c : G} {φ : G →* Q} {D : Subgroup Q} {χ : Q →* ℤˣ} {r : Q} {n : ℕ}
  {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- one cycle of the pulled back 2-factor -/
abbrev Rm (a b c : G) (φ : G →* Q) (col₁ : Q → Q) (x y : G) : Prop :=
  (fac a b c (pull a b c (φ a) (φ b) φ col₁)).Reachable x y

section
variable (I : Invs a b c) (H : Pts (φ a) (φ b) (φ c) D) (I' : Invs (φ a) (φ b) (φ c)) (xa : χ (φ a) = -1) (xb : χ (φ b) = -1)
  (xc : χ (φ c) = -1) (E : Fl (φ a) (φ b) (φ c) D χ r n) (R : Ring (φ a) (φ b) (φ c) D χ g i neg)
  {u₀ : Q} {col₁ : Q → Q} (hv₁ : Valid (φ a) (φ b) (φ c) col₁) (hin : ∀ x ∈ hexagon (φ a) (φ b) u₀, col₁ x = φ b)
  (hout : ∀ x, x ∉ hexagon (φ a) (φ b) u₀ → col₁ x = col0 (φ a) (φ b) (φ c) g i neg x)
include I H I' xa xb xc E R hv₁ hin hout

lemma vp_a {y : G} (h : InC (φ b) (φ c) g i (φ y) ∨ InB (φ a) (φ b) (φ c) g i neg (φ y)) : Rm a b c φ col₁ y (y * a) := by
  have C := Reflection.cv H xb xc E R
  refine pull_adj I I' rfl rfl rfl hv₁ (by simp) ?_
  by_cases h0 : φ y ∈ hexagon (φ a) (φ b) u₀
  · rw [hin _ h0]; exact I'.ab
  rw [hout _ h0]
  by_cases h1 : InC (φ b) (φ c) g i (φ y)
  · rw [ShortChains.col_c H C h1]; exact I'.ac
  · rw [ShortChains.col_b H C (h.resolve_left h1)]; exact I'.ab

lemma vp_a' {y : G} (h0 : φ y ∈ hexagon (φ a) (φ b) u₀) : Rm a b c φ col₁ y (y * a) :=
  pull_adj I I' rfl rfl rfl hv₁ (by simp) (by rw [hin _ h0]; exact I'.ab)

lemma vp_b {y : G} (h : ¬ InB (φ a) (φ b) (φ c) g i neg (φ y)) (h0 : φ y ∉ hexagon (φ a) (φ b) u₀) :
    Rm a b c φ col₁ y (y * b) := by
  have C := Reflection.cv H xb xc E R
  refine pull_adj I I' rfl rfl rfl hv₁ (by simp) ?_
  rw [hout _ h0]
  by_cases h1 : InC (φ b) (φ c) g i (φ y)
  · rw [ShortChains.col_c H C h1]; exact I'.bc
  · rw [ShortChains.col_a h1 h]; exact I'.ab.symm

lemma vp_c {y : G} (h : ¬ InC (φ b) (φ c) g i (φ y)) : Rm a b c φ col₁ y (y * c) := by
  have C := Reflection.cv H xb xc E R
  refine pull_adj I I' rfl rfl rfl hv₁ (by simp) ?_
  by_cases h0 : φ y ∈ hexagon (φ a) (φ b) u₀
  · rw [hin _ h0]; exact I'.bc.symm
  rw [hout _ h0]
  by_cases h1 : InB (φ a) (φ b) (φ c) g i neg (φ y)
  · rw [ShortChains.col_b H C h1]; exact I'.bc.symm
  · rw [ShortChains.col_a h h1]; exact I'.ac.symm

lemma arc_vp {y : G} {N : ℕ} (h1 : ∀ j < N, ¬ InC (φ b) (φ c) g i (φ (y * (c * b) ^ j)))
    (h2 : ∀ j, j + 1 < N → ¬ InB (φ a) (φ b) (φ c) g i neg (φ (y * (c * b) ^ j * c)))
    (h4 : ∀ j, j + 1 < N → φ (y * (c * b) ^ j * c) ∉ hexagon (φ a) (φ b) u₀) {j : ℕ} (hj : j < N) :
    Rm a b c φ col₁ y (y * (c * b) ^ j) ∧ Rm a b c φ col₁ y (y * (c * b) ^ j * c) := by
  induction j with
  | zero =>
    have := vp_c I H I' xa xb xc E R hv₁ hin hout (h1 0 hj)
    rw [pow_zero, mul_one] at this ⊢
    exact ⟨.refl _, this⟩
  | succ j ih =>
    have h3 := (ih (by omega)).2.trans (vp_b I H I' xa xb xc E R hv₁ hin hout (h2 j hj) (h4 j hj))
    rw [pcb I] at h3
    exact ⟨h3, h3.trans (vp_c I H I' xa xb xc E R hv₁ hin hout (h1 _ hj))⟩

variable [Finite Q]

/-- Around a point that is on no band and not on the curve, without the last step. -/
lemma vp_around {y : G} (hP : ∀ k, (φ y : Q ⧸ D) ≠ g k)
    (hc : ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) ≠ φ y)
    (hp : ∀ j, j + 1 < orderOf (φ c * φ b) → φ (y * (c * b) ^ j * c) ∉ hexagon (φ a) (φ b) u₀) :
    Rm a b c φ col₁ y (y * (c * b) ^ orderOf (φ c * φ b) * b) := by
  have C := Reflection.cv H xb xc E R
  have m0 := orderOf_pos (φ c * φ b)
  have e1 : ∀ j : ℕ, ((φ (y * (c * b) ^ j) : Q) : Q ⧸ D) = φ y := fun j => by
    rw [map_mul, map_pow, map_mul, p_pow H]
  have e2 : ∀ j : ℕ, ((φ (y * (c * b) ^ j * c) : Q) : Q ⧸ D) = φ y := fun j => by rw [map_mul, pc H, e1]
  have nb : ∀ j, ¬ InB (φ a) (φ b) (φ c) g i neg (φ (y * (c * b) ^ j * c)) := fun j h => by
    obtain ⟨u, hu, h1, -⟩ := ShortChains.InB.pt H C h
    exact hc u hu (by rw [← h1, e2])
  have h1 := (arc_vp I H I' xa xb xc E R hv₁ hin hout (y := y) (N := orderOf (φ c * φ b)) (fun j _ h => by
    obtain ⟨k, hk⟩ := ShortChains.InC.on H C h
    exact hP k (by rw [← hk, e1])) (fun j _ => nb j) hp (j := orderOf (φ c * φ b) - 1) (by omega)).2
  have e : y * (c * b) ^ (orderOf (φ c * φ b) - 1) * c = y * (c * b) ^ orderOf (φ c * φ b) * b := by
    have := pcb I y (orderOf (φ c * φ b) - 1)
    rw [Nat.sub_add_cancel m0] at this
    rw [← this, mul_assoc _ b b, I.b2, mul_one]
  rwa [e] at h1

/-- A point that is on no band and not on the curve, off the switched hexagon. -/
lemma vp_single {y : G} (hP : ∀ k, (φ y : Q ⧸ D) ≠ g k)
    (hc : ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) ≠ φ y)
    (hp : ∀ z : Q, (z : Q ⧸ D) = φ y → z ∉ hexagon (φ a) (φ b) u₀) :
    Rm a b c φ col₁ y (y * (c * b) ^ orderOf (φ c * φ b)) := by
  have C := Reflection.cv H xb xc E R
  have e0 : ((φ (y * (c * b) ^ orderOf (φ c * φ b) * b) : Q) : Q ⧸ D) = φ y := by
    rw [map_mul, H.pb, map_mul, map_pow, map_mul, p_pow H]
  have h1 := vp_around I H I' xa xb xc E R hv₁ hin hout hP hc (fun j _ => hp _ (by
    rw [map_mul, pc H, map_mul, map_pow, map_mul, p_pow H]))
  have h2 := h1.trans (vp_b I H I' xa xb xc E R hv₁ hin hout (fun h => by
    obtain ⟨u, hu, h1, -⟩ := ShortChains.InB.pt H C h
    exact hc u hu (by rw [← h1, e0])) (hp _ e0))
  rwa [mul_assoc _ b b, I.b2, mul_one] at h2

/-- A turn around a point with one cut. -/
lemma vp_cut {y : G} (h : Cut (φ a) (φ b) (φ c) g i neg (φ y))
    (huni : ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) = φ y → v = φ y)
    (hp : ∀ z : Q, (z : Q ⧸ D) = φ y → z ∉ hexagon (φ a) (φ b) u₀) :
    Rm a b c φ col₁ y (y * (c * b) ^ orderOf (φ c * φ b) * b * a) := by
  have C := Reflection.cv H xb xc E R
  have m0 := orderOf_pos (φ c * φ b)
  have e1 : ∀ j : ℕ, ((φ (y * (c * b) ^ j) : Q) : Q ⧸ D) = φ y := fun j => by
    rw [map_mul, map_pow, map_mul, p_pow H]
  have e2 : ∀ j : ℕ, ((φ (y * (c * b) ^ j * c) : Q) : Q ⧸ D) = φ y := fun j => by rw [map_mul, pc H, e1]
  have h1 := (arc_vp I H I' xa xb xc E R hv₁ hin hout (y := y) (N := orderOf (φ c * φ b)) (fun j _ h' => by
    obtain ⟨k, hk⟩ := ShortChains.InC.on H C h'
    exact Cut.not_P H C h k (by rw [← hk, e1])) (fun j hj h' => by
    obtain ⟨u', hu', h3, h4⟩ := ShortChains.InB.pt H C h'
    obtain rfl := huni _ hu' (by rw [← h3, e2])
    have e : φ (y * (c * b) ^ j * c) = φ y * (φ c * φ b) ^ j * φ c := by simp only [map_mul, map_pow]
    rw [e] at h4
    rcases h4 with h4 | h4
    · exact pow_ne_c xb xc (u := φ y) (v := φ y) rfl (j := 0) (l := j) (by rw [h4]; simp)
    · rw [ShortChains.mul_b_last H (φ y)] at h4
      have := pow_inj (by omega) (by omega) (mul_right_cancel h4)
      omega) (fun j _ => hp _ (e2 j)) (j := orderOf (φ c * φ b) - 1) (by omega)).2
  have e : y * (c * b) ^ (orderOf (φ c * φ b) - 1) * c = y * (c * b) ^ orderOf (φ c * φ b) * b := by
    have := pcb I y (orderOf (φ c * φ b) - 1)
    rw [Nat.sub_add_cancel m0] at this
    rw [← this, mul_assoc _ b b, I.b2, mul_one]
  rw [e] at h1
  refine h1.trans (vp_a I H I' xa xb xc E R hv₁ hin hout (Or.inr ⟨φ y, h, Or.inr ?_⟩))
  rw [map_mul, map_mul, map_pow, map_mul, pow_orderOf_eq_one, mul_one]

/-- From an entry of the curve to the exit of the point. -/
lemma vp_exit {k : ZMod 2} {y : G} (hy : φ y = g k)
    (hp : ∀ z : Q, (z : Q ⧸ D) = φ y → z ∉ hexagon (φ a) (φ b) u₀) :
    Rm a b c φ col₁ y (y * ((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a) ∧
      φ (y * ((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a) = nxt (φ a) (φ b) (φ c) g i k := by
  have C := Reflection.cv H xb xc E R
  have t := C.turn k
  set g' := orderOf (φ c * φ b) with hg'
  obtain ⟨w, hw⟩ : ∃ w, w = y * ((c * b) ^ (g' - (i k + 1)))⁻¹ := ⟨_, rfl⟩
  rw [← hw]
  have hwy : w * (c * b) ^ (g' - (i k + 1)) = y := by rw [hw, inv_mul_cancel_right]
  have hw' : φ w = g k * (φ c * φ b) ^ (i k + 1) := by
    have h1 := congrArg φ hwy
    rw [map_mul, map_pow, map_mul, hy] at h1
    have h2 : (φ c * φ b) ^ (g' - (i k + 1)) * (φ c * φ b) ^ (i k + 1) = 1 := by
      rw [← pow_add, show g' - (i k + 1) + (i k + 1) = g' by omega, hg', pow_orderOf_eq_one]
    rw [← h1, mul_assoc, h2, mul_one]
  have hB : ∀ y : Q, (y : Q ⧸ D) = g k → ¬ InB (φ a) (φ b) (φ c) g i neg y := by
    intro y hy h'
    obtain ⟨u, hu, h1, -⟩ := ShortChains.InB.pt H C h'
    exact Cut.not_P H C hu k (h1.symm.trans hy)
  have hC : ∀ j, i k < j → j < g' → ¬ InC (φ b) (φ c) g i (g k * (φ c * φ b) ^ j) := by
    rintro j h1 h2 ⟨k', j', h3, h4⟩
    obtain rfl : k = k' := by
      refine C.inj _ _ ?_
      rcases h4 with h4 | h4 <;> have := congrArg (fun x : Q => (x : Q ⧸ D)) h4 <;>
        simpa only [pc H, p_pow H] using this
    rcases h4 with h4 | h4
    · have := pow_inj h2 (by omega) h4; omega
    · exact pow_ne_c xb xc rfl h4
  have pj : ∀ j : ℕ, φ (w * (c * b) ^ j) = g k * (φ c * φ b) ^ (i k + 1 + j) := fun j => by
    rw [map_mul, map_pow, map_mul, hw', mul_assoc, ← pow_add]
  have h1 := (arc_vp I H I' xa xb xc E R hv₁ hin hout (y := w) (N := g' - (i k + 1))
    (fun l hl => by rw [pj]; exact hC _ (by omega) (by omega))
    (fun l _ => hB _ (by rw [map_mul, pc H, pj, p_pow H]))
    (fun l _ => hp _ (by rw [map_mul, pc H, pj, p_pow H, hy])) (j := g' - (i k + 1) - 1) (by omega)).2
  have h2 := h1.trans (vp_b I H I' xa xb xc E R hv₁ hin hout (hB _ (by rw [map_mul, pc H, pj, p_pow H]))
    (hp _ (by rw [map_mul, pc H, pj, p_pow H, hy])))
  rw [pcb I, show g' - (i k + 1) - 1 + 1 = g' - (i k + 1) by omega, hwy] at h2
  have h3 := vp_b I H I' xa xb xc E R hv₁ hin hout (y := w) (hB _ (by rw [hw', p_pow H])) (hp _ (by rw [hw', p_pow H, hy]))
  have h4 : InC (φ b) (φ c) g i (φ (w * b)) := ⟨k, i k, le_rfl, Or.inr (by rw [map_mul, hw', pow_b H])⟩
  exact ⟨(h2.symm.trans h3).trans (vp_a I H I' xa xb xc E R hv₁ hin hout (Or.inl h4)), by rw [map_mul, map_mul, hw', nxt]⟩

/-- A third point of the curve. -/
lemma vp_third {k : ZMod 2} (hn : neg k) {y : G} (hy : φ y = nxt (φ a) (φ b) (φ c) g i k)
    (hp : ∀ z : Q, (z : Q ⧸ D) = φ y → z ∉ hexagon (φ a) (φ b) u₀) :
    Rm a b c φ col₁ y (y * (c * b) ^ orderOf (φ c * φ b) * b * a) ∧
      φ (y * (c * b) ^ orderOf (φ c * φ b) * b * a) = g (k + 1) := by
  have hc : Cut (φ a) (φ b) (φ c) g i neg (nxt (φ a) (φ b) (φ c) g i k) := Or.inr ⟨k, hn, rfl⟩
  refine ⟨vp_cut I H I' xa xb xc E R hv₁ hin hout (by rw [hy]; exact hc) (by
      rw [hy]
      intro v hv hv'
      rcases cut_form H hv with ⟨k', hn', rfl⟩ | ⟨k', j, s, h0, hj, e, -⟩
      · rw [third2 H xb xc E R hn' hv']
      · exact absurd (Or.inr ⟨k, hn, e.symm.trans hv'⟩) (exOff H xb xc E R h0 hj s)) hp, ?_⟩
  rw [map_mul, map_mul, map_mul, hy, map_pow, map_mul, pow_orderOf_eq_one, mul_one, R.next' k hn]

/-- The point `P_k` with the switched hexagon at `u₀ = φ (w s^j)`. -/
lemma vp_split {k : ZMod 2} {y w : G} (hy : φ y = g k) (hw : w = y * ((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹)
    {j : ℕ} (j0 : 0 < j) (hj : j < orderOf (φ c * φ b) - (i k + 1))
    (hp : ∀ z : Q, (z : Q ⧸ D) = φ y → z ∈ hexagon (φ a) (φ b) u₀ → z = φ (w * (c * b) ^ j) ∨ z = φ (w * (c * b) ^ j) * φ b) :
    Rm a b c φ col₁ (w * (c * b) ^ j) y ∧ Rm a b c φ col₁ w (w * (c * b) ^ j * b) ∧ Rm a b c φ col₁ w (w * b * a) ∧
      φ (w * b * a) = nxt (φ a) (φ b) (φ c) g i k := by
  have C := Reflection.cv H xb xc E R
  have t := C.turn k
  set g' := orderOf (φ c * φ b) with hg'
  have hwy : w * (c * b) ^ (g' - (i k + 1)) = y := by rw [hw, inv_mul_cancel_right]
  have hw' : φ w = g k * (φ c * φ b) ^ (i k + 1) := by
    have h1 := congrArg φ hwy
    rw [map_mul, map_pow, map_mul, hy] at h1
    have h2 : (φ c * φ b) ^ (g' - (i k + 1)) * (φ c * φ b) ^ (i k + 1) = 1 := by
      rw [← pow_add, show g' - (i k + 1) + (i k + 1) = g' by omega, hg', pow_orderOf_eq_one]
    rw [← h1, mul_assoc, h2, mul_one]
  have hB : ∀ y : Q, (y : Q ⧸ D) = g k → ¬ InB (φ a) (φ b) (φ c) g i neg y := by
    intro y hy h'
    obtain ⟨u, hu, h1, -⟩ := ShortChains.InB.pt H C h'
    exact Cut.not_P H C hu k (h1.symm.trans hy)
  have hC : ∀ j, i k < j → j < g' → ¬ InC (φ b) (φ c) g i (g k * (φ c * φ b) ^ j) := by
    rintro j h1 h2 ⟨k', j', h3, h4⟩
    obtain rfl : k = k' := by
      refine C.inj _ _ ?_
      rcases h4 with h4 | h4 <;> have := congrArg (fun x : Q => (x : Q ⧸ D)) h4 <;>
        simpa only [pc H, p_pow H] using this
    rcases h4 with h4 | h4
    · have := pow_inj h2 (by omega) h4; omega
    · exact pow_ne_c xb xc rfl h4
  have pj : ∀ j : ℕ, φ (w * (c * b) ^ j) = g k * (φ c * φ b) ^ (i k + 1 + j) := fun j => by
    rw [map_mul, map_pow, map_mul, hw', mul_assoc, ← pow_add]
  have ppt : ∀ j, ((φ (w * (c * b) ^ j * c) : Q) : Q ⧸ D) = g k := fun j => by rw [map_mul, pc H, pj, p_pow H]
  -- the steps `b` off the hexagon
  have off : ∀ l, l + 1 ≤ g' - (i k + 1) → l + 1 ≠ j → φ (w * (c * b) ^ l * c) ∉ hexagon (φ a) (φ b) u₀ := by
    intro l hl hlj hmem
    have e : φ (w * (c * b) ^ l * c) * φ b = φ (w * (c * b) ^ (l + 1)) := by rw [← map_mul, pcb I]
    rcases hp _ (by rw [ppt, hy]) hmem with h | h
    · have h1 : φ (w * (c * b) ^ l * c) = g k * (φ c * φ b) ^ (i k + 1 + l) * φ c := by rw [map_mul, pj]
      rw [h1, pj] at h
      exact pow_ne_c xb xc rfl h.symm
    · have h1 : φ (w * (c * b) ^ (l + 1)) = φ (w * (c * b) ^ j) := by rw [← e, h, mul_assoc, H.b2, mul_one]
      have h5 : ∀ m, φ (w * (c * b) ^ m) = φ w * (φ c * φ b) ^ m := fun m => by rw [map_mul, map_pow, map_mul]
      rw [h5, h5] at h1
      exact hlj (pow_inj (by omega) (by omega) h1)
  have pw : ∀ m n : ℕ, w * (c * b) ^ m * (c * b) ^ n = w * (c * b) ^ (m + n) := fun m n => by rw [pow_add, mul_assoc]
  have h1 := (arc_vp I H I' xa xb xc E R hv₁ hin hout (y := w * (c * b) ^ j) (N := g' - (i k + 1) - j)
    (fun l hl => by rw [pw, pj]; exact hC _ (by omega) (by omega))
    (fun l _ => hB _ (by rw [pw, ppt]))
    (fun l hl => by rw [pw]; exact off _ (by omega) (by omega)) (j := g' - (i k + 1) - j - 1) (by omega)).2
  rw [pw] at h1
  have h2 := h1.trans (vp_b I H I' xa xb xc E R hv₁ hin hout (hB _ (ppt _)) (off _ (by omega) (by omega)))
  rw [pcb I, show j + (g' - (i k + 1) - j - 1) + 1 = g' - (i k + 1) by omega, hwy] at h2
  have h3 := (arc_vp I H I' xa xb xc E R hv₁ hin hout (y := w) (N := j)
    (fun l hl => by rw [pj]; exact hC _ (by omega) (by omega))
    (fun l _ => hB _ (ppt _))
    (fun l hl => off _ (by omega) (by omega)) (j := j - 1) (by omega)).2
  have e4 : w * (c * b) ^ (j - 1) * c = w * (c * b) ^ j * b := by
    have := pcb I w (j - 1)
    rw [Nat.sub_add_cancel j0] at this
    rw [← this, mul_assoc _ b b, I.b2, mul_one]
  rw [e4] at h3
  have hwn : φ w ∉ hexagon (φ a) (φ b) u₀ := by
    intro hmem
    rcases hp _ (by rw [hw', p_pow H, hy]) hmem with h | h
    · have h5 : φ (w * (c * b) ^ j) = φ w * (φ c * φ b) ^ j := by rw [map_mul, map_pow, map_mul]
      rw [h5, left_eq_mul] at h
      have := Nat.le_of_dvd j0 (orderOf_dvd_of_pow_eq_one h); omega
    · rw [← map_mul, ← e4, map_mul] at h
      have h5 : φ (w * (c * b) ^ (j - 1)) = φ w * (φ c * φ b) ^ (j - 1) := by rw [map_mul, map_pow, map_mul]
      rw [h5] at h
      exact pow_ne_c xb xc (u := φ w) (v := φ w) rfl (j := 0) (l := j - 1) (by rw [pow_zero, mul_one]; exact h)
  have h6 := vp_b I H I' xa xb xc E R hv₁ hin hout (y := w) (hB _ (by rw [hw', p_pow H])) hwn
  have h7 : InC (φ b) (φ c) g i (φ (w * b)) := ⟨k, i k, le_rfl, Or.inr (by rw [map_mul, hw', pow_b H])⟩
  exact ⟨h2, h3, h6.trans (vp_a I H I' xa xb xc E R hv₁ hin hout (Or.inl h7)), by rw [map_mul, map_mul, hw', nxt]⟩

end

end ReflReduce
