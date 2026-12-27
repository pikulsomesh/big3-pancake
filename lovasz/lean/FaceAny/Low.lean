import FaceAny.Basic

/-! The cut bounds with the weight `θ = 15/(4(n-1))` for the blocked triples, and the inequalities that
they give (`lovasz/FACE_ALL.md`). -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

/-- the part of `bl` of a single that the special part pays -/
def eta (n : ℚ) : ℚ := 15 / (4 * (n - 1))

lemma eta_mul' {n : ℚ} (hn : 6 ≤ n) : eta n * (n - 1) = 15 / 4 := by
  unfold eta; field_simp [show n - 1 ≠ 0 by linarith]

lemma eta_pos' {n : ℚ} (hn : 6 ≤ n) : 0 < eta n := by unfold eta; apply div_pos <;> linarith

/-- a tangent of the convex function `θ` -/
lemma eta_tan {n : ℚ} (hn : 6 ≤ n) (a : ℚ) : 15 / 4 * (2 * a - a ^ 2 * (n - 1)) ≤ eta n := by
  have h1 := eta_mul' hn
  have h : 0 ≤ (n - 1) * (eta n - 15 / 4 * (2 * a - a ^ 2 * (n - 1))) := by
    have e : (n - 1) * (eta n - 15 / 4 * (2 * a - a ^ 2 * (n - 1))) = 15 / 4 * (1 - a * (n - 1)) ^ 2 := by
      linear_combination h1
    rw [e]; positivity
  linarith [nonneg_of_mul_nonneg_right h (by linarith : 0 < n - 1)]

lemma eta_le' {n : ℚ} (hn : 6 ≤ n) : eta n ≤ 3 / 4 := by
  have h1 := eta_mul' hn; have h2 := eta_pos' hn; nlinarith

/-- What the cut bounds give for `x = xW + θ·bl(W)`, if at least `2n/3 - 1 - h` points are outside `W`
and `Z`, and `l = |Z|`. -/
structure Low (n : ℚ) (l : ℕ) (h x : ℚ) : Prop where
  A : 4 < l → (4 * n ^ 2 + 3 * n) / 9 - (1 - eta n) * n ^ 2 / 3 -
    (1 - eta n) / 3 * ((h + 1) * n / 3 + (1 + h) * (2 + h) / 2) ≤ x
  B : 4 < l → (4 * n ^ 2 + 3 * n) / 9 - (1 - eta n) * (n * (n - 1) / 2) ≤ x
  C : l = 4 → h ≤ 3 → (4 * n ^ 2 + 3 * n) / 9 - (1 - eta n) * 6 ≤ x
  C' : l = 4 → 4 * n ^ 2 / 9 - 1 - (1 - eta n) * 6 ≤ x
  D : l < 4 → 20 ≤ n ∧ 4 * n ^ 2 / 9 - 2 * n / 3 - 9 ≤ x

lemma Low.mono {n : ℚ} {l : ℕ} {h x y : ℚ} (H : Low n l h x) (hxy : x ≤ y) : Low n l h y :=
  ⟨fun a => (H.A a).trans hxy, fun a => (H.B a).trans hxy, fun a b => (H.C a b).trans hxy,
    fun a => (H.C' a).trans hxy, fun a => ⟨(H.D a).1, (H.D a).2.trans hxy⟩⟩

section Num
variable {n x y : ℚ} {l : ℕ} (hn : 6 ≤ n)
include hn

lemma Low.t5 (hx : Low n l 0 x) : 9 / 4 * n ≤ x := by
  have e1 := eta_mul' hn; have e2 := eta_pos' hn; have e3 := eta_le' hn
  have t := eta_tan hn (1 / 5)
  rcases lt_trichotomy l 4 with h | h | h
  · obtain ⟨h1, h2⟩ := hx.D h; nlinarith
  · have := hx.C h (by norm_num); nlinarith
  · have := hx.A h
    generalize eta n = θ at *
    have e4 : θ * n = 15 / 4 + θ := by linarith
    have e5 : θ * n ^ 2 = 15 / 4 * (n + 1) + θ := by linear_combination (n + 1) * e1
    nlinarith

lemma Low.t2 (hx : Low n l 0 x) (hy : Low n l 2 y) : 4 * n + 9 / 2 ≤ x + y := by
  have e1 := eta_mul' hn; have e2 := eta_pos' hn; have e3 := eta_le' hn
  have t := eta_tan hn (1 / 5)
  rcases lt_trichotomy l 4 with h | h | h
  · obtain ⟨h1, h2⟩ := hx.D h; have := hy.D h; nlinarith
  · have := hx.C h (by norm_num); have := hy.C h (by norm_num); nlinarith
  · have := hx.A h; have := hy.A h
    generalize eta n = θ at *
    have e4 : θ * n = 15 / 4 + θ := by linarith
    have e5 : θ * n ^ 2 = 15 / 4 * (n + 1) + θ := by linear_combination (n + 1) * e1
    nlinarith

lemma Low.t3 (hx : Low n l 0 x) (hy : Low n l 3 y) : 27 * n ≤ 7 * x + 5 * y := by
  have e1 := eta_mul' hn; have e2 := eta_pos' hn; have e3 := eta_le' hn
  have t := eta_tan hn (1 / 5)
  rcases lt_trichotomy l 4 with h | h | h
  · obtain ⟨h1, h2⟩ := hx.D h; have := hy.D h; nlinarith
  · have := hx.C h (by norm_num); have := hy.C h (by norm_num); nlinarith
  · have := hx.A h; have := hy.A h
    generalize eta n = θ at *
    have e4 : θ * n = 15 / 4 + θ := by linarith
    have e5 : θ * n ^ 2 = 15 / 4 * (n + 1) + θ := by linear_combination (n + 1) * e1
    nlinarith

lemma Low.t4 (hx : Low n l 0 x) (hy : Low n l 4 y) : 7 * n ≤ 2 * x + y := by
  have e1 := eta_mul' hn; have e2 := eta_pos' hn; have e3 := eta_le' hn
  have t := eta_tan hn (1 / 5)
  have t' := eta_tan hn (1 / 8)
  rcases lt_trichotomy l 4 with h | h | h
  · obtain ⟨h1, h2⟩ := hx.D h; have := hy.D h; nlinarith
  · have := hx.C h (by norm_num); have := hy.C' h; nlinarith
  · have := hx.A h; have := hy.A h
    generalize eta n = θ at *
    have e4 : θ * n = 15 / 4 + θ := by linarith
    have e5 : θ * n ^ 2 = 15 / 4 * (n + 1) + θ := by linear_combination (n + 1) * e1
    rcases le_total n 7 with h7 | h7 <;> nlinarith

lemma Low.t4' (hi : ∃ d : ℕ, (d : ℚ) = 2 * n) (hx : Low n l 0 x) (hy : Low n l 4 y) :
    4 * n + 4 * (2 - eta n) ≤ x + y := by
  have e1 := eta_mul' hn; have e2 := eta_pos' hn; have e3 := eta_le' hn
  have t := eta_tan hn (1 / 5)
  have t' := eta_tan hn (1 / 8)
  rcases lt_trichotomy l 4 with h | h | h
  · obtain ⟨h1, h2⟩ := hx.D h; have := hy.D h; nlinarith
  · have := hx.C h (by norm_num); have := hy.C' h; nlinarith
  · have a1 := hx.A h; have a2 := hy.A h; have a3 := hy.B h
    generalize eta n = θ at *
    have e4 : θ * n = 15 / 4 + θ := by linarith
    have e5 : θ * n ^ 2 = 15 / 4 * (n + 1) + θ := by linear_combination (n + 1) * e1
    have e6 : θ * (n * (n - 1)) = 15 / 4 * n := by linear_combination n * e1
    rcases le_total n 9 with h7 | h7
    · obtain ⟨d, hd⟩ := hi
      have d1 : 12 ≤ d := by have : (12 : ℚ) ≤ d := by linarith
                             exact_mod_cast this
      have d2 : d ≤ 18 := by have : (d : ℚ) ≤ 18 := by linarith
                             exact_mod_cast this
      obtain rfl : n = d / 2 := by linarith
      interval_cases d <;> norm_num at * <;> linarith
    · nlinarith

end Num

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V}

/-- The cut bounds for a large set `W` outside `Z`. -/
lemma low (H : Sys τ s w n Z) {W : Finset V} (hW : Disjoint W Z) (h1 : Lg n W) {h : ℚ} (h0 : 0 ≤ h)
    (h4 : h ≤ 4) (h2 : 2 * n ≤ 3 * ((W ∪ Z)ᶜ.card : ℚ) + 3 + 3 * h) :
    Low n Z.card h (xW τ w Z W + eta n * ∑ x ∈ W, bl τ w Z x) := by
  have hn := H.hn
  have e1 := eta_mul' hn; have e2 := eta_pos' hn; have e3 := eta_le' hn
  obtain ⟨c1, c2⟩ := cut_free H hW
  have hp := two_pp H
  have hb : ∑ x ∈ W, bl τ w Z x ≤ pp τ w Z := sum_bl_le H hW
  have hb0 : 0 ≤ ∑ x ∈ W, bl τ w Z x := sum_nonneg fun x _ => bl_nonneg H x
  have hl := H.hl
  have hWZ : Lg n (W ∪ Z) := h1.trans (by
    have : (W.card : ℚ) ≤ (W ∪ Z).card := by exact_mod_cast card_le_card subset_union_left
    linarith)
  have d1 := cut_near H (A := (W ∪ Z)ᶜ) (h := h) (by linarith) h2 (by rwa [compl_compl])
  rw [compl_compl] at d1
  have hsz : ((Wᶜ).card : ℚ) = (W ∪ Z)ᶜ.card + Z.card := by
    have : Wᶜ = (W ∪ Z)ᶜ ∪ Z := by
      ext x; have : x ∈ W → x ∉ Z := fun h => disjoint_left.1 hW h
      simp only [mem_compl, mem_union]; tauto
    rw [this, card_union_of_disjoint (disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h))]
    push_cast; rfl
  have d2 : ∀ h' : ℚ, -1 ≤ h' → 2 * n ≤ 3 * ((Wᶜ).card : ℚ) + 3 + 3 * h' → _ := fun h' a b =>
    cut_near H (A := Wᶜ) (h := h') a b (by rwa [compl_compl])
  simp only [compl_compl] at d2
  generalize ∑ x ∈ W, bl τ w Z x = β at *
  generalize xW τ w Z W = X at *
  generalize pp τ w Z = p at *
  generalize K τ w (W ∪ Z)ᶜ (W ∪ Z) = K1 at *
  generalize K τ w Wᶜ W = K2 at *
  generalize hθ : eta n = θ at *
  have big : ∀ q : ℚ, β ≤ q → -(1 - θ) * q ≤ θ * β - β := fun q hq => by nlinarith
  refine ⟨fun hl' => ?_, fun hl' => ?_, fun hl' hh => ?_, fun hl' => ?_, fun hl' => ?_⟩ <;> try rw [hθ]
  · have hl' : (5 : ℚ) ≤ Z.card := by exact_mod_cast hl'
    have := d2 (-1) le_rfl (by linarith)
    generalize (Z.card : ℚ) = l at *
    have b1 : (4 * n ^ 2 + 3 * n) / 9 ≤ X + β := by linarith
    have b2 : (8 * n ^ 2 - 6 * h * n - 9 * (1 + h) * (2 + h)) / 18 - n ^ 2 ≤ X - 2 * β := by nlinarith
    have b3 := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ (2 + θ) / 3)
    have b4 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ (1 - θ) / 3)
    linarith
  · have hl' : (5 : ℚ) ≤ Z.card := by exact_mod_cast hl'
    have := d2 (-1) le_rfl (by linarith)
    generalize (Z.card : ℚ) = l at *
    have := big (n * (n - 1) / 2) (by nlinarith)
    linarith
  · rw [hl'] at hsz hp
    push_cast at hsz hp
    have := d2 (-1) le_rfl (by linarith)
    have := big 6 (by linarith)
    linarith
  · rw [hl'] at hsz hp
    push_cast at hsz hp
    have := d2 0 (by norm_num) (by linarith)
    have := big 6 (by linarith)
    linarith
  · have h20 := H.four.resolve_left (by omega)
    have h22 : (2 : ℚ) ≤ Z.card := by exact_mod_cast H.two
    have hl' : (Z.card : ℚ) ≤ 3 := by exact_mod_cast (by omega : Z.card ≤ 3)
    have := d2 2 (by norm_num) (by linarith)
    generalize (Z.card : ℚ) = l at *
    have : p ≤ 3 := by nlinarith
    have := big 3 (by linarith)
    exact ⟨h20, by linarith⟩

end FaceAny
