import Explicit.Commute
import HardCase.LoopSides

/-! From the group `Δ` to a finite quotient `G` in which every relation with at most `R ≥ 4` letters
`a` already holds in `Δ`, and in which no new power of `t = abac` appears in a certain finite set:
the loop `(abac)ᵏ` of `G` is placed as in the tiling. For `R = l + 8` the second condition follows from
the first (`pow_of_pow`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Tiling

open Tits HardCase

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "s0" => cs.simple 0
local notation "s1" => cs.simple 1
local notation "s2" => cs.simple 2

/-- `g` can be written with at most `n` letters `a`. -/
def Few (n : ℕ) (g : W) : Prop := ∃ ω : List (Fin 3), ω.count 0 ≤ n ∧ cs.wordProd ω = g

namespace Few
variable {cs} {n k : ℕ} {g h : W}

lemma mul (hg : Few cs n g) (hh : Few cs k h) : Few cs (n + k) (g * h) := by
  obtain ⟨ω, h1, rfl⟩ := hg
  obtain ⟨ω', h2, rfl⟩ := hh
  exact ⟨ω ++ ω', by rw [List.count_append]; omega, cs.wordProd_append _ _⟩
lemma inv (hg : Few cs n g) : Few cs n g⁻¹ := by
  obtain ⟨ω, h1, rfl⟩ := hg
  exact ⟨ω.reverse, by rwa [List.count_reverse], cs.wordProd_reverse _⟩
lemma mono (hg : Few cs n g) (h : n ≤ k) : Few cs k g := by
  obtain ⟨ω, h1, rfl⟩ := hg; exact ⟨ω, h1.trans h, rfl⟩
lemma one : Few cs 0 1 := ⟨[], by simp⟩
lemma s0' : Few cs 1 (cs.simple 0) := ⟨[0], by simp⟩
lemma s1' : Few cs 0 (cs.simple 1) := ⟨[1], by simp⟩
lemma s2' : Few cs 0 (cs.simple 2) := ⟨[2], by simp⟩
lemma pow (hg : Few cs n g) (j : ℕ) : Few cs (j * n) (g ^ j) := by
  induction j with
  | zero => simpa using one
  | succ j ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hg

lemma ofD (hg : g ∈ D cs) : Few cs 0 g := by
  unfold D at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with rfl | rfl; exacts [s1', s2']
  | one => exact one
  | mul x y _ _ h1 h2 => exact h1.mul h2
  | inv x _ h => exact h.inv

lemma ofF (hg : g ∈ F cs) : Few cs (l / 2) g := by
  have ha : cs.simple 0 * cs.simple 0 = 1 := cs.simple_mul_simple_self 0
  have hc : cs.simple 2 * cs.simple 2 = 1 := cs.simple_mul_simple_self 2
  have hac : (cs.simple 0 * cs.simple 2) ^ l = 1 := by simpa [triM] using cs.simple_mul_simple_pow 0 2
  have key : ∀ n : ℤ, Few cs (l / 2) ((cs.simple 0 * cs.simple 2) ^ n) := by
    intro n
    have hl0 : (0 : ℤ) < l := by omega
    have h1 := Int.emod_nonneg n hl0.ne'
    have h2 := Int.emod_lt_of_pos n hl0
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h1
    have e : (cs.simple 0 * cs.simple 2) ^ n = (cs.simple 0 * cs.simple 2) ^ j := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n l, zpow_add, zpow_mul, zpow_natCast, hac, one_zpow,
        mul_one, hj]
      exact zpow_natCast _ _
    have f : Few cs 1 (cs.simple 0 * cs.simple 2) := s0'.mul s2'
    rw [e]
    by_cases h : j ≤ l / 2
    · exact (f.pow j).mono (by omega)
    · have e2 : (cs.simple 0 * cs.simple 2) ^ j = ((cs.simple 0 * cs.simple 2) ^ (l - j))⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add, show j + (l - j) = l by omega, hac]
      rw [e2]; exact (f.pow (l - j)).inv.mono (by omega)
  rw [F, mem_dihedral ha hc] at hg
  obtain ⟨n, rfl | rfl⟩ := hg
  · exact key n
  · exact (key n).mul s2'

lemma tau : Few cs 2 (Tiling.tau cs) := (((s0'.mul s1').mul s0').mul s2')
end Few

/-- different elements `τⁿ`, `τⁿa` belong to different points -/
lemma loop_inj {z z' d : W} {i j : ℤ} (hz : OnLoop cs z i) (hz' : OnLoop cs z' j) (hd : d ∈ D cs)
    (h : z * d = z') : i = j := by
  obtain ⟨k, hk, e1, e2, -⟩ := loop_p cs hz
  obtain ⟨k', hk', e1', e2', -⟩ := loop_p cs hz'
  rw [← h, ρ_mul, D_fix cs hd] at e1' e2'
  rw [e1] at e1'
  rw [e2] at e2'
  have hz1 := zet_gt hl hm
  have h0 : zet l m ≠ 0 := by linarith
  have hzi : 0 < zet l m ^ i := zpow_pos (by linarith) _
  have hzj : 0 < zet l m ^ j := zpow_pos (by linarith) _
  rw [zpow_neg, zpow_neg] at e2'
  field_simp at e2'
  have h1 : zet l m ^ i * zet l m ^ i = zet l m ^ j * zet l m ^ j := by
    refine mul_left_cancel₀ (mul_pos hk hk').ne' ?_
    linear_combination (k' * zet l m ^ i) * e1' - (k' * zet l m ^ j) * e2'
  have h2 : zet l m ^ i = zet l m ^ j := by nlinarith
  exact zpow_right_injective₀ (by linarith) hz1.ne' h2

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- **Lemma 17′.** -/
lemma pow_of_pow {cs : CoxeterSystem (triM l m hl hm) W} {π : W →* G} (L : Loop a b c χ)
    (πa : π (cs.simple 0) = a) (πb : π (cs.simple 1) = b) (πc : π (cs.simple 2) = c)
    (inj : ∀ g, Few cs (l + 8) g → π g = 1 → g = 1) {g : W} {s : ℕ} (hg : Few cs s g)
    (hs : 2 * s + 4 ≤ l + 8) {n : ℤ} (h : π g = turn a b c ^ n) : ∃ k : ℤ, g = tau cs ^ k := by
  have πτ : π (tau cs) = turn a b c := by simp [tau, turn, πa, πb, πc]
  have hχ : ∀ i, (χ.comp π) (cs.simple i) = -1 := by
    intro i; fin_cases i
    · exact (congrArg χ πa).trans L.xa
    · exact (congrArg χ πb).trans L.xb
    · exact (congrArg χ πc).trans L.xc
  refine commute_tau cs (χ.comp π) hχ ?_ ?_
  · change χ (π g) = 1
    rw [h, map_zpow, L.toPar.xt, one_zpow]
  · refine mul_inv_eq_one.1 (inj _ (((hg.mul Few.tau).mul (Few.tau.mul hg).inv).mono (by omega)) ?_)
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, πτ, h, ← zpow_add_one, ← zpow_one_add, add_comm]

/-- `G` is a quotient of `Δ`. -/
structure Qu (cs : CoxeterSystem (triM l m hl hm) W) (a b c : G) (π : W →* G) : Prop where
  πa : π (cs.simple 0) = a
  πb : π (cs.simple 1) = b
  πc : π (cs.simple 2) = c

/-- `G` is a quotient of `Δ` without extra relations with at most `R` letters `a`. -/
structure Qi (cs : CoxeterSystem (triM l m hl hm) W) (a b c : G) (π : W →* G) (R : ℕ) : Prop
    extends Qu cs a b c π where
  inj : ∀ g, Few cs R g → π g = 1 → g = 1

/-- `G` is a quotient of `Δ` in which `⟨b, c⟩` meets its conjugate by `a` only in 1, and an element
`u d x (u' d')⁻¹`, with `u, u'` in `{1, a}`, `d, d'` in `⟨b, c⟩`, and `x` in `⟨a, b⟩`, is a power of `t` in `G`
only if it is a power of `τ` in `Δ`. -/
structure Ps (cs : CoxeterSystem (triM l m hl hm) W) (a b c : G) (χ : G →* ℤˣ) (π : W →* G) : Prop
    extends Qu cs a b c π where
  L : Loop a b c χ
  free : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1
  hk' : 3 ≤ orderOf (turn a b c)
  pwT : ∀ u u' d d' x : W, ∀ n : ℤ, (u = 1 ∨ u = cs.simple 0) → (u' = 1 ∨ u' = cs.simple 0) → d ∈ D cs → d' ∈ D cs →
    x ∈ T cs → π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n →
      ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k

/-- `G` is a quotient of `Δ` without extra relations with at most `R` letters `a`, and an element
`u d x (u' d')⁻¹`, with `u, u'` in `{1, a}`, `d, d'` in `⟨b, c⟩`, and `x` in `⟨a, b⟩` or `⟨a, c⟩`, is a
power of `t` in `G` only if it is a power of `τ` in `Δ`. -/
structure Sh (cs : CoxeterSystem (triM l m hl hm) W) (a b c : G) (χ : G →* ℤˣ) (π : W →* G) (R : ℕ) :
    Prop extends Ps cs a b c χ π, Qi cs a b c π R where
  hR : 4 ≤ R
  pw : ∀ u u' d d' x : W, ∀ n : ℤ, (u = 1 ∨ u = cs.simple 0) → (u' = 1 ∨ u' = cs.simple 0) → d ∈ D cs → d' ∈ D cs →
    (x ∈ T cs ∨ x ∈ F cs) → π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n →
      ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k

namespace Qu
variable {cs} {π : W →* G} (S : Qu cs a b c π)
include S

lemma liftD {d : G} (hd : d ∈ Subgroup.closure {b, c}) : ∃ d' ∈ D cs, π d' = d := by
  have : Subgroup.closure {b, c} = (D cs).map π := by
    rw [D, MonoidHom.map_closure, Set.image_pair, S.πb, S.πc]
  rw [this] at hd; exact Subgroup.mem_map.1 hd
end Qu

/-- An element with few letters `a` has only one lift with few letters `a`. -/
lemma Qi.inj' {cs : CoxeterSystem (triM l m hl hm) W} {π : W →* G} {R : ℕ} (S : Qi cs a b c π R) {g h : W}
    {n k : ℕ} (hg : Few cs n g) (hh : Few cs k h) (hn : n + k ≤ R) (e : π g = π h) : g = h := by
  have := S.inj (g * h⁻¹) ((hg.mul hh.inv).mono hn) (by rw [map_mul, map_inv, e, mul_inv_cancel])
  exact mul_inv_eq_one.1 this

namespace Ps
variable {cs} {π : W →* G} {R : ℕ} (S : Ps cs a b c χ π)
include S

lemma πτ : π (tau cs) = turn a b c := by simp [tau, turn, S.πa, S.πb, S.πc]

lemma liftF {d : G} (hd : d ∈ Subgroup.closure {a, c}) : ∃ d' ∈ F cs, π d' = d := by
  have : Subgroup.closure {a, c} = (F cs).map π := by
    rw [F, MonoidHom.map_closure, Set.image_pair, S.πa, S.πc]
  rw [this] at hd; exact Subgroup.mem_map.1 hd
lemma mapD {d : W} (hd : d ∈ D cs) : π d ∈ Subgroup.closure {b, c} := by
  have : Subgroup.closure {b, c} = (D cs).map π := by
    rw [D, MonoidHom.map_closure, Set.image_pair, S.πb, S.πc]
  rw [this]; exact Subgroup.mem_map_of_mem _ hd
lemma mapF {d : W} (hd : d ∈ F cs) : π d ∈ Subgroup.closure {a, c} := by
  have : Subgroup.closure {a, c} = (F cs).map π := by
    rw [F, MonoidHom.map_closure, Set.image_pair, S.πa, S.πc]
  rw [this]; exact Subgroup.mem_map_of_mem _ hd
lemma mapT {d : W} (hd : d ∈ T cs) : π d ∈ Subgroup.closure {a, b} := by
  have : Subgroup.closure {a, b} = (T cs).map π := by
    rw [T, MonoidHom.map_closure, Set.image_pair, S.πa, S.πb]
  rw [this]; exact Subgroup.mem_map_of_mem _ hd

/-- the elements of the points of the loop -/
lemma mem_loop [Finite G] {g : G} : (g : G ⧸ Subgroup.closure {b, c}) ∈ loopPoints a b c (Subgroup.closure {b, c}) ↔
    ∃ n : ℤ, ∃ u : W, (u = 1 ∨ u = s0) ∧ ∃ d ∈ D cs, g = turn a b c ^ n * π (u * d) := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  constructor
  · intro h
    rw [← Loop.range_pt hb hc] at h
    obtain ⟨⟨i, s⟩, h⟩ := h
    obtain ⟨d, hd, hd'⟩ := S.liftD (QuotientGroup.eq.1 h)
    refine ⟨(i : ℕ), if s then s0 else 1, by cases s <;> simp, d, hd, ?_⟩
    rw [map_mul, hd', zpow_natCast]
    cases s <;> simp [S.πa, mul_assoc]
  · rintro ⟨n, u, hu, d, hd, rfl⟩
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2
      (Subgroup.zpow_mem_zpowers _ n)
    simp only at hi
    rw [map_mul, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ (S.mapD hd), ← hi]
    rcases hu with rfl | rfl
    · exact ⟨i, Or.inl (by simp)⟩
    · exact ⟨i, Or.inr (Or.inl (by rw [S.πa]))⟩

lemma fewU {u : W} (hu : u = 1 ∨ u = s0) : Few cs 1 u := by
  rcases hu with rfl | rfl
  exacts [Few.one.mono (by omega), Few.s0']

lemma pow_nat [Finite G] (n : ℤ) : ∃ i : ℕ, turn a b c ^ n = turn a b c ^ i := by
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 (Subgroup.zpow_mem_zpowers _ n)
  exact ⟨i, hi.symm⟩

lemma lpow {u : W} (hu : u = 1 ∨ u = s0) (k : ℤ) : Lp cs (tau cs ^ k * u) := by
  rcases hu with rfl | rfl
  exacts [⟨k, Or.inl (mul_one _)⟩, ⟨k, Or.inr rfl⟩]

/-- Two points of the loop joined by a short word of a set `P`: the same holds in `Δ`. -/
lemma up_word_of {P : W → Prop} {u u' : W} (pw : ∀ d d' x : W, ∀ n : ℤ, d ∈ D cs → d' ∈ D cs →
      P x → π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n → ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k)
    {d d' x : W} {n n' : ℤ} (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hx : P x)
    (h : turn a b c ^ n * π (u * d) * π x = turn a b c ^ n' * π (u' * d')) :
    ∃ k : ℤ, u * d * x = tau cs ^ k * u' * d' ∧ turn a b c ^ (n + k) = turn a b c ^ n' := by
  have e : π (u * d * x * (u' * d')⁻¹) = turn a b c ^ (n' - n) := by
    rw [map_mul, map_inv, map_mul π (u * d) x, mul_inv_eq_iff_eq_mul, sub_eq_neg_add, zpow_add, mul_assoc, ← h,
      zpow_neg]
    group
  obtain ⟨k, hk⟩ := pw d d' x _ hd hd' hx e
  refine ⟨k, ?_, ?_⟩
  · rw [mul_assoc (tau cs ^ k), ← hk]; group
  · rw [zpow_add, ← S.πτ, ← map_zpow π _ k, ← hk, e, S.πτ, ← zpow_add]; congr 1; ring

/-- The same for the elements of `⟨a, b⟩`. -/
lemma up_wordT {u u' d d' x : W} {n n' : ℤ} (hu : u = 1 ∨ u = s0) (hu' : u' = 1 ∨ u' = s0)
    (hd : d ∈ D cs) (hd' : d' ∈ D cs) (hx : x ∈ T cs)
    (h : turn a b c ^ n * π (u * d) * π x = turn a b c ^ n' * π (u' * d')) :
    ∃ k : ℤ, u * d * x = tau cs ^ k * u' * d' ∧ turn a b c ^ (n + k) = turn a b c ^ n' :=
  S.up_word_of (fun d d' x n h1 h2 h3 => S.pwT u u' d d' x n hu hu' h1 h2 h3) hd hd' hx h

lemma flags {g : G} {p q : G ⧸ Subgroup.closure {b, c}} (hp : p ∈ tri a b (Subgroup.closure {b, c}) g)
    (hq : q ∈ tri a b (Subgroup.closure {b, c}) g) (hpq : p ≠ q) :
    ∃ y ∈ Subgroup.closure {a, b}, ((g * y : G) : G ⧸ Subgroup.closure {b, c}) = p ∧
      ((g * y * a : G) : G ⧸ Subgroup.closure {b, c}) = q := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have mb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have a2 : a * a = 1 := S.L.I.a2
  have b2 : b * b = 1 := S.L.I.b2
  have hbr := S.L.braid
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp hq
  have pb : ∀ h : G, ((h * b : G) : G ⧸ Subgroup.closure {b, c}) = h := fun h =>
    QuotientGroup.mk_mul_of_mem _ hb
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact ⟨1, one_mem _, by simp, by simp⟩
  · exact ⟨b, mb, pb g, rfl⟩
  · exact ⟨a, ma, rfl, by rw [mul_assoc, a2, mul_one]⟩
  · exact absurd rfl hpq
  · refine ⟨a * b, mul_mem ma mb, by rw [← mul_assoc, pb], ?_⟩
    rw [mul_assoc, hbr, ← mul_assoc, ← mul_assoc, pb]
  · refine ⟨b * a, mul_mem mb ma, by rw [← mul_assoc], ?_⟩
    rw [show g * (b * a) * a = g * b by simp [mul_assoc, a2], pb]
  · refine ⟨b * a * b, mul_mem (mul_mem mb ma) mb, by rw [← mul_assoc, ← mul_assoc, pb], ?_⟩
    rw [← hbr, show g * (a * b * a) * a = g * a * b by simp [mul_assoc, a2], pb]
  · exact absurd rfl hpq

theorem hring [Finite G] : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧
          p ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
          q ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b} := by
  rintro g ⟨p, hp, q, hq, hpq, h1, h2⟩
  obtain ⟨y, hy, rfl, rfl⟩ := S.flags hp hq hpq
  obtain ⟨n, u, hu, d, hd, e1⟩ := S.mem_loop.1 h1
  obtain ⟨n', u', hu', d', hd', e2⟩ := S.mem_loop.1 h2
  obtain ⟨k, k1, -⟩ := S.up_wordT hu hu' hd hd' (aT cs) (by rw [← e1, S.πa, e2])
  obtain ⟨j, hj⟩ := loop_triple cs hu (S.lpow hu' k) hd hd' k1
  have h3 := S.mapT hj
  obtain ⟨i, hi⟩ := S.pow_nat (n + j)
  refine ⟨i, ?_⟩
  have : (turn a b c ^ i)⁻¹ * g = π ((tau cs ^ j)⁻¹ * (u * d)) * y⁻¹ := by
    rw [← hi, map_mul, map_inv, map_zpow, S.πτ, eq_mul_inv_iff_mul_eq, mul_assoc, e1, zpow_add]
    group
  rw [this]; exact mul_mem h3 (inv_mem hy)

lemma pt_inj [Finite G] : Function.Injective (Loop.pt a b c (Subgroup.closure {b, c})) := by
  rintro ⟨i, s⟩ ⟨j, s'⟩ h
  obtain ⟨d, hd, hd'⟩ := S.liftD (QuotientGroup.eq.1 h)
  have hs : ∀ s : Bool, (if s then s0 else 1 : W) = 1 ∨ (if s then s0 else 1 : W) = s0 := by
    intro s; cases s <;> simp
  have hp : ∀ s : Bool, π (if s then s0 else 1) = if s then a else 1 := by
    intro s; cases s <;> simp [S.πa]
  have hon : ∀ (s : Bool) (k : ℤ), OnLoop cs (tau cs ^ k * if s then s0 else 1) (2 * k + if s then 1 else 0) := by
    intro s k; cases s
    · exact Or.inl ⟨k, by simp, by simp⟩
    · exact Or.inr ⟨k, by simp, by simp⟩
  obtain ⟨k, k1, k2⟩ := S.up_wordT (n := (i : ℕ)) (n' := (j : ℕ)) (x := 1) (d' := 1) (hs s) (hs s') hd (one_mem _)
    (one_mem _) (by
      rw [map_one, mul_one, mul_one, map_mul, hd', hp, hp, zpow_natCast, zpow_natCast]; group)
  have h1 := loop_inj cs (hon s 0) (hon s' k) hd (by simpa using k1)
  have h2 : k = 0 ∧ s = s' := by cases s <;> cases s' <;> simp at h1 ⊢ <;> omega
  obtain ⟨rfl, rfl⟩ := h2
  rw [add_zero, zpow_natCast, zpow_natCast] at k2
  have := pow_injOn_Iio_orderOf (Set.mem_Iio.2 i.2) (Set.mem_Iio.2 j.2) k2
  rw [Fin.ext this]

lemma h2k [Finite G] : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c) := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  rw [← Loop.range_pt hb hc, ← Set.image_univ, Set.ncard_image_of_injective _ S.pt_inj, Set.ncard_univ]
  simp [Nat.card_prod, mul_comm]

lemma hk : 3 ≤ orderOf (turn a b c) := S.hk'

/-- The points `daD`, `d ∈ D`, are different. -/
lemma nb_inj {d d' : G} (hd : d ∈ Subgroup.closure {b, c}) (hd' : d' ∈ Subgroup.closure {b, c})
    (h : ((d * a : G) : G ⧸ Subgroup.closure {b, c}) = (d' * a : G)) : d = d' := by
  have h1 := QuotientGroup.eq.1 h
  rw [mul_inv_rev, S.L.toPar.ia] at h1
  exact inv_mul_eq_one.1 (S.free _ (mul_mem (inv_mem hd) hd') (by simpa only [mul_assoc] using h1))

lemma hd [Finite G] (hm' : 5 ≤ orderOf (b * c)) : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard := by
  have h1 : nbrs a (Subgroup.closure {b, c}) =
      (fun d : G => ((d * a : G) : G ⧸ Subgroup.closure {b, c})) '' (Subgroup.closure {b, c} : Subgroup G) := by
    ext p; simp [nbrs, eq_comm]
  rw [h1, Set.InjOn.ncard_image (fun d hd d' hd' h => S.nb_inj hd hd' h)]
  have h2 : (Subgroup.closure {b, c} : Set G).ncard = 2 * orderOf (b * c) := PathTheorem.card_dihedral S.L.I
  omega

/-- **Condition (F) at the points `xᵢ`**: `u = 1` is enough. -/
lemma face_of [Finite G] (pw : ∀ u' d d' x : W, ∀ n : ℤ, (u' = 1 ∨ u' = s0) → d ∈ D cs → d' ∈ D cs →
    x ∈ F cs → π (1 * d * x * (u' * d')⁻¹) = turn a b c ^ n → ∃ k : ℤ, 1 * d * x * (u' * d')⁻¹ = tau cs ^ k)
    (i : ℕ) (x : G) (hx : x ∈ Subgroup.closure {a, c})
    (h : ((turn a b c ^ i * x : G) : G ⧸ Subgroup.closure {b, c}) ∈ loopPoints a b c (Subgroup.closure {b, c})) :
    x = 1 ∨ x = c ∨ x = a ∨ x = a * c ∨ x = c * a ∨ x = c * a * c := by
  obtain ⟨x, hx', rfl⟩ := S.liftF hx
  obtain ⟨n', u', hu', d', hd', e2⟩ := S.mem_loop.1 h
  obtain ⟨k, k1, -⟩ := S.up_word_of (P := fun x => x ∈ F cs) (u := 1) (d := 1) (n := i) (fun d d' x n => pw u' d d' x n hu') (one_mem _) hd'
    hx' (by rw [← e2]; simp)
  have := loop_F cs (S.lpow hu' k) hd' hx' (by simpa using k1)
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S.πa, S.πc]

lemma edge_of [Finite G] (pw : ∀ u' d d' x : W, ∀ n : ℤ, (u' = 1 ∨ u' = s0) → d ∈ D cs → d' ∈ D cs →
    x ∈ F cs → π (1 * d * x * (u' * d')⁻¹) = turn a b c ^ n → ∃ k : ℤ, 1 * d * x * (u' * d')⁻¹ = tau cs ^ k)
    (i : ℕ) (x : G) (hx : x ∈ Subgroup.closure {a, c})
    (h : ((turn a b c ^ i * b * x : G) : G ⧸ Subgroup.closure {b, c}) ∈ loopPoints a b c (Subgroup.closure {b, c})) :
    x = 1 ∨ x = c ∨ x = a ∨ x = a * c := by
  obtain ⟨x, hx', rfl⟩ := S.liftF hx
  obtain ⟨n', u', hu', d', hd', e2⟩ := S.mem_loop.1 h
  obtain ⟨k, k1, -⟩ := S.up_word_of (P := fun x => x ∈ F cs) (u := 1) (d := s1) (n := i) (fun d d' x n => pw u' d d' x n hu') (bD cs) hd'
    hx' (by rw [← e2]; simp [S.πb])
  have := loop_bF cs (S.lpow hu' k) hd' hx' (by simpa using k1)
  rcases this with rfl | rfl | rfl | rfl <;> simp [S.πa, S.πc]

lemma other_of [Finite G] {u : W} (hu : u = 1 ∨ u = s0) (pw : ∀ u' d d' x : W, ∀ n : ℤ, (u' = 1 ∨ u' = s0) → d ∈ D cs → d' ∈ D cs →
    x ∈ F cs → π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n → ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k)
    {g : G} (h1 : ∀ i : ℕ, (turn a b c ^ i)⁻¹ * g ∉ Subgroup.closure {a, c})
    (h2 : ∀ i : ℕ, (turn a b c ^ i * b)⁻¹ * g ∉ Subgroup.closure {a, c}) {x : G} (hx : x ∈ Subgroup.closure {a, c})
    (h3 : ∃ n : ℤ, ∃ d ∈ D cs, g = turn a b c ^ n * π (u * d))
    (h4 : ((g * x : G) : G ⧸ Subgroup.closure {b, c}) ∈ loopPoints a b c (Subgroup.closure {b, c})) : x = 1 ∨ x = c := by
  obtain ⟨x, hx', rfl⟩ := S.liftF hx
  obtain ⟨n, d, hd, e1⟩ := h3
  obtain ⟨n', u', hu', d', hd', e2⟩ := S.mem_loop.1 h4
  obtain ⟨k, k1, -⟩ := S.up_word_of (P := fun x => x ∈ F cs) (fun d d' x n => pw u' d d' x n hu') hd hd' hx' (by rw [← e1, e2])
  rcases loop_face cs hu (S.lpow hu' k) hd hd' hx' k1 with (rfl | rfl) | ⟨j, hj⟩ | ⟨j, hj⟩
  · left; simp
  · right; exact S.πc
  · obtain ⟨i, hi⟩ := S.pow_nat (n + j)
    refine absurd ?_ (h1 i)
    convert S.mapF hj using 1
    rw [← hi, map_mul, map_inv, map_zpow, S.πτ, e1, zpow_add]; group
  · obtain ⟨i, hi⟩ := S.pow_nat (n + j)
    refine absurd ?_ (h2 i)
    convert S.mapF hj using 1
    rw [← hi, map_mul, map_inv, map_mul, map_zpow, S.πτ, S.πb, e1, zpow_add]; group


theorem loopF_of [Finite G] (pw : ∀ u u' d d' x : W, ∀ n : ℤ, (u = 1 ∨ u = s0) → (u' = 1 ∨ u' = s0) → d ∈ D cs → d' ∈ D cs →
    x ∈ F cs → π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n → ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k) :
    LoopF a b c (Subgroup.closure {b, c}) where
  face i x hx h := S.face_of (fun u' d d' x n => pw 1 u' d d' x n (Or.inl rfl)) i x hx h
  edge i x hx h := S.edge_of (fun u' d d' x n => pw 1 u' d d' x n (Or.inl rfl)) i x hx h
  other g h1 h2 x hx h3 h4 := by
    obtain ⟨n, u, hu, d, hd, e⟩ := S.mem_loop.1 h3
    exact S.other_of hu (fun u' d d' x n => pw u u' d d' x n hu) h1 h2 hx ⟨n, d, hd, e⟩ h4

end Ps

namespace Sh
variable {cs} {π : W →* G} {R : ℕ}

/-- The other conditions of `Ps` follow. -/
theorem of [Finite G] (L : Loop a b c χ) (πa : π (cs.simple 0) = a) (πb : π (cs.simple 1) = b) (πc : π (cs.simple 2) = c)
    (hR : 4 ≤ R) (inj : ∀ g, Few cs R g → π g = 1 → g = 1)
    (pw : ∀ u u' d d' x : W, ∀ n : ℤ, (u = 1 ∨ u = cs.simple 0) → (u' = 1 ∨ u' = cs.simple 0) → d ∈ D cs → d' ∈ D cs →
      (x ∈ T cs ∨ x ∈ F cs) → π (u * d * x * (u' * d')⁻¹) = turn a b c ^ n →
        ∃ k : ℤ, u * d * x * (u' * d')⁻¹ = tau cs ^ k) : Sh cs a b c χ π R := by
  have πτ : π (tau cs) = turn a b c := by simp [tau, turn, πa, πb, πc]
  have lift : ∀ d ∈ Subgroup.closure {b, c}, ∃ d' ∈ D cs, π d' = d := by
    intro d hd
    have : Subgroup.closure {b, c} = (D cs).map π := by
      rw [D, MonoidHom.map_closure, Set.image_pair, πb, πc]
    rw [this] at hd; exact Subgroup.mem_map.1 hd
  refine ⟨⟨⟨πa, πb, πc⟩, L, fun x hx hy => ?_, ?_, fun u u' d d' x n h1 h2 h3 h4 h5 => pw u u' d d' x n h1 h2 h3 h4 (Or.inl h5)⟩,
    inj, hR, pw⟩
  · obtain ⟨x, kx, rfl⟩ := lift x hx
    obtain ⟨z, hz, hz'⟩ := lift _ hy
    have e := inj (s0 * x * s0 * z⁻¹) (((Few.s0'.mul (Few.ofD kx)).mul Few.s0').mul (Few.ofD hz).inv |>.mono (by omega)) (by
      rw [map_mul, map_inv, hz', map_mul, map_mul, πa, mul_inv_cancel])
    rw [fix_aD cs kx (mul_inv_eq_one.1 e ▸ hz), map_one]
  · by_contra h
    have h0 := orderOf_pos (turn a b c)
    set k := orderOf (turn a b c) with hk
    have h1 := inj (tau cs ^ k) ((Few.tau.pow k).mono (by omega)) (by
      rw [map_pow, πτ, hk, pow_orderOf_eq_one])
    have := loop_inj cs (z := 1) (z' := tau cs ^ (k : ℤ)) (d := 1) (lp1 cs) (Or.inl ⟨k, rfl, rfl⟩) (one_mem _) (by
      rw [zpow_natCast, h1]; simp)
    omega

variable (S : Sh cs a b c χ π R)
include S

/-- The condition (F). -/
theorem loopF [Finite G] : LoopF a b c (Subgroup.closure {b, c}) :=
  S.toPs.loopF_of fun u u' d d' x n h1 h2 h3 h4 h5 => S.pw u u' d d' x n h1 h2 h3 h4 (Or.inr h5)

end Sh

end Tiling
