import SmallOrders.Long
import SmallOrders.Finite
import SmallOrders.Places
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Theorem S of `lovasz/SMALL_ORDERS.md`: reductions of three fixed reflections with angles `π/3`, `π/m` and
`π/l`, or disjoint mirrors in place of the last one, modulo the primes of degree one of a number field. -/

open Finset
open Classical

namespace SmallOrders

open Matrix MatrixGroups HardCase
open NoShort

/-! ### The numbers `2 cos (π/n)` -/

lemma cheb_sin (θ : ℝ) (k : ℕ) : cheb (2 * Real.cos θ) k * Real.sin θ = Real.sin (k * θ) ∧
    cheb (2 * Real.cos θ) (k + 1) * Real.sin θ = Real.sin ((k + 1 : ℕ) * θ) := by
  induction k with
  | zero => simp [cheb]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : cheb (2 * Real.cos θ) (k + 1 + 1) =
        2 * Real.cos θ * cheb (2 * Real.cos θ) (k + 1) - cheb (2 * Real.cos θ) k := rfl
    have h1 : ((k + 1 + 1 : ℕ) : ℝ) * θ = (k + 1 : ℕ) * θ + θ := by push_cast; ring
    have h2 : (k : ℝ) * θ = (k + 1 : ℕ) * θ - θ := by push_cast; ring
    rw [e, sub_mul, mul_assoc, ih.1, ih.2, h1, h2, Real.sin_add, Real.sin_sub]
    ring

/-- What is needed about `x = 2 cos (π/n)`. -/
lemma angle {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : x = 2 * Real.cos (Real.pi / n)) :
    cheb x n = 0 ∧ (∀ k, (n = 0 ∨ k ≤ n) → 0 ≤ cheb x k) ∧ 0 < x ∧ 2 ≤ x ^ 2 ∧ x ^ 2 ≠ 4 := by
  subst hx
  have hπ := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h4 : Real.pi / n ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left hπ.le (by norm_num) (by exact_mod_cast hn)
  have h0 : 0 < Real.pi / n := by positivity
  have hs : 0 < Real.sin (Real.pi / n) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : √2 / 2 ≤ Real.cos (Real.pi / n) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h4
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, ?_, by linarith, by nlinarith, ?_⟩
  · have := (cheb_sin (Real.pi / n) n).1
    rw [mul_div_cancel₀ _ hn0.ne', Real.sin_pi] at this
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  · intro k hk
    have hk : k ≤ n := hk.resolve_left (by omega)
    have := (cheb_sin (Real.pi / n) k).1
    have h5 : 0 ≤ Real.sin (k * (Real.pi / n)) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [mul_div_assoc', div_le_iff₀ hn0, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hπ.le
    rw [← this] at h5
    exact nonneg_of_mul_nonneg_left h5 hs
  · intro h
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / n), mul_pos hs hs]

/-! ### Words modulo a prime -/

variable {K : Type} [Field K] [NumberField K] {N₀ : ℕ} {a b c : GL (Fin 2) (SInt K N₀)} {β γ : SInt K N₀}

/-- A word that is a scalar matrix is 1 in the triangle group. -/
lemma word_tri (σ : K →+* ℝ) (h : Mir a b c β γ) {m l : ℕ} (hm : cheb (σ β) m = 0) (hl : cheb (σ γ) l = 0)
    (pm : ∀ k, (m = 0 ∨ k ≤ m) → 0 ≤ cheb (σ β) k) (pl : ∀ k, (l = 0 ∨ k ≤ l) → 0 ≤ cheb (σ γ) k)
    (hβ : (σ β) ^ 2 ≠ 4) (hk : (σ β) ^ 2 + (σ γ) ^ 2 + σ β * σ γ ≠ 3) {L : List (Fin 3)}
    (hL : Sc (val a b c L).1) : val (ta m l) (tb m l) (tc m l) L = 1 := by
  let s : SInt K N₀ →+* ℝ := σ.comp (SInt K N₀).subtype
  obtain ⟨r, hr⟩ := hL
  refine faithful (h.map s) hm hl pm pl hβ hk L (s := s r) ?_
  rw [← val_map, rd_val, hr]
  ext i j
  simp [Matrix.one_apply, apply_ite s]

lemma cheb_zero_of (σ : K →+* ℝ) {n : ℕ} (h : cheb (σ β) n = 0) : cheb β n = 0 := by
  let s : SInt K N₀ →+* ℝ := σ.comp (SInt K N₀).subtype
  have sinj : Function.Injective s := σ.injective.comp Subtype.val_injective
  exact sinj (by rw [cheb_map, map_zero]; exact h)

lemma hamCay_iff {Q : Type} [Group Q] {a b c : Q} : HamCay a b c ↔
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({⟨a, ma⟩, ⟨b, mb⟩, ⟨c, mc⟩} :
      Set (Subgroup.closure ({a, b, c} : Set Q)))).Walk g g, w.IsHamiltonianCycle := by
  unfold HamCay
  rw [preimage_gen]

lemma finite_pgl {p : ℕ} [Fact p.Prime] : Finite PGL(2, ZMod p) :=
  Finite.of_surjective _ ProjGenLinGroup.mk_surjective

/-- **Theorem S, finite orders.** Nothing is assumed. Let `m, l ≥ 4` and let `a, b, c` be reflections over
`𝓞_K[1/N₀]` whose mirrors meet at the angles `π/3` (`a`, `b`), `π/m` (`b`, `c`) and `π/l` (`a`, `c`). For
all but finitely many primes of degree one the Cayley graph of the reduction has a Hamilton cycle. -/
theorem theoremS_finite (σ : K →+* ℝ) (hN₀ : 1 ≤ N₀) (h : Mir a b c β γ) {m l : ℕ} (hm : 4 ≤ m)
    (hl : 4 ≤ l) (hβ : σ β = 2 * Real.cos (Real.pi / m)) (hγ : σ γ = 2 * Real.cos (Real.pi / l)) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ ¬ Ham a b c e}.Finite := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := angle hm hβ
  obtain ⟨l1, l2, l3, l4, l5⟩ := angle hl hγ
  refine (words_finite hN₀ a b c (2 * (m + l) * (256 * (m + l) + 17))).subset ?_
  rintro ⟨p, ψ⟩ ⟨hp, hH⟩
  refine ⟨hp, ?_⟩
  by_contra hno
  apply hH
  simp only at hp hno
  push Not at hno
  have : Fact p.Prime := ⟨hp⟩
  have := finite_pgl (p := p)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := rels_pgl (m := m) (l := l) (h.map ψ)
    (by rw [← cheb_map, cheb_zero_of σ m1, map_zero]) (by rw [← cheb_map, cheb_zero_of σ l1, map_zero])
  change HamCay (cl (rd ψ a)) (cl (rd ψ b)) (cl (rd ψ c))
  rw [hamCay_iff]
  have : Fintype (Subgroup.closure ({cl (rd ψ a), cl (rd ψ b), cl (rd ψ c)} : Set PGL(2, ZMod p))) :=
    Fintype.ofFinite _
  refine finite_words m l hm hl _ _ _ closure_gen (Subtype.ext r1) (Subtype.ext r2) (Subtype.ext r3)
    (Subtype.ext r4) (Subtype.ext r5) (Subtype.ext r6) fun L hL h1 => ?_
  have h2 := congrArg (Subgroup.subtype _) h1
  rw [val_map, map_one] at h2
  refine word_tri σ h m1 l1 m2 l2 m5 (by nlinarith [mul_pos m3 l3]) ?_
  by_contra h3
  exact hno L hL h3 ((val_cl ψ a b c L).1 h2)

/-- **Theorem S, one infinite order.** Let `m ≥ 4` and let `a, b, c` be reflections over `𝓞_K[1/N₀]`; the
mirrors of `a`, `b` meet at angle `π/3`, those of `b`, `c` at angle `π/m`, and those of `a`, `c` are disjoint
(`σ γ > 2`). For all but finitely many primes of degree one the Cayley graph of the reduction has a Hamilton
cycle. Assumed: the theorem of Salehi Golsefidy and Varjú. -/
theorem theoremS_infinite (hSV : SalehiVarju) (σ : K →+* ℝ) (hN₀ : 1 ≤ N₀) (h : Mir a b c β γ) {m : ℕ}
    (hm : 4 ≤ m) (hβ : σ β = 2 * Real.cos (Real.pi / m)) (hγ : 2 < σ γ) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ ¬ Ham a b c e}.Finite := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := angle (by omega) hβ
  obtain ⟨ε, hε, P₀, hexp⟩ := expand hSV h σ m3 hγ
  obtain ⟨J, hJ⟩ := exists_nat_gt (32 * (m : ℝ) ^ 2 / (ε / 4))
  rw [div_lt_iff₀ (by positivity), mul_comm] at hJ
  set N := 128 * m + 16 + (4 * J + 12) with hN
  refine ((words_finite hN₀ a b c (2 * m * (2 * N + 1) + 6)).union (small_finite hN₀ P₀)).subset ?_
  rintro ⟨p, ψ⟩ ⟨hp, hH⟩
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨hno, hP⟩ := hno
  apply hH
  simp only [Set.mem_ofPred_eq, not_and, not_exists] at hp hno hP
  have hno := hno hp
  have hP := hP hp
  have : Fact p.Prime := ⟨hp⟩
  have := finite_pgl (p := p)
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := rels_pgl (m := m) (l := 0) (h.map ψ)
    (by rw [← cheb_map, cheb_zero_of σ m1, map_zero]) rfl
  change HamCay (cl (rd ψ a)) (cl (rd ψ b)) (cl (rd ψ c))
  rw [hamCay_iff]
  have : Fintype (Subgroup.closure ({cl (rd ψ a), cl (rd ψ b), cl (rd ψ c)} : Set PGL(2, ZMod p))) :=
    Fintype.ofFinite _
  have hexp' := hexp p ψ (by omega)
  set A : Subgroup.closure ({cl (rd ψ a), cl (rd ψ b), cl (rd ψ c)} : Set PGL(2, ZMod p)) :=
    ⟨cl (rd ψ a), ma⟩ with hA
  set B : Subgroup.closure ({cl (rd ψ a), cl (rd ψ b), cl (rd ψ c)} : Set PGL(2, ZMod p)) :=
    ⟨cl (rd ψ b), mb⟩ with hB
  set C : Subgroup.closure ({cl (rd ψ a), cl (rd ψ b), cl (rd ψ c)} : Set PGL(2, ZMod p)) :=
    ⟨cl (rd ψ c), mc⟩ with hC
  have hgen : Subgroup.closure {A, B, C} = ⊤ := closure_gen
  have sA : A ^ 2 = 1 := Subtype.ext r1
  have sB : B ^ 2 = 1 := Subtype.ext r2
  have sC : C ^ 2 = 1 := Subtype.ext r3
  have sAB : (A * B) ^ 3 = 1 := Subtype.ext r4
  have sBC : (B * C) ^ m = 1 := Subtype.ext r5
  -- short words
  have short : ∀ L : List (Fin 3), L.length ≤ 2 * m * (2 * N + 1) + 6 → val A B C L = 1 →
      val (ta m 0) (tb m 0) (tc m 0) L = 1 := by
    intro L hL h1
    have h2 := congrArg (Subgroup.subtype _) h1
    rw [val_map, map_one] at h2
    refine word_tri σ h m1 rfl m2 (fun k _ => ?_) m5 (by nlinarith [mul_pos m3 (by linarith : 0 < σ γ)]) ?_
    · rcases k with _ | k
      · exact le_rfl
      · exact (cheb_pos hγ.le k).1.le
    · by_contra h3
      exact hno L hL h3 ((val_cl ψ a b c L).1 h2)
  have down : ∀ l : ℕ, ∀ L : List (Fin 3), val (ta m 0) (tb m 0) (tc m 0) L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1 := by
    intro l L h1
    obtain ⟨φ, e1, e2, e3⟩ := NoShort.exists_hom (m := m) (l := 0) (a := ta m l) (b := tb m l) (c := tc m l)
      (by rw [pow_two]; exact ta2) (by rw [pow_two]; exact tb2) (by rw [pow_two]; exact tc2) tab tbc (pow_zero _)
    rw [← e1, ← e2, ← e3, ← val_map, h1, map_one]
  -- the order of `ac`
  set l := orderOf (A * C) with hl'
  have hl0 : 0 < l := orderOf_pos _
  have hl : 4 ≤ l := by
    by_contra hc
    have h1 := down 7 _ (short (List.replicate l [0, 2]).flatten (by simp; omega)
      (by
        rw [val_pow, show NoShort.val A B C [0, 2] = A * C by simp [NoShort.val]]
        exact pow_orderOf_eq_one _))
    rw [val_pow] at h1
    obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) (show 4 ≤ 7 by norm_num)
    have E := tri_geo d (show 3 ≤ m by omega) (show 4 ≤ 7 by norm_num)
    have h2 : (ta m 7 * tc m 7) ^ l = 1 := by simpa [NoShort.val] using h1
    have := Nat.le_of_dvd hl0 (E.ac_ord l (by rw [h2]; exact Subgroup.one_mem _))
    omega
  rcases (show m = 4 ∨ 5 ≤ m by omega) with rfl | hm
  · obtain ⟨⟨oa, ob, oc⟩, ⟨n1, n2, n3⟩, o1⟩ := orders (by omega) hl sA sB sC sBC
      fun L hL h1 => down l L (short L (by omega) h1)
    exact Order4.hamilton_cycle_of_order4 A B C oa ob oc n1 n2 n3 hgen sAB (.inr o1)
  obtain ⟨f, fa, fb, fc⟩ := NoShort.exists_hom (m := m) (l := l) sA sB sC sAB sBC (pow_orderOf_eq_one _)
  have hS : NoShortRel f (ta m l) (tb m l) (tc m l) N :=
    noShortRel_of_words hm hl fun L hL h1 => by
      rw [fa, fb, fc] at h1
      exact down l L (short L (by omega) h1)
  have hE : ∀ χ : _ →* ℤˣ, χ (f (ta m l)) = -1 → χ (f (tb m l)) = -1 → χ (f (tc m l)) = -1 →
      Exp (f (ta m l)) (DD f (tb m l) (tc m l)) (ε / 4) := by
    intro χ xa xb xc
    rw [fa] at xa; rw [fb] at xb; rw [fc] at xc
    have h1 : CayExpands (gset (A * B) (A * C)) ε :=
      CayExpands.of_map (Subgroup.subtype _) (Subgroup.subtype_injective _) (by
        rw [gset_map]; exact hexp')
    have hb1 : B ≠ 1 := fun h => by rw [h, map_one] at xb; exact absurd xb (by decide)
    have := exp_of_cay (by rw [← pow_two, sA]) (by rw [← pow_two, sB]) (by rw [← pow_two, sC]) hb1 hgen xa xb xc
      hε h1 (D := DD f (tb m l) (tc m l)) (Subgroup.subset_closure (by simp [fb]))
      (Subgroup.subset_closure (by simp [fc]))
    rwa [fa]
  have := hamilton_long hm hl (by omega) hS (surj_of_gen (by rw [fa, fb, fc]; exact hgen))
    (by positivity : 0 < ε / 4) hE (J := J) (by linarith) (by omega)
  rwa [fa, fb, fc] at this

/-- The angle of two mirrors, or none: `x = 2 cos (π/l)` with `l ≥ k`, or `x > 2`. -/
def AngleOrDisjoint (k : ℕ) (x : ℝ) : Prop := (∃ l : ℕ, k ≤ l ∧ x = 2 * Real.cos (Real.pi / l)) ∨ 2 < x

/-- **Theorem S** of `SMALL_ORDERS.md`. Let `K` be a number field with a real embedding `σ`, `7 ≤ m < ∞` and
`16 ≤ l ≤ ∞`. Let `a, b, c` be 2 × 2 matrices of trace 0 and determinant -1 over `𝓞_K[1/N₀]` with
`tr ab = -1`, `tr bc = -β`, `tr ac = -γ`, where `σ β = 2 cos (π/m)`, and `σ γ = 2 cos (π/l)`, or `σ γ > 2` in
the case `l = ∞`. So `a, b, c` are reflections of the hyperbolic plane with angles `π/3`, `π/m`, `π/l`. For all
but finitely many primes of degree one, the Cayley graph of the group that the reductions of `a, b, c` generate
in `PGL(2, p)` has a Hamilton cycle. Assumed: the theorem of Salehi Golsefidy and Varjú, used only for
`l = ∞`. -/
theorem theoremS (hSV : SalehiVarju) (σ : K →+* ℝ) (hN₀ : 1 ≤ N₀) (h : Mir a b c β γ) {m : ℕ} (hm : 7 ≤ m)
    (hβ : σ β = 2 * Real.cos (Real.pi / m)) (hγ : AngleOrDisjoint 16 (σ γ)) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ ¬ Ham a b c e}.Finite := by
  rcases hγ with ⟨l, hl, hγ⟩ | hγ
  · exact theoremS_finite σ hN₀ h (by omega) (by omega) hβ hγ
  · exact theoremS_infinite hSV σ hN₀ h (by omega) hβ hγ

/-- **Theorem S with `a` and `b` exchanged**: the mirrors of `a`, `c` meet at angle `π/m`, and those of `b`,
`c` meet at angle `π/l` or are disjoint. -/
theorem theoremS' (hSV : SalehiVarju) (σ : K →+* ℝ) (hN₀ : 1 ≤ N₀) (h : Mir a b c β γ) {m : ℕ} (hm : 7 ≤ m)
    (hγ : σ γ = 2 * Real.cos (Real.pi / m)) (hβ : AngleOrDisjoint 16 (σ β)) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ ¬ Ham a b c e}.Finite := by
  refine (theoremS hSV σ hN₀ (swap_mir h) hm hγ hβ).subset ?_
  rintro e ⟨he, h1⟩
  refine ⟨he, fun h2 => h1 ?_⟩
  unfold Ham HamCay at h2 ⊢
  rwa [Set.insert_comm]

end SmallOrders

#print axioms SmallOrders.theoremS_finite
#print axioms SmallOrders.theoremS_infinite
#print axioms SmallOrders.theoremS
#print axioms SmallOrders.theoremS'
