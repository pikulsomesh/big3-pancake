import SquareNormal.Count
import Zigzag.Glue
import Mathlib.Data.ZMod.Basic

/-! The 2-factor, and when it is one cycle.

If the 2-factor is one cycle modulo the powers of `t`, but not one cycle, then for some prime `p` that
divides the order of `t` there is a function with values modulo `p` that is constant along the 2-factor and
goes up by 1 under `t`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog)
open SimpleGraph
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- The Cayley graph has a Hamilton cycle. -/
abbrev Ham (a b c : G) : Prop :=
  ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma a1 : a ≠ 1 := fun h => H.aE (h ▸ Subgroup.one_mem _)
lemma c1 : c ≠ 1 := fun h => H.cE (h ▸ Subgroup.one_mem _)
lemma hbc : b ≠ c := fun h => H.cE (h ▸ H.bE)

/-- The 2-factor: all `c`-edges, the `a`-edges of switched `ab`-cycles, the other `b`-edges. -/
def factor (H : Setup a b c) (I : Finset ℕ) (g : ℕ → G) : SimpleGraph G where
  Adj u v := v = u * c ∨ (Tog a b I g u ∧ v = u * a) ∨ (¬ Tog a b I g u ∧ v = u * b)
  symm := ⟨by
    rintro u v (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact Or.inl (H.rcc u).symm
    · exact Or.inr (Or.inl ⟨(H.tog_a u).2 h, (H.raa u).symm⟩)
    · exact Or.inr (Or.inr ⟨fun h' => h ((H.tog_E H.bE u).1 h'), (H.rbb u).symm⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact H.c1 (by simpa using h.symm)
    · exact H.a1 (by simpa using h.symm)
    · exact H.b1 (by simpa using h.symm)⟩

/-- A connected 2-factor is a Hamilton cycle. -/
lemma ham_of_conn [Fintype G] (I : Finset ℕ) (g : ℕ → G) (h : ∀ v, (H.factor I g).Reachable 1 v) :
    Ham a b c := by
  refine Zigzag.ham_of_factor (H.factor I g) _ ?_ ?_ h
  · intro u v h
    have hne := h.ne
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, ?_⟩
    exacts [⟨c, by simp, Or.inl h.symm⟩, ⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases hu : Tog a b I g u
    · have : (H.factor I g).neighborSet u = {u * c, u * a} := by
        ext v; simp [SimpleGraph.mem_neighborSet, factor, hu]
      rw [this, Set.ncard_pair fun h => H.ac (mul_left_cancel h).symm]
    · have : (H.factor I g).neighborSet u = {u * c, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, factor, hu]
      rw [this, Set.ncard_pair fun h => H.hbc (mul_left_cancel h).symm]

variable {I : Finset ℕ} {g : ℕ → G}

lemma adj_t {u v : G} (h : (H.factor I g).Adj u v) : (H.factor I g).Adj (t * u) (t * v) := by
  rcases h with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl (mul_assoc _ _ _).symm
  · exact Or.inr (Or.inl ⟨(H.tog_t u).2 h, (mul_assoc _ _ _).symm⟩)
  · exact Or.inr (Or.inr ⟨fun h' => h ((H.tog_t u).1 h'), (mul_assoc _ _ _).symm⟩)

lemma reach_t {u v : G} (h : (H.factor I g).Reachable u v) :
    (H.factor I g).Reachable (t * u) (t * v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons k _ ih => exact (H.adj_t k).reachable.trans ih

lemma reach_t_pow (k : ℕ) {u v : G} (h : (H.factor I g).Reachable u v) :
    (H.factor I g).Reachable (t ^ k * u) (t ^ k * v) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ', mul_assoc t _ u, mul_assoc t _ v]; exact H.reach_t ih

lemma reach_t_zpow [Finite G] (k : ℤ) {u v : G} (h : (H.factor I g).Reachable u v) :
    (H.factor I g).Reachable (t ^ k * u) (t ^ k * v) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, t ^ n = t ^ k := by
    have := (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.2
      (Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) k)
    exact this
  rw [← hn]; exact H.reach_t_pow n h

/-- The connectivity criterion. -/
theorem conn [Finite G]
    (h1 : ∀ f : G → ZMod 2, Good a b c I g f → (∀ u, f (u * t) = f u) → ∀ u v, f u = f v)
    (h2 : ∀ p : ℕ, p.Prime → p ∣ orderOf t → ∀ f : G → ZMod p, Good a b c I g f →
      (∀ u, f (t * u) = f u + 1) → False) : ∀ v, (H.factor I g).Reachable 1 v := by
  set F := H.factor I g with hF
  have tt : ∀ (i j : ℤ) (x : G), t ^ i * (t ^ j * x) = t ^ (i + j) * x := by
    intro i j x; rw [zpow_add, mul_assoc (t ^ i) _ x]
  -- one cycle modulo the powers of `t`
  have s1 : ∀ v, ∃ j : ℤ, F.Reachable (t ^ j) v := by
    have step : ∀ u w, F.Adj u w → (if ∃ j : ℤ, F.Reachable (t ^ j) w then (1 : ZMod 2) else 0) =
        if ∃ j : ℤ, F.Reachable (t ^ j) u then 1 else 0 := by
      intro u w h
      have : (∃ j : ℤ, F.Reachable (t ^ j) w) ↔ ∃ j : ℤ, F.Reachable (t ^ j) u :=
        ⟨fun ⟨j, h'⟩ => ⟨j, h'.trans h.symm.reachable⟩, fun ⟨j, h'⟩ => ⟨j, h'.trans h.reachable⟩⟩
      simp only [this]
    intro v
    have := h1 (fun u => if ∃ j : ℤ, F.Reachable (t ^ j) u then (1 : ZMod 2) else 0)
      ⟨fun u => step _ _ (Or.inl rfl), fun u hu => step _ _ (Or.inr (Or.inl ⟨hu, rfl⟩)),
      fun u hu => step _ _ (Or.inr (Or.inr ⟨hu, rfl⟩))⟩ (fun u => ?_) 1 v
    · by_contra hv
      have h0 : ∃ j : ℤ, F.Reachable (t ^ j) 1 := ⟨0, by rw [zpow_zero]⟩
      simp [hv, h0] at this
    · have : (∃ j : ℤ, F.Reachable (t ^ j) (u * t)) ↔ ∃ j : ℤ, F.Reachable (t ^ j) u := by
        obtain ⟨k, hk⟩ := H.t_conj u
        have e : u * t = t ^ k * u := by rw [← hk]; group
        rw [e]
        constructor
        · rintro ⟨j, hj⟩
          have := H.reach_t_zpow (-k) hj
          rw [tt, neg_add_cancel, zpow_zero, one_mul, ← zpow_add] at this
          exact ⟨_, this⟩
        · rintro ⟨j, hj⟩
          have := H.reach_t_zpow k hj
          rw [← zpow_add] at this
          exact ⟨_, this⟩
      simp only [this]
  -- the powers of `t` on the cycle of 1
  let K : AddSubgroup ℤ :=
    { carrier := {j | F.Reachable 1 (t ^ j)}
      zero_mem' := by simp
      add_mem' := by
        intro i j hi hj
        have := H.reach_t_zpow i hj
        rw [mul_one, ← zpow_add] at this
        exact hi.trans this
      neg_mem' := by
        intro i hi
        have := H.reach_t_zpow (-i) hi
        rw [mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at this
        exact this.symm }
  have hK : ∀ j : ℤ, j ∈ K ↔ F.Reachable 1 (t ^ j) := fun j => Iff.rfl
  by_cases h1K : (1 : ℤ) ∈ K
  · intro v
    obtain ⟨j, hj⟩ := s1 v
    have : j ∈ K := by
      have := K.zsmul_mem h1K j
      simpa using this
    exact ((hK j).1 this).trans hj
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ y, y ∈ K ↔ d ∣ y := by
      obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic K).exists_zsmul_surjective
      refine ⟨d, fun y => ⟨fun hy => ?_, ?_⟩⟩
      · obtain ⟨x, hx⟩ := hd ⟨y, hy⟩
        have := congrArg Subtype.val hx
        simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
        exact ⟨x, by rw [mul_comm]; exact this.symm⟩
      · rintro ⟨x, rfl⟩
        have := K.zsmul_mem d.2 x
        rwa [smul_eq_mul, mul_comm] at this
    have ho : (orderOf t : ℤ) ∈ K := by rw [hK, zpow_natCast, pow_orderOf_eq_one]
    rw [hd] at ho h1K
    have hd1 : d.natAbs ≠ 1 := fun h => h1K (Int.isUnit_iff_natAbs_eq.2 h).dvd
    have hp := Nat.minFac_prime hd1
    have hpd : ((d.natAbs.minFac : ℕ) : ℤ) ∣ d := Int.natCast_dvd.2 (Nat.minFac_dvd _)
    choose j hj using s1
    have wd : ∀ {x y : ℤ} {u : G}, F.Reachable (t ^ x) u → F.Reachable (t ^ y) u →
        ((x : ℤ) : ZMod d.natAbs.minFac) = y := by
      intro x y u hx hy
      have h3 : F.Reachable 1 (t ^ (y - x)) := by
        have := H.reach_t_zpow (-x) (hx.trans hy.symm)
        rwa [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero, neg_add_eq_sub] at this
      have h4 : d ∣ y - x := by rw [← hd]; exact h3
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (hpd.trans h4)
    refine h2 _ hp (Int.natCast_dvd_natCast.1 (hpd.trans ho)) (fun u => ((j u : ℤ) : ZMod _)) ⟨?_, ?_, ?_⟩ ?_
    · intro u
      exact wd (hj (u * c)) ((hj u).trans (Adj.reachable (Or.inl rfl)))
    · intro u hu
      exact wd (hj (u * a)) ((hj u).trans (Adj.reachable (Or.inr (Or.inl ⟨hu, rfl⟩))))
    · intro u hu
      exact wd (hj (u * b)) ((hj u).trans (Adj.reachable (Or.inr (Or.inr ⟨hu, rfl⟩))))
    · intro u
      have h3 : F.Reachable (t ^ (j u + 1)) (t * u) := by
        have := H.reach_t (hj u)
        rwa [← zpow_one_add, add_comm] at this
      have := wd (hj (t * u)) h3
      simpa using this

/-- How conjugation acts on the powers of `t`, modulo a divisor `p` of its order. -/
lemma exists_e {p : ℕ} (hp : p ∣ orderOf t) : ∃ e : G → ZMod p, (∀ x y, e (x * y) = e x * e y) ∧
    e a = -1 ∧ e b = -1 ∧ e c * e c = 1 ∧ (∀ (y : G) (j : ℤ), y * t * y⁻¹ = t ^ j → e y = j) := by
  choose j hj using H.t_conj
  have wd : ∀ {x y : ℤ}, t ^ x = t ^ y → ((x : ℤ) : ZMod p) = y := by
    intro x y h
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ?_
    exact (Int.natCast_dvd_natCast.2 hp).trans (orderOf_dvd_sub_iff_zpow_eq_zpow.2 h.symm)
  have h5 : ∀ (y : G) (i : ℤ), y * t * y⁻¹ = t ^ i → ((j y : ℤ) : ZMod p) = i := fun y i h =>
    wd ((hj y).symm.trans h)
  have hm : ∀ x y, ((j (x * y) : ℤ) : ZMod p) = j x * j y := by
    intro x y
    rw [← Int.cast_mul]
    refine h5 _ _ ?_
    calc x * y * t * (x * y)⁻¹ = x * (y * t * y⁻¹) * x⁻¹ := by group
      _ = (x * t * x⁻¹) ^ j y := by rw [hj y, conj_zpow]
      _ = _ := by rw [hj x, zpow_mul]
  refine ⟨fun y => j y, hm, ?_, ?_, ?_, h5⟩
  · exact (h5 a (-1) (by rw [H.ata, zpow_neg_one])).trans (by simp)
  · exact (h5 b (-1) (by rw [H.btb, zpow_neg_one])).trans (by simp)
  · rw [← hm, H.cc, h5 1 1 (by simp)]; simp

end Setup
end SquareNormal
