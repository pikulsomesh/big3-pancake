import SmallM.Line
import Explicit.Faces
import Explicit.Transfer

/-! **Closed chains of five hexagons.** In the tiling a closed chain of 5 hexagons goes around a face: all
five turns are `c` (`Tiling.five`). The proof compares heights: seen from one point of the chain, the higher
of the two opposite points has no higher neighbour in the chain, so its turn is `c`. The same holds in `G` if
the relations with at most 5 letters `a` hold in the tiling (`five_of`). -/

namespace Tiling

open Tits

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "a" => cs.simple 0
local notation "b" => cs.simple 1
local notation "c" => cs.simple 2

lemma ht_D_mul (g : W) {d : W} (hd : d ∈ D cs) : ht cs (d * g) = ht cs g := by
  unfold ht
  rw [map_mul, Module.End.mul_apply, D0 cs hd]

/-- Of two opposite turns one is `c`, and both are if the points are equally high. -/
lemma five_opp {x₁ x₂ x₃ x₄ x₅ : W} (h1 : x₁ ∈ D cs) (h2 : x₂ ∈ D cs) (h3 : x₃ ∈ D cs) (h4 : x₄ ∈ D cs)
    (h5 : x₅ ∈ D cs) (n1 : x₁ ≠ 1) (n2 : x₂ ≠ 1 ∧ x₂ ≠ b) (n3 : x₃ ≠ 1 ∧ x₃ ≠ b) (n4 : x₄ ≠ 1)
    (h : a * x₁ * a * x₂ * a * x₃ * a * x₄ * a * x₅ = 1) :
    (val cs x₄⁻¹ ≤ val cs x₁ → x₂ = c) ∧ (val cs x₁ ≤ val cs x₄⁻¹ → x₃ = c) := by
  have hk := kap_pos hl hm
  have aa : a * a = 1 := cs.simple_mul_simple_self 0
  have ha1 : ht cs a = 1 + 2 * kap l m := by
    have := ht_nb cs 1 (D cs).one_mem
    rw [one_mul, one_mul, ht_one, map_one] at this
    rw [this]; simp [e]
  have q2 := ht_ada cs x₁ h1
  have q3 : ht cs (a * x₁ * a * x₂ * a) = 1 + 4 * kap l m * val cs x₄⁻¹ := by
    have e1 : a * x₁ * a * x₂ * a = x₅⁻¹ * (a * x₄⁻¹ * a) * x₃⁻¹ := by
      have : a * x₁ * a * x₂ * a = (x₃ * a * x₄ * a * x₅)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← h]; group
      rw [this]; simp only [mul_inv_rev, cs.inv_simple, mul_assoc]
    rw [e1, ht_mul_D cs _ ((D cs).inv_mem h3), ht_D_mul cs _ ((D cs).inv_mem h5), ht_ada cs _ ((D cs).inv_mem h4)]
  have v1 := val_ge cs h1 n1
  have v4 := val_ge cs ((D cs).inv_mem h4) (inv_ne_one.2 n4)
  constructor
  · intro hv
    have k1 : ht cs (a * x₁ * a * 1 * a) ≤ ht cs (a * x₁ * a) := by
      rw [mul_one, mul_assoc (a * x₁) a a, aa, mul_one, ht_mul_D cs _ h1, ha1, q2]; nlinarith
    have k2 : ht cs (a * x₁ * a * x₂ * a) ≤ ht cs (a * x₁ * a) := by rw [q3, q2]; nlinarith
    rcases down cs (D cs).one_mem h2 k1 k2 with e | e | e
    · exact absurd e n2.1
    · exact absurd (e.trans (one_mul _)) n2.2
    · exact e.trans (one_mul _)
  · intro hv
    have k1 : ht cs (a * x₁ * a * x₂ * a * 1 * a) ≤ ht cs (a * x₁ * a * x₂ * a) := by
      rw [mul_one, mul_assoc (a * x₁ * a * x₂) a a, aa, mul_one, ht_mul_D cs _ h2, q3, q2]; nlinarith
    have k2 : ht cs (a * x₁ * a * x₂ * a * x₃ * a) ≤ ht cs (a * x₁ * a * x₂ * a) := by
      have e1 : a * x₁ * a * x₂ * a * x₃ * a = x₅⁻¹ * a * x₄⁻¹ := by
        have : a * x₁ * a * x₂ * a * x₃ * a = (x₄ * a * x₅)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← h]; group
        rw [this]; simp only [mul_inv_rev, cs.inv_simple, mul_assoc]
      rw [e1, ht_mul_D cs _ ((D cs).inv_mem h4), ht_D_mul cs _ ((D cs).inv_mem h5), ha1, q3]; nlinarith
    rcases down cs (D cs).one_mem h3 k1 k2 with e | e | e
    · exact absurd e n3.1
    · exact absurd (e.trans (one_mul _)) n3.2
    · exact e.trans (one_mul _)

/-- **Closed chains of five hexagons in the tiling.** -/
theorem five {x₁ x₂ x₃ x₄ x₅ : W} (h1 : x₁ ∈ D cs) (h2 : x₂ ∈ D cs) (h3 : x₃ ∈ D cs) (h4 : x₄ ∈ D cs)
    (h5 : x₅ ∈ D cs) (n1 : x₁ ≠ 1 ∧ x₁ ≠ b) (n2 : x₂ ≠ 1 ∧ x₂ ≠ b) (n3 : x₃ ≠ 1 ∧ x₃ ≠ b)
    (n4 : x₄ ≠ 1 ∧ x₄ ≠ b) (n5 : x₅ ≠ 1 ∧ x₅ ≠ b)
    (h : a * x₁ * a * x₂ * a * x₃ * a * x₄ * a * x₅ = 1) : x₅ = c := by
  by_contra hc
  have rot : ∀ {y z : W}, y * z = 1 → z * y = 1 := fun h => by rw [eq_inv_of_mul_eq_one_left h, mul_inv_cancel]
  have r1 : a * x₂ * a * x₃ * a * x₄ * a * x₅ * a * x₁ = 1 := by
    have := rot (y := a * x₁) (z := a * x₂ * a * x₃ * a * x₄ * a * x₅) (by rw [← h]; group)
    rw [← this]; group
  have r2 : a * x₃ * a * x₄ * a * x₅ * a * x₁ * a * x₂ = 1 := by
    have := rot (y := a * x₂) (z := a * x₃ * a * x₄ * a * x₅ * a * x₁) (by rw [← r1]; group)
    rw [← this]; group
  have r3 : a * x₄ * a * x₅ * a * x₁ * a * x₂ * a * x₃ = 1 := by
    have := rot (y := a * x₃) (z := a * x₄ * a * x₅ * a * x₁ * a * x₂) (by rw [← r2]; group)
    rw [← this]; group
  have o3 := five_opp cs h3 h4 h5 h1 h2 n3.1 n4 n5 n1.1 r2
  have o4 := five_opp cs h4 h5 h1 h2 h3 n4.1 n5 n1 n2.1 r3
  have e4 : x₄ = c := (le_total _ _).elim o3.1 fun h => absurd (o3.2 h) hc
  have e1 : x₁ = c := (le_total _ _).elim (fun h => absurd (o4.1 h) hc) o4.2
  have o5 := five_opp cs h1 h2 h3 h4 h5 n1.1 n2 n3 n4.1 h
  have e : val cs x₄⁻¹ = val cs x₁ := by rw [e4, e1, cs.inv_simple]
  rw [e1, o5.1 e.le, o5.2 e.ge, e4] at h
  have h6 : x₅ ∈ F cs := by
    have ac := (F cs).mul_mem (aF cs) (cF cs)
    have : x₅ = (a * c * (a * c) * (a * c) * (a * c) * a)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]; apply rot; rw [← h]; group
    rw [this]
    exact (F cs).inv_mem ((F cs).mul_mem ((F cs).mul_mem ((F cs).mul_mem ((F cs).mul_mem ac ac) ac) ac) (aF cs))
  exact (DF cs h5 h6).elim n5.1 hc

/-- **The tiling has no closed chain of at most four hexagons**, if faces have at least five. -/
theorem no_chain (ord : ∀ n : ℕ, 0 < n → n < 5 → (a * c) ^ n ≠ 1) : (∀ x ∈ D cs, a * x ≠ 1) ∧
    (∀ x₁ x₂, x₁ ∈ D cs → x₂ ∈ D cs → x₁ ≠ 1 → a * x₁ * a * x₂ ≠ 1) ∧
    (∀ x₁ x₂ x₃, x₁ ∈ D cs → x₂ ∈ D cs → x₃ ∈ D cs → (x₁ ≠ 1 ∧ x₁ ≠ b) → (x₂ ≠ 1 ∧ x₂ ≠ b) → (x₃ ≠ 1 ∧ x₃ ≠ b) →
      a * x₁ * a * x₂ * a * x₃ ≠ 1) ∧
    ∀ x₁ x₂ x₃ x₄, x₁ ∈ D cs → x₂ ∈ D cs → x₃ ∈ D cs → x₄ ∈ D cs → (x₁ ≠ 1 ∧ x₁ ≠ b) → (x₂ ≠ 1 ∧ x₂ ≠ b) →
      (x₃ ≠ 1 ∧ x₃ ≠ b) → (x₄ ≠ 1 ∧ x₄ ≠ b) → a * x₁ * a * x₂ * a * x₃ * a * x₄ ≠ 1 := by
  have hk := kap_pos hl hm
  have aa : a * a = 1 := cs.simple_mul_simple_self 0
  have ha1 : ht cs a = 1 + 2 * kap l m := by
    have := ht_nb cs 1 (D cs).one_mem
    rw [one_mul, one_mul, ht_one, map_one] at this
    rw [this]; simp [e]
  have rot : ∀ {y z : W}, y * z = 1 → z * y = 1 := fun h => by rw [eq_inv_of_mul_eq_one_left h, mul_inv_cancel]
  -- the first turn
  have t3 : ∀ {x₁ x₂ x₃ : W}, x₁ ∈ D cs → x₂ ∈ D cs → x₃ ∈ D cs → (x₁ ≠ 1 ∧ x₁ ≠ b) →
      a * x₁ * a * x₂ * a * x₃ = 1 → x₁ = c := by
    intro x₁ x₂ x₃ h1 h2 h3 n1 h
    have e1 : a * x₁ * a = x₃⁻¹ * a * x₂⁻¹ := by
      have : a * x₁ * a = (x₂ * a * x₃)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← h]; group
      rw [this]; simp only [mul_inv_rev, cs.inv_simple, mul_assoc]
    have k1 : ht cs (a * 1 * a) ≤ ht cs a := by rw [mul_one, aa, ht_one, ha1]; linarith
    have k2 : ht cs (a * x₁ * a) ≤ ht cs a := by
      rw [e1, ht_mul_D cs _ ((D cs).inv_mem h2), ht_D_mul cs _ ((D cs).inv_mem h3)]
    rcases down cs (D cs).one_mem h1 k1 k2 with e | e | e
    · exact absurd e n1.1
    · exact absurd (e.trans (one_mul _)) n1.2
    · exact e.trans (one_mul _)
  -- the second turn
  have t4 : ∀ {x₁ x₂ x₃ x₄ : W}, x₁ ∈ D cs → x₂ ∈ D cs → x₃ ∈ D cs → x₄ ∈ D cs → x₁ ≠ 1 → (x₂ ≠ 1 ∧ x₂ ≠ b) →
      a * x₁ * a * x₂ * a * x₃ * a * x₄ = 1 → x₂ = c := by
    intro x₁ x₂ x₃ x₄ h1 h2 h3 h4 n1 n2 h
    have e1 : a * x₁ * a * x₂ * a = x₄⁻¹ * a * x₃⁻¹ := by
      have : a * x₁ * a * x₂ * a = (x₃ * a * x₄)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← h]; group
      rw [this]; simp only [mul_inv_rev, cs.inv_simple, mul_assoc]
    have v1 := val_ge cs h1 n1
    have q := ht_ada cs x₁ h1
    have k1 : ht cs (a * x₁ * a * 1 * a) ≤ ht cs (a * x₁ * a) := by
      rw [mul_one, mul_assoc (a * x₁) a a, aa, mul_one, ht_mul_D cs _ h1, ha1, q]; nlinarith
    have k2 : ht cs (a * x₁ * a * x₂ * a) ≤ ht cs (a * x₁ * a) := by
      rw [e1, ht_mul_D cs _ ((D cs).inv_mem h3), ht_D_mul cs _ ((D cs).inv_mem h4), ha1, q]; nlinarith
    rcases down cs (D cs).one_mem h2 k1 k2 with e | e | e
    · exact absurd e n2.1
    · exact absurd (e.trans (one_mul _)) n2.2
    · exact e.trans (one_mul _)
  refine ⟨fun x hx h => ?_, fun x₁ x₂ h1 h2 n1 h => ?_, fun x₁ x₂ x₃ h1 h2 h3 n1 n2 n3 h => ?_,
    fun x₁ x₂ x₃ x₄ h1 h2 h3 h4 n1 n2 n3 n4 h => ?_⟩
  · exact a_notMem cs (by rw [eq_inv_of_mul_eq_one_left h]; exact (D cs).inv_mem hx)
  · exact n1 (fix_aD cs h1 (by rw [eq_inv_of_mul_eq_one_left h]; exact (D cs).inv_mem h2))
  · have r1 : a * x₂ * a * x₃ * a * x₁ = 1 := by
      have := rot (y := a * x₁) (z := a * x₂ * a * x₃) (by rw [← h]; group)
      rw [← this]; group
    have r2 : a * x₃ * a * x₁ * a * x₂ = 1 := by
      have := rot (y := a * x₂) (z := a * x₃ * a * x₁) (by rw [← r1]; group)
      rw [← this]; group
    rw [t3 h1 h2 h3 n1 h, t3 h2 h3 h1 n2 r1, t3 h3 h1 h2 n3 r2] at h
    exact ord 3 (by omega) (by omega) (by rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc])
  · have r1 : a * x₂ * a * x₃ * a * x₄ * a * x₁ = 1 := by
      have := rot (y := a * x₁) (z := a * x₂ * a * x₃ * a * x₄) (by rw [← h]; group)
      rw [← this]; group
    have r2 : a * x₃ * a * x₄ * a * x₁ * a * x₂ = 1 := by
      have := rot (y := a * x₂) (z := a * x₃ * a * x₄ * a * x₁) (by rw [← r1]; group)
      rw [← this]; group
    have r3 : a * x₄ * a * x₁ * a * x₂ * a * x₃ = 1 := by
      have := rot (y := a * x₃) (z := a * x₄ * a * x₁ * a * x₂) (by rw [← r2]; group)
      rw [← this]; group
    rw [t4 h1 h2 h3 h4 n1.1 n2 h, t4 h2 h3 h4 h1 n2.1 n3 r1, t4 h3 h4 h1 h2 n3.1 n4 r2, t4 h4 h1 h2 h3 n4.1 n1 r3] at h
    exact ord 4 (by omega) (by omega) (by rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc])

end Tiling

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- **A closed chain of five hexagons has only turns `c`.** (By symmetry it is enough to say it for one turn.) -/
def Five (a b c : G) (D : Subgroup G) : Prop := ∀ x₁ x₂ x₃ x₄ x₅ : G, x₁ ∈ D → x₂ ∈ D → x₃ ∈ D → x₄ ∈ D → x₅ ∈ D →
  (x₁ ≠ 1 ∧ x₁ ≠ b) → (x₂ ≠ 1 ∧ x₂ ≠ b) → (x₃ ≠ 1 ∧ x₃ ≠ b) → (x₄ ≠ 1 ∧ x₄ ≠ b) → (x₅ ≠ 1 ∧ x₅ ≠ b) →
    a * x₁ * a * x₂ * a * x₃ * a * x₄ * a * x₅ = 1 → x₅ = c

open Tiling in
theorem five_of {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
    {π : W →* G} (hπ : ∀ i, π (cs.simple i) = ![a, b, c] i) {R : ℕ} (hR : 5 ≤ R)
    (inj : ∀ g, Few cs R g → π g = 1 → g = 1) : Five a b c (Subgroup.closure {b, c}) := by
  have S : Qu cs a b c π := ⟨hπ 0, hπ 1, hπ 2⟩
  intro x₁ x₂ x₃ x₄ x₅ h1 h2 h3 h4 h5 n1 n2 n3 n4 n5 h
  obtain ⟨y₁, d1, rfl⟩ := S.liftD h1
  obtain ⟨y₂, d2, rfl⟩ := S.liftD h2
  obtain ⟨y₃, d3, rfl⟩ := S.liftD h3
  obtain ⟨y₄, d4, rfl⟩ := S.liftD h4
  obtain ⟨y₅, d5, rfl⟩ := S.liftD h5
  have ne : ∀ {y : W}, π y ≠ 1 ∧ π y ≠ b → y ≠ 1 ∧ y ≠ cs.simple 1 := fun h =>
    ⟨fun e => h.1 (by rw [e, map_one]), fun e => h.2 (by rw [e, S.πb])⟩
  have fa : Few cs 1 (cs.simple 0) := ⟨[0], by simp, by simp⟩
  have f := ((((((((fa.mul (Few.ofD d1)).mul fa).mul (Few.ofD d2)).mul fa).mul (Few.ofD d3)).mul fa).mul
    (Few.ofD d4)).mul fa).mul (Few.ofD d5)
  have := inj _ (f.mono (by omega)) (by simpa only [map_mul, S.πa] using h)
  rw [five cs d1 d2 d3 d4 d5 (ne n1) (ne n2) (ne n3) (ne n4) (ne n5) this, S.πc]

open Tiling in
/-- No relation with at most four letters `a`, if such relations hold in the tiling. -/
theorem noShort_of {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
    {π : W →* G} (hπ : ∀ i, π (cs.simple i) = ![a, b, c] i) (hl5 : 5 ≤ orderOf (a * c)) {R : ℕ} (hR : 4 ≤ R)
    (inj : ∀ g, Few cs R g → π g = 1 → g = 1) : NoShort a b (Subgroup.closure {b, c}) := by
  have S : Qu cs a b c π := ⟨hπ 0, hπ 1, hπ 2⟩
  obtain ⟨c1, c2, c3, c4⟩ := no_chain cs fun n h1 h2 h => by
    have h3 := congrArg π h
    rw [map_pow, map_mul, map_one, S.πa, S.πc] at h3
    have := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h3); omega
  have fa : Few cs 1 (cs.simple 0) := ⟨[0], by simp, by simp⟩
  have ne : ∀ {y : W}, π y ≠ 1 ∧ π y ≠ b → y ≠ 1 ∧ y ≠ cs.simple 1 := fun h =>
    ⟨fun e => h.1 (by rw [e, map_one]), fun e => h.2 (by rw [e, S.πb])⟩
  have lift : ∀ x, x ∈ Subgroup.closure {b, c} ∧ x ≠ 1 ∧ x ≠ b → ∃ y ∈ D cs, π y = x ∧ y ≠ 1 ∧ y ≠ cs.simple 1 := fun x hx => by
    obtain ⟨y, h1, rfl⟩ := S.liftD hx.1
    exact ⟨y, h1, rfl, ne hx.2⟩
  intro L h0 h4 hx h
  match L, h0, h4, hx, h with
  | [x₁], _, _, hx, h =>
    obtain ⟨y₁, d1, rfl, n1⟩ := lift x₁ (hx _ (by simp))
    exact c1 y₁ d1 (inj _ ((fa.mul (Few.ofD d1)).mono (by omega)) (by simpa [S.πa] using h))
  | [x₁, x₂], _, _, hx, h =>
    obtain ⟨y₁, d1, rfl, n1⟩ := lift x₁ (hx _ (by simp))
    obtain ⟨y₂, d2, rfl, n2⟩ := lift x₂ (hx _ (by simp))
    exact c2 y₁ y₂ d1 d2 n1.1 (inj _ ((((fa.mul (Few.ofD d1)).mul fa).mul (Few.ofD d2)).mono (by omega))
      (by simpa [S.πa, mul_assoc] using h))
  | [x₁, x₂, x₃], _, _, hx, h =>
    obtain ⟨y₁, d1, rfl, n1⟩ := lift x₁ (hx _ (by simp))
    obtain ⟨y₂, d2, rfl, n2⟩ := lift x₂ (hx _ (by simp))
    obtain ⟨y₃, d3, rfl, n3⟩ := lift x₃ (hx _ (by simp))
    exact c3 y₁ y₂ y₃ d1 d2 d3 n1 n2 n3 (inj _ ((((((fa.mul (Few.ofD d1)).mul fa).mul (Few.ofD d2)).mul fa).mul
      (Few.ofD d3)).mono (by omega)) (by simpa [S.πa, mul_assoc] using h))
  | [x₁, x₂, x₃, x₄], _, _, hx, h =>
    obtain ⟨y₁, d1, rfl, n1⟩ := lift x₁ (hx _ (by simp))
    obtain ⟨y₂, d2, rfl, n2⟩ := lift x₂ (hx _ (by simp))
    obtain ⟨y₃, d3, rfl, n3⟩ := lift x₃ (hx _ (by simp))
    obtain ⟨y₄, d4, rfl, n4⟩ := lift x₄ (hx _ (by simp))
    exact c4 y₁ y₂ y₃ y₄ d1 d2 d3 d4 n1 n2 n3 n4 (inj _ ((((((((fa.mul (Few.ofD d1)).mul fa).mul (Few.ofD d2)).mul fa).mul
      (Few.ofD d3)).mul fa).mul (Few.ofD d4)).mono (by omega)) (by simpa [S.πa, mul_assoc] using h))
  | _ :: _ :: _ :: _ :: _ :: _, _, h4, _, _ => simp only [List.length_cons] at h4; omega

/-- Two flags in a row on a chain. -/
lemma turn_mem (H : Pts a b c D) {z z' : G} (h : ((z * a : G) : G ⧸ D) = z') (hne : hx a b z ≠ hx a b z') :
    (z * a)⁻¹ * z' ∈ D ∧ (z * a)⁻¹ * z' ≠ 1 ∧ (z * a)⁻¹ * z' ≠ b := by
  refine ⟨QuotientGroup.eq.1 h, fun e => hne ?_, fun e => hne ?_⟩
  · rw [← (inv_mul_eq_one.1 e), hx_a H]
  · rw [← (inv_mul_eq_iff_eq_mul.1 e).symm, hx_b H, hx_a H]

/-- A closed walk with 10 steps that never goes back at once. -/
lemma five_nodes (H : Pts a b c D) (h5 : Five a b c D) {q : ℕ → Nd a b D} {x x' : G}
    (adj : ∀ i < 10, Ed (q i) (q (i + 1))) (ne : ∀ i ≤ 8, q i ≠ q (i + 2)) (hxx : (x : G ⧸ D) = x')
    (q0 : q 0 = Sum.inl (x : G ⧸ D)) (q1 : q 1 = Sum.inr (hx a b x)) (q2 : q 2 = Sum.inl ((x * a : G) : G ⧸ D))
    (q9 : q 9 = Sum.inr (hx a b x')) (q8 : q 8 = Sum.inl ((x' * a : G) : G ⧸ D)) (hh : hx a b x ≠ hx a b x') :
    x = x' * c := by
  have a2 := adj 2 (by omega); have a3 := adj 3 (by omega); have a4 := adj 4 (by omega)
  have a5 := adj 5 (by omega); have a6 := adj 6 (by omega); have a7 := adj 7 (by omega)
  have n1 := ne 1 (by omega); have n2 := ne 2 (by omega); have n3 := ne 3 (by omega); have n4 := ne 4 (by omega)
  have n5 := ne 5 (by omega); have n6 := ne 6 (by omega); have n7 := ne 7 (by omega)
  simp only [Nat.reduceAdd] at *
  rw [q2] at a2 n2; rw [q8] at a7 n6; rw [q1] at n1; rw [q9] at n7
  clear adj ne q0 q1 q2 q8 q9
  generalize q 3 = r3 at *; generalize q 4 = r4 at *; generalize q 5 = r5 at *; generalize q 6 = r6 at *
  generalize q 7 = r7 at *
  rcases r3 with p3 | p3 <;> first | exact a2.elim | skip
  rcases r4 with p4 | p4 <;> first | exact a3.elim | skip
  rcases r5 with p5 | p5 <;> first | exact a4.elim | skip
  rcases r6 with p6 | p6 <;> first | exact a5.elim | skip
  rcases r7 with p7 | p7 <;> first | exact a6.elim | skip
  obtain ⟨z₁, e1, f1, g1⟩ := stp H a2 a3 fun h => n2 (congrArg _ h)
  obtain ⟨z₂, e2, f2, g2⟩ := stp H a4 a5 fun h => n4 (congrArg _ h)
  obtain ⟨z₃, e3, f3, g3⟩ := stp H a6 a7 fun h => n6 (congrArg _ h)
  subst f1 f2 f3 e2 e3
  have t1 := turn_mem H e1.symm fun h => n1 (congrArg _ h)
  have t2 := turn_mem H g1 fun h => n3 (congrArg _ h)
  have t3 := turn_mem H g2 fun h => n5 (congrArg _ h)
  have aa := H.a2
  have t4 := turn_mem H (z' := x' * a) g3 (by rw [hx_a H]; exact fun h => n7 (congrArg _ h))
  have t5 := turn_mem H (z := x' * a) (z' := x) (by rw [mul_assoc, aa, mul_one]; exact hxx.symm)
    (by rw [hx_a H]; exact hh.symm)
  have := h5 _ _ _ _ _ t1.1 t2.1 t3.1 t4.1 t5.1 t1.2 t2.2 t3.2 t4.2 t5.2 (by
    have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left aa
    simp only [mul_inv_rev, ai]
    simp only [mul_assoc, ← mul_assoc a a, aa, one_mul, mul_inv_cancel_left, inv_mul_cancel_left]
    simp)
  rw [mul_assoc x' a a, aa, mul_one] at this
  rw [← this, mul_inv_cancel_left]

end SmallM
