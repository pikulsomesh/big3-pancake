import ThreeLift.SheetBag
import ThreeLift.Five
import ThreeLift.Short

/-! The hexagons that are switched, for the pattern with one copy of the curve: lifts of those in the quotient
(`THREE_ORDERS.md`, section 7). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes const_coset)
open ReflMap (Ch bagC)
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {M Q : Type u} [Group M] [Group Q] {a b c : M} {D : Subgroup M} {χ : M →* ℤˣ} {π : M →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  {s : ZMod 2 → M}

section
variable [Finite M] [Fintype Q] (T : Sheet a b c D χ π D' χ' g i s)
  (E : Fl (π a) (π b) (π c) D' χ' r n) (R : Ring (π a) (π b) (π c) D' χ' g i neg) (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (hJ : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include T

lemma Sheet.inner_lift {y : Q} (h : Inner (π b) (π c) g i y) : ∃ x : M, Inner b c s i x ∧ π x = y := by
  obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
  · exact ⟨_, ⟨k, j, h0, hj, Or.inl rfl⟩, T.pow k j⟩
  · exact ⟨_, ⟨k, j, h0, hj, Or.inr rfl⟩, by rw [map_mul _ _ b, T.pow]⟩

include E R hn

set_option quotPrecheck false in
/-- the bag of a point -/
local notation "bC" => bagC (π a) (π b) (π c) D' g i neg
set_option quotPrecheck false in
/-- the pattern -/
local notation "Y₁" => (T.pat E R hn J hJ).sys

/-- The two vertices next to the curve at a point in two bands. -/
lemma Sheet.cm_vertices {p : Q ⧸ D'} (h : Cm (π a) (π b) (π c) D' g i p) :
    ∃ v₀ v₁ : M, (π v₀ : Q ⧸ D') = p ∧ (π v₁ : Q ⧸ D') = p ∧
    Inner b c s i (v₀ * a) ∧ Inner b c s i (v₁ * a) ∧ v₁ ≠ v₀ ∧ v₁ ≠ v₀ * b ∧
      ∀ z : M, (π z : Q ⧸ D') = p → Inner b c s i (z * a) → z = v₀ ∨ z = v₁ := by
  obtain ⟨v₀, v₁, e0, e1, I0, I1, n1, n2, hall⟩ := ThreeRefl.cm_vertices T.H' T.xb' T.xc' E R hn h
  obtain ⟨y₀, h0, p0⟩ := T.inner_lift I0
  obtain ⟨y₁, h1, p1⟩ := T.inner_lift I1
  have q0 : π (y₀ * a) = v₀ := by rw [map_mul, p0, T.H'.aa]
  have q1 : π (y₁ * a) = v₁ := by rw [map_mul, p1, T.H'.aa]
  refine ⟨y₀ * a, y₁ * a, by rw [q0, e0], by rw [q1, e1], by rwa [T.H.aa], by rwa [T.H.aa], fun h2 => n1 ?_,
    fun h2 => n2 ?_, fun z hz hz' => ?_⟩
  · rw [← q0, ← q1, h2]
  · rw [← q0, ← q1, h2, map_mul _ _ b]
  · have h2 := T.inner hz'
    rw [map_mul] at h2
    rcases hall _ hz h2 with h3 | h3
    · left
      rw [← T.inner_inj E R hn hz' h0 (by rw [map_mul, h3, p0]), T.H.aa]
    · right
      rw [← T.inner_inj E R hn hz' h1 (by rw [map_mul, h3, p1]), T.H.aa]

lemma Sheet.free_lift (J' : Invs (π a) (π a * π b * π a) (π c))
    (hJ' : π a * (π a * π b * π a) * π a = π a * π b * π a * π a * (π a * π b * π a)) {t : M}
    (h : (ThreeRefl.pat T.H' T.xb' T.xc' E R hn J' hJ').sys.Fr (π t)) : (Y₁).Fr t := by
  have C := cov (π := π) J hJ J' hJ'
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun h => h1 (T.inC h), fun h => h2 ?_, fun h => h3 ?_, fun h => h4 ?_⟩
  · rw [← C.α]; exact T.inC h
  · rw [← C.β]; exact T.inC h
  · rw [← C.o]; exact T.inC h

lemma Sheet.pα (t : M) : (π ((Y₁).α t) : Q ⧸ D') = ((π t * π a : Q) : Q ⧸ D') := by
  change (π (t * a) : Q ⧸ D') = _
  rw [map_mul]

lemma Sheet.pβ (t : M) : (π ((Y₁).β t) : Q ⧸ D') = ((π t * π b * π a : Q) : Q ⧸ D') := by
  have e : (Y₁).β t = t * b * a * b := be J hJ T.H t
  rw [e]; simp only [map_mul]; rw [T.H'.pb]

/-- **The first hexagon at the curve.** -/
theorem Sheet.first_hex : ∃ t : M, π t = g 0 * π b * r ∧ (Y₁).Fr t ∧ (π t : Q ⧸ D') = g 0 ∧
    ¬ OnC (π a) (π b) (π c) D' g i neg ((π t * π a : Q) : Q ⧸ D') ∧
    (∀ q, ¬ Bd (π a) (π b) (π c) D' g i ((π t * π a : Q) : Q ⧸ D') q) ∧
    ¬ OnC (π a) (π b) (π c) D' g i neg ((π t * π b * π a : Q) : Q ⧸ D') ∧
    ∀ k, Nb (π a) D' (g k : Q ⧸ D') ((π t * π a : Q) : Q ⧸ D') := by
  obtain ⟨t, h0, h1, h2⟩ := ThreeRefl.first_hex_eq T.H' T.xb' T.xc' E R hn (invs_aba T.H' T.I') (braid_aba T.H')
  obtain ⟨t, rfl⟩ := T.surj t
  exact ⟨t, h0, T.free_lift E R hn J hJ _ _ h1, h2⟩

/-- **The hexagon in reserve, sharp count.** -/
theorem Sheet.reserve_hex_sharp {L : ℕ} (hL : ColCommon (π a) D' L) (hm : 4 * L < orderOf (π c * π b) + 3) {p : Q ⧸ D'}
    (hp : ¬ OnC (π a) (π b) (π c) D' g i neg p) (h : ∀ k, Nb (π a) D' (g k : Q ⧸ D') p) :
    ∃ t : M, (Y₁).Fr t ∧ (π t : Q ⧸ D') = p ∧
      ∀ q : Q ⧸ D', q = (π t * π a : Q) ∨ q = (π t * π b * π a : Q) → ¬ OnC (π a) (π b) (π c) D' g i neg q ∧
        (∀ q', ¬ Bd (π a) (π b) (π c) D' g i q q') ∧ ∀ k, ¬ Nb (π a) D' (g k : Q ⧸ D') q := by
  obtain ⟨t, h1, h2⟩ := ThreeRefl.reserve_hex_sharp T.H' T.xb' T.xc' E R hn (invs_aba T.H' T.I') (braid_aba T.H') hL hm hp h
  obtain ⟨t, rfl⟩ := T.surj t
  exact ⟨t, T.free_lift E R hn J hJ _ _ h1, h2⟩

/-- **The hexagon in reserve.** -/
theorem Sheet.reserve_hex {L : ℕ} (hL : ColCommon (π a) D' L) (hm : 4 * L < orderOf (π c * π b)) {p : Q ⧸ D'}
    (hp : ¬ OnC (π a) (π b) (π c) D' g i neg p) (h : ∀ k, Nb (π a) D' (g k : Q ⧸ D') p) :
    ∃ t : M, (Y₁).Fr t ∧ (π t : Q ⧸ D') = p ∧
      ∀ q : Q ⧸ D', q = (π t * π a : Q) ∨ q = (π t * π b * π a : Q) → ¬ OnC (π a) (π b) (π c) D' g i neg q ∧
        (∀ q', ¬ Bd (π a) (π b) (π c) D' g i q q') ∧ ∀ k, ¬ Nb (π a) D' (g k : Q ⧸ D') q :=
  T.reserve_hex_sharp E R hn J hJ hL (by omega) hp h

/-- **The hexagon in reserve, short turn.** -/
theorem Sheet.reserve_hex_short (hi : ∀ k, i k + 1 = n) (hm : 8 * n < orderOf (π c * π b) + 2) {p : Q ⧸ D'}
    (hp : ¬ OnC (π a) (π b) (π c) D' g i neg p) (x : Q ⧸ D') :
    ∃ t : M, (Y₁).Fr t ∧ (π t : Q ⧸ D') = p ∧
      ∀ q : Q ⧸ D', q = (π t * π a : Q) ∨ q = (π t * π b * π a : Q) → ¬ OnC (π a) (π b) (π c) D' g i neg q ∧
        (∀ q', ¬ Bd (π a) (π b) (π c) D' g i q q') ∧ q ≠ p ∧ q ≠ x := by
  obtain ⟨t, h1, h2⟩ := ThreeRefl.reserve_hex_short T.H' T.xa' T.xb' T.xc' E R hn (invs_aba T.H' T.I') (braid_aba T.H') hi hm hp x
  obtain ⟨t, rfl⟩ := T.surj t
  exact ⟨t, T.free_lift E R hn J hJ _ _ h1, h2⟩

/-- **The hexagon in reserve for `|bc| = 5`**, at the third point of the first hexagon. -/
theorem Sheet.reserve_five (h5 : orderOf (π c * π b) = 5) (hn2 : n = 2) (hL : ColCommon (π a) D' 2) :
    ∃ t : M, (Y₁).Fr t ∧ (π t : Q ⧸ D') = (g 0 * π b * r * π b * π a : Q) ∧
      ∀ q : Q ⧸ D', q = (π t * π a : Q) ∨ q = (π t * π b * π a : Q) → ¬ OnC (π a) (π b) (π c) D' g i neg q ∧
        (∀ q', ¬ Bd (π a) (π b) (π c) D' g i q q') ∧ ∀ k, ¬ Nb (π a) D' (g k : Q ⧸ D') q := by
  obtain ⟨t, h1, h2⟩ := ThreeRefl.reserve_five T.H' T.xb' T.xc' E R hn (invs_aba T.H' T.I') (braid_aba T.H') h5 hn2 hL
  obtain ⟨t, rfl⟩ := T.surj t
  exact ⟨t, T.free_lift E R hn J hJ _ _ h1, h2⟩

/-- **The next hexagon for a pair.** -/
theorem Sheet.pair_hex {x₁ : Q} (h : Inner (π b) (π c) g i (x₁ * π a))
    (hC : ¬ Cm (π a) (π b) (π c) D' g i (x₁ : Q ⧸ D'))
    (hC' : ¬ Cm (π a) (π b) (π c) D' g i ((x₁ * π a * π b * π a : Q) : Q ⧸ D'))
    {S : Set (Cyl (π a) (π b) (π c) g i neg)} (h0 : ∀ k, bC (g k : Q ⧸ D') ∈ S) (hv : bC (x₁ : Q ⧸ D') ∉ S) :
    ∃ t : M, (Y₁).Fr t ∧ bC (π t : Q ⧸ D') ∈ S ∧ bC (π ((Y₁).α t) : Q ⧸ D') ∉ S ∧ bC (π ((Y₁).β t) : Q ⧸ D') ∉ S ∧
      (bC (π ((Y₁).β t) : Q ⧸ D') = bC (π ((Y₁).α t) : Q ⧸ D') → ∃ σ : M → ℚ,
        (∀ x : M, bC (π x : Q ⧸ D') = bC (π ((Y₁).α t) : Q ⧸ D') → σ ((Y₁).τ x) = - σ x ∧ σ ((Y₁).b x) = - σ x) ∧
        σ ((Y₁).α t) = 1 ∧ σ ((Y₁).β t) = -1) := by
  have J' := invs_aba T.H' T.I'
  have hJ' := braid_aba T.H'
  have C := cov (π := π) J hJ J' hJ'
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := ThreeRefl.pair_hex T.H' T.I' T.xa' T.xb' T.xc' E R hn J' hJ' h hC hC' h0 hv
  obtain ⟨t, rfl⟩ := T.surj t
  have eα : π ((Y₁).α t) = (ThreeRefl.pat T.H' T.xb' T.xc' E R hn J' hJ').sys.α (π t) := C.α t
  have eβ : π ((Y₁).β t) = (ThreeRefl.pat T.H' T.xb' T.xc' E R hn J' hJ').sys.β (π t) := C.β t
  refine ⟨t, T.free_lift E R hn J hJ _ _ h1, h2, by rwa [eα], by rwa [eβ], fun h6 => ?_⟩
  rw [eα, eβ] at h6
  obtain ⟨σ, k1, k2, k3, k4⟩ := h5 h6
  refine ⟨fun x => σ (π x), fun x hx => ?_, (congrArg σ eα).trans k3, (congrArg σ eβ).trans k4⟩
  rw [eα] at hx
  obtain ⟨m1, m2⟩ := k1 (π x) hx
  refine ⟨?_, ?_⟩
  · have e : π ((Y₁).τ x) = (ThreeRefl.pat T.H' T.xb' T.xc' E R hn J' hJ').sys.τ (π x) := C.τ x
    change σ (π ((Y₁).τ x)) = _
    rw [e, m1]
  · change σ (π (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x)) = _
    rcases T.base_or E R hn J hJ J' hJ' x with e | e
    · rw [e, map_mul, k2]
    · rw [e]; exact m2

end

end ThreeRefl
