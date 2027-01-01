import ReflSharp.RBand
import ReflEvenCore.Slots
import EvenRefl.Cycle

/-! The curve of a closed chain of three hexagons in a group in which `D ∩ aDa` may contain rotations.
The conditions on the points are listed in `Rg`; they are taken from a quotient. -/

namespace ReflSharp

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure Od Uc)
open ReflEvenCore (Num num_map)
open Reflection (mem_of_map)
open TheoremD hiding Good Good.const Good.connected
open EvenFull
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G}
  {y n M : ℕ} {od : ℕ → Prop}

/-- Two hexagons at a point with a common other point: the numbers differ by `n` modulo `M`. -/
def Flp (a b c : G) (D : Subgroup G) (n M : ℕ) : Prop := ∀ (u : G) (j l : ℕ), j < M → l < M →
  ((nb a b (u * (c * b) ^ j) false : G) : G ⧸ D) = (nb a b (u * (c * b) ^ l) true : G) →
    l = j + n ∨ l + M = j + n

/-- The curve of the chain with three turns `y`. The points `u(cb)ʲaD` with `j < M` are different. The
numbers with `od` are odd and pure modulo `D ∩ aDa`. -/
structure Rg (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (g : ZMod 3 → G) (y n M : ℕ)
    (od : ℕ → Prop) : Prop where
  B : Bas a b c D χ 3 g (fun _ => y - 1) (fun _ => False)
  st : ∀ k, g (k + 1) = g k * (c * b) ^ y * W a b true
  y2 : 2 ≤ y
  ev : Even y
  nl : 32 * y + 32 ≤ n
  nh : n + 32 * y + 32 ≤ M
  mo : M ≤ orderOf (c * b)
  num : Num a b c D M
  flip : Flp a b c D n M
  mt : ∀ (k : ZMod 3) (j j' : ℕ) (s s' : Bool), j < y → j' < y → 0 < j' →
    ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g (k + 1) j' s' → j + j' = y
  ct : ∀ (k k' : ZMod 3) (j j' d : ℕ) (s s' : Bool), 0 < j → j < y → 0 < j' → j' < y → 0 < d →
    d + y ≤ n → d + n + y ≤ M → (s = false ∨ ¬ od j) → Uc a b c g k j s * (c * b) ^ d ≠ Uc a b c g k' j' s'
  nr : ∀ j, od j → ¬ od (y - j)

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y n M od)
include R in
lemma Rg.big : 4 * y + 4 ≤ orderOf (c * b) := by have := R.nh; have := R.mo; omega

include H R

lemma st_a' (k : ZMod 3) : (g k : G ⧸ D) = (nb a b (g (k + 1) * (c * b) ^ 0) false : G) := by
  rw [R.st, pow_zero, mul_one]
  simp only [nb, W, Bool.false_eq_true, ite_false, ite_true, ← mul_assoc]
  rw [H.aa, H.pb, p_pow H]

lemma st_b' (k : ZMod 3) : (g (k + 1) : G ⧸ D) = (nb a b (g k * (c * b) ^ y) true : G) := by
  rw [R.st, pt_W H]

/-- The 2-factor is valid. -/
lemma Rg.cv : Cv a b c D χ 3 g (fun _ => y - 1) (fun _ => False) := by
  have t1' := R.nl
  have t2' := R.nh
  refine ⟨R.B, fun _ _ h => h.elim, fun k j h0 hj s l h => ?_⟩
  have hj : j ≤ y - 1 := hj
  rcases t3 k l with rfl | rfl | rfl
  · exact nb_ne H (g l * (c * b) ^ j) s (by rw [h, p_pow H])
  · rw [st_b' H R] at h
    cases s
    · have := R.flip _ _ _ (by omega) (by omega) h
      omega
    · have := R.num _ _ _ _ (by omega) (by omega) h
      omega
  · rw [st_a' H R (k + 2), (t1 k).2.2.2.2] at h
    cases s
    · have := R.num _ _ _ _ (by omega) (by omega) h
      omega
    · have := R.flip _ _ _ (by omega) (by omega) h.symm
      omega

include xa xb xc

lemma chi_Uc' (k : ZMod 3) (j : ℕ) (s : Bool) : χ (Uc a b c g k j s) = 1 := by
  rw [Uc, chi_W xa xb, chi_pow xb xc, R.B.sign]

omit xa xb xc in
lemma Uc_cut' {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) :
    Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s) :=
  cut_W.2 (Or.inl ⟨k, j, s, h0, by omega, rfl⟩)

omit xa xb xc in
/-- Every cut edge is one of a band. -/
lemma cut_Uc' {v : G} (h : Cut a b c g (fun _ => y - 1) (fun _ => False) v) :
    ∃ k j s, 0 < j ∧ j < y ∧ v = Uc a b c g k j s := by
  rcases cut_W.1 h with ⟨k, j, s, h0, hj, h1⟩ | ⟨k, h, -⟩
  · exact ⟨k, j, s, h0, by omega, h1⟩
  · exact h.elim

omit xa xb xc R in
lemma hx_Uc' (k : ZMod 3) (j : ℕ) (s : Bool) :
    hx a b (Uc a b c g k j s) = hx a b (g k * (c * b) ^ j) := hx_W H _ _

omit xa xb xc in
lemma Uc_notP' {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) (l : ZMod 3) :
    ((Uc a b c g k j s : G) : G ⧸ D) ≠ g l :=
  Cut.not_P H (R.cv H) (Uc_cut' H R s h0 hj) l

omit xa xb xc in
/-- Two bands of one `P_k` have no common point. -/
lemma Uc_same' {k : ZMod 3} {j j' : ℕ} {s s' : Bool} (hj : j < y) (hj' : j' < y)
    (h : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g k j' s') : j = j' ∧ s = s' := by
  have t1' := R.nl
  have t2' := R.nh
  rw [Uc, Uc, pt_W H, pt_W H] at h
  cases s <;> cases s'
  · exact ⟨R.num _ _ _ _ (by omega) (by omega) h, rfl⟩
  · have := R.flip _ _ _ (by omega) (by omega) h; omega
  · have := R.flip _ _ _ (by omega) (by omega) h.symm; omega
  · exact ⟨R.num _ _ _ _ (by omega) (by omega) h, rfl⟩

end

/-- In a group with `D ∩ aDa = {1, r}` the conditions hold. -/
lemma Rg₀.conv {r : G} [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (R : Rg₀ a b c D χ r n g y) : Rg a b c D χ g y n (orderOf (c * b)) (Od a b c y) := by
  refine ⟨R.B, R.st, R.y2, R.ev, R.nl, by have := R.nh; omega, le_rfl,
    fun u j l s hj hl h => fl_num H xb xc R.E hj hl s h, fun u j l hj hl h => fl_flip H xb xc R.E hj hl h,
    fun k j j' s s' hj hj' h0' h => ?_, fun k k' j j' d s s' h0 hj h0' hj' d0 d1 d2 hf h => ?_, R.nr⟩
  · obtain ⟨-, -, -, -, h, -⟩ := meet H xa xb xc R hj hj' h0' h
    exact h
  · have y2 := R.y2
    obtain ⟨-, -, h1 | h1 | h1⟩ := cut_at H xa xb xc R h0 hj h0' hj' d0 (by omega) h
    · rcases hf with hf | hf
      · rw [hf] at h1; exact absurd h1.1 (by decide)
      · exact hf h1.2
    · omega
    · omega

section
variable {Q Q₀ : Type u} [Group Q] [Group Q₀] {π : G →* Q} {π₀ : G →* Q₀}

lemma map_Uc (π : G →* Q) (k : ZMod 3) (j : ℕ) (s : Bool) :
    Uc (π a) (π b) (π c) (fun k => π (g k)) k j s = π (Uc a b c g k j s) := by
  cases s <;> simp [Uc, W]

/-- **Transfer.** The curve is closed in `G/K₁`, and the points are compared in `G/K₀`, `K₁ ≤ K₀`. -/
theorem rg_quot {χq : Q →* ℤˣ} {χ₀ : Q₀ →* ℤˣ} (hχ : ∀ x, χq (π x) = χ x) (hχ₀ : ∀ x, χ₀ (π₀ x) = χ x)
    (hπ : Function.Surjective π) (hπ₀ : Function.Surjective π₀) (hK : π.ker ≤ D) (hK₀ : π₀.ker ≤ D)
    (hle : π.ker ≤ π₀.ker) (hst : ∀ k, π (g (k + 1)) = π (g k) * (π c * π b) ^ y * W (π a) (π b) true)
    (hmo : M ≤ orderOf (π c * π b))
    (R : Rg (π₀ a) (π₀ b) (π₀ c) (D.map π₀) χ₀ (fun k => π₀ (g k)) y n M od) :
    Rg (π a) (π b) (π c) (D.map π) χq (fun k => π (g k)) y n M od := by
  have hiff : ∀ x z : G, (π x : Q ⧸ D.map π) = π z ↔ (x : G ⧸ D) = z := fun x z => by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨mem_of_map hK, Subgroup.mem_map_of_mem π⟩
  have hiff₀ : ∀ x z : G, (π₀ x : Q₀ ⧸ D.map π₀) = π₀ z ↔ (x : G ⧸ D) = z := fun x z => by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨mem_of_map hK₀, Subgroup.mem_map_of_mem π₀⟩
  have down : ∀ {x z : G}, π x = π z → π₀ x = π₀ z := fun {x z} h => by
    have h1 : z⁻¹ * x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have h2 := MonoidHom.mem_ker.1 (hle h1)
    rw [map_mul, map_inv, inv_mul_eq_one] at h2; exact h2.symm
  have hnb : ∀ u (j : ℕ) s, nb (π a) (π b) (π u * (π c * π b) ^ j) s =
      π (nb a b (u * (c * b) ^ j) s) := fun u j s => by cases s <;> simp [nb]
  have hnb₀ : ∀ u (j : ℕ) s, nb (π₀ a) (π₀ b) (π₀ u * (π₀ c * π₀ b) ^ j) s =
      π₀ (nb a b (u * (c * b) ^ j) s) := fun u j s => by cases s <;> simp [nb]
  have t1 := R.nl
  have t2 := R.nh
  have y2 := R.y2
  have hstep : ∀ (x : G) (j : ℕ), π x * (π c * π b) ^ j = π (x * (c * b) ^ j) := fun x j => by simp
  have hstep₀ : ∀ (x : G) (j : ℕ), π₀ x * (π₀ c * π₀ b) ^ j = π₀ (x * (c * b) ^ j) := fun x j => by simp
  refine ⟨⟨by norm_num, fun k => ?_, fun _ => by omega, fun k _ => ?_, fun k h => h.elim, fun k l h => ?_⟩,
    hst, y2, R.ev, t1, t2, hmo, ?_, ?_, ?_, ?_, R.nr⟩
  · have := R.B.sign k
    rw [hχ]; rwa [hχ₀] at this
  · rw [hst, nxt, show y - 1 + 1 = y by omega]
    simp only [W, ite_true, mul_assoc]
  · exact R.B.inj k l ((hiff₀ _ _).2 ((hiff _ _).1 h))
  · intro u j l s hj hl h
    obtain ⟨u, rfl⟩ := hπ u
    rw [hnb, hnb, hiff] at h
    exact R.num (π₀ u) j l s hj hl (by rw [hnb₀, hnb₀, hiff₀]; exact h)
  · intro u j l hj hl h
    obtain ⟨u, rfl⟩ := hπ u
    rw [hnb, hnb, hiff] at h
    exact R.flip (π₀ u) j l hj hl (by rw [hnb₀, hnb₀, hiff₀]; exact h)
  · intro k j j' s s' hj hj' h0' h
    rw [map_Uc, map_Uc, hiff] at h
    exact R.mt k j j' s s' hj hj' h0' (by rw [map_Uc, map_Uc, hiff₀]; exact h)
  · intro k k' j j' d s s' h0 hj h0' hj' d0 d1 d2 hf h
    rw [map_Uc, map_Uc, hstep] at h
    exact R.ct k k' j j' d s s' h0 hj h0' hj' d0 d1 d2 hf (by rw [map_Uc, map_Uc, hstep₀]; exact down h)

end

end ReflSharp
