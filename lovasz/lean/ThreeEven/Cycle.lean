import ThreeEven.Start
import ThreeEven.Up
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! From the quotient by the rotations of the overlap to a Hamilton cycle, if for every factor `k ≠ 1` there is a
state of the quotient without functions (`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes Sys adj3)
open ThreeRefl (Down nu π_nu al be oo nu_card invs_aba braid_aba)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The functions for the factor `k`: constant on the links, on the pairs at the point `D` and on the pairs that the
state `st` chooses on the other hexagons, zero on `D`, and multiplied by `k` under `x ↦ νx`. -/
structure Fk {G : Type u} [Group G] {F : Type*} [Field F] (a b c : G) (D : Subgroup G) (ν : G) (st : G → Fin 3)
    (k : F) (f : G → F) : Prop where
  lk : ∀ x, f (x * c) = f x
  at_ : ∀ w ∈ D, f (w * a) = f (w * b * a * b)
  s0 : ∀ x, ((1 : G) : G ⧸ D) ∉ tri a b D x → st x = 0 → f (x * a) = f x
  s1 : ∀ x, ((1 : G) : G ⧸ D) ∉ tri a b D x → st x = 1 → f (x * b * a * b) = f x
  s2 : ∀ x, ((1 : G) : G ⧸ D) ∉ tri a b D x → st x = 2 → f (x * b) = f x
  nu : ∀ x, f (ν * x) = k * f x
  zero : ∀ x ∈ D, f x = 0

/-- A state of the quotient that is the same on a whole hexagon. -/
def Hst {G : Type u} [Group G] (a b : G) (D : Subgroup G) (st : G → Fin 3) : Prop :=
  ∀ x, ((1 : G) : G ⧸ D) ∉ tri a b D x → st (x * a) = st x ∧ st (x * b * a * b) = st x

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {φ : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ}

/-- One circle on the vertices outside `D`, and every free hexagon has one of the two other states. -/
def One [Fintype G] (H : Pts a b c D) : Prop :=
  ∀ (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a)),
    ∃ st, (pat H J h).sys.Inv st ∧ (pat H J h).sys.OC (fun x => x ∈ D) st ∧
      ∀ x, (hexes3 J h).Free (fun x => x ∈ D) x → st x ≠ 2

/-- One circle on the vertices outside `D`. -/
def One' [Fintype G] (H : Pts a b c D) : Prop :=
  ∀ (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a)),
    ∃ st, (pat H J h).sys.Inv st ∧ (pat H J h).sys.OC (fun x => x ∈ D) st

lemma One.weak [Fintype G] {H : Pts a b c D} (h : One H) : One' H := fun J h3 => by
  obtain ⟨st, h1, h2, -⟩ := h J h3
  exact ⟨st, h1, h2⟩

/-- **The Hamilton cycle.** -/
theorem One.cycle [Fintype G] {H : Pts a b c D} (h : One H) (I : Invs a b c) (v : G) :
    ∃ p : (SimpleGraph.mulCayley ({a, a * b * a, c} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have J := invs_aba H I
  have h3 := braid_aba H
  obtain ⟨st, h5, h6, h7⟩ := h J h3
  exact (pat H J h3).ham h5 h7 h6 _
    (fun x => adj3 J x c (by simp)) (fun x => adj3 J x a (by simp)) (fun x => adj3 J x (a * b * a) (by simp)) v

lemma good_cast {E : Type*} {Z : Hexes E} [Fintype E] [DecidableEq E] {P P' : E → Prop} (h : P = P')
    (W : Z.Good P fun _ => True) (W' : Z.Good P' fun _ => True)
    (hst : ∃ st, W.sys.Inv st ∧ W.sys.OC P st ∧ ∀ x, Z.Free P x → st x ≠ 2) :
    ∃ st, W'.sys.Inv st ∧ W'.sys.OC P' st ∧ ∀ x, Z.Free P' x → st x ≠ 2 := by
  subst h; exact hst

section
variable (S : Down a b c D χ φ D' χ')
include S

/-- **From the quotient to the group.** There is one circle in the quotient. For every factor `k ≠ 1` with `k^q = 1` there
is a power `uʳ = ν` with `u ∈ D`, such that for every `μ` with `μʳ = k` some state of the quotient, constant along `u`, has
no functions except zero. Then there is one circle in the group. -/
theorem one_of_fk [Fintype G] [Fintype Q] (hv : Even (Nat.card (Q ⧸ D'))) (h1 : One' S.H')
    (hc : ∀ k : AlgebraicClosure (ZMod 2), k ^ Nat.card φ.ker = 1 → k ≠ 1 → ∃ (u : G) (r : ℕ), u ∈ D ∧ 0 < r ∧
      u ^ r = nu b c φ ∧ ∀ μ, μ ^ r = k → ∃ st : Q → Fin 3, Hst (φ a) (φ b) D' st ∧ (∀ y, st (φ u * y) = st y) ∧
        ∀ f : G → AlgebraicClosure (ZMod 2), Fk a b c D (nu b c φ) (fun x => st (φ x)) k f →
          (∀ x, f (u * x) = μ * f x) → ∀ x, f x = 0) : One S.H := by
  intro J h
  have J₁ := invs_aba S.H' S.I'
  have h₁ := braid_aba S.H'
  have hq : 0 < Nat.card φ.ker := Nat.card_pos
  have C : Straight.Cover (hexes3 J h) (hexes3 J₁ h₁) φ (fun x => nu b c φ * x) :=
    { surj := S.surj
      πτ := fun x => map_mul φ x c
      πα := fun x => map_mul φ x a
      πβ := fun x => by
        change φ (x * (a * b * a)) = φ x * (φ a * φ b * φ a)
        simp only [map_mul]
      ζτ := fun x => (mul_assoc _ x c).symm
      ζα := fun x => (mul_assoc _ x a).symm
      ζβ := fun x => (mul_assoc _ x _).symm
      πζ := fun x => by simp only [map_mul, π_nu, one_mul]
      fib := S.fib }
  have W := pat S.H' J₁ h₁
  have hD : ∀ x, φ x ∈ D' ↔ x ∈ D := fun x => mem_D S
  have hPf : (fun x : G => φ x ∈ D') = fun x => x ∈ D := funext fun x => propext (hD x)
  have hFr : ∀ x, (hexes3 J h).Free (fun x => φ x ∈ D') x ↔ ((1 : G) : G ⧸ D) ∉ tri a b D x := fun x => by
    rw [hPf]; exact free_iff S.H J h
  have hiter : ∀ (u : G) (i : ℕ) x, (fun x => u * x)^[i] x = u ^ i * x := fun u i x => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
  refine good_cast hPf (C.good W) (pat S.H J h) (C.lift_any_wt W (F := AlgebraicClosure (ZMod 2)) hq nu_card (h1 J₁ h₁)
    (fun k hk hk1 => ?_) fun g gτ gb gs gP g1 => no_flip S J h hv gτ
      (fun x hx => by rw [← hPf]; exact gb x (by rw [hPf]; exact hx))
      (fun x hx => by
        have h3 := gs x (by rw [hPf]; exact hx)
        have e1 : (hexes3 J h).α ((hexes3 J h).β x) = x * a * b := by
          rw [be J h S.H, al, S.H.aba, S.H.bb]
        have e2 : (hexes3 J h).β ((hexes3 J h).α x) = x * b * a := by
          rw [be J h S.H, al, S.H.aba, S.H.bb]
        rw [e1, e2, be J h S.H, al, oo J h S.H] at h3
        exact h3)
      (fun x hx => gP x ((hD x).2 hx)) fun x hx => g1 x fun h3 => hx ((hD x).1 h3))
  obtain ⟨u, r, huD, hr, hur, H⟩ := hc k hk hk1
  refine C.weights_of W (σ := fun x => u * x) (σ' := fun y => φ u * y) (fun x => (mul_assoc _ x c).symm)
    (fun x => (mul_assoc _ x a).symm) (fun x => (mul_assoc _ x _).symm) (fun x => map_mul φ u x)
    (fun y => D'.mul_mem_cancel_left ((hD u).2 huD)) hr (fun x => by rw [hiter, hur]) fun μ hμ => ?_
  obtain ⟨st, h2, h3, h4⟩ := H μ hμ
  refine ⟨st, fun x hx => ?_, h3, fun f fτ fp ft fP => h4 f ?_ ft⟩
  · obtain ⟨k1, k2⟩ := h2 x ((free_iff S.H' J₁ h₁).1 hx)
    refine ⟨k1, ?_⟩
    change st ((hexes3 J₁ h₁).β x) = _
    rw [be J₁ h₁ S.H']; exact k2
  · have hb : ∀ w ∈ D, f (w * a) = f (w * b * a * b) := fun w hw => by
      have h3 : φ (w * a * a) ∈ D' := by rw [S.H.aa]; exact (hD w).2 hw
      have h4 := fp (w * a)
      rw [Sys.pair_out (fun h4 : (hexes3 J h).Free (fun x => φ x ∈ D') (w * a) => h4.2.1 h3)] at h4
      have e : (hexes3 J h).base (fun x => φ x ∈ D') (fun _ => True) (w * a) = w * b * a * b := by
        rw [(C.good W).base_α (x := w * a) h3 trivial, ← be J h S.H]
        change w * a * a * (a * b * a) = _
        rw [S.H.aa]; rfl
      rw [← h4]; exact congrArg f e.symm ▸ rfl
    have hpow : ∀ (i : ℕ) x, f (u ^ i * x) = μ ^ i * f x := fun i x => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', mul_assoc, ft (u ^ i * x), ih, pow_succ]; ring
    refine ⟨fτ, hb, fun x hx hs => ?_, fun x hx hs => ?_, fun x hx hs => ?_, fun x => by rw [← hur, hpow, hμ],
      fun x hx => fP x ((hD x).2 hx)⟩
    · have h3 := fp x
      rw [Sys.pair_zero (Y := (C.good W).sys) (st := fun x => st (φ x)) (x := x) ((hFr x).2 hx) hs] at h3; exact h3
    · have h3 := fp x
      rw [Sys.pair_one (Y := (C.good W).sys) (st := fun x => st (φ x)) (x := x) ((hFr x).2 hx) hs] at h3
      rw [← be J h S.H]; exact h3
    · have h3 := fp x
      rw [Sys.pair_two (Y := (C.good W).sys) (st := fun x => st (φ x)) (x := x) hs, (C.good W).sys.b_eq x ((hFr x).2 hx)] at h3
      rw [← oo J h S.H]; exact h3

end

/-- One circle in the quotient by the rotations of the overlap. -/
theorem one_base [Fintype G] (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (hz : (c * b) ^ (2 * n) = 1) (hn : 2 ≤ n) (hv : Even (Nat.card (G ⧸ D))) : One' H := fun J h => by
  obtain ⟨st, k1, k2, -⟩ := circle_ref H I J h R xa xb xc hz hn hv
  exact ⟨st, k1, k2⟩

end ThreeEven
