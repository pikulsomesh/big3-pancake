import VertexLink.Cycle

/-! Joining an odd number of cycles with copies of one hexagon (`lovasz/VERTEX_LINK.md`, Lemma 6).

`ν = (bc)ᴹ` commutes with rotations. A 2-factor is invariant under `ν`, and `ν` permutes `q` cycles on a set `Z` of
points cyclically. At the points `x`, `y` off `Z` the 2-factor goes round the point. We switch the `q` hexagons of
`νⁱe`, `i < q`, which have one corner on `Z`, one at `x` and one at `y`. On the way from copy to copy each of the circles
at `x` and `y` moves the number `i` by one, so in total by two, and for odd `q` there is one cycle left. -/

namespace VertexLink

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

universe u

/-- Changing edges of a union of cycles: if at most one edge of the cycle of `u₀` gets lost, its vertices stay connected. -/
lemma reach_local {X : Type*} [Finite X] {F F' : SimpleGraph X} (hF : F.IsCycles) {u₀ : X}
    (h : ∀ u v u' v', F.Reachable u₀ u → F.Reachable u₀ u' → F.Adj u v → ¬ F'.Adj u v → F.Adj u' v' →
      ¬ F'.Adj u' v' → s(u, v) = s(u', v')) {v : X} (hv : F.Reachable u₀ v) : F'.Reachable u₀ v := by
  have hstep : ∀ u v, F.Reachable u₀ u → F.Adj u v → F'.Reachable u v := by
    intro u v h0 huv
    by_cases h' : F'.Adj u v
    · exact h'.reachable
    obtain ⟨w⟩ := hF.reachable_deleteEdges huv
    have key : ∀ x y, (F.deleteEdges {s(u, v)}).Walk x y → F.Reachable u₀ x → F'.Reachable x y := by
      intro x y w
      induction w with
      | nil => exact fun _ => SimpleGraph.Reachable.refl _
      | @cons x z y hadj _ ih =>
        intro hx
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hxz : F'.Adj x z := by
          by_contra hn
          exact hadj.2 (h u v x z h0 hx huv h' hadj.1 hn).symm
        exact hxz.reachable.trans (ih (hx.trans hadj.1.reachable))
    exact key u v w h0
  have key : ∀ x y, F.Walk x y → F.Reachable u₀ x → F'.Reachable x y := by
    intro x y w
    induction w with
    | nil => exact fun _ => SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact fun hx => (hstep _ _ hx hadj).trans (ih (hx.trans hadj.reachable))
  obtain ⟨w⟩ := hv
  exact key _ _ w (SimpleGraph.Reachable.refl _)

variable {G : Type u} [Group G]

/-- The group part of the setting: `ν = (bc)ᴹ` is inverted by `a, b, c`. -/
structure Central (a b c : G) (D : Subgroup G) (M : ℕ) : Prop where
  I : Invs a b c
  braid : a * b * a = b * a * b
  hD : D = Subgroup.closure {b, c}
  M0 : 0 < M
  na : a * (b * c) ^ M = ((b * c) ^ M)⁻¹ * a
  nb : b * (b * c) ^ M = ((b * c) ^ M)⁻¹ * b
  nc : c * (b * c) ^ M = ((b * c) ^ M)⁻¹ * c
  least : ∀ k, 0 < k → k < M → (b * c) ^ k ∉ Subgroup.zpowers ((b * c) ^ M)
  refl : ∀ k k' : ℕ, (b * c) ^ k ≠ (b * c) ^ k' * b
  memD : ∀ d ∈ D, ∃ k : ℕ, d = (b * c) ^ k ∨ d = (b * c) ^ k * b

/-- The setting. The hexagon of `e` has its corners at the points of `e`, `eab` and `eba`. There may be more than the
`q` cycles on `Z`. -/
structure Copies (a b c : G) (D : Subgroup G) (M : ℕ) (col₀ : G → G) (Z : Set (G ⧸ D)) (e : G) (q : ℕ) : Prop
    extends Central a b c D M where
  val : Valid a b c col₀
  inv : ∀ g, col₀ ((b * c) ^ M * g) = col₀ g
  off : ∀ g : G, (g : G ⧸ D) ∉ Z → col₀ g = a
  leave : ∀ g : G, (g : G ⧸ D) ∈ Z → ((g * a : G) : G ⧸ D) ∉ Z → col₀ g = a
  stay : ∀ g : G, (g : G ⧸ D) ∈ Z → col₀ g ≠ a → ((g * a : G) : G ⧸ D) ∈ Z
  even : e * (b * c) ^ M = (b * c) ^ M * e
  eZ : (e : G ⧸ D) ∈ Z
  xZ : ((e * a : G) : G ⧸ D) ∉ Z
  yZ : ((e * b * a : G) : G ⧸ D) ∉ Z
  xy : ((e * a : G) : G ⧸ D) ≠ (e * b * a : G)
  odd : Odd q
  sep : ∀ i < q, ∀ k < q, (fac a b c col₀).Reachable (((b * c) ^ M) ^ i * e) (((b * c) ^ M) ^ k * e) → i = k

/-- The same if there are only the `q` cycles on `Z`. -/
structure Gather (a b c : G) (D : Subgroup G) (M : ℕ) (col₀ : G → G) (Z : Set (G ⧸ D)) (e : G) (q : ℕ) : Prop
    extends Copies a b c D M col₀ Z e q where
  all : ∀ g : G, (g : G ⧸ D) ∈ Z → ∃ i < q, (fac a b c col₀).Reachable (((b * c) ^ M) ^ i * e) g

namespace Central
variable {a b c : G} {D : Subgroup G} {M : ℕ} (C : Central a b c D M)
include C

lemma bD : b ∈ D := by rw [C.hD]; exact Subgroup.subset_closure (by simp)
lemma cD : c ∈ D := by rw [C.hD]; exact Subgroup.subset_closure (by simp)
lemma ρD (k : ℕ) : (b * c) ^ k ∈ D := D.pow_mem (D.mul_mem C.bD C.cD) k
lemma νD (i : ℕ) : ((b * c) ^ M) ^ i ∈ D := D.pow_mem (C.ρD M) i
lemma hex : Hex a b D := ⟨C.I.a2, C.I.b2, C.braid, C.bD⟩

/-- Every element commutes with `ν` or inverts it. -/
lemma comm_or (hgen : Subgroup.closure {a, b, c} = ⊤) (g : G) :
    g * (b * c) ^ M = (b * c) ^ M * g ∨ g * (b * c) ^ M = ((b * c) ^ M)⁻¹ * g := by
  set ν := (b * c) ^ M with hν
  have flip : ∀ s, s * ν = ν⁻¹ * s → s * ν⁻¹ = ν * s := fun s h => by
    calc s * ν⁻¹ = ν * (ν⁻¹ * s) * ν⁻¹ := by group
      _ = _ := by rw [← h]; group
  have step : ∀ s, s * ν = ν⁻¹ * s → ∀ g, (g * ν = ν * g ∨ g * ν = ν⁻¹ * g) → (g * s * ν = ν * (g * s) ∨ g * s * ν = ν⁻¹ * (g * s)) := by
    intro s hs g hg
    rcases hg with h | h
    · right
      have h' : g * ν⁻¹ = ν⁻¹ * g := by
        calc g * ν⁻¹ = ν⁻¹ * (ν * g) * ν⁻¹ := by group
          _ = _ := by rw [← h]; group
      rw [mul_assoc, hs, ← mul_assoc, h', mul_assoc]
    · left; rw [mul_assoc, hs, ← mul_assoc, flip _ h, mul_assoc]
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  have ha := C.na; have hb := C.nb; have hc := C.nc
  have ls : ∀ s ∈ ({a, b, c} : Set G), s * ν = ν⁻¹ * s := by rintro s (rfl | rfl | rfl) <;> assumption
  have li : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ * ν = ν⁻¹ * s⁻¹ := by
    have I := C.I
    rintro s (rfl | rfl | rfl)
    · rw [inv_eq_of_mul_eq_one_left I.a2]; exact ha
    · rw [inv_eq_of_mul_eq_one_left I.b2]; exact hb
    · rw [inv_eq_of_mul_eq_one_left I.c2]; exact hc
  induction hg using Subgroup.closure_induction_right with
  | one => left; simp
  | mul_right x _ y hy ih => exact step y (ls y hy) x ih
  | mul_inv_cancel x _ y hy ih => exact step _ (li y hy) x ih

end Central

namespace Copies
variable {a b c : G} {D : Subgroup G} {M : ℕ} {col₀ : G → G} {Z : Set (G ⧸ D)} {e : G} {q : ℕ}
  (L : Copies a b c D M col₀ Z e q)
include L

/-- The flags of the switched hexagons. -/
def Hx (a b c : G) (M : ℕ) (e : G) (q : ℕ) (g : G) : Prop := ∃ i < q, g ∈ hexagon a b (((b * c) ^ M) ^ i * e)

/-- The new 2-factor. -/
noncomputable def col (a b c : G) (M : ℕ) (col₀ : G → G) (e : G) (q : ℕ) (g : G) : G :=
  if Hx a b c M e q g then b else col₀ g

local notation "R" => SimpleGraph.Reachable (fac a b c (col a b c M col₀ e q))
local notation "R₀" => SimpleGraph.Reachable (fac a b c col₀)
local notation "ν" => (b * c) ^ M

/-- The three even corners. -/
lemma hx_iff (g : G) : Hx a b c M e q g ↔ ∃ i < q, ∃ p, (p = e ∨ p = e * a * b ∨ p = e * b * a) ∧
    (g = ν ^ i * p ∨ g = ν ^ i * p * b) := by
  have bb := L.hex.bb
  unfold Hx
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [mem_hexagon] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨e, by simp, Or.inl rfl⟩
    · exact ⟨e, by simp, Or.inr rfl⟩
    · exact ⟨e * a * b, by simp, Or.inr (by simp only [← mul_assoc, bb])⟩
    · exact ⟨e * a * b, by simp, Or.inl (by simp only [← mul_assoc])⟩
    · exact ⟨e * b * a, by simp, Or.inl (by simp only [← mul_assoc])⟩
    · exact ⟨e * b * a, by simp, Or.inr (by simp only [← mul_assoc])⟩
  · rintro ⟨i, hi, p, hp, h⟩
    refine ⟨i, hi, ?_⟩
    rw [mem_hexagon]
    rcases hp with rfl | rfl | rfl <;> rcases h with rfl | rfl <;> simp only [← mul_assoc, bb, true_or, or_true]

lemma hx_a {g : G} (h : Hx a b c M e q g) : Hx a b c M e q (g * a) := by
  obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, hexagon_a L.hex h⟩

lemma hx_b {g : G} (h : Hx a b c M e q g) : Hx a b c M e q (g * b) := by
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, ?_⟩
  rw [mem_hexagon] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mul_assoc, L.I.b2]

/-- `ν` keeps the points, if it is moved past an element that commutes with it. -/
lemma pt_ν {p : G} (hp : p * ν = ν * p) (i : ℕ) : ((ν ^ i * p : G) : G ⧸ D) = p := by
  have : ν ^ i * p = p * ν ^ i := ((show Commute p ν from hp).pow_right i).eq.symm
  rw [this]; exact QuotientGroup.mk_mul_of_mem _ (L.νD i)

lemma even_q : (e * a * b) * ν = ν * (e * a * b) := by
  rw [mul_assoc, L.nb, ← mul_assoc, mul_assoc e a, show a * ν⁻¹ = ν * a from ?_, ← mul_assoc e, L.even]
  · simp only [mul_assoc]
  · calc a * ν⁻¹ = ν * (ν⁻¹ * a) * ν⁻¹ := by group
      _ = _ := by rw [← L.na]; group

lemma even_r : (e * b * a) * ν = ν * (e * b * a) := by
  rw [mul_assoc, L.na, ← mul_assoc, mul_assoc e b, show b * ν⁻¹ = ν * b from ?_, ← mul_assoc e, L.even]
  · simp only [mul_assoc]
  · calc b * ν⁻¹ = ν * (ν⁻¹ * b) * ν⁻¹ := by group
      _ = _ := by rw [← L.nb]; group

lemma ptq : ((e * a * b : G) : G ⧸ D) = (e * a : G) := L.hex.pb _

lemma even_all {p : G} (hp : p = e ∨ p = e * a * b ∨ p = e * b * a) : p * ν = ν * p := by
  rcases hp with rfl | rfl | rfl
  exacts [L.even, L.even_q, L.even_r]

/-- The hexagons are untouched. -/
lemma free {g : G} (h₀ : Hx a b c M e q g) : col₀ g = a := by
  obtain ⟨i, -, p, hp, h⟩ := (L.hx_iff g).1 h₀
  have hpt : (g : G ⧸ D) = p := by
    rcases h with rfl | rfl
    · exact L.pt_ν (L.even_all hp) i
    · rw [L.hex.pb]; exact L.pt_ν (L.even_all hp) i
  rcases hp with rfl | rfl | rfl
  · refine L.leave g (by rw [hpt]; exact L.eZ) ?_
    have h1 : ν ^ i * p * a = ν ^ i * (p * a * b) * b := by simp only [← mul_assoc, L.hex.bb]
    have h2 : ν ^ i * p * b * a = ν ^ i * (p * b * a) := by simp only [← mul_assoc]
    rcases h with rfl | rfl
    · rw [h1, L.hex.pb, L.pt_ν L.even_q, L.ptq]; exact L.xZ
    · rw [h2, L.pt_ν L.even_r]; exact L.yZ
  · exact L.off g (by rw [hpt, L.ptq]; exact L.xZ)
  · exact L.off g (by rw [hpt]; exact L.yZ)

lemma valid : Valid a b c (col a b c M col₀ e q) := by
  intro g
  unfold col
  by_cases h : Hx a b c M e q g
  · simp [h, L.hx_b h]
  · simp only [h, ite_false]
    refine ⟨(L.val g).1, ?_⟩
    by_cases h' : Hx a b c M e q (g * col₀ g)
    · exfalso
      have h1 := L.free h'
      rw [(L.val g).2] at h1
      rw [h1] at h'
      exact h (by have := L.hx_a h'; rwa [mul_assoc, L.I.a2, mul_one] at this)
    · simp only [h', ite_false]; exact (L.val g).2

lemma step {s g : G} (hs : s = a ∨ s = b ∨ s = c) (h : s ≠ col a b c M col₀ e q g) : R g (g * s) :=
  (L.I.adj L.valid hs g h).reachable

lemma step_a {g : G} (h : Hx a b c M e q g) : R g (g * a) :=
  L.step (by simp) (by unfold col; rw [ite_eq_left h]; exact L.I.ab)

/-- Off `Z` the `c`-edges are used. -/
lemma step_c {g : G} (h : (g : G ⧸ D) ∉ Z) : R g (g * c) := by
  refine L.step (by simp) ?_
  unfold col
  split_ifs
  · exact L.I.bc.symm
  · rw [L.off g h]; exact L.I.ac.symm

/-- Off `Z` the `b`-edges are used, except at the hexagons. -/
lemma step_b {g : G} (h : (g : G ⧸ D) ∉ Z) (h' : ¬ Hx a b c M e q g) : R g (g * b) := by
  refine L.step (by simp) ?_
  unfold col
  rw [ite_eq_right h', L.off g h]; exact L.I.ab.symm

/-! ### The circles at the points of `eab` and `eba` -/

/-- Data for a circle: `p` is the even corner of the hexagon of `e` at a point off `Z`. -/
def Circ (a b c : G) (D : Subgroup G) (M : ℕ) (Z : Set (G ⧸ D)) (e : G) (q : ℕ) (p : G) : Prop :=
  (p : G ⧸ D) ∉ Z ∧ p * (b * c) ^ M = (b * c) ^ M * p ∧
    ∀ d ∈ D, Hx a b c M e q (p * d) → ∃ i < q, p * d = ((b * c) ^ M) ^ i * p ∨ p * d = ((b * c) ^ M) ^ i * p * b

lemma circ {p p' : G} (hp : p = e * a * b ∧ p' = e * b * a ∨ p = e * b * a ∧ p' = e * a * b) :
    Circ a b c D M Z e q p := by
  have h1 : (p : G ⧸ D) ∉ Z ∧ p * ν = ν * p ∧ p' * ν = ν * p' ∧ (p : G ⧸ D) ≠ p' ∧ (p = e * a * b ∨ p = e * b * a) := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rw [L.ptq]; exact L.xZ, L.even_q, L.even_r, by rw [L.ptq]; exact L.xy, Or.inl rfl⟩
    · exact ⟨L.yZ, L.even_r, L.even_q, by rw [L.ptq]; exact L.xy.symm, Or.inr rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h1
  refine ⟨h1, h2, fun d hd h => ?_⟩
  obtain ⟨i, hi, p₁, hp₁, h⟩ := (L.hx_iff _).1 h
  have h6 : (p : G ⧸ D) = p₁ := by
    have h7 : ((p * d : G) : G ⧸ D) = p₁ := by
      rcases h with h | h <;> rw [h]
      · exact L.pt_ν (L.even_all hp₁) i
      · rw [L.hex.pb]; exact L.pt_ν (L.even_all hp₁) i
    rwa [QuotientGroup.mk_mul_of_mem _ hd] at h7
  have h8 : p₁ = p := by
    rcases hp₁ with rfl | h7
    · exact absurd (h6 ▸ L.eZ) h1
    · by_contra hne
      refine h4 (h6.trans (congrArg _ ?_))
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  rw [h8] at h; exact ⟨i, hi, h⟩

variable {p : G} (P : Circ a b c D M Z e q p)
include P

/-- Between two copies nothing is cut. -/
lemma mid (i k : ℕ) (h0 : 0 < k) (h1 : k < M) : ¬ Hx a b c M e q (ν ^ i * p * (b * c) ^ k) := by
  intro h
  have hc : ∀ i, ν ^ i * p = p * ν ^ i := fun i => ((show Commute p ν from P.2.1).pow_right i).eq.symm
  have hr : ∀ i, ν ^ i * (b * c) ^ k = (b * c) ^ k * ν ^ i := fun i => by
    rw [← pow_mul, ← pow_add, ← pow_add, add_comm]
  rw [hc, mul_assoc] at h
  obtain ⟨i', -, h' | h'⟩ := P.2.2 _ (D.mul_mem (L.νD _) (L.ρD _)) h
  · rw [hc] at h'
    have h2 := mul_left_cancel h'
    refine L.least k h0 h1 ?_
    have : (b * c) ^ k = (ν ^ i)⁻¹ * ν ^ i' := by rw [← h2, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem (Subgroup.npow_mem_zpowers _ _)) (Subgroup.npow_mem_zpowers _ _)
  · rw [hc, mul_assoc] at h'
    have h2 := mul_left_cancel h'
    rw [← pow_mul, ← pow_mul, ← pow_add] at h2
    exact L.refl _ _ h2

lemma pt_mul (i : ℕ) {d : G} (hd : d ∈ D) : ((ν ^ i * p * d : G) : G ⧸ D) ∉ Z := by
  rw [QuotientGroup.mk_mul_of_mem _ hd, L.pt_ν P.2.1]; exact P.1

/-- Along the circle from one copy to the next. -/
lemma run (i k : ℕ) (h0 : 0 < k) (h1 : k ≤ M) : R (ν ^ i * p * b) (ν ^ i * p * (b * c) ^ k) := by
  have go : ∀ k, R (ν ^ i * p * (b * c) ^ k * b) (ν ^ i * p * (b * c) ^ (k + 1)) := fun k => by
    have := L.step_c (g := ν ^ i * p * (b * c) ^ k * b) (by
      rw [mul_assoc]; exact L.pt_mul P i (D.mul_mem (L.ρD _) L.bD))
    rwa [mul_assoc _ b c, mul_assoc _ _ (b * c), ← pow_succ] at this
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h2
    · have := go 0; rwa [pow_zero, mul_one] at this
    · exact ((ih h2 (by omega)).trans (L.step_b (L.pt_mul P i (L.ρD _)) (L.mid P i k h2 (by omega)))).trans (go k)

lemma run_next (i : ℕ) : R (ν ^ i * p * b) (ν ^ (i + 1) * p) := by
  have := L.run P i M L.M0 le_rfl
  rwa [mul_assoc _ p (_ ^ _), P.2.1, ← mul_assoc _ (_ ^ _) p, ← pow_succ] at this

/-- The copies that are not switched. -/
lemma uncut {i : ℕ} (hi : ∀ k < q, ν ^ i ≠ ν ^ k) : R (ν ^ i * p) (ν ^ i * p * b) := by
  refine L.step_b (by rw [L.pt_ν P.2.1]; exact P.1) fun h => ?_
  have hc : ∀ i, ν ^ i * p = p * ν ^ i := fun i => ((show Commute p ν from P.2.1).pow_right i).eq.symm
  rw [hc] at h
  obtain ⟨k, hk, h' | h'⟩ := P.2.2 _ (L.νD _) h
  · rw [hc] at h'; exact hi k hk (mul_left_cancel h')
  · rw [hc, mul_assoc] at h'
    have h2 := mul_left_cancel h'
    rw [← pow_mul, ← pow_mul] at h2
    exact L.refl _ _ h2

omit P in
/-- The copies are different. -/
lemma pow_inj {i k : ℕ} (hi : i < q) (hk : k < q) (h : ν ^ i = ν ^ k) : i = k :=
  L.sep i hi k hk (by rw [h])

omit P in
lemma q_le [Finite G] : q ≤ orderOf ν := by
  by_contra h
  have h1 := orderOf_pos ν
  have := L.pow_inj (i := orderOf ν) (k := 0) (by omega) (by omega) (by rw [pow_orderOf_eq_one, pow_zero])
  omega

omit P L in
lemma pow_new {i : ℕ} (h1 : q ≤ i) (h2 : i < orderOf ν) : ∀ k < q, ν ^ i ≠ ν ^ k := fun k hk h => by
  have := pow_injOn_Iio_orderOf (show i ∈ Set.Iio (orderOf ν) from h2) (show k ∈ Set.Iio (orderOf ν) from by
    have : k < orderOf ν := by omega
    exact this) h
  omega

/-- On the circle at `p` one goes from copy `i` to copy `i + 1`, modulo `q`. -/
lemma next [Finite G] {i : ℕ} (hi : i < q) : R (ν ^ i * p * b) (ν ^ ((i + 1) % q) * p) := by
  by_cases h : i + 1 < q
  · rw [Nat.mod_eq_of_lt h]; exact L.run_next P i
  have hqi : i + 1 = q := by omega
  rw [hqi, Nat.mod_self]
  have key : ∀ t, i + 1 + t ≤ orderOf ν → R (ν ^ i * p * b) (ν ^ (i + 1 + t) * p) := fun t => by
    induction t with
    | zero => exact fun _ => L.run_next P i
    | succ t ih =>
      intro h
      exact ((ih (by omega)).trans (L.uncut P (pow_new (by omega) (by omega)))).trans (L.run_next P _)
  have h1 := L.q_le
  have := key (orderOf ν - (i + 1)) (by omega)
  rwa [Nat.add_sub_cancel' (hqi ▸ h1), pow_orderOf_eq_one, ← pow_zero ν] at this

/-- If the cut places are on one cycle, so is the whole circle. -/
lemma cover [Finite G] {u : G} (h : ∀ i < q, R u (ν ^ i * p) ∧ R u (ν ^ i * p * b)) {d : G} (hd : d ∈ D) :
    R u (p * d) := by
  have hq := L.odd.pos
  have key : ∀ i, i < orderOf ν → R u (ν ^ i * p) ∧ R u (ν ^ i * p * b) := fun i => by
    induction i with
    | zero => exact fun _ => h 0 hq
    | succ i ih =>
      intro hi
      by_cases h1 : i + 1 < q
      · exact h _ h1
      · have h2 := (ih (by omega)).2.trans (L.run_next P i)
        exact ⟨h2, h2.trans (L.uncut P (pow_new (by omega) hi))⟩
  have all : ∀ i, R u (ν ^ i * p) ∧ R u (ν ^ i * p * b) := fun i => by
    rw [← pow_mod_orderOf]; exact key _ (Nat.mod_lt _ (orderOf_pos _))
  have hc : ∀ i, ν ^ i * p = p * ν ^ i := fun i => ((show Commute p ν from P.2.1).pow_right i).eq.symm
  have hpow : ∀ k, R u (p * (b * c) ^ k) ∧ R u (p * (b * c) ^ k * b) := fun k => by
    have e : p * (b * c) ^ k = ν ^ (k / M) * p * (b * c) ^ (k % M) := by
      rw [hc, mul_assoc, ← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e]
    rcases Nat.eq_zero_or_pos (k % M) with h0 | h0
    · rw [h0, pow_zero, mul_one]; exact all _
    · have h1 := Nat.mod_lt k L.M0
      have h2 := (all (k / M)).2.trans (L.run P (k / M) _ h0 h1.le)
      exact ⟨h2, h2.trans (L.step_b (L.pt_mul P _ (L.ρD _)) (L.mid P _ _ h0 h1))⟩
  obtain ⟨k, rfl | rfl⟩ := L.memD d hd
  · exact (hpow k).1
  · rw [← mul_assoc]; exact (hpow k).2

omit P

/-- The cycles on `Z` are cut once each. -/
lemma old [Finite G] {i : ℕ} (hi : i < q) {g : G} (h : R₀ (ν ^ i * e) g) : R (ν ^ i * e) g := by
  -- a cycle of the old 2-factor that meets `Z` stays there
  have stay : ∀ u v, R₀ u v → (u : G ⧸ D) ∈ Z → (v : G ⧸ D) ∈ Z := by
    rintro u v ⟨w⟩
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      refine fun hu => ih ?_
      obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
      rcases hs with rfl | rfl | rfl
      · exact L.stay _ hu (Ne.symm h1)
      · rwa [L.hex.pb]
      · rwa [QuotientGroup.mk_mul_of_mem _ L.cD]
  have hZ : ((ν ^ i * e : G) : G ⧸ D) ∈ Z := by rw [L.pt_ν L.even]; exact L.eZ
  -- the lost edges
  have lost : ∀ u v, R₀ (ν ^ i * e) u → (fac a b c col₀).Adj u v → ¬ (fac a b c (col a b c M col₀ e q)).Adj u v →
      s(u, v) = s(ν ^ i * e, ν ^ i * e * b) := by
    intro u v hu huv hn
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff huv
    have h2 : s = col a b c M col₀ e q u := by
      by_contra h; exact hn (L.I.adj L.valid hs u h)
    unfold col at h2
    split_ifs at h2 with h3
    · obtain ⟨k, hk, p, hp, h4⟩ := (L.hx_iff u).1 h3
      have h5 : (u : G ⧸ D) = p := by
        rcases h4 with rfl | rfl
        · exact L.pt_ν (L.even_all hp) k
        · rw [L.hex.pb]; exact L.pt_ν (L.even_all hp) k
      have h6 := stay _ _ hu hZ
      rw [h5] at h6
      rcases hp with h7 | h7 | h7 <;> rw [h7] at h4 h6
      · have h7 : R₀ (ν ^ k * e) (ν ^ k * e * b) :=
          (L.I.adj L.val (by simp) _ (by
            rw [L.free ((L.hx_iff _).2 ⟨k, hk, e, Or.inl rfl, Or.inl rfl⟩)]; exact L.I.ab.symm)).reachable
        have h8 : i = k := by
          refine L.sep i hi k hk ?_
          rcases h4 with h4 | h4 <;> rw [h4] at hu
          · exact hu
          · exact hu.trans h7.symm
        rw [h2, h8]
        rcases h4 with h4 | h4 <;> rw [h4]
        rw [L.hex.bb]; exact Sym2.eq_swap
      · rw [L.ptq] at h6; exact absurd h6 L.xZ
      · exact absurd h6 L.yZ
    · exact absurd h2 h1
  exact reach_local (L.I.isCycles L.val) (fun u v u' v' h1 h2 h3 h4 h5 h6 =>
    (lost u v h1 h3 h4).trans (lost u' v' h2 h5 h6).symm) h

/-- One round through the three corners moves the copy by two. -/
lemma two [Finite G] {i : ℕ} (hi : i < q) :
    R (ν ^ i * e) (ν ^ ((i + 1) % q) * (e * a * b)) ∧ R (ν ^ i * e) (ν ^ ((i + 2) % q) * (e * b * a)) ∧
      R (ν ^ i * e) (ν ^ ((i + 2) % q) * e) := by
  have hq := L.odd.pos
  have P₁ := L.circ (Or.inl ⟨rfl, rfl⟩)
  have P₂ := L.circ (Or.inr ⟨rfl, rfl⟩)
  have bb := L.hex.bb; have aa := L.hex.aa
  have hh : ∀ k < q, ∀ p, (p = e ∨ p = e * a * b ∨ p = e * b * a) → Hx a b c M e q (ν ^ k * p) :=
    fun k hk p hp => (L.hx_iff _).2 ⟨k, hk, p, hp, Or.inl rfl⟩
  have s1 : R (ν ^ i * e) (ν ^ i * (e * a * b) * b) := by
    have := L.step_a (hh i hi e (Or.inl rfl))
    simp only [← mul_assoc, bb] at this ⊢; exact this
  have h1 := s1.trans (L.next P₁ hi)
  have hi1 := Nat.mod_lt (i + 1) hq
  have s2 : R (ν ^ ((i + 1) % q) * (e * a * b)) (ν ^ ((i + 1) % q) * (e * b * a) * b) := by
    have := L.step_a (hh _ hi1 (e * a * b) (Or.inr (Or.inl rfl)))
    simp only [← mul_assoc] at this ⊢; rwa [L.hex.aba] at this
  have e2 : ((i + 1) % q + 1) % q = (i + 2) % q := by rw [Nat.mod_add_mod]
  have h2 := (h1.trans s2).trans (L.next P₂ hi1)
  rw [e2] at h2
  have hi2 := Nat.mod_lt (i + 2) hq
  have s3 : R (ν ^ ((i + 2) % q) * (e * b * a)) (ν ^ ((i + 2) % q) * e * b) := by
    have := L.step_a (hh _ hi2 (e * b * a) (Or.inr (Or.inr rfl)))
    simp only [← mul_assoc, aa] at this ⊢; exact this
  have s4 : R (ν ^ ((i + 2) % q) * e) (ν ^ ((i + 2) % q) * e * b) := by
    refine L.old hi2 (L.I.adj L.val (by simp) _ ?_).reachable
    rw [L.free (hh _ hi2 e (Or.inl rfl))]; exact L.I.ab.symm
  exact ⟨h1, h2, (h2.trans s3).trans s4.symm⟩

/-- All copies are on one cycle, because `q` is odd. -/
lemma one [Finite G] {i : ℕ} (hi : i < q) : R e (ν ^ i * e) := by
  have hq := L.odd.pos
  have key : ∀ k, R (ν ^ 0 * e) (ν ^ ((2 * k) % q) * e) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := (L.two (Nat.mod_lt (2 * k) hq)).2.2
      rw [Nat.mod_add_mod] at this
      exact ih.trans this
  obtain ⟨t, ht⟩ := L.odd
  rw [pow_zero, one_mul] at key
  rcases Nat.even_or_odd' i with ⟨k, h | h⟩
  · have := key k; rwa [← h, Nat.mod_eq_of_lt hi] at this
  · have := key (k + t + 1)
    rwa [show 2 * (k + t + 1) = i + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this

/-- The `q` cycles and everything at `eaD` and `ebaD` are on one cycle. -/
lemma reach_copies [Finite G] {g : G} (h : (∃ i < q, R₀ (ν ^ i * e) g) ∨ (g : G ⧸ D) = (e * a : G) ∨ (g : G ⧸ D) = (e * b * a : G)) :
    R e g := by
  have hq := L.odd.pos
  have P₁ := L.circ (Or.inl ⟨rfl, rfl⟩)
  have P₂ := L.circ (Or.inr ⟨rfl, rfl⟩)
  have bb := L.hex.bb; have aa := L.hex.aa
  have hh : ∀ k < q, ∀ p, (p = e ∨ p = e * a * b ∨ p = e * b * a) → Hx a b c M e q (ν ^ k * p) :=
    fun k hk p hp => (L.hx_iff _).2 ⟨k, hk, p, hp, Or.inl rfl⟩
  have get : ∀ x : G, (g : G ⧸ D) = (x : G) → ∃ d ∈ D, g = x * d := fun x hx =>
    ⟨x⁻¹ * g, QuotientGroup.eq.1 hx.symm, (mul_inv_cancel_left _ _).symm⟩
  have b1 : ∀ i < q, R e (ν ^ i * (e * a * b) * b) := fun i hi => by
    have := L.step_a (hh i hi e (Or.inl rfl))
    simp only [← mul_assoc, bb] at this ⊢
    exact (L.one hi).trans this
  -- the copy before `i`
  have back : ∀ i < q, ∃ k < q, (k + 1) % q = i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact ⟨q - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]⟩
    · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]⟩
  have a1 : ∀ i < q, R e (ν ^ i * (e * a * b)) := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := back i hi
    exact (L.one hk).trans (L.two hk).1
  have b2 : ∀ i < q, R e (ν ^ i * (e * b * a) * b) := fun i hi => by
    have := L.step_a (hh _ hi (e * a * b) (Or.inr (Or.inl rfl)))
    simp only [← mul_assoc] at this ⊢; rw [L.hex.aba] at this
    have h2 := a1 i hi
    simp only [← mul_assoc] at h2
    exact h2.trans this
  have a2 : ∀ i < q, R e (ν ^ i * (e * b * a)) := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := back i hi
    exact (b2 k hk).trans (L.next P₂ hk)
  rcases h with h | h | h
  · obtain ⟨i, hi, h⟩ := h
    exact (L.one hi).trans (L.old hi h)
  · obtain ⟨d, hd, rfl⟩ := get _ (h.trans L.ptq.symm)
    exact L.cover P₁ (fun i hi => ⟨a1 i hi, b1 i hi⟩) hd
  · obtain ⟨d, hd, rfl⟩ := get _ h
    exact L.cover P₂ (fun i hi => ⟨a2 i hi, b2 i hi⟩) hd

end Copies

namespace Gather
variable {a b c : G} {D : Subgroup G} {M : ℕ} {col₀ : G → G} {Z : Set (G ⧸ D)} {e : G} {q : ℕ}
  (L : Gather a b c D M col₀ Z e q)
include L

/-- Everything at `Z`, `eaD` and `ebaD` is on one cycle. -/
lemma reach_all [Finite G] {g : G} (h : (g : G ⧸ D) ∈ Z ∨ (g : G ⧸ D) = (e * a : G) ∨ (g : G ⧸ D) = (e * b * a : G)) :
    (fac a b c (Copies.col a b c M col₀ e q)).Reachable e g :=
  L.toCopies.reach_copies (h.imp_left (L.all g))

open Copies in
/-- **Joining an odd number of cycles.** After switching the `q` copies there is one cycle on `Z` and the points of
`ea` and `eba`, and nothing changes at the other points. -/
theorem good [Finite G] {Z' : Set (G ⧸ D)}
    (hZ : ∀ x, x ∈ Z' ↔ x ∈ Z ∨ x = (e * a : G) ∨ x = (e * b * a : G)) :
    HardCase.Good a b c Z' ∅ (col a b c M col₀ e q) := by
  have pb := L.hex.pb
  have pc : ∀ g : G, ((g * c : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g L.cD
  have hxZ : ∀ g, Hx a b c M e q g → (g : G ⧸ D) ∈ Z' := fun g h => by
    obtain ⟨i, -, p, hp, h⟩ := (L.toCopies.hx_iff g).1 h
    have h5 : (g : G ⧸ D) = p := by
      rcases h with rfl | rfl
      · exact L.toCopies.pt_ν (L.even_all hp) i
      · rw [L.hex.pb]; exact L.toCopies.pt_ν (L.even_all hp) i
    rw [h5, hZ]
    rcases hp with rfl | rfl | rfl
    exacts [Or.inl L.eZ, Or.inr (Or.inl L.ptq), Or.inr (Or.inr rfl)]
  have hcol : ∀ g : G, (g : G ⧸ D) ∉ Z' → col a b c M col₀ e q g = a := fun g hg => by
    unfold col
    rw [ite_eq_right fun h => hg (hxZ g h)]
    exact L.off g fun h => hg ((hZ _).2 (Or.inl h))
  have rZ : ∀ g g' : G, (g : G ⧸ D) ∈ Z' → (g' : G ⧸ D) ∈ Z' → (fac a b c (col a b c M col₀ e q)).Reachable g g' := fun g g' h h' =>
    (L.reach_all ((hZ _).1 h)).symm.trans (L.reach_all ((hZ _).1 h'))
  refine ⟨L.valid, fun g => ?_, fun g => ?_, rZ, by simp, fun g => ?_⟩
  · by_cases hg : (g : G ⧸ D) ∈ Z'
    · exact rZ _ _ hg (by rwa [pb])
    · exact L.step (by simp) (by rw [hcol g hg]; exact L.I.ab.symm)
  · by_cases hg : (g : G ⧸ D) ∈ Z'
    · exact rZ _ _ hg (by rwa [pc])
    · exact L.step (by simp) (by rw [hcol g hg]; exact L.I.ac.symm)
  · by_cases h : Hx a b c M e q g
    · exact Or.inr fun S hS => hS.1 _ (hxZ g h) _ (hxZ _ (L.hx_a h))
    · by_cases h1 : col₀ g = a
      · left; unfold col; rw [ite_eq_right h, h1]
      · right
        have h2 : (g : G ⧸ D) ∈ Z := by by_contra h2; exact h1 (L.off g h2)
        exact fun S hS => hS.1 _ ((hZ _).2 (Or.inl h2)) _ ((hZ _).2 (Or.inl (L.stay g h2 h1)))

end Gather
end VertexLink

#print axioms VertexLink.Gather.good
