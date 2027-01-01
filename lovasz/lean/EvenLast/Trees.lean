import EvenLast.Carry
import ReflEvenCore.Curve
import Reflection.Reduce
import Reflection.Main
import EvenRefl.Cycle
import OddOverlap.Quot

/-! A tree of untouched hexagons on the cycles of the 2-factor of a closed curve in `G/K` gives one in
`G`, if `K` is a normal subgroup in `D` and the curve is closed in `G` as well. -/

namespace EvenLast

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore
open Reflection (BK Bd Cm Dirty Cyl cyl cyl_eq t2 u1 nxt_nb mem_of_map)
open TheoremD hiding Good Good.const Good.connected
open ShortChains hiding rep_not rep_inner
open Reflection (rep_not rep_inner)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {θ : G →* Q}
  {χ : G →* ℤˣ} {χq : Q →* ℤˣ} {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The points of `G` and of the quotient. -/
lemma th_pt (hK : θ.ker ≤ D) {x y : G} : (θ x : Q ⧸ D.map θ) = θ y ↔ (x : G ⧸ D) = y := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  exact ⟨mem_of_map hK, Subgroup.mem_map_of_mem θ⟩

lemma th_nb (k : ZMod 2) (j : ℕ) (s : Bool) :
    nb (θ a) (θ b) (θ (g k) * (θ c * θ b) ^ j) s = θ (nb a b (g k * (c * b) ^ j) s) := by
  cases s <;> simp [nb]

lemma th_inner {x : G} (h : Inner b c g i x) : Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) := by
  obtain ⟨k, j, h0, hj, h | h⟩ := h
  · exact ⟨k, j, h0, hj, Or.inl (by rw [h]; simp)⟩
  · exact ⟨k, j, h0, hj, Or.inr (by rw [h]; simp)⟩

lemma th_inC {x : G} (h : InC b c g i x) : InC (θ b) (θ c) (fun k => θ (g k)) i (θ x) := by
  obtain ⟨k, j, hj, h | h⟩ := h
  · exact ⟨k, j, hj, Or.inl (by rw [h]; simp)⟩
  · exact ⟨k, j, hj, Or.inr (by rw [h]; simp)⟩

lemma th_inB {x : G} (h : InB a b c g i neg x) :
    InB (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg (θ x) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨θ u, ?_, h.imp (fun h => by rw [h]) fun h => by rw [h, map_mul]⟩
  rcases hu with ⟨k, j, h0, hj, h | h⟩ | ⟨k, hk, h⟩
  · exact Or.inl ⟨k, j, h0, hj, Or.inl (by rw [h]; simp)⟩
  · exact Or.inl ⟨k, j, h0, hj, Or.inr (by rw [h]; simp)⟩
  · exact Or.inr ⟨k, hk, by rw [h]; simp [nxt]⟩

/-- The points that the curve distinguishes are the same. -/
lemma th_bd (hK : θ.ker ≤ D) {x y : G} :
    Bd (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i (θ x : Q ⧸ D.map θ) (θ y : Q ⧸ D.map θ) ↔
      Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D) := by
  unfold Reflection.Bd Reflection.BK; simp only [th_nb, th_pt hK]

lemma th_cm (hK : θ.ker ≤ D) {x : G} :
    Cm (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i (θ x : Q ⧸ D.map θ) ↔
      Cm a b c D g i (x : G ⧸ D) := by
  rw [cm_iff, cm_iff]; simp only [th_nb, th_pt hK]

lemma th_dirty (hθ : Function.Surjective θ) (hK : θ.ker ≤ D) {x : G} :
    Dirty (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg (θ x : Q ⧸ D.map θ) ↔
      Dirty a b c D g i neg (x : G ⧸ D) := by
  have e : ∀ k, nxt (θ a) (θ b) (θ c) (fun k => θ (g k)) i k = θ (nxt a b c g i k) := fun k => by
    simp [nxt]
  unfold Reflection.Dirty OnC
  simp only [e, th_pt hK, th_cm hK]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨q, h1, h2⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := hθ y
    exact ⟨_, (th_bd hK).1 h1, (th_cm hK).1 h2⟩
  · rintro ⟨q, h1, h2⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨_, (th_bd hK).2 h1, (th_cm hK).2 h2⟩

section
variable [Finite G] [Finite Q] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (W : Wk a b c D χ g i neg) (hθ : Function.Surjective θ) (hK : θ.ker ≤ D)
  (Hq : Pts (θ a) (θ b) (θ c) (D.map θ)) (Iq : Invs (θ a) (θ b) (θ c)) (ya : χq (θ a) = -1)
  (yb : χq (θ b) = -1) (yc : χq (θ c) = -1)
  (Wq : Wk (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg)
include H I xa xb xc W hθ hK Hq Iq ya yb yc Wq

/-- **The same cycles.** -/
theorem same_cycles {x y : G} (hx' : ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x))
    (hy : ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ y)) :
    Re (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg (θ x) (θ y) ↔ Re a b c g i neg x y := by
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hθ hK
  have F : Same a b c D g (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) φ :=
    ⟨fun k => hφ _, fun k j s => by rw [hφ, th_nb]⟩
  have F' : Same (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) a b c D g φ.symm :=
    ⟨fun k => by rw [Equiv.symm_apply_eq, hφ], fun k j s => by rw [Equiv.symm_apply_eq, hφ, th_nb]⟩
  have hx0 : ¬ Inner b c g i x := fun h => hx' (th_inner h)
  have hy0 : ¬ Inner b c g i y := fun h => hy (th_inner h)
  constructor
  · intro h
    refine carry Hq yb yc Wq H I xa xb xc W F' h hx0 hy0 ?_ ?_
    · rw [rep_not hx', ← hφ, Equiv.symm_apply_apply]
    · rw [rep_not hy, ← hφ, Equiv.symm_apply_apply]
  · intro h
    refine carry H xb xc W Hq Iq ya yb yc Wq F h hx' hy ?_ ?_
    · rw [rep_not hx0, hφ]
    · rw [rep_not hy0, hφ]

/-- **The tree in `G`.** -/
theorem lift_tree [Fintype G] {S : Finset Q}
    (s1 : ∀ e ∈ S, ∀ x ∈ hexagon (θ a) (θ b) e, col0 (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg x = θ a)
    (s2 : JoinsV (θ a) (θ b) (cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) S)
    (s3 : 2 * S.card + 1 ≤ Nat.card (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg)) :
    ∃ S' : Finset G, (∀ e ∈ S', θ e ∈ S) ∧ (∀ e ∈ S, ∃ e' ∈ S', θ e' = e) ∧
      (∀ e ∈ S', ∀ e' ∈ S', θ e = θ e' → e = e') ∧
      (∀ e ∈ S', ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S' ∧ 2 * S'.card + 1 ≤ Nat.card (Cyl a b c g i neg) := by
  obtain ⟨l, hl⟩ := hθ.hasRightInverse
  have li : Function.Injective l := fun x y h => by rw [← hl x, ← hl y, h]
  have Cq := cv Hq yb yc Wq
  set cq := cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg with hcq
  have key : ∀ x y : G, ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) →
      ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ y) →
      (cq (θ x) = cq (θ y) ↔ cyl a b c g i neg x = cyl a b c g i neg y) := fun x y hx' hy => by
    rw [cyl_eq, cyl_eq]; exact same_cycles H I xa xb xc W hθ hK Hq Iq ya yb yc Wq hx' hy
  have rq : ∀ z, ∃ x : G, ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) ∧ cq (θ x) = z := fun z => by
    induction z using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
    obtain ⟨u, h1, -, h2⟩ := rep_reach Hq Iq ya yb yc Wq y
    obtain ⟨u, rfl⟩ := hθ u
    exact ⟨u, h1, cyl_eq.2 h2.symm⟩
  choose r r1 r2 using rq
  let Ψ : Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg → Cyl a b c g i neg := fun z =>
    cyl a b c g i neg (r z)
  have hΨ : ∀ x : G, ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) → Ψ (cq (θ x)) = cyl a b c g i neg x :=
    fun x hx' => (key _ _ (r1 _) hx').1 (r2 _)
  have Ψi : Function.Injective Ψ := fun z w h => by
    rw [← r2 z, ← r2 w]; exact (key _ _ (r1 _) (r1 _)).2 h
  have Ψs : Function.Surjective Ψ := fun z => by
    induction z using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
    obtain ⟨u, h1, -, h2⟩ := rep_reach H I xa xb xc W y
    obtain ⟨v, h3, h4⟩ := exists_el Hq Iq ya yb yc Wq (θ u : Q ⧸ D.map θ)
    obtain ⟨v, rfl⟩ := hθ v
    refine ⟨cq (θ v), (hΨ v h3).trans (cyl_eq.2 ?_)⟩
    exact (full_pt H I xa xb xc W (fun h => h3 (th_inner h)) h1 ((th_pt hK).1 h4)).trans h2.symm
  have hin : ∀ e ∈ S, ∀ x ∈ hexagon a b (l e), θ x ∈ hexagon (θ a) (θ b) e := fun e _ x hx' => by
    have := OddOverlap.map_hexagon (π := θ) hx'
    rwa [hl e] at this
  have nin : ∀ x : G, col0 (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg (θ x) = θ a →
      ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) := fun x h h' => by
    rw [col_c Hq Cq (Inner.inC Hq h')] at h; exact Iq.ac h.symm
  refine ⟨S.image l, fun e he => ?_, fun e he => ⟨l e, Finset.mem_image_of_mem _ he, hl e⟩,
    fun e he e' he' h => ?_, fun e he x hx' => ?_, fun R hR => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he
    rwa [hl e]
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he'
    rw [hl, hl] at h; rw [h]
  · obtain ⟨e, he0, rfl⟩ := Finset.mem_image.1 he
    have h := s1 e he0 _ (hin e he0 x hx')
    refine ShortChains.col_a (fun h1 => ?_) fun h1 => ?_
    · rw [col_c Hq Cq (th_inC h1)] at h; exact Iq.ac h.symm
    · rw [col_b Hq Cq (th_inB h1)] at h; exact Iq.ab h.symm
  · have h := s2 (R.comap Ψ) fun e he => by
      have h1 := hR (l e) (Finset.mem_image_of_mem _ he)
      have n0 := nin (l e) (s1 e he _ (hin e he _ (mem_hexagon_self _)))
      have n1 := nin (l e * a) (s1 e he _ (hin e he _ (mem_hexagon.2 (by simp))))
      have n2 := nin (l e * b * a) (s1 e he _ (hin e he _ (mem_hexagon.2 (by simp))))
      rw [← hΨ _ n0, ← hΨ _ n1, ← hΨ _ n2] at h1
      simp only [map_mul, hl e] at h1
      exact h1
    intro x y
    obtain ⟨x, rfl⟩ := Ψs x
    obtain ⟨y, rfl⟩ := Ψs y
    exact h x y
  · rw [Finset.card_image_of_injective _ li]
    exact s3.trans (le_of_eq (Nat.card_eq_of_bijective Ψ ⟨Ψi, Ψs⟩))

end

end EvenLast
