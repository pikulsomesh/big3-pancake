import SmallM.Dens
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic

/-! **Euler's formula for the tiling, without topology.** `E` is a finite set of flags `w` (point `wD`, hexagon `w⟨a, b⟩`)
with `w` and `wb` together, so `e = |E| / 2` edges of the incidence graph of points and hexagons. Two flags are in the same
*region* if they are joined by steps `a`, `c`, and `b` outside `E`. Every closed walk is the boundary of a function on the
regions (`Pot`), so there are at least `e - n - h + 2` regions, `n`, `h` the numbers of points and hexagons. A region has at
least 10 edges on its boundary, as there is no closed chain of at most 4 hexagons (`ten`). So `4 e + 10 ≤ 5 (n + h)` if there
are two regions (`euler`). -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- Closed walks are boundaries: a function on the edges with sum 0 at every hexagon and at every point is the
difference of a function that changes only at steps `b`. -/
def Pot (a b c : G) (m : ℕ) : Prop := ∀ z : G → ZMod 2, (∀ w, z (w * b) = z w) →
  (∀ w, z w + z (w * a) + z (w * b * a) = 0) → (∀ w, ∑ k ∈ range m, z (w * (b * c) ^ k) = 0) →
    ∃ φ : G → ZMod 2, (∀ w, φ (w * a) = φ w) ∧ (∀ w, φ (w * c) = φ w) ∧ ∀ w, φ (w * b) = φ w + z w

lemma z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
lemma z2_add (x : ZMod 2) : x + x = 0 := by revert x; decide

section Chain
variable (H : Pts a b c D) (hG : NoShort a b D) {m : ℕ}
include H

lemma pow_step (w : G) (k : ℕ) : w * (b * c) ^ k * b * c = w * (b * c) ^ (k + 1) := by
  rw [pow_succ]; simp only [mul_assoc]

lemma pow_pt (w : G) (k : ℕ) : ((w * (b * c) ^ k : G) : G ⧸ D) = w :=
  QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem H.b_mem H.c_mem) _)

variable (hm : (b * c) ^ m = 1) {φ : G → ZMod 2} (φa : ∀ w, φ (w * a) = φ w) (φc : ∀ w, φ (w * c) = φ w)
include hm φc

/-- The sum at a point. -/
lemma pt_sum (w : G) : ∑ k ∈ range m, (φ (w * (b * c) ^ k) + φ (w * (b * c) ^ k * b)) = 0 := by
  have h1 : ∀ k, φ (w * (b * c) ^ k * b) = φ (w * (b * c) ^ (k + 1)) := fun k => by rw [← pow_step H, φc]
  have h2 : ∀ n, ∑ k ∈ range n, (φ (w * (b * c) ^ k) + φ (w * (b * c) ^ k * b)) = φ w + φ (w * (b * c) ^ n) := by
    intro n
    induction n with
    | zero => simp [z2_add]
    | succ n ih =>
      rw [sum_range_succ, ih, h1]
      have := z2_add (φ (w * (b * c) ^ n))
      linear_combination this
  rw [h2, hm, mul_one, z2_add]

variable (hm0 : 0 < m) (hk : ∀ k, 0 < k → k < m → (b * c) ^ k ≠ 1 ∧ (b * c) ^ k ≠ b)
include hm0 hk φa

/-- The boundary goes on at the other point of the hexagon, and there in another hexagon. -/
lemma go_on {w : G} (h : φ w + φ (w * b) ≠ 0) : ∃ v w', φ v + φ (v * b) ≠ 0 ∧ hx a b v = hx a b w ∧ (v : G ⧸ D) ≠ w ∧
    φ w' + φ (w' * b) ≠ 0 ∧ (w' : G ⧸ D) = v ∧ hx a b w' ≠ hx a b v := by
  have h1 : (φ w + φ (w * b)) + (φ (w * a) + φ (w * a * b)) + (φ (w * b * a) + φ (w * b * a * b)) = 0 := by
    have e : φ (w * b * a * b) = φ (w * a * b) := by
      have : w * b * a * b = w * a * b * a := by
        have := H.braid; simp only [mul_assoc] at this ⊢; rw [this]
      rw [this, φa]
    rw [e, φa, φa]
    have := z2_add (φ w); have := z2_add (φ (w * b)); have := z2_add (φ (w * a * b))
    linear_combination (z2_add (φ w)) + (z2_add (φ (w * b))) + this
  obtain ⟨v, v1, v2, v3⟩ : ∃ v, φ v + φ (v * b) ≠ 0 ∧ hx a b v = hx a b w ∧ (v : G ⧸ D) ≠ w := by
    by_cases h2 : φ (w * a) + φ (w * a * b) = 0
    · refine ⟨w * b * a, fun h3 => h ?_, by rw [hx_a H, hx_b H], (H.ne2 w).symm⟩
      rwa [h2, h3, add_zero, add_zero] at h1
    · exact ⟨w * a, h2, hx_a H w, (H.ne1 w).symm⟩
  obtain ⟨k, k1, k2, k3⟩ : ∃ k, 0 < k ∧ k < m ∧ φ (v * (b * c) ^ k) + φ (v * (b * c) ^ k * b) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h2 := pt_sum H hm φc v
    rw [sum_eq_single 0 (fun k h3 h4 => hc k (Nat.pos_of_ne_zero h4) (mem_range.1 h3))
      (fun h3 => absurd (mem_range.2 hm0) h3)] at h2
    exact v1 (by simpa using h2)
  refine ⟨v, v * (b * c) ^ k, v1, v2, v3, k3, pow_pt H v k, fun h => ?_⟩
  rcases same H h.symm (pow_pt H v k).symm with h4 | h4
  · exact (hk k k1 k2).1 (by simpa using h4)
  · exact (hk k k1 k2).2 (by simpa using h4)

include hG in
/-- **A region has at least 10 edges on its boundary.** -/
theorem ten {w : G} (h : φ w + φ (w * b) ≠ 0) (F : Finset G) (hF : ∀ w, φ w = 1 → φ (w * b) = 0 → w ∈ F) : 10 ≤ F.card := by
  have st := fun w h => go_on (w := w) H hm φa φc hm0 hk h
  choose! V W' s1 s2 s3 s4 s5 s6 using st
  -- the flags `u i`, `v i` in the hexagon `i`
  let u : ℕ → G := fun n => Nat.rec w (fun _ x => W' x) n
  have us : ∀ n, u (n + 1) = W' (u n) := fun n => rfl
  have hu : ∀ n, φ (u n) + φ (u n * b) ≠ 0 := fun n => by
    induction n with
    | zero => exact h
    | succ n ih => rw [us]; exact s4 _ ih
  let p : ℕ → G ⧸ D := fun n => QuotientGroup.mk (u n)
  let k : ℕ → G ⧸ Subgroup.closure {a, b} := fun n => hx a b (u n)
  have i1 : ∀ n, Inc (p n) (k n) := fun n => inc_mk _
  have vp : ∀ n, ((V (u n) : G) : G ⧸ D) = p (n + 1) := fun n => (s5 _ (hu n)).symm
  have i2 : ∀ n, Inc (p (n + 1)) (k n) := fun n => by rw [← vp]; exact ⟨_, rfl, s2 _ (hu n)⟩
  have np : ∀ n, p n ≠ p (n + 1) := fun n => by rw [← vp]; exact (s3 _ (hu n)).symm
  have nk : ∀ n, k n ≠ k (n + 1) := fun n h' => s6 _ (hu n) (by rw [s2 _ (hu n)]; exact h'.symm)
  have np2 : ∀ n, p n ≠ p (n + 2) := fun n h' => by
    have := i2 (n + 1); rw [show n + 1 + 1 = n + 2 from rfl, ← h'] at this
    exact nk n (inc2 H hG (np n) (i1 n) (i2 n) this (i1 (n + 1)))
  have nk2 : ∀ n, k n ≠ k (n + 2) := fun n h' => by
    have := i1 (n + 2); change Inc _ (k (n + 2)) at this; rw [← h'] at this
    exact nk n (inc2 H hG (np (n + 1)) (i2 n) this (i1 (n + 1)) (i2 (n + 1)))
  have nk3 : ∀ n, k n ≠ k (n + 3) := fun n h' => by
    have := i1 (n + 3); change Inc _ (k (n + 3)) at this; rw [← h'] at this
    exact inc3 H hG (np (n + 1)) (np (n + 2)) (np2 (n + 1)).symm (i1 (n + 1)) (i2 (n + 1)) (i1 (n + 2)) (i2 (n + 2)) this (i2 n)
      (nk (n + 1)) (fun h => nk2 n h.symm) (nk n)
  have np3 : ∀ n, p n ≠ p (n + 3) := fun n h' => by
    have := i2 (n + 2); rw [show n + 2 + 1 = n + 3 from rfl, ← h'] at this
    exact inc3 H hG (np n) (np (n + 1)) (np2 n).symm (i1 n) (i2 n) (i1 (n + 1)) (i2 (n + 1)) (i1 (n + 2)) this
      (nk n) (nk (n + 1)) (nk2 n).symm
  have nk4 : k 0 ≠ k 4 := fun h' => by
    have := i1 4; change Inc _ (k 4) at this; rw [← h'] at this
    exact inc4 H hG (np 1) (np 2) (np 3) (np3 1).symm (i1 1) (i2 1) (i1 2) (i2 2) (i1 3) (i2 3) this (i2 0)
      (nk 1) (nk 2) (fun h => nk3 0 h.symm) (nk 0)
  -- the member of the region on each edge
  let r : G → G := fun x => if φ x = 1 then x else x * b
  have r1 : ∀ x, φ x + φ (x * b) ≠ 0 → r x ∈ F := fun x hx' => by
    simp only [r]
    split_ifs with h1
    · refine hF x h1 ((z2 _).resolve_right fun h2 => hx' ?_)
      rw [h1, h2]; decide
    · have h1 := (z2 _).resolve_right h1
      refine hF _ ((z2 _).resolve_left fun h2 => hx' (by rw [h1, h2, add_zero])) (by rw [H.bb, h1])
  have r2 : ∀ x, hx a b (r x) = hx a b x ∧ ((r x : G) : G ⧸ D) = x := fun x => by
    simp only [r]; split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨hx_b H x, H.pb x⟩
  let f : Fin 5 × Bool → G := fun i => r (if i.2 then u i.1 else V (u i.1))
  have f1 : ∀ i, f i ∈ F := fun i => by
    simp only [f]; split_ifs
    · exact r1 _ (hu _)
    · exact r1 _ (s1 _ (hu _))
  have f2 : ∀ i, hx a b (f i) = k i.1 := fun i => by
    simp only [f, r2]; split_ifs
    · rfl
    · exact s2 _ (hu _)
  have f3 : ∀ i, ((f i : G) : G ⧸ D) = p (i.1 + if i.2 then 0 else 1) := fun i => by
    simp only [f, r2]; split_ifs
    · rfl
    · exact vp _
  have kinj : ∀ i j : ℕ, i < j → j < 5 → k i ≠ k j := by
    intro i j h1 h2
    obtain ⟨t, rfl⟩ : ∃ t, j = i + t := ⟨j - i, by omega⟩
    rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ (t = 4 ∧ i = 0)) with rfl | rfl | rfl | ⟨rfl, rfl⟩
    exacts [nk _, nk2 _, nk3 _, nk4]
  have finj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, s'⟩ h'
    have h1 := f2 (i, s); have h2 := f3 (i, s)
    rw [h', f2] at h1; rw [h', f3] at h2
    have h3 : (i : ℕ) = j := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact kinj _ _ h j.2 h1.symm
      · exact kinj _ _ h i.2 h1
    obtain rfl := Fin.ext h3
    cases s <;> cases s' <;> simp at h2 ⊢
    · exact (np _ h2)
    · exact (np _ h2.symm)
  have := card_le_card_of_injOn f (s := univ) (t := F) (fun i _ => f1 i) finj.injOn
  simpa using this

end Chain

section Euler
variable (H : Pts a b c D) (hG : NoShort a b D) {m : ℕ}

/-- one step inside a region -/
def St (a b c : G) (E : Finset G) (u v : G) : Prop := v = u * a ∨ v = u * c ∨ (v = u * b ∧ u ∉ E)

/-- the edge of a flag -/
def pr (a b : G) (D : Subgroup G) (w : G) : (G ⧸ D) × (G ⧸ Subgroup.closure {a, b}) := (QuotientGroup.mk w, hx a b w)

include H in
lemma pr_eq {x w : G} : pr a b D x = pr a b D w ↔ x = w ∨ x = w * b := by
  constructor
  · intro h
    exact same H (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
  · rintro (rfl | rfl)
    · rfl
    · exact Prod.ext (H.pb w) (hx_b H w)

include H in
lemma pr_card {E : Finset G} (hb : ∀ w ∈ E, w * b ∈ E) : E.card = 2 * (E.image (pr a b D)).card := by
  rw [card_eq_sum_card_image (pr a b D) E, sum_const_nat (m := 2), mul_comm]
  intro q hq
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
  rw [← card_pair (show w ≠ w * b from fun h => by
    have h1 : b = 1 := by simpa using h
    have h2 := H.ne3 w
    rw [h1, mul_one] at h2; exact h2 rfl)]
  congr 1; ext x
  simp only [mem_filter, mem_insert, mem_singleton, pr_eq H]
  constructor
  · exact fun h => h.2
  · rintro (rfl | rfl)
    · exact ⟨hw, Or.inl rfl⟩
    · exact ⟨hb _ hw, Or.inr rfl⟩

variable (hm : (b * c) ^ m = 1) (hm0 : 0 < m) (hk : ∀ k, 0 < k → k < m → (b * c) ^ k ≠ 1 ∧ (b * c) ^ k ≠ b)
include H hm hm0 hk

/-- the edges at a point -/
lemma pt_edges (w : G) (g : (G ⧸ D) × (G ⧸ Subgroup.closure {a, b}) → ZMod 2) (Q : Finset ((G ⧸ D) × (G ⧸ Subgroup.closure {a, b})))
    (h0 : ∀ q ∉ Q, g q = 0) (hQ : ∀ q ∈ Q, ∃ x, pr a b D x = q) :
    ∑ k ∈ range m, g (pr a b D (w * (b * c) ^ k)) = ∑ q ∈ Q.filter fun q => q.1 = QuotientGroup.mk w, g q := by
  have b2 := H.b2
  have hinj : Set.InjOn (fun k => pr a b D (w * (b * c) ^ k)) (range m : Finset ℕ) := by
    have key : ∀ i j, i < j → j < m → pr a b D (w * (b * c) ^ j) ≠ pr a b D (w * (b * c) ^ i) := by
      intro i j h1 h2 h
      have h3 := hk (j - i) (by omega) (by omega)
      have h4 : (b * c) ^ j = (b * c) ^ i * (b * c) ^ (j - i) := by rw [← pow_add]; congr 1; omega
      rcases (pr_eq H).1 h with h | h <;> rw [h4] at h
      · exact h3.1 (by simpa using h)
      · exact h3.2 (by simpa [mul_assoc] using h)
    intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact key i j h' (mem_range.1 hj) h.symm
    · exact key j i h' (mem_range.1 hi) h
  rw [← sum_image (s := range m) (f := g) hinj]
  symm
  refine sum_subset_zero_on_sdiff (fun q hq => ?_) (fun q hq => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨x, rfl⟩ := hQ q h1
    have h3 : w⁻¹ * x ∈ Subgroup.closure {b, c} := by rw [← H.D_eq]; exact QuotientGroup.eq.1 h2.symm
    rw [mem_dihedral H.b2 H.c2] at h3
    have h3 : ∃ n : ℤ, w⁻¹ * x = (b * c) ^ n ∨ w⁻¹ * x = (b * c) ^ n * b := by
      obtain ⟨n, h3 | h3⟩ := h3
      · exact ⟨n, Or.inl h3⟩
      · refine ⟨n - 1, Or.inr ?_⟩
        have e : (b * c) ^ n = (b * c) ^ (n - 1) * (b * c) := by rw [← zpow_add_one, sub_add_cancel]
        rw [h3, e]; simp only [mul_assoc, H.c2, mul_one]
    obtain ⟨n, h3⟩ := h3
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm0
    obtain ⟨k, hk'⟩ : ∃ k : ℕ, (k : ℤ) = n % m := ⟨(n % m).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')⟩
    have h4 : (b * c) ^ n = (b * c) ^ k := by
      have e : (b * c) ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact hm
      conv_lhs => rw [← Int.emod_add_mul_ediv n m, zpow_add, zpow_mul, e, one_zpow, mul_one, ← hk', zpow_natCast]
    refine mem_image.2 ⟨k, mem_range.2 (by have := Int.emod_lt_of_pos n hm'; omega), ?_⟩
    rw [h4] at h3
    refine ((pr_eq H).2 ?_).symm
    rcases h3 with h3 | h3
    · left; rw [← h3]; group
    · right; rw [mul_assoc, ← h3]; group
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
    obtain ⟨k, -, rfl⟩ := mem_image.1 h1
    exact h0 _ fun h => h2 (mem_filter.2 ⟨h, pow_pt H w k⟩)

omit hm hm0 hk in
/-- the edges at a hexagon -/
lemma hx_edges (w : G) (g : (G ⧸ D) × (G ⧸ Subgroup.closure {a, b}) → ZMod 2) (Q : Finset ((G ⧸ D) × (G ⧸ Subgroup.closure {a, b})))
    (h0 : ∀ q ∉ Q, g q = 0) (hQ : ∀ q ∈ Q, ∃ x, pr a b D x = q) :
    g (pr a b D w) + g (pr a b D (w * a)) + g (pr a b D (w * b * a)) = ∑ q ∈ Q.filter fun q => q.2 = hx a b w, g q := by
  have n1 : pr a b D w ≠ pr a b D (w * a) := fun h => H.ne1 w (congrArg Prod.fst h)
  have n2 : pr a b D w ≠ pr a b D (w * b * a) := fun h => H.ne2 w (congrArg Prod.fst h)
  have n3 : pr a b D (w * a) ≠ pr a b D (w * b * a) := fun h => H.ne3 w (congrArg Prod.fst h)
  have e : g (pr a b D w) + g (pr a b D (w * a)) + g (pr a b D (w * b * a)) =
      ∑ q ∈ {pr a b D w, pr a b D (w * a), pr a b D (w * b * a)}, g q := by
    rw [sum_insert (by simp [n1, n2]), sum_insert (by simp [n3]), sum_singleton, add_assoc]
  rw [e]
  symm
  refine sum_subset_zero_on_sdiff (fun q hq => ?_) (fun q hq => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    obtain ⟨x, rfl⟩ := hQ q h1
    have h3 := (mem_tri_hx H).2 ⟨x, h2, rfl⟩
    simp only [tri, mem_insert, mem_singleton] at h3 ⊢
    rcases h3 with h3 | h3 | h3
    · exact Or.inl (Prod.ext h3 h2)
    · exact Or.inr (Or.inl (Prod.ext h3 (h2.trans (hx_a H w).symm)))
    · exact Or.inr (Or.inr (Prod.ext h3 (h2.trans ((hx_a H _).trans (hx_b H w)).symm)))
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
    refine h0 _ fun h => h2 (mem_filter.2 ⟨h, ?_⟩)
    simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · rfl
    · exact hx_a H w
    · exact (hx_a H _).trans (hx_b H w)

include hG in
/-- **Euler's formula, as an inequality.** -/
theorem euler (pot : Pot a b c m) {E : Finset G} (hb : ∀ w ∈ E, w * b ∈ E) (hne : E.Nonempty) {e n h : ℕ}
    (he : (E.image (pr a b D)).card = e) (hn : (E.image fun w => (QuotientGroup.mk w : G ⧸ D)).card = n)
    (hh : (E.image (hx a b)).card = h) : e + 1 ≤ n + h ∨ 4 * e + 10 ≤ 5 * (n + h) := by
  set Q := E.image (pr a b D) with hQ
  set P := E.image fun w => (QuotientGroup.mk w : G ⧸ D) with hP
  set K := E.image (hx a b) with hK
  obtain ⟨w₀, hw₀⟩ := hne
  have p0 : (QuotientGroup.mk w₀ : G ⧸ D) ∈ P := mem_image_of_mem _ hw₀
  have memQ : ∀ w, pr a b D w ∈ Q ↔ w ∈ E := fun w => by
    constructor
    · intro hq
      obtain ⟨x, hx1, hx2⟩ := mem_image.1 hq
      rcases (pr_eq H).1 hx2.symm with rfl | rfl
      · exact hx1
      · exact hb _ hx1
    · exact fun hw => mem_image_of_mem _ hw
  have hQ' : ∀ q ∈ Q, ∃ x, pr a b D x = q := fun q hq => (mem_image.1 hq).imp fun _ h => h.2
  let ex : (Q → ZMod 2) → (G ⧸ D) × (G ⧸ Subgroup.closure {a, b}) → ZMod 2 := fun f q => if hq : q ∈ Q then f ⟨q, hq⟩ else 0
  have ex1 : ∀ f (q : Q), ex f q = f q := fun f q => by simp [ex]
  have ex0 : ∀ f, ∀ q ∉ Q, ex f q = 0 := fun f q hq => by simp [ex, hq]
  have exs : ∀ f (p : (G ⧸ D) × (G ⧸ Subgroup.closure {a, b}) → Prop), ∑ q ∈ Q.filter p, ex f q = ∑ q : Q, if p q then f q else 0 := fun f p => by
    rw [sum_filter, ← sum_coe_sort Q]
    exact sum_congr rfl fun q _ => by rw [ex1]
  -- the sums at the points and hexagons
  let δ : (Q → ZMod 2) →ₗ[ZMod 2] ({p // p ∈ P.erase (QuotientGroup.mk w₀)} → ZMod 2) × ({k // k ∈ K} → ZMod 2) :=
    { toFun := fun f => (fun p => ∑ q : Q, if q.1.1 = p.1 then f q else 0, fun k => ∑ q : Q, if q.1.2 = k.1 then f q else 0)
      map_add' := fun f g => by
        refine Prod.ext (funext fun p => ?_) (funext fun k => ?_) <;>
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
          exact sum_congr rfl fun q _ => by split_ifs <;> simp
      map_smul' := fun r f => by
        refine Prod.ext (funext fun p => ?_) (funext fun k => ?_) <;>
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_sum, RingHom.id_apply]
          exact sum_congr rfl fun q _ => by split_ifs <;> simp }
  have d1 := LinearMap.finrank_range_add_finrank_ker δ
  have d2 := Submodule.finrank_le (LinearMap.range δ)
  rw [Module.finrank_prod] at d2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at d1 d2
  rw [card_erase_of_mem p0, hn, hh] at d2
  rw [he] at d1
  have n0 : 0 < n := hn ▸ card_pos.2 ⟨_, p0⟩
  -- regions
  let Cl := Quot (St a b c E)
  have qa : ∀ w, (Quot.mk _ (w * a) : Cl) = Quot.mk _ w := fun w => (Quot.sound (show St a b c E w (w * a) from Or.inl rfl)).symm
  have qc : ∀ w, (Quot.mk _ (w * c) : Cl) = Quot.mk _ w := fun w => (Quot.sound (show St a b c E w (w * c) from Or.inr (Or.inl rfl))).symm
  have qb : ∀ w, w ∉ E → (Quot.mk _ (w * b) : Cl) = Quot.mk _ w := fun w hw => (Quot.sound (show St a b c E w (w * b) from Or.inr (Or.inr ⟨rfl, hw⟩))).symm
  have hrep : ∀ q : Q, ∃ w ∈ E, pr a b D w = q := fun q => mem_image.1 q.2
  choose rp rpE rpq using hrep
  -- the boundary map
  let β : (Cl → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun φ q => φ (Quot.mk _ (rp q)) + φ (Quot.mk _ (rp q * b))
      map_add' := fun φ ψ => by ext q; simp only [Pi.add_apply]; ring
      map_smul' := fun r φ => by ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : LinearMap.ker δ ≤ LinearMap.range β := by
    intro f hf
    have hf := LinearMap.mem_ker.1 hf
    have f2 : ∀ k, ∑ q ∈ Q.filter (fun q => q.2 = k), ex f q = 0 := fun k => by
      by_cases hk' : k ∈ K
      · rw [exs]; exact congrFun (congrArg Prod.snd hf) ⟨k, hk'⟩
      · rw [filter_eq_empty_iff.2, sum_empty]
        intro q hq h
        obtain ⟨x, hx1, rfl⟩ := mem_image.1 hq
        exact hk' (h ▸ mem_image_of_mem _ hx1)
    have f1' : ∀ p, p ≠ QuotientGroup.mk w₀ → ∑ q ∈ Q.filter (fun q => q.1 = p), ex f q = 0 := fun p hp0 => by
      by_cases hp : p ∈ P
      · rw [exs]; exact congrFun (congrArg Prod.fst hf) ⟨p, mem_erase.2 ⟨hp0, hp⟩⟩
      · rw [filter_eq_empty_iff.2, sum_empty]
        intro q hq h
        obtain ⟨x, hx1, rfl⟩ := mem_image.1 hq
        exact hp (h ▸ mem_image_of_mem (fun w => (QuotientGroup.mk w : G ⧸ D)) hx1)
    have f0 : ∑ q ∈ Q, ex f q = 0 := by
      rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := K) fun q hq => by
        obtain ⟨x, hx1, rfl⟩ := mem_image.1 hq; exact mem_image_of_mem _ hx1]
      exact sum_eq_zero fun k _ => f2 k
    have f1 : ∀ p, ∑ q ∈ Q.filter (fun q => q.1 = p), ex f q = 0 := fun p => by
      by_cases hp0 : p = QuotientGroup.mk w₀
      · rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := P) fun q hq => by
          obtain ⟨x, hx1, rfl⟩ := mem_image.1 hq; exact mem_image_of_mem (fun w => (QuotientGroup.mk w : G ⧸ D)) hx1,
          sum_eq_single (QuotientGroup.mk w₀) (fun p _ h => f1' p h) (fun h => absurd p0 h)] at f0
        rw [hp0]; exact f0
      · exact f1' p hp0
    obtain ⟨φ, φa, φc, φb⟩ := pot (fun w => ex f (pr a b D w))
      (fun w => by rw [(pr_eq H).2 (Or.inr rfl)])
      (fun w => by rw [hx_edges H w _ Q (ex0 f) hQ', f2])
      (fun w => by rw [pt_edges H hm hm0 hk w _ Q (ex0 f) hQ', f1])
    refine LinearMap.mem_range.2 ⟨Quot.lift φ ?_, ?_⟩
    · rintro u v (rfl | rfl | ⟨rfl, hu⟩)
      · exact (φa u).symm
      · exact (φc u).symm
      · rw [φb, ex0 f _ (fun h => hu ((memQ u).1 h)), add_zero]
    · ext q
      change φ (rp q) + φ (rp q * b) = f q
      rw [φb, rpq, ex1]
      linear_combination z2_add (φ (rp q))
  have d3 := Submodule.finrank_mono hle
  by_cases hs : Subsingleton Cl
  · left
    have d4 := LinearMap.finrank_range_add_finrank_ker β
    have : Finite Cl := Finite.of_subsingleton
    have : LinearMap.range β = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨φ, rfl⟩
      rw [Submodule.mem_bot]
      ext q
      change φ _ + φ _ = 0
      rw [Subsingleton.elim (Quot.mk _ (rp q * b) : Cl) (Quot.mk _ (rp q))]; exact z2_add _
    rw [this, finrank_bot] at d3
    omega
  right
  -- the boundary of a region
  let bdy : Cl → Finset G := fun C => E.filter fun w => (Quot.mk _ w : Cl) = C ∧ (Quot.mk _ (w * b) : Cl) ≠ C
  have hbd : ∀ C, 10 ≤ (bdy C).card := by
    intro C
    let φ : G → ZMod 2 := fun w => if (Quot.mk _ w : Cl) = C then 1 else 0
    have h1 : ∀ w, φ w = 1 ↔ (Quot.mk _ w : Cl) = C := fun w => by simp [φ]
    have h0 : ∀ w, φ w = 0 ↔ (Quot.mk _ w : Cl) ≠ C := fun w => by simp [φ]
    obtain ⟨w, hw⟩ : ∃ w, φ w + φ (w * b) ≠ 0 := by
      by_contra hc
      push Not at hc
      refine hs ?_
      obtain ⟨x, rfl⟩ := Quot.exists_rep C
      have hall : ∀ g : G, ∀ w, φ (w * g) = φ w := by
        intro g
        have hg : g ∈ Subgroup.closure {a, b, c} := by rw [H.gen]; exact Subgroup.mem_top g
        induction hg using Subgroup.closure_induction with
        | mem y hy =>
          intro w
          rcases hy with rfl | rfl | rfl
          · simp only [φ, qa]
          · linear_combination hc w - z2_add (φ w)
          · simp only [φ, qc]
        | one => intro w; rw [mul_one]
        | mul y y' _ _ h1 h2 => intro w; rw [← mul_assoc, h2, h1]
        | inv y _ h1 => intro w; rw [← h1 (w * y⁻¹), inv_mul_cancel_right]
      have : ∀ C' : Cl, C' = Quot.mk _ x := fun C' => by
        obtain ⟨y, rfl⟩ := Quot.exists_rep C'
        refine (h1 y).1 ?_
        have := hall (x⁻¹ * y) x
        rw [mul_inv_cancel_left] at this
        rw [this]; exact (h1 x).2 rfl
      exact ⟨fun C₁ C₂ => (this C₁).trans (this C₂).symm⟩
    refine ten H hG hm (φ := φ) (fun w => by simp only [φ, qa]) (fun w => by simp only [φ, qc]) hm0 hk hw _ fun w h2 h3 => ?_
    refine mem_filter.2 ⟨?_, (h1 w).1 h2, (h0 _).1 h3⟩
    by_contra hw
    exact (h0 _).1 h3 (by rw [qb w hw]; exact (h1 w).1 h2)
  have hfin : Finite Cl := by
    have hx : ∀ C, ∃ w : E, (Quot.mk _ w.1 : Cl) = C := fun C => by
      obtain ⟨w, hw⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) (hbd C))
      exact ⟨⟨w, (mem_filter.1 hw).1⟩, (mem_filter.1 hw).2.1⟩
    exact Finite.of_surjective (fun w : E => (Quot.mk _ w.1 : Cl)) hx
  have : Fintype Cl := Fintype.ofFinite Cl
  have d4 := LinearMap.finrank_range_add_finrank_ker β
  rw [Module.finrank_fintype_fun_eq_card] at d4
  have d5 : 0 < Module.finrank (ZMod 2) (LinearMap.ker β) := by
    have : Nontrivial (LinearMap.ker β) := by
      refine ⟨⟨⟨fun _ => 1, ?_⟩, 0, fun h => ?_⟩⟩
      · rw [LinearMap.mem_ker]; ext q; exact z2_add 1
      · have := congrFun (congrArg Subtype.val h) (Quot.mk _ w₀)
        exact one_ne_zero (α := ZMod 2) this
    exact Module.finrank_pos
  have d6 : 10 * Fintype.card Cl ≤ E.card := by
    rw [card_eq_sum_card_fiberwise (f := fun w => (Quot.mk _ w : Cl)) (t := univ) (fun _ _ => mem_univ _), mul_comm, ← smul_eq_mul,
      ← card_univ]
    refine card_nsmul_le_sum _ _ _ fun C _ => (hbd C).trans (card_le_card fun w hw => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.1⟩
  rw [pr_card H hb, ← hQ, he] at d6
  omega

end Euler

end SmallM
