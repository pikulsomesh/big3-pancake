import NoShort.Tri
import HardCase.Cuts

/-! Finite quotients without short extra relations: counting neighbours and cuts. -/

open Finset
open Classical

namespace NoShort

universe u
variable {Δ : Type*} [Group Δ] {a b c : Δ} {m l : ℕ} {h : Δ → ℝ}

/-- The products of at most `N` factors `δ a` with `δ ∈ ⟨b, c⟩`. -/
def M (a b c : Δ) : ℕ → Set Δ
  | 0 => {1}
  | n + 1 => M a b c n ∪ {g | ∃ w ∈ M a b c n, ∃ δ ∈ Subgroup.closure {b, c}, g = w * δ * a}

lemma M_mono {n n' : ℕ} (hn : n ≤ n') : M a b c n ⊆ M a b c n' := by
  induction n', hn using Nat.le_induction with
  | base => exact subset_rfl
  | succ k _ ih => exact ih.trans Set.subset_union_left

lemma one_mem_M (n : ℕ) : (1 : Δ) ∈ M a b c n := M_mono (Nat.zero_le n) rfl

lemma step_mem_M {n : ℕ} {w δ : Δ} (hw : w ∈ M a b c n) (hδ : δ ∈ Subgroup.closure {b, c}) :
    w * δ * a ∈ M a b c (n + 1) := Or.inr ⟨w, hw, δ, hδ, rfl⟩

namespace Geo
variable (E : Geo a b c m l h)
include E

lemma dih (hm : 0 < m) {δ : Δ} : δ ∈ Subgroup.closure {b, c} ↔
    ∃ i < m, δ = (b * c) ^ i ∨ δ = c * (b * c) ^ i := by
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  constructor
  · intro hδ
    obtain ⟨i, hi, h1 | h1⟩ := (mem_dih E.b2 E.c2 hm E.bcm).1 hδ
    · exact ⟨i, hi, Or.inl h1⟩
    · -- a product `(bc)ⁱ c` is its own inverse
      have h2 := (mem_dih E.b2 E.c2 hm E.bcm).1 (Subgroup.mul_mem _ hc hδ)
      obtain ⟨j, hj, h2 | h2⟩ := h2
      · exact ⟨j, hj, Or.inr (by rw [← h2, ← mul_assoc, E.c2, one_mul])⟩
      · exfalso
        have h3 : c * (b * c) ^ i = (b * c) ^ j := mul_right_cancel (b := c) (by rw [mul_assoc, ← h1, h2])
        have hz := HardCase.conj_zpow_right E.b2 E.c2 (i : ℤ)
        rw [zpow_natCast] at hz
        have h4 : (b * c) ^ (j + i) * c = 1 := by
          rw [h3, zpow_neg, zpow_natCast] at hz
          have : (b * c) ^ j * c * (b * c) ^ i = 1 := by
            rw [hz, inv_mul_cancel]
          rw [mul_assoc, h3] at this
          -- then `c (bc)ⁱ` is a rotation; use that it is not
          have h5 : (b * c) ^ (j + j) = 1 := by rw [pow_add]; exact this
          have h6 : c * (b * c) ^ (i + (m * (i + 1) - i)) = (b * c) ^ (j + (m * (i + 1) - i)) := by
            rw [pow_add, ← mul_assoc, h3, ← pow_add]
          have h7 : i ≤ m * (i + 1) := by nlinarith
          rw [show i + (m * (i + 1) - i) = m * (i + 1) by omega, pow_mul, E.bcm, one_pow, mul_one] at h6
          exact absurd (by rw [← h6, E.c2]) (E.bc_c (j + (m * (i + 1) - i)))
        exact E.bc_c _ h4
  · rintro ⟨i, -, rfl | rfl⟩
    · exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hc) i
    · exact Subgroup.mul_mem _ hc
        (Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hc) i)

lemma hD {δ : Δ} (hδ : δ ∈ Subgroup.closure {b, c}) (g : Δ) : h (g * δ) = h g := by
  induction hδ using Subgroup.closure_induction generalizing g with
  | mem s hs => rcases hs with rfl | hs; exacts [E.hb g, by rw [show s = c from hs]; exact E.hc g]
  | one => rw [mul_one]
  | mul x y _ _ hx hy => rw [← mul_assoc, hy, hx]
  | inv x _ hx => rw [← hx (g * x⁻¹), inv_mul_cancel_right]

/-- At most two neighbours of a point are not higher. -/
lemma near2 (hm : 0 < m) (w : Δ) : ∃ δ₁ δ₂, ∀ δ ∈ Subgroup.closure {b, c}, h (w * δ * a) ≤ h w →
    δ = δ₁ ∨ δ = δ₂ := by
  have key : ∀ g, ∃ i₀, ∀ i < m, h (g * (b * c) ^ i * a) ≤ h g → i = i₀ := by
    intro g
    by_cases h0 : ∃ i₀ < m, h (g * (b * c) ^ i₀ * a) ≤ h g
    · obtain ⟨i₀, h1, h2⟩ := h0
      exact ⟨i₀, fun i hi h3 => E.near g i hi i₀ h1 h3 h2⟩
    · push Not at h0
      exact ⟨0, fun i hi h3 => absurd h3 (not_le.2 (h0 i hi))⟩
  obtain ⟨i₁, h1⟩ := key w
  obtain ⟨i₂, h2⟩ := key (w * c)
  refine ⟨(b * c) ^ i₁, c * (b * c) ^ i₂, fun δ hδ hle => ?_⟩
  obtain ⟨i, hi, rfl | rfl⟩ := (E.dih hm).1 hδ
  · exact Or.inl (by rw [h1 i hi hle])
  · have h3 : h (w * c * (b * c) ^ i * a) ≤ h (w * c) := by
      rw [E.hc, mul_assoc w c]; exact hle
    exact Or.inr (by rw [h2 i hi h3])

/-- At an element `e` of `⟨a, c⟩` the neighbours that are not higher are `ea` and `eca`. -/
lemma nearE (hm : 0 < m) {e δ : Δ} (he : e ∈ Subgroup.closure {a, c})
    (hδ : δ ∈ Subgroup.closure {b, c}) (hle : h (e * δ * a) ≤ h 1) : δ = 1 ∨ δ = c := by
  have ha : a ∈ Subgroup.closure {a, c} := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure {a, c} := Subgroup.subset_closure (by simp)
  have key : ∀ g ∈ Subgroup.closure {a, c}, ∀ i < m, h (g * (b * c) ^ i * a) ≤ h 1 → i = 0 := by
    intro g hg i hi h1
    refine E.near g i hi 0 hm (by rwa [E.hE g hg]) ?_
    rw [pow_zero, mul_one, E.hE _ (Subgroup.mul_mem _ hg ha), E.hE g hg]
  obtain ⟨i, hi, rfl | rfl⟩ := (E.dih hm).1 hδ
  · left; rw [key e he i hi hle, pow_zero]
  · right
    rw [key (e * c) (Subgroup.mul_mem _ he hc) i hi (by rwa [mul_assoc e c]), pow_zero, mul_one]

lemma a_notMem : a ∉ Subgroup.closure {b, c} := fun ha => by
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have := E.aDa c hc (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hc) ha)
  exact E.bc_c 0 (by rw [this]; simp)

lemma fin_D (hm : 0 < m) : (Subgroup.closure {b, c} : Set Δ).Finite := by
  refine ((Set.finite_lt_nat m).image (fun i => (b * c) ^ i) |>.union
    ((Set.finite_lt_nat m).image fun i => c * (b * c) ^ i)).subset fun δ hδ => ?_
  obtain ⟨i, hi, h1 | h1⟩ := (E.dih hm).1 hδ
  · exact Or.inl ⟨i, hi, h1.symm⟩
  · exact Or.inr ⟨i, hi, h1.symm⟩

lemma fin_M (hm : 0 < m) (n : ℕ) : (M a b c n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton 1
  | succ n ih =>
    refine ih.union (((ih.prod (E.fin_D hm)).image fun p => p.1 * p.2 * a).subset ?_)
    rintro g ⟨w, hw, δ, hδ, rfl⟩
    exact ⟨(w, δ), ⟨hw, hδ⟩, rfl⟩

end Geo

/-- The elements that must not become trivial. -/
def Short (a b c : Δ) (N : ℕ) : Set Δ :=
  {g | g ≠ 1 ∧ ∃ w ∈ M a b c N, ∃ w' ∈ M a b c N, ∃ δ ∈ Subgroup.closure {b, c}, g = w⁻¹ * w' * δ}

lemma Geo.fin_Short (E : Geo a b c m l h) (hm : 0 < m) (N : ℕ) : (Short a b c N).Finite := by
  refine ((((E.fin_M hm N).prod (E.fin_M hm N)).prod (E.fin_D hm)).image
    fun p => p.1.1⁻¹ * p.1.2 * p.2).subset ?_
  rintro g ⟨-, w, hw, w', hw', δ, hδ, rfl⟩
  exact ⟨((w, w'), δ), ⟨⟨hw, hw'⟩, hδ⟩, rfl⟩

variable {G : Type u} [Group G] (f : Δ →* G)

/-- No element of `Short` becomes trivial. -/
def NoShortRel (a b c : Δ) (N : ℕ) : Prop := ∀ g ∈ Short a b c N, f g ≠ 1

/-- The image of `⟨b, c⟩`. -/
abbrev DD (b c : Δ) : Subgroup G := Subgroup.closure {f b, f c}

lemma map_D : (Subgroup.closure {b, c}).map f = DD f b c := by
  rw [MonoidHom.map_closure, Set.image_pair]

lemma f_mem {δ : Δ} (hδ : δ ∈ Subgroup.closure {b, c}) : f δ ∈ DD f b c := by
  rw [← map_D]; exact Subgroup.mem_map_of_mem f hδ

variable {f} {N : ℕ}

/-- Two short words with the same point in the quotient have the same point in `Δ`. -/
lemma transfer (hS : NoShortRel f a b c N) {w w' δ δ' : Δ} (hw : w ∈ M a b c N)
    (hw' : w' ∈ M a b c N) (hδ : δ ∈ Subgroup.closure {b, c}) (hδ' : δ' ∈ Subgroup.closure {b, c})
    (h : ((f (w * δ) : G) : G ⧸ DD f b c) = (f (w' * δ') : G)) :
    ∃ ε ∈ Subgroup.closure {b, c}, w' * δ' = w * δ * ε := by
  have h1 := QuotientGroup.eq.1 h
  rw [← map_D, Subgroup.mem_map] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  refine ⟨ε, hε, ?_⟩
  by_contra hne
  refine hS (w⁻¹ * w' * (δ' * ε⁻¹ * δ⁻¹)) ⟨fun h2 => hne ?_, w, hw, w', hw', _,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hδ' (Subgroup.inv_mem _ hε)) (Subgroup.inv_mem _ hδ),
    rfl⟩ ?_
  · have : w' * δ' = w * (w⁻¹ * w' * (δ' * ε⁻¹ * δ⁻¹)) * (δ * ε) := by group
    rw [this, h2, mul_one, mul_assoc]
  · have h3 : f (w⁻¹ * w' * (δ' * ε⁻¹ * δ⁻¹)) = f δ * (f (w * δ))⁻¹ * f (w' * δ') * (f ε)⁻¹ * (f δ)⁻¹ := by
      simp only [map_mul, map_inv]; group
    rw [h3, h1]; group

lemma inj_D (hS : NoShortRel f a b c N) {δ δ' : Δ} (hδ : δ ∈ Subgroup.closure {b, c})
    (hδ' : δ' ∈ Subgroup.closure {b, c}) (h : f δ = f δ') : δ = δ' := by
  by_contra hne
  refine hS (δ⁻¹ * δ') ⟨fun h1 => hne ((inv_mul_eq_one).1 h1), 1, one_mem_M N, 1, one_mem_M N,
    δ⁻¹ * δ', Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) hδ', by group⟩ ?_
  rw [map_mul, map_inv, h, inv_mul_cancel]

namespace Geo
variable (E : Geo a b c m l h) (hS : NoShortRel f a b c N)
include E hS

lemma quot_a (hN : 1 ≤ N) : f a ∉ DD f b c := fun hmem => by
  rw [← map_D, Subgroup.mem_map] at hmem
  obtain ⟨δ, hδ, h1⟩ := hmem
  have ha : a ∈ M a b c N := M_mono hN (by
    have := step_mem_M (a := a) (b := b) (c := c) (n := 0) (w := 1) (δ := 1) rfl (Subgroup.one_mem _)
    simpa using this)
  obtain ⟨ε, hε, h2⟩ := transfer hS (w := a) (w' := 1) (δ := 1) (δ' := δ) ha (one_mem_M N)
    (Subgroup.one_mem _) hδ (by simp [h1])
  apply E.a_notMem
  have : a = δ * ε⁻¹ := by rw [one_mul, mul_one] at h2; rw [h2, mul_inv_cancel_right]
  rw [this]; exact Subgroup.mul_mem _ hδ (Subgroup.inv_mem _ hε)

variable [Fintype G] (hf : Function.Surjective f)
include hf

lemma pts (hN : 1 ≤ N) : HardCase.Pts (f a) (f b) (f c) (DD f b c) where
  a2 := by rw [← map_mul, E.a2, map_one]
  b2 := by rw [← map_mul, E.b2, map_one]
  c2 := by rw [← map_mul, E.c2, map_one]
  braid := by
    have h1 := E.ab3
    have h2 : a * b * a = b * a * b := by
      have h3 : a * b * a * (b * a * b) = 1 := by
        rw [← h1]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      have h4 : (b * a * b) * (b * a * b) = 1 := by
        calc b * a * b * (b * a * b) = b * a * (b * b) * a * b := by simp only [mul_assoc]
          _ = b * (a * a) * b := by rw [E.b2, mul_one]; simp only [mul_assoc]
          _ = 1 := by rw [E.a2, mul_one, E.b2]
      exact mul_right_cancel (h3.trans h4.symm)
    rw [← map_mul, ← map_mul, h2, map_mul, map_mul]
  b_mem := Subgroup.subset_closure (by simp)
  D_eq := rfl
  gen := by
    have h1 : (Subgroup.closure {a, b, c}).map f = Subgroup.closure {f a, f b, f c} := by
      rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair]
    rw [← h1, E.gen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hf]
  a_notMem := E.quot_a hS hN

omit [Fintype G] in
/-- An element over a point of a short word. -/
lemma overP {w : Δ} {x₀ x : G} (hx : (x : G ⧸ DD f b c) = (x₀ * f w : G)) :
    ∃ δ ∈ Subgroup.closure {b, c}, x = x₀ * f (w * δ) := by
  have h1 := QuotientGroup.eq.1 hx.symm
  rw [← map_D, Subgroup.mem_map] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  exact ⟨δ, hδ, by rw [map_mul, h1]; group⟩

omit E hS [Fintype G] hf in
/-- The points reached from `p₀` inside `B` in at most `j` steps. -/
noncomputable def _root_.NoShort.reach {D : Subgroup G} (A : G) (B : Finset (G ⧸ D)) (p₀ : G ⧸ D) :
    ℕ → Finset (G ⧸ D)
  | 0 => {p₀}
  | j + 1 => reach A B p₀ j ∪
      B.filter fun p => ∃ x : G, (x : G ⧸ D) ∈ reach A B p₀ j ∧ p = ((x * A : G) : G ⧸ D)

/-- **The local count.** Every nonempty set `B` of fewer than `N` points has a point with at most
two edges into `B`. -/
lemma exists_low (hm : 0 < m) (B : Finset (G ⧸ DD f b c)) (hB : B.Nonempty) (hN : B.card + 1 ≤ N) :
    ∃ p ∈ B, (univ.filter fun x : G => (x : G ⧸ DD f b c) = p ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ B).card ≤ 2 := by
  obtain ⟨p₀, hp₀⟩ := hB
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective p₀
  -- the points reached inside `B` in at most `j` steps
  let P : ℕ → Finset (G ⧸ DD f b c) := reach (f a) B (x₀ : G)
  have P0 : P 0 = {((x₀ : G) : G ⧸ DD f b c)} := rfl
  have Ps : ∀ j, P (j + 1) = P j ∪ B.filter fun p : G ⧸ DD f b c =>
      ∃ x : G, (x : G ⧸ DD f b c) ∈ P j ∧ p = ((x * f a : G) : G ⧸ DD f b c) := fun _ => rfl
  have PB : ∀ j, P j ⊆ B := by
    intro j
    induction j with
    | zero => rw [P0]; exact singleton_subset_iff.2 hp₀
    | succ j ih => rw [Ps]; exact union_subset ih (filter_subset _ _)
  have PM : ∀ j, ∀ p ∈ P j, ∃ w ∈ M a b c j, p = ((x₀ * f w : G) : G ⧸ DD f b c) := by
    intro j
    induction j with
    | zero => intro p hp; rw [P0, mem_singleton] at hp; exact ⟨1, rfl, by rw [hp, map_one, mul_one]⟩
    | succ j ih =>
      intro p hp
      rw [Ps, mem_union] at hp
      rcases hp with hp | hp
      · obtain ⟨w, hw, h1⟩ := ih p hp
        exact ⟨w, M_mono (Nat.le_succ j) hw, h1⟩
      · obtain ⟨-, x, hx, rfl⟩ := mem_filter.1 hp
        obtain ⟨w, hw, h1⟩ := ih _ hx
        obtain ⟨δ, hδ, rfl⟩ := overP E hS hf h1
        exact ⟨w * δ * a, step_mem_M hw hδ, by rw [map_mul f (w * δ), mul_assoc]⟩
  -- they stop growing
  obtain ⟨j, hj, hstop⟩ : ∃ j ≤ B.card, P (j + 1) = P j := by
    by_contra hcon
    push Not at hcon
    have key : ∀ j ≤ B.card + 1, j + 1 ≤ (P j).card := by
      intro j
      induction j with
      | zero => intro _; rw [P0, card_singleton]
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 : P j ⊂ P (j + 1) := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨by rw [Ps]; exact subset_union_left, fun h => ?_⟩
          exact hcon j (by omega) h.symm
        have := card_lt_card h2
        omega
    have := key _ le_rfl
    have := card_le_card (PB (B.card + 1))
    omega
  -- a highest one among them
  have hfin : {w | w ∈ M a b c j ∧ ((x₀ * f w : G) : G ⧸ DD f b c) ∈ P j}.Finite :=
    (E.fin_M hm j).subset fun w hw => hw.1
  have hne : {w | w ∈ M a b c j ∧ ((x₀ * f w : G) : G ⧸ DD f b c) ∈ P j}.Nonempty := by
    refine ⟨1, one_mem_M j, ?_⟩
    rw [map_one, mul_one]
    clear hstop hj hfin
    induction j with
    | zero => rw [P0]; exact mem_singleton_self _
    | succ j ih => rw [Ps]; exact mem_union_left _ ih
  obtain ⟨w, ⟨hw, hwP⟩, hmax⟩ := Set.exists_max_image _ h hfin hne
  refine ⟨_, PB j hwP, ?_⟩
  obtain ⟨δ₁, δ₂, h12⟩ := E.near2 hm w
  refine (card_le_card (t := {x₀ * f (w * δ₁), x₀ * f (w * δ₂)}) fun x hx => ?_).trans card_le_two
  obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
  obtain ⟨δ, hδ, rfl⟩ := overP E hS hf hx1
  have h3 : ((x₀ * f (w * δ) * f a : G) : G ⧸ DD f b c) ∈ P (j + 1) := by
    rw [Ps]
    exact mem_union_right _ (mem_filter.2 ⟨hx2, _, by rw [hx1]; exact hwP, rfl⟩)
  rw [hstop] at h3
  obtain ⟨w', hw', h4⟩ := PM j _ h3
  have hjN : j + 1 ≤ N := by omega
  have h5 : ((f (w * δ * a * 1) : G) : G ⧸ DD f b c) = (f (w' * 1) : G) := by
    rw [mul_one, mul_one]
    have := QuotientGroup.eq.1 h4
    rw [QuotientGroup.eq]
    convert this using 1
    rw [map_mul f (w * δ)]; group
  obtain ⟨ε, hε, h6⟩ := transfer hS (M_mono hjN (step_mem_M hw hδ))
    (M_mono (by omega : j ≤ N) hw') (Subgroup.one_mem _) (Subgroup.one_mem _) h5
  rw [mul_one, mul_one] at h6
  have h7 : h (w * δ * a) ≤ h w := by
    rw [← E.hD hε, ← h6]
    exact hmax w' ⟨hw', by rw [← h4]; exact h3⟩
  rcases h12 δ hδ h7 with rfl | rfl <;> simp

/-- Removing the right point removes at most four directed inner edges. -/
lemma edges_step (hm : 0 < m) (B : Finset (G ⧸ DD f b c)) (hB : B.Nonempty) (hN : B.card + 1 ≤ N) :
    ∃ p ∈ B, (univ.filter fun x : G => (x : G ⧸ DD f b c) ∈ B ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ B).card ≤ (univ.filter fun x : G =>
        (x : G ⧸ DD f b c) ∈ B.erase p ∧ ((x * f a : G) : G ⧸ DD f b c) ∈ B.erase p).card + 4 := by
    obtain ⟨p, hp, h1⟩ := E.exists_low hS hf hm B hB hN
    refine ⟨p, hp, ?_⟩
    have ha2 : f a * f a = 1 := by rw [← map_mul, E.a2, map_one]
    have h3 : (univ.filter fun x : G => ((x * f a : G) : G ⧸ DD f b c) = p ∧
        (x : G ⧸ DD f b c) ∈ B).card ≤ 2 := by
      refine le_trans (le_of_eq ?_) h1
      refine card_bij (fun x _ => x * f a) (fun x hx => ?_) (fun _ _ _ _ h => mul_right_cancel h)
        (fun x hx => ⟨x * f a, ?_, by rw [mul_assoc, ha2, mul_one]⟩)
      · obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, h3, by rwa [mul_assoc, ha2, mul_one]⟩
      · obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_univ _, by rwa [mul_assoc, ha2, mul_one], h4⟩
    have h4 : (univ.filter fun x : G => (x : G ⧸ DD f b c) ∈ B ∧
        ((x * f a : G) : G ⧸ DD f b c) ∈ B) ⊆
        (univ.filter fun x : G => (x : G ⧸ DD f b c) ∈ B.erase p ∧
          ((x * f a : G) : G ⧸ DD f b c) ∈ B.erase p) ∪
        ((univ.filter fun x : G => (x : G ⧸ DD f b c) = p ∧ ((x * f a : G) : G ⧸ DD f b c) ∈ B) ∪
          univ.filter fun x : G => ((x * f a : G) : G ⧸ DD f b c) = p ∧ (x : G ⧸ DD f b c) ∈ B) := by
      intro x hx
      obtain ⟨-, h4, h5⟩ := mem_filter.1 hx
      by_cases h6 : (x : G ⧸ DD f b c) = p
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h6, h5⟩))
      by_cases h7 : ((x * f a : G) : G ⧸ DD f b c) = p
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h7, h4⟩))
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨h6, h4⟩, mem_erase.2 ⟨h7, h5⟩⟩)
    have h5 := (card_le_card h4).trans (card_union_le _ _)
    have h6 := card_union_le (univ.filter fun x : G => (x : G ⧸ DD f b c) = p ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ B)
      (univ.filter fun x : G => ((x * f a : G) : G ⧸ DD f b c) = p ∧ (x : G ⧸ DD f b c) ∈ B)
    omega

/-- A set of fewer than `N` points contains at most `4` directed edges per point. -/
lemma edges_le (hm : 0 < m) (B : Finset (G ⧸ DD f b c)) (hN : B.card + 1 ≤ N) :
    (univ.filter fun x : G => (x : G ⧸ DD f b c) ∈ B ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ B).card ≤ 4 * B.card := by
  induction hn : B.card generalizing B with
  | zero => rw [card_eq_zero] at hn; subst hn; simp
  | succ n ih =>
    obtain ⟨p, hp, h1⟩ := E.edges_step hS hf hm B (card_pos.1 (by omega)) hN
    have hcard : (B.erase p).card = n := by rw [card_erase_of_mem hp, hn]; rfl
    have h2 := ih (B.erase p) (by omega) hcard
    omega

/-- The same, a little sharper. -/
lemma edges_le' (hm : 0 < m) (hN1 : 1 ≤ N) (B : Finset (G ⧸ DD f b c)) (hB : B.Nonempty) (hN : B.card + 1 ≤ N) :
    (univ.filter fun x : G => (x : G ⧸ DD f b c) ∈ B ∧
      ((x * f a : G) : G ⧸ DD f b c) ∈ B).card + 4 ≤ 4 * B.card := by
  obtain ⟨n, hn⟩ : ∃ n, B.card = n + 1 := ⟨B.card - 1, by have := card_pos.2 hB; omega⟩
  induction n generalizing B with
  | zero =>
    obtain ⟨p, rfl⟩ := card_eq_one.1 hn
    rw [filter_eq_empty_iff.2]
    · simp
    · rintro x - ⟨h1, h2⟩
      rw [mem_singleton] at h1 h2
      have := QuotientGroup.eq.1 (h1.trans h2.symm)
      rw [inv_mul_cancel_left] at this
      exact E.quot_a hS hN1 this
  | succ n ih =>
    obtain ⟨p, hp, h1⟩ := E.edges_step hS hf hm B hB hN
    have hcard : (B.erase p).card = n + 1 := by rw [card_erase_of_mem hp, hn]; rfl
    have h2 := ih (B.erase p) (card_pos.1 (by omega)) (by omega) hcard
    omega

end Geo

/-! ### Triples and edges -/

section Six
variable [Fintype G] {A B C : G} {D : Subgroup G} (H : HardCase.Pts A B C D)
include H

/-- Flags of triples that contain `p` and another point with a property `Q`: at most six for each
edge from `p` to such a point. -/
lemma six (p : G ⧸ D) (Q : G ⧸ D → Prop) (hp : ¬ Q p) :
    (univ.filter fun g => p ∈ HardCase.tri A B D g ∧ ∃ q ∈ HardCase.tri A B D g, Q q).card ≤
      6 * (univ.filter fun x : G => (x : G ⧸ D) = p ∧ Q ((x * A : G) : G ⧸ D)).card := by
  let s : Finset G := {1, A, B, B * A, A * B, A * B * A}
  have hs : s.card ≤ 6 := card_le_six
  have h1 : (univ.filter fun g => p ∈ HardCase.tri A B D g ∧ ∃ q ∈ HardCase.tri A B D g, Q q) ⊆
      s.biUnion fun y => univ.filter fun g : G => ((g * y : G) : G ⧸ D) = p ∧
        Q ((g * y * A : G) : G ⧸ D) := by
    intro g hg
    obtain ⟨-, h2, q, h3, h4⟩ := mem_filter.1 hg
    have hne : p ≠ q := fun h => hp (h ▸ h4)
    have e1 : ∀ g : G, ((g * B : G) : G ⧸ D) = g := H.pb
    have e2 : ∀ g : G, ((g * A * B * A : G) : G ⧸ D) = (g * B * A : G) := H.paba
    have e3 : ∀ g : G, g * A * A = g := H.aa
    rw [mem_biUnion]
    simp only [HardCase.tri, mem_insert, mem_singleton] at h2 h3
    have mk : ∀ y ∈ s, ((g * y : G) : G ⧸ D) = p → ((g * y * A : G) : G ⧸ D) = q →
        ∃ y ∈ s, g ∈ univ.filter fun g : G => ((g * y : G) : G ⧸ D) = p ∧
          Q ((g * y * A : G) : G ⧸ D) := fun y hy h5 h6 =>
      ⟨y, hy, mem_filter.2 ⟨mem_univ _, h5, by rw [h6]; exact h4⟩⟩
    rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact mk 1 (by simp [s]) (by rw [mul_one]) (by rw [mul_one])
    · exact mk B (by simp [s]) (e1 g) rfl
    · exact mk A (by simp [s]) rfl (by rw [e3])
    · exact absurd rfl hne
    · exact mk (A * B) (by simp [s]) (by rw [← mul_assoc, e1]) (by rw [← mul_assoc, e2])
    · exact mk (B * A) (by simp [s]) (by rw [← mul_assoc]) (by rw [← mul_assoc, e3, e1])
    · refine mk (A * B * A) (by simp [s]) (by rw [← mul_assoc, ← mul_assoc, e2]) ?_
      rw [← mul_assoc, ← mul_assoc, e3, e1]
    · exact absurd rfl hne
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  have h2 : ∀ y ∈ s, (univ.filter fun g : G => ((g * y : G) : G ⧸ D) = p ∧
      Q ((g * y * A : G) : G ⧸ D)).card =
      (univ.filter fun x : G => (x : G ⧸ D) = p ∧ Q ((x * A : G) : G ⧸ D)).card := fun y _ =>
    card_bij (fun g _ => g * y) (fun g hg => by simpa using hg) (fun _ _ _ _ h => mul_right_cancel h)
      (fun x hx => ⟨x * y⁻¹, by simpa using hx, by simp⟩)
  rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

/-- Pairs of points on a triple from the number of inner edges. -/
lemma cod_edges (S : Finset (G ⧸ D)) : ∑ p ∈ S, ∑ q ∈ S.erase p, HardCase.Pts.cod A B D p q ≤
      6 * (univ.filter fun x : G => (x : G ⧸ D) ∈ S ∧ ((x * A : G) : G ⧸ D) ∈ S).card := by
    have h3 : ∀ p ∈ S, ∀ q ∈ S.erase p, HardCase.Pts.cod A B D p q ≤
        6 * (univ.filter fun x : G => (x : G ⧸ D) = p ∧ ((x * A : G) : G ⧸ D) = q).card := by
      intro p _ q hq
      have h6 := six H p (fun r => r = q) (ne_of_mem_erase hq).symm
      have h7 : HardCase.Pts.cod A B D p q ≤ (univ.filter fun g =>
          p ∈ HardCase.tri A B D g ∧ ∃ r ∈ HardCase.tri A B D g, r = q).card := by
        refine card_le_card fun g hg => ?_
        obtain ⟨-, h4, h5⟩ := mem_filter.1 hg
        exact mem_filter.2 ⟨mem_univ _, h4, q, h5, rfl⟩
      refine h7.trans ?_
      convert h6
    refine (sum_le_sum fun p hp => sum_le_sum fun q hq => h3 p hp q hq).trans ?_
    simp only [← mul_sum]
    refine Nat.mul_le_mul_left 6 ?_
    simp only [card_filter]
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : (x : G ⧸ D) ∈ S ∧ ((x * A : G) : G ⧸ D) ∈ S
    · rw [if_pos hx]
      calc ∑ p ∈ S, ∑ q ∈ S.erase p, (if (x : G ⧸ D) = p ∧ ((x * A : G) : G ⧸ D) = q then 1 else 0)
          ≤ ∑ p ∈ S, ∑ q ∈ S, (if (x : G ⧸ D) = p ∧ ((x * A : G) : G ⧸ D) = q then 1 else 0) :=
            sum_le_sum fun p _ => sum_le_sum_of_subset (erase_subset _ _)
        _ ≤ 1 := by simp [ite_and, hx.1, hx.2]
    · rw [if_neg hx, Nat.le_zero]
      refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => if_neg ?_
      rintro ⟨rfl, rfl⟩
      exact hx ⟨hp, mem_of_mem_erase hq⟩

/-- The cut of a set from the number of its inner edges. -/
lemma cr_edges (S : Finset (G ⧸ D)) : S.card * (3 * Nat.card D) ≤ HardCase.Pts.cr A B D S +
    3 * (univ.filter fun x : G => (x : G ⧸ D) ∈ S ∧ ((x * A : G) : G ⧸ D) ∈ S).card := by
  have h1 := H.cr_pairs S
  have h2 := cod_edges H S
  omega

end Six

namespace Geo
variable (E : Geo a b c m l h) (hS : NoShortRel f a b c N) [Fintype G] (hf : Function.Surjective f)
include E hS hf

/-- The cut of a small set of points. -/
lemma small_cut (hm : 0 < m) (hN1 : 1 ≤ N) (S : Finset (G ⧸ DD f b c)) (hN : S.card + 1 ≤ N) :
    S.card * (3 * Nat.card (DD f b c)) ≤ HardCase.Pts.cr (f a) (f b) (DD f b c) S + 12 * S.card := by
  have h1 := cr_edges (E.pts hS hf hN1) S
  have h2 := E.edges_le hS hf hm S hN
  omega

/-- The cut of a set with at least `k` points inside and outside. -/
lemma large_cut (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) (hN : 2 * k ≤ N) (S : Finset (G ⧸ DD f b c))
    (h1 : k ≤ S.card) (h2 : k ≤ Sᶜ.card) : k * (3 * Nat.card (DD f b c) - 12) ≤
      HardCase.Pts.cr (f a) (f b) (DD f b c) S := by
  refine (E.pts hS hf (by omega)).cut_general hk (Nat.mul_le_mul_left k (Nat.sub_le _ _))
    (fun S h1 _ h3 => ?_) S h1 h2
  have h4 := E.small_cut hS hf hm (by omega) S (by omega)
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [Nat.mul_sub]
  omega

/-- `|⟨b, c⟩| ≥ 2m` and all points `xaD`, `x ∈ D`, are different. -/
lemma degree (hm : 0 < m) (hN : 1 ≤ N) : 2 * m ≤ Nat.card (DD f b c) ∧
    (HardCase.nbrs (f a) (DD f b c)).ncard = Nat.card (DD f b c) := by
  have hbc : b * c ∈ Subgroup.closure {b, c} :=
    Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  constructor
  · let e : Fin m × Bool → DD f b c := fun p =>
      if p.2 then ⟨f ((b * c) ^ p.1.1), f_mem f (Subgroup.pow_mem _ hbc _)⟩
      else ⟨f ((b * c) ^ p.1.1 * c), f_mem f (Subgroup.mul_mem _ (Subgroup.pow_mem _ hbc _) hc)⟩
    have hrot : ∀ i j : Fin m, (b * c) ^ i.1 = (b * c) ^ j.1 → i = j := by
      have key : ∀ i j : ℕ, i ≤ j → j < m → (b * c) ^ i = (b * c) ^ j → i = j := by
        intro i j hij hj h1
        have h2 : (b * c) ^ (j - i) = 1 := by
          have h3 : (b * c) ^ i * (b * c) ^ (j - i) = (b * c) ^ i := by
            rw [← pow_add, Nat.add_sub_cancel' hij, h1]
          exact mul_eq_left.1 h3
        have := Nat.eq_zero_of_dvd_of_lt (E.bc_ord _ h2) (by omega)
        omega
      intro i j h1
      rcases le_total i.1 j.1 with h2 | h2
      · exact Fin.ext (key _ _ h2 j.2 h1)
      · exact (Fin.ext (key _ _ h2 i.2 h1.symm)).symm
    have hmix : ∀ i j : ℕ, i < m → (b * c) ^ i ≠ (b * c) ^ j * c := by
      intro i j hi h1
      refine E.bc_c (m - i + j) ?_
      rw [pow_add, mul_assoc, ← h1, ← pow_add, Nat.sub_add_cancel hi.le, E.bcm]
    have he : Function.Injective e := by
      rintro ⟨i, s⟩ ⟨j, t⟩ h1
      have mem1 : ∀ i, (b * c) ^ i ∈ Subgroup.closure {b, c} := fun i => Subgroup.pow_mem _ hbc i
      have mem2 : ∀ i, (b * c) ^ i * c ∈ Subgroup.closure {b, c} := fun i =>
        Subgroup.mul_mem _ (mem1 i) hc
      cases s <;> cases t <;> simp only [e, if_true, Bool.false_eq_true, if_false, Subtype.mk.injEq] at h1
      · rw [hrot i j (mul_right_cancel (inj_D hS (mem2 _) (mem2 _) h1))]
      · exact absurd (inj_D hS (mem1 _) (mem2 _) h1.symm) (hmix _ _ j.2)
      · exact absurd (inj_D hS (mem1 _) (mem2 _) h1) (hmix _ _ i.2)
      · rw [hrot i j (inj_D hS (mem1 _) (mem1 _) h1)]
    have := Nat.card_le_card_of_injective e he
    simpa [Nat.card_eq_fintype_card, mul_comm] using this
  · have h1 : HardCase.nbrs (f a) (DD f b c) =
        (fun x : G => ((x * f a : G) : G ⧸ DD f b c)) '' (DD f b c : Set G) := by
      ext p; simp only [HardCase.nbrs, Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h1, h2.symm⟩, fun ⟨x, h1, h2⟩ => ⟨x, h1, h2.symm⟩⟩
    rw [h1, Set.InjOn.ncard_image, ← Nat.card_coe_set_eq]; · rfl
    intro x hx y hy hxy
    rw [SetLike.mem_coe, ← map_D, Subgroup.mem_map] at hx hy
    obtain ⟨δ, hδ, rfl⟩ := hx
    obtain ⟨δ', hδ', rfl⟩ := hy
    have hM : ∀ δ ∈ Subgroup.closure {b, c}, δ * a ∈ M a b c N := fun δ hδ => M_mono hN (by
      have := step_mem_M (a := a) (n := 0) (w := 1) rfl hδ
      rwa [one_mul] at this)
    obtain ⟨ε, hε, h2⟩ := transfer hS (hM δ hδ) (hM δ' hδ') (Subgroup.one_mem _)
      (Subgroup.one_mem _) (by simpa using hxy)
    have h3 := E.aDa (δ⁻¹ * δ') (Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) hδ') (by
      have : a * (δ⁻¹ * δ') * a = ε := by
        rw [mul_one, mul_one] at h2
        have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left E.a2
        calc a * (δ⁻¹ * δ') * a = a * δ⁻¹ * (δ' * a) := by simp only [mul_assoc]
          _ = a * a * ε := by rw [h2]; group
          _ = ε := by rw [E.a2, one_mul]
      rw [this]; exact hε)
    rw [inv_mul_eq_one.1 h3]

end Geo

end NoShort
