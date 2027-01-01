import SquareNormal.PowerOfTwo
import SquareNormal.Genus

/-! Switching two more `ab`-cycles. If the 2-factor is one cycle modulo the powers of `t`, the Cayley graph is
bipartite, and the map behind the group leaves room, two more `ab`-cycles can be switched such that it is one
cycle modulo the powers of `t` again. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- The 2-factor is one cycle modulo the powers of `t`. -/
def OneMod (a b c : G) (I : Finset ℕ) (g : ℕ → G) : Prop :=
  ∀ f : G → ZMod 2, Good a b c I g f → (∀ u, f (u * (a * b * a * b)) = f u) → ∀ u v, f u = f v

lemma tog_insert {a b : G} {I : Finset ℕ} {g : ℕ → G} {i : ℕ} (hi : i ∉ I) (e u : G) :
    Tog a b (insert i I) (Function.update g i e) u ↔
      Tog a b I g u ∨ (e⁻¹ * u ∈ E a b ∨ (e * a)⁻¹ * u ∈ E a b) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases mem_insert.1 hj with rfl | hj
    · rw [Function.update_self] at h; exact Or.inr h
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] at h; exact Or.inl ⟨j, hj, h⟩
  · rintro (⟨j, hj, h⟩ | h)
    · refine ⟨j, mem_insert_of_mem hj, ?_⟩
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact h
    · refine ⟨i, mem_insert_self _ _, ?_⟩
      rw [Function.update_self]; exact h

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma simple_insert {I : Finset ℕ} {g : ℕ → G} {i : ℕ} (S : Simple a b I g) (hi : i ∉ I) {e : G}
    (he : ¬ Tog a b I g e) : Simple a b (insert i I) (Function.update g i e) := by
  have inv : ∀ {x y : G}, x⁻¹ * y ∈ E a b → y⁻¹ * x ∈ E a b := fun {x y} h => by
    have := Subgroup.inv_mem _ h
    rwa [mul_inv_rev, inv_inv] at this
  have ne : ∀ j ∈ I, j ≠ i := fun j hj => ne_of_mem_of_not_mem hj hi
  intro j hj k hk h
  rcases mem_insert.1 hj with hj' | hj' <;> rcases mem_insert.1 hk with hk' | hk'
  · rw [hj', hk']
  · rw [hj', Function.update_self, Function.update_of_ne (ne k hk')] at h
    refine absurd ⟨k, hk', ?_⟩ he
    rcases h with h | h
    · exact Or.inl (inv h)
    · have h2 := (H.E_a _ _).2 h
      rw [H.raa] at h2
      exact Or.inr (inv h2)
  · rw [hk', Function.update_self, Function.update_of_ne (ne j hj')] at h
    exact absurd ⟨j, hj', h⟩ he
  · rw [Function.update_of_ne (ne j hj'), Function.update_of_ne (ne k hk')] at h
    exact S j hj' k hk' h

lemma closure_ab {x : G} : x ∈ Subgroup.closure ({a, b} : Set G) ↔ x ∈ E a b ∨ a⁻¹ * x ∈ E a b := by
  have h1 : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have h2 : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hE : ∀ y ∈ E a b, y ∈ Subgroup.closure ({a, b} : Set G) := by
    intro y hy
    refine (Subgroup.closure_le _).2 ?_ hy
    rintro z (rfl | rfl)
    exacts [h2, Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1]
  constructor
  · intro h
    rw [H.ai]
    induction h using Subgroup.closure_induction_right with
    | one => exact Or.inl (Subgroup.one_mem _)
    | mul_right y _ s hs ih =>
      rcases hs with rfl | rfl
      · rcases ih with h | h
        · exact Or.inr (by rw [← mul_assoc]; exact H.E_conj h)
        · left
          have := H.E_conj h
          rwa [← mul_assoc, H.aa, one_mul] at this
      · rcases ih with h | h
        · exact Or.inl (Subgroup.mul_mem _ h H.bE)
        · exact Or.inr (by rw [← mul_assoc]; exact Subgroup.mul_mem _ h H.bE)
    | mul_inv_cancel y _ s hs ih =>
      rcases hs with rfl | rfl
      · rw [H.ai]
        rcases ih with h | h
        · exact Or.inr (by rw [← mul_assoc]; exact H.E_conj h)
        · left
          have := H.E_conj h
          rwa [← mul_assoc, H.aa, one_mul] at this
      · rw [H.bi]
        rcases ih with h | h
        · exact Or.inl (Subgroup.mul_mem _ h H.bE)
        · exact Or.inr (by rw [← mul_assoc]; exact Subgroup.mul_mem _ h H.bE)
  · rintro (h | h)
    · exact hE x h
    · have := Subgroup.mul_mem _ h1 (hE _ h)
      rwa [mul_inv_cancel_left] at this

/-- Two more switched cycles. -/
theorem more [Fintype G] {σ : G →* ℤˣ} (σa : σ a = -1) (σb : σ b = -1) (σc : σ c = -1) {I : Finset ℕ}
    {g : ℕ → G} (S : Simple a b I g) (h1 : OneMod a b c I g)
    (hc : (Subgroup.closure ({a, c, a * b * a * b} : Set G)).index + I.card <
      (Subgroup.closure ({a, b} : Set G)).index + 1) :
    ∃ (I' : Finset ℕ) (g' : ℕ → G), Simple a b I' g' ∧ OneMod a b c I' g' ∧ I'.card = I.card + 2 := by
  have hN : (Subgroup.zpowers t).Normal := ⟨fun z hz y => H.z_conj hz y⟩
  let Q := G ⧸ Subgroup.zpowers t
  let π : G →* Q := QuotientGroup.mk' (Subgroup.zpowers t)
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  have πz : ∀ z ∈ Subgroup.zpowers t, π z = 1 := fun z hz => (QuotientGroup.eq_one_iff z).2 hz
  have πeq : ∀ {u v : G}, π u = π v → u⁻¹ * v ∈ Subgroup.zpowers t := fun h => QuotientGroup.eq.1 h
  have σt : σ t = 1 := by simp only [map_mul, σa, σb]; decide
  have σz : ∀ z ∈ Subgroup.zpowers t, σ z = 1 := by
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [map_zpow, σt, one_zpow]
  have M : Genus.Map (π a) (π b) (π c) (QuotientGroup.lift (Subgroup.zpowers t) σ σz) := by
    refine ⟨by rw [← map_mul, H.aa, map_one], by rw [← map_mul, H.bb, map_one],
      by rw [← map_mul, H.cc, map_one], ?_, σa, σb, σc, ?_⟩
    · have h2 : π (a * b * a * b) = 1 := πz _ (Subgroup.mem_zpowers _)
      rw [← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul, mul_inv_rev, H.ai, H.bi,
        ← mul_assoc]
      exact h2
    · intro h
      have h2 := H.zE (πeq h.symm)
      rw [H.bi] at h2
      have := Subgroup.mul_mem _ H.bE h2
      rw [← mul_assoc, H.bb, one_mul] at this
      exact H.aE this
  let S' : Set Q := {q | ∃ u, π u = q ∧ Tog a b I g u}
  have mem : ∀ u, π u ∈ S' ↔ Tog a b I g u := by
    intro u
    constructor
    · rintro ⟨u', h, hT⟩
      have := (H.tog_E (H.zE (πeq h)) u').2 hT
      rwa [mul_inv_cancel_left] at this
    · intro h; exact ⟨u, rfl, h⟩
  have hS : Genus.Closed (π a) (π b) S' := by
    intro y
    obtain ⟨u, rfl⟩ := sur y
    rw [← map_mul, ← map_mul, mem, mem, mem]
    exact ⟨H.tog_a u, H.tog_E H.bE u⟩
  have hone : Genus.One (π a) (π b) (π c) S' := by
    intro u hu x y
    obtain ⟨v, rfl⟩ := sur x
    obtain ⟨w, rfl⟩ := sur y
    have h2 := h1 (fun z => if u (π z) = u (π v) then 1 else 0)
      ⟨fun z => by simp only [map_mul, hu.c], fun z hz => by
        simp only [map_mul, hu.a _ ((mem z).2 hz) (Set.notMem_empty _)], fun z hz => by
        simp only [map_mul, hu.b _ (fun h => hz ((mem z).1 h)) (Set.notMem_empty _)]⟩
      (fun z => by rw [map_mul π z, πz _ (Subgroup.mem_zpowers t), mul_one]) v w
    by_contra h3
    simp only [ite_true] at h2
    rw [ite_eq_right (Ne.symm h3)] at h2
    exact absurd h2 (by decide)
  have tab : t ∈ Subgroup.closure ({a, b} : Set G) := by
    have h1 : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    have h2 : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1) h2
  have ker : π.ker = Subgroup.zpowers t := QuotientGroup.ker_mk' _
  have m1 : (Subgroup.closure ({a, b} : Set G)).map π = Subgroup.closure ({π a, π b} : Set Q) := by
    rw [MonoidHom.map_closure, Set.image_pair]
  have m2 : (Subgroup.closure ({a, c, a * b * a * b} : Set G)).map π = Subgroup.closure ({π a, π c} : Set Q) := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, πz _ (Subgroup.mem_zpowers t)]; exact Subgroup.one_mem _
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))
      · exact Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))
  have c1 : (Subgroup.closure ({π a, π b} : Set Q)).comap π = Subgroup.closure ({a, b} : Set G) := by
    rw [← m1, Subgroup.comap_map_eq_self]
    rw [ker, Subgroup.zpowers_le]; exact tab
  have c2 : (Subgroup.closure ({π a, π c} : Set Q)).comap π = Subgroup.closure ({a, c, a * b * a * b} : Set G) := by
    rw [← m2, Subgroup.comap_map_eq_self]
    rw [ker, Subgroup.zpowers_le]; exact Subgroup.subset_closure (by simp)
  have i1 : Nat.card (Q ⧸ Subgroup.closure ({π a, π b} : Set Q)) = (Subgroup.closure ({a, b} : Set G)).index := by
    rw [← c1, Subgroup.index_comap_of_surjective _ sur]; rfl
  have i2 : Nat.card (Q ⧸ Subgroup.closure ({π a, π c} : Set Q)) =
      (Subgroup.closure ({a, c, a * b * a * b} : Set G)).index := by
    rw [← c2, Subgroup.index_comap_of_surjective _ sur]; rfl
  have mab : ∀ e u : G, (π e)⁻¹ * π u ∈ Subgroup.closure ({π a, π b} : Set Q) ↔
      (e⁻¹ * u ∈ E a b ∨ (e * a)⁻¹ * u ∈ E a b) := by
    intro e u
    rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, c1, H.closure_ab, mul_inv_rev, mul_assoc]
  have i3 : Nat.card {x : Q ⧸ Subgroup.closure ({π a, π b} : Set Q) // x.out ∈ S'} ≤ I.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card ?_).trans (card_image_le (s := I) (f := fun i =>
      ((π (g i) : Q) : Q ⧸ Subgroup.closure ({π a, π b} : Set Q))))
    intro x hx
    obtain ⟨u, hu, i, hi, h⟩ := (mem_filter.1 hx).2
    refine mem_image.2 ⟨i, hi, ?_⟩
    rw [← QuotientGroup.out_eq' x, ← hu]
    exact QuotientGroup.eq.2 ((mab _ _).2 h)
  obtain ⟨e, f, he, hf, hfe, h2⟩ := M.exists_pair hS hone (by rw [i1, i2]; omega)
  obtain ⟨e, rfl⟩ := sur e
  obtain ⟨f, rfl⟩ := sur f
  rw [mem] at he hf
  rw [M.mem_cyc, mab] at hfe
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (insert i I)
  have S1 := H.simple_insert S hi he
  have hf' : ¬ Tog a b (insert i I) (Function.update g i e) f := by
    rw [tog_insert hi]; rintro (h | h); exacts [hf h, hfe h]
  refine ⟨insert j (insert i I), Function.update (Function.update g i e) j f, H.simple_insert S1 hj hf', ?_,
    by rw [card_insert_of_notMem hj, card_insert_of_notMem hi]⟩
  have mem2 : ∀ u, π u ∈ S' ∪ Genus.cyc (π a) (π b) (π e) ∪ Genus.cyc (π a) (π b) (π f) ↔
      Tog a b (insert j (insert i I)) (Function.update (Function.update g i e) j f) u := by
    intro u
    rw [tog_insert hj, tog_insert hi, ← mem, ← mab, ← mab, ← M.mem_cyc, ← M.mem_cyc]; rfl
  intro φ hφ ft
  have fz : ∀ y ∈ Subgroup.zpowers t, ∀ u, φ (u * y) = φ u := by
    intro y hy
    rw [Subgroup.zpowers_eq_closure] at hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact ft
    | one => intro u; rw [mul_one]
    | mul x y _ _ h1 h2 => intro u; rw [← mul_assoc, h2, h1]
    | inv x _ h1 => intro u; rw [← h1, inv_mul_cancel_right]
  have hw : ∀ v, φ (π v).out = φ v := by
    intro v
    have h3 : π v = π (π v).out := (QuotientGroup.out_eq' (π v)).symm
    have := fz _ (πeq h3) v
    rwa [mul_inv_cancel_left] at this
  have h3 := h2 (fun q => ((φ q.out).val : ℚ)) ⟨fun y => ?_, fun y hy _ => ?_, fun y hy _ => ?_⟩
  · intro u v
    have := h3 (π u) (π v)
    simp only [hw] at this
    exact ZMod.val_injective 2 (by exact_mod_cast this)
  · obtain ⟨u, rfl⟩ := sur y
    rw [← map_mul, hw, hw, hφ.kc]
  · obtain ⟨u, rfl⟩ := sur y
    rw [← map_mul, hw, hw, hφ.ka u ((mem2 u).1 hy)]
  · obtain ⟨u, rfl⟩ := sur y
    rw [← map_mul, hw, hw, hφ.kb u (fun h => hy ((mem2 u).2 h))]

/-- From a spanning tree on, `2 * j` more cycles can be switched, up to twice the genus. -/
theorem exists_many [Fintype G] {σ : G →* ℤˣ} (σa : σ a = -1) (σb : σ b = -1) (σc : σ c = -1) (j : ℕ)
    (hj : (Subgroup.closure ({a, c, a * b * a * b} : Set G)).index + Fintype.card (Line a b c) + 2 * j ≤
      (Subgroup.closure ({a, b} : Set G)).index + 2) :
    ∃ (I : Finset ℕ) (g : ℕ → G), Simple a b I g ∧ OneMod a b c I g ∧
      I.card + 1 = Fintype.card (Line a b c) + 2 * j := by
  induction j with
  | zero =>
    obtain ⟨I, g, T⟩ := H.exists_tree
    exact ⟨I, g, T.simple, H.tree_const T, T.card⟩
  | succ j ih =>
    obtain ⟨I, g, S, h1, h2⟩ := ih (by omega)
    obtain ⟨I', g', S', h1', h2'⟩ := H.more σa σb σc S h1 (by omega)
    exact ⟨I', g', S', h1', by omega⟩

end Setup
end SquareNormal
