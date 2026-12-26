import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! Points are the cosets `gD`. The flag `g` lies on the triple `gD, gaD, gbaD`. -/

open Module Pointwise

namespace TheoremD

universe u

/-- The setting: `a, b, r` are involutions, `(ab)³ = 1`, `a` and `r` commute, they generate `G`,
and `D = ⟨b, r⟩` does not contain `a`. -/
structure Setting {G : Type u} [Group G] (a b r : G) (D : Subgroup G) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  r2 : r * r = 1
  braid : a * b * a = b * a * b
  comm : r * a = a * r
  gen : Subgroup.closure {a, b, r} = ⊤
  D_eq : D = Subgroup.closure {b, r}
  a_notMem : a ∉ D

variable {G : Type u} [Group G] {a b r : G} {D : Subgroup G}

namespace Setting

variable (H : Setting a b r D)
include H

lemma b_mem : b ∈ D := by rw [H.D_eq]; exact Subgroup.subset_closure (by simp)
lemma r_mem : r ∈ D := by rw [H.D_eq]; exact Subgroup.subset_closure (by simp)

lemma flag_ind (P : G → Prop) (ha : ∀ g, P g → P (g * a)) (hb : ∀ g, P g → P (g * b))
    (hr : ∀ g, P g → P (g * r)) {g₀ : G} (h0 : P g₀) (g : G) : P g := by
  have key : ∀ x ∈ Subgroup.closure ({a, b, r} : Set G), P (g₀ * x) := by
    intro x hx
    have hs : ∀ y ∈ ({a, b, r} : Set G), ∀ g, P g → P (g * y) := by
      rintro y (rfl | rfl | rfl)
      exacts [ha, hb, hr]
    have hi : ∀ y ∈ ({a, b, r} : Set G), y⁻¹ = y := by
      rintro y (rfl | rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2,
        inv_eq_of_mul_eq_one_left H.r2]
    induction hx using Subgroup.closure_induction_right with
    | one => simpa using h0
    | mul_right x _ y hy h => rw [← mul_assoc]; exact hs y hy _ h
    | mul_inv_cancel x _ y hy h => rw [hi y hy, ← mul_assoc]; exact hs y hy _ h
  have := key (g₀⁻¹ * g) (by rw [H.gen]; trivial)
  simpa using this

lemma D_ind (P : G → Prop) (hb : ∀ g, P g → P (g * b))
    (hr : ∀ g, P g → P (g * r)) {g₀ : G} (h0 : P g₀) {d : G} (hd : d ∈ D) : P (g₀ * d) := by
  rw [H.D_eq] at hd
  have hs : ∀ y ∈ ({b, r} : Set G), ∀ g, P g → P (g * y) := by
    rintro y (rfl | rfl)
    exacts [hb, hr]
  have hi : ∀ y ∈ ({b, r} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.r2]
  induction hd using Subgroup.closure_induction_right with
  | one => simpa using h0
  | mul_right x _ y hy h => rw [← mul_assoc]; exact hs y hy _ h
  | mul_inv_cancel x _ y hy h => rw [hi y hy, ← mul_assoc]; exact hs y hy _ h

/-- Flags at the same point are related by `b` and `r`. -/
lemma pt_ind (P : G → Prop) (hb : ∀ g, P g → P (g * b))
    (hr : ∀ g, P g → P (g * r)) {g₀ g : G} (h0 : P g₀) (h : (g₀ : G ⧸ D) = g) : P g := by
  have := H.D_ind P hb hr h0 (QuotientGroup.eq.1 h)
  simpa using this

lemma pb (g : G) : ((g * b : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.b_mem
lemma pr (g : G) : ((g * r : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.r_mem
lemma pra (g : G) : ((g * r * a : G) : G ⧸ D) = (g * a : G) := by
  rw [mul_assoc, H.comm, ← mul_assoc, H.pr]
lemma aa (g : G) : g * a * a = g := by rw [mul_assoc, H.a2, mul_one]
lemma bb (g : G) : g * b * b = g := by rw [mul_assoc, H.b2, mul_one]
lemma aba (g : G) : g * a * b * a = g * b * a * b := by
  simpa [mul_assoc] using congrArg (g * ·) H.braid
lemma paba (g : G) : ((g * a * b * a : G) : G ⧸ D) = (g * b * a : G) := by rw [H.aba, H.pb]

lemma ne1 (g : G) : (g : G ⧸ D) ≠ (g * a : G) := fun h => by
  have := QuotientGroup.eq.1 h
  exact H.a_notMem (by simpa using this)
lemma ne2 (g : G) : (g : G ⧸ D) ≠ (g * b * a : G) := by
  have := H.ne1 (g * b)
  rwa [H.pb] at this
lemma ne3 (g : G) : ((g * a : G) : G ⧸ D) ≠ (g * b * a : G) := by
  have := H.ne2 (g * a)
  rwa [H.paba] at this

variable [Fintype G]

open Classical in
/-- Flags whose whole triple lies in `S`. -/
noncomputable def _root_.TheoremD.inner (a b : G) (D : Subgroup G) (S : Finset (G ⧸ D)) :
    Finset G :=
  Finset.univ.filter fun g => (g : G ⧸ D) ∈ S ∧ ((g * a : G) : G ⧸ D) ∈ S ∧
    ((g * b * a : G) : G ⧸ D) ∈ S

omit H in
lemma _root_.TheoremD.mem_inner {S : Finset (G ⧸ D)} {g : G} : g ∈ inner a b D S ↔
    (g : G ⧸ D) ∈ S ∧ ((g * a : G) : G ⧸ D) ∈ S ∧ ((g * b * a : G) : G ⧸ D) ∈ S := by
  simp [inner]

omit H in
open Classical in
lemma _root_.TheoremD.card_fiber (S : Finset (G ⧸ D)) :
    (Finset.univ.filter fun g : G => (g : G ⧸ D) ∈ S).card = Nat.card D * S.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : G => (g : G ⧸ D)) (t := S)
    (fun g hg => by simpa using hg)]
  rw [Finset.sum_const_nat (m := Nat.card D), mul_comm]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (d : D) _ => g * d)
  · intro d _
    simp [QuotientGroup.mk_mul_of_mem g d.2, hx]
  · intro d _ d' _ h
    exact Subtype.ext (mul_left_cancel h)
  · intro g' hg'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
    exact ⟨⟨g⁻¹ * g', QuotientGroup.eq.1 hg'.2.symm⟩, Finset.mem_univ _, by simp⟩

omit H in
open Classical in
lemma _root_.TheoremD.card_inner_smul (γ : G) (S : Finset (G ⧸ D)) :
    (inner a b D (γ • S)).card = (inner a b D S).card := by
  symm
  apply Finset.card_bij (fun g _ => γ * g)
  · intro g hg
    rw [mem_inner] at hg ⊢
    simp only [mul_assoc] at hg ⊢
    exact ⟨Finset.smul_mem_smul_finset hg.1, Finset.smul_mem_smul_finset hg.2.1,
      Finset.smul_mem_smul_finset hg.2.2⟩
  · intro g _ g' _ h
    exact mul_left_cancel h
  · intro g hg
    refine ⟨γ⁻¹ * g, ?_, by simp⟩
    rw [mem_inner] at hg ⊢
    simp only [mul_assoc] at hg ⊢
    exact ⟨Finset.inv_smul_mem_iff.2 hg.1, Finset.inv_smul_mem_iff.2 hg.2.1,
      Finset.inv_smul_mem_iff.2 hg.2.2⟩

omit H in
open Classical in
lemma _root_.TheoremD.inner_supermod (S T : Finset (G ⧸ D)) :
    (inner a b D S).card + (inner a b D T).card
      ≤ (inner a b D (S ∩ T)).card + (inner a b D (S ∪ T)).card := by
  rw [← Finset.card_union_add_card_inter, add_comm]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro g hg
    rw [Finset.mem_inter, mem_inner, mem_inner] at hg
    simp only [mem_inner, Finset.mem_inter]
    tauto
  · apply Finset.card_le_card
    intro g hg
    rw [Finset.mem_union, mem_inner, mem_inner] at hg
    simp only [mem_inner, Finset.mem_union]
    tauto

open Classical in
/-- **The counting bound.** A set `S` of points, not all of them and with at least two members,
contains few triples. -/
theorem inner_bound (S : Finset (G ⧸ D)) (h2 : 2 ≤ S.card) (hS : S ≠ Finset.univ) :
    (inner a b D S).card + 2 * Nat.card D ≤ Nat.card D * S.card := by
  set n := Nat.card D with hn
  let ψ : Finset (G ⧸ D) → ℤ := fun S => n * S.card - (inner a b D S).card
  have hψ : ∀ S, ψ S = n * S.card - (inner a b D S).card := fun _ => rfl
  have hsub : ∀ S T, ψ (S ∩ T) + ψ (S ∪ T) ≤ ψ S + ψ T := fun S T => by
    have h1 := inner_supermod (a := a) (b := b) S T
    have h2 := Finset.card_union_add_card_inter S T
    have h2' : (n : ℤ) * (S ∪ T).card + n * (S ∩ T).card = n * S.card + n * T.card := by
      rw [← mul_add, ← mul_add]; exact_mod_cast congrArg (n * ·) h2
    have h1' : ((inner a b D S).card : ℤ) + (inner a b D T).card
      ≤ (inner a b D (S ∩ T)).card + (inner a b D (S ∪ T)).card := by exact_mod_cast h1
    simp only [hψ]; linarith
  have hsm : ∀ (γ : G) S, ψ (γ • S) = ψ S := fun γ S => by
    simp only [hψ, card_inner_smul, Finset.card_smul_finset]
  by_contra hcon
  have hlow : ψ S < 2 * n := by
    have : (n * S.card : ℤ) < (inner a b D S).card + 2 * n := by exact_mod_cast not_le.1 hcon
    simp only [hψ]; linarith
  let F : Finset (Finset (G ⧸ D)) := Finset.univ.filter fun S => 2 ≤ S.card ∧ S ≠ Finset.univ
  have hF : ∀ S, S ∈ F ↔ 2 ≤ S.card ∧ S ≠ Finset.univ := fun S => by simp [F]
  obtain ⟨S₀, hS₀, hmin⟩ := F.exists_min_image ψ ⟨S, (hF S).2 ⟨h2, hS⟩⟩
  have hlow₀ : ψ S₀ < 2 * n := lt_of_le_of_lt (hmin S ((hF S).2 ⟨h2, hS⟩)) hlow
  let M := F.filter fun S => ψ S = ψ S₀
  have hM : ∀ S, S ∈ M ↔ S ∈ F ∧ ψ S = ψ S₀ := fun S => by simp [M]
  have hsF : ∀ (γ : G) S, S ∈ F → γ • S ∈ F := fun γ S h => by
    rw [hF] at h ⊢
    refine ⟨by rw [Finset.card_smul_finset]; exact h.1, fun h' => h.2 ?_⟩
    rw [← Finset.card_eq_iff_eq_univ] at h' ⊢
    rwa [Finset.card_smul_finset] at h'
  by_cases hA : ∃ Y ∈ M, 2 * Y.card ≤ Fintype.card (G ⧸ D) + 1
  · -- a small minimizer: translates meeting in two points are equal
    obtain ⟨Y', hY', hY'c⟩ := hA
    obtain ⟨Y, hY, hYmin⟩ := M.exists_min_image Finset.card ⟨Y', hY'⟩
    have hYc : 2 * Y.card ≤ Fintype.card (G ⧸ D) + 1 := by
      have := hYmin Y' hY'; omega
    have hYF := ((hM Y).1 hY).1
    have hYψ := ((hM Y).1 hY).2
    have hblock : ∀ (γ : G), 2 ≤ (Y ∩ γ • Y).card → γ • Y = Y := by
      intro γ hγ
      by_contra hne
      have hc := Finset.card_union_add_card_inter Y (γ • Y)
      rw [Finset.card_smul_finset] at hc
      have hlt : (Y ∩ γ • Y).card < Y.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun h => hne ?_⟩
        symm
        exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h)
          (by rw [Finset.card_smul_finset])
      have hi : Y ∩ γ • Y ∈ F := (hF _).2 ⟨hγ, fun h => by
        rw [h, Finset.card_univ] at hlt
        exact absurd (Finset.card_le_univ Y) (not_le.2 hlt)⟩
      have hu : Y ∪ γ • Y ∈ F := (hF _).2 ⟨by omega, fun h => by
        rw [h, Finset.card_univ] at hc; omega⟩
      have h1 := hsub Y (γ • Y)
      rw [hsm] at h1
      have h2 := hmin _ hi
      have h3 := hmin _ hu
      have : ψ (Y ∩ γ • Y) = ψ S₀ := by linarith
      have := hYmin _ ((hM _).2 ⟨hi, this⟩)
      omega
    have hpos : (inner a b D Y).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have : ψ Y = n * Y.card := by simp [hψ, h0]
      have h2 : (2 : ℤ) ≤ Y.card := by exact_mod_cast ((hF Y).1 hYF).1
      have : (n : ℤ) * 2 ≤ n * Y.card := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    obtain ⟨g₀, hg₀⟩ := hpos
    have hall : ∀ g, g ∈ inner a b D Y := by
      intro g
      refine H.flag_ind (fun g => g ∈ inner a b D Y) ?_ ?_ ?_ hg₀ g
      · intro g hg
        rw [mem_inner] at hg ⊢
        rw [H.aa, H.paba]
        tauto
      · intro g hg
        rw [mem_inner] at hg ⊢
        rw [H.bb, H.pb]
        tauto
      · intro g hg
        rw [mem_inner] at hg ⊢
        let γ := g * r * g⁻¹
        have hγ : ∀ x, (g * r * x : G) = γ * (g * x) := fun x => by simp [γ]
        have hmem : ∀ x : G, ((g * x : G) : G ⧸ D) ∈ Y → ((g * r * x : G) : G ⧸ D) ∈ γ • Y := by
          intro x hx
          rw [hγ]
          exact Finset.smul_mem_smul_finset hx
        have e1 : (g : G ⧸ D) ∈ γ • Y := by
          have := hmem 1 (by simpa using hg.1)
          rwa [mul_one, H.pr] at this
        have e2 : ((g * a : G) : G ⧸ D) ∈ γ • Y := by
          have := hmem a hg.2.1
          rwa [H.pra] at this
        have e3 : γ • Y = Y := by
          apply hblock
          rw [← Finset.card_pair (H.ne1 g)]
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.2 ⟨hg.1, e1⟩
          · exact Finset.mem_inter.2 ⟨hg.2.1, e2⟩
        refine ⟨by rw [H.pr]; exact hg.1, by rw [H.pra]; exact hg.2.1, ?_⟩
        have := hmem (b * a) (by rw [← mul_assoc]; exact hg.2.2)
        rwa [e3, ← mul_assoc] at this
    apply ((hF Y).1 hYF).2
    rw [Finset.eq_univ_iff_forall]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (mem_inner.1 (hall g)).1
  · -- all minimizers are large: complements of translates are equal or disjoint
    push Not at hA
    obtain ⟨Y, hY, hYmax⟩ := M.exists_max_image Finset.card ⟨S₀, (hM S₀).2 ⟨hS₀, rfl⟩⟩
    have hYc := hA Y hY
    have hYF := ((hM Y).1 hY).1
    have hYψ := ((hM Y).1 hY).2
    have hblock : ∀ (γ : G) (x : G ⧸ D), x ∉ Y → x ∉ γ • Y → γ • Y = Y := by
      intro γ x hx hx'
      have hc := Finset.card_union_add_card_inter Y (γ • Y)
      rw [Finset.card_smul_finset] at hc
      have hun : Y ∪ γ • Y ≠ Finset.univ := fun h => by
        have : x ∈ Y ∪ γ • Y := h ▸ Finset.mem_univ x
        rw [Finset.mem_union] at this; tauto
      have hle := Finset.card_le_univ (Y ∪ γ • Y)
      have hi : Y ∩ γ • Y ∈ F := (hF _).2 ⟨by omega, fun h => by
        apply ((hF Y).1 hYF).2
        rw [← Finset.univ_subset_iff, ← h]; exact Finset.inter_subset_left⟩
      have hY2 := ((hF Y).1 hYF).1
      have hle' : Y.card ≤ (Y ∪ γ • Y).card := Finset.card_le_card Finset.subset_union_left
      have hu : Y ∪ γ • Y ∈ F := (hF _).2 ⟨by omega, hun⟩
      have h1 := hsub Y (γ • Y)
      rw [hsm] at h1
      have h2 := hmin _ hi
      have h3 := hmin _ hu
      have : ψ (Y ∪ γ • Y) = ψ S₀ := by linarith
      have h4 := hYmax _ ((hM _).2 ⟨hu, this⟩)
      have h5 : Y = Y ∪ γ • Y := Finset.eq_of_subset_of_card_le Finset.subset_union_left h4
      have h6 : γ • Y ⊆ Y := (Finset.subset_union_right (s₁ := Y)).trans h5.symm.le
      exact Finset.eq_of_subset_of_card_le h6 (by rw [Finset.card_smul_finset])
    -- no edge outside `Y`
    have hind : ∀ g : G, (g : G ⧸ D) ∉ Y → ((g * a : G) : G ⧸ D) ∉ Y → False := by
      intro g₀ h1 h2
      have hall : ∀ g : G, (g : G ⧸ D) ∉ Y ∧ ((g * a : G) : G ⧸ D) ∉ Y := by
        intro g
        refine H.flag_ind (fun g => (g : G ⧸ D) ∉ Y ∧ ((g * a : G) : G ⧸ D) ∉ Y) ?_ ?_ ?_
          ⟨h1, h2⟩ g
        · intro g hg; rw [H.aa]; exact hg.symm
        · intro g hg
          rw [H.pb]
          refine ⟨hg.1, fun h => hg.2 ?_⟩
          let γ := g * b * g⁻¹
          have hγ : γ • Y = Y := by
            apply hblock γ g hg.1
            intro h'
            apply hg.1
            have := Finset.inv_smul_mem_iff.2 h'
            have h3 : γ⁻¹ • (g : G ⧸ D) = ((g * b⁻¹ : G) : G ⧸ D) := by
              change ((γ⁻¹ * g : G) : G ⧸ D) = _
              simp [γ, mul_assoc]
            rwa [h3, QuotientGroup.mk_mul_of_mem g (D.inv_mem H.b_mem)] at this
          have h3 : ((g * b * a : G) : G ⧸ D) = γ • ((g * a : G) : G ⧸ D) := by
            change _ = ((γ * (g * a) : G) : G ⧸ D)
            simp [γ]
          rw [h3, ← hγ] at h
          exact Finset.smul_mem_smul_finset_iff γ |>.1 h
        · intro g hg; rw [H.pr, H.pra]; exact hg
      have : Y.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        exact (hall g).1
      have := ((hF Y).1 hYF).1
      omega
    -- so the count is exact
    let T : (G → G) → Finset G := fun f => Finset.univ.filter fun g => ((f g : G) : G ⧸ D) ∈ Yᶜ
    have hT : ∀ (f : G → G) (_ : Function.Bijective f), (T f).card = n * Yᶜ.card := by
      intro f hf
      rw [← card_fiber (D := D) Yᶜ]
      apply Finset.card_bij (fun g _ => f g)
      · intro g hg; simpa [T] using hg
      · intro g _ g' _ h; exact hf.1 h
      · intro g hg
        obtain ⟨g', rfl⟩ := hf.2 g
        exact ⟨g', by simpa [T] using hg, rfl⟩
    have t1 := hT id Function.bijective_id
    have t2 := hT (· * a) (Group.mulRight_bijective a)
    have t3 := hT (· * (b * a)) (Group.mulRight_bijective (b * a))
    have hd1 : Disjoint (T id) (T (· * a)) := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [T, Finset.mem_filter, Finset.mem_compl, id] at h1 h2
      exact hind g h1.2 h2.2
    have hd2 : Disjoint (T id ∪ T (· * a)) (T (· * (b * a))) := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, id, Finset.mem_univ,
        true_and, ← mul_assoc] at h1 h2
      rcases h1 with h1 | h1
      · exact hind (g * b) (by rwa [H.pb]) h2
      · refine hind (g * a * b) (by rwa [H.pb]) ?_
        rwa [H.paba]
    have hcompl : (inner a b D Y)ᶜ = (T id ∪ T (· * a)) ∪ T (· * (b * a)) := by
      ext g
      simp only [T, Finset.mem_compl, mem_inner, Finset.mem_union, Finset.mem_filter, id,
        Finset.mem_univ, true_and, ← mul_assoc]
      tauto
    have hc := congrArg Finset.card hcompl
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, t1, t2, t3] at hc
    have hall := card_fiber (D := D) (Finset.univ : Finset (G ⧸ D))
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hall
    have h3 := Finset.card_compl_add_card (inner a b D Y)
    have h4 := Finset.card_compl_add_card Y
    have h5 : 1 ≤ Yᶜ.card := by
      rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      intro h
      exact ((hF Y).1 hYF).2 ((Finset.compl_eq_empty_iff Y).1 h)
    rw [hc, hall, ← h4] at h3
    have h3' : (n * Yᶜ.card + n * Yᶜ.card + n * Yᶜ.card + (inner a b D Y).card : ℤ)
      = n * (Yᶜ.card + Y.card) := by exact_mod_cast h3
    have h5' : (n : ℤ) * 1 ≤ n * Yᶜ.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h5) (by positivity)
    have : ψ Y = 2 * (n * Yᶜ.card) := by simp only [hψ]; linarith
    linarith

end Setting
end TheoremD
