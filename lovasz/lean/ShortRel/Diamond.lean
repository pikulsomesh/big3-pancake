import TheoremD.Main
import HardCase.Switch

/-! The forest of triples behind Theorem D (`TheoremD/Main.lean`, `core`), stated on its own. The proof
is the one of `TheoremD.core` up to the point where the triples are switched. The contracted set `Z`
is one point or any set as in `TheoremD.Tight`. -/

namespace ShortRel

open Module TheoremD
open Classical

universe u

variable {G : Type u} [Group G] {a b r : G} {D : Subgroup G}

theorem diamond_forest [Fintype G] (H : Setting a b r D) (Z : Finset (G ⧸ D))
    (hZ : Z.card = 1 ∨ Tight a b D Z)
    (hodd : Odd (Fintype.card (G ⧸ D) + 1 + Z.card)) :
    ∃ S : Finset G, HardCase.JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  let W := constOn Z
  let ev : G ⧸ D → Dual ℚ W := fun x => (LinearMap.proj x).comp W.subtype
  have hev_apply : ∀ x (f : W), ev x f = f.1 x := fun _ _ => rfl
  have hev : Submodule.span ℚ (Set.range ev) = ⊤ := by
    have h1 : (Submodule.span ℚ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_dualCoannihilator] at hf
      rw [Submodule.mem_bot]
      exact Subtype.ext (funext fun x => hf (ev x) (Submodule.subset_span ⟨x, rfl⟩))
    have h2 := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span ℚ (Set.range ev))
    rw [← h2, h1, Submodule.dualAnnihilator_bot]
  let α : G → Dual ℚ W := fun h => ev (h * a : G) - ev (h : G)
  let β : G → Dual ℚ W := fun h => ev (h * b * a : G) - ev (h : G)
  have hα : ∀ h (f : W), α h f = f.1 (h * a : G) - f.1 (h : G) := fun _ _ => rfl
  have hβ : ∀ h (f : W), β h f = f.1 (h * b * a : G) - f.1 (h : G) := fun _ _ => rfl
  obtain ⟨t, f₀, E, hf₀, hkE, hEf, hdim⟩ := exists_generic α β ev hev
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_basis α β t
  have hZne : Z.Nonempty := hZ.elim (fun h => Finset.card_pos.1 (by omega)) fun h => h.ne
  have hW := finrank_constOn Z hZne
  -- the kernel has dimension at most two
  have hk2 : finrank ℚ (LinearMap.ker (form α β t)) ≤ 2 := by
    by_cases hnc : ∀ x y, f₀.1 x = f₀.1 y
    · have h1 : (Set.range fun x => ev x f₀).ncard ≤ 1 := by
        rw [Set.ncard_le_one (Set.finite_range _)]
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        exact hnc x y
      have h2 := Submodule.finrank_le E
      omega
    have h3 : finrank ℚ (E.map W.subtype) = finrank ℚ E := Submodule.finrank_map_subtype_eq _ _
    have h4 := H.rank_bound_gen f₀.1 (E.map W.subtype) (by
        rintro _ ⟨g, hg, rfl⟩ h
        exact hEf g hg h) Z (by
        rintro _ ⟨g, hg, rfl⟩
        exact g.2) ⟨f₀, hkE (by simpa using hf₀), rfl⟩ hZ hnc
    rw [h3] at h4
    rcases h4 with h4 | h4
    · exact (Submodule.finrank_mono hkE).trans h4
    · have h5 : (Set.range fun x => ev x f₀).ncard = (Finset.univ.image f₀.1).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext q
        simp [hev_apply]
      change _ + finrank ℚ (constOn Z) ≤ _ at hdim
      omega
  -- by parity it is the line of constants
  let one : W := ⟨fun _ => 1, fun _ _ _ _ => rfl⟩
  have hone : one ∈ LinearMap.ker (form α β t) := by
    rw [LinearMap.mem_ker]
    ext g
    simp [form_apply, hα, hβ, one]
  have hone0 : one ≠ 0 := fun h => by
    have := congrFun (congrArg Subtype.val h) ((1 : G) : G ⧸ D)
    simp [one] at this
  have hk1 : finrank ℚ (LinearMap.ker (form α β t)) = 1 := by
    have hpos : 0 < finrank ℚ (LinearMap.ker (form α β t)) :=
      finrank_pos_iff_exists_ne_zero.2 ⟨⟨one, hone⟩, fun h => hone0 (congrArg Subtype.val h)⟩
    change finrank ℚ (constOn Z) = _ at hS2
    obtain ⟨q, hq⟩ := hodd
    omega
  have hconst : ∀ f : W, form α β t f = 0 → ∀ x y, f.1 x = f.1 y := by
    intro f hf x y
    obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_nonzero' (⟨one, hone⟩ : LinearMap.ker (form α β t))
      (fun h => hone0 (congrArg Subtype.val h))).1 hk1 ⟨f, by simpa using hf⟩
    have h1 : ∀ x, f.1 x = q := fun x => by
      have := congrFun (congrArg Subtype.val (congrArg Subtype.val hq)) x
      simpa [one] using this.symm
    rw [h1, h1]
  have hspan := hS3 fun e f hf => by
    have := hconst f hf
    exact ⟨by rw [hα, this _ (e : G ⧸ D), sub_self], by rw [hβ, this _ (e : G ⧸ D), sub_self]⟩
  refine ⟨S, fun R hR x y => ?_, ?_⟩
  · let f : G ⧸ D → ℚ := fun p => if R x p then 1 else 0
    have hf : ∀ p q, R p q → f p = f q := fun p q h => by
      have : R x p ↔ R x q := ⟨fun h' => R.trans h' h, fun h' => R.trans h' (R.symm h)⟩
      simp only [f, this]
    have h1 := hconst ⟨f, fun p hp q hq => hf p q (hR.1 p hp q hq)⟩
      (hspan ⟨f, fun p hp q hq => hf p q (hR.1 p hp q hq)⟩ fun e he =>
        ⟨sub_eq_zero.2 (hf _ _ (R.symm (hR.2 e he).1)),
          sub_eq_zero.2 (hf _ _ (R.symm (hR.2 e he).2))⟩) y x
    change f y = f x at h1
    by_contra h
    simp only [f, h, R.refl x, ite_true, ite_false] at h1
    exact zero_ne_one h1
  · change finrank ℚ (constOn Z) = _ at hS2
    rw [Nat.card_eq_fintype_card]
    omega

end ShortRel
