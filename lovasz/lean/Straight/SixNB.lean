import TwoGen.Half
import Girth6.GraphA
import Girth6.Core

/-! An involution and an element of order 6 whose Cayley graph is not bipartite. This applies the
argument of `GIRTH6.md` (`Girth6.core`) to the cosets of the element of order 6. -/

namespace Straight

open Finset SimpleGraph Girth6 TwoGen

variable {G : Type*} [Group G] [Fintype G] {a g : G}

section
variable (a2 : a * a = 1) (hg : orderOf g = 6)

/-- The position of an element in its coset of `⟨g⟩`. -/
noncomputable def ps (x : G) : (G ⧸ Subgroup.zpowers g) × Fin 6 := (ce g 6 hg).symm x

/-- The link at a position. -/
noncomputable def lnk (a : G) (x : (G ⧸ Subgroup.zpowers g) × Fin 6) :
    (G ⧸ Subgroup.zpowers g) × Fin 6 := (ce g 6 hg).symm (ce g 6 hg x * a)

lemma ce_lnk (x : (G ⧸ Subgroup.zpowers g) × Fin 6) : ce g 6 hg (lnk hg a x) = ce g 6 hg x * a :=
  (ce g 6 hg).apply_symm_apply _

/-- The Cayley graph on positions. -/
noncomputable def posG (a : G) : SimpleGraph ((G ⧸ Subgroup.zpowers g) × Fin 6) :=
  (mulCayley ({a, g} : Set G)).comap (ce g 6 hg)

include a2 in
lemma posG_adj (x y : (G ⧸ Subgroup.zpowers g) × Fin 6) (a1 : a ≠ 1) :
    (posG hg a).Adj x y ↔ y = lnk hg a x ∨ nb x y := by
  have g1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have hl : y = lnk hg a x ↔ ce g 6 hg y = ce g 6 hg x * a := by
    rw [← ce_lnk, (ce g 6 hg).apply_eq_iff_eq]
  rw [hl, nb_ce hg, posG, comap_adj, mulCayley_adj']
  constructor
  · rintro ⟨-, k, rfl | rfl, h | h⟩
    · exact Or.inl h.symm
    · left; rw [h, mul_assoc, a2, mul_one]
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact ⟨fun h' => a1 (by rw [← h'] at h; simpa using h.symm), a, by simp, Or.inl h.symm⟩
    · exact ⟨fun h' => g1 (by rw [← h'] at h; simpa using h.symm), g, by simp, Or.inl h.symm⟩
    · exact ⟨fun h' => g1 (by rw [← h'] at h; simpa using h.symm), g, by simp, Or.inr h⟩

/-- Left multiplication on positions. -/
lemma pos_sym [DecidableEq (G ⧸ Subgroup.zpowers g)] (u : G) : ∃ s : Sym (lnk hg a), ∀ x,
    ce g 6 hg (s.app x) = u * ce g 6 hg x := by
  obtain ⟨s, hs⟩ := exists_sym (τ := lnk hg a) (fun x => (ce g 6 hg).symm (u * ce g 6 hg x))
    (fun x y h => (ce g 6 hg).injective (mul_left_cancel ((ce g 6 hg).symm.injective h)))
    (fun x => (ce g 6 hg).injective (by simp [ce_lnk, mul_assoc]))
    (fun x y h => by
      rw [nb_ce hg] at *
      simpa [mul_assoc] using h)
  exact ⟨s, fun x => by rw [hs]; exact (ce g 6 hg).apply_symm_apply _⟩

end

/-- **An involution and an element of order 6, not bipartite.** The Cayley graph has a Hamilton
cycle. -/
theorem hamilton_cycle_six_not_bipartite [DecidableEq G] (a g : G) (ha : orderOf a = 2)
    (hg : orderOf g = 6) (hgen : Subgroup.closure {a, g} = ⊤)
    (hbip : ¬ (mulCayley ({a, g} : Set G)).IsBipartite) :
    ∃ v, ∃ p : (mulCayley ({a, g} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  have : Fintype (G ⧸ Subgroup.zpowers g) := Fintype.ofFinite _
  have a1 : a ≠ 1 := fun h => by rw [h, orderOf_one] at ha; omega
  have a2 : a * a = 1 := by rw [← pow_two, ← ha]; exact pow_orderOf_eq_one a
  have g1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
  have g2 : g ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  let φ : posG hg a ≃g mulCayley ({a, g} : Set G) := ⟨ce g 6 hg, Iff.rfl⟩
  have hadj := fun x y => posG_adj a2 hg x y a1
  have hconn : (mulCayley ({a, g} : Set G)).Connected := cay_conn hgen
  have hX : (posG hg a).Connected := φ.connected_iff.2 hconn
  have good : Good (lnk hg a) := by
    refine { inv := fun x => ?_, ne := fun x h => ?_, rot := fun h => ?_, conn := ?_,
             trans := fun x y => ?_, hex := Or.inl fun h k => ?_ }
    · exact (ce g 6 hg).injective (by rw [ce_lnk, ce_lnk, mul_assoc, a2, mul_one])
    · have := congrArg (ce g 6 hg) h
      rw [ce_lnk] at this
      exact a1 (by simpa using this)
    · obtain ⟨s, hs⟩ := pos_sym (a := a) hg (h.out * g ^ 2 * h.out⁻¹)
      refine ⟨s, rot_of_add_two s h fun i => (ce g 6 hg).injective ?_⟩
      rw [hs, ce_add, ce_apply]
      change _ = _ * g ^ 2
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← pow_add, ← pow_add, add_comm]
    · exact conn_of hX hadj
    · obtain ⟨s, hs⟩ := pos_sym (a := a) hg (ce g 6 hg y * (ce g 6 hg x)⁻¹)
      exact ⟨s, Or.inl ((ce g 6 hg).injective (by rw [hs, inv_mul_cancel_right]))⟩
    · obtain ⟨s, hs⟩ := pos_sym (a := a) hg (ce g 6 hg (k, 0) * (ce g 6 hg (h, 0))⁻¹)
      exact ⟨s, congrArg Prod.fst ((ce g 6 hg).injective (a₁ := s.app (h, 0)) (a₂ := (k, 0))
        (by rw [hs, inv_mul_cancel_right]))⟩
  have hnb : ∀ x, ¬ nb x (lnk hg a x) := fun x h => by
    rw [nb_ce hg, ce_lnk] at h
    rcases h with h | h
    · exact g2 (by rw [pow_two, ← mul_left_cancel h, a2])
    · have h3 : a * g = 1 := by rw [mul_assoc] at h; simpa using h.symm
      exact g2 (by
        have h4 : g = a := by
          calc g = a * a * g := by rw [a2, one_mul]
            _ = a := by rw [mul_assoc, h3, mul_one]
        rw [pow_two, h4, a2])
  have hb : ¬ (posG hg a).IsBipartite := fun h => hbip (by
    obtain ⟨C⟩ := h
    exact ⟨C.comp φ.symm.toHom⟩)
  obtain ⟨v, p, hp⟩ := (core (posG hg a) hX good hadj hnb).cycle hb
  refine ⟨φ v, p.map φ.toHom, ?_⟩
  convert hp.map (f := φ.toHom) φ.bijective

end Straight
