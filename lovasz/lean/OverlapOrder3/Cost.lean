import OverlapOrder3.Forced

/-! What one class costs in the count of `sum_classes`. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

namespace Zig
variable (H : Zig G)
include H

/-- Cuts with a cycle on both sides have at least six edges. -/
def Cut6 (H : Zig G) : Prop := ∀ A : Finset G, TC H A → 12 ≤ A.card → A.card + 12 ≤ Fintype.card G →
  6 ≤ (cut H Finset.univ A).card

variable (W : Submodule ℚ (Dual ℚ (flow H H.V H.V)))

/-- The value of a class in the parity formula. -/
noncomputable def val (Q : Finset G) : ℕ := 6 * (H.rk W (H.E Q) + H.rk W (H.E Q) % 2)

omit [Fintype G] in
lemma cut_V_sub (V A : Finset G) [Fintype G] : cut H V A ⊆ cut H Finset.univ A := fun g hg => by
  rw [mem_cut] at hg ⊢; exact ⟨hg.1, Finset.mem_univ _, hg.2.2⟩

open Classical in
/-- Common part of the two estimates. -/
lemma class_dead {q : G} (hq : q ∈ H.V) {Q : Finset G} (hQ : H.cls W q = Q) :
    Q ⊆ H.V ∧ TC H Q ∧ Q.Nonempty ∧ ∃ De Ds c out r : ℕ, H.val W Q = 6 * (r + r % 2) ∧
      c ≤ 1 ∧ (0 < out → c = 0) ∧ out ≤ (H.sites Q).card ∧ (H.sites Q).card = out + Ds ∧
      6 * r + 3 * De + 3 * Ds ≤ Q.card + 3 * (H.sites Q).card + 6 * c ∧
      De ≤ Q.card ∧ (cut H H.V Q).card + Ds ≤ De ∧
      (out = 0 → (cut H Finset.univ Q).card ≤ De) := by
  have hQV : Q ⊆ H.V := fun g hg => (H.mem_cls W).1 (hQ ▸ hg) _ (H.Cl_V W) hq
  have hcl : H.Cl W Q := hQ ▸ H.Cl_cls W q
  have hqQ : q ∈ Q := hQ ▸ H.self_cls W q
  have hed := H.edges_LQ W hQV
  have hr := H.rk_le W hQV hcl.1
  have hup := H.flow_upper hed hcl.1
  obtain ⟨hc1, hc2⟩ := H.con_le W q
  rw [hQ] at hc1 hc2
  let De := Q.filter fun g => g ∉ H.Live W
  have hDe : (H.LQ W Q).card + De.card = Q.card := by
    have : H.LQ W Q = Q.filter fun g => g ∈ H.Live W := by ext g; simp [LQ]
    rw [this]; exact Finset.card_filter_add_card_filter_not _
  let Ds := De.filter fun g => (H.α g) ∉ H.V
  have hout : out H (H.LQ W Q) Q = (H.LQ W Q).filter fun g => (H.α g) ∉ H.V := by
    ext g
    simp only [out, Finset.mem_filter]
    refine and_congr_right fun hg => ⟨fun h hv => h ?_, fun h hv => h (hQV hv)⟩
    have := Finset.mem_inter.1 hg
    exact hcl.2 g this.1 this.2 hv
  have hsites : (H.sites Q).card = (out H (H.LQ W Q) Q).card + Ds.card := by
    rw [hout, ← Finset.card_union_of_disjoint]
    · congr 1; ext g
      simp only [sites, LQ, Ds, De, Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [LQ, Ds, De, Finset.mem_filter, Finset.mem_inter] at h1 h2
      exact h2.1.2 h1.1.2
  refine ⟨hQV, hcl.1, ⟨q, hqQ⟩, De.card, Ds.card, _, (out H (H.LQ W Q) Q).card, _, rfl, hc1,
    fun h => hc2 (Finset.card_pos.1 h), by omega, hsites, by omega, by omega, ?_, fun h0 => ?_⟩
  · rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun g hg => ?_
      rcases Finset.mem_union.1 hg with hg | hg
      · rw [mem_cut] at hg
        exact Finset.mem_filter.2 ⟨hg.1, fun hl => hg.2.2 (hcl.2 g hg.1 hl hg.2.1)⟩
      · exact (Finset.mem_filter.1 hg).1
    · rw [Finset.disjoint_left]
      intro g h1 h2
      exact (Finset.mem_filter.1 h2).2 (mem_cut.1 h1).2.1
  · refine Finset.card_le_card fun g hg => ?_
    rw [mem_cut] at hg
    refine Finset.mem_filter.2 ⟨hg.1, fun hl => ?_⟩
    have : g ∈ out H (H.LQ W Q) Q := Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hg.1, hl⟩, hg.2.2⟩
    rw [Finset.card_eq_zero.1 h0] at this; simp at this

/-- A class without sites. -/
lemma cost_inner (h6 : Cut6 H) (hD : 4 ≤ H.D.card) {q : G} (hq : q ∈ H.V) {Q : Finset G}
    (hQ : H.cls W q = Q) (hs : H.sites Q = ∅) :
    H.val W Q + 3 ≤ Q.card ∧ H.val W Q + 3 * (cut H Finset.univ Q).card ≤ Q.card + 12 ∧
      (Q.card ≤ H.val W Q + 3 → Q.card = 3) := by
  obtain ⟨hQV, ht, hne, De, Ds, c, out, r, hv, hc, -, ho, hs', hr, hDe, -, hcut⟩ := H.class_dead W hq hQ
  rw [hs, Finset.card_empty] at ho hs' hr
  have h1 := hcut (by omega)
  have hcV := H.card_V
  have hle := Finset.card_le_card hQV
  have h3 := H.cut3 ht hne (fun h => H.base_notMem_V (hQV (h ▸ Finset.mem_univ _)))
  have hd := H.card_three ht
  have h4 : 6 ≤ Q.card → 4 ≤ (cut H Finset.univ Q).card := fun h => H.cut4 ht h (by omega)
  have h5 : 12 ≤ Q.card → 6 ≤ (cut H Finset.univ Q).card := fun h => h6 Q ht h (by omega)
  have hpos := hne.card_pos
  rw [hv]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> omega

/-- A class with sites. -/
lemma cost_outer {q : G} (hq : q ∈ H.V) {Q : Finset G}
    (hQ : H.cls W q = Q) (hs : (H.sites Q).Nonempty) :
    H.val W Q + 3 * (cut H H.V Q).card ≤ Q.card + 3 * (H.sites Q).card + 6 := by
  obtain ⟨hQV, ht, hne, De, Ds, c, out, r, hv, hc, hc0, ho, hs', hr, hDe, hcut, -⟩ :=
    H.class_dead W hq hQ
  have hpos := hs.card_pos
  rw [hv]
  rcases Nat.eq_zero_or_pos out with h | h
  · rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> omega
  · have := hc0 h
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> omega

/-- No class costs less than nothing, unless it is a component. -/
lemma cost_nonneg (hK : Cuts H) (hconn : ∀ A : Finset G, TC H A → A ⊆ H.V → (cut H H.V A).card = 0 →
      A = ∅ ∨ A = H.V) {q : G} (hq : q ∈ H.V) {Q : Finset G}
    (hQ : H.cls W q = Q) (hn : Q ≠ H.V) : H.val W Q ≤ Q.card + 3 * (H.sites Q).card := by
  by_contra hlt
  obtain ⟨-, h⟩ := H.class_count W hK hq hQ rfl
  obtain ⟨C, -, -⟩ := h (not_le.1 hlt)
  rcases hconn Q C.tc C.sub (by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro g hg
    rw [mem_cut] at hg
    exact hg.2.2 (C.cl g hg.1 hg.2.1)) with h | h
  · exact C.ne.ne_empty h
  · exact hn h

end Zig
end HexMap
