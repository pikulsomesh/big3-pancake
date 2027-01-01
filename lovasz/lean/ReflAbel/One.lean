import ReflAbel.Joins
import OverlapDense.Strong

/-! One cycle, if `2 ≤ v < t`. -/

namespace ReflAbel

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns Finset
open Dense (Uc Rx Ord cy Cy cy_iff)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {v t : ℕ}

namespace Tor
variable (T : Tor a b c r D χ v t) (I : Invs a b c) [Fintype G] (v2 : 2 ≤ v) (vt : v < t) (ht : Even t)
include T I v2 vt ht

/-- The number of cycles of the 2-factor. -/
theorem many : 3 * t - 3 ≤ Nat.card (Cy a b c (cu a b c) 2) := by
  have v0 : 0 < v := by omega
  have Rr := T.rg (T.ndvd v0 vt)
  have hP := T.card_points
  let F : Finset (G ⧸ D) := {P a b c D 0, P a b c D v, Q a b c D 0, Q a b c D v, R a b c D 1, R a b c D (1 - v)}
  have hF : F.card ≤ 6 := card_le_six
  have hO : ∀ p, p ∉ F → Ord a b c D (cu a b c) 2 p := by
    intro p hp
    simp only [F, mem_insert, mem_singleton, not_or] at hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨i, h | h | h⟩ := T.cover g <;> rw [h] at h1 h2 h3 h4 h5 h6 ⊢
    · exact (T.ord_P I v2 vt ht).2 ⟨fun h => h1 (T.P_eq.2 h), fun h => h2 (T.P_eq.2 h)⟩
    · exact (T.ord_Q I v2 vt ht).2 ⟨fun h => h3 (T.Q_eq.2 h), fun h => h4 (T.Q_eq.2 h)⟩
    · exact (T.ord_R I v2 vt ht).2 ⟨fun h => h5 (T.R_eq.2 h), fun h => h6 (T.R_eq.2 h)⟩
  have h1 : 3 * t ≤ Fintype.card {p : G ⧸ D // p ∉ F} + 6 := by
    have := Fintype.card_subtype_compl (fun p : G ⧸ D => p ∈ F)
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card (α := G ⧸ D), hP] at this
    have e : Fintype.card {p : G ⧸ D // p ∉ F} = 3 * t - F.card := by convert this
    omega
  let f : {p : G ⧸ D // p ∉ F} ⊕ Bool → Cy a b c (cu a b c) 2 := fun z => match z with
    | .inl p => cy a b c (cu a b c) 2 p.1.out
    | .inr true => cy a b c (cu a b c) 2 (ct a b c 0 true)
    | .inr false => cy a b c (cu a b c) 2 1
  have out : ∀ p : G ⧸ D, ((p.out : G) : G ⧸ D) = p := fun p => QuotientGroup.out_eq' p
  have q1 : ∀ p : {p : G ⧸ D // p ∉ F}, ∀ x : G, Rx a b c (cu a b c) 2 p.1.out x → (x : G ⧸ D) = p.1 := fun p x h => by
    have := ord_eq T.H T.xa T.xb T.xc Rr (by rw [out]; exact hO _ p.2) h
    rwa [out] at this
  have q2 : ¬ Rx a b c (cu a b c) 2 1 (ct a b c 0 true) := fun h => by
    have h0 := T.curve_out v0 vt I 0 0
    rw [zpow_zero, mul_one, cu0] at h0
    obtain ⟨⟨k, hk⟩, -⟩ := curve_stay T.H I T.xa T.xb T.xc Rr ⟨⟨0, by rw [cu0]⟩, h0⟩ h
    exact T.Uc_ne (T.ndvd v0 vt) 0 k true hk
  have q3 : ∀ p : {p : G ⧸ D // p ∉ F}, ¬ Rx a b c (cu a b c) 2 p.1.out 1 := fun p h =>
    (hO _ p.2).1 0 (by rw [cu0]; exact (q1 p _ h).symm)
  have q4 : ∀ p : {p : G ⧸ D // p ∉ F}, ¬ Rx a b c (cu a b c) 2 p.1.out (ct a b c 0 true) := fun p h =>
    (hO _ p.2).2 0 1 true one_pos one_lt_two (q1 p _ h).symm
  have hf : Function.Injective f := by
    rintro (p | _ | _) (q | _ | _) h <;> simp only [f, cy_iff] at h
    · have := q1 p _ h
      rw [out] at this
      rw [Subtype.ext this]
    · exact (q3 p h).elim
    · exact (q4 p h).elim
    · exact (q3 q h.symm).elim
    · rfl
    · exact (q2 h).elim
    · exact (q4 q h.symm).elim
    · exact (q2 h.symm).elim
    · rfl
  have h2 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool] at h2
  have h3 := odd_cycles T.H I T.xa T.xb T.xc Rr (by rw [hP]; exact ht.mul_left 3)
  obtain ⟨k, hk⟩ := h3
  have hk' : Nat.card (Cy a b c (cu a b c) 2) = 2 * k + 1 := hk
  obtain ⟨n, hn⟩ := ht
  omega

/-- **One cycle.** -/
theorem one_cycle : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have v0 : 0 < v := by omega
  have Rr := T.rg (T.ndvd v0 vt)
  have : Fintype (Cy a b c (cu a b c) 2) := Fintype.ofFinite _
  obtain ⟨col, h⟩ := OverlapDense.done_of_tree (v := cy a b c (cu a b c) 2)
    (S := star a b c (JJ v t) ∪ four a b c v t) T.H.toHex I (ShortChains.col0_valid T.H (Rr.cv T.H T.xb T.xc))
    (fun z => z.exists_rep) (fun x y => cy_iff) (T.tree_free v2 vt ht) (T.joins I v2 vt ht) (by
      have h1 := T.many I v2 vt ht
      rw [Nat.card_eq_fintype_card] at h1
      have h2 := card_union_le (star a b c (JJ v t)) (four a b c v t)
      have h3 := card_star (a := a) (b := b) (c := c) (JJ v t)
      have h4 := card_four (a := a) (b := b) (c := c) (v := v) (t := t)
      have h5 := card_JJ (v := v) (t := t) v2 vt ht
      obtain ⟨n, hn⟩ := ht
      omega)
  exact ⟨col, h.valid, h.one⟩

end Tor
end ReflAbel
