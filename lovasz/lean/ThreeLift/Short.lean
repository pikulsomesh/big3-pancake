import ThreeLift.Circle

/-! The hexagon in reserve for a short turn, with no condition on common neighbours (`THIRD_EVEN.md`). Here `D = ⟨b, c⟩` and
`D ∩ aDa = {1, r}`; the letters are `a`, `aba`, `c`. -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open ReflMap (At Mf card_Mf mem_M)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
  (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include H xa xb xc E R hn

/-- **The hexagon in reserve, short turn.** The bands have only `4(n - 1)` ends. So if `8n < |bc| + 2`, a point `p` off the curve is on
a hexagon whose two other points are in no band, off the curve, and different from a given point `x`. -/
theorem reserve_hex_short (hi : ∀ k, i k + 1 = n) (hm : 8 * n < orderOf (c * b) + 2) {p : G ⧸ D}
    (hp : ¬ OnC a b c D g i neg p) (x : G ⧸ D) :
    ∃ t : G, (pat H xb xc E R hn I' h').sys.Fr t ∧ (t : G ⧸ D) = p ∧
      ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ¬ OnC a b c D g i neg q ∧
        (∀ q', ¬ Bd a b c D g i q q') ∧ q ≠ p ∧ q ≠ x := by
  let X : Finset (G ⧸ D) := {(g 0 : G ⧸ D), (g 1 : G ⧸ D), x} ∪ (Mf a b c D g i 0 ∪ Mf a b c D g i 1)
  have hX : X.card ≤ 3 + (2 * i 0 + 2 * i 1) := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_three ((Finset.card_union_le _ _).trans ?_))
    rw [card_Mf H xa xb xc E R, card_Mf H xa xb xc E R]
  let A : Finset (Hx a b) := (At (trh a b D) p).filter fun t => ∃ q ∈ trh a b D t, q ≠ p ∧ q ∈ X
  have hA : A.card ≤ 2 * X.card := by
    have h3 : A ⊆ (X.erase p).biUnion fun q => Finset.univ.filter fun t => p ∈ trh a b D t ∧ q ∈ trh a b D t := by
      intro t ht
      obtain ⟨h1, q, h2, h3, h4⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_biUnion.2 ⟨q, Finset.mem_erase.2 ⟨h3, h4⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ReflMap.mem_At.1 h1, h2⟩⟩
    refine (Finset.card_le_card h3).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 2 fun q hq =>
      ReflDense.two_lines H E (Finset.ne_of_mem_erase hq).symm).trans ?_))
    have := Finset.card_le_card (Finset.erase_subset p X)
    rw [smul_eq_mul]; omega
  have h2 : A.card < (At (trh a b D) p).card := by
    have h4 : (At (trh a b D) p).card = orderOf (c * b) := deg_hx H xb xc p
    have := hi 0
    have := hi 1
    omega
  obtain ⟨e, he, he'⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  obtain ⟨t, rfl, ht⟩ := mem_trh.1 (ReflMap.mem_At.1 he)
  have hne : ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → q ≠ p := by
    rintro q (rfl | rfl) <;> rw [← ht]
    exacts [(H.ne1 t).symm, (H.ne2 t).symm]
  have hq : ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → q ∉ X := fun q hq hk =>
    he' (Finset.mem_filter.2 ⟨he, q, by rw [trh_hx H]; rcases hq with rfl | rfl <;> simp [tri], hne q hq, hk⟩)
  have hoff : ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ∀ k, q ≠ g k := fun q h k hk => by
    refine hq q h (Finset.mem_union_left _ ?_)
    rcases t2 0 k with rfl | rfl
    · rw [hk]; simp
    · rw [hk, zero_add]; simp
  have hpP : ∀ k, p ≠ g k := fun k hk => hp (Or.inl ⟨k, hk⟩)
  refine ⟨t, ⟨not_inC H xb xc E R hn fun k => by rw [ht]; exact hpP k, ?_, ?_, ?_⟩, ht, fun q hq' =>
    ⟨offC H R hn (hoff q hq'), fun q' hb => hq q hq' (Finset.mem_union_right _ (mem_M.2 ⟨q', hb⟩)), hne q hq', fun h => ?_⟩⟩
  · exact not_inC H xb xc E R hn (hoff _ (Or.inl rfl))
  · rw [be I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb]; exact hoff _ (Or.inr rfl) k
  · rw [oo I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb, ht]; exact hpP k
  · exact hq q hq' (Finset.mem_union_left _ (by rw [h]; simp))

end

end ThreeRefl
