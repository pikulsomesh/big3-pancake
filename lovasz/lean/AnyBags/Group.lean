import AnyBags.Basic
import ReflMap.Inst
import Tutte.Connectivity
import HardCase.Cuts

/-! The hexagons of a cubic Cayley graph satisfy the conditions of `AnyBags.Tri`. -/

namespace AnyBags

set_option linter.unusedSectionVars false

open HardCase PathTheorem OddOrders Finset
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

section
variable (H : Pts a b c D)
include H

/-- Two different points of a hexagon are `gD` and `gaD`. -/
lemma flag2 {t : Hx a b} {p q : G ⧸ D} (hp : p ∈ trh a b D t) (hq : q ∈ trh a b D t) (hne : q ≠ p) :
    ∃ g : G, hx a b g = t ∧ (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) = q := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective t
  change p ∈ trh a b D (hx a b e) at hp
  change q ∈ trh a b D (hx a b e) at hq
  change ∃ g : G, hx a b g = hx a b e ∧ _
  have key : ∃ h : G, (h : G ⧸ D) = p ∧ hx a b h = hx a b e := by
    rw [trh_hx H] at hp
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨e, rfl, rfl⟩
    · exact ⟨e * a, rfl, hx_a H _⟩
    · exact ⟨e * b * a, rfl, by rw [hx_a H, hx_b H]⟩
  obtain ⟨h, rfl, h2⟩ := key
  rw [← h2, trh_hx H] at hq
  simp only [tri, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨h, h2, rfl, rfl⟩
  · exact ⟨h * b, by rw [hx_b H, h2], H.pb _, rfl⟩

lemma trh_smul (x g : G) (p : G ⧸ D) : x • p ∈ trh a b D (hx a b (x * g)) ↔ p ∈ trh a b D (hx a b g) := by
  rw [trh_hx H, trh_hx H]; exact Pts.mem_tri_smul x g p

lemma at2_smul (x : G) (p q : G ⧸ D) :
    (At2 (trh a b D) (x • p) (x • q)).card = (At2 (trh a b D) p q).card := by
  have key : ∀ (x : G) (p q : G ⧸ D), (At2 (trh a b D) p q).card ≤ (At2 (trh a b D) (x • p) (x • q)).card := by
    intro x p q
    refine card_le_card_of_injOn (fun t => x • t) (fun t ht => ?_) ((MulAction.injective x).injOn)
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨h1, h2⟩ := mem_At2.1 ht
    exact mem_At2.2 ⟨(trh_smul H x e p).2 h1, (trh_smul H x e q).2 h2⟩
  refine le_antisymm ?_ (key x p q)
  have := key x⁻¹ (x • p) (x • q)
  rwa [inv_smul_smul, inv_smul_smul] at this

lemma mem_nbr_iff {p q : G ⧸ D} :
    q ∈ nbr (trh a b D) p ↔ ∃ g : G, (g : G ⧸ D) = p ∧ ((g * a : G) : G ⧸ D) = q := by
  rw [mem_nbr]
  constructor
  · rintro ⟨h, t, h1, h2⟩
    obtain ⟨g, -, h3⟩ := flag2 H h1 h2 h
    exact ⟨g, h3⟩
  · rintro ⟨g, rfl, rfl⟩
    refine ⟨(H.ne1 g).symm, hx a b g, ?_, ?_⟩ <;> rw [trh_hx H] <;> simp [tri]

lemma nbr_one : (nbr (trh a b D) ((1 : G) : G ⧸ D)).card = (nbrs a D).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext q
  rw [mem_coe, mem_nbr_iff H]
  constructor
  · rintro ⟨g, h1, rfl⟩
    exact ⟨g, by simpa using QuotientGroup.eq.1 h1.symm, rfl⟩
  · rintro ⟨x, hx', rfl⟩
    exact ⟨x, (QuotientGroup.eq.2 (by simpa using hx')).symm, rfl⟩

lemma arcs : Tutte.ArcTr G (fun p q : G ⧸ D => q ∈ nbr (trh a b D) p) (nbrs a D).ncard := by
  have inv : ∀ (g : G) (x y : G ⧸ D), y ∈ nbr (trh a b D) x → g • y ∈ nbr (trh a b D) (g • x) := by
    intro g x y h
    obtain ⟨e, rfl, rfl⟩ := (mem_nbr_iff H).1 h
    exact (mem_nbr_iff H).2 ⟨g * e, rfl, by rw [mul_assoc]; rfl⟩
  have out : ∀ x : G ⧸ D, (univ.filter fun y => y ∈ nbr (trh a b D) x).card = (nbrs a D).ncard := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← nbr_one H, show (univ.filter fun y => y ∈ nbr (trh a b D) (g : G ⧸ D)) = nbr (trh a b D) (g : G ⧸ D) by
      ext; simp]
    refine card_bij (fun y _ => g⁻¹ • y) (fun y hy => ?_) (fun _ _ _ _ h => MulAction.injective _ h) fun y hy => ?_
    · have := inv g⁻¹ _ _ hy
      rwa [Pts.smul_mk, inv_mul_cancel] at this
    · refine ⟨g • y, ?_, inv_smul_smul _ _⟩
      have := inv g _ _ hy
      rwa [Pts.smul_mk, mul_one] at this
  have inn : ∀ x : G ⧸ D, (univ.filter fun y => x ∈ nbr (trh a b D) y).card = (nbrs a D).ncard := by
    intro x
    rw [← out x]; exact congrArg card (filter_congr fun y _ => nbr_symm)
  refine ⟨inv, ?_, fun x => by convert out x, fun x => ?_, fun x h => (mem_nbr.1 h).1 rfl, fun N h1 h2 => ?_⟩
  · intro x y x' y' h h'
    obtain ⟨e, rfl, rfl⟩ := (mem_nbr_iff H).1 h
    obtain ⟨e', rfl, rfl⟩ := (mem_nbr_iff H).1 h'
    refine ⟨e' * e⁻¹, ?_, ?_⟩ <;> rw [Pts.smul_mk] <;> group
  · convert inn x
  · by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨p, hp⟩ := h1
    refine h2 (eq_univ_iff_forall.2 fun q => H.all_of_closed (· ∈ N) (fun g hg => ?_) hp q)
    by_contra h3
    have : ((g * a : G) : G ⧸ D) ∈ Tutte.bdry (fun p q : G ⧸ D => q ∈ nbr (trh a b D) p) N :=
      Tutte.mem_bdry.2 ⟨h3, _, hg, (mem_nbr_iff H).2 ⟨g, rfl, rfl⟩⟩
    rw [h] at this; exact notMem_empty _ this

/-- **The hexagons.** -/
theorem tri_hx (xb : χ b = -1) (xc : χ c = -1) (hD : Nat.card D = 2 * orderOf (c * b))
    (hd : 6 ≤ (nbrs a D).ncard) :
    Tri (trh a b D) (At2 (trh a b D) ((1 : G) : G ⧸ D) ((a : G) : G ⧸ D)).card (nbrs a D).ncard
      (orderOf (c * b)) := by
  have AT := arcs H
  set l := (At2 (trh a b D) ((1 : G) : G ⧸ D) ((a : G) : G ⧸ D)).card with hl
  have card3 : ∀ t : Hx a b, (trh a b D t).card = 3 := fun t => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective t
    exact (congrArg card (trh_hx H e)).trans (H.tri_card e)
  have deg : ∀ p, (At (trh a b D) p).card = orderOf (c * b) := fun p => deg_hx H xb xc p
  have hpair : ∀ p q, q ∈ nbr (trh a b D) p → (At2 (trh a b D) p q).card = l := by
    intro p q h
    obtain ⟨g, rfl, rfl⟩ := (mem_nbr_iff H).1 h
    have h2 := at2_smul H g ((1 : G) : G ⧸ D) ((a : G) : G ⧸ D)
    rwa [Pts.smul_mk, Pts.smul_mk, mul_one] at h2
  have l0 : 0 < l := by
    refine card_pos.2 ⟨hx a b 1, mem_At2.2 ⟨?_, ?_⟩⟩ <;> rw [trh_hx H] <;> simp [tri]
  have pair : ∀ p q : G ⧸ D, p ≠ q → (At2 (trh a b D) p q).card = 0 ∨ (At2 (trh a b D) p q).card = l := by
    intro p q h
    by_cases h1 : q ∈ nbr (trh a b D) p
    · exact Or.inr (hpair p q h1)
    · refine Or.inl (card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun t ht => h1 ?_))
      obtain ⟨h2, h3⟩ := mem_At2.1 ht
      exact mem_nbr.2 ⟨h.symm, t, h2, h3⟩
  have dl : l * (nbrs a D).ncard = 2 * orderOf (c * b) := by
    rw [← nbr_one H, mul_comm, ← smul_eq_mul, ← sum_const,
      ← sum_congr rfl fun q hq => hpair _ q hq, ← deg ((1 : G) : G ⧸ D), mul_comm 2, ← smul_eq_mul, ← sum_const]
    simp only [At2, card_filter]
    rw [sum_comm, At, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases h1 : ((1 : G) : G ⧸ D) ∈ trh a b D t
    · simp only [h1, true_and, if_true]
      rw [← card_filter, show 2 = ((trh a b D t).erase ((1 : G) : G ⧸ D)).card by
        rw [card_erase_of_mem h1, card3]]
      refine congrArg card (Finset.ext fun q => ?_)
      simp only [mem_filter, mem_erase, mem_nbr]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, t, h1, h.2⟩, h.2⟩⟩
    · simp [h1]
  refine ⟨card3, deg, pair, l0, dl, fun X Z hX hZ h => ?_, fun A h1 h2 => ?_⟩
  · have hm : 0 < orderOf (c * b) := orderOf_pos _
    have hdis : ∀ p ∈ X, p ∉ Z := fun p hp => by
      obtain ⟨t, ht⟩ := card_pos.1 (by rw [deg p]; exact hm : 0 < (At (trh a b D) p).card)
      exact h t p (mem_At.1 ht) p (mem_At.1 ht) hp
    have h3 : Z ⊆ Tutte.far (fun p q : G ⧸ D => q ∈ nbr (trh a b D) p) X := fun q hq =>
      Tutte.mem_far.2 ⟨fun h' => hdis q h' hq, fun p hp h' => by
        obtain ⟨-, t, h4, h5⟩ := mem_nbr.1 h'
        exact h t p h4 q h5 hp hq⟩
    obtain ⟨z, hz⟩ := hZ
    refine (AT.connectivity X hX ⟨z, h3 hz⟩).trans (card_le_card fun q hq => ?_)
    obtain ⟨h4, p, hp, h5⟩ := Tutte.mem_bdry.1 hq
    rw [mem_compl, mem_union, not_or]
    exact ⟨h4, fun h6 => (Tutte.mem_far.1 (h3 h6)).2 p hp h5⟩
  · have h3 := H.cut_edges hd A h1 (h2.trans (le_of_eq (by congr!)))
    rw [hD] at h3
    set L := univ.filter fun t : Hx a b => (∃ p ∈ trh a b D t, p ∈ A) ∧ ∃ p ∈ trh a b D t, p ∉ A
    have h4 : cr a b D A ≤ L.card * 6 := by
      have h5 : cr a b D A = (univ.filter fun e => (∃ p ∈ tri a b D e, p ∈ A) ∧
          ∃ p ∈ tri a b D e, p ∉ A).card := by rw [Explode.cr_def]
      rw [h5, card_eq_sum_card_fiberwise (f := fun e => hx a b e) (t := L)]
      · refine sum_le_card_nsmul _ _ 6 fun h _ => ?_
        obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective h
        refine (card_le_card fun x hx' => ?_).trans (card_hx H e)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx').2⟩
      · intro e he
        have := (mem_filter.1 (mem_coe.1 he)).2
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [trh_hx H]; exact this
    have h5 := h3.trans (Nat.mul_le_mul_right _ h4)
    set d := (nbrs a D).ncard
    have h6 : 2 * d * (3 * (2 * orderOf (c * b))) ≤ (3 * d - 6) * (3 * (2 * orderOf (c * b))) :=
      Nat.mul_le_mul_right _ (by omega)
    have h7 : 2 * orderOf (c * b) * (6 * d) ≤ L.card * (6 * d) := by
      calc _ = 2 * d * (3 * (2 * orderOf (c * b))) := by ring
        _ ≤ _ := h6.trans h5
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h7 (by omega)

end

end AnyBags
