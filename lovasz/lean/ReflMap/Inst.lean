import ReflMap.Fields
import ReflMap.Count
import Explode.Main

/-! The 2-factor of the curve through `P₀` and `P₁` satisfies the conditions of `ReflMap.Sys`. -/

namespace ReflMap

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H E

/-- The number of neighbours of a point. -/
lemma nbrs_eq (hD : Nat.card D = 2 * orderOf (c * b)) : (nbrs a D).ncard = orderOf (c * b) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have h := Explode.card_nbrs (D := D) H.a2
  have h2 : Nat.card (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) = 2 := by
    have h3 : ((D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) = {1, r} := by
      ext x
      simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
        Set.mem_singleton_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      constructor
      · rintro ⟨h1, y, hy, rfl⟩
        refine E.only _ h1 ?_
        have : a * (a * y * a) * a = y := by
          rw [show a * (a * y * a) * a = a * a * y * (a * a) by simp only [mul_assoc], H.a2, one_mul, mul_one]
        rwa [this]
      · rintro (rfl | rfl)
        · exact ⟨D.one_mem, 1, D.one_mem, by rw [mul_one, H.a2]⟩
        · exact ⟨E.mem, x, E.mem, by rw [E.com, mul_assoc, H.a2, mul_one]⟩
    have h4 : (1 : G) ≠ r := fun h => by
      have := E.sg; rw [← h, map_one] at this; exact absurd this (by decide)
    change Nat.card ((D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) : Set G) = 2
    rw [h3, Nat.card_coe_set_eq, Set.ncard_pair h4]
  rw [h2, hD] at h
  omega

/-- The cut bound. -/
lemma cut9 (hD : Nat.card D = 2 * orderOf (c * b)) (A : Finset (G ⧸ D))
    (h1 : orderOf (c * b) ≤ 3 * A.card) (h2 : orderOf (c * b) ≤ 3 * Aᶜ.card) :
    orderOf (c * b) * orderOf (c * b) ≤ 9 * (univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ A) ∧ ∃ p ∈ trh a b D t, p ∉ A).card := by
  have hn := nbrs_eq H E hD
  have h3 := H.cut_ninth (by rw [hn]; exact orderOf_pos _) A (by omega)
    (by rw [hn]; exact h2.trans (le_of_eq (by congr!)))
  rw [hn, hD] at h3
  set L := univ.filter fun t : Hx a b =>
      (∃ p ∈ trh a b D t, p ∈ A) ∧ ∃ p ∈ trh a b D t, p ∉ A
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
  have h6 : 2 * orderOf (c * b) * (3 * (2 * orderOf (c * b))) = 12 * (orderOf (c * b) * orderOf (c * b)) := by
    ring
  omega

include xb xc in
/-- If the number of hexagons at a point is odd, then every set of points contains both or none of the other
points of one of these hexagons. -/
lemma odd_par (hod : Odd (orderOf (c * b))) (A : Finset (G ⧸ D)) (p : G ⧸ D) :
    ∃ t : Hx a b, p ∈ trh a b D t ∧
      ((∀ q ∈ trh a b D t, q ≠ p → q ∈ A) ∨ ∀ q ∈ trh a b D t, q ≠ p → q ∉ A) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  by_contra hcon
  push Not at hcon
  have key : ∀ j : ℕ, ((nb a b (u * (c * b) ^ (j + n)) false : G) : G ⧸ D) ∈ A ↔
      ¬ ((nb a b (u * (c * b) ^ j) false : G) : G ⧸ D) ∈ A := by
    intro j
    obtain ⟨⟨q, hq, h1, h2⟩, q', hq', h3, h4⟩ := hcon (hx a b (u * (c * b) ^ (j + n)))
      ((mem_hx H xb xc E).2 (Or.inl (p_pow H _ _).symm))
    rcases (mem_hx H xb xc E).1 hq with h5 | ⟨s, rfl⟩
    · rw [p_pow H] at h5; exact absurd h5 h1
    rcases (mem_hx H xb xc E).1 hq' with h5 | ⟨s', rfl⟩
    · rw [p_pow H] at h5; exact absurd h5 h3
    rw [← nb_shift H xb xc E u j]
    cases s <;> cases s' <;> tauto
  have h1 : ∀ k j : ℕ, ((nb a b (u * (c * b) ^ (j + n * k)) false : G) : G ⧸ D) ∈ A ↔
      (Even k ↔ ((nb a b (u * (c * b) ^ j) false : G) : G ⧸ D) ∈ A) := by
    intro k j
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, ← add_assoc, key, ih, Nat.even_add_one]; tauto
  have h2 := h1 (orderOf (c * b)) 0
  rw [pow_add, mul_comm n, pow_mul, pow_orderOf_eq_one, one_pow, mul_one] at h2
  rw [← Nat.not_even_iff_odd] at hod
  tauto

include I xa xb xc R

/-- **The conditions.** -/
theorem toSys {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (h8 : 800 ≤ orderOf (c * b)) (hm : 8 * (L * L) + 192 * L + 352 ≤ orderOf (c * b)) :
    Sys (trh a b D) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mf a b c D g i 0) (Mf a b c D g i 1)
      (g 0 : G ⧸ D) (g 1 : G ⧸ D) (orderOf (c * b)) L := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  refine ⟨tr3 H I xa xb xc E R, fun p => ?_, fun p q h => two' H I xa xb xc E R h,
    bagC_surj H I xa xb xc E R, mem_Cf.2 (Or.inl ⟨0, rfl⟩), mem_Cf.2 (Or.inl ⟨1, rfl⟩),
    fun h => pne H R 0 h.symm, card_C H I xa xb xc E R, ?_, ?_, ?_, fun p hp => fib_M H I xa xb xc E R hp, ?_,
    card_J H I xa xb xc E R hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h8, hm⟩
  · rw [At, ← deg_hx H xb xc p]
  · exact fun p hp q => (bagC_on H I xa xb xc E R (mem_Cf.1 hp)).trans mem_Cf.symm
  · exact fun p hp => ⟨fun h => Mf_off H xa xb xc E R h (mem_Cf.1 hp),
      fun h => Mf_off H xa xb xc E R h (mem_Cf.1 hp)⟩
  · intro p q hp h0 h1 hb
    have h2 : ∀ q, ¬ Bd a b c D g i p q := fun q h => by
      have := mem_M.2 ⟨q, h⟩
      rw [mem_union] at this; exact this.elim h0 h1
    rcases (ch_iff H I xa xb xc E R (fun h => hp (mem_Cf.2 h))).1 hb with h | h | ⟨s, -, h, -⟩
    exacts [h, absurd h (h2 _), absurd h (h2 _)]
  · intro p hp q hq e
    by_contra hne
    have hp := mem_J.1 hp
    have hq := mem_J.1 hq
    have hoff : ¬ OnC a b c D g i neg p := by
      obtain ⟨x, hx⟩ := hp 0
      exact hx.off H xb xc E R
    rcases (ch_iff H I xa xb xc E R hoff).1 e.symm with h | h | ⟨s, hs, h, -⟩
    exacts [hne h.symm, no_rg H xa xb xc E R h hp hq, no_rg H xa xb xc E R h hp hs]
  · exact fun p hp => lnk_nb H xb xc E hL (nb_symm H (Mf_nbr H xa xb xc E R hp)) _
      fun x hx => Mf_nbr H xa xb xc E R hx
  · exact fun p hp => lnk_nb H xb xc E hL (nb_symm H (Mf_nbr H xa xb xc E R hp)) _
      fun x hx => Mf_nbr H xa xb xc E R hx
  · intro p hp _
    obtain ⟨q, hq⟩ := mem_M.1 hp
    have hne := hq.ne H
    have hoff := hq.choose_spec.off H xb xc E R
    have hnb : Nb a D p q := by
      obtain ⟨k, j, s, h0, hj, rfl, rfl⟩ := hq
      exact nb_of_on H hne (On.nb H _ _) (On.nb H _ _)
    refine (line_two H xb xc E hne hnb).trans (card_le_card fun t ht => ?_)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_At.2 h1, q, h2, hne.symm,
      (ch_iff H I xa xb xc E R hoff).2 (Or.inr (Or.inl hq))⟩
  · intro p
    have := ov_le H I xa xb xc E R hL p
    by_cases hL0 : L = 0
    · omega
    · omega
  · have := tot_le H I xa xb xc E R hL
    have := cM 0
    have := cM 1
    omega
  · have := un_le' H I xa xb xc E R hL 0
    have := un_le' H I xa xb xc E R hL 1
    have := cM 0
    have := cM 1
    omega
  · have := un_ge H I xa xb xc E R 0
    have := un_ge H I xa xb xc E R 1
    have := cM 0
    have := cM 1
    omega
  · intro p hp h0 h1
    -- the third point of a hexagon with `P₀` and `P₁`
    obtain ⟨k, hk⟩ | ⟨k, hk, rfl⟩ := mem_Cf.1 hp
    · rcases t2 0 k with rfl | rfl
      exacts [absurd hk h0, absurd hk h1]
    have h2 : Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g k : G ⧸ D) := by
      refine nb_symm H ⟨g k * (c * b) ^ (i k + 1) * b, by rw [H.pb, p_pow H], rfl⟩
    have h3 : Nb a D ((nxt a b c g i k : G) : G ⧸ D) (g (k + 1) : G ⧸ D) := by
      refine ⟨nxt a b c g i k * b, H.pb _, ?_⟩
      rw [R.next' k hk]
    have h4 := lnk_union (tr := trh a b D) (Mf a b c D g i 0) (Mf a b c D g i 1)
      ((nxt a b c g i k : G) : G ⧸ D)
    have key : ∀ l, lnk (trh a b D) (Mf a b c D g i l) ((nxt a b c g i k : G) : G ⧸ D) ≤ 2 * L := by
      intro l
      refine lnk_nb H xb xc E hL (q := (g l : G ⧸ D)) ?_ _ fun x hx => Mf_nbr H xa xb xc E R hx
      rcases t2 k l with rfl | rfl
      exacts [h2, h3]
    have := key 0
    have := key 1
    omega
  · have := cM 0
    have := cM 1
    have := R.wide 0
    have := R.wide 1
    omega
  · exact cut9 H E hD

end

end ReflMap
