import ReflMap.Inst
import OverlapDense.Strong

/-! The tree of hexagons and the Hamilton cycle, if `D ∩ aDa = {1, r}`. -/

namespace ReflMap

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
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
include H I xa xb xc E R

/-- A usable hexagon is not one of the changed ones. -/
lemma us_ne {t : Hx a b} (ht : Us (trh a b D) (bagC a b c D g i neg) t) (k : ZMod 2) {l : ℕ}
    (hl : l ≤ i k + 1) : t ≠ hx a b (g k * (c * b) ^ l) := by
  rintro rfl
  by_cases h : 0 < l ∧ l ≤ i k
  · exact expl H I xa xb xc E R h.1 h.2 ht
  -- the hexagon contains `P₀` and `P₁`
  have h2 : (g (k + 1) : G ⧸ D) ∈ trh a b D (hx a b (g k * (c * b) ^ l)) := by
    refine (mem_hx H xb xc E).2 (Or.inr ?_)
    rcases (by omega : l = 0 ∨ l = i k + 1) with rfl | rfl
    · by_cases hk : neg k
      · exact ⟨true, (prev_n H R hk).1.symm⟩
      · exact ⟨false, (prev_p H R hk).symm⟩
    · by_cases hk : neg k
      · exact ⟨false, (next_n H R hk).symm⟩
      · exact ⟨true, (next_p H R hk).symm⟩
  refine pne H R k (ht _ h2 _ (P_on H I xa xb xc E R k l) ?_)
  exact (bagC_on H I xa xb xc E R (Or.inl ⟨k, rfl⟩)).2 (Or.inl ⟨k + 1, rfl⟩)

lemma us_free {e : G} (ht : Us (trh a b D) (bagC a b c D g i neg) (hx a b e)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  intro x hx0
  rw [hx_iff H] at hx0
  refine ShortChains.col_a ?_ ?_
  · rintro ⟨k, l, hl, rfl | rfl⟩
    · exact us_ne H I xa xb xc E R ht k (by omega) hx0.symm
    · rw [← pow_b H, hx_b H] at hx0
      exact us_ne H I xa xb xc E R ht k (l := l + 1) (by omega) hx0.symm
  · rintro ⟨u, hu, h⟩
    have h3 : hx a b u = hx a b e := by
      rcases h with rfl | rfl
      · exact hx0
      · rwa [hx_b H] at hx0
    rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
    · rw [nxt, hx_a H, hx_b H] at h3
      exact us_ne H I xa xb xc E R ht k le_rfl h3.symm
    · exact us_ne H I xa xb xc E R ht k (by omega) (h3.symm.trans h4)

/-- **One cycle.** -/
theorem one_cycle {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (h8 : 800 ≤ orderOf (c * b)) (hm : 8 * (L * L) + 192 * L + 352 ≤ orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D)))
    (h : 4 * i 0 + 8 * L + 51 ≤ 2 * orderOf (c * b) ∨
      Odd (orderOf (c * b)) ∧ 11 * (L * L) + 206 * L + 270 ≤ orderOf (c * b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have HS := toSys H I xa xb xc E R hL hD h8 hm
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := ReflMap.exists_forest HS (by convert hodd) (by
    rcases h with h | ⟨h1, h2⟩
    · left
      rw [card_Mf H xa xb xc E R, card_Mf H xa xb xc E R]
      have := R.si 0
      rw [zero_add] at this
      omega
    · exact Or.inr ⟨fun A p _ => odd_par H xb xc E h1 A p, h2⟩)
  have hrep : ∀ t : TU (trh a b D) (bagC a b c D g i neg), hx a b t.1.out = t.1 :=
    fun t => QuotientGroup.out_eq' t.1
  have hus : ∀ t : TU (trh a b D) (bagC a b c D g i neg), ∀ x, hx a b x = t.1 →
      cyl a b c g i neg x = bagC a b c D g i neg (x : G ⧸ D) := fun t x hx' =>
    cyl_bag H I xa xb xc E R fun k j h0 hj h =>
      us_ne H I xa xb xc E R t.2 k (by omega) (hx'.symm.trans h)
  suffices hs : (∀ e ∈ S.image fun t => t.1.out, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) (S.image fun t => t.1.out) ∧
      2 * (S.image fun t => t.1.out).card + 1 ≤ Fintype.card (Cyl a b c g i neg) by
    obtain ⟨col, hdone⟩ := OverlapDense.done_of_tree (v := cyl a b c g i neg) (S := S.image fun t => t.1.out)
      H.toHex I (ShortChains.col0_valid H (cv H xb xc E R)) (fun z => z.exists_rep)
      (fun x y => cyl_eq) hs.1 hs.2.1 hs.2.2
    exact ⟨col, hdone.valid, hdone.one⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact us_free H I xa xb xc E R (by rw [hrep]; exact t.2)
  · -- the tree joins all cycles
    intro Q hQ
    have h1 : classes (joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ t.1.out (mem_image_of_mem _ he)
      have key : ∀ x ∈ ta (trh a b D) (bagC a b c D g i neg) t, Q (cyl a b c g i neg t.1.out) x := by
        intro x hx'
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
        rw [← hrep t, trh_hx H] at hp
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · rw [hus t _ (hrep t)]
        · rw [← hus t _ ((hx_a H _).trans (hrep t))]; exact q1
        · rw [← hus t _ ((hx_a H _).trans ((hx_b H _).trans (hrep t)))]; exact q2
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · have := card_image_le (s := S) (f := fun t => t.1.out)
    have h5 : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by convert hc
    omega

end

section
variable [Finite G]
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H xa xb xc E

/-- The curve, with its turn. -/
theorem exists_ring' : ∃ (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop),
    Ring a b c D χ g i neg ∧ (i 0 + 1 = n ∨ i 0 + 1 + n = orderOf (c * b)) := by
  have hn := E.nm
  have h0 := E.n0
  have h2 := E.n2
  have e1 : a * r * (a * r) = 1 := by
    rw [mul_assoc, ← mul_assoc r, ← E.com, mul_assoc a r r, E.sq, mul_one, H.a2]
  let g : ZMod 2 → G := fun k => if k = 0 then 1 else a * r
  have g0 : g 0 = 1 := rfl
  have g1 : g 1 = a * r := rfl
  have hs : ∀ k, a * r * g k = g (k + 1) := by
    intro k
    rcases t2 0 k with rfl | rfl
    · rw [g0, mul_one]; rfl
    · exact e1
  have two : 2 ≤ orderOf (c * b) := by omega
  have hB : Bas a b c D χ 2 g (fun _ => n - 1) (fun _ => False) := by
    refine ⟨by norm_num, fun k => ?_, fun _ => by omega, fun k _ => ?_, fun _ h => h.elim,
      fun k l h => ?_⟩
    · rcases t2 0 k with rfl | rfl
      · exact map_one χ
      · change χ (a * r) = 1
        rw [map_mul, xa, E.sg]; decide
    · rw [← hs, nxt, show n - 1 + 1 = n by omega, mul_assoc (g k), ← E.eq]
      rcases t2 0 k with rfl | rfl
      · rw [g0, one_mul, mul_one, E.com]
      · change a * r * (a * r) = a * r * r * a
        rw [e1, mul_assoc a, E.sq, mul_one, H.a2]
    · have key : (g 0 : G ⧸ D) ≠ g 1 := by
        rw [g0, g1, QuotientGroup.mk_mul_of_mem _ E.mem]
        have := H.ne1 1
        rwa [one_mul] at this
      rcases t2 k l with rfl | rfl
      · rfl
      · rcases t2 0 k with rfl | rfl
        · exact absurd h key
        · exact absurd h.symm key
  rcases Nat.lt_or_ge (2 * n) (orderOf (c * b)) with h3 | h3
  · refine ⟨g, _, _, ⟨hB, fun _ => by omega, fun k j j' hj hj' h => ?_, ⟨_, hs⟩, fun _ => rfl,
      fun _ => Iff.rfl⟩, Or.inl (by omega)⟩
    have := E.flip H xb xc (by omega) (by omega) h
    exact Or.inr ⟨id, by omega, by omega⟩
  · refine ⟨_, _, _, ⟨hB.rev H xb xc, fun _ => by omega, fun k j j' hj hj' h => ?_,
      ⟨a * r, fun k => ?_⟩, fun _ => rfl, fun _ => Iff.rfl⟩, Or.inr (by omega)⟩
    · have := E.flip H xb xc (by omega) (by omega) h
      exact Or.inl ⟨id, by omega, by omega⟩
    · rw [← mul_assoc, hs]
      congr 2
      revert k; decide

end

end ReflMap
