import AnyBags.Tree
import AnyBags.Group
import ReflMap.Main

/-! The curve through `D` and `aD`, if `D ∩ aDa = {1, r}`: a Hamilton cycle when the turn is at most about a tenth
of `|bc|`, with no condition on common neighbours. -/

namespace AnyBags

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open ReflMap hiding At mem_At Us ta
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

/-- The bags are few points fewer than the points. -/
lemma card_bags : Fintype.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + (2 * i 0 + 3) := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  set bag := bagC a b c D g i neg with hbag
  have hs : Function.Surjective bag := bagC_surj H I xa xb xc E R
  have ex : ∀ z, ∃ p, bag p = z ∧ ((∃ q, bag q = z ∧ Cm a b c D g i q) → Cm a b c D g i p) := fun z => by
    by_cases h : ∃ q, bag q = z ∧ Cm a b c D g i q
    · obtain ⟨q, h1, h2⟩ := h; exact ⟨q, h1, fun _ => h2⟩
    · obtain ⟨p, hp⟩ := hs z; exact ⟨p, hp, fun h' => absurd h' h⟩
  choose ρ h1 h2 using ex
  set A := univ.filter fun p => p ≠ ρ (bag p) with hA
  have h3 : Fintype.card (G ⧸ D) ≤ Fintype.card (Cyl a b c g i neg) + A.card := by
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (G ⧸ D))) fun p => p ≠ ρ (bag p)
    have h5 : (univ.filter fun p => ¬ p ≠ ρ (bag p)).card ≤ Fintype.card (Cyl a b c g i neg) := by
      refine card_le_card_of_injOn bag (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp q hq h => ?_
      have hp := not_not.1 (mem_filter.1 (mem_coe.1 hp)).2
      have hq := not_not.1 (mem_filter.1 (mem_coe.1 hq)).2
      rw [hp, hq, h]
    rw [card_univ] at h4
    have h6 : A.card = (univ.filter fun p => p ≠ ρ (bag p)).card := by rw [hA]
    rw [← h4]
    refine (Nat.add_comm _ _).trans_le (Nat.add_le_add ?_ (le_of_eq ?_))
    · convert h5
    · rw [hA]
  have h4 := card_filter_add_card_filter_not (s := A) fun p => OnC a b c D g i neg p
  have h5 : (A.filter fun p => OnC a b c D g i neg p).card ≤ 3 := by
    have hc := card_C H I xa xb xc E R
    have h0 : OnC a b c D g i neg (g 0 : G ⧸ D) := Or.inl ⟨0, rfl⟩
    have h6 : ρ (bag (g 0 : G ⧸ D)) ∈ Cf a b c D g i neg :=
      mem_Cf.2 ((bagC_on H I xa xb xc E R h0).1 (h1 _))
    have h7 : (A.filter fun p => OnC a b c D g i neg p) ⊆
        (Cf a b c D g i neg).erase (ρ (bag (g 0 : G ⧸ D))) := fun p hp => by
      obtain ⟨h8, h9⟩ := mem_filter.1 hp
      refine mem_erase.2 ⟨?_, mem_Cf.2 h9⟩
      have h10 := (mem_filter.1 h8).2
      rwa [show bag p = bag (g 0 : G ⧸ D) from (bagC_on H I xa xb xc E R h0).2 h9] at h10
    have h8 := card_le_card h7
    rw [card_erase_of_mem h6] at h8; omega
  have h6 : (A.filter fun p => ¬ OnC a b c D g i neg p).card ≤ 2 * i 0 := by
    -- the band between a point and the chosen point of its bag
    have key : ∀ p ∈ A.filter (fun p => ¬ OnC a b c D g i neg p), ∃ e : ZMod 2 × ℕ, (0 < e.2 ∧ e.2 ≤ i e.1) ∧
        ∃ s, p = (nb a b (g e.1 * (c * b) ^ e.2) s : G) ∧
          ρ (bag p) = (nb a b (g e.1 * (c * b) ^ e.2) (!s) : G) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      have hne := (mem_filter.1 hp1).2
      have hB : Bd a b c D g i p (ρ (bag p)) := by
        rcases (ch_iff H I xa xb xc E R hp2).1 (h1 (bag p)) with h | h | ⟨s, hs, h, h'⟩
        · exact absurd h.symm hne
        · exact h
        · have h7 : bag s = bag p := (ch_iff H I xa xb xc E R hp2).2 (Or.inr (Or.inl h))
          exact absurd (h2 _ ⟨s, h7, hs⟩) (no_rg H xa xb xc E R h' hs)
      obtain ⟨k, j, s, h0, hj, h7, h8⟩ := hB
      exact ⟨(k, j), ⟨h0, hj⟩, s, h7, h8⟩
    choose! e he1 he2 using key
    have hcard : ((univ : Finset (ZMod 2)) ×ˢ Finset.Icc 1 (i 0)).card = 2 * i 0 := by
      rw [card_product, card_univ, ZMod.card, Nat.card_Icc, Nat.add_sub_cancel]
    rw [← hcard]
    refine card_le_card_of_injOn e (fun p hp => ?_) fun p hp q hq h => ?_
    · have h7 := he1 p hp
      have h8 : i (e p).1 = i 0 := by
        rcases t2 0 (e p).1 with h | h
        · rw [h]
        · rw [h, R.si]
      exact mem_coe.2 (mem_product.2 ⟨mem_univ _, Finset.mem_Icc.2 ⟨h7.1, by rw [← h8]; exact h7.2⟩⟩)
    · obtain ⟨s, h7, h8⟩ := he2 p hp
      obtain ⟨s', h9, h10⟩ := he2 q hq
      rw [← h] at h9 h10
      by_cases hss : s' = s
      · rw [h7, h9, hss]
      · have e1 : s' = !s := Bool.eq_not.2 hss
        have e2 : q = ρ (bag p) := by rw [h9, e1, h8]
        have e3 : bag q = bag p := by rw [e2]; exact h1 _
        have h11 := (mem_filter.1 (mem_filter.1 hq).1).2
        rw [e3] at h11; exact absurd e2 h11
  omega

/-- **One cycle.** -/
theorem one_cycle (hD : Nat.card D = 2 * orderOf (c * b)) (h100 : 100 ≤ orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) (h : 5 * (2 * i 0 + 3) ≤ orderOf (c * b) + 10) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have hn := nbrs_eq H E hD
  have HT := tri_hx H xb xc hD (by omega)
  rw [hn] at HT
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  have hcard := card_bags H I xa xb xc E R
  rw [Nat.card_eq_fintype_card] at hodd hcard
  obtain ⟨S, hS, hc⟩ : ∃ S : Finset (TU (trh a b D) (bagC a b c D g i neg)),
      IsForest (ReflMap.ta (trh a b D) (bagC a b c D g i neg)) S ∧
        2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) :=
    exists_tree HT (bagC_surj H I xa xb xc E R) hodd h100 (by omega)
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
    have h1 : classes (joinS (ReflMap.ta (trh a b D) (bagC a b c D g i neg)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (ReflMap.ta (trh a b D) (bagC a b c D g i neg)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ t.1.out (mem_image_of_mem _ he)
      have key : ∀ x ∈ ReflMap.ta (trh a b D) (bagC a b c D g i neg) t, Q (cyl a b c g i neg t.1.out) x := by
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

/-- **A reflection near `b` or near `c`.** `D = ⟨b, c⟩`, `r` is a reflection of `D` with `D ∩ aDa = {1, r}` and
`(rb)² ≠ 1`. If `m = |bc| ≥ 100` and `r = (cb)ᵏ b` with `10|k| ≤ m + 5`, there is a Hamilton cycle. The number
`m` may be odd or even. -/
theorem hamilton_cycle_of_near {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1) (h100 : 100 ≤ orderOf (b * c))
    (h : ∃ k : ℤ, r = (c * b) ^ k * b ∧ 10 * |k| ≤ orderOf (b * c) + 5) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ho : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hD : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (c * b) := by rw [card_dihedral I, ho]
  rw [ho] at h100 h
  obtain ⟨n, E⟩ := exists_fl H I xa xb xc hr hrot har hfree h2
  obtain ⟨g, i, neg, R, hi⟩ := exists_ring' H xa xb xc E
  obtain ⟨col, k1, k2⟩ := one_cycle H I xa xb xc E R hD h100 hv (by
    obtain ⟨k, k1, k2⟩ := h
    have e1 : (c * b) ^ (n : ℤ) = (c * b) ^ k := by
      rw [zpow_natCast]; exact mul_right_cancel (E.eq.symm.trans k1)
    have e2 : (orderOf (c * b) : ℤ) ∣ n - k := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, e1, mul_inv_cancel]
    have w := R.wide 0
    have nm := E.nm
    have n0 := E.n0
    have key : (i 0 : ℤ) + 1 ≤ |k| := by
      obtain ⟨t, ht⟩ := e2
      have m0 : (0 : ℤ) < orderOf (c * b) := by omega
      rcases lt_trichotomy t 0 with h | rfl | h
      · have : (orderOf (c * b) : ℤ) * t ≤ orderOf (c * b) * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) m0.le
        rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
      · have : (orderOf (c * b) : ℤ) * 1 ≤ orderOf (c * b) * t :=
          mul_le_mul_of_nonneg_left (by omega) m0.le
        rw [abs_of_nonpos (by omega)]; omega
    omega)
  exact I.hamiltonian k1 k2

end AnyBags
