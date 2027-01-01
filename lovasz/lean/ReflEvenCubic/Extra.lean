import ReflEvenCubic.Seven
import ReflEvenCubic.Geo
import ReflCubic.Inst4

/-! If `4 ∣ |bc|`, `|bc| ≥ 22`, half of `|bc|` is not a period, `n` is prime to `|bc|` and there are at most four common neighbours, then
there are not exactly `3|bc| - 12` points. -/

namespace ReflEvenCubic

set_option linter.unusedSectionVars false

open ReflCubic
open HardCase hiding pt
open OddOrders hiding pt
open PathTheorem CoreLoop ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ReflMap (nb_symm)
open ReflShift (Per)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

section
variable [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H xa xb xc E

lemma nb_neg {y : G} {e : ℤ} (h : Nb a D (pt a b c D y 0) (pt a b c D y e)) :
    Nb a D (pt a b c D y 0) (pt a b c D y (-e)) := by
  have := nb_shift' H xa xb xc E (-e) h
  rw [add_zero, neg_add_cancel] at this
  exact nb_symm H this

lemma sol_congr {e f : ℤ} (h : ReflDense.Sol (c * b) (a * r) e) (hd : (orderOf (c * b) : ℤ) ∣ f - e) :
    ReflDense.Sol (c * b) (a * r) f := by
  have e1 : (c * b) ^ f = (c * b) ^ e := (zp H xa xb xc E).2 hd
  have e2 : (c * b) ^ (-f) = (c * b) ^ (-e) := by rw [zpow_neg, zpow_neg, e1]
  unfold ReflDense.Sol at h ⊢
  rw [e1, e2]; exact h

/-- Twice the difference of two solutions. -/
lemma half_eq' (hper : Even (orderOf (c * b)) → ¬ Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ)) {e f : ℤ}
    (he : Even (orderOf (c * b))) (h0 : ReflDense.Sol (c * b) (a * r) f) (h : ReflDense.Sol (c * b) (a * r) e)
    (h2 : (orderOf (c * b) : ℤ) ∣ 2 * (e - f)) : (orderOf (c * b) : ℤ) ∣ e - f := by
  have hp := hper he
  obtain ⟨M, hM⟩ := he
  have e1 : orderOf (c * b) / 2 = M := by omega
  rw [e1] at hp
  obtain ⟨t, ht⟩ := id h2
  have ht' : e - f = M * t := by rw [hM] at ht; push_cast at ht; linarith
  rcases Int.even_or_odd' t with ⟨u, rfl | rfl⟩
  · exact ⟨u, by rw [ht', hM]; push_cast; ring⟩
  refine absurd ?_ hp
  refine ReflShift.per_of_three (E.xx H) h0 (g := M) ?_ ?_
  · exact sol_congr H xa xb xc E h ⟨-u, by rw [hM]; push_cast; linear_combination -ht'⟩
  · exact sol_congr H xa xb xc E h0 ⟨1, by rw [hM]; push_cast; ring⟩

/-- No solution is three times another one. -/
lemma not_three (hper : Even (orderOf (c * b)) → ¬ Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ))
    (h4 : 4 ∣ orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b))) {e f : ℤ}
    (h : ReflDense.Sol (c * b) (a * r) e) (h' : ReflDense.Sol (c * b) (a * r) f)
    (hq : (orderOf (c * b) : ℤ) ∣ f - 3 * e) (hen : ∃ t : ℤ, (orderOf (c * b) : ℤ) ∣ 2 * n - t * (2 * e)) : False := by
  have xx := E.xx H
  obtain ⟨g, g0, gm, hg⟩ := ReflShift.exists_period xx (orderOf_pos (c * b)).ne' (pow_orderOf_eq_one (c * b))
  have p1 : Per (c * b) (a * r) (2 * e) := by
    refine ReflShift.per_of_three xx (h.neg xx) (g := 2 * e) ?_ ?_
    · rw [show -e + 2 * e = e by ring]; exact h
    · refine sol_congr H xa xb xc E h' ?_
      rw [← dvd_neg]; convert hq using 1; ring
  have gmz : (g : ℤ) ∣ orderOf (c * b) := Int.natCast_dvd_natCast.2 gm
  have h1 := (hg _).1 p1
  obtain ⟨t, ht⟩ := hen
  have h2 : (g : ℤ) ∣ 2 * n := by
    have := dvd_add (gmz.trans ht) (h1.mul_left t)
    rwa [sub_add_cancel] at this
  have h3 : g ∣ 2 * n := by exact_mod_cast h2
  have h5 : g ∣ 2 := (Nat.Coprime.coprime_dvd_right gm hn).symm.dvd_of_dvd_mul_right h3
  refine hper ((by norm_num : 2 ∣ 4).trans h4 |> even_iff_two_dvd.2) ((hg _).2 (Int.natCast_dvd_natCast.2 (h5.trans ?_)))
  obtain ⟨k, hk⟩ := h4
  exact ⟨k, by omega⟩

end

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H xa xb xc E

/-- A neighbour of the point 1 has a number. -/
lemma exists_num {u : G ⧸ D} (h : Nb a D ((1 : G) : G ⧸ D) u) : ∃ e : ℤ, u = pt a b c D 1 e := by
  obtain ⟨y, h1, rfl⟩ := h
  have h2 : y ∈ D := by
    have := QuotientGroup.eq.1 h1.symm; simpa using this
  obtain ⟨z, hz | hz⟩ := E.form H h2
  · exact ⟨z, by rw [pt, one_mul, ← hz]⟩
  · refine ⟨z, ?_⟩
    rw [pt, one_mul, hz, mul_assoc, ← E.com, ← mul_assoc]
    exact QuotientGroup.mk_mul_of_mem _ E.mem

include I

theorem not_twelve (hD : Nat.card D = 2 * orderOf (c * b)) (hn : Nat.Coprime n (orderOf (c * b))) (hL : ColCommon a D 4)
    (h4 : 4 ∣ orderOf (c * b)) (h22 : 22 ≤ orderOf (c * b))
    (hper : Even (orderOf (c * b)) → ¬ Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ)) :
    Nat.card (G ⧸ D) + 12 ≠ 3 * orderOf (c * b) := by
  intro hv
  have M := toMap H I xa xb xc E hD hn
  have hm2 : Even (orderOf (c * b)) := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 4).trans h4)
  have nbI : ∀ {p q}, q ∈ nbs (trh a b D) p ↔ Nb a D p q := fun {p q} => mem_nbs_iff H I xa xb xc E
  have hL' : ∀ p q, q ∈ nbs (trh a b D) p → (nbs (trh a b D) p ∩ nbs (trh a b D) q).card ≤ 4 := by
    intro p q h
    refine le_trans ?_ (hL p q (nbI.1 h))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun s hs => ?_) (Set.toFinite _)
    obtain ⟨h3, h4⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hs)
    exact ⟨nbI.1 h3, nbI.1 h4⟩
  -- solutions
  let S : ℤ → Prop := fun e => Nb a D (pt a b c D 1 0) (pt a b c D 1 e)
  have Ss : ∀ {e}, S e → ReflDense.Sol (c * b) (a * r) e := fun h => sol_nb H xa xb xc E h
  have Sn : S n := nb_n H xa xb xc E 1
  have Sm : ∀ {e}, S e → S (-e) := fun h => nb_neg H xa xb xc E h
  have hpt : ∀ {e f : ℤ}, pt a b c D 1 e = pt a b c D 1 f ↔ (orderOf (c * b) : ℤ) ∣ e - f := fun {e f} =>
    ⟨fun h => (zp H xa xb xc E).1 (pt_inj H xa xb xc E h), fun h => pt_congr H xa xb xc E ((zp H xa xb xc E).2 h)⟩
  have irr : ∀ p, ¬ Nb a D p p := fun p h => (mem_nbs.1 (nbI.2 h)).1 rfl
  have cop : ∀ q : ℤ, 0 < q → q < 15 → ¬ (orderOf (c * b) : ℤ) ∣ q * n := fun q h0 h1 h => by
    have h3 : (orderOf (c * b) : ℤ) ∣ q := (Nat.isCoprime_iff_coprime.2 hn).symm.dvd_of_dvd_mul_right h
    have := Int.le_of_dvd h0 h3
    omega
  -- four common neighbours of `1` and `pt 1 0`
  have hcard : 4 ≤ (nbs (trh a b D) ((1 : G) : G ⧸ D) ∩ nbs (trh a b D) (pt a b c D 1 0)).card := by
    have a1 := Finset.card_union_add_card_inter (nbs (trh a b D) ((1 : G) : G ⧸ D)) (nbs (trh a b D) (pt a b c D 1 0))
    have a2 := Finset.card_union_add_card_inter
      (nbs (trh a b D) ((1 : G) : G ⧸ D) ∪ nbs (trh a b D) (pt a b c D 1 0)) (nbs (trh a b D) (pt a b c D 1 n))
    have a3 : ((nbs (trh a b D) ((1 : G) : G ⧸ D) ∪ nbs (trh a b D) (pt a b c D 1 0)) ∩
        nbs (trh a b D) (pt a b c D 1 n)).card ≤ 4 + 4 := by
      rw [Finset.union_inter_distrib_right]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hL' _ _ (nbI.2 (nb_pt H xa xb xc E 1 n))) (hL' _ _ (nbI.2 Sn)))
    have a4 := Finset.card_le_univ ((nbs (trh a b D) ((1 : G) : G ⧸ D) ∪ nbs (trh a b D) (pt a b c D 1 0)) ∪
      nbs (trh a b D) (pt a b c D 1 n))
    rw [M.card_nbs, M.card_nbs] at a1
    rw [M.card_nbs] at a2
    rw [Nat.card_eq_fintype_card] at hv
    omega
  -- a second solution
  obtain ⟨e, Se, e1, e2, e3⟩ : ∃ e, S e ∧ ¬ (orderOf (c * b) : ℤ) ∣ e - n ∧ ¬ (orderOf (c * b) : ℤ) ∣ e + n ∧
      ¬ (orderOf (c * b) : ℤ) ∣ 2 * e := by
    have h1 : ∀ u ∈ nbs (trh a b D) ((1 : G) : G ⧸ D) ∩ nbs (trh a b D) (pt a b c D 1 0), ∃ e, u = pt a b c D 1 e ∧ S e := by
      intro u hu
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hu
      obtain ⟨e, rfl⟩ := exists_num H xa xb xc E (nbI.1 h1)
      exact ⟨e, rfl, nbI.1 h2⟩
    have h2 : 1 < (((nbs (trh a b D) ((1 : G) : G ⧸ D) ∩ nbs (trh a b D) (pt a b c D 1 0)).erase (pt a b c D 1 n)).erase
        (pt a b c D 1 (-n))).card := by
      have b1 := Finset.pred_card_le_card_erase (s := nbs (trh a b D) ((1 : G) : G ⧸ D) ∩ nbs (trh a b D) (pt a b c D 1 0))
        (a := pt a b c D 1 n)
      have b2 := Finset.pred_card_le_card_erase (s := (nbs (trh a b D) ((1 : G) : G ⧸ D) ∩
        nbs (trh a b D) (pt a b c D 1 0)).erase (pt a b c D 1 n)) (a := pt a b c D 1 (-n))
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
    simp only [Finset.mem_erase] at hu hv
    obtain ⟨e, rfl, Se⟩ := h1 u hu.2.2
    obtain ⟨f, rfl, Sf⟩ := h1 v hv.2.2
    have k1 := mt hpt.2 hu.2.1
    have k2 := mt hpt.2 hu.1
    have k3 := mt hpt.2 hv.2.1
    have k4 := mt hpt.2 hv.1
    rw [sub_neg_eq_add] at k2 k4
    by_cases h : (orderOf (c * b) : ℤ) ∣ 2 * e
    · refine ⟨f, Sf, k3, k4, fun h' => huv (hpt.2 ?_)⟩
      exact half_eq' H xa xb xc E hper hm2 (Ss Sf) (Ss Se) (by rw [mul_sub]; exact dvd_sub h h')
    · exact ⟨e, Se, k1, k2, h⟩
  have h1 : ¬ (orderOf (c * b) : ℤ) ∣ 2 * (e - n) := fun h => e1 (half_eq' H xa xb xc E hper hm2 (Ss Sn) (Ss Se) h)
  have h2 : ¬ (orderOf (c * b) : ℤ) ∣ 2 * (e + n) := fun h => e2 (by
    have := half_eq' H xa xb xc E hper hm2 (Ss (Sm Sn)) (Ss Se) (by rwa [sub_neg_eq_add])
    rwa [sub_neg_eq_add] at this)
  have t1 : ¬ (orderOf (c * b) : ℤ) ∣ e - 3 * n := fun h =>
    not_three H xa xb xc E hper h4 hn (Ss Sn) (Ss Se) h ⟨1, by simp⟩
  have t2 : ¬ (orderOf (c * b) : ℤ) ∣ e + 3 * n := fun h =>
    not_three H xa xb xc E hper h4 hn (Ss Sn) (Ss (Sm Se)) (by rw [← dvd_neg]; convert h using 1; ring) ⟨1, by simp⟩
  have t3 : ¬ (orderOf (c * b) : ℤ) ∣ n - 3 * e := fun h =>
    not_three H xa xb xc E hper h4 hn (Ss Se) (Ss Sn) h ⟨3, by convert h.mul_left 2 using 1; ring⟩
  have t4 : ¬ (orderOf (c * b) : ℤ) ∣ n + 3 * e := fun h =>
    not_three H xa xb xc E hper h4 hn (Ss Se) (Ss (Sm Sn)) (by rw [← dvd_neg]; convert h using 1; ring)
      ⟨-3, by convert h.mul_left 2 using 1; ring⟩
  have neg : ∀ {x y : ℤ}, x = -y → ¬ (orderOf (c * b) : ℤ) ∣ y → ¬ (orderOf (c * b) : ℤ) ∣ x := fun h h' h3 =>
    h' (by rw [h, dvd_neg] at h3; exact h3)
  have n2 := cop 2 (by norm_num) (by norm_num)
  have n4 := cop 4 (by norm_num) (by norm_num)
  have ne : ∀ {x y z : ℤ}, ¬ (orderOf (c * b) : ℤ) ∣ z → (x - y = z ∨ x - y = -z) → pt a b c D 1 x ≠ pt a b c D 1 y := by
    intro x y z h h' h3
    have h3 := hpt.1 h3
    rcases h' with h' | h' <;> rw [h'] at h3
    exacts [h h3, h ((dvd_neg).1 h3)]
  refine no_seven M h22 hL' (by rw [← Nat.card_eq_fintype_card]; exact hv) (pt a b c D 1 0)
    ({pt a b c D 1 (2 * n), pt a b c D 1 (-(2 * n)), pt a b c D 1 (n + e), pt a b c D 1 (-(n + e)), pt a b c D 1 (n - e),
      pt a b c D 1 (e - n), pt a b c D 1 (2 * e)} : Finset (G ⧸ D)) ?_ ?_ ?_
  · refine le_of_eq ?_
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (ne e2 (Or.inr (by ring)))]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ⟨ne h1 (Or.inr (by ring)), ne t3 (Or.inl (by ring))⟩
    · exact ⟨ne n2 (Or.inr (by ring)), ne e3 (Or.inr (by ring)), ne t4 (Or.inr (by ring))⟩
    · exact ⟨ne h2 (Or.inl (by ring)), ne e3 (Or.inl (by ring)), ne n2 (Or.inl (by ring)), ne e1 (Or.inr (by ring))⟩
    · exact ⟨ne t2 (Or.inr (by ring)), ne e1 (Or.inl (by ring)), ne t1 (Or.inl (by ring)), ne e2 (Or.inr (by ring)),
        ne h2 (Or.inr (by ring))⟩
    · exact ⟨ne n4 (Or.inl (by ring)), ne e1 (Or.inr (by ring)), ne t2 (Or.inl (by ring)), ne e2 (Or.inl (by ring)),
        ne t1 (Or.inr (by ring)), ne h1 (Or.inr (by ring))⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne n2 (Or.inr (by ring)), ne n2 (Or.inl (by ring)), ne e2 (Or.inr (by ring)), ne e2 (Or.inl (by ring)),
      ne e1 (Or.inl (by ring)), ne e1 (Or.inr (by ring)), ne e3 (Or.inr (by ring))⟩
  · have key : ∀ s t, S s → S t → ∃ p q, q ∈ nbs (trh a b D) p ∧ p ∈ nbs (trh a b D) (pt a b c D 1 0) ∧
        q ∈ nbs (trh a b D) (pt a b c D 1 0) ∧ p ∈ nbs (trh a b D) (pt a b c D 1 (s + t)) ∧
        q ∈ nbs (trh a b D) (pt a b c D 1 (s + t)) := by
      intro s t hs ht
      refine ⟨((1 : G) : G ⧸ D), pt a b c D 1 s, nbI.2 (nb_pt H xa xb xc E 1 s), nbI.2 (nb_symm H (nb_pt H xa xb xc E 1 0)),
        nbI.2 hs, nbI.2 (nb_symm H (nb_pt H xa xb xc E 1 _)), nbI.2 (nb_symm H ?_)⟩
      have := nb_shift' H xa xb xc E s ht
      rwa [add_zero] at this
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [two_mul]; exact key _ _ Sn Sn
    · rw [two_mul, neg_add]; exact key _ _ (Sm Sn) (Sm Sn)
    · exact key _ _ Sn Se
    · rw [neg_add]; exact key _ _ (Sm Sn) (Sm Se)
    · rw [sub_eq_add_neg]; exact key _ _ Sn (Sm Se)
    · rw [sub_eq_add_neg]; exact key _ _ Se (Sm Sn)
    · rw [two_mul]; exact key _ _ Se Se

end

end ReflEvenCubic
