import FaceCycles.Merged

/-! One more than a failure (`lovasz/FACE_CYCLES.md`, 4.5): impossible if all single points on an unblocked triple with
a point of `S` lie in one odd block with `S`. -/

namespace FaceCycles

open Finset HardCase
open Classical

namespace Bad
variable {V : Type*} [Fintype V] {d : ℕ} {U : Umb V d} {S : Finset V} {P : Type*} [Fintype P] {N : Bad U S P}
open Umb

/-- the neighbours of `s` outside `S` for which both triples have their third point in `S` -/
noncomputable def wb (U : Umb V d) (S : Finset V) (s : V) : Finset V :=
  (U.nb s).filter fun w => w ∉ S ∧ ∀ z, U.L s w z → z ∈ S

/-- a single point next to `s ∈ S` is in `wb`, or it is good -/
lemma good_or {s w : V} (hw : w ∈ U.nb s) (hwS : w ∉ S) : w ∈ wb U S s ∨ ∃ v, v ∉ S ∧ U.L s w v := by
  by_cases h : ∀ z, U.L s w z → z ∈ S
  · exact Or.inl (mem_filter.2 ⟨hw, hwS, h⟩)
  · push Not at h
    obtain ⟨v, h1, h2⟩ := h
    exact Or.inr ⟨v, h2, h1⟩

/-- **4.5 of `lovasz/FACE_CYCLES.md`.** `Q` is an odd block with the special part, or the special part alone. -/
theorem no_half (hd : 8 ≤ d) (hne : S.Nonempty) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y))
    (h2 : ∑ s ∈ S, (U.nb s ∩ S).card < 2 * d) (h3 : ∑ s ∈ S, (wb U S s).card < d)
    (h4 : ∀ s ∈ S, ∀ w ∈ wb U S s, ∀ y ∈ U.nb w, ∀ y' ∈ U.nb w, U.u w y = U.u w y')
    (hcnt : N.Cnt 3) {Q : Finset P} (hQo : N.o ∈ Q) (hQ1 : Q.card % 2 = 1) (hQ : Q ∈ N.𝓑 ∨ Q = {N.o})
    (hg : ∀ s ∈ S, ∀ w v, U.L s w v → w ∉ S → v ∉ S → N.Sg w → N.π w ∈ Q) : False := by
  have ho := two_o (N := N) hd hne h1
  have hS0 : ∀ {w}, N.Sg w → N.π w ≠ N.o := fun {w} hw e => by unfold Sg at hw; rw [e] at hw; omega
  have hSS : ∀ {w}, N.Sg w → w ∉ S := fun hw h => hS0 hw (N.hS _ h)
  have hact : ∀ w ∈ N.act Q, N.π w ∈ Q.erase N.o := fun w hw => mem_erase.2 ⟨hS0 (act_sg hw), act_B hw⟩
  have hQn : N.net Q ≤ (N.act Q).card - (Q.card - 1) := by
    have e1 : (N.act Q).card = (N.I0 Q).card + (N.W Q).card := by
      rcases hQ with h | h
      · exact (I0_W h).symm
      · have : N.act Q = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => by
          have := hact w hw
          rw [h] at this; simp at this
        simp [I0, W, this]
    have e2 : wt Q.card + 1 = Q.card := by unfold wt; omega
    have e2 : (wt Q.card + 1 : ℚ) = Q.card := by exact_mod_cast e2
    have e3 : (0 : ℚ) ≤ (N.W Q).card := by positivity
    rw [net, e1]; push_cast; linarith
  have hcard : (N.act Q).card ≤ Q.card - 1 := by
    rw [act_parts, ← card_erase_of_mem hQo]
    exact card_le_card (image_subset_iff.2 hact)
  have hQ0 : 0 < Q.card := card_pos.2 ⟨_, hQo⟩
  have hnet0 : N.net Q ≤ 0 := by
    have : ((N.act Q).card : ℚ) + 1 ≤ Q.card := by exact_mod_cast (by omega : (N.act Q).card + 1 ≤ Q.card)
    linarith
  by_cases hK : ∀ s ∈ S, ∀ w v, U.L s w v → w ∉ S → v ∉ S → N.Sg w → w ∈ N.act Q
  swap
  · -- a good point that is not active: `Q` costs less than `-1`
    push Not at hK
    obtain ⟨s, hs, w, v, hl, hw, hv, hsg, hna⟩ := hK
    have hwQ := hg s hs w v hl hw hv hsg
    have hQB : Q ∈ N.𝓑 := hQ.resolve_right fun h => by
      rw [h, mem_singleton] at hwQ; exact hS0 hsg hwQ
    refine no_bad' hd hne h1 h2 hcnt (δ := 1) ?_ (by norm_num)
    have h5 : (N.act Q).card + 1 ≤ Q.card - 1 := by
      rw [act_parts, ← card_erase_of_mem hQo, ← card_insert_of_notMem (a := N.π w)]
      · exact card_le_card (insert_subset (mem_erase.2 ⟨hS0 hsg, hwQ⟩) (image_subset_iff.2 hact))
      · intro h
        obtain ⟨x, hx, e⟩ := mem_image.1 h
        exact hna (sg_eq hsg e ▸ hx)
    have h6 : N.net Q ≤ -1 := by
      have : ((N.act Q).card : ℚ) + 2 ≤ Q.card := by exact_mod_cast (by omega : (N.act Q).card + 2 ≤ Q.card)
      linarith
    rw [← sum_erase_add _ _ hQB, It, sum_filter, ← sum_erase_add _ _ hQB, ite_eq_right (by linarith)]
    have : ∑ B ∈ N.𝓑.erase Q, N.net B ≤ ∑ B ∈ N.𝓑.erase Q, if 0 < N.net B then N.net B else 0 :=
      sum_le_sum fun B _ => by split_ifs <;> linarith
    linarith
  -- a point of `S` meets items only in `wb`
  have hit : ∀ s ∈ S, ∀ w ∈ U.nb s, N.Sg w → (N.β w = 0 ∨ ∃ B ∈ N.It, w ∈ N.act B ∧ (N.β w = 1 ∨ N.o ∈ B)) →
      w ∈ wb U S s := fun s hs w hw hsg h => by
    refine (good_or hw (hSS hsg)).resolve_right fun ⟨v, hv, hl⟩ => ?_
    have h5 := hK s hs w v hl (hSS hsg) hv hsg
    have hQB : Q ∈ N.𝓑 := hQ.resolve_right fun h => by
      have := act_B h5
      rw [h, mem_singleton] at this; exact hS0 hsg this
    rcases h with h | ⟨B, hB, h6, h⟩
    · have := beta_pos hQB h5; omega
    · obtain ⟨hB, hn⟩ := mem_filter.1 hB
      have : B = Q := by
        rcases h with h | h
        · exact beta_one h hB hQB h6 h5
        · exact N.inter hB hQB (hS0 hsg) (act_B h6) h (act_B h5) hQo
      rw [this] at hn; linarith
  refine core hd ho hcnt (δ := 0) (by rw [add_zero]; exact net_It) (Or.inr fun B hB hall => ?_) ?_
  · obtain ⟨s, hs⟩ := hne
    obtain ⟨t, ht, hst⟩ := hall s fun h => hSS (act_sg (I0_act h)) hs
    have hsg := act_sg (I0_act ht)
    have key : ∀ s ∈ S, s ∈ U.nb t → t ∈ wb U S s := fun s hs hst =>
      hit s hs t (nb_symm hst) hsg (Or.inr ⟨B, hB, I0_act ht, Or.inl (I0_one ht)⟩)
    have hu := h4 s hs t (key s hs hst)
    have h5 := um_conn (U := U) S (mem_um.2 ⟨hst, rfl⟩) hs fun y hy z hl hyS =>
      (mem_filter.1 (key y hyS (mem_um.1 hy).1)).2.2 z (U.sym (U.rot hl))
    obtain ⟨-, y, z, hl, -, -, -, h6⟩ := mem_act.1 (I0_act ht)
    refine h6 ?_
    rw [N.hS y (h5 (mem_um.2 ⟨nb_left hl, hu y (nb_left hl) s hst⟩)),
      N.hS z (h5 (mem_um.2 ⟨nb_right hl, hu z (nb_right hl) s hst⟩))]
  · -- what the special part pays
    set Y := univ.filter fun x => N.π x = N.o with hY
    have hSY : S ⊆ Y := fun s hs => mem_filter.2 ⟨mem_univ _, N.hS s hs⟩
    have e1 : (Y \ S).card + S.card = N.sz N.o := card_sdiff_add_card_eq_card hSY
    have a1 : ∑ s ∈ S, N.C s ≤ ∑ s ∈ S, 2 * (wb U S s).card := by
      refine sum_le_sum fun s hs => ?_
      have b1 : ∀ B, (N.enB B s).card = 0 := fun B => by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨-, ⟨y, hy⟩, h⟩ := mem_filter.1 (mem_filter.1 hi).1
        obtain ⟨y', hy', h'⟩ := h1 s hs y (mem_um.1 hy).1
        rw [(mem_um.1 hy).2] at h'
        exact hSS (h y' h') hy'
      have b2 : N.C s = (N.It.biUnion fun B => N.prB B s).card +
          (N.Z0.biUnion fun w => (N.pr s).filter fun p => p.1 = w).card := by
        rw [card_biUnion, card_biUnion, C]
        · simp only [ch, b1, ch0, mul_zero, add_zero]
        · intro w _ w' _ hne
          exact disjoint_left.2 fun p h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)
        · intro B hB C hC hne
          exact prB_disj (mem_filter.1 hB).1 (mem_filter.1 hC).1 hne
      rw [b2, ← card_union_of_disjoint]
      · refine le_trans (card_le_card fun p hp => ?_) ((lv_le (U := U) s (wb U S s) univ).trans
          (Nat.mul_le_mul_left 2 (card_le_card inter_subset_left)))
        rcases mem_union.1 hp with hp | hp
        · obtain ⟨B, hB, hp⟩ := mem_biUnion.1 hp
          obtain ⟨c1, c2, c3⟩ := mem_filter.1 hp
          obtain ⟨c4, c5, -⟩ := mem_pr.1 c1
          rw [N.hS s hs] at c3
          exact mem_filter.2 ⟨mem_univ _, c4, hit s hs _ (nb_left c4) c5 (Or.inr ⟨B, hB, c2, c3⟩), mem_univ _⟩
        · obtain ⟨w, hw, hp⟩ := mem_biUnion.1 hp
          obtain ⟨c1, rfl⟩ := mem_filter.1 hp
          obtain ⟨c4, c5, -⟩ := mem_pr.1 c1
          exact mem_filter.2 ⟨mem_univ _, c4, hit s hs _ (nb_left c4) c5 (Or.inl (mem_filter.1 hw).2.2), mem_univ _⟩
      · refine disjoint_left.2 fun p h h' => ?_
        obtain ⟨B, hB, h⟩ := mem_biUnion.1 h
        obtain ⟨w, hw, h'⟩ := mem_biUnion.1 h'
        have := beta_pos (mem_filter.1 hB).1 (mem_filter.1 h).2.1
        rw [(mem_filter.1 h').2, (mem_filter.1 hw).2.2] at this
        omega
    have a2 : ∑ x ∈ Y \ S, N.C x ≤ (Y \ S).card * d := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => (C_le x).trans (pay_le hd fun h => ?_)
      exact hS0 h (mem_filter.1 (mem_sdiff.1 hx).1).2
    rw [← mul_sum] at a1
    have a3 : ∑ x ∈ Y, N.C x < 2 * d + (Y \ S).card * d := by rw [← sum_sdiff hSY]; omega
    have a3 : ((∑ x ∈ Y, N.C x : ℕ) : ℚ) < 2 * d + (Y \ S).card * d := by exact_mod_cast a3
    have e1 : ((Y \ S).card + S.card : ℚ) = N.sz N.o := by exact_mod_cast e1
    rw [← e1]
    have : (0 : ℚ) ≤ (Y \ S).card * d := by positivity
    push_cast
    push_cast at a3
    linarith

end Bad
end FaceCycles
