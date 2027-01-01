import AnyBags.Pay

/-! Few points are joined: the single parts are connected without the joined points. -/

namespace AnyBags

universe u

open Finset HardCase
open Classical

variable {P Q T : Type u} [Fintype P] [Fintype Q] [Fintype T]
variable {tr : T → Finset P} {l d m : ℕ} {π : P → Q} {𝓑 : Finset (Finset Q)}

/-- the joined points -/
noncomputable def jo (π : P → Q) : Finset P := univ.filter fun p => (pt π (π p)).card ≠ 1

lemma jo_le (K : Blk tr π 𝓑) (Y : Q) :
    (jo π).card + (if (pt π Y).card = 1 then 0 else (pt π Y).card) + 2 * Fintype.card Q ≤
      2 * Fintype.card P + if (pt π Y).card = 1 then 0 else 2 := by
  have h1 : (jo π).card = ∑ Z : Q, if (pt π Z).card = 1 then 0 else (pt π Z).card := by
    have : jo π = pts π (univ.filter fun Z => (pt π Z).card ≠ 1) := by ext p; simp [jo, pts]
    rw [this, card_pts, sum_filter]
    exact sum_congr rfl fun Z _ => by split_ifs <;> simp_all
  have h2 : Fintype.card P = ∑ Z : Q, (pt π Z).card := by
    have := card_pts (π := π) univ
    rw [← this, ← card_univ]; exact congrArg card (Finset.ext fun p => by simp [mem_pts])
  have h3 : 2 * Fintype.card Q = ∑ _Z : Q, 2 := by simp [mul_comm]
  rw [h1, h2, h3, mul_sum, ← add_sum_erase _ _ (mem_univ Y), ← add_sum_erase _ _ (mem_univ Y),
    ← add_sum_erase _ _ (mem_univ Y)]
  have h4 : ∑ Z ∈ univ.erase Y, (if (pt π Z).card = 1 then 0 else (pt π Z).card) + ∑ _Z ∈ univ.erase Y, 2 ≤
      ∑ Z ∈ univ.erase Y, 2 * (pt π Z).card := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun Z _ => ?_
    have := K.pt_pos Z
    split_ifs <;> omega
  have := K.pt_pos Y
  split_ifs <;> omega

/-- In a triple with points `p`, `q` in different parts, one of them single. -/
lemma Tri.third (H : Tri tr l d m) {t : T} {p q : P} (hp : p ∈ tr t) (hq : q ∈ tr t) (hne : π p ≠ π q)
    (h1 : (pt π (π q)).card = 1) (h3 : (im tr π t).card ≠ 3) :
    (im tr π t).card = 2 ∧ cn tr π (π p) t = 2 ∧ im tr π t = {π p, π q} := by
  have ip : π p ∈ im tr π t := mem_im.2 ⟨p, hp, rfl⟩
  have iq : π q ∈ im tr π t := mem_im.2 ⟨q, hq, rfl⟩
  have h4 : ({π p, π q} : Finset Q) ⊆ im tr π t := by
    intro Z hZ; simp only [mem_insert, mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption
  have h5 := card_le_card h4
  rw [card_pair hne] at h5
  have h6 : (im tr π t).card ≤ 3 := card_image_le.trans (H.card3 t).le
  have h7 : (im tr π t).card = 2 := by omega
  obtain ⟨Z, hZ, h8, e, h9, h10, h11⟩ := H.cn_two h7 ip
  have h12 : Z = π q := by
    rw [e, mem_insert, mem_singleton] at iq
    exact (iq.resolve_left hne.symm).symm
  have h13 : cn tr π (π q) t ≤ 1 := by
    rw [← h1]; exact card_le_card fun p hp => mem_pt.2 (mem_filter.1 hp).2
  rw [h12] at h9 h11 e
  exact ⟨h7, by omega, e⟩

/-- **A joined part** has a triple with three parts and a single part outside three given ones. -/
lemma Tri.joined (H : Tri tr l d m) (K : Blk tr π 𝓑) (hM : 2 * Fintype.card P + 4 ≤ d + 2 * Fintype.card Q)
    {Y : Q} (hY : (pt π Y).card ≠ 1) (R : Finset Q) (hR : ∀ Z ∈ R, (pt π Z).card = 1) (hR3 : R.card ≤ 3)
    (hB : ∀ B ∈ 𝓑, Y ∈ B → ∀ Z ∈ B, (pt π Z).card = 1 → Z ∈ R) : False := by
  have k0 := K.pt_pos Y
  have h1 := jo_le K Y
  rw [if_neg hY, if_neg hY] at h1
  have hRc : (pts π R).card ≤ 3 := by
    rw [card_pts, sum_congr rfl hR, sum_const, smul_eq_mul, mul_one]; exact hR3
  set U := (jo π ∪ pts π R)ᶜ with hU
  have key : ∀ y ∈ pt π Y, l * (d + 1 - (jo π).card - 3) ≤
      ∑ t, if ((im tr π t).card = 2 ∧ cn tr π Y t = 2) ∧ y ∈ tr t then 1 else 0 := by
    intro y hy
    have hyJ : y ∈ jo π := mem_filter.2 ⟨mem_univ _, by rw [mem_pt.1 hy]; exact hY⟩
    have h2 : d + 1 - (jo π).card - 3 ≤ (nbr tr y ∩ U).card := by
      have h3 := card_inter_add_card_sdiff (nbr tr y) U
      rw [H.card_nbr] at h3
      have h4 : nbr tr y \ U ⊆ (jo π).erase y ∪ pts π R := fun x hx => by
        obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
        have h7 := (mem_nbr.1 h5).1
        rw [hU, mem_compl, not_not] at h6
        simp only [mem_union, mem_erase] at h6 ⊢; tauto
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      rw [card_erase_of_mem hyJ] at h5
      have := card_pos.2 ⟨y, hyJ⟩
      omega
    refine (Nat.mul_le_mul_left l h2).trans ?_
    rw [H.sum_at2, At, sum_filter]
    refine sum_le_sum fun t _ => ?_
    by_cases hyt : y ∈ tr t
    swap
    · simp [hyt]
    rw [if_pos hyt]
    by_cases h3 : ((tr t).erase y ∩ U).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at h3; rw [h3]; simp
    obtain ⟨x, hx⟩ := h3
    have sgl : ∀ x ∈ (tr t).erase y ∩ U, x ∈ tr t ∧ (pt π (π x)).card = 1 ∧ π x ∉ R := fun x hx => by
      obtain ⟨h4, h5⟩ := mem_inter.1 hx
      simp only [hU, mem_compl, mem_union, jo, mem_filter, mem_univ, true_and, mem_pts, not_or, not_not] at h5
      exact ⟨mem_of_mem_erase h4, h5⟩
    obtain ⟨hx1, hx2, hx3⟩ := sgl x hx
    have hne : π y ≠ π x := fun h => hY (by rw [← mem_pt.1 hy, h]; exact hx2)
    have h5 : (im tr π t).card ≠ 3 := fun h => by
      obtain ⟨B, hB1, hB2⟩ := K.cover t h
      exact hx3 (hB B hB1 (hB2 (mem_im.2 ⟨y, hyt, mem_pt.1 hy⟩)) _ (hB2 (mem_im.2 ⟨x, hx1, rfl⟩)) hx2)
    obtain ⟨h6, h7, h8⟩ := H.third hyt hx1 hne hx2 h5
    rw [mem_pt.1 hy] at h7
    rw [if_pos ⟨⟨h6, h7⟩, hyt⟩]
    have h9 : (tr t).erase y ∩ U ⊆ (tr t).filter fun p => π p = π x := fun x' hx' => by
      obtain ⟨g1, g2, -⟩ := sgl x' hx'
      refine mem_filter.2 ⟨g1, ?_⟩
      have g3 : π x' ∈ im tr π t := mem_im.2 ⟨x', g1, rfl⟩
      rw [h8, mem_insert, mem_singleton] at g3
      exact g3.resolve_left fun h => hY (by rw [← mem_pt.1 hy, ← h]; exact g2)
    refine (card_le_card h9).trans ?_
    rw [← hx2]; exact card_le_card fun p hp => mem_pt.2 (mem_filter.1 hp).2
  have h2 := card_nsmul_le_sum _ _ _ key
  rw [sum_comm] at h2
  have h3 : ∑ t, ∑ y ∈ pt π Y, (if ((im tr π t).card = 2 ∧ cn tr π Y t = 2) ∧ y ∈ tr t then 1 else 0) =
      2 * c2 tr π Y := by
    rw [c2, card_filter, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : (im tr π t).card = 2 ∧ cn tr π Y t = 2
    · simp only [h, and_self, true_and, if_true]
      rw [← card_filter, mul_one]
      conv_rhs => rw [← h.2]
      exact congrArg card (Finset.ext fun p => by simp [mem_pt, and_comm])
    · rw [if_neg h, mul_zero]; exact sum_eq_zero fun y _ => if_neg fun h' => h h'.1
  rw [h3, smul_eq_mul] at h2
  have h4 := h2.trans (H.two_le (π := π) Y)
  have h5 : l * ((pt π Y).card * (d + 1 - (jo π).card - 3)) ≤ l * ((pt π Y).card * ((pt π Y).card - 1)) := by
    calc _ = (pt π Y).card * (l * (d + 1 - (jo π).card - 3)) := by ring
      _ ≤ _ := h4
  have h6 := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h5 H.l0) k0
  omega

/-- **Few joined points.** -/
theorem Tri.few (H : Tri tr l d m) (K : Blk tr π 𝓑) (hM : 2 * Fintype.card P + 4 ≤ d + 2 * Fintype.card Q)
    (hQ : Fintype.card Q ≤ Fintype.card P)
    (count : 3 + ∑ B ∈ 𝓑, wt B.card ≤ Fintype.card Q) : False := by
  have hne : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨Y₀⟩ := hne
  have hJ : (jo π).card + 4 ≤ d := by
    have h1 := jo_le K Y₀
    have := K.pt_pos Y₀
    split_ifs at h1 <;> omega
  -- every part is in a block
  have hb : ∀ Y : Q, 1 ≤ (𝓑.filter (Y ∈ ·)).card := by
    intro Y
    by_contra hcon
    have h0 : 𝓑.filter (Y ∈ ·) = ∅ := card_eq_zero.1 (by omega)
    have hno : ∀ B ∈ 𝓑, Y ∉ B := fun B hB h => by
      have : B ∈ 𝓑.filter (Y ∈ ·) := mem_filter.2 ⟨hB, h⟩
      rw [h0] at this; exact notMem_empty _ this
    by_cases hY : (pt π Y).card = 1
    swap
    · exact H.joined K hM hY ∅ (by simp) (by simp) fun B hB h => absurd h (hno B hB)
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (pt π Y).card)
    have h1 : nbr tr x ⊆ jo π := fun p hp => by
      obtain ⟨hne, t, hxt, hpt⟩ := mem_nbr.1 hp
      have hxY := mem_pt.1 hx
      have hne' : π p ≠ π x := fun h => by
        obtain ⟨q, hq⟩ := card_eq_one.1 hY
        have h2 : p ∈ pt π Y := mem_pt.2 (h.trans hxY)
        rw [hq, mem_singleton] at hx h2
        exact hne (h2.trans hx.symm)
      have h3 : (im tr π t).card ≠ 3 := fun h => by
        obtain ⟨B, hB1, hB2⟩ := K.cover t h
        exact hno B hB1 (hB2 (mem_im.2 ⟨x, hxt, hxY⟩))
      have h4 := H.third hpt hxt hne' (by rw [hxY]; exact hY) h3
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h5 : cn tr π (π p) t ≤ (pt π (π p)).card := card_le_card fun p hp => mem_pt.2 (mem_filter.1 hp).2
      omega
    have h2 := card_le_card h1
    rw [H.card_nbr] at h2; omega
  -- the parts of a block in other blocks
  let sh : Finset Q → Finset Q := fun B => B.filter fun Y => 2 ≤ (𝓑.filter (Y ∈ ·)).card
  have only : ∀ B ∈ 𝓑, ∀ Y ∈ B, Y ∉ sh B → ∀ C ∈ 𝓑, Y ∈ C → C = B := by
    intro B hB Y hY h C hC hYC
    by_contra hne
    refine h (mem_filter.2 ⟨hY, ?_⟩)
    rw [← card_pair hne]
    refine card_le_card fun X hX => ?_
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl <;> exact mem_filter.2 ⟨‹_›, ‹_›⟩
  let Gi : Finset Q → Prop := fun B => ∀ Y : Q, (pt π Y).card = 1 → Y ∈ B
  have hblock : ∀ B ∈ 𝓑, 2 * B.card ≤ 2 * wt B.card + (sh B).card + if Gi B then 4 else 0 := by
    intro B hB
    have hw : B.card ≤ wt B.card + 2 := by unfold wt; omega
    by_cases hG : Gi B
    · rw [if_pos hG]; omega
    rw [if_neg hG]
    by_cases h4 : 4 ≤ (sh B).card
    · omega
    have h3 : ∀ Y ∈ B, (pt π Y).card = 1 → Y ∈ sh B := by
      intro Y hY h1
      by_contra hns
      obtain ⟨Z, hZ⟩ := not_forall.1 hG
      obtain ⟨hZ1, hZ2⟩ := Classical.not_imp.1 hZ
      have h5 := H.conn (pts π (B.filter fun Y => (pt π Y).card = 1 ∧ Y ∉ sh B))
        (pts π (univ.filter fun Y => (pt π Y).card = 1 ∧ Y ∉ B)) ?_ ?_ ?_
      · have h6 : (pts π (B.filter fun Y => (pt π Y).card = 1 ∧ Y ∉ sh B) ∪
            pts π (univ.filter fun Y => (pt π Y).card = 1 ∧ Y ∉ B))ᶜ ⊆
            jo π ∪ pts π ((sh B).filter fun Y => (pt π Y).card = 1) := by
          intro p hp
          simp only [mem_compl, mem_union, mem_pts, mem_filter, mem_univ, true_and, jo] at hp ⊢; tauto
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        rw [card_pts, sum_congr rfl fun Y hY => (mem_filter.1 hY).2, sum_const, smul_eq_mul, mul_one] at h7
        have h8 := card_filter_le (sh B) fun Y => (pt π Y).card = 1
        omega
      · obtain ⟨p, hp⟩ := K.surj Y
        exact ⟨p, mem_pts.2 (hp ▸ mem_filter.2 ⟨hY, h1, hns⟩)⟩
      · obtain ⟨p, hp⟩ := K.surj Z
        exact ⟨p, mem_pts.2 (hp ▸ mem_filter.2 ⟨mem_univ _, hZ1, hZ2⟩)⟩
      · intro t p hp q hq hpX hqZ
        obtain ⟨g1, g2, g3⟩ := mem_filter.1 (mem_pts.1 hpX)
        obtain ⟨-, g4, g5⟩ := mem_filter.1 (mem_pts.1 hqZ)
        have hne : π p ≠ π q := fun h => g5 (h ▸ g1)
        by_cases h6 : (im tr π t).card = 3
        · obtain ⟨C, hC1, hC2⟩ := K.cover t h6
          have := only B hB _ g1 g3 C hC1 (hC2 (mem_im.2 ⟨p, hp, rfl⟩))
          exact g5 (this ▸ hC2 (mem_im.2 ⟨q, hq, rfl⟩))
        · have h7 := (H.third hp hq hne g4 h6).2.1
          have h8 : cn tr π (π p) t ≤ (pt π (π p)).card :=
            card_le_card fun p hp => mem_pt.2 (mem_filter.1 hp).2
          omega
    have h5 : B ⊆ sh B := by
      intro Y hY
      by_cases h1 : (pt π Y).card = 1
      · exact h3 Y hY h1
      by_contra hns
      refine H.joined K hM h1 (B.filter fun Z => (pt π Z).card = 1) (fun Z hZ => (mem_filter.1 hZ).2) ?_ ?_
      · refine (card_le_card fun Z hZ => ?_).trans (by omega : (sh B).card ≤ 3)
        obtain ⟨g1, g2⟩ := mem_filter.1 hZ
        exact h3 Z g1 g2
      · intro C hC hYC Z hZ hZ1
        rw [only B hB Y hY hns C hC hYC] at hZ
        exact mem_filter.2 ⟨hZ, hZ1⟩
    have h6 := card_le_card h5
    have h7 := K.three B hB
    have : B.card = 3 := by omega
    rw [this] at h6 ⊢
    unfold wt; omega
  have hG : ∑ B ∈ 𝓑, (if Gi B then 4 else 0) ≤ 4 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right 4 (card_le_one.2 ?_)).trans (by norm_num)
    intro B hB C hC
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have h1 : 1 < (jo π)ᶜ.card := by
      obtain ⟨p, -⟩ := K.surj Y₀
      have h2 := card_le_univ (insert p (nbr tr p))
      rw [card_insert_of_notMem (fun h => (mem_nbr.1 h).1 rfl), H.card_nbr] at h2
      rw [card_compl]; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h1
    simp only [jo, mem_compl, mem_filter, mem_univ, true_and, not_not] at hp hq
    refine K.uniq hB1 hC1 (Y := π p) (Z := π q) (fun h => hpq ?_) (hB2 _ hp) (hB2 _ hq) (hC2 _ hp) (hC2 _ hq)
    obtain ⟨x, hx⟩ := card_eq_one.1 hp
    have h3 : p ∈ pt π (π p) := mem_pt.2 rfl
    have h4 : q ∈ pt π (π p) := mem_pt.2 h.symm
    rw [hx, mem_singleton] at h3 h4; exact h3.trans h4.symm
  have sw : ∀ S : Finset Q → Finset Q, (∀ B, S B ⊆ B) → ∑ B ∈ 𝓑, (S B).card =
      ∑ Y : Q, (𝓑.filter fun B => Y ∈ S B).card := by
    intro S _
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← card_filter]; exact congrArg card (by ext; simp)
  have h1 := sum_le_sum hblock
  have h0 : ∑ B ∈ 𝓑, B.card = ∑ Y : Q, (𝓑.filter fun B => Y ∈ B).card := sw (fun B => B) fun B => subset_rfl
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0,
    sw sh fun B => filter_subset _ _] at h1
  have h2 : 2 * Fintype.card Q + ∑ Y : Q, (𝓑.filter fun B => Y ∈ sh B).card ≤
      2 * ∑ Y : Q, (𝓑.filter fun B => Y ∈ B).card := by
    have : 2 * Fintype.card Q = ∑ _Y : Q, 2 := by simp [mul_comm]
    rw [this, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun Y _ => ?_
    have h3 := hb Y
    by_cases h4 : 2 ≤ (𝓑.filter (Y ∈ ·)).card
    · have h5 : (𝓑.filter fun B => Y ∈ sh B).card ≤ (𝓑.filter (Y ∈ ·)).card :=
        card_le_card fun B hB => mem_filter.2 ⟨(mem_filter.1 hB).1, (mem_filter.1 (mem_filter.1 hB).2).1⟩
      omega
    · have h5 : 𝓑.filter (fun B => Y ∈ sh B) = ∅ :=
        filter_eq_empty_iff.2 fun B _ h => h4 (mem_filter.1 h).2
      rw [h5]; simp only [card_empty]; omega
  omega

end AnyBags
