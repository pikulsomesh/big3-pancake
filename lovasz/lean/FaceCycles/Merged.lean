import FaceCycles.Items

/-! **Theorem C'** of `lovasz/FACE_CYCLES.md`, for a system of triples without a group. -/

namespace FaceCycles

open Finset HardCase
open Classical

namespace Bad
variable {V : Type*} [Fintype V] {d : ℕ} {U : Umb V d} {S : Finset V} {P : Type*} [Fintype P] {N : Bad U S P}
open Umb

/-! ### What an item receives -/

lemma flat_pay (hd : 8 ≤ d) {w x : V} (hx : x ∈ U.nb w) (h : N.Flat w x) : N.Pay x := by
  right
  have h1 := um_card hx
  have h2 : (U.um w (U.u w x)).card ≤ N.sz (N.π x) :=
    card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, h y hy⟩
  omega

/-- a flat umbrella of `w` gives two pairs at each of its points -/
lemma flat_two {w x : V} (hw : N.Sg w) (hx : x ∈ U.nb w) (h : N.Flat w x) :
    2 ≤ ((N.pr x).filter fun p => p.1 = w).card := by
  obtain ⟨z, hz⟩ := mem_nb.1 (nb_symm hx)
  rw [← U.two hz]
  refine card_le_card_of_injOn (fun y => (w, y)) (fun y hy => ?_) fun y _ z _ h => (Prod.mk.inj h).2
  have hy := (mem_filter.1 (mem_coe.1 hy)).2
  exact mem_coe.2 (mem_filter.2 ⟨mem_pr.2 ⟨hy, hw, h y (um_step (U.sym (U.rot hy)) (mem_um.2 ⟨hx, rfl⟩))⟩, rfl⟩)

lemma I0_act {B : Finset P} {w : V} (h : w ∈ N.I0 B) : w ∈ N.act B := (mem_filter.1 h).1
lemma I0_one {B : Finset P} {w : V} (h : w ∈ N.I0 B) : N.β w = 1 := (mem_filter.1 h).2

lemma flat_ch {B : Finset P} {w x : V} (hw : w ∈ N.I0 B) (hx : x ∈ U.nb w) (h : N.Flat w x) : 2 ≤ N.ch B x := by
  refine (flat_two (act_sg (I0_act hw)) hx h).trans (le_trans (card_le_card fun p hp => ?_) (Nat.le_add_right _ _))
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨h1, h2 ▸ I0_act hw, Or.inl (h2 ▸ I0_one hw)⟩

/-- a point of the only large part of a block, next to an active point -/
lemma round_ch {B : Finset P} (hB : B ∈ N.𝓑) {w x : V} (hw : w ∈ N.act B) (hx : x ∈ U.nb w) (hxB : N.π x ∈ B)
    (h1 : ∀ y, N.π y ∈ B → ¬ N.Sg y → N.π y = N.π x) : 2 ≤ N.ch B x := by
  have hwx := nb_symm hx
  by_cases h : U.um x (U.u x w) ⊆ N.act B
  · have : 0 < (N.enB B x).card := card_pos.2 ⟨U.u x w, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨w, mem_um.2 ⟨hwx, rfl⟩⟩,
      fun y hy => act_sg (h hy)⟩, h⟩⟩
    unfold ch; omega
  · refine (lv_two (U := U) (x := x) (i := U.u x w) (R := U.um x (U.u x w) ∩ N.act B) (y := w) inter_subset_left
      (mem_inter.2 ⟨mem_um.2 ⟨hwx, rfl⟩, hw⟩) fun h' => h (h'.trans inter_subset_right)).trans
      (le_trans (card_le_card fun p hp => ?_) (Nat.le_add_right _ _))
    simp only [lv, mem_filter, mem_univ, true_and, mem_compl, mem_inter, not_and] at hp
    obtain ⟨a1, ⟨a2, a3⟩, a4⟩ := hp
    have a5 := a4 (um_step a1 a2)
    have hne : N.π x ≠ N.π p.1 := fun e => U.ne a1 (sg_eq (act_sg a3) e)
    have a6 := third hB a1 hne hxB (act_B a3)
    refine mem_filter.2 ⟨mem_pr.2 ⟨a1, act_sg a3, h1 _ a6 fun h => a5 ?_⟩, a3, Or.inr hxB⟩
    exact act_next hB (act_sg a3) h (nb_left (U.rot a1)) (act_B a3) a6

variable (N) in
/-- the charge for `B` at all paying points -/
noncomputable def KK (B : Finset P) : ℕ := ∑ x ∈ univ.filter N.Pay, N.ch B x

lemma KK_ge {B : Finset P} {M : Finset V} (h : ∀ x ∈ M, N.Pay x ∧ 2 ≤ N.ch B x) : 2 * M.card ≤ N.KK B := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact (sum_le_sum fun x hx => (h x hx).2).trans (sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, (h x hx).1⟩)

/-- each flat umbrella gives `d` -/
lemma KK_flat (hd : 8 ≤ d) (B : Finset P) : d * (N.Fl B).card ≤ N.KK B := by
  have : ∀ w ∈ N.Fl B, ∃ y ∈ U.nb w, N.Flat w y := fun w hw => (mem_filter.1 hw).2
  choose! f hf hf' using this
  have hI : ∀ w ∈ N.Fl B, w ∈ N.I0 B := fun w hw => (mem_filter.1 hw).1
  calc d * (N.Fl B).card = ∑ w ∈ N.Fl B, d := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ N.Fl B, ∑ x ∈ univ.filter N.Pay, ((N.pr x).filter fun p => p.1 = w).card := by
        refine sum_le_sum fun w hw => (um_card (hf w hw)).trans ?_
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        have hfl : ∀ x ∈ U.um w (U.u w (f w)), N.Flat w x := fun x hx y hy => by
          rw [(mem_um.1 hx).2] at hy
          rw [hf' w hw y hy, hf' w hw x hx]
        exact (sum_le_sum fun x hx => flat_two (act_sg (I0_act (hI w hw))) (mem_um.1 hx).1 (hfl x hx)).trans
          (sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, flat_pay hd (mem_um.1 hx).1 (hfl x hx)⟩)
    _ = ∑ x ∈ univ.filter N.Pay, ∑ w ∈ N.Fl B, ((N.pr x).filter fun p => p.1 = w).card := sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun x _ => ?_
        rw [← card_biUnion]
        · refine le_trans (card_le_card (biUnion_subset.2 fun w hw p hp => ?_)) (Nat.le_add_right _ _)
          obtain ⟨h1, h2⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨h1, h2 ▸ I0_act (hI w hw), Or.inl (h2 ▸ I0_one (hI w hw))⟩
        · intro w _ w' _ hne
          exact disjoint_left.2 fun p h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)

/-- a neighbour of an active point of one block: the umbrella is flat, or the neighbour lies in the block -/
lemma I0_nb {B : Finset P} (hB : B ∈ N.𝓑) {w x : V} (hw : w ∈ N.I0 B) (hx : x ∈ U.nb w) :
    N.Flat w x ∨ N.π x ∈ B := by
  by_cases h : N.Flat w x
  · exact Or.inl h
  · obtain ⟨C, hC, h1, h2⟩ := act_of (act_sg (I0_act hw)) hx h
    exact Or.inr (beta_one (I0_one hw) hB hC (I0_act hw) h1 ▸ h2)

/-- **A block without a large part.** -/
lemma case0 (hd : 8 ≤ d) {s : V} (hs : ¬ N.Sg s) {B : Finset P} (hB : B ∈ N.𝓑) (h0 : ∀ y, N.π y ∈ B → N.Sg y) :
    (N.act B).card = (N.Fl B).card + (N.W B).card ∨ 8 ≤ (N.Fl B).card + (N.W B).card := by
  have hc := I0_W hB
  have hF : N.Fl B ⊆ N.I0 B := filter_subset _ _
  have hc' := card_sdiff_add_card_eq_card hF
  rcases (N.I0 B \ N.Fl B).eq_empty_or_nonempty with h | h
  · rw [h, card_empty] at hc'; left; omega
  right
  have hT : ∀ w ∈ N.I0 B \ N.Fl B, ∀ x ∈ U.nb w, x ∈ N.act B := fun w hw x hx => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
    have h3 := (I0_nb hB h1 hx).resolve_left fun h => h2 (mem_filter.2 ⟨h1, x, hx, h⟩)
    exact act_next hB (act_sg (I0_act h1)) (h0 x h3) hx (act_B (I0_act h1)) h3
  have := U.sep (N.I0 B \ N.Fl B) s h (fun h => hs (act_sg (I0_act (mem_sdiff.1 h).1))) fun t ht h =>
    hs (act_sg (hT t ht s (mem_nb.2 h)))
  refine hd.trans (this.trans ((card_le_card fun x hx => ?_).trans (card_union_le (N.Fl B) (N.W B))))
  obtain ⟨-, h1, t, ht, h2⟩ := mem_filter.1 hx
  have h3 := hT t ht x (mem_nb.2 h2)
  rw [mem_union]
  have a1 := beta_pos hB h3
  have a2 := beta_le (N := N) x
  rcases (by omega : N.β x = 1 ∨ N.β x = 2) with h4 | h4
  · left; by_contra h5; exact h1 (mem_sdiff.2 ⟨mem_filter.2 ⟨h3, h4⟩, h5⟩)
  · right; exact mem_filter.2 ⟨h3, h4⟩

/-- **A block with one large part.** -/
lemma case1 (hd : 8 ≤ d) {B : Finset P} (hB : B ∈ N.𝓑) (h1 : ∀ x y, N.π x ∈ B → N.π y ∈ B → ¬ N.Sg x → ¬ N.Sg y →
    N.π x = N.π y) (h3 : 3 ≤ (N.act B).card) (hW : (N.W B).card ≤ 1) {p : V} (hp : p ∉ N.I0 B)
    (hp' : ∀ t ∈ N.I0 B, p ∉ U.nb t) : 2 * d ≤ N.KK B + 2 * (N.W B).card := by
  have hc := I0_W hB
  have hF : N.Fl B ⊆ N.I0 B := filter_subset _ _
  have hc' := card_sdiff_add_card_eq_card hF
  by_cases ht : 2 ≤ (N.Fl B).card
  · have := KK_flat (N := N) hd B
    nlinarith
  have hne : ∀ x, x ∉ N.I0 B → x ∈ N.act B → x ∈ N.W B := fun x h5 h3 => by
    have a1 := beta_pos hB h3
    have a2 := beta_le (N := N) x
    refine mem_filter.2 ⟨h3, ?_⟩
    by_contra h6
    exact h5 (mem_filter.2 ⟨h3, by omega⟩)
  -- neighbours of the points without a flat umbrella
  have hT : ∀ w ∈ N.I0 B \ N.Fl B, ∀ x ∈ U.nb w, N.π x ∈ B := fun w hw x hx => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
    exact (I0_nb hB h1 hx).resolve_left fun h => h2 (mem_filter.2 ⟨h1, x, hx, h⟩)
  have hbig : ∀ x, N.π x ∈ B → ¬ N.Sg x → 4 ≤ N.sz (N.π x) := fun x hx hxs => by
    have := U.sep (N.I0 B \ N.Fl B) p (card_pos.1 (by omega)) (fun h => hp (mem_sdiff.1 h).1) fun t ht h =>
      hp' t (mem_sdiff.1 ht).1 (mem_nb.2 h)
    have h2 := card_le_card (show (univ.filter fun x : V => x ∉ N.I0 B \ N.Fl B ∧ ∃ t ∈ N.I0 B \ N.Fl B, ∃ z, U.L t x z) ⊆
        (N.Fl B ∪ N.W B) ∪ (univ.filter fun v : V => N.π v = N.π x) from fun y hy => by
      obtain ⟨-, a1, t, ht, a2⟩ := mem_filter.1 hy
      have a3 := hT t ht y (mem_nb.2 a2)
      rw [mem_union, mem_union]
      by_cases hs : N.Sg y
      · left
        have a4 := act_next hB (act_sg (I0_act (mem_sdiff.1 ht).1)) hs (mem_nb.2 a2) (act_B (I0_act (mem_sdiff.1 ht).1)) a3
        by_cases a5 : y ∈ N.I0 B
        · left; by_contra a6; exact a1 (mem_sdiff.2 ⟨a5, a6⟩)
        · exact Or.inr (hne y a5 a4)
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, h1 y x a3 hx hs hxs⟩))
    have h3 := card_union_le (N.Fl B ∪ N.W B) (univ.filter fun v => N.π v = N.π x)
    have h4 := card_union_le (N.Fl B) (N.W B)
    change 4 ≤ (univ.filter fun v => N.π v = N.π x).card
    omega
  have h5 := U.sep (N.I0 B) p (card_pos.1 (by omega)) hp fun t ht h => hp' t ht (mem_nb.2 h)
  set M := univ.filter fun x => x ∉ N.I0 B ∧ ∃ t ∈ N.I0 B, ∃ z, U.L t x z with hM
  have h6 : 2 * (M \ N.W B).card ≤ N.KK B := KK_ge fun x hx => by
    obtain ⟨hx, hxW⟩ := mem_sdiff.1 hx
    obtain ⟨-, a1, t, ht, a2⟩ := mem_filter.1 hx
    have a2 : x ∈ U.nb t := mem_nb.2 a2
    by_cases hf : N.Flat t x
    · exact ⟨flat_pay hd a2 hf, flat_ch ht a2 hf⟩
    · have a3 := (I0_nb hB ht a2).resolve_left hf
      have a4 : ¬ N.Sg x := fun h => hxW (hne x a1 (act_next hB (act_sg (I0_act ht)) h a2 (act_B (I0_act ht)) a3))
      exact ⟨Or.inr (hbig x a3 a4), round_ch hB (I0_act ht) a2 a3 fun y hy hys => h1 y x hy a3 hys a4⟩
  have h7 := card_le_card_sdiff_add_card (s := M) (t := N.W B)
  omega

/-! ### Costs -/

variable (N) in
/-- what a block costs -/
noncomputable def net (B : Finset P) : ℚ := (N.I0 B).card + (N.W B).card / 2 - (wt B.card : ℚ)

lemma act_three {B : Finset P} (hB : B ∈ N.𝓑) (h0 : ∀ y, N.π y ∈ B → N.Sg y) (h : (N.act B).Nonempty) :
    3 ≤ (N.act B).card := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hs, y, z, hl, a1, a2, a3, a4⟩ := mem_act.1 hw
  have h1 := act_next hB hs (h0 y a2) (nb_left hl) a1 a2
  have h2 := act_next hB hs (h0 z a3) (nb_right hl) a1 a3
  calc 3 = ({w, y, z} : Finset V).card := (card_eq_three.2 ⟨w, y, z, U.ne hl, ne'' hl, ne' hl, rfl⟩).symm
    _ ≤ _ := card_le_card fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption

lemma act_two {B : Finset P} (hB : B ∈ N.𝓑) (h1 : ∀ x y, N.π x ∈ B → N.π y ∈ B → ¬ N.Sg x → ¬ N.Sg y →
    N.π x = N.π y) (h : (N.act B).Nonempty) : 2 ≤ (N.act B).card := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hs, y, z, hl, a1, a2, a3, a4⟩ := mem_act.1 hw
  obtain ⟨v, hv, hne⟩ : ∃ v ∈ N.act B, w ≠ v := by
    by_cases hy : N.Sg y
    · exact ⟨y, act_next hB hs hy (nb_left hl) a1 a2, U.ne hl⟩
    · by_cases hz : N.Sg z
      · exact ⟨z, act_next hB hs hz (nb_right hl) a1 a3, ne'' hl⟩
      · exact absurd (h1 y z a2 a3 hy hz) a4
  rw [← card_pair hne]
  exact card_le_card fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

lemma act_parts (B : Finset P) : (N.act B).card = ((N.act B).image N.π).card :=
  (card_image_of_injOn fun _ _ _ hy h => sg_eq (act_sg (mem_coe.1 hy)) h).symm

lemma wt_ge (n : ℕ) : n ≤ wt n + 2 ∧ (n % 2 = 1 → n ≤ wt n + 1) := by unfold wt; omega

/-- **What an item of positive cost receives.** -/
lemma net_le (hd : 8 ≤ d) {s : V} (hs : ¬ N.Sg s) {B : Finset P} (hB : B ∈ N.𝓑) (hn : 0 < N.net B) :
    (N.I0 B).Nonempty ∧ (2 * d * N.net B ≤ N.KK B ∨ N.net B ≤ 1 ∧ ∀ p, p ∉ N.I0 B → ∃ t ∈ N.I0 B, p ∈ U.nb t) := by
  have hc := I0_W hB
  have hdq : (8 : ℚ) ≤ d := by exact_mod_cast hd
  have hw := wt_ge B.card
  have hsub : (N.act B).image N.π ⊆ B := image_subset_iff.2 fun x hx => act_B hx
  have hac := act_parts (N := N) B
  have hne : (N.act B).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, card_empty] at hc
    have h1 : (N.I0 B).card = 0 := by omega
    have h2 : (N.W B).card = 0 := by omega
    unfold net at hn
    rw [h1, h2] at hn
    have : (0 : ℚ) ≤ wt B.card := by positivity
    simp at hn; linarith
  have hmono := wt_ge (N.act B).card
  have hle : (N.act B).card ≤ B.card := hac ▸ card_le_card hsub
  have hcq : ((N.I0 B).card + (N.W B).card : ℚ) = (N.act B).card := by exact_mod_cast hc
  by_cases h0 : ∀ y, N.π y ∈ B → N.Sg y
  · have h3 := act_three hB h0 hne
    have hF := KK_flat (N := N) hd B
    have h4 := case0 hd hs hB h0
    -- the cost is at most `k - |W|/2`, with `k` one or two
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (N.act B).card ≤ wt B.card + k ∧ 2 * k ≤ (N.act B).card ∧ k ≤ 2 := by
      rcases Nat.mod_two_eq_zero_or_one (N.act B).card with h | h
      · exact ⟨2, by omega, by omega, le_rfl⟩
      · refine ⟨1, ?_, by omega, by omega⟩
        unfold wt; omega
    have hk1' : ((N.act B).card : ℚ) ≤ wt B.card + k := by exact_mod_cast hk1
    have h5 : N.net B ≤ k - (N.W B).card / 2 := by unfold net; linarith
    have h6 : (N.W B).card < 2 * k := by
      have : ((N.W B).card : ℚ) < 2 * k := by linarith
      exact_mod_cast this
    refine ⟨card_pos.1 (by omega), Or.inl ?_⟩
    have h7 : 2 * k ≤ (N.Fl B).card + (N.W B).card := by omega
    have h7 : (2 * k : ℚ) ≤ (N.Fl B).card + (N.W B).card := by exact_mod_cast h7
    have hF : (d * (N.Fl B).card : ℚ) ≤ N.KK B := by exact_mod_cast hF
    nlinarith
  push Not at h0
  obtain ⟨x, hx, hxs⟩ := h0
  have hout : ∀ y, N.π y ∈ B → ¬ N.Sg y → N.π y ∉ (N.act B).image N.π := fun y _ hys h => by
    obtain ⟨v, hv, e⟩ := mem_image.1 h
    refine hys ?_
    have := act_sg hv
    unfold Sg at this ⊢
    rwa [e] at this
  have h1 : ∀ x y, N.π x ∈ B → N.π y ∈ B → ¬ N.Sg x → ¬ N.Sg y → N.π x = N.π y := by
    intro x y hx hy hxs hys
    by_contra hxy
    have h2 : (N.act B).card + 2 ≤ B.card := by
      rw [hac, ← card_pair hxy, ← card_union_of_disjoint]
      · exact card_le_card (union_subset hsub fun v hv => by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption)
      · refine disjoint_left.2 fun v hv h => ?_
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact hout x hx hxs hv
        · exact hout y hy hys hv
    have h3 : ((N.act B).card : ℚ) ≤ wt B.card := by exact_mod_cast (by omega : (N.act B).card ≤ wt B.card)
    have h4 : (0 : ℚ) ≤ (N.W B).card := by positivity
    unfold net at hn
    linarith
  have h2 : (N.act B).card + 1 ≤ B.card := by
    rw [hac, ← card_singleton (N.π x), ← card_union_of_disjoint (disjoint_singleton_right.2 (hout x hx hxs))]
    exact card_le_card (union_subset hsub (singleton_subset_iff.2 hx))
  have h3 : ((N.act B).card : ℚ) ≤ wt B.card + 1 := by exact_mod_cast (by omega : (N.act B).card ≤ wt B.card + 1)
  have h4 : N.net B ≤ 1 - (N.W B).card / 2 := by unfold net; linarith
  have h5 : (N.W B).card < 2 := by
    have : ((N.W B).card : ℚ) < (2 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have h6 : (N.act B).card % 2 = 1 := by
    by_contra h
    have h7 : (N.act B).card ≤ wt B.card := by unfold wt; omega
    have h7 : ((N.act B).card : ℚ) ≤ wt B.card := by exact_mod_cast h7
    have h4 : (0 : ℚ) ≤ (N.W B).card := by positivity
    unfold net at hn
    linarith
  have h7 := act_two hB h1 hne
  refine ⟨card_pos.1 (by omega), ?_⟩
  by_cases hp : ∀ p, p ∉ N.I0 B → ∃ t ∈ N.I0 B, p ∈ U.nb t
  · exact Or.inr ⟨h4.trans (by linarith [(by positivity : (0 : ℚ) ≤ (N.W B).card)]), hp⟩
  · push Not at hp
    obtain ⟨p, hp, hp'⟩ := hp
    have := case1 hd hB h1 (by omega) (by omega) hp hp'
    have : (2 * d : ℚ) ≤ N.KK B + 2 * (N.W B).card := by exact_mod_cast this
    left
    nlinarith [(by positivity : (0 : ℚ) ≤ (N.W B).card)]

/-! ### The account -/

/-- the points of the special part pay less than `2d (|Y*| - |S| + 2)` -/
lemma pay_o (hd : 8 ≤ d) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y))
    (h2 : ∑ s ∈ S, (U.nb s ∩ S).card < 2 * d) (ho : 2 ≤ N.sz N.o) :
    ∑ x ∈ univ.filter (fun x => N.π x = N.o), ((N.pr x).card + 2 * (N.en x).card) + 2 * d * S.card <
      2 * d * (N.sz N.o + 2) := by
  have hsg : ∀ x, N.π x = N.o → ¬ N.Sg x := fun x hx h => by unfold Sg at h; rw [hx] at h; omega
  set Y := univ.filter fun x => N.π x = N.o with hY
  have hSY : S ⊆ Y := fun s hs => mem_filter.2 ⟨mem_univ _, N.hS s hs⟩
  have e1 : (Y \ S).card + S.card = N.sz N.o := card_sdiff_add_card_eq_card hSY
  -- points of `S`
  have a1 : ∑ s ∈ S, ((N.pr s).card + 2 * (N.en s).card) ≤
      ∑ s ∈ S, 2 * (U.nb s ∩ S).card + ∑ s ∈ S, 2 * (U.nb s ∩ (Y \ S)).card := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have b1 : (N.en s).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨-, ⟨y, hy⟩, h⟩ := mem_filter.1 hi
      obtain ⟨y', hy', h'⟩ := h1 s hs y (mem_um.1 hy).1
      rw [(mem_um.1 hy).2] at h'
      exact hsg y' (N.hS y' hy') (h y' h')
    have b2 := pr_le (N := N) s
    have b3 : ((U.nb s).filter fun y => N.π y = N.π s).card ≤ (U.nb s ∩ S).card + (U.nb s ∩ (Y \ S)).card := by
      refine le_trans (card_le_card fun y hy => ?_) (card_union_le _ _)
      obtain ⟨c1, c2⟩ := mem_filter.1 hy
      rw [N.hS s hs] at c2
      by_cases hyS : y ∈ S
      · exact mem_union_left _ (mem_inter.2 ⟨c1, hyS⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨c1, mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, c2⟩, hyS⟩⟩)
    omega
  -- the other points of the special part
  have a2 : ∑ a ∈ Y \ S, ((N.pr a).card + 2 * (N.en a).card) + ∑ a ∈ Y \ S, 2 * (U.nb a ∩ S).card ≤
      (Y \ S).card * (2 * d) := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha => ?_
    have b1 := pay_le' hd (hsg a (mem_filter.1 (mem_sdiff.1 ha).1).2)
    have b2 : ((U.nb a).filter fun y => N.Sg y).card + (U.nb a ∩ S).card ≤ (U.nb a).card := by
      rw [← card_union_of_disjoint]
      · exact card_le_card (union_subset (filter_subset _ _) inter_subset_left)
      · exact disjoint_left.2 fun y c1 c2 => hsg y (N.hS y (mem_inter.1 c2).2) (mem_filter.1 c1).2
    have b3 : (U.nb a).card = d := U.deg a
    omega
  have a3 : ∑ s ∈ S, (U.nb s ∩ (Y \ S)).card = ∑ a ∈ Y \ S, (U.nb a ∩ S).card := by
    have : ∀ (A : Finset V) (s : V), (U.nb s ∩ A).card = ∑ a ∈ A, if a ∈ U.nb s then 1 else 0 := fun A s => by
      rw [← card_filter, filter_mem_eq_inter, inter_comm]
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun s _ => ?_
    exact if_congr ⟨nb_symm, nb_symm⟩ rfl rfl
  rw [← sum_sdiff hSY]
  simp only [← mul_sum] at a1 a2
  rw [← e1]
  nlinarith

variable (N) in
/-- the single points that are not active -/
noncomputable def Z0 : Finset V := univ.filter fun w => N.Sg w ∧ N.β w = 0
variable (N) in
/-- the blocks with a positive cost -/
noncomputable def It : Finset (Finset P) := N.𝓑.filter fun B => 0 < N.net B
variable (N) in
/-- the charges at a point for all items -/
noncomputable def C (x : V) : ℕ := ∑ B ∈ N.It, N.ch B x + ∑ w ∈ N.Z0, N.ch0 w x

lemma C_le (x : V) : N.C x ≤ (N.pr x).card + 2 * (N.en x).card := by
  refine le_trans (add_le_add (sum_le_sum_of_subset (filter_subset _ _)) (sum_le_sum_of_subset fun w hw => ?_)) (ch_sum x)
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2.2⟩

/-- **The account.** The count with `e`, and a credit `δ` from blocks that cost less than nothing. If the special part
pays less than `2d (|Y*| - |S| + e + δ - 2)`, this is impossible. -/
lemma core (hd : 8 ≤ d) (ho : 2 ≤ N.sz N.o) {e : ℕ} (hcnt : N.Cnt e) {δ : ℚ}
    (hδ : ∑ B ∈ N.𝓑, N.net B + δ ≤ ∑ B ∈ N.It, N.net B)
    (hex : 3 < e + δ ∨ ∀ B ∈ N.It, ¬ ∀ p, p ∉ N.I0 B → ∃ t ∈ N.I0 B, p ∈ U.nb t)
    (hpay : ((∑ x ∈ univ.filter (fun x => N.π x = N.o), N.C x : ℕ) : ℚ) < 2 * d * (N.sz N.o - S.card + e + δ - 2)) :
    False := by
  obtain ⟨s, hs⟩ : ∃ s, N.π s = N.o := N.surj _
  have hos : ¬ N.Sg s := by unfold Sg; rw [hs]; omega
  have hdq : (8 : ℚ) ≤ d := by exact_mod_cast hd
  -- the count
  have c1 : ((univ.filter fun w => N.Sg w).card : ℚ) = N.Z0.card + ∑ B ∈ N.𝓑, ((N.I0 B).card + (N.W B).card / 2 : ℚ) := by
    have e1 : ∀ w, N.Sg w → (1 : ℚ) = (if N.β w = 0 then 1 else 0) +
        ∑ B ∈ N.𝓑, ((if w ∈ N.I0 B then 1 else 0) + (if w ∈ N.W B then 1 else 0) / 2) := fun w hw => by
      have e2 : ∀ B, w ∈ N.I0 B ↔ N.β w = 1 ∧ w ∈ N.act B := fun B => by simp [I0, and_comm]
      have e3 : ∀ B, w ∈ N.W B ↔ N.β w = 2 ∧ w ∈ N.act B := fun B => by simp [W, and_comm]
      have e4 : ∑ B ∈ N.𝓑, (if w ∈ N.act B then (1 : ℚ) else 0) = N.β w := by rw [β, card_filter]; push_cast; rfl
      have := beta_le (N := N) w
      simp only [e2, e3]
      rcases (by omega : N.β w = 0 ∨ N.β w = 1 ∨ N.β w = 2) with h | h | h
      · simp [h]
      · simp only [h] at e4 ⊢
        simpa using e4.symm
      · simp only [h] at e4 ⊢
        simp only [show ¬ (2 : ℕ) = 1 by norm_num, show ¬ (2 : ℕ) = 0 by norm_num, false_and, ite_false, true_and, zero_add]
        rw [← sum_div, e4]; norm_num
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [sum_congr rfl fun w hw => e1 w (mem_filter.1 hw).2, sum_add_distrib, sum_comm (s := univ.filter fun w => N.Sg w)]
    congr 1
    · rw [Z0, ← filter_filter, card_filter]; push_cast; rfl
    · refine sum_congr rfl fun B _ => ?_
      rw [sum_add_distrib, ← sum_div]
      congr 1
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext w
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨act_sg (mem_filter.1 h).1, h⟩⟩
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 3; ext w
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨act_sg (mem_filter.1 h).1, h⟩⟩
  have c2 : (Fintype.card V : ℚ) = ∑ X, (N.sz X : ℚ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise (f := N.π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    rfl
  have c3 : (univ.filter fun w => N.Sg w).card = (univ.filter fun X => N.sz X = 1).card :=
    card_bij (fun w _ => N.π w) (fun w hw => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2⟩)
      (fun v _ w hw h => sg_eq (mem_filter.1 hw).2 h) fun X hX => by
        obtain ⟨w, rfl⟩ := N.surj X
        exact ⟨w, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩, rfl⟩
  have c4 : (Fintype.card V + e + ∑ B ∈ N.𝓑, (wt B.card : ℚ) : ℚ) ≤ 2 * Fintype.card P + S.card := by
    exact_mod_cast hcnt
  -- the parts, without the special one
  set R : ℚ := ∑ X ∈ univ.erase N.o, ((N.sz X : ℚ) - 2 + if N.sz X = 1 then 1 else 0) with hR
  have hsz : ∀ X, 1 ≤ N.sz X := fun X => by
    obtain ⟨w, rfl⟩ := N.surj X
    exact card_pos.2 ⟨w, by simp⟩
  have hR0 : 0 ≤ R := sum_nonneg fun X _ => by
    split_ifs with h
    · rw [h]; norm_num
    · have : (2 : ℚ) ≤ N.sz X := by exact_mod_cast (by have := hsz X; omega : 2 ≤ N.sz X)
      linarith
  have c5 : (Fintype.card V : ℚ) - 2 * Fintype.card P + (univ.filter fun w => N.Sg w).card = R + (N.sz N.o - 2) := by
    have : ∑ X, ((N.sz X : ℚ) - 2 + if N.sz X = 1 then 1 else 0) = R + (N.sz N.o - 2) := by
      rw [hR, ← sum_erase_add _ _ (mem_univ N.o), ite_eq_right (by omega : ¬ N.sz N.o = 1), add_zero]
    rw [← this, c3, c2, sum_add_distrib, sum_sub_distrib, card_filter]
    simp; ring
  have c6 : R + N.sz N.o + e + δ - 2 - S.card ≤ N.Z0.card + ∑ B ∈ N.It, N.net B := by
    have := hδ
    have e : ∑ B ∈ N.𝓑, N.net B = ∑ B ∈ N.𝓑, ((N.I0 B).card + (N.W B).card / 2 : ℚ) - ∑ B ∈ N.𝓑, (wt B.card : ℚ) := by
      rw [← sum_sub_distrib]; rfl
    rw [e] at this
    linarith
  have hSo : (S.card : ℚ) ≤ N.sz N.o := by
    exact_mod_cast card_le_card fun s hs => mem_filter.2 ⟨mem_univ _, N.hS s hs⟩
  -- every item receives its cost
  have key : ∀ B ∈ N.It, 2 * d * N.net B ≤ N.KK B := fun B hB => by
    obtain ⟨hB, hn⟩ := mem_filter.1 hB
    refine (net_le hd hos hB hn).2.resolve_right fun ⟨h3, h4⟩ => ?_
    rcases hex with hex | hex
    swap
    · exact hex B (mem_filter.2 ⟨hB, hn⟩) h4
    -- a point of another item is not a neighbour
    have h5 : ∀ w, N.Sg w → N.β w = 0 ∨ (∃ C ∈ N.𝓑, C ≠ B ∧ w ∈ N.I0 C) → False := by
      intro w hw h
      have h6 : w ∉ N.act B := fun h' => by
        rcases h with h | ⟨C, hC, hne, h⟩
        · have := beta_pos hB h'; omega
        · exact hne (beta_one (I0_one h) hC hB (I0_act h) h')
      obtain ⟨t, ht, h7⟩ := h4 w fun h => h6 (I0_act h)
      obtain ⟨D, hD, a1, a2⟩ := act_both (act_sg (I0_act ht)) hw h7
      exact h6 (beta_one (I0_one ht) hB hD (I0_act ht) a1 ▸ a2)
    have h6 : N.Z0.card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨-, a1, a2⟩ := mem_filter.1 hw
      exact h5 w a1 (Or.inl a2)
    have h7 : N.It = {B} := eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hB, hn⟩, fun C hC => by
      by_contra hne
      obtain ⟨hC, hn'⟩ := mem_filter.1 hC
      obtain ⟨w, hw⟩ := (net_le hd hos hC hn').1
      exact h5 w (act_sg (I0_act hw)) (Or.inr ⟨C, hC, hne, hw⟩)⟩
    rw [h6, h7, sum_singleton] at c6
    push_cast at c6
    linarith
  have key0 : ∀ w ∈ N.Z0, 2 * d ≤ ∑ x ∈ univ.filter N.Pay, N.ch0 w x := fun w hw => by
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hw
    have a3 : ∀ x ∈ U.nb w, N.Flat w x := fun x hx => by
      by_contra h
      obtain ⟨B, hB, h1, -⟩ := act_of a1 hx h
      have := beta_pos hB h1; omega
    have a4 : (U.nb w).card = d := U.deg w
    calc 2 * d = ∑ x ∈ U.nb w, 2 := by rw [sum_const, smul_eq_mul, a4, mul_comm]
      _ ≤ _ := (sum_le_sum fun x hx => flat_two a1 hx (a3 x hx)).trans
          (sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, flat_pay hd hx (a3 x hx)⟩)
  -- all charges together
  have t1 : ∑ B ∈ N.It, N.KK B + ∑ w ∈ N.Z0, ∑ x ∈ univ.filter N.Pay, N.ch0 w x = ∑ x ∈ univ.filter N.Pay, N.C x := by
    simp only [KK, C]
    rw [sum_comm, sum_comm (s := N.Z0), ← sum_add_distrib]
  have t2 : (∑ x ∈ univ.filter N.Pay, N.C x : ℕ) ≤
      (∑ x ∈ univ.filter (fun x => N.π x = N.o), N.C x : ℕ) + 2 * d * R := by
    have e1 : ∑ x ∈ univ.filter N.Pay, N.C x = ∑ X, ∑ x ∈ (univ.filter N.Pay).filter (fun x => N.π x = X), N.C x :=
      (sum_fiberwise _ _ _).symm
    rw [e1, ← sum_erase_add _ _ (mem_univ N.o), Nat.cast_add, add_comm]
    refine add_le_add ?_ ?_
    · exact_mod_cast sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    · rw [hR, mul_sum, Nat.cast_sum]
      refine sum_le_sum fun X hX => ?_
      have hX := ne_of_mem_erase hX
      by_cases h : 4 ≤ N.sz X
      · have e2 : ∑ x ∈ (univ.filter N.Pay).filter (fun x => N.π x = X), N.C x ≤
            N.sz X * d := by
          rw [sz, ← smul_eq_mul, ← sum_const]
          refine (sum_le_sum fun x hx => (C_le x).trans (pay_le hd ?_)).trans (sum_le_sum_of_subset fun x hx =>
            mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
          unfold Sg; rw [(mem_filter.1 hx).2]; omega
        have e2 : ((∑ x ∈ (univ.filter N.Pay).filter (fun x => N.π x = X), N.C x : ℕ) : ℚ) ≤
            N.sz X * d := by exact_mod_cast e2
        have h' : (4 : ℚ) ≤ N.sz X := by exact_mod_cast h
        rw [ite_eq_right (by omega)]
        nlinarith
      · rw [sum_eq_zero, Nat.cast_zero]
        · refine mul_nonneg (by linarith) ?_
          split_ifs with h
          · rw [h]; norm_num
          · have : (2 : ℚ) ≤ N.sz X := by exact_mod_cast (by have := hsz X; omega : 2 ≤ N.sz X)
            linarith
        · intro x hx
          obtain ⟨a1, a2⟩ := mem_filter.1 hx
          have a3 := (mem_filter.1 a1).2
          unfold Pay at a3
          rw [a2] at a3
          exact absurd a3 (not_or.2 ⟨hX, h⟩)
  have t4 : (∑ B ∈ N.It, N.KK B + ∑ w ∈ N.Z0, ∑ x ∈ univ.filter N.Pay, N.ch0 w x : ℚ) =
      (∑ x ∈ univ.filter N.Pay, N.C x : ℕ) := by exact_mod_cast t1
  have t5 := sum_le_sum key
  rw [← mul_sum] at t5
  have t6 := card_nsmul_le_sum _ _ _ key0
  rw [smul_eq_mul] at t6
  have t6 : (N.Z0.card * (2 * d) : ℚ) ≤ ∑ w ∈ N.Z0, ∑ x ∈ univ.filter N.Pay, N.ch0 w x := by exact_mod_cast t6
  have t7 := mul_le_mul_of_nonneg_left c6 (by positivity : (0 : ℚ) ≤ 2 * d)
  push_cast at t2 t4 t5 t6 t7 hpay
  linarith

lemma net_It : ∑ B ∈ N.𝓑, N.net B ≤ ∑ B ∈ N.It, N.net B := by
  rw [It, sum_filter]
  exact sum_le_sum fun B _ => by split_ifs <;> linarith

lemma two_o (hd : 8 ≤ d) (hne : S.Nonempty) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y)) :
    2 ≤ N.sz N.o := by
  obtain ⟨s, hs⟩ := hne
  have : (U.nb s).Nonempty := card_pos.1 (by rw [show (U.nb s).card = d from U.deg s]; omega)
  obtain ⟨y, hy⟩ := this
  obtain ⟨y', hy', h⟩ := h1 s hs y hy
  refine le_trans (le_of_eq (card_pair (nb_ne (mem_um.1 h).1)).symm) (card_le_card fun v hv => ?_)
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · simp [N.hS _ hs]
  · simp [N.hS _ hy']

/-- **Theorem C'** of `lovasz/FACE_CYCLES.md`, without a group. Each point has `d ≥ 8` neighbours on at most two
umbrellas. If every umbrella at a point of `S` contains a point of `S`, and the points of `S` have less than `2d`
neighbours in `S` together, then no failure has `S` in one part: `e + δ ≥ 4`, where `δ` is a credit from blocks that
cost less than nothing. -/
theorem no_bad' (hd : 8 ≤ d) (hne : S.Nonempty) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y))
    (h2 : ∑ s ∈ S, (U.nb s ∩ S).card < 2 * d) {e : ℕ} (hcnt : N.Cnt e) {δ : ℚ}
    (hδ : ∑ B ∈ N.𝓑, N.net B + δ ≤ ∑ B ∈ N.It, N.net B) (he : 4 ≤ e + δ) : False := by
  refine core hd (two_o hd hne h1) hcnt hδ (Or.inl (by linarith)) ?_
  have t := pay_o hd h1 h2 (two_o (N := N) hd hne h1)
  have t0 : ∑ x ∈ univ.filter (fun x => N.π x = N.o), N.C x ≤ _ := sum_le_sum fun x _ => C_le x
  have t : (((∑ x ∈ univ.filter (fun x => N.π x = N.o), N.C x : ℕ) : ℚ) + 2 * d * S.card : ℚ) <
      2 * d * (N.sz N.o + 2) := by exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right t0 _) t
  have : (0 : ℚ) ≤ 2 * d * (e + δ - 4) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem no_bad (hd : 8 ≤ d) (hne : S.Nonempty) (h1 : ∀ s ∈ S, ∀ y ∈ U.nb s, ∃ y' ∈ S, y' ∈ U.um s (U.u s y))
    (h2 : ∑ s ∈ S, (U.nb s ∩ S).card < 2 * d) (N : Bad U S P) (hcnt : N.Cnt 4) : False :=
  no_bad' hd hne h1 h2 hcnt (δ := 0) (by rw [add_zero]; exact net_It) (by norm_num)

end Bad
end FaceCycles
