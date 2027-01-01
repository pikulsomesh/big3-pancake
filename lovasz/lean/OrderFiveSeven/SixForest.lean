import OrderFiveSeven.Checked.SixX
import OrderFiveSeven.Checked.SixF24
import OrderFiveSeven.Checked.SixF72
import OrderFiveSeven.Checked.SixF156a
import OrderFiveSeven.Checked.SixF156b
import OrderFiveSeven.Checked.SixF156c
import OrderFiveSeven.Checked.SixP
import OrderFiveSeven.Checked.SixE0
import OrderFiveSeven.Checked.SixE1
import OrderFiveSeven.Checked.SixE2
import OrderFiveSeven.Checked.SixE3
import OrderFiveSeven.Checked.SixE4

/-! In every finite group with |ac| = |bc| = 7, `(ab)³ = 1` and `(abacac)² = 1`, there is a forest around the six points of this
closed walk. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset Tits Tiling

theorem sixC : SixC := ⟨sixP, fun i hi => by interval_cases i; exacts [sixE0, sixE1, sixE2, sixE3, sixE4]⟩

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

lemma base_ok (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1) (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7) :
    ∀ w ∈ base 7 7, ev a b c w = 1 := by
  have h7 : (a * c) ^ 7 = 1 := by rw [← hl]; exact pow_orderOf_eq_one _
  have h7' : (b * c) ^ 7 = 1 := by rw [← hm]; exact pow_orderOf_eq_one _
  intro w hw
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [ev_cons] using I.a2
  · simpa [ev_cons] using I.b2
  · simpa [ev_cons] using I.c2
  · rw [← h3]; simp [ev_cons, pow_succ, mul_assoc]
  · rw [ev_rep]; simpa [ev_cons] using h7'
  · rw [ev_rep]; simpa [ev_cons] using h7

/-- a certificate, without the condition on `⟨b, c⟩` and its conjugate -/
lemma ed_spec (I : TheoremD.Invs a b c) (hB : ∀ w ∈ base 7 7, ev a b c w = 1) {C : ED} {R : List (List ℕ)} {w : List ℕ}
    (h : C.ok 7 7 R w = true) (hR : ∀ v ∈ R, ev a b c v = 1) : ev a b c w = 1 := by
  obtain ⟨h1, h2⟩ := thm_ok h
  have := h1.word I.a2 I.b2 I.c2 (fun v hv => (List.mem_append.1 hv).elim (hB v) (hR v)) (1 : G) (by simp) h2
  simpa [OrderFive.ac] using this

lemma bc_false (hm : orderOf (b * c) = 7) (h : ev a b c [1, 2] = 1) : False := by
  have : b * c = 1 := by simpa [ev_cons] using h
  rw [this, orderOf_one] at hm; norm_num at hm

theorem six_forest (I : TheoremD.Invs a b c) (X : Odd3 χ a b c) (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7) (hw : ev a b c sixW = 1) (hv : Even (Nat.card (G ⧸ 𝔻))) :
    (sixPts a b c).card = 6 ∧ ∃ T : Finset G, JoinsAll a b ((sixPts a b c : Finset (G ⧸ 𝔻)) : Set (G ⧸ 𝔻)) T ∧
      2 * T.card + 6 = Nat.card (G ⧸ 𝔻) := by
  classical
  have hB := base_ok I h3 hl hm
  by_cases hfree : ∀ x ∈ 𝔻, a * x * a ∈ 𝔻 → x = 1
  swap
  · -- the group with 336 elements
    push Not at hfree
    obtain ⟨d, hd, hd', hd1⟩ := hfree
    obtain ⟨x, hx, e⟩ := exists_dw I (by rw [hm]; norm_num) hd
    obtain ⟨y, hy, e'⟩ := exists_dw I (by rw [hm]; norm_num) (inv_mem hd')
    rw [hm] at hx hy
    have e1 : ev a b c (ovW x y) = 1 := by
      rw [ovW, ev_cons, ev_append, ev_cons, e, e', let0]; group
    have hlt : ∀ g ∈ ovW x y, g < 3 := by
      intro g hg
      simp only [ovW, List.mem_cons, List.mem_append] at hg
      rcases hg with rfl | hg | rfl | hg
      exacts [by norm_num, dw_lt3 x hx g hg, by norm_num, dw_lt3 y hy g hg]
    have hp := even_of_one X hlt e1
    have hx0 : x ≠ 0 := fun h => hd1 (by rw [← e, h]; simp [ev_dw])
    have hy0 : y ≠ 0 := fun h => hd1 (by
      have h1 : (a * d * a)⁻¹ = 1 := by rw [← e', h]; simp [ev_dw]
      have h2 : a * d * a = 1 := inv_eq_one.1 h1
      have h3 : d = a * (a * d * a) * a := by
        rw [show a * (a * d * a) * a = (a * a) * d * (a * a) by group, I.a2]; simp
      rw [h3, h2, mul_one, I.a2])
    by_cases h5 : x = 5 ∧ y = 5
    · obtain ⟨rfl, rfl⟩ := h5
      have hR : ∀ w ∈ SixF24_R, ev a b c w = 1 := by
        intro w hw'
        simp only [SixF24_R, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        exacts [hw, e1]
      refine fin_forest SixF24_ok I hB hR hgen fun w hw' h => ?_
      obtain ⟨v, hv, e2⟩ := rep_word I X hm (fun w hw => SixF24_ok.lt w (List.mem_append_right _ hw)) hw' h
      obtain ⟨C, hC⟩ := bcL_spec SixF24_rep hv
      refine bc_false (a := a) hm (ed_spec I hB hC fun u hu => ?_)
      rcases List.mem_append.1 hu with hu | hu
      exacts [hR u hu, by rw [List.mem_singleton.1 hu]; exact e2]
    · have hmem : ovW x y ∈ ovL := by
        refine List.mem_map.2 ⟨(x, y), List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩, ?_⟩, rfl⟩
        have hxy : (x + y) % 2 = 0 := by
          have h1 : (dw x).length % 2 = x % 2 := by simp [dw]
          have h2 : (dw y).length % 2 = y % 2 := by simp [dw]
          rw [evenL, Nat.beq_eq] at hp
          have h4 : (ovW x y).length = (dw x).length + (dw y).length + 2 := by simp [ovW]; omega
          change (ovW x y).length % 2 = 0 at hp
          omega
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true]
        exact ⟨⟨Nat.pos_of_ne_zero hx0, Nat.pos_of_ne_zero hy0⟩, hxy, h5⟩
      obtain ⟨C, hC⟩ := bcL_spec ovL_ok hmem
      refine (bc_false (a := a) hm (ed_spec I hB hC fun u hu => ?_)).elim
      rcases List.mem_append.1 hu with hu | hu
      exacts [by rw [List.mem_singleton.1 hu]; exact hw, by rw [List.mem_singleton.1 hu]; exact e1]
  have O : OkS a b c 7 7 := ⟨⟨I, h3, hl, hm, hfree⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  -- the finite groups
  have fin : ∀ {A : OrderFive.Data} {R S reps : List (List ℕ)}, FinC A R S reps → (∀ v ∈ R, ev a b c v = 1) →
      (∃ cs, runL 7 7 R ((repL reps).map fun w => [w]) cs = true) → (sixPts a b c).card = 6 ∧
        ∃ T : Finset G, JoinsAll a b ((sixPts a b c : Finset (G ⧸ 𝔻)) : Set (G ⧸ 𝔻)) T ∧ 2 * T.card + 6 = Nat.card (G ⧸ 𝔻) := by
    intro A R S reps F hR hC
    refine fin_forest F I hB hR hgen fun w hw' h => ?_
    obtain ⟨v, hv, e2⟩ := rep_word I X hm (fun w hw => F.lt w (List.mem_append_right _ hw)) hw' h
    exact runL_spec O.toOk hC hR (List.mem_map_of_mem (f := fun w => [w]) hv) (by simpa using e2)
  have R2 : ∀ {p q : List ℕ}, ev a b c p = 1 → ∀ v ∈ [sixW, p], ev a b c v = 1 := fun h v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl; exacts [hw, h]
  have R3 : ∀ {p q : List ℕ}, ev a b c p = 1 → ev a b c q = 1 → ∀ v ∈ [sixW, p, q], ev a b c v = 1 := fun h h' v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl; exacts [hw, h, h']
  have f72 : ev a b c (cyc (dig 8774)) = 1 → _ := fun h => fin SixF72_ok (R2 (q := []) h) SixF72_rep
  have hw' : ∀ v ∈ [sixW], ev a b c v = 1 := by simpa using hw
  by_cases hno : NoExtra a b c extra77 extraP77
  · -- the count
    let cs := (triM 7 7 (by norm_num) (by norm_num)).toCoxeterSystem
    obtain ⟨π, hπ⟩ := exists_map (l := 7) (m := 7) (by norm_num) (by norm_num) cs I.a2 I.b2 I.c2 h3
      (by rw [← hm]; exact pow_orderOf_eq_one _) (by rw [← hl]; exact pow_orderOf_eq_one _)
    have S : Qu cs a b c π := ⟨hπ 0, hπ 1, hπ 2⟩
    have H : Pts a b c 𝔻 := ⟨⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, a_not O⟩
    have hZ := six_points O X hw sixC H
    have hN : Nat.card 𝔻 = 14 := (card_dihedral I).trans (by rw [hm])
    have hd : (nbrs a 𝔻).ncard = 14 := by
      have h1 : nbrs a 𝔻 = (fun d : G => ((d * a : G) : G ⧸ 𝔻)) '' (𝔻 : Set G) := by
        ext p; simp [nbrs, eq_comm]
      rw [h1, Set.InjOn.ncard_image]
      · exact hN
      · intro d hd d' hd' h
        have h1 := QuotientGroup.eq.1 h
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2] at h1
        exact inv_mul_eq_one.1 (hfree _ (mul_mem (inv_mem hd) hd') (by simpa only [mul_assoc] using h1))
    refine ⟨hZ.card, ?_⟩
    have hfew : (nbrs a 𝔻).ncard * (exZ (tri a b 𝔻) (sixPts a b c)).card + 2 * (3 * Nat.card 𝔻) < 2 * (3 * Nat.card 𝔻) * (nbrs a 𝔻).ncard := by
      rw [hd, hN]
      have := (card_le_card exZ_sub).trans (two_card O X hw sixC H)
      omega
    obtain ⟨T, hT, hT'⟩ := forest_of_cuts H (by rw [hd]; norm_num) hv (Z := sixPts a b c) (by rw [hZ.card]; decide) (by rw [hZ.card]; norm_num)
      hfew fun B hB1 hB2 hB3 => six_cut S O (tab77_ok O hno) (Or.inl ⟨rfl, rfl, rfl⟩) X H hZ B hB1 hB2 hB3
    exact ⟨T, hT, by rw [← hT', hZ.card]⟩
  · -- one of the assumed relations
    have h1 : (∃ n ∈ extra77, ev a b c (cyc (dig n)) = 1) ∨ ∃ p ∈ extraP77, ev a b c (cyc (dig p.1)) = 1 ∧ ev a b c (cyc (dig p.2)) = 1 := by
      by_contra h
      push Not at h
      exact hno ⟨h.1, h.2⟩
    rcases h1 with ⟨n, hn, e⟩ | ⟨p, hp, e, e'⟩
    · by_cases h4 : n = 8774 ∨ n = 10888 ∨ n = 9898 ∨ n = 13402
      · rcases h4 with rfl | rfl | rfl | rfl
        · exact f72 e
        · obtain ⟨C, hC⟩ := to72_0; exact f72 (big_elem O.toOk hC (R2 (q := []) e))
        · obtain ⟨C, hC⟩ := to72_1; exact f72 (big_elem O.toOk hC (R2 (q := []) e))
        · exact fin SixF156a_ok (R2 (q := []) e) SixF156a_rep
      · refine (runL_spec O.toOk exX_ok hw' (w := [cyc (dig n)]) (List.mem_append_left _ (List.mem_map.2 ⟨n, List.mem_filter.2 ⟨hn, ?_⟩, rfl⟩)) (by simpa using e)).elim
        simpa [← Bool.not_eq_true, Nat.beq_eq] using h4
    · by_cases h4 : p = (22359, 40349) ∨ p = (15163, 40349) ∨ p = (1365, 26214) ∨ p = (17476, 11308)
      · rcases h4 with rfl | rfl | rfl | rfl
        · obtain ⟨C, hC⟩ := to72_2; exact f72 (big_elem O.toOk hC (R3 e e'))
        · obtain ⟨C, hC⟩ := to72_3; exact f72 (big_elem O.toOk hC (R3 e e'))
        · exact fin SixF156b_ok (R3 e e') SixF156b_rep
        · exact fin SixF156c_ok (R3 e e') SixF156c_rep
      · refine (runL_spec O.toOk exX_ok hw' (w := [cyc (dig p.1), cyc (dig p.2)]) (List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, rfl⟩))
          (by simpa using ⟨e, e'⟩)).elim
        obtain ⟨p, q⟩ := p
        simpa [← Bool.not_eq_true, Nat.beq_eq, ← not_and_or] using h4

end OrderFiveSeven

#print axioms OrderFiveSeven.six_forest
