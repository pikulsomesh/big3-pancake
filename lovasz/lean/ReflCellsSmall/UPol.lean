import ReflCellsSmall.UMan

/-! Lines with two points in a part that contains pairs of points on lines through two poles. -/

namespace ReflCellsSmall.U

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma Te.le_two (H : Te g μ m 𝓚) {𝓡 : Finset (Finset P)} (h𝓡 : 𝓡 ⊆ 𝓚) {q t : P} (h : q ≠ t) :
    (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card ≤ 2 := by
  by_contra hc
  obtain ⟨κ, hκ⟩ := card_pos.1 (by omega : 0 < (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card)
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hκ
  have h4 := H.two κ (h𝓡 h1) q h2 t h3 h
  have h5 := card_le_card (filter_subset_filter (fun κ => q ∈ κ ∧ t ∈ κ) h𝓡)
  omega

lemma Te.le_one (H : Te g μ m 𝓚) {𝓡 : Finset (Finset P)} (h𝓡 : 𝓡 ⊆ 𝓚) {q t : P} (h : q ≠ t) {κ : Finset P}
    (hκ : κ ∈ 𝓚) (hκ' : κ ∉ 𝓡) (hq : q ∈ κ) (ht : t ∈ κ) : (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card ≤ 1 := by
  have h4 := H.two κ hκ q hq t ht h
  have h5 : (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ) ⊆ (𝓚.filter fun κ => q ∈ κ ∧ t ∈ κ).erase κ := fun x hx => by
    obtain ⟨a, b⟩ := mem_filter.1 hx
    exact mem_erase.2 ⟨fun e => hκ' (e ▸ a), mem_filter.2 ⟨h𝓡 a, b⟩⟩
  have h6 := card_le_card h5
  rw [card_erase_of_mem (mem_filter.2 ⟨hκ, hq, ht⟩), h4] at h6
  exact h6

lemma deg_eq {Y : Finset P} {𝓡 : Finset (Finset P)} (h2 : ∀ κ ∈ 𝓡, (κ ∩ Y).card = 2) {q : P} (hq : q ∈ Y) :
    (𝓡.filter fun κ => q ∈ κ).card = ∑ t ∈ Y, if t = q then 0 else (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card := by
  have e : ∀ t ∈ Y, (if t = q then 0 else (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card) =
      ∑ κ ∈ 𝓡.filter (fun κ => q ∈ κ), if t ∈ (κ ∩ Y).erase q then 1 else 0 := by
    intro t ht
    rw [← card_filter, filter_filter]
    split_ifs with h
    · subst h; symm; rw [card_eq_zero, filter_eq_empty_iff]
      rintro κ - ⟨-, h⟩; simp at h
    · congr 1; ext κ; simp [h, ht]
  rw [sum_congr rfl e, sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun κ hκ => ?_
  obtain ⟨h3, h4⟩ := mem_filter.1 hκ
  rw [← card_filter]
  have h5 : Y.filter (fun t => t ∈ (κ ∩ Y).erase q) = (κ ∩ Y).erase q := by
    ext t; simp only [mem_filter, mem_erase, mem_inter]; tauto
  rw [h5, card_erase_of_mem (mem_inter.2 ⟨h4, hq⟩), h2 κ h3]

lemma Te.deg_le (H : Te g μ m 𝓚) {Y : Finset P} {𝓡 : Finset (Finset P)} (h𝓡 : 𝓡 ⊆ 𝓚) (h2 : ∀ κ ∈ 𝓡, (κ ∩ Y).card = 2)
    {q : P} (hq : q ∈ Y) : (𝓡.filter fun κ => q ∈ κ).card + 2 ≤ 2 * Y.card := by
  rw [deg_eq h2 hq, ← sum_erase_add _ _ hq, ite_eq_left rfl, add_zero]
  have h1 : ∑ t ∈ Y.erase q, (if t = q then 0 else (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card) ≤ (Y.erase q).card • 2 := by
    refine sum_le_card_nsmul _ _ _ fun t ht => ?_
    rw [ite_eq_right (ne_of_mem_erase ht)]
    exact H.le_two h𝓡 (ne_of_mem_erase ht).symm
  have h3 := card_erase_add_one hq
  rw [smul_eq_mul] at h1
  omega

/-- **Two points on a line with a pole.** -/
lemma Te.pole (H : Te g μ m 𝓚) {Y : Finset P} {𝓡 : Finset (Finset P)} (h𝓡 : 𝓡 ⊆ 𝓚) (h2 : ∀ κ ∈ 𝓡, (κ ∩ Y).card = 2)
    {q q' c : P} (hq : q ∈ Y) (hq' : q' ∈ Y) (hc : c ∉ Y) (hne : q ≠ q') {κ₁ : Finset P} (hκ : κ₁ ∈ 𝓚) (k1 : q ∈ κ₁)
    (k2 : q' ∈ κ₁) (k3 : c ∈ κ₁) (hcR : ∀ κ ∈ 𝓡, c ∉ κ) :
    (𝓡.filter fun κ => q ∈ κ).card + (𝓡.filter fun κ => q' ∈ κ).card + 2 * (Y ∩ nb3 𝓚 c).card ≤ 2 * Y.card + 4 := by
  have cq : q ≠ c := fun h => hc (h ▸ hq)
  have cq' : q' ≠ c := fun h => hc (h ▸ hq')
  have nq : q ∈ nb3 𝓚 c := mem_nb3.2 ⟨cq, κ₁, hκ, k3, k1⟩
  have nq' : q' ∈ nb3 𝓚 c := mem_nb3.2 ⟨cq', κ₁, hκ, k3, k2⟩
  have sy : ∀ {p q}, q ∈ nb3 𝓚 p → p ∈ nb3 𝓚 q := fun {p q} h => by
    obtain ⟨h1, κ, h2, h3, h4⟩ := mem_nb3.1 h
    exact mem_nb3.2 ⟨h1.symm, κ, h2, h4, h3⟩
  have pos : ∀ {q t : P}, t ≠ q → 0 < (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card → t ∈ nb3 𝓚 q := fun {q t} h h' => by
    obtain ⟨κ, hκ⟩ := card_pos.1 h'
    obtain ⟨a, b, d⟩ := mem_filter.1 hκ
    exact mem_nb3.2 ⟨h, κ, h𝓡 a, b, d⟩
  -- a point next to the pole
  have near : ∀ q, q ∈ nb3 𝓚 c → ∀ t ∈ nb3 𝓚 c, (if t = q then 0 else (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card) ≤
      if t ∈ nb3 𝓚 c ∩ nb3 𝓚 q then 1 else 0 := by
    intro q hq t ht
    split_ifs with h h1 h1
    · omega
    · omega
    · have h3 := H.tri (x := t) hq ht (mem_inter.1 h1).2
      exact H.le_one h𝓡 (Ne.symm h) h3 (fun h4 => hcR _ h4 (by simp)) (by simp) (by simp)
    · by_contra h3
      exact h1 (mem_inter.2 ⟨ht, pos h (by omega)⟩)
  have key : ∀ t ∈ Y, (if t = q then 0 else (𝓡.filter fun κ => q ∈ κ ∧ t ∈ κ).card) +
      (if t = q' then 0 else (𝓡.filter fun κ => q' ∈ κ ∧ t ∈ κ).card) + 2 * (if t ∈ nb3 𝓚 c then 1 else 0) ≤
      2 + (if t ∈ nb3 𝓚 c ∩ nb3 𝓚 q then 1 else 0) + if t ∈ nb3 𝓚 c ∩ nb3 𝓚 q' then 1 else 0 := by
    intro t ht
    by_cases h : t ∈ nb3 𝓚 c
    · have a1 := near q nq t h
      have a2 := near q' nq' t h
      rw [ite_eq_left h]
      omega
    · have t1 : t ≠ q := fun e => h (e ▸ nq)
      have t2 : t ≠ q' := fun e => h (e ▸ nq')
      rw [ite_eq_right h, ite_eq_right t1, ite_eq_right t2]
      have b1 := H.le_two h𝓡 t1.symm
      have b2 := H.le_two h𝓡 t2.symm
      by_contra hno
      have n1 := pos t1 (by omega)
      have n2 := pos t2 (by omega)
      have h3 := H.tri (y := q) (z := q') (x := t) (mem_nb3.2 ⟨hne.symm, κ₁, hκ, k1, k2⟩) n1 n2
      have h4 : ({t, q, q'} : Finset P) ∉ 𝓡 := fun h4 => by
        have h5 := h2 _ h4
        rw [inter_eq_left.2 (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption),
          H.c3 _ h3] at h5
        omega
      have b3 := H.le_one h𝓡 t1.symm h3 h4 (by simp) (by simp)
      have b4 := H.le_one h𝓡 t2.symm h3 h4 (by simp) (by simp)
      omega
  have s := sum_le_sum key
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← deg_eq h2 hq, ← deg_eq h2 hq', ← mul_sum,
    ← card_filter, ← card_filter, ← card_filter, filter_mem_eq_inter, sum_const, smul_eq_mul] at s
  have c1 : (Y.filter fun t => t ∈ nb3 𝓚 c ∩ nb3 𝓚 q).card ≤ (nb3 𝓚 c ∩ nb3 𝓚 q).card :=
    card_le_card fun t ht => (mem_filter.1 ht).2
  have c2 : (Y.filter fun t => t ∈ nb3 𝓚 c ∩ nb3 𝓚 q').card ≤ (nb3 𝓚 c ∩ nb3 𝓚 q').card :=
    card_le_card fun t ht => (mem_filter.1 ht).2
  have d1 := H.com c q nq
  have d2 := H.com c q' nq'
  omega

/-- **Lines with two points in a part**, with pairs of points. -/
lemma Ce.mant (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒) {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y) {𝓡 : Finset (Finset P)} (h𝓡 : 𝓡 ⊆ 𝓚)
    (h2 : ∀ κ ∈ 𝓡, (κ ∩ pts bag π Y).card = 2) (hcR : ∀ κ ∈ 𝓡, ∀ c ∈ C, c ∉ κ) :
    ∃ W₀ W₁ T, Even W₀ ∧ W₀ + W₁ = ww bag M π Y ∧ 2 * 𝓡.card + W₀ * W₀ + W₁ * W₁ ≤
      ww bag M π Y * (pts bag π Y).card + 2 * ww bag M π Y + T ∧
      T + 2 * uu bag C M π Y ≤ 2 * uu bag C M π Y * (pts bag π Y).card ∧ T ≤ m * uu bag C M π Y := by
  have K := H.bg
  set A := pts bag π Y with hA
  set W := A ∩ M with hW
  set r : P → ℕ := fun q => (𝓡.filter fun κ => q ∈ κ).card with hr
  have nC : ∀ c ∈ C, c ∉ A := fun c hc h => hY ⟨c, hc, mem_pts.1 h⟩
  obtain ⟨c₀, c₁, Pl, po, po2, -⟩ := K.po
  have hm : ∀ q, ∃ q' c, q ∈ M → q' ≠ q ∧ bag q' = bag q ∧ c ∈ C ∧ (c = c₀ ∨ c = c₁) ∧ (∃ κ ∈ 𝓚, q ∈ κ ∧ q' ∈ κ ∧ c ∈ κ) ∧
      ((c₀ ∈ C ∧ ∃ κ ∈ 𝓚, q ∈ κ ∧ q' ∈ κ ∧ c₀ ∈ κ) → c = c₀) := by
    intro q
    by_cases hq : q ∈ M
    · obtain ⟨h1, q', h3, h4⟩ := K.mt q hq
      obtain ⟨c, hc⟩ := po q q' h3.symm h4.symm h1
      obtain ⟨a4, a6, κ, a1, a2, a3, a5⟩ := po2 c q q' hc
      by_cases h : c₀ ∈ C ∧ ∃ κ ∈ 𝓚, q ∈ κ ∧ q' ∈ κ ∧ c₀ ∈ κ
      · exact ⟨q', c₀, fun _ => ⟨h3, h4, h.1, Or.inl rfl, h.2, fun _ => rfl⟩⟩
      · exact ⟨q', c, fun _ => ⟨h3, h4, a4, a6, ⟨κ, a1, a2, a3, a5⟩, fun h' => absurd h' h⟩⟩
    · exact ⟨q, q, fun h => absurd h hq⟩
  choose f c hf using hm
  have fM : ∀ q ∈ W, f q ∈ W := by
    intro q hq
    obtain ⟨h1, h3⟩ := mem_inter.1 hq
    obtain ⟨a1, a2, -⟩ := hf q h3
    have h4 := (K.mt q h3).1
    have h5 : f q ∉ C := fun h => h4 ((K.Cb _ h q).1 a2.symm)
    exact mem_inter.2 ⟨mem_pts.2 (by rw [a2]; exact mem_pts.1 h1), (K.pr _ _ a1 a2 h5).1⟩
  have ff : ∀ q ∈ W, f (f q) = q := by
    intro q hq
    have h3 := (mem_inter.1 hq).2
    have h4 := (mem_inter.1 (fM q hq)).2
    obtain ⟨a1, a2, -⟩ := hf q h3
    obtain ⟨b1, b2, -⟩ := hf _ h4
    exact K.le2 (f q) (K.mt _ h4).1 _ _ b1 a1.symm b2 a2.symm
  have e1 : ∑ q ∈ W, r (f q) = ∑ q ∈ W, r q := sum_nbij' f f fM fM ff ff fun _ _ => rfl
  set F₀ := W.filter fun q => c q = c₀ with hF₀
  set F₁ := W.filter fun q => ¬ c q = c₀ with hF₁
  have e2 : F₀.card + F₁.card = W.card := card_filter_add_card_filter_not _
  have near : ∀ q ∈ W, q ∈ nb3 𝓚 (c q) := by
    intro q hq
    obtain ⟨h1, h3⟩ := mem_inter.1 hq
    obtain ⟨-, -, a3, -, ⟨κ, k1, k2, -, k4⟩, -⟩ := hf q h3
    exact mem_nb3.2 ⟨fun h => nC _ a3 (h ▸ h1), κ, k1, k4, k2⟩
  have pt : ∀ q ∈ W, r q + r (f q) + 2 * (A ∩ nb3 𝓚 (c q)).card ≤ 2 * A.card + 4 := by
    intro q hq
    obtain ⟨h1, h3⟩ := mem_inter.1 hq
    obtain ⟨a1, -, a3, -, ⟨κ, k1, k2, k3, k4⟩, -⟩ := hf q h3
    exact H.tet.pole h𝓡 h2 h1 (mem_inter.1 (fM q hq)).1 (nC _ a3) a1.symm k1 k2 k3 k4 fun κ h => hcR κ h _ a3
  have i0 : ∀ q ∈ F₀, F₀.card ≤ (A ∩ nb3 𝓚 (c q)).card := fun q hq => card_le_card fun x hx => by
    obtain ⟨x1, x2⟩ := mem_filter.1 hx
    have := near x x1
    rw [x2, ← (mem_filter.1 hq).2] at this
    exact mem_inter.2 ⟨(mem_inter.1 x1).1, this⟩
  have c1 : ∀ q ∈ F₁, c q = c₁ := fun q hq => by
    obtain ⟨x1, x2⟩ := mem_filter.1 hq
    exact (hf q (mem_inter.1 x1).2).2.2.2.1.resolve_left x2
  have i1 : ∀ q ∈ F₁, F₁.card ≤ (A ∩ nb3 𝓚 (c q)).card := fun q hq => card_le_card fun x hx => by
    have := near x (mem_filter.1 hx).1
    rw [c1 x hx, ← c1 q hq] at this
    exact mem_inter.2 ⟨(mem_inter.1 (mem_filter.1 hx).1).1, this⟩
  have s1 := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, e1, ← mul_sum, sum_const, smul_eq_mul,
    ← sum_filter_add_sum_filter_not W (fun q => c q = c₀) fun q => (A ∩ nb3 𝓚 (c q)).card] at s1
  have s2 := card_nsmul_le_sum _ _ _ i0
  have s3 := card_nsmul_le_sum _ _ _ i1
  rw [smul_eq_mul] at s2 s3
  have e3 : ∑ q ∈ A, r q = 2 * 𝓡.card := by
    have : ∀ q ∈ A, r q = ∑ κ ∈ 𝓡, if q ∈ κ then 1 else 0 := fun q _ => card_filter _ _
    rw [sum_congr rfl this, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun κ hκ => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_comm, h2 κ hκ]
  have e4 : ∑ q ∈ A ∩ M, r q + ∑ q ∈ A \ M, r q = ∑ q ∈ A, r q := by
    rw [← sum_union (disjoint_sdiff_inter A M).symm, union_comm, sdiff_union_inter]
  have e5 : (A \ M).card = uu bag C M π Y := by
    unfold uu; congr 1; ext p
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1, fun h' => nC p h' h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have ev : Even F₀.card := by
    have h1 : ∑ q ∈ F₀, (1 : ZMod 2) = 0 := by
      refine sum_involution (fun q _ => f q) (fun _ _ => by decide) (fun q hq _ => ?_) (fun q hq => ?_) fun q hq => ?_
      · exact (hf q (mem_inter.1 (mem_filter.1 hq).1).2).1
      · obtain ⟨h1, h2⟩ := mem_filter.1 hq
        have h3 := fM q h1
        refine mem_filter.2 ⟨h3, (hf _ (mem_inter.1 h3).2).2.2.2.2.2 ?_⟩
        obtain ⟨-, -, a3, -, ⟨κ, k1, k2, k3, k4⟩, -⟩ := hf q (mem_inter.1 h1).2
        rw [h2] at a3 k4
        exact ⟨a3, κ, k1, k3, by rw [ff q h1]; exact k2, k4⟩
      · exact ff q (mem_filter.1 hq).1
    rw [sum_const, nsmul_eq_mul, mul_one] at h1
    exact (ZMod.natCast_eq_zero_iff_even).1 h1
  refine ⟨F₀.card, F₁.card, ∑ q ∈ A \ M, r q, ev, e2, ?_, ?_, ?_⟩
  · rw [← e3, ← e4]
    change ∑ q ∈ W, r q + _ + _ + _ ≤ W.card * A.card + 2 * W.card + _
    have : W.card * (2 * A.card + 4) = 2 * (W.card * A.card) + 4 * W.card := by ring
    change _ + 2 * (∑ q ∈ F₀, _ + ∑ q ∈ F₁, _) ≤ _ at s1
    omega
  · rw [← e5]
    have := sum_le_sum fun q (hq : q ∈ A \ M) => H.tet.deg_le h𝓡 h2 (mem_sdiff.1 hq).1
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at this
    calc _ = ∑ q ∈ A \ M, r q + (A \ M).card * 2 := by rw [mul_comm]
      _ ≤ _ := this
      _ = _ := by ring
  · rw [← e5, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q _ => ?_
    rw [← H.tet.dg q]
    exact card_le_card (filter_subset_filter _ h𝓡)

end ReflCellsSmall.U
