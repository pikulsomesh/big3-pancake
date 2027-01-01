import ReflCellsSmall.TPol
import ReflCellsSmall.TChn

/-! Chains of length 4: the points next to a point form octahedra. -/

namespace ReflCellsSmall.T

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma sw1 {x y z : P} (h : ({x, y, z} : Finset P) ∈ 𝓚) : ({y, x, z} : Finset P) ∈ 𝓚 := by rwa [insert_comm]
lemma sw2 {x y z : P} (h : ({x, y, z} : Finset P) ∈ 𝓚) : ({x, z, y} : Finset P) ∈ 𝓚 := by rwa [pair_comm]

lemma Te.ne3 (H : Te g μ m 𝓚) {x y z : P} (h : ({x, y, z} : Finset P) ∈ 𝓚) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have h1 := H.c3 _ h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [insert_eq_of_mem (by simp)] at h1; have := card_le_two (a := x) (b := z); omega
  · rw [insert_eq_of_mem (by simp)] at h1; have := card_le_two (a := y) (b := x); omega
  · rw [pair_eq_singleton] at h1; have := card_le_two (a := x) (b := y); omega

lemma Te.mk3 (H : Te g μ m 𝓚) {κ : Finset P} (hκ : κ ∈ 𝓚) {x y z : P} (hx : x ∈ κ) (hy : y ∈ κ) (hz : z ∈ κ)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : ({x, y, z} : Finset P) ∈ 𝓚 := by
  have : ({x, y, z} : Finset P) = κ := eq_of_subset_of_card_le (fun t ht => by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption) (by
    rw [H.c3 κ hκ, card_insert_of_notMem (by simp [h1, h2]), card_pair h3])
  rwa [this]

/-- Not three lines on two points. -/
lemma Te.three (H : Te g μ m 𝓚) {p s x y z : P} (hx : ({p, s, x} : Finset P) ∈ 𝓚) (hy : ({p, s, y} : Finset P) ∈ 𝓚)
    (hz : ({p, s, z} : Finset P) ∈ 𝓚) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : False := by
  have n1 := H.ne3 hx
  have n2 := H.ne3 hy
  have n3 := H.ne3 hz
  have h4 := H.two _ hx p (by simp) s (by simp) n1.1
  have ne : ∀ {x y : P}, x ≠ y → p ≠ x → s ≠ x → ({p, s, x} : Finset P) ≠ {p, s, y} := fun {x y} h a b e => by
    have : x ∈ ({p, s, y} : Finset P) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with r | r | r
    exacts [a r.symm, b r.symm, h r]
  have h5 : ({({p, s, x} : Finset P), {p, s, y}, {p, s, z}} : Finset (Finset P)) ⊆ 𝓚.filter fun κ => p ∈ κ ∧ s ∈ κ := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [mem_filter.2 ⟨hx, by simp⟩, mem_filter.2 ⟨hy, by simp⟩, mem_filter.2 ⟨hz, by simp⟩]
  have h6 := card_le_card h5
  rw [h4, card_insert_of_notMem (by simp [ne h1 n1.2.1 n1.2.2, ne h2 n1.2.1 n1.2.2]), card_pair (ne h3 n2.2.1 n2.2.2)] at h6
  omega

lemma Te.other (H : Te g μ m 𝓚) {p q a : P} (h : ({p, q, a} : Finset P) ∈ 𝓚) : ∃ x, x ≠ a ∧ ({p, q, x} : Finset P) ∈ 𝓚 := by
  have n1 := H.ne3 h
  have h4 := H.two _ h p (by simp) q (by simp) n1.1
  obtain ⟨κ, hκ, hne⟩ := exists_mem_ne (by omega : 1 < (𝓚.filter fun κ => p ∈ κ ∧ q ∈ κ).card) {p, q, a}
  obtain ⟨k1, k2, k3⟩ := mem_filter.1 hκ
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ κ, x ∉ ({p, q} : Finset P) := by
    by_contra hno
    push Not at hno
    have := card_le_card (show κ ⊆ {p, q} from hno)
    rw [H.c3 κ k1, card_pair n1.1] at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at hx'
  have h5 : ({p, q, x} : Finset P) = κ := eq_of_subset_of_card_le (fun t ht => by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption) (by
    rw [H.c3 κ k1, card_insert_of_notMem (by simp [n1.1, Ne.symm hx'.1]), card_pair (Ne.symm hx'.2)])
  exact ⟨x, fun e => hne (by rw [← h5, e]), by rw [h5]; exact k1⟩

/-- **The octahedron.** -/
lemma Te.oct (H : Te g μ m 𝓚) (h4 : μ = 4) {q p x y c : P} (h1 : ({q, p, x} : Finset P) ∈ 𝓚) (h2 : ({q, p, y} : Finset P) ∈ 𝓚)
    (h3 : ({q, x, c} : Finset P) ∈ 𝓚) (hxy : x ≠ y) (hcp : c ≠ p) : ({q, c, y} : Finset P) ∈ 𝓚 := by
  subst h4
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := H.lk q
  obtain ⟨r, hr, j, hj, e⟩ := s5 _ h1 (by simp)
  have hp : ∃ j, p = S r j := by
    have : p ∈ ({q, S r j, S r (j + 1)} : Finset P) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [absurd h.symm (H.ne3 h1).1, ⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨j, rfl⟩ := hp
  have adj : ∀ j z, ({q, S r j, z} : Finset P) ∈ 𝓚 → z = S r (j + 1) ∨ z = S r (j + 3) := by
    intro j z hz
    have a3 := (ch_two (p := q) (by norm_num : 3 ≤ 4) (s1 r) (fun j hj j' hj' e => (s2 r hr r hr j hj j' hj' e).2) (s3 r) j).2.2
    have b2 := s4 r (j + 3)
    rw [show j + 3 + 1 = j + 4 from rfl, s1] at b2
    by_contra hno
    push Not at hno
    refine H.three hz (s4 r j) (sw2 b2) hno.1 hno.2 fun e => a3 ?_
    unfold ch
    rw [show j + (4 - 1) + 1 = j + 4 from rfl, s1, show j + (4 - 1) = j + 3 from rfl, ← e, pair_comm]
  have e4 : S r (j + 1 + 3) = S r j := s1 r j
  have e5 : S r (j + 3 + 1) = S r j := s1 r j
  have e6 : S r (j + 3 + 3) = S r (j + 2) := s1 r (j + 2)
  rcases adj j x h1 with rfl | rfl
  · obtain rfl : c = S r (j + 1 + 1) := (adj _ _ h3).resolve_right fun h => hcp (h.trans e4)
    obtain rfl := (adj j y h2).resolve_left hxy.symm
    exact s4 r (j + 1 + 1)
  · have hc := (adj _ _ h3).resolve_left fun h => hcp (h.trans e5)
    rw [e6] at hc; subst hc
    obtain rfl := (adj j y h2).resolve_right hxy.symm
    exact sw2 (s4 r (j + 1))

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒) {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include H hY

/-- No block of two parts next to a part with two pairs. -/
lemma Ce.no4 (h4 : μ = 4) (hA : (pts bag π Y).card = 4) (hM : pts bag π Y ⊆ M) {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y)
    {p : P} (hp : p ∈ Wp bag C π B) (hN : nb3 (KB 𝓚 bag π B) p = pts bag π Y) : False := by
  have K := H.bg
  have T := H.tet
  obtain ⟨c₀, c₁, Pl, P1, P2, P3⟩ := K.po
  set A := pts bag π Y with hAd
  have pC : p ∉ C := fun h => (mem_Wp.1 hp).2 (Or.inr ⟨p, h, rfl⟩)
  have nC : ∀ q ∈ A, q ∉ C := fun q hq h => hY ⟨q, h, mem_pts.1 hq⟩
  have inA : ∀ {q x}, q ∈ A → ({p, q, x} : Finset P) ∈ 𝓚 → x ∈ A := fun {q x} hq h => by
    have h1 := H.nb_full (H.DDB hB).1 hp (by rw [hN]; exact hq) h (by simp) (by simp)
    rw [← hN]
    exact mem_nb3.2 ⟨(T.ne3 h).2.1.symm, _, h1, by simp, by simp⟩
  have nb : ∀ q ∈ A, q ∈ nb3 𝓚 p := fun q hq => by
    rw [← hN] at hq
    obtain ⟨h1, κ, h2, h3⟩ := mem_nb3.1 hq
    exact mem_nb3.2 ⟨h1, κ, KB_sub B h2, h3⟩
  have mate : ∀ q ∈ A, ∃ q' ∈ A, ∃ c, q' ≠ q ∧ bag q' = bag q ∧ Pl c q q' := fun q hq => by
    obtain ⟨h1, q', h2, h3⟩ := K.mt q (hM hq)
    obtain ⟨c, hc⟩ := P1 q q' h2.symm h3.symm h1
    exact ⟨q', mem_pts.2 (by rw [h3]; exact mem_pts.1 hq), c, h2, h3, hc⟩
  have line : ∀ {c q q'}, q ∈ A → q' ∈ A → q' ≠ q → Pl c q q' → ({q, q', c} : Finset P) ∈ 𝓚 ∧ ({p, q, q'} : Finset P) ∈ 𝓚 ∧ c ≠ p :=
    fun {c q q'} hq hq' hne h => by
      obtain ⟨h1, -, κ, h2, h3, h5, h6⟩ := P2 c q q' h
      refine ⟨T.mk3 h2 h3 h5 h6 hne.symm (fun e => nC q hq (e ▸ h1)) (fun e => nC q' hq' (e ▸ h1)), ?_, fun e => pC (e ▸ h1)⟩
      have sy : ∀ {p q}, q ∈ nb3 𝓚 p → p ∈ nb3 𝓚 q := fun {p q} h => by
        obtain ⟨h1, κ, h2, h3, h4⟩ := mem_nb3.1 h
        exact mem_nb3.2 ⟨h1.symm, κ, h2, h4, h3⟩
      exact T.tri (mem_nb3.2 ⟨hne, κ, h2, h3, h5⟩) (sy (nb q hq)) (sy (nb q' hq'))
  obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨q', hq', c, n1, e1, pl⟩ := mate q hq
  obtain ⟨l1, l2, l3⟩ := line hq hq' n1 pl
  obtain ⟨s, n2, l4⟩ := T.other (sw2 l2)
  have hs := inA hq' l4
  obtain ⟨s', hs', c', n3, e2, pl'⟩ := mate s hs
  obtain ⟨l5, l6, l7⟩ := line hs hs' n3 pl'
  have n4 := (T.ne3 l4).2.2
  have s1 : s' ≠ q := by
    rintro rfl
    exact n4 (K.le2 _ (nC _ hs') _ _ n1 n3.symm e1 e2.symm)
  have s2 : s' ≠ q' := by
    rintro rfl
    exact n2 (K.le2 _ (nC _ hs') _ _ n3.symm n1.symm e2.symm e1.symm)
  have all : ∀ y ∈ A, y = q ∨ y = q' ∨ y = s ∨ y = s' := by
    have : ({q, q', s, s'} : Finset P) = A := eq_of_subset_of_card_le (fun t ht => by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption) (by
      rw [hA, card_insert_of_notMem (by simp [n1.symm, n2.symm, s1.symm]), card_insert_of_notMem (by simp [n4, s2.symm]),
        card_pair n3.symm])
    intro y hy; rw [← this] at hy; simpa using hy
  obtain ⟨y, n5, l8⟩ := T.other l2
  have hy := inA hq l8
  have y1 : y = s' := by
    rcases all y hy with h | h | h | h
    · exact absurd h.symm (T.ne3 l8).2.2
    · exact absurd h n5
    · subst h
      exact (T.three (sw2 l4) (sw2 l8) l6 n1 s2.symm s1.symm).elim
    · exact h
  subst y1
  have o1 : ({q, c, y} : Finset P) ∈ 𝓚 := T.oct h4 (sw1 l2) (sw1 l8) l1 s2.symm l3
  have o2 : ({q', c, s} : Finset P) ∈ 𝓚 := T.oct h4 (sw1 (sw2 l2)) (sw1 l4) (sw1 l1) n2.symm l3
  have o3 : ({c, s, y} : Finset P) ∈ 𝓚 :=
    T.tri (mem_nb3.2 ⟨n3, _, l6, by simp, by simp⟩) (mem_nb3.2 ⟨(T.ne3 o2).2.2, _, o2, by simp, by simp⟩)
      (mem_nb3.2 ⟨(T.ne3 o1).2.2, _, o1, by simp, by simp⟩)
  have cc : c = c' := by
    by_contra hne
    exact T.three (sw2 (sw1 o3) |> sw1 |> fun h => sw1 h) l5 (sw2 (sw1 l6)) hne l3 l7
  subst cc
  rcases P3 h4 c q q' s y pl pl' (sw1 o2) with h | h
  exacts [n2 h, n4 h.symm]

end

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒) {Y : Q} {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y)
include H hB

/-- Three points, sharper. -/
lemma Ce.few9 {δ : ℕ} (h2 : δ + m * (Wp bag C π B).card ≤ 2 * m + Ph 𝓚 bag C π B)
    (h3 : (Wp bag C π B).card = 3) : δ + m ≤ (RR 𝓚 bag π Y B).card + 9 := by
  have T := H.tet
  have h7 := H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
  rw [h3] at h7 h2
  obtain ⟨x, y, z, hxy, hxz, hyz, hW⟩ := card_eq_three.1 h3
  set F := (KB 𝓚 bag π B).filter fun κ => 2 ≤ (κ ∩ Wp bag C π B).card with hF
  have h8 : Ph 𝓚 bag C π B ≤ (RR 𝓚 bag π Y B).card + ∑ κ ∈ F, (κ ∩ Wp bag C π B).card := by
    rw [RR, card_filter, Ph, hF, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun κ hκ => ?_
    have := H.sumY hB hκ
    split_ifs <;> omega
  have le3 : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card ≤ 3 := fun κ hκ => by have := H.sumY hB hκ; omega
  suffices ∑ κ ∈ F, (κ ∩ Wp bag C π B).card ≤ 9 by omega
  by_cases h : ∃ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = 3
  · obtain ⟨κ, hκ, h⟩ := h
    have hκF : κ ∈ F := mem_filter.2 ⟨hκ, by omega⟩
    have h9 := (sum_le_sum_of_subset (filter_subset _ _ : F ⊆ KB 𝓚 bag π B)).trans h7
    rw [← add_sum_erase _ _ hκF, h] at h9 ⊢
    have h10 : ∑ κ ∈ F.erase κ, (κ ∩ Wp bag C π B).card ≤ ∑ κ ∈ F.erase κ, (κ ∩ Wp bag C π B).card * ((κ ∩ Wp bag C π B).card - 1) := by
      refine sum_le_sum fun κ' hκ' => ?_
      have := (mem_filter.1 (mem_of_mem_erase hκ')).2
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  push Not at h
  have e2 : ∑ κ ∈ F, (κ ∩ Wp bag C π B).card ≤ F.card • 2 := sum_le_card_nsmul _ _ _ fun κ hκ => by
    have hk := (mem_filter.1 hκ).1
    have := h κ hk
    have := le3 κ hk
    omega
  rw [smul_eq_mul] at e2
  -- a pair that is on no line of the block
  have miss : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset P) = Wp bag C π B →
      (∀ κ ∈ KB 𝓚 bag π B, ¬ (x ∈ κ ∧ y ∈ κ)) → F.card ≤ 4 := by
    intro x y z h1 h2 h3 hW hno
    have h5 : F ⊆ ((KB 𝓚 bag π B).filter fun κ => x ∈ κ ∧ z ∈ κ) ∪ (KB 𝓚 bag π B).filter fun κ => y ∈ κ ∧ z ∈ κ := by
      intro κ hκ
      obtain ⟨k1, k2⟩ := mem_filter.1 hκ
      have h6 := hno κ k1
      rw [mem_union, mem_filter, mem_filter]
      by_contra h7
      have h8 : (κ ∩ Wp bag C π B).card ≤ 1 := card_le_one.2 fun u hu v hv => by
        rw [← hW] at hu hv
        simp only [mem_inter, mem_insert, mem_singleton] at hu hv
        obtain ⟨u1, rfl | rfl | rfl⟩ := hu <;> obtain ⟨v1, rfl | rfl | rfl⟩ := hv <;> first | rfl | (exfalso; tauto)
      omega
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    have h7 := T.le_two (KB_sub (bag := bag) (π := π) B) h2
    have h8 := T.le_two (KB_sub (bag := bag) (π := π) B) h3
    omega
  by_cases c1 : ∀ κ ∈ KB 𝓚 bag π B, ¬ (x ∈ κ ∧ y ∈ κ)
  · have := miss x y z hxy hxz hyz hW.symm c1; omega
  by_cases c2 : ∀ κ ∈ KB 𝓚 bag π B, ¬ (x ∈ κ ∧ z ∈ κ)
  · have := miss x z y hxz hxy hyz.symm (by rw [hW, pair_comm]) c2; omega
  by_cases c3 : ∀ κ ∈ KB 𝓚 bag π B, ¬ (y ∈ κ ∧ z ∈ κ)
  · have := miss y z x hyz hxy.symm hxz.symm (by rw [hW]; ext; simp; tauto) c3; omega
  push Not at c1 c2 c3
  obtain ⟨κ₁, a1, a2, a3⟩ := c1
  obtain ⟨κ₂, b1, b2, b3⟩ := c2
  obtain ⟨κ₃, d1, d2, d3⟩ := c3
  have t : ({x, y, z} : Finset P) ∈ 𝓚 := T.tri (mem_nb3.2 ⟨hyz.symm, κ₃, KB_sub B d1, d2, d3⟩)
    (mem_nb3.2 ⟨hxy, κ₁, KB_sub B a1, a3, a2⟩) (mem_nb3.2 ⟨hxz, κ₂, KB_sub B b1, b3, b2⟩)
  have t' := H.nb_full (H.DDB hB).1 (p := x) (q := y) (by rw [hW]; simp) (mem_nb3.2 ⟨hxy.symm, κ₁, a1, a2, a3⟩) t (by simp) (by simp)
  exact absurd (by rw [hW, inter_self, ← hW, h3]) (h _ t')

end

end ReflCellsSmall.T
