import ReflCells.LPts

/-! The chains of lines at a point are not divided by blocks. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {μ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma per_mod {α : Type*} {S : ℕ → α} {μ : ℕ} (h : ∀ j, S (j + μ) = S j) (j : ℕ) : S j = S (j % μ) := by
  have : ∀ k j, S (j + μ * k) = S j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih => intro j; rw [mul_add, mul_one, ← add_assoc, h, ih]
  conv_lhs => rw [← Nat.mod_add_div j μ]
  exact this _ _

lemma mod_succ {μ j : ℕ} (h : 3 ≤ μ) : (j + 1) % μ = j % μ + 1 ∨ (j + 1) % μ = 0 ∧ j % μ = μ - 1 := by
  have h1 := Nat.mod_lt j (by omega : 0 < μ)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < μ)]
  by_cases h2 : j % μ + 1 < μ
  · left; exact Nat.mod_eq_of_lt h2
  · right; rw [show j % μ + 1 = μ by omega, Nat.mod_self]; omega

/-- a chain of lines at `p` -/
noncomputable def ch (p : P) (S : ℕ → P) (j : ℕ) : Finset P := {p, S j, S (j + 1)}

section
variable (H : Cz μ 𝓚 bag C M π 𝓒)
include H

/-- **A chain is in a block or outside.** -/
lemma Cz.dich {B : Finset Q} (hB : B ∈ 𝓒) {p : P} (hp : p ∈ Wp bag C π B) {S : ℕ → P} (h1 : ∀ j, S (j + μ) = S j)
    (h2 : ∀ j < μ, ∀ j' < μ, S j = S j' → j = j') (h3 : ∀ j, S j ≠ p) (h4 : ∀ j, ch p S j ∈ 𝓚) {j₁ : ℕ}
    (h5 : ch p S j₁ ∈ KB 𝓚 bag π B) (j : ℕ) : ch p S j ∈ KB 𝓚 bag π B := by
  obtain ⟨p1, p2⟩ := mem_Wp.1 hp
  have m3 : 3 ≤ μ := by rcases H.m57 with h | h <;> omega
  have hcr : ∀ j, Cr bag π (ch p S j) := fun j => H.cross p2 (h4 j) (by simp [ch]) rfl
  have pp : ∀ j, p ∈ ch p S j := fun j => by simp [ch]
  have pc : ∀ j, ch p S j = ch p S (j % μ) := fun j => by
    unfold ch
    rw [per_mod h1 j, per_mod h1 (j + 1), per_mod h1 (j % μ + 1)]
    congr 3
    simp [Nat.add_mod]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, j₀ < j → j < j₀ + μ → π (bag (S j)) ≠ π (bag p) := by
    by_cases h : ∃ j₀, π (bag (S j₀)) = π (bag p)
    · obtain ⟨j₀, h⟩ := h
      refine ⟨j₀, fun j a1 a2 e => ?_⟩
      have h6 : ({p, S j₀, S j} : Finset P) ⊆ pts bag π (π (bag p)) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_pts]
        rcases hx with rfl | rfl | rfl
        exacts [rfl, h, e]
      have h7 := (card_le_card h6).trans (H.small_pts p2).1
      rw [card_insert_of_notMem, card_pair] at h7
      · omega
      · intro e
        rw [per_mod h1 j₀, per_mod h1 j] at e
        have h8 := h2 _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) e
        have h9 : (j - j₀) % μ = 0 := Nat.sub_mod_eq_zero_of_mod_eq h8.symm
        rw [Nat.mod_eq_of_lt (by omega)] at h9
        omega
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨(h3 j₀).symm, (h3 j).symm⟩
    · push Not at h
      exact ⟨0, fun j _ _ => h j⟩
  have up : ∀ j, j₀ ≤ j → j + 1 < j₀ + μ → (In bag π (ch p S j) B ↔ In bag π (ch p S (j + 1)) B) := by
    intro j a1 a2
    have h6 := hj₀ (j + 1) (by omega) a2
    have m1 : S (j + 1) ∈ ch p S j := by simp [ch]
    have m2 : S (j + 1) ∈ ch p S (j + 1) := by simp [ch]
    constructor
    · exact fun h r hr => H.cell _ (h4 (j + 1)) _ m2 p (pp _) r hr h6 B hB (h _ m1) p1
    · exact fun h r hr => H.cell _ (h4 j) _ m1 p (pp _) r hr h6 B hB (h _ m2) p1
  have al : ∀ i, i < μ → (In bag π (ch p S j₀) B ↔ In bag π (ch p S (j₀ + i)) B) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (ih (by omega)).trans (up (j₀ + i) (by omega) (by omega))
  have ex : ∀ j, ∃ i < μ, ch p S j = ch p S (j₀ + i) := by
    intro j
    refine ⟨(j + μ * j₀ - j₀) % μ, Nat.mod_lt _ (by omega), ?_⟩
    have h6 : j₀ ≤ μ * j₀ := Nat.le_mul_of_pos_left _ (by omega)
    rw [pc j, pc (j₀ + _)]
    congr 1
    rw [Nat.add_mod_mod, show j₀ + (j + μ * j₀ - j₀) = j + μ * j₀ by omega, Nat.add_mul_mod_self_left]
  obtain ⟨i₁, a1, a2⟩ := ex j₁
  obtain ⟨i, b1, b2⟩ := ex j
  have h6 := (mem_KB.1 h5).2.2
  refine mem_KB.2 ⟨h4 j, hcr j, ?_⟩
  rw [b2, ← al i b1, al i₁ a1, ← a2]
  exact h6

/-- **The lines of a block at a small point.** -/
lemma Cz.kk {B : Finset Q} (hB : B ∈ 𝓒) {p : P} (hp : p ∈ Wp bag C π B) : ∃ S : ℕ → ℕ → P, ∃ R ⊆ range 3,
    (∀ r j, S r (j + μ) = S r j) ∧
    (∀ r < 3, ∀ r' < 3, ∀ j < μ, ∀ j' < μ, S r j = S r' j' → r = r' ∧ j = j') ∧ (∀ r j, S r j ≠ p) ∧
    (KB 𝓚 bag π B).filter (fun κ => p ∈ κ) = (R ×ˢ range μ).image (fun x => ch p (S x.1) x.2) ∧
    (∀ r ∈ R, ∀ j, ch p (S r) j ∈ KB 𝓚 bag π B) ∧
    ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card = μ * R.card ∧
    nb3 (KB 𝓚 bag π B) p = (R ×ˢ range μ).image (fun x => S x.1 x.2) ∧ (nb3 (KB 𝓚 bag π B) p).card = μ * R.card := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := H.tet.lk p
  have m3 : 3 ≤ μ := by rcases H.m57 with h | h <;> omega
  have pS : ∀ r j, S r j = S r (j % μ) := fun r j => per_mod (s1 r) j
  refine ⟨S, (range 3).filter fun r => ch p (S r) 0 ∈ KB 𝓚 bag π B, filter_subset _ _, s1, s2, s3, ?_⟩
  set R := (range 3).filter fun r => ch p (S r) 0 ∈ KB 𝓚 bag π B with hR
  have all : ∀ r ∈ R, ∀ j, ch p (S r) j ∈ KB 𝓚 bag π B := fun r hr j => by
    obtain ⟨r1, r2⟩ := mem_filter.1 hr
    have r1 := mem_range.1 r1
    exact H.dich hB hp (s1 r) (fun j hj j' hj' e => (s2 r r1 r r1 j hj j' hj' e).2) (s3 r) (s4 r) r2 j
  have e1 : (KB 𝓚 bag π B).filter (fun κ => p ∈ κ) = (R ×ˢ range μ).image (fun x => ch p (S x.1) x.2) := by
    ext κ
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr, j, hj, e⟩ := s5 κ (KB_sub B h1) h2
      refine ⟨(r, j), mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hr, ?_⟩, mem_range.2 hj⟩, e.symm⟩
      exact H.dich hB hp (s1 r) (fun j hj j' hj' e => (s2 r hr r hr j hj j' hj' e).2) (s3 r) (s4 r) (j₁ := j)
        (by change _ = ch p (S r) j at e; rw [← e]; exact h1) 0
    · rintro ⟨x, hx, rfl⟩
      exact ⟨all _ (mem_product.1 hx).1 _, by simp [ch]⟩
  have i1 : Set.InjOn (fun x : ℕ × ℕ => S x.1 x.2) (R ×ˢ range μ : Finset (ℕ × ℕ)) := by
    rintro ⟨r, j⟩ h ⟨r', j'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, hR, mem_filter] at h h'
    obtain ⟨a, b⟩ := s2 r h.1.1 r' h'.1.1 j h.2 j' h'.2 e
    rw [a, b]
  have i2 : Set.InjOn (fun x : ℕ × ℕ => ch p (S x.1) x.2) (R ×ˢ range μ : Finset (ℕ × ℕ)) := by
    rintro ⟨r, j⟩ h ⟨r', j'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, hR, mem_filter] at h h'
    change ch p (S r) j = ch p (S r') j' at e
    have m1 : S r j ∈ ch p (S r') j' := by rw [← e]; simp [ch]
    have m2 : S r (j + 1) ∈ ch p (S r') j' := by rw [← e]; simp [ch]
    simp only [ch, mem_insert, mem_singleton] at m1 m2
    have m1 := m1.resolve_left (s3 _ _)
    have m2 := m2.resolve_left (s3 _ _)
    have lt : ∀ j, j % μ < μ := fun j => Nat.mod_lt _ (by omega)
    rw [pS r' (j' + 1)] at m1 m2
    rw [pS r (j + 1)] at m2
    rcases m1 with m1 | m1
    · obtain ⟨a, b⟩ := s2 r h.1.1 r' h'.1.1 j h.2 j' h'.2 m1
      rw [a, b]
    · exfalso
      obtain ⟨a, b⟩ := s2 r h.1.1 r' h'.1.1 j h.2 _ (lt _) m1
      have c1 := mod_succ (j := j) m3
      have c2 := mod_succ (j := j') m3
      rw [Nat.mod_eq_of_lt h.2] at c1
      rw [Nat.mod_eq_of_lt h'.2] at c2
      rcases m2 with m2 | m2
      · obtain ⟨-, b'⟩ := s2 r h.1.1 r' h'.1.1 _ (lt _) j' h'.2 m2
        omega
      · obtain ⟨-, b'⟩ := s2 r h.1.1 r' h'.1.1 _ (lt _) _ (lt _) m2
        omega
  have e2 : nb3 (KB 𝓚 bag π B) p = (R ×ˢ range μ).image (fun x => S x.1 x.2) := by
    ext q
    rw [mem_nb3, mem_image]
    constructor
    · rintro ⟨h1, κ, h2, h3, h4⟩
      have : κ ∈ (KB 𝓚 bag π B).filter (fun κ => p ∈ κ) := mem_filter.2 ⟨h2, h3⟩
      rw [e1, mem_image] at this
      obtain ⟨⟨r, j⟩, hx, rfl⟩ := this
      obtain ⟨a1, a2⟩ := mem_product.1 hx
      simp only [ch, mem_insert, mem_singleton] at h4
      rcases h4 with h4 | h4 | h4
      · exact absurd h4 h1
      · exact ⟨(r, j), hx, h4.symm⟩
      · refine ⟨(r, (j + 1) % μ), mem_product.2 ⟨a1, mem_range.2 (Nat.mod_lt _ (by omega))⟩, ?_⟩
        rw [h4]; exact (pS _ _).symm
    · rintro ⟨⟨r, j⟩, hx, rfl⟩
      obtain ⟨a1, a2⟩ := mem_product.1 hx
      exact ⟨s3 _ _, _, all r a1 j, by simp [ch], by simp [ch]⟩
  refine ⟨e1, all, ?_, e2, ?_⟩
  · rw [e1, card_image_of_injOn i2, card_product, card_range, mul_comm]
  · rw [e2, card_image_of_injOn i1, card_product, card_range, mul_comm]

/-- Incidences of a block, by points. -/
lemma Cz.Ph_pts (B : Finset Q) : Ph 𝓚 bag C π B = ∑ p ∈ Wp bag C π B, ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card := by
  have h1 : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = ∑ p ∈ Wp bag C π B, if p ∈ κ then 1 else 0 := fun κ _ => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  rw [Ph, sum_congr rfl h1, sum_comm]
  exact sum_congr rfl fun p _ => by rw [card_filter]

lemma Cz.k_ex {B : Finset Q} (hB : B ∈ 𝓒) : ∃ k : P → ℕ, (∀ p ∈ Wp bag C π B, k p ≤ 3 ∧
    ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card = μ * k p ∧ (nb3 (KB 𝓚 bag π B) p).card = μ * k p) ∧
    Ph 𝓚 bag C π B = μ * ∑ p ∈ Wp bag C π B, k p := by
  have : ∀ p, ∃ k, p ∈ Wp bag C π B → k ≤ 3 ∧
    ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card = μ * k ∧ (nb3 (KB 𝓚 bag π B) p).card = μ * k := by
    intro p
    by_cases h : p ∈ Wp bag C π B
    · obtain ⟨S, R, hR, -, -, -, -, -, h1, -, h2⟩ := H.kk hB h
      exact ⟨R.card, fun _ => ⟨by simpa using card_le_card hR, h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using this
  exact ⟨k, hk, by rw [H.Ph_pts, mul_sum]; exact sum_congr rfl fun p hp => (hk p hp).2.1⟩

/-- The neighbours in a block are points of the block. -/
lemma Cz.nb_in {B : Finset Q} {p q : P} (h : q ∈ nb3 (KB 𝓚 bag π B) p) : π (bag q) ∈ B ∧ q ∈ nb3 𝓚 p := by
  obtain ⟨h1, κ, h2, h3, h4⟩ := mem_nb3.1 h
  exact ⟨(mem_KB.1 h2).2.2 q h4, mem_nb3.2 ⟨h1, κ, KB_sub B h2, h3, h4⟩⟩

end

end ReflCells
