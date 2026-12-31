import ExplodeSharp.Twelve

/-! The tree after a point is exploded, for degree `16` and `20` (`EXPLODE_SHARP.md`, section 7).
Each vertex of weight two has a credit `3 - 2/n`. A part with several vertices pays a fixed share
of its triples in blocks, and no block lacks anything. -/

namespace ExplodeSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n k C u : ℕ}

/-- The number of vertices of weight two in a set. -/
noncomputable def pw (w : V → ℕ) (A : Finset V) : ℕ := (A.filter fun x => w x = 2).card

/-- The conditions for degree 16 and 20: there are `n` vertices of weight two, and the exact cut
bound, where only the triples at the exploded point that cross are taken off. -/
structure Sys8 (τ : T → Finset V) (w : V → ℕ) (n k C u : ℕ) : Prop extends SysS τ w n u where
  num : n = 8 ∧ k = 6 ∧ C = 33 ∨ n = 10 ∧ k = 7 ∧ C = 49
  two' : n ≤ pw w univ
  cut' : ∀ A : Finset V, k ≤ ∑ x ∈ A, w x → k ≤ ∑ x ∈ Aᶜ, w x + 1 →
    C * u ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card + u * pw w A

section
variable (H : Sys8 τ w n k C u) (N : Normal τ)

/-- The credit of a vertex of weight two. -/
def crd (n : ℕ) : ℚ := 3 - 2 / n

/-- What a part gives to a block. -/
structure ShE (w : V → ℕ) (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → pp N w Y = 0 → (n : ℚ) - cT N B Y / u ≤ x
  pair : sz N Y = 1 → pp N w Y = 1 →
    (n : ℚ) - n * (cT N B Y / u) / (2 * n - 2) ≤ x ∧ crd n ≤ x
  two0 : sz N Y = 2 → pp N w Y = 0 → (n : ℚ) - (cT N B Y / u) / (2 * n - 2) ≤ x
  two1 : sz N Y = 2 → 0 < pp N w Y → (n : ℚ) + (cT N B Y / u) / (3 * n) ≤ x
  small : 3 ≤ sz N Y → sz N Y + pp N w Y ≤ 6 → (n : ℚ) + (cT N B Y / u) / 5 ≤ x
  large : 3 ≤ sz N Y → 7 ≤ sz N Y + pp N w Y → (n : ℚ) + 3 * (cT N B Y / u) / 10 ≤ x

include H

lemma num_q : ((n : ℚ) = 8 ∧ crd n = 11 / 4 ∧ (C : ℚ) = 33) ∨ ((n : ℚ) = 10 ∧ crd n = 14 / 5 ∧ (C : ℚ) = 49) := by
  rcases H.num with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · left; norm_num [crd]
  · right; norm_num [crd]

/-- A large part pays its share. -/
lemma share_big (Y : N.P) (h : 2 ≤ sz N Y) {ρ : ℚ}
    (hρ : sz N Y = 2 ∧ pp N w Y = 0 ∧ ρ = -1 / (2 * n - 2) ∨
      sz N Y = 2 ∧ 0 < pp N w Y ∧ ρ = 1 / (3 * n) ∨
      3 ≤ sz N Y ∧ sz N Y + pp N w Y ≤ 6 ∧ ρ = 1 / 5 ∨
      3 ≤ sz N Y ∧ 7 ≤ sz N Y + pp N w Y ∧ ρ = 3 / 10) :
    ρ * (tt N Y / u : ℚ) ≤ gX N n u Y + crd n * pp N w Y := by
  obtain ⟨h1, -, h3⟩ := part_X H.toSysS N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hT : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hp2 : pp N w Y ≤ n := by
    refine le_trans (card_le_card fun x hx => ?_) H.two
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  have hE2 : sz N Y = 2 → (cE N Y / u : ℚ) = 0 := fun h => by
    have : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [this, Nat.cast_zero, zero_div]
  have hnum := num_q H
  have hnn := H.num
  rw [gX]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (pp_le (w := w) N Y)
  generalize pp N w Y = p at *
  rw [hs] at h1 h3 h hρ hE2 ⊢
  push_cast at h1 h3 ⊢
  generalize (cL N Y / u : ℚ) = L at *
  generalize (cE N Y / u : ℚ) = E at *
  generalize (tt N Y / u : ℚ) = T at *
  generalize (cQ N Y / u : ℚ) = q at *
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hs0 : (0 : ℚ) ≤ s := by positivity
  rcases Nat.lt_or_ge s 4 with h4 | h4
  · have hp10 : p ≤ 10 := by omega
    rcases hnum with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [a1] at h1 hρ ⊢ <;> rw [a2] <;>
      clear a1 a2 hs H <;> interval_cases s <;> interval_cases p <;>
      first
      | omega
      | (rcases hρ with ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ <;>
          first
          | omega
          | (push_cast at *; linarith)
          | (have hE3 := hE2 (by norm_num); push_cast at *; linarith))
  · have h4' : (4 : ℚ) ≤ s := by exact_mod_cast h4
    have hr : ρ * T ≤ 3 / 10 * T := by
      refine mul_le_mul_of_nonneg_right ?_ hT
      rcases hρ with ⟨b1, -⟩ | ⟨b1, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · omega
      · omega
      · norm_num
      · norm_num
    rcases hnum with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [a1] at h1 ⊢ <;> rw [a2] <;> linarith

/-- Every part pays the blocks that contain it. -/
lemma exists_shareE (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gX N n u Y + n * ((big N).filter fun B => Y ∈ B).card + crd n * pp N w Y ∧
    ∀ B, ShE N w n u B Y (x B) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hp := pp_le (w := w) N Y
  have hn : (8 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hn2 : (0 : ℚ) < 2 * n - 2 := by linarith
  -- parts with several vertices
  have hbig : ∀ ρ : ℚ, ρ * (tt N Y / u : ℚ) ≤ gX N n u Y + crd n * pp N w Y →
      ∑ B ∈ (big N).filter (fun B => Y ∈ B), ((n : ℚ) + ρ * (cT N B Y / u)) ≤
      gX N n u Y + n * ((big N).filter fun B => Y ∈ B).card + crd n * pp N w Y := by
    intro ρ h
    rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
    linarith
  rcases (by omega : sz N Y = 1 ∨ 2 ≤ sz N Y) with h | h
  · obtain ⟨h1, h2, -⟩ := part_X H.toSysS N Y
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
    rw [gX]
    set 𝓢 := (big N).filter (fun B => Y ∈ B)
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add] at h1 h2 ⊢
    rw [h] at hp
    rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1) with h5 | h5
    · simp only [h5, Nat.cast_zero, add_zero, mul_zero, mul_one, sub_zero] at h1 h2 ⊢
      refine ⟨fun B => n - (cT N B Y / u : ℚ), ?_, fun B => ⟨fun _ _ => le_rfl, by omega, by omega,
        by omega, by omega, by omega⟩⟩
      rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]; linarith
    · simp only [h5, Nat.cast_one] at h1 h2 ⊢
      have hT0 : ∀ B, (0 : ℚ) ≤ cT N B Y / u := fun B => by positivity
      -- at most one block gets the credit
      set 𝓛 := 𝓢.filter fun B => (n : ℚ) - 1 < cT N B Y / u
      have hc : 𝓛.card ≤ 1 := by
        by_contra hcon
        obtain ⟨B, hB, B', hB', hne⟩ := one_lt_card.1 (not_le.1 hcon)
        have e1 : ∑ B ∈ {B, B'}, (cT N B Y / u : ℚ) ≤ ∑ B ∈ 𝓢, (cT N B Y / u : ℚ) :=
          sum_le_sum_of_subset_of_nonneg (fun x hx => by
            rcases mem_insert.1 hx with rfl | hx
            · exact (mem_filter.1 hB).1
            · rw [mem_singleton.1 hx]; exact (mem_filter.1 hB').1) fun B _ _ => hT0 B
        rw [sum_pair hne, ← hT] at e1
        have e2 := (mem_filter.1 hB).2
        have e3 := (mem_filter.1 hB').2
        linarith
      have hc0 : 0 ≤ crd n := by rcases num_q H with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] <;> norm_num
      refine ⟨fun B => n - n * (cT N B Y / u : ℚ) / (2 * n - 2) +
        (if (n : ℚ) - 1 < cT N B Y / u then crd n else 0), ?_, fun B => ⟨by omega, fun _ _ => ?_,
        by omega, by omega, by omega, by omega⟩⟩
      · rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, ← hT, sum_const, nsmul_eq_mul,
          ← sum_filter, sum_const, nsmul_eq_mul]
        have e1 : (𝓛.card : ℚ) * crd n ≤ 1 * crd n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hc0
        have e2 : (tt N Y / u : ℚ) ≤ 2 * n - 2 := by linarith
        have e3 : -(n * (tt N Y / u : ℚ) / (2 * n - 2)) ≤ n - 2 - tt N Y / u := by
          have : (tt N Y / u : ℚ) - (n - 2) ≤ n * (tt N Y / u : ℚ) / (2 * n - 2) := by
            rw [le_div_iff₀ hn2]
            have := mul_nonneg (show (0 : ℚ) ≤ n - 2 by linarith) (sub_nonneg.2 e2)
            linarith
          linarith
        have e4 : ((filter (fun B => (n : ℚ) - 1 < cT N B Y / u) 𝓢).card : ℚ) * crd n ≤ 1 * crd n := e1
        linarith
      · have e1 : (cT N B Y / u : ℚ) ≤ 2 * n - 2 := by
          have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
            exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
          have := div_le_div_of_nonneg_right h6 hu.le
          linarith
        beta_reduce
        split_ifs with h6
        · refine ⟨by linarith, ?_⟩
          have : n * (cT N B Y / u : ℚ) / (2 * n - 2) ≤ n := by
            rw [div_le_iff₀ hn2]; exact mul_le_mul_of_nonneg_left e1 (by linarith)
          linarith
        · refine ⟨by linarith, ?_⟩
          have : n * (cT N B Y / u : ℚ) / (2 * n - 2) ≤ n / 2 := by
            rw [div_le_iff₀ hn2]
            have := mul_le_mul_of_nonneg_left (not_lt.1 h6) (show (0 : ℚ) ≤ n by linarith)
            linarith
          have : crd n ≤ n / 2 := by
            rcases num_q H with ⟨b, a, -⟩ | ⟨b, a, -⟩ <;> rw [a, b] <;> norm_num
          linarith
  · rcases (by omega : (sz N Y = 2 ∧ pp N w Y = 0) ∨ (sz N Y = 2 ∧ 0 < pp N w Y) ∨
      (3 ≤ sz N Y ∧ sz N Y + pp N w Y ≤ 6) ∨ (3 ≤ sz N Y ∧ 7 ≤ sz N Y + pp N w Y)) with e | e | e | e
    · refine ⟨_, hbig (-1 / (2 * n - 2)) (share_big H N Y h (Or.inl ⟨e.1, e.2, rfl⟩)), fun B =>
        ⟨by omega, by omega, fun _ _ => le_of_eq (by ring), by omega, by omega, by omega⟩⟩
    · refine ⟨_, hbig (1 / (3 * n)) (share_big H N Y h (Or.inr (Or.inl ⟨e.1, e.2, rfl⟩))), fun B =>
        ⟨by omega, by omega, by omega, fun _ _ => le_of_eq (by ring), by omega, by omega⟩⟩
    · refine ⟨_, hbig (1 / 5) (share_big H N Y h (Or.inr (Or.inr (Or.inl ⟨e.1, e.2, rfl⟩)))), fun B =>
        ⟨by omega, by omega, by omega, by omega, fun _ _ => le_of_eq (by ring), by omega⟩⟩
    · refine ⟨_, hbig (3 / 10) (share_big H N Y h (Or.inr (Or.inr (Or.inr ⟨e.1, e.2, rfl⟩)))), fun B =>
        ⟨by omega, by omega, by omega, by omega, by omega, fun _ _ => le_of_eq (by ring)⟩⟩

omit H in
/-- Vertices of weight two in a union of parts. -/
lemma pw_parts (S : Finset N.P) : pw w (univ.filter fun x => N.π x ∈ S) = ∑ Y ∈ S, pp N w Y := by
  simp only [pw, pp]
  rw [← card_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
    hYZ ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨Y, h1, h2, h3⟩ => ⟨h2 ▸ h1, h3⟩⟩

/-- The weight of a union of parts. -/
lemma wt_parts (S : Finset N.P) : ∑ x ∈ univ.filter (fun x => N.π x ∈ S), w x =
    ∑ Y ∈ S, (sz N Y + pp N w Y) := by
  simp only [← kk_eq H.toSysS, kk]
  rw [← sum_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
    hYZ ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨Y, h1, h2⟩ => h2 ▸ h1⟩

/-- The vertices of weight two outside a set. -/
lemma wt_compl (A : Finset V) : 2 * n ≤ ∑ x ∈ Aᶜ, w x + 2 * pw w A := by
  have h1 := H.two'
  have h2 : pw w univ = pw w A + pw w Aᶜ := by
    simp only [pw, card_filter]
    exact (sum_add_sum_compl A _).symm
  have h3 : 2 * pw w Aᶜ ≤ ∑ x ∈ Aᶜ, w x := by
    calc 2 * pw w Aᶜ = ∑ x ∈ Aᶜ.filter fun x => w x = 2, w x := by
          rw [sum_congr rfl fun x hx => (mem_filter.1 hx).2, sum_const, smul_eq_mul, pw, mul_comm]
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega

/-- All triples at a part. -/
lemma rr_add (B : Finset N.P) (Z : N.P) : (rr N B Z / u + cT N B Z / u : ℚ) ≤
    n * (sz N Z + pp N w Z) - 2 * pp N w Z := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  obtain ⟨-, h5, -⟩ := part_X H.toSysS N Z
  have h6 : rr N B Z + cT N B Z ≤ ∑ t, ct N Z t := by
    rw [rr, cT, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h1 : Z ∈ im N t
    · have h2 := (ct_pos N).2 h1
      by_cases h3 : In3 N B t
      · simp [h3]
      · simp only [h3, h1, not_false_eq_true, and_self, ite_true, ite_false]
        omega
    · simp [h1, ct_zero N h1]
  have h6' : (rr N B Z + cT N B Z : ℚ) ≤ (∑ t, ct N Z t : ℕ) := by exact_mod_cast h6
  have h7 := div_le_div_of_nonneg_right h6' hu.le
  rwa [h5, add_div] at h7

/-- What a part with one vertex pays. -/
lemma one_E {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 2)
    {Y : N.P} (hY : Y ∈ S) {x : ℚ} (hx : ShE N w n u B Y x) :
    0 ≤ ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) ∧
    n * ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) ≤ (2 * n - 2) * x ∧
    (pp N w Y = 0 → ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) ≤ x) ∧
    crd n * pp N w Y ≤ x ∧
    ∀ f : ℕ, (∀ y, N.π y = Y → ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧
      O ⊆ im N t).card : ℚ) / u ≤ f * w y) →
      ∑ x ∈ univ.filter (fun x => N.π x ∈ S), w x + f ≤ n + 1 →
      ((n + 1 - (∑ x ∈ univ.filter (fun x => N.π x ∈ S), w x + f) : ℕ) : ℚ) ≤ x := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (8 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hn2 : (0 : ℚ) < 2 * n - 2 := by linarith
  obtain ⟨-, h2, -⟩ := part_X H.toSysS N Y
  have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
    exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
  have h7 := div_le_div_of_nonneg_right h6 hu.le
  have h1 := hS Y hY
  have hp := pp_le (w := w) N Y
  have hT0 : (0 : ℚ) ≤ cT N B Y / u := by positivity
  rw [h1] at h2 hp
  refine ⟨by linarith, ?_⟩
  obtain ⟨y, rfl⟩ := N.surj Y
  have hk : w y = 1 + pp N w (N.π y) := by
    have := kk_eq H.toSysS N (N.π y)
    rw [h1] at this
    rw [← this, kk]
    have h8 : (univ.filter fun x => N.π x = N.π y) = {y} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => sz_one_inj N h1 h, fun h => h ▸ rfl⟩
    rw [h8, sum_singleton]
  rcases (by omega : pp N w (N.π y) = 0 ∨ pp N w (N.π y) = 1) with h5 | h5
  · have h3 := hx.one h1 h5
    rw [h5] at h2 hk ⊢
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, mul_one, mul_zero, sub_zero] at h2 hk ⊢
    rw [h2] at h7 ⊢
    refine ⟨?_, fun _ => h3, by linarith, fun f hf hle => ?_⟩
    · have := mul_nonneg (show (0 : ℚ) ≤ n - 2 by linarith) (sub_nonneg.2 h7)
      have := mul_le_mul_of_nonneg_left h3 hn2.le
      linarith
    · have h4 := T_le H.toSysS N hSO hS hO hY
      have h8 := hf y rfl
      rw [hk] at h4 h8
      rw [Nat.cast_sub hle]
      push_cast at h4 h8 ⊢
      linarith
  · obtain ⟨h3, h3'⟩ := hx.pair h1 h5
    rw [h5] at h2 hk ⊢
    simp only [Nat.cast_one, mul_one] at h2 hk ⊢
    rw [h2] at h7 ⊢
    have h9 : (2 * n - 2) * ((n : ℚ) - n * (cT N B (N.π y) / u) / (2 * n - 2)) =
        n * (2 * n - 2 - cT N B (N.π y) / u) := by
      rw [mul_sub, mul_div_cancel₀ _ hn2.ne']; ring
    have h10 := mul_le_mul_of_nonneg_left h3 hn2.le
    rw [h9] at h10
    refine ⟨by linarith, by omega, h3', fun f hf hle => ?_⟩
    have h4 := T_le H.toSysS N hSO hS hO hY
    have h8 := hf y rfl
    rw [hk] at h4 h8
    rw [Nat.cast_sub hle]
    have hle' : ((∑ x ∈ univ.filter (fun x => N.π x ∈ S), w x : ℕ) : ℚ) + f ≤ n + 1 := by
      exact_mod_cast hle
    push_cast at h4 h8 hle' ⊢
    set α : ℚ := ∑ x ∈ univ.filter (fun x => N.π x ∈ S), (w x : ℚ)
    refine le_of_mul_le_mul_left (a := (2 * n - 2 : ℚ)) (le_trans ?_ h10) hn2
    have h11 : (cT N B (N.π y) / u : ℚ) ≤ 2 * α + 2 * f - 4 := by linarith
    have h12 := mul_le_mul_of_nonneg_left h11 (show (0 : ℚ) ≤ n by linarith)
    linarith

set_option maxHeartbeats 1000000 in
/-- **Every block is paid.** -/
lemma payE {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShE N w n u B Y (x Y)) :
    (n : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have HS := H.toSysS
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (8 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hn2 : (0 : ℚ) < 2 * n - 2 := by linarith
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hr0 : ∀ Y, (0 : ℚ) ≤ rr N B Y / u := fun Y => by positivity
  have hnum := num_q H
  -- a part with several vertices pays at least `n - 5/4`
  have two0T : ∀ Y ∈ O, sz N Y = 2 → pp N w Y = 0 → (rr N B Y / u + cT N B Y / u : ℚ) ≤ 2 * n :=
    fun Y _ h1 h2 => by
      have := rr_add H N B Y
      rw [h1, h2] at this; push_cast at this; linarith
  have hO5 : ∀ Y ∈ O, ¬ (sz N Y = 2 ∧ pp N w Y = 0) → (n : ℚ) ≤ x Y := fun Y hY hne => by
    have h1 := hO Y hY
    have h2 := hx Y (hOB hY)
    have h3 := hT0 Y
    rcases (by omega : (sz N Y = 2 ∧ 0 < pp N w Y) ∨ (3 ≤ sz N Y ∧ sz N Y + pp N w Y ≤ 6) ∨
      (3 ≤ sz N Y ∧ 7 ≤ sz N Y + pp N w Y)) with e | e | e
    · have := h2.two1 e.1 e.2
      have : (0 : ℚ) ≤ (cT N B Y / u) / (3 * n) := by positivity
      linarith
    · have := h2.small e.1 e.2; linarith
    · have := h2.large e.1 e.2; linarith
  have hO4 : ∀ Y ∈ O, (n : ℚ) - 8 / 7 ≤ x Y := fun Y hY => by
    by_cases e : sz N Y = 2 ∧ pp N w Y = 0
    · have h1 := (hx Y (hOB hY)).two0 e.1 e.2
      have h2 := two0T Y hY e.1 e.2
      have h3 := hr0 Y
      have : (cT N B Y / u : ℚ) / (2 * n - 2) ≤ 8 / 7 := by
        rw [div_le_iff₀ hn2]; linarith
      linarith
    · have := hO5 Y hY e; linarith
  have hOs : ((n : ℚ) - 8 / 7) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO4
  have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
    unfold wt; omega
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (n : ℚ) * (B.card - wt B.card) ≤ 2 * n := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  rw [hsum]
  -- the parts with one vertex
  set P := ∑ Y ∈ S, pp N w Y with hP
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hPA : pw w A = P := pw_parts N S
  have hα : ∑ x ∈ A, w x = S.card + P := by
    rw [hA, wt_parts H N, sum_add_distrib, sum_congr rfl hS, sum_const, smul_eq_mul, mul_one]
  have hPS : P ≤ S.card := by
    have : P ≤ S.card • 1 := sum_le_card_nsmul _ _ _ fun Y hY => by
      have := pp_le (w := w) N Y; rw [hS Y hY] at this; exact this
    simpa using this
  have hcr : 0 ≤ crd n := by rcases hnum with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] <;> norm_num
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have h1 : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    have h2 : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => by
      have h1 := hS Y hY
      have h2 := hx Y (hSB hY)
      have h3 := rr_add H N B Y
      have h4 := hr0 Y
      rcases (by have := pp_le (w := w) N Y; omega : pp N w Y = 0 ∨ pp N w Y = 1) with h5 | h5
      · have := h2.one h1 h5
        rw [h1, h5] at h3; push_cast at h3; linarith
      · have := (h2.pair h1 h5).2; linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ n - 8 / 7 by linarith)
    linarith
  have hone := fun Y (hY : Y ∈ S) => one_E H N hSO hS hj hY (hx Y (hSB hY))
  set σ := ∑ Y ∈ S, x Y with hσ
  have hcrP : crd n * P ≤ σ := by
    rw [hP, hσ]; push_cast; rw [mul_sum]
    exact sum_le_sum fun Y hY => (hone Y hY).2.2.2.1
  have hP0 : (0 : ℚ) ≤ P := by positivity
  have hσ0 : 0 ≤ σ := (mul_nonneg hcr hP0).trans hcrP
  set c : ℚ := cC N B S / u with hc
  have hc0 : 0 ≤ c := by positivity
  have hcs : c = ∑ Y ∈ S, ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) := by
    have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
      simp only [cC, cT]
      rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [zero_add]
      · rw [sum_const_zero, add_zero]
    have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
      rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
    rw [hc, h2', sum_div]
    exact sum_congr rfl fun Y _ => sub_div _ _ _
  have hcσ : n * c ≤ (2 * n - 2) * σ := by
    rw [hcs, hσ, mul_sum, mul_sum]; exact sum_le_sum fun Y hY => (hone Y hY).2.1
  have hcσ0 : P = 0 → c ≤ σ := fun h0 => by
    rw [hcs, hσ]
    exact sum_le_sum fun Y hY => (hone Y hY).2.2.1 (sum_eq_zero_iff.1 h0 Y hY)
  have hsmall : ∀ f : ℕ, (∀ y, N.π y ∈ S → ((univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧
      O.card = 2 ∧ O ⊆ im N t).card : ℚ) / u ≤ f * w y) → S.card + P + f ≤ n + 1 →
      ((S.card * (n + 1 - (S.card + P + f)) : ℕ) : ℚ) ≤ σ := by
    intro f hf hle
    rw [Nat.cast_mul, ← nsmul_eq_mul, ← sum_const, hσ]
    refine sum_le_sum fun Y hY => ?_
    have := (hone Y hY).2.2.2.2 f (fun y hy => hf y (hy ▸ hY)) (by rw [← hA, hα]; exact hle)
    rwa [← hA, hα] at this
  have hsmall0 : O.card ≤ 1 → S.card + P ≤ n + 1 →
      ((S.card * (n + 1 - (S.card + P)) : ℕ) : ℚ) ≤ σ := by
    intro h1 h2
    refine hsmall 0 (fun y _ => ?_) h2
    have h3 : (univ.filter fun t => In3 N B t ∧ y ∈ τ t ∧ O.card = 2 ∧ O ⊆ im N t) = ∅ :=
      filter_eq_empty_iff.2 fun t _ h => by omega
    rw [h3]; simp
  -- cuts
  have todiv : ∀ {F M p : ℕ}, C * u ≤ F + u * p → F ≤ M → (C : ℚ) ≤ (M : ℚ) / u + p := by
    intro F M p h h'
    have h1 : (C * u : ℚ) ≤ M + u * p := by exact_mod_cast h.trans (Nat.add_le_add_right h' _)
    have h2 : (M : ℚ) / u + p = (M + u * p) / u := by field_simp
    rw [h2, le_div_iff₀ hu]; exact h1
  have hcA : k ≤ S.card + P → k + 2 * P ≤ 2 * n + 1 →
      (C : ℚ) ≤ c + ∑ Y ∈ O, (cT N B Y / u : ℚ) + P := by
    intro h1 h2
    have h3 := wt_compl H A
    rw [hPA] at h3
    have := todiv (H.cut' A (by rw [hα]; exact h1) (by omega)) (cutZ N hSO)
    rw [hPA] at this
    rw [hc, ← sum_div, ← add_div]
    push_cast at this; exact this
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · -- only parts with one vertex
    rw [card_eq_zero.1 h0, sum_empty] at hcA ⊢
    rw [add_zero] at hcA ⊢
    have hs := hsmall0 (by omega)
    have hB4 : B.card = S.card := by omega
    rw [hB4] at hδ
    by_cases hk : S.card + P < k
    · have h1 : (n * 2 ≤ S.card * (n + 1 - (S.card + P)) ∧ S.card % 2 = 0) ∨
          (n ≤ S.card * (n + 1 - (S.card + P)) ∧ S.card % 2 = 1) := by
        rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · have h2 : S.card ≤ 5 := by omega
          have h3 : 3 ≤ S.card := by omega
          generalize S.card = s at *
          generalize P = p at *
          have : p ≤ 5 := by omega
          clear * - h2 h3 this hk
          interval_cases s <;> interval_cases p <;> omega
        · have h2 : S.card ≤ 6 := by omega
          have h3 : 3 ≤ S.card := by omega
          generalize S.card = s at *
          generalize P = p at *
          have : p ≤ 6 := by omega
          clear * - h2 h3 this hk
          interval_cases s <;> interval_cases p <;> omega
      have h2 := hs (by rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)
      rw [hB4]
      rcases hδ with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] <;> refine le_trans ?_ h2
      · exact_mod_cast (by omega : n * 1 ≤ _)
      · exact_mod_cast (by omega : n * 2 ≤ _)
    · refine hδ2.trans ?_
      push Not at hk
      rcases H.num with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        swap
        · rw [h1] at a1; norm_num at a1
        rw [a1] at hcσ ⊢
        rw [a2] at hcrP
        by_cases hP6 : 6 ≤ P
        · have : (6 : ℚ) ≤ P := by exact_mod_cast hP6
          linarith
        · have h4 := hcA hk (by omega)
          have : (P : ℚ) ≤ 5 := by exact_mod_cast (by omega : P ≤ 5)
          rw [a3] at h4
          linarith
      · rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · rw [h1] at a1; norm_num at a1
        rw [a1] at hcσ ⊢
        rw [a2] at hcrP
        by_cases hP6 : 8 ≤ P
        · have : (8 : ℚ) ≤ P := by exact_mod_cast hP6
          linarith
        · have h4 := hcA hk (by omega)
          have : (P : ℚ) ≤ 7 := by exact_mod_cast (by omega : P ≤ 7)
          rw [a3] at h4
          linarith
  · -- one part with several vertices
    obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
    rw [sum_singleton] at hcA ⊢
    have hZ : Z ∈ B := hOB (by simp)
    have hx4 := hO4 Z (by simp)
    have hsZ := hO Z (by simp)
    have hTZ := hT0 Z
    have hrZ := hr0 Z
    have hrr := rr_add H N B Z
    have hs := hsmall0 (by omega)
    by_cases hk : S.card + P < k
    · have h1 : (n + 2 ≤ S.card * (n + 1 - (S.card + P)) ∧ S.card % 2 = 1) ∨
          (2 ≤ S.card * (n + 1 - (S.card + P)) ∧ S.card % 2 = 0) := by
        rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · have h2 : S.card ≤ 5 := by omega
          have h3 : 2 ≤ S.card := by omega
          generalize S.card = s at *
          generalize P = p at *
          have : p ≤ 5 := by omega
          clear * - h2 h3 this hk
          interval_cases s <;> interval_cases p <;> omega
        · have h2 : S.card ≤ 6 := by omega
          have h3 : 2 ≤ S.card := by omega
          generalize S.card = s at *
          generalize P = p at *
          have : p ≤ 6 := by omega
          clear * - h2 h3 this hk
          interval_cases s <;> interval_cases p <;> omega
      have h2 := hs (by rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)
      rcases h1 with ⟨h1, e⟩ | ⟨h1, e⟩
      · have : ((n + 2 : ℕ) : ℚ) ≤ σ := le_trans (by exact_mod_cast h1) h2
        push_cast at this
        linarith
      · have : ((2 : ℕ) : ℚ) ≤ σ := le_trans (by exact_mod_cast h1) h2
        push_cast at this
        rcases hδ with ⟨e1, e'⟩ | ⟨e1, e'⟩
        · rw [e1]; linarith
        · omega
    refine hδ2.trans ?_
    push Not at hk
    by_cases hP4 : 4 ≤ P
    · have : (4 : ℚ) ≤ P := by exact_mod_cast hP4
      have h1 := mul_le_mul_of_nonneg_left this hcr
      rcases hnum with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [a2] at h1 hcrP
      · linarith
      · -- here the loss is at most `10/9`
        by_cases e : sz N Z = 2 ∧ pp N w Z = 0
        · have h3 := (hx Z hZ).two0 e.1 e.2
          have h4 := two0T Z (by simp) e.1 e.2
          rw [a1] at h3 h4 ⊢
          linarith
        · have := hO5 Z (by simp) e
          linarith
    have hP3 : (P : ℚ) ≤ 3 := by exact_mod_cast (by omega : P ≤ 3)
    have hcA' := hcA hk (by rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)
    -- the cut around the whole block
    have hcE : k + 2 * (P + pp N w Z) ≤ 2 * n + 1 →
        (C : ℚ) ≤ c + rr N B Z / u + (P + pp N w Z : ℕ) := by
      intro h1
      set E := univ.filter fun x => N.π x ∈ B with hE
      have e1 : pw w E = P + pp N w Z := by
        rw [hE, pw_parts, ← hSO, sum_union hdis, sum_singleton]
      have e2 : ∑ x ∈ A, w x ≤ ∑ x ∈ E, w x := sum_le_sum_of_subset fun x hx =>
        mem_filter.2 ⟨mem_univ _, hSB (mem_filter.1 hx).2⟩
      have e3 := wt_compl H E
      have e4 := cut_all HS N hSO
      have e5 : (univ.filter fun t => (∃ x ∈ τ t, x ∈ E) ∧ ∃ x ∈ τ t, x ∉ E).card ≤
          cC N B S + ∑ Y ∈ ({Z} : Finset N.P), rr N B Y := by
        refine le_trans (card_le_card fun t ht => ?_) e4
        simp only [hE, mem_filter, mem_univ, true_and, not_not] at ht ⊢
        exact ⟨ht.2, ht.1⟩
      have := todiv (H.cut' E (by omega) (by omega)) e5
      rw [e1, sum_singleton] at this
      rw [hc, ← add_div]
      push_cast at this ⊢; exact this
    by_cases e : sz N Z = 2 ∧ pp N w Z = 0
    · have h3 := (hx Z hZ).two0 e.1 e.2
      have h4 := two0T Z (by simp) e.1 e.2
      have h5 := hcE (by rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)
      rw [e.2] at h5
      push_cast at h5
      rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rw [a1] at h3 h4 hcσ ⊢ <;>
        rw [a3] at h5 hcA' <;> linarith
    have hx5 := hO5 Z (by simp) e
    by_cases hP38 : n = 8 ∧ P = 3
    · rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · rw [a2, hP38.2] at hcrP
        push_cast at hcrP
        linarith
      · rw [hP38.1] at a1; norm_num at a1
    have hPn : (n : ℚ) = 8 → (P : ℚ) ≤ 2 := fun h => by
      have : n = 8 := by exact_mod_cast h
      exact_mod_cast (by omega : P ≤ 2)
    by_cases h7 : 7 ≤ sz N Z + pp N w Z
    · have h3 := (hx Z hZ).large (by have := pp_le (w := w) N Z; omega) h7
      rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have := hPn a1
        rw [a1] at h3 hcσ ⊢; rw [a3] at hcA'; linarith
      · rw [a1] at h3 hcσ ⊢; rw [a3] at hcA'; linarith
    have hpZ := pp_le (w := w) N Z
    have h5 := hcE (by rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)
    push_cast at h5
    have hpZ0 : (0 : ℚ) ≤ pp N w Z := by positivity
    by_cases h2 : sz N Z = 2
    · have h3 := (hx Z hZ).two1 h2 (by omega)
      have h6 : (pp N w Z : ℚ) ≤ 2 := by exact_mod_cast (by omega : pp N w Z ≤ 2)
      rw [h2] at hrr
      push_cast at hrr
      rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have := hPn a1
        rw [a1] at h3 hcσ hrr ⊢; rw [a3] at hcA' h5; linarith
      · rw [a1] at h3 hcσ hrr ⊢; rw [a3] at hcA' h5; linarith
    · have h3 := (hx Z hZ).small (by omega) (by omega)
      have h6 : (sz N Z + pp N w Z : ℚ) ≤ 6 := by exact_mod_cast (by omega : sz N Z + pp N w Z ≤ 6)
      rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · have := hPn a1
        rw [a1] at h3 hcσ hrr ⊢; rw [a3] at hcA' h5; linarith
      · rw [a1] at h3 hcσ hrr ⊢; rw [a3] at hcA' h5; linarith
  · -- two parts with several vertices
    obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
    rw [sum_pair hne]
    have y1 := hO4 Z₁ (by simp)
    have y2 := hO4 Z₂ (by simp)
    rcases hδ with ⟨e1, e'⟩ | ⟨e1, e'⟩
    · rw [e1]; linarith
    refine hδ2.trans ?_
    by_cases hP1 : 1 ≤ P
    · have : (1 : ℚ) ≤ P := by exact_mod_cast hP1
      have h1 := mul_le_mul_of_nonneg_left this hcr
      rcases hnum with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [a2] at h1 hcrP <;> linarith
    have hP00 : P = 0 := by omega
    have hσc := hcσ0 hP00
    -- the part `Z` has two vertices of weight one
    have main : ∀ Z Z' : N.P, S ∪ {Z, Z'} = B → Z ∈ ({Z₁, Z₂} : Finset N.P) →
        Z' ∈ ({Z₁, Z₂} : Finset N.P) → sz N Z = 2 → pp N w Z = 0 → 2 * n ≤ σ + (x Z + x Z') := by
      intro Z Z' hB2 hZ hZ' e2 e3
      have z1 := hO4 Z hZ
      have z2 := hO4 Z' hZ'
      by_cases hk : S.card + 2 < k
      · have h1 := hsmall 4 (fun y hy => by
          have := few_F HS N (B := B) hS hy hZ e2
          exact_mod_cast this) (by rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)
        have h2 : 4 ≤ S.card * (n + 1 - (S.card + P + 4)) := by
          rw [hP00]
          rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
          · have h2 : S.card = 2 := by omega
            rw [h2]; omega
          · have h2 : S.card = 2 ∨ S.card = 4 := by omega
            rcases h2 with h2 | h2 <;> rw [h2] <;> omega
        have h3 : ((4 : ℕ) : ℚ) ≤ σ := le_trans (by exact_mod_cast h2) h1
        push_cast at h3
        linarith
      push Not at hk
      have key : ∀ Z Z' : N.P, S ∪ {Z, Z'} = B → Z ∈ ({Z₁, Z₂} : Finset N.P) → sz N Z = 2 →
          pp N w Z = 0 → (C : ℚ) ≤ c + rr N B Z / u + cT N B Z' / u := by
        intro Z Z' hB2 hZ e2 e3
        have hZS : Z ∉ S := fun h => by have := hS Z h; omega
        set E := univ.filter fun x => N.π x ∈ insert Z S with hE
        have m1 : pw w E = 0 := by rw [hE, pw_parts, sum_insert hZS, e3, ← hP, hP00]
        have m2 : ∑ x ∈ E, w x = S.card + 2 := by
          rw [hE, wt_parts H N, sum_insert hZS, e2, e3, ← wt_parts H N, ← hA, hα, hP00]; omega
        have m3 := wt_compl H E
        have := todiv (H.cut' E (by omega) (by
          rcases H.num with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega)) (cut_part N hB2)
        rw [m1] at this
        rw [hc, ← add_div, ← add_div]
        push_cast at this; linarith
      have l1 := key Z Z' hB2 hZ e2 e3
      have l2 := two0T Z hZ e2 e3
      have l3 := (hx Z (hOB hZ)).two0 e2 e3
      have l4 := hT0 Z
      have l5 := hT0 Z'
      have l6 := hr0 Z
      by_cases e : sz N Z' = 2 ∧ pp N w Z' = 0
      · have k1 := key Z' Z (by rw [pair_comm]; exact hB2) hZ' e.1 e.2
        have k2 := two0T Z' hZ' e.1 e.2
        rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rw [a1] at l2 k2 z1 z2 ⊢ <;>
          rw [a3] at l1 k1 <;> linarith
      · have k1 := hO Z' hZ'
        have k3 := hx Z' (hOB hZ')
        have k4 : (n : ℚ) + (cT N B Z' / u) / (3 * n) ≤ x Z' := by
          have k5 : (cT N B Z' / u : ℚ) / (3 * n) ≤ (cT N B Z' / u) / 5 :=
            div_le_div_of_nonneg_left l5 (by norm_num) (by linarith)
          rcases (by omega : (sz N Z' = 2 ∧ 0 < pp N w Z') ∨
            (3 ≤ sz N Z' ∧ sz N Z' + pp N w Z' ≤ 6) ∨
            (3 ≤ sz N Z' ∧ 7 ≤ sz N Z' + pp N w Z')) with e | e | e
          · exact k3.two1 e.1 e.2
          · have := k3.small e.1 e.2; linarith
          · have := k3.large e.1 e.2; linarith
        rcases hnum with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rw [a1] at l2 l3 k4 ⊢ <;>
          rw [a3] at l1 <;> linarith
    by_cases e : sz N Z₁ = 2 ∧ pp N w Z₁ = 0
    · exact main Z₁ Z₂ hSO (by simp) (by simp) e.1 e.2
    by_cases e2 : sz N Z₂ = 2 ∧ pp N w Z₂ = 0
    · have := main Z₂ Z₁ (by rw [pair_comm]; exact hSO) (by simp) (by simp) e2.1 e2.2
      linarith
    have := hO5 Z₁ (by simp) e
    have := hO5 Z₂ (by simp) e2
    linarith

include N in
lemma no_normalE : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (8 : ℚ) ≤ n := by exact_mod_cast H.hn
  choose x hx using fun Y => exists_shareE H N Y
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gX N n u Y ≤ n * Fintype.card V - 2 * n * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gX N n u Y = n * ∑ Y : N.P, (sz N Y : ℚ) - 2 * n * Fintype.card N.P +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gX, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gX N n u Y + n * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, crd n * pp N w Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  have h4 : n * ∑ B ∈ big N, (B.card : ℚ) - n * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => payE H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [← mul_sum, sum_sub_distrib, mul_sub]
  have h5 : ∑ Y : N.P, pp N w Y ≤ n := by
    rw [← pw_parts N univ]
    exact (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩).trans H.two
  have h6 : ∑ Y : N.P, crd n * (pp N w Y : ℚ) ≤ crd n * n := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (by exact_mod_cast h5) ?_
    rcases num_q H with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] <;> norm_num
  have h7 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n by linarith)
  rcases num_q H with ⟨a1, a2, -⟩ | ⟨a1, a2, -⟩ <;> rw [a1] at h1 h3 h4 h6 h7 <;>
    rw [a2] at h3 h6 <;> linarith

omit H in
/-- **The tree**, for degree 16 and 20. -/
theorem Sys8.exists_forest (H : Sys8 τ w n k C u) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right
    fun ⟨N⟩ => no_normalE H N

end

end ExplodeSharp
