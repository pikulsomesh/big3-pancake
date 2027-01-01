import PancakeBounds.SparseRows
import PancakeBounds.ScatterNear
import PancakeBounds.ScatterProb

/-!
# Stacks with few short cycles are about `n` flips apart

`sparse`: for every `ε > 0` there are `R` and `C` so that any two signed stacks `P`, `Q` of the same `n` pancakes are at most
`(1 + ε) n + C u + C` flips apart, where `u` is the number of pancakes on a closed walk of at most `R` steps in `P` and `Q` without a step back.
The signs of `Q` are respected.

Proof. Marks are put on the ends at random, with density `1 / K`. A row starts at every mark and follows the alternating cycle of `P` and `Q` to the next mark
(`SparseRows.lean`). There are few rows, they cut nearly all links of `P`, and all their contacts are links of `Q`. They can be scheduled, by `exists_fine`, and then
`near` gives one flip for every contact and a small number of further flips.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset

variable {α : Type}

/-- from a cut to the one before -/
abbrev prv (mp mq : End α → End α) : End α → End α := fun x => mp (mq x)

section
variable {mp mq : End α → End α} {Mk Ok : End α → Prop} {B : ℕ} {σ : End α → Bool}

theorem Side.back (H : Side mp mq σ) (x : End α) : nxt mp mq (prv mp mq x) = x := by simp only [nxt, prv, H.pp, H.qq]
theorem Side.back' (H : Side mp mq σ) (x : End α) : prv mp mq (nxt mp mq x) = x := by simp only [nxt, prv, H.pp, H.qq]

theorem Side.backs (H : Side mp mq σ) (e : End α) {i j : ℕ} (h : j ≤ i) : (nxt mp mq)^[j] ((prv mp mq)^[i] e) = (prv mp mq)^[i - j] e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply, Nat.add_sub_cancel_left]
  exact (Function.LeftInverse.iterate (H.back) j) _

/-- an end with a mark not far behind it is on a row -/
theorem arc_cover (H : Side mp mq σ) {e : End α} (he : σ e = true) {i : ℕ} (hi : i < B) (hM : Mk ((prv mp mq)^[i] e))
    (hO : ∀ j ≤ i, Ok ((prv mp mq)^[j] e)) : s(e, mp e) ∈ arcs mp mq Mk Ok B σ := by
  classical
  have hex : ∃ i, Mk ((prv mp mq)^[i] e) := ⟨i, hM⟩
  set k := Nat.find hex with hk
  have hki : k ≤ i := Nat.find_le hM
  have h1 : Mk ((prv mp mq)^[k] e) := Nat.find_spec hex
  have h2 : ∀ j < k, ¬ Mk ((prv mp mq)^[j] e) := fun j hj => Nat.find_min hex hj
  set z := (prv mp mq)^[k] e with hz
  have h3 : ∀ j ≤ k, (nxt mp mq)^[j] z = (prv mp mq)^[k - j] e := fun j hj => H.backs e hj
  have h4 : σ z = true := by rw [← H.iter z k, h3 k le_rfl, Nat.sub_self]; exact he
  have h5 : k + 1 ≤ len mp mq Mk Ok B z := le_len (by omega) fun j hj => by
    rw [h3 j (by omega)]
    exact ⟨hO _ (by omega), fun h => h2 _ (by omega)⟩
  refine ⟨⟨z, h4, h1, hO k hki⟩, _, mem_arc.2 ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) h5, rfl⟩, ?_⟩
  show _ = s((nxt mp mq)^[k] z, mp ((nxt mp mq)^[k] z))
  rw [h3 k le_rfl, Nat.sub_self]; rfl

/-- near a pancake that is far from short cycles the ends are different -/
theorem back_inj {P Q : Stack α} (hP : Full P) (hQ : Full Q) (H : Side mp mq σ) (hOk : ∀ x, Ok x → s(x, mp x) ∈ links P)
    (hOk' : ∀ x, Ok x → s(mp x, mq (mp x)) ∈ links Q) {R : ℕ} (hcl : ∀ x, Ok x → Clear P Q R x.1) (hR : 2 * B ≤ R) {e : End α}
    (h : ∀ j < B, Ok ((prv mp mq)^[j] e)) {i j : ℕ} (hij : i < j) (hj : j < B) : (prv mp mq)^[i] e ≠ (prv mp mq)^[j] e := by
  intro h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  set u := (prv mp mq)^[i + k + 1] e with hu
  have it : ∀ m ≤ k + 1, (nxt mp mq)^[m] u = (prv mp mq)^[i + k + 1 - m] e := fun m hm => H.backs e (by omega)
  obtain ⟨w, w1, w2, w3, -⟩ := row_word hP hQ (mp := mp) (mq := mq) u k fun m hm => by
    have h2 : Ok ((nxt mp mq)^[m] u) := by rw [it m (by omega)]; exact h _ (by omega)
    refine ⟨hOk _ h2, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hOk' _ h2
  refine hcl u (h _ hj) w (by rintro rfl; simp at w1) (by omega) w3 ?_
  have h3 : (nxt mp mq)^[k + 1] u = u := by rw [it _ le_rfl, show i + k + 1 - (k + 1) = i by omega, h1]
  change Walk P Q w u.1 ((nxt mp mq)^[k + 1] u).1 at w2
  rwa [h3] at w2

/-- the number of ends that are not good -/
theorem bad_card [Finite α] {P Q : Stack α} {R : ℕ} (hp : ∀ x, mp (mp x) = x) (h1 : {x | s(x, mp x) ∉ links P}.ncard ≤ 2)
    (h2 : {x | s(x, mq x) ∉ links Q}.ncard ≤ 2) :
    {x : End α | ¬ (Clear P Q R x.1 ∧ s(x, mp x) ∈ links P ∧ s(mp x, mq (mp x)) ∈ links Q)}.ncard ≤
      2 * {a | ¬ Clear P Q R a}.ncard + 4 := by
  have h3 : {x | s(mp x, mq (mp x)) ∉ links Q}.ncard ≤ 2 := by
    refine le_trans (Set.ncard_le_ncard_of_injOn mp (fun x hx => hx) ?_ (Set.toFinite _)) h2
    intro x _ y _ h
    rw [← hp x, h, hp]
  have h4 : {x : End α | ¬ (Clear P Q R x.1 ∧ s(x, mp x) ∈ links P ∧ s(mp x, mq (mp x)) ∈ links Q)} ⊆
      ({a | ¬ Clear P Q R a} ×ˢ (Set.univ : Set Bool)) ∪ ({x | s(x, mp x) ∉ links P} ∪ {x | s(mp x, mq (mp x)) ∉ links Q}) := by
    intro x hx
    by_cases h5 : Clear P Q R x.1
    · by_cases h6 : s(x, mp x) ∈ links P
      · exact .inr (.inr fun h7 => hx ⟨h5, h6, h7⟩)
      · exact .inr (.inl h6)
    · exact .inl ⟨h5, trivial⟩
  refine (Set.ncard_le_ncard h4 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  have h5 := Set.ncard_union_le {x | s(x, mp x) ∉ links P} {x | s(mp x, mq (mp x)) ∉ links Q}
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

/-- the links that are not cut -/
theorem lost_card [Finite α] {P : Stack α} (H : Side mp mq σ) (h0 : ∀ e f, s(e, f) ∈ links P → mp e = f) :
    (links P \ arcs mp mq Mk Ok B σ).ncard ≤ B * {x | ¬ Ok x}.ncard +
      {e | (∀ j < B, Ok ((prv mp mq)^[j] e)) ∧ ∀ j < B, ¬ Mk ((prv mp mq)^[j] e)}.ncard := by
  classical
  have h1 : links P \ arcs mp mq Mk Ok B σ ⊆ (fun e => s(e, mp e)) '' {e | σ e = true ∧ s(e, mp e) ∉ arcs mp mq Mk Ok B σ} := by
    rintro l ⟨h1, h2⟩
    induction l with
    | h e f =>
      obtain rfl := h0 e f h1
      cases h3 : σ e with
      | true => exact ⟨e, ⟨h3, h2⟩, rfl⟩
      | false =>
        refine ⟨mp e, ⟨by rw [H.sp, h3]; rfl, ?_⟩, ?_⟩
        · rw [H.pp, Sym2.eq_swap]; exact h2
        · simp only [H.pp]; exact Sym2.eq_swap
  have h2 : {e | σ e = true ∧ s(e, mp e) ∉ arcs mp mq Mk Ok B σ} ⊆ {e | ∃ j < B, ¬ Ok ((prv mp mq)^[j] e)} ∪
      {e | (∀ j < B, Ok ((prv mp mq)^[j] e)) ∧ ∀ j < B, ¬ Mk ((prv mp mq)^[j] e)} := by
    rintro e ⟨h3, h4⟩
    by_cases h5 : ∃ j < B, ¬ Ok ((prv mp mq)^[j] e)
    · exact .inl h5
    · push Not at h5
      exact .inr ⟨h5, fun j hj h6 => h4 (arc_cover H h3 hj h6 fun i hi => h5 i (by omega))⟩
  have h3 : {e | ∃ j < B, ¬ Ok ((prv mp mq)^[j] e)}.ncard ≤ B * {x | ¬ Ok x}.ncard := by
    have := card_rel (A := {e | ∃ j < B, ¬ Ok ((prv mp mq)^[j] e)}) (B := ((range B : Finset ℕ) : Set ℕ) ×ˢ {x | ¬ Ok x})
      ((Finset.finite_toSet _).prod (Set.toFinite _)) (fun e x => x.2 = (prv mp mq)^[x.1] e) (by
        rintro e ⟨j, h3, h4⟩; exact ⟨(j, _), ⟨by simpa using h3, h4⟩, rfl⟩) (by
        rintro e e' x - - h3 h4
        exact ((Function.LeftInverse.iterate H.back x.1).injective) (h3.symm.trans h4))
    rwa [Set.ncard_prod, Set.ncard_coe_finset, card_range] at this
  exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans
    ((Set.ncard_le_ncard h2 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right h3 _))))
end

/-- **Stacks with few short cycles.** -/
theorem sparse (ε : ℚ) (hε : 0 < ε) : ∃ (R : ℕ) (C : ℚ), 0 ≤ C ∧ ∀ (α : Type) [Fintype α] (P Q : Stack α), Full P → Full Q →
    ∃ k : ℕ, SReach k P Q ∧ (k : ℚ) ≤ (1 + ε) * Fintype.card α + C * {a | ¬ Clear P Q R a}.ncard + C := by
  classical
  obtain ⟨c₀, hc₀, near⟩ := near
  obtain ⟨K, hK⟩ := exists_nat_gt (16 / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKp : 0 < K := by exact_mod_cast hK0
  have hK1 : (1 : ℚ) ≤ K := by exact_mod_cast hKp
  have hx0 : (0 : ℚ) ≤ 1 - 1 / K := by rw [sub_nonneg, div_le_one hK0]; exact hK1
  have hx1 : (1 : ℚ) - 1 / K < 1 := by
    have : (0 : ℚ) < 1 / K := by positivity
    linarith
  obtain ⟨B₀, hB₀⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (8 * (c₀ + 1)) by positivity) hx1
  set B := B₀ + 1 with hB
  have hBp : 0 < B := by omega
  have hBx : (1 - 1 / (K : ℚ)) ^ B ≤ ε / (8 * (c₀ + 1)) := (pow_le_pow_of_le_one hx0 hx1.le (Nat.le_succ _)).trans hB₀.le
  obtain ⟨ε₁, hε₁, near⟩ := near B (ε / 4) (by linarith)
  obtain ⟨m, R₀, fine⟩ := exists_fine B ε₁ hε₁
  obtain ⟨C₁, hC₁, near⟩ := near m
  set R := 2 * B + R₀ with hR
  refine ⟨R, C₁ + 4 * (c₀ * B), by positivity, ?_⟩
  intro α _ P Q hP hQ
  set n := Fintype.card α with hn
  set un := {a | ¬ Clear P Q R a}.ncard with hun
  by_cases hP0 : P = []
  · have : IsEmpty α := ⟨fun a => by have := hP.2 a; rw [hP0] at this; simp at this⟩
    have hQ0 : Q = [] := by
      rcases Q with _ | ⟨x, Q⟩
      · rfl
      · exact (this.false x.1).elim
    rw [hP0, hQ0]
    exact ⟨0, .refl _, by push_cast; positivity⟩
  have hQ0 : Q ≠ [] := by
    rintro rfl
    obtain ⟨x, _, rfl⟩ := List.exists_cons_of_ne_nil hP0
    have := hQ.2 x.1; simp at this
  obtain ⟨mp, p1, p2, p3, p4⟩ := exists_ring hP hP0
  obtain ⟨mq, q1, q2, q3, q4⟩ := exists_ring hQ hQ0
  obtain ⟨σ, s1, s2⟩ := exists_side p1 p2 q1 q2
  have H : Side mp mq σ := ⟨p1, q1, s1, s2⟩
  set Ok : End α → Prop := fun x => Clear P Q R x.1 ∧ s(x, mp x) ∈ links P ∧ s(mp x, mq (mp x)) ∈ links Q with hOkdef
  have hOk : ∀ x, Ok x → s(x, mp x) ∈ links P := fun x h => h.2.1
  have hOk' : ∀ x, Ok x → s(mp x, mq (mp x)) ∈ links Q := fun x h => h.2.2
  have hcl : ∀ x, Ok x → Clear P Q R x.1 := fun x h => h.1
  have hbad : {x | ¬ Ok x}.ncard ≤ 2 * un + 4 := bad_card p1 p4 q4
  -- the marks
  let Un : (End α → Fin K) → Set (End α) := fun ω => {e | (∀ j < B, Ok ((prv mp mq)^[j] e)) ∧ ∀ j < B, ¬ (ω ((prv mp mq)^[j] e)).val = 0}
  have hN : (Fintype.card (End α) : ℚ) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  have e1 : Ex (fun ω : End α → Fin K => ∑ x, ind ((ω x).val = 0)) = 2 * n / K := by
    rw [Ex_sum, sum_congr rfl fun x _ => Ex_one hKp x, sum_const, card_univ, nsmul_eq_mul, hN]; ring
  have e2 : Ex (fun ω : End α → Fin K => ∑ e, ind (e ∈ Un ω)) ≤ 2 * n * (1 - 1 / K) ^ B := by
    rw [Ex_sum]
    calc _ ≤ ∑ _e : End α, (1 - 1 / (K : ℚ)) ^ B := by
          refine sum_le_sum fun e _ => ?_
          by_cases h : ∀ j < B, Ok ((prv mp mq)^[j] e)
          · have h1 : ((range B).image fun j => (prv mp mq)^[j] e).card = B := by
              rw [card_image_of_injOn, card_range]
              intro i hi j hj h1
              rw [coe_range, Set.mem_Iio] at hi hj
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with h2 | h2
              · exact back_inj hP hQ H hOk hOk' hcl (by omega) h h2 hj h1
              · exact back_inj hP hQ H hOk hOk' hcl (by omega) h h2 hi h1.symm
            have h3 := Ex_none (α := End α) hKp ((range B).image fun j => (prv mp mq)^[j] e)
            rw [h1] at h3
            rw [← h3]
            refine Ex_mono fun ω => ind_mono fun h2 a ha => ?_
            obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
            exact h2.2 j (mem_range.1 hj)
          · rw [show (fun ω : End α → Fin K => ind (e ∈ Un ω)) = fun _ => 0 from funext fun ω => ind_neg fun h' => h h'.1, Ex_const hKp]
            exact pow_nonneg hx0 _
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hN]
  obtain ⟨ω, hω⟩ := exists_ge hKp fun ω : End α → Fin K => (-2) * ∑ x, ind ((ω x).val = 0) + (-c₀) * ∑ e, ind (e ∈ Un ω)
  rw [Ex_add, Ex_smul, Ex_smul, e1] at hω
  set Mk : End α → Prop := fun x => (ω x).val = 0 with hMk
  -- the rows
  obtain ⟨hG, O⟩ := arc_rs (B := B) (Mk := Mk) hP H hOk hBp
  set G := arcs mp mq Mk Ok B σ with hGdef
  set rw' : Start Mk Ok σ → Row α := fun z => arc mp mq Mk Ok B z.1 with hrw
  obtain ⟨X, f, good, hg, hcount⟩ := fine α (Start Mk Ok σ) P G rw' hP hG O fun W X z hz hL =>
    arc_own hP hQ H hOk hOk' hcl (le_of_eq hR.symm) hBp W X z hz hL
  have hcon : ∀ z, ∀ l ∈ contacts (rw' z), l ∈ links Q := by
    intro z l hl
    obtain ⟨i, hi, rfl⟩ := arc_contact hl
    rw [Function.iterate_succ_apply']
    exact hOk' _ (len_spec (mp := mp) (mq := mq) (Mk := Mk) (Ok := Ok) (B := B) z.1 i (by omega)).1
  obtain ⟨k, r1, r2⟩ := near α (Start Mk Ok σ) P Q G X rw' f good hP hG hQ O hg hcount (fun l h1 _ h3 => by
    obtain ⟨z, v, hv, rfl⟩ := h1
    exact absurd ⟨v, hv, rfl⟩ (h3 z)) fun z _ l hl => hcon z l hl
  refine ⟨k, r1, ?_⟩
  -- the count
  have c1 : ({l | ∃ z, l ∈ contacts (rw' z)}.ncard : ℚ) ≤ n := by
    have h1 : {l | ∃ z, l ∈ contacts (rw' z)} ⊆ links Q := by rintro l ⟨z, h⟩; exact hcon z l h
    exact_mod_cast (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (links_card hQ)
  have c2 : (Fintype.card (Start Mk Ok σ) : ℚ) ≤ ∑ x, ind ((ω x).val = 0) := by
    rw [sum_ind, Fintype.card_subtype]
    exact_mod_cast card_le_card fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨mem_univ _, hx.2.2.1⟩
  have c3 : ((links P \ G).ncard : ℚ) ≤ B * (2 * un + 4) + ∑ e, ind (e ∈ Un ω) := by
    have h1 := lost_card (Mk := Mk) (Ok := Ok) (B := B) H p3
    have h2 : (∑ e, ind (e ∈ Un ω)) = (((Un ω).ncard : ℕ) : ℚ) := by
      rw [sum_ind, ← Set.ncard_coe_finset]; simp
    rw [h2]
    exact_mod_cast h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbad) _)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have c4 : 2 * (2 * (n : ℚ) / K) ≤ ε / 4 * n := by
    rw [div_lt_iff₀ hε] at hK
    rw [show 2 * (2 * (n : ℚ) / K) = 4 * n / K by ring, div_le_iff₀ hK0]
    nlinarith
  have c5 : c₀ * Ex (fun ω : End α → Fin K => ∑ e, ind (e ∈ Un ω)) ≤ ε / 4 * n := by
    refine (mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left hBx (by positivity))) hc₀).trans ?_
    have : c₀ / (c₀ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc _ = c₀ / (c₀ + 1) * (ε / 4 * n) := by field_simp; ring
      _ ≤ 1 * (ε / 4 * n) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := one_mul _
  have c6 := mul_le_mul_of_nonneg_left c3 hc₀
  have c7 : (0 : ℚ) ≤ un := Nat.cast_nonneg _
  have c8 : 0 ≤ C₁ * un := by positivity
  have c9 : 0 ≤ c₀ * B * un := by positivity
  nlinarith

end Pancake.FT.Scat
