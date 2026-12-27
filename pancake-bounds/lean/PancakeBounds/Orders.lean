import PancakeBounds.Box
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Logic.Equiv.Fintype

/-!
# Most orders are rich in batches: the counting part of Lemma 13

`j` pieces stand in some order `σ : π ≃ Fin j`. The places are divided into `k` bins of nearly equal size.
We are given disjoint `r`-tuples of pieces, the rows. All but a share of `2 ^ (-D n)` of the orders have the
following property: for every colouring of the rows by `q` colours there are a colour and a full box of
bin tuples, each hit by many rows of that colour.
-/

namespace Pancake.Orders
open Finset Pancake.Box

variable {π ι ρ : Type} [Fintype π] [DecidableEq π] [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
variable {j k r : ℕ}

/-- every way of placing some of the pieces extends to equally many orders -/
theorem perm_count (hj : Fintype.card π = j) (x : ι ↪ π) (Q : (ι → Fin j) → Prop) [DecidablePred Q] :
    ({σ : π ≃ Fin j | Q (σ ∘ x)} : Finset _).card * j.descFactorial (Fintype.card ι) ≤
      j.factorial * ({e : ι → Fin j | Q e} : Finset _).card := by
  classical
  let res : (π ≃ Fin j) → (ι ↪ Fin j) := fun σ => x.trans σ.toEmbedding
  let fib : (ι ↪ Fin j) → ℕ := fun e => ({σ : π ≃ Fin j | res σ = e} : Finset _).card
  have hfib : ∀ e e', fib e = fib e' := by
    intro e e'
    obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin j), ∀ i, p (e i) = e' i := by
      let f : {y // y ∈ Set.range e} ≃ {y // y ∈ Set.range e'} :=
        (Equiv.ofInjective e e.injective).symm.trans (Equiv.ofInjective e' e'.injective)
      refine ⟨f.extendSubtype, fun i => ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨i, rfl⟩]
      have : (⟨e i, ⟨i, rfl⟩⟩ : {y // y ∈ Set.range e}) = Equiv.ofInjective e e.injective i := rfl
      rw [this]
      simp [f]
    refine Finset.card_bij' (fun σ _ => σ.trans p) (fun σ _ => σ.trans p.symm) ?_ ?_ ?_ ?_
    · intro σ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      ext i : 1; have := DFunLike.congr_fun h i
      simp only [res, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply] at this ⊢
      rw [this, hp]
    · intro σ h
      simp only [mem_filter, mem_univ, true_and] at h ⊢
      ext i : 1; have := DFunLike.congr_fun h i
      simp only [res, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply] at this ⊢
      rw [this, ← hp, Equiv.symm_apply_apply]
    · intro σ _; ext; simp
    · intro σ _; ext; simp
  have h1 : ∀ s : Finset (ι ↪ Fin j), ({σ : π ≃ Fin j | res σ ∈ s} : Finset _).card = ∑ e ∈ s, fib e := by
    intro s
    rw [Finset.card_eq_sum_card_fiberwise (f := res) (t := s) (fun σ h => by simpa using h)]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1; ext σ
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
  have h2 : (univ : Finset (π ≃ Fin j)).card = j.factorial := by
    rw [Finset.card_univ, Fintype.card_equiv (Fintype.equivFinOfCardEq hj), hj]
  by_cases hne : Nonempty (ι ↪ Fin j)
  · obtain ⟨e0⟩ := hne
    have h3 := h1 univ
    simp only [mem_univ, Finset.filter_true] at h3
    rw [h2, Finset.sum_congr rfl fun e _ => hfib e e0, Finset.sum_const, Finset.card_univ,
      Fintype.card_embedding_eq, Fintype.card_fin, smul_eq_mul] at h3
    have h4 := h1 {e : ι ↪ Fin j | Q e}
    rw [Finset.sum_congr rfl fun e _ => hfib e e0, Finset.sum_const, smul_eq_mul] at h4
    have h5 : ({σ : π ≃ Fin j | Q (σ ∘ x)} : Finset _) = ({σ | res σ ∈ ({e : ι ↪ Fin j | Q e} : Finset _)} :
        Finset (π ≃ Fin j)) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      exact Iff.rfl
    rw [h5, h4, h3]
    have h6 : ({e : ι ↪ Fin j | Q e} : Finset _).card ≤ ({e : ι → Fin j | Q e} : Finset _).card := by
      refine Finset.card_le_card_of_injOn (fun e => ⇑e) (fun e h => by simpa using h) ?_
      intro e _ e' _ h; exact DFunLike.coe_injective h
    calc _ = Nat.descFactorial j (Fintype.card ι) * fib e0 * ({e : ι ↪ Fin j | Q e} : Finset _).card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h6
  · have : ({σ : π ≃ Fin j | Q (σ ∘ x)} : Finset _) = ∅ := by
      ext σ; exact absurd ⟨res σ⟩ hne
    rw [this]; simp

/-! ### Bins -/

/-- the bin of a place -/
def bin (hk : 0 < k) (p : Fin j) : Fin k :=
  ⟨p * k / j, by
    have := p.2
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.mul_comm k j]; exact Nat.mul_lt_mul_of_pos_right this hk⟩

theorem bin_lt (hk : 0 < k) {p p' : Fin j} (h : bin hk p < bin hk p') : p < p' := by
  by_contra hn
  have : (p' : ℕ) ≤ p := by simpa using hn
  have h1 : (p' : ℕ) * k / j ≤ p * k / j := Nat.div_le_div_right (Nat.mul_le_mul_right _ this)
  have h2 : (p : ℕ) * k / j < p' * k / j := h
  omega

theorem bin_card (hk : 0 < k) (hjk : k ≤ j) (u : Fin k) :
    k * ({p : Fin j | bin hk p = u} : Finset _).card ≤ 2 * j := by
  set s := ({p : Fin j | bin hk p = u} : Finset _) with hs
  -- a bin is contained in an interval of length at most `j / k + 1`
  have hj : 0 < j := by omega
  have h1 : (s.map Fin.valEmbedding) ⊆ Finset.Ico ((u * j + (k - 1)) / k) ((u * j + (k - 1)) / k + (j / k + 1)) := by
    intro p hp
    obtain ⟨p, hp', rfl⟩ := Finset.mem_map.1 hp
    have hp : (p : ℕ) * k / j = u := by
      rw [hs] at hp'
      have := (mem_filter.1 hp').2; exact congrArg Fin.val this
    have h2 : (u : ℕ) * j ≤ p * k := by rw [← hp]; exact Nat.div_mul_le_self _ _
    have h3 : (p : ℕ) * k < (u + 1) * j := by rw [← hp, Nat.succ_mul]; exact Nat.lt_div_mul_add hj
    simp only [Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk]
      have : (p : ℕ).succ * k = p * k + k := Nat.succ_mul _ _
      omega
    · by_contra hc
      have h4 : (u * j + (k - 1)) / k + (j / k + 1) ≤ p := by omega
      have h5 := Nat.mul_le_mul_right k h4
      have h6 := Nat.lt_div_mul_add (a := u * j + (k - 1)) hk
      have h7 := Nat.lt_div_mul_add (a := j) hk
      have h8 : ((u * j + (k - 1)) / k + (j / k + 1)) * k =
        (u * j + (k - 1)) / k * k + j / k * k + k := by ring
      have h9 : ((u : ℕ) + 1) * j = u * j + j := Nat.succ_mul _ _
      omega
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at h2
  have h3 : s.card ≤ j / k + 1 := h2
  calc k * s.card ≤ k * (j / k + 1) := Nat.mul_le_mul_left _ h3
    _ = k * (j / k) + k := by ring
    _ ≤ j + j := Nat.add_le_add (Nat.mul_div_le _ _) hjk
    _ = 2 * j := by ring

/-- Few orders put all the rows of `ι` into a small set `A` of bin tuples. -/
theorem all_in (hk : 0 < k) (hjk : k ≤ j) (hj : Fintype.card π = j) (x : ι × Fin r ↪ π)
    (hl : 2 * (r * Fintype.card ι) ≤ j) (A : Finset (Fin r → Fin k)) :
    ({σ : π ≃ Fin j | ∀ i, (fun s => bin hk (σ (x (i, s)))) ∈ A} : Finset _).card * k ^ (r * Fintype.card ι) ≤
      j.factorial * (4 ^ r * A.card) ^ Fintype.card ι := by
  classical
  set l := Fintype.card ι
  have h1 := perm_count hj x fun e => ∀ i, (fun s => bin hk (e (i, s))) ∈ A
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  -- the number of placings
  have h2 : k ^ (r * l) * ({e : ι × Fin r → Fin j | ∀ i, (fun s => bin hk (e (i, s))) ∈ A} : Finset _).card ≤
      (A.card * (2 * j) ^ r) ^ l := by
    have e1 : ({e : ι × Fin r → Fin j | ∀ i, (fun s => bin hk (e (i, s))) ∈ A} : Finset _).card =
        (Fintype.piFinset fun _ : ι => ({f : Fin r → Fin j | (fun s => bin hk (f s)) ∈ A} : Finset _)).card := by
      refine Finset.card_bij' (fun e _ => fun i s => e (i, s)) (fun f _ => fun p => f p.1 p.2) ?_ ?_ ?_ ?_
      · intro e h; simpa [Fintype.mem_piFinset] using h
      · intro f h; simpa [Fintype.mem_piFinset] using h
      · intro e _; rfl
      · intro f _; rfl
    have e2 : k ^ r * ({f : Fin r → Fin j | (fun s => bin hk (f s)) ∈ A} : Finset _).card ≤
        A.card * (2 * j) ^ r := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun f s => bin hk (f s)) (t := A) (fun f h => by simpa using h),
        Finset.mul_sum, ← smul_eq_mul (a := A.card), ← Finset.sum_const]
      refine Finset.sum_le_sum fun v _ => ?_
      calc _ ≤ k ^ r * (Fintype.piFinset fun s => ({p : Fin j | bin hk p = v s} : Finset _)).card := by
            refine Nat.mul_le_mul_left _ (Finset.card_le_card fun f h => ?_)
            simp only [mem_filter] at h
            simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
            exact fun s => congrFun h.2 s
        _ = ∏ s : Fin r, k * ({p : Fin j | bin hk p = v s} : Finset _).card := by
            rw [Fintype.card_piFinset, Finset.prod_mul_distrib]; simp
        _ ≤ ∏ s : Fin r, 2 * j := Finset.prod_le_prod fun s _ => bin_card hk hjk _
        _ = (2 * j) ^ r := by simp
    rw [e1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left e2 _
  have h3 : j ^ (r * l) ≤ 2 ^ (r * l) * j.descFactorial (r * l) := by
    have := Nat.pow_sub_le_descFactorial j (r * l)
    calc j ^ (r * l) ≤ (2 * (j + 1 - r * l)) ^ (r * l) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (r * l) * (j + 1 - r * l) ^ (r * l) := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ this
  rw [mul_comm l r] at h1
  have hpos : 0 < j ^ (r * l) := pow_pos (by omega) _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  set N := ({σ : π ≃ Fin j | ∀ i, (fun s => bin hk (σ (x (i, s)))) ∈ A} : Finset _).card
  set E := ({e : ι × Fin r → Fin j | ∀ i, (fun s => bin hk (e (i, s))) ∈ A} : Finset _).card
  have h1 : N * j.descFactorial (r * l) ≤ j.factorial * E := h1
  calc N * k ^ (r * l) * j ^ (r * l) ≤ N * k ^ (r * l) * (2 ^ (r * l) * j.descFactorial (r * l)) :=
        Nat.mul_le_mul_left _ h3
    _ = k ^ (r * l) * 2 ^ (r * l) * (N * j.descFactorial (r * l)) := by ring
    _ ≤ k ^ (r * l) * 2 ^ (r * l) * (j.factorial * E) := Nat.mul_le_mul_left _ h1
    _ = j.factorial * 2 ^ (r * l) * (k ^ (r * l) * E) := by ring
    _ ≤ j.factorial * 2 ^ (r * l) * (A.card * (2 * j) ^ r) ^ l := Nat.mul_le_mul_left _ h2
    _ = j.factorial * (4 ^ r * A.card) ^ l * j ^ (r * l) := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
        simp only [← pow_mul]; ring

/-! ### The main count -/

/-- the number of bins: it depends on `D` only through `2 ^ (C * D)` -/
def bins (r b W D : ℕ) : ℕ := r * b ^ 2 * 2 ^ ((2 * r + (D + 2) * W) * b ^ r)

/-- a set of bin tuples without a full box is a small part of all of them -/
theorem small (hk : 0 < k) {b E : ℕ} (hb : 0 < b) (e : k = r * b ^ 2 * 2 ^ (E * b ^ r))
    (A : Finset (Fin r → Fin k)) (h : ∀ g ∈ grids r b A, ∃ i, ¬ Function.Injective (g i)) :
    A.card * 2 ^ E ≤ k ^ r := by
  by_contra hn
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have h1 := sparse hk hb A h
  have h2 : ((k : ℚ) ^ r) < A.card * 2 ^ E := by exact_mod_cast not_le.1 hn
  have h3 : (1 : ℚ) / 2 ^ E < (A.card : ℚ) / (k : ℚ) ^ r := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]; exact h2
  have h4 : ((1 : ℚ) / 2 ^ E) ^ (b ^ r) < ((A.card : ℚ) / (k : ℚ) ^ r) ^ (b ^ r) :=
    pow_lt_pow_left₀ h3 (by positivity) (pow_pos hb r).ne'
  have h5 : (k : ℚ) * ((1 : ℚ) / 2 ^ E) ^ (b ^ r) = r * b ^ 2 := by
    have : (k : ℚ) = r * b ^ 2 * 2 ^ (E * b ^ r) := by exact_mod_cast e
    rw [div_pow, one_pow, ← pow_mul, this]; field_simp
  have h6 := mul_lt_mul_of_pos_left h4 hk'
  linarith

/-- The rows of colour `s` whose pieces lie in the bins `v`. -/
def hits (hk : 0 < k) {q : ℕ} (x : ρ × Fin r ↪ π) (σ : π ≃ Fin j) (χ : ρ → Fin q) (s : Fin q)
    (v : Fin r → Fin k) : Finset ρ :=
  {t | χ t = s ∧ (fun i => bin hk (σ (x (t, i)))) = v}

/-- a full box of bin tuples with at least `h` rows of colour `s` each -/
def Rich (hk : 0 < k) {q : ℕ} (x : ρ × Fin r ↪ π) (σ : π ≃ Fin j) (χ : ρ → Fin q) (s : Fin q)
    (b h : ℕ) : Prop :=
  ∃ g : Fin r → Fin b → Fin k, (∀ i, Function.Injective (g i)) ∧
    ∀ c : Fin r → Fin b, h ≤ (hits hk x σ χ s fun i => g i (c i)).card

open Classical in
/-- **Counting part of Lemma 13.** -/
theorem rich {b W D n q l h : ℕ} (hb : 0 < b) (hq : 0 < q) (hk : 0 < bins r b W D)
    (hkj : bins r b W D ≤ j) (hkn : bins r b W D ^ r ≤ n) (hj : Fintype.card π = j)
    (hρ : Fintype.card ρ ≤ n) (hW : n ≤ W * l) (hl : 2 * (r * l) ≤ j)
    (hh : q * (h * bins r b W D ^ r + l) ≤ Fintype.card ρ) (x : ρ × Fin r ↪ π) :
    ({σ : π ≃ Fin j | ∃ χ : ρ → Fin q, ∀ s, ¬ Rich hk x σ χ s b h} : Finset _).card * 2 ^ (D * n) ≤
      j.factorial := by
  generalize hkk : bins r b W D = k at *
  let bv : (π ≃ Fin j) → ρ → Fin r → Fin k := fun σ t i => bin hk (σ (x (t, i)))
  let AA : Finset (Finset (Fin r → Fin k)) :=
    {A | ∀ g ∈ grids r b A, ∃ i, ¬ Function.Injective (g i)}
  let LL : Finset (Finset ρ) := Finset.powersetCard l univ
  let ev : Finset ρ × Finset (Fin r → Fin k) → Finset (π ≃ Fin j) := fun p => {σ | ∀ t ∈ p.1, bv σ t ∈ p.2}
  -- a poor order puts many rows into a set of bin tuples without a full box
  have h1 : ({σ : π ≃ Fin j | ∃ χ : ρ → Fin q, ∀ s, ¬ Rich hk x σ χ s b h} : Finset _) ⊆
      (LL ×ˢ AA).biUnion ev := by
    intro σ hσ
    obtain ⟨χ, hχ⟩ := (mem_filter.1 hσ).2
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (s := (univ : Finset ρ))
      (t := (univ : Finset (Fin q))) (f := χ) (n := h * k ^ r + l) (fun _ _ => mem_univ _)
      univ_nonempty (by simpa using hh)
    let A : Finset (Fin r → Fin k) := {v | h ≤ (hits hk x σ χ s v).card}
    have hA : A ∈ AA := by
      refine mem_filter.2 ⟨mem_univ _, fun g hg => ?_⟩
      by_contra hn
      push Not at hn
      refine hχ s ⟨g, hn, fun c => ?_⟩
      have := (mem_filter.1 hg).2 c
      exact (mem_filter.1 this).2
    -- the rows outside `A` are few
    have h2 : ({t | χ t = s ∧ bv σ t ∉ A} : Finset ρ).card ≤ h * k ^ r := by
      rw [Finset.card_eq_sum_card_fiberwise (f := bv σ) (t := Aᶜ) (fun t ht => by simpa using (mem_filter.1 ht).2.2)]
      calc _ ≤ ∑ v ∈ Aᶜ, h := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv : (hits hk x σ χ s v).card < h := by
              have := Finset.mem_compl.1 hv
              simpa [A] using this
            refine le_trans (Finset.card_le_card fun t ht => ?_) hv.le
            simp only [mem_filter, mem_univ, true_and] at ht
            exact mem_filter.2 ⟨mem_univ _, ht.1.1, ht.2⟩
        _ = Aᶜ.card * h := by simp
        _ ≤ k ^ r * h := Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
        _ = _ := mul_comm _ _
    have h3 : l ≤ ({t | χ t = s ∧ bv σ t ∈ A} : Finset ρ).card := by
      have := Finset.card_filter_add_card_filter_not (s := ({t | χ t = s} : Finset ρ)) (fun t => bv σ t ∈ A)
      rw [Finset.filter_filter, Finset.filter_filter] at this
      omega
    obtain ⟨L, hL1, hL2⟩ := Finset.exists_subset_card_eq h3
    refine Finset.mem_biUnion.2 ⟨(L, A), Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨subset_univ _, hL2⟩, hA⟩, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, fun t ht => (mem_filter.1 (hL1 ht)).2.2⟩
  -- each of these events is rare
  have h4 : ∀ p ∈ LL ×ˢ AA, (ev p).card * 2 ^ ((D + 2) * n) ≤ j.factorial := by
    rintro ⟨L, A⟩ hp
    obtain ⟨hL, hA⟩ := Finset.mem_product.1 hp
    have hL := (Finset.mem_powersetCard.1 hL).2
    have hA := (mem_filter.1 hA).2
    have hA := small hk hb (E := 2 * r + (D + 2) * W) hkk.symm A hA
    have hc : Fintype.card L = l := by simpa using hL
    let y : L × Fin r ↪ π := ⟨fun p => x (p.1.1, p.2), fun p p' h => by
      have := x.injective h
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.1) this.2⟩
    have h5 := all_in hk hkj hj y (by rw [hc]; exact hl) A
    rw [hc] at h5
    have h6 : (ev (L, A)).card = ({σ : π ≃ Fin j | ∀ i : L, (fun s => bin hk (σ (y (i, s)))) ∈ A} : Finset _).card := by
      congr 1; ext σ
      simp only [ev, bv, mem_filter, mem_univ, true_and]
      exact ⟨fun h i => h i.1 i.2, fun h t ht => h ⟨t, ht⟩⟩
    rw [← h6] at h5
    have hpos : 0 < k ^ (r * l) := pow_pos hk _
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have h7 : 2 ^ ((D + 2) * n) ≤ (2 ^ ((D + 2) * W)) ^ l := by
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc (D + 2) * n ≤ (D + 2) * (W * l) := Nat.mul_le_mul_left _ hW
        _ = _ := by ring
    calc (ev (L, A)).card * 2 ^ ((D + 2) * n) * k ^ (r * l)
        = (ev (L, A)).card * k ^ (r * l) * 2 ^ ((D + 2) * n) := by ring
      _ ≤ j.factorial * (4 ^ r * A.card) ^ l * (2 ^ ((D + 2) * W)) ^ l := Nat.mul_le_mul h5 h7
      _ = j.factorial * (A.card * 2 ^ (2 * r + (D + 2) * W)) ^ l := by
          rw [mul_assoc, ← mul_pow, pow_add, pow_mul 2 2 r]; norm_num
          exact Or.inl (by ring)
      _ ≤ j.factorial * (k ^ r) ^ l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
      _ = j.factorial * k ^ (r * l) := by rw [pow_mul]
  have h5 : (LL ×ˢ AA).card ≤ 2 ^ (2 * n) := by
    rw [Finset.card_product, two_mul, pow_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc LL.card ≤ (univ : Finset (Finset ρ)).card := Finset.card_le_univ _
        _ = 2 ^ Fintype.card ρ := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hρ
    · calc AA.card ≤ (univ : Finset (Finset (Fin r → Fin k))).card := Finset.card_le_univ _
        _ = 2 ^ (k ^ r) := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hkn
  have hpos : 0 < 2 ^ (2 * n) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc _ ≤ (∑ p ∈ LL ×ˢ AA, (ev p).card) * 2 ^ (D * n) * 2 ^ (2 * n) := by
        gcongr; exact (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ = ∑ p ∈ LL ×ˢ AA, (ev p).card * 2 ^ ((D + 2) * n) := by
        rw [mul_assoc, ← pow_add, Finset.sum_mul]; congr 1; ext; ring_nf
    _ ≤ ∑ p ∈ LL ×ˢ AA, j.factorial := Finset.sum_le_sum h4
    _ = (LL ×ˢ AA).card * j.factorial := by simp
    _ ≤ 2 ^ (2 * n) * j.factorial := Nat.mul_le_mul_right _ h5
    _ = _ := mul_comm _ _

/-! ### Taking the columns apart -/

/-- From `r` sets of `r * a` numbers one can take `a` numbers each, so that the chosen sets lie one
after another in some order `τ` of the columns. -/
theorem apart (a : ℕ) : ∀ (r : ℕ) (S : Fin r → Finset ℕ), (∀ i, r * a ≤ (S i).card) →
    ∃ (τ : Equiv.Perm (Fin r)) (U : Fin r → Finset ℕ), (∀ i, U i ⊆ S i ∧ (U i).card = a) ∧
      ∀ i i', i < i' → ∀ u ∈ U (τ i), ∀ u' ∈ U (τ i'), u < u'
  | 0, _, _ => ⟨1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | r + 1, S, h => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨1, fun _ => ∅, fun i => by simp, fun _ _ _ u hu => by simp at hu⟩
    -- the column that has `a` numbers below `m` first
    have hex : ∃ m, ∃ i, a ≤ ((S i).filter (· < m)).card := by
      refine ⟨(S 0).sup id + 1, 0, ?_⟩
      have h1 : (S 0).filter (· < (S 0).sup id + 1) = S 0 :=
        Finset.filter_true_of_mem fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
      rw [h1]
      have := h 0
      have h2 : (r + 1) * a = r * a + a := Nat.succ_mul _ _
      omega
    classical
    let m := Nat.find hex
    obtain ⟨i0, h0⟩ : ∃ i, a ≤ ((S i).filter (· < m)).card := Nat.find_spec hex
    have hm : ∀ i, ((S i).filter (· < m)).card ≤ a := by
      intro i
      by_contra hc
      have hc := not_le.1 hc
      rcases Nat.eq_zero_or_pos m with h1 | h1
      · rw [h1] at hc; simp at hc
      · refine Nat.find_min hex (Nat.sub_lt h1 one_pos) ⟨i, ?_⟩
        have h2 : (S i).filter (· < m) ⊆ insert (m - 1) ((S i).filter (· < m - 1)) := by
          intro x hx
          have := Finset.mem_filter.1 hx
          rcases Nat.lt_or_ge x (m - 1) with h3 | h3
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨this.1, h3⟩)
          · rw [show x = m - 1 by omega]; exact Finset.mem_insert_self _ _
        have h3 := (Finset.card_le_card h2).trans (Finset.card_insert_le _ _)
        change a ≤ ((S i).filter (· < m - 1)).card
        omega
    -- the other columns above `m`
    obtain ⟨τ, U, hU, hτ⟩ := apart a r (fun i => (S (i0.succAbove i)).filter (¬ · < m)) (by
      intro i
      have h1 := Finset.card_filter_add_card_filter_not (s := S (i0.succAbove i)) (· < m)
      have h2 := h (i0.succAbove i)
      have h3 := hm (i0.succAbove i)
      have h4 : (r + 1) * a = r * a + a := Nat.succ_mul _ _
      omega)
    obtain ⟨V, hV1, hV2⟩ := Finset.exists_subset_card_eq h0
    let U' : Fin (r + 1) → Finset ℕ := i0.insertNth V U
    let g : Fin (r + 1) → Fin (r + 1) := Fin.cons i0 fun i => i0.succAbove (τ i)
    have hg : Function.Injective g := by
      refine Fin.cons_injective_iff.2 ⟨?_, fun x y hxy => τ.injective (Fin.succAbove_right_injective hxy)⟩
      rintro ⟨x, hx⟩; exact Fin.succAbove_ne _ _ hx
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg), U', ?_, ?_⟩
    · intro i
      refine Fin.succAboveCases i0 ?_ (fun i => ?_) i
      · simp only [U', Fin.insertNth_apply_same]
        exact ⟨hV1.trans (Finset.filter_subset _ _), hV2⟩
      · simp only [U', Fin.insertNth_apply_succAbove]
        exact ⟨(hU i).1.trans (Finset.filter_subset _ _), (hU i).2⟩
    · intro i i' hii u hu u' hu'
      simp only [Equiv.ofBijective_apply] at hu hu'
      induction i' using Fin.cases with
      | zero => exact absurd hii (Nat.not_lt_zero _)
      | succ i' =>
        simp only [g, U', Fin.cons_succ, Fin.insertNth_apply_succAbove] at hu'
        have h1 := (Finset.mem_filter.1 ((hU _).1 hu')).2
        induction i using Fin.cases with
        | zero =>
          simp only [g, U', Fin.cons_zero, Fin.insertNth_apply_same] at hu
          have := (Finset.mem_filter.1 (hV1 hu)).2
          omega
        | succ i =>
          simp only [g, U', Fin.cons_succ, Fin.insertNth_apply_succAbove] at hu
          exact hτ i i' (Fin.succ_lt_succ_iff.1 hii) u hu u' hu'

omit [Fintype π] [DecidableEq π] [DecidableEq ρ] in
/-- **From a full box to many batches.** `w` lists `a` rows of colour `s`. Their pieces of column `i` stand
in the order `pos i`, and the columns stand one after another. -/
theorem batches (hk : 0 < k) {q a h : ℕ} {x : ρ × Fin r ↪ π} {σ : π ≃ Fin j} {χ : ρ → Fin q} {s : Fin q}
    (hR : Rich hk x σ χ s (r * a) h) (pos : Fin r → Equiv.Perm (Fin a)) :
    ∃ τ : Equiv.Perm (Fin r), ∃ B : Finset (Fin a → ρ), h ^ a ≤ B.card ∧ ∀ w ∈ B, (∀ c, χ (w c) = s) ∧
      (∀ i i', i < i' → ∀ c c', σ (x (w c, τ i)) < σ (x (w c', τ i'))) ∧
      ∀ i c c', pos i c < pos i c' → σ (x (w c, i)) < σ (x (w c', i)) := by
  classical
  obtain ⟨g, hg, hb⟩ := hR
  let S : Fin r → Finset ℕ := fun i => univ.image fun c => (g i c : ℕ)
  obtain ⟨τ, U, hU, hτ⟩ := apart a r S fun i => by
    rw [Finset.card_image_of_injective _ fun c c' h => hg i (Fin.ext h)]; simp
  let e : ∀ i, Fin a ↪o ℕ := fun i => (U i).orderEmbOfFin (hU i).2
  have he : ∀ i c, e i c ∈ U i := fun i c => Finset.orderEmbOfFin_mem _ _ _
  have h1 : ∀ c : Fin a, ∃ v : Fin r → Fin k, (∀ i, (v i : ℕ) = e i (pos i c)) ∧ h ≤ (hits hk x σ χ s v).card := by
    intro c
    have : ∀ i, ∃ d, (g i d : ℕ) = e i (pos i c) := fun i => by
      simpa [S] using (hU i).1 (he i (pos i c))
    choose d hd using this
    exact ⟨fun i => g i (d i), hd, hb d⟩
  choose v hv1 hv2 using h1
  refine ⟨τ, Fintype.piFinset fun c => hits hk x σ χ s (v c), ?_, fun w hw => ?_⟩
  · rw [Fintype.card_piFinset]
    calc h ^ a = ∏ _c : Fin a, h := by simp
      _ ≤ _ := Finset.prod_le_prod fun c _ => hv2 c
  · have h2 : ∀ c, χ (w c) = s ∧ ∀ i, bin hk (σ (x (w c, i))) = v c i := fun c => by
      have := (mem_filter.1 (Fintype.mem_piFinset.1 hw c)).2
      exact ⟨this.1, fun i => congrFun this.2 i⟩
    refine ⟨fun c => (h2 c).1, fun i i' hi c c' => bin_lt hk ?_, fun i c c' hc => bin_lt hk ?_⟩
    · rw [(h2 c).2, (h2 c').2, Fin.lt_def, hv1, hv1]
      exact hτ i i' hi _ (he _ _) _ (he _ _)
    · rw [(h2 c).2, (h2 c').2, Fin.lt_def, hv1, hv1]
      exact (e i).lt_iff_lt.2 hc

end Pancake.Orders
