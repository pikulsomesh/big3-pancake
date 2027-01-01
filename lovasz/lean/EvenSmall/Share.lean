import EvenSmall.Cover

/-! What the parts give to the blocks, in the count for the tree on the double cover (`2n ≥ 10`). Every
vertex over a pair has a credit of one. -/

namespace EvenSmall

universe u

open Finset HardCase Explode EvenAll ExplodeSharp
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

section
variable (E : Dbl σ w τ π κ kT) (S : SysB σ w n u)
include E S

/-- The degree of a vertex of the cover. -/
lemma deg_eq (x : V') : (univ.filter fun t => x ∈ τ t).card + u * (if w (π x) = 2 then 1 else 0) =
    u * n := by
  have h1 := E.deg S.card3 S.w12 x
  have h2 := S.deg (π x)
  rcases S.w12 (π x) with h | h
  · rw [h] at h1 h2 ⊢
    simp only [Nat.sub_self, mul_zero, mul_one, one_mul, add_zero] at h1 h2
    simp only [OfNat.one_ne_ofNat, ite_false, mul_zero, add_zero]; omega
  · rw [h] at h1 h2 ⊢
    have : u * (n * 2) = 2 * (u * n) := by ring
    simp only [Nat.reduceSub, mul_one] at h1 h2
    simp only [ite_true, mul_one]; omega

lemma im_kT (t : T) : σ (kT t) = σ t := by
  rw [E.im, E.tk, E.im, image_image]
  exact image_congr fun x _ => E.pk x

/-- The triples at `y` that have a vertex over `W`. -/
lemma cod_fib (y : V') {W : V} (hW : π y ≠ W) :
    (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t).card ≤ u * w W := by
  have h0 := S.cod _ _ hW
  have hm : ∀ {z t}, z ∈ τ t → π z ∈ σ t := fun {z t} h => by rw [E.im]; exact mem_image_of_mem _ h
  rcases S.w12 (π y) with h | h
  · rw [h, one_mul] at h0
    refine (card_le_card fun t ht => ?_).trans h0
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, hm h1, h2⟩
  · rw [h] at h0
    have h1 : (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t).card ≤
        (univ.filter fun t => κ y ∈ τ t ∧ W ∈ σ t).card := by
      refine card_le_card_of_injOn kT (fun t ht => ?_) E.inj.injOn
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
      · rw [E.tk]; exact mem_image_of_mem _ h1
      · rwa [im_kT E S]
    have h2 : Disjoint (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t)
        (univ.filter fun t => κ y ∈ τ t ∧ W ∈ σ t) := by
      refine disjoint_left.2 fun t h1 h2 => (E.two y y h rfl).1 ?_
      exact (E.injOn S.card3 t (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.1 (E.pk y).symm).symm
    have h3 : (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t) ∪ (univ.filter fun t => κ y ∈ τ t ∧ W ∈ σ t) ⊆
        univ.filter fun t => π y ∈ σ t ∧ W ∈ σ t := by
      intro t ht
      rcases mem_union.1 ht with ht | ht <;> obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      · exact mem_filter.2 ⟨mem_univ _, hm h1, h2⟩
      · exact mem_filter.2 ⟨mem_univ _, E.pk y ▸ hm h1, h2⟩
    have h4 := (card_le_card h3).trans h0
    rw [card_union_of_disjoint h2] at h4
    have : u * (2 * w W) = 2 * (u * w W) := by ring
    omega

/-- The common triples of two vertices of the cover. -/
lemma cod_two {x y : V'} (h : x ≠ y) : (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
    u * (1 + if w (π x) = 2 ∧ w (π y) = 2 then 1 else 0) := by
  have hm : ∀ {z t}, z ∈ τ t → π z ∈ σ t := fun {z t} h => by rw [E.im]; exact mem_image_of_mem _ h
  by_cases hxy : π x = π y
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun t _ ⟨h1, h2⟩ => h (E.injOn S.card3 t h1 h2 hxy)
  · have h1 := (card_le_card (s := univ.filter fun t => x ∈ τ t ∧ y ∈ τ t) fun t ht => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h1, hm h2⟩).trans (cod_fib E S x hxy)
    have h2 := (card_le_card (s := univ.filter fun t => x ∈ τ t ∧ y ∈ τ t) fun t ht => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h2, hm h1⟩).trans (cod_fib E S y (Ne.symm hxy))
    rcases S.w12 (π x) with h3 | h3 <;> rcases S.w12 (π y) with h4 | h4 <;> rw [h3] at h2 <;>
      rw [h4] at h1 <;> simp only [h3, h4] <;> norm_num <;> omega

/-- The number of vertices of the cover. -/
lemma card_ge : (univ.filter fun x : V' => w (π x) = 2).card = 2 * n := by
  rw [card_filter_fib E S.w12 (fun W => w W = 2), sum_congr rfl fun W hW => (mem_filter.1 hW).2,
    sum_const, smul_eq_mul, mul_comm, show (univ.filter fun W => w W = 2).card = n from
      le_antisymm S.two S.two']

variable (N : Normal τ)

/-- the number of vertices over pairs in a part -/
noncomputable def ap (π : V' → V) (w : V → ℕ) (Y : N.P) : ℕ := av π w (univ.filter fun x => N.π x = Y)

omit E S in
lemma ap_le (Y : N.P) : ap N π w Y ≤ sz N Y := card_le_card (filter_subset _ _)

/-- Σ over the parts of a set. -/
lemma sum_ct (Y : N.P) : ∑ t, ct N Y t + u * ap N π w Y = u * (n * sz N Y) := by
  rw [← sum_deg N Y, ap, av, card_filter, mul_sum, ← sum_add_distrib, sum_congr rfl fun x _ =>
    deg_eq E S x, sum_const, smul_eq_mul, sz]
  ring

lemma two_q (Y : N.P) : 2 * cQ N Y + u * (sz N Y + ap N π w Y) ≤
    u * (sz N Y * sz N Y + ap N π w Y * ap N π w Y) := by
  refine (Nat.add_le_add_right (two_q_le (E.card3 S.card3) N Y) _).trans ?_
  have hz : sz N Y = (univ.filter fun x => N.π x = Y).card := rfl
  have ha : ap N π w Y = ∑ x ∈ univ.filter (fun x => N.π x = Y), if w (π x) = 2 then 1 else 0 := by
    rw [ap, av, card_filter]
  generalize (univ.filter fun x => N.π x = Y) = F at *
  generalize sz N Y = z at *
  generalize ap N π w Y = a at *
  have h1 : ∀ x ∈ F, ∑ y ∈ F.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card +
      u * (1 + if w (π x) = 2 then 1 else 0) ≤ u * (z + (if w (π x) = 2 then 1 else 0) * a) := by
    intro x hx
    have h2 : ∑ y ∈ F.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
        ∑ y ∈ F.erase x, u * (1 + (if w (π x) = 2 then 1 else 0) * if w (π y) = 2 then 1 else 0) := by
      refine sum_le_sum fun y hy => (cod_two E S (ne_of_mem_erase hy).symm).trans (le_of_eq ?_)
      by_cases h3 : w (π x) = 2 <;> by_cases h4 : w (π y) = 2 <;> simp [h3, h4]
    refine (Nat.add_le_add_right h2 _).trans (le_of_eq ?_)
    have hc : (∑ y ∈ F.erase x, 1) + 1 = F.card := by
      rw [← card_eq_sum_ones]; exact card_erase_add_one hx
    rw [← mul_sum, ← mul_add, sum_add_distrib, ← mul_sum, ha, ← add_sum_erase F _ hx, hz, ← hc]
    generalize ∑ y ∈ F.erase x, 1 = s1
    generalize (∑ y ∈ F.erase x, if w (π y) = 2 then 1 else 0) = s2
    split_ifs <;> ring
  have h3 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← ha, ← sum_mul, ← ha,
    sum_const, sum_const, ← hz, smul_eq_mul, smul_eq_mul, mul_one] at h3
  exact h3

/-- `(n-1)(k-2) + a + l - q` -/
noncomputable def gD (π : V' → V) (w : V → ℕ) (n u : ℕ) (Y : N.P) : ℚ :=
  (n - 1) * ((sz N Y : ℚ) - 2) + ap N π w Y + cL N Y / u - cQ N Y / u

/-- The share of the triples outside blocks for a single vertex. -/
def r1 (n : ℕ) : ℚ := if n = 5 then 3 / 4 else 4 / 5
/-- The share of the block triples for three vertices without pairs. -/
def r3 (n : ℕ) : ℚ := if n = 5 then 1 / 9 else 1 / 6
/-- The share of the block triples for four vertices without pairs. -/
def r4 (n : ℕ) : ℚ := if n = 5 then 1 / 4 else 1 / 3

/-- What a part gives to a block. -/
structure ShD (π : V' → V) (w : V → ℕ) (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → (ap N π w Y : ℚ) + r1 n * (n * sz N Y - ap N π w Y - cT N B Y / u) ≤ x
  light : sz N Y = 2 → ap N π w Y = 0 → (n : ℚ) - 2 ≤ x
  two : sz N Y = 2 → 1 ≤ ap N π w Y → (n : ℚ) - 1 ≤ x
  three0 : sz N Y = 3 → ap N π w Y = 0 → (n : ℚ) - 1 + r3 n * (cT N B Y / u : ℚ) ≤ x
  three : sz N Y = 3 → 1 ≤ ap N π w Y → (n : ℚ) - 1 + (cT N B Y / u : ℚ) / 5 ≤ x
  three5 : n = 5 → sz N Y = 3 → 2 ≤ ap N π w Y → (n : ℚ) - 1 + 2 * (cT N B Y / u : ℚ) / 5 ≤ x
  four0 : sz N Y = 4 → ap N π w Y = 0 → (n : ℚ) - 1 + r4 n * (cT N B Y / u : ℚ) ≤ x
  four : 4 ≤ sz N Y → sz N Y = 4 → 1 ≤ ap N π w Y → (n : ℚ) - 1 + 2 * (cT N B Y / u : ℚ) / 5 ≤ x
  five : 5 ≤ sz N Y → (n : ℚ) - 1 + 2 * (cT N B Y / u : ℚ) / 5 ≤ x

/-- The numbers of a part, in units. -/
lemma part_D (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) = n * sz N Y - ap N π w Y ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * sz N Y - ap N π w Y ∧
    (2 * (cQ N Y / u) : ℚ) + (sz N Y + ap N π w Y) ≤ sz N Y * sz N Y + ap N π w Y * ap N π w Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have h2 := split_deg (E.card3 S.card3) N Y
  have h1 := sum_ct E S N Y
  have e2 : ((∑ t, ct N Y t : ℕ) / u : ℚ) = n * sz N Y - ap N π w Y := by
    rw [div_eq_iff hu.ne']
    have : ((∑ t, ct N Y t : ℕ) + u * ap N π w Y : ℚ) = u * (n * sz N Y) := by exact_mod_cast h1
    linarith
  refine ⟨?_, e2, ?_⟩
  · rw [← e2, h2]
    simp only [tt]
    push_cast
    ring
  · have h3 : (2 * cQ N Y + u * (sz N Y + ap N π w Y) : ℚ) ≤
        u * (sz N Y * sz N Y + ap N π w Y * ap N π w Y) := by exact_mod_cast two_q E S N Y
    have h4 := div_le_div_of_nonneg_right h3 hu.le
    rw [add_div, mul_div_cancel_left₀ _ hu.ne', mul_div_cancel_left₀ _ hu.ne'] at h4
    linarith [mul_div_assoc (2 : ℚ) (cQ N Y) u]

lemma cT_le (B : Finset N.P) (Y : N.P) : (cT N B Y / u : ℚ) ≤ n * sz N Y - ap N π w Y := by
  rw [← (part_D E S N Y).2.1]
  have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
    exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
  exact div_le_div_of_nonneg_right h6 (by positivity)

omit S in
/-- Every part pays the blocks that contain it. -/
lemma exists_shareD (S : SysD σ w n u) (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gD N π w n u Y + (n - 1) * ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B, ShD N π w n u B Y (x B) := by
  obtain ⟨h1, h2, h3⟩ := part_D E S.toSysB N Y
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast S.hn
  have hn' : n = 5 ∨ (6 : ℚ) ≤ n ∧ n ≠ 5 := by
    have := S.hn
    rcases (by omega : n = 5 ∨ 6 ≤ n) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by exact_mod_cast h, by omega⟩
  have hTB : ∀ B, (0 : ℚ) ≤ cT N B Y / u := fun B => by positivity
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hT0 : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hsz := sz_pos N Y
  have hap := ap_le (π := π) (w := w) N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  rw [gD]
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  have hk : 𝓢.card = 0 ∧ (tt N Y / u : ℚ) = 0 ∨ (1 : ℚ) ≤ 𝓢.card := by
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · left; rw [hT, h6]; simp
    · right; exact_mod_cast card_pos.2 h6
  -- a share of the block triples
  have share : ∀ ρ : ℚ, ρ * (tt N Y / u) ≤ (n - 1) * ((sz N Y : ℚ) - 2) + ap N π w Y + cL N Y / u -
      cQ N Y / u → ∑ B ∈ 𝓢, ((n : ℚ) - 1 + ρ * (cT N B Y / u)) ≤ (n - 1) * ((sz N Y : ℚ) - 2) +
      ap N π w Y + cL N Y / u - cQ N Y / u + (n - 1) * 𝓢.card := by
    intro ρ h
    rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
    linarith
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ 5 ≤ sz N Y) with
    h | h | h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => ap N π w Y + r1 n * (n * sz N Y - ap N π w Y - cT N B Y / u), ?_,
      fun B => ⟨fun _ => le_rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega⟩⟩
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hT, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, mul_one] at h1 ⊢
    rw [h] at hap
    rcases hn' with h5 | ⟨hn, h5⟩
    · have e : (n : ℚ) = 5 := by exact_mod_cast h5
      rw [r1, ite_eq_left h5]
      rw [e] at h1 ⊢
      rcases hk with ⟨h5, h6⟩ | h5
      · rw [h5, h6]; rw [h6] at h1; push_cast
        rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢ <;>
          push_cast at h1 ⊢ <;> linarith
      · rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢ <;>
          push_cast at h1 ⊢ <;> linarith
    · rw [r1, ite_eq_right h5]
      rcases hk with ⟨h5, h6⟩ | h5
      · rw [h5, h6]; rw [h6] at h1; push_cast
        rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢ <;>
          push_cast at h1 ⊢ <;> linarith
      · rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢ <;>
          push_cast at h1 ⊢ <;> nlinarith
  · have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [h] at hap
    by_cases h7 : ap N π w Y = 0
    · refine ⟨fun B => n - 2, ?_, fun B => ⟨by omega, fun _ _ => le_rfl, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩⟩
      simp only [h, h7, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
      rw [sum_const, nsmul_eq_mul]
      rcases hk with ⟨h5, h6⟩ | h5
      · rw [h5]; rw [h6] at h1; push_cast; linarith
      · linarith
    · refine ⟨fun B => n - 1 + 0 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega, fun _ _ =>
        by linarith, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
      rcases (by omega : ap N π w Y = 1 ∨ ap N π w Y = 2) with h8 | h8 <;> rw [h, h8] at h3 ⊢ <;>
        push_cast at h3 ⊢ <;> linarith
  · rw [h] at hap
    by_cases h7 : ap N π w Y = 0
    · refine ⟨fun B => n - 1 + r3 n * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega,
        by omega, fun _ _ => le_rfl, by omega, by omega, by omega, by omega, by omega⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢
      rcases hn' with h5 | ⟨hn, h5⟩
      · have e : (n : ℚ) = 5 := by exact_mod_cast h5
        rw [r3, ite_eq_left h5]; rw [e] at h1 ⊢; linarith
      · rw [r3, ite_eq_right h5]; linarith
    by_cases h9 : n = 5 ∧ 2 ≤ ap N π w Y
    · refine ⟨fun B => n - 1 + 2 / 5 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega,
        by omega, by omega, fun _ _ => by have := hTB B; linarith, fun _ _ _ => by linarith, by omega,
        by omega, by omega⟩⟩
      have e : (n : ℚ) = 5 := by exact_mod_cast h9.1
      rcases (by omega : ap N π w Y = 2 ∨ ap N π w Y = 3) with h8 | h8 <;>
        rw [h, h8] at h1 h3 ⊢ <;> rw [e] at h1 ⊢ <;> push_cast at h1 h3 ⊢ <;> linarith
    · refine ⟨fun B => n - 1 + 1 / 5 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega,
        by omega, by omega, fun _ _ => by linarith, by omega, by omega, by omega, by omega⟩⟩
      rcases (by omega : ap N π w Y = 1 ∨ ap N π w Y = 2 ∨ ap N π w Y = 3) with h8 | h8 | h8 <;>
        rw [h, h8] at h1 h3 ⊢ <;> push_cast at h1 h3 ⊢ <;> linarith
  · rw [h] at hap
    by_cases h7 : ap N π w Y = 0
    · refine ⟨fun B => n - 1 + r4 n * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega,
        by omega, by omega, by omega, by omega, fun _ _ => le_rfl, by omega, by omega⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢
      rcases hn' with h5 | ⟨hn, h5⟩
      · have e : (n : ℚ) = 5 := by exact_mod_cast h5
        rw [r4, ite_eq_left h5]; rw [e] at h1 ⊢; linarith
      · rw [r4, ite_eq_right h5]; linarith
    · refine ⟨fun B => n - 1 + 2 / 5 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, fun _ _ _ => by linarith, by omega⟩⟩
      rcases (by omega : ap N π w Y = 1 ∨ ap N π w Y = 2 ∨ ap N π w Y = 3 ∨ ap N π w Y = 4) with
        h8 | h8 | h8 | h8 <;>
        rw [h, h8] at h1 h3 ⊢ <;> push_cast at h1 h3 ⊢ <;> linarith
  · refine ⟨fun B => n - 1 + 2 / 5 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by linarith⟩⟩
    have h7 : (0 : ℚ) ≤ ap N π w Y := by positivity
    rcases (by omega : sz N Y = 5 ∨ 6 ≤ sz N Y) with h | h
    · have h8 : (ap N π w Y : ℚ) ≤ 5 := by exact_mod_cast h ▸ hap
      rw [h] at h1 h3 ⊢; push_cast at h1 h3 ⊢
      nlinarith
    · have h6 : (6 : ℚ) ≤ sz N Y := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 hn)]

end

end EvenSmall
