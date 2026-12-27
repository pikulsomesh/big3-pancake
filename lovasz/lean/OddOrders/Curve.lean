import OddOrders.Short
import OddOrders.Free
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A shortest cycle with a wide turn gives a curve for the 2-factor (`ODD_ORDERS.md`). -/

namespace OddOrders

open HardCase PathTheorem

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}

/-- A cycle without short chords, as a function on `ZMod L`. -/
structure Ring (a b c : G) (D : Subgroup G) (T : ℕ) (y : ZMod L → G) : Prop where
  adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1)
  pinj : ∀ k l, (y k : G ⧸ D) = y l → k = l
  hinj : ∀ k l, hx a b (y k) = hx a b (y l) → k = l
  pu0 : ∀ k l, ((y k * b * a : G) : G ⧸ D) ≠ y l
  uu0 : ∀ k l, ((y k * b * a : G) : G ⧸ D) = (y l * b * a : G) → k = l
  pp1 : ∀ k l, k ≠ l → ∀ q : G, (∀ n, hx a b q ≠ hx a b (y n)) → (q : G ⧸ D) = y k →
    ((q * a : G) : G ⧸ D) ≠ y l
  pu1 : ∀ k l, ∀ q : G, (∀ n, hx a b q ≠ hx a b (y n)) → (q : G ⧸ D) = y k →
    ((q * a : G) : G ⧸ D) ≠ (y l * b * a : G)
  uu1 : ∀ k l, k ≠ l → ∀ q : G, (∀ n, hx a b q ≠ hx a b (y n)) →
    (q : G ⧸ D) = (y k * b * a : G) → ((q * a : G) : G ⧸ D) ≠ (y l * b * a : G)
  pp2 : ∀ k l, k ≠ l → ∀ q r : G, (∀ n, hx a b q ≠ hx a b (y n)) →
    (∀ n, hx a b r ≠ hx a b (y n)) → hx a b q ≠ hx a b r → (q : G ⧸ D) = y k →
    ((q * a : G) : G ⧸ D) = r → ((r * a : G) : G ⧸ D) ≠ y l
  wide : ∃ k, ¬ Near b c T ((y k * a)⁻¹ * y (k + 1))

lemma ring_of_list {κ : ℕ} {l : List G} (hw : Wide a b c D κ l) (hC : Chordless a b D l)
    (h5 : 5 ≤ l.length) :
    ∃ y : ZMod l.length → G, Ring a b c D (κ * (l.length - 4)) y := by
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
  let f : ℕ → G := fun i => l.getD i 1
  have hf : ∀ (i : ℕ) (h : i < l.length), f i = l[i] := fun i h => by simp [f, h]
  have hl : lst f l.length = l := by
    refine List.ext_getElem (by simp [lst]) fun i h1 h2 => ?_
    simp [lst, f, h2]
  have : NeZero l.length := ⟨by omega⟩
  have hv : ∀ k : ZMod l.length, k.val < l.length := ZMod.val_lt
  have hm : ∀ k : ZMod l.length, f k.val ∈ l := fun k => by
    rw [hf _ (hv k)]; exact List.getElem_mem _
  have hs : ∀ (S : G → G → Prop), Cycle.Chain S (l : Cycle G) ↔
      ∀ k : ZMod l.length, S (f k.val) (f (k + 1).val) := by
    intro S
    have h1 := chain_lst (S := S) (y := f) (L := l.length) (by omega)
    rw [hl] at h1
    have h2 : ∀ k : ZMod l.length, (k + 1).val = if k.val + 1 = l.length then 0 else k.val + 1 := by
      intro k
      have h3 : (1 : ZMod l.length).val = 1 := by
        have := ZMod.val_natCast_of_lt (n := l.length) (a := 1) (by omega)
        simpa using this
      have := hv k
      split_ifs with h
      · rw [ZMod.val_add, h3, h, Nat.mod_self]
      · rw [ZMod.val_add_of_lt (by rw [h3]; omega), h3]
    rw [h1]
    constructor
    · rintro ⟨h3, h4⟩ k
      have := hv k
      rw [h2]
      split_ifs with h
      · rwa [show k.val = l.length - 1 by omega]
      · exact h4 _ (by omega)
    · intro h
      constructor
      · have := h ((l.length - 1 : ℕ) : ZMod l.length)
        rwa [h2, ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega)] at this
      · intro i hi
        have := h (i : ZMod l.length)
        rwa [h2, ZMod.val_natCast_of_lt (by omega), ite_eq_right (by omega)] at this
  have hinj : ∀ {α : Type u} (F : G → α), (l.map F).Nodup → ∀ k k' : ZMod l.length,
      F (f k.val) = F (f k'.val) → k = k' := by
    intro α F h k k' h1
    rw [hf _ (hv k), hf _ (hv k')] at h1
    apply ZMod.val_injective
    have := (List.Nodup.getElem_inj_iff h (i := k.val) (j := k'.val) (hi := by simpa using hv k)
      (hj := by simpa using hv k')).1 (by simpa using h1)
    exact this
  have hne : ∀ k k' : ZMod l.length, k ≠ k' → f k.val ≠ f k'.val := fun k k' h h1 =>
    h (hinj (pt D) hw.1.pts _ _ (by rw [h1]))
  have hmem : ∀ q : G, (∀ k : ZMod l.length, hx a b q ≠ hx a b (f k.val)) →
      hx a b q ∉ l.map (hx a b) := by
    intro q hq h
    obtain ⟨z, hz, h1⟩ := List.mem_map.1 h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    refine hq (i : ZMod l.length) ?_
    rw [ZMod.val_natCast_of_lt hi, hf _ hi, h1]
  refine ⟨fun k => f k.val, (hs _).1 hw.1.chain, hinj (pt D) hw.1.pts, hinj _ hw.1.hex,
    fun k k' => hC.pu0 _ (hm k) _ (hm k'), fun k k' h => ?_,
    fun k k' h q hq => hC.pp1 _ (hm k) _ (hm k') (hne _ _ h) q (hmem q hq),
    fun k k' q hq => hC.pu1 _ (hm k) _ (hm k') q (hmem q hq),
    fun k k' h q hq => hC.uu1 _ (hm k) _ (hm k') (hne _ _ h) q (hmem q hq),
    fun k k' h q r hq hr => hC.pp2 _ (hm k) _ (hm k') (hne _ _ h) q r (hmem q hq) (hmem r hr), ?_⟩
  · by_contra h1
    exact hC.uu0 _ (hm k) _ (hm k') (hne _ _ h1) h
  · by_contra h
    push Not at h
    exact hw.2 ((hs _).2 h)

section
variable (H : Pts a b c D)
include H

/-- The same cycle run through in the other sense. -/
lemma Ring.rev {T : ℕ} {y : ZMod L → G} (R : Ring a b c D T y) :
    Ring a b c D T fun k => y (-k) * a := by
  have hU : ∀ k, ((y k * a * b * a : G) : G ⧸ D) = (y k * b * a : G) := fun k => H.paba _
  have hq : ∀ q, (∀ n, hx a b q ≠ hx a b (y (-n) * a)) → ∀ n, hx a b q ≠ hx a b (y n) := by
    intro q hq n
    have := hq (-n)
    rwa [neg_neg, hx_a H] at this
  have hne : ∀ k l : ZMod L, k ≠ l → -k + 1 ≠ -l + 1 := fun k l h h1 =>
    h (neg_injective (add_right_cancel h1))
  refine ⟨fun k => ?_, fun k l h => ?_, fun k l h => ?_, fun k l => ?_, fun k l h => ?_,
    fun k l h q h1 h2 => ?_, fun k l q h1 h2 => ?_, fun k l h q h1 h2 => ?_,
    fun k l h q r h1 h2 h3 h4 h5 => ?_, ?_⟩
  · beta_reduce; rw [H.aa, R.adj]; congr 2; ring
  · beta_reduce at h; rw [R.adj, R.adj] at h
    exact neg_injective (add_right_cancel (R.pinj _ _ h))
  · beta_reduce at h; rw [hx_a H, hx_a H] at h
    exact neg_injective (R.hinj _ _ h)
  · beta_reduce; rw [hU, R.adj]; exact R.pu0 _ _
  · beta_reduce at h; rw [hU, hU] at h; exact neg_injective (R.uu0 _ _ h)
  · beta_reduce at h2 ⊢; rw [R.adj] at h2 ⊢; exact R.pp1 _ _ (hne _ _ h) q (hq q h1) h2
  · beta_reduce at h2 ⊢; rw [R.adj] at h2; rw [hU]; exact R.pu1 _ _ q (hq q h1) h2
  · beta_reduce at h2 ⊢; rw [hU] at h2 ⊢
    exact R.uu1 _ _ (fun h' => h (neg_injective h')) q (hq q h1) h2
  · beta_reduce at h4 ⊢; rw [R.adj] at h4 ⊢
    exact R.pp2 _ _ (hne _ _ h) q r (hq q h1) (hq r h2) h3 h4 h5
  · obtain ⟨k, hk⟩ := R.wide
    refine ⟨-k - 1, fun h => hk ?_⟩
    have := Near.inv H h
    beta_reduce at this
    rw [show -(-k - 1) = k + 1 by ring, show -(-k - 1 + 1) = k by ring, H.aa] at this
    rwa [mul_inv_rev, inv_inv] at this

variable (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include xa xb xc

omit H xa xc in
lemma chi_b (x : G) : χ (x * b) = - χ x := by simp [xb]
omit H xb xc in
lemma chi_a (x : G) : χ (x * a) = - χ x := by simp [xa]

open Classical in
/-- **Lemma 4.** The curve of a cycle without short chords. -/
theorem curve_of_ring [Finite G] (hG : NoShort a b D) (hL : 0 < L) {T : ℕ} {y : ZMod L → G}
    (R : Ring a b c D T y) (hneq : ∀ k : ZMod L, k - 1 ≠ k) :
    ∃ (g : ZMod L → G) (i : ZMod L → ℕ), Curve a b c D χ L g i (fun k => χ (y k) = 1) ∧
      ∃ k, T ≤ i k + 1 ∧ i k + 1 + T ≤ orderOf (c * b) := by
  have u1 : ∀ x : G, χ x ≠ 1 → χ x = -1 := fun x h => (Int.units_eq_one_or _).resolve_left h
  have m0 := orderOf_pos (c * b)
  let e : ZMod L → G := fun k => y (k - 1) * a
  let g : ZMod L → G := fun k => if χ (e k) = 1 then e k else e k * b
  let o : ZMod L → G := fun k => if χ (y k) = 1 then y k * b else y k
  have ge : ∀ k, g k = e k ∨ g k = e k * b := fun k => by simp only [g]; split_ifs <;> simp
  have oe : ∀ k, o k = y k ∨ o k = y k * b := fun k => by simp only [o]; split_ifs <;> simp
  have pe : ∀ k, (e k : G ⧸ D) = y k := fun k => by simp only [e]; rw [R.adj, sub_add_cancel]
  have pg : ∀ k, (g k : G ⧸ D) = y k := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [H.pb, pe]
  have po : ∀ k, (o k : G ⧸ D) = y k := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [H.pb]
  have hg : ∀ k, hx a b (g k) = hx a b (y (k - 1)) := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [e, hx_a H, hx_b H]
  have ho : ∀ k, hx a b (o k) = hx a b (y k) := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [hx_b H]
  have sg : ∀ k, χ (g k) = 1 := fun k => by
    simp only [g]; split_ifs with h
    · exact h
    · rw [chi_b xb, u1 _ h, neg_neg]
  have so : ∀ k, χ (o k) = -1 := fun k => by
    simp only [o]; split_ifs with h
    · rw [chi_b xb, h]
    · exact u1 _ h
  -- the turn
  have hi : ∀ k, ∃ i, i + 2 ≤ orderOf (c * b) ∧ o k = g k * (c * b) ^ (i + 1) * b := by
    intro k
    obtain ⟨j, hj, h | h⟩ := mem_coset H ((po k).trans (pg k).symm)
    · have := so k
      rw [h, chi_pow xb xc, sg] at this
      exact absurd this (by decide)
    · refine ⟨j, ?_, by rw [h, pow_b H]⟩
      by_contra hj'
      have h1 : o k = g k * b := by
        rw [h, mul_b_last H (g k), show orderOf (c * b) - 1 = j by omega]
      have h2 := ho k
      rw [h1, hx_b H, hg] at h2
      exact hneq k (R.hinj _ _ h2)
  choose i hi1 hi2 using hi
  have hn : ∀ k, nxt a b c g i k = o k * a := fun k => by rw [nxt, ← hi2]
  have hnU : ∀ k, χ (y k) = 1 → nxt a b c g i k = y k * b * a := fun k h => by
    rw [hn]; simp only [o, h, ite_true]
  have es : ∀ k, e (k + 1) = y k * a := fun k => by simp only [e, add_sub_cancel_right]
  -- hexagons off the cycle
  have offP : ∀ k j, 0 < j → j < orderOf (c * b) → j ≠ i k + 1 → ∀ n,
      hx a b (g k * (c * b) ^ j) ≠ hx a b (y n) := by
    intro k j h0 hj hji n h
    have h1 : k = n ∨ k = n + 1 := by
      rcases hx_pts H h with (h1 | h1) | ⟨s, h1⟩
      · left; apply R.pinj; rw [← pg, ← p_pow H (g k) j, h1]
      · left; apply R.pinj; rw [← pg, ← p_pow H (g k) j, h1, H.pb]
      · rw [p_pow H, pg] at h1
        cases s
        · right; exact R.pinj _ _ (h1.trans (R.adj n))
        · exact absurd h1.symm (R.pu0 _ _)
    rcases h1 with rfl | rfl
    · rw [← ho] at h
      rcases same H h.symm ((po k).trans (by rw [p_pow H, pg])) with h2 | h2
      · have := so k
        rw [← h2, chi_pow xb xc, sg] at this
        exact absurd this (by decide)
      · rw [hi2, H.bb] at h2
        exact hji (pow_inj hj (by have := hi1 k; omega) h2)
    · have h3 := hg (n + 1)
      rw [add_sub_cancel_right, ← h] at h3
      rcases same H h3 (p_pow H _ _).symm with h2 | h2
      · have := pow_inj (b := b) (c := c) (u := g (n + 1)) (l := 0) hj m0
          (by rw [pow_zero, mul_one]; exact h2)
        omega
      · have := congrArg χ h2
        rw [chi_pow xb xc, chi_b xb, sg] at this
        exact absurd this (by decide)
  have offU : ∀ k j, χ (y k) = 1 → 0 < j → j < orderOf (c * b) → ∀ n,
      hx a b (nxt a b c g i k * (c * b) ^ j) ≠ hx a b (y n) := by
    intro k j hk h0 hj n h
    have h1 : k = n := by
      rcases hx_pts H h with (h1 | h1) | ⟨s, h1⟩
      · refine absurd ?_ (R.pu0 k n)
        rw [← hnU k hk, ← p_pow H _ j, h1]
      · refine absurd ?_ (R.pu0 k n)
        rw [← hnU k hk, ← p_pow H _ j, h1, H.pb]
      · rw [p_pow H, hnU k hk] at h1
        cases s
        · exact absurd (h1.trans (R.adj n)) (R.pu0 _ _)
        · exact R.uu0 _ _ h1
    subst h1
    have h3 : hx a b (nxt a b c g i k) = hx a b (y k) := by rw [hnU k hk, hx_a H, hx_b H]
    rw [← h] at h3
    rcases same H h3 (p_pow H _ _).symm with h2 | h2
    · have := pow_inj (b := b) (c := c) (u := nxt a b c g i k) (l := 0) hj m0
        (by rw [pow_zero, mul_one]; exact h2)
      omega
    · have := congrArg χ h2
      rw [chi_pow xb xc, chi_b xb] at this
      rcases Int.units_eq_one_or (χ (nxt a b c g i k)) with h4 | h4 <;> rw [h4] at this <;>
        exact absurd this (by decide)
  -- `nb x s` is `q * a` for `q` in the same edge
  have hnb : ∀ x s, ∃ q, nb a b x s = q * a ∧ (q : G ⧸ D) = x ∧ hx a b q = hx a b x := by
    intro x s
    cases s
    · exact ⟨x, rfl, rfl, rfl⟩
    · exact ⟨x * b, rfl, H.pb x, hx_b H x⟩
  have hon : ∀ {p : G ⧸ D}, OnC a b c D g i (fun k => χ (y k) = 1) p →
      (∃ k, p = y k) ∨ ∃ k, p = (y k * b * a : G) := by
    rintro p (⟨k, h⟩ | ⟨k, h1, h⟩)
    · exact Or.inl ⟨k, h.trans (pg k)⟩
    · exact Or.inr ⟨k, by rw [h, hnU k h1]⟩
  have off : ∀ k j, 0 < j → j < orderOf (c * b) → j ≠ i k + 1 → ∀ s,
      ¬ OnC a b c D g i (fun k => χ (y k) = 1) (nb a b (g k * (c * b) ^ j) s : G) := by
    intro k j h0 hj hji s h
    have h1 := offP k j h0 hj hji
    obtain ⟨q, h2, h3, h4⟩ := hnb (g k * (c * b) ^ j) s
    rw [← h4] at h1
    rw [h2] at h
    rw [p_pow H, pg] at h3
    rcases hon h with ⟨l, h⟩ | ⟨l, h⟩
    · by_cases hkl : k = l
      · subst hkl; exact H.ne1 q (h3.trans h.symm)
      · exact R.pp1 k l hkl q h1 h3 h
    · exact R.pu1 k l q h1 h3 h
  refine ⟨g, i, ⟨hL, sg, hi1, fun k hk => ?_, fun k hk => ?_, fun k l h => ?_, fun k l hk => ?_,
    fun k l hk hl h => ?_, off, ?_, ?_⟩, ?_⟩
  · have h1 : χ (y k * a) = 1 := by rw [chi_a xa, u1 _ hk, neg_neg]
    rw [hn]; simp only [g, o, es, h1, hk, ite_true, ite_false]
  · have h1 : χ (y k * a) ≠ 1 := by rw [chi_a xa, hk]; decide
    rw [hnU k hk]; simp only [g, es, h1, ite_false]
    rw [← H.aba, H.aa]
  · rw [pg, pg] at h; exact R.pinj _ _ h
  · rw [hnU k hk, pg]; exact R.pu0 _ _
  · rw [hnU k hk, hnU l hl] at h; exact R.uu0 _ _ h
  · intro k j hk h0 hj s h
    have h1 := offU k j hk h0 hj
    obtain ⟨q, h2, h3, h4⟩ := hnb (nxt a b c g i k * (c * b) ^ j) s
    rw [← h4] at h1
    rw [h2] at h
    rw [p_pow H, hnU k hk] at h3
    rcases hon h with ⟨l, h⟩ | ⟨l, h⟩
    · exact R.pu1 l k (q * a) (by simpa only [hx_a H] using h1) h (by rw [H.aa]; exact h3)
    · by_cases hkl : k = l
      · subst hkl; exact H.ne1 q (h3.trans h.symm)
      · exact R.uu1 k l hkl q h1 h3 h
  · intro k l j j' h0 hj hji h0' hj' hji' s s' h
    have h1 := offP k j h0 hj hji
    have h1' := offP l j' h0' hj' hji'
    obtain ⟨q, h2, h3, h4⟩ := hnb (g k * (c * b) ^ j) s
    obtain ⟨q', h2', h3', h4'⟩ := hnb (g l * (c * b) ^ j') s'
    rw [h2, h2'] at h
    by_cases hkl : k = l
    · subst hkl
      refine ⟨rfl, ?_⟩
      have h5 := two_hex H hG (q := q) (r := q') (by rw [h3, h3', p_pow H, p_pow H]) h
      rw [h4, h4'] at h5
      rcases same H h5 (by rw [p_pow H, p_pow H]) with h6 | h6
      · exact (pow_inj hj' hj h6).symm
      · have := congrArg χ h6
        rw [chi_pow xb xc, chi_b xb, chi_pow xb xc, sg] at this
        exact absurd this (by decide)
    · exfalso
      refine R.pp2 k l hkl q (q' * a) (by rwa [h4]) (by rwa [hx_a H, h4']) ?_
        (by rw [h3, p_pow H, pg]) h (by rw [H.aa, h3', p_pow H, pg])
      intro h5
      rw [hx_a H, h4, h4'] at h5
      rcases hx_pts H h5.symm with (h6 | h6) | ⟨s₂, h6⟩
      · have := congrArg (fun x : G => (x : G ⧸ D)) h6
        simp only [p_pow H, pg] at this
        exact hkl (R.pinj _ _ this).symm
      · have := congrArg (fun x : G => (x : G ⧸ D)) h6
        simp only [p_pow H, H.pb, pg] at this
        exact hkl (R.pinj _ _ this).symm
      · exact off k j h0 hj hji s₂ (Or.inl ⟨l, by rw [← h6, p_pow H]⟩)
  · obtain ⟨k, hk⟩ := R.wide
    rw [← es] at hk
    have h1 : ¬ Near b c T ((c * b) ^ (i (k + 1) + 1)) := by
      intro h
      apply hk
      have h2 : g (k + 1) * (c * b) ^ (i (k + 1) + 1) * b = o (k + 1) := (hi2 _).symm
      have h3 : Near b c T ((g (k + 1))⁻¹ * o (k + 1)) := by
        rw [← h2, mul_assoc, inv_mul_cancel_left]; exact (Near.mul_b H).2 h
      have h4 : Near b c T ((e (k + 1))⁻¹ * o (k + 1)) := by
        rcases ge (k + 1) with h5 | h5
        · rwa [h5] at h3
        · rw [h5, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, mul_assoc] at h3
          exact (Near.b_mul H).1 h3
      rcases oe (k + 1) with h5 | h5
      · rwa [h5] at h4
      · rw [h5, ← mul_assoc] at h4; exact (Near.mul_b H).1 h4
    refine ⟨k + 1, ?_, ?_⟩
    · by_contra h
      exact h1 ⟨(i (k + 1) + 1 : ℕ), by omega, Or.inl (zpow_natCast _ _).symm⟩
    · by_contra h
      have := hi1 (k + 1)
      refine h1 ⟨((i (k + 1) + 1 : ℕ) : ℤ) - orderOf (c * b), by omega, Or.inl ?_⟩
      rw [zpow_sub, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]

/-- **The curve exists.** `n` bounds the length, `κ` the width of one turn. -/
theorem exists_curve [Finite G] (hG : NoShort a b D) {κ n T : ℕ} (hT : 0 < T)
    (hκ : κ * (2 * n) ≤ T) (hcard : Nat.card (G ⧸ D) < (Nat.card D - 4 * T) ^ n) :
    ∃ (L : ℕ) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop),
      Curve a b c D χ L g i neg ∧ 5 ≤ L ∧ L ≤ 2 * n + 2 ∧ (∃ k, neg k) ∧
      ∃ k, κ * (L - 4) ≤ i k + 1 ∧ i k + 1 + κ * (L - 4) ≤ orderOf (c * b) := by
  obtain ⟨l, hw, hC, h5, hl⟩ := exists_chordless H hG hT hκ hcard
  obtain ⟨y, R⟩ := ring_of_list hw hC h5
  have hneq : ∀ k : ZMod l.length, k - 1 ≠ k := by
    intro k h
    have h1 : (1 : ZMod l.length) = 0 := by linear_combination -h
    have : Fact (1 < l.length) := ⟨by omega⟩
    exact one_ne_zero h1
  by_cases h : ∃ k, χ (y k) = 1
  · obtain ⟨g, i, C, hk⟩ := curve_of_ring H xa xb xc hG (by omega) R hneq
    exact ⟨_, g, i, _, C, h5, hl, h, hk⟩
  · push Not at h
    obtain ⟨g, i, C, hk⟩ := curve_of_ring H xa xb xc hG (by omega) (R.rev H) hneq
    refine ⟨_, g, i, _, C, h5, hl, ⟨0, ?_⟩, hk⟩
    have := (Int.units_eq_one_or (χ (y (-0)))).resolve_left (h _)
    beta_reduce
    rw [chi_a xa, this, neg_neg]

omit xa in
/-- `|D| ≥ 2m` -/
lemma two_mul_le_card [Finite G] : 2 * orderOf (c * b) ≤ Nat.card D := by
  let F : Fin (orderOf (c * b)) × Bool → D := fun p =>
    if p.2 then ⟨(c * b) ^ p.1.1 * c, D.mul_mem (cb_mem H _) H.c_mem⟩
    else ⟨(c * b) ^ p.1.1, cb_mem H _⟩
  have hF : Function.Injective F := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ h
    have h' := congrArg Subtype.val h
    cases s <;> cases s' <;> simp only [F, ite_true, Bool.false_eq_true, ite_false] at h'
    · have := pow_inj (u := (1 : G)) j.2 j'.2 (by rw [h'])
      rw [Prod.mk.injEq]; exact ⟨Fin.ext this, rfl⟩
    · exact absurd (by rw [one_mul, one_mul]; exact h')
        (pow_ne_c xb xc (u := (1 : G)) (v := 1) rfl (j := j) (l := j'))
    · exact absurd (by rw [one_mul, one_mul]; exact h'.symm)
        (pow_ne_c xb xc (u := (1 : G)) (v := 1) rfl (j := j') (l := j))
    · have := pow_inj (u := (1 : G)) j.2 j'.2 (by rw [mul_right_cancel h'])
      rw [Prod.mk.injEq]; exact ⟨Fin.ext this, rfl⟩
  have := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_bool] at this
  omega

/-- **The curve exists, with logarithms** (`ODD_ORDERS.md`). Let `v` be the number of
points and `m = |bc|`. If `m ≥ 8κ (log v / log m + 1)`, there is a curve with at most
`2 log v / log m + 4` hexagons, with a step against the direction, and with a turn that is at
least `κ (L - 4)` away from both ends. -/
theorem exists_curve_log [Finite G] (hG : NoShort a b D) {κ : ℕ} (hκ : 0 < κ)
    (hm : 8 * (κ : ℝ) * (Real.log (Nat.card (G ⧸ D)) / Real.log (orderOf (b * c)) + 1) ≤
      orderOf (b * c)) :
    ∃ (L : ℕ) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop),
      Curve a b c D χ L g i neg ∧ 5 ≤ L ∧
      (L : ℝ) ≤ 2 * (Real.log (Nat.card (G ⧸ D)) / Real.log (orderOf (b * c))) + 4 ∧
      (∃ k, neg k) ∧
      ∃ k, κ * (L - 4) ≤ i k + 1 ∧ i k + 1 + κ * (L - 4) ≤ orderOf (b * c) := by
  have hbc : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  rw [hbc] at hm ⊢
  set m := orderOf (c * b) with hmd
  have hv : (1 : ℝ) ≤ Nat.card (G ⧸ D) := by exact_mod_cast Nat.card_pos
  set v := Nat.card (G ⧸ D)
  have hk1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr : 0 ≤ Real.log v / Real.log m :=
    div_nonneg (Real.log_nonneg hv) (Real.log_natCast_nonneg _)
  set r := Real.log v / Real.log m with hrd
  have hm8 : (8 : ℝ) ≤ m := by nlinarith
  have hlm : 0 < Real.log m := Real.log_pos (by linarith)
  set n := ⌊r⌋₊ + 1 with hn
  have hn1 : (n : ℝ) ≤ r + 1 := by rw [hn]; push_cast; linarith [Nat.floor_le hr]
  have hn2 : r < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one r
  have h1 : 8 * κ * n ≤ m := by
    have : (8 * κ * n : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have h2 : m ≤ Nat.card D - 4 * (κ * (2 * n)) := by
    have := two_mul_le_card H xb xc
    rw [← hmd] at this
    have e : 8 * κ * n = 4 * (κ * (2 * n)) := by ring
    omega
  have h3 : v < m ^ n := by
    have h4 : Real.log v < n * Real.log m := by
      rw [hrd, div_lt_iff₀ hlm] at hn2; exact hn2
    rw [← Real.log_pow] at h4
    have := (Real.log_lt_log_iff (by linarith) (by positivity)).1 h4
    exact_mod_cast this
  obtain ⟨L, g, i, neg, C, h5, hL, h6, h7⟩ := exists_curve H xa xb xc hG (κ := κ) (n := n)
    (T := κ * (2 * n)) (by positivity) le_rfl (h3.trans_le (Nat.pow_le_pow_left h2 n))
  refine ⟨L, g, i, neg, C, h5, ?_, h6, h7⟩
  have : (L : ℝ) ≤ 2 * n + 2 := by exact_mod_cast hL
  linarith

omit H xa xb xc in
/-- Two points of one hexagon, by an `a`-edge. -/
lemma flag (H : Pts a b c D) {x x' : G} (h : hx a b x = hx a b x') (hp : (x : G ⧸ D) ≠ x') :
    ∃ q, hx a b q = hx a b x ∧ (q : G ⧸ D) = x ∧ ((q * a : G) : G ⧸ D) = x' := by
  rcases (hx_eq H).1 h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hp
  · exact absurd (H.pb _).symm hp
  · exact ⟨x, rfl, rfl, rfl⟩
  · exact ⟨x, rfl, rfl, (H.pb _).symm⟩
  · exact ⟨x * b, hx_b H _, H.pb _, rfl⟩
  · exact ⟨x * b, hx_b H _, H.pb _, (H.pb _).symm⟩

omit xa xb xc in
/-- **An untouched hexagon with at most one point on the curve has three different vertices.** -/
theorem ver_ne {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} (hG : NoShort a b D)
    (I : TheoremD.Invs a b c) (C : Curve a b c D χ L g i neg) {Z : Type} (f : G ⧸ D → Z) {e x x' : G}
    (hfree : ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) (h1 : x ∈ hexagon a b e)
    (h2 : x' ∈ hexagon a b e) (hp : (x : G ⧸ D) ≠ x')
    (hon : ¬ (OnC a b c D g i neg (x : G ⧸ D) ∧ OnC a b c D g i neg (x' : G ⧸ D))) :
    (ver f x : Ver a b c D g i neg Z) ≠ ver f x' := by
  classical
  have hnI : ∀ {x}, col0 a b c g i neg x = a → ¬ Inner b c g i x := fun {x} h h' => by
    rw [col_c H C (Inner.inC H h')] at h; exact I.ac h.symm
  rw [ver_not f (hnI (hfree x h1)), ver_not f (hnI (hfree x' h2))]
  intro h
  rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) (x : G ⧸ D) with
    h3 | ⟨q, s, h3⟩ | h3
  · rw [lab_on f h3] at h
    exact hon ⟨h3, lab_inl f h.symm⟩
  · rw [h3, lab_pair H C f q s] at h
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) (x' : G ⧸ D) with
      h4 | ⟨q', s', h4⟩ | h4
    · rw [lab_on f h4] at h; cases h
    · rw [h4, lab_pair H C f q' s'] at h
      obtain rfl := Sum.inl.inj (Sum.inr.inj h)
      set z := g q.1 * (c * b) ^ (q.2.1 + 1) with hz
      rw [hx_iff H] at h1 h2
      obtain ⟨p, p1, p2, p3⟩ := flag H (h1.trans h2.symm) hp
      obtain ⟨r, r1, r2, r3⟩ := flag H (x := nb a b z s) (x' := nb a b z s')
        (by rw [hx_nb H, hx_nb H]) (by rw [← h3, ← h4]; exact hp)
      have h5 := two_hex H hG (q := p) (r := r) (by rw [p2, r2, h3]) (by rw [p3, r3, h4])
      rw [p1, r1, hx_nb H, h1] at h5
      have h6 : z ∈ hexagon a b e := (hx_iff H).2 h5.symm
      exact hnI (hfree z h6) ⟨q.1, q.2.1 + 1, by omega, q.2.2, Or.inl hz⟩
    · rw [lab_out f h4] at h; cases h
  · rw [lab_out f h3] at h
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) (x' : G ⧸ D) with
      h4 | ⟨q', s', h4⟩ | h4
    · rw [lab_on f h4] at h; cases h
    · rw [h4, lab_pair H C f q' s'] at h; cases h
    · rw [lab_out f h4] at h
      exact hp (congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj h)))

end

end OddOrders
