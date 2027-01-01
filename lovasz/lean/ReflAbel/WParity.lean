import ReflAbel.WPair

/-! Copy of `EvenChain.Parity` for the weaker structure `ReflAbel.Rg`. The number of cycles of the 2-factor of a pure chain with an even value is odd if the number of
points is even. The proof compares signs of permutations. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Reflection (Mat th th_apply th_mul sign_mul3 sign_cube sign_th)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ} [NeZero L] {g : ZMod L → G} {y n : ℕ}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y)
include H xa xb xc R

variable [Fintype G]

omit H xa xb xc R in
lemma mat_mul {s : G} (h : s * s = 1) (hs : χ s = -1) : Mat χ (fun x : G => x * s) :=
  ⟨fun x => by rw [mul_assoc, h, mul_one], fun x => by rw [map_mul, hs, mul_neg, mul_one]⟩

/-- The third step has the sign of three cycles of even length `y`. -/
lemma sign_step3 : Equiv.Perm.sign (th (mat_f1'' H xa xb xc R) (mat_f3 H xa xb xc R)) = -1 := by
  obtain ⟨n', rfl⟩ : ∃ n, y = n + 1 := ⟨y - 1, by have := R.y2; omega⟩
  have t := R.big
  let e : ZMod L × Fin (n' + 1) ↪ {x : G // χ x = 1} :=
    ⟨fun p => ⟨g p.1 * (c * b) ^ (p.2 : ℕ), by rw [chi_pow xb xc, R.B.sign]⟩, by
      rintro ⟨k, j⟩ ⟨k', j'⟩ h
      have h := congrArg Subtype.val h
      dsimp only at h
      have h1 := congrArg (fun x : G => (x : G ⧸ D)) h
      simp only [p_pow H] at h1
      obtain rfl := R.B.inj _ _ h1
      have := pow_inj (by omega) (by omega) h
      exact Prod.ext rfl (Fin.ext this)⟩
  have key : th (mat_f1'' H xa xb xc R) (mat_f3 H xa xb xc R) =
      Equiv.Perm.viaFintypeEmbedding
        (Equiv.prodCongrRight fun _ : ZMod L => finRotate (n' + 1)) e := by
    ext1 x
    by_cases h : x ∈ Set.range e
    · obtain ⟨⟨k, j⟩, rfl⟩ := h
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
      refine Subtype.ext ?_
      rw [th_apply]
      change f1'' b c D g (n' + 1) (f3 b c D g (g k * (c * b) ^ (j : ℕ))) =
        g k * (c * b) ^ ((finRotate (n' + 1) j : Fin (n' + 1)) : ℕ)
      by_cases hj : j = Fin.last n'
      · subst hj
        rw [finRotate_last]
        have := step3_last H xa xb xc R k
        simpa using this
      · rw [coe_finRotate_of_ne_last hj]
        have : (j : ℕ) ≠ n' := fun h => hj (Fin.ext h)
        exact step3_in H xa xb xc R k (by omega)
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ h]
      refine Subtype.ext (step3_e H xa xb xc R x.2 fun k j hj h1 => h ⟨(k, ⟨j, hj⟩), Subtype.ext h1.symm⟩)
  rw [key, Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_prodCongrRight]
  simp only [sign_finRotate, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.add_sub_cancel]
  have : Odd n' := by have := R.ev; rwa [Nat.even_add_one, Nat.not_even_iff_odd] at this
  rw [this.neg_one_pow, R.odd.neg_one_pow]

include I

/-- **The number of cycles is odd.** -/
theorem odd_cycles (hv : Even (Nat.card (G ⧸ D))) :
    Odd (Nat.card (Cyl a b c g (fun _ => y - 1) (fun _ => False))) := by
  have C := R.cv H xb xc
  have h0 := ShortChains.col0_valid H C
  have M1 := mat_f1 H xa xb xc R
  have M1' := mat_f1' H xa xb xc R
  have M1'' := mat_f1'' H xa xb xc R
  have M2 := mat_f2 H xa xb xc R
  have M3 := mat_f3 H xa xb xc R
  have adjf : ∀ {col : G → G}, Valid a b c col → ∀ {s t : G → G} ,
      (∀ x, (s x = a ∨ s x = b ∨ s x = c) ∧
      (t x = a ∨ t x = b ∨ t x = c) ∧ s x ≠ col x ∧ t x ≠ col x ∧ s x ≠ t x) →
      ∀ x y, (fac a b c col).Adj x y ↔ y = x * s x ∨ y = x * t x := by
    intro col hcol s t hst x y
    obtain ⟨h1, h2, h3, h4, h5⟩ := hst x
    constructor
    · intro h
      obtain ⟨u, hu, rfl, h6, -⟩ := Invs.adj_iff h
      have h7 := (hcol x).1
      by_contra hcon
      push Not at hcon
      have n1 : u ≠ s x := fun h => hcon.1 (by rw [h])
      have n2 : u ≠ t x := fun h => hcon.2 (by rw [h])
      rcases hu with hu | hu | hu <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h7 with h7 | h7 | h7 <;> simp_all
    · rintro (rfl | rfl)
      exacts [I.adj hcol h1 x h3, I.adj hcol h2 x h4]
  -- the sign of the 2-factor
  have S1 := sign_th M1 M2 (fun x => ?_)
    (fac a b c (col0 a b c g (fun _ => y - 1) (fun _ => False))) (fun x y' => ?_)
  rotate_left
  · intro h
    rcases kinds2 H xa xb xc R x with h1 | ⟨h1, h'⟩ | ⟨h1, h'⟩
    · rw [f1_in H xa xb xc R h1] at h
      unfold f2 at h
      split_ifs at h
      exacts [I.ab (mul_left_cancel h), I.ac (mul_left_cancel h)]
    · rw [f1_P H xa xb xc R h1 h'] at h
      unfold f2 at h
      rw [ite_eq_left h'] at h
      exact I.bc (mul_left_cancel h).symm
    · rw [f1_out H xa xb xc R h1 h'] at h
      unfold f2 at h
      rw [ite_eq_right h'] at h
      exact I.bc (mul_left_cancel h)
  · have key := adjf h0 (s := fun x => if iC b c g y x ∨ iB a b c g y x then a else
        if atP D g x then c else b) (t := fun x => if atP D g x then b else c) (fun x => ?_) x y'
    · rw [key]
      unfold f1 f2
      split_ifs <;> rfl
    · by_cases h1 : iC b c g y x
      · have := iC_atP H xa xb xc R h1
        simp only [h1, this, true_or, ite_true, ShortChains.col_c H C h1]
        exact ⟨by simp, by simp, I.ac, I.bc, I.ab⟩
      by_cases h2 : iB a b c g y x
      · have := iB_atP H xa xb xc R h2
        simp only [h2, this, or_true, ite_true, ite_false, ShortChains.col_b H C h2]
        exact ⟨by simp, by simp, I.ab, I.bc.symm, I.ac⟩
      rw [ShortChains.col_a h1 h2]
      by_cases h3 : atP D g x
      · simp only [h1, h2, h3, or_self, ite_true, ite_false]
        exact ⟨by simp, by simp, I.ac.symm, I.ab.symm, I.bc.symm⟩
      · simp only [h1, h2, h3, or_self, ite_false]
        exact ⟨by simp, by simp, I.ab.symm, I.ac.symm, I.bc⟩
  -- the sign of the circles
  have ha : Valid a b c fun _ : G => a := fun x => ⟨Or.inl rfl, rfl⟩
  have S2 := sign_th M3 M2 (fun x => ?_) (fac a b c fun _ => a) (fun x y' => ?_)
  rotate_left
  · unfold f2 f3
    split_ifs
    exacts [fun h => I.bc (mul_left_cancel h).symm, fun h => I.bc (mul_left_cancel h)]
  · rw [adjf ha (s := fun _ => b) (t := fun _ => c) fun x =>
      ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), I.ab.symm, I.ac.symm, I.bc⟩]
    unfold f2 f3
    split_ifs
    exacts [or_comm, Iff.rfl]
  have hcard : Nat.card (fac a b c fun _ => a).ConnectedComponent = Nat.card (G ⧸ D) := by
    have hc : ∀ x, OddOverlap.Circle a D (fun _ => a) x := fun _ _ _ => rfl
    refine Nat.card_congr (Equiv.ofBijective (fun K => K.lift (fun x : G => (x : G ⧸ D))
      fun x y w _ => (hc x).stay I H.b_mem H.c_mem ha w.reachable) ⟨?_, ?_⟩)
    · intro K K'
      induction K using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
      induction K' using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
      intro h
      exact SimpleGraph.ConnectedComponent.sound ((hc x).reach I ha H.D_eq h)
    · intro p
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨(fac a b c fun _ => a).connectedComponentMk x, rfl⟩
  have T1 : Equiv.Perm.sign (th M1' M1) = 1 := sign_cube _ _ fun x _ => step1 H xa xb xc R x
  have T2 : Equiv.Perm.sign (th M1' M1'') = 1 := by
    have h1 : th M1' M1'' ^ L = 1 := by
      ext1 x
      have key : ∀ n : ℕ, (((th M1' M1'' ^ n) x : {x : G // χ x = 1}) : G) =
          (fun x => f1' a b c D g y (f1'' b c D g y x))^[n] x := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, th_apply, ih, Function.iterate_succ_apply']
      exact Subtype.ext ((key L).trans (step2 H xa xb xc R x x.2))
    have h2 := congrArg Equiv.Perm.sign h1
    rw [map_pow, map_one] at h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign (th M1' M1'')) with h | h
    · exact h
    · rw [h, R.odd.neg_one_pow] at h2; exact absurd h2 (by decide)
  have T3 : Equiv.Perm.sign (th M1'' M3) = -1 := sign_step3 H xa xb xc R
  -- together
  have key : Equiv.Perm.sign (th M1 M2) = - Equiv.Perm.sign (th M3 M2) := by
    have k1 := sign_mul3 M1' M1 M2
    have k2 := sign_mul3 M1' M1'' M2
    have k3 := sign_mul3 M1'' M3 M2
    rw [T1, one_mul] at k1
    rw [T2, one_mul] at k2
    rw [T3, neg_one_mul] at k3
    rw [← k1, k2, k3]
  rw [S1, S2, hcard, pow_add, pow_add, ← mul_neg, mul_right_inj, hv.neg_one_pow] at key
  by_contra hcon
  rw [Nat.not_odd_iff_even] at hcon
  rw [hcon.neg_one_pow] at key
  exact absurd key (by decide)

end

end ReflAbelW
