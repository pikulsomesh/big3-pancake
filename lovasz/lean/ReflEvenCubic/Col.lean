import ReflShift.Main

/-! The number of common neighbours for `|bc| = 4q`, `q` odd and square-free, without a proper period: the two classes modulo 4 of a
solution differ by half of `|bc|`, which would be a period. So there are at most `2^w` common neighbours, `w` the number of primes of `q`. -/

namespace ReflEvenCubic

set_option linter.unusedSectionVars false

open ReflShift
open ReflDense (Sol solZ)
open ReflEv (kinds)

section
variable {G : Type*} [Group G] {s x : G}

theorem card_four (hx : x * x = 1) {q : ℕ} (qo : Odd q) (sq : Squarefree q) (hs : s ^ (4 * q) = 1) {n : ℤ} (hn : Sol s x n)
    (hg : ∀ d : ℤ, Per s x d ↔ ((4 * q : ℕ) : ℤ) ∣ d) (F : Finset ℕ) (hF : ∀ e ∈ F, e < 4 * q ∧ Sol s x (e : ℤ)) :
    F.card ≤ 2 ^ q.primeFactors.card := by
  classical
  have q0 : 0 < q := qo.pos
  obtain ⟨P, T, -, hP, two, same⟩ := exists_struct hx (by omega) hs hn (by omega : 0 < 4 * q) hg
  have inj : ∀ e ∈ F, ∀ f ∈ F, ((4 * q : ℕ) : ℤ) ∣ (f : ℤ) - e → e = f := fun e he f hf h => by
    have a1 := (hF e he).1
    have a2 := (hF f hf).1
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  have at_p : ∀ e ∈ F, ∀ f ∈ F, ∀ p, (((p ^ T p : ℕ) : ℤ) ∣ e - n ↔ ((p ^ T p : ℕ) : ℤ) ∣ f - n) →
      ((p ^ T p : ℕ) : ℤ) ∣ (f : ℤ) - e := by
    intro e he f hf p h
    by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ e - n
    · have := dvd_sub (h.1 h2) h2; rwa [show (f : ℤ) - n - (e - n) = f - e by ring] at this
    · have h3 := (two e (hF e he).2 p).resolve_left h2
      have h4 := (two f (hF f hf).2 p).resolve_left fun h' => h2 (h.2 h')
      have := dvd_sub h4 h3; rwa [show (f : ℤ) + n - (e + n) = f - e by ring] at this
  by_cases hk : P.card ≤ q.primeFactors.card
  · refine le_trans ?_ (Nat.pow_le_pow_right two_pos hk)
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun e : ℕ => P.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n)
      (fun e _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
      fun e he f hf h => inj e he f hf (same e f (hF e he).2 (hF f hf).2 fun p hp => ?_)
    have := Finset.ext_iff.1 h p
    simpa only [Finset.mem_filter (s := P), hp, true_and] using this
  have hsub : P.erase 2 ⊆ q.primeFactors := fun p hp => by
    obtain ⟨p2, hp⟩ := Finset.mem_erase.1 hp
    obtain ⟨pp, h1, h2⟩ := hP p hp
    have hT : T p ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
    have h3 : p ∣ 2 ^ 2 * q := (dvd_pow_self p hT).trans h1
    refine Nat.mem_primeFactors.2 ⟨pp, ((Nat.Prime.dvd_mul pp).1 h3).resolve_left fun h => ?_, q0.ne'⟩
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow h))
  have h2P : 2 ∈ P := by
    by_contra h
    rw [Finset.erase_eq_of_notMem h] at hsub
    exact hk (Finset.card_le_card hsub)
  have hPq : P.erase 2 = q.primeFactors := Finset.eq_of_subset_of_card_le hsub (by
    have := Finset.card_erase_add_one h2P; omega)
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun e : ℕ => q.primeFactors.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n)
    (fun e _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))) fun e he f hf h => ?_
  refine inj e he f hf ?_
  -- equal modulo `q`
  have h1 : (q : ℤ) ∣ (f : ℤ) - e := by
    rw [← Nat.prod_primeFactors_of_squarefree sq, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime (fun p hp p' hp' hpq => ?_) fun p hp => ?_
    · exact Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hp')).2 hpq)
    have h3 := at_p e he f hf p (by
      have := Finset.ext_iff.1 h p
      simpa only [Finset.mem_filter (s := q.primeFactors), hp, true_and] using this)
    have hp' : p ∈ P := Finset.mem_of_mem_erase (hPq ▸ hp)
    have h2 := (hP p hp').2.2
    have hT : T p ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
    exact (Int.natCast_dvd_natCast.2 (dvd_pow_self p hT)).trans h3
  -- equal modulo `2`
  have h2 : (2 : ℤ) ∣ (f : ℤ) - e := by
    have hT : 2 ≤ T 2 := by
      by_contra h
      have h3 := (hP 2 h2P).2.2
      have : 2 ^ T 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have h4 : ((4 : ℕ) : ℤ) ∣ ((2 ^ T 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (pow_dvd_pow 2 hT : 2 ^ 2 ∣ 2 ^ T 2)
    have a1 := (two e (hF e he).2 2).imp h4.trans h4.trans
    have a2 := (two f (hF f hf).2 2).imp h4.trans h4.trans
    push_cast at a1 a2
    omega
  have h3 : ((2 * q : ℕ) : ℤ) ∣ (f : ℤ) - e := by
    push_cast
    exact IsCoprime.mul_dvd (by exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 qo)) h2 h1
  refine (hg _).1 (per_of_three hx (hF e he).2 (by rw [add_sub_cancel]; exact (hF f hf).2) ?_)
  refine (hg _).2 ?_ _ (hF e he).2
  obtain ⟨u, hu⟩ := h3
  exact ⟨u, by rw [hu]; push_cast; ring⟩

end

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

/-- At most `2^w` common neighbours, if `|bc| = 4q`, `q` odd and square-free with `w` primes, and there is no proper period. -/
theorem col_four {G : Type*} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
    (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : EvenRefl.Fl a b c D χ r n) {q : ℕ} (qo : Odd q) (sq : Squarefree q) (hq : orderOf (c * b) = 4 * q)
    (hg : ∀ d : ℤ, Per (c * b) (a * r) d ↔ ((4 * q : ℕ) : ℤ) ∣ d) : ColCommon a D (2 ^ q.primeFactors.card) := by
  have hne : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine ReflLift.col_mono (EvenFull.col_sol H xa xb xc E) ?_
  have := card_four (E.xx H) qo sq (by rw [← hq]; exact pow_orderOf_eq_one (c * b)) (sol_n H E).2 hg
    ((solZ (c * b) (a * r) (orderOf (c * b))).image ZMod.val) fun e he => by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
      exact ⟨hq ▸ ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
  rwa [Finset.card_image_of_injective _ (ZMod.val_injective _)] at this

end ReflEvenCubic
