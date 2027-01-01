import ReflMap.Main
import ReflJoin.Sumset

/-! If `|cb| = 105` and points on a hexagon have eight common neighbours, these are the solutions of a congruence
`e² = κ`, and they have 27 different sums. -/

namespace ReflTiny

open ReflDense (Sol solZ)
open Classical

/-- Eight solutions modulo 105 all have the same square. -/
theorem sol_sq {G : Type*} [Group G] {s x : G} (hx : x * x = 1)
    (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) (hs : orderOf s = 105)
    (h8 : 8 ≤ (solZ s x 105).card) : ∃ κ : ZMod 105, ∀ e ∈ solZ s x 105, e * e = κ := by
  have ho : Odd 105 := by decide
  have hP : (105 : ℕ).primeFactors = {3, 5, 7} := by decide +kernel
  have m0 : (105 : ℕ) ≠ 0 := by norm_num
  rcases (solZ s x 105).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · rw [h0] at h8; simp at h8
  have sol : ∀ e ∈ solZ s x 105, Sol s x (e.val : ℤ) := fun e he => (Finset.mem_filter.1 he).2
  have hn := sol z hz
  set n : ℤ := (z.val : ℤ)
  obtain ⟨T, t1, t2, t3⟩ := ReflLow.exists_tau hx m0 (by rw [← hs, pow_orderOf_eq_one]) hn
  set τ := ReflLow.tau 105 T with hτ
  let cl : ZMod 105 → Finset ℕ := fun e =>
    (105 : ℕ).primeFactors.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ (e.val : ℤ) - n
  have inj : Set.InjOn cl (solZ s x 105 : Set (ZMod 105)) := by
    intro e he f hf h
    have he := sol e he
    have hf := sol f hf
    -- two solutions in one class
    have hd : (τ : ℤ) ∣ (f.val : ℤ) - e.val := by
      have eτ : τ = ∏ p ∈ (105 : ℕ).primeFactors, p ^ T p := rfl
      rw [eτ, Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
      · exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).2 hpq))
      · have h1 : (((p ^ T p : ℕ) : ℤ) ∣ (e.val : ℤ) - n) ↔ ((p ^ T p : ℕ) : ℤ) ∣ (f.val : ℤ) - n := by
          have := Finset.ext_iff.1 h p
          simpa only [cl, Finset.mem_filter, hp, true_and] using this
        by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ (e.val : ℤ) - n
        · have := dvd_sub (h1.1 h2) h2
          rwa [show (f.val : ℤ) - n - ((e.val : ℤ) - n) = (f.val : ℤ) - e.val by ring] at this
        · have h3 := (t2 _ he p).resolve_left h2
          have h4 := (t2 _ hf p).resolve_left fun h => h2 (h1.2 h)
          have := dvd_sub h4 h3
          rwa [show (f.val : ℤ) + n - ((e.val : ℤ) + n) = (f.val : ℤ) - e.val by ring] at this
    have hc : Commute ((x * s * x) ^ ((f.val : ℤ) - e.val)) (s ^ ((f.val : ℤ) - e.val)) := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, zpow_mul, zpow_mul]; exact (t3.symm.zpow_right _).zpow_left _
    have h5 := he.rigid hx hr (by rw [hs]; exact ho) (t := (f.val : ℤ) - e.val)
      (by rw [add_sub_cancel]; exact hf) hc
    have h6 := orderOf_dvd_iff_zpow_eq_one.2 h5
    rw [hs] at h6
    have e1 := ZMod.val_lt e
    have e2 := ZMod.val_lt f
    have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
    exact ZMod.val_injective 105 (by omega)
  have hsub : (solZ s x 105).image cl ⊆ (105 : ℕ).primeFactors.powerset := by
    intro A hA
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hA
    exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hall := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn inj, Finset.card_powerset, hP]; exact h8)
  obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 (show (∅ : Finset ℕ) ∈ (solZ s x 105).image cl by
    rw [hall]; exact Finset.empty_mem_powerset _)
  have hT : ∀ p ∈ (105 : ℕ).primeFactors, T p ≠ 0 := by
    intro p hp h
    have : p ∈ cl f := Finset.mem_filter.2 ⟨hp, by rw [h, pow_zero]; simp⟩
    rw [hfe] at this; simp at this
  refine ⟨z * z, fun e he => ?_⟩
  have key : ∀ p ∈ (105 : ℕ).primeFactors, (p : ℤ) ∣ ((e.val : ℤ) - n) * ((e.val : ℤ) + n) := by
    intro p hp
    have h1 : (p : ℤ) ∣ ((p ^ T p : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (hT p hp)
    rcases t2 _ (sol e he) p with h | h
    · exact (h1.trans h).mul_right _
    · exact (h1.trans h).mul_left _
  rw [hP] at key
  have k3 := key 3 (by simp); have k5 := key 5 (by simp); have k7 := key 7 (by simp)
  push_cast at k3 k5 k7
  have h105 : ((105 : ℕ) : ℤ) ∣ ((e.val : ℤ) - n) * ((e.val : ℤ) + n) := by
    push_cast; omega
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h105
  have e1 : (((e.val : ℤ) : ℤ) : ZMod 105) = e := by simp
  have e2 : ((n : ℤ) : ZMod 105) = z := by simp [n]
  rw [Int.cast_mul, Int.cast_sub, Int.cast_add, e1, e2] at h2
  have h3 : e * e - z * z = 0 := by rw [← h2]; ring
  exact sub_eq_zero.1 h3

/-- The sums of the eight roots. -/
lemma sq_sums : ∀ κ : ZMod 105, 8 ≤ (Finset.univ.filter fun e : ZMod 105 => e * e = κ).card →
    17 ≤ (Finset.image₂ (· + ·) (Finset.univ.filter fun e : ZMod 105 => e * e = κ)
      (Finset.univ.filter fun e : ZMod 105 => e * e = κ)).card := by
  decide +kernel

section
variable {G : Type*} [Group G] {s x : G} {S : Finset (Subgroup.zpowers s)}

/-- the powers of `s` by their exponents -/
def psi (s : G) (m : ℕ) (u : ZMod m) : Subgroup.zpowers s := ⟨s ^ (u.val : ℤ), Subgroup.zpow_mem_zpowers _ _⟩

lemma psi_inj {m : ℕ} [NeZero m] (hs : orderOf s = m) : Function.Injective (psi s m) := by
  intro u v h
  have h1 : s ^ u.val = s ^ v.val := by
    have := congrArg Subtype.val h
    simpa only [psi, zpow_natCast] using this
  have h2 := pow_inj_mod.1 h1
  rw [hs, Nat.mod_eq_of_lt (ZMod.val_lt u), Nat.mod_eq_of_lt (ZMod.val_lt v)] at h2
  exact ZMod.val_injective m h2

lemma psi_surj {m : ℕ} [NeZero m] (hs : orderOf s = m) (z : Subgroup.zpowers s) : ∃ u, psi s m u = z := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨e, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  refine ⟨(e : ZMod m), Subtype.ext ?_⟩
  change s ^ (((e : ZMod m).val : ℕ) : ℤ) = s ^ e
  rw [ZMod.val_intCast, ← hs, zpow_mod_orderOf]

lemma psi_add {m : ℕ} [NeZero m] (hs : orderOf s = m) (u v : ZMod m) : psi s m (u + v) = psi s m u * psi s m v := by
  refine Subtype.ext ?_
  change s ^ (((u + v).val : ℕ) : ℤ) = s ^ (u.val : ℤ) * s ^ (v.val : ℤ)
  rw [ReflDense.zpow_val hs, zpow_add]

variable (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1)
  (hS : ∀ z ∈ S, ∀ e : ℤ, z.1 = s ^ e → Sol s x e)
include hS

lemma pre_sub {m : ℕ} [NeZero m] : (Finset.univ.filter fun u => psi s m u ∈ S) ⊆ solZ s x m := fun u hu =>
  Finset.mem_filter.2 ⟨Finset.mem_univ _, hS _ (Finset.mem_filter.1 hu).2 _ rfl⟩

omit hS in
lemma pre_image {m : ℕ} [NeZero m] (hs : orderOf s = m) :
    (Finset.univ.filter fun u => psi s m u ∈ S).image (psi s m) = S := by
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, h, rfl⟩; exact h
  · intro h
    obtain ⟨u, rfl⟩ := psi_surj hs z
    exact ⟨u, h, rfl⟩

omit hS in
lemma pre_card {m : ℕ} [NeZero m] (hs : orderOf s = m) :
    (Finset.univ.filter fun u => psi s m u ∈ S).card = S.card := by
  conv_rhs => rw [← pre_image (S := S) hs]
  rw [Finset.card_image_of_injective _ (psi_inj hs)]

include hx hr

lemma card_le_two_pow (h0 : orderOf s ≠ 0) (ho : Odd (orderOf s)) : S.card ≤ 2 ^ (orderOf s).primeFactors.card := by
  have : NeZero (orderOf s) := ⟨h0⟩
  rw [← pre_card (S := S) rfl]
  exact (Finset.card_le_card (pre_sub hS)).trans (ReflMap.card_sol_odd hx hr rfl ho)

lemma card_SS_105 (hs : orderOf s = 105) (h8 : S.card = 8) : 17 ≤ (ReflJoin.SS S).card := by
  have h1 := pre_sub (m := 105) hS
  have h2 := pre_card (S := S) hs
  obtain ⟨κ, hκ⟩ := sol_sq hx hr hs (by rw [← h8, ← h2]; exact Finset.card_le_card h1)
  have h3 := (Finset.card_le_card h1).trans (Finset.card_le_card fun e he => Finset.mem_filter.2
    ⟨Finset.mem_univ e, hκ e he⟩)
  have h4 : (solZ s x 105).card ≤ 8 := by
    have := ReflMap.card_sol_odd hx hr hs (by decide)
    rwa [show (105 : ℕ).primeFactors = {3, 5, 7} by decide +kernel] at this
  have h5 := sq_sums κ (by rw [← h8, ← h2]; exact h3)
  have h6 : ∀ κ : ZMod 105, (Finset.univ.filter fun e : ZMod 105 => e * e = κ).card ≤ 8 := by decide +kernel
  have h7 := Finset.eq_of_subset_of_card_le (h1.trans fun e he => Finset.mem_filter.2
    ⟨Finset.mem_univ e, hκ e he⟩) (by rw [h2, h8]; exact h6 κ)
  rw [← h7] at h5
  refine h5.trans ?_
  rw [← Finset.card_image_of_injective _ (psi_inj hs)]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_image₂.1 hw
  exact ReflJoin.mem_SS.2 ⟨_, (Finset.mem_filter.1 hu).2, _, (Finset.mem_filter.1 hv).2, (psi_add hs u v).symm⟩

end

/-- A symmetric set without `1` in a group of odd order has an even number of elements. -/
lemma even_symm {Z : Type*} [Group Z] [Fintype Z] {S : Finset Z} (ho : Odd (Fintype.card Z)) (h1 : 1 ∉ S)
    (hi : ∀ s ∈ S, s⁻¹ ∈ S) : Even S.card := by
  have h := Finset.sum_involution (s := S) (f := fun _ => (1 : ZMod 2)) (fun s _ => s⁻¹) (fun _ _ => by decide)
    (fun s hs _ h => h1 (by
      have h2 : s ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← h]; exact inv_mul_cancel s
      have h3 := orderOf_dvd_of_pow_eq_one h2
      have h4 := (orderOf_dvd_card (x := s)).trans dvd_rfl
      have h5 : orderOf s = 1 := Nat.dvd_one.1 ((Nat.coprime_two_left.2 ho).gcd_eq_one ▸ Nat.dvd_gcd h3 h4)
      rwa [← orderOf_eq_one_iff.1 h5])) (fun s hs => hi s hs) (fun s _ => inv_inv s)
  rw [Finset.sum_const, nsmul_one] at h
  exact even_iff_two_dvd.2 ((ZMod.natCast_eq_zero_iff _ _).1 h)

end ReflTiny
