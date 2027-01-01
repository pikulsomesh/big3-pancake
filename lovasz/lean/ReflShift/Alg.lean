import ReflEv.Classes
import ReflDenseEven.Progression

/-! Periods of the set `E` of the solutions `e` of `(sᵉx)³ = 1`, for an involution `x`. Write `v = xsx`.
Three solutions `e, e+g, e+2g` make `g` a period of all of `E`, and then `s^g` and `v^g` commute. -/

namespace ReflShift

open ReflDense (Sol conj_pow)
open ReflLow (tau exists_tau sol_pair sol_pair')
open ReflEv (kinds)
open ReflDenseEven (sol_of_commute)

section
variable {G : Type*} [Group G] {s x : G}

/-- Two commuting pairs along a commuting diagonal. -/
lemma com_shift {v : G} {α δ g : ℤ} (h1 : Commute (s ^ α) (v ^ δ)) (h2 : Commute (s ^ (α + g)) (v ^ (δ + g)))
    (h3 : Commute (s ^ g) (v ^ g)) : Commute (s ^ g) (v ^ δ) := by
  rcases eq_or_ne g 0 with rfl | g0
  · simp
  have d0 : (0 : ℤ) < Int.gcd α g := by exact_mod_cast Int.gcd_pos_of_ne_zero_right α g0
  obtain ⟨p, hp⟩ := Int.gcd_dvd_left α g
  obtain ⟨q, hq⟩ := Int.gcd_dvd_right α g
  have bz : p * Int.gcdA α g + q * Int.gcdB α g = 1 := by
    have h := Int.gcd_eq_gcd_ab α g
    refine mul_left_cancel₀ d0.ne' ?_
    linear_combination -h - Int.gcdA α g * hp - Int.gcdB α g * hq
  -- `s^(gp)` and `s^(g(p+q))` commute with `v^δ`
  have c1 : Commute (s ^ (g * p)) (v ^ δ) := by
    have := h1.zpow_left q
    rwa [← zpow_mul, show α * q = g * p by linear_combination q * hp - p * hq] at this
  have c2 : Commute (s ^ (g * (p + q))) (v ^ (δ + g)) := by
    have := h2.zpow_left q
    rwa [← zpow_mul, show (α + g) * q = g * (p + q) by linear_combination q * hp - p * hq] at this
  have c3 : Commute (s ^ (g * (p + q))) (v ^ δ) := by
    have h4 : Commute (s ^ (g * (p + q))) (v ^ g) := by rw [zpow_mul]; exact h3.zpow_left _
    have := c2.mul_right h4.inv_right
    rwa [zpow_add, mul_inv_cancel_right] at this
  have c4 := (c1.zpow_left (Int.gcdA α g - Int.gcdB α g)).mul_left (c3.zpow_left (Int.gcdB α g))
  rwa [← zpow_mul, ← zpow_mul, ← zpow_add, show g * p * (Int.gcdA α g - Int.gcdB α g) + g * (p + q) * Int.gcdB α g = g by
    linear_combination g * bz] at c4

/-- The converse of `Sol.shift`. -/
lemma sol_of_shift (hx : x * x = 1) {e g : ℤ} (h : Sol s x e)
    (k : ((x * s * x) ^ e)⁻¹ * s ^ g * (x * s * x) ^ e = (s ^ g)⁻¹ * ((x * s * x) ^ g)⁻¹) : Sol s x (e + g) := by
  have h1 := h.eq hx
  have e0 : x * s ^ (e + g) * x = (x * s * x) ^ (e + g) := conj_pow hx _
  unfold Sol
  rw [e0]
  generalize x * s * x = v at *
  -- `s^g v^g v^e s^g = v^e`
  have h3 : s ^ g * v ^ (e + g) * s ^ g = v ^ e := by
    have : v ^ (e + g) = (s ^ g)⁻¹ * (v ^ e * (s ^ g)⁻¹) := by
      have k2 := congrArg (·⁻¹) k
      simp only [mul_inv_rev, inv_inv] at k2
      rw [zpow_add, ← mul_assoc]
      have k3 : v ^ g = (v ^ e)⁻¹ * ((s ^ g)⁻¹ * v ^ e) * (s ^ g)⁻¹ := by rw [k2]; group
      rw [k3]; group
    rw [this]; group
  have h4 : s ^ (e + g) * v ^ (e + g) * s ^ (e + g) = x := by
    rw [zpow_add s]
    calc _ = s ^ e * (s ^ g * v ^ (e + g) * (s ^ e * s ^ g)) := by group
      _ = s ^ e * (s ^ g * v ^ (e + g) * s ^ g) * s ^ e := by rw [← zpow_add, add_comm e g, zpow_add]; group
      _ = x := by rw [h3, h1]
  rw [zpow_neg]
  calc v ^ (e + g) = (s ^ (e + g))⁻¹ * (s ^ (e + g) * v ^ (e + g) * s ^ (e + g)) * (s ^ (e + g))⁻¹ := by group
    _ = _ := by rw [h4]

/-- **A period.** If `s^g` commutes with `xs^gx`, and `e`, `e + g` are solutions, then `f + g` is a solution for every
solution `f`. -/
theorem shift_all (hx : x * x = 1) {e f g : ℤ} (h0 : Sol s x e) (h1 : Sol s x (e + g))
    (c : Commute (s ^ g) ((x * s * x) ^ g)) (h : Sol s x f) : Sol s x (f + g) := by
  refine sol_of_shift hx h ?_
  have c1 := com_shift (sol_pair' hx h0 h) (by
    have := sol_pair' hx h1 h
    rwa [show e + g + f = e + f + g by ring, show e + g - f = e - f + g by ring] at this) c
  rw [← h0.shift hx h1]
  generalize x * s * x = v at *
  rw [show v ^ f = (v ^ (e - f))⁻¹ * v ^ e by rw [← zpow_neg, ← zpow_add]; congr 1; ring, mul_inv_rev, inv_inv]
  calc _ = (v ^ e)⁻¹ * (v ^ (e - f) * s ^ g * (v ^ (e - f))⁻¹) * v ^ e := by group
    _ = _ := by rw [← c1.eq, mul_inv_cancel_right]

/-- `g` is a period of the set of solutions. -/
def Per (s x : G) (g : ℤ) : Prop := ∀ e, Sol s x e → Sol s x (e + g)

/-- Three solutions in arithmetic progression: the difference commutes. -/
lemma commute_of_three (hx : x * x = 1) {e g : ℤ} (h0 : Sol s x e) (h1 : Sol s x (e + g)) (h2 : Sol s x (e + 2 * g)) :
    Commute (s ^ g) ((x * s * x) ^ g) := by
  have := h0.comm hx (e' := e + g) h1 h1 (by rwa [add_assoc, ← two_mul])
  rw [add_sub_cancel_left] at this; exact this.symm

/-- **Three solutions in arithmetic progression** make the difference a period of the whole set. -/
theorem per_of_three (hx : x * x = 1) {e g : ℤ} (h0 : Sol s x e) (h1 : Sol s x (e + g)) (h2 : Sol s x (e + 2 * g)) :
    Per s x g := fun _ h => shift_all hx h0 h1 (commute_of_three hx h0 h1 h2) h

lemma Per.commute (hx : x * x = 1) {g n : ℤ} (hn : Sol s x n) (h : Per s x g) : Commute (s ^ g) ((x * s * x) ^ g) :=
  commute_of_three hx hn (h _ hn) (by have := h _ (h _ hn); rwa [add_assoc, ← two_mul] at this)

lemma Per.add {g h : ℤ} (hg : Per s x g) (hh : Per s x h) : Per s x (g + h) := fun e he => by
  rw [← add_assoc]; exact hh _ (hg _ he)

lemma Per.neg (hx : x * x = 1) {g : ℤ} (hg : Per s x g) : Per s x (-g) := fun e he => by
  have := (hg _ (he.neg hx)).neg hx
  rwa [neg_add, neg_neg] at this

/-- The periods form a group. -/
def perGroup (s : G) (hx : x * x = 1) : AddSubgroup ℤ where
  carrier := {g | Per s x g}
  zero_mem' := fun e he => by rwa [add_zero]
  add_mem' := fun h h' => h.add h'
  neg_mem' := fun h => h.neg hx

lemma per_of_pow {m : ℤ} (hs : s ^ m = 1) : Per s x m := fun e he => by
  unfold Sol at he ⊢
  rw [neg_add, zpow_add, zpow_add, hs, zpow_neg s m, hs, inv_one, mul_one, mul_one]
  exact he

/-- The least period. -/
lemma exists_period (hx : x * x = 1) {m : ℕ} (m0 : m ≠ 0) (hs : s ^ m = 1) :
    ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ ∀ d : ℤ, Per s x d ↔ (g : ℤ) ∣ d := by
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top _).1 (AddSubgroup.isAddCyclic (perGroup s hx))
  have key : ∀ d : ℤ, Per s x d ↔ (a.natAbs : ℤ) ∣ d := fun d => by
    have : Per s x d ↔ d ∈ perGroup s hx := Iff.rfl
    rw [this, ← ha, AddSubgroup.mem_zmultiples_iff, Int.natAbs_dvd]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have hm : a.natAbs ∣ m := by
    exact_mod_cast (key m).1 (per_of_pow (by rw [zpow_natCast]; exact hs))
  exact ⟨a.natAbs, Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero m0), hm, key⟩

/-- **The classes of the solutions modulo the least period** `g`: a class is given by the prime powers `pᵀ`, `p ∈ P`, that divide
`e - n`; the others divide `e + n`. -/
theorem exists_struct (hx : x * x = 1) {m g : ℕ} (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) (g0 : 0 < g)
    (hg : ∀ d : ℤ, Per s x d ↔ (g : ℤ) ∣ d) : ∃ (P : Finset ℕ) (T : ℕ → ℕ), P.card ≤ kinds g ∧
      (∀ p ∈ P, p.Prime ∧ p ^ T p ∣ g ∧ 2 < p ^ T p) ∧
      (∀ e : ℤ, Sol s x e → ∀ p, ((p ^ T p : ℕ) : ℤ) ∣ e - n ∨ ((p ^ T p : ℕ) : ℤ) ∣ e + n) ∧
      ∀ e f : ℤ, Sol s x e → Sol s x f → (∀ p ∈ P, ((p ^ T p : ℕ) : ℤ) ∣ e - n ↔ ((p ^ T p : ℕ) : ℤ) ∣ f - n) →
        (g : ℤ) ∣ f - e := by
  classical
  obtain ⟨T, t1, t2, t3⟩ := exists_tau hx m0 hs hn
  have com : ∀ d : ℤ, (tau m T : ℤ) ∣ d → Commute (s ^ d) ((x * s * x) ^ d) := by
    rintro _ ⟨k, rfl⟩
    rw [zpow_mul, zpow_mul]; exact (t3.zpow_right _).zpow_left _
  have pg := (hg g).2 dvd_rfl
  let P := m.primeFactors.filter fun p => T p ≠ 0 ∧ p ^ T p ≠ 2 ∧ p ^ T p ∣ g
  have pP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  have hk : P.card ≤ kinds g := by
    have h1 : P.erase 2 ⊆ g.primeFactors.erase 2 := Finset.erase_subset_erase _ fun p hp => by
      obtain ⟨-, h1, -, h3⟩ := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨pP p hp, (dvd_pow_self p h1).trans h3, g0.ne'⟩
    have h2 := Finset.card_le_card h1
    unfold kinds
    by_cases h3 : 2 ∈ P
    · obtain ⟨-, h5, h6, h7⟩ := Finset.mem_filter.1 h3
      have h8 : T 2 ≠ 1 := fun h => h6 (by rw [h, pow_one])
      have h9 : 4 ∣ g := (pow_dvd_pow 2 (by omega : 2 ≤ T 2)).trans h7
      rw [ite_eq_left h9, ← Finset.card_erase_add_one h3]
      omega
    · rw [Finset.erase_eq_of_notMem h3] at h2
      omega
  let cl : ℤ → Finset ℕ := fun e => P.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n
  -- equal classes at one prime
  have at_p : ∀ e f : ℤ, Sol s x e → Sol s x f → ∀ p, (((p ^ T p : ℕ) : ℤ) ∣ e - n ↔ ((p ^ T p : ℕ) : ℤ) ∣ f - n) →
      ((p ^ T p : ℕ) : ℤ) ∣ f - e := by
    intro e f he hf p h
    by_cases h2 : ((p ^ T p : ℕ) : ℤ) ∣ e - n
    · have := dvd_sub (h.1 h2) h2; rwa [show f - n - (e - n) = f - e by ring] at this
    · have h3 := (t2 e he p).resolve_left h2
      have h4 := (t2 f hf p).resolve_left fun h' => h2 (h.2 h')
      have := dvd_sub h4 h3; rwa [show f + n - (e + n) = f - e by ring] at this
  have same : ∀ e f : ℤ, Sol s x e → Sol s x f → cl e = cl f → (g : ℤ) ∣ f - e := by
    intro e f he hf h
    have hf1 := pg f hf
    have hf2 := pg _ hf1
    -- the prime 2
    obtain ⟨f', hf', h2, h3⟩ : ∃ f', Sol s x f' ∧ (g : ℤ) ∣ f' - f ∧ ((2 ^ T 2 : ℕ) : ℤ) ∣ f' - e := by
      by_cases hh : ((2 ^ T 2 : ℕ) : ℤ) ∣ f - e
      · exact ⟨f, hf, by simp, hh⟩
      refine ⟨f + g, hf1, by simp, ?_⟩
      have a1 : ¬ ((2 ^ T 2 : ℕ) : ℤ) ∣ g := fun h4 => by
        by_cases h5 : 2 ∈ P
        · refine hh (at_p e f he hf 2 ?_)
          have := Finset.ext_iff.1 h 2
          simpa only [cl, Finset.mem_filter (s := P), h5, true_and] using this
        · by_cases h6 : T 2 = 0
          · exact hh (by rw [h6]; simp)
          have h7 : ¬ (2 ^ T 2 ≠ 2 ∧ 2 ^ T 2 ∣ g) := fun h7 => h5 (Finset.mem_filter.2
            ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_two, by
              have := (pow_dvd_pow 2 (Nat.one_le_iff_ne_zero.2 h6)).trans (pow_dvd_pow 2 (t1 2))
              rw [pow_one] at this; exact this.trans (Nat.ordProj_dvd m 2), m0⟩, h6, h7⟩)
          have h8 : 2 ^ T 2 = 2 := by
            by_contra h9; exact h7 ⟨h9, by exact_mod_cast h4⟩
          have a1 := t2 e he 2
          have a2 := t2 f hf 2
          rw [h8] at a1 a2 hh
          push_cast at a1 a2 hh
          omega
      by_contra h4
      have b1 := at_p e f he hf 2
      have b2 := at_p e (f + g) he hf1 2
      have b3 := at_p f (f + g) hf hf1 2
      rw [add_sub_cancel_left] at b3
      tauto
    have hdv : (tau m T : ℤ) ∣ f' - e := by
      unfold tau
      rw [Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) fun p hp => ?_
      · exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _
          ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).2 hpq))
      by_cases p2 : p = 2
      · rw [p2]; exact h3
      have pp := Nat.prime_of_mem_primeFactors hp
      -- `p` is odd, so its power divides `g`
      have hpg : ((p ^ T p : ℕ) : ℤ) ∣ g := by
        have co : IsCoprime ((p ^ T p : ℕ) : ℤ) 2 := by
          exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left _ ((Nat.coprime_primes pp Nat.prime_two).2 p2))
        have b1 := at_p f (f + g) hf hf1 p
        have b2 := at_p (f + g) (f + g + g) hf1 hf2 p
        have b3 := at_p f (f + g + g) hf hf2 p
        rw [add_sub_cancel_left] at b1 b2
        rw [show f + (g : ℤ) + g - f = 2 * g by ring] at b3
        have b4 : ((p ^ T p : ℕ) : ℤ) ∣ 2 * g → ((p ^ T p : ℕ) : ℤ) ∣ g := co.dvd_of_dvd_mul_left
        tauto
      have h4 : ((p ^ T p : ℕ) : ℤ) ∣ f - e := by
        by_cases h6 : T p = 0
        · rw [h6]; simp
        have h5 : p ∈ P := Finset.mem_filter.2 ⟨hp, h6, fun h7 => p2 (by
          have h3 : p ∣ 2 := by rw [← h7]; exact dvd_pow_self p h6
          exact (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h3), by exact_mod_cast hpg⟩
        refine at_p e f he hf p ?_
        have := Finset.ext_iff.1 h p
        simpa only [cl, Finset.mem_filter (s := P), h5, true_and] using this
      have := (hpg.trans h2).add h4
      rwa [sub_add_sub_cancel] at this
    have h5 : Per s x (f' - e) := fun _ h => shift_all hx he (by rwa [add_sub_cancel]) (com _ hdv) h
    have := dvd_sub ((hg _).1 h5) h2
    rwa [show f' - e - (f' - f) = f - e by ring] at this
  refine ⟨P, T, hk, fun p hp => ?_, t2, fun e f he hf h => same e f he hf (Finset.filter_congr h)⟩
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hp
  have := Nat.one_lt_pow h1 (pP p hp).one_lt
  exact ⟨pP p hp, h3, by omega⟩

/-- **The number of classes of solutions modulo the least period** `g` is at most `2 ^ kinds g`. -/
theorem card_classes (hx : x * x = 1) {m g : ℕ} (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) (g0 : 0 < g)
    (hg : ∀ d : ℤ, Per s x d ↔ (g : ℤ) ∣ d) (S : Finset ℤ) (hS : ∀ e ∈ S, Sol s x e)
    (hd : ∀ e ∈ S, ∀ f ∈ S, (g : ℤ) ∣ f - e → e = f) : S.card ≤ 2 ^ kinds g := by
  classical
  obtain ⟨P, T, hk, -, -, same⟩ := exists_struct hx m0 hs hn g0 hg
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos hk)
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun e => P.filter fun p => ((p ^ T p : ℕ) : ℤ) ∣ e - n)
    (fun e _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
    fun e he f hf h => hd e he f hf (same e f (hS e he) (hS f hf) fun p hp => ?_)
  have := Finset.ext_iff.1 h p
  simpa only [Finset.mem_filter (s := P), hp, true_and] using this

/-- **The number of solutions** modulo `m`: at most `2 ^ kinds g · m/g`, where `g` is the least period. -/
theorem card_sol (hx : x * x = 1) {m g : ℕ} (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) (g0 : 0 < g) (gm : g ∣ m)
    (hg : ∀ d : ℤ, Per s x d ↔ (g : ℤ) ∣ d) (F : Finset ℕ) (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) :
    F.card ≤ 2 ^ kinds g * (m / g) := by
  classical
  have hmod : ∀ e : ℕ, Sol s x (e : ℤ) → Sol s x ((e % g : ℕ) : ℤ) := fun e he => by
    have := (hg (-(g * (e / g : ℕ)))).2 (Dvd.intro _ rfl |>.neg_right) _ he
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod e g)
    rw [Nat.cast_add, Nat.cast_mul] at h
    rwa [show (e : ℤ) + -(g * (e / g : ℕ)) = ((e % g : ℕ) : ℤ) by linear_combination -h] at this
  have h1 := card_classes hx m0 hs hn g0 hg ((F.image (· % g)).image Nat.cast) (fun e he => by
      obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨e, h2, rfl⟩ := Finset.mem_image.1 h1
      exact hmod _ (hF e h2).2) fun e he f hf h => by
    obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨_, h1, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h1
    have a1 := Nat.mod_lt e g0
    have a2 := Nat.mod_lt f g0
    have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    omega
  rw [Finset.card_image_of_injective _ Nat.cast_injective] at h1
  have h2 : F.card ≤ (F.image (· % g) ×ˢ Finset.range (m / g)).card := by
    refine Finset.card_le_card_of_injOn (fun e => (e % g, e / g)) (fun e he => ?_) fun e _ f _ h => ?_
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ he,
        Finset.mem_range.2 (Nat.div_lt_div_of_lt_of_dvd gm (hF e he).1)⟩)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← Nat.div_add_mod e g, ← Nat.div_add_mod f g, h1, h2]
  rw [Finset.card_product, Finset.card_range] at h2
  exact h2.trans (Nat.mul_le_mul_right _ h1)

end

end ReflShift
