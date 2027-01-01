import ReflShift.Alg
import ReflChain.Count

/-! The number of solutions against `m`, if every positive pure number is at least `T`. Here `g` is the least period; it is pure, so
`T ≤ g`. All positive pure numbers below `g` are in `[T, g)`, and there is at most one in each class modulo `τ`, `τ ∣ g`. -/

namespace ReflShift

open ReflDense (Sol)
open ReflEv (kinds)
open Finset

/-- The number of classes `2y` modulo `τ` that can occur, with `2c` a constant. -/
def cnt (g T τ c : ℕ) : ℕ := ((range (τ / 2)).filter fun y => (y = 0 ∨ T + τ ≤ g + 2 * y) ∧ τ ∣ 2 * y * (2 * y + 2 * c)).card

lemma cnt_mono {g T T' τ c : ℕ} (h : T ≤ T') : cnt g T' τ c ≤ cnt g T τ c :=
  card_le_card fun y hy => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, h2.imp_right fun h => by omega, h3⟩

lemma prod_dvd_nat {P : Finset ℕ} {f : ℕ → ℕ} {z : ℕ} (h : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime (f p) (f q))
    (h1 : ∀ p ∈ P, f p ∣ z) : ∏ p ∈ P, f p ∣ z := by
  have : ((∏ p ∈ P, f p : ℕ) : ℤ) ∣ z := by
    rw [Nat.cast_prod]
    exact Finset.prod_dvd_of_coprime (fun p hp q hq hpq => Nat.isCoprime_iff_coprime.2 (h p hp q hq hpq))
      fun p hp => Int.natCast_dvd_natCast.2 (h1 p hp)
  exact_mod_cast this

section
variable {G : Type*} [Group G] {s x : G}

theorem info (hx : x * x = 1) {m g : ℕ} (m0 : m ≠ 0) (hs : s ^ m = 1) {n : ℤ} (hn : Sol s x n) (g0 : 0 < g) (gm : g ∣ m)
    (hg : ∀ d : ℤ, Per s x d ↔ (g : ℤ) ∣ d) {T : ℕ} (hT : ∀ e : ℤ, Sol s x e → 0 < e + n → T ≤ e + n)
    (hev : ∀ e : ℤ, Sol s x e → Even (e + n)) (F : Finset ℕ) (hF : ∀ e ∈ F, e < m ∧ Sol s x (e : ℤ)) :
    T ≤ g ∧ ∃ τ c N : ℕ, 0 < τ ∧ 2 ∣ τ ∧ τ ∣ g ∧ c < τ / 2 ∧ F.card ≤ N * (m / g) ∧ N ≤ 2 ^ kinds τ ∧ N ≤ cnt g T τ c := by
  classical
  have gz : (0 : ℤ) < g := by exact_mod_cast g0
  have pg := (hg g).2 dvd_rfl
  have hg1 := pg _ (hn.neg hx)
  have g2 : 2 ∣ g := by
    have := hev _ hg1
    rw [show -n + (g : ℤ) + n = g by ring] at this
    exact_mod_cast this.two_dvd
  have hTg : T ≤ g := by
    have := hT _ hg1 (by omega)
    omega
  refine ⟨hTg, ?_⟩
  obtain ⟨P, t, hP, hq, two, same⟩ := exists_struct hx m0 hs hn g0 hg
  set π := ∏ p ∈ P, p ^ t p with hπ
  set τ := Nat.lcm 2 π with hτ
  have cop : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Nat.Coprime (p ^ t p) (p' ^ t p') := fun p hp p' hp' h =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hq p hp).1 (hq p' hp').1).2 h)
  have πg : π ∣ g := prod_dvd_nat cop fun p hp => (hq p hp).2.1
  have τg : τ ∣ g := Nat.lcm_dvd g2 πg
  have τ0 : 0 < τ := Nat.pos_of_dvd_of_pos τg g0
  have τz : (0 : ℤ) < τ := by exact_mod_cast τ0
  have τ2 : 2 ∣ τ := Nat.dvd_lcm_left _ _
  have qτ : ∀ p ∈ P, p ^ t p ∣ τ := fun p hp => (Finset.dvd_prod_of_mem (fun p => p ^ t p) hp).trans (Nat.dvd_lcm_right _ _)
  have hk : P.card ≤ kinds τ := by
    have t0 : ∀ p ∈ P, t p ≠ 0 := fun p hp h => by have := (hq p hp).2.2; rw [h, pow_zero] at this; omega
    have h1 : P.erase 2 ⊆ τ.primeFactors.erase 2 := Finset.erase_subset_erase _ fun p hp =>
      Nat.mem_primeFactors.2 ⟨(hq p hp).1, (dvd_pow_self p (t0 p hp)).trans (qτ p hp), τ0.ne'⟩
    have h2 := Finset.card_le_card h1
    unfold kinds
    by_cases h3 : 2 ∈ P
    · have h8 : t 2 ≠ 1 := fun h => by have := (hq 2 h3).2.2; rw [h, pow_one] at this; omega
      have h9 : 4 ∣ τ := (pow_dvd_pow 2 (by have := t0 2 h3; omega : 2 ≤ t 2)).trans (qτ 2 h3)
      rw [ite_eq_left h9, ← Finset.card_erase_add_one h3]
      omega
    · rw [Finset.erase_eq_of_notMem h3] at h2
      omega
  -- the residues
  let ρ : ℕ → ℕ := fun e => (((e : ℤ) + n) % g).toNat
  have hρ : ∀ e, (ρ e : ℤ) = ((e : ℤ) + n) % g := fun e => Int.toNat_of_nonneg (Int.emod_nonneg _ gz.ne')
  have hρ1 : ∀ e, ∃ k : ℤ, (ρ e : ℤ) = e + n + g * k := fun e => ⟨-(((e : ℤ) + n) / g), by
    have := Int.emod_add_mul_ediv ((e : ℤ) + n) g; rw [hρ]; linear_combination this⟩
  have hρ2 : ∀ e, ρ e < g := fun e => by
    have := Int.emod_lt_of_pos ((e : ℤ) + n) gz; rw [← hρ] at this; exact_mod_cast this
  set R := F.image ρ with hR
  -- a residue is a pure number
  have sol : ∀ r ∈ R, Sol s x (r - n) := fun r hr => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    obtain ⟨k, hk⟩ := hρ1 e
    have := (hg (g * k)).2 (Dvd.intro _ rfl) _ (hF e he).2
    rwa [show (ρ e : ℤ) - n = e + g * k by rw [hk]; ring]
  have hr1 : ∀ r ∈ R, r < g ∧ Even r ∧ (r = 0 ∨ T ≤ r) := fun r hr => by
    have h1 := hev _ (sol r hr)
    rw [sub_add_cancel] at h1
    refine ⟨?_, by exact_mod_cast h1, ?_⟩
    · obtain ⟨e, -, rfl⟩ := mem_image.1 hr; exact hρ2 e
    · rcases Nat.eq_zero_or_pos r with h | h
      · exact Or.inl h
      · have := hT _ (sol r hr) (by omega)
        rw [sub_add_cancel] at this; exact Or.inr (by exact_mod_cast this)
  have inj : ∀ r ∈ R, ∀ r' ∈ R, (∀ p ∈ P, p ^ t p ∣ r ↔ p ^ t p ∣ r') → r = r' := fun r hr r' hr' h => by
    have h1 := same _ _ ((sol r hr).neg hx) ((sol r' hr').neg hx) fun p hp => by
      have e : ∀ y : ℕ, ((p ^ t p : ℕ) : ℤ) ∣ -((y : ℤ) - n) - n ↔ p ^ t p ∣ y := fun y => by
        rw [show -((y : ℤ) - n) - n = -(y : ℤ) by ring, dvd_neg]; exact Int.natCast_dvd_natCast
      rw [e, e]; exact h p hp
    have a1 := (hr1 r hr).1
    have a2 := (hr1 r' hr').1
    have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
    omega
  -- the constant
  set c₂ := ((-2 * n) % τ).toNat with hc₂
  have c1 : (c₂ : ℤ) = (-2 * n) % τ := Int.toNat_of_nonneg (Int.emod_nonneg _ τz.ne')
  have c2 : c₂ < τ := by have := Int.emod_lt_of_pos (-2 * n) τz; rw [← c1] at this; exact_mod_cast this
  have c3 := Int.emod_add_mul_ediv (-2 * n) τ
  rw [← c1] at c3
  obtain ⟨u, hu⟩ := τ2
  have c4 : c₂ = 2 * (c₂ / 2) := by
    have : (c₂ : ℤ) = 2 * (-n - u * (-2 * n / τ)) := by
      have hu' : (τ : ℤ) = 2 * u := by exact_mod_cast hu
      generalize (-2 * n) / (τ : ℤ) = w at c3 ⊢
      rw [hu'] at c3; linear_combination c3
    omega
  refine ⟨τ, c₂ / 2, R.card, τ0, ⟨u, hu⟩, τg, by omega, ?_, ?_, ?_⟩
  · have h2 : F.card ≤ (R ×ˢ Finset.range (m / g)).card := by
      refine Finset.card_le_card_of_injOn (fun e => (ρ e, e / g)) (fun e he => ?_) fun e _ f _ h => ?_
      · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ he,
          Finset.mem_range.2 (Nat.div_lt_div_of_lt_of_dvd gm (hF e he).1)⟩)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨k, hk⟩ := hρ1 e
        obtain ⟨k', hk'⟩ := hρ1 f
        have a1 := Nat.div_add_mod e g
        have a2 := Nat.div_add_mod f g
        have a3 := Nat.mod_lt e g0
        have a4 := Nat.mod_lt f g0
        rw [h1] at hk
        have h5 : (g : ℤ) ∣ (e : ℤ) - f := ⟨k' - k, by linear_combination hk' - hk⟩
        rw [h2] at a1
        have := Int.eq_zero_of_abs_lt_dvd h5 (by rw [abs_lt]; constructor <;> omega)
        omega
    rwa [Finset.card_product, Finset.card_range] at h2
  · refine le_trans ?_ (Nat.pow_le_pow_right two_pos hk)
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun e => P.filter fun p => p ^ t p ∣ e)
      (fun e _ => Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
      fun e he f hf h => inj e he f hf fun p hp => ?_
    have := Finset.ext_iff.1 h p
    simpa only [Finset.mem_filter (s := P), hp, true_and] using this
  · refine Finset.card_le_card_of_injOn (fun r => r % τ / 2) (fun r hr => ?_) fun r hr r' hr' h => ?_
    · obtain ⟨b1, b2, b3⟩ := hr1 r hr
      have e1 := Nat.div_add_mod r τ
      have e2 := Nat.mod_lt r τ0
      obtain ⟨k, hk⟩ := τg
      have e3 : r % τ = 2 * (r % τ / 2) := by
        obtain ⟨w, hw⟩ := b2
        have : (r % τ) % 2 = r % 2 := Nat.mod_mod_of_dvd r ⟨u, hu⟩
        omega
      have e4 : r / τ + 1 ≤ k := Nat.div_lt_of_lt_mul (by rw [← hk]; exact b1)
      have e5 := Nat.mul_le_mul_left τ e4
      rw [mul_add, mul_one, ← hk] at e5
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by change r % τ / 2 < _; omega), ?_, ?_⟩)
      · change r % τ / 2 = 0 ∨ T + τ ≤ g + 2 * (r % τ / 2)
        rcases b3 with h | h
        · left; rw [h, Nat.zero_mod]
        · right; omega
      · change τ ∣ 2 * (r % τ / 2) * (2 * (r % τ / 2) + 2 * (c₂ / 2))
        rw [← e3, ← c4]
        have key : (τ : ℤ) ∣ r * (r + c₂) := by
          have hb : (τ : ℤ) ∣ r * (r - 2 * n) := by
            have h5 := sol r hr
            have h6 : ((Nat.lcm 2 π : ℕ) : ℤ) ∣ r * (r - 2 * n) := by
              rw [Int.natCast_dvd]
              refine Nat.lcm_dvd ?_ (prod_dvd_nat cop fun p hp => ?_)
              · rw [← Int.natCast_dvd]
                exact Dvd.dvd.mul_right (by exact_mod_cast b2.two_dvd) _
              · rw [← Int.natCast_dvd]
                rcases two _ h5 p with h7 | h7
                · rw [show (r : ℤ) - n - n = r - 2 * n by ring] at h7; exact h7.mul_left _
                · rw [sub_add_cancel] at h7; exact h7.mul_right _
            exact h6
          have : (r : ℤ) * (r + c₂) = r * (r - 2 * n) + τ * (-(r * (-2 * n / τ))) := by linear_combination (r : ℤ) * c3
          rw [this]; exact dvd_add hb (Dvd.intro _ rfl)
        have key' : τ ∣ r * (r + c₂) := by exact_mod_cast key
        refine (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.trans ?_ (Nat.modEq_zero_iff_dvd.2 key')))
        exact (Nat.mod_modEq r τ).mul ((Nat.mod_modEq r τ).add_right _)
    · have hm : ∀ r ∈ R, r % τ = 2 * (r % τ / 2) := fun r hr => by
        obtain ⟨w, hw⟩ := (hr1 r hr).2.1
        have : (r % τ) % 2 = r % 2 := Nat.mod_mod_of_dvd r ⟨u, hu⟩
        omega
      have h : r % τ / 2 = r' % τ / 2 := h
      have h1 : r % τ = r' % τ := by rw [hm r hr, hm r' hr', h]
      exact inj r hr r' hr' fun p hp => by
        rw [← Nat.dvd_mod_iff (qτ p hp), h1, Nat.dvd_mod_iff (qτ p hp)]

end

/-! ### The numbers -/

lemma list3 : ∀ τ < 384, 2 ∣ τ → kinds τ = 3 → τ ∈ ([60, 84, 120, 132, 140, 156, 168, 180, 204, 210, 220, 228, 240, 252, 260, 264, 276,
    280, 300, 308, 312, 330, 336, 340, 348, 360, 364, 372, 380] : List ℕ) := by decide +kernel

end ReflShift
