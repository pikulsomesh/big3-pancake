import Order3.Sign

/-! Theorem U: a component with sites of one kind only does not exist when `|ac|` is odd. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Comp'
variable {T : Trio G} {K : Finset G} (C : Comp T.zig K)
variable {d : G} {ε : ℤ} {r : ℕ} (hd : T.zig.ψ d ∈ K)
include C hd

lemma no_pure (hodd : Odd (orderOf (T.a * T.c))) (B : T.Base d ε) (R : Trio.Ret T d r)
    (hpure : ∀ i : ℤ, T.t ^ i * T.zig.ψ (d * T.b) ∉ K) : False := by
  classical
  have hr2 : r % 2 = 0 := by
    by_contra h
    obtain ⟨i, hi⟩ := turn_odd C hd B R (by omega)
    exact hpure i hi
  obtain ⟨e, he0, hek, hS⟩ := exists_gen C
  have he : e % 2 = 1 := by
    obtain ⟨n, hn, h1⟩ := odd_stab C hd hodd B R hr2
    have h2 : e ∣ n := by exact_mod_cast (hS _ _ hd).1 h1
    exact Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hn) h2)
  obtain ⟨m, h, hm, hh, hmh, hr4⟩ := R.even hodd B hr2
  obtain ⟨hturn, hwK⟩ := turn_even C hd B R hm
  obtain ⟨w, hw⟩ : ∃ w, w = ε - m := ⟨_, rfl⟩
  rw [← hw] at hturn hwK
  have hew : (e : ℤ) ∣ w := (hS w _ hd).1 (hwK _ hd)
  have h4 := R.four B
  obtain ⟨γ, hγ⟩ := hek
  have hk0 : 0 < orderOf T.t := orderOf_pos _
  have hγ0 : 0 < γ := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have jτ : Function.Injective T.zig.τ := fun _ _ => T.zig.t_inj
  have jα : Function.Injective T.zig.α := fun _ _ => T.zig.a_inj
  have jφ : Function.Injective T.zig.φ := fun _ _ => T.zig.φ_inj
  -- the sites of `K`
  have hsite : ∀ g ∈ K, T.zig.α g ∉ T.zig.V ↔ ∃ i : ℤ, (e : ℤ) ∣ i ∧ g = T.t ^ i * T.zig.ψ d := by
    intro g hg
    have hgC := T.zig.mem_V.1 (C.sub hg)
    rw [Zig.mem_V, not_not]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := T.site_kind hgC h
      have : g = T.t ^ i * T.zig.ψ d ∨ g = T.t ^ i * T.zig.ψ (d * T.b) := by
        rcases B with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rw [one_mul]; exact hi.imp And.left And.left
        · rw [T.b2]; exact (hi.imp And.left And.left).symm
      rcases this with rfl | rfl
      · exact ⟨i, (hS i _ hd).1 hg, rfl⟩
      · exact absurd hg (hpure i)
    · rintro ⟨i, -, rfl⟩
      exact (T.zig.site_iff hgC).2 ⟨_, T.D_t B.mem, (T.ψ_t i d).symm⟩
  -- the runs and the rest
  let lo : G → Prop := fun g => ∃ i : ℤ, ∃ j : ℕ, (e : ℤ) ∣ i ∧ 1 ≤ j ∧ j + 3 ≤ r ∧
    g = T.t ^ i * T.zig.ψ^[j] d
  have hloK : ∀ g, lo g → g ∈ K := by
    rintro _ ⟨i, j, h0, h1, h2, rfl⟩
    have := run C hd R h1 h2
    exact (hS i _ this).2 h0
  let L := K.filter lo
  let F := K.filter fun g => ¬ lo g
  have mL : ∀ g, g ∈ L ↔ lo g := fun g => by
    simp only [L, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hloK g h, h⟩⟩
  have hFa : ∀ g ∈ F, T.zig.α g ∈ K := by
    intro g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    refine C.cl g hg ?_
    by_contra h
    obtain ⟨i, hi, rfl⟩ := (hsite g hg).1 h
    exact hl ⟨i, 1, hi, le_rfl, by omega, rfl⟩
  have hFx : ∀ g ∈ F, T.zig.φ g ∈ F := by
    intro g hg
    have h1 := hFa g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    refine Finset.mem_filter.2 ⟨C.tc _ h1, ?_⟩
    rintro ⟨i, j, h0, h2, h3, h5⟩
    have h6 : g = T.t ^ i * T.zig.ψ^[j + 1] d := by
      rw [← T.zig.ψφ g, h5, T.ψ_t, Function.iterate_succ_apply']
    by_cases h7 : j + 4 ≤ r
    · exact hl ⟨i, j + 1, h0, by omega, by omega, h6⟩
    · apply T.zig.mem_V.1 (C.sub hg)
      rw [h6, T.C_t]
      refine ⟨_, R.mem, Or.inr (Or.inr ?_)⟩
      rw [show r = j + 1 + 1 + 1 by omega, T.φψs, T.φψs]
  let I := K.filter fun g => T.zig.α g ∈ K
  have hIa : ∀ g ∈ I, T.zig.α g ∈ I := fun g hg => by
    simp only [I, Finset.mem_filter, T.zig.aa] at hg ⊢; exact hg.symm
  let τ := pm K T.zig.τ jτ C.tc
  let α := pm I T.zig.α jα hIa
  let φ := pm F T.zig.φ jφ hFx
  have sτ : Equiv.Perm.sign τ = 1 := cube_one (by
    rw [← map_pow]
    have : τ ^ 3 = 1 := by
      ext g
      by_cases hg : g ∈ K
      · exact ((pm_pow jτ C.tc 3).1 g hg).1.trans (T.zig.ttt g)
      · exact (pm_pow jτ C.tc 3).2 g hg
    rw [this, map_one])
  obtain ⟨hI2, sα⟩ := pm_sign jα hIa 1 rfl (fun g _ => T.zig.a1 g)
    (fun g _ => T.zig.aa g)
  obtain ⟨hF2, sφ⟩ := pm_sign jφ hFx (orderOf (T.a * T.c))
    (Nat.odd_iff.1 hodd) (fun g _ h => by
      have h1 := congrArg T.χ h
      rw [T.x_φi, hodd.neg_one_pow] at h1
      rcases T.x1 g with h2 | h2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide))
    (fun g _ => by rw [mul_comm]; exact T.φ_period g)
  let ψ := τ * α * φ⁻¹
  have hψF : ∀ g ∈ L, φ⁻¹ g = g := by
    intro g hg
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (pm_out jφ hFx fun h => (Finset.mem_filter.1 h).2 ((mL g).1 hg)).symm
  have p1 : ∀ (i : ℤ) (j : ℕ), (e : ℤ) ∣ i → 1 ≤ j → j + 4 ≤ r →
      ψ (T.t ^ i * T.zig.ψ^[j + 1] d) = T.t ^ i * T.zig.ψ^[j] d := by
    intro i j h0 h1 h2
    have e1 : T.zig.φ (T.t ^ i * T.zig.ψ^[j + 1] d) = T.t ^ i * T.zig.ψ^[j] d := by
      rw [T.φ_t, T.φψs]
    have hl : lo (T.t ^ i * T.zig.ψ^[j + 1] d) := ⟨i, j + 1, h0, by omega, by omega, rfl⟩
    have hk := hloK _ hl
    have hk' := hloK (T.t ^ i * T.zig.ψ^[j] d) ⟨i, j, h0, h1, by omega, rfl⟩
    have hga : T.zig.α (T.t ^ i * T.zig.ψ^[j + 1] d) ∈ K := by
      rw [← e1, Zig.φ, T.zig.TC_iff C.tc] at hk'; exact hk'
    change τ (α (φ⁻¹ _)) = _
    rw [hψF _ ((mL _).2 hl), pm_in jα hIa (Finset.mem_filter.2 ⟨hk, hga⟩), pm_in jτ C.tc hga]
    exact e1
  have p2 : ∀ i : ℤ, (e : ℤ) ∣ i →
      ψ (T.t ^ i * T.zig.ψ^[1] d) = T.t ^ (i + w) * T.zig.ψ^[r - 3] d := by
    intro i h0
    have hl : lo (T.t ^ i * T.zig.ψ^[1] d) := ⟨i, 1, h0, le_rfl, by omega, rfl⟩
    have hk := hloK _ hl
    have hga : T.t ^ i * T.zig.ψ^[1] d ∉ I := fun h =>
      (hsite _ hk).2 ⟨i, h0, rfl⟩ (C.sub (Finset.mem_filter.1 h).2)
    change τ (α (φ⁻¹ _)) = _
    rw [hψF _ ((mL _).2 hl), pm_out jα hIa hga, pm_in jτ C.tc hk, Trio.zτ, T.tau_t, ← Trio.zτ]
    change T.t ^ i * T.zig.τ (T.zig.ψ d) = _
    rw [hturn, T.ttL]
  have p3 : ∀ g, g ∉ L → ψ g = g := by
    intro g hg
    change τ (α (φ⁻¹ g)) = g
    by_cases hF : g ∈ F
    · obtain ⟨h, hh⟩ : ∃ h, h = φ⁻¹ g := ⟨_, rfl⟩
      have h1 : φ h = g := by rw [hh]; simp
      have h2 : h ∈ F := by
        by_contra hn
        rw [show φ h = h from pm_out jφ hFx hn] at h1
        exact hn (h1 ▸ hF)
      rw [show φ h = T.zig.φ h from pm_in jφ hFx h2] at h1
      have h3 := hFa h h2
      rw [← hh, pm_in jα hIa (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h2).1, h3⟩),
        pm_in jτ C.tc h3]
      exact h1
    · have hK : g ∉ K := fun h => by
        by_cases hl : lo g
        · exact hg ((mL g).2 hl)
        · exact hF (Finset.mem_filter.2 ⟨h, hl⟩)
      have h1 : φ⁻¹ g = g := by
        rw [Equiv.Perm.inv_eq_iff_eq]; exact (pm_out jφ hFx hF).symm
      rw [h1, pm_out jα hIa fun h => hK (Finset.mem_filter.1 h).1, pm_out jτ C.tc hK]
  -- once round the run: a translation on `L`
  let σ := ψ ^ (r - 3)
  have q1 : ∀ (i : ℤ), (e : ℤ) ∣ i → ∀ n j : ℕ, 1 ≤ j → j + n + 3 ≤ r →
      (ψ ^ n) (T.t ^ i * T.zig.ψ^[j + n] d) = T.t ^ i * T.zig.ψ^[j] d := by
    intro i h0 n
    induction n with
    | zero => intro j _ _; rfl
    | succ n ih =>
      intro j h1 h2
      rw [pow_succ, Equiv.Perm.mul_apply, ← add_assoc, p1 i _ h0 (by omega) (by omega)]
      exact ih j h1 (by omega)
  have hσ : ∀ g ∈ L, σ g = T.t ^ w * g := by
    intro g hg
    obtain ⟨i, j, h0, h1, h2, rfl⟩ := (mL g).1 hg
    have e1 : ψ ^ (r - 3) = ψ ^ (r - 3 - j) * (ψ * ψ ^ (j - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    change (ψ ^ (r - 3)) _ = _
    rw [e1, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have e2 := q1 i h0 (j - 1) 1 le_rfl (by omega)
    rw [show 1 + (j - 1) = j by omega] at e2
    have e3 := q1 (i + w) (dvd_add h0 hew) (r - 3 - j) j h1 (by omega)
    rw [show j + (r - 3 - j) = r - 3 by omega] at e3
    rw [e2, p2 i h0, e3, T.ttL, add_comm]
  have hLt : ∀ g ∈ L, T.t ^ w * g ∈ L := by
    intro g hg
    obtain ⟨i, j, h0, h1, h2, rfl⟩ := (mL g).1 hg
    exact (mL _).2 ⟨w + i, j, dvd_add hew h0, h1, h2, T.ttL _ _ _⟩
  have hσo : ∀ g ∉ L, σ g = g := fun g hg => Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (p3 g hg) _
  have hσn : ∀ n : ℕ, (∀ g ∈ L, (σ ^ n) g = (T.t ^ w) ^ n * g ∧ (T.t ^ w) ^ n * g ∈ L) ∧
      ∀ g ∉ L, (σ ^ n) g = g := by
    intro n
    refine ⟨?_, fun g hg => Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (hσo g hg) _⟩
    induction n with
    | zero => intro g hg; simpa using hg
    | succ n ih =>
      intro g hg
      obtain ⟨h1, h2⟩ := ih g hg
      rw [pow_succ', Equiv.Perm.mul_apply, h1, hσ _ h2, pow_succ', mul_assoc]
      exact ⟨rfl, hLt _ h2⟩
  have hσ1 : ∀ n : ℕ, (T.t ^ w) ^ n = 1 → σ ^ n = 1 := by
    intro n hn
    ext g
    by_cases hg : g ∈ L
    · rw [((hσn n).1 g hg).1, hn, one_mul]; rfl
    · rw [(hσn n).2 g hg]; rfl
  -- the numbers
  have hmod : ∀ i : ℤ, (e : ℤ) ∣ i → ∃ n < γ, T.t ^ i = T.t ^ ((e * n : ℕ) : ℤ) := by
    rintro _ ⟨q, rfl⟩
    have g0 : (0 : ℤ) < γ := by exact_mod_cast hγ0
    have h1 := Int.emod_nonneg q g0.ne'
    have h2 := Int.emod_lt_of_pos q g0
    refine ⟨(q % γ).toNat, by omega, ?_⟩
    rw [← zpow_mod_orderOf, ← zpow_mod_orderOf _ ((e * (q % γ).toNat : ℕ) : ℤ), hγ]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg h1, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast he0),
      Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast he0), Int.emod_emod_of_dvd _ dvd_rfl]
  have hinj : ∀ n < γ, ∀ m < γ, T.t ^ ((e * n : ℕ) : ℤ) = T.t ^ ((e * m : ℕ) : ℤ) → n = m := by
    intro n hn m hm h
    rw [zpow_natCast, zpow_natCast] at h
    have := pow_injOn_Iio_orderOf (by rw [hγ]; exact Nat.mul_lt_mul_of_pos_left hn he0)
      (by rw [hγ]; exact Nat.mul_lt_mul_of_pos_left hm he0) h
    exact Nat.eq_of_mul_eq_mul_left he0 this
  have hγs : (T.zig.sites K).card = γ := by
    have : T.zig.sites K = (Finset.range γ).image
        fun n => T.t ^ ((e * n : ℕ) : ℤ) * T.zig.ψ d := by
      ext g
      simp only [Zig.sites, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi, rfl⟩ := (hsite g h1).1 h2
        obtain ⟨n, hn, e⟩ := hmod i hi
        exact ⟨n, hn, by rw [e]⟩
      · rintro ⟨n, hn, rfl⟩
        have h0 : (e : ℤ) ∣ ((e * n : ℕ) : ℤ) := ⟨n, by push_cast; rfl⟩
        have h1 := (hS _ _ hd).2 h0
        exact ⟨h1, (hsite _ h1).2 ⟨_, h0, rfl⟩⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_range]
    intro n hn m hm h
    exact hinj n (by simpa using hn) m (by simpa using hm) (mul_right_cancel h)
  have hL : L.card = γ * (r - 3) := by
    have : L = (Finset.range γ ×ˢ Finset.range (r - 3)).image
        fun q => T.t ^ ((e * q.1 : ℕ) : ℤ) * T.zig.ψ^[q.2 + 1] d := by
      ext g
      rw [mL]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      constructor
      · rintro ⟨i, j, h0, h1, h2, rfl⟩
        obtain ⟨n, hn, e⟩ := hmod i h0
        exact ⟨n, j - 1, ⟨hn, by omega⟩, by rw [e, Nat.sub_add_cancel h1]⟩
      · rintro ⟨n, j, ⟨h1, h2⟩, rfl⟩
        exact ⟨_, j + 1, ⟨n, by push_cast; rfl⟩, by omega, by omega, rfl⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    have key : ∀ (n m : ℤ) (j l : ℕ), l < r - 3 → j ≤ l →
        T.t ^ n * T.zig.ψ^[j + 1] d = T.t ^ m * T.zig.ψ^[l + 1] d → j = l := by
      intro n m j l h2 h3 e1
      by_contra hne
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h3
      refine R.min c (by omega) (by omega) ?_
      have e2 := congrArg (T.zig.φ^[j + 1]) e1
      have e3 : ∀ (n : ℤ) (q : ℕ) (g : G), T.zig.φ^[q] (T.t ^ n * g) = T.t ^ n * T.zig.φ^[q] g := by
        intro n q
        induction q with
        | zero => intro g; rfl
        | succ q ih => intro g; rw [Function.iterate_succ_apply, T.φ_t, ih]; rfl
      rw [e3, e3, T.φψi, show j + c + 1 = (j + 1) + c by ring,
        Function.iterate_add_apply T.zig.ψ, T.φψi] at e2
      have e4 : T.zig.ψ^[c] d = T.t ^ (-m + n) * d := by
        rw [← T.ttL, e2, T.ttL, neg_add_cancel, zpow_zero, one_mul]
      rw [e4]; exact T.D_t B.mem
    rintro ⟨n, j⟩ h1 ⟨m, l⟩ h2 e1
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at h1 h2 e1
    have hjl : j = l := by
      rcases le_total j l with h | h
      · exact key _ _ j l h2.2 h e1
      · exact (key _ _ l j h1.2 h e1.symm).symm
    subst hjl
    rw [hinj n h1.1 m h2.1 (mul_right_cancel e1)]
  -- the sign of `ψ`
  have sψ : Equiv.Perm.sign ψ = (-1) ^ (γ + 1) := by
    have e1 : Equiv.Perm.sign σ = Equiv.Perm.sign ψ := by
      change Equiv.Perm.sign (ψ ^ (r - 3)) = _
      rw [map_pow, Int.units_pow_eq_pow_mod_two, show (r - 3) % 2 = 1 by omega, pow_one]
    rw [← e1]
    have e2 : (T.t ^ w) ^ γ = 1 := by
      obtain ⟨q, hq⟩ := hew
      rw [← zpow_natCast, ← zpow_mul, hq, show (e : ℤ) * q * γ = ((e * γ : ℕ) : ℤ) * q by
        push_cast; ring, zpow_mul, ← hγ, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    rcases Nat.mod_two_eq_zero_or_one γ with hγ2 | hγ2
    · obtain ⟨n, hn⟩ : ∃ n, n = orderOf (T.t ^ w) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : n ∣ γ := hn ▸ orderOf_dvd_of_pow_eq_one e2
      have hn0 : 0 < n := hn ▸ orderOf_pos _
      have e3 : T.t ^ (h * n) = 1 := by
        have h1 : (T.t ^ w) ^ (h * n) = 1 := by
          rw [mul_comm, pow_mul, hn, pow_orderOf_eq_one, one_pow]
        have h2 : (T.t ^ w) ^ h = T.t ^ (ε * h) := by
          rw [← zpow_natCast, ← zpow_mul, hw, sub_mul, zpow_sub, hmh, inv_one, mul_one]
        rw [pow_mul, h2, ← zpow_natCast, ← zpow_mul] at h1
        rcases B with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rw [one_mul] at h1; exact_mod_cast h1
        · rw [neg_one_mul, neg_mul, zpow_neg, inv_eq_one] at h1; exact_mod_cast h1
      have e4 := orderOf_dvd_of_pow_eq_one e3
      rw [hγ, hq, show e * (n * q) = e * q * n by ring] at e4
      have e5 := Nat.dvd_of_mul_dvd_mul_right hn0 e4
      have hq2 : q % 2 = 1 := Nat.odd_iff.1
        (Odd.of_dvd_nat (Nat.odd_iff.2 hh) ((Dvd.intro_left e rfl).trans e5))
      have hn2 : n % 2 = 0 := by
        rw [hq, Nat.mul_mod, hq2] at hγ2; omega
      have hsup : σ.support = L := by
        ext g
        rw [Equiv.Perm.mem_support]
        refine ⟨fun h => by by_contra hn; exact h (hσo g hn), fun hg h => ?_⟩
        rw [hσ g hg, mul_eq_right] at h
        rw [h, orderOf_one] at hn
        omega
      rw [sign_regular (σ := σ) (n := n) (q := q * (r - 3)) hn2 hn0
        (by rw [Nat.mul_mod, hq2, show (r - 3) % 2 = 1 by omega])
        (hσ1 n (by rw [hn, pow_orderOf_eq_one])) (by
          intro g hg i hi
          rw [hsup] at hg
          rw [((hσn i).1 g hg).1, mul_eq_right] at hi
          rw [hn]; exact orderOf_dvd_of_pow_eq_one hi) (by rw [hsup, hL, hq, mul_assoc])]
      rw [par, ite_eq_right (by omega)]
    · have h1 : Equiv.Perm.sign σ ^ γ = 1 := by rw [← map_pow, hσ1 γ e2, map_one]
      rw [Int.units_pow_eq_pow_mod_two, hγ2, pow_one] at h1
      rw [h1, par, ite_eq_left (by omega)]
  have hLF : L.card + F.card = K.card := Finset.card_filter_add_card_filter_not _
  have hIs : I.card + (T.zig.sites K).card = K.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := K) (fun g => T.zig.α g ∈ K)]
    congr 2
    ext g
    simp only [Zig.sites, Finset.mem_filter]
    exact and_congr_right fun hg => ⟨fun h h' => h (C.sub h'), fun h h' => h (C.cl g hg h')⟩
  have hsign : Equiv.Perm.sign ψ * Equiv.Perm.sign φ = Equiv.Perm.sign α := by
    have : ψ * φ = τ * α := by simp [ψ]
    rw [← map_mul, this, map_mul, sτ, one_mul]
  rw [sψ, show Equiv.Perm.sign φ = _ from sφ, show Equiv.Perm.sign α = _ from sα] at hsign
  obtain ⟨q, hq⟩ : ∃ q, r = 4 * q + 6 := ⟨(r - 6) / 4, by omega⟩
  have hLk : L.card = 4 * (γ * q) + 3 * γ := by
    rw [hL, hq, show 4 * q + 6 - 3 = 4 * q + 3 by omega]; ring
  rw [par, par, par] at hsign
  split_ifs at hsign <;> first | omega | exact absurd hsign (by decide)

end Comp'
end Order3
