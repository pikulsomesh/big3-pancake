import SquareNormal.Cover
import SquareNormal.PowerOfTwo

/-! The group around the strip: `a, b, c` invert `t`, `(a * b) ^ 2 = t`, `(a * c) ^ 2` is a power of `t`, and `a` is
not in `⟨b, c, t⟩`. The group has `4 μ k` elements, where `k` is the order of `t` and `μ` is the order of `b * c`
modulo the powers of `t`. If `k` is a power of an odd prime, one of four words gives a Hamilton cycle. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

structure Dih (a b c t : G) (j i₀ : ℤ) (μ k : ℕ) : Prop extends Str a b c t j where
  gen : Subgroup.closure ({a, b, c} : Set G) = ⊤
  a1 : a ≠ 1
  b1 : b ≠ 1
  c1 : c ≠ 1
  o : orderOf t = k
  k3 : 3 ≤ k
  μ0 : 0 < μ
  rot : (b * c) ^ (μ : ℤ) = t ^ i₀
  least : ∀ n : ℤ, (b * c) ^ n ∈ Subgroup.zpowers t → (μ : ℤ) ∣ n
  aD : a ∉ Subgroup.closure ({b, c, t} : Set G)

/-- The short round along the other wall. -/
lemma Str.round4 {a b c t s : G} {j : ℤ} (S : Str a b c t j) (l : ℕ) (hl : 1 ≤ l) (e : ℤ) :
    Seg a b c s {v | ∃ x : ℤ, 0 ≤ x ∧ x < 2 * l ∧
        (v = Az b c t x e ∨ v = Bz a b c t j x (e - ((l - 1) * (1 + j) + 1)))} (Az b c t 0 e) 0
      (Az b c t 0 (e - ((l - 1) * (1 + j) + 1))) (4 * l) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have h1 := S.runAr (s := s) 0 e (2 * m + 1)
  rw [show (0 : ℤ) + ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by push_cast; ring] at h1
  have h2 := S.rungA (s := s) (2 * (m : ℤ) + 1) e
  rw [sgm_odd] at h2
  have h3 := S.runBl (s := s) (2 * (m : ℤ) + 1) (e - (m * (1 + j) + 1)) (2 * m + 1)
  rw [show 2 * (m : ℤ) + 1 - ((2 * m + 1 : ℕ) : ℤ) = 0 by push_cast; ring] at h3
  have h4 := S.rungB (s := s) 0 (e - (m * (1 + j) + 1))
  have e4 : sgm j 0 = 0 := by
    have := sgm_even j 0
    rwa [mul_zero, zero_mul] at this
  rw [e4, add_zero] at h4
  have h := ((h1.trans h2).trans h3).trans h4
  rw [show 2 * m + 1 + 1 + (2 * m + 1) + 1 = 4 * (m + 1) by ring] at h
  simp only [add_zero] at h
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring]
  refine h.mono ?_
  rintro v ⟨x, hx, hx', rfl | rfl⟩
  · by_cases h0 : x = 2 * (m : ℤ) + 1
    · subst h0; exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl ⟨x, by omega, by push_cast at hx' h0 ⊢; omega, by rw [zero_add]⟩))
  · by_cases h0 : x = 0
    · subst h0; exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨2 * (m : ℤ) + 1 - x, by push_cast at hx'; omega, by push_cast at hx' ⊢; omega,
        by rw [sub_sub_cancel]⟩)

lemma Az_mem (b c t : G) (x e : ℤ) : Az b c t x e ∈ Subgroup.closure ({b, c, t} : Set G) := by
  have hb : b ∈ Subgroup.closure ({b, c, t} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c, t} : Set G) := Subgroup.subset_closure (by simp)
  have ht : t ∈ Subgroup.closure ({b, c, t} : Set G) := Subgroup.subset_closure (by simp)
  unfold Az Lw
  refine Subgroup.mul_mem _ (Subgroup.zpow_mem _ ht _) (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.mul_mem _ hb hc) _) ?_)
  split_ifs
  exacts [Subgroup.one_mem _, hb]

namespace Dih
variable {a b c t : G} {j i₀ : ℤ} {μ k : ℕ} (H : Dih a b c t j i₀ μ k)
include H

lemma rel : t ^ (2 * i₀ + μ * (1 + j)) = 1 := by
  have h1 : SemiconjBy a (b * c) (t ^ (1 + j) * (b * c)) := by
    change a * (b * c) = t ^ (1 + j) * (b * c) * a
    calc a * (b * c) = t * b * (a * c) := by rw [← mul_assoc, H.ab]; simp only [mul_assoc]
      _ = t * (b * t ^ (-j)) * c * a := by rw [H.ac]; simp only [mul_assoc]
      _ = _ := by rw [H.tb, neg_neg, zpow_add, zpow_one]; simp only [mul_assoc]
  have h2 := h1.zpow_right μ
  have h3 : Commute (t ^ (1 + j)) (b * c) := by
    have := H.tρ 1 (1 + j)
    rw [zpow_one] at this
    exact this.symm
  rw [h3.mul_zpow, H.rot, ← zpow_mul] at h2
  have h4 : a * t ^ i₀ = t ^ ((1 + j) * μ) * t ^ i₀ * a := h2
  rw [H.ta] at h4
  have h5 := mul_right_cancel h4
  rw [← zpow_add] at h5
  rw [show 2 * i₀ + μ * (1 + j) = ((1 + j) * μ + i₀) - (-i₀) by ring, zpow_sub, ← h5, mul_inv_cancel]

/-- Every element has coordinates. -/
lemma form (g : G) : ∃ x e : ℤ, g = Az b c t x e ∨ g = Bz a b c t j x e := by
  have key : ∀ s ∈ ({a, b, c} : Set G), ∀ g : G, (∃ x e : ℤ, g = Az b c t x e ∨ g = Bz a b c t j x e) →
      ∃ x e : ℤ, g * s = Az b c t x e ∨ g * s = Bz a b c t j x e := by
    rintro s hs g ⟨x, e, h⟩
    rcases hs with hs | hs
    · rw [hs]
      rcases h with rfl | rfl
      · exact ⟨x, _, Or.inr (H.Aa x e)⟩
      · exact ⟨x, _, Or.inl (H.Ba x e)⟩
    · have : s = rt b c x ∨ s = lt b c x := by
        unfold rt lt
        rcases hs with hs | hs <;> rw [hs] <;> split_ifs <;> simp
      rcases this with hs | hs <;> rw [hs] <;> rcases h with rfl | rfl
      · exact ⟨x + 1, e, Or.inl (H.Ar x e)⟩
      · exact ⟨x + 1, e, Or.inr (H.Br x e)⟩
      · exact ⟨x - 1, e, Or.inl (H.Al x e)⟩
      · exact ⟨x - 1, e, Or.inr (H.Bl x e)⟩
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, 0, Or.inl (by simp [Az, Lw])⟩
  | mul_right x _ s hs ih => exact key s hs x ih
  | mul_inv_cancel x _ s hs ih =>
    have : s⁻¹ = s := by
      rcases hs with rfl | rfl | rfl
      exacts [inv_eq_of_mul_eq_one_left H.aa, inv_eq_of_mul_eq_one_left H.bb, inv_eq_of_mul_eq_one_left H.cc]
    rw [this]; exact key s hs x ih

/-- A set that meets `2 μ` consecutive columns meets every coset. -/
lemma cover (lo : ℤ) {V : Set G} {s : G} (hA : ∀ x e, lo ≤ x → x < lo + 2 * μ → Hit s V (Az b c t x e))
    (hB : ∀ x e, lo ≤ x → x < lo + 2 * μ → Hit s V (Bz a b c t j x e)) (g : G) : Hit s V g := by
  have hμ : (0 : ℤ) < 2 * μ := by have := H.μ0; omega
  obtain ⟨x, e, h⟩ := H.form g
  have e1 := Int.emod_nonneg (x - lo) hμ.ne'
  have e2 := Int.emod_lt_of_pos (x - lo) hμ
  have e3 : x = (lo + (x - lo) % (2 * μ)) + 2 * μ * ((x - lo) / (2 * μ)) := by
    have := Int.emod_add_mul_ediv (x - lo) (2 * μ); linarith
  rw [e3] at h
  rcases h with rfl | rfl
  · rw [Str.Az_wrap H.rot]; exact hA _ _ (by omega) (by omega)
  · rw [Str.Bz_wrap H.rot H.rel]; exact hB _ _ (by omega) (by omega)

/-- `b` does not commute with `t`. -/
lemma b_ne (n e : ℤ) : b ≠ (b * c) ^ n * t ^ e := by
  intro h
  have hc : (b * c) ^ n * t ^ e * t ^ (1 : ℤ) = t ^ (1 : ℤ) * ((b * c) ^ n * t ^ e) := by
    rw [mul_assoc, ← zpow_add, H.tρ, H.tρ, ← mul_assoc, ← zpow_add, add_comm]
  rw [← h, H.tb, zpow_neg, zpow_one] at hc
  have h2 : t ^ 2 = 1 := by
    have := mul_right_cancel hc
    rw [pow_two]; nth_rw 1 [← this]; exact inv_mul_cancel t
  have h3 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
  rw [H.o] at h3
  have := H.k3
  omega

lemma Az_inj {x x' e e' : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 * μ) (h0' : 0 ≤ x') (h1' : x' < 2 * μ)
    (h : Az b c t x e = Az b c t x' e') : x = x' ∧ t ^ e = t ^ e' := by
  have key : ∀ n n' : ℤ, 0 ≤ n → n < μ → 0 ≤ n' → n' < μ → t ^ e * (b * c) ^ n = t ^ e' * (b * c) ^ n' →
      n = n' ∧ t ^ e = t ^ e' := by
    intro n n' k1 k2 k3 k4 hn
    have h2 : (b * c) ^ (n - n') = t ^ (-e + e') := by
      rw [zpow_sub, mul_inv_eq_iff_eq_mul, zpow_add, mul_assoc, ← hn, ← mul_assoc, ← zpow_add, neg_add_cancel,
        zpow_zero, one_mul]
    have h3 := H.least _ (h2 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) _)
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (abs_lt.2 ⟨by omega, by omega⟩)
    have h5 : n = n' := by omega
    subst h5; exact ⟨rfl, mul_right_cancel hn⟩
  have no : ∀ n n' e e' : ℤ, t ^ e * (b * c) ^ n ≠ t ^ e' * ((b * c) ^ n' * b) := by
    intro n n' e e' h
    refine H.b_ne (n - n') (e - e') ?_
    have h2 : b = ((b * c) ^ n')⁻¹ * ((t ^ e')⁻¹ * (t ^ e * (b * c) ^ n)) := by
      rw [h, inv_mul_cancel_left, inv_mul_cancel_left]
    rw [← zpow_neg, ← zpow_neg, ← mul_assoc (t ^ (-e')), ← zpow_add, ← H.tρ, ← mul_assoc, ← zpow_add] at h2
    rw [show n - n' = -n' + n by ring, show e - e' = -e' + e by ring]
    exact h2
  unfold Az at h
  rcases Int.even_or_odd' x with ⟨n, rfl | rfl⟩ <;> rcases Int.even_or_odd' x' with ⟨n', rfl | rfl⟩
  · rw [Lw_even, Lw_even] at h
    obtain ⟨h2, h3⟩ := key n n' (by omega) (by omega) (by omega) (by omega) h
    exact ⟨by rw [h2], h3⟩
  · rw [Lw_even, Lw_odd] at h; exact absurd h (no _ _ _ _)
  · rw [Lw_even, Lw_odd] at h; exact absurd h.symm (no _ _ _ _)
  · rw [Lw_odd, Lw_odd, ← mul_assoc, ← mul_assoc] at h
    obtain ⟨h2, h3⟩ := key n n' (by omega) (by omega) (by omega) (by omega) (mul_right_cancel h)
    exact ⟨by rw [h2], h3⟩

/-- The number of elements. -/
lemma card [Fintype G] : Fintype.card G = 4 * μ * k := by
  have hk : 0 < k := by have := H.k3; omega
  have hμ := H.μ0
  have inj : ∀ {e e' : ℕ}, e < k → e' < k → t ^ (e : ℤ) = t ^ (e' : ℤ) → e = e' := by
    intro e e' h h' he
    rw [zpow_natCast, zpow_natCast] at he
    exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, H.o]; exact h) (by rw [Set.mem_Iio, H.o]; exact h') he
  have red : ∀ e : ℤ, ∃ e' : Fin k, t ^ e = t ^ ((e' : ℕ) : ℤ) := by
    intro e
    have h1 := Int.emod_nonneg e (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos e (show (0 : ℤ) < k by omega)
    refine ⟨⟨(e % k).toNat, by omega⟩, ?_⟩
    have h3 := zpow_mod_orderOf t e
    rw [H.o] at h3
    rw [← h3]; congr 1; dsimp only; omega
  have redx : ∀ x : ℤ, ∃ (x' : Fin (2 * μ)) (q : ℤ), x = ((x' : ℕ) : ℤ) + 2 * μ * q := by
    intro x
    have h1 := Int.emod_nonneg x (show (2 * μ : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < 2 * μ by omega)
    have h3 := Int.emod_add_mul_ediv x (2 * μ)
    refine ⟨⟨(x % (2 * μ)).toNat, by omega⟩, x / (2 * μ), ?_⟩
    dsimp only; omega
  let f : (Fin (2 * μ) × Fin k) × Bool → G := fun q =>
    if q.2 then Bz a b c t j (q.1.1 : ℕ) (q.1.2 : ℕ) else Az b c t (q.1.1 : ℕ) (q.1.2 : ℕ)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x, e⟩, u⟩ ⟨⟨x', e'⟩, u'⟩ h
      have x1 := x.2
      have x2 := x'.2
      have nab : ∀ x y e f : ℤ, Az b c t x e ≠ Bz a b c t j y f := by
        intro x y e f h
        have h2 : Az b c t x e = Az b c t y (f + sgm j y) * a := h
        refine H.aD ?_
        rw [show a = (Az b c t y (f + sgm j y))⁻¹ * Az b c t x e by rw [h2, inv_mul_cancel_left]]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Az_mem _ _ _ _ _)) (Az_mem _ _ _ _ _)
      cases u <;> cases u'
      · have h' : Az b c t (x : ℕ) (e : ℕ) = Az b c t (x' : ℕ) (e' : ℕ) := h
        obtain ⟨h1, h2⟩ := H.Az_inj (by omega) (by omega) (by omega) (by omega) h'
        have h3 : x = x' := Fin.ext (by exact_mod_cast h1)
        have h4 : e = e' := Fin.ext (inj e.2 e'.2 h2)
        rw [h3, h4]
      · exact absurd h (nab _ _ _ _)
      · exact absurd h.symm (nab _ _ _ _)
      · have h' : Az b c t (x : ℕ) ((e : ℕ) + sgm j (x : ℕ)) * a = Az b c t (x' : ℕ) ((e' : ℕ) + sgm j (x' : ℕ)) * a := h
        obtain ⟨h1, h2⟩ := H.Az_inj (by omega) (by omega) (by omega) (by omega) (mul_right_cancel h')
        have h3 : x = x' := Fin.ext (by exact_mod_cast h1)
        subst h3
        rw [zpow_add, zpow_add] at h2
        have h4 : e = e' := Fin.ext (inj e.2 e'.2 (mul_right_cancel h2))
        rw [h4]
    · intro g
      obtain ⟨x, e, h⟩ := H.form g
      obtain ⟨x', q, rfl⟩ := redx x
      rcases h with rfl | rfl
      · obtain ⟨e', he⟩ := red (e + i₀ * q)
        refine ⟨((x', e'), false), ?_⟩
        rw [Str.Az_wrap H.rot]
        change Az b c t (x' : ℕ) (e' : ℕ) = _
        unfold Az; rw [he]
      · obtain ⟨e', he⟩ := red (e - i₀ * q)
        refine ⟨((x', e'), true), ?_⟩
        rw [Str.Bz_wrap H.rot H.rel]
        change Bz a b c t j (x' : ℕ) (e' : ℕ) = _
        unfold Bz; rw [zpow_add, zpow_add, he]
  rw [← Fintype.card_of_bijective hf]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

lemma card3 [Fintype G] : 3 ≤ Fintype.card G := by
  have h1 := H.μ0
  have h2 := H.k3
  have h3 : 1 * 3 ≤ μ * k := Nat.mul_le_mul h1 h2
  rw [H.card, mul_assoc]; omega

/-- The first short word. -/
lemma ham_b [Fintype G] (h : IsCoprime (μ * (1 + j) - 1) (k : ℤ)) : Ham a b c := by
  have h1 := H.toStr.round3 (s := t) μ H.μ0 0
  have h2 := h1.tail (-(μ * (1 + j) - 1)) (k := Az b c t 1 0) (by
    unfold Az; rw [zpow_zero, one_mul]; congr 2; ring)
  rw [zero_add] at h2
  refine h2.ham H.a1 H.b1 H.c1 (by rw [H.card, H.o]) H.card3 (by rw [H.o]; exact h.neg_left) (H.cover 1 ?_ ?_)
  · intro x e hx hx'
    exact ⟨e, _, ⟨x, hx, by omega, Or.inl rfl⟩, by unfold Az; rw [zpow_zero, one_mul]⟩
  · intro x e hx hx'
    refine ⟨e - (0 - μ * (1 + j)), _, ⟨x, hx, by omega, Or.inr rfl⟩, ?_⟩
    unfold Bz; simp only [← mul_assoc, ← zpow_add]; congr 3; ring

/-- The second short word. -/
lemma ham_c [Fintype G] (h : IsCoprime ((μ - 1) * (1 + j) + 1) (k : ℤ)) : Ham a b c := by
  have h1 := H.toStr.round4 (s := t) μ H.μ0 0
  have h2 := h1.tail (-((μ - 1) * (1 + j) + 1)) (k := Az b c t 0 0) (by
    unfold Az; rw [zpow_zero, one_mul]; congr 2; ring)
  rw [zero_add] at h2
  refine h2.ham H.a1 H.b1 H.c1 (by rw [H.card, H.o]) H.card3 (by rw [H.o]; exact h.neg_left) (H.cover 0 ?_ ?_)
  · intro x e hx hx'
    exact ⟨e, _, ⟨x, hx, by omega, Or.inl rfl⟩, by unfold Az; rw [zpow_zero, one_mul]⟩
  · intro x e hx hx'
    refine ⟨e - (0 - ((μ - 1) * (1 + j) + 1)), _, ⟨x, hx, by omega, Or.inr rfl⟩, ?_⟩
    unfold Bz; simp only [← mul_assoc, ← zpow_add]; congr 3; ring

/-- The word with detours. -/
lemma ham_detour [Fintype G] {i m K : ℕ} {j₁ i₁ : ℤ} (hj : j = 1 + (2 * i + 3) * j₁) (hi : i₀ = i + 1 + (2 * i + 3) * i₁)
    (hμ : μ = i + 2 + (2 * i + 3) * m) (hK : k = (2 * i + 3) * K)
    (h : IsCoprime (1 + j₁ + (2 * i + 3) * m * (2 + (2 * i + 3) * j₁)) (K : ℤ)) : Ham a b c := by
  have h1 := H.toStr.tour i m j₁ hj
  have ho : orderOf (t ^ (2 * i + 3 : ℤ)) = K := by
    rw [show (2 * i + 3 : ℤ) = ((2 * i + 3 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, orderOf_pow, H.o, hK,
      Nat.gcd_mul_right_left]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hμ' : (μ : ℤ) = i + 2 + (2 * i + 3) * m := by rw [hμ]; push_cast; ring
  have r1 := H.rot
  have r2 := H.rel
  rw [hμ'] at r1 r2
  refine h1.ham H.a1 H.b1 H.c1 ?_ H.card3 (by rw [ho]; exact h.neg_left) (H.cover (-(2 * i + 1)) ?_ ?_)
  · rw [ho, H.card, hK, hμ]; ring
  · intro x e hx hx'
    exact H.toStr.hit_A hj hi r1 x e hx (by rw [hμ'] at hx'; push_cast; linarith)
  · intro x e hx hx'
    exact H.toStr.hit_B hj hi r1 r2 x e hx (by rw [hμ'] at hx'; push_cast; linarith)

/-- Exchange `b` and `c`. -/
lemma swap {j' : ℤ} (hj' : (k : ℤ) ∣ j * j' - 1) : Dih a c b (t ^ (-j)) j' (j' * i₀) μ k := by
  have ht : t ^ (j * j') = t := by
    have h1 : t ^ (j * j' - 1) = 1 := by rw [← orderOf_dvd_iff_zpow_eq_one, H.o]; exact hj'
    rw [show j * j' = j * j' - 1 + 1 by ring, zpow_add_one, h1, one_mul]
  have hz : Subgroup.zpowers (t ^ (-j)) ≤ Subgroup.zpowers t :=
    Subgroup.zpowers_le.2 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) _)
  have hz' : t ∈ Subgroup.zpowers (t ^ (-j)) :=
    Subgroup.mem_zpowers_iff.2 ⟨-j', by rw [← zpow_mul, neg_mul_neg, ht]⟩
  have hcb : ∀ n : ℤ, (c * b) ^ n = ((b * c) ^ n)⁻¹ := by
    intro n
    rw [← inv_zpow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.bb, inv_eq_of_mul_eq_one_left H.cc]
  refine ⟨⟨H.aa, H.cc, H.bb, ?_, ?_, ?_, H.ac, ?_⟩, ?_, H.a1, H.c1, H.b1, ?_, H.k3, H.μ0, ?_, ?_, ?_⟩
  · rw [H.ta, mul_inv_cancel_right, neg_neg, zpow_neg, inv_inv]
  · rw [H.tc, mul_inv_cancel_right, neg_neg, zpow_neg, inv_inv]
  · rw [H.tb, mul_inv_cancel_right, neg_neg, zpow_neg, inv_inv]
  · rw [← zpow_mul, neg_mul_neg, ht]; exact H.ab
  · rw [Set.pair_comm c b]; exact H.gen
  · rw [← H.o]
    exact Nat.dvd_antisymm (orderOf_dvd_of_mem_zpowers (Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) _))
      (orderOf_dvd_of_mem_zpowers hz')
  · rw [hcb, H.rot, ← zpow_mul, show -j * (j' * i₀) = j * j' * (-i₀) by ring, zpow_mul, ht, zpow_neg]
  · intro n hn
    rw [hcb] at hn
    exact H.least n (hz ((Subgroup.inv_mem_iff _).1 hn))
  · intro h
    refine H.aD ((Subgroup.closure_le _).2 ?_ h)
    rintro x (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _

end Dih
end SquareNormal
