import EvenSix.Cert

/-! Which common neighbours two neighbours can have, if `|bc| = 3` and `D ∩ aDa = 1`. -/

namespace EvenSix

universe u

open Classical
open HardCase PathTheorem TheoremD EvenEight

set_option maxRecDepth 100000 in
lemma small_ok : (small.all fun C => C.ok && decide (C.live.length ≤ 3)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma d35_ok : (List.all [d35] fun C => C.ok && decide (C.live.length ≤ 9)) = true := by decide +kernel

/-- the relations that hold in every group here, and `w` -/
def relsOk6 (C : Cert) (ws : List (List ℕ)) : Bool :=
  C.rels.all fun r => Cert.isRel ([[0, 1, 0, 1, 0, 1], [1, 2, 1, 2, 1, 2]] ++ ws) r

/-- every relation with three letters `a` is settled -/
def sixAll : Bool := (List.range 6).all fun i => (List.range 6).all fun j => (List.range 6).all fun k =>
  decide (i < 2) || decide (j < 2) || decide (k < 2) || (i + j + k) % 2 == 0 || ((((i == j && j == k) ||
    small.any fun C => relsOk6 C [rel3 i j k]) || Cert.isRel [rel3 i j k] (rel3 2 3 4)) ||
    Cert.isRel [rel3 i j k] (rel3 2 4 5))

set_option maxRecDepth 100000 in
lemma sixAll_eq : sixAll = true := by decide +kernel

lemma six_all {i j k : ℕ} (hi : i < 6) (hj : j < 6) (hk : k < 6) (hi' : 2 ≤ i) (hj' : 2 ≤ j)
    (hk' : 2 ≤ k) (h : (i + j + k) % 2 = 1) : (((i = j ∧ j = k) ∨
    (small.any fun C => relsOk6 C [rel3 i j k]) = true) ∨ Cert.isRel [rel3 i j k] (rel3 2 3 4) = true) ∨
    Cert.isRel [rel3 i j k] (rel3 2 4 5) = true := by
  have h1 := sixAll_eq
  rw [sixAll, List.all_eq_true] at h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (h1 i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)) k (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  rcases h2 with (((h2 | h2) | h2) | h2) | h2
  · omega
  · omega
  · omega
  · omega
  · exact h2

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c) (hm : orderOf (b * c) = 3)
include H I hm

lemma le_of_rels6 [Finite G] {Cs : List Cert} {B : ℕ}
    (hok : (Cs.all fun C => C.ok && decide (C.live.length ≤ B)) = true) {ws : List (List ℕ)}
    (hw : ∀ w ∈ ws, Cert.ev a b c w = 1) (h : (Cs.any fun C => relsOk6 C ws) = true) :
    Nat.card (G ⧸ D) ≤ B := by
  obtain ⟨C, hC, h1⟩ := List.any_eq_true.1 h
  have h2 := List.all_eq_true.1 hok C hC
  rw [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine (Cert.sound I.a2 I.b2 I.c2 C H.b_mem H.c_mem H.gen (fun r hr => ?_) h2.1).trans h2.2
  refine Cert.isRel_sound I.a2 I.b2 I.c2 (fun s hs => ?_) (List.all_eq_true.1 h1 r hr)
  rcases List.mem_append.1 hs with hs | hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · have := H.braid
      have h3 : a * b * a = b * a * b := by simpa [mul_assoc] using this
      simp only [Cert.ev, Cert.lt, List.map, List.prod_cons, List.prod_nil, mul_one]
      calc a * (b * (a * (b * (a * b)))) = (a * b * a) * (b * a * b) := by group
        _ = (a * b * a) * (a * b * a) := by rw [h3]
        _ = a * b * (a * a) * b * a := by group
        _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
    · have := pow_orderOf_eq_one (b * c)
      rw [hm] at this
      rw [← this]
      simp only [Cert.ev, Cert.lt, List.map, List.prod_cons, List.prod_nil, mul_one]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  · exact hw s hs

/-- The elements of `D` as words. -/
lemma exists_wd6 {x : G} (hx : x ∈ D) : ∃ i < 6, x = Cert.ev a b c (wd i) := by
  have b2 := I.b2
  have c2 := I.c2
  have b2' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, b2, one_mul]
  have c2' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, c2, one_mul]
  have h4 : b * (c * (b * (c * (b * c)))) = 1 := by
    have := pow_orderOf_eq_one (b * c)
    rw [hm] at this
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
  have h5 : c = b * (c * (b * (c * b))) := by
    have := congrArg (· * c) h4
    simp only [mul_assoc, c2, mul_one, one_mul] at this
    exact this.symm
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  have key : ∀ y : G, (∃ i < 6, y = Cert.ev a b c (wd i)) → (∃ i < 6, y * b = Cert.ev a b c (wd i)) ∧
      ∃ i < 6, y * c = Cert.ev a b c (wd i) := by
    rintro _ ⟨i, hi, rfl⟩
    interval_cases i
    · exact ⟨⟨1, by norm_num, by simp [Cert.ev, wd, Cert.lt]⟩, 5, by norm_num, by
        simpa [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc] using h5⟩
    · exact ⟨⟨0, by norm_num, by simp [Cert.ev, wd, Cert.lt, b2]⟩, 2, by norm_num, by
        simp [Cert.ev, wd, Cert.lt, List.range_succ]⟩
    · exact ⟨⟨3, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩, 1, by norm_num,
        by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, c2]⟩
    · exact ⟨⟨2, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, b2]⟩, 4,
        by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩
    · exact ⟨⟨5, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩, 3, by norm_num,
        by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, c2]⟩
    · exact ⟨⟨4, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, b2]⟩, 0,
        by norm_num, by simpa [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc] using h4⟩
  rw [H.D_eq] at hx
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨0, by norm_num, rfl⟩
  | mul_right x _ y hy h =>
    rcases hy with rfl | rfl
    exacts [(key x h).1, (key x h).2]
  | mul_inv_cancel x _ y hy h =>
    rcases hy with rfl | rfl
    · rw [ib]; exact (key x h).1
    · rw [ic]; exact (key x h).2

/-- Both special turns give a subgroup of order nine. -/
lemma nine [Finite G] (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) (h3 : Cert.ev a b c (rel3 3 3 3) = 1)
    (h5 : Cert.ev a b c (rel3 5 5 5) = 1) : 9 ∣ Nat.card G := by
  have a2 := I.a2
  have b2 := I.b2
  have c2 := I.c2
  have a2' : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, a2, one_mul]
  have b2' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, b2, one_mul]
  have c2' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, c2, one_mul]
  have bab : b * (a * b) = a * (b * a) := by simpa [mul_assoc] using H.braid.symm
  have hb6 : b * (c * (b * (c * (b * c)))) = 1 := by
    have := pow_orderOf_eq_one (b * c)
    rw [hm] at this
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
  have bcb : b * (c * b) = c * (b * c) := by
    have h := congrArg (fun x => x * (c * (b * c))) hb6
    simp only [mul_assoc, c2', b2', c2, mul_one, one_mul] at h
    exact h
  have hw5 : b * (c * (b * (c * b))) = c := by
    have h := congrArg (fun x => x * c) hb6
    simp only [mul_assoc, c2, mul_one, one_mul] at h
    exact h
  have h3' : a * (b * (c * (b * (a * (b * (c * (b * (a * (b * (c * b)))))))))) = 1 := by
    simpa [Cert.ev, rel3, wd, Cert.lt, List.range_succ, mul_assoc] using h3
  have h5' : a * (c * (a * (c * (a * c)))) = 1 := by
    have h : a * ((b * (c * (b * (c * b)))) * (a * ((b * (c * (b * (c * b)))) *
        (a * (b * (c * (b * (c * b)))))))) = 1 := by
      simpa [Cert.ev, rel3, wd, Cert.lt, List.range_succ, mul_assoc] using h5
    rwa [hw5] at h
  have cac : c * (a * c) = a * (c * a) := by
    have h := congrArg (fun x => a * (c * (a * x))) h5'
    simp only [a2', c2', mul_one] at h
    exact h
  obtain ⟨t, ht⟩ : ∃ t, t = a * (b * (c * b)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = b * (a * (b * c)) := ⟨_, rfl⟩
  have hst : s = b * t * b⁻¹ := by
    rw [hs, ht, inv_eq_of_mul_eq_one_left b2]; simp only [mul_assoc, b2, mul_one]
  have t3 : t ^ 3 = 1 := by rw [ht, ← h3']; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hbc : b * c ≠ 1 := fun h => by rw [h, orderOf_one] at hm; omega
  have t1 : t ≠ 1 := fun h => H.a_notMem (by
    have h1 : a = (b * (c * b))⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← ht, h]
    rw [h1]; exact D.inv_mem (D.mul_mem H.b_mem (D.mul_mem H.c_mem H.b_mem)))
  have hcomm : t * s = s * t := by
    rw [ht, hs]
    have e1 : b * (c * b) * (b * (a * (b * c))) = b * (c * (a * (b * c))) := by simp only [mul_assoc, b2']
    calc a * (b * (c * b)) * (b * (a * (b * c))) = a * (b * (c * (a * (b * c)))) := by
          simp only [mul_assoc, b2']
      _ = (a * (b * a)) * (a * (c * a)) * (b * c) := by simp only [mul_assoc, a2']
      _ = (b * (a * b)) * (c * (a * c)) * (b * c) := by rw [bab, cac]
      _ = b * (a * (b * (c * (a * (c * (b * c)))))) := by simp only [mul_assoc]
      _ = b * (a * (b * (c * (a * (b * (c * b)))))) := by rw [bcb]
      _ = _ := by simp only [mul_assoc]
  have : _root_.Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ot : orderOf t = 3 := orderOf_eq_prime t3 t1
  have os : orderOf s = 3 := by
    refine orderOf_eq_prime ?_ fun h => t1 ?_
    · rw [hst, conj_pow, t3, mul_one, mul_inv_cancel]
    · rw [hst] at h
      have := congrArg (fun x => b⁻¹ * x * b) h
      simpa [mul_assoc] using this
  -- `s` is not a power of `t`
  have hns : s ∉ Subgroup.zpowers t := by
    intro h
    rw [mem_zpowers_iff_mem_range_orderOf, ot] at h
    obtain ⟨n, hn, h⟩ := Finset.mem_image.1 h
    have hn := Finset.mem_range.1 hn
    interval_cases n
    · rw [pow_zero] at h
      rw [← h, orderOf_one] at os; omega
    · rw [pow_one, ht, hs] at h
      -- `a b c b = b a b c`
      have h1 : a * (b * (c * b)) = a * (b * (a * c)) := by
        rw [h]; have := congrArg (· * c) bab; simpa only [mul_assoc] using this
      have h2 : c * b = a * c := mul_left_cancel (mul_left_cancel h1)
      refine H.a_notMem ?_
      have h3 : a = c * b * c := by rw [h2, mul_assoc, c2, mul_one]
      rw [h3]; exact D.mul_mem (D.mul_mem H.c_mem H.b_mem) H.c_mem
    · have h1 : t * s = 1 := by rw [← h, ← pow_succ', t3]
      have h2 : a * (b * (c * (a * (b * c)))) = 1 := by
        rw [← h1, ht, hs]; simp only [mul_assoc, b2']
      have h3 : a * (b * c) * a = (b * c)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← h2]; simp only [mul_assoc]
      have hD := D.mul_mem H.b_mem H.c_mem
      exact hbc (hfree _ hD (h3 ▸ D.inv_mem hD))
  have hp : IsPGroup 3 (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) := by
    have h1 : IsPGroup 3 (Subgroup.zpowers t) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ot, pow_one])
    have h2 : IsPGroup 3 (Subgroup.zpowers s) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, os, pow_one])
    refine h1.to_sup_of_normal_right' h2 ?_
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    intro x
    have hx : ∀ x ∈ Subgroup.zpowers s, t * x * t⁻¹ = x := by
      rintro _ ⟨n, rfl⟩
      have : Commute t (s ^ n) := Commute.zpow_right hcomm n
      change t * s ^ n * t⁻¹ = s ^ n
      rw [this.eq, mul_inv_cancel_right]
    refine ⟨fun h => by rw [hx x h]; exact h, fun h => ?_⟩
    have h4 := hx _ h
    have : t * x * t⁻¹ = x := by
      have h5 := congrArg (fun y => t⁻¹ * y * t) h4
      simpa [mul_assoc] using h5
    rwa [this] at h
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hp
  have h2 : 2 ≤ n := by
    by_contra hlt
    have h6 : Nat.card (Subgroup.zpowers t ⊔ Subgroup.zpowers s : Subgroup G) ≤ 3 := by
      rw [hn]; calc 3 ^ n ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 3 := by norm_num
    have h7 : Subgroup.zpowers t = Subgroup.zpowers t ⊔ Subgroup.zpowers s :=
      Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [Nat.card_zpowers, ot]; exact h6)
    exact hns (h7 ▸ (le_sup_right : Subgroup.zpowers s ≤ _) (Subgroup.mem_zpowers s))
  have h8 := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers t ⊔ Subgroup.zpowers s)
  rw [hn] at h8
  exact (pow_dvd_pow 3 h2).trans h8

variable {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)

include xa xb xc in
/-- **Only one turn besides `b`**, or one of two special relations. -/
theorem turn6 [Finite G] (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hv : 3 < Nat.card (G ⧸ D))
    (h9 : 9 < Nat.card (G ⧸ D) ∨ ¬ 9 ∣ Nat.card G)
    (hA : Cert.ev a b c (rel3 2 3 4) ≠ 1) (hB : Cert.ev a b c (rel3 2 4 5) ≠ 1) :
    ∃ r, ∀ x ∈ D, x ≠ 1 → x ≠ b → (∃ y ∈ D, ∃ z ∈ D, a * x * a = y * a * z) → x = r := by
  have a2 := I.a2
  have b2 := I.b2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have hbr : a * b * a = b * a * b := by simpa [mul_assoc] using H.braid
  -- the three turns are equal
  have key : ∀ x ∈ D, x ≠ 1 → x ≠ b → (∃ y ∈ D, ∃ z ∈ D, a * x * a = y * a * z) →
      ∃ i < 6, 2 ≤ i ∧ i % 2 = 1 ∧ x = Cert.ev a b c (wd i) ∧ Cert.ev a b c (rel3 i i i) = 1 := by
    rintro x hx h1 h2 ⟨y, hy, z, hz, h⟩
    obtain ⟨q, hq, hqz⟩ : ∃ q ∈ D, q = z⁻¹ := ⟨_, D.inv_mem hz, rfl⟩
    obtain ⟨r, hr, hry⟩ : ∃ r ∈ D, r = y⁻¹ := ⟨_, D.inv_mem hy, rfl⟩
    have h0 : a * x * a * q * a * r = 1 := by rw [h, hqz, hry]; simp [mul_assoc, ← mul_assoc a a, a2]
    have q1 : q ≠ 1 := by
      rintro rfl
      have : a = (x * r)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← h0]
        simp only [mul_assoc, one_mul]; rw [← mul_assoc a a, a2, one_mul]
      exact H.a_notMem (this ▸ D.inv_mem (D.mul_mem hx hr))
    have r1 : r ≠ 1 := by
      rintro rfl
      have : a = x⁻¹ * q⁻¹ := by
        have h3 : x * a * q = 1 := by
          have := congrArg (fun t => a * t * a) h0
          simpa [mul_assoc, ← mul_assoc a a, a2] using this
        rw [eq_mul_inv_iff_mul_eq]
        exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h3)
      exact H.a_notMem (this ▸ D.mul_mem (D.inv_mem hx) (D.inv_mem hq))
    have q2 : q ≠ b := by
      rintro rfl
      have h3 : a * (x * q) * a = (q * r)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← h0]
        calc a * (x * q) * a * (q * r) = a * x * (q * a * q) * r := by group
          _ = _ := by rw [← hbr]; group
      have h4 := hfree _ (D.mul_mem hx hq) (h3 ▸ D.inv_mem (D.mul_mem hq hr))
      exact h2 (by rw [← ib]; exact eq_inv_of_mul_eq_one_left h4)
    have r2 : r ≠ b := by
      rintro rfl
      have h3 : a * (r * x) * a = r * q⁻¹ := by
        have h5 : a * r * a * x * a * q = 1 := by
          calc a * r * a * x * a * q = a * r * (a * x * a * q * a * r) * (a * r)⁻¹ := by group
            _ = 1 := by rw [h0]; group
        have h6 : r * (a * (r * x) * a * q) = 1 := by
          rw [← h5]
          calc r * (a * (r * x) * a * q) = (r * a * r) * x * a * q := by group
            _ = _ := by rw [← hbr]
        rw [eq_mul_inv_iff_mul_eq]
        exact (eq_inv_of_mul_eq_one_right h6).trans ib
      have h4 := hfree _ (D.mul_mem hr hx) (h3 ▸ D.mul_mem hr (D.inv_mem hq))
      exact h2 (by rw [← ib]; exact (inv_eq_of_mul_eq_one_right h4).symm)
    obtain ⟨i, hi, rfl⟩ := exists_wd6 H I hm hx
    obtain ⟨j, hj, rfl⟩ := exists_wd6 H I hm hq
    obtain ⟨k, hk, rfl⟩ := exists_wd6 H I hm hr
    have two : ∀ {i}, Cert.ev a b c (wd i) ≠ 1 → Cert.ev a b c (wd i) ≠ b → 2 ≤ i := fun h h' => by
      by_contra hh
      rcases ev_wd_lt_two (a := a) (b := b) (c := c) (not_le.1 hh) with e | e
      exacts [h e, h' e]
    have hrel : Cert.ev a b c (rel3 i j k) = 1 := by
      rw [rel3, Cert.ev_cons, Cert.ev_append, Cert.ev_cons, Cert.ev_append, Cert.ev_cons, ← h0]
      simp only [Cert.lt, mul_assoc]
    have hpar : (i + j + k) % 2 = 1 := by
      have h3 := congrArg χ h0
      simp only [map_mul, xa, chi_wd xb xc, map_one] at h3
      have hp : ∀ i : ℕ, ((-1 : ℤˣ)) ^ i = if i % 2 = 0 then 1 else -1 := fun i => by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · rw [(Nat.even_iff.2 h).neg_one_pow, ite_eq_left h]
        · rw [(Nat.odd_iff.2 h).neg_one_pow, ite_eq_right (by omega)]
      rw [hp i, hp j, hp k] at h3
      rcases Nat.mod_two_eq_zero_or_one i with e1 | e1 <;>
        rcases Nat.mod_two_eq_zero_or_one j with e2 | e2 <;>
        rcases Nat.mod_two_eq_zero_or_one k with e3 | e3 <;>
        rw [e1, e2, e3] at h3 <;> first | omega | exact absurd h3 (by decide)
    rcases six_all hi hj hk (two h1 h2) (two q1 q2) (two r1 r2) hpar with (((⟨rfl, rfl⟩ | h3) | h3) | h3)
    · exact ⟨i, hi, two h1 h2, by omega, rfl, hrel⟩
    · have := le_of_rels6 H I hm small_ok (ws := [rel3 i j k]) (by simpa using hrel) h3
      omega
    · exact absurd (Cert.isRel_sound I.a2 I.b2 I.c2 (by simpa using hrel) h3) hA
    · exact absurd (Cert.isRel_sound I.a2 I.b2 I.c2 (by simpa using hrel) h3) hB
  by_cases hex : ∃ x ∈ D, x ≠ 1 ∧ x ≠ b ∧ ∃ y ∈ D, ∃ z ∈ D, a * x * a = y * a * z
  swap
  · exact ⟨1, fun x hx h1 h2 h3 => absurd ⟨x, hx, h1, h2, h3⟩ hex⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := hex
  refine ⟨x, fun x' hx' h1' h2' h3' => ?_⟩
  obtain ⟨i, hi, hi2, hio, rfl, hri⟩ := key x hx h1 h2 h3
  obtain ⟨j, hj, hj2, hjo, rfl, hrj⟩ := key x' hx' h1' h2' h3'
  by_contra hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  have h35 : Cert.ev a b c (rel3 3 3 3) = 1 ∧ Cert.ev a b c (rel3 5 5 5) = 1 := by
    rcases (by omega : i = 3 ∨ i = 5) with rfl | rfl <;> rcases (by omega : j = 3 ∨ j = 5) with rfl | rfl
    · exact absurd rfl hij
    · exact ⟨hri, hrj⟩
    · exact ⟨hrj, hri⟩
    · exact absurd rfl hij
  rcases h9 with h9 | h9
  · have := le_of_rels6 (Cs := [d35]) (B := 9) H I hm d35_ok (ws := [rel3 3 3 3, rel3 5 5 5]) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [h35.1, h35.2]) (by decide +kernel)
    omega
  · exact h9 (nine H I hm hfree h35.1 h35.2)

end

end EvenSix
