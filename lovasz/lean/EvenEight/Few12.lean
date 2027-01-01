import EvenEight.CertData
import EvenEight.Local
import EvenHalf.Main

/-! If `|bc| = 4`, `D ∩ aDa = 1` and there are more than 12 points, then neighbours have at most two common
neighbours. -/

namespace EvenEight

universe u

open HardCase PathTheorem TheoremD
open ReflEvenCore (mem_rot normal_K quot_facts)

/-- `b c b …` with `i` letters -/
def wd (i : ℕ) : List ℕ := (List.range i).map fun j => 1 + j % 2

/-- the word `a x a y a z` -/
def rel3 (i j k : ℕ) : List ℕ := 0 :: (wd i ++ 0 :: (wd j ++ 0 :: wd k))

set_option maxRecDepth 100000 in
lemma one_ok : (one.all fun C => C.ok && decide (C.live.length ≤ 12)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma pairs_ok : (pairs.all fun C => C.ok && decide (C.live.length ≤ 12)) = true := by decide +kernel

/-- the relations that hold in every group here, and `w` -/
def relsOk (C : Cert) (ws : List (List ℕ)) : Bool :=
  C.rels.all fun r => Cert.isRel ([[0, 1, 0, 1, 0, 1], [1, 2, 1, 2, 1, 2, 1, 2]] ++ ws) r

/-- every relation with three letters `a` is settled, but for three equal turns -/
def oneAll : Bool := (List.range 8).all fun i => (List.range 8).all fun j => (List.range 8).all fun k =>
  decide (i < 2) || decide (j < 2) || decide (k < 2) || (i + j + k) % 2 == 0 || (i == j && j == k) ||
    one.any fun C => relsOk C [rel3 i j k]

set_option maxRecDepth 100000 in
lemma oneAll_eq : oneAll = true := by decide +kernel

lemma one_all {i j k : ℕ} (hi : i < 8) (hj : j < 8) (hk : k < 8) (hi' : 2 ≤ i) (hj' : 2 ≤ j)
    (hk' : 2 ≤ k) (h : (i + j + k) % 2 = 1) : i = j ∧ j = k ∨
    (one.any fun C => relsOk C [rel3 i j k]) = true := by
  have h1 := oneAll_eq
  rw [oneAll, List.all_eq_true] at h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (h1 i (List.mem_range.2 hi)) j
    (List.mem_range.2 hj)) k (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  rcases h2 with ((((h2 | h2) | h2) | h2) | h2) | h2
  · omega
  · omega
  · omega
  · omega
  · exact Or.inl h2
  · exact Or.inr h2

set_option maxRecDepth 100000 in
lemma pairs_all : ∀ i : Fin 8, ∀ j : Fin 8, 2 ≤ i.1 → 2 ≤ j.1 → i.1 % 2 = 1 → j.1 % 2 = 1 → i ≠ j →
    (pairs.any fun C => relsOk C [rel3 i i i, rel3 j j j]) = true := by decide +kernel

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c) (hm : orderOf (b * c) = 4)
include H I hm

lemma le_of_rels [Finite G] {Cs : List Cert}
    (hok : (Cs.all fun C => C.ok && decide (C.live.length ≤ 12)) = true) {ws : List (List ℕ)}
    (hw : ∀ w ∈ ws, Cert.ev a b c w = 1) (h : (Cs.any fun C => relsOk C ws) = true) :
    Nat.card (G ⧸ D) ≤ 12 := by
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
lemma exists_wd {x : G} (hx : x ∈ D) : ∃ i < 8, x = Cert.ev a b c (wd i) := by
  have b2 := I.b2
  have c2 := I.c2
  have b2' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, b2, one_mul]
  have c2' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, c2, one_mul]
  have h4 : b * (c * (b * (c * (b * (c * (b * c)))))) = 1 := by
    have := pow_orderOf_eq_one (b * c)
    rw [hm] at this
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
  have h5 : c = b * (c * (b * (c * (b * (c * b))))) := by
    have := congrArg (· * c) h4
    simp only [mul_assoc, c2, mul_one, one_mul] at this
    exact this.symm
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  have key : ∀ y : G, (∃ i < 8, y = Cert.ev a b c (wd i)) → (∃ i < 8, y * b = Cert.ev a b c (wd i)) ∧
      ∃ i < 8, y * c = Cert.ev a b c (wd i) := by
    rintro _ ⟨i, hi, rfl⟩
    interval_cases i
    · exact ⟨⟨1, by norm_num, by simp [Cert.ev, wd, Cert.lt]⟩, 7, by norm_num, by
        simpa [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc] using h5⟩
    · exact ⟨⟨0, by norm_num, by simp [Cert.ev, wd, Cert.lt, b2]⟩, 2, by norm_num, by
        simp [Cert.ev, wd, Cert.lt, List.range_succ]⟩
    · exact ⟨⟨3, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩, 1, by norm_num,
        by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, c2]⟩
    · exact ⟨⟨2, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, b2]⟩, 4,
        by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩
    · exact ⟨⟨5, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩, 3, by norm_num,
        by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, c2]⟩
    · exact ⟨⟨4, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, b2]⟩, 6,
        by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩
    · exact ⟨⟨7, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc]⟩, 5, by norm_num,
        by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, c2]⟩
    · exact ⟨⟨6, by norm_num, by simp [Cert.ev, wd, Cert.lt, List.range_succ, mul_assoc, b2]⟩, 0,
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

omit H I hm in
lemma ev_wd_lt_two {i : ℕ} (h : i < 2) : Cert.ev a b c (wd i) = 1 ∨ Cert.ev a b c (wd i) = b := by
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr (by simp [Cert.ev, wd, Cert.lt])

variable {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)

omit H I hm in
include xb xc in
lemma chi_wd (i : ℕ) : χ (Cert.ev a b c (wd i)) = (-1) ^ i := by
  induction i with
  | zero => simp [Cert.ev, wd]
  | succ i ih =>
    have : wd (i + 1) = wd i ++ [1 + i % 2] := by simp [wd, List.range_succ]
    rw [this, Cert.ev_append, map_mul, ih, pow_succ]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, Cert.ev, Cert.lt, xb, xc]

include xa xb xc in
/-- **Only one turn besides `b`.** -/
theorem one_turn [Finite G] (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hv : 12 < Nat.card (G ⧸ D)) :
    ∃ r, ∀ x ∈ D, x ≠ 1 → x ≠ b → (∃ y ∈ D, ∃ z ∈ D, a * x * a = y * a * z) → x = r := by
  have a2 := I.a2
  have b2 := I.b2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
  have hbr : a * b * a = b * a * b := by simpa [mul_assoc] using H.braid
  -- the three turns are equal
  have key : ∀ x ∈ D, x ≠ 1 → x ≠ b → (∃ y ∈ D, ∃ z ∈ D, a * x * a = y * a * z) →
      ∃ i < 8, 2 ≤ i ∧ i % 2 = 1 ∧ x = Cert.ev a b c (wd i) ∧ Cert.ev a b c (rel3 i i i) = 1 := by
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
    obtain ⟨i, hi, rfl⟩ := exists_wd H I hm hx
    obtain ⟨j, hj, rfl⟩ := exists_wd H I hm hq
    obtain ⟨k, hk, rfl⟩ := exists_wd H I hm hr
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
    rcases one_all hi hj hk (two h1 h2) (two q1 q2) (two r1 r2) hpar with ⟨rfl, rfl⟩ | h3
    · exact ⟨i, hi, two h1 h2, by omega, rfl, hrel⟩
    · have := le_of_rels H I hm one_ok (ws := [rel3 i j k]) (by simpa using hrel) h3
      omega
  by_cases hex : ∃ x ∈ D, x ≠ 1 ∧ x ≠ b ∧ ∃ y ∈ D, ∃ z ∈ D, a * x * a = y * a * z
  swap
  · exact ⟨1, fun x hx h1 h2 h3 => absurd ⟨x, hx, h1, h2, h3⟩ hex⟩
  obtain ⟨x, hx, h1, h2, h3⟩ := hex
  refine ⟨x, fun x' hx' h1' h2' h3' => ?_⟩
  obtain ⟨i, hi, hi2, hio, rfl, hri⟩ := key x hx h1 h2 h3
  obtain ⟨j, hj, hj2, hjo, rfl, hrj⟩ := key x' hx' h1' h2' h3'
  by_contra hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  have h4 := pairs_all ⟨i, hi⟩ ⟨j, hj⟩ hi2 hj2 hio hjo (by simpa using hij)
  have := le_of_rels H I hm pairs_ok (ws := [rel3 i i i, rel3 j j j]) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption) h4
  omega

end

end EvenEight
