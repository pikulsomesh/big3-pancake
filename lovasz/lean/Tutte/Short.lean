import Tutte.Group

/-! Lemmas 1 and 2 of `CONNECTED.md`: shortest mixed rings. Double arcs are allowed here, so a ring is
given by its entries, the even vertices `e i` at which it enters its hexagons. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tutte

open Classical

variable {G : Type*} [Group G]

/-- one step of a ring: entered at `g`, the hexagon is left at `ga`, `gb` or `gaba`, along the `c`-edge -/
def Step (a b c g h : G) : Prop := h = g * a * c ∨ h = g * b * c ∨ h = g * (a * b * a) * c

/-- a ring with `n` steps, given by its entries -/
structure Ent (a b c : G) (χ : G →* ℤˣ) (n : ℕ) (e : ℤ → G) : Prop where
  pos : 0 < n
  per : ∀ i, e (i + n) = e i
  even : ∀ i, χ (e i) = 1
  /-- the hexagons are different -/
  inj : ∀ i j, (e i : G ⧸ T0 a b) = e j → i < j + n → j < i + n → i = j
  step : ∀ i, Step a b c (e i) (e (i + 1))

/-- not all letters are `a`, and not all are `b` -/
def Mixed (a b c : G) (e : ℤ → G) : Prop :=
  ¬ (∀ i, e (i + 1) = e i * a * c) ∧ ¬ (∀ i, e (i + 1) = e i * b * c)

/-- a mixed ring with the fewest steps -/
def Shortest (a b c : G) (χ : G →* ℤˣ) (n : ℕ) (e : ℤ → G) : Prop :=
  Ent a b c χ n e ∧ Mixed a b c e ∧ ∀ n' e', Ent a b c χ n' e' → Mixed a b c e' → n ≤ n'

/-- a point is a coset of `⟨b, c⟩` -/
abbrev D0 (b c : G) : Subgroup G := Subgroup.closure {b, c}

/-- the hexagon of `g` is on the ring -/
def On (a b : G) (e : ℤ → G) (g : G) : Prop := ∃ i, (g : G ⧸ T0 a b) = e i

/-- `F` is the 2-factor after toggling the ring in the cycles of `b`- and `c`-edges: outside the ring no
`a`-edge is used, and at a hexagon of the ring exactly the `c`-edges at entry and exit are missing -/
structure Tog (a b c : G) (e : ℤ → G) (F : G → G → Prop) : Prop extends Fac a b c F where
  off : ∀ g, ¬ On a b e g → ¬ F g (g * a)
  on : ∀ i (g : G), (g : G ⧸ T0 a b) = e i → (¬ F g (g * c) ↔ g = e i ∨ g = e (i + 1) * c)

/-- toggling does not touch the point `w`: all its edges are still there -/
def Unt (b c : G) (F : G → G → Prop) (w : G ⧸ D0 b c) : Prop :=
  ∀ g : G, (g : G ⧸ D0 b c) = w → F g (g * b) ∧ F g (g * c)

variable {a b c : G} {χ : G →* ℤˣ}

namespace Hex
variable (H : Hex a b c χ)
include H

lemma db (g : G) : ((g * b : G) : G ⧸ D0 b c) = g := by
  rw [QuotientGroup.eq]; simpa using (D0 b c).inv_mem (Subgroup.subset_closure (by simp))
lemma dc (g : G) : ((g * c : G) : G ⧸ D0 b c) = g := by
  rw [QuotientGroup.eq]; simpa using (D0 b c).inv_mem (Subgroup.subset_closure (by simp))
lemma dbc (g : G) (k : ℕ) : ((g * (b * c) ^ k : G) : G ⧸ D0 b c) = g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ← mul_assoc, H.dc, H.db, ih]
lemma sbc (g : G) (k : ℕ) : χ (g * (b * c) ^ k) = χ g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ← mul_assoc, H.sc, H.sb, neg_neg, ih]

lemma e6 (g : G) : g * b * a * (a * b * a) = g * a := by simp only [← mul_assoc, H.aa, H.bb]
lemma bab (g : G) : g * b * a * b = g * (a * b * a) := by rw [H.br]; simp only [← mul_assoc]

/-- a hexagon of the ring at an untouched point: the letter is `a`, and the point is the one that the
ring does not use -/
lemma unt_on {n : ℕ} {e : ℤ → G} {F : G → G → Prop} (hR : Ent a b c χ n e) (hF : Tog a b c e F) {w : G ⧸ D0 b c}
    (hw : Unt b c F w) {i : ℤ} {g : G} (g1 : (g : G ⧸ T0 a b) = e i) (g2 : (g : G ⧸ D0 b c) = w) :
    e (i + 1) = e i * a * c ∧ ((e i * b * a : G) : G ⧸ D0 b c) = w ∧ (e i : G ⧸ D0 b c) ≠ w := by
  have he : (e i : G ⧸ D0 b c) ≠ w := fun h => (hF.on i (e i) rfl).2 (Or.inl rfl) (hw _ h).2
  have hc : ¬ F (e i) (e i * c) := (hF.on i _ rfl).2 (Or.inl rfl)
  have hba : ((e i * b * a : G) : G ⧸ T0 a b) = e i := by rw [H.ka, H.kb]
  -- the point at `ea`
  have w1 : ((e i * a : G) : G ⧸ D0 b c) = w → e (i + 1) ≠ e i * a * c ∧ False := by
    intro h
    have h1 := hF.two (e i)
    have h2 := hF.two (e i * a)
    have h3 := hw _ h
    rw [H.aa] at h2
    have h4 : F (e i * a) (e i) := hF.symm _ _ (by tauto)
    tauto
  have hx : ((e (i + 1) * c : G) : G ⧸ T0 a b) = e i := by
    rcases hR.step i with h | h | h <;> rw [h, H.cc]
    exacts [H.ka _, H.kb _, H.kaba _]
  have hc' : ¬ F (e (i + 1) * c) (e (i + 1) * c * c) := (hF.on i _ hx).2 (Or.inr rfl)
  have hp : ((e i * b * a : G) : G ⧸ D0 b c) = w := by
    have hh : g = e i * ((e i)⁻¹ * g) := by group
    rcases H.six (QuotientGroup.eq.1 g1.symm) with h | h | h | h | h | h <;> rw [h] at hh <;> rw [hh] at g2
    · rw [mul_one] at g2; exact absurd g2 he
    · exact (w1 g2).2.elim
    · rw [← mul_assoc, H.db] at g2; exact (w1 g2).2.elim
    · rw [← g2, ← H.bab, H.db]
    · rw [← g2, ← mul_assoc]
    · rw [H.db] at g2; exact absurd g2 he
  refine ⟨?_, hp, he⟩
  rcases hR.step i with h | h | h
  · exact h
  · exfalso
    rw [h, H.cc] at hc'
    have h1 := hF.two (e i * b)
    have h2 := hF.two (e i * b * a)
    have h3 := hw _ hp
    rw [H.aa] at h2
    have h4 : F (e i * b * a) (e i * b) := hF.symm _ _ (by tauto)
    tauto
  · exfalso
    rw [h, H.cc] at hc'
    exact hc' (hw _ (by rw [← H.bab, H.db, hp])).2

variable [Fintype G]

/-- elements of `⟨b, c⟩` -/
lemma mem_D {d : G} (hd : d ∈ D0 b c) : ∃ k : ℕ, d = (b * c) ^ k ∨ d = (b * c) ^ k * b := by
  have hm := orderOf_pos (b * c)
  have step : ∀ x : G, (∃ k : ℕ, x = (b * c) ^ k ∨ x = (b * c) ^ k * b) → ∀ y ∈ ({b, c} : Set G),
      ∃ k : ℕ, x * y = (b * c) ^ k ∨ x * y = (b * c) ^ k * b := by
    rintro x ⟨k, hk⟩ y (rfl | hy)
    · rcases hk with rfl | rfl
      · exact ⟨k, Or.inr rfl⟩
      · exact ⟨k, Or.inl (H.bb _)⟩
    · rw [Set.mem_singleton_iff] at hy; subst hy
      rcases hk with rfl | rfl
      · refine ⟨k + (orderOf (b * y) - 1), Or.inr ?_⟩
        have : (b * y) ^ (k + (orderOf (b * y) - 1)) * b * y = (b * y) ^ k := by
          rw [mul_assoc, ← pow_succ, show k + (orderOf (b * y) - 1) + 1 = k + orderOf (b * y) by omega, pow_add,
            pow_orderOf_eq_one, mul_one]
        rw [← this, H.cc]
      · exact ⟨k + 1, Or.inl (by rw [pow_succ, mul_assoc])⟩
  induction hd using Subgroup.closure_induction_right with
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul_right x _ y hy ih => exact step x ih y hy
  | mul_inv_cancel x _ y hy ih =>
    have : y⁻¹ = y := by
      rcases hy with rfl | hy
      · exact inv_eq_of_mul_eq_one_left H.b2
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact inv_eq_of_mul_eq_one_left H.c2
    rw [this]; exact step x ih y hy

/-- two even vertices of a point -/
lemma even_D {g h : G} (g1 : χ g = 1) (h1 : χ h = 1) (hd : (g : G ⧸ D0 b c) = h) : ∃ k : ℕ, h = g * (b * c) ^ k := by
  obtain ⟨k, hk⟩ := H.mem_D (QuotientGroup.eq.1 hd)
  refine ⟨k, ?_⟩
  rcases hk with hk | hk
  · rw [← hk, mul_inv_cancel_left]
  · exfalso
    have e : h = g * (b * c) ^ k * b := by rw [mul_assoc, ← hk, mul_inv_cancel_left]
    rw [e, H.sb, H.sbc, g1] at h1; exact absurd h1 (by decide)

omit [Fintype G] in
/-- two even vertices in the same hexagon and the same point are equal, unless there is only one point -/
lemma even_eq (haD : a ∉ D0 b c) {g h : G} (g1 : χ g = 1) (h1 : χ h = 1) (hd : (g : G ⧸ D0 b c) = h)
    (ht : (g : G ⧸ T0 a b) = h) : g = h := by
  have hb : b ∈ D0 b c := Subgroup.subset_closure (by simp)
  have hd' := QuotientGroup.eq.1 hd
  rcases H.three ht (g1.trans h1.symm) with h | h | h
  · exact h.symm
  · rw [h, inv_mul_cancel_left] at hd'
    exact absurd ((Subgroup.mul_mem_cancel_right _ hb).1 hd') haD
  · rw [h, inv_mul_cancel_left] at hd'
    exact absurd ((Subgroup.mul_mem_cancel_left _ hb).1 hd') haD

/-- **Rerouting** (proof of Lemma 1). The ring meets an untouched point `w` at positions `i` and `i + d`.
If going around `w` from the first hexagon, one meets the ring again after `u` steps, and there, then
`d ≤ u`. -/
lemma reroute {n : ℕ} {e : ℤ → G} (hS : Shortest a b c χ n e) (haD : a ∉ D0 b c) {i : ℤ} {d u : ℕ} (d0 : 0 < d) (dn : d < n)
    (u0 : 0 < u) (hl : e (i + d + 1) = e (i + d) * a * c) (hu : e (i + d) * b * a = e i * b * a * (b * c) ^ u)
    (hno : ∀ k, 0 < k → k < u → ¬ On a b e (e i * b * a * (b * c) ^ k)) : d ≤ u := by
  obtain ⟨hR, -, hmin⟩ := hS
  set x := e i * b * a with hx
  have x1 : χ x = 1 := by rw [hx, H.sa, H.sb, neg_neg, hR.even]
  have xT : (x : G ⧸ T0 a b) = e i := by rw [hx, H.ka, H.kb]
  have en : e (i + n) = e i := hR.per i
  -- the hexagons strictly between are different from each other
  have hface : ∀ k l, 0 < k → k < l → l < u → ((x * (b * c) ^ k : G) : G ⧸ T0 a b) ≠ ((x * (b * c) ^ l : G) : G ⧸ T0 a b) := by
    intro k l k0 hkl hl' h
    have h1 := H.even_eq haD (by rw [H.sbc, x1]) (by rw [H.sbc, x1]) (by rw [H.dbc, H.dbc]) h
    have h2 : (b * c) ^ (l - k) = 1 := by
      have := mul_left_cancel h1
      rw [show l = k + (l - k) by omega, pow_add] at this
      exact (mul_eq_left.1 this.symm)
    refine hno (u - (l - k)) (by omega) (by omega) ⟨i + d, ?_⟩
    have h3 : x * (b * c) ^ (u - (l - k)) = x * (b * c) ^ u := by
      conv_rhs => rw [show u = u - (l - k) + (l - k) by omega, pow_add, h2, mul_one]
    rw [h3, ← hu, H.ka, H.kb]
  let f : ℕ → G := fun k => if k = 0 then x * (b * c) ^ u else if k ≤ n - d then e (i + d + k) else x * (b * c) ^ (k - (n - d))
  have f0 : f 0 = x * (b * c) ^ u := rfl
  have f1 : ∀ k, 0 < k → k ≤ n - d → f k = e (i + d + k) := fun k h1 h2 => by simp [f, h1.ne', h2]
  have f2 : ∀ k, 0 < k → f (n - d + k) = x * (b * c) ^ k := fun k h1 => by
    simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have cs : ∀ k < n - d + u, k = 0 ∨ (0 < k ∧ k ≤ n - d) ∨ ∃ l, 0 < l ∧ l < u ∧ k = n - d + l := fun k hk => by
    rcases (by omega : k = 0 ∨ (0 < k ∧ k ≤ n - d) ∨ n - d < k) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨k - (n - d), by omega, by omega, by omega⟩)]
  have fT0 : (f 0 : G ⧸ T0 a b) = e (i + d) := by rw [f0, ← hu, H.ka, H.kb]
  have lt_inj : ∀ j k, j < k → k < n - d + u → (f j : G ⧸ T0 a b) ≠ f k := by
    intro j k hjk hk h
    rcases cs k hk with rfl | ⟨k1, k2⟩ | ⟨l, l1, l2, rfl⟩
    · omega
    · rw [f1 k k1 k2] at h
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [fT0] at h; have := hR.inj _ _ h (by omega) (by omega); omega
      · rw [f1 j hj (by omega)] at h; have := hR.inj _ _ h (by omega) (by omega); omega
    · rw [f2 l l1] at h
      rcases cs j (by omega) with rfl | ⟨k1, k2⟩ | ⟨l', l3, l4, rfl⟩
      · rw [fT0] at h; exact hno l l1 l2 ⟨_, h.symm⟩
      · rw [f1 j k1 k2] at h; exact hno l l1 l2 ⟨_, h.symm⟩
      · rw [f2 l' l3] at h; exact hface l' l l3 (by omega) l2 h
  have fi : ∀ j < n - d + u, ∀ k < n - d + u, (f j : G ⧸ T0 a b) = f k → j = k := fun j hj k hk h => by
    rcases lt_trichotomy j k with h' | h' | h'
    exacts [absurd h (lt_inj j k h' hk), h', absurd h.symm (lt_inj k j h' hj)]
  have hfs : ∀ k < n - d + u, Step a b c (f k) (f (k + 1)) := by
    intro k hk
    rcases cs k hk with rfl | ⟨k1, k2⟩ | ⟨l, l1, l2, rfl⟩
    · rw [f0, zero_add, f1 1 one_pos (by omega), ← hu]
      exact Or.inr (Or.inr (by rw [H.e6]; exact_mod_cast hl))
    · rcases k2.lt_or_eq with h | h
      · rw [f1 k k1 k2, f1 (k + 1) (by omega) (by omega)]
        have := hR.step (i + d + k)
        rwa [show i + d + (k : ℤ) + 1 = i + d + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
      · rw [f1 k k1 k2, h, f2 1 one_pos, show i + d + ((n - d : ℕ) : ℤ) = i + n by omega, en, pow_one]
        exact Or.inr (Or.inr (by rw [hx, ← mul_assoc, H.bab]))
    · rw [f2 l l1, show n - d + l + 1 = n - d + (l + 1) by omega, f2 (l + 1) (by omega)]
      exact Or.inr (Or.inl (by rw [pow_succ]; simp only [mul_assoc]))
  have h01 : f (0 + 1) = f 0 * (a * b * a) * c := by
    rw [f0, zero_add, f1 1 one_pos (by omega), ← hu, H.e6]; exact_mod_cast hl
  obtain ⟨r, R, ⟨j, T⟩, hr⟩ := Rg.mk' (E := Step a b c) (T := fun _ g h => h = g * (a * b * a) * c) (N := n - d + u) (by omega) f
    (by rw [f2 u u0, f0]) (fun j hj k hk h => fi j hj k hk (by rw [h])) hfs (Or.inr h01)
  have ev : ∀ k < n - d + u, χ (f k) = 1 := by
    intro k hk
    rcases cs k hk with rfl | ⟨k1, k2⟩ | ⟨l, l1, l2, rfl⟩
    · rw [f0, H.sbc, x1]
    · rw [f1 k k1 k2, hR.even]
    · rw [f2 l l1, H.sbc, x1]
  have := hmin (n - d + u) r ⟨R.pos, R.per, fun j => by obtain ⟨k, hk, h⟩ := hr j; rw [h, ev k hk], fun j k h h1 h2 => by
      obtain ⟨j', hj, ej⟩ := hr j
      obtain ⟨k', hk, ek⟩ := hr k
      rw [ej, ek] at h
      exact R.inj j k (by rw [ej, ek, fi j' hj k' hk h]) h1 h2, R.arc⟩
    ⟨fun h => H.ab1 (by
        have h1 := h j
        rw [T] at h1
        have h2 := mul_left_cancel (mul_right_cancel h1)
        exact mul_right_cancel (h2.trans (one_mul a).symm)), fun h => H.ab2 (by
        have h1 := h j
        rw [T] at h1
        have h2 := mul_left_cancel (mul_right_cancel h1)
        rw [← H.aa (a * b), h2])⟩
  omega

omit [Fintype G] in
lemma no_a {n : ℕ} {e : ℤ → G} {F : G → G → Prop} (hR : Ent a b c χ n e) (hF : Tog a b c e F) {w : G ⧸ D0 b c}
    (hw : Unt b c F w) {i : ℤ} {g : G} (g1 : (g : G ⧸ T0 a b) = e i) (g2 : (g : G ⧸ D0 b c) = w) : a ∉ D0 b c := by
  intro ha
  obtain ⟨-, h1, h2⟩ := H.unt_on hR hF hw g1 g2
  refine h2 (h1 ▸ ?_)
  rw [QuotientGroup.eq, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (Subgroup.subset_closure (by simp)) ha

omit H [Fintype G] in
/-- positions modulo `n` -/
lemma _root_.Tutte.Ent.rep {n : ℕ} {e : ℤ → G} (hR : Ent a b c χ n e) (i j : ℤ) : ∃ d : ℕ, d < n ∧ e (i + d) = e j ∧ e (i + d + 1) = e (j + 1) := by
  have hn : (0 : ℤ) < n := by exact_mod_cast hR.pos
  have h1 : ∀ k : ℕ, ∀ i, e (i + k * n) = e i := by
    intro k; induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [show i + ((k + 1 : ℕ) : ℤ) * n = i + k * n + n by push_cast; ring, hR.per, ih]
  have h2 : ∀ k : ℤ, ∀ i, e (i + k * n) = e i := by
    intro k i
    rcases le_total 0 k with h | h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact h1 m i
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      rw [← h1 m (i + k * n)]; congr 1
      rw [show k = -(m : ℤ) by omega]; ring
  have a1 := Int.emod_nonneg (j - i) hn.ne'
  have a2 := Int.emod_lt_of_pos (j - i) hn
  have a3 := Int.emod_add_mul_ediv (j - i) n
  refine ⟨((j - i) % n).toNat, by omega, ?_, ?_⟩
  · rw [← h2 ((j - i) / n)]; congr 1; rw [Int.toNat_of_nonneg a1]; linarith
  · rw [← h2 ((j - i) / n)]; congr 1; rw [Int.toNat_of_nonneg a1]; linarith

/-- the next hexagon of the ring around an untouched point -/
lemma next {n : ℕ} {e : ℤ → G} {F : G → G → Prop} (hS : Shortest a b c χ n e) (hF : Tog a b c e F) {w : G ⧸ D0 b c}
    (hw : Unt b c F w) {i : ℤ} (hi : ((e i * b * a : G) : G ⧸ D0 b c) = w) {u : ℕ} (u0 : 0 < u)
    (hu : On a b e (e i * b * a * (b * c) ^ u)) (hno : ∀ k, 0 < k → k < u → ¬ On a b e (e i * b * a * (b * c) ^ k))
    (h1 : (b * c) ^ u ≠ 1) : ∃ d : ℕ, 0 < d ∧ d ≤ u ∧ e (i + d) * b * a = e i * b * a * (b * c) ^ u := by
  have hR := hS.1
  have haD := H.no_a hR hF hw (i := i) (by rw [H.ka, H.kb]) hi
  obtain ⟨j, hj⟩ := hu
  have hj' : ((e i * b * a * (b * c) ^ u : G) : G ⧸ D0 b c) = w := by rw [H.dbc, hi]
  obtain ⟨k1, k2, -⟩ := H.unt_on hR hF hw hj hj'
  have ev : ∀ j, χ (e j * b * a) = 1 := fun j => by rw [H.sa, H.sb, neg_neg, hR.even]
  have k3 := H.even_eq haD (ev j) (by rw [H.sbc, ev i]) (k2.trans hj'.symm) (by rw [H.ka, H.kb, hj])
  obtain ⟨d, d1, d2, d3⟩ := hR.rep i j
  have d0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exfalso
      rw [Nat.cast_zero, add_zero] at d2
      rw [d2] at k3; exact h1 (mul_eq_left.1 k3.symm)
    · exact h
  exact ⟨d, d0, H.reroute hS haD d0 d1 u0 (by rw [d3, d2, k1]) (by rw [d2, k3]) hno, by rw [d2, k3]⟩

/-- **Lemma 1.** Let `e` be a shortest mixed ring with `n` steps and `w` a point that toggling it does not
touch. If `w` lies on at least two hexagons of the ring, then `n ≤ |bc|`. -/
theorem lemma1 {n : ℕ} {e : ℤ → G} {F : G → G → Prop} (hS : Shortest a b c χ n e) (hF : Tog a b c e F) {w : G ⧸ D0 b c}
    (hw : Unt b c F w) (h2 : ∃ g h : G, (g : G ⧸ D0 b c) = w ∧ (h : G ⧸ D0 b c) = w ∧ On a b e g ∧ On a b e h ∧
      (g : G ⧸ T0 a b) ≠ h) : n ≤ orderOf (b * c) := by
  have hR := hS.1
  have ev : ∀ j, χ (e j * b * a) = 1 := fun j => by rw [H.sa, H.sb, neg_neg, hR.even]
  obtain ⟨g, h, g1, h1, ⟨p, hp⟩, ⟨q, hq⟩, hgh⟩ := h2
  obtain ⟨-, p2, -⟩ := H.unt_on hR hF hw hp g1
  obtain ⟨-, q2, -⟩ := H.unt_on hR hF hw hq h1
  have hm := orderOf_pos (b * c)
  -- every position at `w` has another one before one turn is complete
  have other : ∀ i, ((e i * b * a : G) : G ⧸ D0 b c) = w → ∃ k, 0 < k ∧ k < orderOf (b * c) ∧ On a b e (e i * b * a * (b * c) ^ k) := by
    have key : ∀ i j, ((e i * b * a : G) : G ⧸ D0 b c) = w → ((e j * b * a : G) : G ⧸ D0 b c) = w →
        (e i : G ⧸ T0 a b) ≠ e j → ∃ k, 0 < k ∧ k < orderOf (b * c) ∧ On a b e (e i * b * a * (b * c) ^ k) := by
      intro i j hi hj hij
      obtain ⟨k, hk⟩ := H.even_D (ev i) (ev j) (hi.trans hj.symm)
      rw [← pow_mod_orderOf] at hk
      refine ⟨k % orderOf (b * c), Nat.pos_of_ne_zero fun h0 => hij ?_, Nat.mod_lt _ hm, j, by rw [← hk, H.ka, H.kb]⟩
      rw [h0, pow_zero, mul_one] at hk
      rw [← H.kb (e i), ← H.ka (e i * b), ← hk, H.ka, H.kb]
    intro i hi
    by_cases h : (e i : G ⧸ T0 a b) = e p
    · exact key i q hi q2 fun h' => hgh (by rw [hp, hq, ← h, h'])
    · exact key i p hi p2 h
  have main : ∀ k : ℕ, ∀ i, ((e i * b * a : G) : G ⧸ D0 b c) = w → 0 < k → On a b e (e i * b * a * (b * c) ^ k) →
      ∃ d : ℕ, 0 < d ∧ d ≤ k ∧ e (i + d) * b * a = e i * b * a * (b * c) ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi k0 hk
      have hex : ∃ u, 0 < u ∧ On a b e (e i * b * a * (b * c) ^ u) := ⟨k, k0, hk⟩
      obtain ⟨u0, hu⟩ := Nat.find_spec hex
      have hno : ∀ l, 0 < l → l < Nat.find hex → ¬ On a b e (e i * b * a * (b * c) ^ l) := fun l l0 hl h =>
        Nat.find_min hex hl ⟨l0, h⟩
      have huk : Nat.find hex ≤ k := Nat.find_min' hex ⟨k0, hk⟩
      obtain ⟨l, l0, l1, hl⟩ := other i hi
      have hul : Nat.find hex ≤ l := Nat.find_min' hex ⟨l0, hl⟩
      generalize Nat.find hex = u at u0 hu hno huk hul
      obtain ⟨d, d0, d1, d2⟩ := H.next hS hF hw hi u0 hu hno (pow_ne_one_of_lt_orderOf u0.ne' (by omega))
      rcases huk.eq_or_lt with rfl | huk
      · exact ⟨d, d0, d1, d2⟩
      have e1 : e i * b * a * (b * c) ^ k = e (i + d) * b * a * (b * c) ^ (k - u) := by
        rw [d2, mul_assoc _ ((b * c) ^ u), ← pow_add, Nat.add_sub_cancel' huk.le]
      rw [e1] at hk ⊢
      obtain ⟨d', d3, d4, d5⟩ := ih (k - u) (by omega) (i + d) (by rw [d2, H.dbc, hi]) (by omega) hk
      exact ⟨d + d', by omega, by omega, by rw [← d5]; push_cast; rw [add_assoc]⟩
  obtain ⟨d, d0, d1, d2⟩ := main (orderOf (b * c)) p p2 hm ⟨p, by rw [pow_orderOf_eq_one, mul_one, H.ka, H.kb]⟩
  rw [pow_orderOf_eq_one, mul_one] at d2
  by_contra hc
  have := hR.inj (p + d) p (by rw [mul_right_cancel (mul_right_cancel d2)]) (by omega) (by omega)
  omega

/-- **Lemma 2.** If there are more than three points, toggling a shortest mixed ring does not cut off a
single untouched point: some hexagon at the point is not on the ring. -/
theorem lemma2 (hbc : b ≠ c) (hv : 3 < Nat.card (G ⧸ D0 b c)) {n : ℕ} {e : ℤ → G} {F : G → G → Prop}
    (hS : Shortest a b c χ n e) (hF : Tog a b c e F) {w : G ⧸ D0 b c} (hw : Unt b c F w) :
    ∃ g : G, (g : G ⧸ D0 b c) = w ∧ ¬ On a b e g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨i, hi⟩ := hcon g rfl
  obtain ⟨l1, l2, -⟩ := H.unt_on hS.1 hF hw hi rfl
  obtain ⟨d, d0, d1, d2⟩ := H.next hS hF hw l2 one_pos (hcon _ (by rw [H.dbc]; exact l2)) (fun k h1 h2 => by omega)
    (by rw [pow_one]; exact fun h => hbc (by rw [← H.cc b, h, one_mul]))
  obtain rfl : d = 1 := by omega
  rw [pow_one, Nat.cast_one, l1] at d2
  -- `c` commutes with `ab`
  have h1 : c * b * a = b * a * c := by
    have h2 : e i * (a * (c * b * a)) = e i * (a * (b * a * c)) := by
      calc _ = e i * a * c * b * a := by simp only [mul_assoc]
        _ = e i * b * a * (b * c) := d2
        _ = e i * (b * a * b) * c := by simp only [mul_assoc]
        _ = _ := by rw [← H.br]; simp only [mul_assoc]
    exact mul_left_cancel (mul_left_cancel h2)
  have h2 : c * (a * b) = a * b * c := by
    have := congrArg (·⁻¹) h1
    simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2] at this
    rw [← this, mul_assoc]
  let P : Set (G ⧸ D0 b c) := {((1 : G) : G ⧸ D0 b c), ((a * b : G) : G ⧸ D0 b c), ((b * a : G) : G ⧸ D0 b c)}
  have one_b : ((b : G) : G ⧸ D0 b c) = (1 : G) := by simpa using H.db 1
  have one_c : ((c : G) : G ⧸ D0 b c) = (1 : G) := by simpa using H.dc 1
  have hP : ∀ y ∈ ({a, b, c} : Set G), ∀ g : G, (g : G ⧸ D0 b c) ∈ P → ((y * g : G) : G ⧸ D0 b c) ∈ P := by
    have sm : ∀ y g h : G, (g : G ⧸ D0 b c) = h → ((y * g : G) : G ⧸ D0 b c) = ((y * h : G) : G ⧸ D0 b c) := by
      intro y g h hgh
      rw [QuotientGroup.eq] at hgh ⊢
      simpa [mul_assoc] using hgh
    have br := H.br
    intro y hy g hg
    rcases hg with hg | hg | hg <;> rw [sm y _ _ hg] <;> rcases hy with rfl | rfl | hy
    · right; left; rw [mul_one, H.db]
    · left; rw [mul_one, one_b]
    · rw [Set.mem_singleton_iff] at hy; subst hy; left; rw [mul_one, one_c]
    · left; rw [← mul_assoc, H.a2, one_mul, one_b]
    · right; right; rw [← mul_assoc, H.db]; rfl
    · rw [Set.mem_singleton_iff] at hy; subst hy; right; left; rw [h2, H.dc]
    · right; right; rw [← mul_assoc, br, H.db]; rfl
    · right; left; rw [← mul_assoc, H.b2, one_mul, H.db]
    · rw [Set.mem_singleton_iff] at hy; subst hy; right; right; rw [← mul_assoc, h1, H.dc]; rfl
  have hall : ∀ g : G, (g : G ⧸ D0 b c) ∈ P := by
    intro g
    have hg : g ∈ Subgroup.closure {a, b, c} := by rw [H.gen]; trivial
    induction hg using Subgroup.closure_induction_left with
    | one => exact Or.inl rfl
    | mul_left y hy x _ ih => exact hP y hy x ih
    | inv_mul_cancel y hy x _ ih =>
      have : y⁻¹ = y := by
        rcases hy with rfl | rfl | hy
        · exact inv_eq_of_mul_eq_one_left H.a2
        · exact inv_eq_of_mul_eq_one_left H.b2
        · rw [Set.mem_singleton_iff] at hy; subst hy; exact inv_eq_of_mul_eq_one_left H.c2
      rw [this]; exact hP y hy x ih
  have hu : (Set.univ : Set (G ⧸ D0 b c)) ⊆ P := fun x _ => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x; exact hall g
  have h5 := Set.ncard_le_ncard hu (Set.toFinite _)
  rw [Set.ncard_univ] at h5
  have h6 : P.ncard ≤ 3 := (Set.ncard_insert_le _ _).trans (by have := Set.ncard_insert_le ((a * b : G) : G ⧸ D0 b c) {((b * a : G) : G ⧸ D0 b c)}; rw [Set.ncard_singleton] at this; omega)
  omega

end Hex

end Tutte

#print axioms Tutte.Hex.lemma1
#print axioms Tutte.Hex.lemma2
