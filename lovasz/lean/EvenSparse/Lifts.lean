import EvenRefl.Several
import Reflection.Main

/-! Switching several lifts of a hexagon over a normal subgroup `K = ⟨(bc)ⁿ⟩`. The two other vertices of
the hexagon are arbitrary unions of cycles: on each of them one gets from an element `y` to
`y(cb)ⁿb` without passing other lifts of the hexagon. -/

namespace EvenSparse

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Reflection
open EvenRefl (RotN)

universe u w

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- From `y` one gets to `y(cb)ⁿb` if the only removed edges are those of the `K`-translates of `y`. -/
def Round (a b c : G) (n : ℕ) (col : G → G) (y : G) : Prop := ∀ C : Set G,
  (∀ w ∈ C, (fac a b c col).Reachable y w → ∃ κ ∈ Ker b c n, w = κ * y ∨ w = κ * y * b) →
    (cutFac a b c col C).Reachable y (y * ((b * c) ^ n)⁻¹ * b)

section
variable {n : ℕ} {col : G → G} {χ : G →* ℤˣ}

lemma cut_mul {C : Set G} {κ x y : G} (hκ : ∀ z, col (κ * z) = col z) (hC : ∀ z, κ * z ∈ C → z ∈ C)
    (h : (cutFac a b c col C).Reachable x y) : (cutFac a b c col C).Reachable (κ * x) (κ * y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons u v w h _ ih =>
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨?_, ?_, ?_⟩) ih
    · obtain ⟨s, h1, rfl, h2, h3, h4, h5⟩ := h.1
      exact ⟨s, h1, by group, by rwa [hκ], fun h => h3 (mul_left_cancel h), h4, by rwa [hκ]⟩
    · rintro ⟨h1, h2⟩
      exact h.2.1 ⟨by rw [mul_assoc] at h1; exact mul_left_cancel h1, hC _ h2⟩
    · rintro ⟨h1, h2⟩
      exact h.2.2 ⟨by rw [mul_assoc] at h1; exact mul_left_cancel h1, hC _ h2⟩

/-- **The lifts of one hexagon.** The other two vertices of the hexagon of `e` are different from each
other and from that of `e`, also modulo `K`. -/
lemma exists_lifts [Finite G] (O : RotN a b c n) (H : Pts a b c D) (I : Invs a b c)
    (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x) {e : G}
    (hfree : ∀ x ∈ hexagon a b e, col x = a)
    (h1 : Round a b c n col (e * a)) (h2 : Round a b c n col (e * b * a))
    (s1 : ∀ κ ∈ Ker b c n, ¬ (fac a b c col).Reachable e (κ * (e * a)))
    (s2 : ∀ κ ∈ Ker b c n, ¬ (fac a b c col).Reachable e (κ * (e * b * a)))
    (s3 : ∀ κ ∈ Ker b c n, ¬ (fac a b c col).Reachable (e * a) (κ * (e * b * a)))
    (hb : ∀ x ∈ hexagon a b e, (fac a b c col).Reachable x (x * b)) :
    ∃ ζ ∈ Ker b c n, ∃ g, 0 < g ∧
      (∀ i < g, ∀ j < g, (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * e) → i = j) ∧
      (∀ κ ∈ Ker b c n, ∃ i < g, (fac a b c col).Reachable (κ * e) (ζ ^ i * e)) ∧
      ∀ g' ≤ g, Odd g' → Lifts a b c col χ ζ e g' := by
  classical
  set K := Ker b c n with hK
  set ζ₀ := (b * c) ^ n with hζ₀
  set ζ := e * ζ₀ * e⁻¹ with hζ
  have hN := O.normal
  have hz0 : ζ₀ ∈ K := Subgroup.mem_zpowers _
  have hz : ζ ∈ K := hN.conj_mem _ hz0 _
  have hzp : ∀ i : ℕ, ζ ^ i ∈ K := fun i => K.pow_mem hz i
  have hord : orderOf ζ = orderOf ζ₀ := by
    rw [hζ]; exact (MulAut.conj e).orderOf_eq ζ₀
  have za : ∀ i : ℤ, a * ζ₀ ^ i = ζ₀ ^ (-i) * a := by
    have h := conj_a I H.braid O.dvd hN
    intro i
    have h3 : a * ζ₀ * a⁻¹ = ζ₀⁻¹ := by rw [inv_eq_of_mul_eq_one_left I.a2]; exact h
    have h4 : a * ζ₀ ^ i * a⁻¹ = ζ₀ ^ (-i) := by rw [← conj_zpow, h3, inv_zpow, zpow_neg]
    rw [← h4]; group
  have zb : ∀ i : ℤ, b * ζ₀ ^ i = ζ₀ ^ (-i) * b := by
    have h := CoreWalk.conj_b (n := n) I
    intro i
    have h3 : b * ζ₀ * b⁻¹ = ζ₀⁻¹ := by rw [inv_eq_of_mul_eq_one_left I.b2]; exact h
    have h4 : b * ζ₀ ^ i * b⁻¹ = ζ₀ ^ (-i) := by rw [← conj_zpow, h3, inv_zpow, zpow_neg]
    rw [← h4]; group
  have ze : ∀ i : ℤ, ζ ^ i * e = e * ζ₀ ^ i := fun i => by rw [hζ, conj_zpow]; group
  have r1 : ∀ i : ℕ, ζ ^ (i + 1) * (e * a * b) = ζ ^ i * (e * a) * ζ₀⁻¹ * b := by
    intro i
    have k1 := ze (i + 1)
    have k2 := ze i
    have k3 := za (i + 1)
    have k4 := za i
    calc ζ ^ (i + 1) * (e * a * b) = (ζ ^ ((i : ℤ) + 1) * e) * a * b := by
          rw [← Nat.cast_succ, zpow_natCast]; simp only [mul_assoc]
      _ = e * (ζ₀ ^ (- -((i : ℤ) + 1)) * a) * b := by rw [k1, neg_neg]; group
      _ = e * (ζ₀ ^ (- -(i : ℤ)) * a) * ζ₀⁻¹ * b := by
          rw [← za, ← za, neg_add, zpow_add, zpow_neg_one]; group
      _ = (ζ ^ (i : ℤ) * e) * a * ζ₀⁻¹ * b := by rw [k2, neg_neg]; group
      _ = _ := by rw [zpow_natCast]; group
  have r2 : ∀ i : ℕ, ζ ^ i * (e * b * a * b) = ζ ^ (i + 1) * (e * b * a) * ζ₀⁻¹ * b := by
    have hba : ∀ i : ℤ, b * a * ζ₀ ^ i = ζ₀ ^ i * (b * a) := fun i => by
      rw [mul_assoc, za, ← mul_assoc, zb, neg_neg, mul_assoc]
    intro i
    symm
    calc ζ ^ (i + 1) * (e * b * a) * ζ₀⁻¹ * b
        = (ζ ^ ((i : ℤ) + 1) * e) * (b * a * ζ₀ ^ (-1 : ℤ)) * b := by
          rw [← Nat.cast_succ, zpow_natCast, zpow_neg_one]; simp only [mul_assoc]
      _ = e * ζ₀ ^ (i : ℤ) * (b * a) * b := by rw [ze, hba, zpow_add_one]; group
      _ = (ζ ^ (i : ℤ) * e) * (b * a) * b := by rw [ze]
      _ = _ := by rw [zpow_natCast]; group
  have cc : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e), col x = a := by
    intro i x hx
    have h3 : ∃ y ∈ hexagon a b e, x = ζ ^ i * y := by
      rcases Lifts.mem_hex hx with h | h | h | h | h | h <;> rw [h]
      · exact ⟨e, mem_hexagon.2 (by simp), rfl⟩
      · exact ⟨e * b, mem_hexagon.2 (by simp), by group⟩
      · exact ⟨e * a, mem_hexagon.2 (by simp), rfl⟩
      · exact ⟨e * a * b, mem_hexagon.2 (by simp), by group⟩
      · exact ⟨e * b * a, mem_hexagon.2 (by simp), rfl⟩
      · exact ⟨e * b * a * b, mem_hexagon.2 (by simp), by group⟩
    obtain ⟨y, hy, rfl⟩ := h3
    rw [hinv _ (hzp i)]; exact hfree y hy
  have hRz : ∀ {x y : G}, (fac a b c col).Reachable x y → ∀ k ∈ K,
      (fac a b c col).Reachable (k * x) (k * y) := fun h k hk => reach_mul (hinv k hk) h
  -- the number of lifts of the cycle of `e`
  have hex : ∃ g, 0 < g ∧ (fac a b c col).Reachable e (ζ ^ g * e) :=
    ⟨orderOf ζ, orderOf_pos ζ, by rw [pow_orderOf_eq_one, one_mul]⟩
  set g := Nat.find hex with hg
  obtain ⟨g0, gR⟩ := Nat.find_spec hex
  rw [← hg] at g0 gR
  have gmin : ∀ m, 0 < m → (fac a b c col).Reachable e (ζ ^ m * e) → g ≤ m := fun m h3 h4 =>
    Nat.find_min' hex ⟨h3, h4⟩
  have gmul : ∀ k, (fac a b c col).Reachable e (ζ ^ (g * k) * e) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have := hRz gR _ (hzp (g * k))
      rwa [← mul_assoc, ← pow_add] at this
  have gmod : ∀ m, (fac a b c col).Reachable (ζ ^ m * e) (ζ ^ (m % g) * e) := by
    intro m
    have := hRz (gmul (m / g)) _ (hzp (m % g))
    rw [← mul_assoc, ← pow_add, Nat.mod_add_div] at this
    exact this.symm
  have gdvd : g ∣ orderOf ζ := by
    refine Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos fun h => ?_)
    have h3 := gmod (orderOf ζ)
    rw [pow_orderOf_eq_one, one_mul] at h3
    have := gmin _ h h3
    have := Nat.mod_lt (orderOf ζ) g0
    omega
  have sep : ∀ {x y : G}, (∀ κ ∈ K, ¬ (fac a b c col).Reachable x (κ * y)) → ∀ i j : ℕ,
      ¬ (fac a b c col).Reachable (ζ ^ i * x) (ζ ^ j * y) := fun h i j h' => by
    have h3 := hRz h' _ (K.inv_mem (hzp i))
    rw [inv_mul_cancel_left, ← mul_assoc] at h3
    exact h _ (K.mul_mem (K.inv_mem (hzp i)) (hzp j)) h3
  -- the lifts on a vertex
  have rnd : ∀ y, y = e * a ∨ y = e * b * a → Round a b c n col y → ∀ i : ℕ,
      (cutFac a b c col (liftSet a b ζ e)).Reachable (ζ ^ i * y) (ζ ^ i * y * ζ₀⁻¹ * b) := by
    intro y hy h i
    have hdn : ∀ i : ℕ, ∀ z, ζ ^ i * z ∈ liftSet a b ζ e → z ∈ liftSet a b ζ e := by
      rintro i z ⟨k, hk⟩
      refine ⟨i * (orderOf ζ - 1) + k, ?_⟩
      have h3 : ζ ^ (i * (orderOf ζ - 1) + k) = (ζ ^ i)⁻¹ * ζ ^ k := by
        rw [eq_inv_mul_iff_mul_eq, ← pow_add, ← add_assoc, pow_add]
        have h5 := orderOf_pos ζ
        rw [show i + i * (orderOf ζ - 1) = orderOf ζ * i by
          obtain ⟨o, ho⟩ : ∃ o, orderOf ζ = o + 1 := ⟨orderOf ζ - 1, by omega⟩
          rw [ho, Nat.add_sub_cancel]; ring, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      have h4 : z = (ζ ^ i)⁻¹ * (ζ ^ i * z) := by group
      rw [h3, h4]
      rcases Lifts.mem_hex hk with h | h | h | h | h | h <;> rw [h] <;> refine mem_hexagon.2 ?_ <;>
        simp only [mul_assoc, true_or, or_true]
    have := cut_mul (κ := ζ ^ i) (hinv _ (hzp i)) (hdn i) (h (liftSet a b ζ e) ?_)
    · simpa only [mul_assoc] using this
    rintro w ⟨k, hk⟩ hw
    have hzk := hzp k
    have m0 := mem_hexagon_self (a := a) (b := b) e
    have b1 := hRz (hb e m0) _ hzk
    have b2 := hRz (hb (e * a) (mem_hexagon.2 (by simp))) _ hzk
    have b3 := hRz (hb (e * b * a) (mem_hexagon.2 (by simp))) _ hzk
    have s1' : ∀ {y}, (∀ κ ∈ K, ¬ (fac a b c col).Reachable e (κ * y)) →
        ¬ (fac a b c col).Reachable y (ζ ^ k * e) := fun hy h => sep hy k 0 (by
      rw [pow_zero, one_mul]; exact h.symm)
    have s3' : ¬ (fac a b c col).Reachable (e * b * a) (ζ ^ k * (e * a)) := fun h => sep s3 k 0 (by
      rw [pow_zero, one_mul]; exact h.symm)
    rcases hy with rfl | rfl <;> rcases Lifts.mem_hex hk with h | h | h | h | h | h
    · exact absurd (h ▸ hw) (s1' s1)
    · exact absurd ((h ▸ hw).trans (by simpa only [mul_assoc] using b1.symm)) (s1' s1)
    · exact ⟨_, hzk, Or.inl h⟩
    · exact ⟨_, hzk, Or.inr h⟩
    · exact absurd (h ▸ hw) (s3 _ hzk)
    · exact absurd ((h ▸ hw).trans (by simpa only [mul_assoc] using b3.symm)) (s3 _ hzk)
    · exact absurd (h ▸ hw) (s1' s2)
    · exact absurd ((h ▸ hw).trans (by simpa only [mul_assoc] using b1.symm)) (s1' s2)
    · exact absurd (h ▸ hw) s3'
    · exact absurd ((h ▸ hw).trans (by simpa only [mul_assoc] using b2.symm)) s3'
    · exact ⟨_, hzk, Or.inl h⟩
    · exact ⟨_, hzk, Or.inr h⟩
  have hlt : ∀ i j, i < j → j < g → ¬ (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * e) := by
    intro i j hij hj h
    have h3 := hRz h _ (K.inv_mem (hzp i))
    rw [inv_mul_cancel_left, ← mul_assoc] at h3
    have h4 : (ζ ^ i)⁻¹ * ζ ^ j = ζ ^ (j - i) := by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add]; congr 1; omega
    rw [h4] at h3
    have := gmin _ (by omega) h3
    omega
  have hdist : ∀ i < g, ∀ j < g, (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * e) → i = j := by
    intro i hi j hj h
    rcases lt_trichotomy i j with h3 | h3 | h3
    · exact absurd h (hlt i j h3 hj)
    · exact h3
    · exact absurd h.symm (hlt j i h3 hi)
  refine ⟨ζ, hz, g, g0, hdist, ?_, fun g' hg' ho => ⟨ho, hg'.trans (Nat.le_of_dvd (orderOf_pos _) gdvd),
    sign_K xb xc hz, cc, fun i hi j hj => hdist i (by omega) j (by omega), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro κ hκ
    have hfin : κ ∈ Subgroup.zpowers ζ := by
      have h3 : Subgroup.zpowers ζ = K := by
        refine Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hz) ?_
        rw [hK, Nat.card_zpowers, Nat.card_zpowers, hord]
      rwa [h3]
    obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.2 hfin : κ ∈ Submonoid.powers ζ)
    refine ⟨m % g, Nat.mod_lt _ g0, ?_⟩
    rw [← hm]; exact gmod m
  · exact fun i j h => sep s1 i j h
  · exact fun i j h => sep s2 i j h
  · exact fun i j h => sep s3 i j h
  · intro i
    rw [r1]; exact rnd _ (Or.inl rfl) h1 i
  · intro i
    rw [r2]; exact (rnd _ (Or.inr rfl) h2 (i + 1)).symm

end

end EvenSparse
