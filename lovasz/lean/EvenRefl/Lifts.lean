import Reflection.Multi

/-! Switching several lifts of a hexagon over a normal subgroup `K = ⟨(bc)ⁿ⟩` of any order. -/

namespace EvenRefl

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Reflection

universe u w

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `K = ⟨(bc)ⁿ⟩`, `n ∣ |bc|`, is a normal subgroup of `G`. -/
structure RotN (a b c : G) (n : ℕ) : Prop where
  pos : 0 < n
  dvd : n ∣ orderOf (b * c)
  normal : (Subgroup.zpowers ((b * c) ^ n)).Normal

section
variable {n : ℕ} {col : G → G} {χ : G →* ℤˣ}

lemma arcN (O : RotN a b c n) (I : Invs a b c) (hb : b ∈ D) (hc : c ∈ D)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1) {y : G} (h : Circle a D col y)
    {C : Set G} (hC : ∀ w ∈ D, y * w ∈ C → w ∈ Ker b c n ∨ w * b ∈ Ker b c n) :
    (cutFac a b c col C).Reachable y (y * ((b * c) ^ n)⁻¹ * b) := by
  have hcb : ∀ j, (c * b) ^ j ∈ D := fun j => D.pow_mem (D.mul_mem hc hb) j
  have hpar : ∀ w ∈ Ker b c n, χ w = 1 := fun w hw => sign_K xb xc hw
  have hno : ∀ j, j + 1 < n → (c * b) ^ (j + 1) ∉ Ker b c n := fun j hj hw => by
    have := least O.dvd (j + 1) (by
      have := (Ker b c n).inv_mem hw
      rwa [← turn_inv I, inv_inv] at this)
    have := Nat.le_of_dvd (by omega) this
    omega
  have key : ∀ j, j + 1 < n → y * (c * b) ^ j * c ∉ C := fun j hj h1 => by
    rw [mul_assoc] at h1
    rcases hC _ (D.mul_mem (hcb j) hc) h1 with h2 | h2
    · have := hpar _ h2; simp [xb, xc] at this
    · rw [mul_assoc, ← pow_succ] at h2; exact hno j hj h2
  have key' : ∀ j, j + 1 < n → y * (c * b) ^ (j + 1) ∉ C := fun j hj h1 => by
    rcases hC _ (hcb _) h1 with h2 | h2
    · exact hno j hj h2
    · have := hpar _ h2; simp [xb, xc] at this
  have hbc : ∀ z : G, z * c ≠ z * b := fun z h => I.bc (mul_left_cancel h).symm
  have e1 : ∀ j, y * (c * b) ^ j * c * b = y * (c * b) ^ (j + 1) := fun j => by
    rw [pow_succ]; simp only [mul_assoc]
  have := arc_raw (b := b) (c := c) (F := cutFac a b c col C) (x := y) O.pos (fun j hj => ⟨?_, ?_, ?_⟩)
    (fun j hj => ⟨?_, ?_, ?_⟩)
  · rwa [turn_b I O.pos] at this
  · exact I.adj h0 (by simp) _ (by rw [h _ (hcb j)]; exact I.ac.symm)
  · exact fun h => hbc _ h.1
  · rintro ⟨h1, -⟩
    refine hbc (y * (c * b) ^ j * c) ?_
    rw [← h1, mul_assoc _ c c, I.c2, mul_one]
  · rw [← e1]
    exact I.adj h0 (by simp) _ (by rw [mul_assoc, h _ (D.mul_mem (hcb j) hc)]; exact I.ab.symm)
  · exact fun h => key j hj h.2
  · exact fun h => key' j hj h.2

/-- An untouched circle is one cycle, also modulo `K`. -/
lemma singleN (O : RotN a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) {x : G} (h : Circle a D col x) {κ : G} (hκ : κ ∈ Ker b c n) :
    (fac a b c col).Reachable x (κ * x) := by
  refine h.reach I h0 H.D_eq ?_
  have hKD : Ker b c n ≤ D := by
    rw [Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
  have := O.normal.conj_mem _ hκ x⁻¹
  rw [inv_inv] at this
  rw [QuotientGroup.eq, ← mul_assoc]
  exact hKD this

/-- **The lifts of one hexagon.** The points `eaD`, `ebaD` are untouched circles. The cycle of `e` has
`g` lifts under `K`, those of `ζ^i e` for `i < g`. For every odd `g' ≤ g` the first `g'` lifts of the
hexagon satisfy `Lifts`. The order of `K` does not matter. -/
lemma exists_liftsN [Finite G] (O : RotN a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x) {e : G}
    (hfree : ∀ x ∈ hexagon a b e, col x = a)
    (h1 : Circle a D col (e * a)) (h2 : Circle a D col (e * b * a)) :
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
  have hKD : K ≤ D := by
    rw [hK, Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
  have hmk : ∀ k ∈ K, ∀ u : G, ((k * u : G) : G ⧸ D) = u := by
    intro k hk u
    rw [QuotientGroup.eq]
    have := hN.conj_mem _ (K.inv_mem hk) u⁻¹
    rw [inv_inv] at this
    rw [mul_inv_rev, mul_assoc]
    exact hKD (by rwa [mul_assoc] at this)
  have hcirc : ∀ {y}, Circle a D col y → ∀ k ∈ K, Circle a D col (k * y) := fun {y} h k hk d hd => by
    rw [mul_assoc, hinv k hk]; exact h d hd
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
  -- the elements of a circle on the lifts of the hexagon
  have hmem : ∀ y w : G, w ∈ D → ∀ i : ℕ, y = e * a ∨ y = e * b * a →
      ζ ^ i * y * w ∈ liftSet a b ζ e → w ∈ K ∨ w * b ∈ K := by
    rintro y w hw i hy ⟨k, hk⟩
    have hq : ((ζ ^ i * y * w : G) : G ⧸ D) = y := by
      rw [QuotientGroup.mk_mul_of_mem _ hw, hmk _ (hzp i)]
    have hconj : ∀ w', ζ ^ i * y * w' = ζ ^ k * y → w' ∈ K := by
      intro w' h
      have h3 : w' = y⁻¹ * ((ζ ^ i)⁻¹ * ζ ^ k) * y⁻¹⁻¹ := by
        have : w' = (ζ ^ i * y)⁻¹ * (ζ ^ i * y * w') := by group
        rw [this, h]; group
      rw [h3]
      exact hN.conj_mem _ (K.mul_mem (K.inv_mem (hzp i)) (hzp k)) _
    have hbb : ∀ u v : G, u = v * b → u * b = v := fun u v h => by rw [h, H.bb]
    have pt : ∀ u : G, ((ζ ^ k * u : G) : G ⧸ D) = u := hmk _ (hzp k)
    have ptb : ∀ u : G, ((ζ ^ k * u * b : G) : G ⧸ D) = u := fun u => by rw [H.pb, pt]
    rcases Lifts.mem_hex hk with h | h | h | h | h | h <;> rw [h] at hq <;>
      simp only [pt, ptb] at hq <;> rcases hy with rfl | rfl
    · exact absurd hq (H.ne1 _)
    · exact absurd hq (H.ne2 _)
    · exact absurd hq (H.ne1 _)
    · exact absurd hq (H.ne2 _)
    · exact Or.inl (hconj _ h)
    · exact absurd hq (H.ne3 _)
    · exact Or.inr (hconj _ (by rw [← mul_assoc]; exact hbb _ _ h))
    · exact absurd hq (H.ne3 _)
    · exact absurd hq.symm (H.ne3 _)
    · exact Or.inl (hconj _ h)
    · exact absurd hq.symm (H.ne3 _)
    · exact Or.inr (hconj _ (by rw [← mul_assoc]; exact hbb _ _ h))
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
  have cstay : ∀ {y}, Circle a D col y → ∀ k ∈ K, ∀ u, (fac a b c col).Reachable u (k * y) →
      (u : G ⧸ D) = y := fun {y} h k hk u hu => by
    rw [← hmk k hk y]; exact ((hcirc h k hk).stay I H.b_mem H.c_mem h0 hu.symm).symm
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
  · intro i j h
    have := cstay h1 _ (hzp j) _ h
    rw [hmk _ (hzp i)] at this
    exact H.ne1 _ this
  · intro i j h
    have := cstay h2 _ (hzp j) _ h
    rw [hmk _ (hzp i)] at this
    exact H.ne2 _ this
  · intro i j h
    have := cstay h2 _ (hzp j) _ h
    rw [hmk _ (hzp i)] at this
    exact H.ne3 _ this
  · intro i
    rw [r1]
    exact arcN O I H.b_mem H.c_mem h0 xb xc (hcirc h1 _ (hzp i)) fun w hw => hmem _ w hw i (Or.inl rfl)
  · intro i
    rw [r2]
    exact (arcN O I H.b_mem H.c_mem h0 xb xc (hcirc h2 _ (hzp (i + 1)))
      fun w hw => hmem _ w hw (i + 1) (Or.inr rfl)).symm

end

end EvenRefl
