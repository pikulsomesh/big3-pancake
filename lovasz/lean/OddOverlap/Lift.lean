import OddOverlap.Contract
import CoreLoop.Large

/-! The lifting lemma for a normal subgroup `K = ⟨(bc)ⁿ⟩` of odd order (`ODD_OVERLAP.md`, section 2).
The 2-factor `col` of `G` is invariant under `K`, and `v` numbers the cycles of the 2-factor of `G/K`. -/

namespace OddOverlap

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `K = ⟨(bc)ⁿ⟩`, `n ∣ |bc|`, is a normal subgroup of `G` of odd order. -/
structure OddNormal (a b c : G) (n : ℕ) : Prop where
  pos : 0 < n
  dvd : n ∣ orderOf (b * c)
  normal : (Subgroup.zpowers ((b * c) ^ n)).Normal
  odd : Odd (orderOf ((b * c) ^ n))

/-- `K`. -/
abbrev Ker (b c : G) (n : ℕ) : Subgroup G := Subgroup.zpowers ((b * c) ^ n)

section
variable {n : ℕ} {col : G → G} {χ : G →* ℤˣ}

lemma least (hdvd : n ∣ orderOf (b * c)) (j : ℕ) (hj : (b * c) ^ j ∈ Ker b c n) : n ∣ j := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hj
  have h1 : (b * c) ^ ((n : ℤ) * k - j) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_natCast, hk, zpow_natCast, mul_inv_cancel]
  have h3 : (n : ℤ) ∣ (n : ℤ) * k - j :=
    (Int.natCast_dvd_natCast.2 hdvd).trans (orderOf_dvd_iff_zpow_eq_one.2 h1)
  have h4 : (n : ℤ) ∣ j := by
    have := (Int.dvd_mul_right (n : ℤ) k).sub h3
    simpa using this
  exact_mod_cast h4

lemma sign_K (xb : χ b = -1) (xc : χ c = -1) {k : G} (hk : k ∈ Ker b c n) : χ k = 1 := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
  simp [xb, xc]

/-- Left multiplication by an element that preserves the 2-factor preserves its cycles. -/
lemma reach_mul {κ : G} (h : ∀ x, col (κ * x) = col x) {x y : G}
    (hxy : (fac a b c col).Reachable x y) : (fac a b c col).Reachable (κ * x) (κ * y) := by
  refine hxy.map (⟨fun g => κ * g, ?_⟩ : fac a b c col →g fac a b c col)
  rintro x y ⟨s, h1, rfl, h2, h3, h4, h5⟩
  exact ⟨s, h1, by group, by rwa [h], fun h => h3 (mul_left_cancel h), h4, by rwa [h]⟩

/-- The point `xD` is an untouched circle. -/
def Circle (a : G) (D : Subgroup G) (col : G → G) (x : G) : Prop := ∀ d ∈ D, col (x * d) = a

lemma Circle.stay (I : Invs a b c) (hb : b ∈ D) (hc : c ∈ D) (h0 : Valid a b c col) {x : G}
    (h : Circle a D col x) {y : G} (hy : (fac a b c col).Reachable x y) : (x : G ⧸ D) = y := by
  obtain ⟨w⟩ := hy
  have key : ∀ u y, (fac a b c col).Walk u y → (x : G ⧸ D) = u → (x : G ⧸ D) = y := by
    intro u y w
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      intro hu
      refine ih ?_
      obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
      have h2 := h _ (QuotientGroup.eq.1 hu)
      rw [mul_inv_cancel_left] at h2
      rw [h2] at h1
      rcases hs with rfl | rfl | rfl
      · exact absurd rfl h1
      · rw [hu, QuotientGroup.mk_mul_of_mem _ hb]
      · rw [hu, QuotientGroup.mk_mul_of_mem _ hc]
  exact key x y w rfl

lemma Circle.reach (I : Invs a b c) (h0 : Valid a b c col) (hD : D = Subgroup.closure {b, c}) {x : G}
    (h : Circle a D col x) {y : G} (hy : (x : G ⧸ D) = y) : (fac a b c col).Reachable x y := by
  have key : ∀ d ∈ Subgroup.closure ({b, c} : Set G), (fac a b c col).Reachable x (x * d) := by
    have hs : ∀ y, (y = b ∨ y = c) → y⁻¹ = y ∧ ∀ d ∈ Subgroup.closure ({b, c} : Set G),
        (fac a b c col).Reachable (x * d) (x * d * y) := by
      intro y hy
      refine ⟨?_, fun d hd => (I.adj h0 (Or.inr hy) _ ?_).reachable⟩
      · rcases hy with rfl | rfl
        exacts [inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
      · rw [h d (by rwa [hD])]
        rcases hy with rfl | rfl
        exacts [I.ab.symm, I.ac.symm]
    intro d hd
    induction hd using Subgroup.closure_induction_right with
    | one => rw [mul_one]
    | mul_right d hd y hy ih => rw [← mul_assoc]; exact ih.trans ((hs y (by simpa using hy)).2 d hd)
    | mul_inv_cancel d hd y hy ih =>
      rw [(hs y (by simpa using hy)).1, ← mul_assoc]
      exact ih.trans ((hs y (by simpa using hy)).2 d hd)
  have := key (x⁻¹ * y) (by rw [← hD]; exact QuotientGroup.eq.1 hy)
  rwa [mul_inv_cancel_left] at this

/-- Half a turn at a time, `n` steps along a circle. -/
lemma arc_raw {F : SimpleGraph G} {x : G} (hn : 0 < n)
    (h1 : ∀ j < n, F.Adj (x * (c * b) ^ j) (x * (c * b) ^ j * c))
    (h2 : ∀ j, j + 1 < n → F.Adj (x * (c * b) ^ j * c) (x * (c * b) ^ (j + 1))) :
    F.Reachable x (x * (c * b) ^ (n - 1) * c) := by
  have key : ∀ j < n, F.Reachable x (x * (c * b) ^ j * c) := by
    intro j
    induction j with
    | zero => intro hj; simpa using (h1 0 hj).reachable
    | succ j ih => exact fun hj => ((ih (by omega)).trans (h2 j hj).reachable).trans (h1 _ hj).reachable
  exact key _ (by omega)

lemma turn_inv (I : Invs a b c) : ((b * c) ^ n)⁻¹ = (c * b) ^ n := by
  rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]

lemma turn_b (I : Invs a b c) (hn : 0 < n) (x : G) :
    x * (c * b) ^ (n - 1) * c = x * ((b * c) ^ n)⁻¹ * b := by
  rw [turn_inv I]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  simp [mul_assoc, I.b2]

/-- `a` inverts `K`. -/
lemma conj_a (I : Invs a b c) (braid : a * b * a = b * a * b) (hdvd : n ∣ orderOf (b * c))
    (hN : (Ker b c n).Normal) : a * (b * c) ^ n * a = ((b * c) ^ n)⁻¹ :=
  (show CoreWalk a b c ⊤ (Ker b c n) n 0 (fun _ => b) from
    ⟨hN, rfl, least hdvd, fun _ => Or.inl rfl, by simp [walk, one_mem], by simp⟩).conj_a I braid

lemma Circle.arc (O : OddNormal a b c n) (I : Invs a b c) (hb : b ∈ D) (hc : c ∈ D)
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

/-- **The lifts of one hexagon.** If `eaD` and `ebaD` are untouched circles, a suitable number `g` of
lifts of the hexagon of `e` satisfies `Lifts`, and these lifts meet all lifts of the cycle of `e`. -/
lemma exists_lifts [Finite G] (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x) {e : G}
    (hfree : ∀ x ∈ hexagon a b e, col x = a)
    (h1 : Circle a D col (e * a)) (h2 : Circle a D col (e * b * a)) :
    ∃ ζ ∈ Ker b c n, ∃ g, Lifts a b c col χ ζ e g ∧
      ∀ κ ∈ Ker b c n, ∃ i < g, (fac a b c col).Reachable (κ * e) (ζ ^ i * e) := by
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
  have godd : Odd g := by
    have := O.odd
    rw [← hζ₀, ← hord] at this
    exact Odd.of_dvd_nat this gdvd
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
  refine ⟨ζ, hz, g, ⟨godd, Nat.le_of_dvd (orderOf_pos _) gdvd, sign_K xb xc hz, cc, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with h3 | h3 | h3
    · exact absurd h (hlt i j h3 hj)
    · exact h3
    · exact absurd h.symm (hlt j i h3 hi)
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
    exact (hcirc h1 _ (hzp i)).arc O I H.b_mem H.c_mem h0 xb xc fun w hw => hmem _ w hw i (Or.inl rfl)
  · intro i
    rw [r2]
    exact ((hcirc h2 _ (hzp (i + 1))).arc O I H.b_mem H.c_mem h0 xb xc
      fun w hw => hmem _ w hw (i + 1) (Or.inr rfl)).symm
  · intro κ hκ
    have hfin : κ ∈ Subgroup.zpowers ζ := by
      have h3 : Subgroup.zpowers ζ = K := by
        refine Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hz) ?_
        rw [hK, Nat.card_zpowers, Nat.card_zpowers, hord]
      rwa [h3]
    obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.2 hfin : κ ∈ Submonoid.powers ζ)
    refine ⟨m % g, Nat.mod_lt _ g0, ?_⟩
    rw [← hm]; exact gmod m

end

section main
variable [Fintype G] {V : Type*} [Fintype V] {v : G → V} {S : Finset G} {n : ℕ} {col : G → G}
  {χ : G →* ℤˣ}

omit [Fintype G] in
/-- An untouched circle is one cycle, also modulo `K`. -/
lemma Circle.single (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) {x : G} (h : Circle a D col x) {κ : G} (hκ : κ ∈ Ker b c n) :
    (fac a b c col).Reachable x (κ * x) := by
  refine h.reach I h0 H.D_eq ?_
  have hKD : Ker b c n ≤ D := by
    rw [Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
  have := O.normal.conj_mem _ hκ x⁻¹
  rw [inv_inv] at this
  rw [QuotientGroup.eq, ← mul_assoc]
  exact hKD this

open Classical in
/-- **The lifting lemma, tree case.** `K = ⟨(bc)ⁿ⟩` is normal of odd order, `col` is a `K`-invariant
2-factor of `G`, and `v` numbers the cycles of the 2-factor of `G/K`. The untouched hexagons of `S`
form a tree on them. All cycles of `G/K` but that of `e₀ ∈ S` are single in `G`, and the other two
points of `e₀` are untouched circles. Then `G` has a 2-factor that is one cycle. -/
theorem lift_tree (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x)
    (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ ∃ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * x) y)
    {e₀ : G} (he : e₀ ∈ S)
    (h1 : Circle a D col (e₀ * a)) (h2 : Circle a D col (e₀ * b * a))
    (hsingle : ∀ x, v x ≠ v e₀ → ∀ κ ∈ Ker b c n, (fac a b c col).Reachable x (κ * x))
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  obtain ⟨ζ, hz, g, W, hc⟩ := exists_lifts O H I h0 xb xc hinv (hfree e₀ he) h1 h2
  refine one_cycle_of_lifts H.toHex I h0 hsurj xb (fun x => ((hv _ _).2 ⟨ζ, hz, .refl _⟩).symm)
    (fun x y hxy => (hv _ _).2 ⟨1, one_mem _, by rwa [one_mul]⟩) (fun x y hxy hx => ?_)
    (fun x hx => ?_) W he hfree h hS
  · obtain ⟨κ, hκ, h3⟩ := (hv x y).1 hxy
    exact (hsingle x hx κ hκ).trans h3
  · obtain ⟨κ, hκ, h3⟩ := (hv x e₀).1 hx
    obtain ⟨i, hi, h4⟩ := hc κ⁻¹ (inv_mem hκ)
    refine ⟨i, hi, SimpleGraph.Reachable.trans ?_ h4⟩
    have := reach_mul (hinv κ⁻¹ (inv_mem hκ)) h3
    rwa [inv_mul_cancel_left] at this

/-- The input of the lifting lemma in the split case: `CoreLoop.Split` for the 2-factor of `G/K`,
written in `G`. The cycle of `G/K` that is split into `z₁`, `z₂` may have several lifts, all others
are single. The hexagon of `e₀ ∈ S` is at `z₁`, its other two points are untouched circles. -/
structure SplitMod (a b c : G) (D K : Subgroup G) (col : G → G) (v : G → V) (z₁ z₂ : V)
    (l : G → Prop) (S : Finset G) (e₀ : G) : Prop where
  inv : ∀ κ ∈ K, ∀ x, col (κ * x) = col x
  vinv : ∀ κ ∈ K, ∀ x, v (κ * x) = v x
  same : ∀ x y, v x = v y → ∃ κ ∈ K, (fac a b c col).Reachable (κ * x) y
  split : ∃ x y, v x = z₁ ∧ v y = z₂ ∧ ∃ κ ∈ K, (fac a b c col).Reachable (κ * x) y
  reach : ∀ x y, (fac a b c col).Reachable x y →
    v x = v y ∨ (v x = z₁ ∨ v x = z₂) ∧ (v y = z₁ ∨ v y = z₂)
  single : ∀ x, v x ≠ z₁ → v x ≠ z₂ → ∀ κ ∈ K, (fac a b c col).Reachable x (κ * x)
  mem : e₀ ∈ S
  at₁ : v e₀ = z₁
  circ₁ : Circle a D col (e₀ * a)
  circ₂ : Circle a D col (e₀ * b * a)
  lb : ∀ x, col x ≠ b → (l (x * b) ↔ l x)
  lc : ∀ x, col x ≠ c → (l (x * c) ↔ l x)
  la : ∀ x, col x ≠ a → (l x ↔ col x = b)
  l₁ : ∀ x, v x = z₁ → l x
  l₂ : ∀ x, v x = z₂ → ¬ l x
  agree : ∀ e ∈ S, ∀ e' ∈ S, ∀ x ∈ hexagon a b e, ∀ y ∈ hexagon a b e', v x = v y → (l x ↔ l y)
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col x = a

open Classical in
/-- **The lifting lemma, split case.** -/
theorem SplitMod.one_cycle {z₁ z₂ : V} {l : G → Prop} {e₀ : G}
    (P : SplitMod a b c D (Ker b c n) col v z₁ z₂ l S e₀)
    (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hsurj : Function.Surjective v) (hz : z₁ ≠ z₂)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  obtain ⟨ζ, hζ, g, W, hc⟩ := exists_lifts O H I h0 xb xc P.inv (P.free e₀ P.mem) P.circ₁ P.circ₂
  -- a cycle through an untouched circle has no other vertices
  have key : ∀ y, Circle a D col y → (y : G ⧸ D) ≠ e₀ → v y ≠ z₁ ∧ v y ≠ z₂ := by
    intro y hy hne
    have hmk : ∀ κ ∈ Ker b c n, ∀ u : G, ((κ * u : G) : G ⧸ D) = u := by
      intro k hk u
      have hKD : Ker b c n ≤ D := by
        rw [Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
      rw [QuotientGroup.eq]
      have := O.normal.conj_mem _ (inv_mem hk) u⁻¹
      rw [inv_inv] at this
      rw [mul_inv_rev, mul_assoc]
      exact hKD (by rwa [mul_assoc] at this)
    have h3 : ∀ y', v y = v y' → (y' : G ⧸ D) = y := by
      intro y' hy'
      obtain ⟨κ, hκ, h4⟩ := P.same _ _ hy'
      have h5 : Circle a D col (κ * y) := fun d hd => by rw [mul_assoc, P.inv κ hκ]; exact hy d hd
      rw [← h5.stay I H.b_mem H.c_mem h0 h4, hmk κ hκ]
    have k1 : v y ≠ z₁ := fun h4 => hne (h3 e₀ (h4.trans P.at₁.symm)).symm
    refine ⟨k1, fun h4 => ?_⟩
    obtain ⟨x, y', hx, hy', κ, hκ, h5⟩ := P.split
    have h6 := h3 y' (h4.trans hy'.symm)
    have h7 := h3 (κ * x)
    -- `x` is on the cycle of `e₀` modulo `K`
    obtain ⟨κ', hκ', h8⟩ := P.same _ _ (hx.trans P.at₁.symm)
    have h9 : Circle a D col y' := fun d hd => by
      have := hy _ (D.mul_mem (QuotientGroup.eq.1 h6.symm) hd)
      rwa [← mul_assoc, mul_inv_cancel_left] at this
    have h10 := h9.stay I H.b_mem H.c_mem h0 h5.symm
    rw [hmk κ hκ] at h10
    have h11 : Circle a D col (κ' * x) := fun d hd => by
      rw [mul_assoc, P.inv κ' hκ']
      have := h9 _ (D.mul_mem (QuotientGroup.eq.1 h10) hd)
      rwa [← mul_assoc, mul_inv_cancel_left] at this
    have h12 := h11.stay I H.b_mem H.c_mem h0 h8
    rw [hmk κ' hκ'] at h12
    exact hne (h6.symm.trans (h10.trans h12))
  have k1 := key _ P.circ₁ (H.ne1 e₀).symm
  have k2 := key _ P.circ₂ (H.ne2 e₀).symm
  have hcov : ∀ x, (∃ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * x) e₀) →
      ∃ i < g, (fac a b c col).Reachable x (ζ ^ i * e₀) := by
    rintro x ⟨κ, hκ, h3⟩
    obtain ⟨i, hi, h4⟩ := hc κ⁻¹ (inv_mem hκ)
    refine ⟨i, hi, SimpleGraph.Reachable.trans ?_ h4⟩
    have := reach_mul (P.inv κ⁻¹ (inv_mem hκ)) h3
    rwa [inv_mul_cancel_left] at this
  have hcirc : ∀ y, Circle a D col y → ∀ x, v x = v y → col x = a := by
    intro y hy x hx
    obtain ⟨κ, hκ, h3⟩ := P.same y x hx.symm
    have h5 : Circle a D col (κ * y) := fun d hd => by rw [mul_assoc, P.inv κ hκ]; exact hy d hd
    have := h5 _ (QuotientGroup.eq.1 (h5.stay I H.b_mem H.c_mem h0 h3))
    rwa [mul_inv_cancel_left] at this
  have Q : LiftSplit a b c col v z₁ z₂ l S ζ e₀ g := by
    refine ⟨fun x y hxy h3 h4 => ?_, fun x hx => hcov x ?_, P.reach, P.vinv ζ hζ, P.mem, P.at₁,
      ⟨k1.2, k2.2⟩, P.lb, P.lc, P.la, P.l₁, P.l₂, fun x hx hx' => ?_, P.agree, P.free⟩
    · obtain ⟨κ, hκ, h5⟩ := P.same x y hxy
      exact (P.single x h3 h4 κ hκ).trans h5
    · rcases hx with hx | hx
      · exact P.same _ _ (hx.trans P.at₁.symm)
      · obtain ⟨p, q, hp, hq, κ, hκ, h3⟩ := P.split
        obtain ⟨κ₁, hκ₁, h4⟩ := P.same x q (hx.trans hq.symm)
        obtain ⟨κ₂, hκ₂, h5⟩ := P.same p e₀ (hp.trans P.at₁.symm)
        have h6 := h4.trans h3.symm
        refine ⟨κ₂ * κ⁻¹ * κ₁, mul_mem (mul_mem hκ₂ (inv_mem hκ)) hκ₁, ?_⟩
        have h7 := reach_mul (P.inv _ (mul_mem hκ₂ (inv_mem hκ))) h6
        rw [show κ₂ * κ⁻¹ * (κ * p) = κ₂ * p by group, ← mul_assoc] at h7
        exact h7.trans h5
    · rcases hx with hx | hx
      · exact absurd (hcirc _ P.circ₁ x hx) hx'
      · exact absurd (hcirc _ P.circ₂ x hx) hx'
  exact Q.one_cycle H.toHex I h0 hsurj hz xa xb xc W h hS

end main

end OddOverlap
