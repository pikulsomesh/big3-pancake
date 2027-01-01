import PairLine.Ring

/-! An even ring of blocks with one more block. Octagons along an even ring of blocks are switched, and one
octagon that joins a block `u` of the ring to a block `r` outside. If the ring has the right orientation and the
three octagons at `u` occur in opposite orders on the two lines of `u`, trees that contain a matching of the
other blocks complete this to one cycle. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

/-- `1` or `z`. -/
def zp (z : G) (e : ZMod 2) : G := if e = 0 then 1 else z

/-- `lam` tells the two lines of a block apart, and `kap` is the parity of the number of letters. -/
structure Par (a b c z : G) (lam kap : G → ZMod 2) : Prop where
  lb : ∀ g, lam (g * b) = lam g
  lc : ∀ g, lam (g * c) = lam g
  lz : ∀ g, lam (g * z) = lam g + 1
  ka : ∀ g, kap (g * a) = kap g + 1
  kb : ∀ g, kap (g * b) = kap g + 1
  kc : ∀ g, kap (g * c) = kap g + 1

section
variable (H : Base a b c z E)
include H

lemma zp_add (e e' : ZMod 2) : zp z e * zp z e' = zp z (e + e') := by
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases z2 e with h | h <;> rcases z2 e' with h' | h' <;> rw [h, h'] <;> simp [zp]
  rw [H.zz, show (1 : ZMod 2) + 1 = 0 by decide, ite_eq_left rfl]

lemma zp_v4 (e : ZMod 2) : V4 b z (zp z e) := by unfold zp V4; split_ifs <;> simp

lemma zp_b (e : ZMod 2) : zp z e * b = b * zp z e := by
  unfold zp; split_ifs
  · rw [one_mul, mul_one]
  · exact H.bz

lemma zp_a (e : ZMod 2) : a * zp z e * a = zp z e := by
  unfold zp; split_ifs
  · rw [mul_one, H.aa]
  · rw [H.za, H.aa, one_mul]

variable {lam kap : G → ZMod 2} (K : Par a b c z lam kap)
include K

lemma kz (g : G) : kap (g * z) = kap g := by
  rw [H.hz]; simp only [← mul_assoc]; rw [K.kb, K.ka, K.kb, K.ka]
  generalize kap g = s; revert s; decide

lemma lam_pow (g : G) (i : ℤ) : lam (g * (b * c) ^ i) = lam g := by
  have h : ∀ g, lam (g * (b * c)) = lam g := fun g => by rw [← mul_assoc, K.lc, K.lb]
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, ← mul_assoc, h, ih]
  | pred i ih => rw [← h, mul_assoc, ← zpow_add_one, sub_add_cancel, ih]

lemma kap_pow (g : G) (i : ℤ) : kap (g * (b * c) ^ i) = kap g := by
  have h : ∀ g, kap (g * (b * c)) = kap g := fun g => by
    rw [← mul_assoc, K.kc, K.kb]; generalize kap g = s; revert s; decide
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, ← mul_assoc, h, ih]
  | pred i ih => rw [← h, mul_assoc, ← zpow_add_one, sub_add_cancel, ih]

lemma lam_zp (g : G) (e : ZMod 2) : lam (g * zp z e) = lam g + e := by
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases z2 e with h | h <;> rw [h] <;> simp [zp, K.lz]

/-- An element of the four-group that keeps the parity. -/
lemma even_v4 {g t : G} (ht : V4 b z t) (h : kap (g * t) = kap g) : t = zp z (lam (g * t) + lam g) := by
  have n : ∀ s : ZMod 2, s + 1 ≠ s := by decide
  have n2 : ∀ s : ZMod 2, s + s = 0 ∧ s + 1 + s = 1 := by decide
  rcases ht with rfl | rfl | rfl | rfl
  · rw [mul_one, (n2 _).1]; simp [zp]
  · rw [K.kb] at h; exact absurd h (n _)
  · rw [K.lz, (n2 _).2]; simp [zp]
  · rw [← mul_assoc, K.kb, kz H K] at h; exact absurd h (n _)

/-- **An even ring with one more block.** -/
theorem ham_of_hang [Fintype G] (hconn : (blocks a E H.aa H.aE).Connected) (M : G ⧸ E → G ⧸ E) (y : G)
    (hM : ∀ v, M (M v) = v ∧ (M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v)) ∧
      (M v = v ↔ v = ((y * a : G) : G ⧸ E)))
    (ky : kap y = 0) {N : ℕ} (N2 : 2 ≤ N) (Nev : N % 2 = 0) (g : ℕ → G) (kg : ∀ i, i < N → kap (g i) = 0)
    (nx : ∀ i, i + 1 < N → ((g i * a : G) : G ⧸ E) = g (i + 1))
    (nl : ((g (N - 1) * a : G) : G ⧸ E) = g 0)
    (inj : ∀ i j, i < N → j < N → ((g i : G) : G ⧸ E) = g j → i = j)
    (out : ∀ i, i < N → ((g i : G) : G ⧸ E) ≠ ((y * a : G) : G ⧸ E))
    (pres : ∀ i, i < N → ∃ j, j < N ∧ M (g i) = g j)
    (odd : ∑ i ∈ Finset.range N, (lam (g i * a) + lam (g i)) = 1)
    {i j i' j' : ℕ} (i0 : 0 < i) (ij : i < j) (jm : j < orderOf (b * c)) (j0' : 0 < j') (ji' : j' < i')
    (im' : i' < orderOf (b * c)) (hi : z * (b * c) ^ i * z = (b * c) ^ i') (hj : z * (b * c) ^ j * z = (b * c) ^ j')
    {p q : ℕ} (hpq : (p = i ∧ q = j) ∨ (p = j ∧ q = i)) {w w' : G} (hw : V4 b z w) (hw' : V4 b z w')
    (g0 : g 0 = y * (b * c) ^ p * w) (gl : g (N - 1) * a = y * (b * c) ^ q * w')
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hm0 : 0 < orderOf (b * c) := orderOf_pos _
  have pinj : ∀ i l : ℕ, i < orderOf (b * c) → l < orderOf (b * c) → (b * c) ^ i = (b * c) ^ l → i = l :=
    fun i l hi hl h => pow_injOn_Iio_orderOf (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hl) h
  have pv : ∀ i l : ℕ, i < orderOf (b * c) → l < orderOf (b * c) → ∀ (t t' : G), V4 b z t → V4 b z t' →
      y * (b * c) ^ i * t = y * (b * c) ^ l * t' → i = l := by
    intro i l hi hl t t' ht ht' h
    have e1 : (b * c) ^ (-(l : ℤ) + i) = t' * t⁻¹ := by
      rw [mul_assoc, mul_assoc] at h
      have := mul_left_cancel h
      rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, eq_mul_inv_iff_mul_eq, mul_assoc, this,
        inv_mul_cancel_left]
    have e2 := H.ind _ (by rw [e1]; exact H.v4_mul ht' (H.v4_inv ht))
    rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one, eq_comm] at e2
    exact pinj i l hi hl e2
  have pq : p < orderOf (b * c) ∧ q < orderOf (b * c) ∧ 0 < p ∧ 0 < q ∧ p ≠ q := by omega
  set r : G ⧸ E := ((y * a : G) : G ⧸ E) with hr
  have Mr : M r = r := (hM r).2.2.2 rfl
  have mρ' : ∀ (i : ℕ) (x : G), ((x * (b * c) ^ i : G) : G ⧸ E) = x := fun i x => H.mk_mul (E.pow_mem H.rE i) x
  have yu : ((y : G) : G ⧸ E) = g 0 := by rw [g0, H.mk_mul (H.v4_mem hw), mρ']
  have ru : ((y : G) : G ⧸ E) ≠ r := (H.ne_a y).symm
  -- the forest
  set W : Finset (G ⧸ E) := insert r ((Finset.range N).image fun i => ((g i : G) : G ⧸ E)) with hW
  have mW : ∀ u, u ∈ W ↔ u = r ∨ ∃ i, i < N ∧ ((g i : G) : G ⧸ E) = u := fun u => by simp [hW]
  obtain ⟨par, rk, hp⟩ := exists_forest hconn W ⟨r, by simp [hW]⟩ M
    (fun v => (hM v).1) (fun v => (hM v).2.1) (fun u hu h => hu ((mW u).2 (Or.inl ((hM u).2.2.1 h))))
  have hrep : ∀ u, ∃ y : G, u ∉ W → (y : G ⧸ E) = u ∧ ((y * a : G) : G ⧸ E) = par u := by
    intro u
    by_cases h : u ∉ W
    · obtain ⟨y, hy⟩ := (hp u h).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  let P : Arms a b z E :=
    { W := {u | u ∈ W}
      M := M
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      rep1 := fun v h1 => (hrep v h1).1
      rep2 := fun v h1 => (hrep v h1).2
      rkl := fun v h1 => (hp v h1).2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      MM := fun v => (hM v).1
      sp := fun v h1 => (hp v h1).2.2 }
  have PW : ∀ u, u ∈ P.W ↔ u = r ∨ ∃ i, i < N ∧ ((g i : G) : G ⧸ E) = u := mW
  let S0 : G → Prop := fun x => x = y ∨ ∃ i, i < N ∧ x = g i
  have inW : ∀ x, S0 x → ((x : G) : G ⧸ E) ∈ P.W ∧ ((x * a : G) : G ⧸ E) ∈ P.W := by
    rintro x (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨(PW _).2 (Or.inr ⟨0, by omega, yu.symm⟩), (PW _).2 (Or.inl rfl)⟩
    · refine ⟨(PW _).2 (Or.inr ⟨i, hi, rfl⟩), (PW _).2 (Or.inr ?_)⟩
      by_cases h : i + 1 < N
      · exact ⟨i + 1, h, (nx i h).symm⟩
      · exact ⟨0, by omega, by rw [← nl, show N - 1 = i by omega]⟩
  let X : Set G := {x | ∃ h, S0 h ∧ ∃ t, V4 b z t ∧ (x = h * t ∨ x = h * a * t)}
  refine P.ham_more H X ?_ ?_ ?_ ?_ ha hb hc hab hac hbc
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · refine ⟨i, hi, _, v4_a H ht, Or.inr ?_⟩
      rw [h]; simp only [← mul_assoc]; rw [H.ra]
    · refine ⟨i, hi, _, v4_a H ht, Or.inl ?_⟩
      rw [h]; simp only [← mul_assoc]
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inl (by rw [h, mul_assoc])⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inr (by rw [h, mul_assoc])⟩
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · rw [h, H.mk_mul (H.v4_mem ht)]; exact (inW i hi).1
    · rw [h, H.mk_mul (H.v4_mem ht)]; exact (inW i hi).2
  intro f F fc fa fb
  have S : ∀ x : G, (x : G ⧸ E) ∈ (Set.univ : Set (G ⧸ E)) → f (x * c) = f x := fun x _ => fc x
  -- the other octagons are quiet
  have quiet : ∀ x : G, (x : G ⧸ E) ∈ P.W →
      (∀ h, S0 h → (¬ ∃ t, V4 b z t ∧ x = h * t) ∧ ¬ ∃ t, V4 b z t ∧ x = h * a * t) → Plan.Z0 b z f x := by
    intro x hx h
    by_cases tg : P.Sw x
    · rcases P.cls H rfl tg with ⟨h3, -⟩ | ⟨u, h3, h4, t, ht, rfl⟩
      · exact absurd hx h3
      · refine Plan.Z0_v4 H ht (P.child H F hm0 h3 fun h5 => h3 ?_)
        have h6 : u = M (P.par u) := by rw [h5]; exact ((hM u).1).symm
        rw [h6, h4]
        rcases (PW _).1 hx with h | ⟨i, hi, h⟩
        · rw [h, Mr]; exact (PW _).2 (Or.inl rfl)
        · obtain ⟨j, hj, e⟩ := pres i hi
          rw [← h, e]; exact (PW _).2 (Or.inr ⟨j, hj, rfl⟩)
    · have hx' : ∀ t, V4 b z t → x * t ∉ X := by
        rintro t ht ⟨h', h1, t', ht', h2 | h2⟩
        · exact (h h' h1).1 ⟨t' * t⁻¹, H.v4_mul ht' (H.v4_inv ht), by rw [← mul_assoc, ← h2, mul_inv_cancel_right]⟩
        · exact (h h' h1).2 ⟨t' * t⁻¹, H.v4_mul ht' (H.v4_inv ht), by rw [← mul_assoc, ← h2, mul_inv_cancel_right]⟩
      exact ⟨fb x tg (by simpa using hx' 1 (by simp [V4])),
        fb _ (P.sw_v4' H (by simp [V4]) tg) (hx' z (by simp [V4]))⟩
  have bt : ∀ {x h t : G}, V4 b z t → x = h * t → ((x : G) : G ⧸ E) = h := fun ht e => by
    rw [e, H.mk_mul (H.v4_mem ht)]
  have sX : ∀ h, S0 h → ∀ t, V4 b z t → f (h * a * t) = f (h * (a * t * a)) := by
    intro h hh t ht
    have := fa (h * (a * t * a)) ⟨h, hh, _, v4_a H ht, Or.inl rfl⟩
    rw [← this]; simp only [← mul_assoc]; rw [H.ra]
  have nxb : ∀ k, k < N → ∃ l, l < N ∧ ((g k * a : G) : G ⧸ E) = g l ∧ (k + 1 < N → l = k + 1) ∧
      (k + 1 = N → l = 0) := by
    intro k hk
    by_cases h : k + 1 < N
    · exact ⟨k + 1, h, nx k h, fun _ => rfl, fun _ => by omega⟩
    · exact ⟨0, by omega, by rw [← nl, show N - 1 = k by omega], fun _ => by omega, fun _ => rfl⟩
  -- quiet octagons at the blocks of the ring other than the first
  have q1 : ∀ k, k + 1 < N → ∀ x : G, (x : G ⧸ E) = ((g k * a : G) : G ⧸ E) →
      (¬ ∃ t, V4 b z t ∧ x = g k * a * t) → (¬ ∃ t, V4 b z t ∧ x = g (k + 1) * t) → Plan.Z0 b z f x := by
    intro k hk x hx h1 h2
    have hx1 := hx.trans (nx k hk)
    refine quiet x ((PW _).2 (Or.inr ⟨k + 1, hk, hx1.symm⟩)) ?_
    rintro h (rfl | ⟨l, hl, rfl⟩) <;> constructor <;> rintro ⟨t, ht, e⟩ <;> have e1 := (bt ht e).symm.trans hx1
    · rw [yu] at e1; have := inj _ _ (by omega) hk e1; omega
    · exact out _ hk e1.symm
    · have := inj _ _ hl hk e1; subst this; exact h2 ⟨t, ht, e⟩
    · obtain ⟨l', h3, h4, h5, h6⟩ := nxb l hl
      have := inj _ _ h3 hk (h4.symm.trans e1)
      have : l = k := by omega
      subst this; exact h1 ⟨t, ht, e⟩
  have q0 : ∀ x : G, (x : G ⧸ E) = y → (∀ l, (l = 0 ∨ l = i ∨ l = j) → ¬ ∃ t, V4 b z t ∧ x = y * (b * c) ^ l * t) →
      Plan.Z0 b z f x := by
    intro x hx h1
    have hx1 := hx.trans yu
    refine quiet x ((PW _).2 (Or.inr ⟨0, by omega, hx1.symm⟩)) ?_
    rintro h (rfl | ⟨l, hl, rfl⟩) <;> constructor <;> rintro ⟨t, ht, e⟩ <;> have e1 := (bt ht e).symm.trans hx1
    · exact h1 0 (Or.inl rfl) ⟨t, ht, by rw [pow_zero, mul_one]; exact e⟩
    · exact out _ (by omega) e1.symm
    · have := inj _ _ hl (by omega) e1; subst this
      refine h1 p (by omega) ⟨w * t, H.v4_mul hw ht, by rw [e, g0, mul_assoc]⟩
    · obtain ⟨l', h3, h4, h5, h6⟩ := nxb l hl
      have := inj _ _ h3 (by omega) (h4.symm.trans e1)
      have : l = N - 1 := by omega
      subst this
      exact h1 q (by omega) ⟨w' * t, H.v4_mul hw' ht, by rw [e, gl, mul_assoc]⟩
  have qr : ∀ x : G, (x : G ⧸ E) = ((y * a : G) : G ⧸ E) → (¬ ∃ t, V4 b z t ∧ x = y * a * t) →
      Plan.Z0 b z f x := by
    intro x hx h1
    refine quiet x ((PW _).2 (Or.inl hx)) ?_
    rintro h (rfl | ⟨l, hl, rfl⟩) <;> constructor <;> rintro ⟨t, ht, e⟩ <;> have e1 := (bt ht e).symm.trans hx
    · exact ru e1
    · exact h1 ⟨t, ht, e⟩
    · exact out _ hl e1
    · obtain ⟨l', h3, h4, -, -⟩ := nxb l hl
      exact out _ h3 (h4.symm.trans e1)
  -- along the ring
  have sg : ∀ k, k < N → S0 (g k) := fun k hk => Or.inr ⟨k, hk, rfl⟩
  have move : ∀ k, k + 1 < N → ∀ s, V4 b z s →
      f (g (k + 1) * s) = f (g k * (zp z (lam (g k * a) + lam (g (k + 1))) * (a * s * a))) := by
    intro k hk s hs
    obtain ⟨t, ht, ⟨l, e⟩, h⟩ := carry H S (g := g k * a) (h := g (k + 1)) trivial (nx k hk).symm hm0
      (by
        rintro ⟨t, ht, e⟩
        have h1 : g (k + 1) * a = g k * (a * t * a) := by rw [e]; simp only [mul_assoc]
        obtain ⟨l', h3, h4, h5, h6⟩ := nxb (k + 1) hk
        have h7 := bt (v4_a H ht) h1
        have := inj _ _ h3 (by omega) (h4.symm.trans h7)
        have h8 : k = 0 := by omega
        subst h8
        have h9 : N - 1 = 0 + 1 := by omega
        rw [h9, h1, g0] at gl
        rw [mul_assoc (y * (b * c) ^ p)] at gl
        exact pq.2.2.2.2 (pv p q pq.1 pq.2.1 _ _ (H.v4_mul hw (v4_a H ht)) hw' gl))
      (fun x hx => q1 k hk x hx)
    have k1 : kap (g k * a * (b * c) ^ l * b) = 0 := by
      rw [K.kb, kap_pow H K, K.ka, kg k (by omega)]; decide
    have e' : g (k + 1) = g k * a * (b * c) ^ l * b * t := by rw [e, mul_assoc _ b t]
    have k2 := even_v4 H K (g := g k * a * (b * c) ^ l * b) ht (by rw [← e', kg _ hk, k1])
    rw [← e', K.lb, lam_pow H K] at k2
    rw [h s hs, mul_assoc (g k * a), sX _ (sg k (by omega)) _ (H.v4_mul ht hs), k2, add_comm]
    congr 2
    rw [show a * (zp z (lam (g k * a) + lam (g (k + 1))) * s) * a =
      a * zp z (lam (g k * a) + lam (g (k + 1))) * a * (a * s * a) by
        simp only [← mul_assoc]; rw [H.ra], zp_a H]
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have along : ∀ k, k < N → ∀ s, V4 b z s → f (g k * s) =
      f (g 0 * (zp z (∑ l ∈ Finset.range k, (lam (g l * a) + lam (g (l + 1)))) * (a ^ k * s * (a ^ k)⁻¹))) := by
    intro k
    induction k with
    | zero => intro _ s _; simp [zp]
    | succ k ih =>
      intro hk s hs
      rw [move k hk s hs, ih (by omega) _ (H.v4_mul (zp_v4 H _) (v4_a H hs)), Finset.sum_range_succ,
        ← zp_add H (∑ l ∈ Finset.range k, (lam (g l * a) + lam (g (l + 1))))]
      congr 2
      rw [mul_assoc (zp z _) (zp z _)]
      congr 1
      have h1 : a ^ k * zp z (lam (g k * a) + lam (g (k + 1))) * (a ^ k)⁻¹ =
          zp z (lam (g k * a) + lam (g (k + 1))) := by
        have : Commute (a ^ k) (zp z (lam (g k * a) + lam (g (k + 1)))) := by
          refine Commute.pow_left ?_ k
          have := congrArg (· * a) (zp_a H (lam (g k * a) + lam (g (k + 1))))
          simp only [H.ra] at this; exact this
        rw [this.eq, mul_inv_cancel_right]
      rw [pow_succ, mul_inv_rev, ai]
      nth_rewrite 2 [← h1]
      group
  -- once around
  set σ := ∑ l ∈ Finset.range (N - 1), (lam (g l * a) + lam (g (l + 1))) with hσ
  have tele : σ + (lam (g (N - 1) * a) + lam (g 0)) = 1 := by
    have h1 : ∀ n, ∑ l ∈ Finset.range n, (lam (g l * a) + lam (g (l + 1))) + (lam (g n * a) + lam (g 0)) =
        ∑ i ∈ Finset.range (n + 1), (lam (g i * a) + lam (g i)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ _ (n + 1), ← ih, Finset.sum_range_succ]
        have : lam (g (n + 1)) + lam (g (n + 1)) = 0 := CharTwo.add_self_eq_zero _
        linear_combination (0 : ZMod 2) * this
    rw [hσ, h1, show N - 1 + 1 = N by omega, odd]
  have ke : ∀ {x t : G} (n : ℕ), V4 b z t → kap x = 0 → kap (x * (b * c) ^ n * t) = 0 →
      t = zp z (lam (x * (b * c) ^ n * t) + lam x) := by
    intro x t n ht h1 h2
    have e1 := kap_pow H K x n
    have e2 := lam_pow H K x n
    rw [zpow_natCast] at e1 e2
    have := even_v4 H K (g := x * (b * c) ^ n) ht (by rw [h2, e1, h1])
    rwa [e2] at this
  have w0 := ke p hw ky (by rw [← g0]; exact kg 0 (by omega))
  rw [← g0] at w0
  have w1 := ke q (H.v4_mul hw' (show V4 b z b by simp [V4])) ky (by
    rw [← mul_assoc, ← gl, K.kb, K.ka, kg _ (by omega)]; decide)
  rw [← mul_assoc, ← gl, K.lb] at w1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = lam (g (N - 1) * a) + lam y := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = lam (g 0) + lam y := ⟨_, rfl⟩
  rw [← hμ] at w1; rw [← hν] at w0
  have w1' : w' = zp z μ * b := by rw [← w1, H.rb]
  have round : ∀ s, V4 b z s → f (y * (b * c) ^ q * (z * b * s)) = f (y * (b * c) ^ p * s) := by
    intro s hs
    have h1 := sX _ (sg (N - 1) (by omega)) (zp z (1 + μ) * s)
      (H.v4_mul (zp_v4 H _) hs)
    rw [along (N - 1) (by omega) _ (v4_a H (H.v4_mul (zp_v4 H _) hs)), ← hσ] at h1
    have aN : a ^ (N - 1) = a := by
      obtain ⟨n, hn⟩ : ∃ n, N - 1 = 2 * n + 1 := ⟨(N - 2) / 2, by omega⟩
      rw [hn, pow_succ, pow_mul, pow_two, H.aa, one_pow, one_mul]
    rw [aN, ai, gl, g0, w0, w1'] at h1
    have e1 : y * (b * c) ^ q * (zp z μ * b) *
        (zp z (1 + μ) * s) = y * (b * c) ^ q * (z * b * s) := by
      have : zp z μ * b * zp z (1 + μ) = z * b := by
        rw [mul_assoc, ← zp_b H, ← mul_assoc, zp_add H]
        congr 1
        rw [show ∀ u : ZMod 2, u + (1 + u) = 1 by decide]; simp [zp]
      rw [mul_assoc (y * (b * c) ^ q), ← mul_assoc _ _ s, this]
    have e2 : y * (b * c) ^ p * zp z ν * (zp z σ * (a * (a * (zp z
        (1 + μ) * s) * a) * a)) = y * (b * c) ^ p * s := by
      have h2 : a * (a * (zp z (1 + μ) * s) * a) * a =
          zp z (1 + μ) * s := by
        simp only [← mul_assoc]; rw [H.ra, H.aa, one_mul]
      rw [h2, mul_assoc (y * (b * c) ^ p), ← mul_assoc (zp z σ), zp_add H, ← mul_assoc (zp z _), zp_add H]
      have : ν + (σ + (1 + μ)) = 0 := by
        rw [hν, hμ]
        have h3 : lam y + lam y = 0 := CharTwo.add_self_eq_zero _
        have h4 : (1 : ZMod 2) + 1 = 0 := by decide
        linear_combination tele + h3 + h4
      rw [this]; simp [zp]
    rw [e1, e2] at h1
    exact h1
  have vv : ∀ s : G, z * b * (z * b * s) = s := fun s => by
    rw [← mul_assoc, show z * b * (z * b) = 1 by
      rw [← mul_assoc, H.zb (z * b), H.rb, H.zz], one_mul]
  have R : ∀ s, V4 b z s → f (y * (b * c) ^ i * s) = f (y * (b * c) ^ j * (z * b * s)) := by
    intro s hs
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at round
    · exact (round s hs).symm
    · have := round (z * b * s) (H.v4_mul (by simp [V4]) hs)
      rwa [vv] at this
  -- the two lines of the first block
  have qz : ∀ l : ℕ, l < orderOf (b * c) → l ≠ 0 → l ≠ i → l ≠ j → Plan.Z0 b z f (y * (b * c) ^ l) := by
    intro l hl n1 n2 n3
    refine q0 _ (mρ' _ _) ?_
    rintro l' h ⟨t, ht, e⟩
    have := pv l l' hl (by omega) 1 t (by simp [V4]) ht (by rw [mul_one]; exact e)
    omega
  have l1 : ∀ l : ℕ, l < orderOf (b * c) → l ≠ 0 → l ≠ i → l ≠ j →
      f (y * (b * c) ^ l * b) = f (y * (b * c) ^ l) := fun l hl n1 n2 n3 => (qz l hl n1 n2 n3).1
  have shift : ∀ (x : G) (i l : ℕ), x * (b * c) ^ i * (b * c) ^ l = x * (b * c) ^ (i + l) := fun x i l => by
    rw [pow_add, mul_assoc]
  have a1 : f (y * (b * c) ^ i) = f (y * b) := line_walk H S trivial i0 fun l h1 h2 =>
    l1 l (by omega) (by omega) (by omega) (by omega)
  have a2 : f (y * (b * c) ^ j) = f (y * (b * c) ^ i * b) := by
    have := line_walk H S (g := y * (b * c) ^ i) trivial (n := j - i) (by omega) fun l h1 h2 => by
      rw [shift]; exact l1 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show i + (j - i) = j by omega] at this
  have a3 : f y = f (y * (b * c) ^ j * b) := by
    have := line_walk H S (g := y * (b * c) ^ j) trivial (n := orderOf (b * c) - j) (by omega) fun l h1 h2 => by
      rw [shift]; exact l1 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show j + (orderOf (b * c) - j) = orderOf (b * c) by omega, pow_orderOf_eq_one, mul_one] at this
  have l2 : ∀ l : ℕ, l < orderOf (b * c) → l ≠ 0 → l ≠ i' → l ≠ j' →
      f (y * z * (b * c) ^ l * b) = f (y * z * (b * c) ^ l) := by
    intro l hl n1 n2 n3
    obtain ⟨n, hn⟩ := H.pow l
    have k0 := Int.emod_nonneg n (show (orderOf (b * c) : ℤ) ≠ 0 by omega)
    have k1 := Int.emod_lt_of_pos n (show (0 : ℤ) < orderOf (b * c) by omega)
    obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n % orderOf (b * c) := ⟨_, Int.toNat_of_nonneg k0⟩
    have e0 : (b * c) ^ n' = z * (b * c) ^ l * z := by
      rw [← zpow_natCast, hn', zpow_mod_orderOf, ← hn, zpow_natCast]
    have back : (b * c) ^ l = z * (b * c) ^ n' * z := by
      rw [e0]; simp only [← mul_assoc]; rw [H.zz, one_mul, H.rz]
    have e : y * z * (b * c) ^ l = y * (b * c) ^ n' * z := by
      rw [back]; simp only [← mul_assoc]; rw [H.rz]
    rw [e]
    refine (qz n' (by omega) (fun h => n1 ?_) (fun h => n2 ?_) fun h => n3 ?_).2
    · exact pinj l 0 hl hm0 (by rw [back, h, pow_zero, mul_one, H.zz])
    · exact pinj l i' hl im' (by rw [back, h, hi])
    · exact pinj l j' hl (by omega) (by rw [back, h, hj])
  have zi : y * z * (b * c) ^ i' = y * (b * c) ^ i * z := by
    rw [← hi]; simp only [← mul_assoc]; rw [H.rz]
  have zj : y * z * (b * c) ^ j' = y * (b * c) ^ j * z := by
    rw [← hj]; simp only [← mul_assoc]; rw [H.rz]
  have b1 : f (y * (b * c) ^ j * z) = f (y * z * b) := by
    rw [← zj]
    exact line_walk H S trivial j0' fun l h1 h2 => l2 l (by omega) (by omega) (by omega) (by omega)
  have b2 : f (y * (b * c) ^ i * z) = f (y * (b * c) ^ j * z * b) := by
    have := line_walk H S (g := y * z * (b * c) ^ j') trivial (n := i' - j') (by omega) fun l h1 h2 => by
      rw [shift]; exact l2 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show j' + (i' - j') = i' by omega, zi, zj] at this
  have b3 : f (y * z) = f (y * (b * c) ^ i * z * b) := by
    have := line_walk H S (g := y * z * (b * c) ^ i') trivial (n := orderOf (b * c) - i') (by omega)
      fun l h1 h2 => by rw [shift]; exact l2 _ (by omega) (by omega) (by omega) (by omega)
    rwa [shift, show i' + (orderOf (b * c) - i') = orderOf (b * c) by omega, pow_orderOf_eq_one, mul_one,
      zi] at this
  -- the block `r`
  obtain ⟨t1, t2⟩ := last H S (g := y * a) trivial hm0 qr
  have sy : S0 y := Or.inl rfl
  have y1 := sX y sy 1 (by simp [V4])
  have y2 := sX y sy b (by simp [V4])
  have y3 := sX y sy z (by simp [V4])
  have y4 := sX y sy (z * b) (by simp [V4])
  have aba' : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
  have aza : a * z * a = z := by rw [H.za, H.aa, one_mul]
  have azb : a * (z * b) * a = b := by
    rw [← aba']; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
  rw [mul_one, mul_one, H.aa, mul_one] at y1
  rw [aba', ← mul_assoc y] at y2; rw [aza] at y3; rw [azb, ← mul_assoc (y * a)] at y4
  have c1 : f (y * z * b) = f y := by rw [← y2, t1, y1]
  have c2 : f (y * b) = f (y * z) := by rw [← y4, t2, y3]
  have R1 := R 1 (by simp [V4])
  have R2 := R b (by simp [V4])
  have R3 := R z (by simp [V4])
  have R4 := R (z * b) (by simp [V4])
  rw [mul_one, mul_one, ← mul_assoc] at R1
  rw [show z * b * b = z by rw [H.rb]] at R2
  rw [show z * b * z = b from H.zbz] at R3
  rw [show z * b * (z * b) = 1 by have := vv 1; simpa using this, mul_one, ← mul_assoc] at R4
  -- all values are equal
  have v1 : f (y * (b * c) ^ i * z) = f y := by rw [R3, a3]
  have v2 : f (y * (b * c) ^ j * z * b) = f y := by rw [← b2, v1]
  have v3 : f (y * (b * c) ^ i) = f y := by rw [R1, v2]
  have v4 : f (y * b) = f y := by rw [← a1, v3]
  have v5 : f (y * z) = f y := by rw [← c2, v4]
  have v6 : f (y * (b * c) ^ i * z * b) = f y := by rw [← b3, v5]
  have v7 : f (y * (b * c) ^ j) = f y := by rw [← R4, v6]
  have v8 : f (y * (b * c) ^ i * b) = f y := by rw [← a2, v7]
  have v9 : f (y * (b * c) ^ j * z) = f y := by rw [b1, c1]
  have ally : ∀ s, V4 b z s → f (y * s) = f y := by
    rintro s (h | h | h | h) <;> rw [h]
    exacts [by rw [mul_one], v4, v5, by rw [← mul_assoc, c1]]
  have alli : ∀ s, V4 b z s → f (y * (b * c) ^ i * s) = f y := by
    rintro s (h | h | h | h) <;> rw [h]
    exacts [by rw [mul_one, v3], v8, v1, by rw [← mul_assoc, v6]]
  have allj : ∀ s, V4 b z s → f (y * (b * c) ^ j * s) = f y := by
    rintro s (h | h | h | h) <;> rw [h]
    exacts [by rw [mul_one, v7], a3.symm, v9, by rw [← mul_assoc, v2]]
  have all0 : ∀ s, V4 b z s → f (g 0 * s) = f y := by
    intro s hs
    rw [g0, mul_assoc]
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    exacts [alli _ (H.v4_mul hw hs), allj _ (H.v4_mul hw hs)]
  have allg : ∀ k, k < N → ∀ s, V4 b z s → f (g k * s) = f y := by
    intro k hk s hs
    rw [along k hk s hs, all0 _ (H.v4_mul (zp_v4 H _) (v4_pow H hs k))]
  have allga : ∀ k, k < N → ∀ s, V4 b z s → f (g k * a * s) = f y := by
    intro k hk s hs
    rw [sX _ (sg k hk) s hs, allg k hk _ (v4_a H hs)]
  have allya : ∀ s, V4 b z s → f (y * a * s) = f y := fun s hs => by rw [sX y sy s hs, ally _ (v4_a H hs)]
  have z0 : ∀ g : G, (∀ s, V4 b z s → f (g * s) = f y) → Plan.Z0 b z f g := fun g h =>
    ⟨by rw [h b (by simp [V4])]; simpa using (h 1 (by simp [V4])).symm,
      by rw [mul_assoc, h _ (by simp [V4]), h z (by simp [V4])]⟩
  have done : ∀ {q : G}, (∀ s, V4 b z s → f (q * s) = f y) → (∀ x : G, (x : G ⧸ E) = q → Plan.Z0 b z f x) →
      ∀ x : G, (x : G ⧸ E) = q → f x = f y := by
    intro q h1 h2 x hx
    have e1 : f q = f y := by have := h1 1 (by simp [V4]); rwa [mul_one] at this
    rw [block_const H S hm0 (v := (q : G ⧸ E)) trivial h2 rfl (by rw [h1 z (by simp [V4]), e1]) x hx, e1]
  refine ⟨f y, fun x hx => ?_⟩
  rcases (PW _).1 hx with h | ⟨k, hk, h⟩
  · refine done allya (fun x hx => ?_) x h
    by_cases h1 : ∃ t, V4 b z t ∧ x = y * a * t
    · obtain ⟨t, ht, rfl⟩ := h1; exact Plan.Z0_v4 H ht (z0 _ allya)
    · exact qr x hx h1
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · subst k0
    refine done ally (fun x hx => ?_) x (h.symm.trans yu.symm)
    by_cases h1 : ∃ l, (l = 0 ∨ l = i ∨ l = j) ∧ ∃ t, V4 b z t ∧ x = y * (b * c) ^ l * t
    · obtain ⟨l, hl, t, ht, rfl⟩ := h1
      refine Plan.Z0_v4 H ht (z0 _ ?_)
      rcases hl with h | h | h <;> rw [h]
      · rw [pow_zero, mul_one]; exact ally
      · exact alli
      · exact allj
    · push Not at h1
      exact q0 x hx fun l hl ⟨t, ht, e⟩ => h1 l hl t ht e
  · refine done (allg k hk) (fun x hx => ?_) x h.symm
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases h1 : ∃ t, V4 b z t ∧ x = g k * a * t
    · obtain ⟨t, ht, rfl⟩ := h1; exact Plan.Z0_v4 H ht (z0 _ (allga k (by omega)))
    by_cases h2 : ∃ t, V4 b z t ∧ x = g (k + 1) * t
    · obtain ⟨t, ht, rfl⟩ := h2; exact Plan.Z0_v4 H ht (z0 _ (allg _ hk))
    exact q1 k hk x (hx.trans (nx k hk).symm) h1 h2

end

end PairLine
