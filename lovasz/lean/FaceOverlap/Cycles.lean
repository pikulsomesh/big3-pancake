import Face.Repeated
import NormalLift.Switch

/-! The cycles that are left on a face after it is switched (`lovasz/FACE_OVERLAP.md`, 1.6 and 1.7).

`K = ⟨ac⟩ ∩ ⟨bc⟩` has `k` elements, `(bc)^(m/k) = (ac)^u`, and no power of `ac` is of the form `(bc)^j c`.
The points of the face are on `gcd(l, u - 1)` cycles, where `l = |ac|`, and each cycle runs through all
of these points. Multiplication by elements of `K` permutes these cycles transitively. -/

namespace Face.Rep0

universe u

open HardCase PathTheorem NormalLift
open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G} {u : ℤ} [Finite G] (R : Rep0 a b c u)

/-- the cycle of a vertex after switching the face -/
noncomputable abbrev cyc (a b c : G) (g : G) : Pt a b c (gadget a c) := pt a b c (gadget a c) g

/-- the number of steps around a point between two visits of the face -/
noncomputable abbrev qq (b c a : G) : ℕ := orderOf (b * c) / Nat.card (KK a b c)

/-- `h` is on the arc that starts at `(ac)ⁱ`. -/
def Arc (a b c : G) (i : ℤ) (h : G) : Prop :=
  ∃ j < qq b c a, h = (a * c) ^ i * (b * c) ^ j ∨ h = (a * c) ^ i * (b * c) ^ j * b

include R

omit R in
lemma q_pos : 0 < qq b c a := Nat.div_pos (Nat.le_of_dvd (orderOf_pos _)
    (card_dvd (a := a) (b := b) (c := c)).2) kpos

omit [Finite G] in
lemma mem_E {g : G} : g ∈ Subgroup.closure ({a, c} : Set G) ↔
    ∃ i : ℤ, g = (a * c) ^ i ∨ g = (a * c) ^ i * c := mem_dihedral R.I.a2 R.I.c2

omit [Finite G] in
lemma mem_D {g : G} : g ∈ Subgroup.closure ({b, c} : Set G) ↔
    ∃ i : ℤ, g = (b * c) ^ i ∨ g = (b * c) ^ i * c := mem_dihedral R.I.b2 R.I.c2

omit [Finite G] in
lemma t_mem (i : ℤ) : (a * c) ^ i ∈ Subgroup.closure ({a, c} : Set G) := R.mem_E.2 ⟨i, Or.inl rfl⟩

omit [Finite G] R in
lemma c_mem : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)

omit [Finite G] in
lemma yb (j : ℕ) : (b * c) ^ j * b = (b * c) ^ (j + 1) * c := by
  rw [pow_succ]; simp only [mul_assoc, R.I.c2, mul_one]

/-- `(bc)^j` is on the face only at the ends of the arc -/
lemma y_notMem {j : ℕ} (h0 : 0 < j) (hj : j < qq b c a) :
    (b * c) ^ j ∉ Subgroup.closure ({a, c} : Set G) := by
  intro h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h0
  rw [zero_add] at h hj
  refine R.not_mem i hj ?_
  rw [R.yb]
  exact Subgroup.mul_mem _ h c_mem

omit [Finite G] in
lemma ca : c * a = (a * c)⁻¹ := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_left R.I.a2, inv_eq_of_mul_eq_one_left R.I.c2]

/-- the last vertex of the arc -/
lemma last (i : ℤ) : (a * c) ^ i * (b * c) ^ (qq b c a - 1) * b = (a * c) ^ (i + u) * c := by
  rw [mul_assoc, R.yb, Nat.sub_add_cancel q_pos, R.hu, ← mul_assoc, zpow_add]

/-- Every vertex at a point of the face is on an arc. -/
lemma exists_arc {h : G} (hh : ∃ e ∈ Subgroup.closure ({a, c} : Set G),
    ((e : G) : G ⧸ Subgroup.closure {b, c}) = h) : ∃ i, Arc a b c i h := by
  obtain ⟨e, he, h1⟩ := hh
  have hcD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  obtain ⟨i, x, hx, rfl⟩ : ∃ i : ℤ, ∃ x ∈ Subgroup.closure ({b, c} : Set G), h = (a * c) ^ i * x := by
    have h2 := QuotientGroup.eq.1 h1
    obtain ⟨i, rfl | rfl⟩ := R.mem_E.1 he
    · exact ⟨i, _, h2, by group⟩
    · exact ⟨i, c * (((a * c) ^ i * c)⁻¹ * h), Subgroup.mul_mem _ hcD h2, by group⟩
  -- a rotation
  have rot : ∀ i n : ℤ, ∃ i' : ℤ, ∃ j < qq b c a, (a * c) ^ i * (b * c) ^ n = (a * c) ^ i' * (b * c) ^ j := by
    intro i n
    have hq : (0 : ℤ) < qq b c a := by exact_mod_cast q_pos
    refine ⟨i + u * (n / qq b c a), (n % qq b c a).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos n hq
      have := Int.emod_nonneg n hq.ne'
      omega
    · rw [zpow_add, zpow_mul, ← R.hu, mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast (b * c) (n % _).toNat, ← zpow_mul, ← zpow_add,
        Int.toNat_of_nonneg (Int.emod_nonneg n hq.ne')]
      congr 1
      exact (Int.mul_ediv_add_emod n _).symm
  obtain ⟨n, rfl | rfl⟩ := R.mem_D.1 hx
  · obtain ⟨i', j, hj, e⟩ := rot i n
    exact ⟨i', j, hj, Or.inl e⟩
  · obtain ⟨i', j, hj, e⟩ := rot i (n - 1)
    refine ⟨i', j, hj, Or.inr ?_⟩
    rw [← e, zpow_sub_one, mul_inv_rev, inv_eq_of_mul_eq_one_left R.I.b2, inv_eq_of_mul_eq_one_left R.I.c2]
    simp only [mul_assoc, R.I.b2, mul_one]

/-- An arc is on one cycle. -/
lemma cyc_arc {i : ℤ} {h : G} (hh : Arc a b c i h) : cyc a b c h = cyc a b c ((a * c) ^ i) := by
  obtain ⟨j, hj, hh⟩ := hh
  have h1 := R.arc (R.t_mem i) j hj
  rcases hh with rfl | rfl
  · exact (pt_eq.2 h1).symm
  · exact (pt_eq.2 (h1.trans ((gadget_edges R.I).2.1 _))).symm

/-- One turn around the face. -/
lemma cyc_turn (i t : ℤ) : cyc a b c ((a * c) ^ (i + (u - 1) * t)) = cyc a b c ((a * c) ^ i) := by
  obtain ⟨hv, -, -⟩ := gadget_edges R.I
  have one : ∀ i, cyc a b c ((a * c) ^ (i + (u - 1))) = cyc a b c ((a * c) ^ i) := by
    intro i
    have h0 := R.cyc_arc (i := i) ⟨qq b c a - 1, Nat.sub_lt q_pos Nat.one_pos, Or.inr rfl⟩
    rw [R.last] at h0
    have h1 : (a * c) ^ (i + u) * c ∈ Subgroup.closure ({a, c} : Set G) :=
      Subgroup.mul_mem _ (R.t_mem _) c_mem
    have h2 := (R.I.adj hv (s := a) (by simp) ((a * c) ^ (i + u) * c) (by
      rw [gadget, ite_eq_left h1]; exact R.I.ac)).reachable
    rw [mul_assoc, R.ca, ← zpow_sub_one, add_sub_assoc] at h2
    exact (pt_eq.2 h2).symm.trans h0
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [← ih, ← one (i + (u - 1) * t)]; congr 2; ring
  | pred t ih => rw [← ih, ← one (i + (u - 1) * (-t - 1))]; congr 2; ring

omit [Finite G] R in
lemma add_mod {n : ℤ} {i i' x : ℤ} (h : i' ≡ i [ZMOD n]) (hx : n ∣ x) : i' + x ≡ i [ZMOD n] := by
  have := h.add (Int.modEq_zero_iff_dvd.2 hx)
  rwa [add_zero] at this

/-- The arcs of one cycle have the same number modulo `gcd(l, u - 1)`. -/
lemma mod_of_cyc {i j : ℤ} (h : cyc a b c ((a * c) ^ i) = cyc a b c ((a * c) ^ j)) :
    j ≡ i [ZMOD Int.gcd (orderOf (a * c)) (u - 1)] := by
  set n : ℤ := ((Int.gcd (orderOf (a * c)) (u - 1) : ℕ) : ℤ) with hn
  have hnu : n ∣ u - 1 := Int.gcd_dvd_right ..
  have hnl : n ∣ orderOf (a * c) := Int.gcd_dvd_left ..
  have key : ∀ g h, (fac a b c (gadget a c)).Adj g h → (∃ i', i' ≡ i [ZMOD n] ∧ Arc a b c i' g) →
      ∃ i', i' ≡ i [ZMOD n] ∧ Arc a b c i' h := by
    rintro g h hadj ⟨i', hi, q, hq, hg⟩
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    have e2 : ∀ g : G, g * b * b = g := fun g => by rw [mul_assoc, R.I.b2, mul_one]
    have e3 : ∀ g : G, g * c * c = g := fun g => by rw [mul_assoc, R.I.c2, mul_one]
    rcases hg with rfl | rfl
    · rcases hs with rfl | rfl | rfl
      · -- along the face
        have hE : (s * c) ^ i' * (b * c) ^ q ∈ Subgroup.closure ({s, c} : Set G) := by
          by_contra h; rw [gadget, ite_eq_right h] at h1; exact h1 rfl
        obtain rfl : q = 0 := by
          by_contra h0
          exact R.y_notMem (Nat.pos_of_ne_zero h0) hq ((Subgroup.mul_mem_cancel_left _ (R.t_mem _)).1 hE)
        refine ⟨i' + -(u - 1), add_mod hi ((dvd_neg).2 hnu), qq b c s - 1, Nat.sub_lt q_pos Nat.one_pos, Or.inr ?_⟩
        rw [R.last, show i' + -(u - 1) + u = i' + 1 by ring, zpow_add_one, pow_zero, mul_one]
        rw [← mul_assoc, e3]
      · exact ⟨i', hi, q, hq, Or.inr rfl⟩
      · have hE : (a * s) ^ i' * (b * s) ^ q ∉ Subgroup.closure ({a, s} : Set G) := by
          intro h; rw [gadget, ite_eq_left h] at h1; exact h1 rfl
        rcases Nat.eq_zero_or_pos q with rfl | h0
        · exact absurd (by simpa using R.t_mem i') hE
        · refine ⟨i', hi, q - 1, by omega, Or.inr ?_⟩
          rw [mul_assoc _ _ b, R.yb, Nat.sub_add_cancel h0, mul_assoc]
    · have hlast : (a * c) ^ i' * (b * c) ^ q * b ∈ Subgroup.closure ({a, c} : Set G) → q = qq b c a - 1 := by
        intro hE
        by_contra h0
        rw [mul_assoc] at hE
        exact R.not_mem q (by change q + 1 < qq b c a; omega)
          ((Subgroup.mul_mem_cancel_left _ (R.t_mem _)).1 hE)
      rcases hs with rfl | rfl | rfl
      · have hE : (s * c) ^ i' * (b * c) ^ q * b ∈ Subgroup.closure ({s, c} : Set G) := by
          by_contra h; rw [gadget, ite_eq_right h] at h1; exact h1 rfl
        obtain rfl := hlast hE
        refine ⟨i' + (u - 1), add_mod hi hnu, 0, q_pos, Or.inl ?_⟩
        rw [R.last, mul_assoc, R.ca, ← zpow_sub_one, pow_zero, mul_one, add_sub_assoc]
      · exact ⟨i', hi, q, hq, Or.inl (e2 _)⟩
      · have hE : (a * s) ^ i' * (b * s) ^ q * b ∉ Subgroup.closure ({a, s} : Set G) := by
          intro h; rw [gadget, ite_eq_left h] at h1; exact h1 rfl
        refine ⟨i', hi, q + 1, ?_, Or.inl ?_⟩
        · by_contra h0
          obtain rfl : q = qq b s a - 1 := by omega
          rw [R.last] at hE
          exact hE (Subgroup.mul_mem _ (R.t_mem _) c_mem)
        · rw [mul_assoc _ _ b, R.yb, ← mul_assoc, e3]
  have hr : ∀ g h, (fac a b c (gadget a c)).Reachable g h → (∃ i', i' ≡ i [ZMOD n] ∧ Arc a b c i' g) →
      ∃ i', i' ≡ i [ZMOD n] ∧ Arc a b c i' h := by
    rintro g h ⟨w⟩
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun h => ih (key _ _ hadj h)
  obtain ⟨i', hi, q, hq, hh⟩ := hr _ _ (pt_eq.1 h) ⟨i, Int.ModEq.refl _, 0, q_pos, Or.inl (by simp)⟩
  rcases hh with hh | hh
  · have h1 : (b * c) ^ q = (a * c) ^ (-i' + j) := by rw [zpow_add, hh]; group
    obtain rfl : q = 0 := by
      by_contra h0
      exact R.y_notMem (Nat.pos_of_ne_zero h0) hq (h1 ▸ R.t_mem _)
    rw [pow_zero, mul_one, zpow_eq_zpow_iff_modEq] at hh
    exact (hh.of_dvd hnl).trans hi
  · rw [mul_assoc, R.yb] at hh
    refine absurd ?_ (R.refl (-i' + j) (q + 1 : ℕ))
    rw [zpow_add, hh, zpow_natCast]; group

/-- **The number of cycles** on the points of the face is `gcd(l, u - 1)`. -/
theorem card_cycles {P : Finset (Pt a b c (gadget a c))}
    (hP : ∀ x, x ∈ P ↔ ∃ i : ℤ, x = cyc a b c ((a * c) ^ i)) :
    P.card = Int.gcd (orderOf (a * c)) (u - 1) := by
  set n := Int.gcd (orderOf (a * c)) (u - 1) with hn
  have hn0 : 0 < n := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast (orderOf_pos (a * c)).ne')
  rw [← Finset.card_range n]
  symm
  refine Finset.card_bij (fun i _ => cyc a b c ((a * c) ^ (i : ℤ))) (fun i _ => (hP _).2 ⟨i, rfl⟩) ?_ ?_
  · intro i hi j hj h
    have h1 := R.mod_of_cyc h
    rw [← hn, Int.natCast_modEq_iff] at h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.1 hi), Nat.mod_eq_of_lt (Finset.mem_range.1 hj)] at h1
    exact h1.symm
  · intro x hx
    obtain ⟨i, rfl⟩ := (hP x).1 hx
    have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
    have h1 := Int.emod_nonneg i hn0'.ne'
    have h2 := Int.emod_lt_of_pos i hn0'
    refine ⟨(i % n).toNat, Finset.mem_range.2 (by omega), ?_⟩
    rw [Int.toNat_of_nonneg h1]
    -- `n = l x + (u - 1) y`
    have h3 := Int.gcd_eq_gcd_ab (orderOf (a * c)) (u - 1)
    rw [← hn] at h3
    have h4 : (a * c) ^ (i % n) = (a * c) ^ (i + (u - 1) *
        (-(i / n) * Int.gcdB (orderOf (a * c)) (u - 1))) := by
      rw [zpow_eq_zpow_iff_modEq]
      refine Int.modEq_iff_dvd.2 ⟨(i / n) * Int.gcdA (orderOf (a * c)) (u - 1), ?_⟩
      have h5 := Int.mul_ediv_add_emod i n
      linear_combination (i / n) * h3 - h5
    rw [h4]; exact R.cyc_turn _ _

/-- **Parity takes care of itself**: the number of cycles has the parity of `l' + 1`, where `l'` is the
number of points of the face. -/
lemma parity (hl : Even (orderOf (a * c))) : Even (Int.gcd (orderOf (a * c)) (u - 1) +
    (orderOf (a * c) / Nat.card (KK a b c) + 1)) := by
  obtain ⟨h1, h2⟩ := card_dvd (a := a) (b := b) (c := c)
  set k := Nat.card (KK a b c) with hk
  set l' := orderOf (a * c) / k with hl'
  have hlk : l' * k = orderOf (a * c) := Nat.div_mul_cancel h1
  have hkp : 0 < k := kpos
  have e1 : Even (Int.gcd (orderOf (a * c)) (u - 1)) ↔ Odd u := by
    have : Even (Int.gcd (orderOf (a * c)) (u - 1)) ↔ Even (u - 1) := by
      rw [even_iff_two_dvd, even_iff_two_dvd, ← Int.natCast_dvd_natCast]
      exact ⟨fun h => h.trans (Int.gcd_dvd_right ..),
        fun h => Int.dvd_coe_gcd (by exact_mod_cast hl.two_dvd) h⟩
    rw [this, Int.even_sub_one, Int.not_even_iff_odd]
  obtain ⟨s, hs⟩ : (l' : ℤ) ∣ u := R.dvd_u
  rcases Nat.even_or_odd l' with h | h
  · have hu : Even u := by
      rw [hs]; exact (Int.even_coe_nat l').2 h |>.mul_right _
    have : ¬ Even (Int.gcd (orderOf (a * c)) (u - 1)) := by
      rw [e1, Int.not_odd_iff_even]; exact hu
    exact (Nat.not_even_iff_odd.1 this).add_odd h.add_one
  · -- `(ac)^u` generates `K`, so `s` is odd
    have hke : Even k := by
      rw [← hlk, Nat.even_mul] at hl
      exact hl.resolve_left (Nat.not_even_iff_odd.2 h)
    have hsodd : Odd s := by
      by_contra hs2
      obtain ⟨s', rfl⟩ := Int.not_odd_iff_even.1 hs2
      obtain ⟨k', hk'⟩ := hke
      have h3 : (b * c) ^ (qq b c a * k') = 1 := by
        rw [pow_mul, R.hu, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, ← hlk, hs, hk']
        exact ⟨s', by push_cast; ring⟩
      have h4 := Nat.le_of_dvd (Nat.mul_pos q_pos (by omega)) (orderOf_dvd_of_pow_eq_one h3)
      have h5 : qq b c a * k = orderOf (b * c) := Nat.div_mul_cancel h2
      have h6 : qq b c a * k' < qq b c a * k := Nat.mul_lt_mul_of_pos_left (by omega) q_pos
      omega
    have : Even (Int.gcd (orderOf (a * c)) (u - 1)) := by
      rw [e1, hs]; exact ((Int.odd_coe_nat l').2 h).mul hsodd
    exact this.add (h.add_one)

end Face.Rep0
