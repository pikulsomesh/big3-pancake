import EvenOverlap.CentralTree
import Explode.MainEven

/-! Hamilton cycles when `D ∩ aDa` contains a reflection `r` with `(rb)² ∈ D ∩ aDa`. -/

namespace EvenOverlap

universe u

open Finset HardCase TheoremD PathTheorem Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

lemma cube {x r w : G} (h : x * r = w * r * x) (cw : x * w = w * x) :
    x * (x * x) * r = w * w * w * r * (x * (x * x)) := by
  have h2 : ∀ z, x * (r * z) = w * (r * (x * z)) := fun z => by
    rw [← mul_assoc, h]; simp only [mul_assoc]
  have h1 : ∀ z, x * (w * z) = w * (x * z) := fun z => by
    rw [← mul_assoc, cw, mul_assoc]
  rw [mul_assoc x, mul_assoc x, h, mul_assoc w, h1, h2, h1, h1, h2]
  simp only [mul_assoc]

section
variable (H : Pts a b c D)
include H

lemma aa_mul (x y : G) : a * (x * y) * a = a * x * a * (a * y * a) := by
  simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]

lemma aa_aa (x : G) : a * (a * x * a) * a = x := by
  simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul, mul_one]

lemma aba_notMem : a * b * a ∉ D := fun h => H.ne3 1 (QuotientGroup.eq.2 (by
  rw [one_mul, one_mul, ia H, ← mul_assoc]; exact h))

/-- The least rotation in `D ∩ aDa`. -/
lemma exists_gen [Finite G] : ∃ N : ℤ, 0 < N ∧ ∀ i : ℤ, a * (c * b) ^ i * a ∈ D ↔ N ∣ i := by
  let S : AddSubgroup ℤ :=
    { carrier := {i | a * (c * b) ^ i * a ∈ D}
      zero_mem' := by simp [H.a2, D.one_mem]
      add_mem' := fun {x y} hx hy => by
        change a * (c * b) ^ (x + y) * a ∈ D
        rw [zpow_add, aa_mul H]; exact D.mul_mem hx hy
      neg_mem' := fun {x} hx => by
        change a * (c * b) ^ (-x) * a ∈ D
        have : a * (c * b) ^ (-x) * a = (a * (c * b) ^ x * a)⁻¹ := by
          rw [mul_inv_rev, mul_inv_rev, ia H, zpow_neg, mul_assoc]
        rw [this]; exact D.inv_mem hx }
  obtain ⟨⟨g, hgS⟩, hg⟩ := (Int.subgroup_cyclic S).exists_zsmul_surjective
  have hS : ∀ i : ℤ, a * (c * b) ^ i * a ∈ D ↔ g ∣ i := fun i => by
    change i ∈ S ↔ _
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hg ⟨i, h⟩
      have h1 : n * g = i := congrArg Subtype.val hn
      exact ⟨n, by rw [← h1, mul_comm]⟩
    · rintro ⟨n, rfl⟩
      rw [mul_comm, ← smul_eq_mul]; exact S.zsmul_mem hgS n
  have h0 : g ≠ 0 := by
    rintro rfl
    have h1 := (hS (orderOf (c * b))).1 (by
      rw [zpow_natCast, pow_orderOf_eq_one, mul_one, H.a2]; exact D.one_mem)
    have := orderOf_pos (c * b)
    rw [zero_dvd_iff] at h1; omega
  exact ⟨|g|, abs_pos.2 h0, fun i => by rw [hS, abs_dvd]⟩

variable {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include xb xc

lemma chi_s (j : ℤ) : χ ((c * b) ^ j) = 1 := by simp [xb, xc]

include xa in
/-- `a` inverts the rotations in `D ∩ aDa`. -/
lemma a_inverts {N : ℤ} (hN : ∀ i : ℤ, a * (c * b) ^ i * a ∈ D ↔ N ∣ i) {j : ℤ} (hj : N ∣ j) :
    a * (c * b) ^ j * a = (c * b) ^ (-j) := by
  have hz : a * (c * b) ^ N * a ∈ D := (hN N).2 dvd_rfl
  have hc : χ (a * (c * b) ^ N * a) = 1 := by
    rw [map_mul, map_mul, chi_s H xb xc, xa]; decide
  obtain ⟨i, hi⟩ : ∃ i : ℤ, a * (c * b) ^ N * a = (c * b) ^ i := by
    obtain ⟨i, h | h⟩ := D_form H hz
    · exact ⟨i, h⟩
    · rw [h, map_mul, chi_s H xb xc, xc] at hc; exact absurd hc (by decide)
  have hi2 : N ∣ i := by
    rw [← hN, ← hi, aa_aa H]; exact s_mem H N
  obtain ⟨k, rfl⟩ := hi2
  -- the action of `a` on the powers of `ζ`
  have hA : ∀ l : ℤ, a * (c * b) ^ (N * l) * a = (c * b) ^ (N * k * l) := by
    intro l
    have h1 : (a * (c * b) ^ N * a⁻¹) ^ l = a * ((c * b) ^ N) ^ l * a⁻¹ := conj_zpow
    rw [ia H, hi, ← zpow_mul, ← zpow_mul] at h1
    exact h1.symm
  have hB : ∀ l : ℤ, b * (c * b) ^ l * b = (c * b) ^ (-l) := fun l => by
    rw [bs H, mul_assoc, H.b2, mul_one]
  have e1 : a * (b * (a * (c * b) ^ N * a) * b) * a = b * (a * (b * (c * b) ^ N * b) * a) * b := by
    calc _ = (a * b * a) * (c * b) ^ N * (a * b * a) := by simp only [mul_assoc]
      _ = _ := by rw [H.braid]; simp only [mul_assoc]
  have hAA : (c * b) ^ (N * k * k) = (c * b) ^ N := by
    rw [← hA k, ← hi, aa_aa H]
  rw [hi, hB, hB, show -(N * k) = N * (-k) by ring, hA, show -N = N * (-1) by ring, hA, hB,
    show N * k * -k = -(N * k * k) by ring, show -(N * k * -1) = N * k by ring, zpow_neg, hAA] at e1
  obtain ⟨l, rfl⟩ := hj
  rw [hA, zpow_mul, ← e1, inv_zpow', ← zpow_mul]; congr 1; ring

include xa in
/-- The structure of `D ∩ aDa` when it contains a reflection `r` with `(rb)² ∈ D ∩ aDa`. -/
lemma exists_ref [Finite G] {r : G} (hr : r ∈ D) (hra : a * r * a ∈ D)
    (hrot : r ∉ Subgroup.zpowers (b * c)) (hK : a * (r * b) ^ 2 * a ∈ D)
    (hcomm : Commute r (a * b) ∨ ¬ 3 ∣ orderOf (b * c)) : ∃ n, Ref a b c D n := by
  obtain ⟨N, hN0, hN⟩ := exists_gen H
  -- `r = sᵉ b`
  obtain ⟨e, rfl⟩ : ∃ e : ℤ, r = (c * b) ^ e * b := by
    obtain ⟨j, h | h⟩ := D_form H hr
    · refine absurd ?_ hrot
      have : c * b = (b * c)⁻¹ := by rw [mul_inv_rev, ib H, ic H]
      rw [h, this]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
    · exact ⟨j + 1, by rw [h, sc H, add_sub_cancel_right]⟩
  have h2e : N ∣ e * 2 := by
    rw [← hN]
    have : ((c * b) ^ e * b * b) ^ 2 = (c * b) ^ (e * 2) := by
      rw [mul_assoc, H.b2, mul_one, zpow_mul]; exact (zpow_natCast _ 2).symm
    rwa [this] at hK
  have hne : ¬ N ∣ e := fun h => by
    rw [aa_mul H, D.mul_mem_cancel_left ((hN e).2 h)] at hra
    exact aba_notMem H hra
  obtain ⟨n, hn, k, hk⟩ : ∃ n, N = 2 * n ∧ ∃ k, e = n * (2 * k + 1) := by
    obtain ⟨l, hl⟩ := h2e
    rcases Int.even_or_odd' l with ⟨k, rfl | rfl⟩
    · exact absurd ⟨k, by linarith⟩ hne
    · have h1 : N = 2 * (e - N * k) := by linarith
      obtain ⟨n, hn⟩ : ∃ n, n = e - N * k := ⟨_, rfl⟩
      rw [← hn] at h1
      refine ⟨n, h1, k, ?_⟩
      rw [h1] at hn
      linarith
  subst hn
  have href : ∀ i : ℤ, a * ((c * b) ^ i * b) * a ∈ D ↔ 2 * n ∣ i - n := fun i => by
    have h1 : (c * b) ^ i * b = (c * b) ^ (i - e) * ((c * b) ^ e * b) := by
      rw [← mul_assoc, ← zpow_add, sub_add_cancel]
    rw [h1, aa_mul H, D.mul_mem_cancel_right hra, hN,
      show i - n = i - e + 2 * n * k by rw [hk]; ring, dvd_add_left (Dvd.intro _ rfl)]
  refine ⟨n, by omega, hN, href, ?_⟩
  have inv : ∀ j, 2 * n ∣ j → a * (c * b) ^ j * a = (c * b) ^ (-j) := fun j =>
    a_inverts H xa xb xc hN
  -- `a r a = sⁱ b`
  obtain ⟨i, hi⟩ : ∃ i : ℤ, a * ((c * b) ^ n * b) * a = (c * b) ^ i * b := by
    have h1 := (href n).2 (by rw [sub_self]; exact dvd_zero _)
    have h2 : χ (a * ((c * b) ^ n * b) * a) = -1 := by
      rw [map_mul, map_mul, map_mul, chi_s H xb xc, xa, xb]; decide
    obtain ⟨j, h | h⟩ := D_form H h1
    · rw [h, chi_s H xb xc] at h2; exact absurd h2 (by decide)
    · exact ⟨j + 1, by rw [h, sc H, add_sub_cancel_right]⟩
  have hin : 2 * n ∣ i - n := by
    rw [← href, ← hi, aa_aa H]; exact D.mul_mem (s_mem H n) H.b_mem
  have hin' : 2 * n ∣ n + i := (dvd_sub_right (dvd_refl (2 * n))).1 (by
    rwa [show 2 * n - (n + i) = -(i - n) by ring, dvd_neg])
  -- conjugation by `ab`
  have con : ∀ j, 2 * n ∣ j → Commute (a * b) ((c * b) ^ j) := by
    intro j hj
    have h1 := inv (-j) (dvd_neg.2 hj)
    rw [neg_neg] at h1
    have h2 : a * b * (c * b) ^ j = (a * (c * b) ^ (-j) * a) * (a * b) := by
      rw [mul_assoc, bs H]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
    exact h2.trans (by rw [h1])
  have hw : a * b * ((c * b) ^ n * b) = (c * b) ^ (n + i) * ((c * b) ^ n * b) * (a * b) := by
    have h1 : b * ((c * b) ^ n * b) = (c * b) ^ (-(2 * n)) * ((c * b) ^ n * b) * b := by
      rw [← mul_assoc, bs H, ← mul_assoc, ← zpow_add]; congr 3; ring
    calc a * b * ((c * b) ^ n * b) = (a * (c * b) ^ (-(2 * n)) * a) * (a * ((c * b) ^ n * b) * a) *
          (a * b) := by
          rw [mul_assoc, h1]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]
      _ = _ := by
          rw [inv _ (dvd_neg.2 dvd_rfl), hi, neg_neg]
          simp only [← mul_assoc, ← zpow_add]
          congr 4; ring
  -- `ω = 1`
  have h1 : (c * b) ^ (n + i) = 1 := by
    rcases hcomm with hcomm | h3
    · have e1 : (c * b) ^ n * b = (c * b) ^ (n - e) * ((c * b) ^ e * b) := by
        rw [← mul_assoc, ← zpow_add, sub_add_cancel]
      have h4 : Commute (a * b) ((c * b) ^ n * b) := by
        rw [e1]; exact (con _ ⟨-k, by rw [hk]; ring⟩).mul_right hcomm.symm
      have h5 := h4.eq
      rw [hw, mul_assoc] at h5
      exact mul_eq_right.1 h5
    · have cw := con _ hin'
      set ω := (c * b) ^ (n + i)
      set r := (c * b) ^ n * b
      have ab3 : a * b * (a * b * (a * b)) = 1 := by
        have : a * b * (a * b * (a * b)) = a * b * a * (b * a * b) := by simp only [mul_assoc]
        rw [this, ← H.braid]; simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, ← mul_assoc b b, H.b2]
      have h4 : a * b * (a * b * (a * b)) * r = ω * ω * ω * r * (a * b * (a * b * (a * b))) := by
        exact cube hw cw.eq
      rw [ab3, one_mul, mul_one] at h4
      have h5 : ω ^ 3 = 1 := by
        rw [pow_succ, pow_two]; exact mul_eq_right.1 h4.symm
      have h6 := orderOf_dvd_of_pow_eq_one h5
      rcases (Nat.dvd_prime Nat.prime_three).1 h6 with h7 | h7
      · exact orderOf_eq_one_iff.1 h7
      · refine absurd ?_ h3
        rw [← h7, show b * c = (c * b)⁻¹ by rw [mul_inv_rev, ib H, ic H], orderOf_inv]
        exact orderOf_dvd_of_mem_zpowers ⟨_, rfl⟩
  rw [hi, bs H, ← mul_left_inj b⁻¹, mul_inv_cancel_right, mul_inv_cancel_right, zpow_neg]
  rw [zpow_add] at h1
  exact (inv_eq_of_mul_eq_one_right h1).symm

omit xb xc in
/-- The number of neighbours is `2n`. -/
lemma Ref.degree {n : ℤ} (R : Ref a b c D n) : (nbrs a D).ncard = 2 * n.toNat := by
  have hn := R.pos
  have h1 : nbrs a D = (fun j : ℤ => (((c * b) ^ j * a : G) : G ⧸ D)) '' (Finset.Ico 0 (2 * n) : Finset ℤ) := by
    have key : ∀ j : ℤ, ∃ i ∈ (Finset.Ico 0 (2 * n) : Finset ℤ),
        (((c * b) ^ i * a : G) : G ⧸ D) = ((c * b) ^ j * a : G) := by
      intro j
      refine ⟨j % (2 * n), Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
      rw [QuotientGroup.eq, mul_inv_rev, ia H, ← zpow_neg,
        show a * (c * b) ^ (-(j % (2 * n))) * ((c * b) ^ j * a) = a * (c * b) ^ (-(j % (2 * n)) + j) * a by
          rw [zpow_add]; simp only [mul_assoc], R.rot]
      have := Int.emod_add_mul_ediv j (2 * n)
      exact ⟨j / (2 * n), by linarith⟩
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, rfl | rfl⟩ := D_form H hx
      · obtain ⟨i, h1, h2⟩ := key j
        exact ⟨i, h1, h2⟩
      · obtain ⟨i, h1, h2⟩ := key (j + 1 - n)
        refine ⟨i, h1, h2.trans ?_⟩
        rw [show (c * b) ^ j * c = (c * b) ^ (j + 1) * b by rw [sc H, add_sub_cancel_right],
          QuotientGroup.eq, mul_inv_rev, ia H, ← zpow_neg,
          show a * (c * b) ^ (-(j + 1 - n)) * ((c * b) ^ (j + 1) * b * a) =
            a * ((c * b) ^ (-(j + 1 - n) + (j + 1)) * b) * a by
          rw [zpow_add _ (-(j + 1 - n))]; simp only [mul_assoc], R.ref]
        exact ⟨0, by ring⟩
    · rintro ⟨j, -, rfl⟩
      exact ⟨_, s_mem H j, rfl⟩
  rw [h1, Set.InjOn.ncard_image, Set.ncard_coe_finset, Int.card_Ico]
  · omega
  · intro i hi j hj h
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
    have h2 := QuotientGroup.eq.1 h
    rw [mul_inv_rev, ia H, ← zpow_neg,
        show a * (c * b) ^ (-i) * ((c * b) ^ j * a) = a * (c * b) ^ (-i + j) * a by
          rw [zpow_add]; simp only [mul_assoc], R.rot] at h2
    obtain ⟨k, hk⟩ := h2
    have h3 : k = 0 := by
      have h4 : k < 1 := by
        by_contra h; push Not at h; nlinarith
      have h5 : -1 < k := by
        by_contra h; push Not at h; nlinarith
      omega
    rw [h3] at hk; omega

end

/-- **A reflection `r` in `D ∩ aDa` with `(rb)² ∈ D ∩ aDa`.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`. Points are the cosets of `D = ⟨b, c⟩`, and `d` is the number of
neighbours of a point, that is of cosets `xaD` with `x ∈ D`. Let `r ∈ D ∩ aDa` be no power of `bc`,
let `(rb)² ∈ aDa`, let `r` commute with `ab` or `3` not divide `|bc|`, let `d ≥ 84000`, and let there
be at least `1.02 d` points. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_central_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c r : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : r ∈ Subgroup.closure {b, c}) (hra : a * r * a ∈ Subgroup.closure {b, c})
    (hrot : r ∉ Subgroup.zpowers (b * c)) (hK : a * (r * b) ^ 2 * a ∈ Subgroup.closure {b, c})
    (hcomm : Commute r (a * b) ∨ ¬ 3 ∣ orderOf (b * c))
    (hd : 84000 ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard)
    (hv' : 102 *
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard ≤
        100 * Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  change 84000 ≤ (nbrs a (Subgroup.closure {b, c})).ncard at hd
  change 102 * (nbrs a (Subgroup.closure {b, c})).ncard ≤ _ at hv'
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, notMem_of_degree (by omega)⟩
  generalize Subgroup.closure {b, c} = D at *
  obtain ⟨n, R⟩ := exists_ref H xa xb xc hr hra hrot hK hcomm
  have hn := R.degree H
  obtain ⟨S, hS, hcard⟩ := exists_tree H I R xb xc hn (by omega) hv hv'
  refine CoreLoop.one_cycle_of_tree H.toHex I (ex_valid H) (v := cy a b c D)
    (fun C => C.ind fun g => ⟨g, rfl⟩) (fun _ _ => cy_eq) (S := S.image TT.fl) ?_ ?_ ?_
  · -- untouched hexagons
    intro g hg y hy
    obtain ⟨e, -, rfl⟩ := mem_image.1 hg
    have h1 : ((1 : G) : G ⧸ D) ∉ tri a b D y := by rw [CoreLoop.tri_hexagon H hy]; exact e.out
    rw [ex, ite_eq_right fun h => h1 ((one_mem_tri H).2 (Or.inl h)), ite_eq_right h1]
  · -- the tree joins all cycles
    intro Q hQ
    have h1 : classes (joinS (tcy (a := a) (b := b) (c := c) (D := D)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (tcy (a := a) (b := b) (c := c) (D := D)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨e, he, hx, hy⟩
      obtain ⟨q1, q2⟩ := hQ e.fl (mem_image_of_mem _ he)
      have key : ∀ x ∈ tcy (c := c) e, Q (cy a b c D e.fl) x := by
        intro x hx
        simp only [tcy, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [Q.refl _, q1, q2]
      exact Q.trans (Q.symm (key x hx)) (key y hy)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · have : (S.image TT.fl).card ≤ S.card := card_image_le
    omega

end EvenOverlap

#print axioms EvenOverlap.hamilton_cycle_of_central_reflection
