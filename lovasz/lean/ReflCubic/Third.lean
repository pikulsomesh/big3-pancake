import ThreeRefl.Degree
import ReflCubic.Inst4
import ReflLift.Final

/-! One reflection in `⟨aba, c⟩ ∩ a⟨aba, c⟩a`, and a regular triangulation: the tree of `ReflCubic` used for the
letters `a`, `aba`, `c`. -/

namespace ReflCubic

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open Reflection (Fl exists_fl Cyl)
open ReflMap (bagC)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- **From a tree of hexagons to a Hamilton cycle** for the letters `a`, `aba`, `c`. -/
theorem third_of_tree [Fintype G] {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} (H : Pts a b c D)
    (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
    (R : Reflection.Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k) (I' : Invs a (a * b * a) c)
    (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a)) [Fintype (Cyl a b c g i neg)]
    {S : Finset (ReflMap.TU (ManyNeighbours.trh a b D) (bagC a b c D g i neg))}
    (hS : IsForest (ReflMap.ta (ManyNeighbours.trh a b D) (bagC a b c D g i neg)) S)
    (hc : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg)) (v : G) :
    ∃ p : (SimpleGraph.mulCayley ({a, a * b * a, c} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨st, h3, h4, h5⟩ := ThreeRefl.state_of_tree H I xa xb xc E R hn I' h' hS hc
  exact (ThreeRefl.pat H xb xc E R hn I' h').ham h3 h5 h4 _ (fun x => Straight.adj3 I' x c (by simp))
    (fun x => Straight.adj3 I' x a (by simp)) (fun x => Straight.adj3 I' x (a * b * a) (by simp)) v

/-- **The smaller turn.** -/
theorem third_of_fl [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : Fl a b c D χ r n) (I' : Invs a (a * b * a) c) (h2n : 2 * n < orderOf (c * b))
    (hL : ColCommon a D 2 ∨ ColCommon a D 4 ∧ Odd (orderOf (c * b)) ∧ 15 ≤ orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) (v : G) :
    ∃ p : (SimpleGraph.mulCayley ({a, a * b * a, c} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have h' : a * (a * b * a) * a = a * b * a * a * (a * b * a) := by
    have e1 : a * (a * b * a) * a = b := by
      rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], H.a2, one_mul, mul_one]
    have e2 := H.aba 1
    rw [one_mul, one_mul] at e2
    rw [e1, H.aa, e2, ← mul_assoc, ← mul_assoc, H.bb, H.a2, one_mul]
  have hD : Nat.card D = 2 * orderOf (c * b) := by
    rw [H.D_eq, card_dihedral I, ← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  obtain ⟨g, i, neg, R, hi⟩ := ReflMap.exists_ring' H xa xb xc E
  have w := R.wide 0
  have hi0 : i 0 + 1 = n := by omega
  have hneg : ∀ k, ¬ neg k := by
    intro k hk
    have w := R.wide k
    have t := R.turn k
    have h1 := (Reflection.next_n H R hk).trans (Reflection.prev_n H R hk).1.symm
    have := E.flip H xb xc (by omega) (by omega) h1
    omega
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  rcases hL with hL | ⟨hL, ho, h15⟩
  · obtain ⟨S, hS, hc⟩ := exists_forest (toBag H I xa xb xc E R hL hD hn) hodd
    exact third_of_tree H I xa xb xc E R hneg I' h' hS hc v
  · have h3κ : 3 * (i 0 + 1) ≠ orderOf (c * b) := fun h3 => by
      rw [hi0] at h3
      rw [← h3] at hn
      have h7 : n = 1 := (Nat.Coprime.coprime_mul_left_right hn).eq_one_of_dvd dvd_rfl
      omega
    obtain ⟨S, hS, hc⟩ := Four.exists_forest (toBag4 H I xa xb xc E R hL hD hn ho h15 h3κ) (by convert hodd)
    exact third_of_tree H I xa xb xc E R hneg I' h' hS (by convert hc) v

end

/-- **One reflection in the overlap of the third side.** Let `D = ⟨aba, c⟩` and `D ∩ aDa = {1, r}` for a reflection
`r = (c·aba)ᵏ·aba` of `D` with `(r·aba)² ≠ 1`, let `k` be prime to `|abac|`, and let `|abac|` be odd with at most
two prime divisors, or two cosets of `D` on a common hexagon have at most two common neighbours. Then the Cayley graph has a Hamilton cycle. `|abac|` may be even or odd, and
there is no condition on `|ac|`, `|bc|` or on the overlaps of `⟨a, c⟩` and `⟨b, c⟩`. -/
theorem hamilton_cycle_of_third {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (hrt : (r * (a * b * a)) ^ 2 ≠ 1)
    (hL : (Odd (orderOf (a * b * a * c)) ∧ (orderOf (a * b * a * c)).primeFactors.card ≤ 2) ∨
      ColCommon a (Subgroup.closure {a * b * a, c}) 2)
    {k : ℤ} (hk : r = (c * (a * b * a)) ^ k * (a * b * a)) (hco : IsCoprime k (orderOf (a * b * a * c) : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have xt : χ (a * b * a) = -1 := by rw [map_mul, map_mul, xa, xb]; decide
  have hat : a * (a * b * a) = a * b * a * b := by
    calc a * (a * b * a) = a * a * b * a := by simp only [mul_assoc]
      _ = b * a * b * b := by rw [I.a2, one_mul, mul_assoc (b * a), I.b2, mul_one]
      _ = a * b * a * b := by rw [← braid]
  have hta : a * b * a * a = b * (a * b * a) := by
    calc a * b * a * a = a * b := by rw [mul_assoc (a * b), I.a2, mul_one]
      _ = b * b * (a * b) := by rw [I.b2, one_mul]
      _ = b * (b * a * b) := by simp only [mul_assoc]
      _ = b * (a * b * a) := by rw [← braid]
  have t2 : a * b * a * (a * b * a) = 1 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  have ata : a * (a * b * a) * a = b := by
    rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
  have btb : b * (a * b * a) * b = a := by
    rw [braid, show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], I.b2, one_mul,
      mul_one]
  have hodd := ThreeRefl.hamilton_cycle_of_odd_index a b c ha hb hc hab hac hbc hgen h3
  obtain ⟨t, ht⟩ : ∃ t, t = a * b * a := ⟨_, rfl⟩
  rw [← ht] at xt hat hta t2 ata btb hr hrot har hfree hrt hL hco hk hodd
  clear ht braid
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have tc1 : t * c ≠ 1 := fun h => by
    obtain ⟨z, h1 | h1⟩ := (HardCase.mem_dihedral t2 I.c2).1 hr <;> rw [h, one_zpow] at h1
    · exact hrt (by rw [h1, one_mul, pow_two, t2])
    · have hct : c = t := by rw [← one_mul c, ← t2, mul_assoc, h, mul_one]
      exact hrt (by rw [h1, one_mul, hct, t2, one_pow])
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  have hne : a ≠ t := fun h => by rw [← h, I.a2, one_mul] at ata; exact hab ata
  have hne' : b ≠ t := fun h => by rw [← h, I.b2, one_mul] at btb; exact hab btb.symm
  have It : Invs a t c := ⟨I.a2, t2, I.c2, I.a1, t1, I.c1, hne, I.ac, tc⟩
  have Jt : Invs b t c := ⟨I.b2, t2, I.c2, I.b1, t1, I.c1, hne', I.bc, tc⟩
  have It' : Invs a (a * t * a) c := by rw [ata]; exact I
  have Jt' : Invs b (b * t * b) c := by
    rw [btb]; exact ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  have haD : a ∉ Subgroup.closure {t, c} := fun h => tc1 (hfree _ (Subgroup.mem_zpowers _)
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ h (Subgroup.mul_mem _ tD cD)) h))
  have hbD : b ∉ Subgroup.closure {t, c} := fun h => haD (by
    rw [← btb]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h tD) h)
  have g1 : Subgroup.closure {a, t, c} = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    have ma : a ∈ Subgroup.closure {a, t, c} := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · exact ma
    · rw [← ata]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ma (Subgroup.subset_closure (by simp))) ma
    · exact Subgroup.subset_closure (by simp)
  have g2 : Subgroup.closure {b, t, c} = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    have mb : b ∈ Subgroup.closure {b, t, c} := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · rw [← btb]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ mb (Subgroup.subset_closure (by simp))) mb
    · exact mb
    · exact Subgroup.subset_closure (by simp)
  have H : Pts a t c (Subgroup.closure {t, c}) :=
    ⟨⟨I.a2, t2, by rw [ata, hta, mul_assoc, t2, mul_one], tD⟩, I.c2, rfl, g1, haD⟩
  have H' : Pts b t c (Subgroup.closure {t, c}) :=
    ⟨⟨I.b2, t2, by rw [btb, ← hat, mul_assoc, t2, mul_one], tD⟩, I.c2, rfl, g2, hbD⟩
  have ho' : orderOf (t * c) = orderOf (c * t) := by
    rw [← orderOf_inv (t * c), mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2]
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {t, c}))
  swap
  · exact hodd (Nat.not_even_iff_odd.1 hv)
  obtain ⟨n, E⟩ := exists_fl H It xa xt xc hr hrot har hfree hrt
  rw [ho'] at hL hco
  have hL2 : ColCommon a (Subgroup.closure {t, c}) 2 ∨
      ColCommon a (Subgroup.closure {t, c}) 4 ∧ Odd (orderOf (c * t)) ∧ 15 ≤ orderOf (c * t) := by
    rcases hL with ⟨ho, hw⟩ | hL
    · have h0 := ReflLift.col_odd H xa xt xc E ho
      by_cases hw1 : (orderOf (c * t)).primeFactors.card ≤ 1
      · exact Or.inl (ReflLift.col_mono h0 ((Nat.pow_le_pow_right two_pos hw1).trans (by norm_num)))
      · refine Or.inr ⟨ReflLift.col_mono h0 ((Nat.pow_le_pow_right two_pos hw).trans (by norm_num)), ho, ?_⟩
        by_contra h
        have h6 : ∀ m < 15, Odd m → m.primeFactors.card ≤ 1 := by decide +kernel
        exact hw1 (h6 _ (by omega) ho)
    · exact Or.inl hL
  have hnb : ∀ p q : G ⧸ Subgroup.closure {t, c}, Nb b (Subgroup.closure {t, c}) p q ↔
      Nb a (Subgroup.closure {t, c}) p q := by
    have key : ∀ x y : G, x * t = t * y → ∀ p q : G ⧸ Subgroup.closure {t, c},
        Nb y (Subgroup.closure {t, c}) p q → Nb x (Subgroup.closure {t, c}) p q := by
      rintro x y h p q ⟨u, rfl, rfl⟩
      refine ⟨u * t, QuotientGroup.mk_mul_of_mem u tD, ?_⟩
      have e : u * t * x = u * y * t := by
        have h1 : t * x = y * t := by
          calc t * x = t * (x * t) * t := by simp only [mul_assoc]; rw [t2, mul_one]
            _ = y * t := by rw [h, ← mul_assoc, t2, one_mul]
        rw [mul_assoc, h1, mul_assoc]
      rw [e]; exact QuotientGroup.mk_mul_of_mem _ tD
    exact fun p q => ⟨key a b hat p q, key b a (by rw [hta]) p q⟩
  have hL2' : ColCommon b (Subgroup.closure {t, c}) 2 ∨
      ColCommon b (Subgroup.closure {t, c}) 4 ∧ Odd (orderOf (c * t)) ∧ 15 ≤ orderOf (c * t) := by
    have h0 : ∀ L, ColCommon a (Subgroup.closure {t, c}) L → ColCommon b (Subgroup.closure {t, c}) L :=
      fun L h p q h' => by simp only [hnb] at h' ⊢; exact h p q h'
    exact hL2.imp (h0 2) (And.imp_left (h0 4))
  have hnk : Nat.Coprime n (orderOf (c * t)) := by
    have h1 : (c * t) ^ (n : ℤ) = (c * t) ^ k := by
      rw [zpow_natCast]; exact mul_right_cancel (E.eq.symm.trans hk)
    have h2 : (orderOf (c * t) : ℤ) ∣ n - k := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, h1, mul_inv_cancel]
    obtain ⟨j, hj⟩ := h2
    rw [← Nat.isCoprime_iff_coprime, show (n : ℤ) = k + orderOf (c * t) * j by omega]
    exact hco.add_mul_left_left j
  rcases Nat.lt_or_ge (2 * n) (orderOf (c * t)) with h | h
  · obtain ⟨p, hp⟩ := by
      have := third_of_fl H It xa xt xc E It' h hL2 hnk hv 1
      rw [ata] at this; exact this
    exact ⟨1, p, by convert hp⟩
  · have E' := ThreeRefl.fl_swap t2 I.c2 tD xt hat hta E
    have := E.n2
    have h5 := E.nm
    obtain ⟨p, hp⟩ := by
      have := third_of_fl H' Jt xb xt xc E' Jt' (by omega) hL2' (by
        have h6 : orderOf (c * t) - n + n = orderOf (c * t) := by omega
        have h7 : Nat.Coprime n (orderOf (c * t) - n + n) := by rwa [h6]
        rw [Nat.coprime_add_self_right] at h7
        have h8 : Nat.Coprime (orderOf (c * t) - n) (orderOf (c * t) - n + n) := by
          rw [Nat.coprime_self_add_right]; exact h7.symm
        rwa [h6] at h8) hv 1
      rw [btb, Set.insert_comm] at this; exact this
    exact ⟨1, p, by convert hp⟩

/-- **A prime order of `abac`.** `D = ⟨aba, c⟩`, `D ∩ aDa = {1, r}` with a reflection `r`, and `|abac|` is an odd prime.
Then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_third_prime {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    (hp : (orderOf (a * b * a * c)).Prime) (ho : Odd (orderOf (a * b * a * c))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have t2 : a * b * a * (a * b * a) = 1 := by
    calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  have ata : a * (a * b * a) * a = b := by
    rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
  have btb : b * (a * b * a) * b = a := by
    rw [braid, show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], I.b2, one_mul, mul_one]
  have main := hamilton_cycle_of_third ha hb hc hab hac hbc hgen h3 hr hrot har hfree
  obtain ⟨t, ht⟩ : ∃ t, t = a * b * a := ⟨_, rfl⟩
  rw [← ht] at t2 ata btb hr hrot har hfree hp ho main
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have hinv : (t * c)⁻¹ = c * t := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, r = (c * t) ^ k * t := by
    obtain ⟨z, h1 | h1⟩ := (HardCase.mem_dihedral t2 I.c2).1 hr
    · exact absurd (h1 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z) hrot
    · refine ⟨-z + 1, ?_⟩
      rw [zpow_add_one, mul_assoc, mul_assoc c t t, t2, mul_one, zpow_neg, ← inv_zpow, ← hinv, inv_inv, h1]
  -- `r ≠ t`
  have hrne : r ≠ t := fun h => by
    rw [h, ata] at har
    have haD : a ∈ Subgroup.closure {t, c} := by
      rw [← btb]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ har tD) har
    have h5 := hfree _ (Subgroup.mem_zpowers _) (Subgroup.mul_mem _ (Subgroup.mul_mem _ haD (Subgroup.mul_mem _ tD cD)) haD)
    exact hp.one_lt.ne' (by rw [h5, orderOf_one])
  have hdv : ¬ (orderOf (t * c) : ℤ) ∣ k := fun h => hrne (by
    rw [← orderOf_inv, hinv, orderOf_dvd_iff_zpow_eq_one] at h
    rw [hk, h, one_mul])
  have hpi := Nat.prime_iff_prime_int.1 hp
  refine main (fun h => ?_) (Or.inl ⟨ho, by rw [hp.primeFactors]; simp⟩) hk (hpi.coprime_iff_not_dvd.2 hdv).symm
  rw [hk, mul_assoc, t2, mul_one, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, ← hinv, orderOf_inv] at h
  rcases hpi.dvd_or_dvd h with h | h
  · exact hdv h
  · have h6 : orderOf (t * c) ∣ 2 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h6
    rw [this] at ho; exact absurd ho (by decide)

end ReflCubic
