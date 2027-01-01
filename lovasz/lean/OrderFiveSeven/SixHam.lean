import OrderFiveSeven.SixForest
import NormalLift.Loops
import ShortRel.Final

/-! **Theorem S** of `lovasz/order77/EXCEPTIONS.md`: |ac| = |bc| = 7, and the powers of `(abacac)²` are a normal subgroup. Then
the graph has a Hamilton cycle. -/

namespace OrderFiveSeven

universe u v

open HardCase OrderSix PathTheorem Finset
open OrderFive (HC)

/-- the letters of the loop with six points -/
def sixX {G : Type u} (b c : G) (i : ℕ) : G := if i % 3 = 0 then b else c

lemma sixX_map {G : Type u} {H : Type v} (φ : G → H) (b c : G) : φ ∘ sixX b c = sixX (φ b) (φ c) := by
  funext i; simp only [Function.comp, sixX]; split_ifs <;> rfl

lemma walk_six {G : Type u} [Group G] (a b c : G) : ∀ i < 6, walk a (sixX b c) i = ev a b c (sixPt i) := by
  intro i hi
  interval_cases i <;> simp [HardCase.walk, sixX, sixPt, sixWs, ev_cons, mul_assoc]

lemma walk_six6 {G : Type u} [Group G] (a b c : G) : walk a (sixX b c) 6 = ev a b c sixW := by
  simp [HardCase.walk, sixX, sixW, ev_cons, mul_assoc]

lemma ev_map {G : Type u} {H : Type v} [Group G] [Group H] (φ : G →* H) (a b c : G) (w : List ℕ) :
    φ (ev a b c w) = ev (φ a) (φ b) (φ c) w := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [ev_cons, ev_cons, map_mul, ih]
    congr 1
    unfold let3; split_ifs <;> simp

/-- `six_forest` for the loop -/
theorem six_walk {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} (I : TheoremD.Invs a b c) (X : Odd3 χ a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7)
    (hw : ev a b c sixW = 1) {D : Subgroup G} (hD : D = Subgroup.closure {b, c}) (hv : Even (Nat.card (G ⧸ D))) :
    ShortWalk a b c D 6 (sixX b c) ∧ ∃ T : Finset G, JoinsAll a b (walkPoints a D 6 (sixX b c) : Set (G ⧸ D)) T ∧
      2 * T.card + (walkPoints a D 6 (sixX b c)).card = Nat.card (G ⧸ D) := by
  classical
  subst hD
  obtain ⟨h6, T, hT, hT'⟩ := six_forest I X hgen h3 hl hm hw hv
  have e : walkPoints a (Subgroup.closure {b, c}) 6 (sixX b c) = sixPts a b c := by
    ext p
    rw [mem_walkPoints, mem_sixPts]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [h, walk_six a b c i hi]⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [← h, walk_six a b c i hi]⟩⟩
  refine ⟨⟨fun i => ?_, by rw [walk_six6, hw], ?_⟩, T, by rw [e]; exact hT, by rw [e, h6]; exact hT'⟩
  · unfold sixX; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  · intro i hi j hj h
    rw [walk_six a b c i hi, walk_six a b c j hj] at h
    have h1 : Set.InjOn (fun i => ((ev a b c (sixPt i) : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (range 6 : Finset ℕ) := by
      rw [← card_image_iff, card_range]
      exact (by unfold sixPts at h6; convert h6)
    exact h1 (mem_coe.2 (mem_range.2 hi)) (mem_coe.2 (mem_range.2 hj)) h

theorem dih42 : ∃ cs, runL 7 7 [] [[[2, 0, 1, 2, 0, 1]], [[2, 0, 1, 2, 1, 0]]] cs = true := ⟨[
⟨⟨3, 5, 6, 15, .leaf 0xc7c3a3876bd8460201ba94724c2904, .leaf 0x96c201840acbc03009170006001ab100c22684641006300de1814e95a90624407300ad0880e10c060000800007⟩, 7, 0x6ba066ba0, 1⟩,
⟨⟨2, 4, 2, 4, .leaf 0xa82644, .leaf 0x1320423060008⟩, 5, 0x13620, 3⟩], by decide +kernel⟩

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

/-- The number of points of the quotient by the powers of a square stays even. -/
lemma even_quot_sq {D : Subgroup G} {s w : G} (hs : w = s ^ 2) (hN : (Subgroup.zpowers w).Normal) (hND : ∀ n ∈ Subgroup.zpowers w, n ∈ D → n = 1)
    (hv : Even (Nat.card (G ⧸ D))) : Even (Nat.card ((G ⧸ Subgroup.zpowers w) ⧸ D.map (QuotientGroup.mk' (Subgroup.zpowers w)))) := by
  classical
  have dg : ∀ (N : Subgroup G) [N.Normal], N ≤ Subgroup.zpowers w →
      Nat.card (G ⧸ D) = Nat.card ((G ⧸ N) ⧸ D.map (QuotientGroup.mk' N)) * Nat.card N := by
    intro N _ hle
    have hk : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
    have h0 : D.subgroupOf (QuotientGroup.mk' N).ker = ⊥ := by
      rw [eq_bot_iff]
      intro n hn
      exact Subgroup.mem_bot.2 (Subtype.ext (hND n.1 (hle (hk.le n.2)) (Subgroup.mem_subgroupOf.1 hn)))
    have h := Subgroup.index_bot (G := (QuotientGroup.mk' N).ker)
    rw [← h0] at h
    have h1 : ShortRel.deg (QuotientGroup.mk' N) D = Nat.card N := by
      refine Eq.trans h ?_
      rw [hk]
    rw [ShortRel.card_points (QuotientGroup.mk'_surjective N), h1]
  have h1 := dg (Subgroup.zpowers w) le_rfl
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have ho : Even (orderOf w) := by
    rw [h1, Nat.card_zpowers] at hv
    exact (Nat.even_mul.1 hv).resolve_left (Nat.not_even_iff_odd.2 hodd)
  have hn : (Subgroup.zpowers (w ^ 2)).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem w (Subgroup.mem_zpowers w) g)
    refine Subgroup.mem_zpowers_iff.2 ⟨j * k, ?_⟩
    rw [← conj_zpow, ← conj_pow, ← hj, zpow_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hle : Subgroup.zpowers (w ^ 2) ≤ Subgroup.zpowers w := Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers w) 2)
  have h2 := dg (Subgroup.zpowers (w ^ 2)) hle
  have h3 : 2 * Nat.card (Subgroup.zpowers (w ^ 2)) = Nat.card (Subgroup.zpowers w) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, Nat.gcd_eq_right (even_iff_two_dvd.1 ho)]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.1 ho)
  let φ := QuotientGroup.mk' (Subgroup.zpowers (w ^ 2))
  have hk : φ.ker = Subgroup.zpowers (w ^ 2) := QuotientGroup.ker_mk' _
  have hw2 : w ∉ Subgroup.zpowers (w ^ 2) := by
    intro h
    have h4 := Subgroup.card_le_of_le (Subgroup.zpowers_le.2 h)
    have h5 : 0 < Nat.card (Subgroup.zpowers (w ^ 2)) := Nat.card_pos
    omega
  have hzz : φ w * φ w = 1 := by
    rw [← map_mul, ← pow_two]
    have : w ^ 2 ∈ φ.ker := by rw [hk]; exact Subgroup.mem_zpowers _
    exact this
  have h4 : 4 ∣ Nat.card ((G ⧸ Subgroup.zpowers (w ^ 2)) ⧸ D.map φ) := by
    refine ShortRel.four_dvd (y := φ s) ((congrArg φ hs).trans (map_pow φ s 2)) hzz (fun g => ?_) ?_
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem w (Subgroup.mem_zpowers w) g)
      -- the conjugate is an odd power
      have h5 : φ (g * w * g⁻¹) = φ w := by
        rcases Int.even_or_odd' j with ⟨k, rfl | rfl⟩
        · exfalso
          have h6 : g * w * g⁻¹ ∈ Subgroup.zpowers (w ^ 2) := by
            rw [← hj, zpow_mul]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers_iff.2 ⟨1, by rw [zpow_one]; exact (zpow_ofNat w 2).symm⟩) k
          have h7 := hn.conj_mem _ h6 g⁻¹
          rw [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at h7
          exact hw2 h7
        · have h8 : φ w ^ (2 : ℤ) = 1 := by
            have := hzz; rw [← pow_two] at this; exact_mod_cast this
          rw [← hj, map_zpow, zpow_add, zpow_mul, h8, one_zpow, one_mul, zpow_one]
      rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h5
      exact h5.symm
    · rintro ⟨d, hd, h⟩
      have h5 : d⁻¹ * w ∈ Subgroup.zpowers (w ^ 2) := by
        rw [← hk, MonoidHom.mem_ker, map_mul, map_inv]; exact inv_mul_eq_one.2 h
      have h6 : d ∈ Subgroup.zpowers w := by
        have := mul_mem (Subgroup.mem_zpowers w) (inv_mem (hle h5))
        rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
      rw [hND d h6 hd, inv_one, one_mul] at h5
      exact hw2 h5
  have h5 : Nat.card ((G ⧸ Subgroup.zpowers (w ^ 2)) ⧸ D.map φ) * Nat.card (Subgroup.zpowers (w ^ 2)) =
      Nat.card ((G ⧸ Subgroup.zpowers w) ⧸ D.map (QuotientGroup.mk' (Subgroup.zpowers w))) * Nat.card (Subgroup.zpowers w) := h2.symm.trans h1
  rw [← h3, ← mul_assoc] at h5
  have h6 := Nat.eq_of_mul_eq_mul_right Nat.card_pos h5
  obtain ⟨i, hi⟩ := h4
  obtain ⟨j, hj⟩ := hodd
  omega

/-- **Theorem S.** -/
theorem six_hamilton (O : OkS a b c 7 7) (O' : OkS b a c 7 7) (L : Loop a b c χ)
    (hN : (Subgroup.zpowers (ev a b c sixW)).Normal) : HC a b c := by
  classical
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  have ia := inv_eq_of_mul_eq_one_left I.a2
  have ib := inv_eq_of_mul_eq_one_left I.b2
  have ic := inv_eq_of_mul_eq_one_left I.c2
  set w := ev a b c sixW with hw
  set N := Subgroup.zpowers w with hNd
  let φ : G →* G ⧸ N := QuotientGroup.mk' N
  have hk : φ.ker = N := QuotientGroup.ker_mk' N
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective N
  have xw : χ w = 1 := by
    rw [hw, ev_map, L.xa, L.xb, L.xc]; decide
  have xN : ∀ n ∈ N, χ n = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [map_zpow, xw, one_zpow]
  -- conjugates of elements of `N` are powers
  have con : ∀ n ∈ N, ∀ g : G, ∃ j : ℤ, g * n * g⁻¹ = n ^ j := by
    intro n hn g
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem w (Subgroup.mem_zpowers w) g)
    exact ⟨j, by rw [← conj_zpow, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]⟩
  have hND : ∀ n ∈ N, n ∈ Subgroup.closure {b, c} → n = 1 := by
    intro n hn hd
    obtain ⟨j, hj⟩ := con n hn a
    rw [ia] at hj
    exact O.free n hd (by rw [hj]; exact Subgroup.zpow_mem _ hd j)
  have hND' : ∀ n ∈ N, n ∈ Subgroup.closure {a, c} → n = 1 := by
    intro n hn hd
    obtain ⟨j, hj⟩ := con n hn b
    rw [ib] at hj
    exact O'.free n hd (by rw [hj]; exact Subgroup.zpow_mem _ hd j)
  have mem : ∀ {x : G}, φ x = 1 ↔ x ∈ N := fun {x} => ⟨fun h => hk.le (MonoidHom.mem_ker.2 h), fun h => MonoidHom.mem_ker.1 (hk.ge h)⟩
  have ord : ∀ {x : G}, orderOf x = 7 → x ∉ N → orderOf (φ x) = 7 := by
    intro x hx hn
    refine orderOf_eq_prime (p := 7) (hp := ⟨by norm_num⟩) ?_ fun h => hn (mem.1 h)
    rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  have nac : a * c ∉ N := fun h => by
    have := hND' _ h (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    have h2 := O.hl; rw [this, orderOf_one] at h2; norm_num at h2
  have nbc : b * c ∉ N := fun h => by
    have := hND _ h (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    have h2 := O.hm; rw [this, orderOf_one] at h2; norm_num at h2
  have nab : a * b ∉ N := fun h => by
    obtain ⟨j, hj⟩ := con _ h c
    rw [ic] at hj
    have h3 : (a * b) ^ (3 : ℤ) = 1 := by exact_mod_cast O.h3
    have h4 : (a * b) ^ j = (a * b) ^ (j % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv j 3, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    rw [h4] at hj
    have h5 := Int.emod_nonneg j (by norm_num : (3 : ℤ) ≠ 0)
    have h6 := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 3)
    generalize j % 3 = i at *
    interval_cases i
    · rw [zpow_zero] at hj
      have : a * b = 1 := by
        have h7 : a * b = c * (c * (a * b) * c) * c := by
          rw [show c * (c * (a * b) * c) * c = (c * c) * (a * b) * (c * c) by group, I.c2]; simp
        rw [h7, hj, mul_one, I.c2]
      exact I.ab ((eq_inv_of_mul_eq_one_left this).trans ib)
    · rw [zpow_one] at hj
      refine runL_spec O.toOk dih42 (by simp) (w := [[2, 0, 1, 2, 1, 0]]) (by simp) ?_
      intro v hv; rw [List.mem_singleton.1 hv]
      have : c * (a * b) * c * (b * a) = 1 := by
        rw [hj, show a * b * (b * a) = a * (b * b) * a by group, I.b2, mul_one, I.a2]
      simpa [ev_cons, mul_assoc] using this
    · have h7 : (a * b) ^ (2 : ℤ) = (a * b)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_; rw [← zpow_add_one]; exact h3
      rw [h7] at hj
      refine runL_spec O.toOk dih42 (by simp) (w := [[2, 0, 1, 2, 0, 1]]) (by simp) ?_
      intro v hv; rw [List.mem_singleton.1 hv]
      have : c * (a * b) * c * (a * b) = 1 := by rw [hj, inv_mul_cancel]
      simpa [ev_cons, mul_assoc] using this
  have ne1 : ∀ {x : G}, χ x = -1 → φ x ≠ 1 := fun h h' => by
    have := xN _ (mem.1 h'); rw [h] at this; exact absurd this (by decide)
  have ne : ∀ {x y : G}, y * y = 1 → x * y ∉ N → φ x ≠ φ y := fun h h1 h2 => h1 (mem.1 (by rw [map_mul, h2, ← map_mul, h, map_one]))
  have IQ : TheoremD.Invs (φ a) (φ b) (φ c) :=
    ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one], by rw [← map_mul, I.c2, map_one],
      ne1 L.xa, ne1 L.xb, ne1 L.xc, ne I.b2 nab, ne I.c2 nac, ne I.c2 nbc⟩
  let χ' : G ⧸ N →* ℤˣ := QuotientGroup.lift N χ xN
  have XQ : Odd3 χ' (φ a) (φ b) (φ c) := ⟨L.xa, L.xb, L.xc⟩
  have hgenQ : Subgroup.closure {φ a, φ b, φ c} = ⊤ := by
    have h1 := congrArg (Subgroup.map φ) L.gen
    rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective φ hφ, Set.image_insert_eq, Set.image_pair] at h1
  have hwQ : ev (φ a) (φ b) (φ c) sixW = 1 := by rw [← ev_map]; exact mem.2 (Subgroup.mem_zpowers w)
  have hDQ : (Subgroup.closure {b, c}).map φ = Subgroup.closure {φ b, φ c} := by rw [MonoidHom.map_closure, Set.image_pair]
  have hv : Even (Nat.card ((G ⧸ N) ⧸ (Subgroup.closure {b, c}).map φ)) :=
    even_quot_sq (s := a * b * a * c * a * c) (by rw [hw, pow_two]; simp [sixW, ev_cons, mul_assoc]) hN hND L.even
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  obtain ⟨W, S, hS, hS'⟩ := six_walk IQ XQ hgenQ (by rw [← map_mul, ← map_pow, O.h3, map_one]) (by rw [← map_mul]; exact ord O.hl nac)
    (by rw [← map_mul]; exact ord O.hm nbc) hwQ hDQ hv
  rw [← sixX_map φ b c] at W hS hS'
  exact NormalLift.hamilton_of_loop_forest (two I.a2 I.a1) (two I.b2 I.b1) (two I.c2 I.c1) I.ab I.ac I.bc O.h3 φ hφ
    (fun n hn => hND n (hk.le hn)) 6 (sixX b c) (fun i => by unfold sixX; split_ifs; exacts [Or.inl rfl, Or.inr rfl]) W
    (by rw [hk, walk_six6]) (by norm_num) hS hS'

end OrderFiveSeven

#print axioms OrderFiveSeven.six_hamilton
