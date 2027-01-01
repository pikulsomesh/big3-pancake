import PancakeBounds.ThreeStuck

/-!
# All rules hold

The double group, the direct place, and `rules_hold : RulesHold`.
-/

namespace Pancake.Three
open Pancake.FT

section
variable {n H top : ℤ} {p : Equiv.Perm ℤ} {φ : ℤ → ZMod 3} {m : ℤ} {ψ : ℤ → ℤ}

theorem pair_blk {a δ : ℤ} {i₀ : ℕ} {Out : ℤ → Prop} (h : (δ = 1 ∧ rr ψ a = 1 ∧ rr ψ (a + 1) = 2 ∧ rr ψ (a - 1) ≠ 0) ∨ (δ = -1 ∧ rr ψ a = 2 ∧ rr ψ (a - 1) = 1 ∧ rr ψ (a + 1) ≠ 0)) :
    Blk p ψ Out ⟨i₀, 2, a, δ⟩ := by
  rcases h with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
  · have key : ∀ x, Bk.In ⟨i₀, 2, a, 1⟩ x ↔ x = a ∨ x = a + 1 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inl rfl, le_rfl, fun x hx h => ?_, fun x hx h => ?_, ⟨a, by rw [key]; simp, h1⟩, fun _ _ h => absurd h h3⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega
  · have key : ∀ x, Bk.In ⟨i₀, 2, a, -1⟩ x ↔ x = a ∨ x = a - 1 := fun x => by unfold Bk.In; norm_num; omega
    refine ⟨.inr rfl, le_rfl, fun x hx h => ?_, fun x hx h => ?_, ⟨a - 1, by rw [key]; simp, h2⟩, fun _ _ h => absurd (by simpa using h) h3⟩
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega
    · rw [key] at hx ⊢; rcases hx with rfl | rfl <;> omega

/-- **The double group** -/
theorem rule_dg (hH : 0 < H) {x t x' : ℤ} (hC : Clean n H p top 50 x) (hC' : Clean n H p top 50 x') (hcr : ¬ Cr p x) (hcr' : ¬ Cr p x')
    (h1 : (x : ZMod 3) = t) (h2 : (x' : ZMod 3) = t) (h3 : x < t) (h4 : t + 3 < x') (h5 : x / H = x' / H) (h6 : p x = t + 2) (h7 : p x' = t + 1) :
    Gd₂ n H p top x x' := by
  refine ⟨hC, hC', h5, t, h3, h4, h1, h2, fun φ => ?_⟩
  have z1 := (zm x t).1 h1; have z2 := (zm x' t).1 h2
  have b0 := Ball.zero (p := p) x; have b0' := Ball.zero (p := p) x'
  have hs : ∀ z, x - 9 ≤ z → z ≤ x' + 9 → z / H = x / H := fun z a b => by
    have c1 := hC.same hH (b0.mono (by omega)) (y := x - 9) (by omega) (by omega)
    have c2 := hC'.same hH (b0'.mono (by omega)) (y := x' + 9) (by omega) (by omega)
    have c3 := Int.ediv_le_ediv hH a; have c4 := Int.ediv_le_ediv hH b
    omega
  have hr : ∀ z, x - 9 ≤ z → z ≤ x' + 9 → rr (pic₂ H φ x t x') z = (z - if z ≤ x then x + 1 else if z ≤ t + 1 then x + 2 else if z ≤ x' then x + 1 else x + 2) % 3 :=
    fun z a b => by unfold rr pic₂; rw [ite_eq_left (hs z a b)]
  have hM : RM (pic₂ H φ x t x') x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr _ (by omega) (by omega)] <;> split_ifs <;> omega
  have hM' : RM (pic₂ H φ x t x') x' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hr _ (by omega) (by omega)] <;> split_ifs <;> omega
  have r0 : rr (pic₂ H φ x t x') t = 1 := by rw [hr _ (by omega) (by omega)]; split_ifs <;> omega
  have r1 : rr (pic₂ H φ x t x') (t + 1) = 2 := by rw [hr _ (by omega) (by omega)]; split_ifs <;> omega
  have r2 : rr (pic₂ H φ x t x') (t + 2) = 1 := by rw [hr _ (by omega) (by omega)]; split_ifs <;> omega
  have r3 : rr (pic₂ H φ x t x') (t + 3) = 2 := by rw [hr _ (by omega) (by omega)]; split_ifs <;> omega
  have b1 : Ball p 1 x (t + 2) := h6 ▸ b0.pup
  have b2 : Ball p 2 x (t + 3) := by have := b1.add1; rwa [show t + 2 + 1 = t + 3 by ring] at this
  have b1' : Ball p 1 x' (t + 1) := h7 ▸ b0'.pup
  have b2' : Ball p 2 x' t := by have := b1'.sub1; rwa [show t + 1 - 1 = t by ring] at this
  obtain ⟨dir, h⟩ := Ins.list (p := p) (ψ := pic₂ H φ x t x') (m := x) SC.s0_good (by decide) (by decide) (by decide) [⟨0, 3, x - 1, 1⟩, ⟨3, 2, t + 2, 1⟩] [x - 1, x, x + 1, t + 2, t + 3] rfl rfl
    fl![by lst, by lst] (List.pairwise_cons.2 ⟨fl![fun z a b => by unfold Bk.In at a b; norm_num at a b; omega], List.pairwise_singleton _ _⟩)
    fl![hM.blk3 (.inl rfl) hcr, pair_blk (.inl ⟨rfl, r2, by rw [show t + 2 + 1 = t + 3 by ring]; exact r3, by rw [show t + 2 - 1 = t + 1 by ring, r1]; decide⟩)]
    (by simp) (by simp) fl![h6] fl![b0.sub1.mono (by omega), b0.mono (by omega), b0.add1.mono (by omega), b1.mono (by omega), b2.mono (by omega)] [] fl![] (by decide)
  obtain ⟨dir', h'⟩ := Ins.list (p := p) (ψ := pic₂ H φ x t x') (m := x') SC.s0_good (by decide) (by decide) (by decide) [⟨0, 3, x' - 1, 1⟩, ⟨3, 2, t + 1, -1⟩] [x' - 1, x', x' + 1, t + 1, t] rfl rfl
    fl![by lst, by lst] (List.pairwise_cons.2 ⟨fl![fun z a b => by unfold Bk.In at a b; norm_num at a b; omega], List.pairwise_singleton _ _⟩)
    fl![hM'.blk3 (.inl rfl) hcr', pair_blk (.inr ⟨rfl, r1, by rw [show t + 1 - 1 = t by ring]; exact r0, by rw [show t + 1 + 1 = t + 2 by ring, r2]; decide⟩)]
    (by simp) (by simp) fl![h7] fl![b0'.sub1.mono (by omega), b0'.mono (by omega), b0'.add1.mono (by omega), b1'.mono (by omega), b2'.mono (by omega)] [] fl![] (by decide)
  refine ⟨_, dir, _, dir', h, h', fun i hi j hj => ?_⟩
  have hi : i < 5 := hi
  have hj : j < 5 := hj
  interval_cases i <;> interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega

theorem np_dd (a e q d : ℤ) : NewPair .dd .ddc [⟨0, 5, a, e⟩, ⟨5, 3, q, d⟩] 8 6 [(2, 5), (5, 1), (1, 4), (3, 0), (0, 6)] [(3, 4)] :=
  ⟨SC.dd_good, SC.ddc_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem two_of {S : Shape} {g : ℕ → ℤ} {dir : ℕ → Bool} {e : ℤ} (he : e = 1 ∨ e = -1) (h : Ins p ψ m S g dir) (hB : [0, 1, 2, 3, 4] ∈ S.blk) (g0 : g 0 = m - 2 * e)
    (g1 : g 1 = m - e) (g3 : g 3 = m + e) (g4 : g 4 = m + 2 * e) (r1 : rr ψ (m - 2) = 1) (r2 : rr ψ (m + 1) = 1) : Two ψ S g dir := by
  have i1 : [0, 1] <:+: [0, 1, 2, 3, 4] := ⟨[], [2, 3, 4], rfl⟩
  have i2 : [3, 4] <:+: [0, 1, 2, 3, 4] := ⟨[0, 1, 2], [], rfl⟩
  have a1 := (h.run _ hB _ _ i1).2; have a2 := (h.run _ hB _ _ i2).2
  rw [g0, g1] at a1; rw [g3, g4] at a2
  rcases he with rfl | rfl
  · have b1 : dir 0 = true := by rcases a1 with ⟨a, -⟩ | ⟨-, a⟩; exacts [a, by omega]
    have b2 : dir 3 = true := by rcases a2 with ⟨a, -⟩ | ⟨-, a⟩; exacts [a, by omega]
    exact ⟨_, hB, m - 2, m + 1, by omega, ⟨r1, 0, 1, i1, .inl ⟨b1, by rw [g0]; ring⟩⟩, ⟨r2, 3, 4, i2, .inl ⟨b2, g3⟩⟩⟩
  · have b1 : dir 0 = false := by rcases a1 with ⟨-, a⟩ | ⟨a, -⟩; exacts [by omega, a]
    have b2 : dir 3 = false := by rcases a2 with ⟨-, a⟩ | ⟨a, -⟩; exacts [by omega, a]
    exact ⟨_, hB, m + 1, m - 2, by omega, ⟨r2, 0, 1, i1, .inr ⟨b1, by rw [g1]; ring⟩⟩, ⟨r1, 3, 4, i2, .inr ⟨b2, by rw [g4]; ring⟩⟩⟩

theorem blk5₀ {e : ℤ} {i₀ : ℕ} {Out : ℤ → Prop} (he : e = 1 ∨ e = -1) (l2 : rr ψ (m - 2) = 1) (l1 : rr ψ (m - 1) = 2) (c0 : rr ψ m = 0) (u1 : rr ψ (m + 1) = 1)
    (u2 : rr ψ (m + 2) = 2) (hU : p (m - 2 * e) ≠ m + 3 * e) : Blk p ψ Out ⟨i₀, 5, m - 2 * e, e⟩ := by
  have key : ∀ x, Bk.In ⟨i₀, 5, m - 2 * e, e⟩ x ↔ x = m - 2 ∨ x = m - 1 ∨ x = m ∨ x = m + 1 ∨ x = m + 2 := fun x => by unfold Bk.In; norm_num; omega
  refine ⟨he, by simp, fun x hx h => ?_, fun x hx h => ?_, ⟨m + 1, by rw [key]; simp, u1⟩, fun _ _ _ _ _ h => hU ?_⟩
  · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [key] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only at h
    rw [h]; push_cast; ring

/-- a letter `t` of another class than `m`, near `m` but not one of `m ± 1`, `m ± 2` -/
theorem rn_dp {t c₀ : ℤ} (z0 : (m - c₀) % 3 = 0) (z2 : (t - m) % 3 ≠ 0) (h1 : t ≠ m - 2) (h2 : t ≠ m - 1) (h3 : t ≠ m + 1) (h4 : t ≠ m + 2)
    (hψ : ∀ x, t - 9 ≤ x → x ≤ t + 9 → ψ x = c₀) : ∃ δ, RN ψ m t δ ∧ (t + 4 ≤ m ∨ m + 4 ≤ t) ∧ (t + δ + 4 ≤ m ∨ m + 4 ≤ t + δ) := by
  have h5 : (t - m) % 3 = 1 ∨ (t - m) % 3 = 2 := by omega
  rcases h5 with h5 | h5
  · exact ⟨1, ⟨c₀, .inl ⟨rfl, by omega, fun x a b => hψ x (by omega) (by omega), by omega⟩⟩, by omega, by omega⟩
  · exact ⟨-1, ⟨c₀, .inr ⟨rfl, by omega, fun x a b => hψ x (by omega) (by omega), by omega⟩⟩, by omega, by omega⟩
theorem cr_up {e : ℤ} (he : e = 1 ∨ e = -1) (hcr : Cr p m) : p (m - e) = m + 2 * e ∧ p (m + e) = m - 2 * e := by
  rcases he with rfl | rfl
  · exact ⟨by rw [hcr.2]; ring, by rw [hcr.1]; ring⟩
  · exact ⟨by rw [show m - -1 = m + 1 by ring, hcr.1]; ring, by rw [show m + -1 = m - 1 by ring, hcr.2]; ring⟩
theorem ne_dp {q d e : ℤ} (hd : d = 1 ∨ d = -1) (z1 : (q - m) % 3 = 0) : q + d ≠ m + 3 * e := by omega

/-- **The direct place** -/
theorem rule_dp (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {e q d : ℤ} (hC : Clean n H p top 50 m) (he : e = 1 ∨ e = -1) (hd : d = 1 ∨ d = -1) (hcr : Cr p m)
    (hq : p m = q) (hq0 : (q : ZMod 3) = m) (hqn : q / H = m / H) (hq6 : 6 ≤ |q - m|) (hqy : p q = m - e) (har : p (m - 2 * e) = q + d)
    (ht : ((p (q + d) : ℤ) : ZMod 3) ≠ m) (htn : p (q + d) / H = m / H) (ht1 : p (q + d) ≠ m - 2 * e) (ht2 : p (q + d) ≠ m - e) (ht3 : p (q + d) ≠ m + e)
    (ht4 : p (q + d) ≠ m + 2 * e) (hb : ((p (m + 2 * e) : ℤ) : ZMod 3) ≠ m) (hbn : p (m + 2 * e) / H = m / H) (hb1 : p (m + 2 * e) ≠ m + e) : Dp n H p top m := by
  refine ⟨hC, fun φ hφ => ?_⟩
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 1 m q := hq ▸ b0.pup
  have b2 := b1.addd hd
  have b3 := b1.add2 hd
  have b4 := b2.pup
  have z0 : (m - ((φ (m / H)).val : ℤ)) % 3 = 0 := (zm _ _).1 (by rw [zv, hφ])
  have hψ : ∀ x, x / H = m / H → pic₀ H φ x = ((φ (m / H)).val : ℤ) := fun x h => by unfold pic₀; rw [h]
  have hr : ∀ x, x / H = m / H → rr (pic₀ H φ) x = (x - m) % 3 := fun x h => by unfold rr; rw [hψ x h]; omega
  generalize ((φ (m / H)).val : ℤ) = c₀ at z0 hψ
  have hm : ∀ x, m - 9 ≤ x → x ≤ m + 9 → x / H = m / H := fun x a b => hC.same hH (b0.mono (by omega)) a b
  have l2 : rr (pic₀ H φ) (m - 2) = 1 := by rw [hr _ (hm _ (by omega) (by omega)), show m - 2 - m = -2 by ring]; rfl
  have l1 : rr (pic₀ H φ) (m - 1) = 2 := by rw [hr _ (hm _ (by omega) (by omega)), show m - 1 - m = -1 by ring]; rfl
  have c0 : rr (pic₀ H φ) m = 0 := by rw [hr _ rfl, show m - m = 0 by ring]; rfl
  have u1 : rr (pic₀ H φ) (m + 1) = 1 := by rw [hr _ (hm _ (by omega) (by omega)), show m + 1 - m = 1 by ring]; rfl
  have u2 : rr (pic₀ H φ) (m + 2) = 2 := by rw [hr _ (hm _ (by omega) (by omega)), show m + 2 - m = 2 by ring]; rfl
  have hqq : ∀ x, q - 9 ≤ x → x ≤ q + 9 → x / H = m / H := fun x a b => (hC.same hH (b1.mono (by omega)) a b).trans hqn
  have z1 := (zm q m).1 hq0
  have z2 : (p (q + d) - m) % 3 ≠ 0 := fun h => ht ((zm _ _).2 h)
  have z3 : (p (m + 2 * e) - m) % 3 ≠ 0 := fun h => hb ((zm _ _).2 h)
  have hq6' : q + 6 ≤ m ∨ m + 6 ≤ q := by
    rcases le_total 0 (q - m) with h | h
    · rw [abs_of_nonneg h] at hq6; omega
    · rw [abs_of_nonpos h] at hq6; omega
  have hK : RK (pic₀ H φ) m q d := ⟨hd, c₀, by omega, fun x a b => hψ x (hqq x (by omega) (by omega)), by omega⟩
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix b2 (by omega)
  have htt : ∀ x, p (q + d) - 9 ≤ x → x ≤ p (q + d) + 9 → x / H = m / H := fun x a b => (hC.same hH (b4.mono (by omega)) a b).trans htn
  have hN := rn_dp z0 z2 (by omega) (by omega) (by omega) (by omega) fun x a b => hψ x (htt x a b)
  obtain ⟨δ, hN, f1, f2⟩ := hN
  have hne : p (q + d) ≠ q + 2 * d := by rcases hd with rfl | rfl <;> omega
  obtain ⟨hyb, hza⟩ := cr_up he hcr
  have hmain : ∀ Out, Blk p (pic₀ H φ) Out ⟨0, 5, m - 2 * e, e⟩ := fun Out => blk5₀ he l2 l1 c0 u1 u2 (by rw [har]; exact ne_dp hd z1)
  have ball : ∀ x ∈ [m - 2 * e, m - e, m, m + e] ++ [m + 2 * e, q, q + d, q + 2 * d], Ball p 12 m x := List.forall_mem_append.2
    ⟨ball4 he, fl![(b0.add2 he).mono (by omega), b1.mono (by omega), b2.mono (by omega), b3.mono (by omega)]⟩
  have hex : ∀ L' : List ℤ, Ex p (fun x => rr (pic₀ H φ) x = 0 ∧ x ∉ L') (m + e) (m + 2 * e) := fun L' =>
    .inr ⟨p (m + 2 * e), ⟨fun h => z3 (by rw [← hr _ hbn]; exact h.1), .inl rfl⟩, hb1⟩
  have hR : ∀ L', (L' = [m - 2 * e, m - e, m, m + e, m + 2 * e, q, q + d, q + 2 * d] ++ [p (q + d), p (q + d) + δ] ∨ (p (p (q + d)) = p (q + d) + 2 * δ ∧
      L' = [m - 2 * e, m - e, m, m + e, m + 2 * e, q, q + d, q + 2 * d] ++ [p (q + d) + 2 * δ, p (q + d) + δ, p (q + d), p (q + d) - δ])) →
      ∀ r ∈ [(3, 4)], Ex p (fun x => rr (pic₀ H φ) x = 0 ∧ x ∉ L') (L'.getD r.1 0) (L'.getD r.2 0) := fun L' hL' => by
    have := hex L'
    rcases hL' with rfl | ⟨-, rfl⟩ <;> exact fl![this]
  rcases Ins.new (np_dd (m - 2 * e) e q d) [m - 2 * e, m - e, m, m + e, m + 2 * e, q, q + d, q + 2 * d] rfl fl![by lst, by lst]
    (List.pairwise_cons.2 ⟨fl![dis_MK mid5 hK], List.pairwise_singleton _ _⟩) fl![hmain, fun _ => hK.old.blk] hN
    fl![fun x a b => by have := mid5 x a; unfold Bk.In at b; simp only at b; omega, dis_KN hK hN n0 hne] (by simp) (right4 he)
    fl![hq, hqy, hyb, hza, har] rfl ball (b4.mono (by omega)) hR with ⟨dir, h⟩ | ⟨dir, h⟩
  · exact ⟨_, _, _, h, two_of he h (by decide) rfl rfl rfl rfl l2 u1⟩
  · exact ⟨_, _, _, h, two_of he h (by decide) rfl rfl rfl rfl l2 u1⟩
end

/-- **All rules hold.** -/
theorem rules_hold : RulesHold := fun n H p top hH hfix => by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ m hC hcr hk => rule_s0 hH hfix hC hcr hk
  · exact fun φ m q d hC hcr h1 h2 h3 h4 h5 h6 h7 h8 => rule_s1 hH hfix hC hcr h1 h2 h3 h4 h5 h6 h7 h8
  · exact fun φ m q d e hC hcr h1 h2 h3 h4 h5 he h6 x1 x2 x3 x4 => rule_y hH hC hcr h1 h2 h3 h4 h5 he h6 [(4, 2), (4, 3), (4, 5), (2, 0)] fl![x1, x2, x3, x4] (by decide)
  · exact fun φ m q d e hC hcr h1 h2 h3 h4 h5 he h6 x1 x2 x3 x4 => rule_y hH hC hcr h1 h2 h3 h4 h5 he h6 [(4, 2), (1, 5), (4, 5), (2, 0)] fl![x1, x2, x3, x4] (by decide)
  · exact fun φ m q d e hC hcr h1 h2 h3 h4 h5 he h6 x1 x2 x3 x4 x5 =>
      rule_y hH hC hcr h1 h2 h3 h4 h5 he h6 [(4, 2), (4, 3), (2, 0), (5, 3), (1, 2)] fl![x1, x2, x3, x4, x5] (by decide)
  · exact fun φ m e hC _ he h1 h2 => rule_s1t hH hfix hC he h1 h2
  · exact fun φ m q₁ d₁ q₂ d₂ hC hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 => rule_s2 hH hfix hC hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  · exact fun φ m q₁ d₁ q₂ d₂ hC hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 x1 x2 x3 =>
      rule_f hH hC hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 [(7, 3), (7, 6), (7, 8)] fl![x1, x2, x3] (by decide)
  · exact fun φ m q₁ d₁ q₂ d₂ hC hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 x1 x2 x3 x4 =>
      rule_f hH hC hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 [(4, 8), (4, 3), (4, 2), (4, 0)] fl![x1, x2, x3, x4] (by decide)
  · exact fun φ m q₁ d₁ e hC _ h1 h2 h3 h4 h5 he h6 h7 h8 h9 h10 => rule_s2t hH hfix hC h1 h2 h3 h4 h5 he h6 h7 h8 h9 h10
  · exact fun φ m q₁ d₁ e hC _ h1 h2 h3 h4 h5 he h6 h7 x1 x2 => rule_g hH hC h1 h2 h3 h4 h5 he h6 h7 [(2, 0), (5, 4)] fl![x1, x2] (by decide)
  · exact fun φ m q₁ d₁ e hC _ h1 h2 h3 h4 h5 he h6 h7 x1 x2 x3 => rule_g hH hC h1 h2 h3 h4 h5 he h6 h7 [(1, 3), (1, 4), (5, 4)] fl![x1, x2, x3] (by decide)
  · exact fun φ m q₂ d₂ e hC _ he h1 h2 h3 _ h5 h6 h7 h8 h9 => rule_s2s hH hfix hC he h1 h2 h3 h5 h6 h7 h8 h9
  · exact fun φ m e hC _ he h1 h2 h3 h4 => rule_s2tt hH hfix hC he h1 h2 h3 h4
  · exact fun φ m hC hcr h1 h2 h3 => rule_s0x hH hfix hC hcr h1 h2 h3
  · exact fun x t x' hC hC' hcr hcr' h1 h2 h3 h4 h5 h6 h7 => rule_dg hH hC hC' hcr hcr' h1 h2 h3 h4 h5 h6 h7
  · exact fun m e q d hC he hd hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 => rule_dp hH hfix hC he hd hcr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
end Pancake.Three
