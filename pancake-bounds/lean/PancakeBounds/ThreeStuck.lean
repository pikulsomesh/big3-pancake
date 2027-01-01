import PancakeBounds.ThreeFree

/-!
# The rules with excluded relations

S1 with `s = y`, S2 with `s = f₁`, S2t with `s = f₁`, and S0x.
-/

namespace Pancake.Three
open Pancake.FT

section
variable {n H top : ℤ} {p : Equiv.Perm ℤ} {φ : ℤ → ZMod 3} {m : ℤ}

theorem RM.pm {ψ : ℤ → ℤ} {e : ℤ} (h : RM ψ m) (he : e = 1 ∨ e = -1) : rr ψ (m + e) ≠ 0 ∧ rr ψ (m - e) ≠ 0 := by
  have h1 := h.l1; have h2 := h.u1
  rcases he with rfl | rfl
  · exact ⟨by omega, by omega⟩
  · rw [show m + -1 = m - 1 by ring, sub_neg_eq_add]; exact ⟨by omega, by omega⟩
theorem RK.ne {ψ : ℤ → ℤ} {q d : ℤ} (h : RK ψ m q d) : rr ψ (q + d) ≠ 0 ∧ rr ψ (q + 2 * d) ≠ 0 := by
  have h1 := h.old
  rcases h.dir with rfl | rfl
  · have := h1.r1 rfl
    exact ⟨by omega, by rw [show q + 2 * 1 = q + 2 by ring]; omega⟩
  · have := h1.r2 rfl
    rw [show q + -1 = q - 1 by ring, show q + 2 * -1 = q - 2 by ring]; exact ⟨by omega, by omega⟩

theorem Rl_eq {l L : List ℤ} (h1 : ∀ x ∈ l, x ∈ L) (h2 : ∀ x ∈ L, rr (pic H φ m) x = 0 → x ∈ l) :
    Rl (Kp H φ m) l = fun x => rr (pic H φ m) x = 0 ∧ x ∉ L := by
  funext x
  unfold Rl
  rw [Kp_iff]
  exact propext ⟨fun ⟨a, b⟩ => ⟨a, fun h => b (h2 x h a)⟩, fun ⟨a, b⟩ => ⟨a, fun h => b (h1 x h)⟩⟩

theorem right3 {e : ℤ} (he : e = 1 ∨ e = -1) {L : List ℤ} : m + 1 ∈ [m - e, m, m + e] ++ L := by rcases he with rfl | rfl <;> simp

/-- S1 with `s = y`: any set of excluded relations that meets every pattern -/
theorem rule_y (hH : 0 < H) {q d e : ℤ} (hC : Clean n H p top 50 m) (hcr : ¬ Cr p m) (hq : p m = q) (hk : Kp H φ m q)
    (hq1 : q ≠ m - 2) (hq2 : q ≠ m + 2) (hd : Dir H m q d) (he : e = 1 ∨ e = -1) (hs : p (q + d) = m - e) (R : List (ℕ × ℕ))
    (hR : ∀ r ∈ R, Ex p (Rl (Kp H φ m) [q]) ([m - e, m, m + e, q, q + d, q + 2 * d].getD r.1 0) ([m - e, m, m + e, q, q + d, q + 2 * d].getD r.2 0))
    (hst : ∀ pat ∈ Shape.s1y.stuck, ∃ r ∈ R, (r.1, r.2, true) ∈ pat ∧ r.1 < Shape.s1y.k ∧ r.2 < Shape.s1y.k) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 1 m q := hq ▸ b0.pup
  have hK := rk_of hH hC (by omega) b1 hk hq1 hq2 hd
  have hM := pic_rm (φ := φ) hH hC
  have ball : ∀ x ∈ [m - e, m, m + e, q, q + d, q + 2 * d], Ball p 12 m x :=
    fl![(b0.subd he).mono (by omega), b0.mono (by omega), (b0.addd he).mono (by omega), b1.mono (by omega), (b1.addd hK.dir).mono (by omega), (b1.add2 hK.dir).mono (by omega)]
  have hκ : Rl (Kp H φ m) [q] = fun x => rr (pic H φ m) x = 0 ∧ x ∉ [m - e, m, m + e, q, q + d, q + 2 * d] :=
    Rl_eq fl![by simp] fl![fun h => absurd h (hM.pm he).2, fun h => absurd h (by rw [hM.c0]; decide), fun h => absurd h (hM.pm he).1, fun _ => by simp,
      fun h => absurd h hK.ne.1, fun h => absurd h hK.ne.2]
  rw [hκ] at hR
  obtain ⟨dir, h⟩ := Ins.list SC.s1y_good (by decide) (by decide) (by decide) [⟨0, 3, m - e, e⟩, ⟨3, 3, q, d⟩] [m - e, m, m + e, q, q + d, q + 2 * d] rfl rfl
    fl![by lst, by lst] (List.pairwise_cons.2 ⟨fl![dis_MK mid3 hK], List.pairwise_singleton _ _⟩) fl![hM.blk3 he hcr, hK.old.blk] (by simp) (right3 he) fl![hq, hs]
    ball R hR hst
  exact ⟨hC, _, _, _, h⟩

/-- S2 with `s = f₁` -/
theorem rule_f (hH : 0 < H) {q₁ d₁ q₂ d₂ : ℤ} (hC : Clean n H p top 50 m) (hcr : ¬ Cr p m) (hq : p m = q₁)
    (hk₁ : Kp H φ m q₁) (h11 : q₁ ≠ m - 2) (h12 : q₁ ≠ m + 2) (hd₁ : Dir H m q₁ d₁) (hr : p (q₁ + d₁) = q₂) (hk₂ : Kp H φ m q₂) (hn : q₂ / H = m / H)
    (h21 : q₂ ≠ m - 2) (h22 : q₂ ≠ m + 2) (hd₂ : Dir H m q₂ d₂) (hs : p (q₂ + d₂) = q₁ + 2 * d₁) (R : List (ℕ × ℕ))
    (hR : ∀ r ∈ R, Ex p (Rl (Kp H φ m) [q₁, q₂]) ([m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂].getD r.1 0)
      ([m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂].getD r.2 0))
    (hst : ∀ pat ∈ Shape.s2f.stuck, ∃ r ∈ R, (r.1, r.2, true) ∈ pat ∧ r.1 < Shape.s2f.k ∧ r.2 < Shape.s2f.k) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 1 m q₁ := hq ▸ b0.pup
  have hK₁ := rk_of hH hC (by omega) b1 hk₁ h11 h12 hd₁
  have b2 := b1.addd hK₁.dir
  have b3 := b1.add2 hK₁.dir
  have b4 : Ball p 3 m q₂ := hr ▸ b2.pup
  have hK₂ := rk_of hH hC (by omega) b4 hk₂ h21 h22 hd₂
  have b5 := b4.addd hK₂.dir
  have b6 := b4.add2 hK₂.dir
  have hM := pic_rm (φ := φ) hH hC
  have h12' : q₁ ≠ q₂ := fun h => by
    have := p.injective (hq.trans (h.trans hr.symm))
    obtain ⟨hd, c, -, -, h6⟩ := hK₁
    omega
  have ball : ∀ x ∈ [m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂], Ball p 12 m x :=
    fl![b0.sub1.mono (by omega), b0.mono (by omega), b0.add1.mono (by omega), b1.mono (by omega), b2.mono (by omega), b3.mono (by omega),
      b4.mono (by omega), b5.mono (by omega), b6.mono (by omega)]
  have hκ : Rl (Kp H φ m) [q₁, q₂] = fun x => rr (pic H φ m) x = 0 ∧ x ∉ [m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂] :=
    Rl_eq fl![by simp, by simp] fl![fun h => absurd h (by rw [hM.l1]; decide), fun h => absurd h (by rw [hM.c0]; decide), fun h => absurd h (by rw [hM.u1]; decide),
      fun _ => by simp, fun h => absurd h hK₁.ne.1, fun h => absurd h hK₁.ne.2, fun _ => by simp, fun h => absurd h hK₂.ne.1, fun h => absurd h hK₂.ne.2]
  rw [hκ] at hR
  obtain ⟨dir, h⟩ := Ins.list SC.s2f_good (by decide) (by decide) (by decide) [⟨0, 3, m - 1, 1⟩, ⟨3, 3, q₁, d₁⟩, ⟨6, 3, q₂, d₂⟩]
    [m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂] rfl rfl
    fl![by lst, by lst, by lst] (List.pairwise_cons.2 ⟨fl![dis_MK mid3 hK₁, dis_MK mid3 hK₂], List.pairwise_cons.2
      ⟨fl![dis_KK hK₁ hK₂ h12' (two_dir hH hC (b1.mono (by omega)) hK₁ hK₂ hd₁ hd₂ hn)], List.pairwise_singleton _ _⟩⟩)
    fl![hM.blk3 (.inl rfl) hcr, hK₁.old.blk, hK₂.old.blk] (by simp) (by simp) fl![hq, hr, hs] ball R hR hst
  exact ⟨hC, _, _, _, h⟩

/-- S2t with `s = f₁` -/
theorem rule_g (hH : 0 < H) {q₁ d₁ e : ℤ} (hC : Clean n H p top 50 m) (hq : p m = q₁)
    (hk₁ : Kp H φ m q₁) (h11 : q₁ ≠ m - 2) (h12 : q₁ ≠ m + 2) (hd₁ : Dir H m q₁ d₁) (he : e = 1 ∨ e = -1) (hr : p (q₁ + d₁) = m - 2 * e)
    (hs : p (m - e) = q₁ + 2 * d₁) (R : List (ℕ × ℕ))
    (hR : ∀ r ∈ R, Ex p (Rl (Kp H φ m) [q₁, m - 2 * e]) ([m - 2 * e, m - e, m, m + e, q₁, q₁ + d₁, q₁ + 2 * d₁].getD r.1 0)
      ([m - 2 * e, m - e, m, m + e, q₁, q₁ + d₁, q₁ + 2 * d₁].getD r.2 0))
    (hst : ∀ pat ∈ Shape.s2tf.stuck, ∃ r ∈ R, (r.1, r.2, true) ∈ pat ∧ r.1 < Shape.s2tf.k ∧ r.2 < Shape.s2tf.k) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 1 m q₁ := hq ▸ b0.pup
  have hK := rk_of hH hC (by omega) b1 hk₁ h11 h12 hd₁
  have b2 := b1.addd hK.dir
  have b3 := b1.add2 hK.dir
  have hM := pic_rm (φ := φ) hH hC
  have ball : ∀ x ∈ [m - 2 * e, m - e, m, m + e] ++ [q₁, q₁ + d₁, q₁ + 2 * d₁], Ball p 12 m x := List.forall_mem_append.2
    ⟨ball4 he, fl![b1.mono (by omega), b2.mono (by omega), b3.mono (by omega)]⟩
  have hκ : Rl (Kp H φ m) [q₁, m - 2 * e] = fun x => rr (pic H φ m) x = 0 ∧ x ∉ [m - 2 * e, m - e, m, m + e, q₁, q₁ + d₁, q₁ + 2 * d₁] :=
    Rl_eq fl![by simp, by simp] fl![fun _ => by simp, fun h => absurd h (hM.pm he).2, fun h => absurd h (by rw [hM.c0]; decide), fun h => absurd h (hM.pm he).1,
      fun _ => by simp, fun h => absurd h hK.ne.1, fun h => absurd h hK.ne.2]
  rw [hκ] at hR
  obtain ⟨dir, h⟩ := Ins.list SC.s2tf_good (by decide) (by decide) (by decide) [⟨0, 4, m - 2 * e, e⟩, ⟨4, 3, q₁, d₁⟩]
    [m - 2 * e, m - e, m, m + e, q₁, q₁ + d₁, q₁ + 2 * d₁] rfl rfl
    fl![by lst, by lst] (List.pairwise_cons.2 ⟨fl![dis_MK mid4 hK], List.pairwise_singleton _ _⟩) fl![hM.blk4 he, hK.old.blk] (by simp) (right4 he) fl![hq, hr, hs]
    ball R hR hst
  exact ⟨hC, _, _, _, h⟩

theorem np_s0x (a e : ℤ) : NewPair .s0x .s0xc [⟨0, 5, a, e⟩] 5 2 [(1, 4), (3, 0)] [(1, 0), (1, 5), (3, 4), (3, 5)] :=
  ⟨SC.s0x_good, SC.s0xc_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Rule S0x** -/
theorem rule_s0x (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) (hC : Clean n H p top 50 m) (hcr : Cr p m) (hk : ¬ Kp H φ m (p m))
    (hy : ∀ x, p x = m - 1 → ¬ Kp H φ m x ∧ x ≠ p m) (hz : ∀ x, p x = m + 1 → ¬ Kp H φ m x ∧ x ≠ p m) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 := b0.pup
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix b0 (by omega)
  obtain ⟨δ, hN⟩ := new_rn hH hC (b1.mono (by omega)) hk n0 n2 n1
  have hM := pic_rm (φ := φ) hH hC
  have he : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := .inl rfl
  have ball : ∀ x ∈ [m - 2 * 1, m - 1, m, m + 1] ++ [m + 2 * 1], Ball p 12 m x := List.forall_mem_append.2 ⟨ball4 he, fl![(b0.add2 he).mono (by omega)]⟩
  have hsδ : rr (pic H φ m) (p m + 2 * δ) = 0 := by
    have h1 := hN.old
    rcases h1.dir with rfl | rfl
    · rw [show p m + 2 * 1 = p m + 2 by ring]; exact (h1.r1 rfl).2.2.2.1
    · rw [show p m + 2 * -1 = p m - 2 by ring]; exact (h1.r2 rfl).2.2.2.1
  obtain ⟨y₀, hy₀⟩ := p.surjective (m - 1)
  obtain ⟨z₀, hz₀⟩ := p.surjective (m + 1)
  obtain ⟨y1, y2⟩ := hy y₀ hy₀; obtain ⟨z1, z2⟩ := hz z₀ hz₀
  rw [Kp_iff] at y1 z1
  have y3 : y₀ ≠ m - 2 * 1 := fun h => by
    have := (hC.ne hfix (b0.sub2 he) (by omega)).2.1
    rw [← h, hy₀, h] at this; omega
  have z3 : z₀ ≠ m + 2 * 1 := fun h => by
    have := (hC.ne hfix (b0.add2 he) (by omega)).2.2
    rw [← h, hz₀, h] at this; omega
  have y4 : y₀ ≠ p m + 2 * δ := fun h => y1 (h ▸ hsδ)
  have z4 : z₀ ≠ p m + 2 * δ := fun h => z1 (h ▸ hsδ)
  have hdn : ∀ κ : ℤ → Prop, (∀ x, κ x → rr (pic H φ m) x = 0) → Dn p κ (m - 1) y₀ ∧ Dn p κ (m + 1) z₀ := fun κ h =>
    ⟨⟨fun a => y1 (h _ a), .inl hy₀⟩, ⟨fun a => z1 (h _ a), .inl hz₀⟩⟩
  have hR : ∀ L', (L' = [m - 2 * 1, m - 1, m, m + 1, m + 2 * 1] ++ [p m, p m + δ] ∨
      (p (p m) = p m + 2 * δ ∧ L' = [m - 2 * 1, m - 1, m, m + 1, m + 2 * 1] ++ [p m + 2 * δ, p m + δ, p m, p m - δ])) →
      ∀ r ∈ [(1, 0), (1, 5), (3, 4), (3, 5)], Ex p (fun x => rr (pic H φ m) x = 0 ∧ x ∉ L') (L'.getD r.1 0) (L'.getD r.2 0) := fun L' hL' => by
    obtain ⟨d1, d2⟩ := hdn (fun x => rr (pic H φ m) x = 0 ∧ x ∉ L') fun x h => h.1
    rcases hL' with rfl | ⟨-, rfl⟩
    · exact fl![.inl ⟨_, d1, y3⟩, .inl ⟨_, d1, y2⟩, .inl ⟨_, d2, z3⟩, .inl ⟨_, d2, z2⟩]
    · exact fl![.inl ⟨_, d1, y3⟩, .inl ⟨_, d1, y4⟩, .inl ⟨_, d2, z3⟩, .inl ⟨_, d2, z4⟩]
  refine ⟨hC, ?_⟩
  rcases Ins.new (np_s0x (m - 2 * 1) 1) [m - 2 * 1, m - 1, m, m + 1, m + 2 * 1] rfl fl![by lst] (List.pairwise_singleton _ _) fl![fun _ => hM.blk5 he] hN
    fl![dis_MN mid5 hM.l2 hM.u2 hN] (by simp) (right4 he) fl![by simpa using hcr.2, by simpa using hcr.1] rfl ball (b1.mono (by omega)) hR
    with ⟨dir, h⟩ | ⟨dir, h⟩
  · exact ⟨_, _, _, h⟩
  · exact ⟨_, _, _, h⟩
end
end Pancake.Three
