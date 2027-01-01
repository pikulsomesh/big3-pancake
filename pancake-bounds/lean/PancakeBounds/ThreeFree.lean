import PancakeBounds.ThreeNew

/-!
# The rules without excluded relations

S0, S1, S1t, S2, S2t, S2s, S2tt.
-/

namespace Pancake.Three
open Pancake.FT

syntax "fl!" "[" term,* "]" : term
macro_rules
  | `(fl![]) => `(List.forall_mem_nil _)
  | `(fl![$h]) => `(List.forall_mem_cons.2 ⟨$h, List.forall_mem_nil _⟩)
  | `(fl![$h, $hs,*]) => `(List.forall_mem_cons.2 ⟨$h, fl![$hs,*]⟩)
/-- proves that a block consists of the letters in a list -/
macro "lst" : tactic => `(tactic| (refine ⟨by simp, fun j hj => ?_⟩; simp only at hj; interval_cases j <;> (simp [Bk.at']; try ring)))

/-! ### The pairs of shapes -/
theorem np_s0 (a e : ℤ) : NewPair .s0 .s0c [⟨0, 3, a, e⟩] 3 1 [] [] :=
  ⟨SC.s0_good, SC.s0c_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem np_s1 (a e q d : ℤ) : NewPair .s1 .s1c [⟨0, 3, a, e⟩, ⟨3, 3, q, d⟩] 6 4 [(1, 3)] [] :=
  ⟨SC.s1_good, SC.s1c_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem np_s1t (a e : ℤ) : NewPair .s1t .s1tc [⟨0, 4, a, e⟩] 4 1 [(2, 0)] [] :=
  ⟨SC.s1t_good, SC.s1tc_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem np_s2 (a e q d q' d' : ℤ) : NewPair .s2 .s2c [⟨0, 3, a, e⟩, ⟨3, 3, q, d⟩, ⟨6, 3, q', d'⟩] 9 7 [(1, 3), (4, 6)] [] :=
  ⟨SC.s2_good, SC.s2c_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem np_s2t (a e q d : ℤ) : NewPair .s2t .s2tc [⟨0, 4, a, e⟩, ⟨4, 3, q, d⟩] 7 1 [(2, 4), (5, 0)] [] :=
  ⟨SC.s2t_good, SC.s2tc_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem np_s2s (a e q d : ℤ) : NewPair .s2s .s2sc [⟨0, 4, a, e⟩, ⟨4, 3, q, d⟩] 7 5 [(2, 0), (1, 4)] [] :=
  ⟨SC.s2s_good, SC.s2sc_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem np_s2tt (a e : ℤ) : NewPair .s2tt .s2ttc [⟨0, 5, a, e⟩] 5 3 [(2, 0), (1, 4)] [] :=
  ⟨SC.s2tt_good, SC.s2ttc_good, by decide, by decide, by decide, by decide, rfl, rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

section
variable {n H top : ℤ} {p : Equiv.Perm ℤ} {φ : ℤ → ZMod 3} {m : ℤ}

theorem Ball.pup {x y : ℤ} {k : ℕ} (hb : Ball p k x y) : Ball p (k + 1) x (p y) := hb.step (.inr (.inr (.inl rfl)))
theorem Ball.down {x y z : ℤ} {k : ℕ} (hb : Ball p k x y) (h : p z = y) : Ball p (k + 1) x z := hb.step (.inr (.inr (.inr h)))
theorem Ball.addd {x y d : ℤ} {k : ℕ} (hd : d = 1 ∨ d = -1) (hb : Ball p k x y) : Ball p (k + 1) x (y + d) := by
  rcases hd with rfl | rfl; exacts [hb.add1, hb.sub1]
theorem Ball.subd {x y d : ℤ} {k : ℕ} (hd : d = 1 ∨ d = -1) (hb : Ball p k x y) : Ball p (k + 1) x (y - d) := by
  rcases hd with rfl | rfl; exacts [hb.sub1, by rw [sub_neg_eq_add]; exact hb.add1]
theorem Ball.add2 {x y d : ℤ} {k : ℕ} (hd : d = 1 ∨ d = -1) (hb : Ball p k x y) : Ball p (k + 2) x (y + 2 * d) := by
  have := (hb.addd hd).addd hd; rwa [show y + d + d = y + 2 * d by ring] at this
theorem Ball.sub2 {x y d : ℤ} {k : ℕ} (hd : d = 1 ∨ d = -1) (hb : Ball p k x y) : Ball p (k + 2) x (y - 2 * d) := by
  have := (hb.subd hd).subd hd; rwa [show y - d - d = y - 2 * d by ring] at this

theorem Clean.ne (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) (hC : Clean n H p top 50 m) {x : ℤ} {k : ℕ} (hb : Ball p k m x) (hk : k ≤ 50) :
    p x ≠ x ∧ p x ≠ x + 1 ∧ p x ≠ x - 1 := by
  obtain ⟨h1, h2, -, -, -, h3, h4⟩ := hC x (hb.mono hk)
  exact ⟨hfix x (by omega) (by omega), h3, h4⟩

/-- **Rule S0** -/
theorem rule_s0 (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) (hC : Clean n H p top 50 m) (hcr : ¬ Cr p m) (hk : ¬ Kp H φ m (p m)) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 := b0.pup
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix b0 (by omega)
  obtain ⟨δ, hN⟩ := new_rn hH hC (b1.mono (by omega)) hk n0 n2 n1
  have hM := pic_rm (φ := φ) hH hC
  refine ⟨hC, ?_⟩
  rcases Ins.new (np_s0 (m - 1) 1) [m - 1, m, m + 1] rfl fl![by lst] (List.pairwise_singleton _ _) fl![fun _ => hM.blk3 (.inl rfl) hcr] hN fl![dis_MN mid3 hM.l2 hM.u2 hN]
    (by simp) (by simp) fl![] rfl fl![b0.sub1.mono (by omega), b0.mono (by omega), b0.add1.mono (by omega)] (b1.mono (by omega)) (fun _ _ => fl![]) with ⟨dir, h⟩ | ⟨dir, h⟩
  · exact ⟨_, _, _, h⟩
  · exact ⟨_, _, _, h⟩

/-- the first released single: `p m = q`, released in direction `d` -/
theorem rk_of (hH : 0 < H) (hC : Clean n H p top 50 m) {q d : ℤ} {k : ℕ} (hk : k ≤ 50) (hb : Ball p k m q) (hq : Kp H φ m q) (h1 : q ≠ m - 2) (h2 : q ≠ m + 2)
    (hd : Dir H m q d) : RK (pic H φ m) m q d := hq.rk hH hC (hb.mono hk) h1 h2 hd

/-- **Rule S1** -/
theorem rule_s1 (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {q d : ℤ} (hC : Clean n H p top 50 m) (hcr : ¬ Cr p m) (hq : p m = q) (hk : Kp H φ m q)
    (hq1 : q ≠ m - 2) (hq2 : q ≠ m + 2) (hd : Dir H m q d) (hs : ¬ Kp H φ m (p (q + d))) (hs1 : p (q + d) ≠ m - 1) (hs2 : p (q + d) ≠ m + 1) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 1 m q := hq ▸ b0.pup
  have hK := rk_of hH hC (by omega) b1 hk hq1 hq2 hd
  have b2 := b1.addd hK.dir
  have b3 := b1.add2 hK.dir
  have hM := pic_rm (φ := φ) hH hC
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix b2 (by omega)
  refine ⟨hC, ?_⟩
  have hdis : [(⟨0, 3, m - 1, 1⟩ : Bk), ⟨3, 3, q, d⟩].Pairwise fun b b' => ∀ x, b.In x → b'.In x → False :=
    List.pairwise_cons.2 ⟨fl![dis_MK mid3 hK], List.pairwise_singleton _ _⟩
  have hB : ∀ b ∈ [(⟨0, 3, m - 1, 1⟩ : Bk), ⟨3, 3, q, d⟩], ∀ Out, Blk p (pic H φ m) Out b := fl![fun _ => hM.blk3 (.inl rfl) hcr, fun _ => hK.old.blk]
  have ball : ∀ x ∈ [m - 1, m, m + 1, q, q + d, q + 2 * d], Ball p 12 m x :=
    fl![b0.sub1.mono (by omega), b0.mono (by omega), b0.add1.mono (by omega), b1.mono (by omega), b2.mono (by omega), b3.mono (by omega)]
  by_cases hsm : p (q + d) = m
  · obtain ⟨dir, h⟩ := Ins.list SC.s1m_good (by decide) (by decide) (by decide) [⟨0, 3, m - 1, 1⟩, ⟨3, 3, q, d⟩] [m - 1, m, m + 1, q, q + d, q + 2 * d] rfl rfl
      fl![by lst, by lst] hdis (fun b hb => hB b hb _) (by simp) (by simp) fl![hq, hsm] ball [] fl![] (by decide)
    exact ⟨_, _, _, h⟩
  · obtain ⟨δ, hN⟩ := new_rn hH hC (b2.pup.mono (by omega)) hs hsm hs1 hs2
    have hne : p (q + d) ≠ q + 2 * d := by rcases hK.dir with rfl | rfl <;> omega
    rcases Ins.new (np_s1 (m - 1) 1 q d) [m - 1, m, m + 1, q, q + d, q + 2 * d] rfl fl![by lst, by lst] hdis hB hN
      fl![dis_MN mid3 hM.l2 hM.u2 hN, dis_KN hK hN n0 hne]
      (by simp) (by simp) fl![hq] rfl ball (b2.pup.mono (by omega)) (fun _ _ => fl![]) with ⟨dir, h⟩ | ⟨dir, h⟩
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩

/-- letters of a group with a second letter on the left -/
theorem ball4 {e : ℤ} (he : e = 1 ∨ e = -1) : ∀ x ∈ [m - 2 * e, m - e, m, m + e], Ball p 12 m x := by
  have b0 := Ball.zero (p := p) m
  exact fl![(b0.sub2 he).mono (by omega), (b0.subd he).mono (by omega), b0.mono (by omega), (b0.addd he).mono (by omega)]
theorem right4 {e : ℤ} (he : e = 1 ∨ e = -1) {L : List ℤ} : m + 1 ∈ [m - 2 * e, m - e, m, m + e] ++ L := by
  rcases he with rfl | rfl <;> simp

/-- **Rule S1t** -/
theorem rule_s1t (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {e : ℤ} (hC : Clean n H p top 50 m) (he : e = 1 ∨ e = -1) (hq : p m = m - 2 * e)
    (hs : ¬ Kp H φ m (p (m - e))) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have hM := pic_rm (φ := φ) hH hC
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix (b0.subd he) (by omega)
  refine ⟨hC, ?_⟩
  by_cases hsz : p (m - e) = m + e
  · obtain ⟨dir, h⟩ := Ins.list SC.s1tz_good (by decide) (by decide) (by decide) [⟨0, 4, m - 2 * e, e⟩] [m - 2 * e, m - e, m, m + e] rfl rfl
      fl![by lst] (List.pairwise_singleton _ _) fl![hM.blk4 he] (by simp) (by simpa using right4 (m := m) he (L := [])) fl![hq, hsz] (ball4 he) [] fl![] (by decide)
    exact ⟨_, _, _, h⟩
  · obtain ⟨δ, hN⟩ := new_rn hH hC ((b0.subd he).pup.mono (by omega)) hs (by omega) (by omega) (by omega)
    rcases Ins.new (np_s1t (m - 2 * e) e) [m - 2 * e, m - e, m, m + e] rfl fl![by lst] (List.pairwise_singleton _ _) fl![fun _ => hM.blk4 he] hN
      fl![dis_MN mid4 hM.l2 hM.u2 hN] (by simp) (by simpa using right4 (m := m) he (L := [])) fl![hq] rfl (ball4 he) ((b0.subd he).pup.mono (by omega)) (fun _ _ => fl![])
      with ⟨dir, h⟩ | ⟨dir, h⟩
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩

/-- two released singles have different pairs if the second one is near -/
theorem two_dir (hH : 0 < H) (hC : Clean n H p top 50 m) {q₁ d₁ q₂ d₂ : ℤ} (b1 : Ball p 50 m q₁) (hK₁ : RK (pic H φ m) m q₁ d₁) (hK₂ : RK (pic H φ m) m q₂ d₂)
    (hd₁ : Dir H m q₁ d₁) (hd₂ : Dir H m q₂ d₂) (hn : q₂ / H = m / H) : q₁ - 4 ≤ q₂ → q₂ ≤ q₁ + 4 → d₁ = d₂ := fun h1 h2 => by
  have h3 := hC.same hH b1 (y := q₂) (by omega) (by omega)
  have h4 := hd₁.2 (by omega); have h5 := hd₂.2 hn
  obtain ⟨-, c, -, -, h6⟩ := hK₁; obtain ⟨-, c', -, -, h7⟩ := hK₂
  omega

/-- **Rule S2** -/
theorem rule_s2 (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {q₁ d₁ q₂ d₂ : ℤ} (hC : Clean n H p top 50 m) (hcr : ¬ Cr p m) (hq : p m = q₁)
    (hk₁ : Kp H φ m q₁) (h11 : q₁ ≠ m - 2) (h12 : q₁ ≠ m + 2) (hd₁ : Dir H m q₁ d₁) (hr : p (q₁ + d₁) = q₂) (hk₂ : Kp H φ m q₂) (hn : q₂ / H = m / H)
    (h21 : q₂ ≠ m - 2) (h22 : q₂ ≠ m + 2) (hd₂ : Dir H m q₂ d₂) (hs : ¬ Kp H φ m (p (q₂ + d₂))) (hs1 : p (q₂ + d₂) ≠ m - 1) (hs2 : p (q₂ + d₂) ≠ m + 1)
    (hs3 : p (q₂ + d₂) ≠ q₁ + d₁) (hs4 : p (q₂ + d₂) ≠ q₁ + 2 * d₁) : Gd n H p top φ m := by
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
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix b5 (by omega)
  have h12' : q₁ ≠ q₂ := fun h => by
    have := p.injective (hq.trans (h.trans hr.symm))
    obtain ⟨hd, c, -, -, h6⟩ := hK₁
    omega
  refine ⟨hC, ?_⟩
  have hdis : [(⟨0, 3, m - 1, 1⟩ : Bk), ⟨3, 3, q₁, d₁⟩, ⟨6, 3, q₂, d₂⟩].Pairwise fun b b' => ∀ x, b.In x → b'.In x → False :=
    List.pairwise_cons.2 ⟨fl![dis_MK mid3 hK₁, dis_MK mid3 hK₂], List.pairwise_cons.2
      ⟨fl![dis_KK hK₁ hK₂ h12' (two_dir hH hC (b1.mono (by omega)) hK₁ hK₂ hd₁ hd₂ hn)], List.pairwise_singleton _ _⟩⟩
  have hB : ∀ b ∈ [(⟨0, 3, m - 1, 1⟩ : Bk), ⟨3, 3, q₁, d₁⟩, ⟨6, 3, q₂, d₂⟩], ∀ Out, Blk p (pic H φ m) Out b :=
    fl![fun _ => hM.blk3 (.inl rfl) hcr, fun _ => hK₁.old.blk, fun _ => hK₂.old.blk]
  have ball : ∀ x ∈ [m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂], Ball p 12 m x :=
    fl![b0.sub1.mono (by omega), b0.mono (by omega), b0.add1.mono (by omega), b1.mono (by omega), b2.mono (by omega), b3.mono (by omega),
      b4.mono (by omega), b5.mono (by omega), b6.mono (by omega)]
  by_cases hsm : p (q₂ + d₂) = m
  · obtain ⟨dir, h⟩ := Ins.list SC.s2m_good (by decide) (by decide) (by decide) [⟨0, 3, m - 1, 1⟩, ⟨3, 3, q₁, d₁⟩, ⟨6, 3, q₂, d₂⟩]
      [m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂] rfl rfl
      fl![by lst, by lst, by lst] hdis (fun b hb => hB b hb _) (by simp) (by simp) fl![hq, hr, hsm] ball [] fl![] (by decide)
    exact ⟨_, _, _, h⟩
  · obtain ⟨δ, hN⟩ := new_rn hH hC (b5.pup.mono (by omega)) hs hsm hs1 hs2
    have hne : p (q₂ + d₂) ≠ q₂ + 2 * d₂ := by rcases hK₂.dir with rfl | rfl <;> omega
    rcases Ins.new (np_s2 (m - 1) 1 q₁ d₁ q₂ d₂) [m - 1, m, m + 1, q₁, q₁ + d₁, q₁ + 2 * d₁, q₂, q₂ + d₂, q₂ + 2 * d₂] rfl fl![by lst, by lst, by lst] hdis hB hN
      fl![dis_MN mid3 hM.l2 hM.u2 hN, dis_KN hK₁ hN hs3 hs4, dis_KN hK₂ hN n0 hne]
      (by simp) (by simp) fl![hq, hr] rfl ball (b5.pup.mono (by omega)) (fun _ _ => fl![]) with ⟨dir, h⟩ | ⟨dir, h⟩
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩

/-- **Rule S2t** -/
theorem rule_s2t (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {q₁ d₁ e : ℤ} (hC : Clean n H p top 50 m) (hq : p m = q₁)
    (hk₁ : Kp H φ m q₁) (h11 : q₁ ≠ m - 2) (h12 : q₁ ≠ m + 2) (hd₁ : Dir H m q₁ d₁) (he : e = 1 ∨ e = -1) (hr : p (q₁ + d₁) = m - 2 * e)
    (hs : ¬ Kp H φ m (p (m - e))) (hs2 : p (m - e) ≠ m + e) (hs3 : p (m - e) ≠ q₁ + d₁) (hs4 : p (m - e) ≠ q₁ + 2 * d₁) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 1 m q₁ := hq ▸ b0.pup
  have hK := rk_of hH hC (by omega) b1 hk₁ h11 h12 hd₁
  have b2 := b1.addd hK.dir
  have b3 := b1.add2 hK.dir
  have hM := pic_rm (φ := φ) hH hC
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix (b0.subd he) (by omega)
  refine ⟨hC, ?_⟩
  have ball : ∀ x ∈ [m - 2 * e, m - e, m, m + e] ++ [q₁, q₁ + d₁, q₁ + 2 * d₁], Ball p 12 m x := List.forall_mem_append.2
    ⟨ball4 he, fl![b1.mono (by omega), b2.mono (by omega), b3.mono (by omega)]⟩
  obtain ⟨δ, hN⟩ := new_rn hH hC ((b0.subd he).pup.mono (by omega)) hs (by omega) (by omega) (by omega)
  rcases Ins.new (np_s2t (m - 2 * e) e q₁ d₁) [m - 2 * e, m - e, m, m + e, q₁, q₁ + d₁, q₁ + 2 * d₁] rfl fl![by lst, by lst]
    (List.pairwise_cons.2 ⟨fl![dis_MK mid4 hK], List.pairwise_singleton _ _⟩) fl![fun _ => hM.blk4 he, fun _ => hK.old.blk] hN
    fl![dis_MN mid4 hM.l2 hM.u2 hN, dis_KN hK hN hs3 hs4] (by simp) (right4 he) fl![hq, hr] rfl ball ((b0.subd he).pup.mono (by omega)) (fun _ _ => fl![])
    with ⟨dir, h⟩ | ⟨dir, h⟩
  · exact ⟨_, _, _, h⟩
  · exact ⟨_, _, _, h⟩

/-- **Rule S2s** -/
theorem rule_s2s (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {q₂ d₂ e : ℤ} (hC : Clean n H p top 50 m) (he : e = 1 ∨ e = -1) (hq : p m = m - 2 * e)
    (hr : p (m - e) = q₂) (hk₂ : Kp H φ m q₂) (h2 : q₂ ≠ m + 2 * e) (hd₂ : Dir H m q₂ d₂) (hs : ¬ Kp H φ m (p (q₂ + d₂))) (hs1 : p (q₂ + d₂) ≠ m - 1)
    (hs2 : p (q₂ + d₂) ≠ m + 1) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have b1 : Ball p 2 m q₂ := hr ▸ (b0.subd he).pup
  have h2' : q₂ ≠ m - 2 * e := fun h => by
    have := p.injective (hr.trans (h.trans hq.symm)); omega
  have hK := rk_of hH hC (by omega) b1 hk₂ (by omega) (by omega) hd₂
  have b2 := b1.addd hK.dir
  have b3 := b1.add2 hK.dir
  have hM := pic_rm (φ := φ) hH hC
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix b2 (by omega)
  refine ⟨hC, ?_⟩
  have ball : ∀ x ∈ [m - 2 * e, m - e, m, m + e] ++ [q₂, q₂ + d₂, q₂ + 2 * d₂], Ball p 12 m x := List.forall_mem_append.2
    ⟨ball4 he, fl![b1.mono (by omega), b2.mono (by omega), b3.mono (by omega)]⟩
  have hdis : [(⟨0, 4, m - 2 * e, e⟩ : Bk), ⟨4, 3, q₂, d₂⟩].Pairwise fun b b' => ∀ x, b.In x → b'.In x → False :=
    List.pairwise_cons.2 ⟨fl![dis_MK mid4 hK], List.pairwise_singleton _ _⟩
  have hB : ∀ b ∈ [(⟨0, 4, m - 2 * e, e⟩ : Bk), ⟨4, 3, q₂, d₂⟩], ∀ Out, Blk p (pic H φ m) Out b := fl![fun _ => hM.blk4 he, fun _ => hK.old.blk]
  by_cases hsm : p (q₂ + d₂) = m
  · obtain ⟨dir, h⟩ := Ins.list SC.s2sm_good (by decide) (by decide) (by decide) [⟨0, 4, m - 2 * e, e⟩, ⟨4, 3, q₂, d₂⟩]
      [m - 2 * e, m - e, m, m + e, q₂, q₂ + d₂, q₂ + 2 * d₂] rfl rfl
      fl![by lst, by lst] hdis (fun b hb => hB b hb _) (by simp) (right4 he) fl![hq, hr, hsm] ball [] fl![] (by decide)
    exact ⟨_, _, _, h⟩
  · obtain ⟨δ, hN⟩ := new_rn hH hC (b2.pup.mono (by omega)) hs hsm hs1 hs2
    have hne : p (q₂ + d₂) ≠ q₂ + 2 * d₂ := by rcases hK.dir with rfl | rfl <;> omega
    rcases Ins.new (np_s2s (m - 2 * e) e q₂ d₂) [m - 2 * e, m - e, m, m + e, q₂, q₂ + d₂, q₂ + 2 * d₂] rfl fl![by lst, by lst] hdis hB hN
      fl![dis_MN mid4 hM.l2 hM.u2 hN, dis_KN hK hN n0 hne] (by simp) (right4 he) fl![hq, hr] rfl ball (b2.pup.mono (by omega)) (fun _ _ => fl![])
      with ⟨dir, h⟩ | ⟨dir, h⟩
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩

/-- **Rule S2tt** -/
theorem rule_s2tt (hH : 0 < H) (hfix : ∀ x, 0 ≤ x → x < n → p x ≠ x) {e : ℤ} (hC : Clean n H p top 50 m) (he : e = 1 ∨ e = -1) (hq : p m = m - 2 * e)
    (hr : p (m - e) = m + 2 * e) (hs : ¬ Kp H φ m (p (m + e))) (hs1 : p (m + e) ≠ m - e) : Gd n H p top φ m := by
  have b0 := Ball.zero (p := p) m
  have hM := pic_rm (φ := φ) hH hC
  obtain ⟨n0, n1, n2⟩ := hC.ne hfix (b0.addd he) (by omega)
  refine ⟨hC, ?_⟩
  have ball : ∀ x ∈ [m - 2 * e, m - e, m, m + e] ++ [m + 2 * e], Ball p 12 m x := List.forall_mem_append.2 ⟨ball4 he, fl![(b0.add2 he).mono (by omega)]⟩
  obtain ⟨δ, hN⟩ := new_rn hH hC ((b0.addd he).pup.mono (by omega)) hs (by omega) (by omega) (by omega)
  rcases Ins.new (np_s2tt (m - 2 * e) e) [m - 2 * e, m - e, m, m + e, m + 2 * e] rfl fl![by lst] (List.pairwise_singleton _ _) fl![fun _ => hM.blk5 he] hN
    fl![dis_MN mid5 hM.l2 hM.u2 hN] (by simp) (right4 he) fl![hq, hr] rfl ball ((b0.addd he).pup.mono (by omega)) (fun _ _ => fl![])
    with ⟨dir, h⟩ | ⟨dir, h⟩
  · exact ⟨_, _, _, h⟩
  · exact ⟨_, _, _, h⟩
end
end Pancake.Three
