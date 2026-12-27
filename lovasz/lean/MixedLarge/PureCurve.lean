import DenseSharp.TreeEnd

/-! The changed 2-factor along a pure chain with least turn `x`, when every mixed chain has a pair value
of at least `x`. Then no point is in two bands. -/

namespace MixedLarge

set_option linter.unusedSectionVars false

open Dense
open DenseSharp
open HardCase PathTheorem CoreLoop OddOrders
open ShortChains
open SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  {e : ZMod 3 → Bool}

/-- A pure chain with signs `-` and the least turn `x`. Mixed chains may exist, but their pair values
are at least `x`. -/
def BestP (a b c : G) (α : ZMod 3 → ℕ) (e : ZMod 3 → Bool) : Prop :=
  ∃ x, 2 * x ≤ orderOf (c * b) ∧ (∀ k, α k = x) ∧ (∀ k, e k = false) ∧
    (∀ p, TC a b c p p p false false false → x ≤ p) ∧ ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : BestP a b c (fun k => i k + 1) e) (I : Invs a b c)

include H xa xb xc T B hE hF hB
variable [Finite G]

/-- No exploded hexagon contains a third point `U`. -/
theorem no_U {k l : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hji : j ≤ i k) (hl : neg l) :
    ((nxt a b c g i l : G) : G ⧸ D) ≠ (g k * (c * b) ^ j * W a b s : G) := by
  intro hp
  have tl := B.turn l
  have tk := B.turn k
  have hj : j < orderOf (c * b) := by omega
  have hj1 : j ≠ i k + 1 := by omega
  have hkl := key_U H xa xb xc T B h0 hj hj1 hl (by
    rw [hp]; exact ⟨_, hx_W H _ _, rfl⟩)
  have hh : hx a b (nxt a b c g i l) ≠ hx a b (g k * (c * b) ^ j * W a b s) := by
    rw [hx_W H]; exact fun h => num3 H xb xc T B h0 hj hj1 l h.symm
  have s1 : χ (nxt a b c g i l) = 1 := by rw [nxt_W, chi_W xa xb, chi_pow xb xc, B.sign]
  have s2 : χ (g k * (c * b) ^ j * W a b s) = 1 := by rw [chi_W xa xb, chi_pow xb xc, B.sign]
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc hp (by rw [s1, s2]) hh.symm
  have tA := tc_third H xa xb xc B hE hkl hl h0 hj n0 n1 hn
  have hn' : g k * (c * b) ^ j * W a b s = g l * (c * b) ^ (i l + 1) * W a b true *
      (c * b) ^ (orderOf (c * b) - n) := by
    rw [← nxt_W, hn, mul_assoc _ ((c * b) ^ n), ← pow_add, Nat.add_sub_cancel' n1.le,
      pow_orderOf_eq_one, mul_one]
  have hkl' : k + 1 = l := z3a k l hkl
  have tB := tc_band H xa xb xc B hE hkl' hji (by omega) (by omega) (by omega) (by omega) hn'
  obtain ⟨x, -, ha, he, -, -⟩ := hB
  have a1 := ha k
  have a2 := ha l
  have a3 := ha (l + 1)
  simp only at a1 a2 a3
  rw [he] at tA tB
  have r1 := tA.all H hF
  have r2 := tB.all H hF
  clear tA tB hn hn' hh hp
  cases s <;> simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false, and_true, true_and] at r1 r2 <;> omega

/-- No point is an end of bands at `P_k` and `P_{k+1}`. -/
lemma two_bands {k k' : ZMod 3} (hk : k + 1 = k')
    {j j' : ℕ} {s s' : Bool} (h0 : 0 < j) (hj : j ≤ i k) (h0' : 0 < j') (hj' : j' ≤ i k')
    (hp : ((g k * (c * b) ^ j * W a b s : G) : G ⧸ D) = (g k' * (c * b) ^ j' * W a b s' : G)) :
    False := by
  have t := B.turn k
  have t' := B.turn k'
  have hh : hx a b (g k' * (c * b) ^ j' * W a b s') ≠ hx a b (g k * (c * b) ^ j * W a b s) := by
    rw [hx_W H, hx_W H]
    intro h
    have := (ex_inj H xb xc T B h0' hj' hj h).1
    rw [this] at hk
    exact (t1 _).1 hk
  obtain ⟨n, n0, n1, hn⟩ := turn_ex H xb xc hp (by
    rw [chi_W xa xb, chi_W xa xb, chi_pow xb xc, chi_pow xb xc, B.sign, B.sign]) hh
  have tB := tc_band H xa xb xc B hE hk hj h0' (by omega) n0 n1 hn
  obtain ⟨x, -, ha, he, hmin, hM⟩ := hB
  have h2 := ha k
  have h3 := ha k'
  simp only at h2 h3
  rw [he] at tB
  have ⟨r1, r2, r3⟩ := tB.all H hF
  have ⟨m1, m2, m3⟩ := tB.min hM H hF
  cases s <;> cases s'
  · simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false] at m1 m2 m3 r1 r2 r3; omega
  · simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false] at m1 m2 m3 r1 r2 r3; omega
  · have h4 := r1 rfl
    have h5 := r2 rfl
    rw [← h4, h5] at tB
    have := hmin _ tB
    omega
  · simp only [reduceCtorEq, false_implies, true_implies, ne_eq, not_true_eq_false,
      not_false_eq_true, Bool.not_true, Bool.not_false] at m1 m2 m3 r1 r2 r3; omega

/-- The third points are in no band. -/
lemma solo_U {l : ZMod 3} (hl : neg l) :
    Solo a b c D g i neg (nxt a b c g i l) := by
  intro v hv hp
  rcases cut_W.1 hv with ⟨k, j, s, h0, hj, rfl⟩ | ⟨l', hl', rfl⟩
  · exact absurd hp.symm (no_U H hF xa xb xc T B hE hB h0 hj hl)
  · have ou : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hk a b c g i l) := ⟨_, rfl, rfl⟩
    have ov : On a b D ((nxt a b c g i l : G) : G ⧸ D) (hk a b c g i l') := ⟨_, rfl, hp⟩
    rcases t3 l l' with rfl | rfl | rfl
    · rfl
    · exact absurd (hk_inj H xb xc B (T (third3 H xb xc T B hl) ou (on3' H xb xc B l) ov
        (on3 H xb xc B _))) (t1 l).1.symm
    · exact absurd (hk_inj H xb xc B (T (third3 H xb xc T B hl) ou (on3 H xb xc B l) ov
        (on3'' H xb xc B _))) (t1 l).2.1.symm

/-- Each end of a band is in no other band. -/
lemma solo_pure {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j ≤ i k) :
    Solo a b c D g i neg (g k * (c * b) ^ j * W a b s) := by
  intro v hv hp
  rcases cut_W.1 hv with ⟨k', j', s', h0', hj', rfl⟩ | ⟨l', hl', rfl⟩
  · rcases t3 k k' with rfl | rfl | rfl
    · exact ex_same H xa xb xc T B h0' hj' h0 hj hp
    · exact (two_bands H hF xa xb xc T B hE hB rfl h0 hj h0' hj' hp.symm).elim
    · exact (two_bands H hF xa xb xc T B hE hB (t1 k).2.2.2.2 h0' hj' h0 hj hp).elim
  · exact absurd hp (no_U H hF xa xb xc T B hE hB h0 hj hl')

include I

/-- The two ends of each cut edge are on one cycle. -/
theorem heal3 {v : G} (hv : Cut a b c g i neg v) :
    Re a b c g i neg v (v * b) := by
  refine full_cut H I xa xb xc (B.cv3 H xb xc T) hv ?_ (H.pb _)
  rcases cut_W.1 hv with ⟨k, j, s, h0, hj, rfl⟩ | ⟨l, hl, rfl⟩
  · exact solo_pure H hF xa xb xc T B hE hB s h0 hj
  · exact solo_U H hF xa xb xc T B hE hB hl

/-- **All elements of a point off the points `P_k` are on one cycle.** -/
theorem full3 {x y : G} (hP : ∀ k, (x : G ⧸ D) ≠ g k)
    (h : (y : G ⧸ D) = x) : Re a b c g i neg x y :=
  full_heal H I xa xb xc (B.cv3 H xb xc T) hP
    (fun _ hv _ => heal3 H hF xa xb xc T B hE hB I hv) h

lemma to_succ3 (k : ZMod 3) :
    Re a b c g i neg (g k) (g (k + 1)) := by
  have C := B.cv3 H xb xc T
  have h1 := to_nxt H I xa xb xc C k
  by_cases h : neg k
  · rw [B.next' k h]
    exact (h1.trans (heal3 H hF xa xb xc T B hE hB I (Or.inr ⟨k, h, rfl⟩))).trans
      (step_a H I C (Or.inr ⟨_, Or.inr ⟨k, h, rfl⟩, Or.inr rfl⟩))
  · rwa [B.next k h]

/-- All points of the curve are on one cycle. -/
lemma curve3 (k l : ZMod 3) :
    Re a b c g i neg (g k) (nxt a b c g i l) := by
  refine .trans ?_ (to_nxt H I xa xb xc (B.cv3 H xb xc T) l)
  have h1 := to_succ3 H hF xa xb xc T B hE hB I k
  have h2 := to_succ3 H hF xa xb xc T B hE hB I (k + 1)
  rw [(t1 k).2.2.2.1] at h2
  rcases t3 k l with rfl | rfl | rfl
  exacts [.refl _, h1, h1.trans h2]

/-- Only the points of the curve are dirty. -/
lemma clean_pure {p : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) :
    ¬ Dirty a b c D g i neg p := by
  have off : ∀ {q r}, Bd a b c D g i q r → ¬ OnC a b c D g i neg q := by
    rintro q r ⟨k, h⟩ (⟨l, hl⟩ | ⟨l, hl, h2⟩)
    · exact BK3.notP H xb xc T B h l hl
    · obtain ⟨j, s, h0, hj, h1, -⟩ := h
      refine no_U H hF xa xb xc T B hE hB h0 hj hl (s := s) ?_
      rw [pt_W H, ← h1, h2]
  have uni : ∀ {q r r'}, Bd a b c D g i q r → Bd a b c D g i q r' → r' = r := by
    rintro q r r' ⟨k, h⟩ ⟨k', h'⟩
    have h1 := h
    have h1' := h'
    obtain ⟨j, s, h0, hj, e1, -⟩ := h
    obtain ⟨j', s', h0', hj', e1', -⟩ := h'
    have h2 := solo_pure H hF xa xb xc T B hE hB s h0 hj _
      (cut_W.2 (Or.inl ⟨k', j', s', h0', hj', rfl⟩)) (by rw [pt_W H, pt_W H, ← e1, ← e1'])
    have h3 := congrArg (hx a b) h2
    rw [hx_W H, hx_W H] at h3
    obtain ⟨rfl, -⟩ := ex_inj H xb xc T B h0' hj' hj h3
    exact BK3.uniq H xb xc T B h1' h1
  exact clean_iff.2 ⟨hp, fun q hq => ⟨off hq.symm, fun r hr => uni hq hr, fun r hr => uni hq.symm hr⟩⟩

/-- Each special vertex, except the split one, contains a dirty point, and the elements of a point
off the `P_k` are on one cycle. So there are few of them. -/
theorem card_sp' (hn : ∃ l, neg l) :
    Nat.card (Sp a b c D g i neg l₀ σ) ≤ {p | Dirty a b c D g i neg p}.ncard + 1 := by
  have C := B.cv3 H xb xc T
  have h1 : ∀ z : Sp a b c D g i neg l₀ σ, ∃ t : Option {p | Dirty a b c D g i neg p},
      match t with
      | none => z.1 = (cyl a b c g i neg (nxt a b c g i l₀), true)
      | some p => ∃ v : G, (v : G ⧸ D) = p.1 ∧ (∀ k, (v : G ⧸ D) ≠ g k) ∧
          z.1 = (cyl a b c g i neg v, false) := by
    rintro ⟨⟨C₀, β⟩, y, h1, h2⟩
    have hC₀ : C₀ = cyl a b c g i neg y := congrArg Prod.fst h2
    have hβ : β = spl a b c D g i neg l₀ σ y := congrArg Prod.snd h2
    subst hC₀
    cases β with
    | true =>
      exact ⟨none, Prod.ext (SimpleGraph.ConnectedComponent.sound (spl_true.1 hβ.symm).2.1) rfl⟩
    | false =>
      obtain ⟨v, hv, hvd, hvx⟩ := dirty_cut H I xa xb xc T B hn h1
      refine ⟨some ⟨_, hvd⟩, v, rfl, Cut.not_P H C hv, Prod.ext
        (SimpleGraph.ConnectedComponent.sound ?_) rfl⟩
      exact hvx.elim id fun h => h.trans (heal3 H hF xa xb xc T B hE hB I hv).symm
  choose t ht using h1
  have hinj : Function.Injective t := by
    intro z z' h
    have h2 := ht z
    have h3 := ht z'
    rw [← h] at h3
    refine Subtype.ext ?_
    rcases hp : t z with _ | p <;> rw [hp] at h2 h3
    · exact h2.trans h3.symm
    · obtain ⟨v, h4, h5, h6⟩ := h2
      obtain ⟨v', h4', -, h6'⟩ := h3
      rw [h6, h6']
      exact Prod.ext (SimpleGraph.ConnectedComponent.sound
        (full3 H hF xa xb xc T B hE hB I h5 (h4'.trans h4.symm))) rfl
  have h2 := Nat.card_le_card_of_injective t hinj
  rwa [Finite.card_option, Nat.card_coe_set_eq] at h2

end

end MixedLarge
