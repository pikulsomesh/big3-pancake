import EvenSparse.LinMk

/-! The vertices without nice elements, and an untouched hexagon at such a vertex. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore Finset
open OddOverlap (Ker pull pull_up pull_same map_hexagon reach_mul)
open Reflection (BK Bd Cm Dirty Fl t2 u1 mem_of_map)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Dense (ColCommon)
open EvenRefl (RotN exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq

universe u

variable {G Q Q₀ : Type u} [Group G] [Group Q] [Group Q₀] [Fintype G] {a b c : G}
  {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q} {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ}
  {neg : ZMod 2 → Prop} {m : ℕ} {π₀ : G →* Q₀} {χ₀ : Q₀ →* ℤˣ} {ρ : G} {n : ℕ} {col : G → G}

/-- Translates under `⟨(cb)^m⟩` are on one of two vertices. -/
lemma Ctx.two_tr (T : Ctx a b c D χ m col) {κ : G} (hκ : κ ∈ Ker b c m) (z : G) :
    Quotient.mk T.setd (κ * z) = Quotient.mk T.setd z ∨
      Quotient.mk T.setd (κ * z) = Quotient.mk T.setd ((c * b) ^ (m : ℤ) * z) := by
  obtain ⟨k, rfl⟩ := T.ker_iff.1 hκ
  have key : ∀ κ ∈ Ker b c (2 * m), ∀ z, Quotient.mk T.setd (κ * z) = Quotient.mk T.setd z := fun κ hκ z =>
    (T.rel_iff.2 ⟨κ, hκ, .refl _⟩).symm
  by_cases h : k % 2 = 0
  · refine Or.inl (key _ (T.ker_iff.2 ⟨k / 2, ?_⟩) z)
    congr 1; push_cast
    rw [show (2 * m * (k / 2) : ℤ) = m * (2 * (k / 2)) by ring]; congr 1; omega
  · refine Or.inr ?_
    rw [show (c * b) ^ (m * k : ℤ) = (c * b) ^ (((2 * m : ℕ) : ℤ) * (k / 2)) * (c * b) ^ (m : ℤ) by
      rw [← zpow_add]; congr 1; push_cast
      rw [show (2 * m * (k / 2) + m : ℤ) = m * (2 * (k / 2) + 1) by ring]; congr 1; omega, mul_assoc]
    exact key _ (T.ker_iff.2 ⟨_, rfl⟩) _

/-- An element at `P_0` in the right place, or at a point next to `P_0` and `P_1`. -/
def Rep (A : Dat a b c D χ π χq g i neg m) (u : G) : Prop := π u = g 0 ∨
  ((∀ k, (π u : Q ⧸ D.map π) ≠ g k) ∧ ∀ k, Nb (π a) (D.map π) (g k : Q ⧸ D.map π) (π u : Q ⧸ D.map π))

variable (A : Dat a b c D χ π χq g i neg m)

section
variable [Fintype Q]

lemma spec_rep {v : Quotient A.ctx.setd} (hv : ¬ A.ctx.Outv v) :
    ∃ u, Quotient.mk A.ctx.setd u = v ∧ Rep A u := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective v
  obtain ⟨u', h1, h2⟩ := spec A.Hq A.Iq A.ya A.yb A.yc A.R (x := π x) fun y' hy' => by
    obtain ⟨y, rfl, h1⟩ := pull_up A.Iq A.vq A.I hy'
    by_contra h
    exact hv ⟨y, A.nice h, (A.ctx.rel_iff.2 ⟨1, one_mem _, by rw [one_mul]; exact h1⟩).symm⟩
  obtain ⟨u, rfl, h3⟩ := pull_up A.Iq A.vq A.I h1
  exact ⟨u, (A.ctx.rel_iff.2 ⟨1, one_mem _, by rw [one_mul]; exact h3⟩).symm, h2⟩

/-- The number of special vertices. -/
lemma card_spec {X : Finset (G ⧸ D)} (hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m A.col z) :
    Nat.card {v // ¬ A.ctx.Outv v} ≤ 2 * X.card := by
  have hf := fun v : {v // ¬ A.ctx.Outv v} => spec_rep A v.2
  choose u u1 u2 using hf
  have : Fintype {v // ¬ A.ctx.Outv v} := Fintype.ofFinite _
  let F : {v // ¬ A.ctx.Outv v} → G ⧸ D := fun v => (u v : G ⧸ D)
  have h1 : (univ.image F).card ≤ X.card := card_le_card fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    exact (hX _).2 fun h => v.2 ⟨u v, h, u1 v⟩
  have h2 := card_le_mul_card_image (f := F) univ 2 fun p hp => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    have : (univ.filter fun w => F w = F v).image Subtype.val ⊆
        {Quotient.mk A.ctx.setd (u v), Quotient.mk A.ctx.setd ((c * b) ^ (m : ℤ) * u v)} := by
      intro w' hw'
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hw'
      have hw := (mem_filter.1 hw).2
      have e : (π (u w) : Q ⧸ D.map π) = π (u v) := A.pt_iff.1 hw
      have hr : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable (π (u v)) (π (u w)) := by
        rcases u2 v with h3 | h3
        · rcases u2 w with h4 | h4
          · rw [h3, h4]
          · exact absurd (by rw [e, h3]) (h4.1 0)
        · exact full_off2 A.Hq A.Iq A.ya A.yb A.yc A.R h3.1 e
      obtain ⟨κ, hκ, h3⟩ := pull_same A.Iq A.vq A.I hr
      have h4 : Quotient.mk A.ctx.setd (κ * u v) = w.1 := by
        rw [← u1 w]; exact A.ctx.rel_iff.2 ⟨1, one_mem _, by rw [one_mul]; exact h3⟩
      rw [← h4]
      rcases A.ctx.two_tr (by rwa [A.hker] at hκ) (u v) with h5 | h5 <;> rw [h5] <;> simp
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card this).trans card_le_two
  rw [Nat.card_eq_fintype_card, ← card_univ]
  omega

end

variable [Fintype Q] [Fintype Q₀]

omit [Fintype G] in
/-- `a` and `b` do not both preserve the reflection. -/
lemma no_third [Fintype G] (B : Quo a b c D π₀ χ₀ ρ n) (hρ : ρ ∈ D) (x : G) :
    ((x * a * b * ρ * b * a : G) : G ⧸ D) ≠ x := fun h => by
  have hb := B.H.b_mem
  have h1 : a * (b * ρ * b) * a ∈ D := by
    have := QuotientGroup.eq.1 h.symm
    rwa [show x⁻¹ * (x * a * b * ρ * b * a) = a * (b * ρ * b) * a by group] at this
  have hr : (π₀ ρ : Q₀) ∈ D.map π₀ := Subgroup.mem_map_of_mem π₀ hρ
  have ho := orderOf_pos (π₀ c * π₀ b)
  rcases B.E.only (π₀ b * π₀ ρ * π₀ b) (mul_mem (mul_mem hb hr) hb)
    (by simpa only [map_mul] using Subgroup.mem_map_of_mem π₀ h1) with h2 | h2
  · have := congrArg χ₀ h2
    rw [map_mul, map_mul, B.xb, B.E.sg, map_one] at this
    exact absurd this (by decide)
  · have e1 : π₀ ρ * π₀ b = (π₀ c * π₀ b) ^ n := by rw [B.E.eq, mul_assoc, B.H.b2, mul_one]
    have e2 : (π₀ c * π₀ b) ^ (2 * n) = 1 := by
      rw [two_mul, pow_add, ← e1]
      calc π₀ ρ * π₀ b * (π₀ ρ * π₀ b) = π₀ ρ * (π₀ b * π₀ ρ * π₀ b) := by simp only [mul_assoc]
        _ = 1 := by rw [h2, B.E.sq]
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one e2
    have h3 := B.E.n0
    have h4 := B.E.nm
    have h5 := B.E.n2
    have k0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h] at hk; omega
    have k2 : k < 2 := by
      by_contra hcon
      have := Nat.mul_le_mul_left (orderOf (π₀ c * π₀ b)) (not_lt.1 hcon)
      omega
    obtain rfl : k = 1 := by omega
    omega

/-- The numbers of hexagons at `u` with two points on one vertex. -/
noncomputable def badN (A : Dat a b c D χ π χq g i neg m) (u : G) (J M : ℕ) : Finset ℕ :=
  (Finset.Ico (J + 2) M).filter fun j => Nice a b c D m A.col (u * (c * b) ^ j * a) ∧
    Nice a b c D m A.col (u * (c * b) ^ j * b * a) ∧
    Quotient.mk A.ctx.setd (u * (c * b) ^ j * a) = Quotient.mk A.ctx.setd (u * (c * b) ^ j * b * a)

lemma card_badN (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ) (hle : π.ker ≤ π₀.ker) {L : ℕ}
    (hL : ColCommon a D L) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    (hn : Num a b c D (orderOf (π₀ c * π₀ b))) {u : G} (hu : Rep A u) :
    (badN A u J (orderOf (π₀ c * π₀ b))).card ≤ 2 * L := by
  set M := orderOf (π₀ c * π₀ b) with hM
  have hy : ∀ k, ∃ y : G, π y = g k := fun k => A.hπ (g k)
  choose y hy using hy
  have hρ : ρ ∈ D := by
    obtain ⟨N, hN, -⟩ := P.eq
    rw [hN]; exact mul_mem (cb_D A.H N) A.H.b_mem
  -- `u` is next to the points `P_k` other than its own
  have lift : ∀ x z : G, Nb (π a) (D.map π) (π x : Q ⧸ D.map π) (π z : Q ⧸ D.map π) →
      Nb a D (x : G ⧸ D) (z : G ⧸ D) := by
    rintro x z ⟨w, w1, w2⟩
    obtain ⟨w, rfl⟩ := A.hπ w
    exact ⟨w, A.pt_iff.2 w1, A.pt_iff.2 (by rw [map_mul]; exact w2)⟩
  have hnb : ∀ k, ((y k : G) : G ⧸ D) ≠ u → Nb a D ((y k : G) : G ⧸ D) (u : G ⧸ D) := by
    intro k hk
    refine lift _ _ ?_
    rw [hy]
    rcases hu with h | h
    · rw [h]
      have hk' : k ≠ 0 := fun h' => hk (by rw [A.pt_iff, hy, h, h'])
      obtain ⟨z, z1, z2⟩ := adj_P A.Hq A.R k
      have : k + 1 = 0 := (by decide : ∀ k : ZMod 2, k ≠ 0 → k + 1 = 0) k hk'
      rw [this] at z2
      exact ⟨z, z1, z2⟩
    · exact h.2 k
  have hsub : (badN A u J M).image (fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D)) ⊆
      (univ : Finset (ZMod 2)).biUnion fun k => if Nb a D ((y k : G) : G ⧸ D) (u : G ⧸ D) then
        univ.filter fun r => Nb a D ((y k : G) : G ⧸ D) r ∧ Nb a D (u : G ⧸ D) r else ∅ := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hq
    obtain ⟨hj, n1, n2, h⟩ := mem_filter.1 hj
    have hj := mem_Ico.1 hj
    set e := u * (c * b) ^ j with he
    have eu : (e : G ⧸ D) = u := p_pow A.H _ _
    have hne : ((e * a : G) : G ⧸ D) ≠ (e * b * a : G) := A.H.ne3 e
    -- the band
    have h1 := (A.ctx.pts_eq n1 ((e * b * a : G) : G ⧸ D)).1 ⟨_, rfl, n2, h.symm⟩
    have h2 : BandPt a b c D m A.col ((e * a : G) : G ⧸ D) := by
      rw [← A.ctx.oth_eq]
      rcases h1 with h1 | h1
      · exact absurd h1.symm hne
      · rw [← h1]; exact hne.symm
    obtain ⟨x, Bx, h3⟩ := h2
    obtain ⟨ε, hε, h4⟩ := A.ctx.band_arc h3
    obtain ⟨κ, hκ, h5⟩ := A.ctx.rel_iff.1 h
    have h6 := A.ctx.arc_pt (Arc.closed A.ctx.rel Bx (A.ctx.sh2 hε h4 hκ) h5)
    have h7 : (((e * a : G) : G ⧸ D) = (x * a : G) ∧ ((e * b * a : G) : G ⧸ D) = (x * b * a : G)) ∨
        (((e * a : G) : G ⧸ D) = (x * b * a : G) ∧ ((e * b * a : G) : G ⧸ D) = (x * a : G)) := by
      rcases h6 with h6 | h6 | h6
      · rcases h3 with h3 | h3
        · exact absurd (h3.trans h6.symm) hne
        · exact Or.inr ⟨h3, h6⟩
      · rcases h3 with h3 | h3
        · exact Or.inl ⟨h3, h6⟩
        · exact absurd (h3.trans h6.symm) hne
      · exact absurd n2 (A.ctx.not_nice_x Bx h6)
    obtain ⟨k, hk⟩ := A.base Bx
    have hxk : (x : G ⧸ D) = y k := by rw [A.pt_iff, hk, hy]
    refine mem_biUnion.2 ⟨k, mem_univ _, ?_⟩
    by_cases hxu : (x : G ⧸ D) = u
    · -- impossible: the hexagon would contain `x`
      exfalso
      have r0 : ∀ z : G, (nb (π₀ a) (π₀ b) (π₀ z) false) = π₀ (z * a) ∧
          nb (π₀ a) (π₀ b) (π₀ z) true = π₀ (z * b * a) := fun z => by simp [nb]
      have h8 : hx (π₀ a) (π₀ b) (π₀ e) = hx (π₀ a) (π₀ b) (π₀ x) ∨
          hx (π₀ a) (π₀ b) (π₀ e) = hx (π₀ a) (π₀ b) (π₀ (x * a * b * ρ)) := by
        have := ReflDense.two_hx B.H B.E (x := π₀ x) (y := π₀ e) (by
          rw [(r0 e).1, (r0 e).2, (r0 x).1, (r0 x).2, ← B.pt_iff, ← B.pt_iff, ← B.pt_iff, ← B.pt_iff]
          exact h7)
        simpa only [map_mul] using this
      rcases h8 with h8 | h8
      · -- the exploded hexagon has a small number
        have hu0 : π u = g 0 := by
          rcases hu with h9 | h9
          · exact h9
          · exact absurd (by rw [← A.pt_iff.1 hxu, hk]) (h9.1 k)
        have h9 : InC (π b) (π c) g i (π x) := by
          have h9 := (Bx.d 0).1
          rw [mul_zero, zpow_zero, mul_one, A.pc (by simp)] at h9
          by_contra h10
          unfold col0 at h9
          rw [ite_eq_right h10] at h9
          split_ifs at h9
          exacts [A.Iq.bc h9, A.Iq.ac h9]
        obtain ⟨k', l, hl, h10⟩ := h9
        have hk' : k' = 0 := by
          refine A.R.inj _ _ ?_
          rw [← hu0, ← A.pt_iff.1 hxu]
          rcases h10 with h10 | h10 <;> rw [h10]
          · exact (p_pow A.Hq _ _).symm
          · rw [QuotientGroup.mk_mul_of_mem _ A.Hq.c_mem, p_pow A.Hq]
        subst hk'
        have hq : ∀ z w : G, π z = π w → π₀ z = π₀ w := fun z w hzw => by
          have : z * w⁻¹ ∈ π₀.ker := hle (by rw [MonoidHom.mem_ker, map_mul, map_inv, hzw, mul_inv_cancel])
          rw [MonoidHom.mem_ker, map_mul, map_inv] at this
          exact mul_inv_eq_one.1 this
        have i0 := hJ 0
        rcases h10 with h10 | h10
        · have h11 := hq x (u * (c * b) ^ l) (by rw [h10, map_mul, map_pow, map_mul, hu0])
          rw [h11, he, map_mul, map_mul, map_pow, map_pow, map_mul] at h8
          have := hx_num B.H B.xb B.xc (by omega) (by omega) h8
          omega
        · have h11 := hq x (u * (c * b) ^ (l + 1) * b) (by
            rw [h10, map_mul, map_mul, map_pow, map_mul, hu0, pow_b A.Hq])
          rw [h11, map_mul π₀ _ b, hx_b B.H, he, map_mul, map_mul, map_pow, map_pow, map_mul] at h8
          have := hx_num B.H B.xb B.xc (by omega) (by omega) h8
          omega
      · -- the second hexagon does not contain `x`
        have h9 := (B.legs (x * a * b * ρ) (x : G ⧸ D)).1 (by
          rw [← h8]
          exact (B.legs e _).2 ⟨e, Or.inl rfl, eu.trans hxu.symm⟩)
        have p1 : ((x * a * b * ρ : G) : G ⧸ D) = (x * a : G) := by
          rw [QuotientGroup.mk_mul_of_mem _ hρ, A.H.pb]
        obtain ⟨v, rfl | rfl | rfl, h10⟩ := h9
        · exact A.H.ne1 _ (h10.symm.trans p1)
        · refine A.H.ne2 x (h10.symm.trans ?_)
          obtain ⟨w, hw, -⟩ := P.hz
          have e : x * a * b * ρ * a = x * b * a * b * (a * ρ * a) := by
            rw [← br A.ctx.rel]
            simp only [mul_assoc]
            rw [← mul_assoc a a, A.H.a2, one_mul]
          rw [e, hw, QuotientGroup.mk_mul_of_mem _ (mul_mem (cb_D A.H _) hρ), A.H.pb]
        · exact no_third B hρ x h10
    · have h8 := hnb k (by rw [← hxk]; exact hxu)
      rw [ite_eq_left h8]
      refine mem_filter.2 ⟨mem_univ _, ?_, e, eu, rfl⟩
      rw [← hxk]
      rcases h3 with h3 | h3 <;> rw [h3]
      exacts [⟨x, rfl, rfl⟩, ⟨x * b, A.H.pb x, rfl⟩]
  have hinj : Set.InjOn (fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D)) (badN A u J M) := by
    intro j hj l hl h
    have h1 := (mem_Ico.1 (mem_filter.1 (mem_coe.1 hj)).1).2
    have h2 := (mem_Ico.1 (mem_filter.1 (mem_coe.1 hl)).1).2
    exact hn u j l false h1 h2 h
  rw [← card_image_of_injOn hinj]
  refine (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ L fun k _ => ?_).trans ?_))
  · split_ifs with h
    · exact common_card hL h
    · simp
  · rw [card_univ, ZMod.card, smul_eq_mul]

/-- **An untouched hexagon** at a special vertex. -/
lemma one_slot (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ) (hle : π.ker ≤ π₀.ker) {L : ℕ}
    (hL : ColCommon a D L) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    (hn : Num a b c D (orderOf (π₀ c * π₀ b))) (hM : orderOf (π₀ c * π₀ b) ≤ orderOf (π c * π b))
    {X : Finset (G ⧸ D)} (hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m A.col z)
    {v : Quotient A.ctx.setd} (hv : ¬ A.ctx.Outv v) (Y : Finset (G ⧸ D))
    (hm : 2 * (X.card + Y.card) + 2 * L + J + 2 < orderOf (π₀ c * π₀ b)) :
    ∃ e, Quotient.mk A.ctx.setd e = v ∧ (∀ x ∈ hexagon a b e, A.col x = a) ∧
      (∀ s, Nice a b c D m A.col (nb a b e s) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y) ∧
      Quotient.mk A.ctx.setd (nb a b e false) ≠ Quotient.mk A.ctx.setd (nb a b e true) := by
  obtain ⟨φ, hφ⟩ := exists_points (D := D) A.hπ A.hK
  obtain ⟨u, rfl, hu⟩ := spec_rep A hv
  have hY : ((X ∪ Y).image φ).card ≤ X.card + Y.card := card_image_le.trans (card_union_le _ _)
  have hB := card_badN A B P hle hL hJ hn hu
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := slot A.Hq A.Iq A.ya A.yb A.yc A.R (u := π u)
    (by rcases hu with h | h; exacts [Or.inl h, Or.inr h.1])
    ((num_map A.hπ A.hK).2 hn) hM hJ ((X ∪ Y).image φ) (fun k => by
      obtain ⟨y, hy⟩ := A.hπ (g k)
      refine mem_image.2 ⟨(y : G ⧸ D), mem_union_left _ ((hX y).2 (A.not_nice_P (k := k) (by rw [hy]))), ?_⟩
      rw [hφ, hy]) (badN A u J (orderOf (π₀ c * π₀ b))) (by omega)
  have em : π u * (π c * π b) ^ j = π (u * (c * b) ^ j) := by rw [map_mul, map_pow, map_mul]
  rw [em] at j4 j5 j6
  set e := u * (c * b) ^ j with he
  have h1 : ∀ s, ((nb a b e s : G) : G ⧸ D) ∉ X ∪ Y := fun s h => j4 s (by
    refine mem_image.2 ⟨_, h, ?_⟩
    rw [hφ]; congr 1; cases s <;> simp [nb])
  have h2 : ∀ s, Nice a b c D m A.col (nb a b e s) := fun s => by
    by_contra h
    exact h1 s (mem_union_left _ ((hX _).2 h))
  have h3 : ∀ x ∈ hexagon a b e, A.col x = a := fun x hx => by
    rw [A.pc (by simp)]; exact j6 _ (map_hexagon hx)
  have h4 : Quotient.mk A.ctx.setd (nb a b e false) ≠ Quotient.mk A.ctx.setd (nb a b e true) := fun h =>
    j3 (mem_filter.2 ⟨mem_Ico.2 ⟨j1, j2⟩, h2 false, h2 true, h⟩)
  obtain ⟨κ, hκ, h5⟩ := pull_same A.Iq A.vq A.I j5
  have h6 : Quotient.mk A.ctx.setd (κ * u) = Quotient.mk A.ctx.setd e :=
    A.ctx.rel_iff.2 ⟨1, one_mem _, by rw [one_mul]; exact h5⟩
  rw [A.hker] at hκ
  rcases A.ctx.two_tr hκ u with h7 | h7
  · exact ⟨e, h6.symm.trans h7, h3, fun s => ⟨h2 s, fun h => h1 s (mem_union_right _ h)⟩, h4⟩
  · set ζ := (c * b) ^ (m : ℤ) with hζ
    have en : ∀ s, nb a b (ζ * e) s = ζ * nb a b e s := fun s => by cases s <;> simp [nb, mul_assoc]
    have hz2 : ζ * ζ ∈ Ker b c (2 * m) := A.ctx.ker_iff.2 ⟨1, by
      rw [hζ, ← zpow_add]; congr 1; push_cast; ring⟩
    refine ⟨ζ * e, ?_, fun x hx => ?_, fun s => ?_, ?_⟩
    · rw [(A.ctx.zeta_iff (x := e) (y := ζ * u)).2 (h6.symm.trans h7), ← mul_assoc]
      exact (A.ctx.rel_iff.2 ⟨_, hz2, .refl _⟩).symm
    · have h8 : ζ⁻¹ * x ∈ hexagon a b e := by
        rw [mem_hexagon] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [mul_assoc, inv_mul_cancel_left, true_or, or_true]
      exact (A.ctx.inv _ (inv_mem A.ctx.zeta_mem) x).symm.trans (h3 _ h8)
    · rw [en, A.ctx.zeta_pt]
      exact ⟨A.ctx.nice_pt (h2 s) (A.ctx.zeta_pt _).symm, fun h => h1 s (mem_union_right _ h)⟩
    · rw [en, en]
      exact fun h => h4 (A.ctx.zeta_iff.1 h)

end EvenSparse
