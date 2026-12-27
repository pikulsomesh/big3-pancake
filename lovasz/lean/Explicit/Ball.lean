import Explicit.Transfer

/-! Balls in `G` around the point `D`, measured by letters `a`: in a set of points of a small ball a
point is, for at most two triples, not the lowest point of the triple. This replaces the counting
of faces of a plane graph. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace Tiling

open Tits HardCase Finset
open Classical

universe u

variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m}
variable {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}

local notation "s0" => cs.simple 0
local notation "s1" => cs.simple 1
local notation "s2" => cs.simple 2

lemma Few.ofT {g : W} (hg : g ∈ T cs) : Few cs 1 g := by
  have ha : cs.simple 0 * cs.simple 0 = 1 := cs.simple_mul_simple_self 0
  have hb : cs.simple 1 * cs.simple 1 = 1 := cs.simple_mul_simple_self 1
  have h3 : (cs.simple 0 * cs.simple 1) ^ (3 : ℤ) = 1 := by
    simpa [triM] using cs.simple_mul_simple_pow 0 1
  have f : Few cs 1 (cs.simple 0 * cs.simple 1) := Few.s0'.mul Few.s1'
  have key : ∀ n : ℤ, Few cs 1 ((cs.simple 0 * cs.simple 1) ^ n) := by
    intro n
    obtain ⟨k, hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k - 1 := ⟨(n + 1) / 3, by omega⟩
    rcases hk with rfl | rfl | rfl
    · rw [zpow_mul, h3, one_zpow]; exact Few.one.mono (by omega)
    · rw [zpow_add, zpow_mul, h3, one_zpow, one_mul, zpow_one]; exact f
    · rw [zpow_sub, zpow_mul, h3, one_zpow, one_mul, zpow_one]; exact f.inv
  rw [T, mem_dihedral ha hb] at hg
  obtain ⟨n, rfl | rfl⟩ := hg
  · exact key n
  · exact (key n).mul Few.s1'

/-- At most two triples at a point have another point that is not higher. -/
lemma dn4 {w : W} : ∃ s : Finset W, s.card ≤ 4 ∧ ∀ d ∈ D cs,
    (ht cs (w * d * s0) ≤ ht cs w ∨ ht cs (w * (d * s1) * s0) ≤ ht cs w) → d ∈ s := by
  by_cases h : ∃ e ∈ D cs, ht cs (w * e * s0) ≤ ht cs w
  · obtain ⟨e, he, h1⟩ := h
    refine ⟨{e, e * s1, e * s2, e * s2 * s1}, card_le_four, fun d hd h2 => ?_⟩
    simp only [mem_insert, mem_singleton]
    rcases h2 with h2 | h2
    · rcases down cs he hd h1 h2 with rfl | rfl | rfl <;> simp
    · have := down cs he (mul_mem hd (bD cs)) h1 h2
      have e1 : d = d * s1 * s1 := by simp
      rcases this with h3 | h3 | h3 <;> rw [h3] at e1
      · exact Or.inr (Or.inl e1)
      · left; simpa using e1
      · exact Or.inr (Or.inr (Or.inr e1))
  · refine ⟨∅, by simp, fun d hd h2 => absurd ?_ h⟩
    rcases h2 with h2 | h2
    exacts [⟨d, hd, h2⟩, ⟨_, mul_mem hd (bD cs), h2⟩]

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

/-! ### Counting flags -/

/-- Points of triples, counted by flags. -/
lemma sum_flags {D : Subgroup G} (H : Pts a b c D) {Ω : Finset G} (h1 : ∀ g ∈ Ω, g * a ∈ Ω) (h2 : ∀ g ∈ Ω, g * b ∈ Ω)
    (R : Finset (G ⧸ D) → G ⧸ D → Prop) [∀ s, DecidablePred (R s)]
    [DecidablePred fun g : G => R (tri a b D g) (g : G ⧸ D)] :
    ∑ g ∈ Ω, ((tri a b D g).filter fun p => R (tri a b D g) p).card =
      3 * (Ω.filter fun g => R (tri a b D g) (g : G ⧸ D)).card := by
  have e : ∀ g, ((tri a b D g).filter fun p => R (tri a b D g) p).card =
      (if R (tri a b D g) (g : G ⧸ D) then 1 else 0) +
      (if R (tri a b D g) ((g * a : G) : G ⧸ D) then 1 else 0) +
      (if R (tri a b D g) ((g * b * a : G) : G ⧸ D) then 1 else 0) := by
    intro g
    rw [card_filter]
    conv_lhs => rw [show tri a b D g = {(g : G ⧸ D), ((g * a : G) : G ⧸ D), ((g * b * a : G) : G ⧸ D)} from rfl]
    rw [sum_insert (by simp [H.ne1 g, H.ne2 g]), sum_insert (by simp [H.ne3 g]), sum_singleton, ← add_assoc]
    congr
  have ia : ∀ g ∈ Ω, g * a * a = g := fun g _ => H.aa g
  have t2 : ∑ g ∈ Ω, (if R (tri a b D g) ((g * a : G) : G ⧸ D) then 1 else 0) =
      ∑ g ∈ Ω, (if R (tri a b D g) (g : G ⧸ D) then 1 else 0) := by
    refine sum_nbij' (· * a) (· * a) h1 h1 ia ia fun g _ => ?_
    simp only [H.tri_a]
  have t3 : ∑ g ∈ Ω, (if R (tri a b D g) ((g * b * a : G) : G ⧸ D) then 1 else 0) =
      ∑ g ∈ Ω, (if R (tri a b D g) (g : G ⧸ D) then 1 else 0) := by
    refine sum_nbij' (· * b * a) (· * a * b) (fun g hg => h1 _ (h2 _ hg)) (fun g hg => h2 _ (h1 _ hg))
      (fun g _ => ?_) (fun g _ => ?_) fun g _ => ?_
    · simp only [H.aa, H.bb]
    · simp only [H.aa, H.bb]
    · simp only [H.tri_a, H.tri_b]
  rw [sum_congr rfl fun g _ => e g, sum_add_distrib, sum_add_distrib, t2, t3, card_filter]
  ring

namespace Qu
open Ps
variable (S : Qu cs a b c π)
include S

lemma liftT {d : G} (hd : d ∈ Subgroup.closure {a, b}) : ∃ d' ∈ T cs, π d' = d := by
  have : Subgroup.closure {a, b} = (T cs).map π := by
    rw [T, MonoidHom.map_closure, Set.image_pair, S.πa, S.πb]
  rw [this] at hd; exact Subgroup.mem_map.1 hd

omit S in
/-- the points at distance at most `r` from `D` -/
noncomputable def _root_.Tiling.Ps.Ball (cs : CoxeterSystem (triM l m hl hm) W) (b c : G) (π : W →* G) (r : ℕ) :
    Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G)) :=
  univ.filter fun p => ∃ w, Few cs r w ∧ ((π w : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) = p

lemma mem_ball {r : ℕ} {g : G} : (g : G ⧸ 𝔻) ∈ Ball cs b c π r ↔ ∃ w, Few cs r w ∧ π w = g := by
  unfold Ball
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨d, hd, hd'⟩ := S.liftD (QuotientGroup.eq.1 h)
    exact ⟨w * d, hw.mul (Few.ofD hd), by rw [map_mul, hd']; group⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩

lemma ball_mono {r r' : ℕ} (h : r ≤ r') : Ball cs b c π r ⊆ Ball cs b c π r' := by
  intro p hp
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨w, hw, h1⟩ := S.mem_ball.1 hp
  exact S.mem_ball.2 ⟨w, hw.mono h, h1⟩

lemma tri_y (H : Pts a b c 𝔻) {g : G} {p : G ⧸ 𝔻} (hp : p ∈ tri a b 𝔻 g) :
    ∃ y ∈ Subgroup.closure {a, b}, ((g * y : G) : G ⧸ 𝔻) = p := by
  have ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have mb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  simp only [tri, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  exacts [⟨1, one_mem _, by simp⟩, ⟨a, ma, rfl⟩, ⟨b * a, mul_mem mb ma, by rw [← mul_assoc]⟩]

/-- A flag whose triple meets a ball has a lift that is good for the whole triple. -/
lemma lift_flag (H : Pts a b c 𝔻) {g : G} {r : ℕ} (h : ∃ p ∈ tri a b 𝔻 g, p ∈ Ball cs b c π r) :
    ∃ w, π w = g ∧ ∀ y ∈ T cs, Few cs (r + 1) (w * y) := by
  obtain ⟨p, hp, hB⟩ := h
  obtain ⟨y, hy, rfl⟩ := S.tri_y H hp
  obtain ⟨v, hv, hv'⟩ := S.mem_ball.1 hB
  obtain ⟨y', hy', rfl⟩ := S.liftT hy
  refine ⟨v * y'⁻¹, by rw [map_mul, map_inv, hv', mul_inv_cancel_right], fun z hz => ?_⟩
  rw [mul_assoc]; exact hv.mul (Few.ofT (mul_mem (inv_mem hy') hz))

lemma tri_ball (H : Pts a b c 𝔻) {g : G} {r : ℕ} (h : ∃ p ∈ tri a b 𝔻 g, p ∈ Ball cs b c π r)
    {q : G ⧸ 𝔻} (hq : q ∈ tri a b 𝔻 g) : q ∈ Ball cs b c π (r + 1) := by
  obtain ⟨w, hw, h1⟩ := S.lift_flag H h
  obtain ⟨y, hy, rfl⟩ := S.tri_y H hq
  obtain ⟨y', hy', rfl⟩ := S.liftT hy
  exact S.mem_ball.2 ⟨_, h1 _ hy', by rw [map_mul, hw]⟩

omit S in
/-- height of a point of a small ball -/
noncomputable def _root_.Tiling.Ps.Ht (cs : CoxeterSystem (triM l m hl hm) W) (b c : G) (π : W →* G) (r : ℕ)
    (p : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) : ℝ :=
  if h : ∃ w, Few cs r w ∧ ((π w : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) = p then
    ht cs h.choose else 0

lemma one_ball (r : ℕ) : ((1 : G) : G ⧸ 𝔻) ∈ Ball cs b c π r :=
  S.mem_ball.2 ⟨1, Few.one.mono (Nat.zero_le _), map_one _⟩

end Qu

namespace Qi
open Ps
variable (S : Qi cs a b c π R)
include S

/-- The lift of a point of a small ball is unique. -/
lemma lift_unique {r : ℕ} (hr : 2 * r ≤ R) {w w' : W} (hw : Few cs r w) (hw' : Few cs r w')
    (h : ((π w : G) : G ⧸ 𝔻) = (π w' : G)) : ∃ d ∈ D cs, w' = w * d := by
  obtain ⟨d, hd, hd'⟩ := S.liftD (QuotientGroup.eq.1 h)
  refine ⟨d, hd, S.inj' hw' (hw.mul (Few.ofD hd)) (by omega) ?_⟩
  rw [map_mul, hd']; group

lemma Ht_eq {r : ℕ} (hr : 2 * r ≤ R) {w : W} (hw : Few cs r w) :
    Ht cs b c π r (π w : G) = ht cs w := by
  have h : ∃ w', Few cs r w' ∧ ((π w' : G) : G ⧸ 𝔻) = (π w : G) := ⟨w, hw, rfl⟩
  rw [Ht, dite_eq_left h]
  obtain ⟨d, hd, hd'⟩ := S.lift_unique hr h.choose_spec.1 hw h.choose_spec.2
  conv_rhs => rw [hd']
  rw [ht_mul_D cs _ hd]

omit S in
/-- the lowest point of a set -/
noncomputable def _root_.Tiling.low (f : G ⧸ (Subgroup.closure {b, c} : Subgroup G) → ℝ)
    (s : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) : G ⧸ (Subgroup.closure {b, c} : Subgroup G) :=
  if h : s.Nonempty then (s.exists_min_image f h).choose else ((1 : G) : G ⧸ _)

omit S in
lemma low_spec (f : G ⧸ 𝔻 → ℝ) {s : Finset (G ⧸ 𝔻)} (h : s.Nonempty) :
    low f s ∈ s ∧ ∀ p ∈ s, f (low f s) ≤ f p := by
  unfold low; rw [dite_eq_left h]
  exact (s.exists_min_image f h).choose_spec

omit S in
/-- how many flags at a point may have a lower point on their triple -/
noncomputable def _root_.Tiling.bd (a b c : G) (p : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) : ℕ :=
  if p = ((1 : G) : G ⧸ _) then 0 else if p ∈ nbrs a (Subgroup.closure {b, c}) then 2 else 4

/-- **The count that replaces Euler's formula.** -/
theorem count (H : Pts a b c 𝔻) {r : ℕ} (hr : 2 * (r + 1) ≤ R) {C : Finset (G ⧸ 𝔻)}
    (hC : C ⊆ Ball cs b c π (r + 1)) {Ω : Finset G} (h1 : ∀ g ∈ Ω, g * a ∈ Ω) (h2 : ∀ g ∈ Ω, g * b ∈ Ω)
    (h3 : ∀ g ∈ Ω, ∃ p ∈ tri a b 𝔻 g, p ∈ Ball cs b c π r) :
    ∑ g ∈ Ω, (((tri a b 𝔻 g).filter fun p => p ∈ C).card - 1) ≤ 3 * ∑ p ∈ C, bd a b c p := by
  set f := Ht cs b c π (r + 1) with hf
  set R : Finset (G ⧸ 𝔻) → G ⧸ 𝔻 → Prop := fun s p => p ∈ C ∧ p ≠ low f (s.filter fun p => p ∈ C) with hR
  have e1 : ∀ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => p ∈ C).card - 1 =
      ((tri a b 𝔻 g).filter fun p => R (tri a b 𝔻 g) p).card := by
    intro g _
    have : ((tri a b 𝔻 g).filter fun p => R (tri a b 𝔻 g) p) =
        ((tri a b 𝔻 g).filter fun p => p ∈ C).erase (low f ((tri a b 𝔻 g).filter fun p => p ∈ C)) := by
      ext p; simp only [hR, mem_filter, mem_erase]; tauto
    rw [this]
    rcases eq_empty_or_nonempty ((tri a b 𝔻 g).filter fun p => p ∈ C) with h0 | h0
    · rw [h0]; simp
    · rw [card_erase_of_mem (low_spec f h0).1]
  rw [sum_congr rfl e1]
  have e0 : ∑ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => R (tri a b 𝔻 g) p).card =
      3 * (Ω.filter fun g => R (tri a b 𝔻 g) (g : G ⧸ 𝔻)).card := by convert sum_flags H h1 h2 R
  rw [e0]
  clear e0 e1
  refine Nat.mul_le_mul_left 3 ?_
  rw [card_eq_sum_card_fiberwise (f := fun g : G => (g : G ⧸ 𝔻)) (t := C)
    (fun g hg => (mem_filter.1 hg).2.1)]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨w, hw, rfl⟩ := S.mem_ball.1 (hC hp)
  -- what a counted flag looks like
  have key : ∀ g ∈ (Ω.filter fun g => R (tri a b 𝔻 g) (g : G ⧸ 𝔻)).filter
      (fun g : G => (g : G ⧸ 𝔻) = ((π w : G) : G ⧸ 𝔻)), ∃ d ∈ D cs, g = π (w * d) ∧
        (ht cs (w * d * s0) ≤ ht cs w ∨ ht cs (w * (d * s1) * s0) ≤ ht cs w) := by
    intro g hg
    obtain ⟨hg, hgp⟩ := mem_filter.1 hg
    obtain ⟨hg, hgC, hgl⟩ := mem_filter.1 hg
    obtain ⟨v, rfl, hv⟩ := S.lift_flag H (h3 g hg)
    have hv1 : Few cs (r + 1) v := by simpa using hv 1 (one_mem _)
    obtain ⟨d, hd, rfl⟩ := S.lift_unique hr hw hv1 hgp.symm
    refine ⟨d, hd, rfl, ?_⟩
    have hne : ((tri a b 𝔻 (π (w * d))).filter fun p => p ∈ C).Nonempty :=
      ⟨_, mem_filter.2 ⟨by simp [tri], hgC⟩⟩
    obtain ⟨l1, l2⟩ := low_spec f hne
    have l3 := l2 (π (w * d) : G) (mem_filter.2 ⟨by simp [tri], hgC⟩)
    rw [hf, S.Ht_eq hr hv1, ht_mul_D cs w hd, ← hf] at l3
    have l4 := (mem_filter.1 l1).1
    set q := low f ((tri a b 𝔻 (π (w * d))).filter fun p => p ∈ C)
    simp only [tri, mem_insert, mem_singleton] at l4
    rcases l4 with l4 | l4 | l4
    · exact absurd l4.symm hgl
    · left
      rw [l4, ← S.πa, ← map_mul, hf, S.Ht_eq hr (hv _ (aT cs))] at l3
      exact l3
    · right
      have l5 : π (w * d) * b * a = π (w * d * (s1 * s0)) := by simp [S.πa, S.πb, mul_assoc]
      rw [l4, l5, hf,
        S.Ht_eq hr (hv _ (mul_mem (bT cs) (aT cs)))] at l3
      simpa [mul_assoc] using l3
  have hk := kap_pos hl hm
  have hta : ∀ x ∈ D cs, ht cs (x * s0) = 1 + 2 * kap l m := fun x hx => by
    unfold ht; rw [ρ_mul, D0 cs hx, aq]; simp [q, e]
  -- a finite set that contains all the `d`
  have bound : ∀ n : ℕ, (∃ s : Finset W, s.card ≤ n ∧ ∀ d ∈ D cs,
      (ht cs (w * d * s0) ≤ ht cs w ∨ ht cs (w * (d * s1) * s0) ≤ ht cs w) → d ∈ s) →
      ((Ω.filter fun g => R (tri a b 𝔻 g) (g : G ⧸ 𝔻)).filter
      (fun g : G => (g : G ⧸ 𝔻) = ((π w : G) : G ⧸ 𝔻))).card ≤ n := by
    rintro n ⟨s, hs, h⟩
    refine (card_le_card (t := s.image fun d => π (w * d)) fun g hg => ?_).trans (card_image_le.trans hs)
    obtain ⟨d, hd, rfl, h'⟩ := key g hg
    exact mem_image_of_mem _ (h d hd h')
  unfold bd
  split_ifs with c1 c2
  · refine le_trans (le_of_eq (by congr)) (bound 0 ⟨∅, by simp, fun d hd h => ?_⟩)
    obtain ⟨x, hx, hx'⟩ := S.lift_unique hr (Few.one.mono (by omega)) hw (by rw [map_one]; exact c1.symm)
    rw [one_mul] at hx'
    subst hx'
    have h1 : ht cs w = 1 := by have := ht_mul_D cs 1 hx; rwa [one_mul, ht_one] at this
    rw [h1, hta _ (mul_mem hx hd), hta _ (mul_mem hx (mul_mem hd (bD cs)))] at h
    rcases h with h | h <;> linarith
  · obtain ⟨x, hx, hx'⟩ := c2
    obtain ⟨x, hxD, rfl⟩ := S.liftD hx
    obtain ⟨δ, hδ, rfl⟩ := S.lift_unique hr (((Few.ofD hxD).mul Few.s0').mono (by omega)) hw (by
      rw [map_mul, S.πa]; exact hx'.symm)
    refine le_trans (le_of_eq (by congr)) (bound 2 ⟨{δ⁻¹, δ⁻¹ * s1}, card_le_two, fun d hd h => ?_⟩)
    have hh : ∀ y ∈ D cs, ht cs (x * s0 * δ * y * s0) ≤ ht cs (x * s0 * δ) → δ * y = 1 ∨ δ * y = s1 := by
      intro y hy hle
      rw [ht_mul_D cs _ hδ, hta x hxD, show x * s0 * δ * y * s0 = x * (s0 * (δ * y) * s0) by group] at hle
      have : ht cs (x * (s0 * (δ * y) * s0)) = ht cs (s0 * (δ * y) * s0) := by
        unfold ht; rw [ρ_mul, D0 cs hxD]
      rw [this, ht_ada cs _ (mul_mem hδ hy)] at hle
      have hv : val cs (δ * y) ≤ 1 / 2 := by nlinarith
      rcases val_cases cs (mul_mem hδ hy) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h, val_c] at hv; linarith [(lam_ge hl).2]
      · linarith
    simp only [mem_insert, mem_singleton]
    rcases h with h | h
    · rcases hh d hd h with h | h
      · left; exact eq_inv_of_mul_eq_one_right h
      · right; rw [← h]; group
    · rcases hh (d * s1) (mul_mem hd (bD cs)) h with h | h
      · right
        have : d * s1 = δ⁻¹ := eq_inv_of_mul_eq_one_right h
        rw [← this]; simp
      · left
        rw [← mul_assoc] at h
        have := mul_eq_right.1 h
        exact eq_inv_of_mul_eq_one_right this
  · exact le_trans (le_of_eq (by congr)) (bound 4 dn4)

lemma bd_le (p : G ⧸ 𝔻) : bd a b c p ≤ 4 := by unfold bd; split_ifs <;> omega

/-! ### Growth of the balls -/

/-- `|Ball (r+1)| ≥ (m - 2) |Ball r|` for small `r`. -/
theorem growth (H : Pts a b c 𝔻) {r : ℕ} (hr : 2 * (r + 1) ≤ R) :
    Nat.card 𝔻 * (Ball cs b c π r).card ≤ 4 * (Ball cs b c π r).card + 2 * (Ball cs b c π (r + 1)).card := by
  set C := Ball cs b c π r with hC
  set C' := Ball cs b c π (r + 1) with hC'
  set Ω : Finset G := univ.filter fun g => ∃ p ∈ tri a b 𝔻 g, p ∈ C with hΩ
  have h1 : ∀ g ∈ Ω, g * a ∈ Ω := fun g hg => by
    simp only [hΩ, mem_filter, mem_univ, true_and, H.tri_a] at hg ⊢; exact hg
  have h2 : ∀ g ∈ Ω, g * b ∈ Ω := fun g hg => by
    simp only [hΩ, mem_filter, mem_univ, true_and, H.tri_b] at hg ⊢; exact hg
  have h3 : ∀ g ∈ Ω, ∃ p ∈ tri a b 𝔻 g, p ∈ C := fun g hg => (mem_filter.1 hg).2
  have k1 := S.count H hr (S.ball_mono (Nat.le_succ r)) h1 h2 h3
  have k2 := S.count H hr (subset_refl _) h1 h2 h3
  -- all three points are in the larger ball
  have e2 : ∀ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => p ∈ Ball cs b c π (r + 1)).card - 1 = 2 := fun g hg => by
    rw [filter_true_of_mem fun p hp => S.tri_ball H (h3 g hg) hp, H.tri_card]
  rw [sum_congr rfl e2, sum_const, smul_eq_mul] at k2
  have e1 : ∑ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => p ∈ C).card = 3 * (C.card * Nat.card 𝔻) := by
    refine Eq.trans (by convert sum_flags H h1 h2 fun _ p => p ∈ C) ?_
    congr 1
    have : (Ω.filter fun g : G => (g : G ⧸ 𝔻) ∈ C) = univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C := by
      ext g; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp, hΩ]
      exact fun h => ⟨_, by simp [tri], h⟩
    refine (congrArg card (Eq.trans (by congr) this)).trans ?_
    have h0 : ∀ g ∈ (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C), (g : G ⧸ 𝔻) ∈ C := fun g hg => (mem_filter.1 hg).2
    refine (card_eq_sum_card_fiberwise h0).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    have := Pts.card_fibre (D := 𝔻) (1 : G) p
    simp only [mul_one] at this
    rw [← this]; congr 1; ext g
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hp
  have e3 : ∑ g ∈ Ω, ((tri a b 𝔻 g).filter fun p => p ∈ C).card =
      ∑ g ∈ Ω, (((tri a b 𝔻 g).filter fun p => p ∈ C).card - 1) + Ω.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun g hg => (Nat.sub_add_cancel ?_).symm
    obtain ⟨p, hp, hp'⟩ := h3 g hg
    exact card_pos.2 ⟨p, mem_filter.2 ⟨hp, hp'⟩⟩
  have b1 : ∑ p ∈ C, bd a b c p ≤ C.card * 4 := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun p _ => S.bd_le p
  have b2 : ∑ p ∈ C', bd a b c p ≤ C'.card * 4 := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun p _ => S.bd_le p
  have k1' : ∑ g ∈ Ω, (((tri a b 𝔻 g).filter fun p => p ∈ C).card - 1) ≤ 3 * ∑ p ∈ C, bd a b c p := k1
  have k2' : Ω.card * 2 ≤ 3 * ∑ p ∈ C', bd a b c p := k2
  rw [mul_comm (Nat.card 𝔻)]
  omega

/-- The points `daD`, `d ∈ D`, are different. -/
lemma nb_inj (hR : 2 ≤ R) {d d' : G} (hd : d ∈ 𝔻) (hd' : d' ∈ 𝔻) (h : ((d * a : G) : G ⧸ 𝔻) = (d' * a : G)) :
    d = d' := by
  obtain ⟨x, hx, rfl⟩ := S.liftD hd
  obtain ⟨x', hx', rfl⟩ := S.liftD hd'
  obtain ⟨δ, hδ, h1⟩ := S.lift_unique (r := 1) (by omega) ((Few.ofD hx).mul Few.s0') ((Few.ofD hx').mul Few.s0')
    (by simpa [S.πa] using h)
  have h2 := fix_aD cs (mul_mem (inv_mem hx) hx') (by
    rw [show s0 * (x⁻¹ * x') * s0 = (x * s0)⁻¹ * (x' * s0) by simp [mul_assoc], h1, inv_mul_cancel_left]; exact hδ)
  rw [inv_mul_eq_one.1 h2]

/-- The points at distance at most 2, if all second steps outside of a small set `X` lead to different
points. -/
theorem ball_two_of (H : Pts a b c 𝔻) (hR : 4 ≤ R) {X : Finset G}
    (hX : ∀ y ∈ D cs, π y ∉ X → 1 / 2 < val cs y ∧ ∀ {d d' δ' : W}, d ∈ D cs → d' ∈ D cs → δ' ∈ D cs →
      (d * s0 * y * s0)⁻¹ * (d' * s0 * δ' * s0) ∈ D cs → d' = d ∧ δ' = y) :
    1 + Nat.card 𝔻 + Nat.card 𝔻 * (Nat.card 𝔻 - X.card) ≤ (Ball cs b c π 2).card := by
  set N := Nat.card 𝔻 with hN
  have mb : b ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have mc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  set DD : Finset G := univ.filter fun g => g ∈ 𝔻 with hDD
  have cD' : DD.card = N := by
    rw [hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set E := DD \ X with hE
  have cE : N - X.card ≤ E.card := by
    rw [hE]; refine le_trans ?_ (le_card_sdiff _ _); omega
  let f : G × G → G ⧸ 𝔻 := fun x => ((x.1 * a * x.2 * a : G) : G ⧸ 𝔻)
  let g : G → G ⧸ 𝔻 := fun x => ((x * a : G) : G ⧸ 𝔻)
  -- lifts
  have lE : ∀ x ∈ E, ∃ y ∈ D cs, π y = x ∧ π y ∉ X := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    obtain ⟨y, hy, rfl⟩ := S.liftD (mem_filter.1 hx1).2
    exact ⟨y, hy, rfl, hx2⟩
  have fw : ∀ {x y : W}, x ∈ D cs → y ∈ D cs → Few cs 2 (x * s0 * y * s0) := fun hx hy =>
    (((Few.ofD hx).mul Few.s0').mul (Few.ofD hy)).mul Few.s0'
  have hk := kap_pos hl hm
  have hh : ∀ {x y : W}, x ∈ D cs → y ∈ D cs → π y ∉ X → 1 + 2 * kap l m < ht cs (x * s0 * y * s0) := by
    intro x y hx hy hv
    have : ht cs (x * s0 * y * s0) = ht cs (s0 * y * s0) := by
      rw [show x * s0 * y * s0 = x * (s0 * y * s0) by group]; unfold ht; rw [ρ_mul, D0 cs hx]
    rw [this, ht_ada cs y hy]; nlinarith [(hX y hy hv).1]
  have hta : ∀ x ∈ D cs, ht cs (x * s0) = 1 + 2 * kap l m := fun x hx => by
    unfold ht; rw [ρ_mul, D0 cs hx, aq]; simp [q, e]
  have inj1 : Set.InjOn f (DD ×ˢ E : Finset (G × G)) := by
    rintro ⟨x, y⟩ h1 ⟨x', y'⟩ h2 h
    obtain ⟨hx, hy⟩ := mem_product.1 (mem_coe.1 h1)
    obtain ⟨hx', hy'⟩ := mem_product.1 (mem_coe.1 h2)
    simp only at hx hy hx' hy'
    obtain ⟨x, hxD, rfl⟩ := S.liftD (mem_filter.1 hx).2
    have hx := hxD
    obtain ⟨x', hx'D, rfl⟩ := S.liftD (mem_filter.1 hx').2
    have hx' := hx'D
    obtain ⟨y, hyD, rfl, hv⟩ := lE y hy
    have hy := hyD
    obtain ⟨y', hy'D, rfl, hv'⟩ := lE y' hy'
    have hy' := hy'D
    obtain ⟨d, hd, hd'⟩ := S.lift_unique (r := 2) (by omega) (fw hx hy) (fw hx' hy') (by
      simpa [f, S.πa] using h)
    obtain ⟨e1, e2⟩ := (hX y hy hv).2 hx hx' hy' (by rw [hd', inv_mul_cancel_left]; exact hd)
    rw [e1, e2]
  have inj2 : Set.InjOn g DD := fun x hx y hy h =>
    S.nb_inj (by omega) (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hy)).2 h
  have dis1 : Disjoint ((DD ×ˢ E).image f) (DD.image g) := by
    rw [disjoint_left]
    intro p h1 h2
    obtain ⟨⟨x, y⟩, h1', rfl⟩ := mem_image.1 h1
    obtain ⟨z, hz, h2⟩ := mem_image.1 h2
    obtain ⟨hx, hy⟩ := mem_product.1 h1'
    simp only at hx hy
    obtain ⟨x, hxD, rfl⟩ := S.liftD (mem_filter.1 hx).2
    have hx := hxD
    obtain ⟨z, hzD, rfl⟩ := S.liftD (mem_filter.1 hz).2
    have hz := hzD
    obtain ⟨y, hyD, rfl, hv⟩ := lE y hy
    have hy := hyD
    obtain ⟨d, hd, hd'⟩ := S.lift_unique (r := 2) (by omega) (((Few.ofD hz).mul Few.s0').mono (by omega))
      (fw hx hy) (by simpa [f, g, S.πa] using h2)
    have := hh hx hy hv
    rw [hd', ht_mul_D cs _ hd, hta z hz] at this
    exact lt_irrefl _ this
  have dis2 : ((1 : G) : G ⧸ 𝔻) ∉ (DD ×ˢ E).image f ∪ DD.image g := by
    intro h
    rcases mem_union.1 h with h | h
    · obtain ⟨⟨x, y⟩, h1, h2⟩ := mem_image.1 h
      obtain ⟨hx, hy⟩ := mem_product.1 h1
      simp only at hx hy
      obtain ⟨x, hxD, rfl⟩ := S.liftD (mem_filter.1 hx).2
      have hx := hxD
      obtain ⟨y, hyD, rfl, hv⟩ := lE y hy
      have hy := hyD
      obtain ⟨d, hd, hd'⟩ := S.lift_unique (r := 2) (by omega) (Few.one.mono (by omega))
        (fw hx hy) (by simpa [f, S.πa] using h2.symm)
      have := hh hx hy hv
      rw [hd', ht_mul_D cs _ hd, ht_one] at this
      linarith
    · obtain ⟨x, hx, h2⟩ := mem_image.1 h
      have h3 := QuotientGroup.eq.1 h2.symm
      rw [inv_one, one_mul] at h3
      exact H.a_notMem ((Subgroup.mul_mem_cancel_left _ (mem_filter.1 hx).2).1 h3)
  have sub : insert ((1 : G) : G ⧸ 𝔻) ((DD ×ˢ E).image f ∪ DD.image g) ⊆ Ball cs b c π 2 := by
    intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact S.one_ball 2
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨⟨x, y⟩, h1, rfl⟩ := mem_image.1 hp
      obtain ⟨hx, hy⟩ := mem_product.1 h1
      simp only at hx hy
      obtain ⟨x, hxD, rfl⟩ := S.liftD (mem_filter.1 hx).2
      have hx := hxD
      obtain ⟨y, hyD, rfl, hv⟩ := lE y hy
      have hy := hyD
      exact S.mem_ball.2 ⟨_, fw hx hy, by simp [S.πa]⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨x, hxD, rfl⟩ := S.liftD (mem_filter.1 hx).2
      have hx := hxD
      exact S.mem_ball.2 ⟨x * s0, ((Few.ofD hx).mul Few.s0').mono (by omega), by simp [S.πa]⟩
  have := card_le_card sub
  rw [card_insert_of_notMem dis2, card_union_of_disjoint dis1, card_image_of_injOn inj1,
    card_image_of_injOn inj2, card_product, cD'] at this
  have h6 := Nat.mul_le_mul_left N cE
  omega

/-- `|Ball 2| ≥ (|D| - 1)²` -/
theorem ball_two (H : Pts a b c 𝔻) (hR : 4 ≤ R) (h5 : 4 ≤ Nat.card 𝔻) :
    (Nat.card 𝔻 - 1) ^ 2 ≤ (Ball cs b c π 2).card := by
  refine le_trans ?_ (S.ball_two_of H hR (X := {1, b, c}) fun y hy hy' => ?_)
  · have h3 : ({1, b, c} : Finset G).card ≤ 3 := card_le_three
    obtain ⟨n, hn⟩ : ∃ n, Nat.card 𝔻 = n + 3 := ⟨Nat.card 𝔻 - 3, by omega⟩
    rw [hn]
    have h6 : (n + 3) * n ≤ (n + 3) * (n + 3 - ({1, b, c} : Finset G).card) := Nat.mul_le_mul_left _ (by omega)
    rw [show n + 3 - 1 = n + 2 by omega]
    nlinarith
  · simp only [mem_insert, mem_singleton, not_or] at hy'
    have h2 : 2 ≤ val cs y := by
      rcases val_cases cs hy with rfl | rfl | rfl | h
      · exact absurd (map_one π) hy'.1
      · exact absurd S.πb hy'.2.1
      · exact absurd S.πc hy'.2.2
      · exact h
    exact ⟨by linarith, fun hd hd' hδ' h => two_steps cs hd hd' hy hδ' h2 h⟩

/-- The exact number, if `|ac| ≥ 5`. -/
theorem ball_two' (H : Pts a b c 𝔻) (hR : 4 ≤ R) (h5 : 5 ≤ l) :
    1 + Nat.card 𝔻 + Nat.card 𝔻 * (Nat.card 𝔻 - 2) ≤ (Ball cs b c π 2).card := by
  refine le_trans ?_ (S.ball_two_of H hR (X := {1, b}) fun y hy hy' => ?_)
  · have h3 : ({1, b} : Finset G).card ≤ 2 := card_le_two
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · simp only [mem_insert, mem_singleton, not_or] at hy'
    have n1 : y ≠ 1 := fun h => hy'.1 (by rw [h, map_one])
    have n2 : y ≠ s1 := fun h => hy'.2 (by rw [h, S.πb])
    refine ⟨?_, fun hd hd' hδ' h => two_steps' cs h5 hd hd' hy hδ' n1 n2 h⟩
    rcases val_cases cs hy with h | h | h | h
    · exact absurd h n1
    · exact absurd h n2
    · rw [h, val_c]; linarith [(lam_ge hl).2]
    · linarith

end Qi

end Tiling
