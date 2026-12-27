import OddOrders.Cycles

/-! The number of cycles of the 2-factor of a curve, and its untouched hexagons (`ODD_ORDERS.md`). -/

namespace OddOrders

open HardCase PathTheorem CoreLoop
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

section
variable (H : Pts a b c D) (C : Curve a b c D χ L g i neg)
include H C

/-- The points: `P_k`, `U_k`, two for each exploded hexagon, and the outer points. -/
def ptsMap (q : (ZMod L ⊕ {k // neg k}) ⊕ ((Σ k, Fin (i k)) × Bool) ⊕
    {p : G ⧸ D // Outer a b c D g i neg p}) : G ⧸ D :=
  match q with
  | Sum.inl (Sum.inl k) => (g k : G ⧸ D)
  | Sum.inl (Sum.inr k) => (nxt a b c g i k.1 : G)
  | Sum.inr (Sum.inl q) => (nb a b (g q.1.1 * (c * b) ^ (q.1.2.1 + 1)) q.2 : G)
  | Sum.inr (Sum.inr p) => p.1

lemma ptsMap_bij : Function.Bijective (ptsMap (a := a) (b := b) (c := c) (D := D) (g := g) (i := i)
    (neg := neg)) := by
  have po : ∀ (q : Σ k, Fin (i k)) s,
      ¬ OnC a b c D g i neg (nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G) := fun q s =>
    pair_off H C (Nat.succ_pos _) q.2.2 s
  constructor
  · rintro ((k | ⟨k, hk⟩) | ⟨q, s⟩ | ⟨p, hp⟩) ((k' | ⟨k', hk'⟩) | ⟨q', s'⟩ | ⟨p', hp'⟩) h <;>
      simp only [ptsMap] at h
    · rw [C.inj _ _ h]
    · exact absurd h.symm (C.third _ _ hk')
    · exact absurd (Or.inl ⟨k, h.symm⟩) (po q' s')
    · exact absurd (Or.inl ⟨k, h.symm⟩) hp'.1
    · exact absurd h (C.third _ _ hk)
    · obtain rfl := C.third' _ _ hk hk' h; rfl
    · exact absurd (Or.inr ⟨k, hk, h.symm⟩) (po q' s')
    · exact absurd (Or.inr ⟨k, hk, h.symm⟩) hp'.1
    · exact absurd (Or.inl ⟨k', h⟩) (po q s)
    · exact absurd (Or.inr ⟨k', hk', h⟩) (po q s)
    · obtain ⟨k, j, hj⟩ := q
      obtain ⟨k', j', hj'⟩ := q'
      have t := C.turn k
      have t' := C.turn k'
      obtain ⟨rfl, h5⟩ := C.pairs k k' (j + 1) (j' + 1) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) s s' h
      obtain rfl : j = j' := by omega
      have : s = s' := by
        cases s <;> cases s' <;> simp only [nb] at h ⊢
        · exact absurd h (H.ne3 _)
        · exact absurd h.symm (H.ne3 _)
      rw [this]
    · exact absurd h.symm (hp'.2 q s)
    · exact absurd (Or.inl ⟨k', h⟩) hp.1
    · exact absurd (Or.inr ⟨k', hk', h⟩) hp.1
    · exact absurd h (hp.2 q' s')
    · subst h; rfl
  · intro p
    rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) p with
      (⟨k, h⟩ | ⟨k, hk, h⟩) | ⟨q, s, h⟩ | h
    exacts [⟨Sum.inl (Sum.inl k), h.symm⟩, ⟨Sum.inl (Sum.inr ⟨k, hk⟩), h.symm⟩,
      ⟨Sum.inr (Sum.inl (q, s)), h.symm⟩, ⟨Sum.inr (Sum.inr ⟨p, h⟩), rfl⟩]

/-- **The number of vertices**: `v + |Z| - t - ∑ i k`, where `t = L + (number of steps against the
direction)` is the number of points of the curve. With `Z = Unit` this is the number of cycles. -/
theorem card_ver [Finite G] {Z : Type} [Finite Z] :
    Nat.card (Ver a b c D g i neg Z) + L + Nat.card {k // neg k} + Nat.card (Σ k, Fin (i k)) =
      Nat.card (G ⧸ D) + Nat.card Z := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have h := Nat.card_congr (Equiv.ofBijective _ (ptsMap_bij H C))
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  rw [Nat.card_sum, Nat.card_sum]
  omega

omit H C in
lemma card_sigma [NeZero L] : Nat.card (Σ k, Fin (i k)) = ∑ k, i k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp

/-! ### Untouched hexagons -/

variable (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)

/-- A hexagon that meets the curve at most in the point of `e`, if at all, and that is not a
hexagon of the chain or an exploded one, is untouched. -/
lemma free_of {e : G} (h1 : ∀ s, ¬ OnC a b c D g i neg (nb a b e s : G))
    (h2 : ¬ InC b c g i e ∧ ¬ InC b c g i (e * b)) (h3 : ¬ Cut a b c g i neg e)
    (h3' : ¬ Cut a b c g i neg (e * b)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  intro x hx0
  rw [hx_iff H] at hx0
  have key : ∀ {x}, hx a b x = hx a b e → ¬ InC b c g i x := by
    intro x h0 h
    rcases hx_pts H h0 with (rfl | rfl) | ⟨s, hs⟩
    · exact h2.1 h
    · exact h2.2 h
    · exact h1 s (Or.inl (by rw [← hs]; exact InC.on H C h))
  refine col_a (key hx0) fun h => ?_
  obtain ⟨u, hu, h4, h5⟩ := InB.pt H C h
  have hu' : hx a b u = hx a b e := by
    rcases h5 with rfl | rfl
    · exact hx0
    · rwa [hx_b H] at hx0
  rcases Cut.cases H C hu with ⟨k, j, s, h0, hj, -, h6, -⟩ | ⟨k, hk, h6⟩
  · exact key (x := g k * (c * b) ^ j) (h6.symm.trans hu') ⟨k, j, hj, Or.inl rfl⟩
  · rcases hx_pts H hu' with (rfl | rfl) | ⟨s, hs⟩
    · exact h3 hu
    · exact h3' hu
    · exact h1 s (Or.inr ⟨k, hk, by rw [← hs, h6]⟩)

/-- **Hexagons without a point of the curve are untouched.** -/
theorem free_off {e : G} (h : ∀ x ∈ hexagon a b e, ¬ OnC a b c D g i neg (x : G ⧸ D)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  have hP : ∀ x ∈ hexagon a b e, ¬ InC b c g i x := fun x hx h' =>
    h x hx (Or.inl (InC.on H C h'))
  have h2 : e * b ∈ hexagon a b e := by rw [hx_iff H, hx_b H]
  have hc : ∀ u ∈ hexagon a b e, ¬ Cut a b c g i neg u := by
    intro u hu h'
    rcases Cut.cases H C h' with ⟨k, j, s, h0, hj, -, h6, -⟩ | ⟨k, hk, rfl⟩
    · rw [hx_iff H, h6, ← hx_iff H] at hu
      exact h _ hu (Or.inl ⟨k, p_pow H _ _⟩)
    · exact h _ hu (Or.inr ⟨k, hk, rfl⟩)
  refine free_of H C (fun s => h _ ?_) ⟨hP e (mem_hexagon_self e), hP _ h2⟩
    (hc e (mem_hexagon_self e)) (hc _ h2)
  rw [hx_iff H, hx_nb H]

variable [Finite G]
include xa xb xc

/-- **The hexagons at a third point `U_k`, other than the one of the chain, are untouched.** -/
theorem free_U {k : ZMod L} (hk : neg k) {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) :
    ∀ x ∈ hexagon a b (nxt a b c g i k * (c * b) ^ j), col0 a b c g i neg x = a := by
  have hc : ∀ u : G, Cut a b c g i neg u → (u : G ⧸ D) = nxt a b c g i k → u = nxt a b c g i k :=
    fun u hu h => Cut.unique H C hu (Or.inr ⟨k, hk, rfl⟩) h
  have hn : ∀ x : G, (x : G ⧸ D) = nxt a b c g i k → ¬ InC b c g i x := fun x hx h => by
    obtain ⟨l, hl⟩ := InC.on H C h
    exact C.third k l hk (hx.symm.trans hl)
  refine free_of H C (C.off' k j hk h0 hj) ⟨hn _ (p_pow H _ _), hn _ (by rw [H.pb, p_pow H])⟩
    (fun h => ?_) (fun h => ?_)
  · have := pow_inj (b := b) (c := c) (u := nxt a b c g i k) (l := 0) hj (by omega)
      (by rw [pow_zero, mul_one]; exact hc _ h (p_pow H _ _))
    omega
  · have h1 := hc _ h (by rw [H.pb, p_pow H])
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [pow_b H] at h1
    exact pow_ne_c xb xc (u := nxt a b c g i k) (v := nxt a b c g i k) rfl (j := 0) (l := l)
      (by rw [pow_zero, mul_one]; exact h1.symm)

/-- **The hexagons number `i k + 1 < j < m` at `P_k` are untouched.** -/
theorem free_P {k : ZMod L} {j : ℕ} (h0 : i k + 1 < j) (hj : j < orderOf (c * b)) :
    ∀ x ∈ hexagon a b (g k * (c * b) ^ j), col0 a b c g i neg x = a := by
  have hc : ∀ u : G, Cut a b c g i neg u → (u : G ⧸ D) ≠ g k := fun u hu =>
    Cut.not_P H C hu k
  have hk : ∀ {k' j' x}, (x = g k' * (c * b) ^ j' ∨ x = g k' * (c * b) ^ j' * c) →
      (x : G ⧸ D) = g k → k' = k := by
    intro k' j' x hx h
    refine C.inj _ _ ?_
    rw [← h]
    rcases hx with rfl | rfl <;> simp only [pc H, p_pow H]
  refine free_of H C (C.off k j (by omega) hj (by omega)) ⟨?_, ?_⟩
    (fun h => hc _ h (p_pow H _ _)) (fun h => hc _ h (by rw [H.pb, p_pow H]))
  · rintro ⟨k', j', hj', h⟩
    obtain rfl := hk h (p_pow H _ _)
    rcases h with h | h
    · have := pow_inj hj (by omega) h; omega
    · exact pow_ne_c xb xc rfl h
  · rintro ⟨k', j', hj', h⟩
    obtain rfl := hk h (by rw [H.pb, p_pow H])
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [pow_b H] at h
    rcases h with h | h
    · exact pow_ne_c xb xc rfl h.symm
    · have := pow_inj (by omega) (by omega) (mul_right_cancel h); omega

/-- `ver₁` on an element of an untouched hexagon is the vertex of its point. -/
theorem ver_free {Z : Type} (f : G ⧸ D → Z) (hac : a ≠ c) {x : G}
    (h : col0 a b c g i neg x = a) :
    (ver f x : Ver a b c D g i neg Z) = lab f (x : G ⧸ D) :=
  ver_not f fun h' => hac (by rw [← h, col_c H C (Inner.inC H h')])

end

/-! ### From trees to Hamilton cycles -/

/-- **An odd number of cycles.** -/
theorem hamilton_odd [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (C : Curve a b c D χ L g i neg) {S : Finset G}
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a)
    (h : JoinsV a b (ver₁ a b c D g i neg) S)
    (hS : 2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Unit)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have := Fintype.ofFinite (Ver a b c D g i neg Unit)
  rw [Nat.card_eq_fintype_card] at hS
  exact one_cycle_of_tree H.toHex I (col0_valid H C) (ver₁_surj H xa xb xc C)
    (ver₁_iff H I xa xb xc C) hfree h hS

/-- **An even number of cycles**, if there is a step against the direction. -/
theorem hamilton_even [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (C : Curve a b c D χ L g i neg) (hneg : ∃ k, neg k)
    {S : Finset G} (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a)
    (h : JoinsV a b (ver₂ a b c D g i neg) S)
    (hS : 2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Bool)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have := Fintype.ofFinite (Ver a b c D g i neg Bool)
  rw [Nat.card_eq_fintype_card] at hS
  exact (split H I xa xb xc C hneg hfree).one_cycle I (col0_valid H C) H.toHex
    (ver₂_surj H xa xb xc C hneg) (by simp) xa xb xc h hS

end OddOrders
