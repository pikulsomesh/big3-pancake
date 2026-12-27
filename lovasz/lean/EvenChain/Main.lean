import EvenChain.Clean
import ReflEvenCore.Main
import ReflEvenCore.Tree
import ReflDenseEven.Points

/-! `D ∩ aDa = {1, r}` for a reflection `r`, and a closed chain of three hexagons with a small even
turn: a Hamilton cycle. There is no condition on common neighbours. -/

namespace EvenChain

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure Od Uc Rx Ord Cy cy fre cy_iff Mg)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y n : ℕ}

/-- The curve of the chain. -/
lemma exists_rg [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (E : Reflection.Fl a b c D χ r n) (y0 : 0 < y) (ev : Even y) (nl : 20 * y + 10 ≤ n)
    (nh : n + 20 * y + 10 ≤ orderOf (c * b)) (hy : Pure a b c y)
    (nr : ∀ j, Od a b c y j → ¬ Od a b c y (y - j)) :
    ∃ g : ZMod 3 → G, Rg a b c D χ r n g y := by
  have tc : TC a b c y y y true true true := by
    refine ⟨y0, by omega, y0, by omega, y0, by omega, ?_⟩
    unfold Dense.Pure at hy
    rw [← hy, zpow_natCast]
    simp only [W, ite_true, pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨g, B⟩ := bas_of_tc H xa xb xc (α := fun _ => y) (e := fun _ => true) tc
  have e : (fun k : ZMod 3 => (fun _ : ZMod 3 => true) k = false) = fun _ => False := by
    funext k; simp
  rw [e] at B
  refine ⟨g, B, E, fun k => ?_, by obtain ⟨n, hn⟩ := ev; omega, ev, nl, nh, nr⟩
  have h : y - 1 + 1 = y := by omega
  rw [B.next k (by simp), nxt]
  simp only [h, W, ite_true, mul_assoc]

/-- **One cycle.** -/
theorem one_cycle [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (R : Rg a b c D χ r n g y) (hv : Even (Nat.card (G ⧸ D)))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hm : 10 ^ 32 * y ≤ orderOf (c * b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨S', Q, Z, M, hZ, z1, z2⟩ := exists_clean H I xa xb xc R
  have hodd := odd_cycles H I xa xb xc R hv
  have ch : ∀ w : Quotient Q, ∃ x : G, Ord a b c D g y (x : G ⧸ D) ∧
      Quotient.mk Q (cy a b c g y x) = w := by
    intro w
    induction w using Quotient.ind with | _ z => ?_
    obtain ⟨x, h1, h2⟩ := z2 z
    exact ⟨x, h1, (Quotient.sound h2).symm⟩
  choose rp rp1 rp2 using ch
  let bag : G ⧸ D → Quotient Q := fun p => Quotient.mk Q (cy a b c g y p.out)
  have ho : ∀ p : G ⧸ D, ((p.out : G) : G ⧸ D) = p := fun p => QuotientGroup.out_eq' p
  have hb : ∀ {x : G}, Ord a b c D g y (x : G ⧸ D) →
      bag (x : G ⧸ D) = Quotient.mk Q (cy a b c g y x) := fun {x} h => by
    simp only [bag]
    rw [cy_iff.2 (ord_full H I xa xb xc R h (ho _))]
  let X₀ : Finset (G ⧸ D) := Finset.univ.filter fun p => p ≠ (rp (bag p) : G)
  have hX : ∀ {p}, p ∉ X₀ ↔ p = (rp (bag p) : G) := fun {p} => by simp [X₀]
  have hXo : ∀ {p}, p ∉ X₀ → Ord a b c D g y p := fun {p} h => by
    rw [hX.1 h]; exact rp1 _
  have hrb : ∀ w, bag (rp w : G) = w := fun w => by rw [hb (rp1 w), rp2]
  have hXZ : X₀ ⊆ Z := by
    intro p hp
    by_contra h
    refine (hX.2 ?_) hp
    obtain ⟨h1, h2⟩ := z1 p.out (by rwa [ho])
    have h3 : Q (cy a b c g y p.out) (cy a b c g y (rp (bag p))) :=
      Quotient.exact (rp2 (bag p)).symm
    have h4 := ord_eq H xa xb xc R h1 (cy_iff.1 (h2 _ h3)).symm
    rw [h4, ho]
  have hXc := Finset.card_le_card hXZ
  have hV : Nat.card {p // p ∉ X₀} = Nat.card (Quotient Q) :=
    Nat.card_congr ⟨fun p => bag p.1, fun w => ⟨(rp w : G), hX.2 (by rw [hrb])⟩,
      fun p => Subtype.ext (hX.1 p.2).symm, fun w => hrb w⟩
  have hoQ : Odd (Nat.card (Quotient Q)) := by
    have h1 := M.cnt
    obtain ⟨n, hn⟩ := hodd
    change _ = Nat.card (Cy a b c g y) at h1
    exact ⟨n - S'.card, by change Nat.card (Cy a b c g y) = _ at hn; omega⟩
  have y2 := R.y2
  obtain ⟨S, s1, s2, s3⟩ := ReflEvenCore.tree_few (X₀ := X₀) H xb xc R.E hD (∅ : Finset ℕ)
    (fun _ _ => ((1 : G) : G ⧸ D)) (by simp) (by simp)
    (by rw [Finset.card_empty]; omega) (by rw [Finset.card_empty, hV]; exact hoQ)
  rw [Finset.card_empty, hV] at s2
  have h2 : JoinsV a b (fun x : G => bag (x : G ⧸ D)) S := by
    intro Q' hQ' w w'
    have := s3 (Q'.comap bag) hQ' (by simp) (rp w : G) (rp w' : G) (hX.2 (by rw [hrb]))
      (hX.2 (by rw [hrb]))
    change Q' (bag _) (bag _) at this
    rwa [hrb, hrb] at this
  have tr : ∀ s ∈ S, ∀ x : G, hx a b x = hx a b s → Ord a b c D g y (x : G ⧸ D) :=
    fun s hs x hx' => hXo (s1 s hs _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩))
  have hJ : JoinsV a b (cy a b c g y) (S ∪ S') := by
    refine ShortChains.joins_union (Quotient.mk Q) (fun w => cy a b c g y (rp w))
      (fun s hs => ⟨?_, ?_, ?_⟩)
      h2 fun Q' hQ' z => M.gen Q' hQ' _ _ (Quotient.exact (rp2 _).symm)
    · exact hb (tr s hs _ rfl)
    · exact hb (tr s hs _ (hx_a H _))
    · exact hb (tr s hs _ (by rw [hx_a H, hx_b H]))
  have : Fintype (Cy a b c g y) := Fintype.ofFinite _
  refine CoreLoop.one_cycle_of_tree H.toHex I
    (ShortChains.col0_valid H (R.cv H xb xc)) (v := cy a b c g y) (S := S ∪ S')
    (fun z => ?_) (fun x x' => cy_iff) (fun e he => ?_) hJ ?_
  · induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩
  · rcases Finset.mem_union.1 he with he | he
    · refine fre_of H xa xb xc R ?_
      rintro k ⟨x, e1, e2⟩
      exact (tr e he x e1).1 k e2
    · exact M.free e he
  · have h4 := M.cnt
    have h5 := Finset.card_union_le S S'
    rw [← Nat.card_eq_fintype_card]
    omega

/-- **A chain with a small even turn.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`; `D = ⟨b, c⟩`; `|bc|` may be even or odd. The group `D ∩ aDa` contains an element that
is not a power of `bc`, but no power of `bc` other than `1`. The relation `((cb)^z b a)³ = 1` holds for
all `z = j + tk`, and for an even `y > 0`. If `ty < |bc|` and `10³⁴ y ≤ |bc|`, then the Cayley graph has
a Hamilton cycle. There is no condition on common neighbours. -/
theorem hamilton_cycle_of_even_chain {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (h0 : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    {j t y : ℕ} (t0 : 0 < t) (hj : ∀ k : ℤ, ((c * b) ^ ((j : ℤ) + t * k) * (b * a)) ^ 3 = 1)
    (y0 : 0 < y) (hy : Even y) (hP : ((c * b) ^ y * (b * a)) ^ 3 = 1)
    (ht : t * y < orderOf (b * c)) (hm : 10 ^ 34 * y ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact HardCase.cycle_of_odd I ha hb hc hgen h3 hv
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hK : ∀ x, x ∈ (⊥ : Subgroup G) ↔ x ∈ Subgroup.zpowers (b * c) ∧
      a * x * a ∈ Subgroup.closure {b, c} := fun x =>
    ⟨fun h => by
      rw [Subgroup.mem_bot.1 h, mul_one, I.a2]; exact ⟨one_mem _, one_mem _⟩,
      fun h => Subgroup.mem_bot.2 (h0 x h.1 h.2)⟩
  by_cases h2 : (r * b) ^ 2 = 1
  · refine ReflDenseEven.hamilton_cycle_of_sq_mem ha hb hc hab hac hbc hgen h3 hr hrot har
      (K₀ := ⊥) hK ?_ ?_ (Subgroup.mem_bot.2 h2) ?_
    · rw [Subgroup.card_bot]; exact odd_one
    · rw [Subgroup.card_bot]; norm_num
    · rw [Subgroup.card_bot, Nat.div_one]; omega
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2,
      inv_eq_of_mul_eq_one_left I.c2]
  obtain ⟨n, E⟩ := Reflection.exists_fl H I xa xb xc hr hrot har h0 h2
  have hn := E.nm
  by_cases hs : 10 ^ 32 * min n (orderOf (b * c) - n) ≤ orderOf (b * c)
  · refine ReflEvenCore.hamilton_cycle_of_near_reflection ha hb hc hab hac hbc hgen h3 (K₀ := ⊥)
      hK (n := n) (by rw [← E.eq]; exact har) (by rw [← E.eq]; exact hrot) ?_ ?_
    · rw [Subgroup.card_bot, Nat.div_one]; omega
    · rw [Subgroup.card_bot, Nat.div_one]; exact hs
  rw [hcb] at ht hm hs
  -- the least even turn
  have hex : ∃ z : ℕ, 0 < z ∧ Even z ∧ Pure a b c z :=
    ⟨y, y0, hy, by unfold Dense.Pure; rw [zpow_natCast]; exact hP⟩
  obtain ⟨z0, z1, z2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ y := Nat.find_min' hex
    ⟨y0, hy, by unfold Dense.Pure; rw [zpow_natCast]; exact hP⟩
  have hmin : ∀ x < Nat.find hex, ¬ (0 < x ∧ Even x ∧ Pure a b c x) := fun x hx => Nat.find_min hex hx
  set z := Nat.find hex with hz
  obtain ⟨g, R⟩ := exists_rg (y := z) (n := n) H xa xb xc E z0 z1 (by omega) (by omega) z2
    (fun p h1 h2 => by
      have o2 : Odd (z - p) := Nat.not_even_iff_odd.1 fun h => hmin _ h2.2.1 ⟨h2.1, h, h2.2.2⟩
      refine no_ring_pure H xa xb xc E t0 hj h1.1 o2 h1.2.2 h2.2.2 ?_
        (lt_of_le_of_lt (Nat.mul_le_mul_left t (h1.2.1.le.trans hle)) ht)
      rw [Nat.add_sub_cancel' h1.2.1.le]; exact z2)
  have hD := card_dihedral I
  rw [hcb] at hD
  obtain ⟨col, k1, k2⟩ := one_cycle H I xa xb xc R hv hD (by omega)
  exact I.hamiltonian k1 k2

/-- **A Hamilton cycle or many points.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`; `D = ⟨b, c⟩`; `|bc| ≥ 10³⁵⁵` may be even or odd. The group `D ∩ aDa` contains an
element that is not a power of `bc`, but no power of `bc` other than `1`. Then the Cayley graph has a
Hamilton cycle, or the number of points (cosets of `D`) is at least `|bc|²/10⁵³¹`. -/
theorem hamilton_cycle_or_many_points {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (h0 : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm0 : 10 ^ 355 ≤ orderOf (b * c)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    orderOf (b * c) ^ 2 ≤ 10 ^ 531 * Nat.card (G ⧸ Subgroup.closure {b, c}) := by
  have hm1 : 10 ^ 64 ≤ orderOf (b * c) := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hm0
  rcases ReflDenseEven.hamilton_cycle_or_even_chain ha hb hc hab hac hbc hgen h3 hr hrot har h0 hm1 with
    h | ⟨y, y0, y1, hy, hP⟩ | h
  · exact Or.inl h
  · left
    rcases ReflDenseEven.hamilton_cycle_or_progression ha hb hc hab hac hbc hgen h3 hr hrot har h0 hm1
      with h | ⟨j, t, j0, jt, t1, hj⟩
    · exact h
    refine hamilton_cycle_of_even_chain ha hb hc hab hac hbc hgen h3 hr hrot har h0
      (lt_of_lt_of_le j0 jt) hj y0 hy hP ?_ ?_
    · refine lt_of_le_of_lt (Nat.mul_le_mul t1 y1) (lt_of_lt_of_le ?_ hm0)
      rw [show (10 : ℕ) ^ 355 = 10 ^ 5 * (10 ^ 175 * 10 ^ 175) by rw [← pow_add, ← pow_add],
        show 72 * 10 ^ 175 * (72 * 10 ^ 175) = 5184 * (10 ^ 175 * 10 ^ 175) by ring]
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    · refine (Nat.mul_le_mul_left _ y1).trans (le_trans ?_ hm0)
      rw [show (10 : ℕ) ^ 355 = 10 ^ 180 * 10 ^ 175 by rw [← pow_add], ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by norm_num)
  · exact Or.inr h

end EvenChain
