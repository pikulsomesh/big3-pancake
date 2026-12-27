import Dense.RingClean
import Dense.RingParity
import SmallTurns.Main

/-! A pure chain with a small least even value, and no mixed
chain with a smaller pair value. There is no condition on common neighbours. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- The curve of a pure chain. -/
lemma exists_rg [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (od : Odd (orderOf (c * b))) (y0 : 0 < y) (ev : Even y)
    (big : 4 * y + 4 ≤ orderOf (c * b)) (hy : Pure a b c y)
    (hmin : ∀ x : ℕ, 0 < x → x < y → Even x → ¬ Pure a b c x) (one : ¬ Pure a b c 1)
    (mix : ∀ x : ℕ, 0 < x → x < y → ¬ Mixed a b c x ∧ ¬ Mixed a b c (-x)) :
    ∃ g : ZMod 3 → G, Rg a b c D χ g y := by
  have tc : TC a b c y y y true true true := by
    refine ⟨y0, by omega, y0, by omega, y0, by omega, ?_⟩
    unfold Pure at hy
    rw [← hy, zpow_natCast]
    simp only [W, ite_true, pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨g, B⟩ := bas_of_tc H xa xb xc (α := fun _ => y) (e := fun _ => true) tc
  have e : (fun k : ZMod 3 => (fun _ : ZMod 3 => true) k = false) = fun _ => False := by
    funext k; simp
  rw [e] at B
  refine ⟨g, B, fun k => ?_, by obtain ⟨n, hn⟩ := ev; omega, ev, big, od, hF, hmin, one, mix⟩
  have h : y - 1 + 1 = y := by omega
  rw [B.next k (by simp), nxt]
  simp only [h, W, ite_true, mul_assoc]

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (R : Rg a b c D χ g y) [Finite G]
include H I xa xb xc T R

/-- **Reduction to a tree.** All points but a few are left, one for each class. -/
theorem exists_bags {m : ℕ} (hm' : m ≤ orderOf (c * b)) (hm : 20000 * y + 5000 ≤ m)
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W),
      Bags a D X₀ bag m ∧ Odd (Nat.card W) ∧
      ∀ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have := Fintype.ofFinite G
  obtain ⟨S', Q, Z, M, hZ, z1, z2⟩ := exists_clean H I xa xb xc T R (by omega)
  have hodd := odd_cycles H I xa xb xc T R hv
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
    rw [cy_iff.2 (ord_full H I xa xb xc T R h (ho _))]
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
    have h4 := ord_eq H xa xb xc T R h1 (rp1 (bag p)).1 (cy_iff.1 (h2 _ h3)).symm
    rw [h4, ho]
  have hXc := Finset.card_le_card hXZ
  refine ⟨Quotient Q, inferInstance, X₀, bag, ⟨fun w => ⟨(rp w : G), hX.2 (by rw [hrb]), hrb w⟩,
    fun w => ?_, fun p _ => ?_, by omega, ?_⟩, ?_, ?_⟩
  · refine (Set.ncard_le_ncard (t := {((rp w : G) : G ⧸ D)}) ?_ (Set.toFinite _)).trans
      (by rw [Set.ncard_singleton]; norm_num)
    rintro p ⟨h1, rfl⟩
    exact hX.1 h1
  · have h1 : {q | Nb a D p q ∧ (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)}.ncard ≤ X₀.card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro q ⟨-, h | ⟨r, h1, h2, h3⟩⟩
      · exact h
      · by_contra h
        refine h2 ?_
        rw [hX.1 h1, h3]; exact (hX.1 h).symm
    omega
  · have h1 : {s : (G ⧸ D) × (G ⧸ D) |
        s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2} = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
      exact h3 ((hX.1 h1).trans (h4 ▸ (hX.1 h2).symm))
    rw [h1, Set.ncard_empty]; omega
  · have h1 := M.cnt
    obtain ⟨n, hn⟩ := hodd
    change _ = Nat.card (Cy a b c g y) at h1
    exact ⟨n - S'.card, by change Nat.card (Cy a b c g y) = _ at hn; omega⟩
  · intro S h1 h2 h3
    have tr : ∀ s ∈ S, ∀ x : G, hx a b x = hx a b s → Ord a b c D g y (x : G ⧸ D) :=
      fun s hs x hx' => hXo (h1 s hs _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩))
    have hJ : JoinsV a b (cy a b c g y) (S ∪ S') := by
      refine joins_union (Quotient.mk Q) (fun w => cy a b c g y (rp w)) (fun s hs => ⟨?_, ?_, ?_⟩)
        h2 fun Q' hQ' z => M.gen Q' hQ' _ _ (Quotient.exact (rp2 _).symm)
      · exact hb (tr s hs _ rfl)
      · exact hb (tr s hs _ (hx_a H _))
      · exact hb (tr s hs _ (by rw [hx_a H, hx_b H]))
    have : Fintype (Cy a b c g y) := Fintype.ofFinite _
    refine CoreLoop.one_cycle_of_tree H.toHex I
      (ShortChains.col0_valid H (R.B.cv3 H xb xc T)) (v := cy a b c g y) (S := S ∪ S')
      (fun z => ?_) (fun x x' => cy_iff) (fun e he => ?_) hJ ?_
    · induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩
    · rcases Finset.mem_union.1 he with he | he
      · refine fre_of H xa xb xc T R ?_
        rintro k ⟨x, e1, e2⟩
        exact (tr e he x e1).1 k e2
      · exact M.free e he
    · have h4 := M.cnt
      have h5 := Finset.card_union_le S S'
      rw [← Nat.card_eq_fintype_card]
      omega

end

/-- **A small even pure value.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`, `D ∩ aDa = 1`, `|bc|` is odd and the number of
cosets of `D` is even. The number `y > 0` is the least even pure value, 1 is not a pure value, and no
mixed chain has a pair value `±x` with `0 < x < y`. If `100000 y ≤ |bc|`, then the Cayley graph has a
Hamilton cycle. There is no condition on common neighbours. -/
theorem hamilton_cycle_of_short_ring {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hodd : Odd (orderOf (b * c))) (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    {y : ℕ} (y0 : 0 < y) (hy : Even y) (hP : Pure a b c y)
    (hmin : ∀ x : ℕ, 0 < x → x < y → Even x → ¬ Pure a b c x) (h1 : ¬ Pure a b c 1)
    (hM : ∀ x : ℕ, 0 < x → x < y → ¬ Mixed a b c x ∧ ¬ Mixed a b c (-x))
    (hm : 100000 * y ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have hN := noChain_two (b := b) I.a2 I.a1 hF
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := fun h => hN [a] (by simp) (by simp)
    (by simpa using ⟨h, I.a1, I.ab⟩) (by simp [I.a2])
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have y2 : 2 ≤ y := by obtain ⟨n, hn⟩ := hy; omega
  have T : Two a b (Subgroup.closure {b, c}) := two_of_noChain H hN
  obtain ⟨g, R⟩ := exists_rg H xa xb xc hF (hcb ▸ hodd) y0 hy (by omega) hP hmin h1 hM
  obtain ⟨W, hW, X₀, bag, B, hoddW, k4⟩ :=
    exists_bags H I xa xb xc T R (m := orderOf (b * c)) hcb.le (by omega) hv
  obtain ⟨S, h4, h5, h6⟩ := BagTree.exists_tree_on_bags a b c ha hb hc hab hac hbc hgen h3 hF
    (by omega) X₀ bag ⟨B.surj, B.four, B.near, B.small, B.pairs⟩ hoddW
  obtain ⟨col, h7, h8⟩ := k4 S (fun e he => (h4 e he).1) h5 h6.le
  exact I.hamiltonian h7 h8

end Dense
