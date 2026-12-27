import OverlapDense.Leaf

/-! The ring case (`Dense.hamilton_cycle_of_short_ring`): the final 2-factor has an ear. -/

namespace OverlapDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns OddOverlap Dense
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- **Reduction to a tree**, as `Dense.exists_bags`, with a hexagon `e₀` of single points. -/
theorem ring_bags [Finite G] (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D) (R : Rg a b c D χ g y)
    {m : ℕ} (hm' : m ≤ orderOf (c * b)) (hm : 20000 * y + 5000 ≤ m)
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (G ⧸ D)) (bag : G ⧸ D → W) (e₀ : G),
      Bags a D X₀ bag m ∧ Odd (Nat.card W) ∧ Fit a b D X₀ bag e₀ ∧
      ∀ S : Finset G, e₀ ∈ S → (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) →
        (∀ e ∈ S, e ≠ e₀ → ∀ p ∈ tri a b D e,
          bag p ≠ bag (e₀ * a : G) ∧ bag p ≠ bag (e₀ * b * a : G)) →
        JoinsV a b (fun x : G => bag (x : G ⧸ D)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Ear a b c D col e₀ := by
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
  obtain ⟨e₀, he₀⟩ := exists_hex H R.hF Z (by omega)
  have hval := ShortChains.col0_valid H (R.B.cv3 H xb xc T)
  have circ : ∀ x : G, (x : G ⧸ D) ∈ tri a b D e₀ →
      Circle a D (col0 a b c g (fun _ => y - 1) (fun _ => False)) x := by
    intro x hx
    have h1 := (z1 x (he₀ _ hx)).1
    refine circle_col0 H h1.1 fun v hv => ?_
    obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc H xa xb xc T R hv
    exact h1.2 k j s h0 hj
  refine ⟨Quotient Q, inferInstance, X₀, bag, e₀, ⟨fun w => ⟨(rp w : G), hX.2 (by rw [hrb]), hrb w⟩,
    fun w => ?_, fun p _ => ?_, by omega, ?_⟩, ?_, ?_, ?_⟩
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
  · refine ⟨fun p hp h => he₀ p hp (hXZ h), fun p hp q hq h => ?_⟩
    rw [hX.1 fun h' => he₀ p hp (hXZ h'), h]; exact (hX.1 fun h' => he₀ q hq (hXZ h')).symm
  · intro S h0 h1 h1' h2 h3
    have tr : ∀ s ∈ S, ∀ x : G, hx a b x = hx a b s → Ord a b c D g y (x : G ⧸ D) :=
      fun s hs x hx' => hXo (h1 s hs _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩))
    have hJ : JoinsV a b (cy a b c g y) (S ∪ S') := by
      refine joins_union (Quotient.mk Q) (fun w => cy a b c g y (rp w)) (fun s hs => ⟨?_, ?_, ?_⟩)
        h2 fun Q' hQ' z => M.gen Q' hQ' _ _ (Quotient.exact (rp2 _).symm)
      · exact hb (tr s hs _ rfl)
      · exact hb (tr s hs _ (hx_a H _))
      · exact hb (tr s hs _ (by rw [hx_a H, hx_b H]))
    have : Fintype (Cy a b c g y) := Fintype.ofFinite _
    have hfree : ∀ e ∈ S ∪ S', fre a b c g y e := by
      intro e he
      rcases Finset.mem_union.1 he with he | he
      · refine fre_of H xa xb xc T R ?_
        rintro k ⟨x, e1, e2⟩
        exact (tr e he x e1).1 k e2
      · exact M.free e he
    obtain ⟨col, hcol⟩ := done_of_tree H.toHex I
      (ShortChains.col0_valid H (R.B.cv3 H xb xc T)) (v := cy a b c g y) (S := S ∪ S')
      (fun z => by
        induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩)
      (fun x x' => cy_iff) hfree hJ (by
        have h4 := M.cnt
        have h5 := Finset.card_union_le S S'
        rw [← Nat.card_eq_fintype_card]
        omega)
    refine ⟨col, hcol.ear H I (Finset.mem_union_left _ h0) (circ _ (by simp [tri]))
      (circ _ (by simp [tri])) fun e he hee x hx => ?_⟩
    have hpt : ∀ p ∈ tri a b D e₀, p ≠ (x : G ⧸ D) ∨ e ∈ S := by
      intro p hp
      by_contra hcon
      push Not at hcon
      obtain ⟨hpx, heS⟩ := hcon
      have heS' := (Finset.mem_union.1 he).resolve_left heS
      have hC := circ x (hpx ▸ hp)
      have hcy : ∀ t ∈ hexagon a b e, Q (cy a b c g y e) (cy a b c g y t) := by
        intro t hy
        obtain ⟨r1, r2⟩ := M.rel e heS'
        have hb : ∀ z ∈ hexagon a b e, cy a b c g y (z * b) = cy a b c g y z := fun z hz =>
          cy_iff.2 ((I.adj hval (by simp) z (by
            rw [M.free e heS' z hz]; exact I.ab.symm)).reachable).symm
        rcases mem_hexagon.1 hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Q.refl _
        · rw [hb _ (mem_hexagon.2 (by simp))]
        · exact r1
        · rw [hb _ (mem_hexagon.2 (by simp))]; exact r1
        · exact r2
        · rw [hb _ (mem_hexagon.2 (by simp))]; exact r2
      have h5 := (z1 x (hpx ▸ he₀ p hp)).2 _
        (Q.trans (Q.symm (hcy x hx)) (hcy _ (hexagon_a H.toHex hx)))
      exact H.ne1 x (hC.stay I H.b_mem H.c_mem hval (cy_iff.1 h5.symm))
    have key : ∀ p ∈ tri a b D e₀, (p = (e₀ * a : G) ∨ p = (e₀ * b * a : G)) → p ≠ (x : G ⧸ D) := by
      intro p hp hp'
      rcases hpt p hp with h | h
      · exact h
      · rintro rfl
        have h6 := h1' e h hee x ((mem_tri_hx H).2 ⟨x, (hx_iff H).1 hx, rfl⟩)
        exact hp'.elim (fun h7 => h6.1 (by rw [h7])) fun h7 => h6.2 (by rw [h7])
    exact ⟨key _ (by simp [tri]) (Or.inl rfl), key _ (by simp [tri]) (Or.inr rfl)⟩

/-- **A small even pure value**: a Hamilton cycle with an ear. -/
theorem ear_of_short_ring [Finite G] (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
    (T : Two a b D) (hodd : Odd (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D)))
    (y0 : 0 < y) (hy : Even y) (hP : Pure a b c y)
    (hmin : ∀ x : ℕ, 0 < x → x < y → Even x → ¬ Pure a b c x) (h1 : ¬ Pure a b c 1)
    (hM : ∀ x : ℕ, 0 < x → x < y → ¬ Mixed a b c x ∧ ¬ Mixed a b c (-x))
    (hm : 100000 * y ≤ orderOf (c * b)) : ∃ col e, Ear a b c D col e := by
  have := Fintype.ofFinite G
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have y2 : 2 ≤ y := by obtain ⟨n, hn⟩ := hy; omega
  obtain ⟨g, R⟩ := exists_rg H xa xb xc hF hodd y0 hy (by omega) hP hmin h1 hM
  obtain ⟨W, hW, X₀, bag, e, B, hoddW, A, k4⟩ :=
    ring_bags H I xa xb xc T R (m := orderOf (c * b) - 8000) (by omega) (by omega) hv
  have B' := A.bags H B (M := orderOf (c * b)) (by omega)
  have hcard : Nat.card D = 2 * orderOf (c * b) := by rw [H.D_eq, card_dihedral I, hcb]
  have hr := A.card_rest H
  obtain ⟨S, h4, h5, h6⟩ := BagTree.exists_tree H hF
    ⟨B'.surj, B'.four, B'.near, B'.small, B'.pairs⟩ hcard rfl (by omega)
    (by obtain ⟨n, hn⟩ := hoddW; exact ⟨n - 1, by omega⟩)
  obtain ⟨t1, t2, t3, t4⟩ := A.tree H (fun f hf => (h4 f hf).1) h5 h6.le
  obtain ⟨col, h7⟩ := k4 _ (Finset.mem_insert_self _ _) t1 t2 t3 t4
  exact ⟨col, e, h7⟩

end OverlapDense
