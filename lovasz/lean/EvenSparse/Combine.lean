import EvenSparse.Lifts
import EvenRefl.Combine

/-! From hexagons for the special cycles and a tree on the other vertices to one cycle. A vertex is a
union of cycles that is invariant under `K`; `pt x` is the vertex of `x` if `Out (pt x)`. A special cycle and its
translates under `K` get one hexagon if their number is odd, and two if it is even. -/

namespace EvenSparse

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Reflection OddOrders
open EvenRefl (RotN MulN)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {n : ℕ} {col : G → G}

/-- The elements of a hexagon. -/
lemma hex_form (H : Hex a b D) {e x : G} (hx : x ∈ hexagon a b e) :
    (x = e ∨ x = e * b) ∨ ∃ s, x = nb a b e s ∨ x = nb a b e s * b := by
  rw [mem_hexagon] at hx
  rcases hx with h | h | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨false, Or.inl rfl⟩
  · exact Or.inr ⟨false, Or.inr rfl⟩
  · exact Or.inr ⟨true, Or.inl rfl⟩
  · exact Or.inr ⟨true, Or.inr rfl⟩

/-- **One cycle.** `P` is the set of vertices, `T` is a set of hexagons, one at each `K`-orbit of special
cycles; `f false e = e`, and `f true e` is a second hexagon at a translate of the cycle of `e`. -/
theorem one_cycle [Fintype G] (O : RotN a b c n) (H : Pts a b c D) (I : Invs a b c)
    (h0 : Valid a b c col) (xb : χ b = -1) (xc : χ c = -1)
    (hinv : ∀ κ ∈ Ker b c n, ∀ x, col (κ * x) = col x)
    {P : Type u} [Finite P] {pt : G → P} (surj : Function.Surjective pt) {Out : P → Prop}
    (ptK : ∀ κ ∈ Ker b c n, ∀ x, pt (κ * x) = pt x)
    (ptR : ∀ x y, (fac a b c col).Reachable x y → pt x = pt y)
    (Rpt : ∀ x y, Out (pt x) → pt x = pt y → (fac a b c col).Reachable x y) (hne : ∃ p, Out p)
    {T : Finset G} {f : Bool → G → G} (hf : ∀ e, f false e = e)
    (hfree : ∀ e ∈ T, ∀ σ, ∀ x ∈ hexagon a b (f σ e), col x = a)
    (hin : ∀ e ∈ T, ¬ Out (pt e))
    (hout : ∀ e ∈ T, ∀ σ s, Out (pt (nb a b (f σ e) s)))
    (hround : ∀ e ∈ T, ∀ s, Round a b c n col (nb a b e s))
    (hsame : ∀ e ∈ T, ∃ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * f true e) e)
    (hcov : ∀ x : G, ¬ Out (pt x) → ∃ e ∈ T, ∃ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * e) x)
    (huniq : ∀ e ∈ T, ∀ e' ∈ T, ∀ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * e) e' → e = e')
    (hdis : ∀ e ∈ T, ∀ e' ∈ T, ∀ σ σ' s s', pt (nb a b (f σ e) s) = pt (nb a b (f σ' e') s') →
      e = e' ∧ σ = σ' ∧ s = s')
    (hodd : Odd (Nat.card (fac a b c col).ConnectedComponent))
    (htree : ∀ R ⊆ T ×ˢ (Finset.univ : Finset Bool), Odd (Nat.card {p // Out p} - R.card) →
      ∃ S : Finset G, (∀ e ∈ S, (∀ x ∈ hexagon a b e, col x = a) ∧
          Out (pt e) ∧ Out (pt (e * a)) ∧ Out (pt (e * b * a))) ∧
        2 * S.card + 1 = Nat.card {p // Out p} - R.card ∧
        ∀ Q : Setoid P, (∀ e ∈ S, Q (pt e) (pt (e * a)) ∧ Q (pt e) (pt (e * b * a))) →
          (∀ t ∈ R, Q (pt (nb a b (f t.2 t.1) false)) (pt (nb a b (f t.2 t.1) true))) →
          ∀ p q, Out p → Out q → Q p q) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  have hN := O.normal
  set F := fac a b c col with hF
  set K := Ker b c n with hK
  have mkK : ∀ κ ∈ K, ∀ x : G, pt (κ * x) = pt x := ptK
  have hRz : ∀ {x y : G}, F.Reachable x y → ∀ k ∈ K, F.Reachable (k * x) (k * y) :=
    fun h k hk => reach_mul (hinv k hk) h
  have stay : ∀ {x y : G}, Out (pt x) → F.Reachable x y → pt x = pt y := fun hx h =>
    ptR _ _ h
  have hb : ∀ {x : G}, col x = a → F.Reachable x (x * b) := fun {x} h1 =>
    (I.adj h0 (s := b) (by simp) x (by rw [h1]; exact I.ab.symm)).reachable
  have ptb : ∀ {e : G}, (∀ x ∈ hexagon a b e, col x = a) → ∀ s, pt (nb a b e s * b) = pt (nb a b e s) := by
    intro e he s
    refine (ptR _ _ (hb (he _ ?_))).symm
    cases s <;> exact mem_hexagon.2 (by simp [nb])
  have hex_cases : ∀ {e x : G}, (∀ x ∈ hexagon a b e, col x = a) → x ∈ hexagon a b e →
      (x = e ∨ x = e * b) ∨ ∃ s, pt x = pt (nb a b e s) := by
    intro e x he hx
    rcases hex_form H.toHex hx with h | ⟨s, rfl | rfl⟩
    exacts [Or.inl h, Or.inr ⟨s, rfl⟩, Or.inr ⟨s, ptb he s⟩]
  -- the lifts of the inner cycles
  have hL : ∀ e : G, ∃ (ζ : G) (γ : ℕ), e ∈ T → ζ ∈ K ∧ 0 < γ ∧
      (∀ i < γ, ∀ j < γ, F.Reachable (ζ ^ i * e) (ζ ^ j * e) → i = j) ∧
      (∀ κ ∈ K, ∃ i < γ, F.Reachable (κ * e) (ζ ^ i * e)) ∧
      ∀ g' ≤ γ, Odd g' → Lifts a b c col χ ζ e g' := by
    intro e
    by_cases he : e ∈ T
    · have o1 := hout e he false false
      have o2 := hout e he false true
      have n0 := hin e he
      have hb : ∀ x ∈ hexagon a b e, F.Reachable x (x * b) := fun x hx => by
        have h1 := hfree e he false x (by rw [hf]; exact hx)
        exact (I.adj h0 (s := b) (by simp) x (by rw [h1]; exact I.ab.symm)).reachable
      rw [hf] at o1 o2
      obtain ⟨ζ, hz, g, h1⟩ := exists_lifts O H I xb xc hinv (e := e)
        (by simpa only [hf] using hfree e he false) (hround e he false) (hround e he true)
        (fun κ hκ h => n0 (by rw [ptR _ _ h, ptK κ hκ]; exact o1))
        (fun κ hκ h => n0 (by rw [ptR _ _ h, ptK κ hκ]; exact o2))
        (fun κ hκ h => by
          have h1 := ptR _ _ h
          rw [ptK κ hκ] at h1
          have := (hdis e he e he false false false true (by rw [hf]; exact h1)).2.2
          exact absurd this (by simp)) hb
      exact ⟨ζ, g, fun _ => ⟨hz, h1⟩⟩
    · exact ⟨1, 0, fun h => absurd h he⟩
  choose ζ γ hL using hL
  have hzp : ∀ e ∈ T, ∀ i : ℕ, ζ e ^ i ∈ K := fun e he i => K.pow_mem (hL e he).1 i
  have hloc : ∀ x : G, ∃ (e : G) (i : ℕ), ¬ Out (pt x) → e ∈ T ∧ i < γ e ∧
      F.Reachable x (ζ e ^ i * e) := by
    intro x
    by_cases hx : Out (pt x)
    · exact ⟨1, 0, fun h => absurd hx h⟩
    · obtain ⟨e, he, κ, hκ, h1⟩ := hcov x hx
      obtain ⟨i, hi, h2⟩ := (hL e he).2.2.2.1 κ hκ
      exact ⟨e, i, fun _ => ⟨he, hi, h1.symm.trans h2⟩⟩
  choose ce ci hloc using hloc
  have inr : ∀ {x y : G}, F.Reachable x y → ¬ Out (pt x) → ¬ Out (pt y) := fun h hx hy =>
    hx (by rw [← stay hy h.symm]; exact hy)
  have locu : ∀ e ∈ T, ∀ i < γ e, ∀ x, F.Reachable x (ζ e ^ i * e) → ¬ Out (pt x) ∧ ce x = e ∧ ci x = i := by
    intro e he i hi x h
    have hx : ¬ Out (pt x) := inr h.symm (by rw [mkK _ (hzp e he i)]; exact hin e he)
    obtain ⟨h1, h2, h3⟩ := hloc x hx
    have h4 := h3.symm.trans h
    have h5 : ce x = e := by
      have := hRz h4 _ (K.inv_mem (hzp e he i))
      rw [inv_mul_cancel_left, ← mul_assoc] at this
      exact huniq _ h1 e he _ (K.mul_mem (K.inv_mem (hzp e he i)) (hzp _ h1 _)) this
    refine ⟨hx, h5, ?_⟩
    rw [h5] at h2 h4
    exact (hL e he).2.2.1 _ h2 _ hi h4
  -- the number of cycles
  let Ev : Finset G := T.filter fun e => Even (γ e)
  let R : Finset (G × Bool) := T.image (fun e => (e, false)) ∪ Ev.image fun e => (e, true)
  have hR : ∀ e σ, (e, σ) ∈ R ↔ e ∈ T ∧ (σ = true → Even (γ e)) := by
    intro e σ
    simp only [R, Ev, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    cases σ <;> simp
  have cR : R.card = T.card + Ev.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1,
      Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1]
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨e', -, h⟩ := Finset.mem_image.1 h2
    exact absurd (Prod.mk.inj h).2 (by simp)
  have hcount : Nat.card F.ConnectedComponent = Nat.card {p // Out p} + ∑ e ∈ T, γ e := by
    let Φ : {p // Out p} ⊕ (Σ e : T, Fin (γ e.1)) → F.ConnectedComponent := fun t => t.elim
      (fun p => F.connectedComponentMk (Function.surjInv surj p.1))
      fun q => F.connectedComponentMk (ζ q.1.1 ^ q.2.1 * q.1.1)
    have hΦ : Function.Bijective Φ := by
      have ho : ∀ p : P, pt (Function.surjInv surj p) = p := fun p => Function.surjInv_eq surj p
      constructor
      · rintro (p | q) (p' | q') h
        · have h1 := SimpleGraph.ConnectedComponent.exact h
          have := stay (by rw [ho]; exact p.2) h1
          rw [ho, ho] at this
          rw [Subtype.ext this]
        · have h1 := SimpleGraph.ConnectedComponent.exact h
          exact absurd (by rw [ho]; exact p.2) (locu _ q'.1.2 _ q'.2.2 _ h1).1
        · have h1 := SimpleGraph.ConnectedComponent.exact h
          exact absurd (by rw [ho]; exact p'.2) (locu _ q.1.2 _ q.2.2 _ h1.symm).1
        · have h1 := SimpleGraph.ConnectedComponent.exact h
          obtain ⟨-, h2, h3⟩ := locu _ q'.1.2 _ q'.2.2 _ h1
          obtain ⟨-, h4, h5⟩ := locu _ q.1.2 _ q.2.2 _ (.refl _)
          obtain ⟨⟨e, he⟩, ⟨i, hi⟩⟩ := q
          obtain ⟨⟨e', he'⟩, ⟨i', hi'⟩⟩ := q'
          simp only at h2 h3 h4 h5
          rw [h4] at h2; rw [h5] at h3
          subst h2; subst h3; rfl
      · intro C
        induction C using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
        by_cases hx : Out (pt x)
        · exact ⟨Sum.inl ⟨_, hx⟩, SimpleGraph.ConnectedComponent.sound
            (Rpt _ _ hx (ho _).symm).symm⟩
        · obtain ⟨h1, h2, h3⟩ := hloc x hx
          exact ⟨Sum.inr ⟨⟨_, h1⟩, ⟨_, h2⟩⟩, SimpleGraph.ConnectedComponent.sound h3.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_sum]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort T γ
  have hpar : Even ((∑ e ∈ T, γ e) + R.card) := by
    have : (∑ e ∈ T, γ e) + R.card = ∑ e ∈ T, (γ e + 1 + if Even (γ e) then 1 else 0) := by
      rw [cR, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_filter, add_assoc]
    rw [this]
    refine Finset.even_sum _ fun e _ => ?_
    split_ifs with h
    · rw [add_assoc]; exact h.add (by decide)
    · exact (Nat.not_even_iff_odd.1 h).add_odd odd_one
  -- outer points of the hexagons
  have cRO : R.card ≤ Nat.card {p // Out p} := by
    have hc : Nat.card {t // t ∈ R} = R.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← hc]
    refine Nat.card_le_card_of_injective (fun t : {t // t ∈ R} =>
      (⟨pt (nb a b (f t.1.2 t.1.1) false), hout _ ((hR _ _).1 t.2).1 _ _⟩ : {p // Out p})) ?_
    rintro ⟨⟨e, σ⟩, h1⟩ ⟨⟨e', σ'⟩, h2⟩ h
    obtain ⟨h3, h4, -⟩ := hdis e ((hR _ _).1 h1).1 e' ((hR _ _).1 h2).1 σ σ' false false
      (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext h3 h4)
  have hodd' : Odd (Nat.card {p // Out p} - R.card) := by
    rw [hcount] at hodd
    obtain ⟨x, hx⟩ := hodd
    obtain ⟨y, hy⟩ := hpar
    have : Nat.card {p // Out p} ≠ R.card ∨ True := Or.inr trivial
    rcases Nat.even_or_odd' (Nat.card {p // Out p} - R.card) with ⟨k, hk | hk⟩
    · omega
    · exact ⟨k, hk⟩
  obtain ⟨S, s1, s2, s3⟩ := htree R (fun t ht => Finset.mem_product.2
    ⟨((hR t.1 t.2).1 ht).1, Finset.mem_univ _⟩) hodd'
  -- the second hexagons
  let g : G → ℕ := fun e => if Even (γ e) then γ e - 1 else γ e
  have hg : ∀ e ∈ T, Odd (g e) ∧ g e ≤ γ e ∧ (¬ Even (γ e) → g e = γ e) ∧
      (Even (γ e) → g e + 1 = γ e) := by
    intro e he
    have h1 := (hL e he).2.1
    by_cases h : Even (γ e)
    · have h2 : g e = γ e - 1 := ite_eq_left h
      rw [h2]
      exact ⟨Nat.Even.sub_odd h1 h odd_one, by omega, fun h' => absurd h h', fun _ => by omega⟩
    · have h2 : g e = γ e := ite_eq_right h
      rw [h2]
      exact ⟨Nat.not_even_iff_odd.1 h, le_rfl, fun _ => rfl, fun h' => absurd h' h⟩
  have hs : ∀ e : G, ∃ e' : G, e ∈ T → Even (γ e) → F.Reachable e' (ζ e ^ (γ e - 1) * e) ∧
      ∃ κ ∈ K, e' = κ * f true e := by
    intro e
    by_cases he : e ∈ T
    · obtain ⟨κ, hκ, h1⟩ := hsame e he
      refine ⟨ζ e ^ (γ e - 1) * κ * f true e, fun _ _ => ⟨?_, _, K.mul_mem (hzp e he _) hκ, rfl⟩⟩
      rw [mul_assoc]; exact hRz h1 _ (hzp e he _)
    · exact ⟨1, fun h => absurd h he⟩
  choose f' hs using hs
  -- the vertices
  let V : Type u := {p // Out p} ⊕ {t // t ∈ R}
  have fV : Fintype V := Fintype.ofFinite _
  have cV : Fintype.card V = Nat.card {p // Out p} + R.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_sum]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsl : ∀ x : G, ¬ Out (pt x) → (ce x, decide (g (ce x) ≤ ci x)) ∈ R := by
    intro x hx
    obtain ⟨h1, h2, -⟩ := hloc x hx
    refine (hR _ _).2 ⟨h1, fun h => ?_⟩
    have h3 := of_decide_eq_true h
    by_contra h4
    rw [(hg _ h1).2.2.1 h4] at h3
    omega
  let v : G → V := fun x => if h : Out (pt x) then Sum.inl ⟨_, h⟩ else Sum.inr ⟨_, hsl x h⟩
  have vo : ∀ x : G, ∀ h : Out (pt x), v x = Sum.inl ⟨_, h⟩ := fun x h => dite_eq_left h
  have vi : ∀ x : G, ∀ h : ¬ Out (pt x), v x = Sum.inr ⟨_, hsl x h⟩ := fun x h => dite_eq_right h
  have veo : ∀ x y : G, Out (pt x) → (v x = v y ↔ pt x = pt y) := by
    intro x y hx
    rw [vo x hx]
    by_cases hy : Out (pt y)
    · rw [vo y hy]; exact ⟨fun h => congrArg Subtype.val (Sum.inl.inj h), fun h => by simp only [h]⟩
    · rw [vi y hy]; exact ⟨fun h => absurd h (by simp), fun h => absurd (h ▸ hx) hy⟩
  have vei : ∀ x y : G, ¬ Out (pt x) → (v x = v y ↔ ¬ Out (pt y) ∧ ce x = ce y ∧
      (g (ce x) ≤ ci x ↔ g (ce y) ≤ ci y)) := by
    intro x y hx
    rw [vi x hx]
    by_cases hy : Out (pt y)
    · rw [vo y hy]; exact ⟨fun h => absurd h (by simp), fun h => absurd hy h.1⟩
    · rw [vi y hy]
      constructor
      · intro h
        have h1 := Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))
        exact ⟨hy, h1.1, decide_eq_decide.1 h1.2⟩
      · rintro ⟨-, h1, h2⟩
        exact congrArg Sum.inr (Subtype.ext (Prod.ext h1 (decide_eq_decide.2 h2)))
  have vreach : ∀ x y, F.Reachable x y → v x = v y := by
    intro x y h
    by_cases hx : Out (pt x)
    · exact (veo x y hx).2 (stay hx h)
    · obtain ⟨h1, h2, h3⟩ := hloc x hx
      obtain ⟨k1, k2, k3⟩ := locu _ h1 _ h2 y (h.symm.trans h3)
      exact (vei x y hx).2 ⟨k1, k2.symm, by rw [k2, k3]⟩
  have ve : ∀ e ∈ T, ∀ i < g e, ∀ x, F.Reachable x (ζ e ^ i * e) → v x = v e := by
    intro e he i hi x h
    have hge := (hg e he).2.1
    obtain ⟨k1, k2, k3⟩ := locu e he i (by omega) x h
    obtain ⟨l1, l2, l3⟩ := locu e he 0 (hL e he).2.1 e (by rw [pow_zero, one_mul])
    refine (vei x e k1).2 ⟨l1, k2.trans l2.symm, ?_⟩
    rw [k2, k3, l2, l3]; omega
  have reb : ∀ e ∈ T, ∀ κ ∈ K, F.Reachable (κ * e) (κ * (e * b)) := by
    intro e he κ hκ
    refine hRz (I.adj h0 (s := b) (by simp) e ?_).reachable κ hκ
    have := hfree e he false e (by rw [hf]; exact mem_hexagon_self e)
    rw [this]; exact I.ab.symm
  have hcirc : ∀ x y : G, Out (pt x) → pt x = pt y → F.Reachable x y := fun x y hx h =>
    Rpt _ _ hx h
  have g1 : ∀ e ∈ T, 0 < g e := fun e he => (hg e he).1.pos
  have hfree' : ∀ e ∈ T, ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ e ^ i * e), col x = a := fun e he i =>
    (hL e he).2.2.2.2 1 (hL e he).2.1 (by decide) |>.free i
  have hfree0 : ∀ e ∈ T, ∀ x ∈ hexagon a b e, col x = a := fun e he => by
    simpa only [hf] using hfree e he false
  -- the points of the first hexagons
  have hout0 : ∀ e ∈ T, ∀ s, Out (pt (nb a b e s)) := fun e he s => by
    simpa only [hf] using hout e he false s
  have hdis0 : ∀ e ∈ T, ∀ e' ∈ T, ∀ s s', pt (nb a b e s) = pt (nb a b e' s') → e = e' :=
    fun e he e' he' s s' h => (hdis e he e' he' false false s s' (by simpa only [hf] using h)).1
  let T1 : Finset G := Ev.image f'
  have hT1 : ∀ e ∈ T1, ∃ e₀ ∈ T, Even (γ e₀) ∧ e = f' e₀ := by
    intro e he
    obtain ⟨e₀, h1, h2⟩ := Finset.mem_image.1 he
    exact ⟨e₀, (Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2, h2.symm⟩
  have ptf : ∀ e ∈ T, Even (γ e) → ∀ s, pt (nb a b (f' e) s) = pt (nb a b (f true e) s) := by
    intro e he h s
    obtain ⟨-, κ, hκ, h2⟩ := hs e he h
    rw [h2, show nb a b (κ * f true e) s = κ * nb a b (f true e) s by
      cases s <;> simp [nb, mul_assoc], mkK κ hκ]
  have M : MulN a b c χ ζ g col v (T ∪ T1 ∪ S) T := by
    refine ⟨h0, ?_, fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ he), ?_, vreach, ?_, ?_,
      fun e he => (hL e he).2.2.2.2 _ (hg e he).2.1 (hg e he).1, ?_, ?_, ?_, ?_⟩
    · rintro (⟨p, hp⟩ | ⟨⟨e, σ⟩, ht⟩)
      · obtain ⟨x, rfl⟩ := surj p
        exact ⟨x, vo x hp⟩
      · obtain ⟨he, h1⟩ := (hR _ _).1 ht
        have g0 := g1 e he
        obtain ⟨i, hi, h2⟩ : ∃ i < γ e, decide (g e ≤ i) = σ := by
          cases σ
          · exact ⟨0, (hL e he).2.1, decide_eq_false (by omega)⟩
          · have := (hg e he).2.2.2 (h1 rfl)
            exact ⟨γ e - 1, by omega, decide_eq_true (by omega)⟩
        obtain ⟨k1, k2, k3⟩ := locu e he i hi _ (.refl _)
        refine ⟨_, (vi _ k1).trans ?_⟩
        congr 1
        exact Subtype.ext (Prod.ext k2 (by change decide _ = σ; rw [k2, k3, h2]))
    · intro e he i hi x hx
      rcases hex_cases (hfree0 _ he) hx with (rfl | rfl) | ⟨s, hs⟩
      · exact ve _ he i hi _ (.refl _)
      · have k1 := ve _ he i hi _ (reb e he _ (hzp e he i)).symm
        have k2 := ve e he 0 (g1 e he) (e * b) (by
          have := reb e he 1 (one_mem _)
          rw [one_mul, one_mul] at this
          rw [pow_zero, one_mul]; exact this.symm)
        rw [k1, k2]
      · have := hout0 e he s
        rw [← hs] at this
        refine (veo _ _ ?_).2 (mkK _ (hzp e he i) x)
        rw [mkK _ (hzp e he i)]; exact this
    · intro x y hxy hx
      by_cases ho : Out (pt x)
      · exact hcirc x y ho ((veo x y ho).1 hxy)
      · obtain ⟨k1, k2, k3⟩ := (vei x y ho).1 hxy
        obtain ⟨h1, h2, h3⟩ := hloc x ho
        obtain ⟨l1, l2, l3⟩ := hloc y k1
        have hgx : g (ce x) ≤ ci x := by
          by_contra h
          exact hx _ h1 (ve _ h1 _ (by omega) x h3)
        have hgy := k3.1 hgx
        rw [← k2] at hgy l2 l3
        have hEv : Even (γ (ce x)) := by
          by_contra h
          have := (hg _ h1).2.2.1 h
          omega
        have h4 := (hg _ h1).2.2.2 hEv
        rw [show ci x = ci y by omega] at h3
        exact h3.trans l3.symm
    · intro e he x hx
      obtain ⟨l1, l2, l3⟩ := locu e he 0 (hL e he).2.1 e (by rw [pow_zero, one_mul])
      obtain ⟨k1, k2, k3⟩ := (vei e x l1).1 hx.symm
      obtain ⟨h1, h2, h3⟩ := hloc x k1
      rw [l2] at k2
      rw [l2, l3, ← k2] at k3
      rw [← k2] at h3
      have := g1 e he
      exact ⟨ci x, by omega, h3⟩
    · intro e he e' he' hne x hx i y hy
      -- the vertex of `y`
      have hy' : (∃ z, F.Reachable y (z * e') ∧ z ∈ K) ∨ ∃ s, (pt y) = pt (nb a b e' s) := by
        rcases hex_cases (hfree' _ he' _) hy with (rfl | rfl) | ⟨s, h⟩
        · exact Or.inl ⟨_, .refl _, hzp e' he' i⟩
        · refine Or.inl ⟨_, ?_, hzp e' he' i⟩
          rw [mul_assoc]; exact (reb e' he' _ (hzp e' he' i)).symm
        · refine Or.inr ⟨s, h.trans ?_⟩
          rw [show nb a b (ζ e' ^ i * e') s = ζ e' ^ i * nb a b e' s by
            cases s <;> simp [nb, mul_assoc], mkK _ (hzp e' he' i)]
      have hx' : F.Reachable x e ∨ ∃ s, (pt x) = pt (nb a b e s) := by
        rcases hex_cases (hfree0 _ he) hx with (rfl | rfl) | h
        · exact Or.inl (.refl _)
        · have := reb e he 1 (one_mem _)
          rw [one_mul, one_mul] at this
          exact Or.inl this.symm
        · exact Or.inr h
      intro hxy
      rcases hx' with hx' | ⟨s, hx'⟩
      · obtain ⟨l1, l2, -⟩ := locu e he 0 (hL e he).2.1 x (by rwa [pow_zero, one_mul])
        obtain ⟨k1, k2, -⟩ := (vei x y l1).1 hxy
        rcases hy' with ⟨z, h1, h2⟩ | ⟨s, h1⟩
        · obtain ⟨j, hj, h3⟩ := (hL e' he').2.2.2.1 z h2
          have := (locu e' he' j hj y (h1.trans h3)).2.1
          exact hne (l2.symm.trans (k2.trans this))
        · exact k1 (by rw [h1]; exact hout0 e' he' s)
      · have ho : Out (pt x) := by rw [hx']; exact hout0 e he s
        have h1 := (veo x y ho).1 hxy
        rcases hy' with ⟨z, h2, h3⟩ | ⟨s', h2⟩
        · have := stay (by rw [← h1]; exact ho) h2
          rw [mkK z h3] at this
          exact hin e' he' (by rw [← this, ← h1]; exact ho)
        · exact hne (hdis0 e he e' he' s s' (by rw [← hx', h1, h2]))
    · intro e he x hx
      rcases Finset.mem_union.1 he with he | he
      · rcases Finset.mem_union.1 he with he | he
        · exact hfree e he false x (by rwa [hf])
        · obtain ⟨e₀, h1, h2, rfl⟩ := hT1 e he
          obtain ⟨-, κ, hκ, h3⟩ := hs e₀ h1 h2
          have h4 : κ⁻¹ * x ∈ hexagon a b (f true e₀) := by
            rw [h3] at hx
            rw [mem_hexagon] at hx ⊢
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [mul_assoc, inv_mul_cancel_left, true_or, or_true]
          rw [← hfree e₀ h1 true _ h4, hinv _ (K.inv_mem hκ)]
      · exact (s1 e he).1 x hx
    · intro Q hQ
      obtain ⟨p₀, hp₀⟩ := hne
      let φ : P → V := fun p => if h : Out p then Sum.inl ⟨p, h⟩ else Sum.inl ⟨p₀, hp₀⟩
      have hφ : ∀ x : G, Out (pt x) → φ (pt x) = v x := fun x h => (dite_eq_left h).trans (vo x h).symm
      have tr : ∀ e ∈ S, Out (pt e) ∧ Out (pt (e * a)) ∧ Out (pt (e * b * a)) :=
        fun e he => (s1 e he).2
      -- a slot and its two points
      have hsv : ∀ t : {t // t ∈ R}, ∀ s, Q (Sum.inr t) (φ (pt (nb a b (f t.1.2 t.1.1) s))) := by
        rintro ⟨⟨e, σ⟩, ht⟩ s
        obtain ⟨he, h1⟩ := (hR _ _).1 ht
        rw [hφ _ (hout e he σ s)]
        have hge := (hg e he).2
        cases σ
        · have h2 : v e = Sum.inr ⟨(e, false), ht⟩ := by
            obtain ⟨l1, l2, l3⟩ := locu e he 0 (hL e he).2.1 e (by rw [pow_zero, one_mul])
            rw [vi e l1]; congr 1
            refine Subtype.ext (Prod.ext l2 ?_)
            change decide _ = false
            have := g1 e he
            rw [l2, l3]; exact decide_eq_false (by omega)
          have h3 := hQ e (Finset.mem_union_left _ (Finset.mem_union_left _ he))
          rw [← h2, hf]
          cases s
          exacts [h3.1, h3.2]
        · have hEv := h1 rfl
          have h4 := hge.2.2 hEv
          obtain ⟨h5, -⟩ := hs e he hEv
          have h2 : v (f' e) = Sum.inr ⟨(e, true), ht⟩ := by
            obtain ⟨l1, l2, l3⟩ := locu e he (γ e - 1) (by omega) _ h5
            rw [vi _ l1]; congr 1
            refine Subtype.ext (Prod.ext l2 ?_)
            change decide _ = true
            rw [l2, l3]; exact decide_eq_true (by omega)
          have h3 := hQ (f' e) (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨he, hEv⟩))))
          have h6 : v (nb a b (f true e) s) = v (nb a b (f' e) s) :=
            (veo _ _ (hout e he true s)).2 (ptf e he hEv s).symm
          rw [← h2, h6]
          cases s
          exacts [h3.1, h3.2]
      have hOO := s3 (Q.comap φ) (fun e he => by
          obtain ⟨t1, t2, t3⟩ := tr e he
          have := hQ e (Finset.mem_union_right _ he)
          rw [← hφ _ t1, ← hφ _ t2, ← hφ _ t3] at this
          exact this) (fun t ht => Q.trans (Q.symm (hsv ⟨t, ht⟩ false)) (hsv ⟨t, ht⟩ true))
      have h1 : ∀ z : V, ∃ p, Out p ∧ Q z (φ p) := by
        rintro (⟨p, hp⟩ | t)
        · exact ⟨p, hp, by simp only [φ, dite_eq_left hp]; exact Q.refl _⟩
        · exact ⟨_, hout _ ((hR _ _).1 t.2).1 _ _, hsv t false⟩
      intro x y
      obtain ⟨p, hp, h2⟩ := h1 x
      obtain ⟨q, hq, h3⟩ := h1 y
      exact Q.trans h2 (Q.trans (hOO p q hp hq) (Q.symm h3))
    · have h1 := Finset.card_union_le (T ∪ T1) S
      have h2 := Finset.card_union_le T T1
      have h3 : T1.card ≤ Ev.card := Finset.card_image_le
      omega
  exact MulN.one_cycle H.toHex I xb _ V fV col v _ T M rfl

end EvenSparse
