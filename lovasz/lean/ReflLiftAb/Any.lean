import ReflLiftAb.Odd

/-! The lifting theorem for every parity. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift Classical

universe u v

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {a b c : G} {D : Subgroup G} {φ : G →* Q}

lemma finish [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (braid : a * b * a = b * a * b) {n : ℕ} {x : ℕ → G}
    (hn : 0 < n) (W : ShortWalk a b c (Subgroup.closure {b, c}) n x) {T : Finset G}
    (hT : 2 * T.card + n ≤ Nat.card (G ⧸ Subgroup.closure {b, c}))
    (h : ∀ (R : Setoid (G ⧸ Subgroup.closure {b, c})) (z : G ⧸ Subgroup.closure {b, c}),
      (∀ y ∈ (walkPoints a (Subgroup.closure {b, c}) n x : Set (G ⧸ Subgroup.closure {b, c})), R z y) → Gl a b T R →
      ∀ q, R z q) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have H : Hex a b (Subgroup.closure {b, c}) := ⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩
  have hZ : (walkPoints a (Subgroup.closure {b, c}) n x).Nonempty :=
    Finset.card_pos.1 (by rw [W.card_points]; exact hn)
  have hj : JoinsAll a b (walkPoints a (Subgroup.closure {b, c}) n x : Set (G ⧸ Subgroup.closure {b, c})) T := by
    intro R hR
    obtain ⟨z, hz⟩ := hZ
    have h4 := h R z (fun q hq => hR.1 z hz q hq) hR.2
    exact fun x y => R.trans (R.symm (h4 x)) (h4 y)
  refine W.hamiltonian hn I braid hj ?_
  have l1 := card_le H _ _ _ rfl (by exact_mod_cast hZ) hj
  rw [Set.ncard_coe_finset] at l1
  have := W.card_points
  omega
end

/-- **The lifting theorem, every parity.** As `hamilton_of_lift`. Instead of one forest it is assumed that `Q` has a forest
for each of four sets, if the parity allows one: the set `P` of the points of the walk, and `P` with one more point, which is
the third corner `e₀` of the first pair, or one of two points `ea, eba` outside `P` on a triple with `e ∈ P`. The order of
the element of the walk divides the number of points of `G` above one point. -/
theorem hamilton_of_forests {G : Type u} [Group G] [Fintype G] [DecidableEq G] {Q : Type v} [Group Q] [Finite Q] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {φ : G →* Q} (hφ : Function.Surjective φ) (hN : Two a (Subgroup.closure {b, c}) φ)
    (hN1 : ∀ n ∈ φ.ker, n ∈ Subgroup.closure {b, c} → a * n * a ∈ Subgroup.closure {b, c} → n = 1)
    {r : ℕ} (hr : 0 < r) {x : ℕ → G} (hx : ∀ i, x i = b ∨ x i = c)
    (W : ShortWalk (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x))
    (hfree : ∀ i < r, ∀ k : ℤ, (walk a x i)⁻¹ * walk a x r ^ k * walk a x i ∈ Subgroup.closure {b, c} →
      walk a x r ^ k = 1)
    (hdvd : orderOf (walk a x r) ∣ deg φ (Subgroup.closure {b, c}))
    {P : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ)}
    (hP : P = walkPoints (φ a) ((Subgroup.closure {b, c}).map φ) r (φ ∘ x)) {e₀ e : Q} {E : List Q}
    (hE : Pr (φ a) (φ b) ((Subgroup.closure {b, c}).map φ) (P : Set (Q ⧸ (Subgroup.closure {b, c}).map φ))ᶜ (e₀ :: E))
    (hE' : 2 * (E.length + 1) = r)
    (h1 : ((e : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ∈ P)
    (h2 : ((e * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ∉ P)
    (h4 : ((e * φ b * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ∉ P)
    (hne : ((e * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ≠ (e * φ b * φ a : Q))
    (hF : ∀ Z : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ), Z = P ∨ Z = insert ((e₀ : Q) : _ ⧸ _) P ∨
      Z = insert ((e * φ a : Q) : _ ⧸ _) P ∨ Z = insert ((e * φ b * φ a : Q) : _ ⧸ _) P →
      Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) + Z.card) →
      ∃ S : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S ∧
        2 * S.card + Z.card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have cP : P.card = r := by rw [hP]; exact W.card_points
  by_cases hv : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ))
  · obtain ⟨S, s1, s2⟩ := hF P (Or.inl rfl) (hv.add (by rw [cP, ← hE']; simp))
    subst hP
    exact hamilton_of_lift ha hb hc hab hac hbc h3 hφ hN hN1 hr hx W hfree s1 (by rw [← cP]; exact s2) hE
      (by rw [List.length_cons]; exact hE')
  have l4 := card_points (D := Subgroup.closure {b, c}) hφ
  by_cases hd : Even (deg φ (Subgroup.closure {b, c}))
  swap
  · refine cycle_of_odd I ha hb hc hgen h3 ?_
    rw [l4, Nat.even_mul]; tauto
  have H : Hex a b (Subgroup.closure {b, c}) := ⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩
  have Hq := Hex.map H φ
  have W₁ := shortWalk hr hx W hfree
  set o := orderOf (walk a x r) with ho
  have o0 : 0 < o := orderOf_pos _
  have h0 : φ (walk a x r) = 1 := by rw [map_walk, W.closed]
  have cnt : ∀ p ∈ P, ((walkPoints a (Subgroup.closure {b, c}) (r * o) (rep r x) : Set (G ⧸ (Subgroup.closure {b, c}))) ∩ down φ (Subgroup.closure {b, c}) ⁻¹' {p}).ncard = o :=
    fun p hp => count_walk (p := p) hr h0 W₁ W (by rw [← hP]; exact hp)
  have l3 := card_deg (φ := φ) (D := Subgroup.closure {b, c}) I.a2 hN1
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hd
  have hPn : P.Nonempty := Finset.card_pos.1 (by omega)
  have j0 : 0 < j := by
    have := Nat.le_of_dvd (by
      obtain ⟨p, hp⟩ := hPn
      rw [← card_above hφ p]
      refine lt_of_lt_of_le ?_ (Set.ncard_le_ncard (Set.inter_subset_right (s := (walkPoints a (Subgroup.closure {b, c}) (r * o) (rep r x) :
        Set (G ⧸ (Subgroup.closure {b, c}))))) (Set.toFinite _))
      rw [cnt p hp]; exact o0) hdvd
    omega
  have hv' := Nat.not_even_iff_odd.1 hv
  have par : ∀ p ∉ P, Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) + (insert p P).card) := fun p hp => by
    rw [Finset.card_insert_of_notMem hp, cP, ← hE']
    exact hv'.add_odd ⟨E.length + 1, rfl⟩
  have getE : ∀ p ∉ P, (∃ S : Finset Q, JoinsAll (φ a) (φ b) ((insert p P : Finset _) : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S ∧
        2 * S.card + (insert p P).card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) →
      ∃ E₁ : List Q, 2 * E₁.length + (r + 1) = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) ∧
        Pr2 (φ a) (φ b) ((Subgroup.closure {b, c}).map φ) ((P : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) ∪ {p}) E₁ := by
    rintro p hp ⟨S, s1, s2⟩
    have e1 : ((insert p P : Finset _) : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) = (P : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) ∪ {p} := by
      rw [Finset.coe_insert, Set.union_singleton]
    obtain ⟨E₁, u1, u2⟩ := order Hq S.card S _ rfl ⟨p, by simp⟩ s1 (by rw [Set.ncard_coe_finset]; omega)
    rw [Finset.card_insert_of_notMem hp, cP] at s2
    exact ⟨E₁, by omega, by rwa [e1] at u2⟩
  obtain ⟨q1, q2, q3, q4⟩ := hE
  have hle : o = 2 * j ∨ o ≤ j := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hj] at hk
    rcases k with _ | _ | k
    · omega
    · left; omega
    · right; nlinarith
  rcases hle with hle | hle
  · obtain ⟨E₁, u1, u2⟩ := getE _ h2 (hF _ (Or.inr (Or.inr (Or.inl rfl))) (par _ h2))
    obtain ⟨E₂, u3, u4⟩ := getE _ h4 (hF _ (Or.inr (Or.inr (Or.inr rfl))) (par _ h4))
    obtain ⟨T, t1, t2⟩ := coverB (W := (walkPoints a (Subgroup.closure {b, c}) (r * o) (rep r x) : Set (G ⧸ (Subgroup.closure {b, c})))) H hφ hN l3 j0 hj
      (P := (P : Set (Q ⧸ (Subgroup.closure {b, c}).map φ))) (fun p hp => by
        refine Set.inter_eq_right.1 (Set.eq_of_subset_of_ncard_le Set.inter_subset_right ?_ (Set.toFinite _))
        rw [cnt p hp, card_above hφ, hj, hle]) h1 h2 h4 hne u2 u4
    refine finish I braid (Nat.mul_pos hr o0) W₁ ?_ t2
    have e2 : E₂.length = E₁.length := by omega
    rw [e2] at t1
    rw [l4, ← u1, hj, hle]
    nlinarith
  · have h5 : ((e₀ : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) ∉ P := q1
    obtain ⟨E₁, u1, u2⟩ := getE _ h5 (hF _ (Or.inr (Or.inl rfl)) (par _ h5))
    obtain ⟨T, t1, t2⟩ := coverA (W := (walkPoints a (Subgroup.closure {b, c}) (r * o) (rep r x) : Set (G ⧸ (Subgroup.closure {b, c})))) H hφ hN l3 o0 hle hj
      (P := (P : Set (Q ⧸ (Subgroup.closure {b, c}).map φ))) (fun p hp => cnt p hp) (not_not.1 q2) (not_not.1 q3) u2 q4
    refine finish I braid (Nat.mul_pos hr o0) W₁ ?_ t2
    rw [l4, ← u1, hj, ← hE']
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show 3 * (o + k) - o = 2 * o + 3 * k by omega, show 2 * (o + k) - o = o + 2 * k by omega] at t1
    nlinarith

end ReflLiftAb
