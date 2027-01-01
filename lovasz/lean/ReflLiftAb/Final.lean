import ReflLiftAb.Near
import ReflAbel.Final

/-! The theorem for `k ≡ 1`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

lemma forest_eight [Finite G] (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) (h8 : 8 ≤ d)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (Z : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ))
    (hZ : Z = {qp φ _ 1, qp φ _ a} ∨ Z = {qp φ _ (b * a), qp φ _ 1, qp φ _ a} ∨
        Z = {qp φ _ ((c * b) ^ (2 : ℤ) * a), qp φ _ 1, qp φ _ a} ∨
        Z = {qp φ _ ((c * b) ^ (2 : ℤ) * b * a), qp φ _ 1, qp φ _ a})
    (hv : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) + Z.card)) :
    ∃ S : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) S ∧
        2 * S.card + Z.card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) := by
  have a2 : φ a * φ a = 1 := by rw [← map_mul, S.a2, map_one]
  have A1 : ∀ x ∈ Subgroup.closure {b, c}, Arc (φ a) ((Subgroup.closure {b, c}).map φ) (qp φ _ 1) (qp φ _ (x * a)) := fun x hx =>
    ⟨φ x, by rw [show qp φ (Subgroup.closure {b, c}) 1 = ((1 : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) by rw [qp, map_one], QuotientGroup.eq, mul_one];
             exact Subgroup.inv_mem _ (Subgroup.mem_map_of_mem _ hx), by rw [qp, map_mul]⟩
  have A0 : Arc (φ a) ((Subgroup.closure {b, c}).map φ) (qp φ _ 1) (qp φ _ a) := by
    have := A1 1 (Subgroup.one_mem _); rwa [one_mul] at this
  have key : ∀ x ∈ Subgroup.closure {b, c}, Z = {qp φ _ (x * a), qp φ _ 1, qp φ _ a} →
      (∀ p ∈ Z, ∃ q ∈ Z, Arc (φ a) ((Subgroup.closure {b, c}).map φ) p q) ∧ Z.Nonempty ∧ Z.card ≤ 3 := by
    rintro x hx rfl
    refine ⟨fun p hp => ?_, ⟨_, Finset.mem_insert_self _ _⟩, Finset.card_le_three⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl | rfl | rfl
    · exact ⟨_, Or.inr (Or.inl rfl), arc_symm a2 (A1 x hx)⟩
    · exact ⟨_, Or.inr (Or.inr rfl), A0⟩
    · exact ⟨_, Or.inr (Or.inl rfl), arc_symm a2 A0⟩
  have fin : (∀ p ∈ Z, ∃ q ∈ Z, Arc (φ a) ((Subgroup.closure {b, c}).map φ) p q) ∧ Z.Nonempty ∧ Z.card ≤ 3 := by
    rcases hZ with rfl | h | h | h
    · refine ⟨fun p hp => ?_, ⟨_, Finset.mem_insert_self _ _⟩, Finset.card_le_two.trans (by omega)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with rfl | rfl
      · exact ⟨_, Or.inr rfl, A0⟩
      · exact ⟨_, Or.inl rfl, arc_symm a2 A0⟩
    · exact key b S.bD h
    · exact key _ (S.sD 2) h
    · exact key _ (Subgroup.mul_mem _ (S.sD 2) S.bD) h
  obtain ⟨f1, f2, f3⟩ := fin
  exact S.small hk hφ hd h8 f2 hv f1 (by nlinarith)

theorem hamilton_of_eight [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i + 1) (h8 : 8 ≤ d) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hN := S.normal
  have hφ : Function.Surjective (QuotientGroup.mk' S.N) := QuotientGroup.mk'_surjective _
  have hk : (QuotientGroup.mk' S.N).ker = S.N := QuotientGroup.ker_mk' _
  exact hamilton_of_set ha hb hc hab hac hbc hgen h3 S hd hi hφ hk (forest_eight S hd h8 hφ hk) (by omega)
end

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
include ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2

/-- From the hypotheses on `x` to the setting, or a Hamilton cycle. -/
lemma setting {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
      (Set' a b c r (Subgroup.closure {b, c}) k (orderOf (b * c) / orderOf x) ∧
        orderOf (b * c) / orderOf x ∣ orderOf (c * b) ∧ ∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1) := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have ie : (b * c)⁻¹ = c * b := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have hx' : x ∈ Subgroup.zpowers (c * b) := by rwa [← ie, Subgroup.zpowers_inv]
  have ho : orderOf (c * b) = orderOf (b * c) := by rw [← ie, orderOf_inv]
  obtain ⟨hd, j, hj⟩ := root hx'
  have x0 : 0 < orderOf x := orderOf_pos _
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact Or.inl (PathTheorem.cycle_of_mem I hgen haD)
  obtain ⟨χ, xa, xb, xc⟩ := HardCase.exists_parity I hgen hbip
  have H : HardCase.Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨n, E⟩ := Reflection.exists_fl H I xa xb xc hr hrot har hfree h2
  obtain ⟨i, rfl⟩ := (mem_powers_iff_mem_zpowers.2 hx')
  have C : Com a b c r k i := ⟨I.a2, I.b2, I.c2, braid, hk, E.com, hcom⟩
  rw [← ho] at hg ⊢
  refine Or.inr ⟨⟨⟨I.a2, I.b2, I.c2, braid, hk, E.com, ?_⟩, ?_, rfl, ?_, hg, haD, hgen⟩, Nat.div_dvd_of_dvd hd, χ, xa, xb, xc⟩
  · rw [hj]; exact com_pow I.a2 hcom _
  · rw [hj]; exact (C.om_pow j).trans (by rw [show ((c * b) ^ i * (b * a)) ^ 3 = 1 from hp, one_zpow])
  · exact fun i hi => hfree _ (by rw [← Subgroup.zpowers_inv, ie]; exact Subgroup.zpow_mem_zpowers _ _) hi

/-- **Any commuting power, `k ≡ 1`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`;
`D = ⟨b, c⟩`, and `D ∩ aDa = {1, r}` for a reflection `r = (cb)ᵏ b` of `D` with `(rb)² ≠ 1`. Let a power `x ≠ 1` of `bc` commute
with `axa`, let `(xba)³ = 1`, `g = |bc|/|x| ≥ 8` and `k ≡ 1` modulo `g`. Then the Cayley graph has a Hamilton cycle. There is no
condition on the order of `x`. -/
theorem hamilton_cycle_of_one {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : ((orderOf (b * c) / orderOf x : ℕ) : ℤ) ∣ k - 1) (h8 : 8 ≤ orderOf (b * c) / orderOf x) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨i, hi⟩ := hg
  have hi' : k = (orderOf (b * c) / orderOf x : ℕ) * i + 1 := by linarith
  rcases setting ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp ⟨1, -i, by rw [hi']; ring⟩ with h | ⟨S, hd, -⟩
  · exact h
  · exact hamilton_of_eight ha hb hc hab hac hbc hgen h3 S hd hi' h8
end

end ReflLiftAb
