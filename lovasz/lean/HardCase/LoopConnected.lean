import HardCase.LoopSides

/-! The loop `(abac)ᵏ` when some of the `yᵢ` share an `⟨a, c⟩`-coset: it is still enough that the outside neighbours of one
`yᵢ` are in the component of the outside neighbours of the `xᵢ`. Then the points outside the loop form one component
(section 9b of `lovasz/order5/ORDER5.md`). -/

namespace HardCase

universe u

open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ} {D : Subgroup G} {Z : Finset (G ⧸ D)}

namespace LoopX
variable (H : LoopX a b c χ D Z)
include H

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- `aba` keeps the points of the loop. -/
lemma s_mem {p : G ⧸ D} : (a * b * a) • p ∈ Z ↔ p ∈ Z := by
  have a2 := H.P.I.a2
  have hs : (a * b * a) * (a * b * a) = 1 := by
    simp only [mul_assoc]; rw [← mul_assoc a a, a2, one_mul, ← mul_assoc b b, H.P.I.b2, one_mul, a2]
  have ht : ∀ τ ∈ T0, a * b * a * τ = τ⁻¹ * (a * b * a) := by
    intro τ hτ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    have is : (a * b * a)⁻¹ = a * b * a := inv_eq_of_mul_eq_one_left hs
    have h : (a * b * a) * turn a b c * (a * b * a)⁻¹ = (turn a b c)⁻¹ := by
      rw [is, show turn a b c = (a * b * a) * c by simp only [turn, mul_assoc], mul_inv_rev, is, H.P.ic,
        ← mul_assoc (a * b * a), hs, one_mul]
    rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h, inv_zpow]
  have key : ∀ p : G ⧸ D, p ∈ Z → (a * b * a) • p ∈ Z := by
    intro p hp
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨τ, hτ, h⟩ := (H.mz g).1 hp
    have e : a * b * a * g = τ⁻¹ * (a * b * a) * (τ⁻¹ * g) := by rw [← ht τ hτ]; group
    rcases h with h | h
    · refine (H.mz _).2 ⟨τ⁻¹ * turn a b c, Subgroup.mul_mem _ (Subgroup.inv_mem _ hτ) tT, Or.inl ?_⟩
      have : (τ⁻¹ * turn a b c)⁻¹ * (a * b * a * g) = c * (τ⁻¹ * g) := by
        rw [e, ← H.t_c]; group
      exact this ▸ D.mul_mem H.cD h
    · refine (H.mz _).2 ⟨τ⁻¹, Subgroup.inv_mem _ hτ, Or.inr ?_⟩
      have : a * ((τ⁻¹)⁻¹ * (a * b * a * g)) = b * (a * (τ⁻¹ * g)) := by
        rw [e, inv_inv]
        calc _ = a * a * b * a * (τ⁻¹ * g) := by group
          _ = _ := by rw [a2]; simp only [mul_assoc, one_mul]
      exact this ▸ D.mul_mem H.bD h
  refine ⟨fun h => ?_, key p⟩
  have := key _ h
  rwa [smul_smul, hs, one_smul] at this

end LoopX

namespace FlatX
open LoopX
variable (H : FlatX a b c χ D Z)
include H

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- `x • ox` for a power `x` of `t` -/
lemma smul_ox [Finite G] (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c)) {τ : G} (hτ : τ ∈ T0) :
    Rel a b D Z (ox a b c D) (τ • ox a b c D) := by
  have h4 := H.from_x hl hm hτ (g := τ * (b * c)) (by rw [inv_mul_cancel_left]; exact D.mul_mem H.bD H.cD) (H.out_x hm hτ).2
  have e1 : τ • ox a b c D = ((τ * (b * c) * a : G) : G ⧸ D) := by
    rw [ox, Pts.smul_mk]; simp only [mul_assoc, one_mul]
  rwa [e1]

/-- The neighbours of `y₀` are enough. -/
lemma of_y0 [Finite G] (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c))
    (h : ∀ δ ∈ D, δ ≠ 1 → δ ≠ b → Rel a b D Z (ox a b c D) (a * δ * a : G)) {g : G} (hg : OutY a b c D g) :
    Rel a b D Z (ox a b c D) (g * a : G) := by
  obtain ⟨τ, hτ, h1, h2⟩ := hg
  have e : g = τ * a * (a * (τ⁻¹ * g)) := by
    calc g = τ * (a * a) * (τ⁻¹ * g) := by rw [H.P.I.a2]; group
      _ = _ := by simp only [mul_assoc]
  generalize a * (τ⁻¹ * g) = δ at h1 e
  subst e
  have h3 := h δ h1 (by rintro rfl; exact h2 (by rw [mul_one]; exact ring_t hτ ma))
    (by rintro rfl; exact h2 ((H.ring_mul (Or.inr rfl)).2 (ring_t hτ ma)))
  have h4 := (H.smul_ox hl hm hτ).trans (H.rel_smul hτ h3)
  rw [Pts.smul_mk] at h4
  simpa only [mul_assoc] using h4

/-- One component. -/
lemma one_comp [Finite G] (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c))
    (h : ∀ δ ∈ D, δ ≠ 1 → δ ≠ b → Rel a b D Z (ox a b c D) (a * δ * a : G)) {p : G ⧸ D} (hp : p ∉ Z) :
    Rel a b D Z (ox a b c D) p := by
  obtain ⟨g, ⟨h1, h2⟩, h3⟩ := H.cover hp
  obtain ⟨τ, hτ, h4 | h4⟩ := (H.mz g).1 h1
  · exact (H.from_x hl hm hτ h4 h2).trans h3
  · exact (H.of_y0 hl hm h ⟨τ, hτ, h4, h2⟩).trans h3

end FlatX

/-- **A Hamilton cycle, if the points outside the loop are connected.** -/
theorem loop_connected_hamiltonian {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧
          p ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
          q ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    {o : G ⧸ Subgroup.closure {b, c}} (hconn : ∀ p, p ∉ Z → Rel a b (Subgroup.closure {b, c}) Z o p)
    (h2 : ∀ B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint B Z →
      (∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧
        (outGraph a b (Subgroup.closure {b, c}) Z).Reachable x y) →
      Z2 a b (Subgroup.closure {b, c}) Z B) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hp : (outGraph a b (Subgroup.closure {b, c}) Z).Preconnected := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    exact (hconn p hp).2.2.symm.trans (hconn q hq).2.2
  have : Subsingleton (outGraph a b (Subgroup.closure {b, c}) Z).ConnectedComponent := hp.subsingleton_connectedComponent
  refine loop_hamiltonian_of_comps a b c ha hb hc hab hac hbc hgen h3 hbip hv hd h2k hring Z hZ ?_ (fun C => ?_) h2
  · exact (Finite.card_le_one_iff_subsingleton.2 this).trans (by norm_num)
  · have h1 : C.supp = Set.univ := Set.eq_univ_iff_forall.2 fun x => Subsingleton.elim _ _
    have h4 : Z.card = 2 * orderOf (turn a b c) := by
      rw [← h2k, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
    have h5 : Nat.card {p // p ∉ Z} + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c}) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]
      exact Nat.sub_add_cancel (Finset.card_le_univ Z)
    rw [h1, Set.ncard_univ]
    rw [← h5, h4] at hv
    exact (Nat.even_add.1 hv).2 (even_two_mul _)

end HardCase

#print axioms HardCase.loop_connected_hamiltonian
