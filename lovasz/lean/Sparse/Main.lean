import Sparse.Key
import Sparse.End
import NoChainLarge.Main

/-! **`|bc| ≥ 21` without very short relations** (`SPARSE.md`): a Hamilton cycle, whatever the order of `ac`
and the number of points are. -/

namespace Sparse

open HardCase CoreLoop Finset NoChainLarge
open PathTheorem hiding pts ev
open OddOrders hiding ev
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type}

/-- Free hexagons that join all bags, as elements of the group. -/
lemma Cu.joins [Finite G] (K : Cu a b c D χ L y g i neg) (f : G ⧸ D → Z) {S : Finset (TF a b c g i neg)}
    (h1 : classes (joinS (tf f : TF a b c g i neg → Finset (Ver a b c D g i neg Z)) (S : Set _)) = 1)
    [Finite (Ver a b c D g i neg Z)] : JoinsV a b (ver f : G → Ver a b c D g i neg Z) (S.image Subtype.val) := by
  intro Q hQ
  have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
  have h3 : joinS (tf f : TF a b c g i neg → Finset (Ver a b c D g i neg Z)) (S : Set _) ≤ Q := by
    refine Setoid.eqvGen_le ?_
    rintro x y ⟨e, he, hxe, hye⟩
    obtain ⟨q1, q2⟩ := hQ e.1 (mem_image_of_mem _ he)
    have hv : ∀ y : G, hx a b y = hx a b e.1 →
        (ver f y : Ver a b c D g i neg Z) = lab f (y : G ⧸ D) := fun y hy =>
      ver_free K.H K.C K.xa K.xb K.xc f K.I.ac (e.2 y ((hx_iff K.H).2 hy))
    rw [hv _ rfl, hv _ (hx_a K.H _)] at q1
    rw [hv _ rfl, hv _ (by rw [hx_a K.H, hx_b K.H])] at q2
    have key : ∀ x ∈ tf f e, Q (lab f (e.1 : G ⧸ D)) x := by
      intro x hxe
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hxe
      simp only [tri, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [Q.refl _, q1, q2]
    exact Q.trans (Q.symm (key x hxe)) (key y hye)
  exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))

/-- **The tree**: a set of free hexagons that joins all bags. -/
theorem Cu.exists_tree [Fintype G] (K : Cu a b c D χ L y g i neg) (f : G ⧸ D → Z) [Fintype Z]
    (S : Spr a b c D L) (hm : 21 ≤ orderOf (c * b)) (hZ : Fintype.card Z ≤ 2) {k₀ : ZMod L} (hk₀ : neg k₀)
    (hZp : ∀ z, ∃ e, Fr a b c g i neg e ∧ ∃ p ∈ tri a b D e, OnC a b c D g i neg p ∧ f p = z)
    (hodd : Odd (Nat.card (Ver a b c D g i neg Z))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (ver f : G → Ver a b c D g i neg Z) S ∧
      2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Z) := by
  have : NeZero L := ⟨K.C.pos.ne'⟩
  have : Fintype (Ver a b c D g i neg Z) := Fintype.ofFinite _
  have : Fintype (TF a b c g i neg) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hS, hcard⟩ := SysS.exists_forest (K.toSys f hZ hk₀ hZp (K.many S hm) hm) hodd
  refine ⟨S.image Subtype.val, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact t.2
  · exact K.joins f (by rw [IsForest, Nat.card_eq_fintype_card] at hS; omega)
  · have : (S.image Subtype.val).card ≤ S.card := card_image_le
    omega

/-- From the curve to a Hamilton cycle, for both parities of the number of cycles. -/
theorem Cu.finish_of [Fintype G] (K : Cu a b c D χ L y g i neg)
    (htree : ∀ {Z : Type} (f : G ⧸ D → Z) [Fintype Z], Fintype.card Z ≤ 2 →
      (∀ z, ∃ e, Fr a b c g i neg e ∧ ∃ p ∈ tri a b D e, OnC a b c D g i neg p ∧ f p = z) →
      Odd (Nat.card (Ver a b c D g i neg Z)) →
      ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
        JoinsV a b (ver f : G → Ver a b c D g i neg Z) S ∧ 2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Z))
    (hneg : ∃ k, neg k)
    (hw : ∃ k, i k + 3 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨k₀, hk₀⟩ := hneg
  obtain ⟨k₁, hk₁⟩ := hw
  have : NeZero L := ⟨K.C.pos.ne'⟩
  have e1 := card_ver (Z := Unit) K.H K.C
  have e2 := card_ver (Z := Bool) K.H K.C
  rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
  obtain ⟨eU, hU1, hU2, -⟩ := K.free_at_U hk₀ ∅ (by simp) (by rw [card_empty]; have := K.hm; omega)
  have oU : OnC a b c D g i neg ((nxt a b c g i k₀ : G) : G ⧸ D) := Or.inr ⟨k₀, hk₀, rfl⟩
  rcases Nat.even_or_odd (Nat.card (Ver a b c D g i neg Unit)) with hp | hp
  · -- an even number of cycles
    obtain ⟨eP, hP1, hP2⟩ := K.free_at_P hk₁
    obtain ⟨S, h1, h2, h4⟩ := htree (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D))) (by simp)
      (fun z => by
        cases z
        · exact ⟨eP, hP1, _, hP2, Or.inl ⟨k₁, rfl⟩, by simpa using ⟨k₁, rfl⟩⟩
        · exact ⟨eU, hU1, _, hU2, oU, by simpa using fun k => K.C.third k₀ k hk₀⟩)
      (by obtain ⟨n, hn⟩ := hp; exact ⟨n, by omega⟩)
    have hf : ver₂ a b c D g i neg = ver fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)) := by
      unfold ver₂; congr!
    exact hamilton_even K.H K.I K.xa K.xb K.xc K.C ⟨k₀, hk₀⟩ h1 (by rw [hf]; exact h2) h4
  · -- an odd number of cycles
    obtain ⟨S, h1, h2, h4⟩ := htree (fun _ => ()) (by simp)
      (fun _ => ⟨eU, hU1, _, hU2, oU, rfl⟩) hp
    exact hamilton_odd K.H K.I K.xa K.xb K.xc K.C h1 h2 h4

/-- The same for `|bc| ≥ 21`. -/
theorem Cu.finish [Fintype G] (K : Cu a b c D χ L y g i neg) (S : Spr a b c D L) (hm : 21 ≤ orderOf (c * b))
    (hneg : ∃ k, neg k) (hw : ∃ k, i k + 3 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨k₀, hk₀⟩ := hneg
  exact K.finish_of (fun f _ hZ hZp hodd => K.exists_tree f S hm hZ hk₀ hZp hodd) ⟨k₀, hk₀⟩ hw hv

end

/-- What is left after the known cases: the Cayley graph is bipartite and the number of points is even. -/
theorem cycle_of_colour {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hG : NoShort a b (Subgroup.closure {b, c}))
    (hs : ∀ (χ : G →* ℤˣ) (D : Subgroup G), Pts a b c D → NoShort a b D → Invs a b c → χ a = -1 → χ b = -1 → χ c = -1 →
      Nat.card D = 2 * orderOf (c * b) → orderOf (b * c) = orderOf (c * b) → Even (Nat.card (G ⧸ D)) →
      ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  suffices hs' : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs'
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have hDcard : Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := card_dihedral I
  have haD : a ∉ Subgroup.closure {b, c} := fun h => hG [a] (by simp) (by simp)
    (by simpa using ⟨h, fun h' => by rw [h', orderOf_one] at ha; omega, hab⟩) (by simp [I.a2])
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  exact hs χ _ H hG I xa xb xc (by rw [← hcb]; exact hDcard) hcb hv

/-- **Theorem S.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`. Let
`D = ⟨b, c⟩` and suppose that there is no relation `a x₁ a x₂ ⋯ a x_r = 1` with `1 ≤ r ≤ 4` and all
`xᵢ ∈ D \ {1, b}` (`NoShort`). If `|bc| ≥ 21`, then the Cayley graph for `a, b, c` has a Hamilton
cycle. There is no condition on the order of `ac`, on the number of cosets of `D` or on parities. -/
theorem hamilton_cycle_of_noShort {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hG : NoShort a b (Subgroup.closure {b, c})) (hm : 21 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_colour a b c ha hb hc hab hac hbc hgen h3 hG fun χ D H hG I xa xb xc hDcard hcb hv => ?_
  rw [hcb] at hm
  obtain ⟨L, y, hL, geo, hy, S⟩ := exists_curve H hG xa xb xc hm
  obtain ⟨y, g, i, neg, geo, C, hg, hneg, hw⟩ := direction H xa xb xc hG hL (by omega) geo hy
  exact Cu.finish ⟨H, hG, I, xa, xb, xc, hDcard, by omega, hL, geo, C, hg⟩ S hm hneg hw hv

end Sparse
