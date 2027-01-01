import EvenSparse.Cyc
import ReflLow.EvFlat

/-! The tree on the vertices, as in `EvenSparse`, with small constants. -/

namespace ReflTop

open ReflLow (flat_tree)
universe u

section dbl
open EvenSparse hiding flat_tree
open Finset Classical

attribute [-instance] Subtype.instDecidableEq


section
variable {Pt Ln V : Type u} [Fintype Pt] [Fintype Ln] [Fintype V] {tr₀ : Ln → Finset Pt} {X : Finset Pt}
  {β : Pt → Pt} {pts : V → Finset Pt} {vt : Ln → Bool → Pt → V} {M B : ℕ}
  (N : Dbl tr₀ X β pts vt M B)
include N

/-- The cut condition. -/
lemma dbl_cut (hM : 10 ^ 8 ≤ M) (hX : 2000 * (X.card + 1) ≤ M) (hB : 1600 * B ≤ M) (A : Finset V)
    (h1 : 2 * M ≤ 100 * A.card) (h2 : 2 * M ≤ 100 * Aᶜ.card) :
    M * M ≤ 5000 * (univ.filter fun t => (∃ x ∈ dtr tr₀ X vt t, x ∈ A) ∧ ∃ x ∈ dtr tr₀ X vt t, x ∉ A).card := by
  set Cr := univ.filter fun t => (∃ x ∈ dtr tr₀ X vt t, x ∈ A) ∧ ∃ x ∈ dtr tr₀ X vt t, x ∉ A with hCr
  let S : Finset Pt := univ.filter fun p => (∃ v ∈ A, p ∈ pts v) ∧ ∃ v ∉ A, p ∈ pts v
  have hS := N.cut_split A S fun p hp => (mem_filter.1 hp).2
  by_cases hs : M ≤ 400 * S.card
  · -- many split points
    have h7 : 1600 * (B * M) ≤ M * M := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hB
    have h3 : S.card * (2 * X.card) * 1000 ≤ S.card * M := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : M * M ≤ 400 * S.card * M := Nat.mul_le_mul_right _ hs
    have h5 : 10 ^ 8 * M ≤ M * M := Nat.mul_le_mul_right _ hM
    have h6 : 400 * S.card * M = 400 * (S.card * M) := by ring
    rw [h6] at h4
    change _ ≤ 5000 * Cr.card
    rw [← hCr] at hS
    generalize S.card * M = y at *
    generalize S.card * (2 * X.card) = y' at *
    generalize B * M = y₃ at *
    generalize M * M = y'' at *
    omega
  push Not at hs
  -- the points with all vertices in `A`
  let C : Finset Pt := univ.filter fun p => (∃ v ∈ A, p ∈ pts v) ∧ ¬ ∃ v ∉ A, p ∈ pts v
  let C' : Finset Pt := univ.filter fun p => (∃ v ∉ A, p ∈ pts v) ∧ ¬ ∃ v ∈ A, p ∈ pts v
  have hX' : 2 * X.card < M := by omega
  have cnt : ∀ (A' : Finset V) (Y : Finset Pt), (∀ v ∈ A', ∀ p ∈ pts v, p ∈ Y) → A'.card ≤ Y.card * 2 := by
    intro A' Y h
    have := card_mul_le_card_mul (s := A') (t := Y) (fun v p => p ∈ pts v) (m := 1) (n := 2)
      (fun v hv => by
        obtain ⟨p, hp⟩ := N.ne v
        exact card_pos.2 ⟨p, mem_filter.2 ⟨h v hv p hp, hp⟩⟩)
      (fun p _ => (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩).trans
        (N.at2 hX' p))
    omega
  have a1 := cnt A (C ∪ S) fun v hv p hp => by
    by_cases h : ∃ v ∉ A, p ∈ pts v
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨v, hv, hp⟩, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨v, hv, hp⟩, h⟩)
  have a2 := cnt Aᶜ (C' ∪ S) fun v hv p hp => by
    have hv := mem_compl.1 hv
    by_cases h : ∃ v ∈ A, p ∈ pts v
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨v, hv, hp⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨v, hv, hp⟩, h⟩)
  -- a set of points between
  obtain ⟨C₁, c1, c2, c3⟩ : ∃ C₁, C ⊆ C₁ ∧ C₁ ⊆ C ∪ S ∧ M ≤ 100 * C₁.card ∧ M ≤ 100 * C₁ᶜ.card := by
    have hb := N.big
    by_cases h : M ≤ 100 * C.card
    · refine ⟨C, subset_rfl, subset_union_left, h, ?_⟩
      have : C' ∪ S ⊆ Cᶜ := fun p hp => mem_compl.2 fun h => by
        rcases mem_union.1 hp with h3 | h3
        · exact (mem_filter.1 h3).2.2 (mem_filter.1 h).2.1
        · exact (mem_filter.1 h).2.2 (mem_filter.1 h3).2.2
      have := card_le_card this
      omega
    · obtain ⟨C₁, c1, c2, c3⟩ := exists_subsuperset_card_eq (s := C) (t := C ∪ S) (n := (M + 99) / 100)
        subset_union_left (by omega) (by omega)
      refine ⟨C₁, c1, c2, by omega, ?_⟩
      rw [card_compl]; omega
  have h3 := N.cut₀ C₁ c3.1 c3.2
  set W := univ.filter fun t => (∃ p ∈ tr₀ t, p ∈ C₁) ∧ ∃ p ∈ tr₀ t, p ∉ C₁ with hW
  have h4 : W ⊆ Cr.image (fun t => t.1.1) ∪ (X ∪ S).biUnion fun p => univ.filter fun t => p ∈ tr₀ t := by
    intro t ht
    obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 ht
    by_cases h : ∃ r ∈ tr₀ t, r ∈ X ∪ S
    · obtain ⟨r, r1, r2⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨r, r2, mem_filter.2 ⟨mem_univ _, r1⟩⟩)
    push Not at h
    have hd : Disjoint (tr₀ t) X := disjoint_left.2 fun r h1 h2 => h r h1 (mem_union_left _ h2)
    have m1 := N.mem t hd true p p1
    have m2 := N.mem t hd true q q1
    refine mem_union_left _ (mem_image.2 ⟨(⟨t, hd⟩, true), mem_filter.2 ⟨mem_univ _,
      ⟨_, mem_image_of_mem _ p1, ?_⟩, _, mem_image_of_mem _ q1, fun h5 => ?_⟩, rfl⟩)
    · have : p ∈ C := (mem_union.1 (c2 p2)).resolve_right fun h' => h p p1 (mem_union_right _ h')
      by_contra h5
      exact (mem_filter.1 this).2.2 ⟨_, h5, m1⟩
    · refine q2 (c1 (mem_filter.2 ⟨mem_univ _, ⟨_, h5, m2⟩, fun h6 => ?_⟩))
      exact h q q1 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨_, h5, m2⟩, h6⟩))
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  have h6 : ((X ∪ S).biUnion fun p => univ.filter fun t => p ∈ tr₀ t).card ≤ (X.card + S.card) * M :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ M fun p _ => (N.deg p).le).trans
      (Nat.mul_le_mul_right _ (card_union_le _ _)))
  have h7 : (Cr.image fun t => t.1.1).card ≤ Cr.card := card_image_le
  have h8 : 330 * ((X.card + S.card) * M) ≤ M * M := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h9 : 10 ^ 8 * M ≤ M * M := Nat.mul_le_mul_right _ hM
  change _ ≤ 5000 * Cr.card
  generalize (X.card + S.card) * M = y at *
  generalize M * M = y'' at *
  omega

/-- **The tree on the vertices.** -/
theorem dbl_tree (hM : 10 ^ 8 ≤ M) {ι : Type*} (R : Finset ι) (z : ι → Bool → V)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', z i s = z j s' → i = j ∧ s = s')
    (hX : 2000 * (X.card + 1) ≤ M) (hR : 600 * R.card ≤ M) (hB : 1600 * B ≤ M)
    (hodd : Odd (Fintype.card V - R.card)) :
    ∃ S : Finset ({t : Ln // Disjoint (tr₀ t) X} × Bool), 2 * S.card + 1 = Fintype.card V - R.card ∧
      ∀ Q : Setoid V, (∀ t ∈ S, ∀ p ∈ dtr tr₀ X vt t, ∀ q ∈ dtr tr₀ X vt t, Q p q) →
        (∀ i ∈ R, Q (z i false) (z i true)) → ∀ p q, Q p q := by
  have hX' : 2 * X.card < M := by omega
  refine flat_tree (m := 2 * M) (n := 4 * X.card + 4) N.dcard3 (by omega) (fun p => ?_) (fun p => ?_)
    (fun p q h => ?_) R z hdis (by omega) ?_ (fun A h1 h2 => ?_) hodd
  · exact (N.degs p).1
  · exact (N.degs p).2
  · exact N.cod h
  · -- each point has a vertex
    have h1 := card_mul_le_card_mul (s := Xᶜ) (t := (univ : Finset V)) (fun p v => p ∈ pts v) (m := 1) (n := 2)
      (fun p hp => by
        have h2 := N.good p (mem_compl.1 hp)
        obtain ⟨t, ht⟩ := card_pos.1 (by omega :
          0 < (univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X).card)
        obtain ⟨-, h3, h4⟩ := mem_filter.1 ht
        exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, N.mem t h4 true p h3⟩⟩)
      (fun v _ => (card_le_card fun p hp => (mem_filter.1 hp).2).trans (N.pc v))
    have h2 := N.big
    rw [card_compl, card_univ] at h1
    omega
  · have h3 := dbl_cut N hM hX hB A h1 h2
    have h4 : 10 ^ 8 * M ≤ M * M := Nat.mul_le_mul_right _ hM
    have h5 : (600 * R.card) * (600 * R.card) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    rw [show (600 * R.card) * (600 * R.card) = 360000 * (R.card * R.card) by ring] at h5
    rw [show 32 * R.card * R.card = 32 * (R.card * R.card) by ring]
    generalize M * M = y at *
    generalize R.card * R.card = y' at *
    omega

end

end dbl

section lin
open EvenSparse
open HardCase PathTheorem CoreLoop OddOverlap OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open EvenRefl (RotN)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq


variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {m : ℕ} {col : G → G}

section
variable [Fintype G] (T : Ctx a b c D χ m col) {Ln : Type u} [Fintype Ln] {tr₀ : Ln → Finset (G ⧸ D)}
  {l : Ln → G} {X : Finset (G ⧸ D)} {M B : ℕ} (L : Lin T tr₀ l X M B)

include L

/-- **The tree** on the vertices at nice points; `R` are pairs of vertices that are joined. -/
theorem lin_tree (hM : 10 ^ 8 ≤ M) {ι : Type*} (R : Finset ι) (z : ι → Bool → G)
    (hz : ∀ i ∈ R, ∀ s, Nice a b c D m col (z i s))
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', Quotient.mk T.setd (z i s) = Quotient.mk T.setd (z j s') → i = j ∧ s = s')
    (hX : 2000 * (X.card + 1) ≤ M) (hR : 600 * R.card ≤ M) (hB : 1600 * B ≤ M)
    (hodd : Odd (Nat.card {v // T.Outv v} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∃ t, Disjoint (tr₀ t) X ∧ ∃ σ, e = lif b c m σ (l t)) ∧
      2 * S.card + 1 = Nat.card {v // T.Outv v} - R.card ∧
      ∀ Q : Setoid (Quotient T.setd), (∀ e ∈ S, Q (Quotient.mk T.setd e) (Quotient.mk T.setd (e * a)) ∧
          Q (Quotient.mk T.setd e) (Quotient.mk T.setd (e * b * a))) →
        (∀ i ∈ R, Q (Quotient.mk T.setd (z i false)) (Quotient.mk T.setd (z i true))) →
        ∀ p q, T.Outv p → T.Outv q → Q p q := by
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  have hne : Nonempty {v // T.Outv v} := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Fintype.card_eq_zero] at hodd
    exact absurd hodd (by simp)
  obtain ⟨v₀⟩ := hne
  have N := L.dbl T v₀
  obtain ⟨S, s1, s2⟩ := dbl_tree N hM R (fun i s => vz T v₀ (z i s)) (fun i hi j hj s s' h => by
    have h := congrArg Subtype.val h
    rw [vz_val T v₀ (hz i hi s), vz_val T v₀ (hz j hj s')] at h
    exact hdis i hi j hj s s' h) hX hR hB hodd
  let f : {t : Ln // Disjoint (tr₀ t) X} × Bool → G := fun t => lif b c m t.2 (l t.1.1)
  have hf : Function.Injective f := by
    rintro ⟨⟨t, ht⟩, σ⟩ ⟨⟨t', ht'⟩, σ'⟩ h
    have z1 := T.zeta_mem
    have key : t = t' := by
      cases σ <;> cases σ' <;> simp only [f, lif, ite_true, ite_false, Bool.false_eq_true] at h
      · exact L.inj t t' 1 (one_mem _) (by rw [one_mul]; exact h)
      · exact L.inj t t' _ z1 h
      · exact (L.inj t' t _ z1 h.symm).symm
      · exact L.inj t t' 1 (one_mem _) (by rw [one_mul]; exact mul_left_cancel h)
    subst key
    have n1 := T.zeta_ne
    congr 1
    cases σ <;> cases σ' <;> simp only [f, lif, ite_true, ite_false, Bool.false_eq_true] at h
    · rfl
    · exact absurd (mul_eq_right.1 h.symm) n1
    · exact absurd (mul_eq_right.1 h) n1
    · rfl
  refine ⟨S.image f, fun e he => ?_, by rw [card_image_of_injective _ hf]; exact s1, fun Q h1 h2 p q hp hq => ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact ⟨t.1.1, t.1.2, t.2, rfl⟩
  · refine s2 (Q.comap Subtype.val) (fun t ht x hx y hy => ?_) (fun i hi => ?_) ⟨p, hp⟩ ⟨q, hq⟩
    · have h3 := h1 (f t) (mem_image_of_mem _ ht)
      have key : ∀ x ∈ dtr tr₀ X (fun t σ p => vz T v₀ (lif b c m σ (leg a b D l t p))) t,
          Q (Quotient.mk T.setd (f t)) x.1 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have h4 := L.leg_spec T hp
        rw [vz_val T v₀ (L.nice T t.1.2 hp ((lif_pt T _ _).trans h4.2))]
        have e : ∀ u v : G, lif b c m t.2 (u * v) = lif b c m t.2 u * v := fun u v => by
          unfold lif; split_ifs
          · rw [mul_assoc]
          · rfl
        rcases h4.1 with h5 | h5 | h5 <;> rw [h5]
        · rw [e]; exact h3.1
        · rw [e, e]; exact h3.2
      exact Q.trans (Q.symm (key x hx)) (key y hy)
    · change Q (vz T v₀ (z i false)).1 (vz T v₀ (z i true)).1
      rw [vz_val T v₀ (hz i hi _), vz_val T v₀ (hz i hi _)]
      exact h2 i hi

end

end lin

end ReflTop
