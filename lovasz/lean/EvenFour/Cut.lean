import VertexLink.Graph

/-! Edge cuts of an arc-transitive graph, without a condition on the links. The lemmas are those of
`VertexLink.Graph`. -/

namespace EvenFour

open Finset VertexLink
open Classical

/-- an arc-transitive graph of degree `m` -/
structure AT (G : Type*) [Group G] {V : Type*} [Fintype V] [MulAction G V] (E : V → V → Prop) (m : ℕ) : Prop where
  arc : Tutte.ArcTr G E m
  symm : ∀ x y, E x y → E y x

variable {V : Type*} [Fintype V] {G : Type*} [Group G] [MulAction G V] {E : V → V → Prop} {m : ℕ}

namespace AT
variable (H : AT G E m)
include H

lemma deg (x : V) : (nb E x).card = m := H.arc.out x

lemma out_add_ins (C : Finset V) : out E C + ins E C = m * C.card := by
  rw [out, ins, ← sum_add_distrib, sum_congr rfl fun x _ => (card_sdiff_add_card_inter _ _).trans (H.deg x),
    sum_const, smul_eq_mul, mul_comm]

lemma out_compl (C : Finset V) : out E Cᶜ = out E C := by
  rw [out_eq, out_eq]
  refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
  · simp only [mem_filter, mem_product, compl_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, H.symm _ _ hp.2⟩
  · simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · simp only [mem_filter, mem_product, compl_compl] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, H.symm _ _ hp.2⟩, rfl⟩

lemma out_smul (g : G) (C : Finset V) : out E (C.image fun x => g • x) = out E C := by
  have hi : ∀ x, g • x ∈ C.image (fun x => g • x) ↔ x ∈ C := fun x => by simp [smul_left_cancel_iff]
  rw [out, sum_image fun x _ y _ h => MulAction.injective g h]
  refine sum_congr rfl fun x _ => ?_
  symm
  refine card_bij (fun y _ => g • y) (fun y hy => ?_) (fun _ _ _ _ h => MulAction.injective g h) fun y hy => ?_
  · rw [mem_sdiff, mem_nb] at hy ⊢
    exact ⟨H.arc.inv g _ _ hy.1, by rw [hi]; exact hy.2⟩
  · rw [mem_sdiff, mem_nb] at hy
    refine ⟨g⁻¹ • y, ?_, smul_inv_smul g y⟩
    rw [mem_sdiff, mem_nb, ← hi, smul_inv_smul]
    exact ⟨by have := H.arc.inv g⁻¹ _ _ hy.1; rwa [inv_smul_smul] at this, hy.2⟩

lemma out_sdiff (A B : Finset V) : out E (A \ B) + out E (B \ A) ≤ out E A + out E B := by
  have h := Surf.out_union (E := E) A Bᶜ
  have e1 : A ∪ Bᶜ = (B \ A)ᶜ := by ext x; simp; tauto
  have e2 : A ∩ Bᶜ = A \ B := by ext x; simp
  rw [e1, e2, H.out_compl, H.out_compl] at h
  omega

/-- **Lemma 1″ of `EVEN.md`** for arcs: a bound for the sets of `k` to `2k - 2` points gives a bound for all sets
with at least `k` points inside and outside. -/
theorem cut_general {k t : ℕ} (hk : 1 ≤ k) (ht : t ≤ k * m)
    (hsmall : ∀ A : Finset V, k ≤ A.card → A.card + 2 ≤ 2 * k → t ≤ out E A)
    (A : Finset V) (hA : k ≤ A.card) (hA' : k ≤ Aᶜ.card) : t ≤ out E A := by
  by_contra hcon
  push Not at hcon
  let 𝓕 : Finset (Finset V) := univ.filter fun A => k ≤ A.card ∧ k ≤ Aᶜ.card ∧ out E A < t
  let M := Fintype.card V + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => out E A * M + A.card)
    ⟨A, mem_filter.2 ⟨mem_univ _, hA, hA', hcon⟩⟩
  obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset V, B.card < M := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset V, k ≤ B.card → k ≤ Bᶜ.card → out E A ≤ out E B ∧
      (B.card < A.card → out E A < out E B) := by
    intro B h1 h2
    by_cases h3 : out E B < t
    · have h4 := hmin B (mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩)
      have h5 := hlt B
      have h6 := hlt A
      constructor
      · by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        rw [Nat.succ_mul] at this
        omega
      · intro h8
        by_contra h7
        push Not at h7
        have := Nat.mul_le_mul_right M h7
        omega
    · exact ⟨by omega, fun _ => by omega⟩
  have hcc := card_add_card_compl A
  have hAc : A.card ≤ Aᶜ.card := by
    by_contra h
    have := (hle Aᶜ k2 (by rwa [compl_compl])).2 (by omega)
    rw [H.out_compl] at this
    omega
  have hsize : 2 * k ≤ A.card + 1 := by
    by_contra h
    have := hsmall A k1 (by omega)
    omega
  -- translates are equal or disjoint
  have htr : ∀ x : G, (∃ p, p ∈ A ∧ p ∈ A.image fun p => x • p) → (A.image fun p => x • p) = A := by
    rintro x ⟨p, hp, hp'⟩
    by_contra hne
    set B := A.image fun p => x • p with hB
    have hBc : B.card = A.card := card_image_of_injective _ (MulAction.injective x)
    have hBcr : out E B = out E A := H.out_smul x A
    have c1 := card_union_add_card_inter A B
    have c2 := card_sdiff_add_card_inter A B
    have c3 := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at c3
    have c5 : (A ∩ B).card < A.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) hBc.le).symm
    have comp : ∀ C : Finset V, C ⊆ A → k ≤ Cᶜ.card := fun C hC =>
      k2.trans (card_le_card (compl_subset_compl.2 hC))
    by_cases h3 : k ≤ (A ∩ B).card
    · have s1 := Surf.out_union (E := E) A B
      have s2 := (hle (A ∩ B) h3 (comp _ inter_subset_left)).2 c5
      have c6 := card_add_card_compl (A ∪ B)
      have s3 := (hle (A ∪ B) (by omega) (by omega)).1
      omega
    · have s1 := H.out_sdiff A B
      have c4 : 0 < (A ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
      have s2 := (hle (A \ B) (by omega) (comp _ sdiff_subset)).2 (by omega)
      have s3 := (hle (B \ A) (by omega) (by
        refine k1.trans (card_le_card fun q hq => ?_)
        rw [mem_compl, mem_sdiff]; tauto)).2 (by omega)
      omega
  by_cases hin : ∃ p ∈ A, ∃ q ∈ A, E p q
  · -- then `A` is everything
    obtain ⟨p, hp, q, hq, hpq⟩ := hin
    obtain ⟨y, hy⟩ := H.arc.conn A ⟨p, hp⟩ (by
      rintro rfl
      rw [compl_univ, card_empty] at k2; omega)
    obtain ⟨hyA, x, hx, hxy⟩ := Tutte.mem_bdry.1 hy
    obtain ⟨g, rfl, rfl⟩ := H.arc.tr p q x y hpq hxy
    have := htr g ⟨_, hx, mem_image_of_mem _ hp⟩
    exact hyA (this ▸ mem_image_of_mem _ hq)
  · push Not at hin
    have : ins E A = 0 := sum_eq_zero fun x hx => by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_inter, mem_nb] at hy
      exact hin x hx y hy.2 hy.1
    have h1 := H.out_add_ins A
    have := Nat.mul_le_mul_right m k1
    rw [mul_comm m] at h1
    omega

omit H in
/-- **Cuts of a cubic graph.** At least four edges leave a set if it and its complement have two vertices. -/
theorem cut_four (H : AT G E 3) (A : Finset V) (hA : 2 ≤ A.card) (hA' : 2 ≤ Aᶜ.card) : 4 ≤ out E A := by
  refine H.cut_general (k := 2) (by norm_num) (by norm_num) (fun B hB hB' => ?_) A hA hA'
  have h1 := H.out_add_ins B
  have h2 : ins E B ≤ ∑ _x ∈ B, 1 := by
    refine sum_le_sum fun x hx => ?_
    have : nb E x ∩ B ⊆ B.erase x := fun y hy => by
      obtain ⟨h3, h4⟩ := mem_inter.1 hy
      exact mem_erase.2 ⟨fun h => H.arc.irr x (by rw [h] at h3; exact mem_nb.1 h3), h4⟩
    have := card_le_card this
    rw [card_erase_of_mem hx] at this
    omega
  rw [← card_eq_sum_ones] at h2
  omega

end AT

end EvenFour
