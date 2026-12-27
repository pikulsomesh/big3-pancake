import OrderSix.Cuts

/-! Lemma 5 of `lovasz/order6/ORDER6.md`: for orders 8 and 5, at least four free triples leave a set of
points outside the face. -/

namespace OrderSix

universe u

open Finset HardCase PathTheorem
open Face (nZ FF zz n1 cr)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {Z : Finset V}

lemma ite_four {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s] (k1 : p → r ∨ s) (k2 : q → r ∨ s) (k3 : p → q → r ∧ s) :
    (if p then 1 else 0) + (if q then 1 else 0) ≤ (if r then 1 else 0) + (if s then 1 else 0) := by
  by_cases h1 : p <;> by_cases h2 : q <;> by_cases h3 : r <;> by_cases h4 : s <;> simp_all

lemma FF_union (A B : Finset V) : FF τ Z (A ∩ B) + FF τ Z (A ∪ B) ≤ FF τ Z A + FF τ Z B := by
  simp only [FF, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have k1 : (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A ∩ B) ∧ ∃ x ∈ τ t, x ∉ A ∩ B ∧ x ∉ Z) →
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) ∨
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z) := by
    rintro ⟨h0, ⟨x, hx, h1⟩, y, hy, h2, h3⟩
    rw [mem_inter] at h1 h2
    by_cases h : y ∈ A
    · exact Or.inr ⟨h0, ⟨x, hx, h1.2⟩, y, hy, fun h' => h2 ⟨h, h'⟩, h3⟩
    · exact Or.inl ⟨h0, ⟨x, hx, h1.1⟩, y, hy, h, h3⟩
  have k2 : (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A ∪ B) ∧ ∃ x ∈ τ t, x ∉ A ∪ B ∧ x ∉ Z) →
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) ∨
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z) := by
    rintro ⟨h0, ⟨x, hx, h1⟩, y, hy, h2, h3⟩
    rw [mem_union] at h1 h2
    push Not at h2
    rcases h1 with h1 | h1
    · exact Or.inl ⟨h0, ⟨x, hx, h1⟩, y, hy, h2.1, h3⟩
    · exact Or.inr ⟨h0, ⟨x, hx, h1⟩, y, hy, h2.2, h3⟩
  have k3 : (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A ∩ B) ∧ ∃ x ∈ τ t, x ∉ A ∩ B ∧ x ∉ Z) →
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A ∪ B) ∧ ∃ x ∈ τ t, x ∉ A ∪ B ∧ x ∉ Z) →
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z) ∧
      (nZ τ Z t ≤ 1 ∧ (∃ x ∈ τ t, x ∈ B) ∧ ∃ x ∈ τ t, x ∉ B ∧ x ∉ Z) := by
    rintro ⟨h0, ⟨x, hx, h1⟩, -⟩ ⟨-, -, y, hy, h2, h3⟩
    rw [mem_inter] at h1
    rw [mem_union] at h2
    push Not at h2
    exact ⟨⟨h0, ⟨x, hx, h1.1⟩, y, hy, h2.1, h3⟩, h0, ⟨x, hx, h1.2⟩, y, hy, h2.2, h3⟩
  exact ite_four k1 k2 k3

/-- the other side of a set -/
lemma FF_other (A : Finset V) (hA : ∀ z ∈ Z, z ∉ A) :
    FF τ Z (univ.filter fun x => x ∉ Z ∧ x ∉ A) = FF τ Z A := by
  unfold FF
  congr 1; ext t
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, ⟨x, hx, h1, h2⟩, y, hy, h3, h4⟩
    exact ⟨h0, ⟨y, hy, by by_contra h; exact h3 ⟨h4, h⟩⟩, x, hx, h2, h1⟩
  · rintro ⟨h0, ⟨x, hx, h1⟩, y, hy, h3, h4⟩
    exact ⟨h0, ⟨y, hy, h4, h3⟩, x, hx, fun h => h.2 h1, fun h => hA x h h1⟩

end

variable {G : Type u} [Group G] [Fintype G]

/-- A set that is a union of cosets of a subgroup. -/
lemma dvd_of_left (K : Subgroup G) (C : Finset G) (h : ∀ k ∈ K, ∀ g ∈ C, k * g ∈ C) :
    Nat.card K ∣ C.card := by
  let q : G → Quotient (QuotientGroup.rightRel K) := Quotient.mk _
  rw [card_eq_sum_card_image q C]
  refine dvd_sum fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
  refine dvd_of_eq ?_
  rw [Nat.card_eq_fintype_card, ← card_univ]
  refine card_bij (fun (k : K) _ => k.1 * g) (fun k _ => mem_filter.2 ⟨h _ k.2 _ hg, ?_⟩)
    (fun k _ k' _ e => Subtype.ext (mul_right_cancel e)) fun x hx => ?_
  · refine Quotient.sound ((QuotientGroup.rightRel_apply).2 ?_)
    rw [mul_inv_rev, mul_inv_cancel_left]; exact K.inv_mem k.2
  · have := (QuotientGroup.rightRel_apply).1 (Quotient.exact (mem_filter.1 hx).2)
    exact ⟨⟨x * g⁻¹, by have := K.inv_mem this; simpa using this⟩, mem_univ _, by simp⟩

lemma dvd_of_right (K : Subgroup G) (C : Finset G) (h : ∀ k ∈ K, ∀ g ∈ C, g * k ∈ C) :
    Nat.card K ∣ C.card := by
  have := dvd_of_left K (C.image fun g => g⁻¹) fun k hk g hg => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    exact mem_image.2 ⟨x * k⁻¹, h _ (K.inv_mem hk) _ hx, by group⟩
  rwa [card_image_of_injective _ inv_injective] at this

variable {a b c : G} {D : Subgroup G}

/-- The order of `⟨a, c⟩`. -/
lemma FaceG.card_E {n l : ℕ} (H : FaceG a b c D n l) :
    Nat.card (Subgroup.closure ({a, c} : Set G)) = 2 * l := by
  rw [card_dihedral H.swap, H.order]

/-- **Lemma 5.** Four triples or none leave a set of points outside the face, for `n = 5`, `l = 8`. -/
theorem FaceG.lemma5 (H : FaceG a b c D 5 8)
    (hpos : ∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) → A.Nonempty →
      (∃ x, x ∉ ring a c D ∧ x ∉ A) → 0 < FF (tri a b D) (ring a c D) A)
    (hsize : ∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) →
      A.card * (5 * 6) + A.card * 6 ≤ A.card * A.card * 6 + FF (tri a b D) (ring a c D) A +
        zz (tri a b D) (ring a c D) A)
    (hzz : ∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) →
      zz (tri a b D) (ring a c D) A ≤ A.card * 6)
    (hcut : ∀ A : Finset (G ⧸ D), 3 ≤ A.card → 3 ≤ Aᶜ.card → 24 * 6 ≤ 2 * cr (tri a b D) A)
    (A₀ : Finset (G ⧸ D)) (h1 : ∀ z ∈ ring a c D, z ∉ A₀) (h2 : A₀.Nonempty)
    (h3 : ∃ x, x ∉ ring a c D ∧ x ∉ A₀) : 24 ≤ FF (tri a b D) (ring a c D) A₀ := by
  by_contra hcon
  push Not at hcon
  set Z := ring a c D with hZ
  set E := Subgroup.closure ({a, c} : Set G) with hE
  set F := FF (tri a b D) Z with hF
  let 𝓕 : Finset (Finset (G ⧸ D)) := univ.filter fun A =>
    (∀ z ∈ Z, z ∉ A) ∧ A.Nonempty ∧ (∃ x, x ∉ Z ∧ x ∉ A) ∧ F A < 24
  let N := Fintype.card (G ⧸ D) + 1
  obtain ⟨A, hAF, hmin⟩ := exists_min_image 𝓕 (fun A => F A * N + A.card)
    ⟨A₀, mem_filter.2 ⟨mem_univ _, h1, h2, h3, hcon⟩⟩
  obtain ⟨-, k1, k2, k3, k4⟩ := mem_filter.1 hAF
  have hlt : ∀ B : Finset (G ⧸ D), B.card < N := fun B => Nat.lt_succ_of_le (card_le_univ B)
  have hle : ∀ B : Finset (G ⧸ D), (∀ z ∈ Z, z ∉ B) → B.Nonempty → (∃ x, x ∉ Z ∧ x ∉ B) →
      F A ≤ F B ∧ (B.card < A.card → F A < F B) := by
    intro B b1 b2 b3
    by_cases h : F B < 24
    · have h4 := hmin B (mem_filter.2 ⟨mem_univ _, b1, b2, b3, h⟩)
      change F A * N + A.card ≤ F B * N + B.card at h4
      have := hlt A
      have := hlt B
      constructor
      · by_contra h5
        push Not at h5
        have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h5)
        rw [Nat.succ_mul] at this
        omega
      · intro h6
        by_contra h5
        push Not at h5
        have := Nat.mul_le_mul_right N h5
        omega
    · constructor
      · omega
      · intro; omega
  -- at most half of the points
  set A' := univ.filter fun x => x ∉ Z ∧ x ∉ A with hA'
  have hA'Z : ∀ z ∈ Z, z ∉ A' := fun z hz h => (mem_filter.1 h).2.1 hz
  have hhalf : A.card ≤ A'.card := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := k3
    obtain ⟨y, hy⟩ := k2
    have h4 := (hle A' hA'Z ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
      ⟨y, fun h => k1 y h hy, fun h => (mem_filter.1 h).2.2 hy⟩).2 h
    rw [hF, FF_other A k1] at h4
    exact lt_irrefl _ h4
  let tr : G → Finset (G ⧸ D) → Finset (G ⧸ D) := fun x B => B.image fun p => x • p
  have mtr : ∀ (x : G) (B : Finset (G ⧸ D)) p, x • p ∈ tr x B ↔ p ∈ B := fun x B p => by
    simp only [tr, mem_image]
    exact ⟨fun ⟨q, h, e⟩ => (MulAction.injective x e) ▸ h, fun h => ⟨p, h, rfl⟩⟩
  have hnZ : ∀ e ∈ E, ∀ g, nZ (tri a b D) Z (e * g) = nZ (tri a b D) Z g := by
    intro e he g
    symm
    refine card_bij (fun p _ => e • p) (fun p hp => ?_) (fun _ _ _ _ h => MulAction.injective e h)
      fun q hq => ?_
    · obtain ⟨h4, h5⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨(Pts.mem_tri_smul e g p).2 h4, (smul_ring he p).2 h5⟩
    · obtain ⟨h4, h5⟩ := mem_filter.1 hq
      refine ⟨e⁻¹ • q, mem_filter.2 ⟨?_, ?_⟩, by simp⟩
      · rw [← Pts.mem_tri_smul e]; simpa using h4
      · rw [← smul_ring he]; simpa using h5
  have hex : ∀ (x g : G) (Q : G ⧸ D → Prop),
      (∃ p ∈ tri a b D (x * g), Q p) ↔ ∃ p ∈ tri a b D g, Q (x • p) := by
    intro x g Q
    constructor
    · rintro ⟨p, hp, hq⟩
      refine ⟨x⁻¹ • p, ?_, by simpa using hq⟩
      rw [← Pts.mem_tri_smul x]; simpa using hp
    · rintro ⟨p, hp, hq⟩; exact ⟨x • p, (Pts.mem_tri_smul x g p).2 hp, hq⟩
  have hbij : ∀ x : G, Function.Bijective fun g : G => x * g := fun x => Group.mulLeft_bijective x
  -- a flag that is counted
  have hflag : ∀ e ∈ E, ∀ (B : Finset (G ⧸ D)) g,
      (nZ (tri a b D) Z (e * g) ≤ 1 ∧ (∃ x ∈ tri a b D (e * g), x ∈ tr e B) ∧
        ∃ x ∈ tri a b D (e * g), x ∉ tr e B ∧ x ∉ Z) ↔
      (nZ (tri a b D) Z g ≤ 1 ∧ (∃ x ∈ tri a b D g, x ∈ B) ∧ ∃ x ∈ tri a b D g, x ∉ B ∧ x ∉ Z) := by
    intro e he B g
    rw [hnZ e he, hex e g (fun x => x ∈ tr e B), hex e g (fun x => x ∉ tr e B ∧ x ∉ Z)]
    simp only [mtr, hZ, smul_ring he]
  have hFtr : ∀ e ∈ E, ∀ B, F (tr e B) = F B := by
    intro e he B
    simp only [hF, FF, card_filter]
    rw [← (hbij e).sum_comp]
    exact sum_congr rfl fun g _ => if_congr (hflag e he B g) rfl rfl
  have hncard : ∀ e, (tr e A).card = A.card := fun e => card_image_of_injective _ (MulAction.injective e)
  have htrZ : ∀ e ∈ E, ∀ z ∈ Z, z ∉ tr e A := by
    intro e he z hz h
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    exact k1 p ((smul_ring he p).1 hz) hp
  -- translates are equal or disjoint
  have hdis : ∀ e ∈ E, tr e A ≠ A → Disjoint A (tr e A) := by
    intro e he hne
    by_contra hnd
    rw [not_disjoint_iff] at hnd
    obtain ⟨p, hp, hp'⟩ := hnd
    set B := tr e A with hB
    have c1 := card_union_add_card_inter A B
    have c4 : 0 < (A ∩ B).card := card_pos.2 ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
    have c5 : (A ∩ B).card < A.card := by
      refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => hne ?_⟩)
      exact (eq_of_subset_of_card_le (inter_eq_left.1 h) (hncard e).le).symm
    obtain ⟨x, hx⟩ := k3
    have s1 := (hle (A ∩ B) (fun z hz h => k1 z hz (mem_inter.1 h).1) ⟨p, mem_inter.2 ⟨hp, hp'⟩⟩
      ⟨x, hx.1, fun h => hx.2 (mem_inter.1 h).1⟩).2 c5
    have hUZ : ∀ z ∈ Z, z ∉ A ∪ B := fun z hz h => by
      rcases mem_union.1 h with h | h
      · exact k1 z hz h
      · exact htrZ e he z hz h
    have s2 := (hle (A ∪ B) hUZ ⟨p, mem_union_left _ hp⟩ (by
      by_contra hn
      push Not at hn
      have c6 : A ∪ A' ⊆ A ∪ B := by
        intro y hy
        rcases mem_union.1 hy with h | h
        · exact mem_union_left _ h
        · exact hn y (mem_filter.1 h).2.1
      have c7 := card_le_card c6
      rw [card_union_of_disjoint (disjoint_left.2 fun y h h' => (mem_filter.1 h').2.2 h)] at c7
      have : B.card = A.card := hncard e
      omega)).1
    have s3 := FF_union (τ := tri a b D) (Z := Z) A B
    have s4 := hFtr e he A
    change F (A ∩ B) + F (A ∪ B) ≤ F A + F B at s3
    rw [s4] at s3
    omega
  -- the stabiliser
  let T : Subgroup G := 
    { carrier := {e | e ∈ E ∧ tr e A = A}
      one_mem' := ⟨E.one_mem, by ext p; simp [tr]⟩
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨E.mul_mem hx hy, ?_⟩
        have : tr (x * y) A = tr x (tr y A) := by simp only [tr, image_image]; congr 1; ext p; simp [mul_smul]
        rw [this, hy', hx']
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨E.inv_mem hx, ?_⟩
        have : tr x⁻¹ (tr x A) = A := by simp only [tr, image_image]; ext p; simp
        nth_rewrite 1 [← hx']; exact this }
  have hTE : T ≤ E := fun x hx => hx.1
  have hT16 : Nat.card T ∣ 16 := by
    have := Subgroup.card_dvd_of_le hTE
    rwa [H.card_E] at this
  let C : Finset G := univ.filter fun g => nZ (tri a b D) Z g ≤ 1 ∧ (∃ x ∈ tri a b D g, x ∈ A) ∧
    ∃ x ∈ tri a b D g, x ∉ A ∧ x ∉ Z
  have hTC : Nat.card T ∣ F A := by
    refine dvd_of_left T C fun k hk g hg => ?_
    have h4 := (hflag k hk.1 A g).2 (mem_filter.1 hg).2
    rw [hk.2] at h4
    exact mem_filter.2 ⟨mem_univ _, h4⟩
  have h3C : 3 ∣ F A := by
    have ho : orderOf (a * b) = 3 := by
      refine orderOf_eq_prime ?_ fun h => H.I.ab ?_
      · have := H.braid
        calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = 1 := by rw [← this]; simp only [mul_assoc]; simp [← mul_assoc, H.a2, H.b2]
      · rw [← inv_eq_of_mul_eq_one_left H.b2]; exact eq_inv_of_mul_eq_one_left h
    rw [← ho, ← Nat.card_zpowers]
    have hinv : ∀ y : G, (∀ g, tri a b D (g * y) = tri a b D g) → ∀ g ∈ C, g * y ∈ C := by
      intro y hy g hg
      have := (mem_filter.1 hg).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      unfold nZ at *
      rw [hy]; exact this
    refine dvd_of_right _ C fun k hk g hg => ?_
    have : ∀ g, tri a b D (g * k) = tri a b D g := by
      have hpow : ∀ (j : ℕ) g, tri a b D (g * (a * b) ^ j) = tri a b D g := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => intro g; rw [pow_succ, ← mul_assoc, ← mul_assoc, H.tri_b, H.tri_a, ih]
      have hfin : k ∈ Submonoid.powers (a * b) := by
        rw [mem_powers_iff_mem_zpowers]; exact hk
      obtain ⟨j, hj⟩ := hfin
      intro g
      rw [← hj]; exact hpow j g
    exact hinv k this g hg
  have hFpos : 0 < F A := hpos A k1 k2 k3
  have hT4 : Nat.card T ≤ 4 := by
    have h5 : Nat.card T ≤ 16 := Nat.le_of_dvd (by norm_num) hT16
    generalize Nat.card T = t at *
    generalize F A = f at *
    interval_cases t <;> omega
  -- four disjoint translates
  let 𝓣 : Finset (Finset (G ⧸ D)) := (univ.filter fun e => e ∈ E).image fun e => tr e A
  have hcard𝓣 : 16 ≤ 𝓣.card * Nat.card T := by
    have h5 : (univ.filter fun e => e ∈ E).card = 16 := by
      have := H.card_E
      rw [← hE, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      rw [this]
    rw [← h5, card_eq_sum_card_image (fun e => tr e A), ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun B hB => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hB
    have he := (mem_filter.1 he).2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card_of_injOn (fun f => e⁻¹ * f) (fun f hf => ?_) fun _ _ _ _ h => mul_left_cancel h
    obtain ⟨h6, h7⟩ := mem_filter.1 hf
    have h6 := (mem_filter.1 h6).2
    refine mem_filter.2 ⟨mem_univ _, E.mul_mem (E.inv_mem he) h6, ?_⟩
    have : tr (e⁻¹ * f) A = tr e⁻¹ (tr f A) := by
      simp only [tr, image_image]; congr 1; ext p; simp [mul_smul]
    rw [this, h7]
    simp only [tr, image_image]; ext p; simp
  have h4𝓣 : 4 ≤ 𝓣.card := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul (Nat.le_of_lt_succ h) hT4
    omega
  have hz : ∀ e ∈ E, n1 (tri a b D) Z (tr e A) = n1 (tri a b D) Z A ∧
      zz (tri a b D) Z (tr e A) = zz (tri a b D) Z A := by
    intro e he
    constructor
    · simp only [n1]
      rw [← (hbij e).sum_comp]
      refine sum_congr rfl fun g _ => ?_
      rw [hnZ e he]
      congr 1
      symm
      refine card_bij (fun p _ => e • p) (fun p hp => ?_) (fun _ _ _ _ h => MulAction.injective e h)
        fun q hq => ?_
      · obtain ⟨h4, h5⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨(Pts.mem_tri_smul e g p).2 h4, (mtr e A p).2 h5⟩
      · obtain ⟨h4, h5⟩ := mem_filter.1 hq
        refine ⟨e⁻¹ • q, mem_filter.2 ⟨?_, ?_⟩, by simp⟩
        · rw [← Pts.mem_tri_smul e]; simpa using h4
        · rw [← mtr e]; simpa using h5
    · simp only [zz, card_filter]
      rw [← (hbij e).sum_comp]
      refine sum_congr rfl fun g _ => ?_
      refine if_congr ?_ rfl rfl
      rw [hnZ e he, hex e g (fun x => x ∈ tr e A)]
      simp only [mtr]
  have hmem : ∀ B ∈ 𝓣, ∃ e ∈ E, B = tr e A := fun B hB => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hB; exact ⟨e, (mem_filter.1 he).2, rfl⟩
  have hAZ' : ∀ B ∈ 𝓣, ∀ z ∈ Z, z ∉ id B := fun B hB => by
    obtain ⟨e, he, rfl⟩ := hmem B hB; exact htrZ e he
  have hdis' : ∀ B ∈ 𝓣, ∀ C ∈ 𝓣, B ≠ C → Disjoint (id B) (id C) := by
    intro B hB C hC hne
    obtain ⟨e, he, rfl⟩ := hmem B hB
    obtain ⟨f, hf, rfl⟩ := hmem C hC
    have h5 : tr f A = tr e (tr (e⁻¹ * f) A) := by simp only [tr, image_image]; congr 1; ext p; simp [mul_smul]
    have h6 : tr (e⁻¹ * f) A ≠ A := fun h => hne (by rw [h5, h])
    have h7 := hdis _ (E.mul_mem (E.inv_mem he) hf) h6
    rw [h5, disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact disjoint_left.1 h7 hq ((mtr e _ q).1 hp')
  have t1 := FaceSmall.n1_all (τ := tri a b D) 𝓣 id hAZ' hdis'
  have t2 := FaceSmall.zz_all (τ := tri a b D) 𝓣 id hAZ' hdis' H.tri_card
  have t3 := H.zeta
  have t4 : ∑ B ∈ 𝓣, n1 (tri a b D) Z (id B) = 𝓣.card * n1 (tri a b D) Z A := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun B hB => by obtain ⟨e, he, rfl⟩ := hmem B hB; exact (hz e he).1
  have t5 : ∑ B ∈ 𝓣, zz (tri a b D) Z (id B) = 𝓣.card * zz (tri a b D) Z A := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun B hB => by obtain ⟨e, he, rfl⟩ := hmem B hB; exact (hz e he).2
  have t6 := Nat.mul_le_mul_right (n1 (tri a b D) Z A) h4𝓣
  have t7 := Nat.mul_le_mul_right (zz (tri a b D) Z A) h4𝓣
  have hA3 : 3 ≤ A.card := by
    have h5 := hsize A k1
    have h6 := hzz A k1
    have h7 := card_pos.2 k2
    change _ ≤ _ + F A + _ at h5
    by_contra h
    push Not at h
    interval_cases A.card <;> omega
  have hAc : 3 ≤ Aᶜ.card := by
    have h5 : Z ⊆ Aᶜ := fun z hz => mem_compl.2 (k1 z hz)
    have := card_le_card h5
    rw [H.card_ring] at this
    omega
  have t8 := hcut A hA3 hAc
  have t9 := FaceSmall.cross H.tri_card A k1
  change _ ≤ 2 * F A + _ + _ at t9
  rw [t4] at t1
  rw [t5] at t2
  change n1 (tri a b D) Z Zᶜ + 2 * zz (tri a b D) Z Zᶜ + _ ≤ _ at t3
  omega

end OrderSix
