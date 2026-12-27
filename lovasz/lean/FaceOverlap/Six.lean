import FaceOverlap.Split
import FaceOverlap.Main

/-! Lemma 6 of `lovasz/FACE_OVERLAP.md`: the conditions of Theorem 4 hold for a face. -/

namespace FaceOverlap

universe u

open Finset HardCase
open TheoremD (Invs)
open HardCase.Pts (Kept)
open FaceAny (Arc)
open FaceSmall (unit unit_mul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (N : Subgroup G) [N.Normal] [Fintype G]

/-- the face of `G/N` that contains `g` -/
abbrev fc (a c : G) (g : G) : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G)) := ((g : G) : G ⧸ N)

/-- A face of `G` that has points in both sets has at least `2 |N ∩ D|` crossing flags in each direction. -/
lemma face_flags (I : Invs a b c) (hN : N ≤ Subgroup.zpowers (a * c)) (hK : Fixes N D) (hcD : c ∈ D)
    (haR : a ∉ Subgroup.zpowers (a * c)) {W W' : Finset (G ⧸ D)} {g : G}
    (hg : ∀ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∉ W → ((g * e : G) : G ⧸ D) ∈ W')
    (hdis : Disjoint W W')
    (h1 : ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∈ W)
    (h2 : ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∈ W') :
    2 * Nat.card (N ⊓ D : Subgroup G) ≤ (univ.filter fun h : G => ((h : G ⧸ D) ∈ W ∧
      ((h * a : G) : G ⧸ D) ∈ W') ∧ fc N a c h = fc N a c g).card := by
  have pc : ∀ x : G, ((x * c : G) : G ⧸ D) = x := fun x => QuotientGroup.mk_mul_of_mem x hcD
  have hrot : ∀ n : ℤ, (a * c) ^ n ∈ Subgroup.closure ({a, c} : Set G) := fun n =>
    (mem_dihedral I.a2 I.c2).2 ⟨n, Or.inl rfl⟩
  have haE : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have aa : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, I.a2, mul_one]
  set s : ℤ → Prop := fun n => ((g * (a * c) ^ n : G) : G ⧸ D) ∈ W with hs
  have rot : ∀ {S : Finset (G ⧸ D)}, (∃ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∈ S) →
      ∃ n : ℤ, ((g * (a * c) ^ n : G) : G ⧸ D) ∈ S := by
    rintro S ⟨e, he, h⟩
    obtain ⟨n, rfl | rfl⟩ := (mem_dihedral I.a2 I.c2).1 he
    · exact ⟨n, h⟩
    · rw [← mul_assoc, pc] at h; exact ⟨n, h⟩
  have step : ∀ n : ℤ, ((g * (a * c) ^ n * a : G) : G ⧸ D) = (g * (a * c) ^ (n + 1) : G) := fun n => by
    rw [← pc (g * (a * c) ^ n * a), zpow_add_one]; simp only [mul_assoc]
  have hper : ∀ n, s (n + orderOf (a * c)) ↔ s n := fun n => by
    simp only [hs]; rw [zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  obtain ⟨i, hi⟩ := rot h1
  obtain ⟨j, hj⟩ := rot h2
  have hj : ¬ s j := fun h => disjoint_left.1 hdis h hj
  have hpos := orderOf_pos (a * c)
  obtain ⟨n, n1, n2⟩ := change hpos hper hi hj
  obtain ⟨m, m1, m2⟩ := change (s := fun n => ¬ s n) hpos (fun n => not_congr (hper n)) hj (not_not.2 hi)
  have m2 : s (m + 1) := not_not.1 m2
  let x : Bool → G := fun t => if t then g * (a * c) ^ n else g * (a * c) ^ m * a
  have hx : ∀ t, ((x t : G) : G ⧸ D) ∈ W ∧ ((x t * a : G) : G ⧸ D) ∈ W' := by
    rintro (_ | _)
    · refine ⟨?_, ?_⟩
      · change ((g * (a * c) ^ m * a : G) : G ⧸ D) ∈ W; rw [step]; exact m2
      · change ((g * (a * c) ^ m * a * a : G) : G ⧸ D) ∈ W'; rw [aa]; exact hg _ (hrot m) m1
    · refine ⟨n1, ?_⟩
      change ((g * (a * c) ^ n * a : G) : G ⧸ D) ∈ W'; rw [step]; exact hg _ (hrot _) n2
  have hxE : ∀ t, ∃ e ∈ Subgroup.closure ({a, c} : Set G), x t = g * e := by
    rintro (_ | _)
    · exact ⟨_, Subgroup.mul_mem _ (hrot m) haE, mul_assoc _ _ _⟩
    · exact ⟨_, hrot n, rfl⟩
  have e0 : 2 * Nat.card (N ⊓ D : Subgroup G) = (univ : Finset (Bool × (N ⊓ D : Subgroup G))).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Nat.card_eq_fintype_card]
  rw [e0]
  refine card_le_card_of_injOn (fun t => t.2.1 * x t.1) ?_ ?_
  · rintro ⟨t, k, hk1, hk2⟩ -
    refine mem_filter.2 ⟨mem_univ _, ⟨?_, ?_⟩, ?_⟩
    · have := fix_smul N hK hk1 hk2 ((x t : G) : G ⧸ D)
      change k • ((x t : G) : G ⧸ D) ∈ W
      rw [this]; exact (hx t).1
    · have := fix_smul N hK hk1 hk2 ((x t * a : G) : G ⧸ D)
      change ((k * x t * a : G) : G ⧸ D) ∈ W'
      rw [mul_assoc]
      change k • ((x t * a : G) : G ⧸ D) ∈ W'
      rw [this]; exact (hx t).2
    · obtain ⟨e, he, h⟩ := hxE t
      change fc N a c (k * x t) = _
      rw [h]
      refine (QuotientGroup.eq.2 (?_ : (g : G ⧸ N)⁻¹ * ((k * (g * e) : G) : G ⧸ N) ∈ im N _)).symm
      refine ⟨e, he, ?_⟩
      change ((e : G) : G ⧸ N) = _
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).2 hk1, one_mul, QuotientGroup.mk_mul,
        inv_mul_cancel_left]
  · have key : ∀ k ∈ N, ∀ k' ∈ N, k * x true ≠ k' * x false := by
      intro k hk k' hk' e
      have e : k * (g * (a * c) ^ n) = k' * (g * (a * c) ^ m * a) := e
      have e1 : a = (a * c) ^ (-m) * (g⁻¹ * (k'⁻¹ * k) * g⁻¹⁻¹) * (a * c) ^ n := by
        have : g * (a * c) ^ m * a = k'⁻¹ * (k * (g * (a * c) ^ n)) := by rw [e, inv_mul_cancel_left]
        have h : a = (g * (a * c) ^ m)⁻¹ * (g * (a * c) ^ m * a) := by rw [inv_mul_cancel_left]
        rw [this] at h
        rw [zpow_neg]
        refine h.trans ?_
        group
      refine haR ((congrArg (· ∈ Subgroup.zpowers (a * c)) e1).mpr <| Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) (hN ?_)) (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _))
      exact ‹N.Normal›.conj_mem _ (N.mul_mem (N.inv_mem hk') hk) _
    rintro ⟨t, k, hk⟩ - ⟨t', k', hk'⟩ - e
    have e : k * x t = k' * x t' := e
    rcases t with _ | _ <;> rcases t' with _ | _
    · have := mul_right_cancel e; subst this; rfl
    · exact (key _ hk'.1 _ hk.1 e.symm).elim
    · exact (key _ hk.1 _ hk'.1 e).elim
    · have := mul_right_cancel e; subst this; rfl

/-- Many faces that have points in both sets make many triples cross. -/
lemma many_faces (H : Pts a b c D) (I : Invs a b c) (hN : N ≤ Subgroup.zpowers (a * c)) (hK : Fixes N D)
    (haR : a ∉ Subgroup.zpowers (a * c)) {W W' : Finset (G ⧸ D)} (hdis : Disjoint W W')
    (𝓕 : Finset ((G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G))))
    (hF : ∀ g : G, fc N a c g ∈ 𝓕 →
      (∀ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∉ W → ((g * e : G) : G ⧸ D) ∈ W') ∧
      (∃ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∈ W) ∧
      ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∈ W')
    (hc : 11 * Nat.card (im N D) ≤ 10 * 𝓕.card) :
    11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W W' := by
  have h1 : ∀ F ∈ 𝓕, 2 * Nat.card (N ⊓ D : Subgroup G) ≤
      ((univ.filter fun h : G => (h : G ⧸ D) ∈ W ∧ ((h * a : G) : G ⧸ D) ∈ W').filter
        fun h => fc N a c h = F).card := by
    intro F hF'
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective F
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g1, g2, g3⟩ := hF g hF'
    have := face_flags N I hN hK H.c_mem haR g1 hdis g2 g3
    rwa [filter_filter]
  have h2 := card_nsmul_le_sum 𝓕 _ _ h1
  have h3 := sum_card_fiberwise_eq_card_filter
    (univ.filter fun h : G => (h : G ⧸ D) ∈ W ∧ ((h * a : G) : G ⧸ D) ∈ W') 𝓕 (fc N a c)
  have h4 := (h2.trans (le_of_eq (by convert h3))).trans (card_filter_le _ _)
  have h5 := edges_le H hdis
  have h6 := unit_mul (a := a) (D := D)
  have h7 := card_im N (D := D)
  rw [smul_eq_mul] at h4
  have h8 := Nat.mul_le_mul_left (Nat.card (N ⊓ D : Subgroup G)) hc
  generalize meets a b D W W' = f at *
  generalize (univ.filter fun h : G => (h : G ⧸ D) ∈ W ∧ ((h * a : G) : G ⧸ D) ∈ W').card = t at *
  rw [mul_assoc, ← h6, ← h7]
  nlinarith

/-- the faces of `G/N` with no point in `Y` -/
noncomputable def away (a c : G) (D : Subgroup G) (Y : Finset ((G ⧸ N) ⧸ im N D)) :
    Finset ((G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G))) :=
  univ.filter fun F => ∀ x : G ⧸ N, (x : (G ⧸ N) ⧸ im N (Subgroup.closure ({a, c} : Set G))) = F →
    (x : (G ⧸ N) ⧸ im N D) ∉ Y

set_option maxHeartbeats 1000000 in
/-- **Lemma 6**, condition (H2). -/
lemma cut6 (H : Pts a b c D) (HQ : Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (im N D)) (I : Invs a b c)
    (hN : N ≤ Subgroup.zpowers (a * c)) (hK : Fixes N D) (haR : a ∉ Subgroup.zpowers (a * c))
    {Y : Finset ((G ⧸ N) ⧸ im N D)}
    (hY : ∀ q, q ∈ Y ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), (((e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) = q)
    (h40 : 40 ≤ (nbrs (a : G ⧸ N) (im N D)).ncard) (hd : (nbrs (a : G ⧸ N) (im N D)).ncard ≤ (nbrs a D).ncard)
    (hl : 9 * Y.card + 40 ≤ 4 * (nbrs (a : G ⧸ N) (im N D)).ncard)
    (hor : (∀ n ∈ N, ∀ p : G ⧸ D, n • p = p) ∨
      4 ≤ Y.card ∧ 11 * Nat.card (im N D) ≤ 10 * (away N a c D Y).card)
    {W : Finset (G ⧸ D)} (hW : Disjoint W (above N Y)) (k1 : (nbrs a D).ncard ≤ 3 * W.card)
    (k2 : (nbrs a D).ncard ≤ 3 * (W ∪ above N Y)ᶜ.card) :
    11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W (W ∪ above N Y)ᶜ := by
  set W' := (W ∪ above N Y)ᶜ with hW'
  have m1 : ∀ p ∈ W, below N p ∉ Y := fun p hp h => disjoint_left.1 hW hp ((mem_above N).2 h)
  have m2 : ∀ p, p ∈ W' ↔ p ∉ W ∧ below N p ∉ Y := fun p => by
    rw [hW', mem_compl, mem_union, not_or, mem_above]
  have hdis : Disjoint W W' := disjoint_left.2 fun p h h' => ((m2 p).1 h').1 h
  set P : Finset ((G ⧸ N) ⧸ im N D) := univ.filter fun q => (∃ p ∈ W, below N p = q) ∧ ∃ p ∈ W', below N p = q with hP
  set A : Finset ((G ⧸ N) ⧸ im N D) := univ.filter fun q => (∃ p ∈ W, below N p = q) ∧ ¬ ∃ p ∈ W', below N p = q with hA
  set B : Finset ((G ⧸ N) ⧸ im N D) := univ.filter fun q => (¬ ∃ p ∈ W, below N p = q) ∧ ∃ p ∈ W', below N p = q with hB
  have eP : ∀ q, q ∈ P ↔ (∃ p ∈ W, below N p = q) ∧ ∃ p ∈ W', below N p = q := fun q => by simp [hP]
  have eA : ∀ q, q ∈ A ↔ (∃ p ∈ W, below N p = q) ∧ ¬ ∃ p ∈ W', below N p = q := fun q => by simp [hA]
  have eB : ∀ q, q ∈ B ↔ (¬ ∃ p ∈ W, below N p = q) ∧ ∃ p ∈ W', below N p = q := fun q => by simp [hB]
  have eY : ∀ q, q ∉ Y ↔ (∃ p ∈ W, below N p = q) ∨ ∃ p ∈ W', below N p = q := by
    intro q
    constructor
    · intro h
      obtain ⟨p, rfl⟩ := below_surj N q
      by_cases hp : p ∈ W
      exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, (m2 p).2 ⟨hp, h⟩, rfl⟩]
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [m1 p hp, ((m2 p).1 hp).2]
  have eY' : ∀ q, q ∈ Y ↔ ¬ ((∃ p ∈ W, below N p = q) ∨ ∃ p ∈ W', below N p = q) := fun q => by
    rw [← eY, not_not]
  have dPY : Disjoint P Y := disjoint_left.2 fun q h => (eY q).2 (Or.inl ((eP q).1 h).1)
  have dAY : Disjoint A Y := disjoint_left.2 fun q h => (eY q).2 (Or.inl ((eA q).1 h).1)
  have dBY : Disjoint B Y := disjoint_left.2 fun q h => (eY q).2 (Or.inr ((eB q).1 h).2)
  have cP : (P ∪ Y)ᶜ = A ∪ B := by
    ext q; simp only [mem_compl, mem_union, eP, eA, eB, eY']
    by_cases h1 : ∃ p ∈ W, below N p = q <;> by_cases h2 : ∃ p ∈ W', below N p = q <;> simp only [h1, h2] <;> simp
  have cA : (A ∪ Y)ᶜ = P ∪ B := by
    ext q; simp only [mem_compl, mem_union, eP, eA, eB, eY']
    by_cases h1 : ∃ p ∈ W, below N p = q <;> by_cases h2 : ∃ p ∈ W', below N p = q <;> simp only [h1, h2] <;> simp
  have cB : (B ∪ Y)ᶜ = P ∪ A := by
    ext q; simp only [mem_compl, mem_union, eP, eA, eB, eY']
    by_cases h1 : ∃ p ∈ W, below N p = q <;> by_cases h2 : ∃ p ∈ W', below N p = q <;> simp only [h1, h2] <;> simp
  have dPA : Disjoint P A := disjoint_left.2 fun q h h' => ((eA q).1 h').2 ((eP q).1 h).2
  have dPB : Disjoint P B := disjoint_left.2 fun q h h' => ((eB q).1 h').1 ((eP q).1 h).1
  have dAB : Disjoint A B := disjoint_left.2 fun q h h' => ((eB q).1 h').1 ((eA q).1 h).1
  -- all points above a point of `A` are in `W`
  have inA : ∀ p, below N p ∈ A → p ∈ W := fun p h => by
    have h1 := (eA _).1 h
    by_contra h2
    exact h1.2 ⟨p, (m2 p).2 ⟨h2, disjoint_left.1 dAY h⟩, rfl⟩
  have inB : ∀ p, below N p ∈ B → p ∈ W' := fun p h => by
    have h1 := (eB _).1 h
    exact (m2 p).2 ⟨fun h2 => h1.1 ⟨p, h2, rfl⟩, disjoint_left.1 dBY h⟩
  have hbig : 8 ≤ P.card + A.card + B.card := by
    have h1 : (P ∪ A ∪ B) = Yᶜ := by
      ext q; simp only [mem_compl, mem_union, eP, eA, eB, eY']
      by_cases h1 : ∃ p ∈ W, below N p = q <;> by_cases h2 : ∃ p ∈ W', below N p = q <;>
        simp only [h1, h2] <;> simp
    have h2 : P.card + A.card + B.card = Yᶜ.card := by
      rw [← h1, card_union_of_disjoint (disjoint_union_left.2 ⟨dPB, dAB⟩), card_union_of_disjoint dPA]
    have h3 : (nbrs (a : G ⧸ N) (im N D)).ncard ≤ Fintype.card ((G ⧸ N) ⧸ im N D) := by
      rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _
    rw [h2, card_compl]
    omega
  by_cases hp : 4 ≤ P.card ∧ 4 ≤ A.card + B.card
  · refine cut_lift N hK (X := P) (X' := (P ∪ Y)ᶜ) ?_ (ample HQ h40 hl dPY hp.1 (by
      rw [cP, card_union_of_disjoint dAB]; exact hp.2))
    intro p q h1 h2
    obtain ⟨⟨x, x1, x2⟩, y, y1, y2⟩ := (eP _).1 h1
    obtain ⟨n, hn, rfl⟩ := below_ex N x2.symm
    obtain ⟨n', hn', rfl⟩ := below_ex N y2.symm
    rw [cP, mem_union] at h2
    rcases h2 with h2 | h2
    · exact ⟨n', hn', Or.inr ⟨y1, inA _ (by rwa [below_n N hn'])⟩⟩
    · exact ⟨n, hn, Or.inl ⟨x1, inB _ (by rwa [below_n N hn])⟩⟩
  by_cases ha : 4 ≤ A.card ∧ 4 ≤ P.card + B.card
  · refine cut_lift N hK (X := A) (X' := (A ∪ Y)ᶜ) ?_ (ample HQ h40 hl dAY ha.1 (by
      rw [cA, card_union_of_disjoint dPB]; exact ha.2))
    intro p q h1 h2
    have h3 : ∃ y ∈ W', below N y = below N q := by
      rw [cA, mem_union] at h2
      exact h2.elim (fun h => ((eP _).1 h).2) fun h => ((eB _).1 h).2
    obtain ⟨y, y1, y2⟩ := h3
    obtain ⟨n, hn, rfl⟩ := below_ex N y2.symm
    exact ⟨n, hn, Or.inl ⟨inA _ (by rwa [below_n N hn]), y1⟩⟩
  by_cases hb : 4 ≤ B.card ∧ 4 ≤ P.card + A.card
  · refine cut_lift N hK (X := B) (X' := (B ∪ Y)ᶜ) ?_ (ample HQ h40 hl dBY hb.1 (by
      rw [cB, card_union_of_disjoint dPA]; exact hb.2))
    intro p q h1 h2
    have h3 : ∃ y ∈ W, below N y = below N q := by
      rw [cB, mem_union] at h2
      exact h2.elim (fun h => ((eP _).1 h).1) fun h => ((eA _).1 h).1
    obtain ⟨y, y1, y2⟩ := h3
    obtain ⟨n, hn, rfl⟩ := below_ex N y2.symm
    exact ⟨n, hn, Or.inr ⟨inB _ (by rwa [below_n N hn]), y1⟩⟩
  rcases le_or_gt P.card 3 with hp3 | hp3
  · rcases le_or_gt A.card 3 with ha3 | ha3
    · refine few N H (T := P ∪ A) HQ h40 hd hl ((card_union_le _ _).trans (by omega)) (fun p h => ?_) hdis
        (fun p h1 h2 => (m2 p).2 ⟨h1, h2⟩) k1
      rw [mem_union, eP, eA]
      have : ∃ x ∈ W, below N x = below N p := ⟨p, h, rfl⟩
      by_cases h' : ∃ x ∈ W', below N x = below N p
      exacts [Or.inl ⟨this, h'⟩, Or.inr ⟨this, h'⟩]
    · have hb3 : B.card ≤ 3 := by omega
      rw [meets_comm]
      refine few N H (T := P ∪ B) HQ h40 hd hl ((card_union_le _ _).trans (by omega)) (fun p h => ?_) hdis.symm
        (fun p h1 h2 => by_contra fun h => h1 ((m2 p).2 ⟨h, h2⟩)) k2
      rw [mem_union, eP, eB]
      have : ∃ x ∈ W', below N x = below N p := ⟨p, h, rfl⟩
      by_cases h' : ∃ x ∈ W, below N x = below N p
      exacts [Or.inl ⟨h', this⟩, Or.inr ⟨h', this⟩]
  · have hAB : A.card + B.card ≤ 3 := by omega
    rcases hor with hor | ⟨h4, hor⟩
    · obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < P.card)
      obtain ⟨⟨x, x1, x2⟩, y, y1, y2⟩ := (eP _).1 hq
      obtain ⟨n, hn, e⟩ := below_ex N (x2.trans y2.symm)
      rw [hor n hn] at e
      exact (disjoint_left.1 hdis x1 (e ▸ y1)).elim
    · refine many_faces N H I hN hK haR hdis (away N a c D Y) (fun g hg => ?_) hor
      have hg := (mem_filter.1 hg).2
      have hout : ∀ e ∈ Subgroup.closure ({a, c} : Set G),
          (((g * e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) ∉ Y := fun e he => hg _ (by
        refine (QuotientGroup.eq.2 (?_ : (g : G ⧸ N)⁻¹ * ((g * e : G) : G ⧸ N) ∈ im N _)).symm
        refine ⟨e, he, ?_⟩
        change ((e : G) : G ⧸ N) = _
        rw [QuotientGroup.mk_mul, inv_mul_cancel_left])
      refine ⟨fun e he h => (m2 _).2 ⟨h, by rw [below_mk]; exact hout e he⟩, ?_⟩
      -- a split point on the face
      obtain ⟨e, he, heP⟩ : ∃ e ∈ Subgroup.closure ({a, c} : Set G),
          (((g * e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) ∈ P := by
        by_contra hcon
        push Not at hcon
        have h1 : Y.image (fun q => (g : G ⧸ N) • q) ⊆ A ∪ B := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := mem_image.1 hq
          obtain ⟨e, he, rfl⟩ := (hY r).1 hr
          have h1 := hout e he
          have h2 := hcon e he
          change (((g * e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) ∈ A ∪ B
          rw [← cP, mem_compl, mem_union, not_or]
          exact ⟨h2, h1⟩
        have h2 := card_le_card h1
        rw [card_image_of_injective _ (MulAction.injective _), card_union_of_disjoint dAB] at h2
        omega
      have lift : ∀ {S : Finset (G ⧸ D)}, (∃ p ∈ S, below N p = (((g * e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D)) →
          ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((g * e : G) : G ⧸ D) ∈ S := by
        rintro S ⟨p, p1, p2⟩
        rw [← below_mk] at p2
        obtain ⟨n, hn, rfl⟩ := below_ex N p2.symm
        refine ⟨g⁻¹ * n * g⁻¹⁻¹ * e, Subgroup.mul_mem _ ?_ he, ?_⟩
        · obtain ⟨i, hi⟩ := hN (‹N.Normal›.conj_mem n hn g⁻¹)
          exact (mem_dihedral I.a2 I.c2).2 ⟨i, Or.inl hi.symm⟩
        · rwa [show g * (g⁻¹ * n * g⁻¹⁻¹ * e) = n * (g * e) by group]
      exact ⟨lift ((eP _).1 heP).1, lift ((eP _).1 heP).2⟩

end FaceOverlap
