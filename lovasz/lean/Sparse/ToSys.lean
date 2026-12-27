import Sparse.Bags

/-! The bags and free hexagons of a curve satisfy the conditions `SysS` of the count, once sets of points
have many leaving edges. -/

namespace Sparse

open HardCase PathTheorem OddOrders NoChainLarge Finset FaceAny LargeOdd
open TheoremD (Invs)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type}

/-- The special bags. -/
noncomputable def Zs [Fintype Z] : Finset (Ver a b c D g i neg Z) := univ.image Sum.inl

lemma mem_Zs [Fintype Z] {x : Ver a b c D g i neg Z} : x ∈ (Zs : Finset (Ver a b c D g i neg Z)) ↔
    ∃ z, x = Sum.inl z := by simp [Zs, eq_comm]

/-- Many edges leave each set of points off the curve. -/
def Many [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Prop :=
  ∀ A : Finset (G ⧸ D), (∀ p ∈ A, ¬ OnC a b c D g i neg p) → orderOf (c * b) - 4 ≤ A.card →
    2 * A.card ≤ Nat.card (G ⧸ D) → 16 * orderOf (c * b) - 8 ≤ fi a D (cur a b c D g i neg) A

namespace Cu

variable (K : Cu a b c D χ L y g i neg) (f : G ⧸ D → Z) [Fintype G]
include K

lemma mem_cur {p : G ⧸ D} : p ∈ cur a b c D g i neg ↔ OnC a b c D g i neg p := by simp [cur]

lemma free2 : Free2 a b c D (orderOf (c * b)) := ⟨K.H, free_of_noShort K.H K.hG, K.hD⟩

/-- The points of a set of bags. -/
noncomputable def _root_.Sparse.pB (B : Finset (Ver a b c D g i neg Z)) : Finset (G ⧸ D) := B.biUnion ps

lemma mem_pB {B : Finset (Ver a b c D g i neg Z)} {p : G ⧸ D} (hB : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z) :
    p ∈ pB B ↔ (lab f p : Ver a b c D g i neg Z) ∈ B := by
  rw [pB, mem_biUnion]
  constructor
  · rintro ⟨x, hx, hp⟩; rwa [K.ps_lab f hp]
  · intro h
    exact ⟨_, h, K.lab_ps f fun h' => hB _ h ((K.lab_inl_iff f).2 h')⟩

lemma card_pB {B : Finset (Ver a b c D g i neg Z)} (hB : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z) (f : G ⧸ D → Z) :
    (pB B).card = ∑ x ∈ B, wt x := by
  rw [pB, card_biUnion]
  · exact sum_congr rfl fun x hx => K.ps_card x (hB x hx)
  · intro x _ x' _ h
    exact disjoint_left.2 fun p h1 h2 => h ((K.ps_lab f h1).symm.trans (K.ps_lab f h2))

/-- **The count of pairs is the number of leaving edges**, times 6. -/
lemma phi_eq [Fintype Z] [Fintype (Ver a b c D g i neg Z)] [Fintype (TF a b c g i neg)]
    {B : Finset (Ver a b c D g i neg Z)} (hB : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z) :
    phi (tf f) Zs B = 6 * fi a D (cur a b c D g i neg) (pB B) := by
  set A := pB B with hA
  set Q := (A ∪ cur a b c D g i neg)ᶜ with hQ
  have hdis : Disjoint A Q := by
    rw [hQ]; exact disjoint_compl_right.mono_left subset_union_left
  have mA : ∀ p, p ∈ A ↔ (lab f p : Ver a b c D g i neg Z) ∈ B := fun p => K.mem_pB f hB
  have mQ : ∀ p, p ∈ Q ↔ (lab f p : Ver a b c D g i neg Z) ∉ B ∧ (lab f p : Ver a b c D g i neg Z) ∉ Zs := fun p => by
    rw [hQ, mem_compl, mem_union, not_or, mA, mem_Zs, K.lab_inl_iff f, K.mem_cur]
  rw [fi, ← cross₂ K.free2 hdis, phi]
  have h1 : ∀ t : TF a b c g i neg, ((tf f t).filter fun x => x ∈ B).card *
      ((tf f t).filter fun x => x ∉ B ∧ x ∉ (Zs : Finset (Ver a b c D g i neg Z))).card =
      np (tri a b D) A t.1 * np (tri a b D) Q t.1 := by
    intro t
    have hin : Set.InjOn (lab f : G ⧸ D → Ver a b c D g i neg Z) (tri a b D t.1 : Finset (G ⧸ D)) :=
      fun p hp q hq h => K.lab_inj f t.2 hp hq h
    congr 1
    · rw [tf, filter_image, card_image_of_injOn (hin.mono fun x hx => (mem_filter.1 (mem_coe.1 hx)).1), np]
      simp only [mA]
    · rw [tf, filter_image, card_image_of_injOn (hin.mono fun x hx => (mem_filter.1 (mem_coe.1 hx)).1), np]
      simp only [mQ]
  rw [sum_congr rfl fun t _ => h1 t,
    ← sum_subtype (univ.filter fun e : G => Fr a b c g i neg e) (by simp) fun e =>
      np (tri a b D) A e * np (tri a b D) Q e]
  refine sum_subset (subset_univ _) fun e _ he => ?_
  have he : ¬ Fr a b c g i neg e := fun h => he (mem_filter.2 ⟨mem_univ _, h⟩)
  by_contra h0
  rw [mul_eq_zero, not_or, np, np] at h0
  obtain ⟨p, hp⟩ := card_ne_zero.1 h0.1
  obtain ⟨q, hq⟩ := card_ne_zero.1 h0.2
  obtain ⟨hp, hpA⟩ := mem_filter.1 hp
  obtain ⟨hq, hqQ⟩ := mem_filter.1 hq
  rw [← K.inc_tri] at hp hq
  have oq : ¬ OnC a b c D g i neg q := fun h => ((mQ q).1 hqQ).2 (mem_Zs.2 ((K.lab_inl_iff f).2 h))
  have op : ¬ OnC a b c D g i neg p := by
    obtain ⟨x, -, hx⟩ := mem_biUnion.1 hpA; exact K.ps_off hx
  have hpq : p ≠ q := by rintro rfl; exact disjoint_left.1 hdis hpA hqQ
  by_cases h1 : Cvx a b y e
  · obtain ⟨k, hk⟩ := h1
    rw [hk] at hp hq
    have key : ∀ {p}, ¬ OnC a b c D g i neg p → Inc p (hx a b (y k)) → p = (y k * b * a : G) := fun h h' => by
      rcases K.pts_cvx h' with rfl | rfl | h2
      · exact absurd (K.on_y _) h
      · exact absurd (K.on_y _) h
      · exact h2
    exact hpq ((key op hp).trans (key oq hq).symm)
  by_cases h2 : Swt a b c g i e
  swap
  · exact he (K.fr_of h1 h2)
  obtain ⟨r, hr⟩ := h2
  have key : ∀ {p}, ¬ OnC a b c D g i neg p → Inc p (hx a b e) → (lab f p : Ver a b c D g i neg Z) = Sum.inr (Sum.inl r) := by
    rintro p h ⟨x, rfl, h'⟩
    rw [hr] at h'
    rcases hx_pts K.H h' with (rfl | rfl) | ⟨s, h2⟩
    · exact absurd (by rw [swe, p_pow K.H, K.hg]; exact K.on_y _) h
    · exact absurd (by rw [swe, K.H.pb, p_pow K.H, K.hg]; exact K.on_y _) h
    · rw [h2]; exact lab_pair K.H K.C f r s
  exact ((mQ q).1 hqQ).1 (by rw [key oq hq, ← key op hp]; exact (mA p).1 hpA)

/-- **The conditions of the count.** -/
theorem toSys [Fintype Z] [Fintype (Ver a b c D g i neg Z)] [Fintype (TF a b c g i neg)]
    (hZ : Fintype.card Z ≤ 2) {k₀ : ZMod L} (hk₀ : neg k₀)
    (hZp : ∀ z, ∃ e, Fr a b c g i neg e ∧ ∃ p ∈ tri a b D e, OnC a b c D g i neg p ∧ f p = z)
    (hmany : Many a b c D g i neg) (hm : 21 ≤ orderOf (c * b)) :
    SysS (tf f : TF a b c g i neg → Finset (Ver a b c D g i neg Z)) wt Zs (orderOf (c * b)) (Nat.card (G ⧸ D)) := by
  set m := orderOf (c * b) with hmd
  have nz : ∀ {x : Ver a b c D g i neg Z}, x ∉ Zs → ¬ ∃ z, x = Sum.inl z := fun h h' => h (mem_Zs.2 h')
  -- the two kinds
  have kd : ∀ {x : Ver a b c D g i neg Z}, x ∉ Zs → (wt x = 1 ∧ ∃ p, ps x = {p}) ∨
      (wt x = 2 ∧ (ps x).card = 2 ∧ ∃ q, x = Sum.inr (Sum.inl q)) := by
    rintro (z | q | p) hx'
    · exact absurd ⟨z, rfl⟩ (nz hx')
    · exact Or.inr ⟨rfl, card_pair (pair_ne K.H K.C q), q, rfl⟩
    · exact Or.inl ⟨rfl, p.1, rfl⟩
  have pr : ∀ {q : Σ k, Fin (i k)} {p}, p ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z) →
      Inc p (hx a b (swe b c g i q)) := fun h => by
    obtain ⟨s, rfl⟩ := K.mem_pair.1 h; exact K.nb_inc _ s
  have swn : ∀ q, ¬ Fr a b c g i neg (swe b c g i q) := fun q h => K.fr_not_sw h ⟨q, rfl⟩
  have cz1 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → cz (tf f) Zs x ≤ ∑ p ∈ ps x, (zd a b c D g i neg p).card := by
    intro x hx'
    unfold cz
    refine le_trans ?_ card_biUnion_le
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    obtain ⟨-, h1, z, h2, h3⟩ := mem_filter.1 (mem_coe.1 ht)
    obtain ⟨p, h1, h4⟩ := (K.mem_tf f (nz hx')).1 h1
    obtain ⟨q, h5, rfl⟩ := mem_image.1 h2
    exact mem_coe.2 (mem_biUnion.2 ⟨p, h1, mem_filter.2 ⟨mem_univ _, t.2, h4, q, h5,
      (K.lab_inl_iff f).1 (mem_Zs.1 h3)⟩⟩)
  have cz2 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → wt x = 2 → cz (tf f) Zs x ≤ 36 := by
    intro x hx' hw
    rcases kd hx' with ⟨h, -⟩ | ⟨-, h2, q, rfl⟩
    · omega
    · refine (cz1 _ hx').trans ((sum_le_card_nsmul _ _ 18 fun p hp => K.zd_le' (K.ps_off hp) (pr hp)).trans ?_)
      rw [h2, smul_eq_mul]
  have dg2 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → wt x = 2 → 12 * (m - 1) ≤ dg (tf f) x := by
    intro x hx' hw
    rcases kd hx' with ⟨h, -⟩ | ⟨-, h2, q, rfl⟩
    · omega
    · rw [K.dg_eq f (nz hx')]
      have := card_nsmul_le_sum (ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z)) (fun p => fd a b c D g i neg p)
        (6 * (m - 1)) fun p hp => K.fd_ge (K.ps_off hp)
      rw [h2, smul_eq_mul] at this
      omega
  refine ⟨K.tf_card f, hm, ?_, ?_, ?_, ?_, ?_, ?_, cz2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (z | q | p)
    exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]
  · intro x hx' hw
    rcases kd hx' with ⟨-, p, h⟩ | ⟨h, -⟩
    · rw [K.dg_eq f (nz hx'), h, sum_singleton]; exact K.fd_le p
    · omega
  · intro x hx' hw
    rcases kd hx' with ⟨h, -⟩ | ⟨-, h2, q, rfl⟩
    · omega
    · rw [K.dg_eq f (nz hx')]
      refine (sum_le_card_nsmul _ _ (6 * (m - 1)) fun p hp => K.fd_le' (swn q) (pr hp)).trans ?_
      rw [h2, smul_eq_mul]; omega
  · intro x hx'
    rcases kd hx' with ⟨-, p, h⟩ | ⟨h, -⟩
    · rw [K.dg_eq f (nz hx'), h, sum_singleton]
      exact K.fd_ge (K.ps_off (h ▸ mem_singleton_self p : p ∈ ps x))
    · have := dg2 x hx' h; omega
  · intro x x' hx1 hx2 hne
    refine (card_le_card_of_injOn (t := univ.filter fun e : G => Fr a b c g i neg e ∧ (∃ p ∈ ps x, p ∈ tri a b D e) ∧
      ∃ p ∈ ps x', p ∈ tri a b D e) Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn).trans ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, t.2, (K.mem_tf f (nz hx1)).1 h1, (K.mem_tf f (nz hx2)).1 h2⟩)
    · refine card_one_hx K.H (P := fun e => Fr a b c g i neg e ∧ (∃ p ∈ ps x, p ∈ tri a b D e) ∧
        ∃ p ∈ ps x', p ∈ tri a b D e) ?_
      rintro e e' ⟨he, ⟨p, h1, h2⟩, q, h3, h4⟩ ⟨he', ⟨p', h1', h2'⟩, q', h3', h4'⟩
      rw [← K.inc_tri] at h2 h4 h2' h4'
      exact K.cod_hx f hne h1 h1' h3 h3' he he' h2 h4 h2' h4'
  · intro x hx' hw
    rcases kd hx' with ⟨-, p, h⟩ | ⟨h, -⟩
    · refine (cz1 _ hx').trans ?_
      rw [h, sum_singleton]
      exact K.zd_le (K.ps_off (h ▸ mem_singleton_self p : p ∈ ps x))
    · omega
  · -- few
    intro x hx'
    have h1 : fw (tf f) wt Zs x ≤ ∑ p ∈ ps x, (univ.filter fun e : G => Fr a b c g i neg e ∧ p ∈ tri a b D e ∧
        ∃ q, x ≠ Sum.inr (Sum.inl q) ∧ ∃ r ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z), r ∈ tri a b D e).card := by
      unfold fw
      refine le_trans ?_ card_biUnion_le
      refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
      obtain ⟨-, h1, x', h2, h3, h4, h5⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨p, h1, h6⟩ := (K.mem_tf f (nz hx')).1 h1
      obtain ⟨r, h7, h8⟩ := (K.mem_tf f (nz h4)).1 h2
      rcases kd h4 with ⟨h, -⟩ | ⟨-, -, q, rfl⟩
      · omega
      · exact mem_coe.2 (mem_biUnion.2 ⟨p, h1, mem_filter.2 ⟨mem_univ _, t.2, h6, q, h3.symm, r, h7, h8⟩⟩)
    refine h1.trans ((sum_le_card_nsmul _ _ 54 fun p hp => K.few_card f hp).trans ?_)
    rw [K.ps_card x (nz hx'), smul_eq_mul, mul_comm]
  · -- nb
    intro x hx'
    rcases kd hx' with ⟨-, p, h⟩ | ⟨h, -⟩
    · have hp : ¬ OnC a b c D g i neg p := K.ps_off (h ▸ mem_singleton_self p : p ∈ ps x)
      have h1 := cz1 _ hx'
      rw [h, sum_singleton] at h1
      rw [K.dg_eq f (nz hx'), h, sum_singleton]
      by_cases hc : Ch a b D y p
      · rw [K.zd_ch hp hc, card_empty] at h1
        have := K.fd_ge hp
        omega
      · have h2 := K.zd_le hp
        rw [K.fd_eq fun e he => ?_]
        · omega
        by_contra hf
        by_cases h3 : Cvx a b y e
        · obtain ⟨k, hk⟩ := h3
          rw [hk] at he
          rcases K.pts_cvx he with h4 | h4 | h4
          exacts [hc (Or.inl ⟨_, h4⟩), hc (Or.inl ⟨_, h4⟩), hc (Or.inr ⟨_, h4⟩)]
        by_cases h4 : Swt a b c g i e
        · obtain ⟨q, hq⟩ := h4
          obtain ⟨z, rfl, hz⟩ := he
          rw [hq] at hz
          rcases hx_pts K.H hz with (rfl | rfl) | ⟨s, h2⟩
          · exact hp (by rw [swe, p_pow K.H, K.hg]; exact K.on_y _)
          · exact hp (by rw [swe, K.H.pb, p_pow K.H, K.hg]; exact K.on_y _)
          · have h5 := K.ps_lab f (h ▸ mem_singleton_self (z : G ⧸ D) : (z : G ⧸ D) ∈ ps x)
            have h6 : (lab f (z : G ⧸ D) : Ver a b c D g i neg Z) = Sum.inr (Sum.inl q) := by
              rw [h2]; exact lab_pair K.H K.C f q s
            rw [← h5, h6] at h
            have h7 := congrArg card h
            rw [card_singleton, ps] at h7
            exact absurd ((card_pair (pair_ne K.H K.C q)).symm.trans h7) (by decide)
        · exact hf (K.fr_of h3 h4)
    · have h1 := cz2 x hx' h
      have h2 := dg2 x hx' h
      omega
  · -- Z1
    intro t z hz z' hz' h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hz'
    have hp1 := (K.lab_inl_iff f).1 (mem_Zs.1 h1)
    have hq1 := (K.lab_inl_iff f).1 (mem_Zs.1 h2)
    rw [K.ch_uniq (K.fr_not_cvx t.2) (K.inc_tri.2 hp) (K.inc_tri.2 hq) (K.on_ch hp1) (K.on_ch hq1)]
  · -- Zpos
    intro x hx'
    obtain ⟨z, rfl⟩ := mem_Zs.1 hx'
    obtain ⟨e, he, p, h1, h2, h3⟩ := hZp z
    exact ⟨⟨e, he⟩, mem_tf_inl f h1 h2 h3⟩
  · -- ZU
    refine ⟨Sum.inl (f (nxt a b c g i k₀ : G)), mem_Zs.2 ⟨_, rfl⟩, fun B hB h4 => ?_⟩
    have hB' : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z := fun x hx => nz (hB x hx)
    obtain ⟨e, he, h1, h2⟩ := K.free_at_U hk₀ (pB B) (fun p hp => by
      obtain ⟨x, -, hx⟩ := mem_biUnion.1 hp; exact K.ps_off hx) (by
        have h5 : (pB B).card ≤ B.card * 2 := by
          rw [K.card_pB hB' f, ← smul_eq_mul]
          refine sum_le_card_nsmul _ _ 2 fun x hx => ?_
          rcases kd (hB x hx) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        omega)
    refine ⟨⟨e, he⟩, mem_tf_inl f h1 (Or.inr ⟨_, hk₀, rfl⟩) rfl, fun x hx hxB => ?_⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    exact h2 p hp ((K.mem_pB f hB').2 hxB)
  · -- Z2
    exact card_image_le.trans (by rwa [card_univ])
  · -- key
    intro B hB h1 h2
    have hB' : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z := fun x hx => nz (hB x hx)
    rw [K.phi_eq f hB']
    rw [← K.card_pB hB' f] at h1 h2
    exact Nat.mul_le_mul_left _ (hmany _ (fun p hp => by
      obtain ⟨x, -, hx⟩ := mem_biUnion.1 hp; exact K.ps_off hx) h1 h2)
  · -- tot
    rw [← K.card_pB (fun x hx => nz (mem_filter.1 hx).2) f, Nat.card_eq_fintype_card]
    exact card_le_univ _

end Cu

end Sparse
