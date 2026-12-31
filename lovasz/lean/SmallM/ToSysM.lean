import SmallM.Dens
import SmallM.End
import Sparse.ToSys

/-! From the group to the count of `SMALL_M.md`: bags of points, and free hexagons as triples of bags. A
hexagon is one triple here. -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type}

/-- The free hexagons. -/
abbrev HF (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Type u :=
  {h : G ⧸ Subgroup.closure {a, b} // ∃ e, hx a b e = h ∧ Fr a b c g i neg e}

/-- An element of a free hexagon. -/
noncomputable def rp (t : HF a b c g i neg) : TF a b c g i neg := ⟨t.2.choose, t.2.choose_spec.2⟩

lemma hx_rp (t : HF a b c g i neg) : hx a b (rp t).1 = t.1 := t.2.choose_spec.1

/-- The hexagon of an element. -/
def cls (e : TF a b c g i neg) : HF a b c g i neg := ⟨hx a b e.1, e.1, rfl, e.2⟩

/-- The bags of a free hexagon. -/
noncomputable def th (f : G ⧸ D → Z) (t : HF a b c g i neg) : Finset (Ver a b c D g i neg Z) := tf f (rp t)

/-- The free hexagons with a point in `A` and a point that is neither in `A` nor on the curve cycle. -/
noncomputable def crP [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) (A : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun h : G ⧸ Subgroup.closure {a, b} => (∃ e, hx a b e = h ∧ Fr a b c g i neg e) ∧
    (∃ p ∈ A, Inc p h) ∧ ∃ p, p ∉ A ∧ ¬ OnC a b c D g i neg p ∧ Inc p h).card

/-- Many hexagons leave each set with more than `N` and at most `v / 2` points that contains none or both points of each
pair. -/
def ManyM [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) (N : ℕ) : Prop :=
  ∀ A : Finset (G ⧸ D), (∀ p ∈ A, ¬ OnC a b c D g i neg p) →
    (∀ (q : Σ k, Fin (i k)) (s s' : Bool), ((nb a b (swe b c g i q) s : G) : G ⧸ D) ∈ A →
      ((nb a b (swe b c g i q) s' : G) : G ⧸ D) ∈ A) → N < A.card →
    2 * A.card ≤ Nat.card (G ⧸ D) → 8 * (orderOf (c * b) - 1) ≤ crP a b c D g i neg A

variable (K : Cu a b c D χ L y g i neg) (f : G ⧸ D → Z)
include K

lemma mem_th {t : HF a b c g i neg} {x : Ver a b c D g i neg Z} (hx' : ¬ ∃ z, x = Sum.inl z) :
    x ∈ th f t ↔ ∃ p ∈ ps x, Inc p t.1 := by
  rw [th, K.mem_tf f hx']
  simp only [← K.inc_tri, hx_rp]

lemma th_cls (e : TF a b c g i neg) : th f (cls e) = tf f e := by
  have : tri a b D (rp (cls e)).1 = tri a b D e.1 := by
    ext p; rw [← K.inc_tri, ← K.inc_tri, hx_rp]; rfl
  rw [th, tf, tf, this]

lemma mem_th' {t : HF a b c g i neg} {x : Ver a b c D g i neg Z} :
    x ∈ th f t ↔ ∃ p, Inc p t.1 ∧ lab f p = x := by
  rw [th, tf, mem_image]
  simp only [← K.inc_tri, hx_rp]

variable [Fintype G]

/-- Every hexagon has 6 elements. -/
lemma sixfold [Fintype (TF a b c g i neg)] [Fintype (HF a b c g i neg)] (P : HF a b c g i neg → Prop) :
    (univ.filter fun e : TF a b c g i neg => P (cls e)).card = 6 * (univ.filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := cls) (t := univ.filter P) (fun e he => by
    simpa using he), mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  have h1 := six_of K.H (rp t).1
  rw [← h1]
  refine (card_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ h => Subtype.ext h) fun x hx' => ?_)
  · have := (mem_filter.1 he).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hx_rp, ← this]; rfl
  · have h2 := (mem_filter.1 hx').2
    refine ⟨⟨x, K.fr_hx h2 (rp t).2⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩, rfl⟩
    · have : cls ⟨x, K.fr_hx h2 (rp t).2⟩ = t := Subtype.ext (h2.trans (hx_rp t))
      rw [this]; exact (mem_filter.1 ht).2
    · exact Subtype.ext (h2.trans (hx_rp t))

lemma dg_six [Fintype (TF a b c g i neg)] [Fintype (HF a b c g i neg)] (x : Ver a b c D g i neg Z) :
    dg (tf f) x = 6 * dg (th f) x := by
  unfold dg
  have h := sixfold K (fun t => x ∈ th f t)
  simp only [th_cls K] at h
  convert h

/-- **The conditions of the count.** -/
theorem toSysM (hw : Wind a b D y) [Fintype Z] [Fintype (Ver a b c D g i neg Z)] [Fintype (HF a b c g i neg)]
    (hZ : Fintype.card Z ≤ 2) {k₀ : ZMod L} (hk₀ : neg k₀) {k₁ : ZMod L} (hk₁ : i k₁ + 3 ≤ orderOf (c * b))
    (hZp : ∀ z, ∃ e, Fr a b c g i neg e ∧ ∃ p ∈ tri a b D e, OnC a b c D g i neg p ∧ f p = z) {N : ℕ}
    (hmany : ManyM a b c D g i neg N) (h5 : orderOf (c * b) ≤ 6 → Five a b c D)
    (hd : orderOf (c * b) ≤ 6 → ∀ A : Finset (G ⧸ D), 4 ≤ A.card → A.card ≤ bn (orderOf (c * b)) →
      ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) ≤ (5 * A.card - 10) / 3) :
    SysM (th f : HF a b c g i neg → Finset (Ver a b c D g i neg Z)) wt Zs (orderOf (c * b)) (Nat.card (G ⧸ D)) N := by
  have : Fintype (TF a b c g i neg) := Fintype.ofFinite _
  have hm := K.hm
  set m := orderOf (c * b) with hmd
  have lpm : (m ≤ 6 ∧ lc m = 4 ∧ pc m = 2) ∨ (¬ m ≤ 6 ∧ lc m = 5 ∧ pc m = 4) := by
    unfold lc pc; split_ifs <;> simp_all
  have nz : ∀ {x : Ver a b c D g i neg Z}, x ∉ Zs → ¬ ∃ z, x = Sum.inl z := fun h h' => h (mem_Zs.2 h')
  have pr : ∀ {q : Σ k, Fin (i k)} {p}, p ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z) →
      Inc p (hx a b (swe b c g i q)) := fun h => by
    obtain ⟨s, rfl⟩ := K.mem_pair.1 h; exact K.nb_inc _ s
  -- the two kinds
  have kd : ∀ {x : Ver a b c D g i neg Z}, x ∉ Zs → (wt x = 1 ∧ ∃ p, ps x = {p}) ∨
      (wt x = 2 ∧ (ps x).card = 2 ∧ ∃ q, x = Sum.inr (Sum.inl q)) := by
    rintro (z | q | p) hx'
    · exact absurd ⟨z, rfl⟩ (nz hx')
    · exact Or.inr ⟨rfl, card_pair (pair_ne K.H K.C q), q, rfl⟩
    · exact Or.inl ⟨rfl, p.1, rfl⟩
  have swn : ∀ q, ¬ Fr a b c g i neg (swe b c g i q) := fun q h => K.fr_not_sw h ⟨q, rfl⟩
  have fr1 : ∀ t : HF a b c g i neg, Fr a b c g i neg (rp t).1 := fun t => (rp t).2
  -- points on switched hexagons are in pairs
  have insw : ∀ {p : G ⧸ D} {q}, ¬ OnC a b c D g i neg p → Inc p (hx a b (swe b c g i q)) →
      (lab f p : Ver a b c D g i neg Z) = Sum.inr (Sum.inl q) := by
    rintro p q hp ⟨z, rfl, hz⟩
    rcases hx_pts K.H hz with (rfl | rfl) | ⟨s, h2⟩
    · exact absurd (by rw [swe, p_pow K.H, K.hg]; exact K.on_y _) hp
    · exact absurd (by rw [swe, K.H.pb, p_pow K.H, K.hg]; exact K.on_y _) hp
    · rw [h2]; exact lab_pair K.H K.C f q s
  -- a single in a hexagon that is not free is a third point
  have third : ∀ {x : Ver a b c D g i neg Z}, x ∉ Zs → wt x = 1 → dg (th f) x = m - 1 → ∀ p ∈ ps x, Ch a b D y p := by
    intro x hx' h1 hd p hp
    rcases kd hx' with ⟨-, p', h⟩ | ⟨h, -⟩
    swap
    · omega
    obtain rfl : p = p' := by rw [h] at hp; exact mem_singleton.1 hp
    have off := K.ps_off hp
    have h2 := K.dg_eq f (nz hx')
    rw [dg_six K, hd, h, sum_singleton] at h2
    by_contra hc
    have h3 : fd a b c D g i neg p = 6 * m := by
      refine K.fd_eq fun e he => ?_
      by_contra hf
      by_cases h3 : Cvx a b y e
      · obtain ⟨k, hk⟩ := h3
        rw [hk] at he
        rcases K.pts_cvx he with h4 | h4 | h4
        exacts [hc (Or.inl ⟨_, h4⟩), hc (Or.inl ⟨_, h4⟩), hc (Or.inr ⟨_, h4⟩)]
      by_cases h4 : Swt a b c g i e
      · obtain ⟨q, hq⟩ := h4
        rw [hq] at he
        have := insw off he
        rw [K.ps_lab f hp] at this
        rw [this] at h1; simp [Sparse.wt] at h1
      · exact hf (K.fr_of h3 h4)
    omega
  -- special bags
  have onZ : ∀ {t : HF a b c g i neg} {z}, z ∈ th f t → z ∈ Zs → ∃ p, Inc p t.1 ∧ OnC a b c D g i neg p ∧ lab f p = z := by
    intro t z h1 h2
    obtain ⟨p, h3, rfl⟩ := (mem_th' K f).1 h1
    exact ⟨p, h3, (K.lab_inl_iff f).1 (mem_Zs.1 h2), rfl⟩
  have uq : ∀ {t : HF a b c g i neg} {p q : G ⧸ D}, Inc p t.1 → Inc q t.1 → Ch a b D y p → Ch a b D y q → p = q := by
    intro t p q h1 h2 h3 h4
    rw [← hx_rp] at h1 h2
    exact K.ch_uniq (K.fr_not_cvx (fr1 t)) h1 h2 h3 h4
  -- the neighbours on the curve
  have cz1 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → cz (th f) Zs x ≤ ∑ p ∈ ps x, (iC a b c D g i neg p).card := by
    intro x hx'
    unfold cz
    rw [← card_image_of_injective _ Subtype.val_injective]
    refine le_trans (card_le_card (t := ((ps x).biUnion fun p => iC a b c D g i neg p).image (hx a b)) fun h hh => ?_)
      (card_image_le.trans card_biUnion_le)
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hh
    obtain ⟨-, h1, z, h2, h3⟩ := mem_filter.1 ht
    obtain ⟨p, h1, h4⟩ := (mem_th K f (nz hx')).1 h1
    obtain ⟨q, h5, h6, -⟩ := onZ h2 h3
    have hpq : p ≠ q := by rintro rfl; exact K.ps_off h1 h6
    obtain ⟨e, e1, e2, e3⟩ := stp K.H h4 h5 hpq
    exact mem_image.2 ⟨e, mem_biUnion.2 ⟨p, h1, mem_filter.2 ⟨mem_univ _, e1,
      K.fr_hx (e2.trans (hx_rp t).symm) (fr1 t), e3 ▸ h6⟩⟩, e2⟩
  have fp1 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → fp (th f) wt Zs x ≤ ∑ p ∈ ps x, (iM a b c D g i neg p).card := by
    intro x hx'
    unfold fp
    rw [← sum_filter, ← card_sigma, ← card_image_of_injective (f := fun s : Σ _ : HF a b c g i neg, Ver a b c D g i neg Z => (s.1.1, s.2)) _
      (by rintro ⟨⟨t, ht⟩, z⟩ ⟨⟨t', ht'⟩, z'⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl)]
    refine le_trans (card_le_card (t := ((ps x).biUnion fun p => iM a b c D g i neg p).image fun e =>
      (hx a b e, (lab f ((e * a : G) : G ⧸ D) : Ver a b c D g i neg Z))) fun h hh => ?_)
      (card_image_le.trans card_biUnion_le)
    obtain ⟨⟨t, z⟩, ht, rfl⟩ := mem_image.1 hh
    obtain ⟨h1, h2⟩ := mem_sigma.1 ht
    obtain ⟨h2, h3, h4, h5⟩ := mem_filter.1 h2
    simp only at h1 h2 h3 h4 h5 ⊢
    obtain ⟨p, h1, h6⟩ := (mem_th K f (nz hx')).1 (mem_filter.1 h1).2
    obtain ⟨q, h7, h8⟩ := (mem_th K f (nz h4)).1 h2
    have hpq : p ≠ q := by rintro rfl; exact h3 ((K.ps_lab f h7).symm.trans (K.ps_lab f h1))
    obtain ⟨e, e1, e2, e3⟩ := stp K.H h6 h8 hpq
    rcases kd h4 with ⟨h, -⟩ | ⟨-, -, r, rfl⟩
    · omega
    refine mem_image.2 ⟨e, mem_biUnion.2 ⟨p, h1, mem_filter.2 ⟨mem_univ _, e1, K.fr_hx (e2.trans (hx_rp t).symm) (fr1 t),
      e3 ▸ K.ps_off h7, r, e3 ▸ pr h7⟩⟩, ?_⟩
    rw [e2, e3, K.ps_lab f h7]
  have t1 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → wt x = 1 → 2 * cz (th f) Zs x + fp (th f) wt Zs x ≤ lc m := by
    intro x hx' h1
    rcases kd hx' with ⟨-, p, h⟩ | ⟨h, -⟩
    · have h2 := cz1 x hx'
      have h3 := fp1 x hx'
      rw [h, sum_singleton] at h2 h3
      have h4 := table5 K hw (K.ps_off (h ▸ mem_singleton_self p : p ∈ ps x))
      rcases lpm with ⟨h6, h7, -⟩ | ⟨-, h7, -⟩
      · have := (h4.2.2 (h5 h6)).1; omega
      · have := h4.1; omega
    · omega
  have t2 : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → wt x = 2 → cz (th f) Zs x + fp (th f) wt Zs x ≤ pc m := by
    intro x hx' h1
    rcases kd hx' with ⟨h, -⟩ | ⟨-, h2, q, rfl⟩
    · omega
    · have h4 : ∀ n, (∀ p ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z), (iC a b c D g i neg p).card + (iM a b c D g i neg p).card ≤ n) →
          ∑ p ∈ ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z),
            ((iC a b c D g i neg p).card + (iM a b c D g i neg p).card) ≤ 2 * n := fun n hn => by
        have := sum_le_card_nsmul (ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z)) (fun p =>
          (iC a b c D g i neg p).card + (iM a b c D g i neg p).card) n hn
        rwa [h2, smul_eq_mul] at this
      have h6 := cz1 _ hx'
      have h7 := fp1 _ hx'
      simp only [sum_add_distrib] at h4
      rcases lpm with ⟨h8, -, h9⟩ | ⟨-, -, h9⟩
      · have := h4 1 fun p hp => ((table5 K hw (K.ps_off hp)).2.2 (h5 h8)).2 ⟨q, pr hp⟩
        omega
      · have := h4 2 fun p hp => by have := (table K hw (K.ps_off hp)).2 ⟨q, pr hp⟩; omega
        omega
  have t1' : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → wt x = 1 → cz (th f) Zs x ≤ 2 := fun x hx' h => by
    have := t1 x hx' h
    rcases lpm with ⟨-, h7, -⟩ | ⟨-, h7, -⟩ <;> omega
  have t2' : ∀ x : Ver a b c D g i neg Z, x ∉ Zs → wt x = 2 → cz (th f) Zs x ≤ 2 := fun x hx' h => by
    rcases kd hx' with ⟨h, -⟩ | ⟨-, h2, q, rfl⟩
    · omega
    refine (cz1 _ hx').trans ?_
    have := sum_le_card_nsmul (ps (Sum.inr (Sum.inl q) : Ver a b c D g i neg Z)) (fun p => (iC a b c D g i neg p).card) 1
      fun p hp => by have := (table K hw (K.ps_off hp)).2 ⟨q, pr hp⟩; omega
    rwa [h2] at this
  refine ⟨fun t => K.tf_card f _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (z | q | p)
    exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]
  · intro x hx' h1
    rcases kd hx' with ⟨-, p, h⟩ | ⟨h, -⟩
    swap
    · omega
    have h2 := K.dg_eq f (nz hx')
    rw [dg_six K, h, sum_singleton] at h2
    have := K.fd_le p
    have := K.fd_ge (K.ps_off (h ▸ mem_singleton_self p : p ∈ ps x))
    omega
  · intro x hx' h1
    rcases kd hx' with ⟨h, -⟩ | ⟨-, h2, q, rfl⟩
    · omega
    have h3 := K.dg_eq f (nz hx')
    rw [dg_six K, sum_congr rfl fun p hp => le_antisymm (K.fd_le' (swn q) (pr hp)) (K.fd_ge (K.ps_off hp)), sum_const, h2,
      smul_eq_mul] at h3
    omega
  · intro t x hx' z hz h1 h2 h3 h4 h5 h6
    obtain ⟨p, h7, h8⟩ := (mem_th K f (nz h1)).1 hx'
    obtain ⟨q, h9, h10⟩ := (mem_th K f (nz h2)).1 hz
    have := uq h8 h10 (third h1 h3 h5 p h7) (third h2 h4 h6 q h9)
    rw [← K.ps_lab f h7, ← K.ps_lab f h9, this]
  · intro x h1 h2 h3
    rw [cz, card_eq_zero, filter_eq_empty_iff]
    rintro t - ⟨h4, z, h5, h6⟩
    obtain ⟨p, h7, h8⟩ := (mem_th K f (nz h1)).1 h4
    obtain ⟨q, h9, h10, -⟩ := onZ h5 h6
    have := uq h8 h9 (third h1 h2 h3 p h7) (K.on_ch h10)
    exact K.ps_off h7 (this ▸ h10)
  · intro x x' hx1 hx2 hne
    refine card_le_one.2 fun t ht t' ht' => Subtype.ext ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 ht'
    obtain ⟨p, a1, a2⟩ := (mem_th K f (nz hx1)).1 h1
    obtain ⟨q, a3, a4⟩ := (mem_th K f (nz hx2)).1 h2
    obtain ⟨p', a1', a2'⟩ := (mem_th K f (nz hx1)).1 h1'
    obtain ⟨q', a3', a4'⟩ := (mem_th K f (nz hx2)).1 h2'
    rw [← hx_rp] at a2 a4 a2' a4'
    have := K.cod_hx f hne a1 a1' a3 a3' (fr1 t) (fr1 t') a2 a4 a2' a4'
    rwa [hx_rp, hx_rp] at this
  · intro x hx'
    rcases kd hx' with ⟨h, -⟩ | ⟨h, -⟩
    · exact t1' x hx' h
    · exact t2' x hx' h
  · exact t1
  · exact t2
  · -- dens
    intro B hB
    have hB' : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z := fun x hx => nz (hB x hx)
    have h1 := dens K.H K.hG (pB B)
    have h1' := fun h6 => hd h6 (pB B)
    rw [K.card_pB hB' f] at h1 h1'
    have h1 := le_X h1
    suffices h2 : xx (th f : HF a b c g i neg → Finset (Ver a b c D g i neg Z)) B ≤
        ∑ h : G ⧸ Subgroup.closure {a, b}, (((pB B).filter fun p => Inc p h).card - 1) by
      unfold Xs
      split_ifs with h6
      · exact h2.trans (le_min h1 (h1' h6.1 h6.2.1 h6.2.2))
      · exact h2.trans h1
    · unfold xx
      refine le_trans (sum_le_sum (g := fun t : HF a b c g i neg => ((pB B).filter fun p => Inc p t.1).card - 1) fun t _ => ?_) ?_
      · refine Nat.sub_le_sub_right ((card_le_card (t := ((pB B).filter fun p => Inc p t.1).image (lab f)) fun x hx' => ?_).trans card_image_le) 1
        obtain ⟨h1, h2⟩ := mem_filter.1 hx'
        obtain ⟨p, h3, h4⟩ := (mem_th K f (hB' x h1)).1 h2
        exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_biUnion.2 ⟨x, h1, h3⟩, h4⟩, K.ps_lab f h3⟩
      · rw [← sum_image (s := (univ : Finset (HF a b c g i neg))) (g := Subtype.val)
          (f := fun h => ((pB B).filter fun p => Inc p h).card - 1) fun _ _ _ _ h => Subtype.ext h]
        exact sum_le_sum_of_subset (subset_univ _)
  · -- Z1
    intro t z hz z' hz' h1 h2
    obtain ⟨p, h3, h4, rfl⟩ := onZ hz h1
    obtain ⟨q, h5, h6, rfl⟩ := onZ hz' h2
    rw [uq h3 h5 (K.on_ch h4) (K.on_ch h6)]
  · -- Zpos
    intro x hx'
    obtain ⟨z, rfl⟩ := mem_Zs.1 hx'
    obtain ⟨e, he, p, h1, h2, h3⟩ := hZp z
    exact ⟨cls ⟨e, he⟩, by rw [th_cls K]; exact Cu.mem_tf_inl f h1 h2 h3⟩
  · -- ZU
    set U : G ⧸ D := ((nxt a b c g i k₀ : G) : G ⧸ D) with hU
    have oU : OnC a b c D g i neg U := Or.inr ⟨k₀, hk₀, rfl⟩
    have eU : U = (y k₀ * b * a : G) := K.U_eq hk₀
    have cU : (univ.filter fun t : HF a b c g i neg => Inc U t.1).card = m - 1 := by
      have h1 := sixfold K (fun t : HF a b c g i neg => Inc U t.1)
      have h2 : (univ.filter fun e : TF a b c g i neg => Inc U (cls e).1).card = fd a b c D g i neg U := by
        unfold fd
        rw [← K.cardF (P := fun e => U ∈ tri a b D e)]
        simp only [← K.inc_tri]; rfl
      have h3 := K.fd_add U
      have h4 : (univ.filter fun e : G => ¬ Fr a b c g i neg e ∧ U ∈ tri a b D e) = univ.filter fun x => hx a b x = hx a b (y k₀) := by
        refine filter_congr fun e _ => ?_
        rw [← K.inc_tri]
        constructor
        · rintro ⟨h5, h6⟩
          by_cases h7 : Cvx a b y e
          · obtain ⟨n, h7⟩ := h7
            rw [h7] at h6 ⊢
            rcases K.pts_cvx h6 with h | h | h
            · exact absurd (eU.symm.trans h) (K.ring.pu0 _ _)
            · exact absurd (eU.symm.trans h) (K.ring.pu0 _ _)
            · rw [K.ring.uu0 _ _ (eU.symm.trans h)]
          · by_cases h8 : Swt a b c g i e
            · obtain ⟨q, h8⟩ := h8
              have h9 := K.inc_sw q
              rw [← h8] at h9
              exact absurd (eU.symm.trans (K.ch_uniq h7 h6 h9 (K.on_ch oU) (Or.inl ⟨_, rfl⟩))) (K.ring.pu0 _ _)
            · exact absurd (K.fr_of h7 h8) h5
        · intro h
          exact ⟨fun h' => K.fr_not_cvx h' ⟨_, h⟩, by rw [h, eU]; exact inc_u K.H _⟩
      rw [h4, six_of K.H] at h3
      rw [h2] at h1
      omega
    refine ⟨univ.filter fun t => Inc U t.1, cU, ⟨Sum.inl (f U), mem_Zs.2 ⟨_, rfl⟩, fun t ht => ?_⟩, fun x hx' => ?_, ?_⟩
    · exact (mem_th' K f).2 ⟨U, (mem_filter.1 ht).2, by unfold lab; rw [dite_eq_left oU]⟩
    · refine card_le_one.2 fun t ht t' ht' => Subtype.ext ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 ht
      obtain ⟨h1', h2'⟩ := mem_filter.1 ht'
      have h1 := (mem_filter.1 h1).2
      have h1' := (mem_filter.1 h1').2
      obtain ⟨p, a1, a2⟩ := (mem_th K f (nz hx')).1 h2
      obtain ⟨p', a1', a2'⟩ := (mem_th K f (nz hx')).1 h2'
      have n1 : U ≠ p := fun h => K.ps_off a1 (h ▸ oU)
      have n2 : U ≠ p' := fun h => K.ps_off a1' (h ▸ oU)
      by_cases hpp : p = p'
      · rw [← hpp] at a2'
        exact inc2 K.H K.hG n1 h1 a2 h1' a2'
      · obtain ⟨q, -, s1, s2⟩ := K.ps_two a1 a1' hpp
        by_contra hne
        refine inc3 K.H K.hG n1 hpp n2.symm h1 a2 s1 s2 a2' h1' (fun h => ?_) (fun h => ?_) (Ne.symm hne)
        · rw [← hx_rp] at h; exact K.fr_not_sw (fr1 t) ⟨q, h⟩
        · rw [← hx_rp] at h; exact K.fr_not_sw (fr1 t') ⟨q, h.symm⟩
    · obtain ⟨e, he, h1⟩ := K.free_at_P hk₁
      have oP : OnC a b c D g i neg (g k₁ : G ⧸ D) := Or.inl ⟨k₁, rfl⟩
      rw [← K.inc_tri] at h1
      refine ⟨cls ⟨e, he⟩, fun h => ?_, Sum.inl (f (g k₁ : G)), (mem_th' K f).2 ⟨_, h1, by unfold lab; rw [dite_eq_left oP]⟩, mem_Zs.2 ⟨_, rfl⟩⟩
      have h2 := uq (t := cls ⟨e, he⟩) (mem_filter.1 h).2 h1 (K.on_ch oU) (K.on_ch oP)
      rw [eU, K.hg] at h2
      exact K.ring.pu0 _ _ h2
  · -- Z2
    exact card_image_le.trans (by rwa [card_univ])
  · -- key
    intro B hB h1 h2
    have hB' : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z := fun x hx => nz (hB x hx)
    have cB : (pB B).card = ww Sparse.wt B := K.card_pB hB' f
    refine (hmany (pB B) (fun p hp => ?_) (fun q s s' h => ?_) (by rwa [cB]) (by rwa [cB])).trans ?_
    · obtain ⟨x, -, hx'⟩ := mem_biUnion.1 hp; exact K.ps_off hx'
    · refine (K.mem_pB f hB').2 ?_
      have h1 := (K.mem_pB f hB').1 h
      have h2 := lab_pair K.H K.C f q s
      have h3 := lab_pair K.H K.C f q s'
      unfold swe at h1 ⊢
      rw [h2] at h1; rw [h3]; exact h1
    · unfold crP cr
      rw [← card_image_of_injective (univ.filter _) (Subtype.val_injective (p := fun h => ∃ e, hx a b e = h ∧ Fr a b c g i neg e))]
      refine card_le_card fun h hh => ?_
      obtain ⟨-, h3, ⟨p, h4, h5⟩, q, h6, h7, h8⟩ := mem_filter.1 hh
      refine mem_image.2 ⟨⟨h, h3⟩, mem_filter.2 ⟨mem_univ _, ⟨lab f p, (mem_th' K f).2 ⟨p, h5, rfl⟩, (K.mem_pB f hB').1 h4⟩,
        lab f q, (mem_th' K f).2 ⟨q, h8, rfl⟩, fun h' => h6 ((K.mem_pB f hB').2 h'), fun h' => h7 ((K.lab_inl_iff f).1 (mem_Zs.1 h'))⟩, rfl⟩
  · -- tot
    have : NeZero L := ⟨by have := K.hL; omega⟩
    set B : Finset (Ver a b c D g i neg Z) := univ.filter fun x => x ∉ Zs with hB
    have hB' : ∀ x ∈ B, ¬ ∃ z, x = Sum.inl z := fun x hx => nz (mem_filter.1 hx).2
    have cB : (pB B).card = ww Sparse.wt B := K.card_pB hB' f
    have cY : (univ.image fun k : ZMod L => (y k : G ⧸ D)).card = L := by
      rw [card_image_of_injective _ fun k l h => K.geo.pinj _ _ h, card_univ, ZMod.card]
    have hdis : Disjoint (pB B) (univ.image fun k : ZMod L => (y k : G ⧸ D)) := disjoint_left.2 fun p hp hp' => by
      obtain ⟨x, -, hx'⟩ := mem_biUnion.1 hp
      obtain ⟨k, -, rfl⟩ := mem_image.1 hp'
      exact K.ps_off hx' (K.on_y k)
    have h1 := card_le_univ (pB B ∪ univ.image fun k : ZMod L => (y k : G ⧸ D))
    rw [card_union_of_disjoint hdis, cB, cY] at h1
    have := K.hL
    rw [Nat.card_eq_fintype_card]
    omega

end SmallM
