import DenseSharp.TreeAlmost

/-! Almost all lines are good, without a condition on common neighbours: the points in parts of the kind
`Z0` are an almost exact set, and the number of bad lines is linear in the losses. -/

namespace Chains

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Dense DenseSharp
open DenseSharp (BagS)
open ManyNeighbours (bp Host gz mem_nF nF dF mem_bp Usable sum_dF nz nz_sub nF_sub host_sub)
open Classical

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {lo : P → ℕ} {m n e r S : ℕ}
variable (B : BagS tr X bag lo m n e r S) (N : Normal fun t => (tr t).image bag)
include B

/-- A line has at most one point in a part of the kind `Z0`. -/
lemma zS_one (t : T) : ((tr t).filter fun p => p ∈ zS N X bag).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨p1, p2⟩ := mem_filter.1 hp
  obtain ⟨q1, q2⟩ := mem_filter.1 hq
  have h1 : outer N (wt' X bag) t p := ⟨p1, (mem_filter.1 p2).2.2⟩
  obtain ⟨Y, hY⟩ := DenseSharp.hosted B N h1
  exact DenseSharp.outer_unique B N hY h1 ⟨q1, (mem_filter.1 q2).2.2⟩

/-- Some point of the huge parts has few lines that are not hosted. -/
lemma exists_dF {Q : ℕ}
    (h : 49 * (m * (hA N X m).card) ≤ 49 * (2 * (hF N m).card) + Q) :
    49 * (m * (hA N X m).card) ≤ 49 * ((hA N X m).card * (hA N X m).card) + Q := by
  have K0 := DenseSharp.host_hF B N
  have h2 : 2 * (hF N m).card ≤ (hA N X m).card * (hA N X m).card := by
    rw [← sum_dF K0, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun v _ => ?_
    rw [← nF_card B.Γ K0]
    exact card_le_card (nF_sub K0 v)
  omega

/-- Some point of `zS` has almost all its lines good, so the huge parts have almost `2 m` points. -/
lemma exists_gz (d : P) (hZ : 0 < (zS N X bag).card) :
    2 * (m * (zS N X bag).card) ≤ (hA N X m).card * (zS N X bag).card +
      2 * ((hN N m).card + 2 * r * m) := by
  have K' : Host tr (hA N X m) (hG N (wt' X bag) m) (hp N) :=
    host_sub (DenseSharp.host_hF B N) (filter_subset _ _)
  set Z := zS N X bag with hZd
  have h1 : ∑ z ∈ Z, 2 * gz (hG N (wt' X bag) m) (zz X bag N d) z ≤ Z.card * (hA N X m).card := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun z _ => ?_
    rw [← nz_card B.Γ K' (DenseSharp.zz_spec B N d)]
    exact card_le_card (nz_sub K' _)
  have h2 : ∑ z ∈ Z, m ≤ ∑ z ∈ Z, (gz (hG N (wt' X bag) m) (zz X bag N d) z + nz' N m z + lo z) :=
    sum_le_sum fun z hz => DenseSharp.gz_big B N d hz
  have h3 := DenseSharp.sum_nz' B N
  have h4 : ∑ z ∈ Z, lo z ≤ 2 * r * m :=
    (sum_le_sum_of_subset fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩).trans B.loss
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h2
  rw [← mul_sum] at h1
  have e1 : m * Z.card = Z.card * m := mul_comm _ _
  have e2 : (hA N X m).card * Z.card = Z.card * (hA N X m).card := mul_comm _ _
  rw [← hZd] at h3
  omega

end

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P}
  {X : Finset P} {bag : P → V} {lo : P → ℕ} {m n e r S : ℕ}

/-- **Almost all lines are good**, with losses that do not contain the number of common neighbours.
`Z` are the points in parts `Z0`, `A` the points in huge parts, `Q = 4 r + 2 S + 2000`. -/
theorem almost (Γ : GeoL tr m) (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : BagS (fun t : {t // Usable tr X bag t} => tr t.1) X bag lo m n e r S)
    (N : Normal fun t : {t // Usable tr X bag t} => (tr t.1).image bag)
    (hU : (univ.filter fun t => ¬ Usable tr X bag t).card ≤ r * m)
    (hU' : 8640 * S ≤ m)
    (hUS : (univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t).card ≤ 64 * S)
    {Q K : ℕ} (hQ : Q = 4 * r + 2 * S + 2000) (hK : K = 246 * r + 100 * S + 100000)
    (hKm : 10 * K ≤ m) :
    ∃ Z A : Finset P, (∀ p ∈ Z, p ∉ X ∧ (bp X bag (bag p)).card = 1) ∧ Disjoint A Z ∧
      45 * ∑ t, (((tr t).filter fun p => p ∈ Z).card - 1 : ℤ) ^ 2 ≤ (K + 1) * m ∧
      A.card ≤ 2 * e + 6 * S + Q ∧ 100 * (2 * m) ≤ 100 * A.card + 220 * Q ∧
      2 * Z.card ≤ A.card + 2 * Q ∧ A.card ≤ 2 * Z.card + 3 * Q ∧
      A.card + Z.card ≤ Fintype.card P ∧ 22 * Fintype.card P ≤ 22 * (A.card + Z.card) + K := by
  obtain ⟨n1, n2, -, n6, n7⟩ := DenseSharp.numbers B N
  have hm := B.H.hm
  have hrS := B.hrS
  rw [← hQ] at n2 n6 hrS
  have m0 : 0 < m := by omega
  obtain ⟨d, -⟩ : ∃ d : P, d ∈ hA N X m := card_pos.1 (by omega)
  have k2 := DenseSharp.good_count B N d
  have k3 := DenseSharp.sum_nz' B N
  have k5 := DenseSharp.not_good_card B N
  have g1 := exists_dF B N (Q := 50 * Q * m) (by
    have : (hG N (wt' X bag) m).card ≤ (hF N m).card := card_le_card (filter_subset _ _)
    omega)
  have g2 := exists_gz B N d
  have h1Z := zS_one B N
  set A := hA N X m with hAdef
  set Z := zS N X bag with hZdef
  set Gd := hG N (wt' X bag) m with hGd
  have hgF : Gd.card ≤ (hF N m).card := card_le_card (filter_subset _ _)
  -- good lines among all lines
  let 𝒢 : Finset T := Gd.image Subtype.val
  have hAZ : Disjoint A Z := disjoint_left.2 fun p => DenseSharp.disj_AZ B N
  set U := A ∪ Z with hUdef
  have h𝒢U : ∀ t ∈ 𝒢, ∀ p ∈ tr t, p ∈ U := by
    intro t ht p hp
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    by_cases h : p = zz X bag N d t'
    · exact mem_union_right _ (h ▸ DenseSharp.zz_mem B N d t' ht')
    · exact mem_union_left _ (DenseSharp.good_pts B N d ht' hp h)
  have h𝒢1 : ∀ t ∈ 𝒢, ((tr t).filter fun p => p ∈ Z).card = 1 := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    rw [DenseSharp.good_one B N d ht', card_singleton]
  -- lines that meet `U` and are not good
  set b := (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U).card with hb
  have cU : b + (hF N m).card + Gd.card ≤ r * m + m * A.card + (hN N m).card := by
    have h1 : (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U) ⊆
        (univ.filter fun t => ¬ Usable tr X bag t) ∪
          (univ.filter fun t : {t // Usable tr X bag t} => t ∉ Gd ∧ ∃ p ∈ tr t.1, p ∈ U).image
            Subtype.val := by
      intro t ht
      obtain ⟨-, h2, h3⟩ := mem_filter.1 ht
      by_cases h : Usable tr X bag t
      · exact mem_union_right _ (mem_image.2 ⟨⟨t, h⟩, mem_filter.2 ⟨mem_univ _, fun h4 =>
          h2 (mem_image.2 ⟨⟨t, h⟩, h4, rfl⟩), h3⟩, rfl⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right hU _))
    have h3 : ((univ.filter fun t : {t // Usable tr X bag t} => t ∉ Gd ∧ ∃ p ∈ tr t.1, p ∈ U).image
        Subtype.val).card + (hF N m).card + Gd.card ≤ m * A.card + (hN N m).card := by
      refine (Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _).trans ?_
      convert k5
    omega
  -- the size of `Z`
  have s3 : m * Z.card ≤ Gd.card + (hN N m).card + 2 * r * m := by
    have h1 : ∑ z ∈ Z, lo z ≤ 2 * r * m :=
      (sum_le_sum_of_subset fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.1⟩).trans
        B.loss
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add k2.le k3) h1)
    rw [mul_comm m, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun p hp => DenseSharp.gz_big B N d (z := p) hp
  have s4 : Gd.card ≤ m * Z.card := by
    rw [← k2, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => gz_le B.Γ (DenseSharp.zz_spec B N d) p
  -- from products with `m` to numbers
  have cut : ∀ {x y : ℕ}, m * x ≤ m * y → x ≤ y := fun h => Nat.le_of_mul_le_mul_left h m0
  have e2 : 2 * r * m = 2 * (r * m) := by ring
  have eQ : Q * m = 4 * (r * m) + 2 * (S * m) + 2000 * m := by rw [hQ]; ring
  have eQ' : 50 * Q * m = 50 * (Q * m) := by ring
  have eK : K * m = 246 * (r * m) + 100 * (S * m) + 100000 * m := by rw [hK]; ring
  rw [e2] at s3 g2
  rw [eQ'] at n2 g1
  -- the huge parts have at least `7 m / 10` points
  have A1 : 7 * m ≤ 10 * A.card := by
    have a0 : 0 < A.card := by omega
    have h1 : Q * m ≤ 75 * (Q * A.card) := by
      calc Q * m ≤ Q * (75 * A.card) := Nat.mul_le_mul_left _ n1
        _ = _ := by ring
    have h2 : A.card * (49 * m) ≤ A.card * (49 * A.card + 3750 * Q) := by
      calc A.card * (49 * m) = 49 * (m * A.card) := by ring
        _ ≤ 49 * (A.card * A.card) + 3750 * (Q * A.card) := by omega
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_left h2 a0
    omega
  have Z1 : A.card ≤ 2 * Z.card + 3 * Q := by
    refine cut ?_
    calc m * A.card ≤ 2 * (m * Z.card) + 3 * (Q * m) := by omega
      _ = _ := by ring
  have Z2 : 2 * Z.card ≤ A.card + 2 * Q := by
    refine cut ?_
    calc m * (2 * Z.card) = 2 * (m * Z.card) := by ring
      _ ≤ m * A.card + 2 * (Q * m) := by omega
      _ = _ := by ring
  have z0 : 0 < Z.card := by omega
  have g3 : 2 * (m * Z.card) ≤ A.card * Z.card + 2 * (Q * m) := by
    have := g2 z0
    omega
  have A2 : ∀ {p q : ℕ}, q * m ≤ p * Z.card → q * (2 * m) ≤ q * A.card + 2 * p * Q := by
    intro p q h
    refine Nat.le_of_mul_le_mul_left (c := Z.card) ?_ z0
    calc Z.card * (q * (2 * m)) = q * (2 * (m * Z.card)) := by ring
      _ ≤ q * (A.card * Z.card + 2 * (Q * m)) := Nat.mul_le_mul_left _ g3
      _ = q * (A.card * Z.card) + 2 * Q * (q * m) := by ring
      _ ≤ q * (A.card * Z.card) + 2 * Q * (p * Z.card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
      _ = _ := by ring
  have A3 := A2 (p := 3) (q := 1) (by omega)
  have A4 := A2 (p := 110) (q := 100) (by omega)
  -- the bad lines
  have b2 : 46 * b ≤ K * m := by omega
  have Km : 10 * (K * m) ≤ m * m := by
    calc 10 * (K * m) = (10 * K) * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hKm
  set W := Uᶜ with hW
  set Cr := univ.filter fun t => (∃ p ∈ tr t, p ∈ W) ∧ ∃ p ∈ tr t, p ∉ W with hCr
  have cW : Cr.card ≤ b := by
    refine card_le_card fun t ht => ?_
    obtain ⟨-, ⟨p, h1, h2⟩, q, h3, h4⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨mem_univ _, fun h => mem_compl.1 h2 (h𝒢U t h p h1), q, h3, ?_⟩
    by_contra h; exact h4 (mem_compl.2 h)
  have hAU : A.card ≤ U.card := card_le_card subset_union_left
  have W1 : 100 * W.card < m := by
    by_contra hcon
    push Not at hcon
    have h3 : m * m ≤ 200 * Cr.card := hcut W hcon (by rw [hW, compl_compl]; omega)
    have h5 : 0 < m * m := Nat.mul_pos m0 m0
    omega
  -- few lines at a point of `W` lie in `W`
  have ins : ∀ w ∈ W, (univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W).card ≤ W.card := by
    intro w hw
    have ex : ∀ t, ∃ q ∈ tr t, q ≠ w := by
      intro t
      obtain ⟨q, hq, h⟩ := exists_mem_ne (s := tr t) (by rw [Γ.card3]; omega) w
      exact ⟨q, hq, h⟩
    choose f f1 f2 using ex
    refine card_le_card_of_injOn f (fun t ht => ?_) fun t ht t' ht' h => ?_
    · exact mem_coe.2 ((mem_filter.1 (mem_coe.1 ht)).2.2 _ (f1 t))
    · exact Γ.two (f2 t).symm (mem_filter.1 (mem_coe.1 ht)).2.1 (f1 t)
        (mem_filter.1 (mem_coe.1 ht')).2.1 (h ▸ f1 t')
  have W2 : ∀ w ∈ W, 99 * m ≤ 100 * (Cr.filter fun t => w ∈ tr t).card := by
    intro w hw
    have h1 : (univ.filter fun t => w ∈ tr t) ⊆ (Cr.filter fun t => w ∈ tr t) ∪
        univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W := by
      intro t ht
      have ht := (mem_filter.1 ht).2
      by_cases h : ∀ p ∈ tr t, p ∈ W
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ht, h⟩)
      · push Not at h
        exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨w, ht, hw⟩, h⟩, ht⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [hdeg] at h2
    have h3 := ins w hw
    omega
  have W3 : 99 * (W.card * m) ≤ 200 * b := by
    have h1 : ∑ w ∈ W, (Cr.filter fun t => w ∈ tr t).card ≤ Cr.card * 2 := by
      simp only [card_filter _ Cr]
      rw [sum_comm]
      refine sum_le_card_nsmul _ _ 2 fun t ht => ?_
      obtain ⟨-, -, q, h3, h4⟩ := mem_filter.1 ht
      have h5 : W.filter (fun p => p ∈ tr t) ⊆ (tr t).erase q := fun p hp => by
        obtain ⟨h6, h7⟩ := mem_filter.1 hp
        exact mem_erase.2 ⟨fun h => h4 (h ▸ h6), h7⟩
      have h6 := card_le_card h5
      rw [card_erase_of_mem h3, Γ.card3] at h6
      rwa [← card_filter]
    have h2 : W.card * (99 * m) ≤ ∑ w ∈ W, 100 * (Cr.filter fun t => w ∈ tr t).card := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ W2
    rw [← mul_sum] at h2
    have e3 : W.card * (99 * m) = 99 * (W.card * m) := by ring
    omega
  have W4 : 22 * W.card ≤ K := by
    refine Nat.le_of_mul_le_mul_right (c := m) ?_ m0
    have e3 : 22 * W.card * m = 22 * (W.card * m) := by ring
    omega
  -- the lines at which `Z` fails
  have fail : (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card ≤
      b + W.card * W.card := by
    have h1 : (univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1) ⊆
        (univ.filter fun t => t ∉ 𝒢 ∧ ∃ p ∈ tr t, p ∈ U) ∪
          W.biUnion fun w => univ.filter fun t => w ∈ tr t ∧ ∀ p ∈ tr t, p ∈ W := by
      intro t ht
      have h2 : t ∉ 𝒢 := fun h => (mem_filter.1 ht).2 (h𝒢1 t h)
      by_cases h : ∃ p ∈ tr t, p ∈ U
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h⟩)
      · push Not at h
        obtain ⟨p, hp⟩ : (tr t).Nonempty := card_pos.1 (by rw [Γ.card3]; omega)
        exact mem_union_right _ (mem_biUnion.2 ⟨p, mem_compl.2 (h p hp),
          mem_filter.2 ⟨mem_univ _, hp, fun q hq => mem_compl.2 (h q hq)⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    rw [← smul_eq_mul]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ ins)
  have W5 : 4840 * (W.card * W.card) ≤ K * m := by
    calc 4840 * (W.card * W.card) = 10 * ((22 * W.card) * (22 * W.card)) := by ring
      _ ≤ 10 * (K * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul W4 W4)
      _ = K * (10 * K) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hKm
  have sq : ∑ t, (((tr t).filter fun p => p ∈ Z).card - 1 : ℤ) ^ 2 ≤
      ((univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card : ℤ) +
        3 * ((univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t).card : ℤ) := by
    have h1 : ∀ t, (((tr t).filter fun p => p ∈ Z).card - 1 : ℤ) ^ 2 ≤
        (if ((tr t).filter fun p => p ∈ Z).card ≠ 1 then 1 else 0) +
          3 * (if (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t then 1 else 0) := by
      intro t
      have h3 : ((tr t).filter fun p => p ∈ Z).card ≤ 3 :=
        (card_le_card (filter_subset _ _)).trans (Γ.card3 t).le
      have h4 : Usable tr X bag t → ((tr t).filter fun p => p ∈ Z).card ≤ 1 := fun h => h1Z ⟨t, h⟩
      -- a line with a point in `X` has at most two points in `Z`
      have h5 : ¬ (∀ p ∈ tr t, p ∉ X) → ((tr t).filter fun p => p ∈ Z).card ≤ 2 := by
        intro h
        push Not at h
        obtain ⟨q, h5, h6⟩ := h
        have h7 : (tr t).filter (fun p => p ∈ Z) ⊆ (tr t).erase q := fun p hp => by
          obtain ⟨h8, h9⟩ := mem_filter.1 hp
          exact mem_erase.2 ⟨fun h => (mem_filter.1 h9).2.1 (h ▸ h6), h8⟩
        have h8 := card_le_card h7
        rwa [card_erase_of_mem h5, Γ.card3] at h8
      generalize ((tr t).filter fun p => p ∈ Z).card = k at h3 h4 h5 ⊢
      by_cases h : (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t
      · rw [ite_eq_left h]
        interval_cases k <;> simp
      · have : k ≤ 2 := by
          by_cases h' : ∀ p ∈ tr t, p ∉ X
          · have := h4 (by by_contra h''; exact h ⟨h', h''⟩)
            omega
          · exact h5 h'
        rw [ite_eq_right h]
        interval_cases k <;> simp
    refine (sum_le_sum fun t _ => h1 t).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
  refine ⟨Z, A, fun p hp => ?_, hAZ, ?_, n6, by omega, Z2, Z1, ?_, ?_⟩
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    exact ⟨h1, h2.2.1 _ rfl⟩
  · have h1 : 45 * ((univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card +
        3 * (univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t).card) ≤
          (K + 1) * m := by
      have e3 : (K + 1) * m = K * m + m := by ring
      omega
    have h2 : (45 * (((univ.filter fun t => ((tr t).filter fun p => p ∈ Z).card ≠ 1).card : ℤ) +
        3 * ((univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t).card : ℤ))) ≤
          (K + 1) * m := by
      exact_mod_cast h1
    linarith
  · rw [← card_union_of_disjoint hAZ]; exact card_le_univ _
  · have cP : Fintype.card P = A.card + Z.card + W.card := by
      rw [← card_union_of_disjoint hAZ, ← hUdef, hW, card_add_card_compl]
    omega

end Chains
