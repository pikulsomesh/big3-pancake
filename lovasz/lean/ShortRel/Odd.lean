import ShortRel.Main
import Tutte.Connectivity

/-! The forest for a loop with eight points, when `aba` commutes with `c(ab)c` and `bc` has odd
order (`lovasz/SHORT_RELATIONS.md`, Theorem 4). Then `a`, `b` and `r = bcbcb` are as in Theorem D, and
the proof of Theorem D works for the loop, because fewer than `d` points never separate the others. -/

namespace ShortRel

open HardCase TheoremD
open Classical

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G}

/-- Neighbours. -/
def Nb (a : G) (D : Subgroup G) (x y : G ⧸ D) : Prop := ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) = y

lemma arcTr [Fintype G] (S : Setting a b r D) :
    Tutte.ArcTr G (Nb a D) (nbrs a D).ncard := by
  have symm : ∀ x y, Nb a D x y → Nb a D y x := by
    rintro _ _ ⟨h, rfl, rfl⟩
    exact ⟨h * a, rfl, by rw [S.aa]⟩
  have out : ∀ x, (Finset.univ.filter fun y => Nb a D x y).card = (nbrs a D).ncard := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (nbrs a D) (MulAction.injective g)]
    congr 1
    ext y
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_image, nbrs]
    constructor
    · rintro ⟨h, h1, rfl⟩
      refine ⟨_, ⟨g⁻¹ * h, QuotientGroup.eq.1 h1.symm, rfl⟩, ?_⟩
      change ((g * (g⁻¹ * h * a) : G) : G ⧸ D) = _
      rw [mul_assoc, mul_inv_cancel_left]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨g * x, QuotientGroup.mk_mul_of_mem g hx, by rw [mul_assoc]; rfl⟩
  refine ⟨?_, ?_, out, fun x => ?_, ?_, ?_⟩
  · rintro g _ _ ⟨h, rfl, rfl⟩
    exact ⟨g * h, rfl, by rw [mul_assoc]; rfl⟩
  · rintro _ _ _ _ ⟨h, rfl, rfl⟩ ⟨h', rfl, rfl⟩
    refine ⟨h' * h⁻¹, ?_, ?_⟩
    · change ((h' * h⁻¹ * h : G) : G ⧸ D) = _; rw [inv_mul_cancel_right]
    · change ((h' * h⁻¹ * (h * a) : G) : G ⧸ D) = _; rw [← mul_assoc, inv_mul_cancel_right]
  · rw [← out x]; congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨symm _ _, symm _ _⟩
  · rintro x ⟨h, h1, h2⟩
    exact S.ne1 h (h1.trans h2.symm)
  · intro N ⟨x, hx⟩ hN
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x
    apply hN
    rw [Finset.eq_univ_iff_forall]
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine S.flag_ind (fun g => (g : G ⧸ D) ∈ N) ?_ ?_ ?_ hx g
    · intro g hg
      by_contra h
      have : ((g * a : G) : G ⧸ D) ∈ Tutte.bdry (Nb a D) N :=
        Tutte.mem_bdry.2 ⟨h, _, hg, g, rfl, rfl⟩
      rw [hcon] at this
      exact Finset.notMem_empty _ this
    · intro g hg; rwa [S.pb]
    · intro g hg; rwa [S.pr]

/-- A set of eight points with a triple in it is `Tight` if every point has at least 13 neighbours. -/
lemma tight_eight [Fintype G] (S : Setting a b r D) (hd : 13 ≤ (nbrs a D).ncard)
    {Z : Finset (G ⧸ D)} (h8 : Z.card = 8) (hin : (inner a b D Z).Nonempty)
    (hn : ∀ x ∈ Z, ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) ∈ Z) : Tight a b D Z := by
  obtain ⟨g, hg⟩ := hin
  refine ⟨Finset.card_pos.1 (by omega), hn, fun K P hK hne hdis hdj hcl hc => ?_⟩
  have h1 : 0 < (inner a b D K).card := Finset.card_pos.2 ⟨g, by
    rw [mem_inner] at hg ⊢; exact ⟨hK hg.1, hK hg.2.1, hK hg.2.2⟩⟩
  have h2 := Finset.card_le_card hK
  have h3 : 2 * P.card < K.card := Nat.lt_of_mul_lt_mul_left (a := Nat.card D) (by nlinarith)
  by_cases hP : P.card ≤ 1
  · omega
  push Not at hP
  obtain ⟨C, hC, C', hC', hCC⟩ := Finset.one_lt_card.1 hP
  have hbd : Tutte.bdry (Nb a D) C ⊆ K := by
    intro y hy
    obtain ⟨h4, _, hx, h, rfl, rfl⟩ := Tutte.mem_bdry.1 hy
    exact (hcl C hC h hx).resolve_left h4
  obtain ⟨y, hy⟩ := hne C' hC'
  have hfar : (Tutte.far (Nb a D) C).Nonempty := by
    refine ⟨y, Tutte.mem_far.2 ⟨fun h => hCC (hdj C hC C' hC' y h hy), ?_⟩⟩
    rintro _ hx ⟨h, rfl, h5⟩
    rcases hcl C hC h hx with h6 | h6
    · exact hCC (hdj C hC C' hC' y (h5 ▸ h6) hy)
    · exact hdis C' hC' y hy (h5 ▸ h6)
  have h4 := (arcTr S).connectivity C (hne C hC) hfar
  have h5 := Finset.card_le_card hbd
  omega

/-- If `c(aba)c` commutes with `b`, then `bcbcb` commutes with `a`. -/
lemma comm_r (I : Invs a b c) (braid : a * b * a = b * a * b)
    (h : c * (a * b * a) * c * b = b * (c * (a * b * a) * c)) :
    b * c * b * c * b * a = a * (b * c * b * c * b) := by
  have aa : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, I.a2, one_mul]
  have bb : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, I.b2, one_mul]
  have cc : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
  rw [braid] at h
  have h1 := congrArg (fun x => b * c * x * (c * b)) h
  simp only [mul_assoc, bb, cc, I.b2, mul_one] at h1 ⊢
  exact h1.symm

/-- The relation of Theorem D for `a`, `b`, `r = bcbcb`, if `bc` has odd order. -/
lemma setting_odd (I : Invs a b c) (braid : a * b * a = b * a * b)
    (gen : Subgroup.closure ({a, b, c} : Set G) = ⊤) (haD : a ∉ Subgroup.closure ({b, c} : Set G))
    (h : c * (a * b * a) * c * b = b * (c * (a * b * a) * c)) {k : ℕ} (hk : Odd k)
    (hbc : (b * c) ^ k = 1) :
    Setting a b (b * c * b * c * b) (Subgroup.closure {b, c}) := by
  have bb : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, I.b2, one_mul]
  have cc : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
  set r := b * c * b * c * b with hr
  have hcm : ∀ K : Subgroup G, b ∈ K → r ∈ K → c ∈ K := by
    intro K hb hrK
    have h2 : (b * c) ^ 2 ∈ K := by
      have : (b * c) ^ 2 = r * b := by rw [pow_two, hr]; simp only [mul_assoc, I.b2, mul_one]
      rw [this]; exact K.mul_mem hrK hb
    obtain ⟨j, rfl⟩ := hk
    have h3 : b * c = ((b * c) ^ 2) ^ (j + 1) := by
      rw [← pow_mul, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ, hbc, one_mul]
    have h4 : b * c ∈ K := by rw [h3]; exact K.pow_mem h2 _
    exact (K.mul_mem_cancel_left hb).1 h4
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  refine ⟨I.a2, I.b2, ?_, braid, comm_r I braid h, ?_, ?_, haD⟩
  · rw [hr]; simp only [mul_assoc, bb, cc, I.b2]
  · rw [eq_top_iff, ← gen, Subgroup.closure_le]
    have mb : b ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
    have mr : r ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
    rintro x (h | h | h)
    · rw [h]; exact Subgroup.subset_closure (by simp)
    · rw [h]; exact mb
    · rw [h]; exact hcm _ mb mr
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      have mb : b ∈ Subgroup.closure ({b, r} : Set G) := Subgroup.subset_closure (by simp)
      have mr : r ∈ Subgroup.closure ({b, r} : Set G) := Subgroup.subset_closure (by simp)
      rintro x (h | h)
      · rw [h]; exact mb
      · rw [h]; exact hcm _ mb mr
    · rw [Subgroup.closure_le]
      rintro x (h | h) <;> rw [h]
      · exact hbD
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hbD hcD) hbD) hcD) hbD

/-- The last step when `bc` has odd order in the quotient by `(abac)⁴`. -/
lemma hamilton_odd [Fintype G] [DecidableEq G] {H : Type u} [Group H] {φ : G →* H} {χ : G →* ℤˣ}
    (L : Loop a b c χ)
    (hq : Commute (turn a b c ^ 4) (a * b)) (F : Q a b c 4 H φ) {χ' : H →* ℤˣ}
    (P' : Par (φ a) (φ b) (φ c) χ') (hd : 13 ≤ degree a b c 4)
    (hv : Even (Nat.card (H ⧸ Subgroup.closure {φ b, φ c})))
    (hs : φ c * (φ a * φ b * φ a) * φ c * φ b = φ b * (φ c * (φ a * φ b * φ a) * φ c))
    {k : ℕ} (hk : Odd k) (hbc : (b * c) ^ k ∈ core a b c 4)
    (hA : ∀ i : ℕ, turn (φ a) (φ b) (φ c) ^ i ∈ Subgroup.closure {φ b, φ c} → 4 ∣ i)
    (hB : ∀ i : ℕ, φ a * turn (φ a) (φ b) (φ c) ^ i * φ a ∈ Subgroup.closure {φ b, φ c} → 4 ∣ i) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Finite H := Finite.of_surjective φ F.surj
  have : Fintype H := Fintype.ofFinite H
  have haD : φ a ∉ Subgroup.closure {φ b, φ c} := by
    simpa using P'.lemma1 hv (e := 1) (Subgroup.one_mem _)
  have hbc' : (φ b * φ c) ^ k = 1 := by
    rw [← map_mul, ← map_pow]
    exact (F.ker ▸ hbc : (b * c) ^ k ∈ φ.ker)
  have S := setting_odd P'.I P'.braid P'.gen haD hs hk hbc'
  set D' := Subgroup.closure {φ b, φ c} with hD'
  have hbD : φ b ∈ D' := Subgroup.subset_closure (by simp)
  have hn := ncard_points P' hv (by decide) (turn_pow F) hA hB
  let Z := (Set.toFinite (loopPoints (φ a) (φ b) (φ c) D')).toFinset
  have hZm : ∀ p, p ∈ Z ↔ p ∈ loopPoints (φ a) (φ b) (φ c) D' := fun p => by simp [Z]
  have hZ : (Z : Set _) = loopPoints (φ a) (φ b) (φ c) D' := by ext p; exact hZm p
  have hZc : Z.card = 8 := by rw [← Set.ncard_coe_finset, hZ, hn]
  have paba : ((φ a * φ b * φ a : H) : H ⧸ D') = (φ b * φ a : H) := by simpa using S.paba 1
  have hin : (1 : H) ∈ inner (φ a) (φ b) D' Z := by
    rw [mem_inner]
    refine ⟨(hZm _).2 ⟨0, Or.inl (by simp)⟩, (hZm _).2 ⟨0, Or.inr (Or.inl (by simp))⟩,
      (hZm _).2 ⟨0, Or.inr (Or.inr (Or.inr ?_))⟩⟩
    simp only [pow_zero, one_mul]; exact paba.symm
  have hnb : ∀ x ∈ Z, ∃ h : H, (h : H ⧸ D') = x ∧ ((h * φ a : H) : H ⧸ D') ∈ Z := by
    intro x hx
    obtain ⟨i, h | h | h | h⟩ := (hZm x).1 hx
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inl (by rw [mul_assoc, P'.I.a2, mul_one])⟩⟩
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    · exact ⟨_, h.symm, (hZm _).2 ⟨i, Or.inr (Or.inr (Or.inl (by
        rw [mul_assoc _ (φ a) (φ a), P'.I.a2, mul_one])))⟩⟩
  have hd' : 13 ≤ (nbrs (φ a) D').ncard := by
    have := degree_eq F
    rw [map_D] at this
    rw [this]; exact hd
  obtain ⟨T, hT, hTc⟩ := diamond_forest S Z (Or.inr (tight_eight S hd' hZc ⟨1, hin⟩ hnb)) (by
    rw [hZc, ← Nat.card_eq_fintype_card, add_assoc]; exact hv.add_odd (by decide))
  rw [hZ] at hT
  have e := map_D (b := b) (c := c) φ
  refine hamilton_of_quotient L hq φ F.surj F.ker hB (S := T) ?_ ?_
  · rw [e]; exact hT
  · rw [e, ← hD', hn, ← hTc, hZc]

end ShortRel
