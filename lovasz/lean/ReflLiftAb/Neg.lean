import ReflLiftAb.Minus

/-! Forests of `G/N` for `k ≡ -1`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c r : G} {k : ℤ} {d : ℕ}

/-- As `small`, a point is not its own neighbour. -/
lemma Set'.small' {D : Subgroup G} (S : Set' a b c r D k d) {Q : Type u} [Group Q] {φ : G →* Q} (hk : φ.ker = S.N)
    [Finite G] [Finite Q] (hφ : Function.Surjective φ) (hd : d ∣ orderOf (c * b)) (h8 : 8 ≤ d)
    {Z : Finset (Q ⧸ D.map φ)} (hZ : Z.Nonempty) (hv : Even (Nat.card (Q ⧸ D.map φ) + Z.card))
    (h1 : ∀ p ∈ Z, ∃ q ∈ Z, Arc (φ a) (D.map φ) p q) (h2 : Z.card * (Z.card - 1) < 2 * d) :
    ∃ T : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ D.map φ)) T ∧ 2 * T.card + Z.card = Nat.card (Q ⧸ D.map φ) := by
  have := Fintype.ofFinite Q
  have hn := S.nbr hk hd
  have H := S.pts hk hφ
  refine FaceCycles.forest_of_fan H (S.fan hk) (by omega) hZ hv (fun g hg => ?_) ?_
  · obtain ⟨q, hq, g', h3, h4⟩ := h1 _ hg
    refine ⟨g⁻¹ * g', S.turn_all hk (QuotientGroup.eq.1 h3.symm), ?_⟩
    rw [mul_inv_cancel_left, h4]; exact hq
  · refine lt_of_le_of_lt (Finset.sum_le_card_nsmul Z _ (Z.card - 1) fun z hz => ?_) ?_
    · rw [← Finset.card_erase_of_mem hz]
      refine Finset.card_le_card fun y hy => ?_
      obtain ⟨h3, g, h4, h5⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_erase.2 ⟨fun h => ?_, h3⟩
      exact H.ne1 g (h4.trans (h.symm.trans h5.symm))
    · rw [smul_eq_mul]; omega

section
variable (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) {i : ℤ} (hi : k = d * i - 1)
  {Q : Type u} [Group Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
include hd hi hφ hk

/-- the four points of the walk are different -/
lemma four_ne (d3 : 3 ≤ d) : qp φ (Subgroup.closure {b, c}) 1 ≠ qp φ _ (b * a) ∧ qp φ (Subgroup.closure {b, c}) 1 ≠ qp φ _ a ∧
    qp φ (Subgroup.closure {b, c}) 1 ≠ qp φ _ (c * a) ∧ qp φ (Subgroup.closure {b, c}) (b * a) ≠ qp φ _ a ∧
    qp φ (Subgroup.closure {b, c}) (b * a) ≠ qp φ _ (c * a) ∧ qp φ (Subgroup.closure {b, c}) a ≠ qp φ _ (c * a) := by
  have z0 : a = (c * b) ^ (0 : ℤ) * a := by simp
  have z1 : b * a = (c * b) ^ (0 : ℤ) * b * a := by simp
  have z2 : c * a = (c * b) ^ (1 : ℤ) * b * a := by rw [zpow_one, mul_assoc c b b, S.b2, mul_one]
  have hdk : (d : ℤ) ∣ k + 1 := ⟨i, by rw [hi]; ring⟩
  have dne : ∀ {m : ℤ}, (d : ℤ) ∣ m → |m| < d → m = 0 := fun h h' => Int.eq_zero_of_abs_lt_dvd h h'
  refine ⟨S.p0 hk S.bD, ?_, S.p0 hk S.cD, ?_, ?_, ?_⟩
  · have := S.p0 hk (Subgroup.one_mem _); rwa [one_mul] at this
  · intro h
    rw [z1] at h; nth_rewrite 2 [z0] at h
    have h1 := dvd_add (S.p2 hk hd h.symm) hdk
    have := dne (m := 1) (by convert h1 using 1; ring) (by rw [abs_lt]; omega); omega
  · intro h
    rw [z1, z2] at h
    have := dne (S.p3 hk hd h) (by rw [abs_lt]; omega); omega
  · intro h
    rw [z2] at h; nth_rewrite 1 [z0] at h
    have h1 := dvd_add (S.p2 hk hd h) hdk
    have := dne (m := 2) (by convert h1 using 1; ring) (by rw [abs_lt]; omega); omega

/-- a star around `D` has no isolated points -/
lemma star_arc (B : Finset (Subgroup.closure {b, c} : Subgroup G)) (hB : B.Nonempty) :
    ∀ p ∈ insert (qp φ (Subgroup.closure {b, c}) 1) (B.image fun x => qp φ _ (x.1 * a)),
      ∃ q ∈ insert (qp φ (Subgroup.closure {b, c}) 1) (B.image fun x => qp φ _ (x.1 * a)),
        Arc (φ a) ((Subgroup.closure {b, c}).map φ) p q := by
  have a2 : φ a * φ a = 1 := by rw [← map_mul, S.a2, map_one]
  have A1 : ∀ x ∈ Subgroup.closure {b, c}, Arc (φ a) ((Subgroup.closure {b, c}).map φ) (qp φ _ 1) (qp φ _ (x * a)) := fun x hx =>
    ⟨φ x, by rw [show qp φ (Subgroup.closure {b, c}) 1 = ((1 : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) by rw [qp, map_one], QuotientGroup.eq, mul_one];
             exact Subgroup.inv_mem _ (Subgroup.mem_map_of_mem _ hx), by rw [qp, map_mul]⟩
  intro p hp
  rcases Finset.mem_insert.1 hp with rfl | hp
  · obtain ⟨x, hx⟩ := hB
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx), A1 _ x.2⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨_, Finset.mem_insert_self _ _, arc_symm a2 (A1 _ x.2)⟩

lemma neg_eight [Finite G] [Finite Q] (h8 : 8 ≤ d) (B : Finset (Subgroup.closure {b, c} : Subgroup G)) (hB : B.Nonempty)
    (hB3 : B.card ≤ 3) (Z : Finset (Q ⧸ (Subgroup.closure {b, c}).map φ))
    (hZ : Z = insert (qp φ (Subgroup.closure {b, c}) 1) (B.image fun x => qp φ _ (x.1 * a)))
    (hv : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) + Z.card)) :
    ∃ T : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ (Subgroup.closure {b, c}).map φ)) T ∧
      2 * T.card + Z.card = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) := by
  subst hZ
  refine S.small' hk hφ hd h8 ⟨_, Finset.mem_insert_self _ _⟩ hv (star_arc S hd hi hφ hk B hB) ?_
  have h3 := (Finset.card_insert_le (qp φ (Subgroup.closure {b, c}) 1) (B.image fun x => qp φ _ (x.1 * a))).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hB3) 1)
  generalize (insert (qp φ (Subgroup.closure {b, c}) 1) (B.image fun x => qp φ _ (x.1 * a))).card = n at *
  interval_cases n <;> omega
end

end ReflLiftAb
