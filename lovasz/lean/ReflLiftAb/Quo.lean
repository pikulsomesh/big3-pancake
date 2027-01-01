import ReflLiftAb.Alg
import FaceCycles.Fan

/-! The quotient `G/N`, `N = ⟨X, Z⟩`: its points, and forests from `FaceCycles.forest_of_fan`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

namespace Set'
set_option linter.unusedSectionVars false
variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {k : ℤ} {d : ℕ} (S : Set' a b c r D k d)
  {Q : Type u} [Group Q] {φ : G →* Q} (hk : φ.ker = S.N)
include hk

lemma kN {n : G} : φ n = 1 ↔ n ∈ S.N := by rw [← MonoidHom.mem_ker, hk]

lemma two : Two a D φ := by
  intro n hn
  rw [hk] at hn
  obtain ⟨i, j, rfl⟩ := hn
  refine ⟨Xx b c d ^ j, ⟨by rw [hk]; exact S.XN j, S.XD j⟩, Xx b c d ^ i, ⟨by rw [hk]; exact S.XN i, S.XD i⟩, ?_⟩
  rw [(S.cXZ i j).eq, S.Zpow]

lemma triv : ∀ n ∈ φ.ker, n ∈ D → a * n * a ∈ D → n = 1 := by
  intro n hn hD h
  rw [hk] at hn
  obtain ⟨i, rfl⟩ := S.N_D hn hD
  rw [← S.Zpow] at h
  exact (S.Z_free h).1

lemma pt {g g' : G} (h : ((φ g : Q) : Q ⧸ D.map φ) = (φ g' : Q)) : ∃ e ∈ D, ∃ n ∈ S.N, g⁻¹ * g' = e * n := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul] at h
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, e⁻¹ * (g⁻¹ * g'), ?_, by group⟩
  rw [← S.kN hk, map_mul, map_inv, h, inv_mul_cancel]

/-- two neighbours of the point `D` -/
lemma p1 (hd : d ∣ orderOf (c * b)) {i j : ℤ} (h : ((φ ((c * b) ^ i * a) : Q) : Q ⧸ D.map φ) = (φ ((c * b) ^ j * a) : Q)) :
    (d : ℤ) ∣ j - i := by
  obtain ⟨e, he, n, hn, h⟩ := S.pt hk h
  refine S.pow_N hd (S.lap_rot he hn ?_)
  rw [← h, mul_inv_rev, S.ia, sub_eq_neg_add, zpow_add, zpow_neg]; simp only [mul_assoc]

lemma p2 (hd : d ∣ orderOf (c * b)) {i j : ℤ} (h : ((φ ((c * b) ^ i * a) : Q) : Q ⧸ D.map φ) = (φ ((c * b) ^ j * b * a) : Q)) :
    (d : ℤ) ∣ j - i - k := by
  obtain ⟨e, he, n, hn, h⟩ := S.pt hk h
  refine S.pow_N hd (S.lap_ref he hn ?_)
  rw [← h, mul_inv_rev, S.ia, sub_eq_neg_add, zpow_add, zpow_neg]; simp only [mul_assoc]

lemma p3 (hd : d ∣ orderOf (c * b)) {i j : ℤ}
    (h : ((φ ((c * b) ^ i * b * a) : Q) : Q ⧸ D.map φ) = (φ ((c * b) ^ j * b * a) : Q)) : (d : ℤ) ∣ j - i := by
  obtain ⟨e, he, n, hn, h⟩ := S.pt hk h
  rw [← neg_sub, dvd_neg, show i - j = -(j - i) by ring]
  have h1 : (d : ℤ) ∣ -(j - i) := by
    refine S.pow_N hd (S.lap_rot he hn ?_)
    rw [← h, ← S.bs, sub_eq_neg_add, zpow_add, zpow_neg]
    simp only [mul_inv_rev, S.ia, S.ib, mul_assoc]
  simpa using h1

lemma p0 {e : G} (he : e ∈ D) : ((φ 1 : Q) : Q ⧸ D.map φ) ≠ (φ (e * a) : Q) := by
  intro h
  obtain ⟨f, hf, n, hn, h⟩ := S.pt hk h
  refine S.a_out (D.mul_mem (D.inv_mem he) hf) hn ?_
  rw [inv_one, one_mul] at h
  rw [mul_assoc, ← h, inv_mul_cancel_left]

lemma pts (hφ : Function.Surjective φ) : Pts (φ a) (φ b) (φ c) (D.map φ) where
  toHex := Hex.map ⟨S.a2, S.b2, S.braid, S.bD⟩ φ
  c2 := by rw [← map_mul, S.c2, map_one]
  D_eq := by rw [S.D_eq, MonoidHom.map_closure, Set.image_pair]
  gen := by
    have h1 := congrArg (Subgroup.map φ) S.gen
    rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective φ hφ, Set.image_insert_eq, Set.image_pair] at h1
  a_notMem := by
    rintro ⟨e, he, h⟩
    refine S.a_out (e := e) (n := e⁻¹ * a) he ?_ (by group)
    rw [← S.kN hk, map_mul, map_inv, h, inv_mul_cancel]

lemma rD : r ∈ D := by rw [S.eq]; exact D.mul_mem (S.sD k) S.bD
lemma ara : a * r * a = r := by rw [S.ar, mul_assoc, S.a2, mul_one]

lemma turn_all : D.map φ ≤ FaceCycles.turn (φ a) (φ b) (D.map φ) := by
  have h1 : φ b ∈ FaceCycles.turn (φ a) (φ b) (D.map φ) := FaceCycles.turn_b
  have h2 : φ r ∈ FaceCycles.turn (φ a) (φ b) (D.map φ) := FaceCycles.turn_lap (Subgroup.mem_map_of_mem _ (S.rD hk)) (by
    rw [← map_mul, ← map_mul, S.ara hk]; exact Subgroup.mem_map_of_mem _ (S.rD hk))
  have h3 : φ (c * b) ∈ FaceCycles.turn (φ a) (φ b) (D.map φ) := by
    obtain ⟨u, v, h⟩ := S.cop
    have e1 : c * b = ((c * b) ^ k) ^ u * (Xx b c d) ^ v := by
      rw [S.Xpow, ← zpow_mul, ← zpow_add, show k * u + d * v = 1 by linarith, zpow_one]
    have e2 : (c * b) ^ k = r * b := by rw [S.eq, mul_assoc, S.b2, mul_one]
    rw [e1, map_mul, (S.kN hk).2 (S.XN v), mul_one, e2, map_zpow, map_mul]
    exact Subgroup.zpow_mem _ (mul_mem h2 h1) u
  have h4 : φ c ∈ FaceCycles.turn (φ a) (φ b) (D.map φ) := by
    have := mul_mem h3 h1
    rwa [← map_mul, mul_assoc, S.b2, mul_one] at this
  rw [S.D_eq, MonoidHom.map_closure, Set.image_pair, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · rwa [S.D_eq, MonoidHom.map_closure, Set.image_pair] at h1
  · rwa [S.D_eq, MonoidHom.map_closure, Set.image_pair] at h4

lemma fan : FaceCycles.Fan (φ a) (φ b) (D.map φ) (φ r) where
  mem := Subgroup.mem_map_of_mem _ (S.rD hk)
  mem' := by rw [← map_mul, ← map_mul, S.ara hk]; exact Subgroup.mem_map_of_mem _ (S.rD hk)
  third := by
    rintro _ ⟨u, hu, rfl⟩ ⟨e, he, h⟩
    have h1 : a * u * a = e * (e⁻¹ * (a * u * a)) := by group
    have h2 : e⁻¹ * (a * u * a) ∈ S.N := by
      rw [← S.kN hk, map_mul, map_inv, h, map_mul, map_mul, inv_mul_cancel]
    obtain ⟨i, rfl | rfl⟩ := S.mem_D hu
    · left
      rw [(S.kN hk).2 (S.lap_rot he h2 h1), one_mul]
    · right
      have h3 := (S.kN hk).2 (S.lap_ref he h2 h1)
      have h4 : φ ((c * b) ^ i * b) = φ r := by
        rw [S.eq, show (c * b) ^ i * b = (c * b) ^ (i - k) * ((c * b) ^ k * b) by
          rw [← mul_assoc, ← zpow_add]; congr 2; ring, map_mul, h3, one_mul]
      rw [h4]
  index := fun x hx _ _ h _ => absurd (S.turn_all hk hx) h

lemma nbr [Finite G] [Finite Q] (hd : d ∣ orderOf (c * b)) : d ≤ (nbrs (φ a) (D.map φ)).ncard := by
  let f : Fin d → Q ⧸ D.map φ := fun j => ((φ ((c * b) ^ (j.1 : ℤ) * a) : Q) : Q ⧸ D.map φ)
  have hf : Function.Injective f := fun i j h => by
    have h1 := S.p1 hk hd h
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; have := i.2; have := j.2; constructor <;> omega)
    exact Fin.ext (by omega)
  have h1 : Set.range f ⊆ nbrs (φ a) (D.map φ) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨φ ((c * b) ^ (j.1 : ℤ)), Subgroup.mem_map_of_mem _ (S.sD _), by rw [← map_mul]⟩
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rwa [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2

/-- Forests for small sets without isolated points. -/
lemma small [Finite G] [Finite Q] (hφ : Function.Surjective φ) (hd : d ∣ orderOf (c * b)) (h8 : 8 ≤ d)
    {Z : Finset (Q ⧸ D.map φ)} (hZ : Z.Nonempty) (hv : Even (Nat.card (Q ⧸ D.map φ) + Z.card))
    (h1 : ∀ p ∈ Z, ∃ q ∈ Z, Arc (φ a) (D.map φ) p q) (h2 : Z.card * Z.card < 2 * d) :
    ∃ T : Finset Q, JoinsAll (φ a) (φ b) (Z : Set (Q ⧸ D.map φ)) T ∧ 2 * T.card + Z.card = Nat.card (Q ⧸ D.map φ) := by
  have := Fintype.ofFinite Q
  have hn := S.nbr hk hd
  refine FaceCycles.forest_of_fan (S.pts hk hφ) (S.fan hk) (by omega) hZ hv (fun g hg => ?_) ?_
  · obtain ⟨q, hq, g', h3, h4⟩ := h1 _ hg
    refine ⟨g⁻¹ * g', S.turn_all hk (QuotientGroup.eq.1 h3.symm), ?_⟩
    rw [mul_inv_cancel_left, h4]; exact hq
  · refine lt_of_le_of_lt (Finset.sum_le_card_nsmul Z _ Z.card fun z _ => Finset.card_filter_le _ _) ?_
    rw [smul_eq_mul]; omega

/-- There are `|X|` points above each point. -/
lemma deg_eq [Finite G] (hφ : Function.Surjective φ) : deg φ D = orderOf (Xx b c d) := by
  rw [← card_above hφ ((φ 1 : Q) : Q ⧸ D.map φ)]
  have e : down φ D ⁻¹' {((φ 1 : Q) : Q ⧸ D.map φ)} =
      (fun j : ℕ => ((Zz a b c d ^ (j : ℤ) : G) : G ⧸ D)) '' (Finset.range (orderOf (Xx b c d)) : Set ℕ) := by
    ext q
    constructor
    · intro hq
      obtain ⟨z, rfl, hz⟩ := lift_mem (show down φ D q = (φ 1 : Q) from hq)
      rw [map_one] at hz
      obtain ⟨i, j, rfl⟩ := (S.kN hk).1 hz
      have t0 : (0 : ℤ) < orderOf (Xx b c d) := by exact_mod_cast orderOf_pos _
      refine ⟨(j % orderOf (Xx b c d)).toNat, ?_, ?_⟩
      · rw [Finset.coe_range, Set.mem_Iio]
        have := Int.emod_lt_of_pos j t0; have := Int.emod_nonneg j t0.ne'
        omega
      · change ((Zz a b c d ^ (((j % orderOf (Xx b c d)).toNat : ℕ) : ℤ) : G) : G ⧸ D) = _
        rw [Int.toNat_of_nonneg (Int.emod_nonneg j t0.ne'), (S.cXZ i j).eq, QuotientGroup.mk_mul_of_mem _ (S.XD i),
          S.Zpow, S.Zpow, zpow_mod_orderOf]
    · rintro ⟨j, -, rfl⟩
      change ((φ _ : Q) : Q ⧸ D.map φ) = _
      rw [(S.kN hk).2 (S.ZN j), map_one]
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro i hi j hj h
  have hi' : i < orderOf (Xx b c d) := by simpa using hi
  have hj' : j < orderOf (Xx b c d) := by simpa using hj
  have h1 := QuotientGroup.eq.1 h
  rw [← zpow_neg, ← zpow_add] at h1
  have h2 := Int.eq_zero_of_abs_lt_dvd (orderOf_dvd_iff_zpow_eq_one.2 (S.Z_free h1).1) (by rw [abs_lt]; constructor <;> omega)
  omega
end Set'
end ReflLiftAb
