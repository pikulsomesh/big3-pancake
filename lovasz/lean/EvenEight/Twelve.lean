import EvenEight.Two
import Mathlib.GroupTheory.PGroup

/-! If there are exactly 12 points and each has 8 neighbours, the points are in three classes of four, and
two points are neighbours if they are in different classes. So small sets have large cuts here too. -/

namespace EvenEight

universe u

open Finset HardCase PathTheorem TheoremD
open HardCase.Pts (smul_mk cr)
open Explode (flag2 BNorm)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

lemma adj_one (H : Pts a b c D) {q : G ⧸ D} : Adj a b D ((1 : G) : G ⧸ D) q ↔ q ∈ nbrs a D := by
  constructor
  · rintro ⟨h1, g, h2, h3⟩
    obtain ⟨e, h4, rfl, -⟩ := flag2 H h2 h3 h1
    exact ⟨e, by simpa using QuotientGroup.eq.1 h4.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 : ((1 : G) : G ⧸ D) = (x : G) := QuotientGroup.eq.2 (by simpa using hx)
    rw [h1]
    exact ⟨H.ne1 x, x, by simp [tri], by simp [tri]⟩

section
variable [Fintype G] (H : Pts a b c D)
include H

/-- the neighbours of a point -/
noncomputable def Nb (a b : G) (D : Subgroup G) (p : G ⧸ D) : Finset (G ⧸ D) :=
  univ.filter fun q => Adj a b D p q

omit H in
lemma mem_Nb {p q : G ⧸ D} : q ∈ Nb a b D p ↔ Adj a b D p q := by simp [Nb]

omit H in
lemma Nb_smul (x : G) (p : G ⧸ D) : Nb a b D (x • p) = (Nb a b D p).image fun q => x • q := by
  ext q
  rw [mem_Nb, mem_image]
  constructor
  · intro h
    exact ⟨x⁻¹ • q, mem_Nb.2 (by simpa using adj_smul x⁻¹ h), by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact adj_smul x (mem_Nb.1 hr)

lemma card_Nb (hd : (nbrs a D).ncard = 8) (p : G ⧸ D) : (Nb a b D p).card = 8 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have h1 : ((g : G) : G ⧸ D) = g • ((1 : G) : G ⧸ D) := by rw [smul_mk, mul_one]
  change (Nb a b D ((g : G) : G ⧸ D)).card = 8
  rw [h1, Nb_smul, card_image_of_injective _ (MulAction.injective g), ← hd,
    ← Set.ncard_coe_finset]
  congr 1; ext q
  rw [mem_coe, mem_Nb, adj_one H]

/-- **Twins.** Points that are not neighbours have the same neighbours. -/
lemma twins (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hv : Nat.card (G ⧸ D) = 12) (hd : (nbrs a D).ncard = 8) {p q : G ⧸ D} (hpq : ¬ Adj a b D p q) :
    Nb a b D p = Nb a b D q := by
  have hcN := card_Nb H hd
  have hvF : Fintype.card (G ⧸ D) = 12 := by rw [← Nat.card_eq_fintype_card]; exact hv
  let o : G ⧸ D := ((1 : G) : G ⧸ D)
  have ho : ∀ x ∈ D, x • o = o := fun x hx => by
    change ((x * 1 : G) : G ⧸ D) = _
    rw [mul_one]
    exact (QuotientGroup.eq.2 (by simpa using hx)).symm
  have self : ∀ p, p ∉ Nb a b D p := fun p h => (mem_Nb.1 h).1 rfl
  have symm : ∀ {p q}, q ∈ Nb a b D p → p ∈ Nb a b D q := fun h => mem_Nb.2 (mem_Nb.1 h).symm
  have orb : ∀ {q r}, q ∈ Nb a b D o → r ∈ Nb a b D o → ∃ x ∈ D, x • q = r := by
    intro q r hq hr
    obtain ⟨x, hx, rfl⟩ := (adj_one H).1 (mem_Nb.1 hq)
    obtain ⟨y, hy, rfl⟩ := (adj_one H).1 (mem_Nb.1 hr)
    exact ⟨y * x⁻¹, D.mul_mem hy (D.inv_mem hx), by rw [smul_mk]; congr 1; group⟩
  -- a fixed point among the three others
  obtain ⟨x, hxo, hxn, hfix⟩ : ∃ x : G ⧸ D, x ≠ o ∧ x ∉ Nb a b D o ∧ ∀ y ∈ D, y • x = x := by
    obtain ⟨K, hnorm, hin, hKe⟩ := kernel_facts H I xa xb xc hrot
    have hKD : K ≤ D := fun x hx => ((hin x).1 hx).1
    have hcard : 8 * Nat.card K = Nat.card D := by
      rw [hKe, ← hd]; exact Explode.card_nbrs (D := D) I.a2
    let O : SubMulAction D (G ⧸ D) :=
      ⟨{x | x ≠ o ∧ x ∉ Nb a b D o}, fun y x hx => by
        refine ⟨fun h => hx.1 ?_, fun h => hx.2 ?_⟩
        · have h' : (y : G) • x = (y : G) • o := h.trans (ho y y.2).symm
          exact MulAction.injective (y : G) h'
        · have h' : (y : G) • x ∈ Nb a b D ((y : G) • o) := by rw [ho y y.2]; exact h
          rw [Nb_smul, mem_image] at h'
          obtain ⟨z, hz, e⟩ := h'
          exact MulAction.injective (y : G) e ▸ hz⟩
    have hO : Nat.card O = 3 := by
      have h1 : ((univ : Finset (G ⧸ D)) \ insert o (Nb a b D o)).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem (self o), hcN, card_univ, hvF]
      rw [← h1, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      rw [mem_sdiff, mem_insert, not_or]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    let φ := MulAction.toPermHom D O
    have hker : K.subgroupOf D ≤ φ.ker := by
      intro y hy
      rw [MonoidHom.mem_ker]
      ext ⟨z, hz⟩
      change ((y : G) • z) = z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      change (((y : G) * g : G) : G ⧸ D) = (g : G ⧸ D)
      refine (QuotientGroup.eq.2 ?_).symm
      have h1 : (y : G) ∈ K := hy
      have := hnorm.conj_mem _ h1 g⁻¹
      rw [inv_inv] at this
      rw [← mul_assoc]; exact hKD this
    have hp : IsPGroup 2 φ.range := by
      refine IsPGroup.of_card_dvd_pow (n := 3) ?_
      rw [← Subgroup.index_ker]
      refine (Subgroup.index_dvd_of_le hker).trans ?_
      have h1 := (K.subgroupOf D).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKD).toEquiv, ← hcard, mul_comm 8] at h1
      rw [Nat.eq_of_mul_eq_mul_left Nat.card_pos h1]
      norm_num
    have : _root_.Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨⟨x, hx1, hx2⟩, hx⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card O (by rw [hO]; norm_num)
    refine ⟨x, hx1, hx2, fun y hy => ?_⟩
    have := hx ⟨φ ⟨y, hy⟩, ⟨_, rfl⟩⟩
    exact congrArg Subtype.val this
  -- it has the same neighbours as `o`
  have hNx : Nb a b D x = Nb a b D o := by
    have h1 : ∃ q ∈ Nb a b D x, q ∈ Nb a b D o := by
      by_contra hcon
      push Not at hcon
      have h2 : Nb a b D x ⊆ univ \ insert x (insert o (Nb a b D o)) := by
        intro q hq
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
        refine ⟨fun h => self x (h ▸ hq), fun h => hxn (symm (h ▸ hq)), hcon q hq⟩
      have h3 := card_le_card h2
      rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem (by
        rw [mem_insert, not_or]; exact ⟨hxo, hxn⟩), card_insert_of_notMem (self o), hcN, hcN, card_univ,
        hvF] at h3
      omega
    obtain ⟨q, hq1, hq2⟩ := h1
    refine (eq_of_subset_of_card_le (fun r hr => ?_) (by rw [hcN, hcN])).symm
    obtain ⟨y, hy, rfl⟩ := orb hq2 hr
    have h2 : y • q ∈ Nb a b D (y • x) := by rw [Nb_smul]; exact mem_image_of_mem _ hq1
    rwa [hfix y hy] at h2
  -- every point has a twin
  have twin : ∀ p : G ⧸ D, ∃ t, t ≠ p ∧ Nb a b D t = Nb a b D p := by
    intro p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have h1 : ((g : G) : G ⧸ D) = g • o := by change _ = ((g * 1 : G) : G ⧸ D); rw [mul_one]
    refine ⟨g • x, fun h => hxo (MulAction.injective g (h.trans h1)), ?_⟩
    rw [h1, Nb_smul, Nb_smul, hNx]
  -- all points that are no neighbours of `o`
  have key : ∀ y, y ∉ Nb a b D o → Nb a b D y = Nb a b D o := by
    intro y hy
    by_cases hyo : y = o
    · rw [hyo]
    by_cases hyx : y = x
    · rw [hyx, hNx]
    refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hcN, hcN])
    by_contra hzo
    have hzo' : z ≠ o := fun h => hy (symm (h ▸ hz))
    have hzx : z ≠ x := fun h => hy (by rw [← hNx]; exact symm (h ▸ hz))
    have hzy : z ≠ y := fun h => self y (h ▸ hz)
    obtain ⟨t, ht, hN⟩ := twin y
    have t1 : t ≠ o := by rintro rfl; exact hzo (hN ▸ hz)
    have t2 : t ≠ x := by rintro rfl; exact hzo (by rw [← hNx, hN]; exact hz)
    have t3 : t ≠ z := by rintro rfl; exact self t (hN ▸ hz)
    have t4 : t ∈ Nb a b D o := by
      by_contra h
      have h1 : ({t, z, y, x, o} : Finset (G ⧸ D)) ⊆ univ \ Nb a b D o := by
        intro r hr
        simp only [mem_insert, mem_singleton] at hr
        rw [mem_sdiff]
        rcases hr with rfl | rfl | rfl | rfl | rfl
        exacts [⟨mem_univ _, h⟩, ⟨mem_univ _, hzo⟩, ⟨mem_univ _, hy⟩, ⟨mem_univ _, hxn⟩,
          ⟨mem_univ _, self _⟩]
      have h2 := card_le_card h1
      rw [card_sdiff_of_subset (subset_univ _), hcN, card_univ, hvF, card_insert_of_notMem (by simp [*]),
        card_insert_of_notMem (by simp [*]), card_insert_of_notMem (by simp [*]),
        card_insert_of_notMem (by simp [*]), card_singleton] at h2
      omega
    exact hy (symm (hN ▸ symm t4))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have h1 : ((g : G) : G ⧸ D) = g • o := by change _ = ((g * 1 : G) : G ⧸ D); rw [mul_one]
  have h2 : g⁻¹ • q ∉ Nb a b D o := fun h => hpq (by
    have := adj_smul g (mem_Nb.1 h)
    rw [smul_inv_smul, ← h1] at this; exact this)
  have h3 := key _ h2
  change Nb a b D ((g : G) : G ⧸ D) = _
  rw [h1, Nb_smul, ← h3, ← Nb_smul, smul_inv_smul]

/-- Few edges in a small set. -/
lemma ed_twelve (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hv : Nat.card (G ⧸ D) = 12) (hd : (nbrs a D).ncard = 8) (A : Finset (G ⧸ D)) :
    3 * ed (Adj a b D) A + A.card * A.card ≤ 3 * (A.card * A.card) := by
  have hcN := card_Nb H hd
  have hvF : Fintype.card (G ⧸ D) = 12 := by rw [← Nat.card_eq_fintype_card]; exact hv
  have iff : ∀ p q, ¬ Adj a b D p q ↔ Nb a b D q = Nb a b D p := fun p q =>
    ⟨fun h => (twins H I xa xb xc hrot hv hd h).symm, fun h h' => by
      have h1 := mem_Nb.2 h'
      rw [← h] at h1
      exact (mem_Nb.1 h1).1 rfl⟩
  -- three classes
  have h3 : (univ.image (Nb a b D)).card = 3 := by
    have h1 := card_eq_sum_card_image (Nb a b D) univ
    have h2 : ∀ N ∈ univ.image (Nb a b D), (univ.filter fun q => Nb a b D q = N).card = 4 := by
      intro N hN
      obtain ⟨p, -, rfl⟩ := mem_image.1 hN
      have h4 := card_filter_add_card_filter_not (s := (univ : Finset (G ⧸ D))) (fun q => Adj a b D p q)
      have h5 := hcN p
      rw [Nb] at h5
      rw [h5, card_univ, hvF] at h4
      have h6 : (univ.filter fun q => Nb a b D q = Nb a b D p) = univ.filter fun q => ¬ Adj a b D p q :=
        filter_congr fun q _ => (iff p q).symm
      rw [h6]; omega
    rw [sum_congr rfl h2, sum_const, card_univ, hvF, smul_eq_mul] at h1
    omega
  have h4 : ∀ p, dg (Adj a b D) A p + (A.filter fun q => Nb a b D q = Nb a b D p).card = A.card := by
    intro p
    rw [dg, ← filter_congr fun q _ => iff p q]
    exact card_filter_add_card_filter_not _
  have h5 : ed (Adj a b D) A + ∑ p ∈ A, (A.filter fun q => Nb a b D q = Nb a b D p).card =
      A.card * A.card := by
    rw [ed, ← sum_add_distrib, sum_congr rfl fun p _ => h4 p, sum_const, smul_eq_mul]
  have hA : ∀ p ∈ A, Nb a b D p ∈ univ.image (Nb a b D) := fun p _ => mem_image_of_mem _ (mem_univ p)
  have h6 : ∑ p ∈ A, (A.filter fun q => Nb a b D q = Nb a b D p).card =
      ∑ N ∈ univ.image (Nb a b D), (A.filter fun q => Nb a b D q = N).card ^ 2 := by
    rw [← sum_fiberwise_of_maps_to hA]
    refine sum_congr rfl fun N _ => ?_
    rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, smul_eq_mul, sq]
  have h7 := card_eq_sum_card_fiberwise hA
  have h8 := sum_mul_sq_le_sq_mul_sq (univ.image (Nb a b D)) (fun _ => 1)
    (fun N => (A.filter fun q => Nb a b D q = N).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at h8
  rw [← h7, h3, ← h6, sq] at h8
  omega

local notation "un" => FaceSmall.unit a D

/-- **Cuts of points**, if there are 12. -/
lemma cr_twelve (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hrot : ∀ x ∈ D, a * x * a ∈ D → x ∈ Subgroup.zpowers (b * c))
    (hv : Nat.card (G ⧸ D) = 12) (hd : (nbrs a D).ncard = 2 * 4) (A : Finset (G ⧸ D)) :
    (A.card = 4 → un * 11 ≤ cr a b D A) ∧
    (5 ≤ A.card → 5 ≤ Aᶜ.card → un * 12 ≤ cr a b D A) := by
  have hdeg := Explode.deg_un H hd
  have hvF : Fintype.card (G ⧸ D) = 12 := by rw [← Nat.card_eq_fintype_card]; exact hv
  have h1 := key_cr H hd A
  have h2 := ed_twelve H I xa xb xc hrot hv hd A
  have h3 := card_add_card_compl A
  rw [hvF] at h3
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · rw [h] at h1 h2
    have := Nat.mul_le_mul_left un (show ed (Adj a b D) A ≤ 10 by omega)
    omega
  · rcases (by omega : A.card = 5 ∨ A.card = 6 ∨ A.card = 7) with h4 | h4 | h4 <;> rw [h4] at h1 h2
    · have := Nat.mul_le_mul_left un (show ed (Adj a b D) A ≤ 16 by omega)
      omega
    · have := Nat.mul_le_mul_left un (show ed (Adj a b D) A ≤ 24 by omega)
      omega
    · have := Nat.mul_le_mul_left un (show ed (Adj a b D) A ≤ 32 by omega)
      omega

end

end EvenEight
