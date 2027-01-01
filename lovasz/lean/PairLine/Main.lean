import PairLine.Build
import TwoPower.Main

/-! The theorems. -/

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c : G}

lemma dihedral_form {b c x : G} (bb : b * b = 1) (cc : c * c = 1)
    (hx : x ∈ Subgroup.closure ({b, c} : Set G)) :
    ∃ i : ℤ, x = (b * c) ^ i ∨ x = (b * c) ^ i * b := by
  have bi := inv_eq_of_mul_eq_one_left bb
  have ci := inv_eq_of_mul_eq_one_left cc
  have hconj : ∀ i : ℤ, b * (b * c) ^ i = (b * c) ^ (-i) * b := by
    intro i
    have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
      rw [mul_inv_rev, bi, ci, ← mul_assoc, bb, one_mul]
    have : b * (b * c) ^ i * b⁻¹ = (b * c) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← this, inv_mul_cancel_right]
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr (by simp)⟩
    · refine ⟨-1, Or.inr ?_⟩
      rw [← hconj, zpow_one, ← mul_assoc, bb, one_mul]
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, rfl | rfl⟩ := hx <;> obtain ⟨j, rfl | rfl⟩ := hy
    · exact ⟨i + j, Or.inl (zpow_add _ _ _).symm⟩
    · exact ⟨i + j, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨i + -j, Or.inr (by rw [mul_assoc, hconj, ← mul_assoc, ← zpow_add])⟩
    · exact ⟨i + -j, Or.inl (by
        rw [mul_assoc, ← mul_assoc b, hconj, mul_assoc, bb, mul_one, ← zpow_add])⟩
  | inv x _ hx =>
    obtain ⟨i, rfl | rfl⟩ := hx
    · exact ⟨-i, Or.inl (by rw [zpow_neg])⟩
    · exact ⟨i, Or.inr (by rw [mul_inv_rev, bi, ← zpow_neg, hconj, neg_neg])⟩

/-- The group `⟨b, c, (a * b) ^ 2⟩`. Its cosets are the blocks. -/
def Blk (a b c : G) : Subgroup G := Subgroup.closure {b, c, (a * b) ^ 2}

/-- The hypotheses of the theorems give the set-up of `Core.lean`. -/
theorem base (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (hD : a * b * a ∉ Subgroup.closure ({b, c} : Set G)) :
    Base a b c ((a * b) ^ 2) (Blk a b c) := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 := fun x hx => by
    rw [← pow_two, ← hx, pow_orderOf_eq_one]
  have aa := sq a ha
  have bb := sq b hb
  have cc := sq c hc
  set D := Subgroup.closure ({b, c} : Set G) with hDdef
  set z := (a * b) ^ 2 with hz
  have bD : b ∈ D := Subgroup.subset_closure (by simp)
  have cD : c ∈ D := Subgroup.subset_closure (by simp)
  have rD : b * c ∈ D := D.mul_mem bD cD
  have zz : z * z = 1 := by
    rw [hz, ← pow_add, show 2 + 2 = 4 from rfl, ← hab, pow_orderOf_eq_one]
  have hz' : z = a * b * a * b := by rw [hz, pow_two]; simp only [← mul_assoc]
  have ra : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, aa, mul_one]
  have rb : ∀ x : G, x * b * b = x := fun x => by rw [mul_assoc, bb, mul_one]
  have rz : ∀ x : G, x * z * z = x := fun x => by rw [mul_assoc, zz, mul_one]
  have zi : z⁻¹ = z := inv_eq_of_mul_eq_one_left zz
  have zb : z * b = a * b * a := by rw [hz', rb]
  have zbz : z * b * z = b := by
    have h2 : (z * b) * (z * b) = 1 := by
      rw [zb]; simp only [← mul_assoc]; rw [ra, rb, aa]
    have : z * b * z = (z * b) * (z * b) * b := by simp only [← mul_assoc]; rw [rb]
    rw [this, h2, one_mul]
  have zrz : z * (b * c) * z ∈ D := by
    have : z * (b * c) * z = (z * b * z) * (z * c * z) := by
      simp only [← mul_assoc]; rw [rz]
    rw [this, zbz]; exact D.mul_mem bD hn
  have r2 : (b * c) ^ (2 : ℕ) ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  have conj : ∀ x : G, ∀ i : ℤ, z * x ^ i * z = (z * x * z) ^ i := fun x i => by
    have := (conj_zpow (i := i) (a := z) (b := x)).symm
    rwa [zi] at this
  obtain ⟨k, hk⟩ : ∃ k : ℤ, z * (b * c) * z = (b * c) ^ k := by
    obtain ⟨k, hk | hk⟩ := dihedral_form bb cc zrz
    · exact ⟨k, hk⟩
    · exfalso
      apply r2
      have bcb : b * (b * c) ^ k * b = (b * c) ^ (-k) := by
        have bi := inv_eq_of_mul_eq_one_left bb
        have ci := inv_eq_of_mul_eq_one_left cc
        have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
          rw [mul_inv_rev, bi, ci, ← mul_assoc, bb, one_mul]
        have : b * (b * c) ^ k * b⁻¹ = (b * c) ^ (-k) := by
          rw [← conj_zpow, h1, inv_zpow, zpow_neg]
        rwa [bi] at this
      have h1 : (z * (b * c) * z) ^ (2 : ℕ) = 1 := by
        rw [hk, pow_two]
        have : (b * c) ^ k * b * ((b * c) ^ k * b) = (b * c) ^ k * (b * (b * c) ^ k * b) := by
          simp only [mul_assoc]
        rw [this, bcb, ← zpow_add, add_neg_cancel, zpow_zero]
      have h2 := conj (b * c) 2
      rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, h1] at h2
      have := congrArg (fun y => z * y * z) h2
      simp only [← mul_assoc] at this
      rw [rz, mul_one, zz, one_mul] at this
      simpa [mul_assoc] using this
  have pre : Pre a b c z := ⟨aa, bb, cc, zz, hz', fun i => ⟨k * i, by rw [conj, hk, zpow_mul]⟩⟩
  have zD : z ∉ D := fun h => hD (by rw [← zb]; exact D.mul_mem h bD)
  have bi := inv_eq_of_mul_eq_one_left bb
  have ci := inv_eq_of_mul_eq_one_left cc
  have comm : ∀ t, V4 b z t → ∀ i : ℤ, ∃ j : ℤ, t * (b * c) ^ i = (b * c) ^ j * t := by
    have cb : ∀ i : ℤ, b * (b * c) ^ i = (b * c) ^ (-i) * b := by
      intro i
      have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
        rw [mul_inv_rev, bi, ci, ← mul_assoc, bb, one_mul]
      have : b * (b * c) ^ i * b⁻¹ = (b * c) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
      rw [← this, inv_mul_cancel_right]
    have cz : ∀ i : ℤ, ∃ j : ℤ, z * (b * c) ^ i = (b * c) ^ j * z := fun i => by
      obtain ⟨j, hj⟩ := pre.pow i
      exact ⟨j, by rw [← hj, rz]⟩
    rintro t (rfl | rfl | rfl | rfl) i
    · exact ⟨i, by simp⟩
    · exact ⟨_, cb i⟩
    · exact cz i
    · obtain ⟨j, hj⟩ := cz (-i)
      exact ⟨j, by rw [mul_assoc, cb, ← mul_assoc, hj, mul_assoc]⟩
  have form : ∀ x ∈ Blk a b c, ∃ i : ℤ, ∃ t, V4 b z t ∧ x = (b * c) ^ i * t := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, y, by simp [V4], by simp⟩
      · exact ⟨-1, b, by simp [V4], by
          rw [zpow_neg_one, mul_inv_rev, bi, ci, mul_assoc, bb, mul_one]⟩
      · exact ⟨0, z, by simp [V4], by simp [hz]⟩
    | one => exact ⟨0, 1, by simp [V4], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨i, t, ht, rfl⟩ := hx
      obtain ⟨j, s, hs, rfl⟩ := hy
      obtain ⟨l, hl⟩ := comm t ht j
      exact ⟨i + l, t * s, pre.v4_mul ht hs, by
        rw [mul_assoc, ← mul_assoc t, hl, zpow_add]; simp only [mul_assoc]⟩
    | inv x _ hx =>
      obtain ⟨i, t, ht, rfl⟩ := hx
      obtain ⟨l, hl⟩ := comm t⁻¹ (pre.v4_inv ht) (-i)
      exact ⟨l, t⁻¹, pre.v4_inv ht, by rw [mul_inv_rev, ← zpow_neg, hl]⟩
  have bE : b ∈ Blk a b c := Subgroup.subset_closure (by simp)
  have cE : c ∈ Blk a b c := Subgroup.subset_closure (by simp)
  refine ⟨pre, bE, Subgroup.subset_closure (Or.inr (Or.inr rfl)), (Blk a b c).mul_mem bE cE,
    ?_, form, ?_⟩
  · rintro i (h | h | h | h)
    · exact h
    · exfalso
      have h1 : Commute (b * c) b := by
        have := (Commute.refl (b * c)).zpow_right i
        rwa [h] at this
      apply r2
      have h2 : b * (b * c) * b = (b * c) ^ (-1 : ℤ) := by
        rw [zpow_neg_one, mul_inv_rev, bi, ci, ← mul_assoc, bb, one_mul]
      rw [← h1.eq, rb] at h2
      rw [pow_two]; nth_rewrite 1 [h2]; simp
    · exact absurd (h ▸ D.zpow_mem rD i) zD
    · refine absurd ?_ hD
      rw [← zb, ← h]; exact D.zpow_mem rD i
  · intro h
    obtain ⟨i, t, ht, e⟩ := form a h
    have hr := D.zpow_mem rD i
    have aD : a ∉ D := fun h => hD (D.mul_mem (D.mul_mem h bD) h)
    rcases ht with h | h | h | h
    · exact aD (by rw [e, h, mul_one]; exact hr)
    · exact aD (by rw [e, h]; exact D.mul_mem hr bD)
    · -- `a * z = b * a * b`
      have h1 : a * z = b * a * b := by rw [hz']; simp only [← mul_assoc]; rw [aa, one_mul]
      have h2 : b * a * b ∈ D := by rw [← h1, e, h, rz]; exact hr
      exact aD (by
        have := D.mul_mem (D.mul_mem bD h2) bD
        simp only [← mul_assoc] at this
        rwa [bb, one_mul, rb] at this)
    · have h1 : a * z * b = b * a := by
        rw [hz']; simp only [← mul_assoc]; rw [aa, one_mul, rb]
      have h3 : z * b * z * b = 1 := by rw [zbz, bb]
      have h2 : b * a ∈ D := by
        have : b * a = (b * c) ^ i * (z * b * z * b) := by
          rw [← h1, e, h]; simp only [mul_assoc]
        rw [this, h3, mul_one]
        exact hr
      exact aD (by
        have := D.mul_mem bD h2
        rwa [← mul_assoc, bb, one_mul] at this)

/-- **Theorem 1.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4` and
`|bc| ≥ 3`, and let `z = (ab)²` map `⟨b, c⟩` to itself. If `⟨b, c, z⟩` has even index, the Cayley
graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_even [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (hev : Even (Subgroup.closure ({b, c, (a * b) ^ 2} : Set G)).index) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hbc' : b ≠ c := fun h => by
    rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hab' : a ≠ b := fun h => hD (by rw [h]; exact mul_mem (mul_mem bD bD) bD)
  have hac' : a ≠ c := fun h => hD (by rw [h]; exact mul_mem (mul_mem cD bD) cD)
  have : Fintype (G ⧸ Blk a b c) := Fintype.ofFinite _
  obtain ⟨M, hM⟩ := exists_perfect (blocks_conn H hg) (blocks_trans H) (by
    rw [← Nat.card_eq_fintype_card]; exact hev)
  refine ham_of_matching H ∅ (by simp) (by simp) M (by simp [Near])
    (fun v _ _ => ⟨by simp, hM v⟩) ((1 : G) : G ⧸ Blk a b c) (by simp) ?_ (ne1 a ha) (ne1 b hb)
    (ne1 c hc) hab' hac' hbc'
  rintro U h1 - ⟨v, -, h2⟩
  by_contra h
  push Not at h
  have key : ∀ u w, (blocks a (Blk a b c) H.aa H.aE).Reachable u w → u ∈ U → w ∈ U := by
    rintro u w ⟨p⟩ hu
    induction p with
    | nil => exact hu
    | cons e _ ih => exact ih (by_contra fun h' => h _ hu _ (by simp) h' e.symm)
  exact h2 (key _ v ((blocks_conn H hg).preconnected _ _) h1)

/-- **Theorem 4.** The same when the index is odd, if `⟨b, c, z⟩` and its conjugate under `a` meet
only in `{1, b, z, zb}`, and the graph of the blocks has a perfect matching after the block `1` and
its neighbours are removed. The index may have any parity in the statement; `M` is the matching. -/
theorem hamilton_exploded [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (E : Subgroup G) (hE : E = Subgroup.closure {b, c, (a * b) ^ 2})
    (hK : ∀ x ∈ E, a * x * a ∈ E → x = 1 ∨ x = b ∨ x = (a * b) ^ 2 ∨ x = (a * b) ^ 2 * b)
    (M : G ⧸ E → G ⧸ E)
    (hM : ∀ v : G ⧸ E, v ≠ ((1 : G) : G ⧸ E) →
      (¬ ∃ x : G, (x : G ⧸ E) = v ∧ ((x * a : G) : G ⧸ E) = ((1 : G) : G ⧸ E)) →
      M v ≠ ((1 : G) : G ⧸ E) ∧
        (¬ ∃ x : G, (x : G ⧸ E) = M v ∧ ((x * a : G) : G ⧸ E) = ((1 : G) : G ⧸ E)) ∧
        M (M v) = v ∧ ∃ x : G, (x : G ⧸ E) = v ∧ ((x * a : G) : G ⧸ E) = M v) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain rfl : E = Blk a b c := hE
  have hbc' : b ≠ c := fun h => by
    rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hab' : a ≠ b := fun h => hD (by rw [h]; exact mul_mem (mul_mem bD bD) bD)
  have hac' : a ≠ c := fun h => hD (by rw [h]; exact mul_mem (mul_mem cD bD) cD)
  have : Fintype (G ⧸ Blk a b c) := Fintype.ofFinite _
  set o : G ⧸ Blk a b c := ((1 : G) : G ⧸ Blk a b c) with ho
  have near : ∀ v : G ⧸ Blk a b c, Near a (Blk a b c) {o} v ↔
      ∃ x : G, (x : G ⧸ Blk a b c) = v ∧ ((x * a : G) : G ⧸ Blk a b c) = o := fun v => by
    simp [Near]
  refine ham_of_matching H {o} ?_ ?_ (fun v => if Near a (Blk a b c) {o} v then v else M v)
    (fun v _ h => by simp [h]) ?_ ((a : G) : G ⧸ Blk a b c) ?_ ?_ (ne1 a ha) (ne1 b hb)
    (ne1 c hc) hab' hac' hbc'
  · intro x hx h
    rw [Finset.mem_singleton] at hx h
    exact H.ne_a x (h.trans hx.symm)
  · intro x y hxy hx hy
    rw [Finset.mem_singleton] at hx hy
    refine ⟨x⁻¹ * y, hK _ (QuotientGroup.eq.1 hxy) ?_, by simp⟩
    have := QuotientGroup.eq.1 (hx.trans hy.symm)
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.aa] at this
    simpa only [mul_assoc] using this
  · intro v hv hnv
    rw [Finset.mem_singleton] at hv
    obtain ⟨m1, m0, m2, m3⟩ := hM v hv ((near v).not.1 hnv)
    have hnm : ¬ Near a (Blk a b c) {o} (M v) := (near _).not.2 m0
    simp only [hnv, hnm, ite_false]
    exact ⟨by rw [Finset.mem_singleton]; exact m1, m2, m3⟩
  · rw [Finset.mem_singleton]
    have := H.ne_a 1
    rwa [one_mul] at this
  · intro U hU hUZ hv
    have : Nontrivial (G ⧸ Blk a b c) := ⟨⟨(a : G), o, by
      have := H.ne_a 1; rwa [one_mul] at this⟩⟩
    obtain ⟨u, hu, v, h1, h2, h3⟩ := cut_minus (blocks_conn H hg) (blocks_trans H) o U ⟨_, hU⟩
      (fun h => hUZ o h (by simp)) (by simpa using hv)
    exact ⟨u, hu, v, by simpa using h1, h2, h3⟩

/-- The index of `⟨b, c, z⟩` is even unless a conjugate of `z = (ab)²` is a power of `bc`: `ab` acts
on the blocks, and if their number is odd it fixes one. -/
theorem even_index [Finite G] {z : G} {E : Subgroup G} (H : Base a b c z E)
    (hab : orderOf (a * b) = 4) (h : ¬ Even E.index) :
    ∃ y ∈ E, orderOf y = 4 ∧ ∃ g : G, g⁻¹ * z * g = y ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Subgroup.zpowers (a * b)) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hab]; norm_num)
  obtain ⟨v, hv⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (G ⧸ E)
    (fun h' => h (even_iff_two_dvd.2 h'))
  induction v using QuotientGroup.induction_on with | _ g =>
  have h1 := hv ⟨a * b, Subgroup.mem_zpowers _⟩
  have h2 : ((g : G) : G ⧸ E) = ((a * b * g : G) : G ⧸ E) := h1.symm
  refine ⟨g⁻¹ * (a * b) * g, by rw [mul_assoc]; exact QuotientGroup.eq.1 h2, ?_, g, ?_⟩
  · have := MulEquiv.orderOf_eq (MulAut.conj g⁻¹) (a * b)
    rwa [MulAut.conj_apply, inv_inv, hab] at this
  · rw [H.hz, pow_two]; group

/-- Squares of elements of a block group are powers of `bc`. -/
lemma sq_mem {z : G} {E : Subgroup G} (H : Base a b c z E) {k : ℤ}
    (hk : z * (b * c) * z = (b * c) ^ k) {y : G} (hy : y ∈ E) :
    ∃ i : ℤ, y ^ 2 = (b * c) ^ (2 * i) ∨ y ^ 2 = 1 ∨ y ^ 2 = (b * c) ^ (i * (1 + k)) ∨
      y ^ 2 = (b * c) ^ (i * (1 - k)) := by
  have bi := inv_eq_of_mul_eq_one_left H.bb
  have ci := inv_eq_of_mul_eq_one_left H.cc
  have zi := inv_eq_of_mul_eq_one_left H.zz
  have cb : ∀ i : ℤ, b * (b * c) ^ i * b = (b * c) ^ (-i) := by
    intro i
    have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
      rw [mul_inv_rev, bi, ci, ← mul_assoc, H.bb, one_mul]
    have : b * (b * c) ^ i * b⁻¹ = (b * c) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rwa [bi] at this
  have cz : ∀ i : ℤ, z * (b * c) ^ i * z = (b * c) ^ (k * i) := by
    intro i
    have := (conj_zpow (i := i) (a := z) (b := b * c)).symm
    rw [zi, hk, ← zpow_mul] at this
    exact this
  obtain ⟨i, t, ht, rfl⟩ := H.form y hy
  refine ⟨i, ?_⟩
  rcases ht with h | h | h | h
  · left; rw [h, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
  · right; left
    have : ((b * c) ^ i * b) ^ 2 = (b * c) ^ i * (b * (b * c) ^ i * b) := by
      rw [pow_two]; simp only [mul_assoc]
    rw [h, this, cb, ← zpow_add, add_neg_cancel, zpow_zero]
  · right; right; left
    have : ((b * c) ^ i * z) ^ 2 = (b * c) ^ i * (z * (b * c) ^ i * z) := by
      rw [pow_two]; simp only [mul_assoc]
    rw [h, this, cz, ← zpow_add]; congr 1; ring
  · right; right; right
    have : ((b * c) ^ i * (z * b)) ^ 2 = (b * c) ^ i * (z * (b * (b * c) ^ i * b) * (b * z * b)) := by
      rw [pow_two]; simp only [← mul_assoc]; rw [H.rb]
    rw [h, this, cb, ← H.bz, H.rb, cz, ← zpow_add]; congr 1; ring

/-- `z` maps `bc` to a power. -/
lemma exists_k {z : G} {E : Subgroup G} (H : Base a b c z E) :
    ∃ k : ℤ, z * (b * c) * z = (b * c) ^ k ∧ (orderOf (b * c) : ℤ) ∣ k * k - 1 := by
  obtain ⟨k, hk⟩ := H.pow 1
  rw [zpow_one] at hk
  refine ⟨k, hk, ?_⟩
  have zi := inv_eq_of_mul_eq_one_left H.zz
  have := (conj_zpow (i := k) (a := z) (b := b * c)).symm
  rw [zi, hk, ← zpow_mul] at this
  rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_one, ← this, ← hk]
  have : z * (z * (b * c) * z) * z = b * c := by
    simp only [← mul_assoc]; rw [H.zz, one_mul, H.rz]
  rw [this, mul_inv_cancel]

/-- **Theorem 3.** Theorem 1 without a condition on the index, when no conjugate of `(ab)²` is a power of
`bc`. This includes the case that `(ab)²` is central. -/
theorem hamilton_not_conj [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (hz : ∀ g : G, g⁻¹ * (a * b) ^ 2 * g ∉ Subgroup.zpowers (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · have hbc' : b ≠ c := fun h => by
      rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
    exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  refine hamilton_even a b c ha hb hc hg hab hbc hn ?_
  by_contra hodd
  have H := base ha hb hc hab hbc hn hD
  obtain ⟨y, hy, -, g, hyg⟩ := even_index H hab hodd
  obtain ⟨k, hk, -⟩ := exists_k H
  apply hz g
  rw [hyg]
  obtain ⟨i, h | h | h | h⟩ := sq_mem H hk hy <;> rw [h]
  exacts [Subgroup.zpow_mem_zpowers _ _, Subgroup.one_mem _, Subgroup.zpow_mem_zpowers _ _,
    Subgroup.zpow_mem_zpowers _ _]

/-- **Theorem 2.** Theorem 1 without a condition on the index, when `|bc|` is not divisible by four. -/
theorem hamilton_not_four [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c)) (h4 : ¬ 4 ∣ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · have hbc' : b ≠ c := fun h => by
      rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
    exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  refine hamilton_even a b c ha hb hc hg hab hbc hn ?_
  by_contra hodd
  have H := base ha hb hc hab hbc hn hD
  obtain ⟨y, hy, hy4, -⟩ := even_index H hab hodd
  obtain ⟨k, hk, hk2⟩ := exists_k H
  set m : ℤ := (orderOf (b * c) : ℤ) with hm
  have y4 : (y ^ 2) ^ 2 = 1 := by rw [← pow_mul, show 2 * 2 = 4 from rfl, ← hy4, pow_orderOf_eq_one]
  have y2 : y ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  have h4' : ¬ (4 : ℤ) ∣ m := by rw [hm]; exact_mod_cast h4
  -- an even multiple that dies after doubling is already zero
  have key : ∀ l : ℤ, (2 ∣ m → 2 ∣ l) → y ^ 2 ≠ (b * c) ^ l := by
    intro l hl e
    apply y2
    rw [e] at y4 ⊢
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, ← hm] at y4
    rw [← orderOf_dvd_iff_zpow_eq_one, ← hm]
    rcases Int.emod_two_eq_zero_or_one m with h0 | h0
    · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
      obtain ⟨n, rfl⟩ := hl ⟨q, hq⟩
      have q1 : IsCoprime q 2 := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, ← Int.isCoprime_iff_gcd_eq_one]
        rw [Int.prime_two.coprime_iff_not_dvd]
        rintro ⟨s, rfl⟩
        exact h4' ⟨s, by rw [hq]; ring⟩
      rw [hq] at y4 ⊢
      have : q ∣ 2 * n := by
        have h' : 2 * q ∣ 2 * (n * 2) := by convert y4 using 1; push_cast; ring
        have := (mul_dvd_mul_iff_left (two_ne_zero)).1 h'
        rwa [mul_comm n 2] at this
      exact mul_dvd_mul_left 2 (q1.dvd_of_dvd_mul_left this)
    · have : IsCoprime m 2 := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, ← Int.isCoprime_iff_gcd_eq_one]
        rw [Int.prime_two.coprime_iff_not_dvd]
        omega
      exact this.dvd_of_dvd_mul_right (by exact_mod_cast y4)
  have kodd : 2 ∣ m → k % 2 = 1 := fun h => by
    have h1 : 2 ∣ k * k - 1 := h.trans hk2
    rcases Int.emod_two_eq_zero_or_one k with h0 | h0
    · exfalso
      obtain ⟨q, rfl⟩ := Int.dvd_of_emod_eq_zero h0
      have : 2 ∣ 2 * q * (2 * q) := ⟨q * (2 * q), by ring⟩
      omega
    · exact h0
  obtain ⟨i, h | h | h | h⟩ := sq_mem H hk hy
  · exact key _ (fun _ => dvd_mul_right _ _) h
  · exact y2 h
  · exact key _ (fun h' => Dvd.dvd.mul_left (by have := kodd h'; omega) _) h
  · exact key _ (fun h' => Dvd.dvd.mul_left (by have := kodd h'; omega) _) h

end PairLine
#print axioms PairLine.hamilton_even
#print axioms PairLine.hamilton_exploded
#print axioms PairLine.hamilton_not_conj
#print axioms PairLine.hamilton_not_four
