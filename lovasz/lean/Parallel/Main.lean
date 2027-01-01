import Parallel.Grow
import Parallel.Const
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-! From the directed graph on the rotation subgroup to the Cayley graph for three involutions. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv Classical

universe u
variable {G : Type u} [Group G]

/-- A connected spanning 2-factor is a Hamilton cycle (as in `Zigzag/Glue.lean`). -/
lemma ham_of_factor [Fintype G] (F K : SimpleGraph G) (hle : F ≤ K)
    (hdeg : ∀ g, (F.neighborSet g).ncard = 2) (hconn : ∀ g, F.Reachable 1 g) :
    ∃ g, ∃ w : K.Walk g g, w.IsHamiltonianCycle := by
  have hcyc : F.IsCycles := fun g _ => hdeg g
  have hne : (F.neighborSet 1).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; rw [hdeg]; norm_num
  obtain ⟨p, hp, hv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk 1) rfl hne
  refine ⟨1, p.mapLe hle, ?_⟩
  have hall : ∀ g, g ∈ p.support := by
    intro g
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact (hconn g).symm
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  have hcyc := hp.mapLe hle
  refine ⟨hcyc, fun g => ?_⟩
  have hs : (p.mapLe hle).support = p.support := by simp [SimpleGraph.Walk.mapLe]
  apply List.count_eq_one_of_mem hcyc.support_nodup
  rw [hs]
  have := hall g
  rw [SimpleGraph.Walk.mem_support_iff] at this
  rcases this with rfl | h
  · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
  · exact h

/-- Every element is a rotation or a rotation times `b`. -/
lemma even_or (a b c : G) (haa : a * a = 1) (hbb : b * b = 1) (hcc : c * c = 1)
    (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) (g : G) :
    g ∈ Subgroup.closure ({a * b, b * c} : Set G) ∨
      g * b ∈ Subgroup.closure ({a * b, b * c} : Set G) := by
  set R := Subgroup.closure ({a * b, b * c} : Set G) with hR
  have xR : a * b ∈ R := Subgroup.subset_closure (by simp)
  have rR : b * c ∈ R := Subgroup.subset_closure (by simp)
  have ba : b * a ∈ R := by
    have : b * a = (a * b)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_assoc, ← mul_assoc a a, haa, one_mul, hbb]
    rw [this]; exact inv_mem xR
  have cb : c * b ∈ R := by
    have : c * b = (b * c)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_assoc, ← mul_assoc b b, hbb, one_mul, hcc]
    rw [this]; exact inv_mem rR
  have key : ∀ y ∈ ({a, b, c} : Set G), ∀ g : G, (g ∈ R ∨ g * b ∈ R) → (g * y ∈ R ∨ g * y * b ∈ R) := by
    rintro y (rfl | rfl | rfl) g (h | h)
    · right; rw [mul_assoc]; exact mul_mem h xR
    · left
      have : g * y = g * b * (b * y) := by rw [mul_assoc, ← mul_assoc b b, hbb, one_mul]
      rw [this]; exact mul_mem h ba
    · right; rwa [mul_assoc, hbb, mul_one]
    · left; exact h
    · right; rw [mul_assoc]; exact mul_mem h cb
    · left
      have : g * y = g * b * (b * y) := by rw [mul_assoc, ← mul_assoc b b, hbb, one_mul]
      rw [this]; exact mul_mem h rR
  have inv : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl | rfl) <;> exact inv_eq_of_mul_eq_one_left (by assumption)
  have hmem : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hg]; trivial
  induction hmem using Subgroup.closure_induction_right with
  | one => exact Or.inl (one_mem _)
  | mul_right g _ y hy ih => exact key y hy g ih
  | mul_inv_cancel g _ y hy ih => rw [inv y hy]; exact key y hy g ih

/-- From one cycle on the rotations to a Hamilton cycle. -/
theorem ham_of_sw [Fintype G] (a b c : G) (haa : a * a = 1) (hbb : b * b = 1) (hcc : c * c = 1)
    (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    (R : Subgroup G) (hR : R = Subgroup.closure ({a * b, b * c} : Set G)) (bR : b ∉ R)
    (x r : R) (hx : (x : G) = a * b) (hr : (r : G) = b * c) (S : Set R) (hS : Inv x S)
    (one : ∀ u v, (sw x r S hS).SameCycle u v) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have ra : ∀ u : G, u * a * a = u := fun u => by rw [mul_assoc, haa, mul_one]
  have rb : ∀ u : G, u * b * b = u := fun u => by rw [mul_assoc, hbb, mul_one]
  have rc : ∀ u : G, u * c * c = u := fun u => by rw [mul_assoc, hcc, mul_one]
  let sel : G → Prop := fun g => ∃ h : R, h ∈ S ∧ (g = h ∨ g = h * b)
  have selR : ∀ h : R, sel h ↔ h ∈ S := by
    intro h
    constructor
    · rintro ⟨h', h1, h2 | h2⟩
      · rw [Subtype.ext h2]; exact h1
      · exfalso; apply bR
        have : b = (h' : G)⁻¹ * h := by rw [h2, inv_mul_cancel_left]
        rw [this]; exact R.mul_mem (R.inv_mem h'.2) h.2
    · exact fun h1 => ⟨h, h1, Or.inl rfl⟩
  have selb : ∀ g, sel g → sel (g * b) := by
    rintro g ⟨h, h1, rfl | rfl⟩
    · exact ⟨h, h1, Or.inr rfl⟩
    · exact ⟨h, h1, Or.inl (rb _)⟩
  have sela : ∀ g, sel g → sel (g * a) := by
    rintro g ⟨h, h1, rfl | rfl⟩
    · refine ⟨h * x, (hS h).2 h1, Or.inr ?_⟩
      rw [Subgroup.coe_mul, hx, ← mul_assoc, rb]
    · refine ⟨h * x⁻¹, ?_, Or.inl ?_⟩
      · rw [← hS]; simpa using h1
      · rw [Subgroup.coe_mul, Subgroup.coe_inv, hx, eq_mul_inv_iff_mul_eq, ← mul_assoc, ra, rb]
  let F : SimpleGraph G :=
    { Adj := fun u v => v = u * c ∨ (sel u ∧ v = u * a) ∨ (¬ sel u ∧ v = u * b)
      symm := ⟨by
        rintro u v (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inl (rc u).symm
        · exact Or.inr (Or.inl ⟨sela u h, (ra u).symm⟩)
        · refine Or.inr (Or.inr ⟨fun h' => h ?_, (rb u).symm⟩)
          have := selb _ h'; rwa [rb] at this⟩
      loopless := ⟨fun u h => by
        have n1 : u ≠ u * a := fun h => ha (by simpa using h.symm)
        have n2 : u ≠ u * b := fun h => hb (by simpa using h.symm)
        have n3 : u ≠ u * c := fun h => hc (by simpa using h.symm)
        tauto⟩ }
  have hF : ∀ u v, F.Adj u v ↔ v = u * c ∨ (sel u ∧ v = u * a) ∨ (¬ sel u ∧ v = u * b) :=
    fun u v => Iff.rfl
  have ncard : ∀ (u x y : G), x ≠ y → ({u * x, u * y} : Set G).ncard = 2 := fun u x y h =>
    Set.ncard_pair fun h' => h (mul_left_cancel h')
  refine ham_of_factor F _ ?_ ?_ ?_
  · intro u v h
    have hne := h.ne
    refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, ?_⟩
    rcases (hF u v).1 h with h | ⟨-, h⟩ | ⟨-, h⟩
    exacts [⟨c, by simp, Or.inl h.symm⟩, ⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases hu : sel u
    · have : F.neighborSet u = {u * c, u * a} := by
        ext v; simp [SimpleGraph.mem_neighborSet, hF, hu]
      rw [this, ncard u c a hac.symm]
    · have : F.neighborSet u = {u * c, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, hF, hu]
      rw [this, ncard u c b hbc.symm]
  · have s1 : ∀ h : R, F.Reachable h (sw x r S hS h) := by
      intro h
      by_cases h1 : h ∈ S
      · have e1 : F.Adj (h : G) (h * a) := Or.inr (Or.inl ⟨(selR h).2 h1, rfl⟩)
        have e2 : F.Adj ((h : G) * a) (h * a * c) := Or.inl rfl
        have e3 : ((sw x r S hS h : R) : G) = h * a * c := by
          rw [sw_mem hS h1, Subgroup.coe_mul, Subgroup.coe_mul, hx, hr, ← mul_assoc, ← mul_assoc, rb]
        rw [e3]; exact e1.reachable.trans e2.reachable
      · have e1 : F.Adj (h : G) (h * b) := Or.inr (Or.inr ⟨fun h' => h1 ((selR h).1 h'), rfl⟩)
        have e2 : F.Adj ((h : G) * b) (h * b * c) := Or.inl rfl
        have e3 : ((sw x r S hS h : R) : G) = h * b * c := by
          rw [sw_not hS h1, Subgroup.coe_mul, hr, ← mul_assoc]
        rw [e3]; exact e1.reachable.trans e2.reachable
    have s2 : ∀ k : ℕ, F.Reachable 1 (((sw x r S hS ^ k) 1 : R) : G) := by
      intro k
      induction k with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ k ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (s1 _)
    have s3 : ∀ h : R, F.Reachable 1 (h : G) := by
      intro h
      obtain ⟨k, hk⟩ := (one 1 h).exists_nat_pow_eq
      rw [← hk]; exact s2 k
    intro g
    rcases even_or a b c haa hbb hcc hg g with h | h
    · rw [← hR] at h; exact s3 ⟨g, h⟩
    · rw [← hR] at h
      have h1 : g * c ∈ R := by
        have : g * c = g * b * (b * c) := by rw [mul_assoc, ← mul_assoc b b, hbb, one_mul]
        rw [this]; exact R.mul_mem h (by rw [← hr]; exact r.2)
      have e1 : F.Adj g (g * c) := Or.inl rfl
      exact (s3 ⟨g * c, h1⟩).trans e1.symm.reachable

/-- **Theorem 1.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4`, and let
`(ab)²` not map `⟨b, c⟩` to itself. If some power `(bc)ᵉ` with `e ≥ 1` commutes with `ab` and has order
more than `48 e` or at least 735, the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_core [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4)
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∉ Subgroup.closure ({b, c} : Set G))
    {e : ℕ} (he : 0 < e) (hcom : Commute ((b * c) ^ e) (a * b))
    (hM : 48 * e < orderOf ((b * c) ^ e) ∨ 735 ≤ orderOf ((b * c) ^ e)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have haa : a * a = 1 := by rw [← pow_two, ← ha, pow_orderOf_eq_one]
  have hbb : b * b = 1 := by rw [← pow_two, ← hb, pow_orderOf_eq_one]
  have hcc : c * c = 1 := by rw [← pow_two, ← hc, pow_orderOf_eq_one]
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have big : orderOf ((b * c) ^ e) ≤ orderOf (b * c) :=
    Nat.le_of_dvd (orderOf_pos _) (orderOf_pow_dvd e)
  have hbc' : b ≠ c := fun h => by rw [h, hcc, one_pow, orderOf_one] at hM; omega
  have hac' : a ≠ c := fun h => by
    have : orderOf (b * c) = 4 := by
      rw [← h, ← hab, ← orderOf_inv (b * a), mul_inv_rev, inv_eq_of_mul_eq_one_left haa,
        inv_eq_of_mul_eq_one_left hbb]
    omega
  set R := Subgroup.closure ({a * b, b * c} : Set G) with hR
  have xR : a * b ∈ R := Subgroup.subset_closure (by simp)
  have rR : b * c ∈ R := Subgroup.subset_closure (by simp)
  set t := (b * c) ^ e with ht
  -- `b` is not a rotation
  have bR : b ∉ R := by
    intro h
    have h1 : R ≤ Subgroup.centralizer {t} := by
      rw [hR, Subgroup.closure_le]
      rintro y (rfl | rfl)
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]; exact hcom.symm.eq
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
        exact ((Commute.refl (b * c)).pow_right e).eq
    have h2 := Subgroup.mem_centralizer_singleton_iff.1 (h1 h)
    have h3 : b * t * b = t⁻¹ := by
      have e1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hbb, inv_eq_of_mul_eq_one_left hcc,
          ← mul_assoc, hbb, one_mul]
      have e2 : b * t * b⁻¹ = (b * (b * c) * b⁻¹) ^ e := by rw [conj_pow]
      rw [inv_eq_of_mul_eq_one_left hbb] at e1 e2
      rw [e2, e1, inv_pow]
    rw [h2, mul_assoc, hbb, mul_one] at h3
    have h4 : t ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [h3]; exact mul_inv_cancel t
    have h5 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h4)
    omega
  -- a divisor of the order in place of `e`
  set m := orderOf (b * c) with hm
  have hmpos : 0 < m := orderOf_pos _
  set e' := Nat.gcd m e with he'
  have he'0 : 0 < e' := Nat.gcd_pos_of_pos_left _ hmpos
  have hle : e' ≤ e := Nat.gcd_le_right _ he
  have hord : orderOf t = m / e' := orderOf_pow (b * c)
  have hr : m = e' * (m / e') := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m e)).symm
  have hM' : 48 * e' < m / e' ∨ 735 ≤ m / e' := by rw [← hord]; omega
  have hcen : Commute (a * b) ((b * c) ^ e') := by
    have h1 : (b * c) ^ e' = t ^ (Nat.gcdB m e) := by
      rw [← zpow_natCast, he', Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, hm,
        pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
    rw [h1]; exact hcom.symm.zpow_right _
  let x : R := ⟨a * b, xR⟩
  let r : R := ⟨b * c, rR⟩
  have hx : (x : G) = a * b := rfl
  have hr' : (r : G) = b * c := rfl
  have horder : orderOf r = m := by rw [← Subgroup.orderOf_coe, hr']
  have H : Hyp x r e' := by
    refine ⟨?_, ?_, he'0, ?_, ?_⟩
    · apply Subtype.ext
      rw [Subgroup.coe_pow, hx, ← hab, pow_orderOf_eq_one, Subgroup.coe_one]
    · apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_pow, hx, hr']; exact hcen.eq
    · rw [horder]
      have h1 : 5 ≤ m / e' := by omega
      calc 4 * e' < e' * 5 := by omega
        _ ≤ e' * (m / e') := Nat.mul_le_mul_left _ h1
        _ = m := hr.symm
    · intro h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
      have h1 : (b * c) ^ k = (a * b) ^ 2 * (b * c) * (a * b) ^ 2 := by
        have := congrArg (Subtype.val) hk
        simpa using this
      apply hn
      have h2 : (a * b) ^ 2 * b = b * (a * b) ^ 2 := by
        have h3 : (a * b) ^ 2 * (a * b) ^ 2 = 1 := by
          rw [← pow_add, show 2 + 2 = 4 from rfl, ← hab, pow_orderOf_eq_one]
        have h4 : b * (a * b) ^ 2 * b = ((a * b) ^ 2)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one]
          have : b * (a * b) ^ 2 * b * (a * b) ^ 2 =
              (b * a) * (b * a) * (b * b) * (a * b) * (a * b) := by
            simp only [pow_two, mul_assoc]
          rw [this, hbb, mul_one]
          have : b * a * (b * a) * (a * b) * (a * b) = b * a * (b * (a * a) * b) * (a * b) := by
            simp only [mul_assoc]
          rw [this, haa, mul_one, hbb, mul_one]
          have : b * a * (a * b) = b * (a * a) * b := by simp only [mul_assoc]
          rw [this, haa, mul_one, hbb]
        have h5 : ((a * b) ^ 2)⁻¹ = (a * b) ^ 2 := inv_eq_of_mul_eq_one_left h3
        rw [h5] at h4
        rw [← h4, mul_assoc, hbb, mul_one, h4]
      have h3 : (a * b) ^ 2 * c * (a * b) ^ 2 = b * (b * c) ^ k := by
        rw [h1]
        calc (a * b) ^ 2 * c * (a * b) ^ 2 = b * (b * (a * b) ^ 2) * c * (a * b) ^ 2 := by
              rw [← mul_assoc b b, hbb, one_mul]
          _ = b * ((a * b) ^ 2 * (b * c) * (a * b) ^ 2) := by rw [← h2]; simp only [mul_assoc]
      rw [h3]
      have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
      have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
      exact mul_mem bD (zpow_mem (mul_mem bD cD) k)
  have gen : ∀ V : Set R, V.Nonempty → (∀ g ∈ V, g * x ∈ V) → (∀ g ∈ V, g * r ∈ V) →
      V = Set.univ := by
    rintro V ⟨v, hv⟩ h1 h2
    have pw : ∀ y : R, (∀ g ∈ V, g * y ∈ V) → ∀ g ∈ V, g * y⁻¹ ∈ V := by
      intro y hy g hg
      have h3 : ∀ k : ℕ, g * y ^ k ∈ V := fun k => by
        induction k with
        | zero => simpa using hg
        | succ k ih => rw [pow_succ, ← mul_assoc]; exact hy _ ih
      have h4 : y⁻¹ = y ^ (orderOf y - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos y), pow_orderOf_eq_one]
      rw [h4]; exact h3 _
    have key : ∀ g (hg : g ∈ R), v * ⟨g, hg⟩ ∈ V := by
      intro g hg
      induction hg using Subgroup.closure_induction_right with
      | one =>
        have : v * ⟨1, one_mem _⟩ = v := by apply Subtype.ext; simp
        rw [this]; exact hv
      | mul_right g hg' y hy ih =>
        rcases hy with rfl | rfl
        · have : v * ⟨g * (a * b), mul_mem hg' xR⟩ = v * ⟨g, hg'⟩ * x := by
            apply Subtype.ext; simp [x, mul_assoc]
          rw [this]; exact h1 _ ih
        · have : v * ⟨g * (b * c), mul_mem hg' rR⟩ = v * ⟨g, hg'⟩ * r := by
            apply Subtype.ext; simp [r, mul_assoc]
          rw [this]; exact h2 _ ih
      | mul_inv_cancel g hg' y hy ih =>
        rcases hy with rfl | rfl
        · have : v * ⟨g * (a * b)⁻¹, mul_mem hg' (inv_mem xR)⟩ = v * ⟨g, hg'⟩ * x⁻¹ := by
            apply Subtype.ext; simp [x, mul_assoc]
          rw [this]; exact pw x h1 _ ih
        · have : v * ⟨g * (b * c)⁻¹, mul_mem hg' (inv_mem rR)⟩ = v * ⟨g, hg'⟩ * r⁻¹ := by
            apply Subtype.ext; simp [r, mul_assoc]
          rw [this]; exact pw r h2 _ ih
    rw [Set.eq_univ_iff_forall]
    intro g
    have h3 := key (v⁻¹ * g : R) (v⁻¹ * g : R).2
    have h4 : v * ⟨((v⁻¹ * g : R) : G), (v⁻¹ * g : R).2⟩ = g := by apply Subtype.ext; simp
    rwa [h4] at h3
  obtain ⟨S, hS, one⟩ : ∃ S, ∃ hS : Inv x S, ∀ u v, (sw x r S hS).SameCycle u v := by
    rcases hM' with h | h
    · exact one_cycle H (horder.trans hr) h gen
    · exact one_cycle' H (horder.trans hr) h gen
  exact ham_of_sw a b c haa hbb hcc hg hac' hbc' (ne1 a ha) (ne1 b hb) (ne1 c hc) R hR bR x r
    hx hr' S hS one

end Parallel

