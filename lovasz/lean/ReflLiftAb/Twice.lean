import ReflLiftAb.Any
import CoreLoop.Many

/-! A closed walk `D, aD, uD, uaD, u²D, …` with `u = abac` that comes back to the points `aD` and `uaD`. The 2-factor of
this walk, its cycles, and the triples that join them. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift CoreLoop Classical PathTheorem
open TheoremD hiding Good Good.const Good.connected

universe u v

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

structure Tw {G : Type u} [Group G] (a b c : G) (D : Subgroup G) (u : G) (χ : G →* ℤˣ) : Prop where
  I : Invs a b c
  braid : a * b * a = b * a * b
  ueq : u = a * b * a * c
  D_eq : D = Subgroup.closure {b, c}
  fix : a * (u * u) * a ∈ D
  out : ∀ n : ℤ, u ^ n * a ∉ D
  free : ∀ n : ℤ, u ^ n ∈ D → u ^ n = 1
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1

namespace Tw
variable {G : Type u} [Group G] {a b c u : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- the 2-factor -/
noncomputable def cl (a b c u : G) (x : G) : G :=
  if ∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b then b else if ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c then c else a

variable (T : Tw a b c D u χ)
include T

lemma bD : b ∈ D := by rw [T.D_eq]; exact Subgroup.subset_closure (by simp)
lemma cD : c ∈ D := by rw [T.D_eq]; exact Subgroup.subset_closure (by simp)
lemma H : Hex a b D := ⟨T.I.a2, T.I.b2, T.braid, T.bD⟩
lemma cc (g : G) : g * c * c = g := by rw [mul_assoc, T.I.c2, mul_one]
lemma pc (g : G) : ((g * c : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g T.cD

lemma up (n : ℤ) : u ^ (n + 1) = u ^ n * a * b * a * c := by
  rw [zpow_add, zpow_one]; nth_rewrite 2 [T.ueq]; simp only [mul_assoc]
lemma up' (n : ℤ) : u ^ (n + 1) * c = u ^ n * a * b * a := by rw [T.up, T.cc]
lemma down' (n : ℤ) : u ^ n * c = u ^ (n - 1) * a * b * a := by
  have := T.up' (n - 1); rwa [sub_add_cancel] at this

lemma out' (n m : ℤ) : ((u ^ n : G) : G ⧸ D) ≠ (u ^ m * a : G) := by
  intro h
  rw [QuotientGroup.eq, ← mul_assoc, ← zpow_neg, ← zpow_add] at h
  exact T.out _ h

/-- the two kinds are disjoint -/
lemma disj {x : G} (h : ∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b) : ¬ ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c := by
  rintro ⟨m, h'⟩
  obtain ⟨n, h⟩ := h
  have h1 : ((x : G) : G ⧸ D) = (u ^ n * a : G) := by rcases h with rfl | rfl; exacts [rfl, T.H.pb _]
  have h2 : ((x : G) : G ⧸ D) = (u ^ m : G) := by rcases h' with rfl | rfl; exacts [rfl, T.pc _]
  exact T.out' m n (h2.symm.trans h1)

lemma cl1 {x : G} (h : ∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b) : cl a b c u x = b := by rw [cl, ite_eq_left h]
lemma cl2 {x : G} (h : ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c) : cl a b c u x = c := by
  rw [cl, ite_eq_right (fun h' => T.disj h' h), ite_eq_left h]
omit T in
lemma cl3 {x : G} (h : ¬ ∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b) (h' : ¬ ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c) :
    cl a b c u x = a := by rw [cl, ite_eq_right h, ite_eq_right h']

lemma valid : Valid a b c (cl a b c u) := by
  intro x
  by_cases h : ∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b
  · rw [T.cl1 h]
    refine ⟨by simp, T.cl1 ?_⟩
    obtain ⟨n, rfl | rfl⟩ := h
    exacts [⟨n, Or.inr rfl⟩, ⟨n, Or.inl (T.H.bb _)⟩]
  by_cases h' : ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c
  · rw [T.cl2 h']
    refine ⟨by simp, T.cl2 ?_⟩
    obtain ⟨n, rfl | rfl⟩ := h'
    exacts [⟨n, Or.inr rfl⟩, ⟨n, Or.inl (T.cc _)⟩]
  rw [cl3 h h']
  refine ⟨by simp, cl3 ?_ ?_⟩
  · rintro ⟨n, e | e⟩
    · exact h' ⟨n, Or.inl (by simpa using e)⟩
    · refine h' ⟨n + 1, Or.inr ?_⟩
      rw [T.up', ← e, T.H.aa]
  · rintro ⟨n, e | e⟩
    · exact h ⟨n, Or.inl (by rw [← e, T.H.aa])⟩
    · refine h ⟨n - 1, Or.inr ?_⟩
      rw [T.down'] at e
      have := congrArg (· * a) e
      simpa only [T.H.aa] using this

lemma cl_mul (k : ℤ) (x : G) : cl a b c u (u ^ k * x) = cl a b c u x := by
  have aux : ∀ (n : ℤ) (t : G), u ^ k * x = u ^ n * t → x = u ^ (-k + n) * t := fun n t h => by
    rw [zpow_add, mul_assoc, ← h, ← mul_assoc, ← zpow_add]; simp
  have aux' : ∀ (n : ℤ) (t : G), x = u ^ n * t → u ^ k * x = u ^ (k + n) * t := fun n t h => by
    rw [h, zpow_add, mul_assoc]
  have e1 : (∃ n : ℤ, u ^ k * x = u ^ n * a ∨ u ^ k * x = u ^ n * a * b) ↔ ∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b := by
    constructor
    · rintro ⟨n, h⟩
      exact ⟨-k + n, h.imp (aux n a) fun h => by rw [mul_assoc]; exact aux n _ (by rw [h, mul_assoc])⟩
    · rintro ⟨n, h⟩
      exact ⟨k + n, h.imp (aux' n a) fun h => by rw [mul_assoc (u ^ (k + n))]; exact aux' n _ (by rw [h, mul_assoc])⟩
  have e2 : (∃ n : ℤ, u ^ k * x = u ^ n ∨ u ^ k * x = u ^ n * c) ↔ ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c := by
    constructor
    · rintro ⟨n, h⟩
      exact ⟨-k + n, h.imp (fun h => by rw [← mul_one (u ^ (-k + n))]; exact aux n 1 (by rw [h, mul_one])) (aux n c)⟩
    · rintro ⟨n, h⟩
      exact ⟨k + n, h.imp (fun h => by rw [← mul_one (u ^ (k + n))]; exact aux' n 1 (by rw [h, mul_one])) (aux' n c)⟩
  unfold cl
  simp only [e1, e2]

/-- reachable in the 2-factor -/
abbrev Re (a b c u : G) (x y : G) : Prop := (fac a b c (cl a b c u)).Reachable x y

lemma sa {x : G} (h : cl a b c u x ≠ a) : Re a b c u x (x * a) := (T.I.adj T.valid (by simp) x h.symm).reachable
lemma sb {x : G} (h : cl a b c u x ≠ b) : Re a b c u x (x * b) := (T.I.adj T.valid (by simp) x h.symm).reachable
lemma sc {x : G} (h : cl a b c u x ≠ c) : Re a b c u x (x * c) := (T.I.adj T.valid (by simp) x h.symm).reachable

lemma re_mul (k : ℤ) {x y : G} (h : Re a b c u x y) : Re a b c u (u ^ k * x) (u ^ k * y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih =>
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    refine SimpleGraph.Reachable.trans ?_ ih
    rw [← mul_assoc]
    exact (T.I.adj T.valid hs _ (by rwa [T.cl_mul])).reachable

lemma chi_u (n : ℤ) : χ (u ^ n) = 1 := by
  rw [map_zpow, T.ueq]; simp [T.xa, T.xb, T.xc]

/-- the points `uⁿD` lie on one cycle each -/
lemma reH [Finite G] (n : ℤ) {d : G} (hd : d ∈ D) : Re a b c u (u ^ n) (u ^ n * d) := by
  have key : ∀ i : ℕ, Re a b c u (u ^ n) (u ^ n * (b * c) ^ i) ∧ Re a b c u (u ^ n) (u ^ n * (b * c) ^ i * b) := by
    have step : ∀ i : ℕ, Re a b c u (u ^ n) (u ^ n * (b * c) ^ i) → Re a b c u (u ^ n) (u ^ n * (b * c) ^ i * b) := fun i h => by
      refine h.trans (T.sb fun h' => ?_)
      have hm : ∃ m : ℤ, u ^ n * (b * c) ^ i = u ^ m * a ∨ u ^ n * (b * c) ^ i = u ^ m * a * b := by
        by_contra h1
        by_cases h2 : ∃ m : ℤ, u ^ n * (b * c) ^ i = u ^ m ∨ u ^ n * (b * c) ^ i = u ^ m * c
        · rw [T.cl2 h2] at h'; exact T.I.bc h'.symm
        · rw [cl3 h1 h2] at h'; exact T.I.ab h'
      obtain ⟨m, hm⟩ := hm
      refine T.out' n m ?_
      have e1 : ((u ^ n * (b * c) ^ i : G) : G ⧸ D) = (u ^ n : G) := QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem T.bD T.cD) i)
      rw [← e1]
      rcases hm with hm | hm <;> rw [hm]
      exact T.H.pb _
    intro i
    induction i with
    | zero => have h0 : Re a b c u (u ^ n) (u ^ n * (b * c) ^ 0) := by rw [pow_zero, mul_one]
              exact ⟨h0, step 0 h0⟩
    | succ i ih =>
      have e0 : u ^ n * (b * c) ^ i * b * c = u ^ n * (b * c) ^ (i + 1) := by rw [pow_succ]; simp only [mul_assoc]
      have h1 : Re a b c u (u ^ n) (u ^ n * (b * c) ^ (i + 1)) := by
        by_cases h2 : ∃ m : ℤ, u ^ n * (b * c) ^ i * b = u ^ m ∨ u ^ n * (b * c) ^ i * b = u ^ m * c
        · obtain ⟨m, h2 | h2⟩ := h2
          · have := congrArg χ h2
            rw [map_mul, map_mul, T.chi_u, T.chi_u, map_pow, map_mul, T.xb, T.xc] at this
            simp at this
          · have e1 : ((u ^ n * (b * c) ^ i * b : G) : G ⧸ D) = (u ^ n : G) := by
              rw [T.H.pb]; exact QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem T.bD T.cD) i)
            rw [h2, T.pc, QuotientGroup.eq, ← zpow_neg, ← zpow_add] at e1
            have e2 := T.free _ e1
            have e3 : u ^ n = u ^ m := by rw [zpow_add, zpow_neg, inv_mul_eq_one] at e2; exact e2.symm
            rw [← e0, h2, T.cc, e3]
        · rw [← e0]
          refine ih.2.trans (T.sc ?_)
          intro h'
          by_cases h1 : ∃ m : ℤ, u ^ n * (b * c) ^ i * b = u ^ m * a ∨ u ^ n * (b * c) ^ i * b = u ^ m * a * b
          · rw [T.cl1 h1] at h'; exact T.I.bc h'
          · rw [cl3 h1 h2] at h'; exact T.I.ac h'
      exact ⟨h1, step _ h1⟩
  rw [T.D_eq, Set.pair_comm] at hd
  obtain ⟨m, h⟩ := (HardCase.mem_dihedral T.I.c2 T.I.b2).1 hd
  have h1 : (c * b) ^ m ∈ Subgroup.zpowers (b * c) := by
    have : c * b = (b * c)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_left T.I.b2, inv_eq_of_mul_eq_one_left T.I.c2]
    rw [this]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 h1
  have hi : (b * c) ^ i = (c * b) ^ m := hi
  rcases h with rfl | rfl
  · rw [← hi]; exact (key i).1
  · rw [← hi, ← mul_assoc]; exact (key i).2

lemma up_a (n : ℤ) : Re a b c u (u ^ n * a) (u ^ n) := by
  have := T.sa (x := u ^ n * a) (by rw [T.cl1 ⟨n, Or.inl rfl⟩]; exact T.I.ab.symm)
  rwa [T.H.aa] at this
lemma up_ab [Finite G] (n : ℤ) : Re a b c u (u ^ n * a * b) (u ^ (n + 1)) := by
  have := T.sa (x := u ^ n * a * b) (by rw [T.cl1 ⟨n, Or.inr rfl⟩]; exact T.I.ab.symm)
  rw [← T.up'] at this
  exact this.trans (T.reH _ T.cD).symm

/-- the steps along the point `aD` -/
lemma reZ (i : ℕ) : Re a b c u (a * (c * b) ^ i) (a * (c * b) ^ i * c) := by
  refine T.sc fun h' => ?_
  by_cases h1 : ∃ m : ℤ, a * (c * b) ^ i = u ^ m * a ∨ a * (c * b) ^ i = u ^ m * a * b
  · rw [T.cl1 h1] at h'; exact T.I.bc h'
  by_cases h2 : ∃ m : ℤ, a * (c * b) ^ i = u ^ m ∨ a * (c * b) ^ i = u ^ m * c
  · obtain ⟨m, h2⟩ := h2
    have e1 : ((a * (c * b) ^ i : G) : G ⧸ D) = (u ^ (0 : ℤ) * a : G) := by
      rw [zpow_zero, one_mul]; exact QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem T.cD T.bD) i)
    refine T.out' m 0 ?_
    rw [← e1]
    rcases h2 with h2 | h2 <;> rw [h2]
    exact (T.pc _).symm
  · rw [cl3 h1 h2] at h'; exact T.I.ac h'

lemma reZ' {i : ℕ} (h : ¬ ∃ m : ℤ, a * (c * b) ^ (i + 1) = u ^ m * a) :
    Re a b c u (a * (c * b) ^ i * c) (a * (c * b) ^ (i + 1)) := by
  have e0 : a * (c * b) ^ i * c * b = a * (c * b) ^ (i + 1) := by rw [pow_succ]; simp only [mul_assoc]
  rw [← e0]
  refine T.sb fun h' => ?_
  by_cases h1 : ∃ m : ℤ, a * (c * b) ^ i * c = u ^ m * a ∨ a * (c * b) ^ i * c = u ^ m * a * b
  · obtain ⟨m, h1 | h1⟩ := h1
    · have := congrArg χ h1
      rw [map_mul, map_mul, map_mul, T.chi_u, map_pow, map_mul, T.xb, T.xc, T.xa] at this
      simp at this
    · exact h ⟨m, by rw [← e0, h1, T.H.bb]⟩
  by_cases h2 : ∃ m : ℤ, a * (c * b) ^ i * c = u ^ m ∨ a * (c * b) ^ i * c = u ^ m * c
  · rw [T.cl2 h2] at h'; exact T.I.bc h'.symm
  · rw [cl3 h1 h2] at h'; exact T.I.ab h'

/-- everything in `aD` reaches some `uᵐ` -/
lemma zH [Finite G] {d : G} (hd : d ∈ D) : ∃ m : ℤ, Re a b c u (a * d) (u ^ m) := by
  have key : ∀ i : ℕ, (∃ m : ℤ, Re a b c u (a * (c * b) ^ i) (u ^ m)) ∧ ∃ m : ℤ, Re a b c u (a * (c * b) ^ i * c) (u ^ m) := by
    intro i
    have step : ∀ i : ℕ, (∃ m : ℤ, Re a b c u (a * (c * b) ^ i) (u ^ m)) →
      ∃ m : ℤ, Re a b c u (a * (c * b) ^ i * c) (u ^ m) := fun i ⟨m, h⟩ => ⟨m, (T.reZ i).symm.trans h⟩
    induction i with
    | zero => have h0 : ∃ m : ℤ, Re a b c u (a * (c * b) ^ 0) (u ^ m) :=
                ⟨0, by have := T.up_a 0; simpa using this⟩
              exact ⟨h0, step 0 h0⟩
    | succ i ih =>
      have h1 : ∃ m : ℤ, Re a b c u (a * (c * b) ^ (i + 1)) (u ^ m) := by
        by_cases h : ∃ m : ℤ, a * (c * b) ^ (i + 1) = u ^ m * a
        · obtain ⟨m, h⟩ := h; exact ⟨m, by rw [h]; exact T.up_a m⟩
        · obtain ⟨m, h2⟩ := ih.2; exact ⟨m, (T.reZ' h).symm.trans h2⟩
      exact ⟨h1, step _ h1⟩
  rw [T.D_eq] at hd
  obtain ⟨m, h⟩ := (HardCase.mem_dihedral T.I.b2 T.I.c2).1 hd
  have h1 : (b * c) ^ m ∈ Subgroup.zpowers (c * b) := by
    have : b * c = (c * b)⁻¹ := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_left T.I.b2, inv_eq_of_mul_eq_one_left T.I.c2]
    rw [this]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
  obtain ⟨i, hi⟩ := mem_powers_iff_mem_zpowers.2 h1
  have hi : (c * b) ^ i = (b * c) ^ m := hi
  rcases h with rfl | rfl
  · rw [← hi]; exact (key i).1
  · rw [← hi, ← mul_assoc]; exact (key i).2

lemma even_a {m : ℤ} (h : ((u ^ m * a : G) : G ⧸ D) = (a : G)) (h1 : ((u * a : G) : G ⧸ D) ≠ (a : G)) : Even m := by
  by_contra hm
  obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.1 hm
  have h2 : ∀ j : ℤ, a * (u * u) ^ j * a ∈ D := fun j => by
    have := D.zpow_mem T.fix j
    rwa [show a * (u * u) * a = a * (u * u) * a⁻¹ by rw [inv_eq_of_mul_eq_one_left T.I.a2], conj_zpow,
      inv_eq_of_mul_eq_one_left T.I.a2] at this
  refine h1 ?_
  rw [← h, QuotientGroup.eq]
  have := h2 j
  rw [show (u * a)⁻¹ * (u ^ (2 * j + 1) * a) = a⁻¹ * (u⁻¹ * u ^ (2 * j + 1)) * a by group,
    show u⁻¹ * u ^ (2 * j + 1) = (u * u) ^ j by rw [← pow_two, ← zpow_natCast, ← zpow_mul]; group,
    inv_eq_of_mul_eq_one_left T.I.a2]
  exact this

/-- **An odd step.** -/
lemma odd_step [Finite G] (h1 : ((u * a : G) : G ⧸ D) ≠ (a : G)) : ∃ l : ℤ, Odd l ∧ Re a b c u 1 (u ^ l) := by
  have hex : ∃ i : ℕ, ∃ m : ℤ, a * (c * b) ^ (i + 1) = u ^ m * a :=
    ⟨orderOf (c * b) - 1, 0, by rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]; simp⟩
  have hmin := fun {m : ℕ} => Nat.find_min (m := m) hex
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  set N := Nat.find hex
  have h0 : Re a b c u 1 a := by have := (T.up_a 0).symm; simpa using this
  have key : ∀ i ≤ N, Re a b c u a (a * (c * b) ^ i * c) := by
    intro i
    induction i with
    | zero => intro _; have := T.reZ 0; simpa using this
    | succ i ih =>
      intro hi
      exact ((ih (by omega)).trans (T.reZ' (hmin (by omega)))).trans (T.reZ _)
  have e1 : a * (c * b) ^ N * c = u ^ m * a * b := by
    rw [← hm, pow_succ]; simp only [mul_assoc, T.I.b2, mul_one]
  have h2 := key N le_rfl
  rw [e1] at h2
  refine ⟨m + 1, ?_, (h0.trans h2).trans (T.up_ab m)⟩
  refine (T.even_a ?_ h1).add_one
  rw [← hm]; exact QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem T.cD T.bD) _)

end Tw
end ReflLiftAb
