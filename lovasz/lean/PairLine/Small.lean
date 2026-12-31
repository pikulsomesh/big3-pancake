import PairLine.Tables
import PairLine.Cell
import PairLine.Main

/-! Groups in which `a * b * a` commutes with `c`. The 8-cycle of `Cell.lean` works when the index is
odd, up to two groups with 48 elements, for which a Hamilton cycle is written down. -/

set_option maxRecDepth 100000

namespace PairLine

open OrderSix Classical
open TheoremD (Invs)

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

/-- A closed word that visits all rows of a table is a Hamilton cycle if the group is not smaller than
the table. -/
theorem cycle_of_card [Fintype G] {A : Tab} {V : ℕ → G} (H : A.Spec a b c V) (I : Invs a b c)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) (h : A.inv = true) {w : List ℕ}
    (hw : ∀ g ∈ w, g < 3) (hN : w.length = A.N) (h3 : 3 ≤ A.N) (hh : A.ham w 0 0 = true)
    (hcard : A.N ≤ Fintype.card G) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h0 : 0 < A.N := by omega
  have hx3 : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ ∃ g < 3, s = let3 a b c g := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨inv_eq_of_mul_eq_one_left I.a2, 0, by norm_num, rfl⟩
    · exact ⟨inv_eq_of_mul_eq_one_left I.b2, 1, by norm_num, rfl⟩
    · exact ⟨inv_eq_of_mul_eq_one_left I.c2, 2, by norm_num, rfl⟩
  have hsurj : ∀ g : G, ∃ x < A.N, V x = g := by
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    have key : ∀ g, ∀ s ∈ ({a, b, c} : Set G), (∃ x < A.N, V x = g) → ∃ x < A.N, V x = g * s := by
      rintro g s hs ⟨x, hx, rfl⟩
      obtain ⟨-, i, hi, rfl⟩ := hx3 s hs
      exact ⟨A.go x i, (Tab.inv_spec h x hx i hi).1, (H.mul x hx i hi).symm⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, h0, H.zero⟩
    | mul_right g hg s hs ih => exact key g s hs ih
    | mul_inv_cancel g hg s hs ih => rw [(hx3 s hs).1]; exact key g s hs ih
  have hle : Fintype.card G ≤ A.N := by
    rw [← Fintype.card_fin A.N]
    exact Fintype.card_le_of_surjective (fun x : Fin A.N => V x) fun g => by
      obtain ⟨x, hx, e⟩ := hsurj g
      exact ⟨⟨x, hx⟩, e⟩
  have hc : Fintype.card G = A.N := le_antisymm hle hcard
  obtain ⟨h4, h5⟩ := Tab.ham_spec hh
  refine HexWords.ham_of_word ({a, b, c} : Set G) ?_ (w.map (let3 a b c)) ?_ ?_ (by omega) ?_ ?_
  · rintro (h | h | h)
    · exact I.a1 h.symm
    · exact I.b1 h.symm
    · exact I.c1 h.symm
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    have := hw g hg
    interval_cases g <;> simp [let3]
  · rw [List.length_map, hN, hc]
  · have := H.follow h hw h0
    rw [h4, H.zero, one_mul] at this
    exact this.symm
  · intro u
    obtain ⟨x, hx, rfl⟩ := hsurj u
    rcases h5 x hx with h6 | ⟨j, hj, rfl⟩
    · simp at h6
    · refine HexWords.mem_visits.2 ⟨j, by simpa using hj, ?_⟩
      rw [H.follow h (fun g hg => hw g (List.mem_of_mem_take hg)) h0, H.zero, one_mul, one_mul,
        ← List.map_take]
      rfl

/-- `a^2`, `b^2`, `c^2`, `(ab)^4`, `(bc)^4`, `(abac)^2` -/
def rel48 : List (List ℕ) :=
  [[0, 0], [1, 1], [2, 2], [0, 1, 0, 1, 0, 1, 0, 1], [1, 2, 1, 2, 1, 2, 1, 2], [0, 1, 0, 2, 0, 1, 0, 2]]

theorem run_A : tcheck (rel48 ++ [[0, 2, 0, 2, 0, 2]]) certA tabA = true := by decide +kernel
theorem run_B : tcheck (rel48 ++ [[0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 1, 2, 1]]) certB tabB = true := by
  decide +kernel
theorem inv_A : tabA.inv = true := by decide +kernel
theorem inv_B : tabB.inv = true := by decide +kernel
theorem ham_A : tabA.ham hamA 0 0 = true := by decide +kernel
theorem ham_B : tabB.ham hamB 0 0 = true := by decide +kernel

/-- The two groups with 48 elements. -/
theorem cycle_48 [Fintype G] (I : Invs a b c) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (h1 : (a * b) ^ 4 = 1) (h2 : (b * c) ^ 4 = 1) (h3 : (a * b * a * c) ^ 2 = 1)
    (h4 : (a * c) ^ 3 = 1 ∨ (a * c) ^ 3 * (a * b * a) * (c * b) ^ 2 = 1) (hcard : 48 ≤ Fintype.card G) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hr : ∀ w ∈ rel48, ev a b c w = 1 := by
    intro w hw
    simp only [rel48, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [ev, let3] using I.a2
    · simpa [ev, let3] using I.b2
    · simpa [ev, let3] using I.c2
    · rw [← h1]; simp [ev, let3, pow_succ, mul_assoc]
    · rw [← h2]; simp [ev, let3, pow_succ, mul_assoc]
    · rw [← h3]; simp [ev, let3, pow_succ, mul_assoc]
  rcases h4 with h4 | h4
  · obtain ⟨V, H⟩ := tcheck_spec I.a2 I.b2 I.c2 (R := rel48 ++ [[0, 2, 0, 2, 0, 2]]) (fun w hw => by
      rcases List.mem_append.1 hw with hw | hw
      · exact hr w hw
      · rw [List.mem_singleton.1 hw, ← h4]; simp [ev, let3, pow_succ, mul_assoc]) run_A
    exact cycle_of_card H I hgen inv_A (w := hamA) (by decide) (by decide) (by decide) ham_A hcard
  · obtain ⟨V, H⟩ := tcheck_spec I.a2 I.b2 I.c2
      (R := rel48 ++ [[0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 1, 2, 1]]) (fun w hw => by
      rcases List.mem_append.1 hw with hw | hw
      · exact hr w hw
      · rw [List.mem_singleton.1 hw, ← h4]; simp [ev, let3, pow_succ, mul_assoc]) run_B
    exact cycle_of_card H I hgen inv_B (w := hamB) (by decide) (by decide) (by decide) ham_B hcard

section
variable (H : Base a b c z E)
include H

lemma conj_v4 {t : G} (ht : V4 b z t) : a * t * a ∈ E := by
  have e : ∀ x : G, x * z * b * a = x * a * b := fun x => by rw [← H.aba, H.ra]
  rcases ht with h | h | h | h <;> rw [h]
  · rw [mul_one, H.aa]; exact E.one_mem
  · have := H.aba 1
    rw [one_mul, one_mul] at this
    rw [this]; exact E.mul_mem H.zE H.bE
  · rw [H.za, H.aa, one_mul]; exact H.zE
  · rw [← mul_assoc, e, H.aa, one_mul]; exact H.bE

/-- Even powers of `bc`, if `a` maps `cbc` into the block group. -/
lemma conj_even (h1 : a * (c * b * c) * a ∈ E) (j : ℤ) : a * (b * c) ^ (2 * j) * a ∈ E := by
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have h2 : a * (b * c) ^ (2 : ℤ) * a ∈ E := by
    have : a * (b * c) ^ (2 : ℤ) * a = (a * b * a) * (a * (c * b * c) * a) := by
      simp only [← mul_assoc]; rw [H.ra, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two]
      simp only [← mul_assoc]
    rw [this]; exact E.mul_mem (conj_v4 H (by simp [V4])) h1
  have := conj_zpow (i := j) (a := a) (b := (b * c) ^ (2 : ℤ))
  rw [ai, ← zpow_mul] at this
  rw [← this]; exact E.zpow_mem h2 j

/-- The relations in the exceptional case. -/
theorem exceptional (hcv : c * (z * b) = z * b * c) (hz1 : z ≠ 1) (hr : (b * c) ^ 2 ≠ 1)
    (h0 : a * c * a ∉ E) (h1 : a * (c * b * c) * a ∈ E) (h2 : a * c * a * c * a ∈ E) :
    (b * c) ^ 4 = 1 ∧ ((a * c) ^ 3 = 1 ∨ (a * c) ^ 3 * (a * b * a) * (c * b) ^ 2 = 1) := by
  have cE : c ∈ E := by
    have := E.mul_mem H.bE H.rE
    rwa [← mul_assoc, H.bb, one_mul] at this
  have hv : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
  have hva : a * (z * b) * a = b := by rw [← hv]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
  have vv : z * b * (z * b) = 1 := by
    rw [← mul_assoc, H.bz, H.rz, H.bb]
  have hz : z = z * b * b := (H.rb z).symm
  have hvb : z * b * b = b * (z * b) := by rw [H.rb, H.bz, ← mul_assoc, H.bb, one_mul]
  set v := z * b with hvdef
  set p := c * b * c with hp
  have pp : p * p = 1 := by rw [hp]; simp only [← mul_assoc]; rw [H.rc, H.rb, H.cc]
  have cpc : c * p * c = b := by rw [hp]; simp only [← mul_assoc]; rw [H.cc, one_mul, H.rc]
  have hw : (b * c) ^ 2 = b * p := by rw [pow_two, hp]; simp only [← mul_assoc]
  have hpb : p ≠ b := fun h => hr (by rw [hw, h, H.bb])
  have hvp : v * p = p * v := by
    rw [hp]; simp only [← mul_assoc]
    rw [← hcv, mul_assoc c v b, hvb, ← mul_assoc, mul_assoc (c * b) v c, ← hcv, ← mul_assoc]
  -- `v` is central in `E`
  have cen : ∀ x ∈ E, v * x = x * v := by
    intro x hx
    obtain ⟨i, t, ht, rfl⟩ := H.form x hx
    have c1 : Commute v (b * c) := by
      change v * (b * c) = b * c * v
      rw [← mul_assoc, hvb, mul_assoc, ← hcv, ← mul_assoc]
    have c2 : Commute v t := by
      have cb : Commute v b := hvb
      have cz : Commute v z := by
        rw [hz]; exact (Commute.refl v).mul_right cb
      rcases ht with rfl | rfl | rfl | rfl
      exacts [Commute.one_right _, cb, cz, cz.mul_right cb]
    exact (c1.zpow_right i).mul_right c2
  have bp : b * p = p * b := by
    have := cen _ h1
    have h3 := congrArg (fun y => a * y * a) this
    have e1 : a * (v * (a * p * a)) * a = (a * v * a) * p := by
      simp only [← mul_assoc]; rw [H.ra]
    have e2 : a * (a * p * a * v) * a = p * (a * v * a) := by
      simp only [← mul_assoc]; rw [H.aa, one_mul]
    simp only [e1, e2, hva] at h3
    exact h3
  have r4 : (b * c) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hw, pow_two, mul_assoc, ← mul_assoc p, ← bp, mul_assoc b p p, pp,
      mul_one, H.bb]
  refine ⟨r4, ?_⟩
  have ww : (b * c) ^ 2 * (b * c) ^ 2 = 1 := by rw [← pow_add]; exact r4
  -- the elements that `a` maps into `E`
  have form : ∀ x ∈ E, a * x * a ∈ E → ∃ t, V4 b z t ∧ (x = t ∨ x = b * p * t) := by
    intro x hx hx'
    obtain ⟨i, t, ht, rfl⟩ := H.form x hx
    refine ⟨t, ht, ?_⟩
    have e : a * (b * c) ^ i * a ∈ E := by
      have := E.mul_mem hx' (E.inv_mem (conj_v4 H ht))
      rwa [show a * ((b * c) ^ i * t) * a * (a * t * a)⁻¹ = a * (b * c) ^ i * a by
        rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left H.aa]
        simp only [← mul_assoc]; rw [H.ra, mul_inv_cancel_right]] at this
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have : (b * c) ^ (2 * j) = ((b * c) ^ 2) ^ j := by
        rw [zpow_mul, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      rw [this]
      rcases Int.even_or_odd' j with ⟨l, rfl | rfl⟩
      · left; rw [zpow_mul, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two, ww, one_zpow,
          one_mul]
      · right; rw [zpow_add, zpow_mul, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
          pow_two, ww, one_zpow, one_mul, zpow_one, hw]
    · exfalso
      have h3 := conj_even H h1 j
      apply h0
      have h4 := E.mul_mem (E.mul_mem (conj_v4 H (t := b) (by simp [V4])) (E.inv_mem h3)) e
      have ai := inv_eq_of_mul_eq_one_left H.aa
      have : a * b * a * (a * (b * c) ^ (2 * j) * a)⁻¹ * (a * (b * c) ^ (2 * j + 1) * a) = a * c * a := by
        rw [mul_inv_rev, mul_inv_rev, ai, zpow_add, zpow_one]
        simp only [← mul_assoc]
        rw [H.ra, H.ra, inv_mul_cancel_right, H.rb]
      rwa [this] at h4
  set s := (a * c) ^ 3 with hs
  have s1 : s = a * c * a * c * a * c := by rw [hs, pow_succ, pow_two]; simp only [← mul_assoc]
  have s2 : a * s * a = c * a * c * a * c * a := by
    rw [s1]; simp only [← mul_assoc]; rw [H.aa, one_mul]
  have s3 : c * s * c = c * a * c * a * c * a := by
    rw [s1]; simp only [← mul_assoc]; rw [H.rc]
  have s4 : s * (c * a * c * a * c * a) = 1 := by
    rw [s1]; simp only [← mul_assoc]; rw [H.rc, H.ra, H.rc, H.ra, H.rc, H.aa]
  obtain ⟨t, ht, hst⟩ := form s (by rw [s1]; exact E.mul_mem h2 cE) (by
    rw [s2]; have := E.mul_mem cE h2
    simpa only [← mul_assoc] using this)
  have vc : c * v * c = v := by rw [hcv, H.rc]
  have cbc : ∀ x y : G, c * (x * y) * c = (c * x * c) * (c * y * c) := fun x y => by
    simp only [← mul_assoc]; rw [H.rc]
  have ss : s * s = 1 := by
    have bb := H.bb
    have cv := vv
    have k1 : Commute v b := hvb
    have k2 : Commute v p := hvp
    have k3 : Commute b p := bp
    have tt : t * t = 1 ∧ Commute t (b * p) := by
      rcases ht with h | h | h | h <;> rw [h]
      · exact ⟨mul_one _, Commute.one_left _⟩
      · exact ⟨bb, (Commute.refl _).mul_right k3⟩
      · refine ⟨H.zz, ?_⟩
        have : Commute z b := by rw [hz]; exact k1.mul_left (Commute.refl _)
        have h' : Commute z p := by rw [hz]; exact k2.mul_left k3
        exact this.mul_right h'
      · exact ⟨vv, k1.mul_right k2⟩
    rcases hst with e | e
    · rw [e]; exact tt.1
    · rw [e]
      have : b * p * t * (b * p * t) = (b * p) * (b * p) * (t * t) := by
        rw [mul_assoc (b * p) t, ← mul_assoc t, tt.2.eq, mul_assoc (b * p) t t]
        simp only [← mul_assoc]
      rw [this, tt.1, mul_one, ← hw, ww]
  have s5 : c * a * c * a * c * a = s := mul_left_cancel (s4.trans ss.symm)
  have sa : a * s * a = s := s2.trans s5
  have sc : c * s * c = s := s3.trans s5
  have np : ∀ x : G, x * p = x * b → False := fun x h => hpb (mul_left_cancel h)
  have cbc1 : c * b * c = p := rfl
  rcases hst with e | e
  · rcases ht with h | h | h | h
    · left; rw [e, h]
    · exfalso; rw [e, h, cbc1] at sc; exact hpb sc
    · exfalso
      rw [e, h, hz, cbc, vc, cbc1] at sc
      exact hpb (mul_left_cancel sc)
    · exfalso
      rw [e, h, hva] at sa
      have h5 : v = b := sa.symm
      apply hz1; rw [hz, h5, H.bb]
  · rcases ht with h | h | h | h
    · exfalso
      rw [h, mul_one] at e
      -- `a c a = b p c a c`
      have h3 : a * c * a = b * p * (c * a * c) := by
        rw [← e, s1]; simp only [← mul_assoc]; rw [H.rc, H.ra, H.rc]
      have h4 : b * (a * c * a) = a * c * a * b := by
        have h5 := congrArg (fun y => a * y * a) hcv
        have e1 : a * (c * v) * a = a * c * a * (a * v * a) := by
          simp only [← mul_assoc]; rw [H.ra]
        have e2 : a * (v * c) * a = a * v * a * (a * c * a) := by
          simp only [← mul_assoc]; rw [H.ra]
        simp only [e1, e2, hva] at h5
        exact h5.symm
      have h5 : b * (c * a * c) = c * a * c * b := by
        rw [h3] at h4
        have : b * (b * p * (c * a * c)) = b * p * (b * (c * a * c)) := by
          rw [← mul_assoc, ← mul_assoc (b * p) b, mul_assoc b p b, ← bp]
        rw [this, mul_assoc (b * p)] at h4
        exact mul_left_cancel h4
      have h6 : p * a = a * p := by
        have := congrArg (fun y => c * y * c) h5
        simp only [← mul_assoc] at this
        rw [H.rc, H.cc, one_mul] at this
        rw [hp]; simpa only [← mul_assoc] using this
      have h7 : a * b * a = b := by
        rw [e] at sa
        have : a * (b * p) * a = a * b * a * p := by
          simp only [mul_assoc]; rw [h6]
        rw [this] at sa
        exact mul_right_cancel sa
      apply hz1
      rw [hz, ← hv, h7, H.bb]
    · exfalso
      rw [h, bp, H.rb] at e
      rw [e, cpc] at sc; exact hpb sc.symm
    · exfalso
      have e' : s = p * v := by
        rw [e, h, hz, bp, mul_assoc p b, ← mul_assoc b v, ← hvb, mul_assoc v b b, H.bb, mul_one]
      rw [e', cbc, cpc, vc] at sc
      exact hpb (mul_right_cancel sc).symm
    · right
      rw [e, h, hv, mul_assoc (b * p), vv, mul_one, ← hw]
      rw [pow_two, pow_two]; simp only [← mul_assoc]; rw [H.rc, H.rb, H.rc, H.bb]

/-- The block group has at least 16 elements. -/
lemma card_block [Finite G] (hb : b ≠ 1) (hz1 : z ≠ 1) (hzb : z ≠ b) (hm : 4 ≤ orderOf (b * c)) :
    16 ≤ Nat.card E := by
  let τ : Fin 4 → G := ![1, b, z, z * b]
  have ht : ∀ i, V4 b z (τ i) := fun i => by fin_cases i <;> simp [τ, V4]
  have inj : Function.Injective τ := by
    have h1 : z * b ≠ 1 := fun h => hzb (by
      have := congrArg (· * b) h; simpa only [H.rb, one_mul] using this)
    have h2 : z * b ≠ b := fun h => hz1 (by simpa using h)
    have h3 : z * b ≠ z := fun h => hb (by simpa using h)
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [τ, eq_comm]
  let φ : Fin 4 × Fin 4 → E := fun q =>
    ⟨(b * c) ^ (q.1 : ℕ) * τ q.2, E.mul_mem (E.pow_mem H.rE _) (H.v4_mem (ht _))⟩
  have hφ : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    have h : (b * c) ^ (i : ℕ) * τ j = (b * c) ^ (k : ℕ) * τ l := congrArg Subtype.val h
    have h1 : (b * c) ^ ((i : ℤ) - k) = τ l * (τ j)⁻¹ := by
      rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, eq_mul_inv_iff_mul_eq, mul_assoc, h,
        inv_mul_cancel_left]
    have h2 := H.ind _ (by rw [h1]; exact H.v4_mul (ht l) (H.v4_inv (ht j)))
    have h3 : (b * c) ^ (i : ℕ) = (b * c) ^ (k : ℕ) := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one] at h2; exact h2
    have h4 := pow_injOn_Iio_orderOf (Set.mem_Iio.2 (show (i : ℕ) < _ by omega))
      (Set.mem_Iio.2 (show (k : ℕ) < _ by omega)) h3
    rw [h3] at h
    exact Prod.ext (Fin.ext h4) (inj (mul_left_cancel h))
  have := Nat.card_le_card_of_injective φ hφ
  simpa using this

end

/-- **Theorem 5.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4` and
`|bc| ≥ 3`, and let `a * b * a` commute with `c`. Then the Cayley graph for `a, b, c` has a Hamilton
cycle. -/
theorem hamilton_comm [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hcomm : a * b * a * c = c * (a * b * a)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 := fun x hx => by
    rw [← pow_two, ← hx, pow_orderOf_eq_one]
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have aa := sq a ha
  have bb := sq b hb
  have cc := sq c hc
  have hbc' : b ≠ c := fun h => by
    rw [h, cc, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hab' : a ≠ b := fun h => hD (by rw [h]; exact mul_mem (mul_mem bD bD) bD)
  have hac' : a ≠ c := fun h => hD (by rw [h]; exact mul_mem (mul_mem cD bD) cD)
  have ra : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, aa, mul_one]
  have rb : ∀ x : G, x * b * b = x := fun x => by rw [mul_assoc, bb, mul_one]
  have hz1 : (a * b) ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  have hr2 : (b * c) ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h); omega
  have hzv : (a * b) ^ 2 * b = a * b * a := by
    rw [pow_two]; simp only [← mul_assoc]; rw [rb]
  have hzv' : (a * b) ^ 2 = a * b * a * b := by rw [pow_two]; simp only [← mul_assoc]
  have h4 : (a * b) ^ 4 = 1 := by rw [← hab, pow_orderOf_eq_one]
  have hvb : b * (a * b * a) = a * b * a * b := by
    have e : (a * b * a * b) * (a * b * a * b) = 1 := by
      rw [← h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have e2 : (a * b * a * b) * (b * (a * b * a)) = 1 := by
      simp only [← mul_assoc]; rw [rb, ra, rb, aa]
    exact mul_left_cancel (e2.trans e.symm)
  have hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G) := by
    have vv : a * b * a * (a * b * a) = 1 := by simp only [← mul_assoc]; rw [ra, rb, aa]
    have : (a * b) ^ 2 * c * (a * b) ^ 2 = b * c * b := calc
      (a * b) ^ 2 * c * (a * b) ^ 2 = b * (a * b * a * c) * (a * b * a * b) := by
        rw [hzv', ← hvb, mul_assoc b]
      _ = b * c * (a * b * a * (a * b * a)) * b := by rw [hcomm]; simp only [mul_assoc]
      _ = b * c * b := by rw [vv, mul_one]
    rw [this]; exact mul_mem (mul_mem bD cD) bD
  by_cases hev : Even (Subgroup.closure ({b, c, (a * b) ^ 2} : Set G)).index
  · exact hamilton_even a b c ha hb hc hg hab hbc hn hev
  have H := base ha hb hc hab hbc hn hD
  have hcv : c * ((a * b) ^ 2 * b) = (a * b) ^ 2 * b * c := by rw [hzv, hcomm]
  have hzb : (a * b) ^ 2 ≠ b := fun h => ne1 b hb (by
    have h1 := hzv
    rw [h, bb] at h1
    have := congrArg (fun y => a * y * a) h1
    simp only [← mul_assoc] at this
    rw [mul_one, aa, one_mul, ra] at this
    exact this.symm)
  set z := (a * b) ^ 2 with hz
  set E := Blk a b c with hE
  have cE : c ∈ E := Subgroup.subset_closure (by simp)
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hodd : ¬ Even (Fintype.card (G ⧸ E)) := by
    rw [← Nat.card_eq_fintype_card]; exact hev
  obtain ⟨M, hM⟩ := exists_near (blocks_conn H hg) (blocks_trans H) hodd ((1 : G) : G ⧸ E)
  have ai := inv_eq_of_mul_eq_one_left aa
  have ci := inv_eq_of_mul_eq_one_left cc
  have eqa : ∀ x y : G, ((x * a : G) : G ⧸ E) = ((y * a : G) : G ⧸ E) ↔ a * (x⁻¹ * y) * a ∈ E := by
    intro x y
    rw [QuotientGroup.eq, mul_inv_rev, ai]; simp only [mul_assoc]
  have one : ∀ y ∈ E, ((y : G) : G ⧸ E) = ((1 : G) : G ⧸ E) := fun y hy => by
    rw [QuotientGroup.eq, mul_one]; exact E.inv_mem hy
  have ne : ((a : G) : G ⧸ E) ≠ ((1 : G) : G ⧸ E) := by have := H.ne_a 1; rwa [one_mul] at this
  have h1a : ((1 * a : G) : G ⧸ E) = a := by rw [one_mul]
  obtain ⟨w, hw1, hw2⟩ := (hM (a : G ⧸ E)).2.1 fun h => ne ((hM _).2.2.1 h)
  obtain ⟨e, he⟩ : ∃ e, e = a * w := ⟨_, rfl⟩
  have eE : e ∈ E := by
    have := QuotientGroup.eq.1 hw1.symm
    rwa [ai, ← he] at this
  have wa : w = a * e := by rw [he, ← mul_assoc, aa, one_mul]
  -- `a` does not map `c` into `E`
  have h0 : a * c * a ∉ E := by
    intro h
    have all : ∀ x ∈ E, a * x * a ∈ E := by
      intro x hx
      obtain ⟨i, t, ht, rfl⟩ := H.form x hx
      have k1 : a * (b * c) * a ∈ E := by
        have := E.mul_mem (conj_v4 H (t := b) (by simp [V4])) h
        simp only [← mul_assoc] at this; rwa [ra, mul_assoc a b c] at this
      have k2 := conj_zpow (i := i) (a := a) (b := b * c)
      rw [ai] at k2
      have := E.mul_mem (E.zpow_mem k1 i) (conj_v4 H ht)
      rw [k2] at this
      simp only [← mul_assoc] at this ⊢; rwa [ra] at this
    apply ne
    rw [← (hM (a : G ⧸ E)).1, ← hw2, wa, one _ (all e eE), (hM _).2.2.2 rfl]
  -- otherwise some 8-cycle works
  by_contra hno
  have key : ∀ y ∈ E, M ((y * a : G) : G ⧸ E) = ((y * c * a : G) : G ⧸ E) := by
    intro y hy
    by_contra h
    refine hno (ham_of_cell H hcv hbc (blocks_conn H hg) y M (fun v => (hM v).1) (fun v => (hM v).2.1)
      (fun v => by rw [(hM v).2.2, one y hy]) (fun h' => h0 ?_) h (ne1 a ha) (ne1 b hb) (ne1 c hc) hab'
      hac' hbc')
    rw [eqa] at h'
    rwa [inv_mul_cancel_left] at h'
  have h1 : a * (c * b * c) * a ∈ E := by
    have k1 := key 1 E.one_mem
    have k2 := key b H.bE
    have : ((b * a : G) : G ⧸ E) = ((1 * a : G) : G ⧸ E) := by
      rw [eqa, mul_one, inv_eq_of_mul_eq_one_left bb]; exact conj_v4 H (by simp [V4])
    rw [this, k1, one_mul, eqa, ci] at k2
    simp only [← mul_assoc] at k2 ⊢
    exact k2
  have h2 : a * c * a * c * a ∈ E := by
    have k1 := key 1 E.one_mem
    rw [h1a, ← hw2, one_mul] at k1
    have k1 := QuotientGroup.eq.1 k1.symm
    rw [mul_inv_rev, ai, ci, wa] at k1
    simp only [← mul_assoc] at k1
    -- `a c a e a` lies in `E`
    obtain ⟨i, t, ht, h3⟩ := H.form e eE
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · exfalso
      have k3 := E.mul_mem (conj_even H h1 j) (conj_v4 H ht)
      have k4 : a * e * a ∈ E := by
        rw [h3]; simp only [← mul_assoc] at k3 ⊢; rwa [ra] at k3
      have k5 := E.mul_mem k1 (E.inv_mem k4)
      apply H.aE
      have : a * c ∈ E := by
        convert k5 using 1
        rw [mul_inv_rev, mul_inv_rev, ai]; simp only [← mul_assoc]; rw [ra, mul_inv_cancel_right, ra]
      have := E.mul_mem this cE
      rwa [mul_assoc, cc, mul_one] at this
    · have k3 := E.mul_mem (E.mul_mem h1 (conj_even H h1 j)) (conj_v4 H ht)
      have k4 : a * c * e * a ∈ E := by
        rw [h3, add_comm, zpow_add, zpow_one]; simp only [← mul_assoc] at k3 ⊢; rwa [ra, ra] at k3
      have k5 := E.mul_mem k1 (E.inv_mem k4)
      convert k5 using 1
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, ai, ci]; simp only [← mul_assoc]
      rw [ra, mul_inv_cancel_right]
  obtain ⟨r4, h3⟩ := exceptional H hcv hz1 hr2 h0 h1 h2
  have hm : 4 ≤ orderOf (b * c) := by
    have d := orderOf_dvd_of_pow_eq_one r4
    by_contra h
    have : orderOf (b * c) = 3 := by omega
    rw [this] at d; norm_num at d
  have hidx : 3 ≤ E.index := by
    have : Function.Injective (![((1 : G) : G ⧸ E), (a : G), ((c * a : G))] : Fin 3 → G ⧸ E) := by
      have n1 : ((c * a : G) : G ⧸ E) ≠ ((1 : G) : G ⧸ E) := fun h => by
        rw [eq_comm, QuotientGroup.eq, inv_one, one_mul] at h
        have := E.mul_mem cE h
        rw [← mul_assoc, cc, one_mul] at this
        exact H.aE this
      have n2 : ((c * a : G) : G ⧸ E) ≠ (a : G) := fun h => by
        rw [← h1a, eqa, ci, mul_one] at h
        exact h0 h
      intro i j h
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd h ne | exact absurd h.symm ne | exact absurd h n1 | exact absurd h.symm n1
        | exact absurd h n2 | exact absurd h.symm n2
    have := Nat.card_le_card_of_injective _ this
    simpa [Subgroup.index] using this
  have hcard : 48 ≤ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← E.card_mul_index]
    exact Nat.mul_le_mul (card_block H (ne1 b hb) hz1 hzb hm) hidx
  exact hno (cycle_48 ⟨aa, bb, cc, ne1 a ha, ne1 b hb, ne1 c hc, hab', hac', hbc'⟩ hg h4 r4 (by
    rw [pow_two, ← mul_assoc, mul_assoc (a * b * a) c, ← hcomm]
    simp only [← mul_assoc]; rw [ra, rb, aa, one_mul, cc]) h3 hcard)

end PairLine
#print axioms PairLine.hamilton_comm
