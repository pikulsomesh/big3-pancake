import FlipsK.Count
import FlipsK.Stacks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The theorem: flips `n`, `n - 1` and `k`
-/

namespace FlipsK
open Equiv

/-! ## One cycle for each component -/

theorem cycle_of_involutions {X : Type*} [Finite X] (G : SimpleGraph X) (a b : X → X)
    (ha : Function.Involutive a) (hb : Function.Involutive b) (ga : ∀ x, G.Adj x (a x)) (gb : ∀ x, G.Adj x (b x))
    (hab : ∀ x, a x ≠ b x) (hG : ∀ x y, G.Adj x y → Conn (Rn a b) x y) (x : X) :
    ∃ w : G.Walk x x, w.IsCycle ∧ ∀ y, G.Reachable x y → y ∈ w.support := by
  classical
  have := Fintype.ofFinite X
  let V := {y : X // Conn (Rn a b) x y}
  let a' : V → V := fun y => ⟨a y.1, y.2.trans (.of (.inl rfl))⟩
  let b' : V → V := fun y => ⟨b y.1, y.2.trans (.of (.inr rfl))⟩
  have lift : ∀ y z, Conn (Rn a b) y z → ∀ (hy : Conn (Rn a b) x y) (hz : Conn (Rn a b) x z),
      Relation.EqvGen (fun u v : V => v = a' u ∨ v = b' u) ⟨y, hy⟩ ⟨z, hz⟩ := by
    intro y z h
    induction h with
    | rel y z h => intro hy hz; exact .rel _ _ (h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h)
    | refl y => intro _ _; exact .refl _
    | symm y z _ ih => intro hy hz; exact .symm _ _ (ih hz hy)
    | trans y u z h1 _ ih1 ih2 => intro hy hz; exact .trans _ _ _ (ih1 hy (hy.trans h1)) (ih2 (hy.trans h1) hz)
  let x' : V := ⟨x, .rfl'⟩
  have h3 : 3 ≤ Fintype.card V := by
    rw [← Nat.lt_iff_add_one_le, Fintype.two_lt_card_iff]
    exact ⟨x', a' x', b' x', fun h => (ga x).ne (congrArg Subtype.val h), fun h => (gb x).ne (congrArg Subtype.val h),
      fun h => hab x (congrArg Subtype.val h)⟩
  obtain ⟨p, w, hw⟩ := ham_of_involutions (G.comap (Subtype.val : V → X)) a' b' (fun y => Subtype.ext (ha y.1))
    (fun y => Subtype.ext (hb y.1)) (fun y => ga y.1) (fun y => gb y.1) (fun y z => lift _ _ (y.2.symm.trans z.2) y.2 z.2)
    x' h3
  let f : G.comap (Subtype.val : V → X) →g G := ⟨Subtype.val, fun h => h⟩
  have hc : (w.map f).IsCycle := hw.isCycle.map Subtype.val_injective
  have hmem : ∀ y, Conn (Rn a b) x y → y ∈ (w.map f).support := by
    intro y hy
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.2 ⟨⟨y, hy⟩, hw.mem_support _, rfl⟩
  have hx := hmem x .rfl'
  refine ⟨(w.map f).rotate x hx, hc.rotate hx, fun y hy => ?_⟩
  have key : ∀ {u v : X}, G.Walk u v → Conn (Rn a b) u v := by
    intro u v q
    induction q with
    | nil => exact .rfl'
    | cons h _ ih => exact (hG _ _ h).trans ih
  obtain ⟨q⟩ := hy
  exact (SimpleGraph.Walk.mem_support_rotate_iff _ _ _).2 (hmem y (key q))

/-! ## Numbers -/

theorem core {n : ℕ} [NeZero n] (c : P n) (k L : ℕ) (hc : c * c = 1) (h1 : c ≠ 1) (hs : ∀ i, c i ≠ i → i.val < k)
    (hL : n ≤ 2 ^ L) (hk : k * (79 + 3 * L) ≤ n) : ∃ Q, Good c Q ∧ ∀ v, Cq c Q v (v * c) ∧ Cq c Q v (v * rn) := by
  obtain ⟨t, ht⟩ : ∃ t, c t ≠ t := by
    by_contra h
    push Not at h
    exact h1 (Equiv.ext h)
  obtain ⟨m, hm1, hm2⟩ : ∃ m, L + 19 ≤ 2 * m ∧ 2 * m ≤ L + 20 := ⟨(L + 20) / 2, by omega, by omega⟩
  have S : Setup c k t (31 + 4 * m + L) := ⟨hc, hs, ht, (Nat.mul_le_mul_left k (by omega)).trans hk⟩
  obtain ⟨f, h, C⟩ := S.exists_choice (m := m) (by omega)
    (calc 2 ^ 19 * n ≤ 2 ^ 19 * 2 ^ L := Nat.mul_le_mul_left _ hL
      _ = 2 ^ (19 + L) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega))
    (calc 2 ^ 18 * n * 2 ^ (2 * m) ≤ 2 ^ 18 * 2 ^ L * 2 ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
      _ = 2 ^ (18 + L + 2 * m) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (31 + 4 * m + L - (13 + 2 * m)) := Nat.pow_le_pow_right (by norm_num) (by omega))
  exact S.all_joined (by omega) C

/-- `n ≥ 110 k log₂ k` leaves room for all the blocks. -/
theorem room {n k : ℕ} (hk : 2 ≤ k) (h : 110 * (k : ℝ) * (Real.log k / Real.log 2) ≤ n) :
    ∃ L, n ≤ 2 ^ L ∧ k * (79 + 3 * L) ≤ n := by
  refine ⟨Nat.clog 2 n, Nat.le_pow_clog (by norm_num) n, ?_⟩
  set L := Nat.clog 2 n with hL
  by_contra hc
  push Not at hc
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : 1 ≤ Real.log k / Real.log 2 := by
    rw [le_div_iff₀ l2, one_mul]; exact Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hc' : (n : ℝ) < k * (79 + 3 * L) := by exact_mod_cast hc
  have h1 : 110 * (Real.log k / Real.log 2) < 79 + 3 * L := by
    have : (k : ℝ) * (110 * (Real.log k / Real.log 2)) < k * (79 + 3 * L) := by linarith
    exact lt_of_mul_lt_mul_left this hk0.le
  have hL11 : 11 ≤ L := by
    have : (110 : ℝ) < 79 + 3 * L := by linarith
    have : 110 < 79 + 3 * L := by exact_mod_cast this
    omega
  -- `k ^ 110 < 2 ^ (79 + 3 L)`
  have h2 : k ^ 110 < 2 ^ (79 + 3 * L) := by
    have h3 : 110 * Real.log k < (79 + 3 * L) * Real.log 2 := by
      have := mul_lt_mul_of_pos_right h1 l2
      rwa [mul_assoc, div_mul_cancel₀ _ l2.ne'] at this
    have h4 : Real.log ((k : ℝ) ^ 110) < Real.log ((2 : ℝ) ^ (79 + 3 * L)) := by
      rw [Real.log_pow, Real.log_pow]; push_cast; exact h3
    have h5 := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h4
    exact_mod_cast h5
  have h3 : 2 ^ (L - 1) < k * (79 + 3 * L) := by
    refine lt_trans ?_ hc
    exact Nat.pow_lt_of_lt_clog (by omega)
  have h4 : ∀ l, 11 ≤ l → (79 + 3 * l) ^ 2 ≤ 2 ^ (l + 3) := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih => rw [show l + 1 + 3 = l + 3 + 1 by ring, pow_succ 2]; nlinarith
  have h5 : (2 ^ (L - 1)) ^ 110 < 2 ^ (79 + 3 * L) * 2 ^ ((L + 3) * 55) :=
    calc (2 ^ (L - 1)) ^ 110 < (k * (79 + 3 * L)) ^ 110 := Nat.pow_lt_pow_left h3 (by norm_num)
      _ = k ^ 110 * ((79 + 3 * L) ^ 2) ^ 55 := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ (79 + 3 * L) * (2 ^ (L + 3)) ^ 55 := Nat.mul_le_mul h2.le (Nat.pow_le_pow_left (h4 L hL11) 55)
      _ = _ := by rw [← pow_mul]
  rw [← pow_mul, ← pow_add] at h5
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h5
  omega

/-! ## Places as elements of `ZMod n` -/

/-- the graph of `moveGraph`, with places in `ZMod n` -/
def zGraph {n : ℕ} [NeZero n] (c : P n) : SimpleGraph (P n) :=
  SimpleGraph.fromRel fun v w => w = v * rn ∨ w = v * rm ∨ w = v * c

theorem z_component {n : ℕ} [NeZero n] (c : P n) (k L : ℕ) (hc : c * c = 1) (h1 : c ≠ 1) (hs : ∀ i, c i ≠ i → i.val < k)
    (hL : n ≤ 2 ^ L) (hkL : k * (79 + 3 * L) ≤ n) (v : P n) :
    ∃ w : (zGraph c).Walk v v, w.IsCycle ∧ ∀ u, (zGraph c).Reachable v u → u ∈ w.support := by
  obtain ⟨Q, hQ, hall⟩ := core c k L hc h1 hs hL hkL
  obtain ⟨t, ht⟩ : ∃ t, c t ≠ t := by
    by_contra h
    push Not at h
    exact h1 (Equiv.ext h)
  have S : Setup c k t 0 := ⟨hc, hs, ht, (Nat.mul_le_mul_left k (by omega)).trans hkL⟩
  have hn := S.mul_le (j := 8) (by omega)
  have hk2 := S.k2
  have hv2 : (-2 : ZMod n).val = n - 2 := by
    rw [show (-2 : ZMod n) = -1 - 1 by ring, sub_val, S.val_neg_one, S.val_one]; split <;> omega
  have adj : ∀ u w : P n, w ≠ u → (w = u * rn ∨ w = u * rm ∨ w = u * c) → (zGraph c).Adj u w := by
    intro u w hne h
    rw [zGraph, SimpleGraph.fromRel_adj]; exact ⟨hne.symm, .inl h⟩
  refine cycle_of_involutions (zGraph c) (fun v => v * rm) (bS c Q) S.rm_invol (S.bS_invol hQ)
    (fun x => adj _ _ (S.rm_ne x) (.inr (.inl rfl))) (fun x => adj _ _ (S.bS_ne Q x) ?_) (fun x h => ?_)
    (fun x y h => ?_) v
  · by_cases h : x ∈ Q
    · rw [bS_in h]; exact .inr (.inr rfl)
    · rw [bS_out h]; exact .inl rfl
  · beta_reduce at h
    by_cases hx : x ∈ Q
    · rw [bS_in hx] at h
      have h3 := congrArg (fun f : P n => f (-2)) (mul_left_cancel h)
      have h4 : c (-2) = -2 := by
        by_contra h5
        have := hs _ h5; omega
      simp only [rm_apply, h4, sub_self] at h3
      rw [← h3, ZMod.val_zero] at hv2; omega
    · rw [bS_out hx] at h
      have h3 := congrArg (fun f : P n => f 0) (mul_left_cancel h)
      simp only [rm_apply, rn_apply, sub_zero] at h3
      have h5 := congrArg ZMod.val h3
      rw [hv2, S.val_neg_one] at h5; omega
  · rw [zGraph, SimpleGraph.fromRel_adj] at h
    have one : ∀ u w : P n, (w = u * rn ∨ w = u * rm ∨ w = u * c) → Cq c Q u w := by
      rintro u w (rfl | rfl | rfl)
      · exact (hall u).2
      · exact .of (.inl rfl)
      · exact (hall u).1
    exact h.2.elim (one x y) fun h => (one y x h).symm

/-- places from `0` to `n - 1`, as elements of `ZMod n` -/
def plc (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.1 : ZMod n)
  invFun p := ⟨p.val, ZMod.val_lt p⟩
  left_inv i := Fin.ext (val_nat i.2)
  right_inv p := ZMod.natCast_zmod_val p

theorem plc_val {n : ℕ} [NeZero n] (i : Fin n) : (plc n i).val = i.1 := val_nat i.2

theorem plc_rev {n k : ℕ} [NeZero n] (hk : k ≤ n) {σ : P n} (h : ∀ p, (σ p).val = if p.val < k then k - 1 - p.val else p.val) :
    (plc n).permCongrHom (topRev n k) = σ := by
  refine Equiv.ext fun p => ZMod.val_injective n ?_
  obtain ⟨i, rfl⟩ := (plc n).surjective p
  rw [h, plc_val]
  show (plc n (topRev n k ((plc n).symm (plc n i)))).val = _
  rw [Equiv.symm_apply_apply, plc_val, topRev_val hk]

/-- the two pictures of the graph are the same -/
def zIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (c : Perm (Fin n)) : moveGraph n c ≃g zGraph ((plc n).permCongrHom c) where
  toEquiv := (plc n).permCongrHom.toEquiv
  map_rel_iff' := by
    intro v w
    have v1 : (1 : ZMod n).val = 1 := by have := val_nat (n := n) (G := 1) (by omega); simpa using this
    have v2 : (-1 : ZMod n).val = n - 1 := by
      rw [show (-1 : ZMod n) = 0 - 1 by ring, sub_val, ZMod.val_zero, v1]; split <;> omega
    have v3 : (-2 : ZMod n).val = n - 2 := by
      rw [show (-2 : ZMod n) = -1 - 1 by ring, sub_val, v2, v1]; split <;> omega
    have e1 : (plc n).permCongrHom (topRev n n) = rn := plc_rev le_rfl fun p => by
      have := ZMod.val_lt p
      rw [rn_apply, sub_val, v2, ite_eq_left (by omega), ite_eq_left (by omega)]
    have e2 : (plc n).permCongrHom (topRev n (n - 1)) = rm := plc_rev (by omega) fun p => by
      have := ZMod.val_lt p
      rw [rm_apply, sub_val, v3]; split <;> split <;> omega
    simp only [zGraph, moveGraph, SimpleGraph.fromRel_adj, ← e1, ← e2, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      ← map_mul, (plc n).permCongrHom.injective.eq_iff, ne_eq]

/-! ## The theorems -/

/-- **Theorem.** Let `c` be a rearrangement of the first `k` places, not the identity, with `c * c = 1`, and let
`n ≥ 110 k log₂ k`. Then every connected component of the graph with the moves "reverse all places", "reverse all
places but the last" and `c` has a Hamilton cycle: through every stack `v` there is a cycle that passes all stacks
that can be reached from `v`. -/
theorem flips_component {n k : ℕ} (hk : 2 ≤ k) (hn : 110 * (k : ℝ) * (Real.log k / Real.log 2) ≤ n)
    (c : Perm (Fin n)) (hc : c * c = 1) (h1 : c ≠ 1) (hs : ∀ i : Fin n, k ≤ i.1 → c i = i) (v : Perm (Fin n)) :
    ∃ w : (moveGraph n c).Walk v v, w.IsCycle ∧ ∀ u, (moveGraph n c).Reachable v u → u ∈ w.support := by
  obtain ⟨L, hL, hkL⟩ := room hk hn
  have h2k : k * 3 ≤ n := (Nat.mul_le_mul_left k (by omega)).trans hkL
  have : NeZero n := ⟨by omega⟩
  let φ := zIso (by omega) c
  have hs' : ∀ p, (plc n).permCongrHom c p ≠ p → p.val < k := by
    intro p hp
    obtain ⟨i, rfl⟩ := (plc n).surjective p
    by_contra h
    rw [plc_val] at h
    refine hp ?_
    show plc n (c ((plc n).symm (plc n i))) = _
    rw [Equiv.symm_apply_apply, hs i (by omega)]
  obtain ⟨w, hw, hall⟩ := z_component ((plc n).permCongrHom c) k L (by rw [← map_mul, hc, map_one])
    (fun h => h1 ((plc n).permCongrHom.injective (h.trans (map_one _).symm))) hs' hL hkL (φ v)
  refine ⟨(w.map φ.symm.toHom).copy (φ.symm_apply_apply v) (φ.symm_apply_apply v), ?_, fun u hu => ?_⟩
  · rw [SimpleGraph.Walk.isCycle_copy]; exact hw.map φ.symm.injective
  · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
    exact List.mem_map.2 ⟨φ u, hall _ (hu.map φ.toHom), φ.symm_apply_apply u⟩

/-- **Theorem.** Let `k ≥ 2` and `n ≥ 110 k log₂ k`. If the flips of the top `n`, `n - 1` and `k` pancakes reach
every stack of `n` pancakes, then all stacks can be listed once each, in a circle, with every step one of these
three flips. -/
theorem flips_k_hamiltonian {n k : ℕ} (hk : 2 ≤ k) (hn : 110 * (k : ℝ) * (Real.log k / Real.log 2) ≤ n)
    (hconn : (flipGraph n k).Connected) : ∃ p, ∃ w : (flipGraph n k).Walk p p, w.IsHamiltonianCycle := by
  obtain ⟨L, hL, hkL⟩ := room hk hn
  have h2k : k * 3 ≤ n := (Nat.mul_le_mul_left k (by omega)).trans hkL
  have hkn : k ≤ n := by omega
  have hinv : topRev n k * topRev n k = 1 := by
    refine Equiv.ext fun i => Fin.ext ?_
    rw [Perm.mul_apply, topRev_val hkn, topRev_val hkn, Perm.one_apply]
    by_cases h : i.1 < k
    · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h, ite_eq_right h]
  have hne : topRev n k ≠ 1 := by
    intro h
    have := congrArg (fun f : Perm (Fin n) => (f ⟨0, by omega⟩).1) h
    simp only [topRev_val hkn, Perm.one_apply] at this
    rw [ite_eq_left (by omega)] at this; omega
  obtain ⟨w, hw, hall⟩ := flips_component hk hn (topRev n k) hinv hne
    (fun i hi => Fin.ext (by rw [topRev_val hkn, ite_eq_right (by omega)])) 1
  let φ := moveIso hkn
  have hconn' : (moveGraph n (topRev n k)).Connected := φ.connected_iff.2 hconn
  classical
  refine ⟨_, w.map φ.toHom, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨hw.map φ.injective, fun p => ?_⟩
  rw [SimpleGraph.Walk.support_map]
  exact List.mem_map.2 ⟨φ.symm p, hall _ (hconn'.preconnected _ _), φ.apply_symm_apply p⟩

/-- The bound of `../PROOF.md`. -/
theorem flips_k_hamiltonian' {n k : ℕ} (hk : 2 ≤ k) (hn : 1000 * (k : ℝ) ^ 2 * (Real.log k / Real.log 2) ≤ n)
    (hconn : (flipGraph n k).Connected) : ∃ p, ∃ w : (flipGraph n k).Walk p p, w.IsHamiltonianCycle := by
  refine flips_k_hamiltonian hk (le_trans ?_ hn) hconn
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h2 : 0 ≤ Real.log k / Real.log 2 := div_nonneg (Real.log_nonneg h1) (Real.log_nonneg (by norm_num))
  exact mul_le_mul_of_nonneg_right (by nlinarith) h2

end FlipsK
