import PairLine.Arms
import PairLine.Forest
import PairLine.Build
import PairLine.Main

/-! A ring of blocks. If the number of blocks is odd, there are a matching that misses one block `r` and an
odd ring through `r` whose other blocks are matched with each other. The octagons along the ring are
switched, and trees that contain the matching are attached to it. The result is one cycle if every
relation between `a, b, c` has an even number of letters `b, c`. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

section Graph
universe v
variable {V : Type v} [Fintype V] {Γ : SimpleGraph V}

/-- A matching that misses only `r`, and an odd ring through `r` that it maps to itself. -/
theorem exists_ring (hc : Γ.Connected) (htr : ∀ u v, ∃ φ : Γ ≃g Γ, φ u = v)
    (hodd : ¬ Even (Fintype.card V)) {r w : V} (hrw : Γ.Adj r w) :
    ∃ (M : V → V) (s : ℕ) (v : ℕ → V), (∀ v, M (M v) = v ∧ (M v ≠ v → Γ.Adj v (M v)) ∧ (M v = v ↔ v = r)) ∧
      1 ≤ s ∧ v 0 = r ∧ (∀ i, i < 2 * s → Γ.Adj (v i) (v (i + 1))) ∧ Γ.Adj (v (2 * s)) r ∧
      (∀ i j, i ≤ 2 * s → j ≤ 2 * s → v i = v j → i = j) ∧ ∀ i, i ≤ 2 * s → ∃ j, j ≤ 2 * s ∧ M (v i) = v j := by
  obtain ⟨M, hM⟩ := exists_near hc htr hodd r
  obtain ⟨N, hN⟩ := exists_near hc htr hodd w
  have MM := fun v => (hM v).1
  have NN := fun v => (hN v).1
  let m : Equiv.Perm V := ⟨M, M, MM, MM⟩
  let n : Equiv.Perm V := ⟨N, N, NN, NN⟩
  have mm : m * m = 1 := by ext v; exact MM v
  have nn : n * n = 1 := by ext v; exact NN v
  set σ := m * n with hσ
  have mr : m r = r := (hM r).2.2.2 rfl
  have mi : m⁻¹ = m := inv_eq_of_mul_eq_one_left mm
  have ni : n⁻¹ = n := inv_eq_of_mul_eq_one_left nn
  have cj : m * σ * m⁻¹ = σ⁻¹ := by
    rw [hσ, mul_inv_rev, mi, ni, ← mul_assoc, mm, one_mul]
  have mz : ∀ i : ℤ, m ((σ ^ i) r) = (σ ^ (-i)) r := fun i => by
    have h1 : m * σ ^ i * m⁻¹ = σ ^ (-i) := by rw [← conj_zpow, cj, inv_zpow, zpow_neg]
    have := congrArg (fun e : Equiv.Perm V => e r) h1
    simp only [Equiv.Perm.mul_apply, mi, mr] at this
    exact this
  have nz : ∀ i : ℤ, n ((σ ^ i) r) = (σ ^ (-i - 1)) r := fun i => by
    have h1 : n = m * σ := by rw [hσ, ← mul_assoc, mm, one_mul]
    have h2 : n ((σ ^ i) r) = m ((σ ^ (i + 1)) r) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, Equiv.Perm.mul_apply]
    rw [h2, mz]; congr 2; ring
  -- the length of the orbit
  set L := Function.minimalPeriod σ r with hL
  have L0 : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts
    ((Function.Injective.mem_periodicPts σ.injective) r)
  have eqv : ∀ i j : ℤ, (σ ^ i) r = (σ ^ j) r ↔ (L : ℤ) ∣ j - i := fun i j => by
    have h1 : (σ ^ i) r = (σ ^ j) r ↔ (σ ^ (j - i)) r = r := by
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq, eq_comm]
    rw [h1]
    exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := r)
  have sr : ∀ i : ℤ, (L : ℤ) ∣ i ↔ (σ ^ i) r = r := fun i => by
    have := eqv 0 i
    rw [zpow_zero, Equiv.Perm.one_apply, sub_zero] at this
    rw [← this, eq_comm]
  obtain ⟨s, hs⟩ : ∃ s, L = 2 * s + 1 := by
    by_contra h
    obtain ⟨l, hl⟩ : ∃ l, L = 2 * l := ⟨L / 2, by
      by_contra h'; exact h ⟨L / 2, by omega⟩⟩
    have h1 : m ((σ ^ (l : ℤ)) r) = (σ ^ (l : ℤ)) r := by
      rw [mz, eqv]; exact ⟨1, by rw [hl]; push_cast; ring⟩
    have h2 := (sr l).2 ((hM _).2.2.1 h1)
    have := Int.le_of_dvd (by omega) h2
    omega
  have sw : (σ ^ (s : ℤ)) r = w := by
    refine (hN _).2.2.1 ?_
    change n _ = _
    rw [nz, eqv]; exact ⟨1, by rw [hs]; push_cast; ring⟩
  have s1 : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    rw [this] at sw
    exact hrw.ne sw
  let e : ℕ → ℤ := fun i => if i % 2 = 0 then i / 2 else - (i / 2 : ℕ) - 1
  have fixr : ∀ i : ℤ, ¬ (L : ℤ) ∣ i → M ((σ ^ i) r) ≠ (σ ^ i) r := fun i hi h =>
    hi ((sr i).2 ((hM _).2.2.1 h))
  have nd : ∀ k : ℤ, k ≠ 0 → -L < k → k < L → ¬ (L : ℤ) ∣ k := fun k h0 h1 h2 h => by
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · have := Int.le_of_dvd (by omega) ((dvd_neg).2 h); omega
    · have := Int.le_of_dvd h3 h; omega
  have ev : ∀ i, i % 2 = 0 → e i = (i / 2 : ℕ) := fun i h => by simp only [e, if_pos h]; push_cast; rfl
  have od : ∀ i, i % 2 = 1 → e i = - (i / 2 : ℕ) - 1 := fun i h => by
    simp only [e, if_neg (show ¬ i % 2 = 0 by omega)]
  refine ⟨M, s, fun i => (σ ^ e i) r, hM, s1, by simp [e], fun i hi => ?_, ?_, fun i j hi hj h => ?_,
    fun i hi => ?_⟩
  · change Γ.Adj ((σ ^ e i) r) ((σ ^ e (i + 1)) r)
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h1 : (σ ^ e (i + 1)) r = N ((σ ^ e i) r) := by
        change _ = n _
        rw [nz, od _ (by omega), ev _ h]; congr 3; omega
      rw [h1]
      refine (hN _).2.1 fun h2 => ?_
      have h3 := (hN _).2.2.1 h2
      rw [← sw, eqv, ev _ h] at h3
      exact nd _ (by omega) (by omega) (by omega) h3
    · have h1 : (σ ^ e (i + 1)) r = M ((σ ^ e i) r) := by
        change _ = m _
        rw [mz, ev _ (by omega), od _ h]; congr 2; omega
      rw [h1]
      exact (hM _).2.1 (fixr _ (by rw [od _ h]; exact nd _ (by omega) (by omega) (by omega)))
  · change Γ.Adj ((σ ^ e (2 * s)) r) r
    rw [ev _ (by omega), show 2 * s / 2 = s by omega, sw]; exact hrw.symm
  · have h := (eqv _ _).1 h
    by_contra hij
    revert h
    rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
      [rw [ev _ h1, ev _ h2]; rw [ev _ h1, od _ h2]; rw [od _ h1, ev _ h2]; rw [od _ h1, od _ h2]] <;>
      exact nd _ (by omega) (by omega) (by omega)
  · change ∃ j, j ≤ 2 * s ∧ m _ = _
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · by_cases h0 : i = 0
      · refine ⟨0, by omega, ?_⟩
        subst h0
        rw [mz, ev _ h]; simp
      · refine ⟨i - 1, by omega, ?_⟩
        rw [mz, ev _ h, od _ (by omega)]; congr 2; omega
    · refine ⟨i + 1, by omega, ?_⟩
      rw [mz, od _ h, ev _ (by omega)]; congr 2; omega

end Graph

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

namespace Arms
variable (P : Arms a b z E) (H : Base a b c z E)
include H

/-- **The 2-factor with more switched octagons in `W`.** `X` is the union of these octagons. -/
theorem ham_more [Fintype G] (X : Set G) (hXa : ∀ y ∈ X, y * a ∈ X) (hXb : ∀ y ∈ X, y * b ∈ X)
    (hXW : ∀ y ∈ X, (y : G ⧸ E) ∈ P.W)
    (hW : ∀ f : G → Prop, P.Inv c f → (∀ x : G, f (x * c) = f x) → (∀ x ∈ X, f (x * a) = f x) →
      (∀ x : G, ¬ P.Sw x → x ∉ X → f (x * b) = f x) → ∃ u, ∀ x : G, (x : G ⧸ E) ∈ P.W → f x = u)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  let F : SimpleGraph G :=
    { Adj := fun u v => (v = u * a ∧ (P.Sw u ∨ u ∈ X)) ∨ v = u * c ∨ (v = u * b ∧ ¬ (P.Sw u ∨ u ∈ X))
      symm := ⟨by
        rintro u v (⟨rfl, h⟩ | rfl | ⟨rfl, h⟩)
        · exact Or.inl ⟨(H.ra u).symm, h.imp (P.sw_a H) (hXa _)⟩
        · exact Or.inr (Or.inl (H.rc u).symm)
        · refine Or.inr (Or.inr ⟨(H.rb u).symm, fun h' => h ?_⟩)
          have := h'.imp (P.sw_v4 H (t := b) (by simp [V4])) (hXb _)
          rwa [H.rb] at this⟩
      loopless := ⟨fun u h => by
        have n1 : u ≠ u * a := fun h => ha (by simpa using h.symm)
        have n2 : u ≠ u * b := fun h => hb (by simpa using h.symm)
        have n3 : u ≠ u * c := fun h => hc (by simpa using h.symm)
        tauto⟩ }
  have ncard : ∀ (u x y : G), x ≠ y → ({u * x, u * y} : Set G).ncard = 2 := fun u x y h =>
    Set.ncard_pair fun h' => h (mul_left_cancel h')
  have nb : ∀ u v : G, F.Adj u v ↔ (v = u * a ∧ (P.Sw u ∨ u ∈ X)) ∨ v = u * c ∨
    (v = u * b ∧ ¬ (P.Sw u ∨ u ∈ X)) := fun u v => Iff.rfl
  refine ham_of_factor F _ ?_ ?_ ?_
  · intro u v h
    refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨h.ne, ?_⟩
    have : v = u * a ∨ v = u * b ∨ v = u * c := by have := (nb u v).1 h; tauto
    rcases this with h | h | h
    exacts [⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩, ⟨c, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases h : P.Sw u ∨ u ∈ X
    · have : F.neighborSet u = {u * a, u * c} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, nb, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [this, ncard u a c hac]
    · have : F.neighborSet u = {u * c, u * b} := by
        ext v; simp only [SimpleGraph.mem_neighborSet, nb, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [this, ncard u c b hbc.symm]
  · intro v
    have step : ∀ u w, F.Adj u w → F.Reachable 1 w = F.Reachable 1 u := by
      intro u w h
      exact propext ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
    have inv : P.Inv c (fun u => F.Reachable 1 u) :=
      ⟨fun x _ => step _ _ (Or.inr (Or.inl rfl)), fun x _ ht => step _ _ (Or.inl ⟨rfl, Or.inl ht⟩),
        fun x hx ht => step _ _ (Or.inr (Or.inr ⟨rfl, fun h => h.elim ht fun h => hx (hXW x h)⟩))⟩
    obtain ⟨u, hu⟩ := hW _ inv (fun x => step _ _ (Or.inr (Or.inl rfl)))
      (fun x hx => step _ _ (Or.inl ⟨rfl, Or.inr hx⟩))
      (fun x h1 h2 => step _ _ (Or.inr (Or.inr ⟨rfl, fun h => h.elim h1 h2⟩)))
    have h1 := P.down H inv (orderOf_pos _) u hu 1
    have h2 := P.down H inv (orderOf_pos _) u hu v
    exact (h2.trans h1.symm).mpr (SimpleGraph.Reachable.refl _)

end Arms

section
variable (H : Base a b c z E)
include H

/-- `a` normalizes the four-group. -/
lemma v4_a {t : G} (h : V4 b z t) : V4 b z (a * t * a) := by
  have h1 : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
  rcases h with h | h | h | h <;> rw [h]
  · left; rw [mul_one, H.aa]
  · right; right; right; exact h1
  · right; right; left; rw [H.za, H.aa, one_mul]
  · right; left; rw [← h1]; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]

lemma v4_pow {t : G} (h : V4 b z t) (i : ℕ) : V4 b z (a ^ i * t * (a ^ i)⁻¹) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have := v4_a H ih
    have ai := inv_eq_of_mul_eq_one_left H.aa
    rwa [pow_succ', mul_inv_rev, ai, show a * a ^ i * t * ((a ^ i)⁻¹ * a) = a * (a ^ i * t * (a ^ i)⁻¹) * a by
      simp only [mul_assoc]]

/-- **The ring of blocks.** `χ` is `1` at `a` and `-1` at `b` and `c`. -/
theorem ham_of_ring [Fintype G] (χ : G →* ℤˣ) (χa : χ a = 1) (χb : χ b = -1) (χc : χ c = -1)
    (hconn : (blocks a E H.aa H.aE).Connected) (hodd : ¬ Even E.index)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hm0 : 0 < orderOf (b * c) := orderOf_pos _
  have ai := inv_eq_of_mul_eq_one_left H.aa
  have χz : χ z = 1 := by rw [H.hz]; simp [χa, χb]
  have χr : ∀ i : ℤ, χ ((b * c) ^ i) = 1 := fun i => by rw [map_zpow, map_mul, χb, χc]; simp
  obtain ⟨M, s, v, hM, s1, v0, vadj, vlast, vinj, vM⟩ := exists_ring hconn (blocks_trans H)
    (by rw [← Nat.card_eq_fintype_card]; exact hodd) (r := ((1 : G) : G ⧸ E)) (w := ((1 * a : G) : G ⧸ E))
    ⟨1, rfl, rfl⟩
  set n := 2 * s + 1 with hn
  let nx : ℕ → ℕ := fun i => if i + 1 = n then 0 else i + 1
  have nx1 : ∀ i, i + 1 = n → nx i = 0 := fun i h => by simp only [nx, if_pos h]
  have nx2 : ∀ i, i + 1 ≠ n → nx i = i + 1 := fun i h => by simp only [nx, if_neg h]
  have nxl : ∀ i, i < n → nx i < n := fun i h => by
    by_cases h' : i + 1 = n
    · rw [nx1 i h']; omega
    · rw [nx2 i h']; omega
  have ey : ∀ i, ∃ y : G, i < n → (y : G ⧸ E) = v i ∧ ((y * a : G) : G ⧸ E) = v (nx i) := by
    intro i
    by_cases h : i < n
    · by_cases h' : i + 1 = n
      · obtain ⟨y, hy⟩ := vlast
        rw [show 2 * s = i by omega] at hy
        exact ⟨y, fun _ => ⟨hy.1, by rw [nx1 i h', v0, hy.2]⟩⟩
      · obtain ⟨y, hy⟩ := vadj i (by omega)
        exact ⟨y, fun _ => ⟨hy.1, by rw [nx2 i h', hy.2]⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose y hy using ey
  have inj : ∀ i j, i < n → j < n → v i = v j → i = j := fun i j hi hj => vinj i j (by omega) (by omega)
  set W : Finset (G ⧸ E) := (Finset.range n).image v with hW
  have mW : ∀ u, u ∈ W ↔ ∃ i, i < n ∧ v i = u := fun u => by simp [hW]
  obtain ⟨par, rk, hp⟩ := exists_forest hconn W ⟨v 0, (mW _).2 ⟨0, by omega, rfl⟩⟩ M
    (fun v => (hM v).1) (fun v => (hM v).2.1)
    (fun u hu h => hu ((mW u).2 ⟨0, by omega, by rw [v0]; exact ((hM u).2.2.1 h).symm⟩))
  have hrep : ∀ u, ∃ y : G, u ∉ W → (y : G ⧸ E) = u ∧ ((y * a : G) : G ⧸ E) = par u := by
    intro u
    by_cases h : u ∉ W
    · obtain ⟨y, hy⟩ := (hp u h).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  let P : Arms a b z E :=
    { W := {u | u ∈ W}
      M := M
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      rep1 := fun v h1 => (hrep v h1).1
      rep2 := fun v h1 => (hrep v h1).2
      rkl := fun v h1 => (hp v h1).2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      MM := fun v => (hM v).1
      sp := fun v h1 => (hp v h1).2.2 }
  have PW : ∀ u, u ∈ P.W ↔ ∃ i, i < n ∧ v i = u := mW
  let X : Set G := {x | ∃ i, i < n ∧ ∃ t, V4 b z t ∧ (x = y i * t ∨ x = y i * a * t)}
  refine P.ham_more H X ?_ ?_ ?_ ?_ ha hb hc hab hac hbc
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · refine ⟨i, hi, _, v4_a H ht, Or.inr ?_⟩
      rw [h]; simp only [← mul_assoc]; rw [H.ra]
    · refine ⟨i, hi, _, v4_a H ht, Or.inl ?_⟩
      rw [h]; simp only [← mul_assoc]
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inl (by rw [h, mul_assoc])⟩
    · exact ⟨i, hi, t * b, H.v4_mul ht (by simp [V4]), Or.inr (by rw [h, mul_assoc])⟩
  · rintro x ⟨i, hi, t, ht, h | h⟩
    · rw [PW]; exact ⟨i, hi, by rw [h, H.mk_mul (H.v4_mem ht), (hy i hi).1]⟩
    · rw [PW]; exact ⟨nx i, nxl i hi, by rw [h, H.mk_mul (H.v4_mem ht), (hy i hi).2]⟩
  intro f F fc fa fb
  have S : ∀ x : G, (x : G ⧸ E) ∈ (Set.univ : Set (G ⧸ E)) → f (x * c) = f x := fun x _ => fc x
  -- the other octagons are quiet on the ring
  have quiet : ∀ i, i < n → ∀ x : G, (x : G ⧸ E) = v (nx i) → (¬ ∃ t, V4 b z t ∧ x = y i * a * t) →
      (¬ ∃ t, V4 b z t ∧ x = y (nx i) * t) → Plan.Z0 b z f x := by
    intro i hi x hx h1 h2
    by_cases tg : P.Sw x
    · rcases P.cls H hx tg with ⟨h3, -⟩ | ⟨u, h3, h4, t, ht, rfl⟩
      · exact absurd ((PW _).2 ⟨_, nxl i hi, rfl⟩) h3
      · refine Plan.Z0_v4 H ht (P.child H F hm0 h3 fun h5 => h3 ?_)
        obtain ⟨j, hj, e⟩ := vM (nx i) (by have := nxl i hi; omega)
        have h6 : M u = v (nx i) := h5.symm.trans h4
        exact (PW _).2 ⟨j, by omega, by rw [← e, ← h6, (hM u).1]⟩
    · have hx' : ∀ t, V4 b z t → x * t ∉ X := by
        rintro t ht ⟨j, hj, t', ht', h | h⟩
        · have h3 : (x : G ⧸ E) = v j := by
            rw [← (hy j hj).1, ← H.mk_mul (H.v4_mem ht') (y j), ← h, H.mk_mul (H.v4_mem ht)]
          have := inj _ _ (nxl i hi) hj (hx.symm.trans h3)
          exact h2 ⟨t' * t⁻¹, H.v4_mul ht' (H.v4_inv ht), by
            rw [this, ← mul_assoc, ← h, mul_inv_cancel_right]⟩
        · have h3 : (x : G ⧸ E) = v (nx j) := by
            rw [← (hy j hj).2, ← H.mk_mul (H.v4_mem ht') (y j * a), ← h, H.mk_mul (H.v4_mem ht)]
          have h4 := inj _ _ (nxl i hi) (nxl j hj) (hx.symm.trans h3)
          have : i = j := by
            simp only [nx] at h4; split_ifs at h4 <;> omega
          exact h1 ⟨t' * t⁻¹, H.v4_mul ht' (H.v4_inv ht), by
            rw [this, ← mul_assoc, ← h, mul_inv_cancel_right]⟩
      refine ⟨fb x tg (by simpa using hx' 1 (by simp [V4])),
        fb _ (P.sw_v4' H (by simp [V4]) tg) (hx' z (by simp [V4]))⟩
  have sX : ∀ i, i < n → ∀ t, V4 b z t → f (y i * a * t) = f (y i * (a * t * a)) := by
    intro i hi t ht
    have := fa (y i * (a * t * a)) ⟨i, hi, _, v4_a H ht, Or.inl rfl⟩
    rw [← this]; simp only [← mul_assoc]; rw [H.ra]
  -- from one block of the ring to the next
  have move : ∀ i, i < n → ∃ t, V4 b z t ∧ χ (y (nx i)) = - (χ (y i) * χ t) ∧
      ∀ s, V4 b z s → f (y (nx i) * s) = f (y i * (a * (t * s) * a)) := by
    intro i hi
    have hg := (hy i hi).2
    have hh := (hy _ (nxl i hi)).1
    obtain ⟨t, ht, ⟨j, e⟩, h⟩ := carry H S (g := y i * a) (h := y (nx i)) trivial (hh.trans hg.symm) hm0
      (by
        rintro ⟨t, ht, e⟩
        have h1 : ((y (nx i) * a : G) : G ⧸ E) = v i := by
          rw [e, Plan.mk_ta H ht, H.ra, (hy i hi).1]
        have := inj _ _ (nxl _ (nxl i hi)) hi ((hy _ (nxl i hi)).2.symm.trans h1)
        simp only [nx] at this; split_ifs at this <;> omega)
      (fun x hx => quiet i hi x (hx.trans hg))
    refine ⟨t, ht, ?_, fun s hs => ?_⟩
    · rw [e]; simp only [map_mul, χr, χa, χb]; simp
    · rw [h s hs, mul_assoc, sX i hi _ (H.v4_mul ht hs)]
  have χp : ∀ (i : ℕ) (t : G), χ (a ^ i * t * (a ^ i)⁻¹) = χ t := fun i t => by
    simp [χa]
  have along : ∀ i, i < n → ∃ t, V4 b z t ∧ χ (y i) = (-1) ^ i * (χ (y 0) * χ t) ∧
      ∀ s, V4 b z s → f (y i * s) = f (y 0 * (t * (a ^ i * s * (a ^ i)⁻¹))) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨1, by simp [V4], by simp, fun s _ => by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, ht, e, h⟩ := ih (by omega)
      obtain ⟨t', ht', e', h'⟩ := move i (by omega)
      rw [nx2 i (by omega)] at e' h'
      refine ⟨t * (a ^ (i + 1) * t' * (a ^ (i + 1))⁻¹), H.v4_mul ht (v4_pow H ht' _), ?_, fun s hs => ?_⟩
      · rw [e', e, map_mul, χp, pow_succ]; simp [mul_assoc]
      · rw [h' s hs, h _ (v4_a H (H.v4_mul ht' hs))]
        congr 2
        rw [pow_succ, mul_inv_rev, ai]
        simp only [mul_assoc]
        rw [← mul_assoc (a ^ i)⁻¹ (a ^ i), inv_mul_cancel, one_mul, ← mul_assoc a a, H.aa, one_mul]
  -- once around
  obtain ⟨t, ht, e, h⟩ := along (2 * s) (by omega)
  obtain ⟨t', ht', e', h'⟩ := move (2 * s) (by omega)
  rw [nx1 _ rfl] at e' h'
  have ev : a ^ (2 * s) = 1 := by rw [pow_mul, pow_two, H.aa, one_pow]
  set T := t * (a * t' * a) with hT
  have hTv : V4 b z T := H.v4_mul ht (v4_a H ht')
  have χT : χ T = -1 := by
    rw [e, pow_mul] at e'
    have h1 : χ T = χ t * χ t' := by rw [hT]; simp [χa]
    rw [h1]
    have h2 : χ (y 0) * 1 = χ (y 0) * (-(χ t * χ t')) := by
      rw [mul_one]; nth_rewrite 1 [e']; simp [mul_assoc]
    have := mul_left_cancel h2
    rw [← neg_eq_iff_eq_neg, eq_comm] at this
    exact this
  have round : ∀ s, V4 b z s → f (y 0 * s) = f (y 0 * (T * (a * s * a))) := by
    intro s hs
    rw [h' s hs, h _ (v4_a H (H.v4_mul ht' hs)), ev]
    congr 2
    rw [hT]; simp only [one_mul, inv_one, mul_one, mul_assoc]
    rw [← mul_assoc a a, H.aa, one_mul]
  have aba' : a * b * a = z * b := by have := H.aba 1; simpa only [one_mul] using this
  have aza : a * z * a = z := by rw [H.za, H.aa, one_mul]
  have azb : a * (z * b) * a = b := by
    rw [← aba']; simp only [← mul_assoc]; rw [H.aa, one_mul, H.ra]
  have r1 := round 1 (by simp [V4])
  have r2 := round b (by simp [V4])
  have r3 := round z (by simp [V4])
  have r4 := round (z * b) (by simp [V4])
  rw [mul_one a, H.aa, mul_one] at r1
  rw [aba'] at r2; rw [aza] at r3; rw [azb] at r4
  have start : ∀ s, V4 b z s → f (y 0 * s) = f (y 0) := by
    have hT' : T = b ∨ T = z * b := by
      rcases hTv with h | h | h | h
      · rw [h, map_one] at χT; exact absurd χT (by decide)
      · exact Or.inl h
      · rw [h, χz] at χT; exact absurd χT (by decide)
      · exact Or.inr h
    have q1 : b * (z * b) = z := by rw [← mul_assoc, ← H.bz, H.rb]
    have q2 : z * b * (z * b) = 1 := by rw [mul_assoc, q1, H.zz]
    have q3 : z * b * z = b := H.zbz
    rcases hT' with h | h <;> rw [h] at r1 r2 r3 r4
    · rw [q1] at r2; rw [← H.bz] at r3
      rw [mul_one] at r1
      rintro s (h | h | h | h) <;> rw [h]
      · rw [mul_one]
      · exact r1.symm
      · rw [← r2, ← r1]
      · rw [← r3, ← r2, ← r1]
    · rw [q3] at r3; rw [H.rb] at r4
      rw [mul_one] at r1
      rintro s (h | h | h | h) <;> rw [h]
      · rw [mul_one]
      · rw [← r3, ← r4, ← r1]
      · rw [← r4, ← r1]
      · exact r1.symm
  have all : ∀ i, i < n → ∀ s, V4 b z s → f (y i * s) = f (y 0) := by
    intro i hi s hs
    obtain ⟨t, ht, -, h⟩ := along i hi
    rw [h s hs, start _ (H.v4_mul ht (v4_pow H hs i))]
  have all' : ∀ i, i < n → ∀ s, V4 b z s → f (y i * a * s) = f (y 0) := by
    intro i hi s hs
    rw [sX i hi s hs, all i hi _ (v4_a H hs)]
  have z0 : ∀ g : G, (∀ s, V4 b z s → f (g * s) = f (y 0)) → Plan.Z0 b z f g := fun g h =>
    ⟨by rw [h b (by simp [V4])]; simpa using (h 1 (by simp [V4])).symm,
      by rw [mul_assoc, h _ (by simp [V4]), h z (by simp [V4])]⟩
  refine ⟨f (y 0), fun x hx => ?_⟩
  -- the block of `x` is `v (nx i)` for some `i`
  obtain ⟨j, hj, hxj⟩ := (PW _).1 hx
  obtain ⟨i, hi, rfl⟩ : ∃ i, i < n ∧ nx i = j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact ⟨2 * s, by omega, by rw [nx1 _ rfl, h]⟩
    · exact ⟨j - 1, by omega, by rw [nx2 _ (by omega)]; omega⟩
  have h1 := (hy _ hj).1
  have k1 := all _ hj 1 (by simp [V4])
  rw [mul_one] at k1
  rw [block_const H S hm0 (v := v (nx i)) trivial (fun g hg => ?_) h1
    (by rw [all _ hj z (by simp [V4]), k1]) x hxj.symm, k1]
  by_cases h2 : ∃ t, V4 b z t ∧ g = y i * a * t
  · obtain ⟨t, ht, rfl⟩ := h2
    exact Plan.Z0_v4 H ht (z0 _ (all' i hi))
  by_cases h3 : ∃ t, V4 b z t ∧ g = y (nx i) * t
  · obtain ⟨t, ht, rfl⟩ := h3
    exact Plan.Z0_v4 H ht (z0 _ (all _ hj))
  exact quiet i hi g hg h2 h3

end

/-- **Theorem 7.** Let a finite group be generated by involutions `a, b, c` with `|ab| = 4` and
`|bc| ≥ 3`, and let `(ab)²` map `⟨b, c⟩` to itself. If every relation between `a, b, c` has an even number of
letters `b, c`, the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_sign [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hab : orderOf (a * b) = 4) (hbc : 3 ≤ orderOf (b * c))
    (hn : (a * b) ^ 2 * c * (a * b) ^ 2 ∈ Subgroup.closure ({b, c} : Set G))
    (χ : G →* ℤˣ) (χa : χ a = 1) (χb : χ b = -1) (χc : χ c = -1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hev : Even (Subgroup.closure ({b, c, (a * b) ^ 2} : Set G)).index
  · exact hamilton_even a b c ha hb hc hg hab hbc hn hev
  have ne1 : ∀ x : G, orderOf x = 2 → x ≠ 1 := fun x hx h => by
    rw [h, orderOf_one] at hx; omega
  have hbc' : b ≠ c := fun h => by
    rw [h, ← pow_two, ← hc, pow_orderOf_eq_one, orderOf_one] at hbc; omega
  by_cases hD : a * b * a ∈ Subgroup.closure ({b, c} : Set G)
  · exact TwoPower.hamilton a b c ha hb hc hbc' hg hD 2 hab
  have H := base ha hb hc hab hbc hn hD
  have hab' : a ≠ b := fun h => by rw [h, χb] at χa; exact absurd χa (by decide)
  have hac' : a ≠ c := fun h => by rw [h, χc] at χa; exact absurd χa (by decide)
  exact ham_of_ring H χ χa χb χc (blocks_conn H hg) hev (ne1 a ha) (ne1 b hb) (ne1 c hc) hab' hac' hbc'

end PairLine
