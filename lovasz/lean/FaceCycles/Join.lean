import FaceOverlap.Main
import FaceOverlap.Four
import VertexLink.Gather

/-! Joining all cycles of a face (`lovasz/FACE_CYCLES.md`, section 1a). The face `⟨a, c⟩` leaves `g` cycles on its
points. If a system with `g'` special points, `g' ≡ g` modulo 2 and `g' ≤ g`, has a forest that joins everything, one
triple at a special point is switched in `g - g' + 1` copies, and the other triples once. -/

namespace FaceCycles

universe u

open Finset HardCase PathTheorem NormalLift
open HardCase.Pts (Kept)
open TheoremD (Invs Valid fac)
open Face (KK Rep0)
open Face.Rep0 (cyc qq)
open FaceOverlap (IsFace kept_iff alt_of_kept conj_rot)
open VertexLink (Copies)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-! ### A tree separates its triples -/

lemma tree_sep {ι P : Type u} [Fintype P] {x y z : ι → P} {S : Finset ι} (hS : IsTree x y z S) {e : ι} (he : e ∈ S) :
    ∃ f : P → ℚ, (f (x e) = 0 ∧ f (y e) = 1 ∧ f (z e) = 2) ∧
      ∀ i ∈ S, i ≠ e → f (y i) = f (x i) ∧ f (z i) = f (x i) := by
  have hr : Module.finrank ℚ (Parity.pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S) = 2 * S.card := by
    have h1 := Parity.finrank_pairSpan_le (F := ℚ) (dl (F := ℚ) x y) (dl x z) S
    have h2 := dim_add (Parity.pairSpan ℚ (dl (F := ℚ) x y) (dl x z) S)
    have h3 := finrank_zeros_le hS.2
    have h4 := hS.1
    omega
  obtain ⟨f, ⟨h1, h2⟩, h3⟩ := prescribe_one hr he 1 2
  simp only [dl_apply] at h1 h2 h3
  refine ⟨fun p => f p - f (x e), ⟨sub_self _, h1, h2⟩, fun i hi hne => ?_⟩
  obtain ⟨h4, h5⟩ := h3 i hi hne
  exact ⟨by linear_combination h4, by linear_combination h5⟩

/-- Numbers for the special points: `i₀` stands for the first `m` cycles, the others for one cycle each. -/
lemma numbers {ι : Type u} [Fintype ι] (i₀ : ι) (m g : ℕ) (hm : m + Fintype.card ι = g + 1) (h0 : 0 < m) :
    ∃ (c : ι → ℕ) (ρ : ℕ → ι), c i₀ = 0 ∧ (∀ j, j ≠ i₀ → m ≤ c j) ∧ (∀ j, c j < g) ∧ (∀ j, ρ (c j) = j) ∧
      (∀ t < m, ρ t = i₀) ∧ ∀ t, m ≤ t → t < g → c (ρ t) = t := by
  have hc : Fintype.card {j // j ≠ i₀} = g - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  let f := Fintype.equivFinOfCardEq hc
  refine ⟨fun j => if h : j = i₀ then 0 else m + (f ⟨j, h⟩ : ℕ),
    fun t => if h : m ≤ t ∧ t < g then (f.symm ⟨t - m, by omega⟩).1 else i₀, by simp, fun j hj => ?_, fun j => ?_,
    fun j => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · simp [hj]
  · by_cases h : j = i₀
    · simp only [h, dite_true]; omega
    · have := (f ⟨j, h⟩).2
      simp only [h, dite_false]; omega
  · by_cases h : j = i₀
    · simp only [h, dite_true]
      rw [dite_eq_right (by omega)]
    · have := (f ⟨j, h⟩).2
      simp only [h, dite_false]
      rw [dite_eq_left (by omega)]
      simp
  · exact dite_eq_right (fun h => by omega)
  · have h3 := (f.symm ⟨t - m, by omega⟩).2
    simp only [h1, h2, and_self, dite_true]
    rw [dite_eq_right h3]
    simp; omega

variable {G : Type u} [Group G] {a b c : G} {u : ℤ}

/-! ### The cycles on the face -/

section cycles
lemma u_mod (t : ℤ) : u * t ≡ t [ZMOD Int.gcd (orderOf (a * c)) (u - 1)] := by
  refine (Int.modEq_iff_dvd.2 ?_).symm
  rw [show u * t - t = (u - 1) * t by ring]
  exact (Int.gcd_dvd_right ..).mul_right _

variable [Finite G] (R : Rep0 a b c u)
include R

/-- arcs with the same number modulo `gcd(l, u - 1)` are on one cycle -/
lemma cyc_mod {i j : ℤ} (h : i ≡ j [ZMOD Int.gcd (orderOf (a * c)) (u - 1)]) :
    cyc a b c ((a * c) ^ i) = cyc a b c ((a * c) ^ j) := by
  obtain ⟨x, hx⟩ := h.dvd
  have h3 := Int.gcd_eq_gcd_ab (orderOf (a * c)) (u - 1)
  have h4 : (a * c) ^ j = (a * c) ^ (i + (u - 1) * (x * Int.gcdB (orderOf (a * c)) (u - 1))) := by
    rw [zpow_eq_zpow_iff_modEq]
    refine Int.modEq_iff_dvd.2 ⟨-(x * Int.gcdA (orderOf (a * c)) (u - 1)), ?_⟩
    rw [h3] at hx
    linear_combination -hx
  rw [h4]; exact (R.cyc_turn _ _).symm

omit [Finite G] in
/-- `ν = (bc)^(m/k)` moves an arc by `u` -/
lemma arc_move {i : ℤ} {h : G} (hh : Rep0.Arc a b c i h) (t : ℕ) :
    Rep0.Arc a b c (i + u * t) (((b * c) ^ qq b c a) ^ t * h) := by
  obtain ⟨j, hj, hh⟩ := hh
  have e : ((b * c) ^ qq b c a) ^ t = (a * c) ^ (u * t) := by rw [R.hu, zpow_mul, zpow_natCast]
  refine ⟨j, hj, ?_⟩
  rw [e, add_comm, zpow_add]
  rcases hh with rfl | rfl
  · exact Or.inl (by simp only [mul_assoc])
  · exact Or.inr (by simp only [mul_assoc])

/-- The copies `νᵗe`, `t < g`, are on the `g` different cycles. -/
lemma copies_cyc {e : G} (he : ∃ x ∈ Subgroup.closure ({a, c} : Set G), ((x : G) : G ⧸ Subgroup.closure {b, c}) = e)
    {i k : ℕ} (hi : i < Int.gcd (orderOf (a * c)) (u - 1)) (hk : k < Int.gcd (orderOf (a * c)) (u - 1))
    (h : (fac a b c (gadget a c)).Reachable (((b * c) ^ qq b c a) ^ i * e) (((b * c) ^ qq b c a) ^ k * e)) : i = k := by
  obtain ⟨n, hn⟩ := R.exists_arc he
  have h1 : cyc a b c _ = cyc a b c _ := pt_eq.2 h
  rw [R.cyc_arc (arc_move R hn i), R.cyc_arc (arc_move R hn k)] at h1
  have h2 := R.mod_of_cyc h1
  have h3 := (((u_mod (a := a) (c := c) (u := u) k).add_left n).symm.trans h2).trans ((u_mod (a := a) (c := c) (u := u) i).add_left n)
  have h4 := Int.ModEq.add_left_cancel' n h3
  rw [Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at h4
  exact h4.symm

/-- Every vertex at the face is on the cycle of some copy of any other. -/
lemma copies_all {e h : G} (he : ∃ x ∈ Subgroup.closure ({a, c} : Set G), ((x : G) : G ⧸ Subgroup.closure {b, c}) = e)
    (hh : ∃ x ∈ Subgroup.closure ({a, c} : Set G), ((x : G) : G ⧸ Subgroup.closure {b, c}) = h) :
    ∃ t < Int.gcd (orderOf (a * c)) (u - 1),
      (fac a b c (gadget a c)).Reachable (((b * c) ^ qq b c a) ^ t * e) h := by
  obtain ⟨n, hn⟩ := R.exists_arc he
  obtain ⟨i, hi⟩ := R.exists_arc hh
  set g := Int.gcd (orderOf (a * c)) (u - 1) with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast (orderOf_pos (a * c)).ne')
  have hg0' : (0 : ℤ) < g := by exact_mod_cast hg0
  have h1 := Int.emod_nonneg (i - n) hg0'.ne'
  have h2 := Int.emod_lt_of_pos (i - n) hg0'
  refine ⟨((i - n) % g).toNat, by omega, pt_eq.1 ?_⟩
  change cyc a b c _ = cyc a b c _
  rw [R.cyc_arc (arc_move R hn _), R.cyc_arc hi]
  refine cyc_mod R ?_
  rw [← hg]
  have h3 := (u_mod (a := a) (c := c) (u := u) (((i - n) % g).toNat : ℤ)).add_left n
  rw [← hg] at h3
  refine h3.trans ?_
  rw [Int.toNat_of_nonneg h1]
  have := (Int.mod_modEq (i - n) g).add_left n
  rwa [add_sub_cancel] at this

/-- `ν` commutes with rotations. -/
lemma central (H : Pts a b c (Subgroup.closure {b, c})) : VertexLink.Central a b c (Subgroup.closure {b, c}) (qq b c a) := by
  have I := R.I
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have mv : ∀ x y : G, x * x = 1 → x * y * x = y⁻¹ → x * y = y⁻¹ * x := fun x y hx h => by
    rw [← h, mul_assoc, mul_assoc, hx, mul_one]
  have k1 : (b * c) ^ qq b c a ∈ Subgroup.zpowers (a * c) := ⟨u, R.hu.symm⟩
  have k2 : (b * c) ^ qq b c a ∈ Subgroup.zpowers (b * c) := Subgroup.npow_mem_zpowers _ _
  exact {
    I := I, braid := H.braid, hD := rfl, M0 := Rep0.q_pos
    na := mv _ _ I.a2 (conj_rot I.a2 I.c2 k1).1
    nb := mv _ _ I.b2 (conj_rot I.b2 I.c2 k2).1
    nc := mv _ _ I.c2 (conj_rot I.b2 I.c2 k2).2
    least := fun k h0 h1 h => by
      refine R.y_notMem h0 h1 ?_
      have : (b * c) ^ k ∈ Subgroup.zpowers (a * c) := (Subgroup.zpowers_le.2 k1) h
      obtain ⟨i, hi⟩ := this
      exact R.mem_E.2 ⟨i, Or.inl hi.symm⟩
    refl := fun k k' h => by
      rw [R.yb] at h
      refine R.refl 0 (-(k : ℤ) + (k' + 1 : ℕ)) ?_
      rw [zpow_zero, zpow_add, zpow_natCast, mul_assoc, ← h, zpow_neg, zpow_natCast, inv_mul_cancel]
    memD := fun d hd => by
      have npow : ∀ k : ℤ, ∃ n : ℕ, (b * c) ^ k = (b * c) ^ n := fun k => by
        obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite (b * c)).mem_powers_iff_mem_zpowers.2
          (Subgroup.zpow_mem _ (Subgroup.mem_zpowers (b * c)) k)
        exact ⟨n, hn.symm⟩
      obtain ⟨k, rfl | rfl⟩ := (mem_dihedral I.b2 I.c2).1 hd
      · obtain ⟨n, hn⟩ := npow k; exact ⟨n, Or.inl hn⟩
      · obtain ⟨n, hn⟩ := npow (k - 1)
        refine ⟨n, Or.inr ?_⟩
        rw [← hn, zpow_sub, zpow_one, mul_inv_rev, ib, ic, mul_assoc, mul_assoc, I.b2, mul_one] }

end cycles

/-! ### The forest and the copies -/

/-- a point outside `Z`, or the special point `i` for `Z` -/
noncomputable def sp {X ι : Type u} (Z : Finset X) (i : ι) (p : X) : {p // p ∉ Z} ⊕ ι :=
  if h : p ∈ Z then Sum.inr i else Sum.inl ⟨p, h⟩

lemma sp_in {X ι : Type u} {Z : Finset X} {i : ι} {p : X} (h : p ∈ Z) : sp Z i p = Sum.inr i := dite_eq_left h
lemma sp_out {X ι : Type u} {Z : Finset X} {i : ι} {p : X} (h : p ∉ Z) : sp Z i p = Sum.inl ⟨p, h⟩ := dite_eq_right h

section join
variable [Fintype G] {Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G))}

/-- `ν` fixes all points -/
lemma nu_pt (R : Rep0 a b c u) (H : Pts a b c (Subgroup.closure {b, c})) (t : ℕ) (x : G) :
    ((((b * c) ^ qq b c a) ^ t * x : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = x := by
  have C := central R H
  have one : ∀ x : G, (((b * c) ^ qq b c a * x : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = x := fun x => by
    rcases C.comm_or H.gen x with h | h
    · rw [← h]; exact QuotientGroup.mk_mul_of_mem x (C.ρD _)
    · have : (b * c) ^ qq b c a * x = x * ((b * c) ^ qq b c a)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, mul_inv_cancel_left]
      rw [this]; exact QuotientGroup.mk_mul_of_mem x (Subgroup.inv_mem _ (C.ρD _))
  induction t with
  | zero => rw [pow_zero, one_mul]
  | succ t ih => rw [pow_succ', mul_assoc, one, ih]

lemma nu_tri (R : Rep0 a b c u) (H : Pts a b c (Subgroup.closure {b, c})) (t : ℕ) (x : G) :
    tri a b (Subgroup.closure ({b, c} : Set G)) (((b * c) ^ qq b c a) ^ t * x) = tri a b (Subgroup.closure ({b, c} : Set G)) x := by
  have e := nu_pt R H t
  simp only [tri, mul_assoc, e]

set_option quotPrecheck false in
local notation "D" => Subgroup.closure ({b, c} : Set G)

/-- **Joining all cycles.** `Z` is the face `⟨a, c⟩`, which leaves `g = gcd(|ac|, u - 1)` cycles. The triples `v s`,
`s ∈ S`, with at most one point in `Z`, form a tree on the points outside `Z` and special points `ι`; a point in `Z`
is replaced by the special point `ix s`. If `|ι| ≤ g` and `|ι| ≡ g` modulo 2, some hexagons can be switched so that
one cycle is left. -/
theorem join_all (R : Rep0 a b c u) (H : Pts a b c (Subgroup.closure {b, c}))
    (hZ : IsFace a c (Subgroup.closure {b, c}) Z) (hU : ∃ p, p ∉ Z) {ι σ : Type u} [Fintype ι] [Nonempty ι]
    (hι : Fintype.card ι ≤ Int.gcd (orderOf (a * c)) (u - 1))
    (hpar : Even (Int.gcd (orderOf (a * c)) (u - 1) + Fintype.card ι))
    (v : σ → G) (ix : σ → ι) (hk : ∀ s, Kept a b (Subgroup.closure {b, c}) Z (v s)) (S : Finset σ)
    (hS : ∀ Q : Setoid ({p // p ∉ Z} ⊕ ι), (∀ s ∈ S, ∀ x ∈ tri a b (Subgroup.closure ({b, c} : Set G)) (v s),
      ∀ y ∈ tri a b (Subgroup.closure ({b, c} : Set G)) (v s), Q (sp Z (ix s) x) (sp Z (ix s) y)) → ∀ x y, Q x y)
    (hSc : 2 * S.card + 1 = Zᶜ.card + Fintype.card ι) :
    ∃ col, Valid a b c col ∧ ∀ g h, (fac a b c col).Reachable g h := by
  set g := Int.gcd (orderOf (a * c)) (u - 1) with hg
  have I := R.I
  have C := central R H
  obtain ⟨hv0, hrb, -⟩ := gadget_edges I
  have haE : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have tri_mem : ∀ x : G, (x : G ⧸ D) ∈ tri a b D x ∧ ((x * a : G) : G ⧸ D) ∈ tri a b D x ∧
      ((x * b * a : G) : G ⧸ D) ∈ tri a b D x := fun x => by simp [tri]
  have hV : Fintype.card ({p // p ∉ Z} ⊕ ι) = Zᶜ.card + Fintype.card ι := by
    rw [Fintype.card_sum, card_compl, Fintype.card_subtype_compl, Fintype.card_coe]
  -- a triple of `S` at a special point
  obtain ⟨s₀, hs₀, z₀, hz₀, hzZ⟩ : ∃ s₀ ∈ S, ∃ z ∈ tri a b D (v s₀), z ∈ Z := by
    by_contra hn
    push Not at hn
    obtain ⟨p, hp⟩ := hU
    have := hS (Setoid.ker (Sum.isLeft)) (fun s hs x hx y hy => by
      rw [sp_out (hn s hs x hx), sp_out (hn s hs y hy)]; rfl) (Sum.inl ⟨p, hp⟩) (Sum.inr (Classical.arbitrary ι))
    exact Bool.noConfusion (this : true = false)
  set i₀ := ix s₀ with hi₀
  -- its flag at the special point, commuting with `ν`
  obtain ⟨e, he, heZ, hev⟩ : ∃ e, tri a b D e = tri a b D (v s₀) ∧ (e : G ⧸ D) ∈ Z ∧
      e * (b * c) ^ qq b c a = (b * c) ^ qq b c a * e := by
    obtain ⟨h, h1, h2⟩ := H.exists_flag hz₀
    rcases C.comm_or H.gen h with h3 | h3
    · exact ⟨h, h2, h1 ▸ hzZ, h3⟩
    · refine ⟨h * b, (H.tri_b h).trans h2, by rw [H.pb, h1]; exact hzZ, ?_⟩
      have h4 : h * ((b * c) ^ qq b c a)⁻¹ = (b * c) ^ qq b c a * h := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, h3, mul_inv_cancel_left]
      rw [mul_assoc, C.nb, ← mul_assoc, h4, mul_assoc]
  have hKt : ∀ {x y : G}, tri a b D x = tri a b D y → Kept a b D Z y → Kept a b D Z x := fun h h' => by
    unfold Kept at h' ⊢; rwa [h]
  have hke := (kept_iff H).1 (hKt he (hk s₀))
  have hxZ : ((e * a : G) : G ⧸ D) ∉ Z := fun h => hke.1 ⟨heZ, h⟩
  have hyZ : ((e * b * a : G) : G ⧸ D) ∉ Z := fun h => hke.2.1 ⟨heZ, h⟩
  have heF := (hZ _).1 heZ
  have hιp : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, m + Fintype.card ι = g + 1 := ⟨g + 1 - Fintype.card ι, by omega⟩
  have hm0 : 0 < m := by omega
  have hmg : m ≤ g := by omega
  have hmo : Odd m := by
    rw [Nat.odd_iff]; rw [Nat.even_iff] at hpar; omega
  obtain ⟨cn, ρ, n1, n2, n3, n4, n5, n6⟩ := numbers i₀ m g hm hm0
  have hgE : ∀ x : G, gadget a c x ≠ a → (x : G ⧸ D) ∈ Z ∧ ((x * a : G) : G ⧸ D) ∈ Z := fun x hx => by
    have hxE : x ∈ Subgroup.closure ({a, c} : Set G) := by
      by_contra h; exact hx (by rw [gadget, ite_eq_right h])
    exact ⟨(hZ _).2 ⟨x, hxE, rfl⟩, (hZ _).2 ⟨x * a, Subgroup.mul_mem _ hxE haE, rfl⟩⟩
  have L : Copies a b c D (qq b c a) (gadget a c) (Z : Set (G ⧸ D)) e m :=
    { C with
      val := hv0
      inv := fun x => by
        have h1 : (b * c) ^ qq b c a ∈ Subgroup.closure ({a, c} : Set G) := by rw [R.hu]; exact R.t_mem _
        simp only [gadget, Subgroup.mul_mem_cancel_left _ h1]
      off := fun x hx => by by_contra h; exact hx (hgE x h).1
      leave := fun x _ hx => by by_contra h; exact hx (hgE x h).2
      stay := fun x _ h => (hgE x h).2
      even := hev
      eZ := heZ
      xZ := hxZ
      yZ := hyZ
      xy := H.ne3 e
      odd := hmo
      sep := fun i hi k hk h => copies_cyc R heF (by omega) (by omega) h }
  set ν := (b * c) ^ qq b c a with hν
  set col := Copies.col a b c (qq b c a) (gadget a c) e m with hcol
  have hval : Valid a b c col := L.valid
  set Hx := Copies.Hx a b c (qq b c a) e m with hHx
  have hcolH : ∀ x, Hx x → col x = b := fun x h => by rw [hcol, Copies.col, ite_eq_left h]
  have hcolN : ∀ x, ¬ Hx x → col x = gadget a c x := fun x h => by rw [hcol, Copies.col, ite_eq_right h]
  -- vertices of the switched hexagons
  have hxt : ∀ x, Hx x → tri a b D x = tri a b D e := fun x hx => by
    obtain ⟨i, -, h⟩ := hx
    rw [mem_hexagon] at h
    rw [← nu_tri R H i e]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.tri_a, H.tri_b]
  have hxc : ∀ x, Hx x → (x : G ⧸ D) ∈ Z → ∃ i < m, (fac a b c (gadget a c)).Reachable (ν ^ i * e) x := fun x hx h => by
    obtain ⟨i, hi, p, hp, h'⟩ := (L.hx_iff x).1 hx
    have h5 : (x : G ⧸ D) = p := by
      rcases h' with rfl | rfl
      · exact nu_pt R H i p
      · rw [H.pb]; exact nu_pt R H i p
    rw [h5] at h
    rcases hp with rfl | rfl | rfl
    · refine ⟨i, hi, ?_⟩
      rcases h' with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hrb _
    · rw [H.pb] at h; exact absurd h hxZ
    · exact absurd h hyZ
  have hZs : ∀ {x y : G}, (fac a b c (gadget a c)).Reachable x y → (x : G ⧸ D) ∈ Z → (y : G ⧸ D) ∈ Z := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact id
    | cons hadj _ ih =>
      refine fun hu => ih ?_
      obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
      rcases hs with rfl | rfl | rfl
      · exact L.stay _ hu (Ne.symm h1)
      · rwa [H.pb]
      · rwa [QuotientGroup.mk_mul_of_mem _ C.cD]
  -- the cycles that are not touched
  have keep : ∀ t, m ≤ t → t < g → ∀ x, (fac a b c (gadget a c)).Reachable (ν ^ t * e) x →
      (fac a b c col).Reachable (ν ^ t * e) x := fun t ht htg x hx => by
    refine VertexLink.reach_local (I.isCycles hv0) (fun p q p' q' h1 _ h3 h4 _ _ => ?_) hx
    exfalso
    obtain ⟨s, hs, rfl, h5, -⟩ := Invs.adj_iff h3
    have h6 : Hx p := by
      by_contra h
      exact h4 (I.adj hval hs p (by rw [hcolN p h]; exact h5))
    obtain ⟨i, hi, h7⟩ := hxc p h6 (hZs h1 (by rw [nu_pt R H]; exact heZ))
    have := copies_cyc R heF (by omega) htg (h7.trans h1.symm)
    omega
  have hall : ∀ x : G, (x : G ⧸ D) ∈ Z → ∃ t < g, (fac a b c (gadget a c)).Reachable (ν ^ t * e) x := fun x hx =>
    copies_all R heF ((hZ _).1 hx)
  -- the circle at any other point
  have circle : ∀ x y : G, (x : G ⧸ D) = y → (x : G ⧸ D) ∉ Z → (fac a b c col).Reachable x y := by
    intro x y hxy hx
    by_cases hc : (x : G ⧸ D) = (e * a : G) ∨ (x : G ⧸ D) = (e * b * a : G)
    · exact (L.reach_copies (Or.inr hc)).symm.trans (L.reach_copies (Or.inr (hxy ▸ hc)))
    · have hnh : ∀ d ∈ D, ¬ Hx (x * d) := fun d hd h => by
        have h1 := (tri_mem (x * d)).1
        rw [hxt _ h, QuotientGroup.mk_mul_of_mem _ hd] at h1
        simp only [tri, mem_insert, mem_singleton] at h1
        rcases h1 with h1 | h1 | h1
        · exact hx (h1 ▸ heZ)
        · exact hc (Or.inl h1)
        · exact hc (Or.inr h1)
      have hca : ∀ d ∈ D, col (x * d) = a := fun d hd => by
        rw [hcolN _ (hnh d hd)]
        exact L.off _ (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact hx)
      have step : ∀ d ∈ D, ∀ d' ∈ D, (fac a b c col).Reachable (x * d') (x * d' * d) := by
        intro d hd
        induction hd using Subgroup.closure_induction_right with
        | one => intro d' _; rw [mul_one]
        | mul_right d hd s hs ih =>
          intro d' hd'
          refine (ih d' hd').trans ?_
          have hm := Subgroup.mul_mem _ hd' hd
          have := hca _ hm
          rw [← mul_assoc] at this ⊢
          rcases hs with rfl | rfl
          · exact (I.adj hval (by simp) _ (by rw [this]; exact I.ab.symm)).reachable
          · exact (I.adj hval (by simp) _ (by rw [this]; exact I.ac.symm)).reachable
        | mul_inv_cancel d hd s hs ih =>
          intro d' hd'
          refine (ih d' hd').trans ?_
          have hm := Subgroup.mul_mem _ hd' hd
          have := hca _ hm
          rw [← mul_assoc] at this ⊢
          rcases hs with rfl | rfl
          · rw [inv_eq_of_mul_eq_one_left I.b2]
            exact (I.adj hval (by simp) _ (by rw [this]; exact I.ab.symm)).reachable
          · rw [inv_eq_of_mul_eq_one_left I.c2]
            exact (I.adj hval (by simp) _ (by rw [this]; exact I.ac.symm)).reachable
      have := step (x⁻¹ * y) (QuotientGroup.eq.1 hxy) 1 (Subgroup.one_mem _)
      rwa [mul_one, mul_inv_cancel_left] at this
  -- the points and special points as cycles
  let φ : ({p // p ∉ Z} ⊕ ι) → Pt a b c col := Sum.elim (fun p => pt a b c col p.1.out) fun j => pt a b c col (ν ^ cn j * e)
  have φ_out : ∀ (j : ι) (x : G), (x : G ⧸ D) ∉ Z → φ (sp Z j (x : G ⧸ D)) = pt a b c col x := fun j x hx => by
    rw [sp_out hx]
    exact pt_eq.2 (circle _ _ (QuotientGroup.out_eq' _) (by rw [QuotientGroup.out_eq']; exact hx))
  have φ_in : ∀ (j : ι) (x : G), (x : G ⧸ D) ∈ Z → (fac a b c (gadget a c)).Reachable (ν ^ cn j * e) x →
      φ (sp Z j (x : G ⧸ D)) = pt a b c col x := fun j x hx hr => by
    rw [sp_in hx]
    refine pt_eq.2 ?_
    by_cases hj : j = i₀
    · rw [hj, n1] at hr ⊢
      rw [pow_zero, one_mul] at hr ⊢
      exact L.reach_copies (Or.inl ⟨0, hm0, by rwa [pow_zero, one_mul]⟩)
    · exact keep _ (n2 j hj) (n3 j) x hr
  have φ_surj : Function.Surjective φ := fun q => by
    obtain ⟨x, rfl⟩ := q.exists_rep
    by_cases hx : (x : G ⧸ D) ∈ Z
    · obtain ⟨t, ht, hr⟩ := hall x hx
      by_cases htm : t < m
      · refine ⟨Sum.inr i₀, pt_eq.2 ?_⟩
        rw [n1, pow_zero, one_mul]
        exact L.reach_copies (Or.inl ⟨t, htm, hr⟩)
      · refine ⟨_, φ_in (ρ t) x hx ?_⟩
        rwa [n6 t (by omega) ht]
    · exact ⟨_, φ_out i₀ x hx⟩
  -- a label that is constant on the new cycles
  have : ∀ x : G, ∃ t, (x : G ⧸ D) ∈ Z → t < g ∧ (fac a b c (gadget a c)).Reachable (ν ^ t * e) x := fun x => by
    by_cases hx : (x : G ⧸ D) ∈ Z
    · obtain ⟨t, h⟩ := hall x hx; exact ⟨t, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose tt htt using this
  have tt_eq : ∀ (x : G) (t : ℕ), t < g → (x : G ⧸ D) ∈ Z → (fac a b c (gadget a c)).Reachable (ν ^ t * e) x → tt x = t :=
    fun x t ht hx hr => copies_cyc R heF (htt x hx).1 ht ((htt x hx).2.trans hr.symm)
  let Lb : G → ({p // p ∉ Z} ⊕ ι) := fun x => if (x : G ⧸ D) = (e * a : G) ∨ (x : G ⧸ D) = (e * b * a : G) then Sum.inr i₀
    else sp Z (ρ (tt x)) (x : G ⧸ D)
  have Lb_in : ∀ x : G, (x : G ⧸ D) ∈ Z → Lb x = Sum.inr (ρ (tt x)) := fun x hx => by
    simp only [Lb]
    rw [ite_eq_right, sp_in hx]
    rintro (h | h)
    · exact hxZ (h ▸ hx)
    · exact hyZ (h ▸ hx)
  have Lb_pt : ∀ x y : G, (x : G ⧸ D) = y → ((x : G ⧸ D) ∈ Z → (fac a b c (gadget a c)).Reachable x y) → Lb x = Lb y := by
    intro x y hxy hr
    by_cases hx : (x : G ⧸ D) ∈ Z
    · have hy : (y : G ⧸ D) ∈ Z := hxy ▸ hx
      rw [Lb_in x hx, Lb_in y hy, tt_eq x _ (htt y hy).1 hx ((htt y hy).2.trans (hr hx).symm)]
    · have hy : (y : G ⧸ D) ∉ Z := hxy ▸ hx
      simp only [Lb, sp_out hx, sp_out hy]
      simp only [hxy]
  have Lb_hx : ∀ x, Hx x → Lb x = Sum.inr i₀ := fun x hx => by
    by_cases h : (x : G ⧸ D) ∈ Z
    · obtain ⟨i, hi, h1⟩ := hxc x hx h
      rw [Lb_in x h, tt_eq x i (by omega) h h1, n5 i hi]
    · have h1 := (tri_mem x).1
      rw [hxt x hx] at h1
      simp only [tri, mem_insert, mem_singleton] at h1
      simp only [Lb]
      rw [ite_eq_left (h1.resolve_left fun h2 => h (h2 ▸ heZ))]
  have Lb_adj : ∀ x y, (fac a b c col).Adj x y → Lb x = Lb y := by
    intro x y hadj
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    by_cases h2 : s = gadget a c x
    · -- a new edge
      have h3 : Hx x := by by_contra h; exact h1 (h2.trans (hcolN x h).symm)
      have h4 := L.free h3
      rw [h2, h4, Lb_hx x h3, Lb_hx _ (L.hx_a h3)]
    · have hr := (I.adj hv0 hs x h2).reachable
      have hD' : s ∈ D → Lb x = Lb (x * s) := fun hsD =>
        Lb_pt _ _ (QuotientGroup.mk_mul_of_mem x hsD).symm fun _ => hr
      rcases hs with rfl | rfl | rfl
      · have h3 : (x : G ⧸ D) ∈ Z ∧ ((x * s : G) : G ⧸ D) ∈ Z := hgE x (Ne.symm h2)
        rw [Lb_in x h3.1, Lb_in _ h3.2, tt_eq _ _ (htt x h3.1).1 h3.2 ((htt x h3.1).2.trans hr)]
      · exact hD' C.bD
      · exact hD' C.cD
  have Lb_reach : ∀ x y, (fac a b c col).Reachable x y → Lb x = Lb y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (Lb_adj _ _ hadj).trans ih
  -- the number of cycles
  let x₁ : {p // p ∉ Z} ⊕ ι := Sum.inl ⟨_, hxZ⟩
  let y₁ : {p // p ∉ Z} ⊕ ι := Sum.inl ⟨_, hyZ⟩
  have hxy₁ : x₁ ≠ y₁ := fun h => H.ne3 e (congrArg Subtype.val (Sum.inl.inj h))
  let _ : Fintype (Pt a b c col) := Fintype.ofFinite _
  have hcard : Zᶜ.card + Fintype.card ι ≤ Fintype.card (Pt a b c col) + 2 := by
    have h1 : (univ \ {x₁, y₁} : Finset ({p // p ∉ Z} ⊕ ι)).card ≤ Fintype.card (Pt a b c col) := by
      refine card_le_card_of_injOn φ (fun _ _ => mem_univ _) fun p hp q hq h => ?_
      have key : ∀ p ∈ (univ \ {x₁, y₁} : Finset ({p // p ∉ Z} ⊕ ι)), ∃ x : G, φ p = pt a b c col x ∧ Lb x = p := by
        intro p hp
        have hp := (mem_sdiff.1 hp).2
        simp only [mem_insert, mem_singleton, not_or] at hp
        rcases p with ⟨p, hpZ⟩ | j
        · refine ⟨p.out, rfl, ?_⟩
          have e1 : ((p.out : G) : G ⧸ D) = p := QuotientGroup.out_eq' p
          simp only [Lb, e1]
          rw [ite_eq_right, sp_out hpZ]
          rintro (h | h)
          · exact hp.1 (congrArg Sum.inl (Subtype.ext h))
          · exact hp.2 (congrArg Sum.inl (Subtype.ext h))
        · refine ⟨ν ^ cn j * e, rfl, ?_⟩
          have h2 : ((ν ^ cn j * e : G) : G ⧸ D) ∈ Z := by rw [nu_pt R H]; exact heZ
          rw [Lb_in _ h2, tt_eq _ (cn j) (n3 j) h2 (SimpleGraph.Reachable.refl _), n4]
      obtain ⟨x, h1, h2⟩ := key p (mem_coe.1 hp)
      obtain ⟨y, h3, h4⟩ := key q (mem_coe.1 hq)
      rw [h1, h3] at h
      rw [← h2, ← h4]
      exact Lb_reach x y (pt_eq.1 h)
    rw [card_sdiff_of_subset (subset_univ _), card_pair hxy₁, card_univ, hV] at h1
    omega
  -- the other triples do not contain both other points of the first one
  have hsep : ∀ s ∈ S, s ≠ s₀ → tri a b D (v s) ≠ tri a b D e := by
    intro s hs hne ht
    obtain ⟨f, ⟨f1, f2, f3⟩, f4⟩ := tree_sep (x := fun s => sp Z (ix s) (v s : G ⧸ D))
      (y := fun s => sp Z (ix s) ((v s * a : G) : G ⧸ D)) (z := fun s => sp Z (ix s) ((v s * b * a : G) : G ⧸ D)) (S := S)
      ⟨hSc.trans hV.symm, fun Q hQ => hS Q fun s hs x hx y hy => by
        obtain ⟨q1, q2⟩ := hQ s hs
        have q3 : ∀ x ∈ tri a b D (v s), Q (sp Z (ix s) (v s : G ⧸ D)) (sp Z (ix s) x) := fun x hx => by
          simp only [tri, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          exacts [Q.refl _, q1, q2]
        exact Q.trans (Q.symm (q3 x hx)) (q3 y hy)⟩ hs₀
    have hx : ((e * a : G) : G ⧸ D) ∈ tri a b D e := (tri_mem e).2.1
    have hy : ((e * b * a : G) : G ⧸ D) ∈ tri a b D e := (tri_mem e).2.2
    have h1 : f x₁ = f y₁ := by
      have q3 : ∀ x ∈ tri a b D (v s), f (sp Z (ix s) x) = f (sp Z (ix s) (v s : G ⧸ D)) := fun x hx => by
        simp only [tri, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [rfl, (f4 s hs hne).1, (f4 s hs hne).2]
      have a1 := q3 _ (ht ▸ hx)
      have a2 := q3 _ (ht ▸ hy)
      rw [sp_out hxZ] at a1
      rw [sp_out hyZ] at a2
      exact a1.trans a2.symm
    have h2 : ∀ x ∈ tri a b D (v s₀), ∀ y ∈ tri a b D (v s₀), f (sp Z i₀ x) = f (sp Z i₀ y) → x = y := by
      intro x hx y hy h
      simp only [tri, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first
        | rfl
        | (exfalso; simp only [hi₀, f1, f2, f3] at h; norm_num at h)
    refine H.ne3 e (h2 _ (he ▸ hx) _ (he ▸ hy) ?_)
    rw [sp_out hxZ, sp_out hyZ]; exact h1
  -- flags of the other triples on the right cycles
  have hw : ∀ s : {s // s ∈ S ∧ s ≠ s₀}, ∃ w : G, tri a b D w = tri a b D (v s.1) ∧
      ((∃ z ∈ tri a b D (v s.1), z ∈ Z) → (w : G ⧸ D) ∈ Z ∧
        (fac a b c (gadget a c)).Reachable (ν ^ cn (ix s.1) * e) w) := by
    rintro ⟨s, hs, hne⟩
    by_cases h : ∃ z ∈ tri a b D (v s), z ∈ Z
    · obtain ⟨z, hz, hzZ⟩ := h
      obtain ⟨x, rfl, hx⟩ := H.exists_flag hz
      obtain ⟨t, -, ht⟩ := copies_all R ((hZ _).1 hzZ)
        (h := ν ^ cn (ix s) * e) ((hZ _).1 (by rw [nu_pt R H]; exact heZ))
      exact ⟨ν ^ t * x, (nu_tri R H t x).trans hx, fun _ => ⟨by rw [nu_pt R H]; exact hzZ, ht.symm⟩⟩
    · exact ⟨v s, rfl, fun h' => absurd h' h⟩
  choose w hw1 hw2 using hw
  have hcorner : ∀ s : {s // s ∈ S ∧ s ≠ s₀}, φ (sp Z (ix s.1) (w s : G ⧸ D)) = pt a b c col (w s) ∧
      φ (sp Z (ix s.1) ((w s * a : G) : G ⧸ D)) = pt a b c col (w s * a) ∧
      φ (sp Z (ix s.1) ((w s * b * a : G) : G ⧸ D)) = pt a b c col (w s * b * a) := by
    intro s
    have hk' := (kept_iff H).1 (hKt (hw1 s) (hk s.1))
    obtain ⟨m1, m2, m3⟩ := tri_mem (w s)
    rw [hw1 s] at m1 m2 m3
    refine ⟨?_, φ_out _ _ fun h => hk'.1 ⟨(hw2 s ⟨_, m2, h⟩).1, h⟩, φ_out _ _ fun h => hk'.2.1 ⟨(hw2 s ⟨_, m3, h⟩).1, h⟩⟩
    by_cases h : (w s : G ⧸ D) ∈ Z
    · exact φ_in _ _ h (hw2 s ⟨_, m1, h⟩).2
    · exact φ_out _ _ h
  let _ : Fintype {s // s ∈ S ∧ s ≠ s₀} := Fintype.subtype (S.erase s₀) fun s => by simp [and_comm]
  have hspan : ∀ Q : Setoid (Pt a b c col), (∀ s ∈ (univ : Finset {s // s ∈ S ∧ s ≠ s₀}),
      Q (pt a b c col (w s)) (pt a b c col (w s * a)) ∧ Q (pt a b c col (w s)) (pt a b c col (w s * b * a))) → ∀ p q, Q p q := by
    intro Q hQ p q
    obtain ⟨p, rfl⟩ := φ_surj p
    obtain ⟨q, rfl⟩ := φ_surj q
    refine hS (Q.comap φ) (fun s hs => ?_) p q
    by_cases hne : s = s₀
    · subst hne
      have : ∀ x ∈ tri a b D (v s), φ (sp Z (ix s) x) = pt a b c col e := fun x hx => by
        rw [← he] at hx
        simp only [tri, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact φ_in _ _ heZ (by rw [n1, pow_zero, one_mul])
        · rw [φ_out _ _ hxZ]; exact pt_eq.2 (L.reach_copies (Or.inr (Or.inl rfl))).symm
        · rw [φ_out _ _ hyZ]; exact pt_eq.2 (L.reach_copies (Or.inr (Or.inr rfl))).symm
      intro x hx y hy
      change Q (φ _) (φ _)
      rw [this x hx, this y hy]
    · obtain ⟨q1, q2⟩ := hQ ⟨s, hs, hne⟩ (mem_univ _)
      obtain ⟨c1, c2, c3⟩ := hcorner ⟨s, hs, hne⟩
      have : ∀ x ∈ tri a b D (v s), Q (pt a b c col (w ⟨s, hs, hne⟩)) (φ (sp Z (ix s) x)) := fun x hx => by
        rw [← hw1 ⟨s, hs, hne⟩] at hx
        simp only [tri, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rw [c1]
        · rw [c2]; exact q1
        · rw [c3]; exact q2
      exact fun x hx y hy => Q.trans (Q.symm (this x hx)) (this y hy)
  have hn : (univ : Finset {s // s ∈ S ∧ s ≠ s₀}).card + 1 = S.card := by
    rw [← card_erase_add_one hs₀, card_univ]
    exact congrArg (· + 1) (Fintype.card_of_subtype _ fun s => by simp [and_comm])
  have hle := le_of_spans hspan
  obtain ⟨col', h1, -, h2⟩ := switch_tree I H.braid hval w (fun _ => a) (fun _ => b) (fun s => by
      have hal := alt_of_kept H hZ (hKt (hw1 s) (hk s.1))
      refine ⟨hal.two, fun x hx => ?_⟩
      rw [hcolN x, hal.col x hx]
      intro h
      refine hsep s.1 s.2.1 s.2.2 ?_
      rw [← hw1 s, ← hxt x h]
      rw [mem_hexa] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.tri_a, H.tri_b]) univ ⟨by omega, hspan⟩
  exact ⟨col', h1, h2⟩

end join
end FaceCycles
#print axioms FaceCycles.join_all
