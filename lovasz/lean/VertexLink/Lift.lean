import VertexLink.LiftParity

/-! Lifting a Hamilton cycle that was built from a face and a forest of hexagons (`lovasz/VERTEX_LINK.md`, section 5).

`φ : G → Q` has a kernel inside `⟨bc⟩`, so `G` and `Q` have the same points and triples. If in `Q` a face and some
hexagons leave one cycle on a set `Z` of points, and a forest of triples joins the other points to `Z`, then also `G`
has a Hamilton cycle, for every kernel. -/

namespace VertexLink

open Finset HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]

/-- One cycle on `Z` by a face and hexagons, and a forest `F` of triples that joins the other points to `Z`. -/
structure Plan (a b c : Q) (D : Subgroup Q) (l : ℕ) (Z : Finset (Q ⧸ D)) (F : Finset Q) (col : Q → Q) : Prop where
  good : HardCase.Good a b c (Z : Set (Q ⧸ D)) ∅ col
  ne : Z.Nonempty
  joins : JoinsAll a b (Z : Set (Q ⧸ D)) F
  card : 2 * F.card + Z.card = Nat.card (Q ⧸ D)
  small : Z.card < Nat.card (Q ⧸ D)
  even : Even Z.card
  tog : Toggle a b c l col
  aD : a ∉ D

namespace Plan
variable {a b c : Q} {D : Subgroup Q} {l : ℕ} {Z : Finset (Q ⧸ D)} {F : Finset Q} {col : Q → Q}
  (P : Plan a b c D l Z F col)
include P

/-- Changed edges are at `Z`. -/
lemma stay (x : Q) (hx : col x ≠ a) : (x : Q ⧸ D) ∈ Z ∧ ((x * a : Q) : Q ⧸ D) ∈ Z := by
  let R : Setoid (Q ⧸ D) :=
    ⟨fun p q => p = q ∨ p ∈ Z ∧ q ∈ Z, fun _ => Or.inl rfl, fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm,
      fun h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact Or.inr h
          · exact Or.inr ⟨h.1, h'.2⟩⟩
  rcases (P.good.free x).resolve_left hx R ⟨fun p hp q hq => Or.inr ⟨hp, hq⟩, by simp⟩ with h | h
  · exact absurd (by have := QuotientGroup.eq.1 h; rwa [inv_mul_cancel_left] at this) P.aD
  · exact h

/-- A triple of the forest with exactly one corner in `Z`; `e₁` is a flag of it at this corner. -/
lemma exists_first [Fintype Q] (H : Hex a b D) : ∃ e ∈ F, ∃ e₁ : Q, (e₁ : Q ⧸ D) ∈ Z ∧ ((e₁ * a : Q) : Q ⧸ D) ∉ Z ∧
    ((e₁ * b * a : Q) : Q ⧸ D) ∉ Z ∧ ((e₁ * a : Q) : Q ⧸ D) ≠ (e₁ * b * a : Q) ∧
    ∀ R : Setoid (Q ⧸ D), R (e₁ : Q) (e₁ * a : Q) → R (e₁ : Q) (e₁ * b * a : Q) →
      R (e : Q) (e * a : Q) ∧ R (e : Q) (e * b * a : Q) := by
  obtain ⟨z, hz⟩ := P.ne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Z := by
    by_contra h
    push Not at h
    have h1 : Z = univ := eq_univ_iff_forall.2 h
    have h2 := P.small
    rw [h1, card_univ, Nat.card_eq_fintype_card] at h2
    exact lt_irrefl _ h2
  obtain ⟨e, he, h⟩ : ∃ e ∈ F, ¬ (((e : Q ⧸ D) ∈ Z ↔ ((e * a : Q) : Q ⧸ D) ∈ Z) ∧
      ((e : Q ⧸ D) ∈ Z ↔ ((e * b * a : Q) : Q ⧸ D) ∈ Z)) := by
    by_contra h
    push Not at h
    have := P.joins (Setoid.ker fun p => p ∈ Z) ⟨fun p hp q hq => propext ⟨fun _ => hq, fun _ => hp⟩,
      fun g hg => ⟨propext (h g hg).1, propext (h g hg).2⟩⟩ z y
    exact hy ((iff_of_eq this).1 hz)
  refine ⟨e, he, ?_⟩
  obtain ⟨f, hf1, hf2⟩ := P.joins.free P.ne P.card (fun _ => 1) (fun _ => 2)
  obtain ⟨h1, h2⟩ := hf2 e he
  have n1 : ((e : Q) : Q ⧸ D) ≠ (e * a : Q) := fun h => by rw [← h] at h1; norm_num at h1
  have n2 : ((e : Q) : Q ⧸ D) ≠ (e * b * a : Q) := fun h => by rw [← h] at h2; norm_num at h2
  have n3 : ((e * a : Q) : Q ⧸ D) ≠ (e * b * a : Q) := fun h => by rw [← h] at h2; linarith
  have m1 : (e : Q ⧸ D) ∈ Z → ((e * a : Q) : Q ⧸ D) ∉ Z := fun h h' => by have := hf1 _ h _ h'; linarith
  have m2 : (e : Q ⧸ D) ∈ Z → ((e * b * a : Q) : Q ⧸ D) ∉ Z := fun h h' => by have := hf1 _ h _ h'; linarith
  have m3 : ((e * a : Q) : Q ⧸ D) ∈ Z → ((e * b * a : Q) : Q ⧸ D) ∉ Z := fun h h' => by
    have := hf1 _ h _ h'; linarith
  by_cases c1 : (e : Q ⧸ D) ∈ Z
  · exact ⟨e, c1, m1 c1, m2 c1, n3, fun R h h' => ⟨h, h'⟩⟩
  by_cases c2 : ((e * a : Q) : Q ⧸ D) ∈ Z
  · have e1 : e * a * a = e := H.aa _
    refine ⟨e * a, c2, by rwa [e1], by rw [H.paba]; exact m3 c2, by rw [e1, H.paba]; exact n2, fun R h h' => ?_⟩
    rw [e1] at h; rw [H.paba] at h'
    exact ⟨R.symm h, R.trans (R.symm h) h'⟩
  · have c3 : ((e * b * a : Q) : Q ⧸ D) ∈ Z := by tauto
    have e1 : ((e * b * a * a : Q) : Q ⧸ D) = e := by rw [H.aa, H.pb]
    have e2 : ((e * b * a * b * a : Q) : Q ⧸ D) = (e * a : Q) := by
      rw [← H.aba, H.aa, H.pb]
    refine ⟨e * b * a, c3, by rwa [e1], by rwa [e2], by rw [e1, e2]; exact n1, fun R h h' => ?_⟩
    rw [e1] at h; rw [e2] at h'
    exact ⟨R.trans (R.symm h) h', R.symm h⟩

end Plan

namespace Over
variable {a b c : G} {D : Subgroup G} {M : ℕ} {φ : G →* Q} (O : Over a b c D M φ)
include O

local notation "ν" => (b * c) ^ M
local notation "D'" => Subgroup.closure {φ b, φ c}

lemma mem_D' (g : G) : φ g ∈ D' ↔ g ∈ D := by
  have hmap : D.map φ = D' := by
    rw [O.hD, MonoidHom.map_closure, Set.image_pair]
  constructor
  · intro h
    rw [← hmap] at h
    obtain ⟨d, hd, h⟩ := Subgroup.mem_map.1 h
    obtain ⟨k, rfl⟩ := O.same h
    exact D.mul_mem (D.zpow_mem (O.ρD M) k) hd
  · intro h; rw [← hmap]; exact Subgroup.mem_map_of_mem _ h

lemma pt_iff (g g' : G) : ((φ g : Q) : Q ⧸ D') = (φ g' : Q) ↔ (g : G ⧸ D) = (g' : G) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, O.mem_D']

/-- The lifted 2-factor. -/
noncomputable def lcol (a b c : G) (φ : G →* Q) (col : Q → Q) (g : G) : G :=
  if col (φ g) = φ a then a else if col (φ g) = φ b then b else c

variable {col : Q → Q} (hv : Valid (φ a) (φ b) (φ c) col)
include hv

omit O in
lemma φ_lcol (g : G) : φ (lcol a b c φ col g) = col (φ g) := by
  unfold lcol
  rcases (hv (φ g)).1 with h | h | h <;> split_ifs <;> simp_all

lemma lcol_iff {s : G} (hs : s = a ∨ s = b ∨ s = c) (g : G) : lcol a b c φ col g = s ↔ col (φ g) = φ s := by
  constructor
  · rintro rfl; exact (φ_lcol hv g).symm
  · intro h
    have I := O.I'
    unfold lcol
    rcases hs with rfl | rfl | rfl <;> rw [h]
    · simp
    · rw [ite_eq_right I.ab.symm, ite_eq_left rfl]
    · rw [ite_eq_right I.ac.symm, ite_eq_right I.bc.symm]

lemma lvalid : Valid a b c (lcol a b c φ col) := by
  intro g
  have h1 : lcol a b c φ col g = a ∨ lcol a b c φ col g = b ∨ lcol a b c φ col g = c := by
    unfold lcol; split_ifs <;> simp
  refine ⟨h1, (O.lcol_iff hv h1 _).2 ?_⟩
  rw [map_mul, φ_lcol hv]; exact (hv _).2

omit hv in
lemma linv (g : G) : lcol a b c φ col (ν * g) = lcol a b c φ col g := by
  unfold lcol; rw [map_mul, O.φν, one_mul]

omit hv in
lemma lreach_ν {g h : G} (k : ℕ) (hgh : (fac a b c (lcol a b c φ col)).Reachable g h) :
    (fac a b c (lcol a b c φ col)).Reachable (ν ^ k * g) (ν ^ k * h) := by
  have inv : ∀ g, lcol a b c φ col (ν ^ k * g) = lcol a b c φ col g := fun g => by
    unfold lcol; rw [map_mul, map_pow, O.φν, one_pow, one_mul]
  refine hgh.map ⟨fun g => ν ^ k * g, ?_⟩
  rintro g h ⟨s, hs, rfl, h1, h2, h3, h4⟩
  exact ⟨s, hs, by rw [mul_assoc], by rwa [inv], fun h => h2 (mul_left_cancel h), h3, by rw [inv]; exact h4⟩

/-- Paths can be lifted. -/
lemma lift_path {x y : Q} (h : (fac (φ a) (φ b) (φ c) col).Reachable x y) (g : G) (hg : φ g = x) :
    ∃ g', φ g' = y ∧ (fac a b c (lcol a b c φ col)).Reachable g g' := by
  obtain ⟨w⟩ := h
  induction w generalizing g with
  | nil => exact ⟨g, hg, SimpleGraph.Reachable.refl _⟩
  | cons hadj _ ih =>
    obtain ⟨s', hs, rfl, h1, -⟩ := Invs.adj_iff hadj
    obtain ⟨s, hs', rfl⟩ : ∃ s, (s = a ∨ s = b ∨ s = c) ∧ φ s = s' := by
      rcases hs with rfl | rfl | rfl
      exacts [⟨a, by simp, rfl⟩, ⟨b, by simp, rfl⟩, ⟨c, by simp, rfl⟩]
    obtain ⟨g', h2, h3⟩ := ih (g * s) (by rw [map_mul, hg])
    refine ⟨g', h2, (O.I.adj (O.lvalid hv) hs' g fun h => h1 ?_).reachable.trans h3⟩
    rw [← hg]; exact ((O.lcol_iff hv hs' g).1 h.symm).symm

omit hv in
/-- The number of copies modulo which two copies of a flag are on one cycle. -/
lemma exists_period [Finite G] (e : G) : ∃ q, 0 < q ∧ ∀ i k : ℕ,
    (fac a b c (lcol a b c φ col)).Reachable (ν ^ i * e) (ν ^ k * e) ↔ i ≡ k [MOD q] := by
  set R := (fac a b c (lcol a b c φ col)).Reachable with hR
  have ex : ∃ q, 0 < q ∧ R (ν ^ q * e) e :=
    ⟨orderOf ν, orderOf_pos _, by rw [pow_orderOf_eq_one, one_mul]⟩
  have hq := Nat.find_spec ex
  have hmin : ∀ k, 0 < k → R (ν ^ k * e) e → Nat.find ex ≤ k := fun k h1 h2 => Nat.find_min' ex ⟨h1, h2⟩
  set q := Nat.find ex
  have mult : ∀ t, R (ν ^ (q * t) * e) e := fun t => by
    induction t with
    | zero => rw [mul_zero, pow_zero, one_mul]
    | succ t ih =>
      have := O.lreach_ν (q * t) hq.2
      rw [← mul_assoc, ← pow_add] at this
      rw [Nat.mul_succ]; exact this.trans ih
  have red : ∀ i, R (ν ^ i * e) (ν ^ (i % q) * e) := fun i => by
    have := O.lreach_ν (i % q) (mult (i / q))
    rwa [← mul_assoc, ← pow_add, Nat.mod_add_div] at this
  refine ⟨q, hq.1, fun i k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have key : ∀ i k, i ≤ k → R (ν ^ i * e) (ν ^ k * e) → i ≡ k [MOD q] := by
      intro i k hik h
      -- go back by `i`
      have h1 : R e (ν ^ (k - i) * e) := by
        have := O.lreach_ν (orderOf ν * i - i) h
        have hi : i ≤ orderOf ν * i := Nat.le_mul_of_pos_left _ (orderOf_pos _)
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hi,
          show orderOf ν * i - i + k = orderOf ν * i + (k - i) by omega, pow_add, pow_mul, pow_orderOf_eq_one,
          one_pow, one_mul, one_mul] at this
        exact this
      have h2 := (h1.trans (red _)).symm
      have h3 : (k - i) % q = 0 := by
        by_contra h0
        have := hmin _ (Nat.pos_of_ne_zero h0) h2
        have := Nat.mod_lt (k - i) hq.1
        omega
      exact (Nat.modEq_iff_dvd' hik).2 (Nat.dvd_of_mod_eq_zero h3)
    rcases le_total i k with h1 | h1
    · exact key i k h1 h
    · exact (key k i h1 h.symm).symm
  · have h1 := red i
    rw [show i % q = k % q from h] at h1
    exact h1.trans (red k).symm

omit hv in
/-- **Lifting.** The plan in `Q` gives a Hamilton cycle of `G`. -/
theorem hamilton_of_plan [Fintype G] [DecidableEq G] {l : ℕ} {Z : Finset (Q ⧸ D')} {F : Finset Q}
    (P : Plan (φ a) (φ b) (φ c) D' l Z F col) (hord : orderOf (φ b * φ c) = M)
    {χ : Q →* ℤˣ} (xa : χ (φ a) = -1) (xb : χ (φ b) = -1) (xc : χ (φ c) = -1)
    {σ : ℤ} (hσ : (c * a) ^ l = ν ^ σ) (ho : Odd σ) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hv := P.good.valid
  have : Finite Q := Finite.of_surjective φ O.surj
  have := Fintype.ofFinite Q
  have I := O.I'
  set col₀ := lcol a b c φ col with hcol₀
  have hH : Hex (φ a) (φ b) D' := ⟨I.a2, I.b2, by simpa only [map_mul] using congrArg φ O.braid,
    Subgroup.subset_closure (by simp)⟩
  have hcD' : φ c ∈ D' := Subgroup.subset_closure (by simp)
  -- the points above `Z`
  let Zu : Finset (G ⧸ D) := univ.filter fun x => ∃ g : G, (g : G ⧸ D) = x ∧ ((φ g : Q) : Q ⧸ D') ∈ Z
  have hZu : ∀ g : G, (g : G ⧸ D) ∈ Zu ↔ ((φ g : Q) : Q ⧸ D') ∈ Z := fun g => by
    simp only [Zu, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨g', h1, h2⟩; rwa [← (O.pt_iff g' g).2 h1]
    · exact fun h => ⟨g, rfl, h⟩
  -- a first triple
  obtain ⟨e₀, he₀, e₁, k1, k2, k3, k4, k5⟩ := P.exists_first hH
  obtain ⟨e, hev, hZ, hx, hy, hxy, h5⟩ : ∃ e : G, e * ν = ν * e ∧ ((φ e : Q) : Q ⧸ D') ∈ Z ∧
      ((φ (e * a) : Q) : Q ⧸ D') ∉ Z ∧ ((φ (e * b * a) : Q) : Q ⧸ D') ∉ Z ∧
      ((φ (e * a) : Q) : Q ⧸ D') ≠ (φ (e * b * a) : Q) ∧
      ∀ R : Setoid (Q ⧸ D'), R (φ e : Q) (φ (e * a) : Q) → R (φ e : Q) (φ (e * b * a) : Q) →
        R (e₀ : Q) (e₀ * φ a : Q) ∧ R (e₀ : Q) (e₀ * φ b * φ a : Q) := by
    obtain ⟨g, rfl⟩ := O.surj e₁
    rcases O.comm_or O.gen g with h | h
    · exact ⟨g, h, k1, by rwa [map_mul], by rwa [map_mul, map_mul], by rwa [map_mul, map_mul, map_mul],
        fun R h1 h2 => k5 R (by rwa [map_mul] at h1) (by rwa [map_mul, map_mul] at h2)⟩
    · have p1 : ((φ (g * b) : Q) : Q ⧸ D') = (φ g : Q) := by rw [map_mul]; exact hH.pb _
      have p2 : φ (g * b * b * a) = φ g * φ a := by rw [O.hex.bb, map_mul]
      have p3 : φ (g * b * a) = φ g * φ b * φ a := by rw [map_mul, map_mul]
      refine ⟨g * b, ?_, by rwa [p1], by rwa [p3], by rwa [p2], by rw [p2, p3]; exact k4.symm, fun R h1 h2 => ?_⟩
      · rw [mul_assoc, O.nb, ← mul_assoc, ← mul_assoc]
        congr 1
        calc g * ν⁻¹ = ν * (ν⁻¹ * g) * ν⁻¹ := by group
          _ = _ := by rw [← h]; group
      · rw [p1, p3] at h1; rw [p1, p2] at h2; exact k5 R h2 h1
  obtain ⟨q, hq0, hq⟩ := O.exists_period (col := col) e
  have ptν : ∀ i : ℕ, ∀ g, φ (ν ^ i * g) = φ g := fun i g => by rw [map_mul, map_pow, O.φν, one_pow, one_mul]
  -- every flag above `Z` is on the cycle of a copy of `e`
  have hall : ∀ g : G, ((φ g : Q) : Q ⧸ D') ∈ Z → ∃ i : ℕ, (fac a b c col₀).Reachable (ν ^ i * e) g := by
    intro g hg
    obtain ⟨g', h1, h2⟩ := O.lift_path hv (P.good.rZ _ _ hZ hg) e rfl
    obtain ⟨z, hz⟩ := O.same h1
    obtain ⟨i, hi⟩ : ∃ i : ℕ, ν ^ z = ν ^ i := by
      have := (isOfFinOrder_of_finite ν).mem_powers_iff_mem_zpowers.2 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers ν) z)
      obtain ⟨i, hi⟩ := this; exact ⟨i, hi.symm⟩
    refine ⟨i, ?_⟩
    rw [hz, hi]; exact O.lreach_ν i h2
  -- the number of cycles is odd
  have hodd : Odd q := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    let h : G → ZMod 2 := fun g => if hg : ((φ g : Q) : Q ⧸ D') ∈ Z then ((hall g hg).choose : ZMod 2) else 0
    have hh : ∀ (g : G) (i : ℕ), ((φ g : Q) : Q ⧸ D') ∈ Z → (fac a b c col₀).Reachable (ν ^ i * e) g → h g = (i : ZMod 2) := by
      intro g i hg hi
      have h1 := (hall g hg).choose_spec
      simp only [h, dite_eq_left hg]
      have h2 := ((hq _ _).1 (h1.trans hi.symm)).of_dvd heven.two_dvd
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
    refine Nat.not_even_iff_odd.2 ?_ P.even
    refine O.odd_card (h := h) (fun g hg => ?_) hord hv P.tog P.stay (fun g s hs hg hne => ?_) xa xb xc hσ ho
    · obtain ⟨i, hi⟩ := hall g hg
      have h1 := O.lreach_ν 1 hi
      rw [← mul_assoc, ← pow_add, pow_one] at h1
      rw [hh g i hg hi, hh _ (1 + i) (by rw [map_mul, O.φν, one_mul]; exact hg) h1]
      push_cast; ring
    · obtain ⟨i, hi⟩ := hall g hg
      have h1 : (fac a b c col₀).Adj g (g * s) := O.I.adj (O.lvalid hv) hs g fun h => hne ((O.lcol_iff hv hs g).1 h.symm).symm
      have h2 : ((φ (g * s) : Q) : Q ⧸ D') ∈ Z := by
        rcases hs with rfl | rfl | rfl
        · by_cases h3 : col (φ g) = φ s
          · exact absurd h3.symm hne
          · rw [map_mul]; exact (P.stay _ h3).2
        · rw [map_mul, QuotientGroup.mk_mul_of_mem _ hH.b_mem]; exact hg
        · rw [map_mul, QuotientGroup.mk_mul_of_mem _ hcD']; exact hg
      rw [hh g i hg hi, hh _ i h2 (hi.trans h1.reachable)]
  -- off `Z` nothing is changed
  have hoff : ∀ g : G, col₀ g ≠ a → (g : G ⧸ D) ∈ Zu ∧ ((g * a : G) : G ⧸ D) ∈ Zu := fun g hg => by
    have := P.stay (φ g) fun h => hg ((O.lcol_iff hv (by simp) g).2 h)
    exact ⟨(hZu _).2 this.1, (hZu _).2 (by rw [map_mul]; exact this.2)⟩
  have L : Gather a b c D M col₀ (Zu : Set (G ⧸ D)) e q :=
    { O.toCentral with
      val := O.lvalid hv
      inv := O.linv
      off := fun g hg => by by_contra h; exact hg (hoff g h).1
      leave := fun g _ hg => by by_contra h; exact hg (hoff g h).2
      stay := fun g _ h => (hoff g h).2
      even := hev
      eZ := (hZu _).2 hZ
      xZ := fun h => hx ((hZu _).1 h)
      yZ := fun h => hy ((hZu _).1 h)
      xy := fun h => hxy ((O.pt_iff _ _).2 h)
      odd := hodd
      sep := fun i hi k hk h => by
        have := (hq i k).1 h
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at this
      all := fun g hg => by
        obtain ⟨i, hi⟩ := hall g ((hZu g).1 hg)
        exact ⟨i % q, Nat.mod_lt _ hq0, ((hq _ _).2 (Nat.mod_modEq i q)).trans hi⟩ }
  let Z' : Finset (G ⧸ D) := insert ((e * a : G) : G ⧸ D) (insert ((e * b * a : G) : G ⧸ D) Zu)
  have hZ' : ∀ x, x ∈ (Z' : Set (G ⧸ D)) ↔ x ∈ (Zu : Set (G ⧸ D)) ∨ x = (e * a : G) ∨ x = (e * b * a : G) := fun x => by
    simp only [Z', mem_coe, mem_insert]; tauto
  -- the rest of the forest
  choose out hout using O.surj
  let F' : Finset G := (F.erase e₀).image out
  have hF' : F'.card + 1 = F.card := by
    rw [card_image_of_injective _ fun x y h => by rw [← hout x, h, hout], card_erase_add_one he₀]
  let ψ : Q ⧸ D' → G ⧸ D := fun x => (out x.out : G)
  have hψ : ∀ g : G, ψ (φ g : Q) = (g : G ⧸ D) := fun g => by
    refine (O.pt_iff _ _).1 ?_
    rw [hout]; exact QuotientGroup.out_eq' _
  have hψb : Function.Bijective ψ := by
    constructor
    · intro x y h
      have h1 := (O.pt_iff _ _).2 h
      rw [hout, hout] at h1
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
    · intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨_, hψ g⟩
  have hcardQ : Nat.card (Q ⧸ D') = Nat.card (G ⧸ D) := Nat.card_eq_of_bijective ψ hψb
  have hZcard : Zu.card = Z.card := by
    have : Zu = Z.image ψ := by
      ext x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      change ((g : G) : G ⧸ D) ∈ Zu ↔ _
      rw [hZu, mem_image]
      constructor
      · exact fun h => ⟨_, h, hψ g⟩
      · rintro ⟨y, h1, h2⟩
        have := hψb.1 (h2.trans (hψ g).symm)
        rwa [← this]
    rw [this, card_image_of_injective _ hψb.1]
  have hZ'card : Z'.card = Z.card + 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, hZcard]
    · exact L.yZ
    · rw [mem_insert, not_or]; exact ⟨L.xy, L.xZ⟩
  have hjoin : JoinsAll a b (Z' : Set (G ⧸ D)) F' := by
    intro R hR x y
    have hm : ∀ x, x ∈ Zu ∨ x = ((e * a : G) : G ⧸ D) ∨ x = ((e * b * a : G) : G ⧸ D) → x ∈ (Z' : Set (G ⧸ D)) :=
      fun x h => (hZ' x).2 h
    have key := P.joins (Setoid.comap ψ R) ⟨fun p hp p' hp' => ?_, fun g hg => ?_⟩
    · obtain ⟨x, rfl⟩ := hψb.2 x
      obtain ⟨y, rfl⟩ := hψb.2 y
      exact key x y
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective p'
      obtain ⟨g, rfl⟩ := O.surj g
      obtain ⟨g', rfl⟩ := O.surj g'
      change R (ψ (φ g : Q)) (ψ (φ g' : Q))
      rw [hψ, hψ]
      exact hR.1 _ (hm _ (Or.inl ((hZu _).2 hp))) _ (hm _ (Or.inl ((hZu _).2 hp')))
    · by_cases h : g = e₀
      · subst h
        have he := hm _ (Or.inl ((hZu e).2 hZ))
        refine h5 (Setoid.comap ψ R) ?_ ?_
        · change R (ψ (φ e : Q)) (ψ (φ (e * a) : Q))
          rw [hψ, hψ]; exact hR.1 _ he _ (hm _ (Or.inr (Or.inl rfl)))
        · change R (ψ (φ e : Q)) (ψ (φ (e * b * a) : Q))
          rw [hψ, hψ]; exact hR.1 _ he _ (hm _ (Or.inr (Or.inr rfl)))
      · have h1 := hR.2 (out g) (mem_image_of_mem _ (mem_erase.2 ⟨h, hg⟩))
        have e1 : g = φ (out g) := (hout g).symm
        have e2 : g * φ a = φ (out g * a) := by rw [map_mul, hout]
        have e3 : g * φ b * φ a = φ (out g * b * a) := by rw [map_mul, map_mul, hout]
        constructor
        · change R (ψ (g : Q)) (ψ (g * φ a : Q))
          rw [e2, hψ, congrArg (fun x : Q => ψ (x : Q)) e1, hψ]; exact h1.1
        · change R (ψ (g : Q)) (ψ (g * φ b * φ a : Q))
          rw [e3, hψ, congrArg (fun x : Q => ψ (x : Q)) e1, hψ]; exact h1.2
  exact O.hex.hamiltonian O.I O.hD ⟨_, mem_insert_self _ _⟩ (L.good hZ') hjoin (by
    rw [hZ'card, ← hcardQ, ← P.card]; omega)

end Over
end VertexLink

#print axioms VertexLink.Over.hamilton_of_plan
