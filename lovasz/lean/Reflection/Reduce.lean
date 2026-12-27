import Reflection.Odd
import Reflection.Tree

/-! From hexagons chosen for the special cycles to a spanning tree of hexagons on all cycles of the
2-factor (`ODD_OVERLAP.md`, 5.5 and 5.6). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The cycle of (one element of) a point. It is used for clean points only. -/
noncomputable def cy (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (p : G ⧸ D) : Cyl a b c g i neg := cyl a b c g i neg (Quotient.out p)

/-- **Special** cycles: those through dirty points. -/
def Spc (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (z : Cyl a b c g i neg) : Prop :=
  ∃ x, z = cyl a b c g i neg x ∧ Dirty a b c D g i neg (rep a b c D g i x)

/-- Points that the tree on bags avoids. -/
def Av (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (Rm : Set (Cyl a b c g i neg)) (p : G ⧸ D) : Prop :=
  Dirty a b c D g i neg p ∨ cy a b c D g i neg p ∈ Rm

/-- **Chosen hexagons** `E₀`. The cycles in `Rm`, among them all special ones, are joined by them to
cycles outside `Rm`; as many as in a forest. -/
structure Red (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (E₀ : Finset G) (Rm : Set (Cyl a b c g i neg)) : Prop where
  card : Rm.ncard = 2 * E₀.card
  spc : ∀ z, Spc a b c D g i neg z → z ∈ Rm
  free : ∀ e ∈ E₀, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a
  join : ∀ Q : Setoid (Cyl a b c g i neg), (∀ e ∈ E₀,
    Q (cyl a b c g i neg e) (cyl a b c g i neg (e * a)) ∧
    Q (cyl a b c g i neg e) (cyl a b c g i neg (e * b * a))) → ∀ z ∈ Rm, ∃ w, w ∉ Rm ∧ Q z w

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

omit xb xc E in
/-- A hexagon without a point of the curve is untouched. -/
lemma untouched_of {e : G} (h : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b e)) :
    ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a := by
  intro x hx0
  rw [hx_iff H] at hx0
  refine ShortChains.col_a ?_ ?_
  · rintro ⟨k, j, hj, rfl | rfl⟩
    · exact h k ⟨_, hx0, p_pow H _ _⟩
    · exact h k ⟨_, hx0, by rw [pc H, p_pow H]⟩
  · rintro ⟨u, hu, h1⟩
    have h3 : hx a b u = hx a b e := by
      rcases h1 with rfl | rfl
      · exact hx0
      · rwa [hx_b H] at hx0
    rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, j, -, -, -, -, -, x', h4, h5⟩
    · refine h k ⟨g k * (c * b) ^ (i k + 1), ?_, p_pow H _ _⟩
      rw [← h3, nxt, hx_a H, hx_b H]
    · refine h k ⟨x' * a, ?_, h5⟩
      rw [hx_a H, ← h3]
      rcases h4 with rfl | rfl
      exacts [rfl, hx_b H _]

variable [Finite G]
include I xa

lemma cy_eq {x : G} (h : ¬ Dirty a b c D g i neg (x : G ⧸ D)) :
    cy a b c D g i neg (x : G ⧸ D) = cyl a b c g i neg x :=
  (cyl_eq.2 (full_clean H I xa xb xc E R h (QuotientGroup.out_eq' _))).symm

lemma cy_iff {p q : G ⧸ D} (hp : ¬ Dirty a b c D g i neg p) (hq : ¬ Dirty a b c D g i neg q) :
    cy a b c D g i neg p = cy a b c D g i neg q ↔ Sm a b c D g i p q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [cy_eq H I xa xb xc E R hp, cy_eq H I xa xb xc E R hq, cyl_eq, reach_iff H I xa xb xc E R hp hq]

lemma not_spc {x : G} (h : ¬ Dirty a b c D g i neg (x : G ⧸ D)) :
    ¬ Spc a b c D g i neg (cyl a b c g i neg x) := by
  rintro ⟨y, h1, h2⟩
  have := dirty_reach H xb xc E R (cyl_eq.1 h1).symm h2
  rw [rep_clean H xb xc E R h] at this
  exact h this

/-- A cycle that is not special is that of a clean point. -/
lemma exists_clean {z : Cyl a b c g i neg} (h : ¬ Spc a b c D g i neg z) :
    ∃ p, ¬ Dirty a b c D g i neg p ∧ cy a b c D g i neg p = z := by
  induction z using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
  have h1 : ¬ Dirty a b c D g i neg (rep a b c D g i x) := fun h1 => h ⟨x, rfl, h1⟩
  obtain ⟨y, -, h2, h3⟩ := rep_reach H I xa xb xc E R x
  refine ⟨rep a b c D g i x, h1, ?_⟩
  rw [← h2] at h1 ⊢
  rw [cy_eq H I xa xb xc E R h1]
  exact cyl_eq.2 h3.symm

theorem tree_of_red [Fintype G] {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {J M : ℕ} (hJ : Common a D J)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M) (hm : 2000 * (M + 2 * J) ≤ orderOf (c * b))
    (hm0 : 30000 ≤ orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, E₀ ⊆ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) := by
  have hodd := odd_cycles H I xa xb xc E R hv
  let W : Type u := {z : Cyl a b c g i neg // z ∉ Rm}
  have hW : Nat.card W + 2 * E₀.card = Nat.card (Cyl a b c g i neg) := by
    rw [← K.card, add_comm]
    have := Set.ncard_add_ncard_compl Rm
    rwa [← Nat.card_coe_set_eq Rmᶜ] at this
  have hWodd : Odd (Nat.card W) := by
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n - E₀.card, by omega⟩
  have hWne : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.1 h
    rw [Nat.card_of_isEmpty] at hWodd
    exact absurd hWodd (by decide)
  obtain ⟨w₀⟩ := hWne
  let bag : G ⧸ D → W := fun p => if h : cy a b c D g i neg p ∉ Rm then ⟨_, h⟩ else w₀
  let X₀ : Finset (G ⧸ D) := (Set.toFinite {p | Av a b c D g i neg Rm p}).toFinset
  have hX : ∀ p, p ∉ X₀ ↔ ¬ Dirty a b c D g i neg p ∧ cy a b c D g i neg p ∉ Rm := fun p => by
    simp only [X₀, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Av, not_or]
  have hbag : ∀ p, p ∉ X₀ → (bag p).1 = cy a b c D g i neg p := fun p hp => by
    simp only [bag]; rw [dite_eq_left ((hX p).1 hp).2]
  have hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q := fun p q hp hq h => by
    have := congrArg Subtype.val h
    rw [hbag p hp, hbag q hq] at this
    exact (cy_iff H I xa xb xc E R ((hX p).1 hp).1 ((hX q).1 hq).1).1 this
  have hXc : X₀.card ≤ M := by
    rwa [Set.ncard_eq_toFinset_card {p | Av a b c D g i neg Rm p}] at hM
  have B : Bags2 a D X₀ bag (orderOf (c * b)) := by
    refine ⟨fun w => ?_, fun w => ?_, fun p hp => ?_, by omega, ?_⟩
    · obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R fun h => w.2 (K.spc _ h)
      have h3 : p ∉ X₀ := (hX p).2 ⟨h1, by rw [h2]; exact w.2⟩
      exact ⟨p, h3, Subtype.ext (by rw [hbag p h3, h2])⟩
    · by_cases h0 : ∃ p, p ∉ X₀ ∧ bag p = w
      swap
      · have h1 : {p | p ∉ X₀ ∧ bag p = w} = ∅ := Set.eq_empty_of_forall_notMem fun p hp => h0 ⟨p, hp⟩
        have h2 : {p | p ∉ X₀ ∧ bag p = w}.ncard = 0 := by rw [h1, Set.ncard_empty]
        omega
      obtain ⟨p, hp, hpw⟩ := h0
      have hs : ∃ q₀, {q | q ∉ X₀ ∧ bag q = w} ⊆ {p, q₀} := by
        have key : ∀ q, q ∉ X₀ ∧ bag q = w → q = p ∨ Bd a b c D g i p q := fun q hq =>
          hsm p q hp hq.1 (hpw.trans hq.2.symm)
        by_cases h1 : ∃ q₀, Bd a b c D g i p q₀
        · obtain ⟨q₀, h1⟩ := h1
          exact ⟨q₀, fun q hq => (key q hq).imp id fun h =>
            clean_uniq H xb xc E R ((hX p).1 hp).1 h1 h⟩
        · push Not at h1
          exact ⟨p, fun q hq => Or.inl ((key q hq).resolve_right (h1 q))⟩
      obtain ⟨q₀, hs⟩ := hs
      have h1 := Set.ncard_le_ncard hs (Set.toFinite _)
      have h2 := Set.ncard_insert_le p {q₀}
      rw [Set.ncard_singleton] at h2
      omega
    · have h : {q | BagTree.Nb a D p q ∧ (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)} ⊆
          (X₀ : Set (G ⧸ D)) ∪ ⋃ k, {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q} := by
        rintro q ⟨h1, h2⟩
        by_cases hq : q ∈ X₀
        · exact Or.inl hq
        obtain ⟨r, hr, hrq, hb⟩ := h2.resolve_left hq
        obtain ⟨k, h4⟩ := (hsm q r hq hr hb.symm).resolve_left hrq
        exact Or.inr (Set.mem_iUnion.2 ⟨k, h1, h4.nbr H xb xc E R⟩)
      have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h4 := ncard_iUnion_le' (n := J)
        (s := fun k => {q | Nb a D p q ∧ Nb a D (g k : G ⧸ D) q})
        fun k => hJ _ _ fun h => ((hX p).1 hp).1 (Or.inl (Or.inl ⟨k, h⟩))
      rw [ZMod.card] at h4
      rw [Set.ncard_coe_finset] at h1
      omega
    · have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2} ⊆
          Set.range fun t : (ZMod 2 × Fin (orderOf (c * b))) × Bool =>
            (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
              ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D)) := by
        rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
        obtain ⟨k, j, s, h0, hj, h5, h6⟩ := (hsm p q h1 h2 h4).resolve_left (Ne.symm h3)
        exact ⟨((k, ⟨j, by have := R.turn k; omega⟩), s), Prod.ext h5.symm h6.symm⟩
      have h1 := Set.ncard_le_ncard h (Set.toFinite _)
      have h4 := ncard_range_le fun t : (ZMod 2 × Fin (orderOf (c * b))) × Bool =>
              (((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) t.2 : G) : G ⧸ D),
                ((nb a b (g t.1.1 * (c * b) ^ t.1.2.1) (!t.2) : G) : G ⧸ D))
      simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin] at h4
      omega
  obtain ⟨S, s1, s2, s3⟩ := exists_tree2 (V := W) H E B hD rfl hm0 hWodd
  have hcl : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (x : G ⧸ D) ∉ X₀ := fun e he x hx' =>
    (s1 e he).1 _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩)
  refine ⟨E₀ ∪ S, Finset.subset_union_left, fun e he => ?_, fun Q hQ => ?_, ?_⟩
  · rcases Finset.mem_union.1 he with he | he
    · exact K.free e he
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨y, h1, h2⟩ := hk
      have := (hX _).1 (hcl e he y h1)
      rw [h2] at this
      exact this.1 (dirtyP k)
  · have key : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (bag (x : G ⧸ D)).1 = cyl a b c g i neg x :=
      fun e he x hx' => by
        have := hcl e he x hx'
        rw [hbag _ this, cy_eq H I xa xb xc E R ((hX _).1 this).1]
    have j1 := s2 (Q.comap Subtype.val) (fun e he => by
      have h1 := hQ e (Finset.mem_union_right _ he)
      rw [← key e he e rfl, ← key e he (e * a) (hx_a H e),
        ← key e he (e * b * a) (by rw [hx_a H, hx_b H])] at h1
      exact h1)
    have j2 : ∀ z : Cyl a b c g i neg, ∃ w, w ∉ Rm ∧ Q z w := fun z => by
      by_cases hz : z ∈ Rm
      · exact K.join Q (fun e he => hQ e (Finset.mem_union_left _ he)) z hz
      · exact ⟨z, hz, Q.refl z⟩
    intro x y
    obtain ⟨x', h1, h2⟩ := j2 x
    obtain ⟨y', h3, h4⟩ := j2 y
    exact Q.trans h2 (Q.trans (j1 ⟨x', h1⟩ ⟨y', h3⟩) (Q.symm h4))
  · have := Finset.card_union_le E₀ S
    omega

end

end Reflection
