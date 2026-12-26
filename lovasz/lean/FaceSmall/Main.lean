import FaceSmall.Group
import FaceAny.Main
import Face.Repeated

/-! The Hamilton cycle that follows from Theorem 1 of `lovasz/FACE_SMALL.md`, and Corollary 4 of
`lovasz/FACE_ANY.md` for faces that visit points several times. -/

namespace FaceSmall

universe u

open Finset HardCase PathTheorem
open HardCase.Pts (cod cod_smul)
open TheoremD (Invs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The points of the face `⟨a, c⟩` that are neighbours of the point `D`. -/
def faceNbrs (a c : G) (D : Subgroup G) : Set (G ⧸ D) :=
  {p | (∃ x ∈ D, p = (x * a : G)) ∧ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p}

/-- Two points of a triple are neighbours. -/
lemma arc_of_tri (H : Pts a b c D) {g : G} {p q : G ⧸ D} (hp : p ∈ tri a b D g)
    (hq : q ∈ tri a b D g) (hne : p ≠ q) : FaceAny.Arc a D p q := by
  obtain ⟨h, rfl, ht⟩ := H.exists_flag hp
  rw [← ht] at hq
  simp only [tri, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨h, rfl, rfl⟩
  · exact ⟨h * b, H.pb h, rfl⟩

variable [Fintype G]

/-- Each point of the face has the same number of neighbours on the face. -/
lemma card_face_nbrs {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) {z : G ⧸ D}
    (hz : z ∈ Z) : (Z.filter fun y => FaceAny.Arc a D z y).card = (faceNbrs a c D).ncard := by
  obtain ⟨e, he, rfl⟩ := (hZ z).1 hz
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine card_bij (fun q _ => e • q) (fun q hq => ?_) (fun _ _ _ _ h => MulAction.injective e h)
    fun q hq => ?_
  · obtain ⟨⟨x, hx, rfl⟩, f, hf, h1⟩ := Set.mem_toFinset.1 hq
    refine mem_filter.2 ⟨(hZ _).2 ⟨e * f, Subgroup.mul_mem _ he hf, ?_⟩, e * x,
      QuotientGroup.mk_mul_of_mem e hx, by rw [mul_assoc]; rfl⟩
    rw [← h1]; rfl
  · obtain ⟨h1, g, h2, rfl⟩ := mem_filter.1 hq
    obtain ⟨f, hf, h3⟩ := (hZ _).1 h1
    refine ⟨((e⁻¹ * g * a : G) : G ⧸ D), Set.mem_toFinset.2 ⟨⟨e⁻¹ * g, QuotientGroup.eq.1 h2.symm,
      rfl⟩, e⁻¹ * f, Subgroup.mul_mem _ (Subgroup.inv_mem _ he) hf, ?_⟩, ?_⟩
    · have := congrArg (fun p => e⁻¹ • p) h3
      simpa only [Pts.smul_mk, mul_assoc] using this
    · change ((e * (e⁻¹ * g * a) : G) : G ⧸ D) = _
      congr 1; group

/-- `p ≤ lJ/2`: a point of the face has `J` neighbours on the face. -/
lemma blocked_le (H : Pts a b c D) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) :
    2 * blocked a b D Z ≤ Z.card * (faceNbrs a c D).ncard * unit a D := by
  have h1 : ∑ z ∈ Z, ∑ y ∈ Z.filter (fun y => FaceAny.Arc a D z y),
      (univ.filter fun g => z ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤
      Z.card * (faceNbrs a c D).ncard * unit a D := by
    rw [mul_assoc, ← smul_eq_mul Z.card]
    refine sum_le_card_nsmul _ _ _ fun z hz => ?_
    rw [← card_face_nbrs hZ hz, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y hy => cod_le H z y ?_
    rintro rfl
    exact (FaceAny.arcTr H).irr _ (mem_filter.1 hy).2
  refine le_trans ?_ h1
  have h2 : ∑ z ∈ Z, ∑ y ∈ Z.filter (fun y => FaceAny.Arc a D z y),
      (univ.filter fun g => z ∈ tri a b D g ∧ y ∈ tri a b D g).card =
      ∑ g : G, ∑ z ∈ Z, ∑ y ∈ Z.filter (fun y => FaceAny.Arc a D z y),
        if z ∈ tri a b D g ∧ y ∈ tri a b D g then 1 else 0 := by
    rw [sum_congr rfl fun z _ => (sum_congr rfl fun y _ => card_filter _ _).trans Finset.sum_comm,
      Finset.sum_comm]
  rw [h2, blocked, card_filter, mul_sum]
  refine sum_le_sum fun g _ => ?_
  split_ifs with h
  swap
  · exact Nat.zero_le _
  obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 h
  have hp : p ∈ (tri a b D g).filter fun p => p ∈ Z := by rw [he]; simp
  have hq : q ∈ (tri a b D g).filter fun p => p ∈ Z := by rw [he]; simp
  obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
  obtain ⟨hq, hqZ⟩ := mem_filter.1 hq
  have key : ∀ p q, p ∈ tri a b D g → q ∈ tri a b D g → q ∈ Z → p ≠ q →
      1 ≤ ∑ y ∈ Z.filter (fun y => FaceAny.Arc a D p y),
        if p ∈ tri a b D g ∧ y ∈ tri a b D g then 1 else 0 := by
    intro p q hp hq hqZ hne
    refine le_trans ?_ (single_le_sum (f := fun y => if p ∈ tri a b D g ∧ y ∈ tri a b D g then 1
      else 0) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hqZ, arc_of_tri H hp hq hne⟩))
    simp [hp, hq]
  have h3 : ({p, q} : Finset (G ⧸ D)) ⊆ Z := by
    intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  refine le_trans ?_ (sum_le_sum_of_subset h3)
  rw [sum_pair hpq]
  have := key p q hp hq hqZ hpq
  have := key q p hq hp hpZ hpq.symm
  omega

/-- The forest for the points of a face `⟨a, c⟩`. `J` is the number of neighbours of the point `D` on
the face. -/
theorem face_forest (H : Pts a b c D) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p)
    (hv : Even (Nat.card (G ⧸ D))) (hZe : Even Z.card) (hZd : 2 * Z.card ≤ (nbrs a D).ncard)
    (hJ : 40 ≤ (nbrs a D).ncard ∨
      4 ≤ Z.card ∧ Z.card * (faceNbrs a c D).ncard + 2 < 2 * (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have h0 : 0 < Z.card := card_pos.2 ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
  rcases hJ with hJ | ⟨h4, hJ⟩
  · exact FaceAny.forest H hJ hv hZe (by obtain ⟨k, hk⟩ := hZe; omega) hZd
  · have hd : 8 ≤ (nbrs a D).ncard := by omega
    refine forest H hd hv hZe h4 hZd ?_
    have h1 := blocked_le H hZ
    obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
    have h2 := Nat.mul_lt_mul_of_pos_right hJ (toSys H hs hd h4).wpos
    rw [add_mul, mul_assoc 2 (nbrs a D).ncard] at h2
    omega

end

/-- The conditions on the numbers: `d ≥ 40`, or there are at least four points on the face and a point
of the face has at most three neighbours there, or four if there are at most `d/2 - 1` points. -/
lemma few {l J d : ℕ} (hl : 2 * l ≤ d) (h : 40 ≤ d ∨ 4 ≤ l ∧ (J ≤ 3 ∨ J = 4 ∧ 2 * l + 2 ≤ d)) :
    40 ≤ d ∨ 4 ≤ l ∧ l * J + 2 < 2 * d := by
  rcases h with h | ⟨h4, h | ⟨rfl, h⟩⟩
  · exact Or.inl h
  · have := Nat.mul_le_mul_left l h
    omega
  · omega

/-- **Corollary** of `lovasz/FACE_SMALL.md`, with its condition `p < d - 1`. A finite group is generated
by distinct involutions `a, b, c` with `(ab)³ = 1`. Points are the cosets of `D = ⟨b, c⟩`, `d` is the
number of neighbours of a point, and `Z` is the set of points of the face `⟨a, c⟩`. Let `|ac|` be even,
`4 ≤ |ac| ≤ d/2`, and let the face visit `|ac|` different points. Let fewer than `d - 1` units of
triples have exactly two points in `Z`: `blocked` counts their flags, and `unit` the flags of the triples
on a pair of neighbours. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_few_blocked {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : Even (orderOf (a * c))) (hl4 : 4 ≤ orderOf (a * c)) (d : ℕ)
    (hd : {p : G ⧸ Subgroup.closure {b, c} |
      ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard = d)
    (hld : 2 * orderOf (a * c) ≤ d)
    (hface : ∀ r ∈ Subgroup.zpowers (a * c), r ∈ Subgroup.closure {b, c} → r = 1)
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
      (e : G ⧸ Subgroup.closure {b, c}) = p)
    (hp : blocked a b (Subgroup.closure {b, c}) Z + unit a (Subgroup.closure {b, c}) <
      d * unit a (Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hodd
  swap
  · exact HardCase.cycle_of_odd I ha hb hc hgen h3 (Nat.not_even_iff_odd.2 hodd)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  have hcard := FaceAny.card_visited I hcD hface hZ
  have hd' : (nbrs a (Subgroup.closure {b, c})).ncard = d := hd
  obtain ⟨S, hS, hSc⟩ := forest ⟨HX, I.c2, rfl, hgen, haD⟩ (Z := Z) (by omega) hv (hcard ▸ hl)
    (hcard ▸ hl4) (by omega) (by rw [hd']; exact hp)
  exact HX.hamiltonian I rfl ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩ (FaceAny.gadget_good I rfl
    hface fun p => by rw [Finset.mem_coe]; exact hZ p) hS hSc

/-- The Corollary of `lovasz/FACE_SMALL.md` with conditions that are read off the face. A finite group is generated by distinct involutions
`a, b, c` with `(ab)³ = 1`. Points are the cosets of `D = ⟨b, c⟩`, `d` is the number of neighbours
`xaD`, `x ∈ D`, of the point `D`, and `J` of them lie on the face `⟨a, c⟩`. Let `|ac|` be even,
`|ac| ≤ d/2`, and let the face visit `|ac|` different points. If `d ≥ 40`, or if `|ac| ≥ 4` (so `d ≥ 8`)
and `J ≤ 3`, or `J = 4` and `|ac| ≤ d/2 - 1`, the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_face {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : Even (orderOf (a * c))) (d J : ℕ)
    (hd : {p : G ⧸ Subgroup.closure {b, c} |
      ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard = d)
    (hJ : {p : G ⧸ Subgroup.closure {b, c} | (∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)) ∧
      ∃ e ∈ Subgroup.closure ({a, c} : Set G), (e : G ⧸ Subgroup.closure {b, c}) = p}.ncard = J)
    (hld : 2 * orderOf (a * c) ≤ d)
    (hcond : 40 ≤ d ∨ 4 ≤ orderOf (a * c) ∧ (J ≤ 3 ∨ J = 4 ∧ 2 * orderOf (a * c) + 2 ≤ d))
    (hface : ∀ r ∈ Subgroup.zpowers (a * c), r ∈ Subgroup.closure {b, c} → r = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hodd
  swap
  · exact HardCase.cycle_of_odd I ha hb hc hgen h3 (Nat.not_even_iff_odd.2 hodd)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) := Finset.univ.filter fun p =>
    ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure {b, c}) = p
  have hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
    ((e : G) : G ⧸ Subgroup.closure {b, c}) = p := fun p => by simp [Z]
  have hcard := FaceAny.card_visited I hcD hface hZ
  obtain ⟨S, hS, hSc⟩ := face_forest ⟨HX, I.c2, rfl, hgen, haD⟩ hZ hv (hcard ▸ hl)
    (by rw [hcard]; exact hld.trans_eq hd.symm) (by
      rw [hcard]
      have := few hld hcond
      rw [← hd, ← hJ] at this
      exact this)
  exact HX.hamiltonian I rfl ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩ (FaceAny.gadget_good I rfl
    hface fun p => by rw [Finset.mem_coe]; exact hZ p) hS hSc

/-- **Corollary 4** of `lovasz/FACE_ANY.md`, with the weaker conditions of `FACE_SMALL.md`: the face
may visit each point several times. `K = ⟨ac⟩ ∩ ⟨bc⟩` has `k` elements, `(bc)^(|bc|/k) = (ac)^u`, no
power of `ac` is of the form `(bc)^j c`, and `gcd(k, u - 1) = 1`. The number `l = |ac|/k` of points on the
face is even and at most `d/2`. With `d` and `J` as in `hamilton_cycle_of_face`, let `d ≥ 40`, or let
`l ≥ 4` and `J ≤ 3`, or `J = 4` and `l ≤ d/2 - 1`. Then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_repeated {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (u : ℤ) (k l d J : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u)
    (hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c) (hcop : IsCoprime (k : ℤ) (u - 1))
    (hlk : orderOf (a * c) / k = l) (hl : Even l)
    (hd : {p : G ⧸ Subgroup.closure {b, c} |
      ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard = d)
    (hJ : {p : G ⧸ Subgroup.closure {b, c} | (∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)) ∧
      ∃ e ∈ Subgroup.closure ({a, c} : Set G), (e : G ⧸ Subgroup.closure {b, c}) = p}.ncard = J)
    (hld : 2 * l ≤ d) (hcond : 40 ≤ d ∨ 4 ≤ l ∧ (J ≤ 3 ∨ J = 4 ∧ 2 * l + 2 ≤ d)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  subst hk
  refine Face.hamilton_of_repeated a b c ha hb hc hab hac hbc hgen h3 u hu hrefl hcop
    fun H hv Z hZ hZc => ?_
  have hZc : Z.card = l := hZc.trans hlk
  refine face_forest H hZ hv (hZc ▸ hl) (by rw [hZc]; exact hld.trans_eq hd.symm) ?_
  rw [hZc]
  have := few hld hcond
  rw [← hd, ← hJ] at this
  exact this

end FaceSmall

#print axioms FaceSmall.forest
#print axioms FaceSmall.hamilton_cycle_of_few_blocked
#print axioms FaceSmall.hamilton_cycle_of_face
#print axioms FaceSmall.hamilton_cycle_of_repeated
