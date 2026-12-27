import FaceOverlap.Flags
import FaceOverlap.Large

/-! Theorems 3 and 5 of `lovasz/FACE_OVERLAP.md`: merging a set `Z` of any size to one point. -/

namespace FaceOverlap

universe u

open Finset HardCase
open HardCase.Pts (Kept card_kept)
open FaceAny (np μ K μ_card np_pos Arc)
open FaceSmall (unit unit_mul phi blocked)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- A forest that joins everything, or a normal form. -/
lemma forest_or {V T : Type u} [Fintype V] [Finite T] {τ : T → Finset V} (h3 : ∀ t, (τ t).card = 3)
    (hodd : Odd (Fintype.card V)) (hn : Normal τ → False) :
    ∃ S : Finset T, (∀ x y, joinS τ (S : Set _) x y) ∧ 2 * S.card + 1 = Fintype.card V := by
  rcases forest_or_normal Graphic.graphicParity τ h3 hodd with ⟨S, hS, hcard⟩ | ⟨⟨N⟩⟩
  · refine ⟨S, ?_, hcard⟩
    rw [IsForest, Nat.card_eq_fintype_card] at hS
    have h4 : classes (joinS τ (S : Set _)) = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.1 h4).1
    exact fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))
  · exact (hn N).elim

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {Z : Finset (G ⧸ D)}

lemma merge_proj (hZ : Z.Nonempty) : Merge Z fun g : G => proj Z (g : G ⧸ D) where
  out g g' h := by
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    exact (proj_inj e).resolve_right fun h' => h h'.1
  surj x := by
    obtain ⟨p, hp⟩ := proj_surj hZ x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨g, hp⟩

section
variable [Fintype G] (H : Pts a b c D)
include H

omit H in
lemma new_proj (hZ : Z.Nonempty) : new Z (fun g : G => proj Z (g : G ⧸ D)) = {none} := by
  ext x
  simp only [new, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨g, h, rfl⟩; exact proj_none.2 h
  · rintro rfl
    obtain ⟨p, hp⟩ := hZ
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨g, hp, proj_none.2 hp⟩

/-- If the triples with `Z` merged to one point have no normal form, there is a forest. -/
lemma forest_one (hZ : Z.Nonempty) (hv : Even (Nat.card (G ⧸ D) + Z.card))
    (hn : Normal (trip a b D Z fun g : G => proj Z (g : G ⧸ D)) → False) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have M := merge_proj (D := D) hZ
  have hV := card_new M
  rw [new_proj hZ, card_singleton] at hV
  obtain ⟨S, hS, hc⟩ := forest_or (M.trip_card H) (by
    obtain ⟨x, hx⟩ := hv
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨z, hz⟩ := h
    omega) hn
  refine ⟨S.image Subtype.val, Pts.joinsAll hZ ?_, ?_⟩
  · have e : Pts.ctri a b D Z = trip a b D Z fun g : G => proj Z (g : G ⧸ D) := by
      funext t
      unfold Pts.ctri trip tri
      ext x
      simp
    rw [e]; exact hS
  · rw [card_image_of_injective _ Subtype.val_injective]
    omega

omit H [Fintype G] in
lemma Z_nonempty (h3 : ∃ g, Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z) : Z.Nonempty := by
  obtain ⟨g, -, q, -, hq⟩ := h3; exact ⟨q, hq⟩

omit H in
lemma unit_pos : 0 < unit a D := by
  have hum := unit_mul (a := a) (D := D)
  have hD : 0 < Nat.card D := Nat.card_pos
  rcases Nat.eq_zero_or_pos (unit a D) with h | h
  · rw [h, mul_zero] at hum; omega
  · exact h

omit H [Fintype G] in
lemma zeta_cast (h1 : ∀ p ∉ Z, 2 * zeta a Z p + 8 ≤ (nbrs a D).ncard) (p : G ⧸ D) (hp : p ∉ Z) :
    (zeta a Z p : ℚ) ≤ (nbrs a D).ncard / 2 - 4 := by
  have : ((2 * zeta a Z p + 8 : ℕ) : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast h1 p hp
  push_cast at this
  linarith

/-- **No normal form** under (H1), (H2), (H3), if `Z` is merged to one point or to equal points. -/
lemma no_normal3 {V : Type u} [Fintype V] {ρ : G → V} (M : Merge Z ρ) {m : ℚ}
    (hd : 40 ≤ (nbrs a D).ncard) (hm0 : 0 ≤ m) (hm : m ≤ (nbrs a D).ncard / 2 - 4)
    (h1 : ∀ p ∉ Z, (zeta a Z p : ℚ) ≤ m)
    (h2 : ∀ W : Finset (G ⧸ D), Disjoint W Z → (nbrs a D).ncard ≤ 3 * W.card →
      (nbrs a D).ncard ≤ 3 * (W ∪ Z)ᶜ.card →
      11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W (W ∪ Z)ᶜ)
    (h3 : ∃ g, Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z)
    (hP : (new Z ρ).card = 1 ∨
      Equal (trip a b D Z ρ) (1 / unit a D) ((nbrs a D).ncard / 2) m (new Z ρ))
    (N : Normal (trip a b D Z ρ)) : False := by
  have cut := strong_cut H M h2
  refine no_normal (toSys H M hd hm0 hm h1 (fun W hW k1 k2 => (cut W hW k1 k2).trans ?_) h3) hP cut N
  refine K_mono ?_ subset_rfl (compl_subset_compl.2 subset_union_left)
  have : (0 : ℚ) < unit a D := by exact_mod_cast unit_pos (a := a) (D := D)
  positivity

/-- **Theorem 3** of `lovasz/FACE_OVERLAP.md`. Let `d ≥ 40` be the number of neighbours of a point, and
let `Z` be a set of points of any size, with the parity of the number of all points. Suppose
(H1) a point outside `Z` has at most `d/2 - 4` neighbours in `Z`;
(H2) if the points outside `Z` are divided into two sets with at least `d/3` points each, at least
`1.1 d` units of triples meet both;
(H3) some triple has exactly one point in `Z`.
Then there is a forest of triples that joins all points to `Z`, when `Z` is merged. -/
theorem theorem3 (hd : 40 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D) + Z.card))
    (h1 : ∀ p ∉ Z, 2 * zeta a Z p + 8 ≤ (nbrs a D).ncard)
    (h2 : ∀ W : Finset (G ⧸ D), Disjoint W Z → (nbrs a D).ncard ≤ 3 * W.card →
      (nbrs a D).ncard ≤ 3 * (W ∪ Z)ᶜ.card →
      11 * (nbrs a D).ncard * unit a D ≤ 10 * meets a b D W (W ∪ Z)ᶜ)
    (h3 : ∃ g, Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have hZ := Z_nonempty h3
  have M := merge_proj (D := D) hZ
  have hdq : (40 : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast hd
  refine forest_one H hZ hv fun N => no_normal3 H M (m := (nbrs a D).ncard / 2 - 4) hd (by linarith)
    le_rfl (zeta_cast h1) h2 h3 (Or.inl ?_) N
  rw [new_proj hZ, card_singleton]

/-! ### The weak cut condition -/

/-- The number `φ` of edges that leave a large set, exactly: `φ = k₀ (d + 1 - k₀)` with `k₀ = ⌈d/3⌉`. This is
the least value of `i (d + 1 - i)` for `d/3 ≤ i ≤ 2(d - 1)/3`. -/
def phi0 (d : ℕ) : ℕ := (d + 2) / 3 * (d + 1 - (d + 2) / 3)

omit [Fintype G] H [Group G] in
lemma phi0_ge {d : ℕ} (hd : 4 ≤ d) : 2 * (d * d) ≤ 9 * phi0 d := by
  unfold phi0
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ d = 3 * t + r := ⟨d / 3, d % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · rw [show (3 * t + 0 + 2) / 3 = t by omega, show 3 * t + 0 + 1 - t = 2 * t + 1 by omega]; nlinarith
  · rw [show (3 * t + 1 + 2) / 3 = t + 1 by omega, show 3 * t + 1 + 1 - (t + 1) = 2 * t + 1 by omega]; nlinarith
  · rw [show (3 * t + 2 + 2) / 3 = t + 1 by omega, show 3 * t + 2 + 1 - (t + 1) = 2 * t + 2 by omega]; nlinarith

omit [Fintype G] H [Group G] in
lemma phi0_le {d i : ℕ} (h1 : d ≤ 3 * i) (h2 : 3 * i + 2 ≤ 2 * d) : phi0 d ≤ i * (d + 1 - i) := by
  unfold phi0
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show (d + 2) / 3 ≤ i by omega)
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show i + (d + 2) / 3 ≤ d + 1 by omega)
  generalize (d + 2) / 3 = k at *
  rw [show d + 1 - k = i + y by omega, show d + 1 - i = k + y by omega, hx]
  nlinarith

/-- **Lemma 1''** with the exact `φ`. -/
lemma cut_exact (hd : 4 ≤ (nbrs a D).ncard) (A : Finset (G ⧸ D)) (h1 : (nbrs a D).ncard ≤ 3 * A.card)
    (h2 : (nbrs a D).ncard ≤ 3 * Aᶜ.card) :
    phi0 (nbrs a D).ncard * unit a D ≤ 2 * Pts.cr a b D A := by
  have hu := unit_mul (a := a) (D := D)
  have hge := fun A => H.cr_ge (A := A)
  set d := (nbrs a D).ncard with hdd
  set w := unit a D with hw
  suffices (phi0 d * w + 1) / 2 ≤ Pts.cr a b D A by omega
  refine H.cut_general (k := (d + 2) / 3) (by omega) ?_ (fun B hB _ hB2 => ?_) A (by omega) (by
    have h : (d + 2) / 3 ≤ Aᶜ.card := by omega
    convert h)
  · have h3 : phi0 d ≤ (d + 2) / 3 * d := Nat.mul_le_mul_left _ (by omega)
    have h4 := Nat.mul_le_mul_right w h3
    rw [mul_assoc, ← hu] at h4
    have h5 : (d + 2) / 3 * (2 * (3 * Nat.card D)) = 2 * ((d + 2) / 3 * (3 * Nat.card D)) := by ring
    omega
  · have h3 := phi0_le (show d ≤ 3 * B.card by omega) (by omega)
    have h4 := hge B
    have h5 := Nat.mul_le_mul_right w h3
    suffices phi0 d * w ≤ 2 * Pts.cr a b D B by omega
    refine h5.trans ?_
    generalize Pts.cr a b D B = C at *
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show B.card ≤ d + 1 by omega)
    rw [hj, Nat.add_sub_cancel_left]
    have h6 : 0 < B.card := by omega
    generalize B.card = i at *
    refine Nat.le_of_mul_le_mul_right (c := d) ?_ (by omega)
    obtain ⟨i, rfl⟩ : ∃ x, i = x + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h4
    have h7 : (i + 1) * (2 * (3 * Nat.card D)) * d ≤
        2 * C * d + (i + 1) * i * (2 * (3 * Nat.card D)) := by nlinarith
    rw [hu] at h7
    have h8 : d = i + j := by omega
    have h9 : (i + 1) * (d * w) * d = (i + 1) * j * w * d + (i + 1) * i * (d * w) := by
      nth_rewrite 2 [h8]; ring
    omega

/-- twice the crossing flags of a large set, in units -/
lemma cr_large (hd : 40 ≤ (nbrs a D).ncard) (A : Finset (G ⧸ D)) (k1 : (nbrs a D).ncard ≤ 3 * A.card)
    (k2 : (nbrs a D).ncard ≤ 3 * Aᶜ.card) :
    2 * ((nbrs a D).ncard * (nbrs a D).ncard) * unit a D ≤ 9 * (2 * Pts.cr a b D A) := by
  have h := FaceSmall.cut_large H (by omega) A k1 (by convert k2)
  have h' : 2 * ((nbrs a D).ncard * (nbrs a D).ncard) ≤ 9 * phi (nbrs a D).ncard := by
    unfold phi
    have : 2 * (nbrs a D).ncard * (nbrs a D).ncard = 2 * ((nbrs a D).ncard * (nbrs a D).ncard) := mul_assoc _ _ _
    omega
  calc _ ≤ 9 * phi (nbrs a D).ncard * unit a D := Nat.mul_le_mul_right _ h'
    _ = 9 * (phi (nbrs a D).ncard * unit a D) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left 9 h

/-- the number of points of a triple in a set -/
noncomputable def ntr (a b : G) (D : Subgroup G) (A : Finset (G ⧸ D)) (g : G) : ℕ :=
  ((tri a b D g).filter fun p => p ∈ A).card

omit H [Fintype G] in
lemma ntr_pos {A : Finset (G ⧸ D)} {g : G} : (∃ p ∈ tri a b D g, p ∈ A) ↔ 0 < ntr a b D A g := by
  rw [ntr, card_pos, filter_nonempty_iff]

lemma ntr_split {W : Finset (G ⧸ D)} (hW : Disjoint W Z) (g : G) :
    ntr a b D W g + ntr a b D (W ∪ Z)ᶜ g + ntr a b D Z g = 3 := by
  rw [← H.tri_card g, ntr, ntr, ntr, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter, mem_compl]; tauto
  · refine disjoint_left.2 fun x hx hx' => ?_
    have h := fun h : x ∈ W => disjoint_left.1 hW h
    simp only [mem_union, mem_filter, mem_compl] at hx hx'; tauto
  · refine disjoint_left.2 fun x hx hx' => ?_
    simp only [mem_union, mem_filter, mem_compl] at hx hx'; tauto

lemma ntr_sum : ∑ g : G, ntr a b D Z g = Z.card * (3 * Nat.card D) := by
  simp only [ntr, card_filter]
  rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun p _ => H.deg_eq p]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← card_filter]
  refine Eq.trans ?_ ((card_filter (fun p => p ∈ tri a b D g) Z).trans (sum_congr rfl fun p _ => by congr!))
  congr 1; ext p; simp [and_comm]

omit H in
lemma cr_ntr (A : Finset (G ⧸ D)) : Pts.cr a b D A =
    ∑ g : G, if 0 < ntr a b D A g ∧ 0 < ntr a b D Aᶜ g then 1 else 0 := by
  rw [Pts.cr, card_filter]
  refine sum_congr rfl fun g _ => ?_
  simp only [← ntr_pos, mem_compl]
  congr!

lemma ntr_compl (A : Finset (G ⧸ D)) (g : G) : ntr a b D A g + ntr a b D Aᶜ g = 3 := by
  rw [← H.tri_card g, ntr, ntr, ← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter, mem_compl]; tauto
  · refine disjoint_left.2 fun x hx hx' => ?_
    simp only [mem_filter, mem_compl] at hx hx'; tauto

/-- the crossing flags of a set, where only unblocked triples count -/
noncomputable def crk (a b : G) (D : Subgroup G) (Z W : Finset (G ⧸ D)) : ℕ :=
  ∑ g : G, if 0 < ntr a b D W g ∧ 0 < ntr a b D Wᶜ g ∧ ntr a b D Z g ≤ 1 then 1 else 0

lemma crk_blocked {W : Finset (G ⧸ D)} (hW : Disjoint W Z) :
    Pts.cr a b D W ≤ crk a b D Z W + blocked a b D Z := by
  rw [cr_ntr, crk, blocked, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have h1 := ntr_split H hW g
  have h2 := ntr_compl H W g
  have h3 : ((tri a b D g).filter fun p => p ∈ Z).card = ntr a b D Z g := by unfold ntr; congr!
  rw [h3]
  split_ifs <;> omega

lemma crk_third {W : Finset (G ⧸ D)} (hW : Disjoint W Z) :
    2 * Pts.cr a b D W + Pts.cr a b D (W ∪ Z)ᶜ ≤ 3 * crk a b D Z W + Z.card * (3 * Nat.card D) := by
  rw [cr_ntr, cr_ntr, crk, ← ntr_sum H, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have h1 := ntr_split H hW g
  have h2 := ntr_compl H W g
  have h3 := ntr_compl H (W ∪ Z)ᶜ g
  split_ifs <;> omega

end

section
variable [Fintype G] {V : Type u} [Fintype V] {ρ : G → V} (H : Pts a b c D) (M : Merge Z ρ)
include H M

omit H in
lemma crk_K {W : Finset V} (hW : Disjoint W (new Z ρ)) (w : ℚ) :
    K (trip a b D Z ρ) w W Wᶜ = w * crk a b D Z (M.back W) := by
  rw [K, μ_card, crk, ← card_filter]
  congr 2
  rw [← card_kept (Z := Z) fun g hg => (kept_def).2 hg.2.2]
  refine congrArg card (filter_congr fun t _ => ?_)
  have h := (kept_def).1 t.2
  rw [np_pos, np_pos, ex_trip, ex_trip, ← ntr_pos, ← ntr_pos, ex_tri, ex_tri]
  simp only [mem_compl, M.mem_back hW]
  exact ⟨fun h' => ⟨h'.1, h'.2, h⟩, fun h' => ⟨h'.1, h'.2.1⟩⟩

/-- the weak cut condition from the size of `Z` or from the number of blocked triples -/
lemma weak_cut (hd : 40 ≤ (nbrs a D).ncard) (hs : 3 * Z.card + 20 ≤ 2 * (nbrs a D).ncard ∨
      10 * blocked a b D Z + 11 * (nbrs a D).ncard * unit a D ≤ 5 * phi0 (nbrs a D).ncard * unit a D)
    (W : Finset V) (hW : Disjoint W (new Z ρ)) (k1 : 2 * ((nbrs a D).ncard / 2 : ℚ) ≤ 3 * W.card)
    (k2 : 2 * ((nbrs a D).ncard / 2 : ℚ) ≤ 3 * (W ∪ new Z ρ)ᶜ.card) :
    11 / 5 * ((nbrs a D).ncard / 2 : ℚ) ≤ K (trip a b D Z ρ) (1 / unit a D) W Wᶜ := by
  have huq : (0 : ℚ) < unit a D := by exact_mod_cast unit_pos (a := a) (D := D)
  have hdq : (40 : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast hd
  have humq : (2 * (3 * Nat.card D) : ℚ) = (nbrs a D).ncard * unit a D := by
    exact_mod_cast unit_mul (a := a) (D := D)
  have hdis : Disjoint (W ∪ new Z ρ)ᶜ (new Z ρ) :=
    disjoint_left.2 fun x hx h' => mem_compl.1 hx (mem_union_right _ h')
  have e1 := M.back_card hW
  have e2 := M.back_card hdis
  rw [M.back_compl hW] at e2
  have k1' : (nbrs a D).ncard ≤ 3 * (M.back W).card := by
    rw [e1]
    have : ((nbrs a D).ncard : ℚ) ≤ 3 * W.card := by linarith
    exact_mod_cast this
  have k2' : (nbrs a D).ncard ≤ 3 * (M.back W ∪ Z)ᶜ.card := by
    rw [e2]
    have : ((nbrs a D).ncard : ℚ) ≤ 3 * (W ∪ new Z ρ)ᶜ.card := by linarith
    exact_mod_cast this
  have hb := M.back_disj hW
  have l1 := cr_large H hd (M.back W) k1' (k2'.trans (Nat.mul_le_mul_left 3 (card_le_card
    (compl_subset_compl.2 subset_union_left))))
  have l2 := cr_large H hd (M.back W ∪ Z)ᶜ k2' (k1'.trans (Nat.mul_le_mul_left 3 (card_le_card
    (by rw [compl_compl]; exact subset_union_left))))
  rw [crk_K M hW, one_div, le_inv_mul_iff₀ huq]
  have l1 : (2 * ((nbrs a D).ncard * (nbrs a D).ncard) * unit a D : ℚ) ≤
    9 * (2 * Pts.cr a b D (M.back W)) := by exact_mod_cast l1
  have l2 : (2 * ((nbrs a D).ncard * (nbrs a D).ncard) * unit a D : ℚ) ≤
    9 * (2 * Pts.cr a b D (M.back W ∪ Z)ᶜ) := by exact_mod_cast l2
  rcases hs with hs | hs
  · have l3 : (2 * Pts.cr a b D (M.back W) + Pts.cr a b D (M.back W ∪ Z)ᶜ : ℚ) ≤
        3 * crk a b D Z (M.back W) + Z.card * (3 * Nat.card D) := by exact_mod_cast crk_third H hb
    have hs : (3 * Z.card + 20 : ℚ) ≤ 2 * (nbrs a D).ncard := by exact_mod_cast hs
    have h5 := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℚ) ≤ (nbrs a D).ncard * unit a D)
    have h6 : (Z.card * (3 * Nat.card D) : ℚ) = Z.card * ((nbrs a D).ncard * unit a D) / 2 := by
      rw [← humq]; ring
    rw [h6] at l3
    have h7 : (0 : ℚ) ≤ (nbrs a D).ncard * unit a D := by positivity
    nlinarith
  · have l3 : (Pts.cr a b D (M.back W) : ℚ) ≤ crk a b D Z (M.back W) + blocked a b D Z := by
      exact_mod_cast crk_blocked H hb
    have hs : (10 * blocked a b D Z + 11 * (nbrs a D).ncard * unit a D : ℚ) ≤
        5 * phi0 (nbrs a D).ncard * unit a D := by exact_mod_cast hs
    have l4 : (phi0 (nbrs a D).ncard * unit a D : ℚ) ≤ 2 * Pts.cr a b D (M.back W) := by
      exact_mod_cast cut_exact H (by omega) (M.back W) k1' (k2'.trans (Nat.mul_le_mul_left 3 (card_le_card
        (compl_subset_compl.2 subset_union_left))))
    linarith

/-- Lemma C and the count for several sets give the conditions of Theorem 5. -/
lemma toWeak (hd : 40 ≤ (nbrs a D).ncard) (hs : 6 * Z.card < 5 * (nbrs a D).ncard) :
    Weak (trip a b D Z ρ) (1 / unit a D) ((nbrs a D).ncard / 2) (new Z ρ) := by
  have hu := unit_pos (a := a) (D := D)
  have huq : (0 : ℚ) < unit a D := by exact_mod_cast hu
  have hdq : (40 : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast hd
  have humq : (2 * (3 * Nat.card D) : ℚ) = (nbrs a D).ncard * unit a D := by
    exact_mod_cast unit_mul (a := a) (D := D)
  constructor
  · intro X Y hX hY hXY k1 k2 hr
    have e1 := M.back_card hX
    have e2 := M.back_card hY
    have k1' : (nbrs a D).ncard ≤ 3 * (M.back X).card := by
      rw [e1]
      have : ((nbrs a D).ncard : ℚ) ≤ 3 * X.card := by linarith
      exact_mod_cast this
    have k2' : (nbrs a D).ncard ≤ 3 * (M.back Y).card := by
      rw [e2]
      have : ((nbrs a D).ncard : ℚ) ≤ 3 * Y.card := by linarith
      exact_mod_cast this
    have hXY' : Disjoint (M.back X) (M.back Y) := disjoint_left.2 fun p h1 h2 => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      exact disjoint_left.1 hXY ((M.mem_back hX).1 h1) ((M.mem_back hY).1 h2)
    have e3 : (univ.filter fun x => x ∉ Z ∧ x ∉ M.back X ∧ x ∉ M.back Y).card = (X ∪ Y ∪ new Z ρ)ᶜ.card := by
      rw [← M.back_card (A := (X ∪ Y ∪ new Z ρ)ᶜ) (disjoint_left.2 fun x hx h' =>
        mem_compl.1 hx (mem_union_right _ h'))]
      congr 1
      ext p
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      rw [M.mem_back (disjoint_left.2 fun x hx h' => mem_compl.1 hx (mem_union_right _ h'))]
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_union, M.mem_back hX, M.mem_back hY,
        M.mem_new]
      tauto
    set r := (X ∪ Y ∪ new Z ρ)ᶜ.card
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ : ∃ k, k ≤ (M.back X).card ∧ k ≤ (M.back Y).card ∧
        k + Z.card + r ≤ (nbrs a D).ncard ∧ (nbrs a D).ncard + 1 ≤ 6 * (k + r) :=
      ⟨min (min (M.back X).card (M.back Y).card) ((nbrs a D).ncard - Z.card - r), by omega, by omega,
        by omega, by omega⟩
    have h := FaceSmall.lemmaC H (Z := Z) (M.back X) (M.back Y) hXY'
      (fun z hz h => disjoint_left.1 (M.back_disj hY) h hz) k hk1 hk2 (by rw [← e3] at hk3; convert hk3)
    have h4 : FaceSmall.meet (tri a b D) (M.back X) (M.back Y) = meets a b D (M.back X) (M.back Y) := by
      unfold FaceSmall.meet meets; congr!
    rw [h4] at h
    rw [K_eq H M hX hY hXY]
    have h : (k * unit a D : ℚ) ≤ meets a b D (M.back X) (M.back Y) := by exact_mod_cast h
    have h5 : (k : ℚ) ≤ 1 / unit a D * meets a b D (M.back X) (M.back Y) := by
      rw [one_div, le_inv_mul_iff₀ huq]; linarith
    have hk4 : ((nbrs a D).ncard + 1 : ℚ) ≤ 6 * (k + r) := by exact_mod_cast hk4
    linarith
  · intro 𝒳 h4 hdis hX
    have hback : ∀ X ∈ 𝒳, ∀ Y ∈ 𝒳, X ≠ Y → Disjoint (M.back X) (M.back Y) := fun X h Y h' hne =>
      disjoint_left.2 fun p h1 h2 => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
        exact disjoint_left.1 (hdis X h Y h' hne) ((M.mem_back (hX X h).1).1 h1) ((M.mem_back (hX Y h').1).1 h2)
    have h1 : ∑ X ∈ 𝒳, Pts.cr a b D (M.back X) ≤
        ∑ X ∈ 𝒳, meets a b D (M.back X) (M.back X ∪ Z)ᶜ + Z.card * (3 * Nat.card D) := by
      rw [← ntr_sum H, sum_congr rfl fun X _ => cr_ntr (M.back X),
        sum_congr rfl fun X _ => show meets a b D (M.back X) (M.back X ∪ Z)ᶜ =
          ∑ g : G, if 0 < ntr a b D (M.back X) g ∧ 0 < ntr a b D (M.back X ∪ Z)ᶜ g then 1 else 0 by
            rw [meets, card_filter]; simp only [← ntr_pos], sum_comm, sum_comm (s := 𝒳) (t := univ),
        ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      -- only one of the sets contains all points outside `Z`
      have h5 : (𝒳.filter fun X => 0 < ntr a b D (M.back X) g ∧ ntr a b D (M.back X ∪ Z)ᶜ g = 0).card ≤ 1 := by
        rw [card_le_one]
        intro X h Y h'
        obtain ⟨hX1, h1, h2⟩ := mem_filter.1 h
        obtain ⟨hY1, h3, h4⟩ := mem_filter.1 h'
        by_contra hne
        obtain ⟨p, hp, hpX⟩ := ntr_pos.2 h1
        have h5 : p ∈ (M.back Y ∪ Z)ᶜ := by
          rw [mem_compl, mem_union, not_or]
          exact ⟨disjoint_left.1 (hback X hX1 Y hY1 hne) hpX, disjoint_left.1 (M.back_disj (hX X hX1).1) hpX⟩
        have := ntr_pos.1 ⟨p, hp, h5⟩
        omega
      calc _ ≤ ∑ X ∈ 𝒳, ((if 0 < ntr a b D (M.back X) g ∧ 0 < ntr a b D (M.back X ∪ Z)ᶜ g then 1 else 0) +
            if 0 < ntr a b D (M.back X) g ∧ ntr a b D (M.back X ∪ Z)ᶜ g = 0 then min 1 (ntr a b D Z g) else 0) := by
              refine sum_le_sum fun X h => ?_
              have a1 := ntr_split H (M.back_disj (hX X h).1) g
              have a2 := ntr_compl H (M.back X) g
              split_ifs <;> omega
        _ ≤ _ := by
          rw [sum_add_distrib]
          refine add_le_add_right ?_ _
          rw [← sum_filter, sum_const, smul_eq_mul]
          calc _ ≤ 1 * min 1 (ntr a b D Z g) := Nat.mul_le_mul_right _ h5
            _ ≤ _ := by omega
    have h2 : ∀ X ∈ 𝒳, 2 * ((nbrs a D).ncard * (nbrs a D).ncard) * unit a D ≤
        9 * (2 * Pts.cr a b D (M.back X)) := fun X h => by
      obtain ⟨a1, a2, a3⟩ := hX X h
      have e1 := M.back_card a1
      have e2 := M.back_card (A := (X ∪ new Z ρ)ᶜ) (disjoint_left.2 fun x hx h' =>
        mem_compl.1 hx (mem_union_right _ h'))
      rw [M.back_compl a1] at e2
      refine cr_large H hd _ ?_ ?_
      · rw [e1]
        have : ((nbrs a D).ncard : ℚ) ≤ 3 * X.card := by linarith
        exact_mod_cast this
      · refine le_trans ?_ (Nat.mul_le_mul_left 3 (card_le_card
          (compl_subset_compl.2 (subset_union_left (s₂ := Z)))))
        rw [e2]
        have : ((nbrs a D).ncard : ℚ) ≤ 3 * (X ∪ new Z ρ)ᶜ.card := by linarith
        exact_mod_cast this
    have h3 := card_nsmul_le_sum _ _ _ h2
    rw [← mul_sum, ← mul_sum, smul_eq_mul] at h3
    rw [sum_congr rfl fun X h => K_eq H M (hX X h).1 (disjoint_left.2 fun x hx h' =>
        mem_compl.1 hx (mem_union_right _ h')) (disjoint_left.2 fun x hx h' =>
        mem_compl.1 h' (mem_union_left _ hx)) _, ← mul_sum,
      sum_congr rfl fun X h => by rw [M.back_compl (hX X h).1], one_div, lt_inv_mul_iff₀ huq]
    have h1 : ((∑ X ∈ 𝒳, Pts.cr a b D (M.back X) : ℕ) : ℚ) ≤
      (∑ X ∈ 𝒳, meets a b D (M.back X) (M.back X ∪ Z)ᶜ : ℕ) + Z.card * (3 * Nat.card D) := by exact_mod_cast h1
    have h3 : (𝒳.card * (2 * ((nbrs a D).ncard * (nbrs a D).ncard) * unit a D) : ℚ) ≤
      9 * (2 * (∑ X ∈ 𝒳, Pts.cr a b D (M.back X) : ℕ)) := by exact_mod_cast h3
    have h6 : (Z.card * (3 * Nat.card D) : ℚ) = Z.card * ((nbrs a D).ncard * unit a D) / 2 := by
      rw [← humq]; ring
    rw [h6] at h1
    rw [← Nat.cast_sum]
    have hr : (4 : ℚ) ≤ 𝒳.card := by exact_mod_cast h4
    have hs : (6 * Z.card : ℚ) < 5 * (nbrs a D).ncard := by exact_mod_cast hs
    generalize ((∑ X ∈ 𝒳, Pts.cr a b D (M.back X) : ℕ) : ℚ) = s1 at *
    generalize ((∑ X ∈ 𝒳, meets a b D (M.back X) (M.back X ∪ Z)ᶜ : ℕ) : ℚ) = s2 at *
    generalize ((nbrs a D).ncard : ℚ) = d at *
    generalize (𝒳.card : ℚ) = r at *
    generalize (Z.card : ℚ) = z at *
    suffices h : unit a D * ((r - 2) * (d / 2)) < unit a D * (r * d * d / 9 - 5 / 12 * d * d) by
      have h7 : z * (d * unit a D) ≤ 5 / 6 * d * (d * unit a D) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    refine mul_lt_mul_of_pos_left ?_ huq
    have : 0 ≤ (r - 4) * (d * (d / 9 - 1 / 2)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith

end

/-- **Theorem 5** of `lovasz/FACE_OVERLAP.md`. As Theorem 3, but instead of (H2) the set `Z` has less than
`5d/6` points, and at most `2d/3 - 6.6` points, or at most `φ/2 - 1.1 d` units of triples have exactly two
points in `Z`, where `φ = k₀ (d + 1 - k₀)` and `k₀ = ⌈d/3⌉` (`phi0`). Since `φ ≥ 2d²/9` (`phi0_ge`), at most
`d²/9 - 1.1 d` units are enough. -/
theorem theorem5 [Fintype G] (H : Pts a b c D) (hd : 40 ≤ (nbrs a D).ncard)
    (hv : Even (Nat.card (G ⧸ D) + Z.card))
    (h1 : ∀ p ∉ Z, 2 * zeta a Z p + 8 ≤ (nbrs a D).ncard)
    (h3 : ∃ g, Kept a b D Z g ∧ ∃ q ∈ tri a b D g, q ∈ Z)
    (hs : 6 * Z.card < 5 * (nbrs a D).ncard)
    (hs' : 3 * Z.card + 20 ≤ 2 * (nbrs a D).ncard ∨
      10 * blocked a b D Z + 11 * (nbrs a D).ncard * unit a D ≤ 5 * phi0 (nbrs a D).ncard * unit a D) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have hZ := Z_nonempty h3
  have M := merge_proj (D := D) hZ
  have hdq : (40 : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast hd
  refine forest_one H hZ hv fun N => no_normal_weak (toSys H M (m := (nbrs a D).ncard / 2 - 4) hd
    (by linarith) le_rfl (zeta_cast h1) (weak_cut H M hd hs') h3) (toWeak H M hd hs) (N := N)
    (Y₀ := N.π none) ?_
  rw [Sp, new_proj hZ, image_singleton]

end FaceOverlap
#print axioms FaceOverlap.theorem3
#print axioms FaceOverlap.theorem5
