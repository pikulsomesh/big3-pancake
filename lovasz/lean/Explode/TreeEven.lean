import Explode.Tree
import Explode.Double
import Explode.SwitchEven

/-! The tree when `D ∩ aDa` has even order: the vertices are the cycles of the exploded 2-factor. -/

namespace Explode

universe u

open Finset HardCase TheoremD
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H hK

local notation "un" => FaceSmall.unit a D

include hd in
/-- The cut bound. -/
lemma cr_large₂ (hn : 42000 ≤ n) (B : Finset (G ⧸ D)) (h1 : n ≤ 100 * B.card)
    (h2 : n ≤ 100 * Bᶜ.card) : un * (201 * n) ≤ cr a b D B := by
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 100 * B.card → B.card ≤ n → un * (201 * n) ≤ cr a b D B := by
    intro B h1 h2
    have h3 := H.cr_ge B
    rw [hd, deg_un H hd] at h3
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * k * (n * un) ≤ (k + 1) * n * (n * un) := by
      gcongr; omega
    have h5 : (k + 1) * (n * un) * (2 * n) = 2 * ((k + 1) * n * (n * un)) := by ring
    have h6 : (k + 1) * n * (n * un) ≤ 2 * n * cr a b D B := by
      have : cr a b D B * (2 * n) = 2 * n * cr a b D B := by ring
      omega
    have h7 : n * ((k + 1) * (n * un)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * un) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : 420 * (n * un) ≤ (k + 1) * (n * un) := Nat.mul_le_mul_right _ (by omega)
    have h10 : un * (201 * n) = 201 * (n * un) := by ring
    omega
  by_cases h3 : B.card ≤ n
  · exact key B h1 h3
  by_cases h4 : Bᶜ.card ≤ n
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := H.cut_ninth (by omega) B (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  rw [hd, deg_un H hd] at h5
  have h6 : 1809 * (n * un) ≤ 2 * (2 * n) * (n * un) := Nat.mul_le_mul_right _ (by omega)
  have h10 : un * (201 * n) = 201 * (n * un) := by ring
  omega

include hd in
lemma cut₂ (hn : 42000 ≤ n) (A : Finset (VV a b D)) (h1 : n ≤ 100 * ∑ x ∈ A, ww x)
    (h2 : n ≤ 100 * ∑ x ∈ Aᶜ, ww x) : un * (200 * n) ≤
      (univ.filter fun t : TT a b D => (∃ x ∈ tv t, x ∈ A) ∧ ∃ x ∈ tv t, x ∉ A).card := by
  have hmem : ∀ (A : VV a b D) (t : TT a b D), A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  rw [← card_union_V H hK] at h1 h2
  have h3 := cr_large₂ H hK hd hn _ h1 (h2.trans (Nat.mul_le_mul_left _ (card_le_card fun p hp => by
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    exact mem_compl.1 hx (V_eq H hK hpx hpy ▸ hy))))
  simp only [hmem]
  rw [cardT (P := fun g => (∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
  set F := univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧
    ((∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A)
  have h4 : cr a b D (A.biUnion VV.pts) ≤
      (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card + F.card := by
    rw [cr_def]
    refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
    obtain ⟨-, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 hg
    by_cases h : ((1 : G) : G ⧸ D) ∈ tri a b D g
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
      have hq1 : q ≠ ((1 : G) : G ⧸ D) := fun h' => h (h' ▸ hq)
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
        vt hq1, ⟨q, hq, mem_vt _⟩, fun h' => hqA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)
  have h5 : (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card = n * un := by
    rw [← deg_un H hd, ← H.deg_eq ((1 : G) : G ⧸ D)]; congr!
  rw [h5] at h4
  have h6 : un * (201 * n) = un * (200 * n) + n * un := by ring
  omega

end

/-- the cycles of the exploded 2-factor -/
abbrev Cy (a b c : G) (D : Subgroup G) : Type u := (fac a b c (ex a b c D)).ConnectedComponent

noncomputable instance : Fintype (Cy a b c D) := Fintype.ofFinite _

/-- the cycle of an element -/
noncomputable def cy (a b c : G) (D : Subgroup G) (g : G) : Cy a b c D :=
  (fac a b c (ex a b c D)).connectedComponentMk g

omit [Fintype G] in
lemma cy_eq {g g' : G} : cy a b c D g = cy a b c D g' ↔ Re a b c D g g' :=
  SimpleGraph.ConnectedComponent.eq

/-- the three cycles at a hexagon -/
noncomputable def tcy (t : TT a b D) : Finset (Cy a b c D) :=
  {cy a b c D t.1, cy a b c D (t.1 * a), cy a b c D (t.1 * b * a)}

section
variable (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {k : ℕ}
  (R : Rots a b c D k) (he : Even (orderOf ((c * b) ^ k)))
include H R

/-- the vertex of a cycle -/
noncomputable def pcy (C : Cy a b c D) : VV a b D :=
  C.lift (vv H) fun _ _ p _ => vv_reach H (bnorm H R) ⟨p⟩

lemma pcy_cy (g : G) : pcy H R (cy a b c D g) = vv H g := rfl

include I in
/-- left multiplication by `ζ` on cycles -/
noncomputable def kcy (C : Cy a b c D) : Cy a b c D :=
  C.lift (fun g => cy a b c D ((c * b) ^ k * g))
    fun _ _ p _ => cy_eq.2 (K_reach H I R (zeta_inK H R) ⟨p⟩)

lemma kcy_cy (g : G) : kcy H I R (cy a b c D g) = cy a b c D ((c * b) ^ k * g) := rfl

/-- left multiplication by `ζ` on hexagons -/
def kfl (t : TT a b D) : TT a b D :=
  ⟨(c * b) ^ k * t.1, by rw [K_tri H R (zeta_inK H R)]; exact t.2⟩

omit R in
lemma vv_mem {t : TT a b D} {g : G} (hg : (g : G ⧸ D) ∈ tri a b D t.1) : (g : G ⧸ D) ∈ (vv H g).1 := by
  have h5 : rep a D g = (g : G ⧸ D) := ite_eq_right fun h => t.2 (by rw [mk_iff.2 h]; exact hg)
  have h6 : rep a D g ∈ (vv H g).1 := mem_vt _
  rwa [h5] at h6

/-- The vertices of a hexagon are the images of its cycles. -/
lemma tv_im (t : TT a b D) : tv t = (tcy (c := c) t).image (pcy H R) := by
  have hK := bnorm H R
  have key : ∀ g : G, (g : G ⧸ D) ∈ tri a b D t.1 → ∀ W : VV a b D, (g : G ⧸ D) ∈ W.1 ↔ W = vv H g :=
    fun g hg W => ⟨fun h => V_eq H hK h (vv_mem H hg), fun h => h ▸ vv_mem H hg⟩
  ext W
  simp only [tv, tcy, mem_filter, mem_univ, true_and, image_insert, image_singleton, pcy_cy,
    mem_insert, mem_singleton]
  rw [← key t.1 (by simp [tri]), ← key (t.1 * a) (by simp [tri]), ← key (t.1 * b * a) (by simp [tri])]
  simp [tri]

include I xb xc he

/-- The cycles are a double cover of the vertices. -/
lemma dbl :
    Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) (pcy H R) (kcy H I R) (kfl H R) := by
  have hK := bnorm H R
  have hz := zeta_inK H R
  have hz1 : ∀ g, vv H ((c * b) ^ k * g) = vv H g := fun g => by
    unfold vv; congr 1; exact K_rep H R hz g
  refine ⟨tv_im H R, fun t => card_le_three, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W
    obtain ⟨g, rfl⟩ := vv_surj H hK W
    exact ⟨cy a b c D g, rfl⟩
  · intro C C'
    induction C using SimpleGraph.ConnectedComponent.ind with | _ g
    induction C' using SimpleGraph.ConnectedComponent.ind with | _ g'
    intro h1 h
    change ww (vv H g) = 1 at h1
    change vv H g = vv H g' at h
    refine cy_eq.2 (SimpleGraph.Reachable.symm (cycles_out H I xb xc R ?_ ((vv_eq H hK).1 h)))
    rcases V_cases H hK (vv H g) with h2 | h2
    · exact h2.2 _ (mem_vt _)
    · omega
  · intro C C'
    induction C using SimpleGraph.ConnectedComponent.ind with | _ g
    induction C' using SimpleGraph.ConnectedComponent.ind with | _ g'
    intro h1 h
    change ww (vv H g) = 2 at h1
    change vv H g = vv H g' at h
    have hp : ∃ q, Pr a b D (rep a D g) q := by
      rcases V_cases H hK (vv H g) with h2 | h2
      · omega
      · exact h2.2 _ (mem_vt _)
    obtain ⟨h3, h4⟩ := cycles_pair H I xb xc R he hp h
    exact ⟨fun h => h3 (cy_eq.1 h.symm), h4.imp (fun h => cy_eq.2 h.symm) fun h => cy_eq.2 h.symm⟩
  · intro C
    induction C using SimpleGraph.ConnectedComponent.ind with | _ g
    exact hz1 g
  · intro t t' h
    exact TT.ext (mul_left_cancel (congrArg TT.fl h))
  · intro t
    simp only [tcy, image_insert, image_singleton, kcy_cy, kfl, mul_assoc]

/-- **The tree**, for `D ∩ aDa` cyclic of even order. The vertices are the cycles. -/
theorem exists_treeY {n : ℕ} (hd : (nbrs a D).ncard = 2 * n) (hn : 42000 ≤ n)
    (hv : Even (Nat.card (G ⧸ D))) (hv' : 102 * (nbrs a D).ncard ≤ 100 * Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have hK := bnorm H R
  have E := dbl H I xb xc R he
  have S := toSysX H hK hd (by omega)
  have h1 := sum_ww H hK
  refine SysY.exists_forest (E.toSysY S (by omega) (cut₂ H hK hd hn)) ?_
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

end

end Explode
