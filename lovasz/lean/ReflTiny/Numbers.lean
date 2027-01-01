import ReflOddAll.Numbers
import ReflTiny.Nice
import ReflJoin.Numbers

/-! The numbers of points of the cycles of the curve. They are found in the quotient `θ : G → Q` in which the
counting of `ReflFine` is done. -/

namespace ReflTiny

set_option linter.unusedSectionVars false

open ReflFine hiding Sy toSy
open ReflOddAll hiding wt_facts
open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore Finset
open ReflMap (At lnk mem_At bagC bagC_mk Cf Mf mem_Cf)
open EvenLast (onC_long same_cycles th_inner th_pt)
open Reflection (Cyl cyl cyl_eq t2 u1 Fl Ring)
open ManyNeighbours (trh)
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

lemma sy_fib (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) {p : P} (hp : p ∉ C) :
    1 ≤ (univ.filter fun q => bag q = bag p).card ∧ (univ.filter fun q => bag q = bag p).card ≤ 3 ∧
      ((univ.filter fun q => bag q = bag p).card = 3 → ∃ q ∈ M₀ ∩ M₁, bag q = bag p) := by
  have h1 : 1 ≤ (univ.filter fun q => bag q = bag p).card := card_pos.2 ⟨p, by simp⟩
  refine ⟨h1, ?_⟩
  change (fb bag (bag p)).card ≤ 3 ∧ ((fb bag (bag p)).card = 3 → _)
  rcases H.ty (bag p) with h | ⟨y, x, x', hy, hy', -, -, -, -, e⟩ | ⟨x, x', -, -, -, -, -, e, -⟩ |
    ⟨x, x', -, -, -, -, -, e, -⟩ | ⟨x, -, -, e⟩
  · exact absurd (by rw [← H.fC]; exact mem_fb.2 h) hp
  · exact ⟨e ▸ card_le_three, fun _ => ⟨y, mem_inter.2 ⟨hy, hy'⟩, mem_fb.1 (by rw [e]; simp)⟩⟩
  · have : (fb bag (bag p)).card ≤ 2 := e ▸ card_le_two
    exact ⟨by omega, by omega⟩
  · have : (fb bag (bag p)).card ≤ 2 := e ▸ card_le_two
    exact ⟨by omega, by omega⟩
  · have : (fb bag (bag p)).card = 1 := by rw [e, card_singleton]
    exact ⟨by omega, by omega⟩

/-- The weights of the points of a bag sum to 2. -/
lemma sy_om (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (v : V) : ∑ p ∈ fb bag v, ReflMap.om C M₀ M₁ P₀ p = 2 := by
  have hC : ∀ {p}, (p ∈ M₀ ∨ p ∈ M₁) → p ∉ C := fun h h' => h.elim (H.dis _ h').1 (H.dis _ h').2
  by_cases h0 : v = bag P₀
  · rw [h0, H.fC, ← add_sum_erase _ _ H.h0, sum_eq_zero fun p hp => by
      rw [ReflMap.om, ite_eq_left (mem_of_mem_erase hp), ite_eq_right (ne_of_mem_erase hp)], ReflMap.om,
      ite_eq_left H.h0, ite_eq_left rfl, add_zero]
  rcases H.ty v with h | ⟨y, x, x', h1, h2, h3, h4, h5, h6, e⟩ | ⟨x, x', h1, h2, h3, h4, h5, e, -⟩ |
    ⟨x, x', h1, h2, h3, h4, h5, e, -⟩ | ⟨x, h1, h2, e⟩
  · exact absurd h h0
  · have n1 : y ≠ x := fun h => h4 (h ▸ h2)
    have n2 : y ≠ x' := fun h => h6 (h ▸ h1)
    have n3 : x ≠ x' := fun h => h4 (h ▸ h5)
    rw [e, sum_insert (by simp [n1, n2]), sum_pair n3]
    simp [ReflMap.om, hC (Or.inl h1), hC (Or.inl h3), hC (Or.inr h5), h1, h2, h3, h4, h5, h6]
  · rw [e, sum_pair h1]
    simp [ReflMap.om, hC (Or.inl h2), hC (Or.inl h4), h2, h3, h4, h5]
  · rw [e, sum_pair h1]
    simp [ReflMap.om, hC (Or.inr h2), hC (Or.inr h4), h2, h3, h4, h5]
  · have : x ∉ C := fun h => h0 (by
      rw [← H.fC] at h
      rw [← mem_fb.1 h]; exact (mem_fb.1 (show x ∈ fb bag v by rw [e]; simp)).symm)
    rw [e, sum_singleton]
    simp [ReflMap.om, this, h1, h2]

/-- The number of bags. -/
lemma sy_bags (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) : Fintype.card P ≤ Fintype.card V + m := by
  have h1 : ∑ p, ReflMap.om C M₀ M₁ P₀ p = Fintype.card V * 2 := by
    rw [← sum_fiberwise (s := univ) (g := bag), sum_congr rfl fun v _ => show ∑ p ∈ univ.filter (fun p => bag p = v), ReflMap.om C M₀ M₁ P₀ p = 2 from sy_om H v, sum_const, card_univ,
      smul_eq_mul]
  have h2 : ∀ p, 2 + (if p = P₀ then 2 else 0) ≤ ReflMap.om C M₀ M₁ P₀ p + (if p ∈ M₀ then 1 else 0) +
      (if p ∈ M₁ then 1 else 0) + (if p ∈ C then 2 else 0) := by
    intro p
    have h3 : p = P₀ → p ∈ C := fun h => h ▸ H.h0
    unfold ReflMap.om
    simp only [mem_inter, mem_union]
    split_ifs <;> first | omega | tauto
  have h3 := sum_le_sum fun p (_ : p ∈ (univ : Finset P)) => h2 p
  simp only [sum_add_distrib, h1] at h3
  have e : ∀ (Y : Finset P) (k : ℕ), (∑ p, if p ∈ Y then k else 0) = Y.card * k := by
    intro Y k
    rw [← sum_filter, sum_const, smul_eq_mul]; congr 2; ext; simp
  rw [e, e, e, sum_ite_eq' univ P₀, ite_eq_left (mem_univ _), sum_const, card_univ, smul_eq_mul] at h3
  have := H.C4; have := H.cM
  omega

lemma sy_big (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) : m + 2 ≤ 2 * Fintype.card P := by
  have h1 := H.lnk_le univ P₀
  have h2 : lnk tr univ P₀ = m := by
    rw [← H.deg P₀, lnk, filter_eq_self.2 fun t ht => ?_]
    obtain ⟨q, hq, hne⟩ := exists_mem_ne (show 1 < (tr t).card by rw [H.card3]; omega) P₀
    exact ⟨q, hq, hne, mem_univ _⟩
  rw [h2, card_erase_of_mem (mem_univ _), card_univ] at h1
  have := Fintype.card_pos_iff.2 ⟨P₀⟩
  omega
end

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {θ : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G] [Fintype Q] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (W : Wk a b c D χ g i neg) (hθ : Function.Surjective θ) (hK : θ.ker ≤ D)
  (Hq : Pts (θ a) (θ b) (θ c) (D.map θ)) (Iq : Invs (θ a) (θ b) (θ c)) (ya : χq (θ a) = -1)
  (yb : χq (θ b) = -1) (yc : χq (θ c) = -1)
  (Wq : Wk (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg)
include H I xa xb xc W

include hθ hK Hq Iq ya yb yc Wq

/-- **The numbers of points.** -/
theorem wt_ok {r : Q} {n L W' : ℕ} (E : Fl (θ a) (θ b) (θ c) (D.map θ) χq r n)
    (R : Ring (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg) (hL : ColCommon (θ a) (D.map θ) L)
    (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) 
    (hok : Ok (orderOf (θ c * θ b)) L W') :
    (∀ z, z ≠ cyl a b c g i neg (g 0) → 1 ≤ wt a b c D g i neg z ∧ wt a b c D g i neg z ≤ 3) ∧
    Nat.card {z // z ≠ cyl a b c g i neg (g 0) ∧ wt a b c D g i neg z = 3} ≤ L ∧
    orderOf (θ c * θ b) + 2 ≤ 2 * Nat.card (G ⧸ D) ∧
    Nat.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + orderOf (θ c * θ b) := by
  have HS := toSy Hq Iq ya yb yc E R hL hD hok
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hθ hK
  set B := bagC (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg with hB
  -- the bag of a point of the quotient
  have bag : ∀ p : G ⧸ D, ∃ x : G, (x : G ⧸ D) = p ∧ cyl a b c g i neg x = cyl a b c g i neg (ne b c D g i p) ∧
      ¬ Inner (θ b) (θ c) (fun k => θ (g k)) i (θ x) ∧
      B (φ p) = cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg (θ x) := by
    intro p
    have h1 := ne_spec Hq Iq ya yb yc Wq (φ p)
    obtain ⟨x, hx⟩ := hθ (ne (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i (φ p))
    rw [← hx] at h1
    have h2 : (x : G ⧸ D) = p := φ.injective (by rw [hφ]; exact h1.2)
    refine ⟨x, h2, ?_, h1.1, ?_⟩
    · have := ne_cyl H I xa xb xc W (x := x) fun h => h1.1 (th_inner h)
      rw [h2] at this; exact this.symm
    · rw [← h1.2, hB]
      by_cases h3 : OnC (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg (θ x : Q ⧸ D.map θ)
      · rw [bagC, ite_eq_left h3]
        exact cyl_eq.2 (onC_long Hq Iq ya yb yc Wq h1.1 h3)
      · exact bagC_mk Hq Iq ya yb yc E R h3
  have same : ∀ p q : G ⧸ D, cyl a b c g i neg (ne b c D g i p) = cyl a b c g i neg (ne b c D g i q) ↔
      B (φ p) = B (φ q) := by
    intro p q
    obtain ⟨x, -, x1, x2, x3⟩ := bag p
    obtain ⟨y, -, y1, y2, y3⟩ := bag q
    rw [← x1, ← y1, x3, y3, cyl_eq, cyl_eq]
    exact (same_cycles H I xa xb xc W hθ hK Hq Iq ya yb yc Wq x2 y2).symm
  have hw : ∀ p, wt a b c D g i neg (cyl a b c g i neg (ne b c D g i p)) =
      (univ.filter fun q => B q = B (φ p)).card := fun p => by
    rw [ReflOddAll.wt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (φ.subtypeEquiv fun q => same q p)
  have hoff : ∀ p, cyl a b c g i neg (ne b c D g i p) ≠ cyl a b c g i neg (g 0) →
      φ p ∉ Cf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i neg := fun p h1 h2 => h1 (by
    rw [← ne_cyl H I xa xb xc W (g_not_inner H xb xc W 0), same]
    rw [hφ]
    exact (mem_fb.1 (by rw [HS.fC]; exact h2)))
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw]
    have := sy_fib HS (hoff p hz)
    exact ⟨this.1, this.2.1⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (le_trans (card_le_card (t := ((Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 0 ∩
      Mf (θ a) (θ b) (θ c) (D.map θ) (fun k => θ (g k)) i 1).image fun q =>
        cyl a b c g i neg (ne b c D g i (φ.symm q)))) ?_) card_image_le) (by have := HS.cJ; omega)
    intro z hz
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    obtain ⟨p, rfl⟩ := cyl_ne H I xa xb xc W z
    rw [hw] at h2
    obtain ⟨q, h3, h4⟩ := (sy_fib HS (hoff p h1)).2.2 h2
    refine mem_image.2 ⟨q, h3, ?_⟩
    rw [same, Equiv.apply_symm_apply]; exact h4
  · have := sy_big HS
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_congr φ] at this
  · have : Fintype (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) := Fintype.ofFinite _
    have h1 := sy_bags HS
    have h2 : Fintype.card (Cyl (θ a) (θ b) (θ c) (fun k => θ (g k)) i neg) ≤ Fintype.card (Cyl a b c g i neg) := by
      choose s hs using HS.surj
      refine Fintype.card_le_of_injective (fun z => cyl a b c g i neg (ne b c D g i (φ.symm (s z)))) fun z z' h => ?_
      have h3 := (same _ _).1 h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
      rw [← hs z, ← hs z']; exact h3
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega

/-- **The numbers of points**, for all numbers `m` that are covered. -/
theorem wt_facts {r : Q} {n L : ℕ} (E : Fl (θ a) (θ b) (θ c) (D.map θ) χq r n)
    (R : Ring (θ a) (θ b) (θ c) (D.map θ) χq (fun k => θ (g k)) i neg) (hL : ColCommon (θ a) (D.map θ) L)
    (hD : Nat.card (D.map θ) = 2 * orderOf (θ c * θ b)) (hn : Nice (orderOf (θ c * θ b)) L) :
    ∃ L', (∀ z, z ≠ cyl a b c g i neg (g 0) → 1 ≤ wt a b c D g i neg z ∧ wt a b c D g i neg z ≤ 3) ∧
    Nat.card {z // z ≠ cyl a b c g i neg (g 0) ∧ wt a b c D g i neg z = 3} ≤ L' ∧
    5 * L' + 2 < Nat.card (G ⧸ D) ∧
    Nat.card (G ⧸ D) ≤ Nat.card (Cyl a b c g i neg) + orderOf (θ c * θ b) := by
  obtain ⟨L', W', hl, h5, h⟩ | ⟨h1, h2, h3⟩ := hn.cases
  · obtain ⟨w1, w2, w3, w4⟩ := wt_ok H I xa xb xc W hθ hK Hq Iq ya yb yc Wq E R (ReflLift.col_mono hL hl) hD h
    exact ⟨L', w1, w2, by omega, w4⟩
  · obtain ⟨w1, w2, w3, w4⟩ := ReflJoin.wt_facts H I xa xb xc W hθ hK Hq Iq ya yb yc Wq E R hL hD h1 h2 h3
    exact ⟨L, w1, w2, by omega, w4⟩

end

end ReflTiny
