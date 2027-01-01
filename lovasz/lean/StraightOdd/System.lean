import Straight.Vertex
import Straight.CountParts

/-! The system of free triples for an odd number `n ≥ 5` of hexagons at every point, with exact cuts
(`SHORT_ABAC.md`, sections 2 and 3). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Straight
open ExplodeSharp (pw)
open Classical

/-- The triples with a vertex in `A` and a vertex outside. -/
noncomputable def cf {V T : Type u} [Fintype T] (τ : T → Finset V) (A : Finset V) : ℕ :=
  (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

/-- The weight of a set of vertices. -/
def Wt {V : Type u} (w : V → ℕ) (A : Finset V) : ℕ := ∑ x ∈ A, w x

/-- A number `C` that is a bound for cuts with at least `k` points on both sides. -/
def CutOk (n k C : ℕ) : Prop :=
  C ≤ k * n ∧ 2 * C ≤ (n + 1) * n ∧ ∀ i, k ≤ i → i + 2 ≤ 2 * k → 2 * C + i * i ≤ i * (2 * n + 1)

/-- The system of free triples. Vertices have weight one or two, two vertices have at most
`u * w x * w y` common triples, and the cuts obey the exact bound `cut`. -/
structure SysO {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  upos : 0 < u
  hn : 5 ≤ n
  odd : Odd n
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg : ∀ x, (univ.filter fun t => x ∈ τ t).card + 2 * u * (w x - 1) = u * (n * w x)
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ u * (w x * w y)
  two : pw w univ = n
  tot : 2 * n + 1 ≤ Wt w univ
  par : Even (Fintype.card V)
  cut : ∀ k C : ℕ, CutOk n k C → ∀ A : Finset V, k ≤ Wt w A → k ≤ Wt w Aᶜ + 1 →
    C * u ≤ cf τ A + u * pw w A

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

lemma cf_compl (A : Finset V) : cf τ Aᶜ = cf τ A := by
  unfold cf; congr 1; ext t
  simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]; exact and_comm

lemma Wt_compl (A : Finset V) : Wt w A + Wt w Aᶜ = Wt w univ := sum_add_sum_compl A w

lemma pw_compl (A : Finset V) : pw w A + pw w Aᶜ = pw w univ := by
  simp only [pw, card_filter]; exact sum_add_sum_compl A _

section
variable (H : SysO τ w n u)
include H

lemma Wt_eq (A : Finset V) : Wt w A = A.card + pw w A := by
  rw [Wt, pw, card_filter, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases H.w12 x with h | h <;> simp [h]

lemma pw_le (A : Finset V) : pw w A ≤ A.card := card_le_card (filter_subset _ _)

/-- The numbers of a set `R`: the vertices of `R` in the triples, and the pairs of them. -/
lemma counts (R : Finset V) : ∑ t, (R ∩ τ t).card + 2 * u * pw w R = u * (n * Wt w R) ∧
    ∑ t, ((R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card) + u * (Wt w R + 2 * pw w R) ≤
      u * (Wt w R * Wt w R) := by
  have hp : ∑ x ∈ R, (w x - 1) = pw w R := by
    rw [pw, card_filter]
    exact sum_congr rfl fun x _ => by rcases H.w12 x with h | h <;> simp [h]
  constructor
  · have h2 : ∑ x ∈ R, (univ.filter fun t => x ∈ τ t).card = ∑ t, (R ∩ τ t).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter, filter_mem_eq_inter]
    rw [← h2, ← hp, Wt, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => H.deg x
  · have e1 : ∀ t, (R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card =
        ∑ x ∈ R, ∑ y ∈ R.erase x, if x ∈ τ t ∧ y ∈ τ t then 1 else 0 := by
      intro t
      rw [← offDiag_card, sum_sigma', ← card_filter]
      refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [mem_offDiag, mem_inter] at hp
        simp only [mem_filter, mem_sigma, mem_erase]
        exact ⟨⟨hp.1.1, fun h => hp.2.2 h.symm, hp.2.1.1⟩, hp.1.2, hp.2.1.2⟩
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        simpa using h
      · rintro ⟨x, y⟩ hp
        simp only [mem_filter, mem_sigma, mem_erase] at hp
        exact ⟨(x, y), by
          simp only [mem_offDiag, mem_inter]
          exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2.2, hp.2.2⟩, fun h => hp.1.2.1 h.symm⟩, rfl⟩
    have h1 : ∑ x ∈ R, ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card =
        ∑ t, ((R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card) := by
      simp only [e1, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    have h3 : ∑ x ∈ R, w x * w x = Wt w R + 2 * pw w R := by
      rw [← hp, Wt, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rcases H.w12 x with h | h <;> simp [h]
    rw [← h1, ← h3, Wt, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← add_sum_erase _ w hx]
    calc _ ≤ ∑ y ∈ R.erase x, u * (w x * w y) + u * (w x * w x) :=
          Nat.add_le_add_right (sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm) _
      _ = _ := by rw [← mul_sum, ← mul_sum]; ring

/-- **Cut Lemma (i).** The cut around a small set. -/
lemma cut_small (R : Finset V) : ((Wt w R : ℚ) * (2 * n + 1 - Wt w R)) / 2 - pw w R ≤ cf τ R / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  obtain ⟨h1, h2⟩ := counts H R
  have h3 : 2 * ∑ t, (R ∩ τ t).card ≤
      2 * cf τ R + ∑ t, ((R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card) := by
    rw [cf, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have h4 : (R ∩ τ t).card ≤ 3 := H.card3 t ▸ card_le_card inter_subset_right
    by_cases h5 : (R ∩ τ t).card = 3
    · rw [h5]; omega
    by_cases h6 : (R ∩ τ t).card = 0
    · rw [h6]; omega
    have h7 : (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R := by
      constructor
      · obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero h6)
        exact ⟨x, (mem_inter.1 hx).2, (mem_inter.1 hx).1⟩
      · by_contra hcon
        push Not at hcon
        refine h5 ?_
        rw [inter_eq_right.2 hcon, H.card3]
    rw [ite_eq_left h7]
    interval_cases h8 : (R ∩ τ t).card <;> omega
  rw [le_div_iff₀ hu]
  generalize ∑ t, (R ∩ τ t).card = a at *
  generalize ∑ t, ((R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card) = b at *
  have h1' : (a + 2 * u * pw w R : ℚ) = u * (n * Wt w R) := by exact_mod_cast h1
  have h2' : (b + u * (Wt w R + 2 * pw w R) : ℚ) ≤ u * (Wt w R * Wt w R) := by exact_mod_cast h2
  have h3' : (2 * a : ℚ) ≤ 2 * cf τ R + b := by exact_mod_cast h3
  nlinarith

/-- The cut bound, in units, with the exploded point on the other side. -/
lemma cut_k {k C : ℕ} (hC : CutOk n k C) {A : Finset V} (h1 : k ≤ Wt w A) (h2 : k ≤ Wt w Aᶜ + 1) :
    (C : ℚ) - pw w A ≤ cf τ A / u := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h3 : (C * u : ℚ) ≤ cf τ A + u * pw w A := by exact_mod_cast H.cut k C hC A h1 h2
  rw [le_div_iff₀ hu]; linarith

end

/-- Degrees and common triples. -/
lemma degcod {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {P₀ : Q}
    (H : PS Z pt n) (h1n : 1 ≤ n) : (∀ x : VV Z pt P₀, (univ.filter fun t => x ∈ tv (Z := Z) (pt := pt) (P₀ := P₀) t).card +
      2 * 6 * (ww x - 1) = 6 * (n * ww x)) ∧
    ∀ x y : VV Z pt P₀, x ≠ y → (univ.filter fun t => x ∈ tv t ∧ y ∈ tv t).card ≤ 6 * (ww x * ww y) := by
  have hmem : ∀ (A : VV Z pt P₀) (t : TT Z pt P₀), A ∈ tv t ↔ ∃ p ∈ tri Z pt t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  refine ⟨?_, ?_⟩
  · -- degrees
    intro A
    simp only [hmem]
    rw [cardT (P := fun g => ∃ p ∈ tri Z pt g, p ∈ A.1) _ inferInstance]
    have h1 : (univ.filter fun g : E => P₀ ∉ tri Z pt g ∧
        ∃ p ∈ tri Z pt g, p ∈ A.1).card = ∑ q ∈ A.1, (univ.filter fun g : E =>
          P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card := by
      rw [← card_biUnion]
      · congr 1; ext g
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h2, h, h1⟩, fun ⟨p, h2, h, h1⟩ => ⟨h, p, h1, h2⟩⟩
      · intro p hp q hq hpq
        refine disjoint_left.2 fun g h1 h2 => hpq ?_
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        exact V_inj H h3 h4 (mem_filter.1 h2).2.2 hp hq
    rw [h1]
    rcases V_cases H A with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : E =>
          P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card = 6 * n := fun q hq => by
        have := deg_out H (mem_V H hq).1
        rwa [ite_eq_right (h3 q hq), add_zero] at this
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]; ring
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : E =>
          P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card = 6 * n - 6 := fun q hq => by
        have := deg_out H (mem_V H hq).1
        rw [ite_eq_left (h3 q hq)] at this
        omega
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]; omega
  · -- two vertices
    intro A B hAB
    simp only [hmem]
    rw [cardT (P := fun g => (∃ p ∈ tri Z pt g, p ∈ A.1) ∧ ∃ p ∈ tri Z pt g, p ∈ B.1) _ inferInstance]
    calc _ ≤ ∑ p ∈ A.1, ∑ q ∈ B.1, cod Z pt p q := by
          simp only [cod]
          refine le_trans (card_le_card (t := A.1.biUnion fun p => B.1.biUnion fun q =>
            univ.filter fun g => p ∈ tri Z pt g ∧ q ∈ tri Z pt g) fun g hg => ?_)
            (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
          obtain ⟨-, -, ⟨p, hp, hpA⟩, q, hq, hqB⟩ := mem_filter.1 hg
          exact mem_biUnion.2 ⟨p, hpA, mem_biUnion.2 ⟨q, hqB, mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩⟩
      _ ≤ A.1.card * (B.1.card * 6) := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun p hp => ?_
          rw [← smul_eq_mul (B.1.card)]
          exact sum_le_card_nsmul _ _ _ fun q hq => H.cod_le fun h => hAB (V_eq H hp (h ▸ hq))
      _ = _ := by unfold ww; ring

/-- The system of a symmetric system of points. -/
lemma toSysO {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {P₀ : Q}
    (H : PS Z pt n) {cr : E → Prop} {Γ : Type*} [Group Γ] [MulAction Γ Q] (S : Symm Z pt cr n Γ)
    (h5 : 5 ≤ n) (hodd : Odd n) (hv : Even (Fintype.card Q)) :
    SysO (tv (Z := Z) (pt := pt) (P₀ := P₀)) ww n 6 := by
  have hV := card_V H (P₀ := P₀)
  have hW := sum_ww H (P₀ := P₀)
  have hp := sum_two H (P₀ := P₀)
  have hPV : Fintype.card (VV Z pt P₀) + pw (ww (Z := Z) (pt := pt) (P₀ := P₀)) univ =
      ∑ A : VV Z pt P₀, ww A := by
    rw [pw, ← card_univ, card_eq_sum_ones, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rcases V_cases H A with h | h <;> simp [h.1]
  have hpar : Even (Fintype.card (VV Z pt P₀)) := by
    rw [Nat.even_iff] at hv ⊢; rw [Nat.odd_iff] at hodd; omega
  have hcard : n ≤ Fintype.card (VV Z pt P₀) := by
    rw [← card_univ]; exact hp.symm.le.trans (card_le_card (filter_subset _ _))
  obtain ⟨d1, d2⟩ := degcod H (P₀ := P₀) (by omega)
  refine ⟨tv_card H, by omega, h5, hodd, fun A => (V_cases H A).imp (·.1) (·.1), d1, d2, hp, ?_,
    hpar, fun k C hC A h1 h2 => ?_⟩
  · rw [Nat.even_iff] at hpar; rw [Nat.odd_iff] at hodd
    change _ ≤ ∑ A : VV Z pt P₀, ww A
    have : pw (ww (Z := Z) (pt := pt) (P₀ := P₀)) univ = n := hp
    omega
  · have h3 : C * 6 ≤ cut Z pt (A.biUnion VV.pts) := by
      obtain ⟨c1, c2, c3⟩ := hC
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [zero_mul] at c1; rw [Nat.le_zero.1 c1]; exact Nat.zero_le _
      refine H.cut_general S (k := k) hk ?_ ?_ (fun B hB _ hB2 => ?_) _
        ((card_union_V H A).symm ▸ h1) (h2.trans (compl_V H A))
      · calc C * 6 ≤ k * n * 6 := Nat.mul_le_mul_right 6 c1
          _ = _ := by ring
      · calc 2 * (C * 6) = 2 * C * 6 := by ring
          _ ≤ (n + 1) * n * 6 := Nat.mul_le_mul_right 6 c2
          _ = _ := by ring
      · have h4 := H.cut_ge B
        have h5 := c3 _ hB hB2
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ B.card by omega)
        rw [hm] at h4 h5
        rw [Nat.add_sub_cancel_left] at h4
        generalize cut Z pt B = X at *
        nlinarith
    have h4 := cut_V H A
    change _ ≤ 6 * pw ww A + cf tv A at h4
    omega

end StraightOdd
