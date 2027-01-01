import ReflTop.Choice
import ReflBlow.TwTree

/-! The tree of untouched hexagons with twins, if at most `J` points are in a band at `P_0` and in one at
`P_1`. -/

namespace ReflBlow.Odd

set_option linter.unusedSectionVars false

open EvenLast (card_sm' sm_clean)
open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2 exists_red
  tree_of_red
open ReflDense hiding exists_cho3 tree_col card_cm card_dirty2 card_spc exists_at exists_he exists_choice3
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ReflTop
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- **The tree on the cycles**, as `OddSharp.tree_of_red_col`; its hexagons outside `E₀` avoid the cycles in `Rm`. -/
theorem tree_of_red [Fintype G] {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {L T M N : ℕ} (hL : ColCommon a D L)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M)
    (hT : ∀ v : G, ¬ Av a b c D g i neg Rm (v : G ⧸ D) → (Nn a b c D g i v).card ≤ T)
    (hN : 2 * M + 2 + T ≤ N) (hMd : 70 * (2 * M + 164) ≤ orderOf (c * b))
    (hLN : 70 * (2 * M + 164) + 160 * L ≤ orderOf (c * b) ∨ ∀ k, 400 * i k ≤ 90 * orderOf (c * b))
    (hm6 : 24000 ≤ orderOf (c * b)) (hm : 8 * N ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, E₀ ⊆ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, e ∈ E₀ ∨ ∀ x ∈ hexagon a b e, ¬ Av a b c D g i neg Rm (x : G ⧸ D) := by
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
    simp only [X₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Av, not_or]
  have hbag : ∀ p, p ∉ X₀ → (bag p).1 = cy a b c D g i neg p := fun p hp => by
    simp only [bag]; rw [dite_eq_left ((hX p).1 hp).2]
  have hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q := fun p q hp hq h => by
    have := congrArg Subtype.val h
    rw [hbag p hp, hbag q hq] at this
    exact (cy_iff H I xa xb xc E R ((hX p).1 hp).1 ((hX q).1 hq).1).1 this
  have hXc : X₀.card ≤ M := by
    rwa [Set.ncard_eq_toFinset_card {p | Av a b c D g i neg Rm p}] at hM
  have : Fintype W := Fintype.ofFinite _
  obtain ⟨S, s1, s2, s3⟩ := Tw.tree_col H xb xc E R (V := W) (X₀ := X₀) (bag := bag) (fun w => by
      obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R fun h => w.2 (K.spc _ h)
      have h3 : p ∉ X₀ := (hX p).2 ⟨h1, by rw [h2]; exact w.2⟩
      exact ⟨p, h3, Subtype.ext (by rw [hbag p h3, h2])⟩)
    (fun k => by
      by_contra h; exact ((hX _).1 h).1 (dirtyP k)) hsm
    (fun p q q' hp h h' => clean_uniq H xb xc E R ((hX p).1 hp).1 h h') hL hXc
    (fun v hv => hT v fun h => ((hX _).1 hv).2 (h.resolve_left ((hX _).1 hv).1)) hN hMd hLN hm6 hm hD
    (by rwa [← Nat.card_eq_fintype_card])
  have hcl : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (x : G ⧸ D) ∉ X₀ := fun e he x hx' =>
    s1 e he _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩)
  refine ⟨E₀ ∪ S, Finset.subset_union_left, fun e he => ?_, fun Q hQ => ?_, ?_, fun e he => ?_⟩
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
  · refine (Finset.mem_union.1 he).imp id fun he x hx' h => ?_
    have h1 := (hX _).1 (hcl e he x ((hx_iff H).1 hx'))
    exact h.elim h1.1 h1.2

/-- **The tree with twins.** -/
theorem exists_twin_tree [Fintype G] (hv : Even (Nat.card (G ⧸ D))) (hD : Nat.card D = 2 * orderOf (c * b))
    {L J : ℕ} (hL : ColCommon a D L) (hC : {p | Cm a b c D g i p}.ncard ≤ J)
    (hm6 : 24000 ≤ orderOf (c * b)) (hmJ : 700 * J + 24080 ≤ orderOf (c * b))
    (hL3 : 21 * L ≤ orderOf (c * b))
    (hmL : 700 * J + 160 * L + 24080 ≤ orderOf (c * b) ∨ ∀ k, 400 * i k ≤ 90 * orderOf (c * b)) :
    ∃ (S : Finset G) (e₁ : G), e₁ ∈ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ¬ Dirty a b c D g i neg (e₁ : G ⧸ D) ∧ (∀ s, ¬ Dirty a b c D g i neg (nb a b e₁ s : G)) ∧
      (∀ s, ¬ Sm a b c D g i (e₁ : G ⧸ D) (nb a b e₁ s : G)) ∧
      ¬ Sm a b c D g i (nb a b e₁ false : G) (nb a b e₁ true : G) ∧
      ((∃ q, Bd a b c D g i (nb a b e₁ false : G) q) ↔ ∃ q, Bd a b c D g i (nb a b e₁ true : G) q) ∧
      ∀ e ∈ S, e ≠ e₁ → ∀ x ∈ hexagon a b e, ∀ s, ¬ Sm a b c D g i (x : G ⧸ D) (nb a b e₁ s : G) := by
  obtain ⟨K', hK⟩ : ∃ K', K' = 20 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = orderOf (c * b) / K' := ⟨_, rfl⟩
  have hyy : 20 * y ≤ orderOf (c * b) := by rw [hy, hK]; exact Nat.mul_div_le _ _
  obtain ⟨E₀, Rm₀, K₀, hin, hM₀⟩ := exists_red H I xa xb xc E R hL hC (by omega)
  let T := y + 1
  have hT := Nat.lt_div_mul_add (a := orderOf (c * b)) (show 0 < K' by omega)
  rw [← hy] at hT
  let Ex := Finset.univ.filter fun p : G ⧸ D => T ≤
    (Lk a b c r D g i 0 p).card + (Lk a b c r D g i 1 p).card
  have hEx : Ex.card ≤ K' := by
    by_contra hcon
    push Not at hcon
    have h1 : Ex.card * T ≤ orderOf (c * b) := few_over H R T
    have h2 : (K' + 1) * T ≤ Ex.card * T := Nat.mul_le_mul_right T hcon
    simp only [T] at h1 h2
    have h3 : (K' + 1) * (y + 1) = y * K' + K' + y + 1 := by ring
    omega
  obtain ⟨E₁, Rm, -, K, -, hEa, hM₁⟩ := extend H I xa xb xc E R K₀ hin Ex (by omega)
  obtain ⟨e₁, R₁, K₁, hM₂, hsub, d0, d1, hR, n0, n1, hk, hE⟩ := extend_twin H I xa xb xc E R K hC
    (M := 6 + 5 * J + 4 * K') (by omega) (by omega)
  obtain ⟨S, h0, h1, h2, h3, h4⟩ := tree_of_red H I xa xb xc E R K₁ hL (T := T)
    (M := 10 + 5 * J + 4 * K') (N := 2 * (10 + 5 * J + 4 * K') + 2 + T) (by omega)
    (fun v hv => by
      have h1 := card_Nn H xb xc E R (v := v) fun k h => hv (Or.inl (by rw [← h]; exact dirtyP k))
      have h2 : ¬ T ≤ _ := fun h => hv ((hEa _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).imp id (hsub _))
      omega) le_rfl (by omega) (hmL.imp (fun h => by omega) id) hm6 (by simp only [T]; omega) hD hv
  refine ⟨S, e₁, h0 (Finset.mem_insert_self _ _), h1, h2, h3, d0, d1, n0, n1, hk, fun e he hne x hx' s h => ?_⟩
  rcases h4 e he with h5 | h5
  · exact hE e ((Finset.mem_insert.1 h5).resolve_left hne) x hx' s h
  · have h6 := h5 x hx'
    have h7 := sm_clean H I xa xb xc E R (d1 s) h
    refine h6 (Or.inr ?_)
    rw [(cy_iff H I xa xb xc E R h7 (d1 s)).2 h, cy_eq H I xa xb xc E R (d1 s)]
    exact hR s

end

end ReflBlow.Odd
