import HexMap.Glue
import Parity.Main

/-! Existence of the set `J` from the matroid parity formula (Lemmas 4 and 6). -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

/-- A connected component of the hexagon graph off the zigzag. -/
structure Comp (H : Zig G) (K : Finset G) : Prop where
  ne : K.Nonempty
  sub : K ⊆ H.V
  tc : TC H K
  cl : ∀ g ∈ K, (H.α g) ∈ H.V → (H.α g) ∈ K
  conn : ∀ A : Finset G, TC H A → (∀ g ∈ A, g ∈ H.V → (H.α g) ∈ H.V → (H.α g) ∈ A) →
    (A ∩ K).Nonempty → K ⊆ A

/-- Ranks modulo `K` are subadditive. -/
lemma rank_sub {U ι : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [DecidableEq ι] (K : Submodule ℚ U) (X : ι → Submodule ℚ U) (s : Finset ι) :
    finrank ℚ ↥(K ⊔ s.sup X) ≤ finrank ℚ K + ∑ i ∈ s, (finrank ℚ ↥(K ⊔ X i) - finrank ℚ K) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, sup_bot_eq]; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ X i) (K ⊔ s.sup X)
    have h2 : finrank ℚ K ≤ finrank ℚ ↥((K ⊔ X i) ⊓ (K ⊔ s.sup X)) :=
      Submodule.finrank_mono (le_inf le_sup_left le_sup_left)
    have h3 : K ⊔ (X i ⊔ s.sup X) = (K ⊔ X i) ⊔ (K ⊔ s.sup X) := by
      rw [sup_sup_sup_comm, sup_idem]
    have h4 : finrank ℚ K ≤ finrank ℚ ↥(K ⊔ X i) := Submodule.finrank_mono le_sup_left
    rw [h3]
    omega

lemma even_up_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℕ) :
    (∑ i ∈ s, r i) + (∑ i ∈ s, r i) % 2 ≤ ∑ i ∈ s, (r i + r i % 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; omega

/-- Merging two colours that share a vector outside `K`. -/
lemma merge {U ι : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] [Fintype ι]
    [DecidableEq ι] (α β : ι → U) (K : Submodule ℚ U) (p : ι → ι) {i j : ι} (hij : p i ≠ p j)
    {v : U} (hv : v ∉ K) (hi : v ∈ pairSpan ℚ α β {i}) (hj : v ∈ pairSpan ℚ α β {j}) :
    ∃ p' : ι → ι, value α β K p' ≤ value α β K p ∧
      (Finset.univ.image p').card < (Finset.univ.image p).card := by
  let p' : ι → ι := fun k => if p k = p j then p i else p k
  refine ⟨p', ?_, ?_⟩
  · let P : ι → Submodule ℚ U := fun c => pairSpan ℚ α β (p ⁻¹' {c})
    let P' : ι → Submodule ℚ U := fun c => pairSpan ℚ α β (p' ⁻¹' {c})
    let r : (ι → Submodule ℚ U) → ι → ℕ := fun P c => (finrank ℚ ↥(K ⊔ P c) - finrank ℚ K) / 2
    have e : ∀ c, c ≠ p i → c ≠ p j → r P' c = r P c := by
      intro c h1 h2
      have : p' ⁻¹' {c} = p ⁻¹' {c} := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff, p']
        by_cases hk : p k = p j
        · simp only [hk, ite_true]
          exact ⟨fun h => absurd h.symm h1, fun h => absurd h.symm h2⟩
        · simp [hk]
      have h3 : P' c = P c := by
        change pairSpan ℚ α β (p' ⁻¹' {c}) = _
        rw [this]
      simp only [r]; rw [h3]
    have e2 : r P' (p j) = 0 := by
      have : p' ⁻¹' {p j} = ∅ := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff, p', Set.mem_empty_iff_false, iff_false]
        by_cases hk : p k = p j
        · simpa [hk] using hij
        · simp [hk]
      have h0 : P' (p j) = ⊥ := by
        change pairSpan ℚ α β (p' ⁻¹' {p j}) = _
        rw [this]; simp [pairSpan]
      simp only [r]
      rw [h0, sup_bot_eq]; simp
    have e1 : r P' (p i) ≤ r P (p i) + r P (p j) := by
      have h1 : P' (p i) ≤ P (p i) ⊔ P (p j) := by
        refine pairSpan_le fun k hk => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, p'] at hk
        by_cases h : p k = p j
        · exact ⟨Submodule.mem_sup_right (left_mem α β h), Submodule.mem_sup_right (right_mem α β h)⟩
        · rw [ite_eq_right h] at hk
          exact ⟨Submodule.mem_sup_left (left_mem α β hk), Submodule.mem_sup_left (right_mem α β hk)⟩
      have h2 : finrank ℚ ↥(K ⊔ P' (p i)) ≤ finrank ℚ ↥((K ⊔ P (p i)) ⊔ (K ⊔ P (p j))) :=
        Submodule.finrank_mono (by
          rw [sup_sup_sup_comm, sup_idem]; exact sup_le_sup_left h1 _)
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq (K ⊔ P (p i)) (K ⊔ P (p j))
      have h4 : K < (K ⊔ P (p i)) ⊓ (K ⊔ P (p j)) := by
        refine lt_of_le_of_ne (le_inf le_sup_left le_sup_left) fun h => hv ?_
        rw [h]
        exact ⟨Submodule.mem_sup_right (pairSpan_mono α β (by rintro _ rfl; rfl) hi),
          Submodule.mem_sup_right (pairSpan_mono α β (by rintro _ rfl; rfl) hj)⟩
      have h5 := Submodule.finrank_lt_finrank_of_lt h4
      simp only [r]
      omega
    have hs : ∀ f : ι → ℕ, ∑ c, f c = f (p i) + (f (p j) + ∑ c ∈ (Finset.univ.erase (p i)).erase
        (p j), f c) := by
      intro f
      rw [Finset.add_sum_erase _ _ (by simp [hij.symm]), Finset.add_sum_erase _ _ (by simp)]
    change _ + ∑ c, r P' c ≤ _ + ∑ c, r P c
    have h6 : ∑ c ∈ (Finset.univ.erase (p i)).erase (p j), r P' c =
        ∑ c ∈ (Finset.univ.erase (p i)).erase (p j), r P c := Finset.sum_congr rfl fun c (hc : c ∈ (Finset.univ.erase (p i)).erase (p j)) => e c
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Finset.ne_of_mem_erase hc)
    have h7 : ∑ c, r P' c = r P' (p i) + (r P' (p j) +
      ∑ c ∈ (Finset.univ.erase (p i)).erase (p j), r P' c) := hs (r P')
    have h8 : ∑ c, r P c = r P (p i) + (r P (p j) +
      ∑ c ∈ (Finset.univ.erase (p i)).erase (p j), r P c) := hs (r P)
    omega
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨p j, by simp, ?_⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, p']
      intro k
      by_cases hk : p k = p j
      · simpa [hk] using hij
      · simp [hk]
    · intro c hc
      simp only [Finset.mem_image, Finset.mem_univ, true_and, p'] at hc ⊢
      obtain ⟨k, rfl⟩ := hc
      by_cases hk : p k = p j
      · exact ⟨i, by simp [hk]⟩
      · exact ⟨k, by simp [hk]⟩

namespace Zig
variable (H : Zig G)
include H

lemma sites_card : (out H H.V H.V).card = H.D.card := by
  have : (out H H.V H.V : Set G) = (fun d => (H.ψ d)) '' (H.D : Set G) := by
    ext g
    simp only [out, Finset.coe_filter, Set.mem_ofPred_eq, H.mem_V, not_not, Set.mem_image,
      SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨d, hd, rfl⟩ := (H.site_iff h1).1 h2
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      have h1 := H.ψ_notMem hd
      exact ⟨h1, (H.site_iff h1).2 ⟨d, hd, rfl⟩⟩
  rw [← Set.ncard_coe_finset, this, Set.ncard_image_of_injective (f := H.ψ) _ fun _ _ h => H.t_inj (H.t_inj (H.a_inj h)),
    Set.ncard_coe_finset]

lemma card_V : H.V.card + 3 * H.D.card = Fintype.card G := by
  classical
  have h1 : (Finset.univ.filter fun g => g ∈ H.C).card = 3 * H.D.card := by
    rw [← H.ncard_C, ← Set.ncard_coe_finset]; congr 1; ext g; simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (fun g => g ∈ H.C)
  rw [h1, Finset.card_univ] at h2
  have h3 : H.V.card = (Finset.univ.filter fun g => ¬ g ∈ H.C).card := rfl
  omega

/-- The space of flows has dimension `|G| / 6`. -/
lemma finrank_flow : 6 * finrank ℚ (flow H H.V H.V) = Fintype.card G := by
  have h1 := H.flow_lower H.edges_V H.TC_V
  have h2 := H.flow_upper H.edges_V H.TC_V
  have h3 : con H H.V H.V = ⊥ := by
    rw [eq_bot_iff]
    rintro μ ⟨⟨h4, h5⟩, h6⟩
    rw [Submodule.mem_bot]
    funext g
    refine H.univ (A := {g | μ g = 0}) ⟨H.base, h4 _ H.base_notMem_V⟩ (fun g hg => ?_)
      (fun g hg => (h5 g).trans hg) g
    by_cases hv : (H.α g) ∈ H.V
    · by_cases hv' : g ∈ H.V
      · exact ((h6 g hv').1 hv).trans hg
      · exact (h6 _ hv).2 (by rwa [H.aa])
    · exact h4 _ hv
  rw [h3, finrank_bot] at h2
  rw [H.sites_card] at h1 h2
  have := H.card_V
  omega

/-- The value of a flow at `g`. -/
noncomputable def ev (g : G) : Dual ℚ (flow H H.V H.V) := (LinearMap.proj g).comp (Submodule.subtype _)

lemma ev_apply (g : G) (φ : flow H H.V H.V) : H.ev g φ = φ.1 g := rfl

lemma ev_off {g : G} (hg : g ∉ H.V) : H.ev g = 0 := by
  ext φ; exact φ.2.1.1 g hg

lemma ev_a {g : G} (hg : g ∈ H.V) (hga : (H.α g) ∈ H.V) : H.ev (H.α g) = - H.ev g := by
  ext φ; exact φ.2.1.2 g hg hga

lemma ev_t (g : G) : H.ev g + H.ev (H.τ g) + H.ev (H.τ (H.τ g)) = 0 := by
  ext φ; exact congrFun φ.2.2 g

omit [Fintype G] [DecidableEq G] in
/-- Two darts at the same hexagon. -/
def hexS (H : Zig G) : Setoid G where
  r g h := g = h ∨ g = H.τ h ∨ g = H.τ (H.τ h)
  iseqv := ⟨fun _ => Or.inl rfl, by
      rintro g h (rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr (Or.inr (H.ttt h).symm), Or.inr (Or.inl (H.ttt h).symm)], by
      rintro g h k (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp [H.ttt]⟩

omit [Fintype G] [DecidableEq G] in
/-- The hexagons. -/
def Hex (H : Zig G) := Quotient H.hexS

noncomputable instance : Fintype (Hex H) :=
  haveI : Finite (Hex H) := Quotient.finite _
  Fintype.ofFinite _

/-- The hexagon of a dart. -/
def hx (g : G) : Hex H := Quotient.mk H.hexS g

/-- A dart of a hexagon. -/
noncomputable def Hex.out {H : Zig G} (q : Hex H) : G := Quotient.out q

lemma hx_out (q : Hex H) : H.hx q.out = q := Quotient.out_eq q

lemma hex_cases {g h : G} (e : H.hx g = H.hx h) : g = h ∨ g = H.τ h ∨ g = H.τ (H.τ h) :=
  Quotient.exact e

lemma hex_t (g : G) : H.hx (H.τ g) = H.hx g := Quotient.sound (s := H.hexS) (Or.inr (Or.inl rfl))

/-- The two chosen edges of a hexagon. -/
noncomputable def e1 (q : Hex H) : Dual ℚ (flow H H.V H.V) := H.ev q.out
noncomputable def e2 (q : Hex H) : Dual ℚ (flow H H.V H.V) := H.ev (H.τ q.out)

lemma ev_mem (g : G) : H.ev g ∈ pairSpan ℚ H.e1 H.e2 {(H.hx g)} := by
  have key : ∀ (q : Hex H) (g : G), (g = q.out ∨ g = (H.τ q.out) ∨
      g = (H.τ (H.τ q.out))) → H.ev g ∈ pairSpan ℚ H.e1 H.e2 {q} := by
    intro q g h
    have m1 : H.e1 q ∈ pairSpan ℚ H.e1 H.e2 {q} := left_mem _ _ rfl
    have m2 : H.e2 q ∈ pairSpan ℚ H.e1 H.e2 {q} := right_mem _ _ rfl
    rcases h with rfl | rfl | rfl
    · exact m1
    · exact m2
    · rw [eq_neg_of_add_eq_zero_right (H.ev_t q.out)]
      exact Submodule.neg_mem _ (Submodule.add_mem _ m1 m2)
  exact key _ _ (H.hex_cases (H.hx_out (H.hx g)).symm)

lemma ev_span : Submodule.span ℚ (Set.range H.ev) = ⊤ := by
  have h1 : (Submodule.span ℚ (Set.range H.ev)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_dualCoannihilator] at hf
    rw [Submodule.mem_bot]
    exact Subtype.ext (funext fun g => hf (H.ev g) (Submodule.subset_span ⟨g, rfl⟩))
  have h2 := Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := Submodule.span ℚ (Set.range H.ev))
  rw [← h2, h1, Submodule.dualAnnihilator_bot]

/-- A matching of full size gives the set `J`. -/
lemma tree_of_matching (S : Finset (Hex H)) (hS : IsMatching ℚ H.e1 H.e2 S)
    (hc : 2 * S.card = finrank ℚ (flow H H.V H.V)) : ∃ J, Tree H J := by
  classical
  let J : Finset G := Finset.univ.filter fun g => (H.hx g) ∈ S
  have mJ : ∀ g, g ∈ J ↔ (H.hx g) ∈ S := fun g => by simp [J]
  have hdet : ∀ φ ∈ flow H H.V H.V, (∀ g ∈ J, φ g = 0) → φ = 0 := by
    intro φ hφ h0
    have h1 : pairSpan ℚ H.e1 H.e2 (S : Set (Hex H)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [(isMatching_iff _ _ _).1 hS, hc, Subspace.dual_finrank_eq]
    have h2 : pairSpan ℚ H.e1 H.e2 (S : Set (Hex H))
        ≤ LinearMap.ker (LinearMap.applyₗ (⟨φ, hφ⟩ : flow H H.V H.V) :
          Dual ℚ (flow H H.V H.V) →ₗ[ℚ] ℚ) := by
      refine pairSpan_le fun q hq => ⟨h0 _ ((mJ _).2 ?_), h0 _ ((mJ _).2 ?_)⟩
      · rw [H.hx_out]; exact hq
      · rw [H.hex_t, H.hx_out]; exact hq
    rw [h1] at h2
    funext g
    exact h2 (Submodule.mem_top (x := H.ev g))
  refine ⟨J, ?_, ?_, hdet, ?_⟩
  · intro g hg
    rw [mJ] at hg ⊢; rwa [H.hex_t]
  · intro g hg
    by_contra hv
    have h1 : H.e1 (H.hx g) = 0 := by
      apply H.ev_off
      intro h
      rcases H.hex_cases (H.hx_out (H.hx g)) with h' | h' | h' <;> rw [h'] at h
      · exact hv h
      · exact hv ((H.TC_iff H.TC_V).1 h)
      · exact hv ((H.TC_iff H.TC_V).1 ((H.TC_iff H.TC_V).1 h))
    have h2 := hS.ne_zero (Sum.inl ⟨(H.hx g), (mJ g).1 hg⟩ : S ⊕ S)
    exact h2 h1
  · intro y hy
    let E : flow H H.V H.V →ₗ[ℚ] (S → ℚ × ℚ) :=
      LinearMap.pi fun q => (H.e1 q.1).prod (H.e2 q.1)
    have hinj : Function.Injective E := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨φ, hφ⟩ h0
      refine Subtype.ext (hdet φ hφ fun g hg => ?_)
      have h1 := congrFun h0 ⟨H.hx g, (mJ g).1 hg⟩
      have h2 : φ (H.hx g).out = 0 := congrArg Prod.fst h1
      have h3 : φ ((H.τ (H.hx g).out)) = 0 := congrArg Prod.snd h1
      have h4 := congrFun hφ.2 (H.hx g).out
      rw [cst_apply, h2, h3] at h4
      rcases H.hex_cases (H.hx_out (H.hx g)).symm with h | h | h <;> rw [h]
      exacts [h2, h3, by simpa using h4]
    have hsurj : Function.Surjective E := by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
      rw [Module.finrank_pi_fintype]
      simp only [finrank_prod, finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul]
      omega
    obtain ⟨⟨φ, hφ⟩, h0⟩ := hsurj fun q => (y q.1.out, y (H.τ q.1.out))
    refine ⟨φ, hφ, fun g hg => ?_⟩
    have h1 := congrFun h0 ⟨H.hx g, (mJ g).1 hg⟩
    have h2 : φ (H.hx g).out = y (H.hx g).out := congrArg Prod.fst h1
    have h3 : φ ((H.τ (H.hx g).out)) = y ((H.τ (H.hx g).out)) :=
      congrArg Prod.snd h1
    have h4 := congrFun hφ.2 (H.hx g).out
    have h5 := congrFun hy (H.hx g).out
    rw [cst_apply] at h4 h5
    simp only [Pi.zero_apply] at h4 h5
    rcases H.hex_cases (H.hx_out (H.hx g)).symm with h | h | h <;> rw [h]
    exacts [h2, h3, by linarith]

end Zig
end HexMap
