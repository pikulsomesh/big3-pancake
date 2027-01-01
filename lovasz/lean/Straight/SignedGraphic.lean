import Graphic.Main

/-! The graphic matching problem of `PROOF_DRAFT.md`, section 4 (Lemmas 5 and 6): on an even number of
vertices the min-max formula has only one optimal pair, the zero space with one colour. -/

namespace Straight.Signed

universe u v

set_option linter.unusedSectionVars false

open Finset hiding val
open HardCase Graphic Module
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {x y z : T → V}
  {F : Type v} [Field F]

lemma dcol (hτ : ∀ t, τ t = {x t, y t, z t}) (p : T → T) (c : T) :
    finrank F (ZF F (col x y z p c)) + classes (joinS τ {t | p t = c}) = Fintype.card V := by
  have : ({t | p t = c} : Set T) = ((univ.filter fun t => p t = c : Finset T) : Set T) := by ext; simp
  rw [this, joinS_eq hτ]
  exact dim_Z _

lemma value_eq (K : Submodule F (V → F)) (p : T → T) :
    Parity.value (fun t => edF F (x t) (y t)) (fun t => edF F (x t) (z t)) K p = val x y z K p := by
  unfold Parity.value val
  congr 1
  refine sum_congr rfl fun c _ => ?_
  have : p ⁻¹' {c} = ((univ.filter fun t => p t = c : Finset T) : Set T) := by ext; simp
  rw [this, pairSpan_eq]; rfl

lemma rk_bot (X : Submodule F (V → F)) : rk ⊥ X = finrank F X := by
  have := rk_add ⊥ X
  rwa [bot_inf_eq, finrank_bot, add_zero] at this

/-- An optimal pair with the largest space, and then the most colours. -/
lemma exists_ext {ν : ℕ} (low : ∀ (K : Submodule F (V → F)) p, ν ≤ val x y z K p)
    {K₀ : Submodule F (V → F)} {p₀ : T → T} (h₀ : val x y z K₀ p₀ = ν) :
    ∃ (K : Submodule F (V → F)) (p : T → T), Ext x y z ν K p := by
  let D : ℕ → Prop := fun d => ∃ K : Submodule F (V → F), ∃ p, val x y z K p = ν ∧ finrank F K = d
  have hb : ∀ d, D d → d ≤ finrank F (V → F) := by
    rintro _ ⟨K, -, -, rfl⟩; exact Submodule.finrank_le K
  have hD : D (finrank F K₀) := ⟨K₀, p₀, h₀, rfl⟩
  obtain ⟨K, p₁, h1, h2⟩ : D (Nat.findGreatest D (finrank F (V → F))) := Nat.findGreatest_spec (hb _ hD) hD
  let E : ℕ → Prop := fun e => ∃ p, val x y z K p = ν ∧ (univ.image p).card = e
  have hE : E (univ.image p₁).card := ⟨p₁, h1, rfl⟩
  obtain ⟨p, h3, h4⟩ : E (Nat.findGreatest E (Fintype.card T)) := Nat.findGreatest_spec (card_le_univ _) hE
  refine ⟨K, p, low, h3, fun K' p' h => ?_, fun p' h => ?_⟩
  · rw [h2]; exact Nat.le_findGreatest (hb _ ⟨K', p', h, rfl⟩) ⟨K', p', h, rfl⟩
  · rw [h4]; exact Nat.le_findGreatest (card_le_univ _) ⟨p', h, rfl⟩

section Glue
variable (x₀ y₀ : V)

/-- Glue `y₀` to `x₀`. -/
noncomputable def glue (h : x₀ ≠ y₀) (v : V) : {v : V // v ≠ y₀} := if h' : v = y₀ then ⟨x₀, h⟩ else ⟨v, h'⟩

variable {x₀ y₀} (h : x₀ ≠ y₀)

lemma glue_y : glue x₀ y₀ h y₀ = ⟨x₀, h⟩ := by simp [glue]
lemma glue_of {v : V} (hv : v ≠ y₀) : glue x₀ y₀ h v = ⟨v, hv⟩ := by simp [glue, hv]

lemma glue_eq {v w : V} (e : glue x₀ y₀ h v = glue x₀ y₀ h w) (hvw : v ≠ w) :
    (v = x₀ ∧ w = y₀) ∨ (v = y₀ ∧ w = x₀) := by
  by_cases hv : v = y₀ <;> by_cases hw : w = y₀
  · exact absurd (hv.trans hw.symm) hvw
  · rw [hv, glue_y, glue_of h hw] at e
    exact Or.inr ⟨hv, (Subtype.mk.inj e).symm⟩
  · rw [hw, glue_y, glue_of h hv] at e
    exact Or.inl ⟨Subtype.mk.inj e, hw⟩
  · rw [glue_of h hv, glue_of h hw] at e
    exact absurd (Subtype.mk.inj e) hvw

/-- A normal form after gluing gives one before it, with a smaller constant. -/
lemma pull (h3 : ∀ t, (τ t).card = 3)
    (N : Normal (fun t : {t // ¬ (x₀ ∈ τ t ∧ y₀ ∈ τ t)} => (τ t.1).image (glue x₀ y₀ h)) 3) :
    ∃ M : Normal τ 2, ¬ Function.Injective M.π := by
  letI := N.fin
  let f := glue x₀ y₀ h
  let π : V → N.P := fun v => N.π (f v)
  have hcard : Fintype.card {v : V // v ≠ y₀} + 1 = Fintype.card V := by
    have := Fintype.card_subtype_compl (fun v : V => v = y₀)
    rw [Fintype.card_subtype_eq] at this
    have h1 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x₀⟩
    change Fintype.card {v : V // ¬ v = y₀} + 1 = _
    omega
  let New : Finset (Finset N.P) :=
    (univ.image fun t => (τ t).image π).filter fun s => s.card = 2 ∧ ¬ ∃ B ∈ N.𝓑, s ⊆ B
  have hNew : ∀ s ∈ New, s.card = 2 ∧ ¬ ∃ B ∈ N.𝓑, s ⊆ B := fun s hs => (mem_filter.1 hs).2
  have hsurj : Function.Surjective f := fun v => ⟨v.1, by simp only [f]; rw [glue_of h v.2]⟩
  refine ⟨@HardCase.Normal.mk V T _ τ 2 0 N.P N.fin π (N.surj.comp hsurj) (N.𝓑 ∪ New) ?_ ?_ ?_ ?_, ?_⟩
  · intro B hB
    rcases mem_union.1 hB with hB | hB
    · exact N.two_le B hB
    · exact (hNew B hB).1.ge
  · intro t ht
    by_cases hex : ∃ B ∈ N.𝓑, (τ t).image π ⊆ B
    · obtain ⟨B, hB, hs⟩ := hex
      exact ⟨B, mem_union_left _ hB, hs⟩
    by_cases hd : x₀ ∈ τ t ∧ y₀ ∈ τ t
    · refine ⟨_, mem_union_right _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ t), ?_, hex⟩), Subset.rfl⟩
      refine le_antisymm ?_ ht
      have e : (τ t).image π = ((τ t).erase y₀).image π := by
        ext q
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨v, hv, rfl⟩
          by_cases hvy : v = y₀
          · refine ⟨x₀, ⟨h, hd.1⟩, ?_⟩
            simp only [π, f]; rw [hvy, glue_y, glue_of h h]
          · exact ⟨v, ⟨hvy, hv⟩, rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv.2, rfl⟩
      rw [e]
      refine card_image_le.trans ?_
      rw [card_erase_of_mem hd.2, h3]
    · refine absurd ?_ hex
      have e : ((τ t).image f).image N.π = (τ t).image π := by rw [image_image]; rfl
      have := N.cover ⟨t, hd⟩
      change 2 ≤ (((τ t).image f).image N.π).card → ∃ B ∈ N.𝓑, ((τ t).image f).image N.π ⊆ B at this
      rw [e] at this
      exact this ht
  · have old : ∀ B ∈ N.𝓑, ∀ C ∈ New, (B ∩ C).card ≤ 1 := by
      intro B hB C hC
      obtain ⟨c1, c2⟩ := hNew C hC
      by_contra hlt
      have h1 := eq_of_subset_of_card_le (inter_subset_right : B ∩ C ⊆ C) (by omega)
      exact c2 ⟨B, hB, h1 ▸ inter_subset_left⟩
    intro B hB C hC hne
    rcases mem_union.1 hB with hB | hB <;> rcases mem_union.1 hC with hC | hC
    · exact N.inter B hB C hC hne
    · exact old B hB C hC
    · rw [inter_comm]; exact old C hC B hB
    · by_contra hlt
      have c1 := (hNew B hB).1
      have c2 := (hNew C hC).1
      have h1 := eq_of_subset_of_card_le (inter_subset_right : B ∩ C ⊆ C) (by omega)
      have h2 := eq_of_subset_of_card_le (inter_subset_left : B ∩ C ⊆ B) (by omega)
      exact hne (h2.symm.trans h1)
  · have h1 : ∑ B ∈ New, wt B.card = 0 := sum_eq_zero fun B hB => by rw [(hNew B hB).1]; rfl
    have h2 := sum_union_inter (s₁ := N.𝓑) (s₂ := New) (f := fun B => wt B.card)
    have h4 := N.count
    change _ ≤ 2 * Fintype.card N.P + 0
    omega
  · intro hi
    refine h (hi ?_)
    change N.π (glue x₀ y₀ h x₀) = N.π (glue x₀ y₀ h y₀)
    rw [glue_y, glue_of h h]

end Glue

/-- **Lemma 5.** A largest forest that does not connect two given vertices. -/
theorem exists_apart (hτ : ∀ t, τ t = {x t, y t, z t}) (h3 : ∀ t, (τ t).card = 3)
    (hV : Even (Fintype.card V)) (hnormal : ∀ N : Normal τ 2, Function.Injective N.π)
    (F : Type v) [Field F] {x₀ y₀ : V} (h : x₀ ≠ y₀) :
    ∃ S : Finset T, Parity.IsMatching F (fun t => edF F (x t) (y t)) (fun t => edF F (x t) (z t)) S ∧
      2 * S.card + 2 = Fintype.card V ∧
      edF F x₀ y₀ ∉ Parity.pairSpan F (fun t => edF F (x t) (y t)) (fun t => edF F (x t) (z t)) (S : Set T) := by
  let f := glue x₀ y₀ h
  let T' := {t // ¬ (x₀ ∈ τ t ∧ y₀ ∈ τ t)}
  let τ' : T' → Finset {v : V // v ≠ y₀} := fun t => (τ t.1).image f
  have hcard : Fintype.card {v : V // v ≠ y₀} + 1 = Fintype.card V := by
    have := Fintype.card_subtype_compl (fun v : V => v = y₀)
    rw [Fintype.card_subtype_eq] at this
    have h1 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x₀⟩
    change Fintype.card {v : V // ¬ v = y₀} + 1 = _
    omega
  have h3' : ∀ t, (τ' t).card = 3 := by
    intro t
    rw [← h3 t.1]
    refine card_image_of_injOn fun v hv w hw e => ?_
    by_contra hne
    rcases glue_eq h e hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact t.2 ⟨hv, hw⟩
    · exact t.2 ⟨hw, hv⟩
  have hodd : Odd (Fintype.card {v : V // v ≠ y₀}) := by
    rw [← hcard] at hV
    by_contra hn
    rw [Nat.not_odd_iff_even] at hn
    obtain ⟨a, ha⟩ := hn; obtain ⟨b, hb⟩ := hV; omega
  rcases forest_or_normal graphicParity τ' h3' hodd with ⟨S', hS', hc⟩ | ⟨⟨N⟩⟩
  swap
  · obtain ⟨M, hM⟩ := pull h h3 N
    exact absurd (hnormal M) hM
  have hτ' : ∀ t, τ' t = {f (x t.1), f (y t.1), f (z t.1)} := fun t => by
    simp only [τ', hτ, image_insert, image_singleton]
  have hM := (Parity.isMatching_iff _ _ _).1 ((isMatching_iff_isForest (𝕜 := F) hτ' S').2 hS')
  let S : Finset T := S'.map (Function.Embedding.subtype _)
  have hSc : S.card = S'.card := card_map _
  set P := Parity.pairSpan F (fun t => edF F (x t) (y t)) (fun t => edF F (x t) (z t)) (S : Set T) with hP
  have hmap : P.map (pushF F f) = Parity.pairSpan F (fun t : T' => edF F (f (x t.1)) (f (y t.1)))
      (fun t : T' => edF F (f (x t.1)) (f (z t.1))) (S' : Set T') := by
    rw [hP, Parity.map_pairSpan]
    simp only [push_ed]
    apply le_antisymm
    · refine Parity.pairSpan_le fun t ht => ?_
      obtain ⟨t', ht', rfl⟩ := mem_map.1 (mem_coe.1 ht)
      exact ⟨Parity.left_mem (fun t : T' => edF F (f (x t.1)) (f (y t.1))) _ (mem_coe.2 ht'),
        Parity.right_mem _ (fun t : T' => edF F (f (x t.1)) (f (z t.1))) (mem_coe.2 ht')⟩
    · refine Parity.pairSpan_le fun t ht => ?_
      have ht' : t.1 ∈ (S : Set T) := mem_coe.2 (mem_map.2 ⟨t, mem_coe.1 ht, rfl⟩)
      exact ⟨Parity.left_mem (fun t : T => edF F (f (x t)) (f (y t))) _ ht',
        Parity.right_mem _ (fun t : T => edF F (f (x t)) (f (z t))) ht'⟩
  have d1 := Parity.finrank_pairSpan_le (F := F) (fun t => edF F (x t) (y t)) (fun t => edF F (x t) (z t)) S
  have d2 := LinearMap.finrank_range_add_finrank_ker ((pushF F f).domRestrict P)
  rw [LinearMap.range_domRestrict, hmap, hM] at d2
  rw [← hP] at d1
  have d3 : finrank F (LinearMap.ker ((pushF F f).domRestrict P)) = 0 := by omega
  refine ⟨S, (Parity.isMatching_iff _ _ _).2 (by rw [← hP]; omega), by omega, fun hm => ?_⟩
  have h1 := Submodule.finrank_eq_zero.1 d3
  have h2 : (⟨edF F x₀ y₀, hm⟩ : P) ∈ LinearMap.ker ((pushF F f).domRestrict P) := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
    change pushF F f (edF F x₀ y₀) = 0
    rw [push_ed]
    have : f x₀ = f y₀ := by simp only [f]; rw [glue_y, glue_of h h]
    rw [this, ed_self]
  rw [h1, Submodule.mem_bot] at h2
  exact ed_ne h (congrArg Subtype.val h2)

/-- **Lemma 6.** The value of the min-max formula is at least `|V| / 2 - 1`, and it is attained only for
the zero space and one colour. -/
theorem unique (hτ : ∀ t, τ t = {x t, y t, z t}) (h3 : ∀ t, (τ t).card = 3)
    (hV : Even (Fintype.card V)) (h0 : 0 < Fintype.card V)
    (hnormal : ∀ N : Normal τ 2, Function.Injective N.π)
    (hcolour : ∀ p : T → T,
      ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V →
      ∃ c, classes (joinS τ {t | p t = c}) = 1)
    (K : Submodule F (V → F)) (p : T → T) : Fintype.card V ≤ 2 * val x y z K p + 2 ∧
      (2 * val x y z K p + 2 ≤ Fintype.card V → K = ⊥ ∧ ∃ c, ∀ t, p t = c) := by
  obtain ⟨m, hm⟩ := hV
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have low : ∀ (K : Submodule F (V → F)) p, m - 1 ≤ val x y z K p := by
    intro K p
    obtain ⟨x₀, y₀, h⟩ := exists_pair_ne V
    obtain ⟨S, h1, h2, -⟩ := exists_apart hτ h3 ⟨m, hm⟩ hnormal F h
    have := Parity.card_le_value ((Parity.isMatching_iff _ _ _).1 h1) K p
    rw [value_eq] at this
    omega
  refine ⟨by have := low K p; omega, fun hle => ?_⟩
  have hopt : val x y z K p = m - 1 := by have := low K p; omega
  have D := fun p c => dcol (F := F) hτ p c
  -- the colour count in terms of dimensions
  have hcol : ∀ p : T → T, ∑ c, finrank F (ZF F (col x y z p c)) / 2 ≤ m - 1 →
      ∃ c, finrank F (ZF F (col x y z p c)) + 1 = Fintype.card V := by
    intro p hp
    obtain ⟨c, hc⟩ := hcolour p (by
      rw [← mul_sum, sum_congr rfl fun c _ => by
        rw [show Fintype.card V - classes (joinS τ {t | p t = c}) = finrank F (ZF F (col x y z p c)) by
          have := D p c; omega]]
      omega)
    exact ⟨c, by have := D p c; omega⟩
  -- an extremal pair has the zero space
  have hzero : ∀ K' : Submodule F (V → F), ∀ p', val x y z K' p' = m - 1 → K' = ⊥ := by
    obtain ⟨K, p, hE⟩ := exists_ext low hopt
    suffices hK0 : finrank F K = 0 by
      intro K' p' h'
      exact Submodule.finrank_eq_zero.1 (by have := hE.dim K' p' h'; omega)
    have hK : ∀ v w, v ≠ w → edF F v w ∉ K := by
      intro v w hvw hmem
      obtain ⟨S, h1, h2, h4⟩ := exists_apart hτ h3 ⟨m, hm⟩ hnormal F hvw
      refine h4 (Parity.le_span_of_card_eq (p := p) h1 ?_ hmem)
      rw [value_eq, hE.eq]; omega
    let S := univ.filter fun c => K ⊓ ZF F (col x y z p c) ≠ ⊥
    have hS : ∀ c, c ∈ S ↔ K ⊓ ZF F (col x y z p c) ≠ ⊥ := fun c => by simp [S]
    have hc := core (col x y z p) hK S (fun c hc => (hS c).1 hc) fun c hc => hE.wide hK c ((hS c).1 hc)
    have h1 : ∀ c ∉ S, rk K (ZF F (col x y z p c)) = finrank F (ZF F (col x y z p c)) := fun c hc => by
      have := rk_add K (ZF F (col x y z p c))
      rwa [not_not.1 fun h => hc ((hS c).2 h), finrank_bot, add_zero] at this
    have h2 : ∀ c ∈ S, 2 * (rk K (ZF F (col x y z p c)) / 2) + 1 + finrank F ↥(K ⊓ ZF F (col x y z p c)) =
        finrank F (ZF F (col x y z p c)) := fun c hc => by
      have e := rk_add K (ZF F (col x y z p c))
      have := hE.odd c fun h0 => (hS c).1 hc (by
        have := rk_eq K (ZF F (col x y z p c))
        rw [h0] at this
        have hle : ZF F (col x y z p c) ≤ K := le_sup_right.trans (Submodule.eq_of_le_of_finrank_le
          (le_sup_left : K ≤ K ⊔ ZF F (col x y z p c)) (by omega)).ge
        rw [Z_eq_bot hK hle, inf_bot_eq])
      omega
    have h3' := sum_congr rfl h2
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one] at h3'
    have h4 := Submodule.finrank_mono (Finset.sup_le (s := S)
      (f := fun c => K ⊓ ZF F (col x y z p c)) (a := K) fun c _ => inf_le_left)
    have h5 := hE.eq
    unfold val at h5
    have h6 : ∑ c ∈ Sᶜ, rk K (ZF F (col x y z p c)) / 2 = ∑ c ∈ Sᶜ, finrank F (ZF F (col x y z p c)) / 2 :=
      sum_congr rfl fun c hc => by rw [h1 c (mem_compl.1 hc)]
    rw [← sum_add_sum_compl S, h6] at h5
    by_cases hSe : S = ∅
    · rw [hSe, sum_empty, compl_empty, zero_add] at h5
      obtain ⟨c, hc⟩ := hcol p (by omega)
      have := single_le_sum (f := fun c => finrank F (ZF F (col x y z p c)) / 2) (fun _ _ => Nat.zero_le _) (mem_univ c)
      omega
    exfalso
    have key : finrank F (ZF F (S.sup (col x y z p))) +
        2 * ∑ c ∈ Sᶜ, finrank F (ZF F (col x y z p c)) / 2 ≤ 2 * (m - 1) := by omega
    obtain ⟨c₀, hc₀⟩ := nonempty_iff_ne_empty.2 hSe
    have hZ0 : 0 < finrank F (ZF F (S.sup (col x y z p))) := by
      refine Nat.pos_of_ne_zero fun h => (hS c₀).1 hc₀ ?_
      have h7 : ZF F (col x y z p c₀) ≤ ZF F (S.sup (col x y z p)) := Z_mono (Finset.le_sup hc₀)
      rw [Submodule.finrank_eq_zero.1 h] at h7
      rw [le_bot_iff.1 h7, inf_bot_eq]
    let q : T → T := fun t => if p t ∈ S then c₀ else p t
    have q1 : ∀ c ∉ S, col x y z q c = col x y z p c := fun c hc => by
      unfold col; congr 1; ext t
      simp only [mem_filter, mem_univ, true_and, q]
      by_cases ht : p t ∈ S
      · simp only [ht, ite_true]
        exact ⟨fun e => absurd (e ▸ hc₀) hc, fun e => absurd (e ▸ ht) hc⟩
      · simp only [ht, ite_false]
    have q2 : ∀ c ∈ S, c ≠ c₀ → ZF F (col x y z q c) = ⊥ := fun c hc hne => by
      rw [eq_bot_iff, Zcol_le]
      intro t ht
      simp only [q] at ht
      by_cases ht' : p t ∈ S
      · simp only [ht', ite_true] at ht; exact absurd ht.symm hne
      · simp only [ht', ite_false] at ht; exact absurd (ht ▸ hc) ht'
    have q3 : ZF F (col x y z q c₀) ≤ ZF F (S.sup (col x y z p)) := by
      rw [Zcol_le]
      intro t ht
      have ht' : p t ∈ S := by
        by_contra ht'
        simp only [q, ht', ite_false] at ht
        exact ht' (ht ▸ hc₀)
      have h7 : ZF F (col x y z p (p t)) ≤ ZF F (S.sup (col x y z p)) := Z_mono (Finset.le_sup ht')
      exact Zcol_le.1 h7 t rfl
    have q4 := Submodule.finrank_mono q3
    obtain ⟨c, hc⟩ := hcol q (by
      rw [← sum_add_sum_compl S, sum_congr (s₁ := Sᶜ) rfl fun c hc => by rw [q1 c (mem_compl.1 hc)],
        sum_eq_single c₀ (fun c hc hne => by rw [q2 c hc hne, finrank_bot, Nat.zero_div])
          fun hn => absurd hc₀ hn]
      omega)
    by_cases hcS : c ∈ S
    · by_cases e : c = c₀
      · rw [e] at hc; omega
      · rw [q2 c hcS e, finrank_bot] at hc; omega
    · rw [q1 c hcS] at hc
      have := single_le_sum (f := fun c => finrank F (ZF F (col x y z p c)) / 2) (fun _ _ => Nat.zero_le _)
        (mem_compl.2 hcS)
      omega
  have hK := hzero K p hopt
  refine ⟨hK, ?_⟩
  subst hK
  unfold val at hopt
  simp only [rk_bot, finrank_bot, zero_add] at hopt
  obtain ⟨c, hc⟩ := hcol p hopt.le
  refine ⟨c, fun t => ?_⟩
  by_contra hne
  have h1 := sum_le_sum_of_subset (f := fun c => finrank F (ZF F (col x y z p c)) / 2) (subset_univ {c, p t})
  rw [sum_pair (Ne.symm hne)] at h1
  have h2 : 2 ≤ finrank F (ZF F (col x y z p (p t))) := by
    have ne : x t ≠ y t ∧ x t ≠ z t ∧ y t ≠ z t := by
      have := h3 t
      rw [hτ] at this
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · rw [e, insert_eq_of_mem (mem_insert_self _ _)] at this
        have := card_le_two (a := y t) (b := z t); omega
      · rw [e, insert_eq_of_mem (by simp)] at this
        have := card_le_two (a := y t) (b := z t); omega
      · rw [e, pair_eq_singleton] at this
        have := card_le_two (a := x t) (b := z t); omega
    have li : LinearIndependent F ![edF F (x t) (y t), edF F (x t) (z t)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have e1 := congrFun hab (y t)
      have e2 := congrFun hab (z t)
      simp [edF, ne.1.symm, ne.2.1.symm, ne.2.2, ne.2.2.symm] at e1 e2
      exact ⟨e1, e2⟩
    have h5 := finrank_span_eq_card li
    rw [Fintype.card_fin] at h5
    refine h5.ge.trans ?_
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    have h6 := Zcol_le.1 (le_refl (ZF F (col x y z p (p t)))) t rfl
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h6.1
    · exact h6.2
  omega

end Straight.Signed
