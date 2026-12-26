import HexMap.Exist

/-! If no set `J` exists, two components of the hexagon graph off the zigzag have odd
dimension (Lemmas 5 and 6). -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

namespace Zig
variable (H : Zig G)
include H

open Classical in
/-- The edges whose vector is not in `W`. -/
noncomputable def Live (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) : Finset G :=
  H.V.filter fun g => H.ev g ∉ W

/-- Closed under the hexagons and the live edges. -/
def Cl (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) (A : Finset G) : Prop :=
  TC H A ∧ ∀ g ∈ A, g ∈ H.Live W → (H.α g) ∈ H.V → (H.α g) ∈ A

open Classical in
/-- The class of `g`. -/
noncomputable def cls (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) (g : G) : Finset G :=
  Finset.univ.filter fun h => ∀ A, H.Cl W A → g ∈ A → h ∈ A

variable (W : Submodule ℚ (Dual ℚ (flow H H.V H.V)))

lemma mem_Live {g : G} : g ∈ H.Live W ↔ g ∈ H.V ∧ H.ev g ∉ W := by simp [Live]

lemma Live_a {g : G} (hg : g ∈ H.Live W) (hga : (H.α g) ∈ H.V) : (H.α g) ∈ H.Live W := by
  rw [mem_Live] at hg ⊢
  refine ⟨hga, fun h => hg.2 ?_⟩
  rw [H.ev_a hg.1 hga] at h
  simpa using W.neg_mem h

lemma mem_cls {g h : G} : h ∈ H.cls W g ↔ ∀ A, H.Cl W A → g ∈ A → h ∈ A := by simp [cls]

lemma self_cls (g : G) : g ∈ H.cls W g := (H.mem_cls W).2 fun _ _ h => h

lemma Cl_cls (g : G) : H.Cl W (H.cls W g) :=
  ⟨fun _ hh => (H.mem_cls W).2 fun A hA hg => hA.1 _ ((H.mem_cls W).1 hh A hA hg),
    fun _ hh hl hv => (H.mem_cls W).2 fun A hA hg => hA.2 _ ((H.mem_cls W).1 hh A hA hg) hl hv⟩

lemma Cl_V : H.Cl W H.V := ⟨H.TC_V, fun _ _ _ h => h⟩

lemma Cl_compl {A : Finset G} (hA : H.Cl W A) : H.Cl W Aᶜ := by
  refine ⟨fun g hg => ?_, fun g hg hl hv => ?_⟩
  · rw [Finset.mem_compl] at hg ⊢; rwa [H.TC_iff hA.1]
  · rw [Finset.mem_compl] at hg ⊢
    intro h
    have := hA.2 _ h (H.Live_a W hl hv) (by rw [H.aa]; exact ((H.mem_Live W).1 hl).1)
    rw [H.aa] at this
    exact hg this

lemma cls_eq {g h : G} (hh : h ∈ H.cls W g) : H.cls W h = H.cls W g := by
  have hs : g ∈ H.cls W h := by
    by_contra hn
    have := (H.mem_cls W).1 hh _ (H.Cl_compl W (H.Cl_cls W h)) (Finset.mem_compl.2 hn)
    exact Finset.mem_compl.1 this (H.self_cls W h)
  ext k
  constructor
  · exact fun hk => (H.mem_cls W).1 hk _ (H.Cl_cls W g) hh
  · exact fun hk => (H.mem_cls W).1 hk _ (H.Cl_cls W h) hs

/-- The span of the vectors of `Q`. -/
noncomputable def E (Q : Finset G) : Submodule ℚ (Dual ℚ (flow H H.V H.V)) :=
  Submodule.span ℚ (H.ev '' (Q : Set G))

/-- Rank modulo `W`. -/
noncomputable def rk (X : Submodule ℚ (Dual ℚ (flow H H.V H.V))) : ℕ :=
  finrank ℚ ↥(W ⊔ X) - finrank ℚ W

lemma rk_mono {X Y : Submodule ℚ (Dual ℚ (flow H H.V H.V))} (h : X ≤ Y) :
    H.rk W X ≤ H.rk W Y :=
  Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_left h _)) _

/-- The live edges of `Q`. -/
noncomputable def LQ (Q : Finset G) : Finset G := Q ∩ H.Live W

lemma edges_LQ {Q : Finset G} (hQ : Q ⊆ H.V) : Edges H (H.LQ W Q) Q := by
  refine ⟨Finset.inter_subset_left, fun g hg hq => ?_⟩
  rw [LQ, Finset.mem_inter] at hg ⊢
  exact ⟨hq, H.Live_a W hg.2 (hQ hq)⟩

lemma rk_le {Q : Finset G} (hQ : Q ⊆ H.V) (ht : TC H Q) :
    H.rk W (H.E Q) ≤ finrank ℚ (flow H (H.LQ W Q) Q) := by
  let r : (G → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun φ g => if g ∈ Q then φ g else 0
      map_add' := fun φ ψ => by funext g; by_cases h : g ∈ Q <;> simp [h]
      map_smul' := fun c φ => by funext g; by_cases h : g ∈ Q <;> simp [h] }
  have rin : ∀ φ g, g ∈ Q → r φ g = φ g := fun φ g h => ite_eq_left h
  have rout : ∀ φ g, g ∉ Q → r φ g = 0 := fun φ g h => ite_eq_right h
  let Φ : W.dualCoannihilator →ₗ[ℚ] (G → ℚ) :=
    (r.comp (Submodule.subtype _)).comp (Submodule.subtype _)
  have hΦ : ∀ φ, Φ φ = r φ.1.1 := fun _ => rfl
  have h1 : LinearMap.range Φ ≤ flow H (H.LQ W Q) Q := by
    rintro _ ⟨φ, rfl⟩
    rw [hΦ]
    have hφ := φ.1.2
    have hW := (Submodule.mem_dualCoannihilator _).1 φ.2
    refine ⟨⟨fun g hg => ?_, fun g hg hga => ?_⟩, ?_⟩
    · by_cases hq : g ∈ Q
      · rw [rin _ _ hq]
        have : H.ev g ∈ W := by
          by_contra hn
          exact hg (Finset.mem_inter.2 ⟨hq, (H.mem_Live W).2 ⟨hQ hq, hn⟩⟩)
        exact hW _ this
      · exact rout _ _ hq
    · have hq := (Finset.mem_inter.1 hg).1
      rw [rin _ _ hq, rin _ _ hga]
      exact hφ.1.2 g (hQ hq) (hQ hga)
    · change cst H (r φ.1.1) = 0
      funext g
      rw [cst_apply]
      by_cases hq : g ∈ Q
      · have h1 := ht _ hq
        rw [rin _ _ hq, rin _ _ h1, rin _ _ (ht _ h1)]
        exact congrFun hφ.2 g
      · have h1 : (H.τ g) ∉ Q := fun h => hq ((H.TC_iff ht).1 h)
        have h2 : (H.τ (H.τ g)) ∉ Q := fun h => h1 ((H.TC_iff ht).1 h)
        rw [rout _ _ hq, rout _ _ h1, rout _ _ h2]; simp
  have h2 : (LinearMap.ker Φ).map (Submodule.subtype _) ≤ (W ⊔ H.E Q).dualCoannihilator := by
    rintro _ ⟨φ, hφ, rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    intro w hw
    have hle : W ⊔ H.E Q ≤ LinearMap.ker (LinearMap.applyₗ (φ : flow H H.V H.V) :
          Dual ℚ (flow H H.V H.V) →ₗ[ℚ] ℚ) := by
      refine sup_le (fun w hw => (Submodule.mem_dualCoannihilator _).1 φ.2 w hw) ?_
      rw [E, Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have := congrFun hφ g
      rw [hΦ, rin _ _ hg] at this
      exact this
    exact hle hw
  have h3 := LinearMap.finrank_range_add_finrank_ker Φ
  have h4 := Submodule.finrank_mono h1
  have h5 := Submodule.finrank_mono h2
  rw [Submodule.finrank_map_subtype_eq] at h5
  have h6 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  have h7 := Subspace.finrank_add_finrank_dualCoannihilator_eq (W ⊔ H.E Q)
  rw [rk]
  omega

/-- `con` has dimension at most one, and zero if a live edge leaves the class. -/
lemma con_le (q : G) :
    finrank ℚ (con H (H.LQ W (H.cls W q)) (H.cls W q)) ≤ 1 ∧
    ((out H (H.LQ W (H.cls W q)) (H.cls W q)).Nonempty →
      finrank ℚ (con H (H.LQ W (H.cls W q)) (H.cls W q)) = 0) := by
  classical
  set Q := H.cls W q with hQ
  have key : ∀ μ ∈ con H (H.LQ W Q) Q, ∀ s ∈ Q, μ s = 0 → μ = 0 := by
    rintro μ ⟨⟨h1, h2⟩, h3⟩ s hs h0
    have hc : H.Cl W (Finset.univ.filter fun g => g ∈ Q → μ g = 0) := by
      refine ⟨fun g hg => ?_, fun g hg hl hv => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        intro h
        rw [h2 g]; exact hg ((H.TC_iff (H.Cl_cls W q).1).1 h)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        intro h
        have hgV := ((H.mem_Live W).1 hl).1
        have hgQ : g ∈ Q := by
          have := (H.Cl_cls W q).2 _ h (H.Live_a W hl hv) (by rwa [H.aa])
          rwa [H.aa] at this
        rw [(h3 g (Finset.mem_inter.2 ⟨hgQ, hl⟩)).1 h]
        exact hg hgQ
    funext g
    by_cases hg : g ∈ Q
    · rw [hQ, ← H.cls_eq W hs] at hg
      have := (H.mem_cls W).1 hg _ hc (by simp [h0])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      refine this ?_
      rwa [H.cls_eq W hs] at hg
    · exact h1 g hg
  constructor
  · let f : con H (H.LQ W Q) Q →ₗ[ℚ] ℚ := (LinearMap.proj q).comp (Submodule.subtype _)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro μ h
      exact Subtype.ext (key μ.1 μ.2 q (H.self_cls W q) h)
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  · rintro ⟨s, hs⟩
    rw [out, Finset.mem_filter] at hs
    have : con H (H.LQ W Q) Q = ⊥ := by
      rw [eq_bot_iff]
      intro μ h
      exact key μ h s (Finset.mem_inter.1 hs.1).1 ((h.2 s hs.1).2 hs.2)
    rw [this, finrank_bot]

/-- The sites of `Q`. -/
noncomputable def sites (Q : Finset G) : Finset G := Q.filter fun g => (H.α g) ∉ H.V

/-- What the argument needs to know about edge cuts: no edge of the rest separates it, and the sizes
are right. -/
structure Cuts (H : Zig G) : Prop where
  no_bridge : ∀ {A : Finset G}, TC H A → A ⊆ H.V → (cut H H.V A).card ≠ 1
  card4 : 4 ∣ Fintype.card G
  two_le : 2 ≤ H.D.card

/-- The count for one class. -/
lemma class_count (hK : Cuts H) {q : G} (hq : q ∈ H.V) {Q : Finset G} (hQ : H.cls W q = Q) {r : ℕ}
    (hrk : H.rk W (H.E Q) = r) :
    6 * (r + r % 2) ≤ Q.card + 3 * (H.sites Q).card + 6 ∧
    (Q.card + 3 * (H.sites Q).card < 6 * (r + r % 2) →
      Comp H Q ∧ (H.sites Q).Nonempty ∧ (Q.card + 3 * (H.sites Q).card) % 12 = 6) := by
  classical
  have hQV : Q ⊆ H.V := fun g hg => (H.mem_cls W).1 (hQ ▸ hg) _ (H.Cl_V W) hq
  have hcl : H.Cl W Q := hQ ▸ H.Cl_cls W q
  have hqQ : q ∈ Q := hQ ▸ H.self_cls W q
  have hed := H.edges_LQ W hQV
  have hr : r ≤ finrank ℚ (flow H (H.LQ W Q) Q) := hrk ▸ H.rk_le W hQV hcl.1
  have hup := H.flow_upper hed hcl.1
  have hlo := H.flow_lower hed hcl.1
  obtain ⟨hc1, hc2⟩ := H.con_le W q
  rw [hQ] at hc1 hc2
  have hne : Q.Nonempty := ⟨q, hqQ⟩
  have h3 := H.card_three hcl.1
  have hQu : Q ≠ Finset.univ := fun h => H.base_notMem_V (hQV (h ▸ Finset.mem_univ _))
  have hcut3 := H.cut3 hcl.1 hne hQu
  have hcardV := H.card_V
  have hD2 := hK.two_le
  have hQcard := Finset.card_le_card hQV
  -- dead edges
  let De := Q.filter fun g => g ∉ H.Live W
  have hDe : (H.LQ W Q).card + De.card = Q.card := by
    have : H.LQ W Q = Q.filter fun g => g ∈ H.Live W := by ext g; simp [LQ]
    rw [this]; exact Finset.card_filter_add_card_filter_not _
  -- sites, live and dead
  let Ds := De.filter fun g => (H.α g) ∉ H.V
  have hout : out H (H.LQ W Q) Q = (H.LQ W Q).filter fun g => (H.α g) ∉ H.V := by
    ext g
    simp only [out, Finset.mem_filter]
    refine and_congr_right fun hg => ⟨fun h hv => h ?_, fun h hv => h (hQV hv)⟩
    have := Finset.mem_inter.1 hg
    exact hcl.2 g this.1 this.2 hv
  have hsites : (H.sites Q).card = (out H (H.LQ W Q) Q).card + Ds.card := by
    rw [hout, ← Finset.card_union_of_disjoint]
    · congr 1; ext g
      simp only [sites, LQ, Ds, De, Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
      tauto
    · rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [LQ, Ds, De, Finset.mem_filter, Finset.mem_inter] at h1 h2
      exact h2.1.2 h1.1.2
  have hDsDe : Ds.card ≤ De.card := Finset.card_le_card (Finset.filter_subset _ _)
  by_cases ho : (out H (H.LQ W Q) Q).Nonempty
  · -- a live site
    have hc := hc2 ho
    have hop := ho.card_pos
    have h2 : De.card = 0 ∨ 2 ≤ De.card + Ds.card := by
      by_contra hcon
      push Not at hcon
      obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (show De.card = 1 by omega)
      have hDs : Ds = ∅ := Finset.card_eq_zero.1 (by omega)
      have hgD : g ∈ De := by rw [hg]; simp
      have hgQ := (Finset.mem_filter.1 hgD).1
      have hgV : (H.α g) ∈ H.V := by
        by_contra h
        have : g ∈ Ds := Finset.mem_filter.2 ⟨hgD, h⟩
        rw [hDs] at this; simp at this
      have hgn : (H.α g) ∉ Q := by
        intro h
        have h1 : (H.α g) ∈ De := Finset.mem_filter.2 ⟨h, fun hl => (Finset.mem_filter.1 hgD).2 (by
          have := H.Live_a W hl (by rw [H.aa]; exact hQV hgQ)
          rwa [H.aa] at this)⟩
        rw [hg, Finset.mem_singleton] at h1
        exact H.a1 g h1
      apply hK.no_bridge hcl.1 hQV
      rw [Finset.card_eq_one]
      refine ⟨g, ?_⟩
      ext h
      rw [mem_cut, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have : h ∈ De := Finset.mem_filter.2 ⟨h1, fun hl => h3 (hcl.2 h h1 hl h2)⟩
        rwa [hg, Finset.mem_singleton] at this
      · rintro rfl; exact ⟨hgQ, hgV, hgn⟩
    refine ⟨by omega, fun hlt => ?_⟩
    have hD0 : De.card = 0 := by omega
    have hall : ∀ g ∈ Q, g ∈ H.Live W := by
      intro g hg
      by_contra h
      have : g ∈ De := Finset.mem_filter.2 ⟨hg, h⟩
      rw [Finset.card_eq_zero.1 hD0] at this; simp at this
    refine ⟨⟨hne, hQV, hcl.1, fun g hg hv => hcl.2 g hg (hall g hg) hv, ?_⟩, ?_, by omega⟩
    · rintro A hA hA' ⟨g, hg⟩
      rw [Finset.mem_inter] at hg
      intro h hh
      have : H.cls W g = Q := (H.cls_eq W (hQ ▸ hg.2)).trans hQ
      rw [← this] at hh
      exact (H.mem_cls W).1 hh A ⟨hA, fun k hk hl hv =>
        hA' k hk ((H.mem_Live W).1 hl).1 hv⟩ hg.1
    · rw [← Finset.card_pos]; omega
  · -- no live site
    rw [Finset.not_nonempty_iff_eq_empty] at ho
    have hcutD : (cut H Finset.univ Q).card ≤ De.card := by
      apply Finset.card_le_card
      intro g hg
      rw [mem_cut] at hg
      refine Finset.mem_filter.2 ⟨hg.1, fun hl => ?_⟩
      have : g ∈ out H (H.LQ W Q) Q := Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hg.1, hl⟩, hg.2.2⟩
      rw [ho] at this; simp at this
    rw [ho, Finset.card_empty] at hup hlo hsites
    have h4 : 6 ≤ Q.card → 4 ≤ De.card := fun h =>
      (H.cut4 hcl.1 h (by omega)).trans hcutD
    have h5 := hne.card_pos
    have h6 : 6 * (r + r % 2) ≤ Q.card + 3 * (H.sites Q).card := by omega
    exact ⟨by omega, fun h => absurd h6 (by omega)⟩

/-- Lemma 6: without a set `J` there is a component of odd dimension, not all of `V`. -/
theorem exists_comp (hCut : Cuts H) (hn : ¬ ∃ J, Tree H J) : ∃ Q, Comp H Q ∧ Q ≠ H.V ∧ (H.sites Q).Nonempty ∧
    (Q.card + 3 * (H.sites Q).card) % 12 = 6 := by
  classical
  obtain ⟨-, S, W, p₀, hS, hv⟩ := matroid_parity (F := ℚ) H.e1 H.e2
  have hβ := H.finrank_flow
  have hlt : 2 * value H.e1 H.e2 W p₀ + 2 ≤ finrank ℚ (flow H H.V H.V) := by
    have h1 := Submodule.finrank_le (pairSpan ℚ H.e1 H.e2 (S : Set (Hex H)))
    rw [(isMatching_iff _ _ _).1 hS, Subspace.dual_finrank_eq] at h1
    have h2 : 2 * S.card ≠ finrank ℚ (flow H H.V H.V) := fun h =>
      hn (H.tree_of_matching S hS h)
    have h3 := hCut.card4
    omega
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p : Hex H → Hex H =>
      value H.e1 H.e2 W p ≤ value H.e1 H.e2 W p₀)
    (fun p => (Finset.univ.image p).card) ⟨p₀, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hmin
  have hcol : ∀ g ∈ H.Live W, (H.α g) ∈ H.V → p (H.hx (H.α g)) = p (H.hx g) := by
    intro g hg hga
    by_contra hne
    rw [mem_Live] at hg
    have h1 := H.ev_mem (H.α g)
    rw [H.ev_a hg.1 hga] at h1
    have h2 : H.ev g ∈ pairSpan ℚ H.e1 H.e2 {(H.hx (H.α g))} := by
      simpa using Submodule.neg_mem _ h1
    obtain ⟨p', h3, h4⟩ := merge H.e1 H.e2 W p hne hg.2 h2 (H.ev_mem g)
    exact absurd (hmin p' (h3.trans hp)) (by omega)
  have hconst : ∀ g, ∀ h ∈ H.cls W g, p (H.hx h) = p (H.hx g) := by
    intro g h hh
    have := (H.mem_cls W).1 hh (Finset.univ.filter fun h => p (H.hx h) = p (H.hx g))
      ⟨fun k hk => by simpa [H.hex_t] using hk, fun k hk hl hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [hcol k hl hv, hk]⟩ (by simp)
    simpa using this
  let 𝒬 : Finset (Finset G) := H.V.image (H.cls W)
  have hcolQ : ∀ Q : Finset G, ∃ c : Hex H, ∀ q ∈ H.V, H.cls W q = Q → p (H.hx q) = c := by
    intro Q
    by_cases h : ∃ q ∈ H.V, H.cls W q = Q
    · obtain ⟨q, hq, rfl⟩ := h
      exact ⟨p (H.hx q), fun q' _ h' => hconst q q' (h' ▸ H.self_cls W q')⟩
    · exact ⟨H.hx H.base, fun q hq h' => absurd ⟨q, hq, h'⟩ h⟩
  choose col hcolQ using hcolQ
  let P : Hex H → Submodule ℚ (Dual ℚ (flow H H.V H.V)) :=
    fun c => pairSpan ℚ H.e1 H.e2 (p ⁻¹' {c})
  -- the colours span everything
  have hA : finrank ℚ (flow H H.V H.V) ≤ finrank ℚ W + ∑ c, H.rk W (P c) := by
    have h1 := rank_sub W P Finset.univ
    have h2 : W ⊔ Finset.univ.sup P = ⊤ := by
      rw [eq_top_iff, ← H.ev_span, Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      apply Submodule.mem_sup_right
      have h3 : P (p (H.hx g)) ≤ Finset.univ.sup P := Finset.le_sup (Finset.mem_univ _)
      exact h3 (pairSpan_mono _ _ (by rintro _ rfl; rfl) (H.ev_mem g))
    rw [h2, finrank_top, Subspace.dual_finrank_eq] at h1
    exact h1
  have hB : ∀ c, H.rk W (P c) ≤ ∑ Q ∈ 𝒬.filter (fun Q => col Q = c), H.rk W (H.E Q) := by
    intro c
    have h1 := rank_sub W H.E (𝒬.filter fun Q => col Q = c)
    have h2 : P c ≤ (𝒬.filter fun Q => col Q = c).sup H.E := by
      have h3 : ∀ g : G, p (H.hx g) = c → H.ev g ∈ (𝒬.filter fun Q => col Q = c).sup H.E := by
        intro g hg
        by_cases hv : g ∈ H.V
        · have h4 : H.E (H.cls W g) ≤ (𝒬.filter fun Q => col Q = c).sup H.E :=
            Finset.le_sup (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, by
              rw [← hcolQ _ g hv rfl, hg]⟩)
          exact h4 (Submodule.subset_span ⟨g, H.self_cls W g, rfl⟩)
        · rw [H.ev_off hv]; exact Submodule.zero_mem _
      refine pairSpan_le fun q hq => ⟨h3 _ ?_, h3 _ ?_⟩
      · rw [H.hx_out]; exact hq
      · rw [H.hex_t, H.hx_out]; exact hq
    have h3 := H.rk_mono W h2
    have h4 : H.rk W ((𝒬.filter fun Q => col Q = c).sup H.E) ≤
        ∑ Q ∈ 𝒬.filter (fun Q => col Q = c), H.rk W (H.E Q) := by
      rw [rk, Nat.sub_le_iff_le_add']; exact h1
    exact h3.trans h4
  have hC : ∑ c, (H.rk W (P c) + H.rk W (P c) % 2)
      ≤ ∑ Q ∈ 𝒬, (H.rk W (H.E Q) + H.rk W (H.E Q) % 2) := by
    rw [← Finset.sum_fiberwise 𝒬 col]
    refine Finset.sum_le_sum fun c _ => ?_
    have h1 := hB c
    have h2 := even_up_sum (𝒬.filter fun Q => col Q = c) (fun Q => H.rk W (H.E Q))
    omega
  have hval : 2 * value H.e1 H.e2 W p + ∑ c, H.rk W (P c) % 2
      = 2 * finrank ℚ W + ∑ c, H.rk W (P c) := by
    change 2 * (finrank ℚ W + ∑ c, H.rk W (P c) / 2) + _ = _
    rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by omega
  rw [Finset.sum_add_distrib] at hC
  -- the classes partition `V`
  have hpart : ∀ F : Finset G, F ⊆ H.V → ∑ Q ∈ 𝒬, (Q ∩ F).card = F.card := by
    intro F hF
    rw [Finset.card_eq_sum_card_fiberwise (f := H.cls W) (t := 𝒬)
      (fun g hg => Finset.mem_image_of_mem _ (hF hg))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    congr 1; ext g
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, H.cls_eq W h.1⟩, fun h => ⟨h.2 ▸ H.self_cls W g, h.1⟩⟩
  have hQV : ∀ Q ∈ 𝒬, Q ⊆ H.V := by
    intro Q hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    exact fun g hg => (H.mem_cls W).1 hg _ (H.Cl_V W) hq
  have hs1 : ∑ Q ∈ 𝒬, Q.card = H.V.card := by
    rw [← hpart H.V subset_rfl]
    exact Finset.sum_congr rfl fun Q hQ => by rw [Finset.inter_eq_left.2 (hQV Q hQ)]
  have hs2 : ∑ Q ∈ 𝒬, (H.sites Q).card = H.D.card := by
    rw [← H.sites_card, ← hpart (out H H.V H.V) (Finset.filter_subset _ _)]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    congr 1; ext g
    simp only [sites, out, Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, hQV Q hQ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hcV := H.card_V
  let f : Finset G → ℕ := fun Q => 6 * (H.rk W (H.E Q) + H.rk W (H.E Q) % 2)
  let w : Finset G → ℕ := fun Q => Q.card + 3 * (H.sites Q).card
  have hf : ∑ Q ∈ 𝒬, w Q + 12 ≤ ∑ Q ∈ 𝒬, f Q := by
    simp only [f, w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2,
      Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib] at hC
    omega
  have hcount : ∀ Q ∈ 𝒬, f Q ≤ w Q + 6 ∧ (w Q < f Q → Comp H Q ∧ (H.sites Q).Nonempty ∧
      (Q.card + 3 * (H.sites Q).card) % 12 = 6) := by
    intro Q hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    exact H.class_count W hCut hq rfl rfl
  by_contra hno
  have hbad : ∀ Q ∈ 𝒬, Q ≠ H.V → f Q ≤ w Q := by
    intro Q hQ hne
    by_contra h
    obtain ⟨h1, h2, h3⟩ := (hcount Q hQ).2 (not_le.1 h)
    exact hno ⟨Q, h1, hne, h2, h3⟩
  have : ∑ Q ∈ 𝒬, f Q ≤ ∑ Q ∈ 𝒬, (w Q + if Q = H.V then 6 else 0) := by
    refine Finset.sum_le_sum fun Q hQ => ?_
    by_cases h : Q = H.V
    · simpa [h] using (hcount Q hQ).1
    · simpa [h] using hbad Q hQ h
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
  split_ifs at this <;> omega

end Zig
end HexMap
