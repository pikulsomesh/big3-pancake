import HexMap.Classes

/-! The parity formula when some hexagons are prescribed: a set `J` that contains four given
hexagons, or a subspace `W` that contains their edges and for which the count of `HexMap/Classes`
is almost tight. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

open Classical in
/-- The darts of a set of hexagons. -/
noncomputable def hexUnion (H : Zig G) (S : Finset (Zig.Hex H)) : Finset G :=
  Finset.univ.filter fun g => H.hx g ∈ S

lemma mem_hexUnion {H : Zig G} {S : Finset (Zig.Hex H)} {g : G} : g ∈ hexUnion H S ↔ H.hx g ∈ S := by
  simp [hexUnion]

namespace Zig
variable (H : Zig G)
include H

/-- A set of hexagons of the right size whose edges determine a flow. -/
lemma tree_of_det (S : Finset (Hex H)) (hsub : hexUnion H S ⊆ H.V)
    (hdet : ∀ φ ∈ flow H H.V H.V, (∀ g ∈ hexUnion H S, φ g = 0) → φ = 0)
    (hc : 2 * S.card = finrank ℚ (flow H H.V H.V)) : Tree H (hexUnion H S) := by
  classical
  have mJ : ∀ g, g ∈ hexUnion H S ↔ (H.hx g) ∈ S := fun g => mem_hexUnion
  refine ⟨fun g hg => by rw [mJ] at hg ⊢; rwa [H.hex_t], hsub, hdet, ?_⟩
  intro y hy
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

/-- A matching of full size gives the set `J`, here with `J` written out. -/
lemma tree_of_matching_eq (S : Finset (Hex H)) (hS : IsMatching ℚ H.e1 H.e2 S)
    (hc : 2 * S.card = finrank ℚ (flow H H.V H.V)) : Tree H (hexUnion H S) := by
  classical
  let J : Finset G := hexUnion H S
  have mJ : ∀ g, g ∈ J ↔ (H.hx g) ∈ S := fun g => by simp [J, hexUnion]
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
  refine H.tree_of_det S ?_ hdet hc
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

open Classical in
/-- Four prescribed hexagons belong to a set `J`, or there is a subspace that contains their edges
and a colouring of small value. -/
lemma forced (hc4 : 4 ∣ Fintype.card G) (S₀ : Finset (Hex H)) (h4 : S₀.card = 4) :
    (∃ S, S₀ ⊆ S ∧ Tree H (hexUnion H S) ∧ 2 * S.card = finrank ℚ (flow H H.V H.V)) ∨
    ∃ (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) (p : Hex H → Hex H),
      pairSpan ℚ H.e1 H.e2 S₀ ≤ W ∧
      2 * value H.e1 H.e2 W p ≤ finrank ℚ (flow H H.V H.V) + 6 := by
  classical
  set L := pairSpan ℚ H.e1 H.e2 (S₀ : Set (Hex H)) with hL
  let R := L.mkQ
  have hRs : Function.Surjective R := Submodule.mkQ_surjective L
  have hRk : LinearMap.ker R = L := Submodule.ker_mkQ L
  obtain ⟨-, S, W', p, hS, hv⟩ := matroid_parity (F := ℚ) (fun q => R (H.e1 q)) (fun q => R (H.e2 q))
  have hβ := H.finrank_flow
  -- dimensions of preimages
  have hcom : ∀ X : Submodule ℚ (Dual ℚ (flow H H.V H.V) ⧸ L),
      finrank ℚ (X.comap R) = finrank ℚ L + finrank ℚ X := by
    intro X
    have h1 := LinearMap.finrank_range_add_finrank_ker (R.domRestrict (X.comap R))
    rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hRs,
      LinearMap.ker_domRestrict] at h1
    have h2 : finrank ℚ ((LinearMap.ker R).comap (X.comap R).subtype) = finrank ℚ L := by
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hRk]
      rw [inf_eq_right.2]
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 (hRk.ge hx)]
      exact X.zero_mem
    rw [h2] at h1
    omega
  have hmap : ∀ T : Set (Hex H), pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q)) T
      = (pairSpan ℚ H.e1 H.e2 T).map R := fun T => (map_pairSpan R _ _ T).symm
  have hup : ∀ (X : Submodule ℚ (Dual ℚ (flow H H.V H.V) ⧸ L)) (T : Set (Hex H)),
      (X ⊔ pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q)) T).comap R
        = X.comap R ⊔ pairSpan ℚ H.e1 H.e2 T := by
    intro X T
    have hk : LinearMap.ker R ≤ X.comap R ⊔ pairSpan ℚ H.e1 H.e2 T :=
      le_sup_of_le_left fun f hf => by
        rw [Submodule.mem_comap, LinearMap.mem_ker.1 hf]; exact X.zero_mem
    rw [← Submodule.comap_map_eq_self hk, Submodule.map_sup,
      Submodule.map_comap_eq_of_surjective hRs, hmap]
  have hval : value H.e1 H.e2 (W'.comap R) p = finrank ℚ L + S.card := by
    rw [hv]
    have h1 : ∀ c, finrank ℚ ↥(W'.comap R ⊔ pairSpan ℚ H.e1 H.e2 (p ⁻¹' {c})) =
        finrank ℚ L + finrank ℚ ↥(W' ⊔ pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q))
          (p ⁻¹' {c})) := fun c => by rw [← hup, hcom]
    simp only [value, h1, hcom, Nat.add_sub_add_left]
    omega
  have hL8 : finrank ℚ L ≤ 8 := by
    have h1 : L = Submodule.span ℚ ((S₀.image H.e1 ∪ S₀.image H.e2 : Finset _) : Set _) := by
      apply le_antisymm
      · refine pairSpan_le fun q hq => ⟨Submodule.subset_span ?_, Submodule.subset_span ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
      · rw [Submodule.span_le]
        intro x hx
        rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
          exact left_mem _ _ hq
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
          exact right_mem _ _ hq
    rw [h1]
    refine (finrank_span_finset_le_card _).trans ((Finset.card_union_le _ _).trans ?_)
    have a1 := Finset.card_image_le (s := S₀) (f := H.e1)
    have a2 := Finset.card_image_le (s := S₀) (f := H.e2)
    omega
  have hdim : finrank ℚ L + 2 * S.card ≤ finrank ℚ (flow H H.V H.V) := by
    have h1 := (isMatching_iff _ _ _).1 hS
    have h2 := hcom (pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q)) (S : Set (Hex H)))
    rw [h1] at h2
    have h3 := Submodule.finrank_le ((pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q))
      (S : Set (Hex H))).comap R)
    rw [Subspace.dual_finrank_eq] at h3
    omega
  by_cases hfull : finrank ℚ L = 8 ∧ 8 + 2 * S.card = finrank ℚ (flow H H.V H.V)
  · left
    have hc2 : 2 * (S₀ ∪ S).card = finrank ℚ (flow H H.V H.V) := by
      have hdis : (S₀ ∪ S).card = 4 + S.card := by
        rw [Finset.card_union_of_disjoint, h4]
        rw [Finset.disjoint_left]
        intro q h0 h1
        have h2 := hS.ne_zero (Sum.inl ⟨q, h1⟩ : S ⊕ S)
        apply h2
        change R (H.e1 q) = 0
        rw [← LinearMap.mem_ker, hRk]
        exact left_mem _ _ (Finset.mem_coe.2 h0)
      omega
    refine ⟨S₀ ∪ S, Finset.subset_union_left, H.tree_of_matching_eq _ ?_ hc2, hc2⟩
    · have hdis : Disjoint S₀ S := by
        rw [Finset.disjoint_left]
        intro q h0 h1
        have h2 := hS.ne_zero (Sum.inl ⟨q, h1⟩ : S ⊕ S)
        apply h2
        change R (H.e1 q) = 0
        rw [← LinearMap.mem_ker, hRk]
        exact left_mem _ _ (Finset.mem_coe.2 h0)
      rw [isMatching_iff, Finset.card_union_of_disjoint hdis]
      have h1 := (isMatching_iff _ _ _).1 hS
      have h2 := hcom (pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q)) (S : Set (Hex H)))
      rw [h1, hfull.1] at h2
      have h3 : pairSpan ℚ H.e1 H.e2 ((S₀ ∪ S : Finset (Hex H)) : Set (Hex H)) =
          (pairSpan ℚ (fun q => R (H.e1 q)) (fun q => R (H.e2 q)) (S : Set (Hex H))).comap R := by
        have h4 := hup ⊥ (S : Set (Hex H))
        rw [bot_sup_eq] at h4
        rw [h4, show (⊥ : Submodule ℚ (Dual ℚ (flow H H.V H.V) ⧸ L)).comap R = L from hRk]
        apply le_antisymm
        · refine pairSpan_le fun q hq => ?_
          rcases Finset.mem_union.1 (Finset.mem_coe.1 hq) with h | h
          · exact ⟨Submodule.mem_sup_left (left_mem _ _ h), Submodule.mem_sup_left (right_mem _ _ h)⟩
          · exact ⟨Submodule.mem_sup_right (left_mem _ _ h), Submodule.mem_sup_right (right_mem _ _ h)⟩
        · refine sup_le (pairSpan_mono _ _ ?_) (pairSpan_mono _ _ ?_)
          · exact Finset.coe_subset.2 Finset.subset_union_left
          · exact Finset.coe_subset.2 Finset.subset_union_right
      rw [h3, h2]; omega
  · right
    refine ⟨W'.comap R, p, fun f hf => ?_, ?_⟩
    · rw [Submodule.mem_comap, LinearMap.mem_ker.1 (hRk.ge hf)]
      exact W'.zero_mem
    · rw [hval]; omega

open Classical in
/-- The classes of the darts off the walk. -/
noncomputable def clss (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) : Finset (Finset G) :=
  H.V.image (H.cls W)

/-- The count over all classes, for a colouring of small value. -/
lemma sum_classes (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) (p₀ : Hex H → Hex H)
    (hlt : 2 * value H.e1 H.e2 W p₀ ≤ finrank ℚ (flow H H.V H.V) + 6) :
    ∑ Q ∈ H.clss W, (Q.card + 3 * (H.sites Q).card)
      ≤ ∑ Q ∈ H.clss W, 6 * (H.rk W (H.E Q) + H.rk W (H.E Q) % 2) + 36 := by
  classical
  have hβ := H.finrank_flow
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
  set 𝒬 : Finset (Finset G) := H.clss W with h𝒬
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
  have hf : ∑ Q ∈ 𝒬, w Q ≤ ∑ Q ∈ 𝒬, f Q + 36 := by
    simp only [f, w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2,
      Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib] at hC
    omega
  exact hf

end Zig
end HexMap
