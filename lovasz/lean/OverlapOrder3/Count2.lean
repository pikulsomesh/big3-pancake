import OverlapOrder3.Count

/-! End of the count: seven single hexagons are too expensive. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace HexMap

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

namespace Zig
variable (H : Zig G)
include H

theorem no_tight {h : G} {F : Finset G} (K : Good H h F)
    (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) (hev : ∀ g ∈ F, H.ev g ∈ W)
    (hsum : ∑ Q ∈ H.clss W, (Q.card + 3 * (H.sites Q).card) ≤ ∑ Q ∈ H.clss W, H.val W Q + 36) :
    False := by
  classical
  have hcF := K.card
  have hFV : F ⊆ H.V := K.far F K.tc K.con (by omega)
  have hFa : ∀ g ∈ F, H.α g ∈ H.V := fun g hg => by
    refine K.far _ (K.tc.union (H.hex3_TC _)) (K.con.hex hg) ?_
      (Finset.mem_union_right _ ((H.mem_hex3 (y := H.α g)).2 rfl))
    have := Finset.card_union_le F (H.hex3 (H.α g))
    rw [H.hex3_card] at this; omega
  -- the classes in `F`
  have hF3 : ∀ g ∈ F, H.cls W g ⊆ H.hex3 g := by
    intro g hg k hk
    refine (H.mem_cls W).1 hk _ ⟨H.hex3_TC g, fun x hx hl _ => ?_⟩ ((H.mem_hex3).2 rfl)
    exact absurd (hev x (H.hex3_sub K.tc hg hx)) ((H.mem_Live W).1 hl).2
  have hFs : ∀ g ∈ F, H.sites (H.cls W g) = ∅ := by
    intro g hg
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact h2 (hFa x (H.hex3_sub K.tc hg (hF3 g hg h1)))
  have hFi : F ⊆ H.inn W := fun g hg => (H.mem_inn W).2 ⟨hFV hg, hFs g hg⟩
  have hhi := hFi K.con.1
  have hnV : ∀ q ∈ H.V, H.cls W q ≠ H.V := by
    intro q hq e
    have h1 : H.cls W h = H.cls W q := H.cls_eq W (e ▸ hFV K.con.1)
    have h2 := Finset.card_le_card (hF3 h K.con.1)
    have h3 := Finset.card_le_card hFV
    rw [h1, e, H.hex3_card] at h2
    omega
  have hval : ∀ Q ∈ H.clss W, H.val W Q ≤ Q.card + 3 * (H.sites Q).card := by
    intro Q hQ
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hQ
    exact H.cost_nonneg W K.cuts K.conn hq e (e ▸ hnV q hq)
  have hk : ∀ Q ∈ H.clss W, H.kost W Q + H.val W Q = Q.card + 3 * (H.sites Q).card := fun Q hQ =>
    Nat.sub_add_cancel (hval Q hQ)
  have htot : ∑ Q ∈ H.clss W, H.kost W Q ≤ 36 := by
    rw [← Finset.sum_congr rfl hk, Finset.sum_add_distrib] at hsum
    omega
  have hmem : ∀ q ∈ H.V, H.cls W q ∈ H.clss W := fun q hq => Finset.mem_image_of_mem _ hq
  -- the cost in `F` is 21
  have hF0 : ∀ g ∈ F, (H.cls W g).card ≤ H.kost W (H.cls W g) := by
    intro g hg
    obtain ⟨h1, -, h3⟩ := H.cost_inner W K.cut6 (by have := K.big; omega) (hFV hg) rfl (hFs g hg)
    have h4 := Finset.card_le_card (hF3 g hg)
    rw [H.hex3_card] at h4
    have := hk _ (hmem g (hFV hg))
    rw [hFs g hg, Finset.card_empty] at this
    omega
  let QF := F.image (H.cls W)
  have hQF : 21 ≤ ∑ Q ∈ QF, H.kost W Q := by
    have h1 : F ⊆ QF.biUnion id := fun g hg =>
      Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem _ hg, H.self_cls W g⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    rw [hcF] at h2
    refine h2.trans (Finset.sum_le_sum fun Q hQ => ?_)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
    exact hF0 g hg
  -- so the other classes cost at most 15
  have hrest : ∀ T ⊆ H.clss W, Disjoint QF T → ∑ Q ∈ T, H.kost W Q ≤ 15 := by
    intro T hT hd
    have h1 : QF ∪ T ⊆ H.clss W := Finset.union_subset (fun Q hQ => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
      exact hmem g (hFV hg)) hT
    have h2 := Finset.sum_le_sum_of_subset (f := H.kost W) h1
    rw [Finset.sum_union hd] at h2
    omega
  have hnF : ∀ q, q ∉ F → H.cls W q ∉ QF := by
    intro q hq h1
    obtain ⟨g, hg, e⟩ := Finset.mem_image.1 h1
    exact hq (H.hex3_sub K.tc hg (hF3 g hg (e ▸ H.self_cls W q)))
  have hone : ∀ q ∈ H.V, q ∉ F → H.kost W (H.cls W q) ≤ 15 := by
    intro q hq hqF
    have := hrest {H.cls W q} (Finset.singleton_subset_iff.2 (hmem q hq))
      (Finset.disjoint_singleton_right.2 (hnF q hqF))
    simpa using this
  -- sizes of the classes without sites
  have hbig : 3 * H.D.card ≤ Fintype.card G := by have := H.card_V; omega
  have hDbig := K.big
  have hin : ∀ q ∈ H.inn W, q ∉ F → 3 ≤ H.kost W (H.cls W q) ∧
      (H.cls W q).card ≤ 14 * H.kost W (H.cls W q) ∧
      (H.kost W (H.cls W q) = 3 → (H.cls W q).card = 3) := by
    intro q hq hqF
    obtain ⟨hqV, hqs⟩ := (H.mem_inn W).1 hq
    obtain ⟨h1, h2, h3⟩ := H.cost_inner W K.cut6 (by omega) hqV rfl hqs
    have h4 := hk _ (hmem q hqV)
    rw [hqs, Finset.card_empty] at h4
    have h5 := hone q hqV hqF
    have hT := (H.Cl_cls W q).1
    refine ⟨by omega, ?_, fun h => h3 (by omega)⟩
    have hc : (cut H Finset.univ (H.cls W q)).card ≤ 9 := by omega
    have hD : H.D ⊆ (H.cls W q)ᶜ := fun d hd => by
      rw [Finset.mem_compl]
      exact fun h => (H.mem_V).1 (H.cls_sub_V W hqV h) (H.D_mem_C hd)
    have hD' := Finset.card_le_card hD
    have hs := (K.small _ hT hc).resolve_right fun h => by
      have : (cut H Finset.univ (H.cls W q)).card * (2 * (cut H Finset.univ (H.cls W q)).card + 2)
          ≤ 9 * 20 := Nat.mul_le_mul hc (by omega)
      omega
    refine (H.size_arith (n := (H.cls W q).card) (v := H.val W (H.cls W q))
      (k := H.kost W (H.cls W q)) (by omega) h1 h2 h5
      (Nat.mod_eq_zero_of_dvd (H.card_three hT)) (Nat.mul_mod_right 6 _) hs fun h => ?_).1
    refine K.cut6 _ hT h ?_
    have := Finset.card_compl_add_card (H.cls W q)
    omega
  -- the component of `h` in the classes without sites
  set A := H.comp W h with hA
  have hAt : TC H A := H.comp_TC W h
  have hAc : Con H h A := H.comp_con W h
  have hAi : A ⊆ H.inn W := H.comp_sub W hhi
  have hFA : F ⊆ A := K.con.2 A hAt (H.self_comp W h) fun g h1 _ h3 => H.comp_a W h1 (hFi h3)
  have hAcard : A.card ≤ 231 := by
    let T := (A \ F).image (H.cls W)
    have h1 : A ⊆ F ∪ T.biUnion id := fun g hg => by
      by_cases hgF : g ∈ F
      · exact Finset.mem_union_left _ hgF
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hg, hgF⟩), H.self_cls W g⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (T.biUnion id).card ≤ ∑ Q ∈ T, 14 * H.kost W Q := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun Q hQ => ?_)
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hg
      exact (hin g (hAi h4) h5).2.1
    rw [← Finset.mul_sum] at h3
    have h4 := hrest T (fun Q hQ => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
      exact hmem g ((H.mem_inn W).1 (hAi (Finset.mem_sdiff.1 hg).1)).1) (by
      rw [Finset.disjoint_right]
      intro Q hQ
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
      exact hnF g (Finset.mem_sdiff.1 hg).2)
    omega
  have hAV : A ⊆ H.V := fun g hg => ((H.mem_inn W).1 (hAi hg)).1
  -- the classes behind the edges that leave `A`
  have hout : ∀ g ∈ cut H Finset.univ A, H.α g ∈ H.V ∧ H.α g ∉ H.inn W := by
    intro g hg
    obtain ⟨h1, -, h2⟩ := mem_cut.1 hg
    refine ⟨?_, fun h3 => h2 (H.comp_a W h1 h3)⟩
    refine K.far _ (hAt.union (H.hex3_TC _)) (hAc.hex h1) ?_
      (Finset.mem_union_right _ ((H.mem_hex3 (y := H.α g)).2 rfl))
    have := Finset.card_union_le A (H.hex3 (H.α g))
    rw [H.hex3_card] at this; omega
  have hlarge : ∀ g ∈ cut H Finset.univ A,
      3 * (cut H H.V (H.cls W (H.α g))).card ≤ H.kost W (H.cls W (H.α g)) + 6 ∧
      4140 < (H.cls W (H.α g)).card ∧ (H.V \ H.cls W (H.α g)).card ≤ 4140 := by
    intro g hg
    obtain ⟨h1, h2⟩ := hout g hg
    have hgA := (mem_cut.1 hg).1
    have hsi : (H.sites (H.cls W (H.α g))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h => h2 ((H.mem_inn W).2 ⟨h1, h⟩)
    have h3 := H.cost_outer W h1 rfl hsi
    have h4 := hk _ (hmem _ h1)
    have h5 := hone _ h1 fun h => h2 (hFi h)
    have h6 : 4140 < (H.cls W (H.α g)).card := by
      by_contra hle
      -- a small class would join `h` to the walk
      have hR := (H.Cl_cls W (H.α g)).1
      have c1 : Con H h (A ∪ H.cls W (H.α g)) := by
        refine hAc.add (fun B hB _ h7 hc => ?_) ⟨g, hgA, H.self_cls W _⟩
        refine H.cls_conn W hB (hc g (h7 hgA) (Finset.mem_union_left _ hgA)
          (Finset.mem_union_right _ (H.self_cls W _))) fun x x1 x2 x3 =>
          hc x x1 (Finset.mem_union_right _ x2) (Finset.mem_union_right _ x3)
      obtain ⟨s, hs⟩ := hsi
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
      apply hs2
      refine K.far _ ((hAt.union hR).union (H.hex3_TC _)) (c1.hex (Finset.mem_union_right _ hs1)) ?_
        (Finset.mem_union_right _ ((H.mem_hex3 (y := H.α s)).2 rfl))
      have e1 := Finset.card_union_le (A ∪ H.cls W (H.α g)) (H.hex3 (H.α s))
      have e2 := Finset.card_union_le A (H.cls W (H.α g))
      rw [H.hex3_card] at e1; omega
    exact ⟨by omega, h6, (K.cutV _ (H.Cl_cls W _).1 (H.cls_sub_V W h1) (by omega)).resolve_left
      (by omega)⟩
  have hc3 := H.cut3 hAt ⟨h, H.self_comp W h⟩ (fun e => H.base_notMem_V (hAV (by
    rw [e]; exact Finset.mem_univ _)))
  obtain ⟨g₀, hg₀⟩ : (cut H Finset.univ A).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hR1, hR2, hR3⟩ := hlarge g₀ hg₀
  obtain ⟨hV0, hI0⟩ := hout g₀ hg₀
  set R := H.cls W (H.α g₀) with hR
  have hall : ∀ g ∈ cut H Finset.univ A, H.α g ∈ R := by
    intro g hg
    obtain ⟨-, h2, -⟩ := hlarge g hg
    by_contra hn
    have : H.cls W (H.α g) ⊆ H.V \ R := fun k hk =>
      Finset.mem_sdiff.2 ⟨H.cls_sub_V W (hout g hg).1 hk, fun h => hn (by
        have e1 := H.cls_eq W hk
        have e2 := H.cls_eq W h
        rw [hR, ← e2, e1]; exact H.self_cls W _)⟩
    have := Finset.card_le_card this
    omega
  have hcc : (cut H Finset.univ A).card ≤ (cut H H.V R).card := by
    refine Finset.card_le_card_of_injOn H.α (fun g hg => ?_) (fun _ _ _ _ e => H.a_inj e)
    have h1 := (mem_cut.1 hg).1
    refine mem_cut.2 ⟨hall g hg, by rw [H.aa]; exact hAV h1, ?_⟩
    rw [H.aa]
    intro h2
    exact hI0 (H.inn_cls W (hAi h1) (by rw [H.cls_eq W h2]; exact H.self_cls W _))
  have hRF : H.α g₀ ∉ F := fun h => hI0 (hFi h)
  have hR15 : H.kost W R ≤ 15 := hone _ hV0 hRF
  by_cases hAF : A = F
  · have := K.cut9
    rw [← hAF] at this
    omega
  · obtain ⟨y, hyA, hyF⟩ : ∃ y ∈ A, y ∉ F := by
      by_contra hn
      push Not at hn
      exact hAF (Finset.Subset.antisymm hn hFA)
    have h12 := K.cut6 A hAt (by have := Finset.card_le_card hFA; omega) (by omega)
    have hRy : ∀ z ∈ A, H.cls W z ≠ R := fun z hz e =>
      hI0 (H.inn_cls W (hAi hz) (by rw [e]; exact H.self_cls W _))
    -- there is only one further class
    have h2 : ∀ z ∈ A, z ∉ F → H.kost W (H.cls W z) = 3 := by
      intro z hz hzF
      have h1 := hrest {R, H.cls W z} (by
        intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hmem _ hV0
        · rw [Finset.mem_singleton.1 hQ]; exact hmem _ (hAV hz)) (by
        rw [Finset.disjoint_right]
        intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hnF _ hRF
        · rw [Finset.mem_singleton.1 hQ]; exact hnF _ hzF)
      rw [Finset.sum_pair (hRy z hz).symm] at h1
      have := (hin z (hAi hz) hzF).1
      omega
    have h3 : ∀ z ∈ A, z ∉ F → H.cls W z = H.cls W y := by
      intro z hz hzF
      by_contra hne
      have h1 := hrest {R, H.cls W z, H.cls W y} (by
        intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hmem _ hV0
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hmem _ (hAV hz)
        · rw [Finset.mem_singleton.1 hQ]; exact hmem _ (hAV hyA)) (by
        rw [Finset.disjoint_right]
        intro Q hQ
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hnF _ hRF
        rcases Finset.mem_insert.1 hQ with rfl | hQ
        · exact hnF _ hzF
        · rw [Finset.mem_singleton.1 hQ]; exact hnF _ hyF)
      rw [Finset.sum_insert (by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hRy z hz).symm, (hRy y hyA).symm⟩), Finset.sum_pair hne] at h1
      have := (hin z (hAi hz) hzF).1
      have := (hin y (hAi hyA) hyF).1
      omega
    have hY : H.hex3 y = H.cls W y := by
      refine Finset.eq_of_subset_of_card_le (H.hex3_sub (H.Cl_cls W y).1 (H.self_cls W y)) ?_
      rw [H.hex3_card, (hin y (hAi hyA) hyF).2.2 (h2 y hyA hyF)]
    have hAeq : A = F ∪ H.hex3 y := by
      ext g
      rw [Finset.mem_union]
      constructor
      · intro hg
        by_cases hgF : g ∈ F
        · exact Or.inl hgF
        · right; rw [hY, ← h3 g hg hgF]; exact H.self_cls W g
      · rintro (hg | hg)
        · exact hFA hg
        · exact H.hex3_sub hAt hyA hg
    have := K.cut8 y hyF (H.hex3 y) fun g => H.mem_hex3
    rw [← hAeq] at this
    omega

end Zig
end HexMap
