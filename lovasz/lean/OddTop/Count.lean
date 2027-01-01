import OddTop.Arith
import OddTop.Pairs

/-! The count of `ChainsMod.Tight` with a ball of radius 15. If all edges at the seven hexagons are in the
subspace of `forced`, then the classes around them are cheap, and a site is near. -/

set_option linter.unusedSectionVars false

open Module Parity

namespace OddTop

open HexMap HexMap.Zig
open ChainsMod (ball_le ball_a ball_trans size_small)

universe u
variable {G : Type u} [Fintype G] [DecidableEq G]

/-- What we need about the map near the seven hexagons `F`. -/
structure Near (H : Zig G) (h : G) (F : Finset G) : Prop where
  cuts : H.Cuts
  cut6 : H.Cut6
  conn : ∀ A : Finset G, TC H A → A ⊆ H.V → (cut H H.V A).card = 0 → A = ∅ ∨ A = H.V
  big : 180 < H.D.card
  bigV : 840 < H.V.card
  cutV : ∀ A : Finset G, TC H A → A ⊆ H.V → (cut H H.V A).card ≤ 9 →
    A.card ≤ 2 * (cut H H.V A).card * (2 * (cut H H.V A).card - 2) ∨
    (H.V \ A).card ≤ 2 * (cut H H.V A).card * (2 * (cut H H.V A).card - 2)
  small : ∀ A : Finset G, TC H A → (cut H Finset.univ A).card ≤ 9 →
    A.card ≤ (cut H Finset.univ A).card * ((cut H Finset.univ A).card - 2) ∨
    Aᶜ.card ≤ (cut H Finset.univ A).card * ((cut H Finset.univ A).card - 2)
  path : ∀ R : Finset G, TC H R → R ⊆ H.V → ∀ x, Con H x R → x ∈ cut H H.V R →
    (H.sites R).Nonempty → ∃ s ∈ H.sites R, ∃ n, s ∈ ball H x n ∧
      6 * (n + 1) ≤ R.card + 3 * (cut H H.V R).card
  tc : TC H F
  con : Con H h F
  card : F.card = 21
  cut9 : 9 ≤ (cut H Finset.univ F).card
  cut8 : ∀ y ∉ F, ∀ X : Finset G, (∀ g, g ∈ X ↔ H.hx g = H.hx y) →
    8 ≤ (cut H Finset.univ (F ∪ X)).card
  sub2 : F ⊆ ball H h 2
  few : ∀ R : Finset G, TC H R → R ⊆ H.V → R.card ≤ 168 → (H.sites R).card ≤ (cut H H.V R).card
  one : ∀ s s', s ∈ H.V → H.α s ∉ H.V → H.α s' ∉ H.V → H.hx s' = H.hx s → s' = s
  pair : ∀ s s' y, s ∈ H.V → H.α s ∉ H.V → s' ∈ H.V → H.α s' ∉ H.V → H.hx y = H.hx s →
    H.hx (H.α y) = H.hx s' → False
  run : ∀ R : Finset G, TC H R → R ⊆ H.V → R.card ≤ 168 → (cut H H.V R).card ≤ 7 → ∀ s ∈ H.sites R,
    ∃ i, ∃ y ∈ cut H H.V R, y ∈ ball H s i ∧ i + 3 ≤ 2 * (cut H H.V R).card
  far : ball H h 15 ⊆ H.V

variable (H : Zig G)
include H

/-- No subspace of `forced` contains all edges at `F`. -/
theorem no_tight_near {h : G} {F : Finset G} (K : Near H h F)
    (W : Submodule ℚ (Dual ℚ (flow H H.V H.V))) (hev : ∀ g ∈ F, H.ev g ∈ W)
    (hsum : ∑ Q ∈ H.clss W, (Q.card + 3 * (H.sites Q).card) ≤ ∑ Q ∈ H.clss W, H.val W Q + 36) :
    False := by
  classical
  have hcF := K.card
  have hFV : F ⊆ H.V := K.sub2.trans ((ball_le H (by omega)).trans K.far)
  have hFa : ∀ g ∈ F, H.α g ∈ H.V := fun g hg =>
    K.far (ball_le H (by omega) (ball_a H (K.sub2 hg)))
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
      5 * (H.cls W q).card ≤ 21 * H.kost W (H.cls W q) ∧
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
      have : (cut H Finset.univ (H.cls W q)).card * ((cut H Finset.univ (H.cls W q)).card - 2)
          ≤ 9 * 7 := Nat.mul_le_mul hc (by omega)
      omega
    refine (size_small (n := (H.cls W q).card) (v := H.val W (H.cls W q))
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
  let T := (A \ F).image (H.cls W)
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ Q ∈ T, H.kost W Q := ⟨_, rfl⟩
  have hTc : T ⊆ H.clss W := fun Q hQ => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
    exact hmem g ((H.mem_inn W).1 (hAi (Finset.mem_sdiff.1 hg).1)).1
  have hTd : Disjoint QF T := by
    rw [Finset.disjoint_right]
    intro Q hQ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
    exact hnF g (Finset.mem_sdiff.1 hg).2
  have hAcard : 5 * A.card ≤ 105 + 21 * x ∧ (x ≤ 3 → A.card ≤ 24) := by
    have h1 : A ⊆ F ∪ T.biUnion id := fun g hg => by
      by_cases hgF : g ∈ F
      · exact Finset.mem_union_left _ hgF
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hg, hgF⟩), H.self_cls W g⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h4 : ∀ Q ∈ T, 3 ≤ H.kost W Q ∧ 5 * Q.card ≤ 21 * H.kost W Q ∧
        (H.kost W Q = 3 → Q.card = 3) := fun Q hQ => by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hg
      exact hin g (hAi h4) h5
    have h3 : (T.biUnion id).card ≤ ∑ Q ∈ T, Q.card := Finset.card_biUnion_le
    have h5 : 5 * ∑ Q ∈ T, Q.card ≤ 21 * ∑ Q ∈ T, H.kost W Q := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun Q hQ => (h4 Q hQ).2.1
    rw [← hx] at h5
    refine ⟨by omega, fun h6 => ?_⟩
    have h7 : ∑ Q ∈ T, Q.card ≤ ∑ Q ∈ T, H.kost W Q := Finset.sum_le_sum fun Q hQ => by
      have h8 := Finset.single_le_sum (f := H.kost W) (fun _ _ => Nat.zero_le _) hQ
      have h9 := h4 Q hQ
      rw [h9.2.2 (by omega)]; exact h9.1
    omega
  have hx15 : x ≤ 15 := hx ▸ hrest T hTc hTd
  have hAV : A ⊆ H.V := fun g hg => ((H.mem_inn W).1 (hAi hg)).1
  -- the classes behind the edges that leave `A`
  have hout : ∀ g ∈ cut H Finset.univ A, H.α g ∈ H.V ∧ H.α g ∉ H.inn W := by
    intro g hg
    obtain ⟨h1, -, h2⟩ := mem_cut.1 hg
    refine ⟨?_, fun h3 => h2 (H.comp_a W h1 h3)⟩
    by_contra h3
    have h4 := ((H.mem_inn W).1 (hAi h1)).2
    exact Finset.eq_empty_iff_forall_notMem.1 h4 g (Finset.mem_filter.2 ⟨H.self_cls W g, h3⟩)
  have hsite : ∀ g ∈ cut H Finset.univ A, (H.sites (H.cls W (H.α g))).Nonempty := by
    intro g hg
    obtain ⟨h1, h2⟩ := hout g hg
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => h2 ((H.mem_inn W).2 ⟨h1, h⟩)
  have hcost : ∀ g ∈ cut H Finset.univ A,
      3 * (cut H H.V (H.cls W (H.α g))).card ≤ H.kost W (H.cls W (H.α g)) + 6 := by
    intro g hg
    obtain ⟨h1, -⟩ := hout g hg
    have h3 := H.cost_outer W h1 rfl (hsite g hg)
    have h4 := hk _ (hmem _ h1)
    omega
  have hAdvd := H.card_three hAt
  -- values are multiples of 12
  have hv12 : ∀ Q, H.val W Q % 12 = 0 := fun Q => by unfold Zig.val; omega
  have hk3 : ∀ Q ∈ H.clss W, H.kost W Q % 3 = 0 := fun Q hQ => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hQ
    have h1 := hk _ (hmem q hq)
    have h2 := hv12 (H.cls W q)
    have h3 := H.card_three (H.Cl_cls W q).1
    omega
  have hTin : ∀ Q ∈ T, 3 ≤ H.kost W Q := fun Q hQ => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hg
    exact (hin g (hAi h4) h5).1
  have hFAc : (A \ F).card + F.card = A.card := Finset.card_sdiff_add_card_eq_card hFA
  have hAsum : (A \ F).card = x + ∑ Q ∈ T, H.val W Q := by
    rw [Finset.card_eq_sum_card_fiberwise (f := H.cls W) (t := T)
      (fun g hg => Finset.mem_image_of_mem _ hg), hx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h1 := hk Q (hTc hQ)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.1 hg
    rw [((H.mem_inn W).1 (hAi h4)).2, Finset.card_empty] at h1
    have h6 : (A \ F).filter (fun k => H.cls W k = H.cls W g) = H.cls W g := by
      ext k
      rw [Finset.mem_filter]
      refine ⟨fun h => h.2 ▸ H.self_cls W k, fun h => ⟨?_, H.cls_eq W h⟩⟩
      have hki : k ∈ H.inn W := H.inn_cls W (hAi h4) h
      refine Finset.mem_sdiff.2 ⟨?_, fun hkF => ?_⟩
      · -- classes in `A` are whole
        have h7 : ∀ B : Finset G, TC H B → g ∈ B → (∀ y ∈ B, y ∈ H.cls W g → H.α y ∈ H.cls W g →
            H.α y ∈ B) → H.cls W g ⊆ B := fun B hB hq hc => H.cls_conn W hB hq hc
        exact h7 A hAt h4 (fun y hy _ h9 => H.comp_a W hy
          (H.inn_cls W (hAi h4) h9)) h
      · have h7 := H.cls_eq W h
        exact h5 (H.hex3_sub K.tc hkF (hF3 k hkF (h7 ▸ H.self_cls W g)))
    rw [h6]; omega
  have hSA : SizeA A.card x (cut H Finset.univ A).card := by
    have h12 : (∑ Q ∈ T, H.val W Q) % 12 = 0 :=
      Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun Q _ => Nat.dvd_of_mod_eq_zero (hv12 Q))
    have hx3 : x % 3 = 0 := by
      rw [hx]
      exact Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun Q hQ => Nat.dvd_of_mod_eq_zero (hk3 Q (hTc hQ)))
    refine ⟨hAcard.1, by omega, hx3, hx15, by omega, fun hc => ?_, fun h0 => ?_, fun h0 => ?_⟩
    · refine (K.small A hAt hc).resolve_right fun h => ?_
      have h1 : (cut H Finset.univ A).card * ((cut H Finset.univ A).card - 2) ≤ 9 * 7 :=
        Nat.mul_le_mul hc (by omega)
      have := Finset.card_compl_add_card A
      omega
    · have hT0 : T = ∅ := by
        by_contra hne
        obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have h1 := hTin Q hQ
        have h2 := Finset.single_le_sum (f := H.kost W) (fun _ _ => Nat.zero_le _) hQ
        omega
      have h1 : A \ F = ∅ := Finset.image_eq_empty.1 hT0
      have h2 : A = F := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h1) hFA
      rw [h2]; exact K.cut9
    · have h1 := hAcard.2 (by omega)
      obtain ⟨y, hy⟩ : (A \ F).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hyA, hyF⟩ := Finset.mem_sdiff.1 hy
      have hd : Disjoint F (H.hex3 y) := by
        rw [Finset.disjoint_left]
        intro z h2 h3
        exact hyF (H.hex3_sub K.tc h2 (H.mem_hex3.2 (H.mem_hex3.1 h3).symm))
      have h2 : F ∪ H.hex3 y = A := by
        refine Finset.eq_of_subset_of_card_le (Finset.union_subset hFA (H.hex3_sub hAt hyA)) ?_
        rw [Finset.card_union_of_disjoint hd, H.hex3_card]; omega
      rw [← h2]
      exact K.cut8 y hyF (H.hex3 y) fun g => H.mem_hex3
  obtain ⟨a, ha⟩ : ∃ a, a = A.card := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (cut H Finset.univ A).card := ⟨_, rfl⟩
  rw [← ha, ← hc] at hSA
  -- the classes behind `A`
  obtain ⟨B, hBd⟩ : ∃ B, B = (cut H Finset.univ A).image fun g => H.cls W (H.α g) := ⟨_, rfl⟩
  have hBm : ∀ Q, Q ∈ B ↔ ∃ g ∈ cut H Finset.univ A, H.cls W (H.α g) = Q := fun Q => by
    rw [hBd]; exact Finset.mem_image
  have hB : ∀ Q ∈ B, Q ∈ H.clss W ∧ Q ∉ QF ∧ Q ∉ T ∧ TC H Q ∧ Q ⊆ H.V ∧ (H.sites Q).Nonempty ∧
      3 * (cut H H.V Q).card ≤ H.kost W Q + 6 := by
    intro Q hQ
    obtain ⟨g, hg, rfl⟩ := (hBm Q).1 hQ
    obtain ⟨h1, h2⟩ := hout g hg
    refine ⟨hmem _ h1, hnF _ fun h => h2 (hFi h), fun h => ?_, (H.Cl_cls W _).1, H.cls_sub_V W h1,
      hsite g hg, hcost g hg⟩
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
    exact h2 (H.inn_cls W (hAi (Finset.mem_sdiff.1 hz).1) (by rw [e]; exact H.self_cls W _))
  have hBsum : ∑ Q ∈ B, H.kost W Q + x ≤ 15 := by
    have h1 : Disjoint B T := Finset.disjoint_left.2 fun Q hQ => (hB Q hQ).2.2.1
    have h2 := hrest (B ∪ T) (Finset.union_subset (fun Q hQ => (hB Q hQ).1) hTc)
      (Finset.disjoint_union_right.2 ⟨Finset.disjoint_right.2 fun Q hQ => (hB Q hQ).2.1, hTd⟩)
    rwa [Finset.sum_union h1, ← hx] at h2
  let ff : Finset G → Finset G := fun Q => (cut H Finset.univ A).filter fun g => H.cls W (H.α g) = Q
  have hff : ∀ Q ∈ B, (ff Q).image H.α ⊆ cut H H.V Q := by
    intro Q hQ y hy
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hg
    have h2 := (mem_cut.1 h1).1
    refine mem_cut.2 ⟨H.self_cls W _, by rw [H.aa]; exact hAV h2, ?_⟩
    rw [H.aa]
    intro h3
    exact (hout g h1).2 (H.inn_cls W (hAi h2) (by rw [H.cls_eq W h3]; exact H.self_cls W _))
  have hffc : ∀ Q ∈ B, (ff Q).card ≤ (cut H H.V Q).card := fun Q hQ => by
    rw [← Finset.card_image_of_injective (ff Q) fun _ _ e => H.a_inj e]
    exact Finset.card_le_card (hff Q hQ)
  have hcsum : c = ∑ Q ∈ B, (ff Q).card := by
    rw [hc]
    exact Finset.card_eq_sum_card_fiberwise fun g hg => (hBm _).2 ⟨g, hg, rfl⟩
  have hBc : 3 * c + x ≤ 15 + 6 * B.card := by
    have h1 : 3 * c ≤ ∑ Q ∈ B, (H.kost W Q + 6) := by
      rw [hcsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun Q hQ =>
        (Nat.mul_le_mul_left 3 (hffc Q hQ)).trans (hB Q hQ).2.2.2.2.2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    omega
  have hBk : ∀ Q ∈ B, H.kost W Q + x ≤ 15 := fun Q hQ => by
    have := Finset.single_le_sum (f := H.kost W) (fun _ _ => Nat.zero_le _) hQ
    omega
  -- small classes
  obtain ⟨S, hSm, hSn⟩ : ∃ S : Finset (Finset G), (∀ Q ∈ S, Q ∈ B ∧
      Q.card ≤ 2 * (cut H H.V Q).card * (2 * (cut H H.V Q).card - 2)) ∧ ∀ Q ∈ B, Q ∉ S →
      ¬ Q.card ≤ 2 * (cut H H.V Q).card * (2 * (cut H H.V Q).card - 2) :=
    ⟨B.filter fun Q => Q.card ≤ 2 * (cut H H.V Q).card * (2 * (cut H H.V Q).card - 2),
      fun Q hQ => Finset.mem_filter.1 hQ, fun Q hQ hn h => hn (Finset.mem_filter.2 ⟨hQ, h⟩)⟩
  have hSB : S ⊆ B := fun Q hQ => (hSm Q hQ).1
  have hSc : B.card ≤ S.card + 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hSB
    have h2 : (B \ S).card ≤ 1 := by
      have big : ∀ Q ∈ B, ¬ Q.card ≤ 2 * (cut H H.V Q).card * (2 * (cut H H.V Q).card - 2) →
          (H.V \ Q).card ≤ 168 := by
        intro Q hQ hn
        obtain ⟨-, -, -, h3, h4, -, h5⟩ := hB Q hQ
        have h6 := hBk Q hQ
        have he : (cut H H.V Q).card ≤ 7 := by omega
        refine ((K.cutV Q h3 h4 (by omega)).resolve_left hn).trans ?_
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) (by omega :
          2 * (cut H H.V Q).card - 2 ≤ 12)).trans (by norm_num)
      refine Finset.card_le_one.2 fun Q hQ Q' hQ' => ?_
      obtain ⟨q1, q2⟩ := Finset.mem_sdiff.1 hQ
      obtain ⟨q1', q2'⟩ := Finset.mem_sdiff.1 hQ'
      replace q2 := hSn Q q1 q2
      replace q2' := hSn Q' q1' q2'
      by_contra hne
      have b1 := big Q q1 q2
      have b2 := big Q' q1' q2'
      have h3 : Q ⊆ H.V \ Q' := fun k hk => Finset.mem_sdiff.2 ⟨(hB Q q1).2.2.2.2.1 hk, fun h => hne (by
        obtain ⟨g, -, rfl⟩ := (hBm Q).1 q1
        obtain ⟨g', -, rfl⟩ := (hBm Q').1 q1'
        rw [← H.cls_eq W hk, H.cls_eq W h])⟩
      have h4 := Finset.card_le_card h3
      have h5 := Finset.card_sdiff_add_card_eq_card (hB Q q1).2.2.2.2.1
      have := K.bigV
      omega
    omega
  have hS168 : ∀ Q ∈ S, (cut H H.V Q).card ≤ 7 ∧ Q.card ≤ 168 := fun Q hQ => by
    obtain ⟨h1, h2⟩ := hSm Q hQ
    have h3 := (hB Q h1).2.2.2.2.2.2
    have h4 := hBk Q h1
    have he : (cut H H.V Q).card ≤ 7 := by omega
    exact ⟨he, h2.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) (by omega :
      2 * (cut H H.V Q).card - 2 ≤ 12)).trans (by norm_num))⟩
  -- a small class costs at least 3
  have hS3 : ∀ Q ∈ S, 3 ≤ H.kost W Q := by
    intro Q hQ
    obtain ⟨h1, h2⟩ := hSm Q hQ
    obtain ⟨hcl, -, -, ht, hQV, hs, he⟩ := hB Q h1
    by_contra hlt
    have h3 := hk3 Q hcl
    have hk0 : H.kost W Q = 0 := by omega
    rw [hk0] at he
    have hfew := K.few Q ht hQV (hS168 Q hQ).2
    have h4 := hk Q hcl
    rw [hk0, zero_add] at h4
    have hspos := hs.card_pos
    have hQpos := Finset.card_pos.2 (hs.mono (Finset.filter_subset _ _))
    obtain ⟨q6, s2⟩ := zero_cost h4 (hv12 Q) (by omega) hfew hspos h2
      (Nat.mod_eq_zero_of_dvd (H.card_three ht)) hQpos
    obtain ⟨s, s', hss, hse⟩ := Finset.card_eq_two.1 s2
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 (show s ∈ H.sites Q by rw [hse]; simp)
    obtain ⟨u1', u2'⟩ := Finset.mem_filter.1 (show s' ∈ H.sites Q by rw [hse]; simp)
    have hne : H.hx s' ≠ H.hx s := fun h => hss (K.one s s' (hQV u1) u2 u2' h).symm
    have hd : Disjoint (H.hex3 s) (H.hex3 s') := by
      rw [Finset.disjoint_left]
      intro z h5 h6
      exact hne ((H.mem_hex3.1 h6).symm.trans (H.mem_hex3.1 h5))
    have hQe : H.hex3 s ∪ H.hex3 s' = Q := by
      refine Finset.eq_of_subset_of_card_le (Finset.union_subset (H.hex3_sub ht u1)
        (H.hex3_sub ht u1')) ?_
      rw [Finset.card_union_of_disjoint hd, H.hex3_card, H.hex3_card]; omega
    -- an edge inside `Q`
    obtain ⟨y, hy, hyn⟩ : ∃ y ∈ Q, y ∉ cut H H.V Q ∪ H.sites Q := by
      by_contra hno
      push Not at hno
      have := (Finset.card_le_card hno).trans (Finset.card_union_le _ _)
      omega
    rw [Finset.mem_union, not_or] at hyn
    have hya : H.α y ∈ Q := by
      by_contra h5
      by_cases h6 : H.α y ∈ H.V
      · exact hyn.1 (mem_cut.2 ⟨hy, h6, h5⟩)
      · exact hyn.2 (Finset.mem_filter.2 ⟨hy, h6⟩)
    have hyh := hx_ne H y
    rw [← hQe, Finset.mem_union, H.mem_hex3, H.mem_hex3] at hy hya
    rcases hy with hy | hy <;> rcases hya with hya | hya
    · exact hyh (hya.trans hy.symm)
    · exact K.pair s s' y (hQV u1) u2 (hQV u1') u2' hy hya
    · exact K.pair s' s y (hQV u1') u2' (hQV u1) u2 hy hya
    · exact hyh (hya.trans hy.symm)
  have hSsum : ∑ Q ∈ S, H.kost W Q + x ≤ 15 := by
    have := Finset.sum_le_sum_of_subset (f := H.kost W) hSB
    omega
  have hS3sum : 3 * S.card + x ≤ 15 := by
    have : S.card * 3 ≤ ∑ Q ∈ S, H.kost W Q := Finset.card_nsmul_le_sum S (H.kost W) 3 hS3
    omega
  -- `A` is in a small ball
  have hball : ∀ j, a ≤ 21 + 3 * j → A ⊆ ball H h (2 + j) := fun j hj =>
    sub_ball_of H hAt hAc hFA K.sub2 (by omega)
  have hfin : ∀ s n, H.α s ∉ H.V → s ∈ ball H h n → n + 1 ≤ 15 → False := fun s n h1 h2 h3 =>
    h1 (K.far (ball_le H h3 (ball_a H h2)))
  have hc3 := H.cut3 hAt ⟨h, H.self_comp W h⟩ (fun e => H.base_notMem_V (hAV (by
    rw [e]; exact Finset.mem_univ _)))
  have hBpos : 0 < B.card := by
    rw [hBd]
    refine Finset.card_pos.2 (Finset.Nonempty.image (Finset.card_pos.1 ?_) _)
    omega
  rcases (by omega : B.card = 1 ∨ B.card = 2 ∨ 3 ≤ B.card) with hn | hn | hn
  · exact hSA.not_one (by omega)
  · -- two classes: all edges from the small one lead to `A`
    obtain ⟨t1, t2⟩ := hSA.two (by omega)
    obtain ⟨R, hR⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hRB, hRs⟩ := hSm R hR
    obtain ⟨-, -, -, ht, hRV, hs, he⟩ := hB R hRB
    have heq : (ff R).card = (cut H H.V R).card := by
      by_contra hne
      have h1 := hffc R hRB
      have h2 : 3 * c < ∑ Q ∈ B, (H.kost W Q + 6) := by
        rw [hcsum, Finset.mul_sum]
        refine Finset.sum_lt_sum (fun Q hQ =>
          (Nat.mul_le_mul_left 3 (hffc Q hQ)).trans (hB Q hQ).2.2.2.2.2.2) ⟨R, hRB, by omega⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hn] at h2
      omega
    have himg : (ff R).image H.α = cut H H.V R := Finset.eq_of_subset_of_card_le (hff R hRB) (by
      rw [Finset.card_image_of_injective _ fun _ _ e => H.a_inj e]; omega)
    obtain ⟨s, hsm⟩ := hs
    obtain ⟨i, y, hy, h1, h2⟩ := K.run R ht hRV (hS168 R hR).2 (hS168 R hR).1 s hsm
    rw [← himg] at hy
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
    have hgA := (mem_cut.1 (Finset.mem_filter.1 hg).1).1
    have hkR := hBk R hRB
    obtain ⟨j, hj1, hj2⟩ : ∃ j, a ≤ 21 + 3 * j ∧ 2 + j + 1 + i + 1 ≤ 15 := by
      rcases t2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
    exact hfin s _ (Finset.mem_filter.1 hsm).2
      (ball_trans H (ball_a H (hball j hj1 hgA)) i (ball_symm H h1)) hj2
  · -- at least three classes: a cheap small one
    obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image S (H.kost W) (Finset.card_pos.1 (by omega))
    have h2k : 2 * H.kost W R + x ≤ 15 := by
      have h1 : S.card * H.kost W R ≤ ∑ Q ∈ S, H.kost W Q :=
        Finset.card_nsmul_le_sum S (H.kost W) _ hmin
      have h2 : 2 * H.kost W R ≤ S.card * H.kost W R := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨hRB, hRs⟩ := hSm R hR
    obtain ⟨-, -, -, ht, hRV, hs, he⟩ := hB R hRB
    obtain ⟨g, hg, hgR⟩ := (hBm R).1 hRB
    have hgR : H.cls W (H.α g) = R := hgR
    have hself : H.α g ∈ R := hgR ▸ H.self_cls W (H.α g)
    have hx0 : H.α g ∈ cut H H.V R := hff R hRB (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨hg, hgR⟩))
    obtain ⟨s, hsm, l, h3, h4⟩ := K.path R ht hRV (H.α g)
      ⟨hself, fun B hB hq hc => by
        rw [← hgR] at hc ⊢; exact H.cls_conn W hB hq hc⟩ hx0 hs
    obtain ⟨j, hj1, hj2⟩ := hSA.three hn (by omega) (by omega) h2k he (hS3 R hR) hRs h4
    exact hfin s _ (Finset.mem_filter.1 hsm).2
      (ball_trans H (ball_a H (hball j hj1 (mem_cut.1 hg).1)) l h3) hj2

end OddTop
