import FaceOverlap.Same

/-! Theorem 4 of `lovasz/FACE_OVERLAP.md` for a face of a group, and the Hamilton cycle. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem NormalLift
open HardCase.Pts (Kept card_kept)
open FaceAny (np μ K μ_card np_pos Arc μ_congr μ_sum μ_add μ_le)
open FaceSmall (unit unit_mul)
open TheoremD (Invs Valid fac)
open Face (KK Rep0)
open Face.Rep0 (cyc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-! ### Equal points in an abstract system -/

section abstract
variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m : ℚ} {P : Finset V}

/-- If the points of `P` look alike, the conditions of Theorem 4 are about the weight `Z0` of all triples
at `P`. -/
lemma equal_of (H : Sys τ w n m P) (hl : ∀ i ∈ P, ∀ k ∈ P, ∃ e : Equiv.Perm T, ∀ t,
      (i ∈ τ t ↔ k ∈ τ (e t)) ∧ ∀ y ∉ P, (y ∈ τ t ↔ y ∈ τ (e t)))
    (h1 : P.card * n ≤ Z0 τ w P) (h2 : 2 * n ^ 2 * P.card ≤ (P.card - 1) * (n - m) * Z0 τ w P)
    (h4 : 4 * n ≤ Z0 τ w P) : Equal τ w n m P := by
  have hn := H.hn
  have hdg : ∀ i ∈ P, P.card * dg τ w i = Z0 τ w P := by
    intro i hi
    have e1 : ∀ k ∈ P, dg τ w k = dg τ w i := fun k hk => by
      obtain ⟨e, he⟩ := hl i hi k hk
      rw [dg, dg, μ_card, μ_card]
      congr 2
      symm
      exact card_bij (fun t _ => e t) (fun t ht => mem_filter.2 ⟨mem_univ _, (he t).1.1 (mem_filter.1 ht).2⟩)
        (fun _ _ _ _ h => e.injective h) fun t ht => ⟨e.symm t, mem_filter.2 ⟨mem_univ _, (he _).1.2 (by
          rw [e.apply_symm_apply]; exact (mem_filter.1 ht).2)⟩, e.apply_symm_apply t⟩
    rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl e1, Sys.sum_dg, Z0]
    refine μ_congr fun t => ?_
    have := H.one t
    split_ifs <;> omega
  have hpos : ∀ i ∈ P, (0 : ℚ) < P.card := fun i hi => by exact_mod_cast card_pos.2 ⟨i, hi⟩
  exact
    { sym := fun t i hi hiP k hk => by
        obtain ⟨e, he⟩ := hl i hiP k hk
        refine ⟨e t, (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm⟩
        · rcases mem_insert.1 hx with rfl | hx
          · exact (he t).1.1 hi
          · obtain ⟨hne, hx⟩ := mem_erase.1 hx
            refine ((he t).2 x fun hxP => hne ?_).1 hx
            exact card_le_one.1 (H.one t) _ (mem_filter.2 ⟨hx, hxP⟩) _ (mem_filter.2 ⟨hi, hiP⟩)
        · rw [H.card3, card_insert_of_notMem, card_erase_of_mem hi, H.card3]
          intro hk'
          obtain ⟨hne, hk'⟩ := mem_erase.1 hk'
          exact hne (card_le_one.1 (H.one t) _ (mem_filter.2 ⟨hk', hk⟩) _ (mem_filter.2 ⟨hi, hiP⟩))
      pair := fun i hi y hy => by
        have e1 : ∀ k ∈ P, w * (univ.filter fun t => k ∈ τ t ∧ y ∈ τ t).card =
            w * (univ.filter fun t => i ∈ τ t ∧ y ∈ τ t).card := fun k hk => by
          obtain ⟨e, he⟩ := hl i hi k hk
          congr 2
          symm
          exact card_bij (fun t _ => e t) (fun t ht => mem_filter.2 ⟨mem_univ _,
              (he t).1.1 (mem_filter.1 ht).2.1, ((he t).2 y hy).1 (mem_filter.1 ht).2.2⟩)
            (fun _ _ _ _ h => e.injective h) fun t ht => ⟨e.symm t, mem_filter.2 ⟨mem_univ _, (he _).1.2 (by
              rw [e.apply_symm_apply]; exact (mem_filter.1 ht).2.1), ((he _).2 y hy).2 (by
              rw [e.apply_symm_apply]; exact (mem_filter.1 ht).2.2)⟩, e.apply_symm_apply t⟩
        rw [← nsmul_eq_mul, ← sum_const, ← sum_congr rfl e1]
        refine le_trans ?_ (H.zt_le hy |>.trans (by linarith [H.hm]))
        rw [sum_congr rfl fun k _ => (μ_card (w := w) fun t => k ∈ τ t ∧ y ∈ τ t).symm, ← μ_sum, zt]
        refine μ_le H.wpos fun t => ?_
        by_cases h : y ∈ τ t
        · simp only [h, and_true, true_and]
          rw [← FaceAny.np_sum]
          have := H.one t
          split_ifs <;> omega
        · simp [h]
      z1 := fun i hi => by
        rw [← hdg i hi] at h1
        exact le_of_mul_le_mul_left h1 (hpos i hi)
      z2 := fun i hi => by
        rw [← hdg i hi] at h2
        refine le_of_mul_le_mul_left ?_ (hpos i hi)
        linarith
      z4 := h4 }

end abstract

variable {G : Type u} [Group G] {a b c : G} {u : ℤ} [Fintype G]
  {Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G))}

/-- the triples at the new points -/
lemma Z0_eq {D : Subgroup G} {Z : Finset (G ⧸ D)} {V : Type u} [Fintype V] {ρ : G → V} (M : Merge Z ρ) (w : ℚ) :
    Z0 (trip a b D Z ρ) w (new Z ρ) = w * single a b D Z := by
  rw [Z0, μ_card, single]
  congr 2
  rw [← card_kept (Z := Z) fun g hg => hg.1]
  refine congrArg card (filter_congr fun t _ => ?_)
  rw [np_new_pos M]; exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩

omit [Fintype G] in
/-- An unblocked triple has no `a`-edge on the face. -/
lemma alt_of_kept (H : Pts a b c (Subgroup.closure {b, c})) (hZ : IsFace a c (Subgroup.closure {b, c}) Z)
    {e : G} (he : Kept a b (Subgroup.closure {b, c}) Z e) : Alt a b (gadget a c) a b e := by
  obtain ⟨h1, h2, h3⟩ := (kept_iff H).1 he
  have haE : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have hm : ∀ g : G, g ∈ Subgroup.closure ({a, c} : Set G) → ((g : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∈ Z ∧
      ((g * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ∈ Z := fun g hg =>
    ⟨(hZ _).2 ⟨g, hg, rfl⟩, (hZ _).2 ⟨g * a, Subgroup.mul_mem _ hg haE, rfl⟩⟩
  refine ⟨Or.inl ⟨rfl, rfl⟩, fun g hg => ?_⟩
  rw [gadget, ite_eq_right]
  intro hE
  obtain ⟨p1, p2⟩ := hm g hE
  rcases mem_hexa.1 hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 ⟨p1, p2⟩
  · rw [H.pb] at p1; exact h2 ⟨p1, p2⟩
  · rw [H.aa] at p2; exact h1 ⟨p2, p1⟩
  · rw [H.pb] at p1; rw [H.paba] at p2; exact h3 ⟨p1, p2⟩
  · rw [H.aa, H.pb] at p2; exact h2 ⟨p2, p1⟩
  · rw [H.pb] at p1; rw [← H.aba, H.aa, H.pb] at p2; exact h3 ⟨p2, p1⟩

/-- **Theorems 3 and 4** of `lovasz/FACE_OVERLAP.md`, the forest, for the face `⟨a, c⟩`. Replace the points of
the face by the `g` cycles that it leaves (`trip`). If (H1) with the bound `m`, (H2) and (H3) hold, `|U| + g` is odd,
where `U` is the set of the other points, and `g = 1` or there are enough triples with exactly one point in `Z`,
then some `(|U| + g - 1)/2` unblocked triples join all points and cycles, so they form a tree. -/
theorem forest_of_conditions [Fintype (Pt a b c (gadget a c))] (R : Rep0 a b c u)
    (hZ : IsFace a c (Subgroup.closure {b, c}) Z) (H : Pts a b c (Subgroup.closure {b, c}))
    (hd : 40 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) {m : ℚ} (hm0 : 0 ≤ m)
    (hm : m ≤ (nbrs a (Subgroup.closure {b, c})).ncard / 2 - 4) (h1 : ∀ p ∉ Z, (zeta a Z p : ℚ) ≤ m)
    (h2 : ∀ W : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)), Disjoint W Z →
      (nbrs a (Subgroup.closure {b, c})).ncard ≤ 3 * W.card →
      (nbrs a (Subgroup.closure {b, c})).ncard ≤ 3 * (W ∪ Z)ᶜ.card →
      11 * (nbrs a (Subgroup.closure {b, c})).ncard * unit a (Subgroup.closure {b, c}) ≤
        10 * meets a b (Subgroup.closure {b, c}) W (W ∪ Z)ᶜ)
    (h3 : ∃ g, Kept a b (Subgroup.closure {b, c}) Z g ∧ ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, q ∈ Z)
    (g : ℕ) (hg : Int.gcd (orderOf (a * c)) (u - 1) = g) (z n : ℚ)
    (hz : z = single a b (Subgroup.closure {b, c}) Z / unit a (Subgroup.closure {b, c}))
    (hn : n = (nbrs a (Subgroup.closure {b, c})).ncard / 2)
    (hgz : g = 1 ∨ g * n ≤ z ∧ 2 * n ^ 2 * g ≤ (g - 1) * (n - m) * z ∧ 4 * n ≤ z)
    (hodd : Odd (Zᶜ.card + g)) :
    ∃ S : Finset {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g},
      (∀ x y, joinS (trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c)) (S : Set _) x y) ∧
        2 * S.card + 1 = Zᶜ.card + g := by
  subst hz hn
  have M := merge_cyc R hZ
  have hP : (new Z (cyc a b c)).card = g := by rw [← hg]; exact R.card_cycles (mem_new_cyc R hZ)
  have hV := card_new M
  rw [hP, Nat.card_eq_fintype_card, ← card_add_card_compl Z] at hV
  have hV : Fintype.card (Pt a b c (gadget a c)) = Zᶜ.card + g := by omega
  rw [← hV] at hodd ⊢
  have hcut := strong_cut H M h2
  have hS := toSys H M hd hm0 hm h1 (fun W hW k1 k2 => (hcut W hW k1 k2).trans (by
    refine K_mono ?_ subset_rfl (compl_subset_compl.2 subset_union_left)
    have : (0 : ℚ) < unit a (Subgroup.closure ({b, c} : Set G)) := by
      exact_mod_cast unit_pos (a := a) (D := Subgroup.closure ({b, c} : Set G))
    positivity)) h3
  exact forest_or (M.trip_card H) hodd fun N =>
    no_normal hS (by
      rw [hP]
      refine hgz.imp id fun ⟨k1, k2, k3⟩ => ?_
      have e : Z0 (trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c))
          (1 / unit a (Subgroup.closure ({b, c} : Set G))) (new Z (cyc a b c)) =
          single a b (Subgroup.closure {b, c}) Z / unit a (Subgroup.closure {b, c}) := by
        rw [Z0_eq M]; ring
      refine equal_of hS (fun i hi k hk => alike R hZ H.gen hi hk) ?_ ?_ ?_ <;> rw [e] <;> try rw [hP]
      exacts [k1, k2, k3]) hcut N

/-- **Theorems 3 and 4** of `lovasz/FACE_OVERLAP.md` for the face `⟨a, c⟩`. `K = ⟨ac⟩ ∩ ⟨bc⟩` has `k`
elements, `(bc)^(m/k) = (ac)^u`, and no power of `ac` is of the form `(bc)^j c`. Let `Z` be the set of points
of the face, and let `d ≥ 40` be the number of neighbours of a point. If (H1) with the bound `m`, (H2) and
(H3) hold, and the face leaves only one cycle or there are enough triples with exactly one point in `Z`, there
is a Hamilton cycle. The number of cycles is `g = gcd(l, u - 1)` with `l = |ac|`. -/
theorem hamilton_of_conditions [DecidableEq G] (R : Rep0 a b c u)
    (hZ : IsFace a c (Subgroup.closure {b, c}) Z) (H : Pts a b c (Subgroup.closure {b, c}))
    (hv : Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)))) (hl : Even (orderOf (a * c)))
    (hd : 40 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) {m : ℚ} (hm0 : 0 ≤ m)
    (hm : m ≤ (nbrs a (Subgroup.closure {b, c})).ncard / 2 - 4) (h1 : ∀ p ∉ Z, (zeta a Z p : ℚ) ≤ m)
    (h2 : ∀ W : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)), Disjoint W Z →
      (nbrs a (Subgroup.closure {b, c})).ncard ≤ 3 * W.card →
      (nbrs a (Subgroup.closure {b, c})).ncard ≤ 3 * (W ∪ Z)ᶜ.card →
      11 * (nbrs a (Subgroup.closure {b, c})).ncard * unit a (Subgroup.closure {b, c}) ≤
        10 * meets a b (Subgroup.closure {b, c}) W (W ∪ Z)ᶜ)
    (h3 : ∃ g, Kept a b (Subgroup.closure {b, c}) Z g ∧ ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, q ∈ Z)
    (g : ℕ) (hg : Int.gcd (orderOf (a * c)) (u - 1) = g) (z n : ℚ)
    (hz : z = single a b (Subgroup.closure {b, c}) Z / unit a (Subgroup.closure {b, c}))
    (hn : n = (nbrs a (Subgroup.closure {b, c})).ncard / 2)
    (hgz : g = 1 ∨ g * n ≤ z ∧ 2 * n ^ 2 * g ≤ (g - 1) * (n - m) * z ∧ 4 * n ≤ z) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (Pt a b c (gadget a c)) := Fintype.ofFinite _
  have M := merge_cyc R hZ
  have hP : (new Z (cyc a b c)).card = g := by rw [← hg]; exact R.card_cycles (mem_new_cyc R hZ)
  have hV := card_add_card_compl Z
  rw [← Nat.card_eq_fintype_card] at hV
  have hZc := R.card_pts hZ
  have hpar := R.parity hl
  rw [hg, ← hZc, Nat.mul_div_cancel _ Rep0.kpos] at hpar
  have hodd : Odd (Zᶜ.card + g) := by
    obtain ⟨x, hx⟩ := hv
    obtain ⟨y, hy⟩ := hpar
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨t, ht⟩ := h
    omega
  obtain ⟨S, hS1, hS2⟩ := forest_of_conditions R hZ H hd hm0 hm h1 h2 h3 g hg z n hz hn hgz hodd
  have hS2 : 2 * S.card + 1 = Fintype.card (Pt a b c (gadget a c)) := by
    have h := card_new M
    rw [hP] at h
    omega
  obtain ⟨hv', -, -⟩ := gadget_edges R.I
  obtain ⟨col, hc1, -, hc2⟩ := switch_tree R.I H.braid hv'
    (fun t : {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g} => t.1) (fun _ => a) (fun _ => b)
    (fun t => alt_of_kept H hZ t.2) S ⟨hS2, fun Q hQ p q => by
      have key : ∀ x y, joinS (trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c)) (S : Set _) x y → Q x y := by
        intro x y h
        induction h with
        | rel x y h =>
          obtain ⟨t, ht, hx, hy⟩ := h
          obtain ⟨q1, q2⟩ := hQ t ht
          have hall : ∀ x ∈ trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c) t, Q (cyc a b c t.1) x := by
            intro x hx
            simp only [trip, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            exacts [Q.refl _, q1, q2]
          exact Q.trans (Q.symm (hall x hx)) (hall y hy)
        | refl x => exact Q.refl x
        | symm x y _ ih => exact Q.symm ih
        | trans x y z _ _ ih ih' => exact Q.trans ih ih'
      exact key p q (hS1 p q)⟩
  exact R.I.hamiltonian hc1 fun g => hc2 1 g

end FaceOverlap
#print axioms FaceOverlap.hamilton_of_conditions
