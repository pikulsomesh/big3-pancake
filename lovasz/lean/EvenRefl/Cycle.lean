import EvenRefl.Combine
import EvenRefl.Choice
import Reflection.Main

/-! From a choice of places in `G/K₀` to a 2-factor of `G` with one cycle. -/

namespace EvenRefl

open HardCase PathTheorem CoreLoop OddOrders Finset
open OddOverlap (Ker pull pull_map pull_iff pull_valid pull_down pull_same pull_circle map_hexagon Circle)
open TheoremD hiding Good Good.const Good.connected
open Reflection (mem_of_map)
open ShortChains (Common)
open Explode (ex ex_valid one_mem_tri mk_iff)
open EvenOverlap (odd_cycles_explode)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}

section
variable (hπ : Function.Surjective π) (hK : π.ker ≤ D)
include hπ hK

/-- The points of `G` and of `G/K₀` are the same. -/
lemma exists_points : ∃ φ : G ⧸ D ≃ Q ⧸ D.map π, ∀ x : G, φ (x : G ⧸ D) = (π x : Q ⧸ D.map π) := by
  have hiff : ∀ x y : G, ((x : G ⧸ D) = y ↔ (π x : Q ⧸ D.map π) = π y) := fun x y => by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨Subgroup.mem_map_of_mem π, mem_of_map hK⟩
  let φ : G ⧸ D → Q ⧸ D.map π :=
    Quotient.lift (fun x : G => (π x : Q ⧸ D.map π)) fun x y h =>
      (hiff x y).1 (QuotientGroup.eq.2 (QuotientGroup.leftRel_apply.1 h))
  have φm : ∀ x : G, φ (x : G ⧸ D) = (π x : Q ⧸ D.map π) := fun _ => rfl
  refine ⟨Equiv.ofBijective φ ⟨fun p q h => ?_, fun p => ?_⟩, φm⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hiff x y).2 h
  · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨x, rfl⟩ := hπ q
    exact ⟨(x : G ⧸ D), rfl⟩

lemma outer_iff (x : G) : Outer a D (x : G ⧸ D) ↔ Outer (π a) (D.map π) (π x : Q ⧸ D.map π) := by
  obtain ⟨φ, hφ⟩ := exists_points hπ hK
  have h1 : ∀ x y : G, ((x : G ⧸ D) = y ↔ (π x : Q ⧸ D.map π) = π y) := fun x y => by
    rw [← hφ, ← hφ, φ.apply_eq_iff_eq]
  have h2 : ((1 : Q) : Q ⧸ D.map π) = (π 1 : Q) := by rw [map_one]
  unfold Outer
  rw [h2, Ne, Ne, h1 x 1]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨y, h3, h4⟩
    exact ⟨π y, (h1 _ _).1 h3, by rw [← map_mul]; exact (h1 _ _).1 h4⟩
  · rintro ⟨q, h3, h4⟩
    obtain ⟨y, rfl⟩ := hπ q
    rw [← map_mul] at h4
    exact ⟨y, (h1 _ _).2 h3, (h1 _ _).2 h4⟩

omit hπ in
/-- The exploded 2-factor of `G` is the preimage of the one of `G/K₀`. -/
lemma ex_pull (H : Pts a b c D) (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c)) :
    pull π a b c (ex (π a) (π b) (π c) (D.map π)) = ex a b c D := by
  have h1 : ∀ x : G, π x ∈ D.map π ↔ x ∈ D := fun x =>
    ⟨mem_of_map hK, Subgroup.mem_map_of_mem π⟩
  funext x
  have h2 : ((1 : Q) : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) (π x) ↔
      ((1 : G) : G ⧸ D) ∈ tri a b D x := by
    rw [one_mem_tri H, one_mem_tri Hq]
    simp only [← map_mul, h1]
  unfold pull ex
  by_cases q1 : x ∈ D
  · simp only [(h1 x).2 q1, q1, ite_true, Iq.ac.symm, Iq.bc.symm, ite_false]
  · have q1' : ¬ π x ∈ D.map π := fun h => q1 ((h1 x).1 h)
    by_cases q2 : ((1 : G) : G ⧸ D) ∈ tri a b D x
    · simp only [q1', q1, ite_false, h2.2 q2, q2, ite_true, Iq.ab.symm]
    · have q2' : ¬ ((1 : Q) : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) (π x) := fun h => q2 (h2.1 h)
      simp only [q1', q1, ite_false, q2', q2, ite_true]

end

lemma outer_circle (H : Pts a b c D) {x : G} (h : Outer a D (x : G ⧸ D)) : Circle a D (ex a b c D) x := by
  intro d hd
  have h0 : ((x * d : G) : G ⧸ D) = x := QuotientGroup.mk_mul_of_mem _ hd
  have h1 : x * d ∉ D := fun h1 => h.1 (by rw [← h0]; exact (mk_iff.2 h1).symm)
  have h2 : ((1 : G) : G ⧸ D) ∉ tri a b D (x * d) := by
    rw [one_mem_tri H]
    rintro (h2 | h2 | h2)
    · exact h1 h2
    · exact h.2 ⟨x * d * a, (mk_iff.2 h2).symm, by rw [H.aa, h0]⟩
    · exact h.2 ⟨x * d * b * a, (mk_iff.2 h2).symm, by
        rw [H.aa, QuotientGroup.mk_mul_of_mem _ H.b_mem, h0]⟩
  unfold ex
  rw [ite_eq_right h1, ite_eq_right h2]

variable {χ : G →* ℤˣ} {χq : Q →* ℤˣ} {r : Q} {m n N J : ℕ}

theorem one_cycle_refl [Fintype G] [Fintype Q] (O : RotN a b c m) (H : Pts a b c D) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hπ : Function.Surjective π) (hker : π.ker = Ker b c m) (hK : π.ker ≤ D)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
    (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    (E : Fl (π a) (π b) (π c) (D.map π) χq r n)
    (hv : Even (Nat.card (G ⧸ D))) (he : Even (orderOf (c * b)))
    (hD : Nat.card (D.map π) = 2 * orderOf (π c * π b)) (hJ : Common (π a) (D.map π) J)
    (hJm : 10 ^ 6 * J ≤ orderOf (π c * π b)) (hm0 : 10 ^ 6 ≤ orderOf (π c * π b))
    (hN : N = min n (orderOf (π c * π b) - n)) {f : Slot → Q}
    (hf : Chosen (π a) (π b) (π c) (D.map π) r n N f) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨φ, hφ⟩ := exists_points (D := D) hπ hK
  have hO := outer_iff (a := a) hπ hK
  have hcol := ex_pull hK H Hq Iq
  have vq := ex_valid Hq
  obtain ⟨f1, f2, f3⟩ := hf
  have hn0 := E.n0
  have hnm := E.nm
  have N0 : 0 < N := by omega
  -- the cycles of the slots
  let cl : Bool × ℕ → (fac (π a) (π b) (π c) (ex (π a) (π b) (π c) (D.map π))).ConnectedComponent :=
    fun o => SimpleGraph.connectedComponentMk _ (base (π a) (π b) (π c) n o.1 o.2)
  have hcl : ∀ o : Slot, o ∈ slots N → Re (π a) (π b) (π c) (D.map π)
      (base (π a) (π b) (π c) n o.1 o.2.1) (f o) := fun o ho => by
    obtain ⟨k, j, h0, h1, -, -, h2⟩ := f1 o ho
    rw [h2]
    exact (base_mod Hq Iq ya yb yc E o.1 (by omega) _ _).trans (place_base Hq Iq ya yb yc E h0 h1)
  let B : Finset (Bool × ℕ) := univ ×ˢ range N
  have hB : ∀ o, o ∈ B ↔ o.2 < N := fun o => by simp [B]
  have hcan : ∀ z, ∃ o, (∃ o' ∈ B, cl o' = z) → o ∈ B ∧ cl o = z := fun z => by
    by_cases h : ∃ o' ∈ B, cl o' = z
    · obtain ⟨o, h⟩ := h; exact ⟨o, fun _ => h⟩
    · exact ⟨(false, 0), fun h' => absurd h' h⟩
  choose can hcan using hcan
  let I₀ := B.image fun o => can (cl o)
  have hI : ∀ o ∈ I₀, o ∈ B := fun o ho => by
    obtain ⟨o', h, rfl⟩ := mem_image.1 ho; exact (hcan _ ⟨o', h, rfl⟩).1
  have hIu : ∀ o ∈ I₀, ∀ o' ∈ I₀, cl o = cl o' → o = o' := fun o ho o' ho' h => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 ho
    obtain ⟨p', hp', rfl⟩ := mem_image.1 ho'
    rw [(hcan _ ⟨p, hp, rfl⟩).2, (hcan _ ⟨p', hp', rfl⟩).2] at h
    rw [h]
  have hIc : ∀ o ∈ B, ∃ o' ∈ I₀, cl o' = cl o := fun o ho =>
    ⟨_, mem_image_of_mem _ ho, (hcan _ ⟨o, ho, rfl⟩).2⟩
  -- lifts
  obtain ⟨l, hl⟩ := hπ.hasRightInverse
  let sl : Bool × ℕ → Bool → Slot := fun o σ => (o.1, o.2, σ)
  have hsl : ∀ o ∈ I₀, ∀ σ, sl o σ ∈ slots N := fun o ho σ => mem_slots.2 ((hB o).1 (hI o ho))
  let T : Finset G := I₀.image fun o => l (f (sl o false))
  have hTi : ∀ e, ∃ o, e ∈ T → o ∈ I₀ ∧ l (f (sl o false)) = e := fun e => by
    by_cases h : e ∈ T
    · obtain ⟨o, h⟩ := mem_image.1 h; exact ⟨o, fun _ => h⟩
    · exact ⟨(false, 0), fun h' => absurd h' h⟩
  choose ix hix using hTi
  let F : Bool → G → G := fun σ e => if σ then l (f (sl (ix e) true)) else e
  have hF : ∀ e ∈ T, ∀ σ, π (F σ e) = f (sl (ix e) σ) := fun e he σ => by
    cases σ
    · simp only [F, Bool.false_eq_true, ite_false]
      conv_lhs => rw [← (hix e he).2]
      exact hl _
    · simp only [F, ite_true]; exact hl _
  have hixi : ∀ e ∈ T, ∀ e' ∈ T, ix e = ix e' → e = e' := fun e he e' he' h => by
    rw [← (hix e he).2, ← (hix e' he').2, h]
  have hnb : ∀ e ∈ T, ∀ σ s, φ (nb a b (F σ e) s : G) =
      (nb (π a) (π b) (f (sl (ix e) σ)) s : Q) := fun e he σ s => by
    rw [hφ, ← hF e he σ]
    congr 1
    cases s <;> simp [nb]
  have hsep : ∀ e ∈ T, ∀ e' ∈ T, ∀ σ σ' s s',
      ((nb (π a) (π b) (f (sl (ix e) σ)) s : Q) : Q ⧸ D.map π) = (nb (π a) (π b) (f (sl (ix e') σ')) s' : Q) →
        e = e' ∧ σ = σ' ∧ s = s' := fun e he e' he' σ σ' s s' h => by
    obtain ⟨h1, h2⟩ := f2 _ (hsl _ (hix e he).1 σ) _ (hsl _ (hix e' he').1 σ') s s' h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    obtain ⟨h4, h5⟩ := Prod.mk.inj h4
    exact ⟨hixi e he e' he' (Prod.ext h3 h4), h5, h2⟩
  have hou : ∀ e ∈ T, ∀ σ s, Outer (π a) (D.map π) (nb (π a) (π b) (f (sl (ix e) σ)) s : Q) :=
    fun e he σ s => by
      obtain ⟨k, j, h0, h1, h2, h3, h4⟩ := f1 _ (hsl _ (hix e he).1 σ)
      rw [h4]
      exact place_outer Hq ya yb yc E h0 h1 h2 h3 s
  have hclT : ∀ e ∈ T, ∀ σ, Re (π a) (π b) (π c) (D.map π)
      (base (π a) (π b) (π c) n (ix e).1 (ix e).2) (π (F σ e)) := fun e he σ => by
    rw [hF e he]; exact hcl _ (hsl _ (hix e he).1 σ)
  have hTc : T.card ≤ 2 * N := by
    refine card_image_le.trans (card_image_le.trans ?_)
    simp [B]
  have hF0 : ∀ e, F false e = e := fun e => by simp [F]
  have TN : T.Nonempty := by
    obtain ⟨o, ho, -⟩ := hIc (false, 0) ((hB _).2 N0)
    exact ⟨_, mem_image_of_mem _ ho⟩
  have hker' : ∀ κ, κ ∈ Ker b c m ↔ π κ = 1 := fun κ => by rw [← hker, MonoidHom.mem_ker]
  refine one_cycle_of_slots O H I (ex_valid H) xb xc (fun κ hκ x => ?_) (Out := Outer a D)
    (fun x hx => outer_circle H hx) ?_ (T := T) (f := F) hF0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hcol]; exact OddOverlap.pull_ker ((hker' κ).1 hκ) x
  · obtain ⟨e, he⟩ := TN
    refine ⟨_, (hO (nb a b (F false e) false)).2 ?_⟩
    rw [← hφ, hnb e he]; exact hou e he _ _
  · intro e he σ x hx
    rw [← hcol, pull_iff Iq vq I (by simp)]
    have h1 := map_hexagon (π := π) hx
    rw [hF e he] at h1
    obtain ⟨k, j, h0, h2, -, -, h4⟩ := f1 _ (hsl _ (hix e he).1 σ)
    rw [h4] at h1
    exact place_untouched Hq ya yb yc E h0 h2 _ h1
  · intro e he h
    have h1 := (hO e).1 h
    have h2 := hF e he false
    rw [hF0] at h2
    obtain ⟨k, j, -, -, -, -, h4⟩ := f1 _ (hsl _ (hix e he).1 false)
    rw [h2, h4, place_point Hq ya yb yc E] at h1
    exact h1.2 (nb_S Hq ya yb yc E _)
  · intro e he σ s
    rw [hO, ← hφ, hnb e he]; exact hou e he σ s
  · intro e he
    obtain ⟨κ, h1, h2⟩ := pull_same Iq vq I (x := F true e) (y := e)
      ((hclT e he true).symm.trans (by have := hclT e he false; rwa [hF0] at this))
    rw [hcol] at h2
    exact ⟨κ, by rwa [← hker], h2⟩
  · intro x hx
    rw [hO] at hx
    obtain ⟨t, i, h1⟩ := cover Hq Iq ya yb yc E hx
    have hN' : (0 : ℤ) < N := by exact_mod_cast N0
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i hN'.ne')
    have hk' := Int.emod_lt_of_pos i hN'
    have h2 := base_mod Hq Iq ya yb yc E t (N := N) (by omega) (i % N) (i / N)
    rw [Int.emod_add_mul_ediv, hk] at h2
    obtain ⟨o, ho, h3⟩ := hIc (t, k) ((hB _).2 (by simp only; omega))
    have he : l (f (sl o false)) ∈ T := mem_image_of_mem _ ho
    have h4 : Re (π a) (π b) (π c) (D.map π) (base (π a) (π b) (π c) n o.1 o.2) (f (sl o false)) :=
      hcl _ (hsl o ho false)
    have h5 := (SimpleGraph.ConnectedComponent.eq.1 h3).symm
    obtain ⟨κ, h6, h7⟩ := pull_same Iq vq I (x := l (f (sl o false))) (y := x)
      (by rw [hl (f (sl o false))]; exact h4.symm.trans (h5.symm.trans (h2.trans h1)))
    rw [hcol] at h7
    exact ⟨_, he, κ, by rwa [← hker], h7⟩
  · intro e he e' he' κ hκ h
    rw [← hcol] at h
    have h1 := pull_down Iq vq h
    rw [map_mul, (hker' κ).1 hκ, one_mul] at h1
    have h2 := hclT e he false
    have h3 := hclT e' he' false
    rw [hF0] at h2 h3
    exact hixi e he e' he' (hIu _ (hix e he).1 _ (hix e' he').1
      (SimpleGraph.ConnectedComponent.eq.2 (h2.trans (h1.trans h3.symm))))
  · intro e he e' he' σ σ' s s' h
    have h1 := congrArg φ h
    rw [hnb e he, hnb e' he'] at h1
    exact hsep e he e' he' _ _ _ _ h1
  · exact odd_cycles_explode H I xa xb xc he hv
  · intro R hR hodd
    have cO : Nat.card {p // Outer a D p} = Nat.card {p // Outer (π a) (D.map π) p} :=
      Nat.card_congr (φ.subtypeEquiv fun p => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
        rw [hφ]; exact hO x)
    have hRT : ∀ t ∈ R, t.1 ∈ T := fun t ht => (mem_product.1 (hR ht)).1
    obtain ⟨S, s1, s2, s3⟩ := tree_pairs Hq E hD hJ hJm hm0 R
      (fun t s => ((nb (π a) (π b) (f (sl (ix t.1) t.2)) s : Q) : Q ⧸ D.map π))
      (fun t ht s => hou t.1 (hRT t ht) t.2 s)
      (fun t ht t' ht' s s' h => by
        obtain ⟨h1, h2, h3⟩ := hsep _ (hRT t ht) _ (hRT t' ht') _ _ _ _ h
        exact ⟨Prod.ext h1 h2, h3⟩)
      (by
        have := card_le_card hR
        rw [card_product, card_univ, Fintype.card_bool] at this
        omega)
      (fun p _ => by
        refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ (Set.toFinite _))) (f3 p)
        rintro q ⟨h1, t, ht, s, h2⟩
        exact ⟨h1, _, hsl _ (hix _ (hRT t ht)).1 t.2, s, h2⟩)
      (by rwa [cO] at hodd)
    have li : Function.Injective l := hl.injective
    refine ⟨S.image l, fun e he p hp => ?_, by rw [card_image_of_injective _ li, cO]; exact s2,
      fun Z h1 h2 p q hp hq => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 he
      have key : ∀ y : G, ((π y : Q) : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) g → Outer a D (y : G ⧸ D) :=
        fun y hy => (hO y).2 (s1 g hg _ hy)
      simp only [tri, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact key _ (by rw [hl g]; simp [tri])
      · exact key _ (by rw [map_mul, hl g]; simp [tri])
      · exact key _ (by rw [map_mul, map_mul, hl g]; simp [tri])
    · have hs : ∀ x : G, φ.symm (π x : Q ⧸ D.map π) = (x : G ⧸ D) := fun x => by
        rw [← hφ, φ.symm_apply_apply]
      have h3 := s3 (Z.comap φ.symm) (fun g hg => by
        have h4 := h1 (l g) (mem_image_of_mem _ hg)
        simp only [Setoid.comap_rel]
        rw [← hs, ← hs, ← hs, map_mul, map_mul, map_mul, hl g] at h4
        exact h4) (fun t ht => by
        have h4 := h2 t ht
        simp only [Setoid.comap_rel]
        rw [← hnb _ (hRT t ht), ← hnb _ (hRT t ht), φ.symm_apply_apply, φ.symm_apply_apply]
        exact h4)
      have h5 : ∀ p, Outer a D p → Outer (π a) (D.map π) (φ p) := fun p hp => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
        have := (hO x).1 hp
        rwa [← hφ] at this
      have := h3 (φ p) (φ q) (h5 p hp) (h5 q hq)
      simpa only [Setoid.comap_rel, φ.symm_apply_apply] using this

end EvenRefl
