import EvenAll.Sheet

/-! A sheet is cut by many triples if there are at least 210 points with one vertex: at each such
point, of a triple and its image under `κ` at least one is cut. -/

namespace EvenAll

universe u

open Finset HardCase Explode
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

/-- The triples at a vertex with one vertex over its point. -/
lemma deg_one (E : Dbl σ w τ π κ kT) (S : SysX σ w n u) {x : V'} (hx : w (π x) = 1) :
    (univ.filter fun t => x ∈ τ t).card = u * n := by
  have h1 := E.deg S.card3 S.w12 x
  have h2 := S.deg (π x)
  rw [hx] at h1 h2
  simp only [one_mul, Nat.sub_self, mul_zero, add_zero, mul_one] at h1 h2
  omega

/-- Two different vertices share at most `2u` triples if one of them is alone over its point. -/
lemma cod_one (E : Dbl σ w τ π κ kT) (S : SysX σ w n u) {x y : V'} (hx : w (π x) = 1) (hxy : y ≠ x) :
    (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 2 * u := by
  have hne : π x ≠ π y := fun h => hxy (E.one x y hx h)
  refine le_trans (card_le_card fun t ht => ?_) ((S.cod _ _ hne).trans ?_)
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    rw [mem_filter, E.im]
    exact ⟨mem_univ _, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
  · rw [hx, one_mul, mul_comm]
    rcases S.w12 (π y) with h | h <;> rw [h]; omega

/-- **Sheets with many single points.** -/
lemma sheet_outer (E : Dbl σ w τ π κ kT) (S : SysX σ w n u) (A : Finset V')
    (h1 : 100 * (out π A).card < n) (h2 : 100 * (out π Aᶜ).card < n)
    (ho : 210 ≤ (univ.filter fun W => w W = 1).card) : u * (100 * n) ≤ cutc τ A := by
  have hw := S.w12
  set bad := out π A ∪ out π Aᶜ with hbad
  have hb : 100 * bad.card < 2 * n := by
    have := card_union_le (out π A) (out π Aᶜ); rw [hbad]; omega
  have hbk : ∀ y, κ y ∈ bad ↔ y ∈ bad := fun y => by
    simp only [hbad, mem_union, out_kappa E]
  set O := univ.filter fun x : V' => w (π x) = 1 with hOdef
  have hO : O.card = (univ.filter fun W => w W = 1).card := by
    rw [hOdef, card_filter_fib E hw (fun W => w W = 1), card_eq_sum_ones]
    exact sum_congr rfl fun W hW => (mem_filter.1 hW).2
  have hOb : ∀ x ∈ O, x ∈ bad := fun x hx => by
    rw [hbad, mem_union]; exact one_bad E (mem_filter.1 hx).2 A
  let Sx : V' → Finset T := fun x => univ.filter fun t => x ∈ τ t ∧ ∀ y ∈ τ t, y ≠ x → y ∉ bad
  let Cx : V' → Finset T := fun x =>
    (Sx x).filter fun t => (∃ y ∈ τ t, y ∈ A) ∧ ∃ y ∈ τ t, y ∉ A
  -- most triples at `x` are in `Sx x`
  have deg : ∀ x ∈ O, u * n ≤ (Sx x).card + 2 * u * bad.card := by
    intro x hx
    have hx1 := (mem_filter.1 hx).2
    rw [← deg_one E S hx1]
    have hsub : (univ.filter fun t => x ∈ τ t) ⊆
        Sx x ∪ bad.biUnion fun y => (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).filter fun _ => y ≠ x := by
      intro t ht
      have htx := (mem_filter.1 ht).2
      by_cases h : ∀ y ∈ τ t, y ≠ x → y ∉ bad
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, htx, h⟩)
      · push Not at h
        obtain ⟨y, hy, hyx, hyb⟩ := h
        exact mem_union_right _ (mem_biUnion.2 ⟨y, hyb, mem_filter.2
          ⟨mem_filter.2 ⟨mem_univ _, htx, hy⟩, hyx⟩⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ?_
    refine le_trans (sum_le_sum (g := fun _ => 2 * u) fun y _ => ?_) (by rw [sum_const, smul_eq_mul]; ring_nf; rfl)
    by_cases hyx : y = x
    · simp [hyx]
    · rw [filter_true_of_mem fun _ _ => hyx]
      exact cod_one E S hx1 hyx
  -- of `t` and `kT t` at least one is cut
  have half : ∀ x ∈ O, (Sx x).card ≤ 2 * (Cx x).card := by
    intro x hx
    have hx1 := (mem_filter.1 hx).2
    have hkx : κ x = x := E.one x (κ x) hx1 (E.pk x).symm
    have hsplit : (Cx x).card + ((Sx x).filter fun t =>
        ¬ ((∃ y ∈ τ t, y ∈ A) ∧ ∃ y ∈ τ t, y ∉ A)).card = (Sx x).card :=
      card_filter_add_card_filter_not (s := Sx x) (fun t => (∃ y ∈ τ t, y ∈ A) ∧ ∃ y ∈ τ t, y ∉ A)
    have hle : ((Sx x).filter fun t => ¬ ((∃ y ∈ τ t, y ∈ A) ∧ ∃ y ∈ τ t, y ∉ A)).card ≤
        (Cx x).card := by
      refine card_le_card_of_injOn kT (fun t ht => ?_) E.inj.injOn
      obtain ⟨ht1, hcut⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨-, htx, hgood⟩ := mem_filter.1 ht1
      have hk : ∀ z, z ∈ τ (kT t) ↔ ∃ y ∈ τ t, κ y = z := fun z => by rw [E.tk, mem_image]
      -- another vertex of `t`
      obtain ⟨y, hy, hyx⟩ : ∃ y ∈ τ t, y ≠ x := by
        by_contra h
        push Not at h
        have : τ t ⊆ {x} := fun y hy => mem_singleton.2 (h y hy)
        have := card_le_card this
        rw [Dbl.card3 E S.card3, card_singleton] at this
        omega
      have hyb := hgood y hy hyx
      rw [hbad, mem_union, not_or] at hyb
      obtain ⟨-, hyA⟩ := good E hw hyb.1 hyb.2
      have hxk : x ∈ τ (kT t) := (hk x).2 ⟨x, htx, hkx⟩
      have hyk : κ y ∈ τ (kT t) := (hk _).2 ⟨y, hy, rfl⟩
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hxk, fun z hz hzx => ?_⟩, ?_⟩
      · obtain ⟨z', hz', rfl⟩ := (hk z).1 hz
        rw [hbk]
        refine hgood z' hz' fun h => hzx ?_
        rw [h, hkx]
      · push Not at hcut
        by_cases hxA : x ∈ A
        · have hyA' : y ∈ A := hcut ⟨x, htx, hxA⟩ y hy
          exact ⟨⟨x, hxk, hxA⟩, κ y, hyk, hyA.1 hyA'⟩
        · have hyA' : y ∉ A := fun h => hxA (hcut ⟨y, hy, h⟩ x htx)
          exact ⟨⟨κ y, hyk, not_not.1 (fun h => hyA' (hyA.2 h))⟩, x, hxk, hxA⟩
    omega
  -- the sets `Cx x` are disjoint
  have disj : (O : Set V').PairwiseDisjoint Cx := by
    intro x hx x' hx' hne
    refine disjoint_left.2 fun t h h' => ?_
    have hg := (mem_filter.1 (mem_filter.1 h).1).2.2
    have hx'' := (mem_filter.1 (mem_filter.1 h').1).2.1
    exact hg x' hx'' (Ne.symm hne) (hOb x' hx')
  have sub : O.biUnion Cx ⊆ univ.filter fun t => (∃ y ∈ τ t, y ∈ A) ∧ ∃ y ∈ τ t, y ∉ A := by
    intro t ht
    obtain ⟨x, -, hx⟩ := mem_biUnion.1 ht
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  have hsum : ∑ x ∈ O, (Cx x).card ≤ cutc τ A := by
    rw [← card_biUnion disj]; exact card_le_card sub
  have each : ∀ x ∈ O, 24 * (u * n) ≤ 50 * (Cx x).card := by
    intro x hx
    have h3 := deg x hx
    have h4 := half x hx
    have h5 : 100 * (2 * u * bad.card) ≤ 4 * (u * n) := by
      have : 100 * bad.card ≤ 2 * n := hb.le
      calc 100 * (2 * u * bad.card) = 2 * u * (100 * bad.card) := by ring
        _ ≤ 2 * u * (2 * n) := Nat.mul_le_mul_left _ this
        _ = 4 * (u * n) := by ring
    omega
  have hsum2 : O.card * (24 * (u * n)) ≤ 50 * cutc τ A := by
    rw [← smul_eq_mul, ← sum_const]
    calc ∑ _ ∈ O, 24 * (u * n) ≤ ∑ x ∈ O, 50 * (Cx x).card := sum_le_sum each
      _ = 50 * ∑ x ∈ O, (Cx x).card := by rw [mul_sum]
      _ ≤ 50 * cutc τ A := Nat.mul_le_mul_left _ hsum
  have : 210 * (24 * (u * n)) ≤ O.card * (24 * (u * n)) := Nat.mul_le_mul_right _ (hO ▸ ho)
  have e : u * (100 * n) = 100 * (u * n) := by ring
  omega

end EvenAll
