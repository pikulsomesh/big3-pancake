import ReflLiftAb.Twice

/-! Joining the cycles of the 2-factor of `Twice`. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift CoreLoop Classical PathTheorem
open TheoremD hiding Good Good.const Good.connected

universe u v

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

namespace Tw
variable {G : Type u} [Group G] {a b c u : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- the points of the walk -/
def PP (a u : G) (D : Subgroup G) : Set (G ⧸ D) := {p | ∃ n : ℤ, p = (u ^ n : G) ∨ p = (u ^ n * a : G)}

variable (T : Tw a b c D u χ)
include T

lemma uba (n : ℤ) : ((u ^ n * b * a : G) : G ⧸ D) = (u ^ (n + 1) : G) := by
  rw [← T.pc (u ^ (n + 1)), T.up', T.H.paba]

/-- the three corners are on the walk -/
lemma bad {x : G} (h : cl a b c u x ≠ a) : (x : G ⧸ D) ∈ PP a u D ∧ ((x * a : G) : G ⧸ D) ∈ PP a u D ∧
    ((x * b * a : G) : G ⧸ D) ∈ PP a u D := by
  have h1 : (∃ n : ℤ, x = u ^ n * a ∨ x = u ^ n * a * b) ∨ ∃ n : ℤ, x = u ^ n ∨ x = u ^ n * c := by
    by_contra h'
    push Not at h'
    exact h (cl3 (by push Not; exact h'.1) (by push Not; exact h'.2))
  rcases h1 with ⟨n, rfl | rfl⟩ | ⟨n, rfl | rfl⟩
  · refine ⟨⟨n, Or.inr rfl⟩, ⟨n, Or.inl (by rw [T.H.aa])⟩, ⟨n + 1, Or.inl ?_⟩⟩
    rw [T.H.paba, T.uba]
  · refine ⟨⟨n, Or.inr (T.H.pb _)⟩, ⟨n + 1, Or.inl ?_⟩, ⟨n, Or.inl ?_⟩⟩
    · rw [T.H.paba, T.uba]
    · rw [T.H.bb, T.H.aa]
  · exact ⟨⟨n, Or.inl rfl⟩, ⟨n, Or.inr rfl⟩, ⟨n + 1, Or.inl (T.uba n)⟩⟩
  · refine ⟨⟨n, Or.inl (T.pc _)⟩, ⟨n - 1, Or.inr ?_⟩, ⟨n - 1, Or.inl ?_⟩⟩
    · rw [T.down', T.H.aa, T.H.pb]
    · rw [T.down', T.H.aba, T.H.bb, T.H.aa, T.H.pb]

/-- a hexagon with a corner outside the walk is not touched -/
lemma hex_free {e : G} (h : ¬ ((e : G ⧸ D) ∈ PP a u D ∧ ((e * a : G) : G ⧸ D) ∈ PP a u D ∧ ((e * b * a : G) : G ⧸ D) ∈ PP a u D)) :
    ∀ x ∈ hexagon a b e, cl a b c u x = a := by
  intro x hx
  by_contra hne
  obtain ⟨h1, h2, h3⟩ := T.bad hne
  refine h ?_
  rcases mem_hexagon.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨h1, h2, h3⟩
  · rw [T.H.pb] at h1; rw [T.H.bb] at h3; exact ⟨h1, h3, h2⟩
  · rw [T.H.aa] at h2; rw [T.H.paba] at h3; exact ⟨h2, h1, h3⟩
  · rw [T.H.pb] at h1; rw [T.H.paba] at h2; rw [T.H.bb, T.H.aa] at h3; exact ⟨h3, h1, h2⟩
  · rw [T.H.aa, T.H.pb] at h2; rw [T.H.aba, T.H.bb, T.H.pb] at h3; exact ⟨h2, h3, h1⟩
  · rw [T.H.pb] at h1; rw [T.H.aba, T.H.bb, T.H.pb] at h2; rw [T.H.bb, T.H.aa, T.H.pb] at h3; exact ⟨h3, h2, h1⟩

/-- other points lie on one cycle each -/
lemma reO {d : G} (hd : d ∈ D) : ∀ {x : G}, (x : G ⧸ D) ∉ PP a u D → Re a b c u x (x * d) := by
  have hd' := hd
  rw [T.D_eq] at hd
  have hcl : ∀ {x : G}, (x : G ⧸ D) ∉ PP a u D → cl a b c u x = a := fun hx => by
    by_contra h; exact hx (T.bad h).1
  have sD : ∀ {d : G}, d ∈ Subgroup.closure {b, c} → d ∈ D := fun h => by rw [T.D_eq]; exact h
  clear hd'
  induction hd using Subgroup.closure_induction with
  | mem d hd =>
    intro x hx
    rcases hd with rfl | rfl
    · exact T.sb (by rw [hcl hx]; exact T.I.ab)
    · exact T.sc (by rw [hcl hx]; exact T.I.ac)
  | one => intro x _; rw [mul_one]
  | mul d e hd he h1 h2 =>
    intro x hx
    rw [← mul_assoc]
    exact (h1 hx).trans (h2 (by rwa [QuotientGroup.mk_mul_of_mem _ (sD hd)]))
  | inv d hd h1 =>
    intro x hx
    have := h1 (x := x * d⁻¹) (by rwa [QuotientGroup.mk_mul_of_mem _ (D.inv_mem (sD hd))])
    rw [inv_mul_cancel_right] at this
    exact this.symm

lemma stay {x y : G} (h : Re a b c u x y) : ((x : G ⧸ D) ∈ PP a u D ↔ (y : G ⧸ D) ∈ PP a u D) ∧
    ((x : G ⧸ D) ∉ PP a u D → (x : G ⧸ D) = y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨Iff.rfl, fun _ => rfl⟩
  | @cons x z y hadj _ ih =>
    obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff hadj
    have key : ((x : G ⧸ D) ∈ PP a u D ↔ ((x * s : G) : G ⧸ D) ∈ PP a u D) ∧
        ((x : G ⧸ D) ∉ PP a u D → (x : G ⧸ D) = (x * s : G)) := by
      rcases hs with rfl | rfl | rfl
      · have k1 := T.bad h1.symm
        have k2 := T.bad h2.symm
        exact ⟨iff_of_true k1.1 k2.1, fun h => absurd k1.1 h⟩
      · rw [T.H.pb]; exact ⟨Iff.rfl, fun _ => rfl⟩
      · rw [T.pc]; exact ⟨Iff.rfl, fun _ => rfl⟩
    exact ⟨key.1.trans ih.1, fun h => (key.2 h).trans (ih.2 fun h' => h (key.1.2 h'))⟩

lemma fixz (j : ℤ) : a * (u * u) ^ j * a ∈ D := by
  have := D.zpow_mem T.fix j
  rwa [show a * (u * u) * a = a * (u * u) * a⁻¹ by rw [inv_eq_of_mul_eq_one_left T.I.a2], conj_zpow,
    inv_eq_of_mul_eq_one_left T.I.a2] at this

omit T in
lemma uu (j : ℤ) : (u * u) ^ j = u ^ (2 * j) := by rw [← pow_two, ← zpow_natCast, ← zpow_mul]; rfl

lemma pt_a (n : ℤ) : ((u ^ n * a : G) : G ⧸ D) = (a : G) ∨ ((u ^ n * a : G) : G ⧸ D) = (u * a : G) := by
  rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
  · left
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc, inv_eq_of_mul_eq_one_left T.I.a2, ← uu]; exact T.fixz j
  · right
    rw [eq_comm, QuotientGroup.eq, show (u * a)⁻¹ * (u ^ (2 * j + 1) * a) = a⁻¹ * (u⁻¹ * u ^ (2 * j + 1)) * a by group,
      inv_eq_of_mul_eq_one_left T.I.a2, show u⁻¹ * u ^ (2 * j + 1) = (u * u) ^ j by rw [uu]; group]
    exact T.fixz j

/-- **Merging.** The number of cycles on the walk is odd, `2e + 1`. They are joined by `2e` triples with one new point each,
`e` of them at translates of `aD` and `e` at translates of `uaD`. So a tree for the walk together with these points is enough. -/
theorem hamilton [Fintype G] [DecidableEq G] (h1 : ((u * a : G) : G ⧸ D) ≠ (a : G))
    (h2 : ∀ j : ℕ, ((a * (u * u) ^ j * b * a : G) : G ⧸ D) = ((u * u) ^ j * b * a : G))
    (hY : ∀ j : ℕ, ∀ n : ℤ, ((a * (u * u) ^ j : G) : G ⧸ D) ≠ (u ^ n : G))
    (hY' : ∀ j : ℕ, ((a * (u * u) ^ j : G) : G ⧸ D) ≠ (u * a : G)) :
    ∃ (e : ℕ) (f : ℕ → ℕ), 2 * e + 1 ≤ orderOf (u * u) ∧ (∀ j ∈ Finset.Icc (e + 1) (2 * e), 0 < f j ∧ f j < orderOf (u * u)) ∧
      Set.InjOn f (Finset.Icc (e + 1) (2 * e)) ∧ (Even (orderOf (u * u)) → ∀ j ∈ Finset.Icc (e + 1) (2 * e), Even (f j)) ∧ ∀ S : Finset G, (∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ n : ℤ, R z (u ^ n : G)) →
      R z (a : G) → R z (u * a : G) → (∀ j ∈ Finset.Icc (e + 1) (2 * e), R z (a * (u * u) ^ f j : G) ∧ R z (u * (a * (u * u) ^ f j) : G)) →
      Gl a b S R → ∀ q, R z q) → 2 * S.card + 2 * orderOf (u * u) + 2 * e + 2 ≤ Nat.card (G ⧸ D) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set o := orderOf (u * u) with ho
  have o0 : 0 < o := orderOf_pos _
  let L : AddSubgroup ℤ :=
    { carrier := {n | Re a b c u 1 (u ^ n)}
      zero_mem' := by change Re a b c u 1 (u ^ (0 : ℤ)); rw [zpow_zero]
      add_mem' := fun {m n} hm hn => by
        have := T.re_mul m hn
        rw [mul_one, ← zpow_add] at this
        exact SimpleGraph.Reachable.trans hm this
      neg_mem' := fun {m} hm => by
        have := T.re_mul (-m) hm
        rw [mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at this
        exact this.symm }
  have hLm : ∀ n, n ∈ L ↔ Re a b c u 1 (u ^ n) := fun _ => Iff.rfl
  obtain ⟨g₀, hg₀⟩ := (AddSubgroup.isAddCyclic L).exists_generator
  have hk : ∀ n, n ∈ L ↔ ((g₀.1.natAbs : ℕ) : ℤ) ∣ n := fun n => by
    rw [Int.natAbs_dvd]
    constructor
    · intro hn
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg₀ ⟨n, hn⟩)
      have := congrArg Subtype.val hm
      exact ⟨m, by simpa [mul_comm] using this.symm⟩
    · rintro ⟨m, rfl⟩
      have := L.zsmul_mem g₀.2 m
      rwa [smul_eq_mul, mul_comm] at this
  set k := g₀.1.natAbs with hkdef
  have kodd : Odd k := by
    obtain ⟨l, hl, hl'⟩ := T.odd_step h1
    have h3 := (hk l).1 ((hLm l).2 hl')
    rw [← Nat.not_even_iff_odd]
    intro h4
    have h5 : (2 : ℤ) ∣ l := (Int.natCast_dvd_natCast.2 (even_iff_two_dvd.1 h4)).trans h3
    rw [← Int.not_even_iff_odd] at hl
    exact hl (even_iff_two_dvd.2 h5)
  have ko' : k ∣ o := by
    have h3 : ((2 * o : ℕ) : ℤ) ∈ L := by
      rw [hLm, zpow_natCast, pow_mul, pow_two, ho, pow_orderOf_eq_one]
    have h4 := Int.natCast_dvd_natCast.1 ((hk _).1 h3)
    exact kodd.coprime_two_right.dvd_of_dvd_mul_left h4
  have ko : k ≤ o := Nat.le_of_dvd o0 ko'
  obtain ⟨e, hke⟩ := kodd
  let f : ℕ → ℕ := fun j => if Even o ∧ Odd j then j + k else j
  have ko2 : Even o → 2 * k ≤ o := fun h => by
    obtain ⟨m, hm⟩ := ko'
    have h1 : Even m := by
      rw [hm, Nat.even_mul] at h
      exact h.resolve_left (by rw [hke, Nat.not_even_iff_odd]; exact ⟨e, rfl⟩)
    obtain ⟨m', hm'⟩ := h1
    rw [hm, hm']
    have : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · rw [hm', h0] at hm; omega
      · exact h0
    nlinarith
  have hf1 : ∀ j ∈ Finset.Icc (e + 1) (2 * e), 0 < f j ∧ f j < o := fun j hj => by
    have h3 := Finset.mem_Icc.1 hj
    by_cases h : Even o ∧ Odd j
    · have := ko2 h.1
      simp only [f, ite_eq_left h]; omega
    · simp only [f, ite_eq_right h]; omega
  have hfk : ∀ j, ∃ i : ℤ, ((f j : ℕ) : ℤ) = j + k * i := fun j => by
    by_cases h : Even o ∧ Odd j
    · exact ⟨1, by simp only [f, ite_eq_left h]; push_cast; ring⟩
    · exact ⟨0, by simp only [f, ite_eq_right h]; ring⟩
  refine ⟨e, f, by omega, hf1, ?_, fun ho j _ => ?_, fun S hS hcard => ?_⟩
  · intro i hi j hj h
    have h3 := Finset.mem_Icc.1 (Finset.mem_coe.1 hi)
    have h4 := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
    dsimp only [f] at h
    split_ifs at h <;> omega
  · by_cases h : Even o ∧ Odd j
    · simp only [f, ite_eq_left h]
      exact h.2.add_odd ⟨e, hke⟩
    · simp only [f, ite_eq_right h]
      rw [← Nat.not_odd_iff_even]; exact fun h' => h ⟨ho, h'⟩
  -- the cycles
  let V := (fac a b c (cl a b c u)).ConnectedComponent
  have : Fintype V := Fintype.ofFinite _
  let v : G → V := (fac a b c (cl a b c u)).connectedComponentMk
  have hv : ∀ x y, v x = v y ↔ Re a b c u x y := fun x y => SimpleGraph.ConnectedComponent.eq
  have hsurj : Function.Surjective v := fun x => x.exists_rep
  -- how many
  have hV : 2 * e + 1 + (Nat.card (G ⧸ D) - (2 * o + 2)) ≤ Fintype.card V := by
    have hP : (PP a u D).ncard ≤ 2 * o + 2 := by
      have hsub : PP a u D ⊆ ((((Finset.range (2 * o)).image fun n : ℕ => ((u ^ n : G) : G ⧸ D)) ∪
          {((a : G) : G ⧸ D), ((u * a : G) : G ⧸ D)} : Finset (G ⧸ D)) : Set (G ⧸ D)) := by
        rintro p ⟨n, rfl | rfl⟩
        · refine Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(n % (2 * o : ℕ)).toNat, ?_, ?_⟩))
          · have := Int.emod_lt_of_pos n (show (0 : ℤ) < (2 * o : ℕ) by exact_mod_cast (by omega : 0 < 2 * o))
            have := Int.emod_nonneg n (show ((2 * o : ℕ) : ℤ) ≠ 0 by exact_mod_cast (by omega : 2 * o ≠ 0))
            rw [Finset.mem_range]; omega
          · have h5 := Int.emod_nonneg n (show ((2 * o : ℕ) : ℤ) ≠ 0 by exact_mod_cast (by omega : 2 * o ≠ 0))
            have h6 : u ^ (2 * o) = 1 := by rw [pow_mul, pow_two, ho, pow_orderOf_eq_one]
            congr 1
            rw [← zpow_natCast, Int.toNat_of_nonneg h5, Int.emod_def, zpow_sub, zpow_mul, zpow_natCast, h6]; simp
        · refine Finset.mem_coe.2 (Finset.mem_union_right _ ?_)
          rcases T.pt_a n with h | h <;> rw [h] <;> simp
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]
      have h5 := Finset.card_union_le ((Finset.range (2 * o)).image fun n : ℕ => ((u ^ n : G) : G ⧸ D)) {((a : G) : G ⧸ D), ((u * a : G) : G ⧸ D)}
      have h6 := Finset.card_image_le (s := Finset.range (2 * o)) (f := fun n : ℕ => ((u ^ n : G) : G ⧸ D))
      have h7 := Finset.card_le_two (a := ((a : G) : G ⧸ D)) (b := ((u * a : G) : G ⧸ D))
      rw [Finset.card_range] at h6
      omega
    let F : Fin k ⊕ ↥(PP a u D)ᶜ → V := Sum.elim (fun n => v (u ^ (n.1 : ℤ))) fun p => v p.1.out
    have hf : Function.Injective F := by
      have hin : ∀ n : ℤ, ((u ^ n : G) : G ⧸ D) ∈ PP a u D := fun n => ⟨n, Or.inl rfl⟩
      rintro (n | p) (m | q) h
      · have h3 : Re a b c u (u ^ (n.1 : ℤ)) (u ^ (m.1 : ℤ)) := (hv _ _).1 h
        have h4 := T.re_mul (-(n.1 : ℤ)) h3
        rw [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero] at h4
        have h5 := Int.eq_zero_of_abs_lt_dvd ((hk _).1 ((hLm _).2 h4)) (by rw [abs_lt]; have := n.2; have := m.2; constructor <;> omega)
        exact congrArg Sum.inl (Fin.ext (by omega))
      · have h3 := (T.stay ((hv _ _).1 h)).1.1 (hin _)
        rw [QuotientGroup.out_eq'] at h3
        exact absurd h3 q.2
      · have h3 := (T.stay ((hv _ _).1 h)).1.2 (hin _)
        rw [QuotientGroup.out_eq'] at h3
        exact absurd h3 p.2
      · have h3 := (T.stay ((hv _ _).1 h)).2 (by rw [QuotientGroup.out_eq']; exact p.2)
        rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h3
        exact congrArg Sum.inr (Subtype.ext h3)
    have h3 := Nat.card_le_card_of_injective F hf
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card (α := V)] at h3
    have h4 := Set.ncard_add_ncard_compl (PP a u D)
    omega
  -- the triples
  let J := Finset.Icc (e + 1) (2 * e)
  let T₀ : Finset G := J.image (fun j => a * (u * u) ^ f j) ∪ J.image fun j => u * (a * (u * u) ^ f j)
  let S₀ := S.filter fun f : G => ¬ ((f : G ⧸ D) ∈ PP a u D ∧ ((f * a : G) : G ⧸ D) ∈ PP a u D ∧ ((f * b * a : G) : G ⧸ D) ∈ PP a u D)
  have cT : T₀.card ≤ 2 * e := by
    refine (Finset.card_union_le _ _).trans ?_
    have h3 : J.card = e := by rw [Nat.card_Icc]; omega
    have h4 := Finset.card_image_le (s := J) (f := fun j => a * (u * u) ^ f j)
    have h5 := Finset.card_image_le (s := J) (f := fun j => u * (a * (u * u) ^ f j))
    omega
  have cS : S₀.card ≤ S.card := Finset.card_filter_le _ _
  have newY : ∀ j ∈ J, ((a * (u * u) ^ f j : G) : G ⧸ D) ∉ PP a u D := by
    rintro j hj ⟨n, h | h⟩
    · exact hY (f j) n h
    · rcases T.pt_a n with h3 | h3
      · rw [h3, eq_comm, QuotientGroup.eq, inv_mul_cancel_left] at h
        have h4 := T.free (2 * (f j : ℕ)) (by rwa [← uu, zpow_natCast])
        rw [← uu, zpow_natCast] at h4
        have h5 := Nat.le_of_dvd (hf1 j hj).1 (orderOf_dvd_of_pow_eq_one h4)
        have := (hf1 j hj).2
        omega
      · exact hY' (f j) (h.trans h3)
  have smulP : ∀ p : G, ((u * p : G) : G ⧸ D) ∈ PP a u D → ((p : G) : G ⧸ D) ∈ PP a u D := by
    rintro p ⟨n, h | h⟩
    · refine ⟨n - 1, Or.inl ?_⟩
      have := congrArg (fun q => u⁻¹ • q) h
      change ((u⁻¹ * (u * p) : G) : G ⧸ D) = ((u⁻¹ * u ^ n : G) : G ⧸ D) at this
      rw [inv_mul_cancel_left] at this
      rw [this]; congr 1; group
    · refine ⟨n - 1, Or.inr ?_⟩
      have := congrArg (fun q => u⁻¹ • q) h
      change ((u⁻¹ * (u * p) : G) : G ⧸ D) = ((u⁻¹ * (u ^ n * a) : G) : G ⧸ D) at this
      rw [inv_mul_cancel_left] at this
      rw [this]; congr 1; group
  have hfree : ∀ x ∈ S₀ ∪ T₀, ∀ y ∈ hexagon a b x, cl a b c u y = a := by
    intro x hx
    refine T.hex_free ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_filter.1 hx).2
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        exact fun h => newY j hj h.1
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        exact fun h => newY j hj (smulP _ h.1)
  have hJ : JoinsV a b v (S₀ ∪ T₀) := by
    intro R hR
    have rL : ∀ {n m : ℤ}, (k : ℤ) ∣ m - n → v (u ^ n) = v (u ^ m) := fun {n m} h => by
      have h3 := T.re_mul n ((hLm _).1 ((hk _).2 h))
      rw [mul_one, ← zpow_add, add_sub_cancel] at h3
      exact (hv _ _).2 h3
    have t0 : ∀ j ∈ J, R (v (a * (u * u) ^ f j)) (v 1) ∧ R (v 1) (v (u ^ (2 * (j : ℤ) + 1))) := by
      intro j hj
      obtain ⟨h3, h4⟩ := hR _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)))
      have h5 : v (a * (u * u) ^ f j * a) = v 1 := by
        have := T.reH 0 (T.fixz (f j))
        rw [zpow_zero, one_mul, zpow_natCast] at this
        exact ((hv _ _).2 this).symm
      have h6 : v (a * (u * u) ^ f j * b * a) = v (u ^ (2 * (j : ℤ) + 1)) := by
        rw [show v (u ^ (2 * (j : ℤ) + 1)) = v (u ^ (2 * ((f j : ℕ) : ℤ) + 1)) from rL (by
          obtain ⟨i, hi⟩ := hfk j; exact ⟨2 * i, by rw [hi]; ring⟩)]
        have h7 : ((a * (u * u) ^ f j * b * a : G) : G ⧸ D) = (u ^ (2 * ((f j : ℕ) : ℤ) + 1) : G) := by
          rw [h2 (f j), ← T.uba, ← uu, zpow_natCast]
        have := T.reH (2 * ((f j : ℕ) : ℤ) + 1) (QuotientGroup.eq.1 h7.symm)
        rw [mul_inv_cancel_left] at this
        exact ((hv _ _).2 this).symm
      rw [h5] at h3; rw [h6] at h4
      exact ⟨h3, R.trans (R.symm h3) h4⟩
    have t1 : ∀ j ∈ J, R (v (u * (a * (u * u) ^ f j))) (v u) ∧ R (v u) (v (u ^ (2 * (j : ℤ) + 2))) := by
      intro j hj
      obtain ⟨h3, h4⟩ := hR _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))
      have h5 : v (u * (a * (u * u) ^ f j) * a) = v u := by
        have := T.reH 1 (T.fixz (f j))
        rw [zpow_one, zpow_natCast, ← mul_assoc] at this
        exact ((hv _ _).2 this).symm
      have h6 : v (u * (a * (u * u) ^ f j) * b * a) = v (u ^ (2 * (j : ℤ) + 2)) := by
        rw [show v (u ^ (2 * (j : ℤ) + 2)) = v (u ^ (2 * ((f j : ℕ) : ℤ) + 2)) from rL (by
          obtain ⟨i, hi⟩ := hfk j; exact ⟨2 * i, by rw [hi]; ring⟩)]
        have h7 : ((u * (a * (u * u) ^ f j) * b * a : G) : G ⧸ D) = (u ^ (2 * ((f j : ℕ) : ℤ) + 2) : G) := by
          have h8 := congrArg (fun q => u • q) (h2 (f j))
          change ((u * (a * (u * u) ^ f j * b * a) : G) : G ⧸ D) = ((u * ((u * u) ^ f j * b * a) : G) : G ⧸ D) at h8
          rw [show u * (a * (u * u) ^ f j) * b * a = u * (a * (u * u) ^ f j * b * a) by group, h8,
            show (2 * ((f j : ℕ) : ℤ) + 2) = (2 * ((f j : ℕ) : ℤ) + 1) + 1 by ring, ← T.uba]
          congr 1
          rw [zpow_add, ← uu, zpow_natCast, zpow_one, ← mul_assoc, ← mul_assoc]
          congr 2
          exact ((Commute.refl u).mul_right (Commute.refl u)).pow_right (f j)
        have := T.reH (2 * ((f j : ℕ) : ℤ) + 2) (QuotientGroup.eq.1 h7.symm)
        rw [mul_inv_cancel_left] at this
        exact ((hv _ _).2 this).symm
      rw [h5] at h3; rw [h6] at h4
      exact ⟨h3, R.trans (R.symm h3) h4⟩
    have v1 : v (u ^ (0 : ℤ)) = v 1 := by rw [zpow_zero]
    have v2 : v (u ^ (1 : ℤ)) = v u := by rw [zpow_one]
    have r1 : R (v 1) (v u) := by
      by_cases he : e = 0
      · rw [← v1, ← v2, rL (n := 0) (m := 1) (by rw [hke, he]; simp)]
      · have h3 := (t1 (2 * e) (Finset.mem_Icc.2 (by omega))).2
        rw [← rL (n := 0) (by rw [hke]; exact ⟨2, by push_cast; ring⟩), v1] at h3
        exact R.symm h3
    have rH : ∀ n : ℤ, R (v 1) (v (u ^ n)) := by
      intro n
      have k0 : (0 : ℤ) < k := by rw [hke]; push_cast; omega
      have h3 := Int.emod_lt_of_pos n k0
      have h4 := Int.emod_nonneg n k0.ne'
      rw [← rL (n := n % k) (m := n) (Int.dvd_self_sub_emod)]
      generalize n % (k : ℤ) = m at h3 h4
      lift m to ℕ using h4
      have h3 : m < k := by exact_mod_cast h3
      rcases Nat.even_or_odd' m with ⟨i, hi | hi⟩
      · by_cases h0 : i = 0
        · rw [hi, h0]; simp [v1]
        · have h5 := (t0 (e + i) (Finset.mem_Icc.2 (by omega))).2
          rwa [← rL (n := (m : ℤ)) (by rw [hke, hi]; exact ⟨1, by push_cast; ring⟩)] at h5
      · by_cases h0 : i = 0
        · rw [hi, h0]; simpa [v2] using r1
        · have h5 := (t1 (e + i) (Finset.mem_Icc.2 (by omega))).2
          rw [← rL (n := (m : ℤ)) (by rw [hke, hi]; exact ⟨1, by push_cast; ring⟩)] at h5
          exact R.trans r1 h5
    have rP : ∀ x : G, (x : G ⧸ D) ∈ PP a u D → R (v 1) (v x) := by
      rintro x ⟨n, h | h⟩
      · have := T.reH n (QuotientGroup.eq.1 h.symm)
        rw [mul_inv_cancel_left] at this
        rw [← (hv _ _).2 this]; exact rH n
      · rcases T.pt_a n with h3 | h3
        · obtain ⟨m, h4⟩ := T.zH (QuotientGroup.eq.1 (h.trans h3).symm)
          rw [mul_inv_cancel_left] at h4
          rw [(hv _ _).2 h4]; exact rH m
        · have h6 : ((a : G) : G ⧸ D) = ((u⁻¹ * x : G) : G ⧸ D) := by
            rw [QuotientGroup.eq]
            have := QuotientGroup.eq.1 (h.trans h3).symm
            rwa [mul_inv_rev, mul_assoc] at this
          obtain ⟨m, h4⟩ := T.zH (QuotientGroup.eq.1 h6)
          rw [mul_inv_cancel_left] at h4
          have h5 := T.re_mul 1 h4
          rw [zpow_one, mul_inv_cancel_left, ← zpow_one_add] at h5
          rw [(hv _ _).2 h5]; exact rH _
    have rC : ∀ x y : G, (x : G ⧸ D) = y → R (v x) (v y) := by
      intro x y h
      by_cases hx : (x : G ⧸ D) ∈ PP a u D
      · exact R.trans (R.symm (rP x hx)) (rP y (h ▸ hx))
      · have := T.reO (QuotientGroup.eq.1 h) hx
        rw [mul_inv_cancel_left] at this
        rw [(hv _ _).2 this]
    let R' : Setoid (G ⧸ D) := Setoid.comap (fun p => v p.out) R
    have hR' : ∀ x y : G, R' (x : G ⧸ D) (y : G ⧸ D) ↔ R (v x) (v y) := fun x y => by
      change R (v _) (v _) ↔ _
      have h3 := rC _ _ (QuotientGroup.out_eq' (x : G ⧸ D))
      have h4 := rC _ _ (QuotientGroup.out_eq' (y : G ⧸ D))
      exact ⟨fun h => R.trans (R.symm h3) (R.trans h h4), fun h => R.trans h3 (R.trans h (R.symm h4))⟩
    have all := hS R' ((1 : G) : G ⧸ D) (fun n => (hR' _ _).2 (rH n)) ((hR' _ _).2 (rP a ⟨0, Or.inr (by simp)⟩))
      ((hR' _ _).2 (rP (u * a) ⟨1, Or.inr (by simp)⟩))
      (fun j hj => ⟨(hR' _ _).2 (R.symm (t0 j hj).1), (hR' _ _).2 (R.trans r1 (R.symm (t1 j hj).1))⟩) (fun f hf => by
        rw [hR', hR']
        by_cases h : (f : G ⧸ D) ∈ PP a u D ∧ ((f * a : G) : G ⧸ D) ∈ PP a u D ∧ ((f * b * a : G) : G ⧸ D) ∈ PP a u D
        · have h3 := rP _ h.1
          exact ⟨R.trans (R.symm h3) (rP _ h.2.1), R.trans (R.symm h3) (rP _ h.2.2)⟩
        · exact hR f (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hf, h⟩)))
    intro p q
    obtain ⟨x, rfl⟩ := hsurj p
    obtain ⟨y, rfl⟩ := hsurj q
    exact R.trans (R.symm ((hR' _ _).1 (all x))) ((hR' _ _).1 (all y))
  have h3 := Finset.card_union_le S₀ T₀
  obtain ⟨col, h4, h5⟩ := one_cycle_of_tree T.H T.I T.valid hsurj hv hfree hJ (by omega)
  exact T.I.hamiltonian h4 h5

end Tw
end ReflLiftAb
