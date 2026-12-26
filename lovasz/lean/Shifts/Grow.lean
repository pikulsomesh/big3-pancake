import Shifts.Tour

/-!
# Every edge of an orbit lies on a tour

`S` is a set of group elements closed under inverses and conjugation, and no element of `S` fixes a
point. The tour is built one orbit of a smaller subgroup `H` at a time. The only thing to keep track
of: every point `z` whose image `s • z` is still missing has an unused step of an `H`-tour next to it.
-/

open Equiv
open scoped Pointwise

namespace Shifts

variable {G V : Type*} [Group G] [MulAction G V]

/-- `z` is an end of a step of `σ`, not at `x` and not at `e`, made by an element of `S ∩ H`. -/
def Good (S : Set G) (H : Subgroup G) (U : Set V) (σ : Perm V) (x e z : V) : Prop :=
  ∃ w ∈ U, w ≠ x ∧ w ≠ e ∧ (z = w ∨ z = σ w) ∧ ∃ r ∈ S, r ∈ H ∧ σ w = r • w

/-- Every edge of every orbit of `H` made by an element of `S ∩ H` is on a tour. -/
def Full (S : Set G) (H : Subgroup G) (V : Type*) [MulAction G V] : Prop :=
  ∀ x : V, ∀ r ∈ S, r ∈ H → ∃ σ : Perm V, Tour S H (MulAction.orbit H x) σ ∧ σ x = r • x

variable [Finite V] {S : Set G} {H K : Subgroup G}

/-- Inserting the tour `κ` of an `H`-orbit at the point `e`. -/
lemma attach (hfree : ∀ s ∈ S, ∀ x : V, s • x ≠ x) (hHK : H ≤ K) {U B : Set V} {σ κ : Perm V}
    {x e b : V} (hσ : Tour S K U σ) (hκ : Tour S H B κ) (hd : ∀ z ∈ B, z ∉ U)
    (hx : x ∈ U) (hex : e ≠ x) (he : e ∈ U) (hb : b ∈ B)
    (h1 : ∃ t ∈ S, t ∈ K ∧ κ b = t • e) (h2 : ∃ t ∈ S, t ∈ K ∧ σ e = t • b) :
    ∃ σ', Tour S K (U ∪ B) σ' ∧ σ' x = σ x ∧ σ' b = σ e ∧
      (∀ z, Good S H U σ x e z → Good S H (U ∪ B) σ' x b z) ∧
      ∀ z ∈ B, Good S H (U ∪ B) σ' x b z := by
  obtain ⟨σ', g1, -, g3, g4, g5⟩ := hσ.insert (hκ.mono hHK) hd he hb h1 h2
  have hBx : ∀ z ∈ B, z ≠ x := fun z hz h => hd z hz (h ▸ hx)
  refine ⟨σ', g1, g4 x hx hex.symm, g3, ?_, ?_⟩
  · rintro z ⟨w, hw, w1, w2, w3, w4⟩
    refine ⟨w, Or.inl hw, w1, fun h => hd b hb (h ▸ hw), ?_⟩
    rw [g4 w hw w2]; exact ⟨w3, w4⟩
  · intro z hz
    by_cases hzb : z = b
    · have hm := hκ.mem_inv hz
      have hk : κ (κ⁻¹ z) = z := κ.apply_symm_apply z
      have hne : κ⁻¹ z ≠ b := by
        intro h
        obtain ⟨r, hr, -, hr'⟩ := hκ.arc _ hm
        rw [hk, h, hzb] at hr'
        exact hfree r hr b hr'.symm
      refine ⟨κ⁻¹ z, Or.inr hm, hBx _ hm, hne, ?_⟩
      rw [g5 _ hm hne]
      exact ⟨Or.inr hk.symm, hκ.arc _ hm⟩
    · refine ⟨z, Or.inr hz, hBx z hz, hzb, Or.inl rfl, ?_⟩
      rw [g5 z hz hzb]; exact hκ.arc z hz

/-- What is kept true while the set `U` grows. -/
structure State (S : Set G) (H K : Subgroup G) (s : G) (x r₀ : V) (U : Set V) (σ : Perm V) :
    Prop where
  tour : Tour S K U σ
  base : x ∈ U
  first : σ x = r₀
  closed : ∀ z ∈ U, ∀ h ∈ H, h • z ∈ U
  good : ∀ z ∈ U, s • z ∈ U ∨ Good S H U σ x x z

omit [Finite V] in
lemma orbit_disjoint {U : Set V} (hU : ∀ z ∈ U, ∀ h ∈ H, h • z ∈ U) {y : V} (hy : y ∉ U) :
    ∀ z ∈ MulAction.orbit H y, z ∉ U := by
  rintro _ ⟨⟨h, hh⟩, rfl⟩ hz
  apply hy
  have := hU _ hz h⁻¹ (H.inv_mem hh)
  simpa [Subgroup.mk_smul] using this

omit [Finite V] in
lemma union_closed {U : Set V} (hU : ∀ z ∈ U, ∀ h ∈ H, h • z ∈ U) (y : V) :
    ∀ z ∈ U ∪ MulAction.orbit H y, ∀ h ∈ H, h • z ∈ U ∪ MulAction.orbit H y := by
  rintro z (hz | hz) h hh
  · exact Or.inl (hU z hz h hh)
  · obtain ⟨g, rfl⟩ := hz
    exact Or.inr ⟨⟨h, hh⟩ * g, mul_smul _ _ _⟩

/-- **Growing step.** If `s • z` is missing, one or two orbits of `H` can be added so that both ends
of the step that is used up get their images. -/
lemma State.grow (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (hfree : ∀ s ∈ S, ∀ x : V, s • x ≠ x) (hHK : H ≤ K) (hfull : Full S H V) {s : G} (hs : s ∈ S)
    (hsK : s ∈ K) {x r₀ : V} {U : Set V} {σ : Perm V} (h : State S H K s x r₀ U σ) {z : V}
    (hz : z ∈ U) (hsz : s • z ∉ U) : ∃ U' σ', State S H K s x r₀ U' σ' ∧ U ⊂ U' := by
  obtain ⟨w, hw, hwx, -, hzw, r, hrS, hrH, hσw⟩ := (h.good z hz).resolve_left hsz
  have hrK := hHK hrH
  have hsub : ∀ y, y ∉ U → ∀ W : Set V, U ∪ MulAction.orbit H y ⊆ W → U ⊂ W := fun y hy W hW =>
    ⟨fun a ha => hW (Or.inl ha), fun hc => hy (hc (hW (Or.inr (MulAction.mem_orbit_self y))))⟩
  -- old points: either the image is there, or the old good step is not at `w`
  have old : ∀ a ∈ U, a = w ∨ a = σ w ∨ s • a ∈ U ∨ Good S H U σ x w a := by
    intro a ha
    rcases h.good a ha with h1 | ⟨v, hv, v1, -, v3, v4⟩
    · exact Or.inr (Or.inr (Or.inl h1))
    · by_cases hvw : v = w
      · subst hvw
        rcases v3 with v3 | v3
        · exact Or.inl v3
        · exact Or.inr (Or.inl v3)
      · exact Or.inr (Or.inr (Or.inr ⟨v, hv, v1, hvw, v3, v4⟩))
  have weaken : ∀ {W : Set V} {ρ : Perm V} {b a : V}, Good S H W ρ x b a → Good S H W ρ x x a :=
    fun ⟨v, hv, v1, _, v3⟩ => ⟨v, hv, v1, v1, v3⟩
  by_cases hy : s • w ∈ U
  · -- only the image of `r • w` is missing
    have hzr : z = r • w := by
      rcases hzw with h1 | h1
      · exact absurd (h1 ▸ hy) hsz
      · rw [h1, hσw]
    set y := s • z with hydef
    have hr' := hS r hrS
    obtain ⟨κ, hκ, hκy⟩ := hfull y r⁻¹ hr' (H.inv_mem hrH)
    obtain ⟨σ', t1, t2, -, t4, t5⟩ := attach hfree hHK h.tour hκ (orbit_disjoint h.closed hsz)
      h.base hwx hw (MulAction.mem_orbit_self y)
      ⟨r⁻¹ * s * r, by simpa using hconj r⁻¹ s hs, K.mul_mem (K.mul_mem (K.inv_mem hrK) hsK) hrK, by
        rw [hκy, hydef, hzr]; simp only [mul_smul]⟩
      ⟨s⁻¹, hS s hs, K.inv_mem hsK, by rw [hσw, hydef, inv_smul_smul, hzr]⟩
    refine ⟨_, σ', ⟨t1, Or.inl h.base, t2.trans h.first, union_closed h.closed y, ?_⟩,
      hsub y hsz _ subset_rfl⟩
    rintro a (ha | ha)
    · rcases old a ha with h1 | h1 | h1 | h1
      · exact Or.inl (Or.inl (h1 ▸ hy))
      · refine Or.inl (Or.inr ?_)
        rw [h1, hσw, ← hzr]; exact MulAction.mem_orbit_self y
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (weaken (t4 a h1))
    · exact Or.inr (weaken (t5 a ha))
  · -- the image of `w` is missing
    set y := s • w with hydef
    obtain ⟨κ, hκ, hκy⟩ := hfull y r hrS hrH
    have hry : r • y ∈ MulAction.orbit H y := ⟨⟨r, hrH⟩, rfl⟩
    have hback : κ⁻¹ (r • y) = y := by rw [← hκy]; exact κ.symm_apply_apply y
    obtain ⟨σ₁, t1, t2, t3, t4, t5⟩ := attach hfree hHK h.tour (hκ.inv hS)
      (orbit_disjoint h.closed hy) h.base hwx hw hry
      ⟨s, hs, hsK, by rw [hback]⟩
      ⟨r * s⁻¹ * r⁻¹, hconj r _ (hS s hs), K.mul_mem (K.mul_mem hrK (K.inv_mem hsK)) (K.inv_mem hrK),
        by rw [hσw, hydef]; simp only [mul_smul, inv_smul_smul]⟩
    set U₁ := U ∪ MulAction.orbit H y with hU₁
    have hcl₁ := union_closed h.closed y
    have hyU₁ : y ∈ U₁ := Or.inr (MulAction.mem_orbit_self y)
    by_cases hy2 : s • σ w ∈ U₁
    · refine ⟨U₁, σ₁, ⟨t1, Or.inl h.base, t2.trans h.first, hcl₁, ?_⟩, hsub y hy _ subset_rfl⟩
      rintro a (ha | ha)
      · rcases old a ha with h1 | h1 | h1 | h1
        · exact Or.inl (h1 ▸ hyU₁)
        · exact Or.inl (h1 ▸ hy2)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (weaken (t4 a h1))
      · exact Or.inr (weaken (t5 a ha))
    · set y2 := s • σ w with hy2def
      obtain ⟨κ₂, hκ₂, hκy₂⟩ := hfull y2 r hrS hrH
      have hbx : r • y ≠ x := fun h' => orbit_disjoint h.closed hy _ hry (h' ▸ h.base)
      obtain ⟨σ₂, u1, u2, -, u4, u5⟩ := attach hfree hHK t1 hκ₂ (orbit_disjoint hcl₁ hy2)
        (Or.inl h.base) hbx (Or.inr hry) (MulAction.mem_orbit_self y2)
        ⟨r * (s * r * s⁻¹) * r⁻¹, hconj r _ (hconj s r hrS),
          K.mul_mem (K.mul_mem hrK (K.mul_mem (K.mul_mem hsK hrK) (K.inv_mem hsK))) (K.inv_mem hrK),
          by rw [hκy₂, hy2def, hσw, hydef]; simp only [mul_smul, inv_smul_smul]⟩
        ⟨s⁻¹, hS s hs, K.inv_mem hsK, by rw [t3, hy2def, inv_smul_smul]⟩
      refine ⟨U₁ ∪ MulAction.orbit H y2, σ₂, ⟨u1, Or.inl (Or.inl h.base),
        (u2.trans t2).trans h.first, union_closed hcl₁ y2, ?_⟩,
        hsub y hy _ Set.subset_union_left⟩
      rintro a ((ha | ha) | ha)
      · rcases old a ha with h1 | h1 | h1 | h1
        · exact Or.inl (Or.inl (h1 ▸ hyU₁))
        · exact Or.inl (Or.inr (h1 ▸ MulAction.mem_orbit_self y2))
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inr (weaken (u4 a (t4 a h1)))
      · exact Or.inr (weaken (u4 a (t5 a ha)))
      · exact Or.inr (weaken (u5 a ha))

/-- One more element `s`: tours for the orbits of `H` give tours for the orbits of `K`. -/
lemma Full.extend [Finite G] (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hfree : ∀ s ∈ S, ∀ x : V, s • x ≠ x)
    (hfull : Full S H V) {s : G} (hs : s ∈ S) {r : G} (hr : r ∈ S) (hrH : r ∈ H) (x : V) :
    ∃ σ : Perm V, Tour S (H ⊔ Subgroup.zpowers s)
      (MulAction.orbit (H ⊔ Subgroup.zpowers s : Subgroup G) x) σ ∧ σ x = r • x := by
  set K := H ⊔ Subgroup.zpowers s with hK
  have hHK : H ≤ K := le_sup_left
  have hsK : s ∈ K := (le_sup_right : _ ≤ H ⊔ _) (Subgroup.mem_zpowers s)
  let P : Set (Set V) := {U | ∃ σ, State S H K s x (r • x) U σ}
  have hP : MulAction.orbit H x ∈ P := by
    obtain ⟨σ, h1, h2⟩ := hfull x r hr hrH
    refine ⟨σ, h1.mono hHK, MulAction.mem_orbit_self x, h2, ?_, fun z hz => Or.inr ?_⟩
    · rintro _ ⟨g, rfl⟩ h hh; exact ⟨⟨h, hh⟩ * g, mul_smul _ _ _⟩
    · by_cases hzx : z = x
      · have hm := h1.mem_inv hz
        have hk : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
        have hne : σ⁻¹ z ≠ x := by
          intro h
          rw [h, h2, hzx] at hk
          exact hfree r hr x hk
        exact ⟨σ⁻¹ z, hm, hne, hne, Or.inr hk.symm, h1.arc _ hm⟩
      · exact ⟨z, hz, hzx, hzx, Or.inl rfl, h1.arc z hz⟩
  obtain ⟨U, ⟨σ, hσ⟩, hmax⟩ := (Set.toFinite P).exists_maximal ⟨_, hP⟩
  have hcl : ∀ z ∈ U, s • z ∈ U := by
    intro z hz
    by_contra hsz
    obtain ⟨U', σ', h1, h2⟩ := hσ.grow hS hconj hfree hHK hfull hs hsK hz hsz
    exact h2.2 (hmax ⟨σ', h1⟩ h2.1)
  have hKU : ∀ k ∈ K, ∀ z ∈ U, k • z ∈ U := by
    intro k hk
    have hle : K ≤ MulAction.stabilizer G U := by
      rw [hK, sup_le_iff, Subgroup.zpowers_le]
      have key : ∀ g : G, (∀ z ∈ U, g • z ∈ U) → g ∈ MulAction.stabilizer G U := by
        intro g hg
        rw [MulAction.mem_stabilizer_iff]
        have h1 : g • U ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact hg z hz
        exact Set.eq_of_subset_of_ncard_le h1 (by rw [Set.ncard_smul_set]) (Set.toFinite _)
      exact ⟨fun g hg => key g fun z hz => hσ.closed z hz g hg, key s hcl⟩
    intro z hz
    have := MulAction.mem_stabilizer_iff.1 (hle hk)
    rw [← this]; exact Set.smul_mem_smul_set hz
  have hU : U = MulAction.orbit K x := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨i, rfl⟩ := ((hσ.tour.one x hσ.base z).1 hz).exists_nat_pow_eq
      clear hz
      induction i with
      | zero => exact MulAction.mem_orbit_self x
      | succ i ih =>
        have hm : (σ ^ i) x ∈ U := (hσ.tour.one x hσ.base _).2 ⟨i, by rw [zpow_natCast]⟩
        obtain ⟨t, -, ht, h1⟩ := hσ.tour.arc _ hm
        rw [pow_succ', Perm.mul_apply, h1]
        obtain ⟨g, hg⟩ := ih
        rw [← hg]; exact ⟨⟨t, ht⟩ * g, mul_smul _ _ _⟩
    · rintro _ ⟨⟨k, hk⟩, rfl⟩; exact hKU k hk x hσ.base
  exact ⟨σ, hU ▸ hσ.tour, hσ.first⟩

/-- **Every edge is on a tour**, for every subgroup generated by elements of `S`. -/
theorem full_of_closure [Finite G] (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ s ∈ S, g * s * g⁻¹ ∈ S) (hfree : ∀ s ∈ S, ∀ x : V, s • x ≠ x) (n : ℕ) :
    ∀ K : Subgroup G, Nat.card K = n → K ≤ Subgroup.closure (S ∩ K) → Full S K V := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hKn hK x r hr hrK
  by_cases hcyc : K = Subgroup.zpowers r
  · rw [hcyc]; exact tour_zpowers hr x
  let P : Set (Subgroup G) := {H | r ∈ H ∧ H < K ∧ H ≤ Subgroup.closure (S ∩ H)}
  have hP : Subgroup.zpowers r ∈ P := by
    refine ⟨Subgroup.mem_zpowers r, lt_of_le_of_ne ((Subgroup.zpowers_le).2 hrK) (Ne.symm hcyc), ?_⟩
    rw [Subgroup.zpowers_le]
    exact Subgroup.subset_closure ⟨hr, Subgroup.mem_zpowers r⟩
  obtain ⟨H, ⟨hrH, hHK, hHc⟩, hmax⟩ := (Set.toFinite P).exists_maximal ⟨_, hP⟩
  obtain ⟨s, ⟨hs, hsK⟩, hsH⟩ : ∃ s ∈ S ∩ K, s ∉ H := by
    by_contra hc
    push Not at hc
    exact absurd (hK.trans ((Subgroup.closure_le H).2 hc)) (not_le_of_gt hHK)
  have hle : H ⊔ Subgroup.zpowers s ≤ K := sup_le hHK.le ((Subgroup.zpowers_le).2 hsK)
  have hsm : s ∈ H ⊔ Subgroup.zpowers s :=
    (le_sup_right : _ ≤ H ⊔ _) (Subgroup.mem_zpowers s)
  have heq : H ⊔ Subgroup.zpowers s = K := by
    by_contra hne
    have : H ⊔ Subgroup.zpowers s ∈ P := by
      refine ⟨(le_sup_left : H ≤ _) hrH, lt_of_le_of_ne hle hne, sup_le ?_ ?_⟩
      · exact hHc.trans (Subgroup.closure_mono
          (Set.inter_subset_inter_right S (le_sup_left : H ≤ H ⊔ Subgroup.zpowers s)))
      · rw [Subgroup.zpowers_le]; exact Subgroup.subset_closure ⟨hs, hsm⟩
    exact hsH (hmax this le_sup_left hsm)
  have hcard : Nat.card H < n := by
    rw [← hKn]
    exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 hHK) (Set.toFinite _)
  have := (ih _ hcard H rfl hHc).extend hS hconj hfree hs hr hrH x
  rwa [heq] at this

end Shifts
