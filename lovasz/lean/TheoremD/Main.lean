import TheoremD.LinearAlgebra
import TheoremD.Dimension
import TheoremD.Switching

/-! Theorem D of `lovasz/HARD_CASE.md`. -/

open Module

namespace TheoremD

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G}

/-- Functions on points that are constant on `Z`. -/
def constOn {V : Type u} (Z : Finset V) : Submodule ℚ (V → ℚ) where
  carrier := {f | ∀ x ∈ Z, ∀ y ∈ Z, f x = f y}
  add_mem' := fun hf hg x hx y hy => by simp [hf x hx y hy, hg x hx y hy]
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' := fun q f hf x hx y hy => by simp [hf x hx y hy]

lemma mem_constOn {V : Type u} {Z : Finset V} {f : V → ℚ} :
    f ∈ constOn Z ↔ ∀ x ∈ Z, ∀ y ∈ Z, f x = f y := Iff.rfl

lemma finrank_constOn {V : Type u} [Fintype V] (Z : Finset V) (hZ : Z.Nonempty) :
    finrank ℚ (constOn Z) + Z.card = Fintype.card V + 1 := by
  classical
  obtain ⟨z, hz⟩ := hZ
  let T : Finset V := insert z Zᶜ
  let e : constOn Z ≃ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f x => f.1 x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun x => if h : x ∈ Z then f ⟨z, by simp [T]⟩
          else f ⟨x, by simp [T, h]⟩, fun x hx y hy => by simp [hx, hy]⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext x
        by_cases h : x ∈ Z
        · simpa [h] using f.2 z hz x h
        · simp [h]
      right_inv := fun f => by
        funext ⟨x, hx⟩
        by_cases h : x ∈ Z
        · have : x = z := by simpa [T, h] using hx
          subst this
          simp [h]
        · simp [h] }
  have h1 : T.card = Zᶜ.card + 1 := Finset.card_insert_of_notMem (by simp [hz])
  have h2 := Finset.card_compl_add_card Z
  have h3 := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
  omega

open Classical in
/-- If a good start exists on `Z` and `Z` leaves an odd number of points after contraction,
there is a Hamilton cycle. -/
theorem core [Fintype G] (I : Invs a b c) (H : Setting a b r D) (hcD : c ∈ D)
    (hD : D = Subgroup.closure {b, c}) (Z : Finset (G ⧸ D))
    (hZ : Z.card = 1 ∨ Z.card = 4 ∧ (inner a b D Z).Nonempty ∧
      ∀ x ∈ Z, ∃ h : G, (h : G ⧸ D) = x ∧ ((h * a : G) : G ⧸ D) ∈ Z)
    (hodd : Odd (Fintype.card (G ⧸ D) + 1 + Z.card)) {col : G → G} (hG : Good a b c Z ∅ col) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  let W := constOn Z
  let ev : G ⧸ D → Dual ℚ W := fun x => (LinearMap.proj x).comp W.subtype
  have hev_apply : ∀ x (f : W), ev x f = f.1 x := fun _ _ => rfl
  have hev : Submodule.span ℚ (Set.range ev) = ⊤ := by
    have h1 : (Submodule.span ℚ (Set.range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_dualCoannihilator] at hf
      rw [Submodule.mem_bot]
      exact Subtype.ext (funext fun x => hf (ev x) (Submodule.subset_span ⟨x, rfl⟩))
    have h2 := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span ℚ (Set.range ev))
    rw [← h2, h1, Submodule.dualAnnihilator_bot]
  let α : G → Dual ℚ W := fun h => ev (h * a : G) - ev (h : G)
  let β : G → Dual ℚ W := fun h => ev (h * b * a : G) - ev (h : G)
  have hα : ∀ h (f : W), α h f = f.1 (h * a : G) - f.1 (h : G) := fun _ _ => rfl
  have hβ : ∀ h (f : W), β h f = f.1 (h * b * a : G) - f.1 (h : G) := fun _ _ => rfl
  obtain ⟨t, f₀, E, hf₀, hkE, hEf, hdim⟩ := exists_generic α β ev hev
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_basis α β t
  have hZne : Z.Nonempty := by rw [← Finset.card_pos]; omega
  have hW := finrank_constOn Z hZne
  -- the kernel has dimension at most two
  have hk2 : finrank ℚ (LinearMap.ker (form α β t)) ≤ 2 := by
    by_cases hnc : ∀ x y, f₀.1 x = f₀.1 y
    · have h1 : (Set.range fun x => ev x f₀).ncard ≤ 1 := by
        rw [Set.ncard_le_one (Set.finite_range _)]
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        exact hnc x y
      have h2 := Submodule.finrank_le E
      omega
    have h3 : finrank ℚ (E.map W.subtype) = finrank ℚ E := Submodule.finrank_map_subtype_eq _ _
    have h4 := H.rank_bound f₀.1 (E.map W.subtype) (by
        rintro _ ⟨g, hg, rfl⟩ h
        exact hEf g hg h) Z (by
        rintro _ ⟨g, hg, rfl⟩
        exact g.2) ⟨f₀, hkE (by simpa using hf₀), rfl⟩ hZ hnc
    rw [h3] at h4
    rcases h4 with h4 | h4
    · exact (Submodule.finrank_mono hkE).trans h4
    · have h5 : (Set.range fun x => ev x f₀).ncard = (Finset.univ.image f₀.1).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext q
        simp [hev_apply]
      change _ + finrank ℚ (constOn Z) ≤ _ at hdim
      omega
  -- by parity it is the line of constants
  let one : W := ⟨fun _ => 1, fun _ _ _ _ => rfl⟩
  have hone : one ∈ LinearMap.ker (form α β t) := by
    rw [LinearMap.mem_ker]
    ext g
    simp [form_apply, hα, hβ, one]
  have hone0 : one ≠ 0 := fun h => by
    have := congrFun (congrArg Subtype.val h) ((1 : G) : G ⧸ D)
    simp [one] at this
  have hk1 : finrank ℚ (LinearMap.ker (form α β t)) = 1 := by
    have hpos : 0 < finrank ℚ (LinearMap.ker (form α β t)) :=
      finrank_pos_iff_exists_ne_zero.2 ⟨⟨one, hone⟩, fun h => hone0 (congrArg Subtype.val h)⟩
    change finrank ℚ (constOn Z) = _ at hS2
    obtain ⟨q, hq⟩ := hodd
    omega
  have hconst : ∀ f : W, form α β t f = 0 → ∀ x y, f.1 x = f.1 y := by
    intro f hf x y
    obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_nonzero' (⟨one, hone⟩ : LinearMap.ker (form α β t))
      (fun h => hone0 (congrArg Subtype.val h))).1 hk1 ⟨f, by simpa using hf⟩
    have h1 : ∀ x, f.1 x = q := fun x => by
      have := congrFun (congrArg Subtype.val (congrArg Subtype.val hq)) x
      simpa [one] using this.symm
    rw [h1, h1]
  have hspan := hS3 fun e f hf => by
    have := hconst f hf
    exact ⟨by rw [hα, this _ (e : G ⧸ D), sub_self], by rw [hβ, this _ (e : G ⧸ D), sub_self]⟩
  obtain ⟨col', hG'⟩ := hG.forest I H hcD S fun x y => by
    obtain ⟨f, hf⟩ := hS1 x y
    exact ⟨f.1, f.2, hf⟩
  exact I.hamiltonian hG'.valid (hG'.connected hD I fun f hf => hconst ⟨f, hf.1⟩
    (hspan ⟨f, hf.1⟩ fun e he => ⟨sub_eq_zero.2 (hf.2 e he).1, sub_eq_zero.2 (hf.2 e he).2⟩))

open Classical in
/-- Start for an even number of points: switch the 8-cycle `(abac)²`. -/
lemma good_diamond [Finite G] (I : Invs a b c) (H : Setting a b r D) (hcD : c ∈ D)
    (hD : D = Subgroup.closure {b, c}) (h8 : a * b * a * c = c * a * b * a)
    (h1 : ((c * a : G) : G ⧸ D) ≠ (1 : G)) (h2 : ((c * a : G) : G ⧸ D) ≠ (a : G))
    (h3 : ((c * a : G) : G ⧸ D) ≠ (b * a : G)) :
    ∃ col, Good a b c {((1 : G) : G ⧸ D), (a : G ⧸ D), ((b * a : G) : G ⧸ D),
      ((c * a : G) : G ⧸ D)} ∅ col := by
  have pc : ∀ g : G, ((g * c : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g hcD
  have cc : ∀ g : G, g * c * c = g := fun g => by rw [mul_assoc, I.c2, mul_one]
  have n1 : ((1 : G) : G ⧸ D) ≠ (a : G) := by simpa using H.ne1 1
  have n2 : ((1 : G) : G ⧸ D) ≠ (b * a : G) := by simpa using H.ne2 1
  have n3 : (a : G ⧸ D) ≠ (b * a : G) := by simpa using H.ne3 1
  have p1 : (c : G ⧸ D) = (1 : G) := by simpa using pc 1
  have p2 : ((a * b : G) : G ⧸ D) = (a : G) := H.pb a
  have p3 : ((c * a * b : G) : G ⧸ D) = (c * a : G) := H.pb _
  have p4 : ((a * b * a : G) : G ⧸ D) = (b * a : G) := by simpa using H.paba 1
  have p5 : ((a * b * a * c : G) : G ⧸ D) = (b * a : G) := by rw [pc, p4]
  let O₁ : Set G := {1, c, a * b * a, a * b * a * c}
  let O₂ : Set G := {a, a * b, c * a, c * a * b}
  have hO₁ : ∀ g, g ∈ O₁ ↔ g = 1 ∨ g = c ∨ g = a * b * a ∨ g = a * b * a * c := fun g => by
    simp [O₁]
  have hO₂ : ∀ g, g ∈ O₂ ↔ g = a ∨ g = a * b ∨ g = c * a ∨ g = c * a * b := fun g => by
    simp [O₂]
  have hdisj : ∀ g, g ∈ O₁ → g ∉ O₂ := by
    intro g hg hg'
    rw [hO₁] at hg
    rw [hO₂] at hg'
    have e1 : (g : G ⧸ D) = (1 : G) ∨ (g : G ⧸ D) = (b * a : G) := by
      rcases hg with rfl | rfl | rfl | rfl <;> simp only [p1, p4, p5, true_or, or_true]
    have e2 : (g : G ⧸ D) = (a : G) ∨ (g : G ⧸ D) = (c * a : G) := by
      rcases hg' with rfl | rfl | rfl | rfl <;> simp only [p2, p3, true_or, or_true]
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1] at e2
    exacts [n1 e2, h1 e2.symm, n3 e2.symm, h3 e2.symm]
  have hO₁c : ∀ g ∈ O₁, g * c ∈ O₁ := by
    intro g hg
    rw [hO₁] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl
    · right; left; simp
    · left; exact I.c2
    · simp
    · right; right; left; exact cc _
  have hO₂b : ∀ g ∈ O₂, g * b ∈ O₂ := by
    intro g hg
    rw [hO₂] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl
    · simp
    · left; exact H.bb _
    · simp
    · right; right; left; exact H.bb _
  have hO₁a : ∀ g ∈ O₁, g * a ∈ O₂ := by
    intro g hg
    rw [hO₁] at hg
    rw [hO₂]
    rcases hg with rfl | rfl | rfl | rfl
    · left; simp
    · simp
    · right; left; exact H.aa _
    · right; right; right; rw [h8]; exact H.aa _
  have hO₂a : ∀ g ∈ O₂, g * a ∈ O₁ := by
    intro g hg
    rw [hO₂] at hg
    rw [hO₁]
    rcases hg with rfl | rfl | rfl | rfl
    · left; exact I.a2
    · simp
    · right; left; exact H.aa _
    · right; right; right; rw [h8]
  let col : G → G := fun g => if g ∈ O₁ then c else if g ∈ O₂ then b else a
  have c1 : ∀ g ∈ O₁, col g = c := fun g hg => by simp [col, hg]
  have c2 : ∀ g ∈ O₂, col g = b := fun g hg => by
    simp [col, hg, show g ∉ O₁ from fun h => hdisj g h hg]
  have c3 : ∀ g, g ∉ O₁ → g ∉ O₂ → col g = a := fun g h h' => by simp [col, h, h']
  have hv : Valid a b c col := by
    intro g
    by_cases hg : g ∈ O₁
    · rw [c1 g hg]; exact ⟨by simp, c1 _ (hO₁c g hg)⟩
    by_cases hg' : g ∈ O₂
    · rw [c2 g hg']; exact ⟨by simp, c2 _ (hO₂b g hg')⟩
    rw [c3 g hg hg']
    refine ⟨by simp, c3 _ (fun h => hg' ?_) (fun h => hg ?_)⟩
    · have := hO₁a _ h; rwa [H.aa] at this
    · have := hO₂a _ h; rwa [H.aa] at this
  have hv0 := valid_const (a := a) (b := b) (c := c)
  have hstart := fun x => good_start (D := D) I hD x
  have hlost : ∀ u v, (fac a b c fun _ => a).Adj u v → ¬ (fac a b c col).Adj u v →
      (u ∈ O₁ ∧ v = u * c) ∨ (u ∈ O₂ ∧ v = u * b) := by
    intro u v huv hn
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
    have h4 : s = col u := by
      by_contra h
      exact hn (I.adj hv hs u h)
    by_cases hu : u ∈ O₁
    · rw [c1 u hu] at h4; exact Or.inl ⟨hu, by rw [h4]⟩
    by_cases hu' : u ∈ O₂
    · rw [c2 u hu'] at h4; exact Or.inr ⟨hu', by rw [h4]⟩
    · rw [c3 u hu hu'] at h4; exact absurd h4 h3
  have hp₁ : ∀ g ∈ O₁, (g : G ⧸ D) = (1 : G) ∧ (g = 1 ∨ g = c) ∨
      (g : G ⧸ D) = (b * a : G) ∧ (g = a * b * a ∨ g = a * b * a * c) := by
    intro g hg
    rw [hO₁] at hg
    rcases hg with rfl | rfl | rfl | rfl
    exacts [Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨p1, Or.inr rfl⟩, Or.inr ⟨p4, Or.inl rfl⟩,
      Or.inr ⟨p5, Or.inr rfl⟩]
  have hp₂ : ∀ g ∈ O₂, (g : G ⧸ D) = (a : G) ∧ (g = a ∨ g = a * b) ∨
      (g : G ⧸ D) = (c * a : G) ∧ (g = c * a ∨ g = c * a * b) := by
    intro g hg
    rw [hO₂] at hg
    rcases hg with rfl | rfl | rfl | rfl
    exacts [Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨p2, Or.inr rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩,
      Or.inr ⟨p3, Or.inr rfl⟩]
  have hs₁ : ∀ u ∈ O₁, ∀ u' ∈ O₁, (u : G ⧸ D) = u' → u' = u ∨ u' = u * c := by
    intro u hu u' hu' h
    rcases hp₁ u hu with ⟨e, h5⟩ | ⟨e, h5⟩ <;> rcases hp₁ u' hu' with ⟨e', h6⟩ | ⟨e', h6⟩
    · rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> simp [I.c2]
    · exact absurd (e.symm.trans (h.trans e')) n2
    · exact absurd (e'.symm.trans (h.symm.trans e)) n2
    · rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> simp [cc]
  have hs₂ : ∀ u ∈ O₂, ∀ u' ∈ O₂, (u : G ⧸ D) = u' → u' = u ∨ u' = u * b := by
    intro u hu u' hu' h
    rcases hp₂ u hu with ⟨e, h5⟩ | ⟨e, h5⟩ <;> rcases hp₂ u' hu' with ⟨e', h6⟩ | ⟨e', h6⟩
    · rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> simp [H.bb]
    · exact absurd (e'.symm.trans (h.symm.trans e)) h2
    · exact absurd (e.symm.trans (h.trans e')) h2
    · rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;> simp [H.bb]
  have hs₃ : ∀ u ∈ O₁, ∀ u' ∈ O₂, (u : G ⧸ D) ≠ u' := by
    intro u hu u' hu' h
    rcases hp₁ u hu with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases hp₂ u' hu' with ⟨e', -⟩ | ⟨e', -⟩ <;>
      rw [e, e'] at h
    exacts [n1 h, h1 h.symm, n3 h.symm, h3 h.symm]
  have hkeep : ∀ u v, (fac a b c fun _ => a).Reachable u v → (fac a b c col).Reachable u v := by
    intro u v huv
    refine reach_of_toggle (I.isCycles hv0) (fun g => (g : G ⧸ D)) ?_ ?_ huv
    · intro u v h
      obtain ⟨s, hs, rfl, h4, -⟩ := Invs.adj_iff h
      rcases hs with rfl | rfl | rfl
      exacts [absurd rfl h4, (H.pb u).symm, (pc u).symm]
    · intro u v u' v' h3 h4 h5 h6 h7
      rcases hlost u v h3 h4 with ⟨hu, rfl⟩ | ⟨hu, rfl⟩ <;>
        rcases hlost u' v' h5 h6 with ⟨hu', rfl⟩ | ⟨hu', rfl⟩
      · rcases hs₁ u hu u' hu' h7 with rfl | rfl
        · rfl
        · rw [cc]; exact Sym2.eq_swap
      · exact absurd h7 (hs₃ u hu u' hu')
      · exact absurd h7.symm (hs₃ u' hu' u hu)
      · rcases hs₂ u hu u' hu' h7 with rfl | rfl
        · rfl
        · rw [H.bb]; exact Sym2.eq_swap
  have hcos : ∀ g g' : G, (g : G ⧸ D) = g' → (fac a b c col).Reachable g g' := fun g g' h =>
    hkeep _ _ ((hstart (g' : G ⧸ D)).rZ g g' (by simp [h]) (by simp))
  have ha₁ : ∀ g ∈ O₁, (fac a b c col).Reachable g (g * a) := fun g hg =>
    (I.adj hv (by simp) g (by rw [c1 g hg]; exact I.ac)).reachable
  have ha₂ : ∀ g ∈ O₂, (fac a b c col).Reachable g (g * a) := fun g hg =>
    (I.adj hv (by simp) g (by rw [c2 g hg]; exact I.ab)).reachable
  have q1 : (fac a b c col).Reachable 1 a := by
    simpa using ha₁ 1 ((hO₁ _).2 (by simp))
  have q2 : (fac a b c col).Reachable 1 (c * a) :=
    (hcos 1 c p1.symm).trans (ha₁ c ((hO₁ _).2 (by simp)))
  have q3 : (fac a b c col).Reachable 1 (b * a) :=
    (q1.trans (hcos a (a * b) p2.symm)).trans
      ((ha₂ (a * b) ((hO₂ _).2 (by simp))).trans (hcos _ _ p4))
  have hall : ∀ g : G, (g : G ⧸ D) ∈ ({((1 : G) : G ⧸ D), (a : G ⧸ D), ((b * a : G) : G ⧸ D),
      ((c * a : G) : G ⧸ D)} : Finset (G ⧸ D)) → (fac a b c col).Reachable 1 g := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with h | h | h | h
    exacts [hcos _ _ h.symm, q1.trans (hcos _ _ h.symm), q3.trans (hcos _ _ h.symm),
      q2.trans (hcos _ _ h.symm)]
  refine ⟨col, hv, fun g => hkeep _ _ ((hstart ((1 : G) : G ⧸ D)).rb g), fun g => hkeep _ _ ((hstart ((1 : G) : G ⧸ D)).rc g),
    fun g g' hg hg' => (hall g hg).symm.trans (hall g' hg'), by simp, ?_⟩
  intro g
  have hZ₁ : ∀ g ∈ O₁, (g : G ⧸ D) ∈ ({((1 : G) : G ⧸ D), (a : G ⧸ D), ((b * a : G) : G ⧸ D),
      ((c * a : G) : G ⧸ D)} : Finset (G ⧸ D)) := fun g hg => by
    rcases hp₁ g hg with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp only [Finset.mem_insert, true_or,
      or_true]
  have hZ₂ : ∀ g ∈ O₂, (g : G ⧸ D) ∈ ({((1 : G) : G ⧸ D), (a : G ⧸ D), ((b * a : G) : G ⧸ D),
      ((c * a : G) : G ⧸ D)} : Finset (G ⧸ D)) := fun g hg => by
    rcases hp₂ g hg with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp only [Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true]
  by_cases hg : g ∈ O₁
  · exact Or.inr fun f hf => hf.1 _ (hZ₁ g hg) _ (hZ₂ _ (hO₁a g hg))
  by_cases hg' : g ∈ O₂
  · exact Or.inr fun f hf => hf.1 _ (hZ₂ g hg') _ (hZ₁ _ (hO₂a g hg'))
  · exact Or.inl (c3 g hg hg')

open Classical in
/-- **Theorem D.** Let a finite group `G` be generated by three distinct involutions `a, b, c`
with `(ab)³ = (abac)² = 1`. Then the Cayley graph of `G` for `a, b, c` has a Hamilton cycle. -/
theorem theoremD {G : Type u} [Group G] [Fintype G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h3 : (a * b) ^ 3 = 1) (h4 : (a * b * a * c) ^ 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← sq, ← hx, pow_orderOf_eq_one], fun h => by simp [h] at hx⟩
  have I : Invs a b c := ⟨(sq a ha).1, (sq b hb).1, (sq c hc).1, (sq a ha).2, (sq b hb).2,
    (sq c hc).2, hab, hac, hbc⟩
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have braid : a * b * a = b * a * b := by
    have : (a * b * a) * (b * a * b) = 1 := by rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [eq_inv_of_mul_eq_one_left this]
    simp [ia, ib, mul_assoc]
  have h8 : a * b * a * c = c * a * b * a := by
    have : (a * b * a * c) * (a * b * a * c) = 1 := by rw [← h4, pow_two]
    rw [eq_inv_of_mul_eq_one_left this]
    simp [ia, ib, ic, mul_assoc]
  let r := b * c * b
  let D : Subgroup G := Subgroup.closure {b, c}
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have hrD : r ∈ D := D.mul_mem (D.mul_mem hbD hcD) hbD
  by_cases haD : a ∈ D
  · -- `G = ⟨b, c⟩`: the `b`- and `c`-edges already form one cycle
    have htop : D = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      exacts [haD, hbD, hcD]
    have hG := good_start (D := D) I rfl ((1 : G) : G ⧸ D)
    refine I.hamiltonian hG.valid (hG.connected rfl I fun f _ x y => ?_)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.eq.2 (by rw [htop]; trivial : g⁻¹ * g' ∈ D)]
  have hbb : ∀ x : G, b * (b * x) = x := fun x => by rw [← mul_assoc, I.b2, one_mul]
  have hcr : c = b * r * b := by simp [r, mul_assoc, hbb, I.b2]
  have H : Setting a b r D := by
    refine ⟨I.a2, I.b2, ?_, braid, ?_, ?_, ?_, haD⟩
    · have : ∀ x : G, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
      simp [r, mul_assoc, hbb, this, I.b2]
    · -- `r a = a r`
      have e1 : b * (a * b * a * c) * b = a * r := by
        rw [braid]; simp [r, mul_assoc, hbb]
      have e2 : b * (c * a * b * a) * b = r * a := by
        have : c * a * b * a = c * (b * a * b) := by rw [← braid]; simp [mul_assoc]
        rw [this]; simp [r, mul_assoc, I.b2]
      rw [← e1, ← e2, h8]
    · rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      have mb : b ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
      have mr : r ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
      rintro x (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact mb
      · rw [SetLike.mem_coe]
        have := Subgroup.mul_mem _ (Subgroup.mul_mem _ mb mr) mb
        rwa [← hcr] at this
    · apply le_antisymm
      · rw [Subgroup.closure_le]
        have mb : b ∈ Subgroup.closure ({b, r} : Set G) := Subgroup.subset_closure (by simp)
        have mr : r ∈ Subgroup.closure ({b, r} : Set G) := Subgroup.subset_closure (by simp)
        rintro x (rfl | rfl)
        · exact mb
        · rw [SetLike.mem_coe]
          have := Subgroup.mul_mem _ (Subgroup.mul_mem _ mb mr) mb
          rwa [← hcr] at this
      · rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        exacts [hbD, hrD]
  rcases Nat.even_or_odd (Fintype.card (G ⧸ D)) with hev | hodd
  swap
  · -- an odd number of points
    exact core I H hcD rfl {((1 : G) : G ⧸ D)} (Or.inl (Finset.card_singleton _))
      (by rw [Finset.card_singleton, add_assoc]; exact hodd.add_even (by decide))
      (good_start (D := D) I rfl _)
  -- an even number of points
  have n1 : ((1 : G) : G ⧸ D) ≠ (a : G) := by simpa using H.ne1 1
  have n2 : ((1 : G) : G ⧸ D) ≠ (b * a : G) := by simpa using H.ne2 1
  have n3 : (a : G ⧸ D) ≠ (b * a : G) := by simpa using H.ne3 1
  have hcba : ((c * (b * a) : G) : G ⧸ D) = (b * a : G) := by
    have : c * (b * a) = b * a * r := by
      rw [mul_assoc, ← H.comm]; simp [r, mul_assoc, hbb]
    rw [this, H.pr]
  have m1 : ((c * a : G) : G ⧸ D) ≠ (1 : G) := fun h => by
    have h5 := QuotientGroup.eq.1 h.symm
    rw [inv_one, one_mul] at h5
    exact haD ((D.mul_mem_cancel_left hcD).1 h5)
  have hsm : ∀ x y z : G, (y : G ⧸ D) = z → ((x * y : G) : G ⧸ D) = (x * z : G) := by
    intro x y z h
    exact congrArg (x • ·) h
  have m3 : ((c * a : G) : G ⧸ D) ≠ (b * a : G) := fun h => by
    have h5 := hsm c _ _ (h.trans hcba.symm)
    have hcc : ∀ x : G, c * (c * x) = x := fun x => by rw [← mul_assoc, I.c2, one_mul]
    rw [hcc, hcc] at h5
    exact n3 h5
  have m2 : ((c * a : G) : G ⧸ D) ≠ (a : G) := by
    -- otherwise there are exactly three points
    intro h
    let Y : Finset (G ⧸ D) := {((1 : G) : G ⧸ D), (a : G ⧸ D), ((b * a : G) : G ⧸ D)}
    have hY : ∀ x, x ∈ Y ↔ x = ((1 : G) : G ⧸ D) ∨ x = (a : G) ∨ x = ((b * a : G) : G ⧸ D) :=
      fun x => by simp [Y]
    have sa : ∀ g : G, (g : G ⧸ D) ∈ Y → ((a * g : G) : G ⧸ D) ∈ Y := by
      intro g hg
      rw [hY] at hg ⊢
      rcases hg with hg | hg | hg <;> rw [hsm a _ _ hg]
      · right; left; rw [mul_one]
      · left; rw [I.a2]
      · right; right
        have := H.paba 1
        simpa [mul_assoc] using this
    have sb : ∀ g : G, (g : G ⧸ D) ∈ Y → ((b * g : G) : G ⧸ D) ∈ Y := by
      intro g hg
      rw [hY] at hg ⊢
      rcases hg with hg | hg | hg <;> rw [hsm b _ _ hg]
      · left; simpa using H.pb 1
      · right; right; rfl
      · right; left; rw [hbb]
    have sc : ∀ g : G, (g : G ⧸ D) ∈ Y → ((c * g : G) : G ⧸ D) ∈ Y := by
      intro g hg
      rw [hY] at hg ⊢
      rcases hg with hg | hg | hg <;> rw [hsm c _ _ hg]
      · left; simpa using QuotientGroup.mk_mul_of_mem (1 : G) hcD
      · right; left; exact h
      · right; right; exact hcba
    have hall : ∀ g : G, ((g⁻¹ : G) : G ⧸ D) ∈ Y := by
      intro g
      refine H.flag_ind (fun g => ((g⁻¹ : G) : G ⧸ D) ∈ Y) ?_ ?_ ?_ (g₀ := 1) ?_ g
      · intro g hg; rw [mul_inv_rev, ia]; exact sa _ hg
      · intro g hg; rw [mul_inv_rev, ib]; exact sb _ hg
      · intro g hg
        have := sb _ (sc _ (sb _ hg))
        simpa [r, mul_assoc, ib, ic] using this
      · rw [inv_one, hY]; left; rfl
    have hun : Y = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      simpa using hall g⁻¹
    have hcard : Y.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩
    rw [hun, Finset.card_univ] at hcard
    rw [hcard] at hev
    exact absurd hev (by decide)
  obtain ⟨col, hG⟩ := good_diamond I H hcD rfl h8 m1 m2 m3
  have hcard : ({((1 : G) : G ⧸ D), (a : G ⧸ D), ((b * a : G) : G ⧸ D),
      ((c * a : G) : G ⧸ D)} : Finset (G ⧸ D)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2 ⟨_, _, _, n3, m2.symm, m3.symm, rfl⟩]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨n1, n2, m1.symm⟩
  refine core I H hcD rfl _ (Or.inr ⟨hcard, ⟨1, ?_⟩, ?_⟩) ?_ hG
  · rw [mem_inner]
    simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl, by simp⟩
    · exact ⟨a, rfl, by rw [I.a2]; simp⟩
    · refine ⟨b * a, rfl, ?_⟩
      have : ((b * a * a : G) : G ⧸ D) = (1 : G) := by rw [H.aa]; simpa using H.pb 1
      rw [this]; simp
    · refine ⟨c * a, rfl, ?_⟩
      have : ((c * a * a : G) : G ⧸ D) = (1 : G) := by
        rw [H.aa]; simpa using QuotientGroup.mk_mul_of_mem (1 : G) hcD
      rw [this]; simp
  · rw [hcard, add_assoc]
    exact hev.add_odd (by decide)

end TheoremD

#print axioms TheoremD.theoremD
