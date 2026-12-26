import Girth6.One
import Girth6.Special

/-! Hexagons whose vertices are glued in groups of at least four on average. A function that is
constant on each group, and has the generic form on each hexagon, is constant on every hexagon. -/

open Finset Module Girth6

namespace TwoGen

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6} {K : Type*}

/-- `f` is constant on the fibres of `ρ`. -/
def Fc {F : Type*} (ρ : H × Fin 6 → K) (f : H × Fin 6 → F) : Prop := ∀ x y, ρ x = ρ y → f x = f y

/-- Functions that are constant on the fibres of `ρ`. -/
def fcS (F : Type*) [Field F] (ρ : H × Fin 6 → K) : Submodule F (H × Fin 6 → F) where
  carrier := {f | Fc ρ f}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun h h' x y e => by simp [h x y e, h' x y e]
  smul_mem' := fun c f h x y e => by simp [h x y e]

omit [DecidableEq H] in
lemma finrank_fcS (F : Type*) [Field F] [Fintype K] (ρ : H × Fin 6 → K) :
    finrank F (fcS F ρ) ≤ Fintype.card K := by
  classical
  let J : fcS F ρ →ₗ[F] (K → F) :=
    { toFun := fun f k => if h : ∃ x, ρ x = k then f.1 h.choose else 0
      map_add' := fun f g => by
        funext k
        by_cases h : ∃ x, ρ x = k
        · simp only [Pi.add_apply, dite_eq_left h]; rfl
        · simp only [Pi.add_apply, dite_eq_right h, add_zero]
      map_smul' := fun c f => by
        funext k
        by_cases h : ∃ x, ρ x = k
        · simp only [Pi.smul_apply, dite_eq_left h]; rfl
        · simp only [Pi.smul_apply, dite_eq_right h, smul_zero] }
  have hJ : Function.Injective J := by
    intro f g e
    apply Subtype.ext
    funext x
    have h : ∃ y, ρ y = ρ x := ⟨x, rfl⟩
    have e1 := congrFun e (ρ x)
    change (if h : ∃ y, ρ y = ρ x then f.1 h.choose else 0)
      = (if h : ∃ y, ρ y = ρ x then g.1 h.choose else 0) at e1
    rw [dite_eq_left h, dite_eq_left h] at e1
    rw [← f.2 _ _ h.choose_spec, ← g.2 _ _ h.choose_spec, e1]
  have := LinearMap.finrank_le_finrank_of_injective hJ
  rwa [finrank_fintype_fun_eq_card] at this

omit [DecidableEq H] in
/-- After the constants are removed the dimension drops. -/
lemma finrank_map_ka (F : Type*) [Field F] [CharP F 2] [Fintype K] (hne : Nonempty H)
    (ρ : H × Fin 6 → K) : finrank F ((fcS F ρ).map ka) + 1 ≤ Fintype.card K := by
  have h1 := finrank_fcS F ρ
  let g : fcS F ρ →ₗ[F] (H × Fin 6 → F) := ka.domRestrict (fcS F ρ)
  have h2 : (fcS F ρ).map ka = LinearMap.range g := (LinearMap.range_domRestrict _ _).symm
  have h3 : 1 ≤ finrank F (LinearMap.ker g) := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨⟨fun _ => 1, fun _ _ _ => rfl⟩, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]; funext x
      exact add_self _
    · intro h
      obtain ⟨h0⟩ := hne
      exact one_ne_zero (congrFun (congrArg (fun z => z.1.1) h) (h0, 0))
  have h4 := LinearMap.finrank_range_add_finrank_ker g
  rw [h2]; omega

/-- The count: no solution that is constant on the fibres is nonconstant on every hexagon. -/
theorem not_all_nc [Fintype K] {ρ : H × Fin 6 → K} (G : Rot τ) (hρ : ∀ x, ρ (τ x) = ρ x)
    (hcard : 2 * Fintype.card K ≤ 3 * Fintype.card H) (hne : Nonempty H)
    {P : H → Fin 3 → Rat2 (H × Bool)} (hP : Fc ρ (val gu gv P)) (hn : ∀ h, NC (P h)) : False := by
  classical
  have hP' : P ∈ GSol τ := fun x => hP _ _ (hρ x)
  let S := blkS P fun h k => Lk.symm G.inv G.ne hP' hn
  let B := Quotient S
  let bl : H → B := fun h => Quotient.mk S h
  have : Fintype B := Fintype.ofFinite _
  have hB : BlockMap P B bl := ⟨Quotient.mk_surjective, fun h k => ⟨fun e => Quotient.exact e,
    fun e => Quotient.sound e⟩⟩
  let F := Rat2 (Bool × H × Bool)
  have hL : ∀ s, vec P s ∈ (fcS F ρ).map ka := fun s => by
    refine ⟨vl P s, fun x y e => ?_, rfl⟩
    have := congrArg (sh s) (hP x y e)
    simpa [vl, Girth6.val, shP] using this
  have h1 := le_finrank_ZT hB G hP' hn (fun _ => True)
  have h2 := ZT_le hB G hP' hn (fun _ => True) _ hL
  have h3 := Submodule.finrank_mono h2
  let M : Submodule F (H × Fin 6 → F) := (fcS F ρ).map ka
  have h4 : finrank F (LinearMap.range (mm P bl) ⊔ M : Submodule _ _)
      ≤ finrank F (LinearMap.range (mm P bl)) + finrank F M :=
    Submodule.finrank_add_le_finrank_add_finrank _ _
  have h5 := LinearMap.finrank_range_le (mm P bl)
  rw [finrank_fintype_fun_eq_card] at h5
  have h6 : finrank F M + 1 ≤ Fintype.card K := finrank_map_ka F hne ρ
  have h7 := hB.card G hP' hn
  have h8 : (Finset.univ.filter fun _ : H => True).card = Fintype.card H := by simp
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have h1' : 2 * Fintype.card H ≤ finrank F (ZT P bl fun _ => True) := by
    refine le_trans (le_of_eq ?_) h1
    rw [← h8]; congr 2; ext; simp
  change finrank F (ZT P bl fun _ => True)
    ≤ finrank F (LinearMap.range (mm P bl) ⊔ M : Submodule _ _) at h3
  change finrank F (LinearMap.range (mm P bl)) ≤ _ at h5
  omega

/-- With enough symmetry, every solution that is constant on the fibres is constant on every
hexagon. -/
theorem fiber_const [Fintype K] {ρ : H × Fin 6 → K} (G : Rot τ) (hρ : ∀ x, ρ (τ x) = ρ x)
    (htr : ∀ h k, ∃ g : Sym τ, g.σ h = k ∧ ∀ x y, ρ (g.app x) = ρ (g.app y) → ρ x = ρ y)
    (hcard : 2 * Fintype.card K ≤ 3 * Fintype.card H)
    {P : H → Fin 3 → Rat2 (H × Bool)} (hP : Fc ρ (val gu gv P)) (h : H) : ¬ NC (P h) := by
  classical
  intro hh
  let F := Rat2 (H × Bool)
  let S : Submodule F (H → Fin 3 → F) :=
    { carrier := {Q | Fc ρ (val gu gv Q)}
      zero_mem' := fun x y _ => by simp [Girth6.val]
      add_mem' := fun {Q Q'} a b x y e => by
        have h1 := a x y e; have h2 := b x y e
        simp only [Girth6.val, Pi.add_apply] at *
        linear_combination h1 + h2
      smul_mem' := fun c Q a x y e => by
        have h1 := a x y e
        simp only [Girth6.val, Pi.smul_apply, smul_eq_mul] at *
        linear_combination c * h1 }
  let N : H → Submodule F S := fun k =>
    { carrier := {Q | ¬ NC (Q.1 k)}
      zero_mem' := by simp [NC]
      add_mem' := by
        intro Q Q' hQ hQ'
        simp only [NC, Set.mem_ofPred_eq, not_or, not_not, Submodule.coe_add, Pi.add_apply] at *
        exact ⟨by linear_combination hQ.1 + hQ'.1, by linear_combination hQ.2 + hQ'.2⟩
      smul_mem' := by
        intro c Q hQ
        simp only [NC, Set.mem_ofPred_eq, not_or, not_not, Submodule.coe_smul, Pi.smul_apply,
          smul_eq_mul] at *
        exact ⟨by linear_combination c * hQ.1, by linear_combination c * hQ.2⟩ }
  have hN : ∀ k, N k ≠ ⊤ := by
    intro k hk
    obtain ⟨g, rfl, hg⟩ := htr h k
    have h1 : Fc ρ (val gu gv (g.act P)) := by
      intro x y e
      obtain ⟨x, rfl⟩ := g.app_surj x
      obtain ⟨y, rfl⟩ := g.app_surj y
      rw [g.act_val, g.act_val, hP x y (hg x y e)]
    have h2 : (⟨g.act P, h1⟩ : S) ∈ N (g.σ h) := hk ▸ Submodule.mem_top
    exact h2 (g.act_nc.2 hh)
  have : Nonempty (H × Bool) := ⟨(h, true)⟩
  refine not_exists.2 (fun (Q : S) hQ => not_all_nc G hρ hcard ⟨h⟩ Q.2 hQ) ?_
  by_contra hcon
  push Not at hcon
  have hcover : ⋃ k, (N k : Set S) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro Q
    obtain ⟨k, hk⟩ := hcon Q
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  exact hN k hk

/-! ### From generic weights to a choice of matchings -/

section Choice
variable {F : Type*} [Field F] [CharP F 2]

/-- The only solutions that are constant on the fibres are the constants. -/
def Only (F : Type*) [Field F] (τ : H × Fin 6 → H × Fin 6) (ρ : H × Fin 6 → K) (u v : H → F) :
    Prop := ∀ f ∈ Nf τ u v, Fc ρ f → ∀ x y, f x = f y

lemma nc_of_ne {p : Fin 3 → F} {x y : Fin 3} (h : p x ≠ p y) : NC p := (Sym.nc_iff p).2 ⟨x, y, h⟩

lemma only_step {ρ : H × Fin 6 → K} (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (u v : H → F)
    (h₀ : H) (huv : u h₀ + v h₀ ≠ 0) (hC : Only F τ ρ u v) :
    Only F τ ρ (Function.update u h₀ 1) (Function.update v h₀ 0) ∨
    Only F τ ρ (Function.update u h₀ 0) (Function.update v h₀ 1) := by
  by_contra hcon
  simp only [Only, not_or, not_forall] at hcon
  obtain ⟨⟨fa, hfa, ra, xa, ya, na⟩, ⟨fb, hfb, rb, xb, yb, nb⟩⟩ := hcon
  have hconst : ∀ (u' v' : H → F), (∀ h, h ≠ h₀ → u' h = u h ∧ v' h = v h) → ∀ f ∈ Nf τ u' v',
      Fc ρ f → (∀ i, f (h₀, i) = f (h₀, 0)) → ∀ x y, f x = f y := by
    intro u' v' hh f hf hr hc
    refine hC f ⟨hf.1, fun h => ?_⟩ hr
    by_cases e : h = h₀
    · subst e
      refine ⟨fun _ => f (h, 0) / (u h + v h), fun i => ?_⟩
      rw [hc i]; field_simp
    · obtain ⟨p, hp⟩ := hf.2 h
      exact ⟨p, fun i => by rw [hp i, (hh h e).1, (hh h e).2]⟩
  obtain ⟨pa, hpa⟩ := hfa.2 h₀
  obtain ⟨pb, hpb⟩ := hfb.2 h₀
  simp only [Function.update_self, one_mul, zero_mul, add_zero, zero_add] at hpa hpb
  have ea : NC pa := by
    by_contra h
    apply na
    refine hconst _ _ (fun h hh => by simp [hh]) fa hfa ra (fun i => ?_) _ _
    by_contra h'
    rw [hpa, hpa] at h'
    exact h (nc_of_ne h')
  have eb : NC pb := by
    by_contra h
    apply nb
    refine hconst _ _ (fun h hh => by simp [hh]) fb hfb rb (fun i => ?_) _ _
    by_contra h'
    rw [hpb, hpb] at h'
    exact h (nc_of_ne h')
  have hbr : br pa pb = 0 := by
    have := Nf_iso inv ne (h₀ := h₀) (u := Function.update u h₀ 1) (v := Function.update v h₀ 0)
      (u' := Function.update u h₀ 0) (v' := Function.update v h₀ 1)
      (fun h hh => by simp [hh]) hfa hfb (p := pa) (q := pb)
      (fun i => by rw [hpa i]; simp) (fun i => by rw [hpb i]; simp)
    simpa using this
  obtain ⟨c, hc⟩ := exists_scal eb (by rw [br_comm]; exact hbr)
  -- a combination of the two solves the original system
  have two := two0 (F := F)
  let q : Fin 3 → F := fun x => pa x + v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)
  have hgp : ∀ i, u h₀ * fa (h₀, i) + v h₀ * c * fb (h₀, i)
      = u h₀ * q (sa i) + v h₀ * q (sb i) := by
    intro i
    have e : ∀ x, c * pb x = pa x + (pa 2 + c * pb 2) := by
      intro x; fin_cases x
      · change c * pb 0 = pa 0 + _; linear_combination - hc.1 - (c * pb 2) * two
      · change c * pb 1 = pa 1 + _; linear_combination - hc.2 - (c * pb 2) * two
      · change c * pb 2 = pa 2 + _; linear_combination - pa 2 * two
    rw [hpa, hpb, mul_assoc, e]
    simp only [q]
    field_simp
    ring
  have hg := hC (u h₀ • fa + (v h₀ * c) • fb) ⟨fun x => by simp [hfa.1 x, hfb.1 x], fun h => by
    by_cases e : h = h₀
    · subst e; exact ⟨q, hgp⟩
    · obtain ⟨p, hp⟩ := hfa.2 h
      obtain ⟨p', hp'⟩ := hfb.2 h
      refine ⟨u h₀ • p + (v h₀ * c) • p', fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, hp', Function.update_of_ne e]
      ring⟩ (fun x y e => by simp [ra x y e, rb x y e])
  refine nc_val huv (p := q) ?_ fun i => ?_
  · refine ea.imp (fun h h' => h ?_) (fun h h' => h ?_)
    · linear_combination h' - (v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)) * two
    · linear_combination h' - (v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)) * two
  · rw [← hgp, ← hgp]; exact hg _ _

theorem only_choice {ρ : H × Fin 6 → K} (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (u v : H → F)
    (huv : ∀ h, u h + v h ≠ 0) (hC : Only F τ ρ u v) : ∃ c : H → Bool,
      Only F τ ρ (fun h => if c h then (1 : F) else 0) (fun h => if c h then (0 : F) else 1) := by
  have key : ∀ s : Finset H, ∃ u' v' : H → F, (∀ h, u' h + v' h ≠ 0) ∧
      (∀ h ∈ s, (u' h = 1 ∧ v' h = 0) ∨ (u' h = 0 ∧ v' h = 1)) ∧ Only F τ ρ u' v' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨u, v, huv, by simp, hC⟩
    | insert h₀ s _ ih =>
      obtain ⟨u', v', h1, h2, h3⟩ := ih
      rcases only_step inv ne u' v' h₀ (h1 h₀) h3 with h4 | h4
      · refine ⟨_, _, fun h => ?_, fun h hh => ?_, h4⟩
        · by_cases e : h = h₀
          · subst e; simp
          · simpa [e] using h1 h
        · by_cases e : h = h₀
          · subst e; left; simp
          · simpa [e] using h2 h ((Finset.mem_insert.1 hh).resolve_left e)
      · refine ⟨_, _, fun h => ?_, fun h hh => ?_, h4⟩
        · by_cases e : h = h₀
          · subst e; simp
          · simpa [e] using h1 h
        · by_cases e : h = h₀
          · subst e; right; simp
          · simpa [e] using h2 h ((Finset.mem_insert.1 hh).resolve_left e)
  classical
  obtain ⟨u', v', -, h2, h3⟩ := key univ
  refine ⟨fun h => decide (u' h = 1), ?_⟩
  have e1 : (fun h => if decide (u' h = 1) = true then (1 : F) else 0) = u' := by
    funext h
    rcases h2 h (mem_univ h) with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a]
  have e2 : (fun h => if decide (u' h = 1) = true then (0 : F) else 1) = v' := by
    funext h
    rcases h2 h (mem_univ h) with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
  rw [e1, e2]
  exact h3

end Choice

end TwoGen
