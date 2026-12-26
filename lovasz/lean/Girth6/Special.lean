import Girth6.Hex

/-! Replacing generic weights by a choice of one matching in each hexagon, without increasing the
dimension. -/

open Finset Module

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}
  {F : Type*} [Field F]

/-- The solutions as functions on link ends. -/
def Nf (τ : H × Fin 6 → H × Fin 6) (u v : H → F) : Submodule F (H × Fin 6 → F) where
  carrier := {f | (∀ x, f (τ x) = f x) ∧
    ∀ h, ∃ p : Fin 3 → F, ∀ i, f (h, i) = u h * p (sa i) + v h * p (sb i)}
  zero_mem' := ⟨by simp, fun h => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun x => by simp [h1 x, h1' x], fun h => ?_⟩
    obtain ⟨p, hp⟩ := h2 h
    obtain ⟨q, hq⟩ := h2' h
    exact ⟨p + q, fun i => by simp only [Pi.add_apply, hp i, hq i]; ring⟩
  smul_mem' := by
    rintro c f ⟨h1, h2⟩
    refine ⟨fun x => by simp [h1 x], fun h => ?_⟩
    obtain ⟨p, hp⟩ := h2 h
    exact ⟨c • p, fun i => by simp only [Pi.smul_apply, smul_eq_mul, hp i]; ring⟩

lemma finrank_Nf_le (u v : H → F) : finrank F (Nf τ u v) ≤ finrank F (Sol τ u v) := by
  let g : Sol τ u v →ₗ[F] (H × Fin 6 → F) :=
    { toFun := fun P x => val u v P.1 x
      map_add' := fun P Q => by
        funext x; simp only [val, Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c P => by
        funext x; simp only [val, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine le_trans (Submodule.finrank_mono ?_) (LinearMap.finrank_range_le g)
  rintro f ⟨h1, h2⟩
  choose p hp using h2
  have h3 : ∀ x, val u v p x = f x := fun x => (hp x.1 x.2).symm
  exact ⟨⟨p, fun x => by rw [h3, h3, h1]⟩, funext h3⟩

variable [CharP F 2]

/-- If `u p(sa) + v p(sb)` is constant then so is `p`. -/
lemma nc_val {u v : F} (huv : u + v ≠ 0) {p : Fin 3 → F} (hp : NC p) :
    ¬ ∀ i, u * p (sa i) + v * p (sb i) = u * p (sa 0) + v * p (sb 0) := by
  intro h
  have key : ∀ u' v' q, (u * v' + v * u') * br p q = 0 := by
    intro u' v' q
    rw [← hex_pair]
    simp only [h]
    simp only [Fin.sum_univ_six, sa, sb, Fin.isValue, Matrix.cons_val]
    linear_combination ((u * p 0 + v * p 1) * (u' + v') * (q 0 + q 1 + q 2)) * two0 (F := F)
  have h2 : ∀ q, br p q = 0 := by
    intro q
    by_cases hv : v = 0
    · have := key 0 1 q
      rw [hv] at this huv
      exact (mul_eq_zero.1 this).resolve_left (by simpa using huv)
    · exact (mul_eq_zero.1 (key 1 0 q)).resolve_left (by simpa using hv)
  rcases hp with hp | hp
  · apply hp; simpa [br] using h2 ![0, 1, 0]
  · apply hp; simpa [br] using h2 ![1, 0, 0]

lemma Nf_iso (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) {u v u' v' : H → F} {h₀ : H}
    (hu : ∀ h, h ≠ h₀ → u h = u' h ∧ v h = v' h) {f g : H × Fin 6 → F} (hf : f ∈ Nf τ u v)
    (hg : g ∈ Nf τ u' v') {p q : Fin 3 → F}
    (hp : ∀ i, f (h₀, i) = u h₀ * p (sa i) + v h₀ * p (sb i))
    (hq : ∀ i, g (h₀, i) = u' h₀ * q (sa i) + v' h₀ * q (sb i)) :
    (u h₀ * v' h₀ + v h₀ * u' h₀) * br p q = 0 := by
  have h1 := sum_link inv ne (fun x => f x * g x) fun x => by rw [hf.1, hg.1]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single h₀] at h1
  · rw [← hex_pair, ← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [hp, hq]
  · intro h _ hh
    obtain ⟨p', hp'⟩ := hf.2 h
    obtain ⟨q', hq'⟩ := hg.2 h
    obtain ⟨e1, e2⟩ := hu h hh
    simp only [hp', hq']
    rw [hex_pair, e1, e2]
    linear_combination u' h * v' h * br p' q' * two0 (F := F)
  · simp

lemma step (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (u v : H → F) (h₀ : H)
    (huv : u h₀ + v h₀ ≠ 0) :
    finrank F (Nf τ (Function.update u h₀ 1) (Function.update v h₀ 0)) ≤ finrank F (Nf τ u v) ∨
    finrank F (Nf τ (Function.update u h₀ 0) (Function.update v h₀ 1)) ≤ finrank F (Nf τ u v) := by
  set ua := Function.update u h₀ 1 with hua
  set va := Function.update v h₀ 0 with hva
  set ub := Function.update u h₀ 0 with hub
  set vb := Function.update v h₀ 1 with hvb
  -- solutions that are constant on `h₀` do not see the weight there
  have hconst : ∀ (u' v' : H → F), (∀ h, h ≠ h₀ → u' h = u h ∧ v' h = v h) → ∀ f ∈ Nf τ u' v',
      (∀ i, f (h₀, i) = f (h₀, 0)) → f ∈ Nf τ u v := by
    intro u' v' hh f hf hc
    refine ⟨hf.1, fun h => ?_⟩
    by_cases e : h = h₀
    · subst e
      refine ⟨fun _ => f (h, 0) / (u h + v h), fun i => ?_⟩
      rw [hc i]; field_simp
    · obtain ⟨p, hp⟩ := hf.2 h
      exact ⟨p, fun i => by rw [hp i, (hh h e).1, (hh h e).2]⟩
  have hae : ∀ h, h ≠ h₀ → ua h = u h ∧ va h = v h := fun h hh => by simp [hua, hva, hh]
  have hbe : ∀ h, h ≠ h₀ → ub h = u h ∧ vb h = v h := fun h hh => by simp [hub, hvb, hh]
  by_cases ca : ∀ f ∈ Nf τ ua va, ∀ i, f (h₀, i) = f (h₀, 0)
  · exact Or.inl (Submodule.finrank_mono fun f hf => hconst _ _ hae f hf (ca f hf))
  by_cases cb : ∀ f ∈ Nf τ ub vb, ∀ i, f (h₀, i) = f (h₀, 0)
  · exact Or.inr (Submodule.finrank_mono fun f hf => hconst _ _ hbe f hf (cb f hf))
  left
  push Not at ca cb
  obtain ⟨fa, hfa, ia, hia⟩ := ca
  obtain ⟨fb, hfb, ib, hib⟩ := cb
  have repa : ∀ f ∈ Nf τ ua va, ∃ p : Fin 3 → F, ∀ i, f (h₀, i) = p (sa i) := fun f hf => by
    obtain ⟨p, hp⟩ := hf.2 h₀
    exact ⟨p, fun i => by rw [hp i]; simp [hua, hva]⟩
  have repb : ∀ f ∈ Nf τ ub vb, ∃ p : Fin 3 → F, ∀ i, f (h₀, i) = p (sb i) := fun f hf => by
    obtain ⟨p, hp⟩ := hf.2 h₀
    exact ⟨p, fun i => by rw [hp i]; simp [hub, hvb]⟩
  have hbr : ∀ f ∈ Nf τ ua va, ∀ p : Fin 3 → F, (∀ i, f (h₀, i) = p (sa i)) →
      ∀ g ∈ Nf τ ub vb, ∀ q : Fin 3 → F, (∀ i, g (h₀, i) = q (sb i)) → br p q = 0 := by
    intro f hf p hp g hg q hq
    have := Nf_iso inv ne (h₀ := h₀) (fun h hh => by
      rw [(hae h hh).1, (hae h hh).2, (hbe h hh).1, (hbe h hh).2]; exact ⟨rfl, rfl⟩) hf hg
      (p := p) (q := q) (fun i => by rw [hp i]; simp [hua, hva])
      (fun i => by rw [hq i]; simp [hub, hvb])
    simpa [hua, hva, hub, hvb] using this
  obtain ⟨pa, hpa⟩ := repa fa hfa
  obtain ⟨pb, hpb⟩ := repb fb hfb
  have na : NC pa := by
    by_contra h
    unfold NC at h; push Not at h
    apply hia
    rw [hpa, hpa]
    have e : ∀ x, pa x = pa 2 := by
      intro x; fin_cases x
      exacts [eq_of_add h.1, eq_of_add h.2, rfl]
    rw [e, e (sa 0)]
  have nb : NC pb := by
    by_contra h
    unfold NC at h; push Not at h
    apply hib
    rw [hpb, hpb]
    have e : ∀ x, pb x = pb 2 := by
      intro x; fin_cases x
      exacts [eq_of_add h.1, eq_of_add h.2, rfl]
    rw [e, e (sb 0)]
  let K : Submodule F (H × Fin 6 → F) := Nf τ u v ⊓
    { carrier := {f | ∀ i, f (h₀, i) = f (h₀, 0)}
      zero_mem' := by simp
      add_mem' := fun h h' i => by simp [h i, h' i]
      smul_mem' := fun c f h i => by simp [h i] }
  have hKa : Nf τ ua va ≤ K ⊔ Submodule.span F {fa} := by
    intro f hf
    obtain ⟨p, hp⟩ := repa f hf
    have h1 := hbr f hf p hp fb hfb pb hpb
    have h2 := hbr fa hfa pa hpa fb hfb pb hpb
    obtain ⟨c, hc⟩ := exists_scal na (par_trans nb h2 (by rw [br_comm]; exact h1))
    have h3 : f - c • fa ∈ Nf τ ua va := Submodule.sub_mem _ hf (Submodule.smul_mem _ c hfa)
    have h4 : ∀ i, (f - c • fa) (h₀, i) = (f - c • fa) (h₀, 0) := by
      intro i
      have e : ∀ x, p x - c * pa x = p 2 - c * pa 2 := by
        have two := two0 (F := F)
        intro x; fin_cases x
        · change p 0 - c * pa 0 = _; linear_combination hc.1 + (c * pa 2 - p 2) * two
        · change p 1 - c * pa 1 = _; linear_combination hc.2 + (c * pa 2 - p 2) * two
        · rfl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp, hpa]
      rw [e, e (sa 0)]
    have h5 : f = (f - c • fa) + c • fa := by abel
    rw [h5]
    exact Submodule.add_mem_sup ⟨hconst _ _ hae _ h3 h4, h4⟩
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self fa))
  -- a combination of the two that solves the original system
  obtain ⟨c, hc⟩ := exists_scal nb (by rw [br_comm]; exact hbr fa hfa pa hpa fb hfb pb hpb)
  let g := u h₀ • fa + (v h₀ * c) • fb
  have hgp : ∀ i, g (h₀, i) = u h₀ * (pa (sa i) + v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀))
      + v h₀ * (pa (sb i) + v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)) := by
    intro i
    have e : ∀ x, c * pb x = pa x + (pa 2 + c * pb 2) := by
      have two := two0 (F := F)
      intro x; fin_cases x
      · change c * pb 0 = pa 0 + _; linear_combination - hc.1 - (c * pb 2) * two
      · change c * pb 1 = pa 1 + _; linear_combination - hc.2 - (c * pb 2) * two
      · change c * pb 2 = pa 2 + _; linear_combination - pa 2 * two
    change u h₀ * fa (h₀, i) + v h₀ * c * fb (h₀, i) = _
    rw [hpa, hpb, mul_assoc, e]
    field_simp
    ring
  have hg : g ∈ Nf τ u v := by
    refine ⟨fun x => by simp [g, hfa.1 x, hfb.1 x], fun h => ?_⟩
    by_cases e : h = h₀
    · subst e
      exact ⟨fun x => pa x + v h * (pa 2 + c * pb 2) / (u h + v h), hgp⟩
    · obtain ⟨p, hp⟩ := hfa.2 h
      obtain ⟨q, hq⟩ := hfb.2 h
      refine ⟨u h₀ • p + (v h₀ * c) • q, fun i => ?_⟩
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, hq]
      rw [(hae h e).1, (hae h e).2, (hbe h e).1, (hbe h e).2]; ring
  have hgK : g ∉ K := by
    rintro ⟨-, h⟩
    refine nc_val huv (p := fun x => pa x + v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)) ?_
      fun i => by rw [← hgp, ← hgp]; exact h i
    have two := two0 (F := F)
    refine na.imp (fun h h' => h ?_) (fun h h' => h ?_)
    · linear_combination h' - (v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)) * two
    · linear_combination h' - (v h₀ * (pa 2 + c * pb 2) / (u h₀ + v h₀)) * two
  have hlt : K < Nf τ u v := lt_of_le_of_ne inf_le_left fun h => hgK (h ▸ hg)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_mono hKa
  have h3 := Submodule.finrank_add_le_finrank_add_finrank K (Submodule.span F {fa})
  have h4 : finrank F (Submodule.span F {fa}) ≤ 1 := by
    have := finrank_span_le_card (R := F) ({fa} : Set (H × Fin 6 → F))
    simpa using this
  omega

/-- A choice of one matching in each hexagon that is at least as good as the given weights. -/
theorem exists_choice (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (u v : H → F)
    (huv : ∀ h, u h + v h ≠ 0) : ∃ c : H → Bool,
      finrank F (Nf τ (fun h => if c h then (1 : F) else 0) (fun h => if c h then (0 : F) else 1))
        ≤ finrank F (Nf τ u v) := by
  have key : ∀ s : Finset H, ∃ u' v' : H → F, (∀ h, u' h + v' h ≠ 0) ∧
      (∀ h ∈ s, (u' h = 1 ∧ v' h = 0) ∨ (u' h = 0 ∧ v' h = 1)) ∧
      finrank F (Nf τ u' v') ≤ finrank F (Nf τ u v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨u, v, huv, by simp, le_rfl⟩
    | insert h₀ s _ ih =>
      obtain ⟨u', v', h1, h2, h3⟩ := ih
      rcases step inv ne u' v' h₀ (h1 h₀) with h4 | h4
      · refine ⟨_, _, fun h => ?_, fun h hh => ?_, h4.trans h3⟩
        · by_cases e : h = h₀
          · subst e; simp
          · simpa [e] using h1 h
        · by_cases e : h = h₀
          · subst e; left; simp
          · simpa [e] using h2 h ((Finset.mem_insert.1 hh).resolve_left e)
      · refine ⟨_, _, fun h => ?_, fun h hh => ?_, h4.trans h3⟩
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

end Girth6
