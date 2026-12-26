import Girth6.Cut
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Dimension of the space of functions on links that are constant at each blue hexagon and have
sum zero at each red one. -/

open Finset Module

namespace Girth6

/-- Rank from below, by naming everything that is orthogonal to the range. -/
lemma ann_dim {F X Y Z : Type*} [Field F] [Fintype X] [Fintype Y] [AddCommGroup Z] [Module F Z]
    (g : Z →ₗ[F] (X → F)) (m : (Y → F) →ₗ[F] (X → F))
    (hA : ∀ l : X → F, (∀ z, ∑ x, l x * g z x = 0) → ∃ c, m c = l) :
    Fintype.card X ≤ finrank F (LinearMap.range g) + Fintype.card Y := by
  classical
  let d : (X → F) →ₗ[F] Dual F (X → F) :=
    { toFun := fun l => ∑ x, l x • LinearMap.proj x
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [mul_smul, Finset.smul_sum] }
  have hd : ∀ l f, d l f = ∑ x, l x * f x := fun l f => by simp [d]
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range g)
  have h2 : (LinearMap.range g).dualAnnihilator ≤ LinearMap.range (d ∘ₗ m) := by
    intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    have h3 : ∀ f, φ f = ∑ x, φ (Pi.single x 1) * f x := fun f => by
      conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : (Pi.single x (f x) : X → F) = f x • Pi.single x 1 := by
        ext y; by_cases h : y = x
        · subst h; simp
        · simp [h]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    obtain ⟨c, hc⟩ := hA (fun x => φ (Pi.single x 1)) fun z => by
      rw [← h3]; exact hφ _ ⟨z, rfl⟩
    refine ⟨c, ?_⟩
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, hc, hd, h3]
  have h3 := Submodule.finrank_mono h2
  have h4 := LinearMap.finrank_range_le (d ∘ₗ m)
  rw [finrank_fintype_fun_eq_card] at h1 h4
  omega

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- Hexagons of the same colour joined by a link. -/
def mono (τ : H × Fin 6 → H × Fin 6) (red : H → Prop) : SimpleGraph H :=
  SimpleGraph.fromRel fun h k => (red h ↔ red k) ∧ ∃ i, (τ (h, i)).1 = k

/-- Functions on link ends that agree along links, are constant on blue hexagons and have sum zero
on red ones. -/
def AT (F : Type*) [Field F] (τ : H × Fin 6 → H × Fin 6) (red : H → Prop) :
    Submodule F (H × Fin 6 → F) where
  carrier := {f | (∀ x, f (τ x) = f x) ∧ (∀ h, ¬ red h → ∀ i, f (h, i) = f (h, 0)) ∧
    ∀ h, red h → ∑ i, f (h, i) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun x => by simp [h1 x, h1' x], fun h hh i => by simp [h2 h hh i, h2' h hh i], ?_⟩
    intro h hh
    simp [Finset.sum_add_distrib, h3 h hh, h3' h hh]
  smul_mem' := by
    rintro c f ⟨h1, h2, h3⟩
    refine ⟨fun x => by simp [h1 x], fun h hh i => by simp [h2 h hh i], ?_⟩
    intro h hh
    simp [← Finset.mul_sum, h3 h hh]

/-- The same without the condition on sums. -/
def PT (F : Type*) [Field F] (τ : H × Fin 6 → H × Fin 6) (red : H → Prop) :
    Submodule F (H × Fin 6 → F) where
  carrier := {f | (∀ x, f (τ x) = f x) ∧ (∀ h, ¬ red h → ∀ i, f (h, i) = f (h, 0))}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun x => by simp [h1 x, h1' x], fun h hh i => by simp [h2 h hh i, h2' h hh i]⟩
  smul_mem' := by
    rintro c f ⟨h1, h2⟩
    exact ⟨fun x => by simp [h1 x], fun h hh i => by simp [h2 h hh i]⟩

open Classical in
/-- Ends of links between two red hexagons. -/
noncomputable def rr (τ : H × Fin 6 → H × Fin 6) (red : H → Prop) : ℕ :=
  (univ.filter fun x : H × Fin 6 => red x.1 ∧ red (τ x).1).card

open Classical in
noncomputable instance (red : H → Prop) : Fintype (mono τ red).ConnectedComponent :=
  Fintype.ofFinite _

open Classical in
/-- `dim AT + #red ≤ #components + #(red links)`, in doubled form. -/
theorem finrank_AT_le (F : Type*) [Field F] [CharP F 2] (inv : ∀ x, τ (τ x) = x)
    (ne : ∀ x, τ x ≠ x) (red : H → Prop) :
    2 * (finrank F (AT F τ red) + (univ.filter red).card)
      ≤ 2 * Fintype.card (mono τ red).ConnectedComponent + rr τ red := by
  -- each component has one colour
  let Γ := mono τ red
  have hcol : ∀ h k, Γ.Reachable h k → (red h ↔ red k) := by
    intro h k hhk
    obtain ⟨w⟩ := hhk
    induction w with
    | nil => exact Iff.rfl
    | cons hadj _ ih =>
      refine Iff.trans ?_ ih
      rcases hadj.2 with h | h
      · exact h.1
      · exact h.1.symm
  have hlink : ∀ x : H × Fin 6, (red x.1 ↔ red (τ x).1) → Γ.Reachable x.1 (τ x).1 := by
    intro x hx
    by_cases h : x.1 = (τ x).1
    · rw [← h]
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl ⟨hx, x.2, rfl⟩⟩
  let cr : Γ.ConnectedComponent → Prop := fun c => red c.out
  have hcr : ∀ h, cr (Γ.connectedComponentMk h) ↔ red h := fun h =>
    hcol _ _ (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (Γ.connectedComponentMk h)))
  -- an order on the ends, to choose one end of each link
  let e := Fintype.equivFin (H × Fin 6)
  let L := {x : H × Fin 6 // (red x.1 ∧ red (τ x).1) ∧ e x < e (τ x)}
  have hL : 2 * Fintype.card L = rr τ red := by
    have h1 : Fintype.card L = (univ.filter fun x : H × Fin 6 =>
        (red x.1 ∧ red (τ x).1) ∧ e x < e (τ x)).card := Fintype.card_subtype _
    have h2 : (univ.filter fun x : H × Fin 6 => (red x.1 ∧ red (τ x).1) ∧ e x < e (τ x)).card
        = (univ.filter fun x : H × Fin 6 => (red x.1 ∧ red (τ x).1) ∧ ¬ e x < e (τ x)).card := by
      refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at *
        rw [inv]; exact ⟨hx.1.symm, not_lt.2 hx.2.le⟩
      · intro x _ y _ h; rw [← inv x, h, inv]
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at *
        refine ⟨τ x, ?_, inv x⟩
        rw [inv]
        exact ⟨hx.1.symm, lt_of_le_of_ne (not_lt.1 hx.2) fun h => ne x (e.injective h)⟩
    have h3 := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun x : H × Fin 6 => red x.1 ∧ red (τ x).1) (fun x => e x < e (τ x))
    rw [Finset.filter_filter, Finset.filter_filter] at h3
    unfold rr; omega
  -- `PT` embeds in functions on blue components and red links
  let J : PT F τ red →ₗ[F] ({c // ¬ cr c} → F) × (L → F) :=
    { toFun := fun f => (fun c => f.1 (c.1.out, 0), fun x => f.1 x.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hJ : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf1, hf2⟩ h0
    have h1 : ∀ c : Γ.ConnectedComponent, ¬ cr c → f (c.out, 0) = 0 := fun c hc =>
      congrFun (congrArg Prod.fst h0) ⟨c, hc⟩
    have h2 : ∀ x : L, f x.1 = 0 := fun x => congrFun (congrArg Prod.snd h0) x
    have hreach : ∀ h k, Γ.Reachable h k → ¬ red h → f (h, 0) = f (k, 0) := by
      intro h k hhk
      obtain ⟨w⟩ := hhk
      induction w with
      | nil => exact fun _ => rfl
      | @cons a b c hadj _ ih =>
        intro ha
        have hb : ¬ red b := fun hb => ha ((hcol _ _ hadj.reachable).2 hb)
        rw [← ih hb]
        rcases hadj.2 with ⟨-, i, hi⟩ | ⟨-, i, hi⟩
        · have := hf1 (a, i)
          rw [hf2 a ha i] at this
          rw [← this, ← hf2 b hb (τ (a, i)).2, ← hi]
        · have := hf1 (b, i)
          rw [hf2 b hb i] at this
          rw [← this, ← hf2 a ha (τ (b, i)).2, ← hi]
    have hblue : ∀ x : H × Fin 6, ¬ red x.1 → f x = 0 := fun x hx => by
      have h3 := hf2 x.1 hx x.2
      have h4 := SimpleGraph.ConnectedComponent.exact (Quot.out_eq (Γ.connectedComponentMk x.1))
      have h5 := hreach _ _ h4.symm hx
      have h6 := h1 _ (fun h => hx ((hcr x.1).1 h))
      exact h3.trans (h5.trans h6)
    apply Subtype.ext
    funext x
    change f x = 0
    by_cases h3 : red x.1
    · by_cases h4 : red (τ x).1
      · rcases lt_trichotomy (e x) (e (τ x)) with h5 | h5 | h5
        · exact h2 ⟨x, ⟨h3, h4⟩, h5⟩
        · exact absurd (e.injective h5).symm (ne x)
        · rw [← hf1]
          exact h2 ⟨τ x, ⟨h4, by rwa [inv]⟩, by rwa [inv]⟩
      · rw [← hf1]; exact hblue _ h4
    · exact hblue x h3
  have hJd := LinearMap.finrank_le_finrank_of_injective hJ
  rw [Module.finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at hJd
  -- the sums at the red hexagons
  let E : PT F τ red →ₗ[F] ({h // red h} → F) :=
    { toFun := fun f h => ∑ i, f.1 (h.1, i)
      map_add' := fun f g => by funext h; simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by funext h; simp [Finset.mul_sum] }
  have hE : ∀ (f : PT F τ red) h, E f h = ∑ i, f.1 (h.1, i) := fun _ _ => rfl
  let m : ({c // cr c} → F) →ₗ[F] ({h // red h} → F) :=
    { toFun := fun c h => c ⟨Γ.connectedComponentMk h.1, (hcr _).2 h.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrank := ann_dim E m (by
    intro l hl
    -- `l` is constant on red components
    have h1 : ∀ x : H × Fin 6, ∀ (h1 : red x.1) (h2 : red (τ x).1),
        l ⟨x.1, h1⟩ = l ⟨(τ x).1, h2⟩ := by
      intro x h1 h2
      let f : PT F τ red := ⟨fun y => if y = x ∨ y = τ x then 1 else 0, by
        constructor
        · intro y
          have : (τ y = x ∨ τ y = τ x) ↔ (y = x ∨ y = τ x) := by
            constructor
            · rintro (h | h)
              · right; rw [← h, inv]
              · left; rw [← inv y, h, inv]
            · rintro (rfl | rfl)
              · right; rfl
              · left; exact inv x
          simp only [this]
        · intro h hh i
          have : ∀ i, ¬ ((h, i) = x ∨ (h, i) = τ x) := by
            rintro i (h' | h')
            · exact hh (by rw [← h'] at h1; exact h1)
            · exact hh (by rw [← h'] at h2; exact h2)
          simp only [this, if_false]⟩
      have h3 := hl f
      have h4 : ∀ h : {h // red h}, E f h
          = (if h.1 = x.1 then 1 else 0) + (if h.1 = (τ x).1 then 1 else 0) := by
        intro h
        rw [hE]
        have h5 : ∀ i, f.1 (h.1, i) = (if i = x.2 then (if h.1 = x.1 then 1 else 0) else 0)
            + (if i = (τ x).2 then (if h.1 = (τ x).1 then 1 else 0) else 0) := by
          intro i
          have hne := ne x
          change (if (h.1, i) = x ∨ (h.1, i) = τ x then (1 : F) else 0) = _
          by_cases a : (h.1, i) = x
          · have b : ¬ (h.1, i) = τ x := fun b => hne (b.symm.trans a)
            have a' := a
            rw [Prod.ext_iff] at a b
            simp only [] at a b
            rw [if_pos (Or.inl a'), if_pos a.2, if_pos a.1]
            by_cases c : i = (τ x).2
            · rw [if_pos c, if_neg (fun d => b ⟨d, c⟩), add_zero]
            · rw [if_neg c, add_zero]
          · by_cases b : (h.1, i) = τ x
            · have b' := b
              rw [Prod.ext_iff] at a b
              simp only [] at a b
              rw [if_pos (Or.inr b'), if_pos b.2, if_pos b.1]
              by_cases c : i = x.2
              · rw [if_pos c, if_neg (fun d => a ⟨d, c⟩), zero_add]
              · rw [if_neg c, zero_add]
            · rw [if_neg (by tauto)]
              rw [Prod.ext_iff] at a b
              simp only [not_and] at a b
              by_cases c : i = x.2 <;> by_cases d : i = (τ x).2
              · rw [if_pos c, if_pos d, if_neg (fun e => a e c), if_neg (fun e => b e d), add_zero]
              · rw [if_pos c, if_neg d, if_neg (fun e => a e c), add_zero]
              · rw [if_neg c, if_pos d, if_neg (fun e => b e d), add_zero]
              · rw [if_neg c, if_neg d, add_zero]
        rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp
      simp only [h4, mul_add, Finset.sum_add_distrib] at h3
      have h6 : ∀ (k : H) (hk : red k), ∑ h : {h // red h}, l h * (if h.1 = k then 1 else 0)
          = l ⟨k, hk⟩ := by
        intro k hk
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro b _ hb
          rw [if_neg (fun h => hb (Subtype.ext h)), mul_zero]
        · simp
      rw [h6 _ h1, h6 _ h2] at h3
      exact eq_of_add h3
    have h2 : ∀ h k, Γ.Reachable h k → ∀ (a : red h) (b : red k), l ⟨h, a⟩ = l ⟨k, b⟩ := by
      intro h k hhk
      obtain ⟨w⟩ := hhk
      induction w with
      | nil => exact fun _ _ => rfl
      | @cons a b c hadj _ ih =>
        intro ha hc
        have hb : red b := (hcol _ _ hadj.reachable).1 ha
        rw [← ih hb hc]
        rcases hadj.2 with ⟨-, i, hi⟩ | ⟨-, i, hi⟩
        · subst hi; exact h1 (a, i) ha hb
        · subst hi; exact (h1 (b, i) hb ha).symm
    refine ⟨fun c => l ⟨c.1.out, c.2⟩, ?_⟩
    funext h
    exact h2 _ _ (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)) _ _)
  -- `AT` is the kernel
  have hker : finrank F (AT F τ red) ≤ finrank F (LinearMap.ker E) := by
    let I : AT F τ red →ₗ[F] LinearMap.ker E :=
      { toFun := fun f => ⟨⟨f.1, f.2.1, f.2.2.1⟩, by
          rw [LinearMap.mem_ker]; funext h; exact f.2.2.2 h.1 h.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := I)
    intro f g h
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  have hrn := LinearMap.finrank_range_add_finrank_ker E
  have hc1 : Fintype.card {h // red h} = (univ.filter red).card := Fintype.card_subtype _
  have hc2 := Fintype.card_subtype_compl cr
  have hc3 := Fintype.card_subtype_le cr
  have : Fintype.card Γ.ConnectedComponent = Fintype.card (mono τ red).ConnectedComponent := rfl
  omega

end Girth6
