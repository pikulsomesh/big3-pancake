import Girth6.Blocks

/-! Symmetries of a system of hexagons, and the proof that blocks have at least four hexagons. -/

open Finset

namespace Girth6

/-- A symmetry: it permutes the hexagons by `σ`; on the hexagon `h` it permutes the three slots by
`π h` and exchanges the two matchings if `fl h`. -/
structure Sym {H : Type*} (τ : H × Fin 6 → H × Fin 6) where
  σ : Equiv.Perm H
  π : H → Equiv.Perm (Fin 3)
  fl : H → Bool
  j : H → Fin 6 → Fin 6
  ha : ∀ h i, sa (j h i) = π h (if fl h then sb i else sa i)
  hb : ∀ h i, sb (j h i) = π h (if fl h then sa i else sb i)
  comm : ∀ h i, τ (σ h, j h i) = (σ (τ (h, i)).1, j (τ (h, i)).1 (τ (h, i)).2)

namespace Sym

variable {H : Type*} {τ : H × Fin 6 → H × Fin 6}

/-- The action on vertices. -/
def app (g : Sym τ) (x : H × Fin 6) : H × Fin 6 := (g.σ x.1, g.j x.1 x.2)

lemma app_comm (g : Sym τ) (x : H × Fin 6) : τ (g.app x) = g.app (τ x) := g.comm x.1 x.2

lemma slot_inj : ∀ i i' : Fin 6, sa i = sa i' → sb i = sb i' → i = i' := by decide

lemma j_inj (g : Sym τ) (h : H) : Function.Injective (g.j h) := by
  intro i i' hi
  have h1 := g.ha h i
  have h2 := g.hb h i
  rw [hi, g.ha] at h1
  rw [hi, g.hb] at h2
  have h1' := (g.π h).injective h1
  have h2' := (g.π h).injective h2
  cases hf : g.fl h <;> simp only [hf, if_true, if_false, Bool.false_eq_true] at h1' h2'
  · exact slot_inj _ _ h1'.symm h2'.symm
  · exact slot_inj _ _ h2'.symm h1'.symm

lemma app_inj (g : Sym τ) : Function.Injective g.app := by
  rintro ⟨h, i⟩ ⟨h', i'⟩ hx
  simp only [app, Prod.mk.injEq] at hx
  obtain ⟨h1, h2⟩ := hx
  have := g.σ.injective h1
  subst this
  rw [g.j_inj h h2]

lemma app_surj [Finite H] (g : Sym τ) : Function.Surjective g.app :=
  Finite.surjective_of_injective g.app_inj

/-- Composition, `g` after `g'`. -/
def comp (g g' : Sym τ) : Sym τ where
  σ := g'.σ.trans g.σ
  π := fun h => (g'.π h).trans (g.π (g'.σ h))
  fl := fun h => xor (g.fl (g'.σ h)) (g'.fl h)
  j := fun h i => g.j (g'.σ h) (g'.j h i)
  ha := fun h i => by
    rw [g.ha, Equiv.trans_apply, g'.ha, g'.hb]
    cases g.fl (g'.σ h) <;> cases g'.fl h <;> simp
  hb := fun h i => by
    rw [g.hb, Equiv.trans_apply, g'.ha, g'.hb]
    cases g.fl (g'.σ h) <;> cases g'.fl h <;> simp
  comm := fun h i => by
    have h1 := g.comm (g'.σ h) (g'.j h i)
    rw [g'.comm h i] at h1
    exact h1

lemma comp_app (g g' : Sym τ) (x : H × Fin 6) : (g.comp g').app x = g.app (g'.app x) := rfl

variable [DecidableEq H]

/-- The action on the field of generic weights. -/
noncomputable def R (g : Sym τ) : Rat2 (H × Bool) →+* Rat2 (H × Bool) :=
  ren (fun x => (g.σ x.1, xor x.2 (g.fl x.1))) fun x y h => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (by simpa using h2)

/-- The action on solutions. -/
noncomputable def act (g : Sym τ) (P : H → Fin 3 → Rat2 (H × Bool)) (k : H) (y : Fin 3) :
    Rat2 (H × Bool) := g.R (P (g.σ.symm k) ((g.π (g.σ.symm k)).symm y))

omit [DecidableEq H] in
lemma act_apply (g : Sym τ) (P : H → Fin 3 → Rat2 (H × Bool)) (h : H) (y : Fin 3) :
    g.act P (g.σ h) (g.π h y) = g.R (P h y) := by
  simp [act]

omit [DecidableEq H] in
lemma act_val (g : Sym τ) (P : H → Fin 3 → Rat2 (H × Bool)) (x : H × Fin 6) :
    val gu gv (g.act P) (g.app x) = g.R (val gu gv P x) := by
  obtain ⟨h, i⟩ := x
  simp only [val, app, g.ha, g.hb, act_apply, map_add, map_mul]
  have h1 : g.R (gu h) = var (g.σ h, xor false (g.fl h)) := ren_var _ _ _
  have h2 : g.R (gv h) = var (g.σ h, xor true (g.fl h)) := ren_var _ _ _
  rw [h1, h2]
  cases g.fl h
  · simp [gu, gv]
  · simp [gu, gv]; ring

omit [DecidableEq H] in
lemma act_mem [Finite H] (g : Sym τ) {P : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) :
    g.act P ∈ GSol τ := by
  intro x
  obtain ⟨x, rfl⟩ := g.app_surj x
  rw [g.app_comm, act_val, act_val, hP x]

/-- Being constant does not depend on the slot that is used for comparison. -/
lemma nc_iff {F : Type*} [Field F] [CharP F 2] (p : Fin 3 → F) :
    NC p ↔ ∃ x y, p x ≠ p y := by
  constructor
  · rintro (h | h)
    · exact ⟨0, 2, fun e => h (by rw [e, add_self])⟩
    · exact ⟨1, 2, fun e => h (by rw [e, add_self])⟩
  · rintro ⟨x, y, h⟩
    by_contra hc
    unfold NC at hc; push Not at hc
    have h0 := eq_of_add hc.1
    have h1 := eq_of_add hc.2
    apply h
    fin_cases x <;> fin_cases y <;> simp [h0, h1]

omit [DecidableEq H] in
lemma act_nc (g : Sym τ) {P : H → Fin 3 → Rat2 (H × Bool)} {h : H} :
    NC (g.act P (g.σ h)) ↔ NC (P h) := by
  rw [nc_iff, nc_iff]
  constructor
  · rintro ⟨x, y, hxy⟩
    refine ⟨(g.π h).symm x, (g.π h).symm y, fun e => hxy ?_⟩
    have h1 := g.act_apply P h ((g.π h).symm x)
    have h2 := g.act_apply P h ((g.π h).symm y)
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2, e]
  · rintro ⟨x, y, hxy⟩
    refine ⟨g.π h x, g.π h y, fun e => hxy ?_⟩
    rw [act_apply, act_apply] at e
    exact g.R.injective e

/-- Permuting the slots does not change the form. -/
lemma br_perm {F : Type*} [Field F] [CharP F 2] (p q : Fin 3 → F) (e : Equiv.Perm (Fin 3)) :
    br (fun x => p (e x)) (fun x => q (e x)) = br p q := by
  have key : ∀ p q : Fin 3 → F, br p q
      = p 0 * q 1 + p 1 * q 0 + p 0 * q 2 + p 2 * q 0 + p 1 * q 2 + p 2 * q 1 := fun p q => by
    unfold br; linear_combination p 2 * q 2 * two0 (F := F)
  have h3 : ∀ e : Equiv.Perm (Fin 3), (e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2) ∨ (e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 1)
      ∨ (e 0 = 1 ∧ e 1 = 0 ∧ e 2 = 2) ∨ (e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0)
      ∨ (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1) ∨ (e 0 = 2 ∧ e 1 = 1 ∧ e 2 = 0) := by decide
  rw [key, key]
  rcases h3 e with h | h | h | h | h | h <;> obtain ⟨h0, h1, h2⟩ := h <;> rw [h0, h1, h2] <;> ring

/-- The symmetry on the doubled field. -/
noncomputable def RR (g : Sym τ) : Rat2 (Bool × H × Bool) →+* Rat2 (Bool × H × Bool) :=
  ren (fun x => (x.1, g.σ x.2.1, xor x.2.2 (g.fl x.2.1))) fun x y h => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    obtain ⟨h0, h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h0 (Prod.ext h1 (by simpa using h2))

lemma RR_sh (g : Sym τ) (s : Finset H) (x : Rat2 (H × Bool)) :
    g.RR (sh s x) = sh (s.map g.σ.toEmbedding) (g.R x) := by
  refine (ren_ren _ _ _ _ x).trans ?_
  refine Eq.trans ?_ (ren_ren _ _ _ _ x).symm
  refine ren_congr _ ?_ x
  funext y
  simp

/-- Linked hexagons are mapped to linked hexagons. -/
lemma lk_act [Fintype H] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (g : Sym τ)
    {P : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) {h k : H}
    (hl : Lk P h k) : Lk P (g.σ h) (g.σ k) := by
  have hQ := g.act_mem hP
  have hm : NC (g.act P (g.σ h)) := g.act_nc.2 (hn h)
  -- the same for the image of the solution
  have h1 : br (shP ∅ (g.act P) (g.σ h)) (shP {g.σ k} (g.act P) (g.σ h)) ≠ 0 := by
    rw [← br_perm _ _ (g.π h)]
    have h2 : ∀ s : Finset H, (fun x => shP (s.map g.σ.toEmbedding) (g.act P) (g.σ h) (g.π h x))
        = fun x => g.RR (shP s P h x) := fun s => by
      funext x
      rw [shP, act_apply, shP, RR_sh]
    have h3 := h2 ∅
    have h4 := h2 {k}
    rw [Finset.map_empty] at h3
    rw [Finset.map_singleton] at h4
    have h5 : br (fun x => g.RR (shP ∅ P h x)) (fun x => g.RR (shP {k} P h x))
        = g.RR (br (shP ∅ P h) (shP {k} P h)) := by simp [br]
    simp only [Equiv.coe_toEmbedding] at h4
    rw [h3, h4, h5]
    exact fun h0 => hl ((map_eq_zero _).1 h0)
  intro h0
  apply h1
  have a1 : ∀ s, br (shP s (g.act P) (g.σ h)) (shP s P (g.σ h)) = 0 := fun s => by
    rw [br_shP, dir_same inv ne hQ hP hm, map_zero]
  have n := fun s => (nc_shP (s := s) (P := P) (h := g.σ h)).2 (hn _)
  exact par_trans (n _) (par_trans (n _) (a1 ∅) h0) (by rw [br_comm]; exact a1 _)

lemma rot_alg {F : Type*} [Field F] [CharP F 2] {p q : Fin 3 → F} {a b A B : F}
    (ha : a = p 0 + p 2) (hb : b = p 1 + p 2) (hA : A = q 0 + q 2) (hB : B = q 1 + q 2)
    (hR : A ≠ 0 ∨ B ≠ 0) (h3 : A * b = B * a) {q' : Fin 3 → F} (h5 : br p q' = 0)
    (e : Equiv.Perm (Fin 3)) (he : ∀ x, e x ≠ x) (h6 : ∀ x, q' (e x) = q x) :
    a * a + a * b + b * b = 0 := by
  have h7 : ∀ e : Equiv.Perm (Fin 3), (∀ x, e x ≠ x) →
      (e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 0) ∨ (e 0 = 2 ∧ e 1 = 0 ∧ e 2 = 1) := by decide
  have two := two0 (F := F)
  unfold br at h5
  rw [← ha, ← hb] at h5
  have q0 := h6 0; have q1 := h6 1; have q2 := h6 2
  rcases h7 _ he with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · rw [e0] at q0; rw [e1] at q1; rw [e2] at q2
    rw [q0, q1, q2] at h5
    have h9 : a * (A + B) + b * B = 0 := by
      rw [hA, hB]; linear_combination h5 + a * q 2 * two
    rcases hR with hR | hR
    · refine (mul_eq_zero.1 (?_ : A * _ = 0)).resolve_left hR
      linear_combination a * h9 + (a + b) * h3
    · refine (mul_eq_zero.1 (?_ : B * _ = 0)).resolve_left hR
      linear_combination b * h9 - a * h3
  · rw [e0] at q0; rw [e1] at q1; rw [e2] at q2
    rw [q0, q1, q2] at h5
    have h9 : a * A + b * (A + B) = 0 := by
      rw [hA, hB]; linear_combination h5 + b * q 2 * two
    rcases hR with hR | hR
    · refine (mul_eq_zero.1 (?_ : A * _ = 0)).resolve_left hR
      linear_combination a * h9 + b * h3
    · refine (mul_eq_zero.1 (?_ : B * _ = 0)).resolve_left hR
      linear_combination b * h9 - (a + b) * h3

/-- A symmetry that rotates `h` by a third of a turn moves one of the weights that the direction
at `h` depends on. -/
lemma no_rot [Fintype H] (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (g : Sym τ)
    {P : H → Fin 3 → Rat2 (H × Bool)} (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h))
    {D : Set H} (hD : ∀ h ∈ D, ∀ k, Lk P h k → k ∈ D)
    {h : H} (hhD : h ∈ D) (hD' : ∀ k ∈ D, Relation.ReflTransGen (Lk P) h k)
    (hfix : ∀ k ∈ D, g.σ k = k ∧ g.fl k = false) (hrot : ∀ x, g.π h x ≠ x) : False := by
  classical
  obtain ⟨c, hc⟩ := block_scal inv ne hP hn hD hhD hD' (Finset.univ.filter (· ∉ D)) (by simp)
  have hc := hc h hhD
  set S := Finset.univ.filter (· ∉ D) with hS
  -- renaming that acts on the first copy only
  have hinj : Function.Injective fun x : Bool × H × Bool =>
      if x.1 then x else (false, g.σ x.2.1, xor x.2.2 (g.fl x.2.1)) := by
    rintro ⟨b, k, d⟩ ⟨b', k', d'⟩ hx
    cases b <;> cases b' <;> simp at hx ⊢
    · obtain ⟨h1, h2⟩ := hx
      subst h1; exact ⟨rfl, by simpa using h2⟩
    · exact hx
  have h1 : ∀ x, ren _ hinj (sh ∅ x) = sh ∅ (g.R x) := fun x => by
    refine (ren_ren _ _ _ _ x).trans ?_
    refine Eq.trans ?_ (ren_ren _ _ _ _ x).symm
    refine ren_congr _ ?_ x
    funext y; simp
  have h2 : ∀ x, ren _ hinj (sh S x) = sh S x := fun x => by
    refine (ren_ren _ _ _ _ x).trans ?_
    refine ren_congr _ ?_ x
    funext ⟨k, d⟩
    by_cases hk : k ∈ D
    · simp [hS, hk, hfix k hk]
    · simp [hS, hk]
  -- the ratio of the two coordinates is fixed
  set p := P h with hp
  have h3 : g.R (p 0 + p 2) * (p 1 + p 2) = g.R (p 1 + p 2) * (p 0 + p 2) := by
    by_cases h0 : p 1 + p 2 = 0
    · rw [h0, map_zero]; ring
    have hr : sh S ((p 0 + p 2) / (p 1 + p 2)) = sh ∅ ((p 0 + p 2) / (p 1 + p 2)) := by
      have e1 := hc.1; have e2 := hc.2
      simp only [shP, ← map_add, ← hp] at e1 e2
      have n1 : sh ∅ (p 1 + p 2) ≠ 0 := (map_ne_zero _).2 h0
      have n2 : sh S (p 1 + p 2) ≠ 0 := (map_ne_zero _).2 h0
      rw [map_div₀, map_div₀, div_eq_div_iff n2 n1, e1, e2]; ring
    have h4 : g.R ((p 0 + p 2) / (p 1 + p 2)) = (p 0 + p 2) / (p 1 + p 2) := by
      apply sh_inj ∅
      rw [← h1, ← hr, h2]
    rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 h0) h0] at h4
    rw [h4]; ring
  -- the image of the solution has the same direction
  have h5 : br p (g.act P h) = 0 := dir_same inv ne hP (g.act_mem hP) (hn h)
  have h6 : ∀ x, g.act P h (g.π h x) = g.R (p x) := fun x => by
    have := g.act_apply P h x
    rwa [(hfix h hhD).1] at this
  have hR : g.R (p 0 + p 2) ≠ 0 ∨ g.R (p 1 + p 2) ≠ 0 :=
    (hn h).imp (map_ne_zero _).2 (map_ne_zero _).2
  have h8 := rot_alg (p := p) (q := fun x => g.R (p x)) rfl rfl (map_add ..) (map_add ..) hR h3 h5
    (g.π h) hrot h6
  obtain ⟨h9, h10⟩ := no_cube_root _ _ h8
  exact (hn h).elim (fun h => h h9) (fun h => h h10)

end Sym

end Girth6
