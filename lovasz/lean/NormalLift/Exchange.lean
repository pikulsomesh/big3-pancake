import HardCase.SymSystem

/-! A family of triples of points with a transitive symmetry, and the first step of the tree theorem:
two points of a triple that is not dead are never identified by the core. -/

open Module Parity PathTheorem

namespace NormalLift

universe u v

section General
variable {F : Type v} [Field F] [Infinite F] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type u} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
variable {α β : ι → Dual F W}

/-- Weights of largest rank at which no pair vanishes on the kernel, unless it lies in the core. -/
lemma exists_generic : ∃ t, Opt α β t ∧ ∀ e, ¬ (α e ∈ core α β ∧ β e ∈ core α β) →
    ∃ f, form α β t f = 0 ∧ ¬ Null α β e f := by
  classical
  let N : ι → Set (ι → F) := fun i => {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ α i f ≠ 0} ∪
    {t | Opt α β t ∧ ∃ f, form α β t f = 0 ∧ β i f ≠ 0}
  obtain ⟨-, t, ht, h⟩ := copen_iInter
    (Finset.univ.filter fun e => ¬ (α e ∈ core α β ∧ β e ∈ core α β)) N (copen_opt α β)
    (exists_opt α β) (fun i _ => (copen_ne α β _).union' (copen_ne α β _)) (fun i hi => by
      by_contra hne
      refine (Finset.mem_filter.1 hi).2 ⟨fun t ht f hf => ?_, fun t ht f hf => ?_⟩ <;> by_contra h0
      · exact hne ⟨t, Or.inl ⟨ht, f, hf, h0⟩⟩
      · exact hne ⟨t, Or.inr ⟨ht, f, hf, h0⟩⟩)
  refine ⟨t, ht, fun e he => ?_⟩
  rcases h e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩) with ⟨-, f, hf, hn⟩ | ⟨-, f, hf, hn⟩
  · exact ⟨f, hf, fun h => hn h.1⟩
  · exact ⟨f, hf, fun h => hn h.2⟩

/-- Changing the weight of `e` moves the kernel along `w`, so the core vanishes at `w`. -/
lemma exists_flat {t : ι → F} (ht : Opt α β t) {e : ι} {f₀ : W} (hf₀ : form α β t f₀ = 0)
    (hn : ¬ Null α β e f₀) :
    ∃ w ∈ (core α β).dualCoannihilator, form α β t w = bfl α β e f₀ := by
  obtain ⟨w, a, M⟩ := exists_move α β ht hf₀ hn
  obtain ⟨s, hs0, hs1, -⟩ := exists_s (F := F) (a w) (Set.finite_empty)
  refine ⟨w, (Submodule.mem_dualCoannihilator _).2 fun m hm => ?_, M.w_eq⟩
  have h1 := hm _ (M.opt ht hs1) _ (M.ker_mem ht s hf₀)
  rw [map_sub, map_smul, map_smul, hm t ht _ hf₀, M.a_one] at h1
  simpa [hs0] using h1

omit [Infinite F] [DecidableEq ι] in
/-- A subspace of the core whose elements are images of common zeros of the core is small. -/
lemma small {t : ι → F} (ht : Opt α β t) {J : Submodule F (Dual F W)} (h1 : J ≤ core α β)
    (h2 : J ≤ (core α β).dualCoannihilator.map (form α β t)) :
    2 * finrank F J + finrank F (LinearMap.ker (form α β t)) ≤ finrank F W := by
  set Z := (core α β).dualCoannihilator with hZ
  have h3 := LinearMap.finrank_range_add_finrank_ker ((form α β t).domRestrict Z)
  rw [LinearMap.range_domRestrict] at h3
  have h4 : finrank F (LinearMap.ker ((form α β t).domRestrict Z))
      = finrank F (LinearMap.ker (form α β t)) := by
    rw [LinearMap.ker_domRestrict]
    refine (Submodule.comapSubtypeEquivOfLe fun f hf => ?_).finrank_eq
    exact (Submodule.mem_dualCoannihilator _).2 fun m hm => hm t ht f hf
  have h5 := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at h5
  have h6 := Submodule.finrank_mono h1
  have h7 := Submodule.finrank_mono h2
  omega

end General

/-- A connected family of triples `{x i, y i, z i}` of points whose symmetries are transitive on the
points. -/
structure TSys {ι P : Type*} (x y z : ι → P) : Prop where
  xy : ∀ i, x i ≠ y i
  xz : ∀ i, x i ≠ z i
  yz : ∀ i, y i ≠ z i
  /-- symmetries are transitive on the points -/
  trans : ∀ q q' : P, ∃ (e : ι ≃ ι) (s : P ≃ P), (∀ i, x (e i) = s (x i)) ∧
    (∀ i, y (e i) = s (y i)) ∧ (∀ i, z (e i) = s (z i)) ∧ s q = q'
  /-- the triples connect the points -/
  conn : ∀ R : Setoid P, (∀ i, R (x i) (y i) ∧ R (x i) (z i)) → ∀ q q', R q q'

section Points
variable {F : Type v} [Field F] {P : Type u} [Fintype P]

variable (F) in
/-- The functional `f q - f p`. -/
def df (p q : P) : Dual F (P → F) :=
  LinearMap.proj (R := F) (φ := fun _ : P => F) q - LinearMap.proj (R := F) (φ := fun _ => F) p

omit [Fintype P] in
@[simp] lemma df_apply (p q : P) (f : P → F) : df F p q f = f q - f p := rfl

omit [Fintype P] in
lemma dl_eq {ι : Type*} (x y : ι → P) (i : ι) : dl (F := F) x y i = df F (x i) (y i) := rfl

lemma dim_add (J : Submodule F (Dual F (P → F))) :
    finrank F J.dualCoannihilator + finrank F J = Fintype.card P := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq J.dualCoannihilator
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, finrank_fintype_fun_eq_card] at h

/-- If every point is identified with another one, at least half of the dimension is used. -/
lemma twins {J : Submodule F (Dual F (P → F))} (h : ∀ p, ∃ q, q ≠ p ∧ df F p q ∈ J) :
    Fintype.card P ≤ 2 * finrank F J := by
  classical
  let Z := J.dualCoannihilator
  let s : Setoid P := ⟨fun p q => ∀ f ∈ Z, f p = f q, fun _ _ _ => rfl,
    fun h f hf => (h f hf).symm, fun h h' f hf => (h f hf).trans (h' f hf)⟩
  have h1 : 2 * Fintype.card (Quotient s) ≤ Fintype.card P := by
    have := Finset.mul_card_image_le_card (s := (Finset.univ : Finset P)) (f := Quotient.mk s) 2
      (fun c _ => by
        obtain ⟨p, rfl⟩ := Quotient.exists_rep c
        obtain ⟨q, hq, hJ⟩ := h p
        rw [← Finset.card_pair hq]
        refine Finset.card_le_card fun r hr => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hr with rfl | rfl
        · exact Quotient.sound fun f hf =>
            sub_eq_zero.1 ((Submodule.mem_dualCoannihilator _).1 hf _ hJ)
        · rfl)
    rwa [Finset.image_univ_of_surjective Quotient.mk_surjective, Finset.card_univ,
      Finset.card_univ] at this
  have h2 : finrank F Z ≤ Fintype.card (Quotient s) := by
    let L : Z →ₗ[F] (Quotient s → F) := LinearMap.pi fun q => (LinearMap.proj q.out).comp Z.subtype
    have hL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      refine Subtype.ext (funext fun p => ?_)
      have h0 : s ((Quotient.mk s p).out) p := Quotient.exact (Quotient.out_eq (Quotient.mk s p))
      have h3 : f.1 (Quotient.mk s p).out = f.1 p := h0 f.1 f.2
      exact h3.symm.trans (congrFun hf (Quotient.mk s p))
    have := LinearMap.finrank_le_finrank_of_injective hL
    rwa [finrank_fintype_fun_eq_card] at this
  have h3 := dim_add J
  change finrank F Z + _ = _ at h3
  omega

end Points

namespace TSys
variable {F : Type v} [Field F] {ι : Type*} {P : Type u} [Fintype ι] [Fintype P]
variable {x y z : ι → P} (H : TSys x y z)

variable (F x y z) in
/-- The core of the system. -/
abbrev K : Submodule F (Dual F (P → F)) := core (dl (F := F) x y) (dl x z)

variable (F x y z) in
/-- The triple identifies its points on every smallest kernel. -/
def Dead (i : ι) : Prop := dl x y i ∈ K F x y z ∧ dl x z i ∈ K F x y z

/-- Symmetries preserve the core. -/
lemma core_sym {e : ι ≃ ι} {s : P ≃ P} (hx : ∀ i, x (e i) = s (x i)) (hy : ∀ i, y (e i) = s (y i))
    (hz : ∀ i, z (e i) = s (z i)) (p q : P) :
    df F (s p) (s q) ∈ K F x y z ↔ df F p q ∈ K F x y z := by
  classical
  constructor
  · intro h
    have := (HardCase.dl_sym (F := F) e s hx hy hz).core_mem h
    convert this using 1
    ext f; simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  · intro h
    have := (HardCase.dl_sym (F := F) (x := x) (y := y) (z := z) e.symm s.symm
      (fun i => by rw [Equiv.eq_symm_apply, ← hx, Equiv.apply_symm_apply])
      (fun i => by rw [Equiv.eq_symm_apply, ← hy, Equiv.apply_symm_apply])
      (fun i => by rw [Equiv.eq_symm_apply, ← hz, Equiv.apply_symm_apply])).core_mem h
    convert this using 1
    ext f; simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

lemma dead_sym {e : ι ≃ ι} {s : P ≃ P} (hx : ∀ i, x (e i) = s (x i)) (hy : ∀ i, y (e i) = s (y i))
    (hz : ∀ i, z (e i) = s (z i)) (i : ι) : Dead F x y z (e i) ↔ Dead F x y z i := by
  simp only [Dead, dl_eq, hx, hy, hz, core_sym hx hy hz]

omit [Fintype P] in
lemma const_ker (t : ι → F) : form (dl (F := F) x y) (dl x z) t (fun _ => 1) = 0 := by
  ext f; simp [form_apply, bf]

lemma one_le_ker [Nonempty P] (t : ι → F) :
    1 ≤ finrank F (LinearMap.ker (form (dl (F := F) x y) (dl x z) t)) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
  intro h
  have h1 : (fun _ : P => (1 : F)) ∈ LinearMap.ker (form (dl (F := F) x y) (dl x z) t) :=
    const_ker t
  rw [h, Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 (Classical.arbitrary P))

variable [Infinite F] [DecidableEq ι]
include H

/-- The core never identifies two points `u i`, `v i` of a triple that is not dead. -/
lemma not_pair {u v : ι → P} (huv : ∀ i, u i ≠ v i)
    (hs : ∀ (e : ι ≃ ι) (s : P ≃ P), (∀ i, x (e i) = s (x i)) → (∀ i, y (e i) = s (y i)) →
      (∀ i, z (e i) = s (z i)) → ∀ i, u (e i) = s (u i) ∧ v (e i) = s (v i))
    (hw : ∀ i f, ¬ Null (dl (F := F) x y) (dl x z) i f → f (v i) = f (u i) →
      ∃ c : F, c ≠ 0 ∧ bfl (dl (F := F) x y) (dl x z) i f = c • df F (u i) (v i))
    {i : ι} (hi : ¬ Dead F x y z i) : df F (u i) (v i) ∉ K F x y z := by
  intro hK
  have : Nonempty P := ⟨x i⟩
  obtain ⟨t, ht, hg⟩ := exists_generic (α := dl (F := F) x y) (β := dl x z)
  have key : ∀ j, ¬ Dead F x y z j → df F (u j) (v j) ∈ K F x y z → df F (u j) (v j) ∈
      (K F x y z).dualCoannihilator.map (form (dl (F := F) x y) (dl x z) t) := by
    intro j hj hjK
    obtain ⟨f, hf, hn⟩ := hg j hj
    obtain ⟨w, hw1, hw2⟩ := exists_flat ht hf hn
    obtain ⟨c, hc, h⟩ := hw j f hn (sub_eq_zero.1 (hjK t ht f hf))
    refine ⟨c⁻¹ • w, Submodule.smul_mem _ _ hw1, ?_⟩
    rw [map_smul, hw2, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h1 := twins (F := F) (J := K F x y z ⊓
      (K F x y z).dualCoannihilator.map (form (dl (F := F) x y) (dl x z) t)) fun p => by
    obtain ⟨e, s, hx, hy, hz, rfl⟩ := H.trans (u i) p
    obtain ⟨h1, h2⟩ := hs e s hx hy hz i
    have h3 : df F (s (u i)) (s (v i)) ∈ K F x y z := (core_sym hx hy hz _ _).2 hK
    refine ⟨s (v i), fun h => huv i (s.injective h).symm, h3, ?_⟩
    have h4 := key (e i) (fun h => hi ((dead_sym hx hy hz i).1 h))
    rw [h1, h2] at h4
    exact h4 h3
  have h2 := small ht (inf_le_left (a := K F x y z)
    (b := (K F x y z).dualCoannihilator.map (form (dl (F := F) x y) (dl x z) t))) inf_le_right
  rw [finrank_fintype_fun_eq_card] at h2
  have := one_le_ker (F := F) (x := x) (y := y) (z := z) t
  omega

/-- The core identifies no two points of a triple that is not dead. -/
lemma not_mem {i : ι} (hi : ¬ Dead F x y z i) : df F (x i) (y i) ∉ K F x y z ∧
    df F (x i) (z i) ∉ K F x y z ∧ df F (y i) (z i) ∉ K F x y z := by
  refine ⟨H.not_pair H.xy (fun e s hx hy hz i => ⟨hx i, hy i⟩) (fun i f hn h => ?_) hi,
    H.not_pair H.xz (fun e s hx hy hz i => ⟨hx i, hz i⟩) (fun i f hn h => ?_) hi,
    H.not_pair H.yz (fun e s hx hy hz i => ⟨hy i, hz i⟩) (fun i f hn h => ?_) hi⟩
  · refine ⟨f (x i) - f (z i), fun h' => hn ⟨by simp [h], by
      rw [dl_apply, sub_eq_zero]; exact (sub_eq_zero.1 h').symm⟩, ?_⟩
    ext g; simp [bfl, h]; ring
  · refine ⟨f (y i) - f (x i), fun h' => hn ⟨by simpa using h', by simp [h]⟩, ?_⟩
    ext g; simp [bfl, h]
  · refine ⟨f (y i) - f (x i), fun h' => hn ⟨by simpa using h', by simpa [h] using h'⟩, ?_⟩
    ext g; simp [bfl, h]; ring

end TSys
end NormalLift
