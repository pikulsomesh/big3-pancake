import PathTheorem.Bound
import PathTheorem.Join
import HardCase.Switch

/-! The theorem of `lovasz/PROOF.md`: a Hamilton path, and a Hamilton cycle when the number of
points is odd. -/

open Module

namespace PathTheorem

open Parity

universe u v

section Prescribe
variable {F : Type v} [Field F] {ι : Type*} {W : Type u} [AddCommGroup W]
  [Module F W] [FiniteDimensional F W]

lemma finrank_common_zeros (α β : ι → Dual F W) (S : Set ι) :
    finrank F (pairSpan F α β S).dualCoannihilator + finrank F (pairSpan F α β S) = finrank F W := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (pairSpan F α β S).dualCoannihilator
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at h

omit [FiniteDimensional F W] in
lemma mem_common_zeros {α β : ι → Dual F W} {S : Set ι} {f : W} :
    f ∈ (pairSpan F α β S).dualCoannihilator ↔ ∀ e ∈ S, α e f = 0 ∧ β e f = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · exact fun h e he => ⟨h _ (left_mem α β he), h _ (right_mem α β he)⟩
  · intro h m hm
    have : pairSpan F α β S ≤ LinearMap.ker (LinearMap.applyₗ (R := F) f) := pairSpan_le h
    exact this hm

/-- Values on independent pairs can be prescribed. -/
lemma prescribe {α β : ι → Dual F W} {S : Finset ι}
    (hS : finrank F (pairSpan F α β S) = 2 * S.card) (x y : ι → F) :
    ∃ f, ∀ e ∈ S, α e f = x e ∧ β e f = y e := by
  let L : W →ₗ[F] (S → F) × (S → F) :=
    (LinearMap.pi fun e : S => α e).prod (LinearMap.pi fun e : S => β e)
  have h1 : LinearMap.ker L = (pairSpan F α β S).dualCoannihilator := by
    ext f
    rw [mem_common_zeros, LinearMap.mem_ker]
    constructor
    · intro h e he
      exact ⟨congrFun (congrArg Prod.fst h) ⟨e, he⟩, congrFun (congrArg Prod.snd h) ⟨e, he⟩⟩
    · intro h
      exact Prod.ext (funext fun e => (h e e.2).1) (funext fun e => (h e e.2).2)
  have h2 := LinearMap.finrank_range_add_finrank_ker L
  have h3 := finrank_common_zeros α β (S : Set ι)
  have h4 : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h1] at h2
    simp only [finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 h4 (fun e => x e, fun e => y e)
  exact ⟨f, fun e he => ⟨congrFun (congrArg Prod.fst hf) ⟨e, he⟩, congrFun (congrArg Prod.snd hf) ⟨e, he⟩⟩⟩

lemma prescribe_one {α β : ι → Dual F W} {S : Finset ι}
    (hS : finrank F (pairSpan F α β S) = 2 * S.card) {e : ι} (he : e ∈ S) (x y : F) :
    ∃ f, (α e f = x ∧ β e f = y) ∧ ∀ e' ∈ S, e' ≠ e → α e' f = 0 ∧ β e' f = 0 := by
  classical
  obtain ⟨f, hf⟩ := prescribe hS (fun i => if i = e then x else 0) (fun i => if i = e then y else 0)
  refine ⟨f, by simpa using hf e he, fun e' he' hne => ?_⟩
  simpa [hne] using hf e' he'

end Prescribe

section Points
variable {F : Type v} [Field F] {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

variable (F) in
/-- `f(gaD) - f(gD)` for functions `f` on the points. -/
def pα (a : G) (D : Subgroup G) (g : G) : Dual F (G ⧸ D → F) :=
  LinearMap.proj (R := F) (φ := fun _ : G ⧸ D => F) (g * a : G)
    - LinearMap.proj (R := F) (φ := fun _ : G ⧸ D => F) (g : G)

@[simp] lemma pα_apply (g : G) (f : G ⧸ D → F) :
    pα F a D g f = f (g * a : G) - f (g : G) := rfl

variable (F) in
/-- `f(gbaD) - f(gD)` for functions `f` on the points. -/
def pβ (a b : G) (D : Subgroup G) (g : G) : Dual F (G ⧸ D → F) :=
  LinearMap.proj (R := F) (φ := fun _ : G ⧸ D => F) (g * b * a : G)
    - LinearMap.proj (R := F) (φ := fun _ : G ⧸ D => F) (g : G)

@[simp] lemma pβ_apply (g : G) (f : G ⧸ D → F) :
    pβ F a b D g f = f (g * b * a : G) - f (g : G) := rfl

/-- The hypotheses on the group used throughout. -/
structure Base (a b c : G) (D : Subgroup G) : Prop where
  I : TheoremD.Invs a b c
  braid : a * b * a = b * a * b
  hD : D = Subgroup.closure {b, c}
  a_notMem : a ∉ D
  gen : Subgroup.closure {a, b, c} = ⊤

namespace Base
variable (B : Base a b c D)
include B

lemma b_mem : b ∈ D := by rw [B.hD]; exact Subgroup.subset_closure (by simp)
lemma c_mem : c ∈ D := by rw [B.hD]; exact Subgroup.subset_closure (by simp)

lemma hex : HardCase.Hex a b D := ⟨B.I.a2, B.I.b2, B.braid, B.b_mem⟩

lemma gen' (S : Subgroup G) (h : D ≤ S) (ha : a ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← B.gen, Subgroup.closure_le]
  rintro x (rfl | rfl | rfl)
  exacts [ha, h B.b_mem, h B.c_mem]

lemma pointSys (h3 : (3 : F) ≠ 0) : Sys a b D (pα F a D) (pβ F a b D) LinearMap.id := by
  have H := B.hex
  refine ⟨H.a2, H.b2, H.braid, H.b_mem, B.a_notMem, B.gen', h3, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g; ext f; simp [H.pb]
  · intro g; ext f; simp only [pα_apply, pβ_apply, H.bb, H.pb]
  · intro g; ext f; simp only [pα_apply, LinearMap.neg_apply, H.aa]; ring
  · intro g; ext f
    simp only [pα_apply, pβ_apply, LinearMap.sub_apply, H.paba]; ring
  · intro h
    let e : G ⧸ D ≃ G ⧸ D := MulAction.toPerm h⁻¹
    refine ⟨LinearEquiv.funCongrLeft F F e, ?_, ?_⟩ <;> intro g f <;>
      simp [e, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, mul_assoc]

lemma const_of_steps {f : G ⧸ D → F} (hf : ∀ g, pα F a D g f = 0 ∧ pβ F a b D g f = 0) (x y) :
    f x = f y := by
  have h1 : ∀ g : G, f (g : G) = f (1 : G) := by
    refine Sys.flag_ind (B.pointSys (F := ℚ) (by norm_num)) _ (fun g hg => ?_)
      (fun g d hd hg => ?_) rfl
    · rw [← hg]; exact sub_eq_zero.1 (hf g).1
    · rw [QuotientGroup.mk_mul_of_mem g hd, hg]
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  exact (h1 x).trans (h1 y).symm

/-- The largest forest of triples leaves at most two components. -/
theorem exists_forest [Finite G] : ∃ S : Finset G,
    finrank ℚ (pairSpan ℚ (pα ℚ a D) (pβ ℚ a b D) S) = 2 * S.card ∧
    Nat.card (G ⧸ D) ≤ 2 * S.card + 2 := by
  classical
  have := Fintype.ofFinite G
  have H := B.pointSys (F := ℚ) (by norm_num)
  have hW : finrank ℚ (G ⧸ D → ℚ) = Nat.card (G ⧸ D) := by
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  obtain ⟨t, ht, hk⟩ := H.exists_small_kernel (by omega) (by
    refine finrank_le_one ⟨fun _ => 1, mem_common_zeros.2 fun g _ => by simp⟩ fun f => ?_
    refine ⟨f.1 ((1 : G) : G ⧸ D), Subtype.ext (funext fun x => ?_)⟩
    have := B.const_of_steps (fun g => mem_common_zeros.1 f.2 g trivial) x ((1 : G) : G ⧸ D)
    simp [this])
  obtain ⟨S, t', h1, h2, h3⟩ := exists_matching _ (G ⧸ D → ℚ) (pα ℚ a D) (pβ ℚ a b D) rfl
  have := h3 t
  exact ⟨S, h1, by omega⟩

lemma good_start (x : G ⧸ D) : HardCase.Good a b c {x} ∅ (fun _ => a) := by
  have h := TheoremD.good_start B.I B.hD x
  exact ⟨h.valid, h.rb, h.rc, fun g g' hg hg' => h.rZ g g' (by simpa using hg) (by simpa using hg'),
    by simp, fun _ => Or.inl rfl⟩

/-- Switching a set of triples whose values can be prescribed. Only the hexagons of these triples
change. -/
lemma exists_switch [Finite G] {F : Type v} [Field F] [Infinite F] {S : Finset G}
    (hS : ∀ e ∈ S, ∀ x y : F, ∃ f : G ⧸ D → F, (pα F a D e f = x ∧ pβ F a b D e f = y) ∧
      ∀ e' ∈ S, e' ≠ e → pα F a D e' f = 0 ∧ pβ F a b D e' f = 0) :
    ∃ col, HardCase.Good a b c {((1 : G) : G ⧸ D)} S col ∧
      ∀ g, col g = a ∨ col g = b ∧ ∃ e ∈ S, g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨
        g = e * b * a ∨ g = e * b * a * b := by
  classical
  obtain ⟨k, hk⟩ := (({0, 1} : Set F).toFinite).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
  have key : ∀ T : Finset G, T ⊆ S → ∃ col, HardCase.Good a b c {((1 : G) : G ⧸ D)} T col ∧
      ∀ g, col g = a ∨ col g = b ∧ ∃ e ∈ T, g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨
        g = e * b * a ∨ g = e * b * a * b := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨_, B.good_start _, fun _ => Or.inl rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col, hG, hcol⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨f, h1, h2⟩ := hS e (hT (Finset.mem_insert_self _ _)) 1 k
      simp only [pα_apply, pβ_apply] at h1 h2
      have hgl : HardCase.Glues a b {((1 : G) : G ⧸ D)} T (Setoid.ker f) := by
        refine ⟨?_, fun e' he' => ?_⟩
        · rintro x rfl y rfl; exact (Setoid.ker f).refl _
        · have h3 := h2 e' (hT (Finset.mem_insert_of_mem he')) fun h => he (h ▸ he')
          exact ⟨(sub_eq_zero.1 h3.1).symm, (sub_eq_zero.1 h3.2).symm⟩
      have n1 : f (e : G) ≠ f (e * a : G) := fun h => by
        rw [← h, sub_self] at h1; exact zero_ne_one h1.1
      have n2 : f (e : G) ≠ f (e * b * a : G) := fun h => by
        rw [← h, sub_self] at h1; exact hk.1 h1.2.symm
      have n3 : f (e * a : G) ≠ f (e * b * a : G) := fun h => by
        rw [← h, h1.1] at h1; exact hk.2 h1.2.symm
      obtain ⟨col', hG', hcol'⟩ := B.hex.insert' B.I B.c_mem hG e f hgl n1 n2 n3
      refine ⟨col', hG', fun g => ?_⟩
      rcases hcol' g with h | ⟨h, h'⟩
      · rw [h]
        exact (hcol g).imp id fun ⟨h, e', he', h'⟩ => ⟨h, e', Finset.mem_insert_of_mem he', h'⟩
      · exact Or.inr ⟨h, e, Finset.mem_insert_self _ _, h'⟩
  exact key S subset_rfl

end Base

/-- The points in the component of `u`. -/
noncomputable def ind (F : Type v) [Field F] (D : Subgroup G) (Γ : SimpleGraph G) (u : G) :
    G ⧸ D → F := by
  classical
  exact fun x => if Γ.Reachable u x.out then 1 else 0

section Components
variable {Z : Set (G ⧸ D)} {S : Finset G} {col : G → G}

open TheoremD (fac)

lemma reach_coset (B : Base a b c D) (hG : HardCase.Good a b c Z S col) {g g' : G}
    (h : (g : G ⧸ D) = g') : (fac a b c col).Reachable g g' := by
  have hcoset : ∀ d ∈ D, ∀ g, (fac a b c col).Reachable g (g * d) := by
    intro d hd
    rw [B.hD] at hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ g, (fac a b c col).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left B.I.b2, hG.rb⟩, ⟨inv_eq_of_mul_eq_one_left B.I.c2, hG.rc⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  simpa using hcoset _ (QuotientGroup.eq.1 h) g

lemma ind_apply (B : Base a b c D) (hG : HardCase.Good a b c Z S col) (u g : G) [Decidable ((fac a b c col).Reachable u g)] :
    ind F D (fac a b c col) u (g : G ⧸ D) = if (fac a b c col).Reachable u g then 1 else 0 := by
  have h := reach_coset B hG (QuotientGroup.out_eq' (g : G ⧸ D))
  have : (fac a b c col).Reachable u (g : G ⧸ D).out ↔ (fac a b c col).Reachable u g :=
    ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩
  simp only [ind, this]

lemma ind_mem (B : Base a b c D) (hG : HardCase.Good a b c Z S col) (u : G) :
    ind F D (fac a b c col) u ∈ (pairSpan F (pα F a D) (pβ F a b D) S).dualCoannihilator := by
  classical
  rw [mem_common_zeros]
  intro e he
  have key : ∀ g, (fac a b c col).Reachable e g →
      ind F D (fac a b c col) u (g : G ⧸ D) = ind F D (fac a b c col) u (e : G ⧸ D) := by
    intro g h
    have : (fac a b c col).Reachable u g ↔ (fac a b c col).Reachable u e :=
      ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
    rw [ind_apply B hG, ind_apply B hG]
    simp only [this]
  exact ⟨sub_eq_zero.2 (key _ (hG.rT e he).1), sub_eq_zero.2 (key _ (hG.rT e he).2)⟩

/-- Three different components need three dimensions. -/
lemma two_components [Finite G] (B : Base a b c D) (hG : HardCase.Good a b c Z S col)
    (hS : finrank F (pairSpan F (pα F a D) (pβ F a b D) S).dualCoannihilator ≤ 2)
    {u w : G} (huw : ¬ (fac a b c col).Reachable u w) (g : G) :
    (fac a b c col).Reachable u g ∨ (fac a b c col).Reachable w g := by
  classical
  have := Fintype.ofFinite G
  by_contra hcon
  push Not at hcon
  let Γ := fac a b c col
  let v : Fin 3 → (pairSpan F (pα F a D) (pβ F a b D) S).dualCoannihilator :=
    ![⟨_, ind_mem B hG u⟩, ⟨_, ind_mem B hG w⟩, ⟨_, ind_mem B hG g⟩]
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have h1 : ∀ k : G, r 0 * ind F D Γ u (k : G ⧸ D) + r 1 * ind F D Γ w (k : G ⧸ D)
        + r 2 * ind F D Γ g (k : G ⧸ D) = 0 := by
      intro k
      have := congrFun (congrArg Subtype.val hr) (k : G ⧸ D)
      simpa [Fin.sum_univ_three, v] using this
    have e1 := h1 u
    have e2 := h1 w
    have e3 := h1 g
    simp only [Γ, ind_apply B hG] at e1 e2 e3
    have a1 : ¬ (fac a b c col).Reachable w u := fun h => huw h.symm
    have a2 : ¬ (fac a b c col).Reachable g u := fun h => hcon.1 h.symm
    have a3 : ¬ (fac a b c col).Reachable g w := fun h => hcon.2 h.symm
    simp [a1, a2] at e1
    simp [huw, a3] at e2
    simp [hcon.1, hcon.2] at e3
    intro i
    fin_cases i <;> assumption
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

end Components

lemma reach_all (B : Base a b c D) {Z : Set (G ⧸ D)} {S : Finset G} {col : G → G}
    (hG : HardCase.Good a b c Z S col)
    (h : ∀ g, (TheoremD.fac a b c col).Reachable g (g * a)) (g : G) :
    (TheoremD.fac a b c col).Reachable 1 g := by
  refine Sys.flag_ind (B.pointSys (F := ℚ) (by norm_num))
    (fun g => (TheoremD.fac a b c col).Reachable 1 g) (fun g hg => hg.trans (h g))
    (fun g d hd hg => hg.trans (reach_coset B hG (QuotientGroup.mk_mul_of_mem g hd).symm))
    (.refl _) g

/-- A Hamilton path always, and a Hamilton cycle when the number of points is odd. -/
theorem Base.hamiltonian [Fintype G] [DecidableEq G] (B : Base a b c D) :
    (∃ g h, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g h, w.IsHamiltonian) ∧
    (Odd (Nat.card (G ⧸ D)) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) := by
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  obtain ⟨S, hS, hle⟩ := B.exists_forest
  obtain ⟨col, hG, -⟩ := B.exists_switch fun e he => prescribe_one hS he
  have hdim := finrank_common_zeros (pα ℚ a D) (pβ ℚ a b D) (S : Set G)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hdim
  have hle' : TheoremD.fac a b c col ≤ SimpleGraph.mulCayley ({a, b, c} : Set G) := by
    intro g h hadj
    have hne := hadj.ne
    obtain ⟨s, hs, rfl, -⟩ := TheoremD.Invs.adj_iff hadj
    exact (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, s, by simpa using hs, Or.inl rfl⟩
  have hne : ∀ u, ((TheoremD.fac a b c col).neighborSet u).Nonempty := by
    intro u
    by_cases h : a = col u
    · exact ⟨_, B.I.adj hG.valid (s := b) (by simp) u (h ▸ B.I.ab.symm)⟩
    · exact ⟨_, B.I.adj hG.valid (s := a) (by simp) u h⟩
  have hcyc : (∀ g, (TheoremD.fac a b c col).Reachable g (g * a)) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
    fun h => B.I.hamiltonian hG.valid (reach_all B hG h)
  constructor
  · by_cases h : ∀ g, (TheoremD.fac a b c col).Reachable g (g * a)
    · obtain ⟨g, w, hw⟩ := hcyc h
      exact ⟨_, _, _, hw.isHamiltonian_dropLast⟩
    · push Not at h
      obtain ⟨u, hu⟩ := h
      refine path_of_two_components (B.I.isCycles hG.valid) hle' hne (u := u) (w := u * a) ?_ hu
        (two_components (F := ℚ) B hG (by omega) hu)
      exact (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨by simpa using B.I.a1, a, by simp, Or.inl rfl⟩
  · intro hodd
    refine hcyc fun g => ?_
    by_contra hg
    have h1 : finrank ℚ (pairSpan ℚ (pα ℚ a D) (pβ ℚ a b D) S).dualCoannihilator ≤ 1 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    -- two components need two dimensions
    have hv : LinearIndependent ℚ (![⟨_, ind_mem B hG g⟩, ⟨_, ind_mem B hG (g * a)⟩] :
        Fin 2 → (pairSpan ℚ (pα ℚ a D) (pβ ℚ a b D) S).dualCoannihilator) := by
      rw [Fintype.linearIndependent_iff]
      intro r hr
      have h2 : ∀ k : G, r 0 * ind ℚ D (TheoremD.fac a b c col) g (k : G ⧸ D)
          + r 1 * ind ℚ D (TheoremD.fac a b c col) (g * a) (k : G ⧸ D) = 0 := by
        intro k
        have := congrFun (congrArg Subtype.val hr) (k : G ⧸ D)
        simpa [Fin.sum_univ_two] using this
      classical
      have e1 := h2 g
      have e2 := h2 (g * a)
      simp only [ind_apply B hG] at e1 e2
      have a1 : ¬ (TheoremD.fac a b c col).Reachable (g * a) g := fun h => hg h.symm
      simp [a1] at e1
      simp [hg] at e2
      intro i
      fin_cases i <;> assumption
    have := hv.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega

end Points

section Statement
variable {G : Type u} [Group G] {a b c : G}

lemma invs_of_order (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : TheoremD.Invs a b c := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← sq, ← hx, pow_orderOf_eq_one], fun h => by simp [h] at hx⟩
  exact ⟨(sq a ha).1, (sq b hb).1, (sq c hc).1, (sq a ha).2, (sq b hb).2, (sq c hc).2, hab, hac, hbc⟩

lemma braid_of_pow (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1) : a * b * a = b * a * b := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have : (a * b * a) * (b * a * b) = 1 := by
    rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [eq_inv_of_mul_eq_one_left this]
  simp [ia, ib, mul_assoc]

/-- If `a ∈ ⟨b, c⟩`, the `b`- and `c`-edges form one cycle. -/
lemma cycle_of_mem [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (haD : a ∈ Subgroup.closure {b, c}) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set D := Subgroup.closure {b, c} with hD
  have htop : D = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [haD, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)]
  have hG := TheoremD.good_start (D := D) I rfl ((1 : G) : G ⧸ D)
  refine I.hamiltonian hG.valid (hG.connected rfl I fun f _ x y => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective y
  rw [QuotientGroup.eq.2 (by rw [htop]; trivial : g⁻¹ * g' ∈ D)]

/-- The rotations in the dihedral group `⟨b, c⟩`: `b` is not one of them, and `x` or `bx` is one. -/
lemma dihedral (I : TheoremD.Invs a b c) : b ∉ Subgroup.zpowers (b * c) ∧
    (∀ x ∈ Subgroup.zpowers (b * c), b * x * b ∈ Subgroup.zpowers (b * c)) ∧
    ∀ x, x ∈ Subgroup.closure {b, c} ↔
      x ∈ Subgroup.zpowers (b * c) ∨ b * x ∈ Subgroup.zpowers (b * c) := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  let D := Subgroup.closure ({b, c} : Set G)
  let R := Subgroup.zpowers (b * c)
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have hRD : R ≤ D := by
    rw [Subgroup.zpowers_le]; exact D.mul_mem hbD hcD
  have hbR : b ∉ R := by
    intro h
    have h1 : b * (b * c) = (b * c) * b := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
      have := (Commute.refl (b * c)).zpow_left k
      rw [hk] at this
      exact this
    rw [← mul_assoc, I.b2, one_mul] at h1
    -- `c = bcb`, so `(bc)² = 1`
    have h2 : (b * c) * (b * c) = 1 := by
      rw [← mul_assoc, ← h1, I.c2]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    have h2' : (b * c) ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact h2
    rcases Int.even_or_odd' k with ⟨n, rfl | rfl⟩
    · rw [zpow_mul, h2', one_zpow] at hk
      exact I.b1 hk.symm
    · rw [zpow_add, zpow_mul, h2', one_zpow, one_mul, zpow_one] at hk
      exact I.c1 (by simpa using hk)
  have hconj : ∀ x ∈ R, b * x * b ∈ R := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have h1 : b * (b * c) ^ k * b⁻¹ = (b * (b * c) * b⁻¹) ^ k := (conj_zpow).symm
    rw [ib] at h1
    have h2 : b * (b * c) * b = (b * c)⁻¹ := by
      rw [mul_inv_rev, ib, ic, ← mul_assoc, I.b2, one_mul]
    rw [h1, h2]
    exact R.zpow_mem (R.inv_mem (Subgroup.mem_zpowers _)) _
  have hmem : ∀ x, x ∈ D ↔ x ∈ R ∨ b * x ∈ R := by
    intro x
    constructor
    · intro hx
      have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ x, (x ∈ R ∨ b * x ∈ R) → (x * y ∈ R ∨ b * (x * y) ∈ R) := by
        have hb' : ∀ x, (x ∈ R ∨ b * x ∈ R) → (x * b ∈ R ∨ b * (x * b) ∈ R) := by
          rintro x (h | h)
          · right; rw [← mul_assoc]; exact hconj x h
          · left
            have := hconj _ h
            rwa [← mul_assoc, I.b2, one_mul] at this
        have hbc' : ∀ x, (x ∈ R ∨ b * x ∈ R) → (x * (b * c) ∈ R ∨ b * (x * (b * c)) ∈ R) := by
          rintro x (h | h)
          · exact Or.inl (R.mul_mem h (Subgroup.mem_zpowers _))
          · right; rw [← mul_assoc]; exact R.mul_mem h (Subgroup.mem_zpowers _)
        rintro y (rfl | rfl)
        · exact ⟨ib, hb'⟩
        · refine ⟨ic, fun x hx => ?_⟩
          have := hbc' _ (hb' x hx)
          rwa [mul_assoc, ← mul_assoc b b, I.b2, one_mul] at this
      induction hx using Subgroup.closure_induction_right with
      | one => exact Or.inl R.one_mem
      | mul_right x _ y hy h => exact (hs y hy).2 _ h
      | mul_inv_cancel x _ y hy h => rw [(hs y hy).1]; exact (hs y hy).2 _ h
    · rintro (h | h)
      · exact hRD h
      · have := D.mul_mem hbD (hRD h)
        rwa [← mul_assoc, I.b2, one_mul] at this
  exact ⟨hbR, hconj, hmem⟩

/-- Two different involutions with product of order `m` generate a group with `2m` elements. -/
lemma card_dihedral [Finite G] (I : TheoremD.Invs a b c) :
    Nat.card (Subgroup.closure {b, c}) = 2 * orderOf (b * c) := by
  obtain ⟨hbR, -, hmem⟩ := dihedral I
  let D := Subgroup.closure ({b, c} : Set G)
  let R := Subgroup.zpowers (b * c)
  have hset : (D : Set G) = (R : Set G) ∪ (b * ·) '' (R : Set G) := by
    ext x
    rw [Set.mem_union, SetLike.mem_coe, hmem]
    refine or_congr Iff.rfl ⟨fun h => ⟨_, h, by
      show b * (b * x) = x
      rw [← mul_assoc, I.b2, one_mul]⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    show b * (b * y) ∈ R
    rwa [← mul_assoc, I.b2, one_mul]
  have hdisj : Disjoint (R : Set G) ((b * ·) '' (R : Set G)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨y, hy, rfl⟩
    exact hbR ((R.mul_mem_cancel_right hy).1 h)
  have h1 : (D : Set G).ncard = 2 * orderOf (b * c) := by
    rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (mul_right_injective b), ← two_mul]
    congr 1
    exact Nat.card_zpowers _
  exact h1

/-- **The path theorem** (`lovasz/PROOF.md`). If a finite group is generated by three distinct
involutions `a, b, c` with `(ab)³ = 1`, its Cayley graph for `a, b, c` has a Hamilton path. -/
theorem hamilton_path [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) :
    ∃ g h, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g h, w.IsHamiltonian := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · obtain ⟨g, w, hw⟩ := cycle_of_mem I hgen haD
    exact ⟨_, _, _, hw.isHamiltonian_dropLast⟩
  · exact (Base.hamiltonian ⟨I, braid_of_pow I h3, rfl, haD, hgen⟩).1

/-- The same with a Hamilton cycle, when `|G| / (2 |bc|)` is odd. -/
theorem hamilton_cycle_of_odd [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hodd : Odd (Nat.card G / (2 * orderOf (b * c)))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  · refine (Base.hamiltonian ⟨I, braid_of_pow I h3, rfl, haD, hgen⟩).2 ?_
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
    rw [card_dihedral I] at h1
    rwa [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))] at hodd

/-- The same with the roles of `a` and `b` exchanged: `|G| / (2 |ac|)` is odd. -/
theorem hamilton_cycle_of_odd' [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hodd : Odd (Nat.card G / (2 * orderOf (a * c)))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  rw [hs] at hgen ⊢
  refine hamilton_cycle_of_odd b a c hb ha hc hab.symm hbc hac hgen ?_ hodd
  have : (b * a) ^ 3 = ((a * b) ^ 3)⁻¹ := by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left (invs_of_order ha hb hc hab hac hbc).a2,
      inv_eq_of_mul_eq_one_left (invs_of_order ha hb hc hab hac hbc).b2]
  rw [this, h3, inv_one]

end Statement

end PathTheorem

#print axioms PathTheorem.hamilton_path
#print axioms PathTheorem.hamilton_cycle_of_odd
#print axioms PathTheorem.hamilton_cycle_of_odd'
