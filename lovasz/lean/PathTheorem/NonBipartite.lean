import PathTheorem.LastSwitch
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! Theorem N of `lovasz/NONBIPARTITE.md`: a Hamilton cycle whenever the graph is not bipartite. -/

open Module

namespace PathTheorem

open Parity

universe u v
variable {F : Type v} [Field F] {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

open Classical in
variable (F) in
/-- `0` on the rotations in `⟨b, c⟩` and `1` elsewhere. -/
noncomputable def sgn (b c d : G) : F := if d ∈ Subgroup.zpowers (b * c) then 0 else 1

variable (F) in
/-- A 2-colouring of the `b`- and `c`-edges. -/
noncomputable def chi (b c : G) (D : Subgroup G) (g : G) : F := sgn F b c ((g : G ⧸ D).out⁻¹ * g)

/-- The value at the vertex `g` of the function given by `w`: a function on the points plus a
multiple of the 2-colouring. -/
noncomputable def ev (b c : G) (D : Subgroup G) (g : G) : Dual F ((G ⧸ D → F) × F) :=
  (LinearMap.proj (R := F) (φ := fun _ : G ⧸ D => F) (g : G ⧸ D)).comp (LinearMap.fst F _ _)
    + chi F b c D g • LinearMap.snd F _ _

lemma ev_apply (g : G) (w : (G ⧸ D → F) × F) : ev b c D g w = w.1 g + chi F b c D g * w.2 := rfl

noncomputable def sα (a b c : G) (D : Subgroup G) (g : G) : Dual F ((G ⧸ D → F) × F) :=
  ev b c D (g * a) + ev b c D (g * b)

noncomputable def sβ (a b c : G) (D : Subgroup G) (g : G) : Dual F ((G ⧸ D → F) × F) :=
  ev b c D (g * b * a) + ev b c D g

lemma sα_apply (g : G) (w : (G ⧸ D → F) × F) :
    sα a b c D g w = ev b c D (g * a) w + ev b c D (g * b) w := rfl

lemma sβ_apply (g : G) (w : (G ⧸ D → F) × F) :
    sβ a b c D g w = ev b c D (g * b * a) w + ev b c D g w := rfl

section Colour
variable [CharP F 2]

lemma sgn_step (B : Base a b c D) {d : G} (hd : d ∈ D) :
    sgn F b c (d * b) = sgn F b c d + 1 ∧ sgn F b c (d * c) = sgn F b c d + 1 := by
  obtain ⟨h1, h2, h3⟩ := dihedral B.I
  rw [B.hD, h3] at hd
  have hb : d * b ∈ Subgroup.zpowers (b * c) ↔ d ∉ Subgroup.zpowers (b * c) := by
    constructor
    · exact fun h h' => h1 ((Subgroup.mul_mem_cancel_left _ h').1 h)
    · intro h
      have := h2 _ (hd.resolve_left h)
      rwa [← mul_assoc, B.I.b2, one_mul] at this
  have hc : d * c ∈ Subgroup.zpowers (b * c) ↔ d * b ∈ Subgroup.zpowers (b * c) := by
    have : d * c = d * b * (b * c) := by rw [mul_assoc, ← mul_assoc b, B.I.b2, one_mul]
    rw [this]
    exact Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers _)
  unfold sgn
  by_cases h : d ∈ Subgroup.zpowers (b * c) <;> simp [hc, hb, h, CharTwo.add_self_eq_zero]

lemma chi_step (B : Base a b c D) (g : G) :
    chi F b c D (g * b) = chi F b c D g + 1 ∧ chi F b c D (g * c) = chi F b c D g + 1 := by
  have h : (g : G ⧸ D).out⁻¹ * g ∈ D := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have := sgn_step (F := F) B h
  unfold chi
  rw [QuotientGroup.mk_mul_of_mem g B.b_mem, QuotientGroup.mk_mul_of_mem g B.c_mem,
    ← mul_assoc, ← mul_assoc]
  exact this

lemma ev_b (B : Base a b c D) (g : G) (w : (G ⧸ D → F) × F) :
    ev b c D (g * b) w = ev b c D g w + w.2 := by
  rw [ev_apply, ev_apply, (chi_step B g).1, QuotientGroup.mk_mul_of_mem g B.b_mem]; ring

lemma ev_c (B : Base a b c D) (g : G) (w : (G ⧸ D → F) × F) :
    ev b c D (g * c) w = ev b c D g w + w.2 := by
  rw [ev_apply, ev_apply, (chi_step B g).2, QuotientGroup.mk_mul_of_mem g B.c_mem]; ring

lemma ev_mul (B : Base a b c D) (g : G) {d : G} (hd : d ∈ D) (w : (G ⧸ D → F) × F) :
    ev b c D (g * d) w = ev b c D g w + sgn F b c d * w.2 := by
  have key : ∀ d ∈ Subgroup.closure {b, c},
      ev b c D (g * d) w = ev b c D g w + sgn F b c d * w.2 := by
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ d ∈ D,
        ev b c D (g * d) w = ev b c D g w + sgn F b c d * w.2 →
        ev b c D (g * (d * y)) w = ev b c D g w + sgn F b c (d * y) * w.2 := by
      rintro y (rfl | rfl)
      · refine ⟨inv_eq_of_mul_eq_one_left B.I.b2, fun d hd h => ?_⟩
        rw [← mul_assoc, ev_b B, h, (sgn_step B hd).1]; ring
      · refine ⟨inv_eq_of_mul_eq_one_left B.I.c2, fun d hd h => ?_⟩
        rw [← mul_assoc, ev_c B, h, (sgn_step B hd).2]; ring
    intro d hd
    induction hd using Subgroup.closure_induction_right with
    | one => simp [sgn]
    | mul_right x hx y hy h => exact (hs y hy).2 x (B.hD ▸ hx) h
    | mul_inv_cancel x hx y hy h => rw [(hs y hy).1]; exact (hs y hy).2 x (B.hD ▸ hx) h
  exact key d (B.hD ▸ hd)

omit [CharP F 2] in
lemma ev_out (w : (G ⧸ D → F) × F) (x : G ⧸ D) : ev b c D x.out w = w.1 x := by
  rw [ev_apply, chi, QuotientGroup.out_eq']
  simp [sgn]

/-- `w` is determined by its values. -/
lemma ev_inj (B : Base a b c D) {w : (G ⧸ D → F) × F} (h : ∀ g, ev b c D g w = 0) : w = 0 := by
  refine Prod.ext (funext fun x => ?_) ?_
  · rw [← ev_out (b := b) (c := c) w x, h]; rfl
  · have := ev_b B 1 w
    rw [h, h, zero_add] at this
    exact this.symm

/-- Left translation by `h`. -/
noncomputable def shift (b c : G) (D : Subgroup G) (h : G) :
    ((G ⧸ D → F) × F) →ₗ[F] ((G ⧸ D → F) × F) :=
  (LinearMap.pi fun x : G ⧸ D => ev b c D (h⁻¹ * x.out)).prod (LinearMap.snd F _ _)

lemma ev_shift (B : Base a b c D) (h g : G) (w : (G ⧸ D → F) × F) :
    ev b c D g (shift b c D h w) = ev b c D (h⁻¹ * g) w := by
  have hd : (g : G ⧸ D).out⁻¹ * g ∈ D := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have h1 := ev_mul B (h⁻¹ * (g : G ⧸ D).out) hd w
  rw [mul_assoc h⁻¹, mul_inv_cancel_left] at h1
  rw [h1]; rfl

theorem signedSys [Finite G] (B : Base a b c D) :
    Sys a b D (sα (F := F) a b c D) (sβ a b c D) (LinearMap.inl F _ _) := by
  have H := B.hex
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨H.a2, H.b2, H.braid, H.b_mem, B.a_notMem, B.gen', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have : (3 : F) = 2 + 1 := by norm_num
    rw [this, two, zero_add] at h
    exact one_ne_zero h
  · intro g f
    simp only [sα_apply, ev_apply, LinearMap.inl_apply, mul_zero, add_zero, H.pb]
    linear_combination f (g : G ⧸ D) * two
  · intro g f
    simp only [sβ_apply, ev_apply, LinearMap.inl_apply, mul_zero, add_zero]
    linear_combination f (g : G ⧸ D) * two
  · intro g; ext : 1
    · ext; simp [sα_apply, sβ_apply, H.bb]
    · ext; simp [sα_apply, sβ_apply, H.bb]
  · intro g; ext : 1
    · ext; simp [sα_apply, sβ_apply, H.bb]
    · ext; simp [sα_apply, sβ_apply, H.bb]
  · intro g
    refine LinearMap.ext fun w => ?_
    simp only [sα_apply, LinearMap.neg_apply, H.aa, ev_b B]
    linear_combination (ev b c D g w + ev b c D (g * a) w + w.2) * two
  · intro g
    refine LinearMap.ext fun w => ?_
    simp only [sα_apply, sβ_apply, LinearMap.sub_apply, H.aba, ev_b B]
    linear_combination (ev b c D (g * a) w + w.2) * two
  · intro h
    have hinj : Function.Injective (shift (F := F) b c D h) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      refine ev_inj B fun g => ?_
      have := ev_shift B h (h * g) w
      rw [hw, map_zero, inv_mul_cancel_left] at this
      exact this.symm
    refine ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun g w => ?_, fun g w => ?_⟩
    · simp only [sα_apply, LinearEquiv.coe_ofInjectiveEndo, ev_shift B, Equiv.coe_mulLeft,
        mul_assoc, inv_mul_cancel_left]
    · simp only [sβ_apply, LinearEquiv.coe_ofInjectiveEndo, ev_shift B, Equiv.coe_mulLeft,
        mul_assoc, inv_mul_cancel_left]

lemma signedSysJ (B : Base a b c D) (g : G) (f : G ⧸ D → F) :
    sα a b c D g (f, 0) = pα F a D g f ∧ sβ a b c D g (f, 0) = pβ F a b D g f := by
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · simp only [sα_apply, ev_apply, mul_zero, add_zero, B.hex.pb, pα_apply]
    linear_combination f (g : G ⧸ D) * two
  · simp only [sβ_apply, ev_apply, mul_zero, add_zero, pβ_apply]
    linear_combination f (g : G ⧸ D) * two

/-- In a graph that is not bipartite only the constants vanish on all triples. -/
lemma common_zero (B : Base a b c D)
    (hbip : ¬ (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    {w : (G ⧸ D → F) × F} (hw : ∀ g, sα a b c D g w = 0 ∧ sβ a b c D g w = 0) :
    w.2 = 0 ∧ ∀ x y, w.1 x = w.1 y := by
  classical
  have ha : ∀ g, ev b c D (g * a) w = ev b c D g w + w.2 := fun g => by
    have := (hw g).1
    rw [sα_apply, ev_b B, CharTwo.add_eq_zero] at this
    exact this
  have h2 : w.2 = 0 := by
    by_contra hs
    apply hbip
    have hall : ∀ g, ev b c D g w = ev b c D 1 w ∨ ev b c D g w = ev b c D 1 w + w.2 := by
      have hD : ∀ g, ∀ d ∈ D, ev b c D (g * d) w = ev b c D g w ∨
          ev b c D (g * d) w = ev b c D g w + w.2 := by
        intro g d hd
        rw [ev_mul B g hd]
        unfold sgn
        split_ifs <;> simp
      have hadd : ∀ x y : F, (x = ev b c D 1 w ∨ x = ev b c D 1 w + w.2) → (y = x ∨ y = x + w.2) →
          (y = ev b c D 1 w ∨ y = ev b c D 1 w + w.2) := by
        rintro x y (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      refine Sys.flag_ind (B.pointSys (F := ℚ) (by norm_num)) _ (fun g hg => ?_)
        (fun g d hd hg => hadd _ _ hg (hD g d hd)) (Or.inl rfl)
      exact hadd _ _ hg (Or.inr (ha g))
    have hstep : ∀ g, ∀ s ∈ ({a, b, c} : Set G), ev b c D (g * s) w = ev b c D g w + w.2 := by
      rintro g s (rfl | rfl | rfl)
      exacts [ha g, ev_b B g w, ev_c B g w]
    have hne : ∀ g h, (∃ s ∈ ({a, b, c} : Set G), h = g * s) →
        ev b c D g w ≠ ev b c D h w := by
      rintro g _ ⟨s, hs', rfl⟩ h
      rw [hstep g s hs'] at h
      exact hs (left_eq_add.1 h)
    refine ⟨SimpleGraph.Coloring.mk (fun g => if ev b c D g w = ev b c D 1 w then (0 : Fin 2) else 1) ?_⟩
    intro g h hadj
    obtain ⟨-, s, hs', h' | h'⟩ := (SimpleGraph.mulCayley_adj' _ _ _).1 hadj
    all_goals
      have hgh : ev b c D g w ≠ ev b c D h w := by
        first
          | exact hne g h ⟨s, hs', h'.symm⟩
          | exact (hne h g ⟨s, hs', h'⟩).symm
      rcases hall g with h1 | h1 <;> rcases hall h with h2 | h2 <;>
        first
          | exact absurd (h1.trans h2.symm) hgh
          | simp [h1, h2, hs]
  refine ⟨h2, B.const_of_steps fun g => ?_⟩
  have h3 := (signedSysJ B g w.1)
  have h4 : ((w.1, 0) : (G ⧸ D → F) × F) = w := Prod.ext rfl h2.symm
  rw [h4] at h3
  exact ⟨h3.1.symm.trans (hw g).1, h3.2.symm.trans (hw g).2⟩

/-- Pairs that vanish on a triple vanish at all six vertices of its hexagon. -/
lemma zero_hexagon [Finite G] (B : Base a b c D) {e x : G} (hx : x ∈ hexagon a b e) {w : (G ⧸ D → F) × F}
    (h : sα a b c D e w = 0 ∧ sβ a b c D e w = 0) : sα a b c D x w = 0 ∧ sβ a b c D x w = 0 := by
  have H := signedSys (F := F) B
  have ha : ∀ g, sα a b c D g w = 0 ∧ sβ a b c D g w = 0 →
      sα a b c D (g * a) w = 0 ∧ sβ a b c D (g * a) w = 0 := fun g h => by
    rw [H.αa, H.βa]; simp [h.1, h.2]
  have hb : ∀ g, sα a b c D g w = 0 ∧ sβ a b c D g w = 0 →
      sα a b c D (g * b) w = 0 ∧ sβ a b c D (g * b) w = 0 := fun g h => by
    rw [H.αb, H.βb]; exact h.symm
  rcases mem_hexagon.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h, hb _ h, ha _ h, hb _ (ha _ h), ha _ (hb _ h), hb _ (ha _ (hb _ h))]

omit [CharP F 2] in
lemma hexagon_symm (B : Base a b c D) {e x : G} (hx : x ∈ hexagon a b e) : e ∈ hexagon a b x := by
  have H := B.hex
  rw [mem_hexagon] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [H.aa, H.bb]

/-- Functions on the points that vanish on `S` form a proper subspace, if some `w` with a nonzero
colour part vanishes on `S`. -/
lemma finrank_points_succ_le [Finite G] (B : Base a b c D) {w₀ : (G ⧸ D → F) × F} (h0 : w₀.2 = 1)
    {S : Set G} (hw : ∀ e ∈ S, sα a b c D e w₀ = 0 ∧ sβ a b c D e w₀ = 0) :
    finrank F (pairSpan F (pα F a D) (pβ F a b D) S).dualCoannihilator + 1 ≤
      finrank F (pairSpan F (sα (F := F) a b c D) (sβ a b c D) S).dualCoannihilator := by
  let Z := (pairSpan F (pα F a D) (pβ F a b D) S).dualCoannihilator
  let M : Z × F →ₗ[F] ((G ⧸ D → F) × F) :=
    (LinearMap.inl F (G ⧸ D → F) F).comp (Z.subtype.comp (LinearMap.fst F Z F))
      + (LinearMap.snd F Z F).smulRight w₀
  have hM : ∀ f : Z, ∀ r : F, M (f, r) = ((f.1, 0) : (G ⧸ D → F) × F) + r • w₀ := fun _ _ => rfl
  have h1 : ∀ x, M x ∈ (pairSpan F (sα (F := F) a b c D) (sβ a b c D) S).dualCoannihilator := by
    rintro ⟨f, r⟩
    refine mem_common_zeros.2 fun e he => ?_
    have h7 := mem_common_zeros.1 f.2 e he
    have h8 := hw e he
    rw [hM, map_add, map_smul, map_add, map_smul, (signedSysJ B e _).1, (signedSysJ B e _).2,
      h7.1, h7.2, h8.1, h8.2]
    simp
  have h2 : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, r⟩ h
    rw [hM] at h
    have h8 : r = 0 := by simpa [h0] using congrArg Prod.snd h
    subst h8
    have h9 : f.1 = 0 := by simpa using congrArg Prod.fst h
    exact Prod.ext (Subtype.ext h9) rfl
  have h3 := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ M h1)
    (fun x y h => h2 (congrArg Subtype.val h))
  rwa [finrank_prod, finrank_self] at h3

end Colour

open TheoremD (fac)

/-- The last step of Theorem N. All triples of `S` except `e` are switched and two components are
left. The function `w₀` gives a 2-colouring of the edges in use, and this makes one more switch, at
the hexagon of `e`, join the two components. -/
lemma nonbipartite_finish [CharP F 2] [Fintype G] [DecidableEq G] (B : Base a b c D)
    {S S' : Finset G} {e : G} (he : e ∈ S)
    (hzero : ∀ w : (G ⧸ D → F) × F, (∀ e ∈ S, sα a b c D e w = 0 ∧ sβ a b c D e w = 0) →
      w.2 = 0 ∧ ∀ x y, w.1 x = w.1 y)
    {w₀ : (G ⧸ D → F) × F} (hw₀ : w₀.2 = 1)
    (hw' : ∀ e' ∈ S', sα a b c D e' w₀ = 0 ∧ sβ a b c D e' w₀ = 0)
    (hS' : ∀ x, x ∈ S' ↔ x ≠ e ∧ x ∈ S)
    (hsep : ∀ e' ∈ S', ∃ w : (G ⧸ D → F) × F, sα a b c D e w = 1 ∧
      (sα a b c D e' w = 0 ∧ sβ a b c D e' w = 0))
    {Z : Set (G ⧸ D)} {col : G → G} (hG : HardCase.Good a b c Z S' col)
    (hcol : ∀ g, col g = a ∨ col g = b ∧ ∃ e ∈ S', g = e ∨ g = e * b ∨ g = e * a ∨
      g = e * a * b ∨ g = e * b * a ∨ g = e * b * a * b)
    (hdim : finrank F (pairSpan F (pα F a D) (pβ F a b D) S').dualCoannihilator ≤ 2)
    {g₀ : G} (hg₀ : ¬ (fac a b c col).Reachable g₀ (g₀ * a)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have htwo := fun u w h x => two_components (F := F) B hG hdim (u := u) (w := w) h x
  have hrb : ∀ x, (fac a b c col).Reachable x (x * b) := hG.rb
  -- the hexagon of `e` is untouched
  have hOe : ∀ x ∈ hexagon a b e, col x = a := by
    intro x hx
    refine (hcol x).resolve_right ?_
    rintro ⟨-, e', he', hx'⟩
    obtain ⟨w, h4, h6⟩ := hsep e' he'
    have h7 := zero_hexagon B (hexagon_symm B hx) (zero_hexagon B (mem_hexagon.2 hx') h6)
    exact one_ne_zero (h4.symm.trans h7.1)
  -- its points do not all lie in one component
  have hne : ¬ ((fac a b c col).Reachable e (e * a) ∧ (fac a b c col).Reachable e (e * b * a)) := by
    rintro ⟨h4, h5⟩
    have key : ∀ x, (fac a b c col).Reachable e x →
        ind F D (fac a b c col) g₀ (x : G ⧸ D) = ind F D (fac a b c col) g₀ (e : G ⧸ D) := by
      intro x h
      have : (fac a b c col).Reachable g₀ x ↔ (fac a b c col).Reachable g₀ e :=
        ⟨fun h' => h'.trans h.symm, fun h' => h'.trans h⟩
      rw [ind_apply B hG, ind_apply B hG]
      simp only [this]
    have hm := mem_common_zeros.1 (ind_mem (F := F) B hG g₀)
    have h6 := (hzero (ind F D (fac a b c col) g₀, 0) fun e' he' => by
      rw [(signedSysJ B e' _).1, (signedSysJ B e' _).2]
      by_cases hee : e' = e
      · subst hee
        exact ⟨sub_eq_zero.2 (key _ h4), sub_eq_zero.2 (key _ h5)⟩
      · exact hm e' ((hS' e').2 ⟨hee, he'⟩)).2
        (g₀ : G ⧸ D) (g₀ * a : G)
    simp [ind_apply B hG, hg₀] at h6
  -- so two of them do
  have HH := B.hex
  obtain ⟨g, hge, hg1, hg2⟩ : ∃ g, g ∈ hexagon a b e ∧ (fac a b c col).Reachable g (g * a) ∧
      ¬ (fac a b c col).Reachable g (g * b * a) := by
    by_cases h4 : (fac a b c col).Reachable e (e * a)
    · exact ⟨e, mem_hexagon.2 (by simp), h4, fun h5 => hne ⟨h4, h5⟩⟩
    rcases htwo e (e * a) h4 (e * b * a) with h5 | h5
    · refine ⟨e * b, mem_hexagon.2 (by simp), (hrb e).symm.trans h5, fun h6 => h4 ?_⟩
      rw [HH.bb] at h6
      exact (hrb e).trans h6
    · refine ⟨e * a * b, mem_hexagon.2 (by simp), ?_, fun h6 => h4 ?_⟩
      · rw [HH.aba]
        exact ((hrb _).symm.trans h5).trans (hrb _)
      · rw [HH.bb, HH.aa] at h6
        exact ((hrb _).trans h6).symm
  have hOg : ∀ x ∈ hexagon a b g, col x = a := by
    intro x hx
    apply hOe
    rw [mem_hexagon] at hge hx ⊢
    rcases hge with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [HH.aa, HH.bb, HH.aba] at hx ⊢) <;> tauto
  -- the 2-colouring
  let φ : G → F := fun g => ev b c D g w₀
  have hφb : ∀ g, φ (g * b) = φ g + 1 := fun g => by simp only [φ]; rw [ev_b B, hw₀]
  have hφc : ∀ g, φ (g * c) = φ g + 1 := fun g => by simp only [φ]; rw [ev_c B, hw₀]
  have C : Coloured a b c col φ := by
    refine ⟨hG.valid, fun g => (hcol g).imp id And.left, fun g h hadj => ?_⟩
    obtain ⟨s, hs, rfl, hs', -⟩ := TheoremD.Invs.adj_iff hadj
    rcases hs with rfl | rfl | rfl
    · obtain ⟨-, e', he', hx⟩ := (hcol g).resolve_left (Ne.symm hs')
      have h4 := (zero_hexagon B (mem_hexagon.2 hx) (hw' e' he')).1
      rw [sα_apply, CharTwo.add_eq_zero] at h4
      exact h4.trans (hφb g)
    · exact hφb g
    · exact hφc g
  have hφr : ∀ x y, (fac a b c col).Reachable x y → φ y = φ x ∨ φ y = φ x + 1 := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | cons hadj _ ih =>
      rw [C.step _ _ hadj, add_one_add_one] at ih
      exact ih.symm
  have hφ : φ (g * a) = φ g := by
    refine (hφr _ _ hg1).resolve_right fun h4 => ?_
    let f := ind F D (fac a b c col) (g * b * a)
    have f1 : f (g : G ⧸ D) = 0 := by
      simp only [f, ind_apply B hG, ite_eq_right_iff]
      exact fun h => absurd h.symm hg2
    have f2 : f (g * a : G) = 0 := by
      simp only [f, ind_apply B hG, ite_eq_right_iff]
      exact fun h => absurd (hg1.trans h.symm) hg2
    have f3 : f (g * b * a : G) = 1 := by simp [f, ind_apply B hG]
    let δ := sβ a b c D g w₀
    let w := w₀ + δ • ((f, 0) : (G ⧸ D → F) × F)
    have hg0 : sα a b c D g w = 0 ∧ sβ a b c D g w = 0 := by
      constructor
      · have h5 : sα a b c D g w₀ = 0 := by
          rw [sα_apply, CharTwo.add_eq_zero]
          exact h4.trans (hφb g).symm
        rw [map_add, map_smul, h5, (signedSysJ B g f).1, pα_apply, f1, f2]; simp
      · rw [map_add, map_smul, (signedSysJ B g f).2, pβ_apply, f1, f3]
        simp [δ, CharTwo.add_self_eq_zero]
    have h6 := (hzero w fun e' he' => by
      by_cases hee : e' = e
      · subst hee
        exact zero_hexagon B (hexagon_symm B hge) hg0
      · have hm := (hS' e').2 ⟨hee, he'⟩
        have h7 := mem_common_zeros.1 (ind_mem (F := F) B hG (g * b * a)) e' hm
        have h8 := hw' e' hm
        rw [map_add, map_smul, map_add, map_smul, (signedSysJ B e' f).1, (signedSysJ B e' f).2,
          h7.1, h7.2, h8.1, h8.2]
        simp).1
    simp [w, hw₀] at h6
  obtain ⟨col', hv, hr⟩ := C.last_switch B hOg hφ hg1 hg2 (htwo _ _ hg2)
  exact B.I.hamiltonian hv hr

/-- The even case of Theorem N, over any infinite field of characteristic 2. -/
theorem nonbipartite_aux [CharP F 2] [Infinite F] [Fintype G] [DecidableEq G] (B : Base a b c D)
    (hev : Even (Nat.card (G ⧸ D)))
    (hbip : ¬ (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  have H := signedSys (F := F) B
  have hW : finrank F ((G ⧸ D → F) × F) = Nat.card (G ⧸ D) + 1 := by
    rw [finrank_prod, Module.finrank_fintype_fun_eq_card, finrank_self, Nat.card_eq_fintype_card]
  let one : (G ⧸ D → F) × F := (fun _ => 1, 0)
  have hone : ∀ g, sα a b c D g one = 0 ∧ sβ a b c D g one = 0 := fun g => by
    have := signedSysJ B g (fun _ => (1 : F))
    exact ⟨this.1.trans (by simp), this.2.trans (by simp)⟩
  -- enough independent triples
  obtain ⟨t, ht, hk⟩ := H.exists_small_kernel (by omega) (by
    refine finrank_le_one ⟨one, mem_common_zeros.2 fun g _ => hone g⟩ fun w => ?_
    have h := common_zero B hbip fun g => mem_common_zeros.1 w.2 g trivial
    refine ⟨w.1.1 ((1 : G) : G ⧸ D), Subtype.ext (Prod.ext (funext fun x => ?_) ?_)⟩
    · simp [one, h.2 x ((1 : G) : G ⧸ D)]
    · simp [one, h.1])
  obtain ⟨S, t', hS, h2, h3⟩ := exists_matching _ ((G ⧸ D → F) × F) (sα (F := F) a b c D) (sβ a b c D) rfl
  have hcard : Nat.card (G ⧸ D) ≤ 2 * S.card := by
    have := h3 t
    obtain ⟨k, hk⟩ := hev
    omega
  -- only constants vanish on `S`
  have hzero : ∀ w : (G ⧸ D → F) × F, (∀ e ∈ S, sα a b c D e w = 0 ∧ sβ a b c D e w = 0) →
      w.2 = 0 ∧ ∀ x y, w.1 x = w.1 y := by
    intro w hw
    have h4 := finrank_common_zeros (sα (F := F) a b c D) (sβ a b c D) (S : Set G)
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (show finrank F
      (pairSpan F (sα (F := F) a b c D) (sβ a b c D) S).dualCoannihilator ≤ 1 by omega)
    obtain ⟨r, hr⟩ := hv ⟨one, mem_common_zeros.2 fun g _ => hone g⟩
    obtain ⟨r', hr'⟩ := hv ⟨w, mem_common_zeros.2 hw⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      have := congrFun (congrArg (fun z => z.1.1) hr) ((1 : G) : G ⧸ D)
      simp [one] at this
    have h5 : w = (r' * r⁻¹) • one := by
      have e1 : r • v.1 = one := congrArg Subtype.val hr
      have e2 : r' • v.1 = w := congrArg Subtype.val hr'
      rw [← e1, smul_smul, mul_assoc, inv_mul_cancel₀ hr0, mul_one, e2]
    rw [h5]
    simp [one]
  -- one triple that carries the 2-colouring
  obtain ⟨e, he, w₀, hw₀, hwe⟩ : ∃ e ∈ S, ∃ w₀ : (G ⧸ D → F) × F, w₀.2 = 1 ∧
      ∀ e' ∈ S, e' ≠ e → sα a b c D e' w₀ = 0 ∧ sβ a b c D e' w₀ = 0 := by
    let w₁ : (G ⧸ D → F) × F := (0, 1)
    choose! w h4 h5 using fun e (he : e ∈ S) =>
      prescribe_one hS he (sα a b c D e w₁) (sβ a b c D e w₁)
    have h6 := (hzero (w₁ - ∑ e ∈ S, w e) fun e he => by
      rw [map_sub, map_sub, map_sum, map_sum, Finset.sum_eq_single e, Finset.sum_eq_single e]
      · exact ⟨by rw [(h4 e he).1, sub_self], by rw [(h4 e he).2, sub_self]⟩
      · exact fun e' he' hne => (h5 e' he' e he hne.symm).2
      · exact fun h => absurd he h
      · exact fun e' he' hne => (h5 e' he' e he hne.symm).1
      · exact fun h => absurd he h).1
    have h7 : ∑ e ∈ S, (w e).2 = 1 := by
      rw [Prod.snd_sub, Prod.snd_sum, sub_eq_zero] at h6
      exact h6.symm
    obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h7 ▸ one_ne_zero)
    refine ⟨e, he, ((w e).2)⁻¹ • w e, by simp [hne], fun e' he' hne' => ?_⟩
    have := h5 e he e' he' hne'
    simp [this.1, this.2]
  obtain ⟨S', hS', hS'c, h4⟩ : ∃ S' : Finset G, (∀ x, x ∈ S' ↔ x ≠ e ∧ x ∈ S) ∧
      S'.card + 1 = S.card ∧
      finrank F (pairSpan F (sα (F := F) a b c D) (sβ a b c D) S') = 2 * S'.card :=
    ⟨S.erase e, fun _ => Finset.mem_erase, Finset.card_erase_add_one he,
      matching_subset hS (Finset.erase_subset e S)⟩
  have hw' : ∀ e' ∈ S', sα a b c D e' w₀ = 0 ∧ sβ a b c D e' w₀ = 0 := fun e' he' =>
    hwe e' ((hS' e').1 he').2 ((hS' e').1 he').1
  -- switch the other triples
  obtain ⟨col, hG, hcol⟩ := B.exists_switch (F := F) (S := S') fun e' he' x y => by
    obtain ⟨w, h4, h5⟩ := prescribe_one hS ((hS' _).1 he').2 x y
    have h6 : (((w - w.2 • w₀).1, 0) : (G ⧸ D → F) × F) = w - w.2 • w₀ :=
      Prod.ext rfl (by simp [hw₀])
    refine ⟨(w - w.2 • w₀).1, ?_, fun e'' he'' hne => ?_⟩
    · rw [← (signedSysJ B e' _).1, ← (signedSysJ B e' _).2, h6]
      simp [hw' e' he', h4]
    · rw [← (signedSysJ B e'' _).1, ← (signedSysJ B e'' _).2, h6]
      simp [hw' e'' he'', h5 e'' ((hS' _).1 he'').2 hne]
  by_cases hconn : ∀ g, (fac a b c col).Reachable g (g * a)
  · exact B.I.hamiltonian hG.valid (reach_all B hG hconn)
  push Not at hconn
  obtain ⟨g₀, hg₀⟩ := hconn
  -- two components are left
  have hdim : finrank F (pairSpan F (pα F a D) (pβ F a b D) S').dualCoannihilator ≤ 2 := by
    have h5 := finrank_common_zeros (sα (F := F) a b c D) (sβ a b c D) (S' : Set G)
    have h7 := finrank_points_succ_le B hw₀ (S := (S' : Set G)) hw'
    omega
  exact nonbipartite_finish B he hzero hw₀ hw' hS' (fun e' he' => (prescribe_one hS he 1 0).imp
    fun w h => ⟨h.1.1, h.2 e' ((hS' _).1 he').2 ((hS' _).1 he').1⟩) hG hcol hdim hg₀

/-- **Theorem N** (`lovasz/NONBIPARTITE.md`). If a finite group is generated by three distinct
involutions `a, b, c` with `(ab)³ = 1` and its Cayley graph for `a, b, c` is not bipartite, then this
graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_not_bipartite [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : ¬ (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  have B : Base a b c (Subgroup.closure {b, c}) := ⟨I, braid_of_pow I h3, rfl, haD, hgen⟩
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hev | hodd
  · have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
    have : Infinite (AlgebraicClosure (ZMod 2)) := inferInstance
    exact nonbipartite_aux (F := AlgebraicClosure (ZMod 2)) B hev hbip
  · exact B.hamiltonian.2 hodd

/-- In a bipartite Cayley graph every relation has even length. -/
lemma not_isBipartite_of_odd_relation {s : Set G} (hs : (1 : G) ∉ s) (l : List G) (hl : ∀ x ∈ l, x ∈ s)
    (hprod : l.prod = 1) (hodd : Odd l.length) : ¬ (SimpleGraph.mulCayley s).IsBipartite := by
  rintro ⟨C⟩
  have two : ∀ p q r : Fin 2, p ≠ q → (r = p ↔ ¬ r = q) := by decide
  have key : ∀ l : List G, (∀ x ∈ l, x ∈ s) → ∀ g, C (g * l.prod) = C g ↔ Even l.length := by
    intro l
    induction l with
    | nil => intro _ g; simp
    | cons x l ih =>
      intro h g
      have hx := h x (by simp)
      have hne : C g ≠ C (g * x) := C.valid ((SimpleGraph.mulCayley_adj' _ _ _).2
        ⟨fun h' => hs (by rwa [left_eq_mul.1 h'] at hx), x, hx, Or.inl rfl⟩)
      rw [List.prod_cons, ← mul_assoc, two _ _ _ hne, ih (fun y hy => h y (by simp [hy])),
        List.length_cons, Nat.even_add_one]
  exact Nat.not_even_iff_odd.2 hodd ((key l hl 1).1 (by rw [hprod, mul_one]))

/-- Theorem B of `lovasz/CYCLES.md`, without its conditions on the length of the relation, on the
hexagons and on the orders: some relation of odd length in `a, b, c` is enough. -/
theorem hamilton_cycle_of_odd_relation [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (l : List G) (hl : ∀ x ∈ l, x = a ∨ x = b ∨ x = c) (hprod : l.prod = 1) (hodd : Odd l.length) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3
    (not_isBipartite_of_odd_relation ?_ l (by simpa using hl) hprod hodd)
  have h1 : ∀ x : G, orderOf x = 2 → 1 ≠ x := by
    rintro _ h rfl
    simp at h
  simp [h1 a ha, h1 b hb, h1 c hc]

end PathTheorem

#print axioms PathTheorem.hamilton_cycle_of_not_bipartite
#print axioms PathTheorem.hamilton_cycle_of_odd_relation
