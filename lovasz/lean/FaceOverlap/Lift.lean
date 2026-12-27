import FaceAll.Main

/-! A forest of triples in a quotient `G/N` lifts to `G` (`lovasz/FACE_OVERLAP.md`, section 2). -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem
open TheoremD (Invs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b : G} {D : Subgroup G} (N : Subgroup G) [N.Normal]

/-- The image of `D` in `G/N`. -/
abbrev im (D : Subgroup G) : Subgroup (G ⧸ N) := D.map (QuotientGroup.mk' N)

/-- The point of `G/N` below a point of `G`. -/
noncomputable def below (p : G ⧸ D) : (G ⧸ N) ⧸ im N D := ((p.out : G) : G ⧸ N)

lemma below_mk (g : G) : below N (g : G ⧸ D) = (((g : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) := by
  refine QuotientGroup.eq.2 ⟨(g : G ⧸ D).out⁻¹ * g, ?_, rfl⟩
  exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

/-- Points of `G` over the same point differ by an element of `N`. -/
lemma below_eq {g h : G} (e : below N (g : G ⧸ D) = below N (h : G ⧸ D)) :
    ∃ n ∈ N, (h : G ⧸ D) = (n * g : G) := by
  rw [below_mk, below_mk] at e
  obtain ⟨d, hd, e⟩ := QuotientGroup.eq.1 e
  have e : ((d : G) : G ⧸ N) = ((g⁻¹ * h : G) : G ⧸ N) := e
  have h1 := QuotientGroup.eq.1 e
  refine ⟨h * d⁻¹ * g⁻¹, ?_, QuotientGroup.eq.2 ?_⟩
  · have := ‹N.Normal›.conj_mem _ h1 (g * d)
    convert this using 1; group
  · have : h⁻¹ * (h * d⁻¹ * g⁻¹ * g) = d⁻¹ := by group
    rw [this]; exact D.inv_mem hd

variable [Fintype G]

/-- One element of `N` from each class modulo `N ∩ D`. -/
noncomputable def reps (D : Subgroup G) : Finset G :=
  univ.image fun q : N ⧸ D.subgroupOf N => ((q.out : N) : G)

omit [N.Normal] in
lemma reps_mem {u : G} (hu : u ∈ reps N D) : u ∈ N := by
  obtain ⟨q, -, rfl⟩ := mem_image.1 hu
  exact q.out.2

omit [N.Normal] in
lemma reps_inj {u v : G} (hu : u ∈ reps N D) (hv : v ∈ reps N D) (h : u⁻¹ * v ∈ D) : u = v := by
  obtain ⟨q, -, rfl⟩ := mem_image.1 hu
  obtain ⟨r, -, rfl⟩ := mem_image.1 hv
  have : q = r := by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h)
  rw [this]

omit [N.Normal] in
lemma reps_ex {n : G} (hn : n ∈ N) : ∃ u ∈ reps N D, u⁻¹ * n ∈ D := by
  refine ⟨_, mem_image_of_mem _ (mem_univ ((⟨n, hn⟩ : N) : N ⧸ D.subgroupOf N)), ?_⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))

/-- `N ∩ D` fixes every point. -/
def Fixes (D : Subgroup G) : Prop := ∀ k ∈ N, k ∈ D → ∀ g : G, g⁻¹ * k * g ∈ D

/-- There are equally many points over all points. -/
lemma card_above (hK : Fixes N D) (Z : Finset ((G ⧸ N) ⧸ im N D)) :
    (univ.filter fun p : G ⧸ D => below N p ∈ Z).card = (reps N D).card * Z.card := by
  rw [← card_product]
  symm
  refine card_bij (fun x _ => ((x.1 * x.2.out.out : G) : G ⧸ D)) ?_ ?_ ?_
  · rintro ⟨u, q⟩ h
    obtain ⟨hu, hq⟩ := mem_product.1 h
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [below_mk]
    have : ((u * q.out.out : G) : G ⧸ N) = q.out := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 (reps_mem N hu), one_mul]
      exact QuotientGroup.out_eq' _
    rw [this, QuotientGroup.out_eq']
    exact hq
  · rintro ⟨u, q⟩ h ⟨v, r⟩ h' e
    obtain ⟨hu, -⟩ := mem_product.1 h
    obtain ⟨hv, -⟩ := mem_product.1 h'
    have key : ∀ u ∈ reps N D, ∀ q : (G ⧸ N) ⧸ im N D,
        below N ((u * q.out.out : G) : G ⧸ D) = q := by
      intro u hu q
      rw [below_mk]
      have : ((u * q.out.out : G) : G ⧸ N) = q.out := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 (reps_mem N hu), one_mul]
        exact QuotientGroup.out_eq' _
      rw [this, QuotientGroup.out_eq']
    have e : ((u * q.out.out : G) : G ⧸ D) = ((v * r.out.out : G) : G ⧸ D) := e
    have hqr : q = r := by rw [← key u hu q, ← key v hv r, e]
    subst hqr
    have h1 := QuotientGroup.eq.1 e
    set g := q.out.out
    have h2 : (u * g)⁻¹ * (v * g) = g⁻¹ * (u⁻¹ * v) * g := by group
    rw [h2] at h1
    have h3 : u⁻¹ * v ∈ N := N.mul_mem (N.inv_mem (reps_mem N hu)) (reps_mem N hv)
    have h4 := hK _ (by simpa using ‹N.Normal›.conj_mem _ h3 g⁻¹) h1 g⁻¹
    have h5 : g⁻¹⁻¹ * (g⁻¹ * (u⁻¹ * v) * g) * g⁻¹ = u⁻¹ * v := by group
    rw [h5] at h4
    have huv : u = v := reps_inj N hu hv h4
    rw [huv]
  · intro p hp
    obtain ⟨-, hp⟩ := mem_filter.1 hp
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective p
    set q := below N (h : G ⧸ D) with hq
    set g := q.out.out with hg
    have h1 : below N (g : G ⧸ D) = below N (h : G ⧸ D) := by
      rw [below_mk, ← hq, hg]
      have : ((q.out.out : G) : G ⧸ N) = q.out := QuotientGroup.out_eq' _
      rw [this, QuotientGroup.out_eq']
    obtain ⟨n, hn, e⟩ := below_eq N h1
    obtain ⟨u, hu, hun⟩ := reps_ex (D := D) N hn
    refine ⟨(u, q), mem_product.2 ⟨hu, hp⟩, ?_⟩
    change ((u * g : G) : G ⧸ D) = (h : G ⧸ D)
    rw [e]
    refine QuotientGroup.eq.2 ?_
    have h2 := hK _ (N.mul_mem (N.inv_mem (reps_mem N hu)) hn) hun g
    convert h2 using 1; group

/-- **Lifting.** A forest of triples of `G/N` that joins all points to `Z`, when `Z` is merged, lifts
to such a forest in `G`. -/
theorem lift (hK : Fixes N D) {Z : Finset ((G ⧸ N) ⧸ im N D)} (hZ : Z.Nonempty)
    {S : Finset (G ⧸ N)} (hS : JoinsAll (a : G ⧸ N) (b : G ⧸ N) (Z : Set ((G ⧸ N) ⧸ im N D)) S)
    (hc : 2 * S.card + Z.card = Nat.card ((G ⧸ N) ⧸ im N D)) :
    ∃ T : Finset G,
      JoinsAll a b ((univ.filter fun p : G ⧸ D => below N p ∈ Z : Finset _) : Set (G ⧸ D)) T ∧
      2 * T.card + (univ.filter fun p : G ⧸ D => below N p ∈ Z).card = Nat.card (G ⧸ D) := by
  refine ⟨(reps N D ×ˢ S).image fun x => x.1 * x.2.out, ?_, ?_⟩
  · intro R hR
    obtain ⟨q₀, hq₀⟩ := hZ
    let P : (G ⧸ N) ⧸ im N D → Prop := fun q => ∀ p : G ⧸ D, below N p = q →
      ∀ z, below N z ∈ Z → R p z
    have hP : ∀ q ∈ Z, P q := fun q hq p hp z hz =>
      hR.1 p (by simpa [hp] using hq) z (by simpa using hz)
    -- the lifts of one triple
    have tr : ∀ s ∈ S, ∀ g : G, (g : G ⧸ N) = s →
        R (g : G ⧸ D) ((g * a : G) : G ⧸ D) ∧ R (g : G ⧸ D) ((g * b * a : G) : G ⧸ D) := by
      intro s hs g hg
      have h1 : g * s.out⁻¹ ∈ N := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg]
        rw [show ((s.out : G) : G ⧸ N) = s from QuotientGroup.out_eq' _, mul_inv_cancel]
      obtain ⟨u, hu, hun⟩ := reps_ex (D := D) N h1
      have h2 := hR.2 (u * s.out) (mem_image.2 ⟨(u, s), mem_product.2 ⟨hu, hs⟩, rfl⟩)
      have h3 : ∀ x : G, ((u * s.out * x : G) : G ⧸ D) = ((g * x : G) : G ⧸ D) := fun x => by
        refine QuotientGroup.eq.2 ?_
        convert hK _ (N.mul_mem (N.inv_mem (reps_mem N hu)) h1) hun (s.out * x) using 1; group
      have h4 := h3 1
      rw [mul_one, mul_one] at h4
      rw [mul_assoc _ b a, h3, h3, h4, ← mul_assoc] at h2
      exact h2
    let R' : Setoid ((G ⧸ N) ⧸ im N D) := Setoid.ker P
    have two : ∀ (x : G) (s : G ⧸ N), s ∈ S → (∀ g : G, (g : G ⧸ N) = s →
        R (g : G ⧸ D) ((g * x : G) : G ⧸ D)) →
        R' (s : (G ⧸ N) ⧸ im N D) ((s * (x : G ⧸ N) : G ⧸ N) : (G ⧸ N) ⧸ im N D) := by
      intro x s hs h
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective s
      have key : ∀ y w : G, (∀ n ∈ N, R ((n * g₀ * y : G) : G ⧸ D) ((n * g₀ * w : G) : G ⧸ D)) →
          P (((g₀ * y : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) →
          P (((g₀ * w : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) := by
        intro y w hyw hy p hp z hz
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨n, hn, e⟩ := below_eq N ((below_mk N (g₀ * w)).trans hp.symm)
        have e : ((h : G) : G ⧸ D) = ((n * (g₀ * w) : G) : G ⧸ D) := e
        rw [show (QuotientGroup.mk h : G ⧸ D) = _ from e, ← mul_assoc]
        refine R.trans (R.symm (hyw n hn)) (hy _ ?_ z hz)
        rw [below_mk, mul_assoc n, QuotientGroup.mk_mul N n, (QuotientGroup.eq_one_iff n).2 hn,
          one_mul]
      have h' : ∀ n ∈ N, R ((n * g₀ : G) : G ⧸ D) ((n * g₀ * x : G) : G ⧸ D) := fun n hn =>
        h _ (by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul])
      have k1 := key 1 x fun n hn => by rw [mul_one]; exact h' n hn
      have k2 := key x 1 fun n hn => by rw [mul_one]; exact R.symm (h' n hn)
      rw [mul_one] at k1 k2
      exact propext ⟨k1, k2⟩
    have h1 := hS R' ⟨fun x hx y hy => propext ⟨fun _ => hP y hy, fun _ => hP x hx⟩, fun s hs =>
      ⟨two a s hs fun g hg => (tr s hs g hg).1, by
        have := two (b * a) s hs fun g hg => by rw [← mul_assoc]; exact (tr s hs g hg).2
        rwa [QuotientGroup.mk_mul N b a, ← mul_assoc] at this⟩⟩
    have h2 : ∀ q, P q := fun q => (h1 q₀ q : P q₀ = P q) ▸ hP q₀ hq₀
    obtain ⟨z, hz⟩ : ∃ z : G ⧸ D, below N z ∈ Z := by
      refine ⟨((q₀.out.out : G) : G ⧸ D), ?_⟩
      rw [below_mk, show ((q₀.out.out : G) : G ⧸ N) = q₀.out from QuotientGroup.out_eq' _,
        QuotientGroup.out_eq']
      exact hq₀
    exact fun x y => R.trans (h2 _ x rfl z hz) (R.symm (h2 _ y rfl z hz))
  · have h1 := card_above N hK Z
    have h2 := card_above N hK (univ : Finset ((G ⧸ N) ⧸ im N D))
    simp only [mem_univ, filter_true, card_univ, ← Nat.card_eq_fintype_card] at h2
    rw [h1, h2, ← hc, card_image_of_injOn, card_product]
    · ring
    · rintro ⟨u, s⟩ h ⟨v, t⟩ h' e
      obtain ⟨hu, -⟩ := mem_product.1 (mem_coe.1 h)
      obtain ⟨hv, -⟩ := mem_product.1 (mem_coe.1 h')
      have e : u * s.out = v * t.out := e
      have key : ∀ u ∈ reps N D, ∀ s : G ⧸ N, ((u * s.out : G) : G ⧸ N) = s := fun u hu s => by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 (reps_mem N hu), one_mul]
        exact QuotientGroup.out_eq' _
      have hst : s = t := by rw [← key u hu s, ← key v hv t, e]
      subst hst
      rw [mul_right_cancel e]

end

end FaceOverlap
