import Shifts.Parts
import Shifts.SymplecticType

/-!
# Several classes of 3-transpositions: subgroups, quotients and blocks

`Classwise D`: every conjugacy class in `D` consists of 3-transpositions of symplectic type. This
property passes to subgroups (`Classwise.comap`) and to quotients (`Classwise.map`).

`edge_of_block`: if an element of `D` maps a block `B ≠ V` to itself and moves a point of `B`, each edge
is on a tour, provided that this is true in all smaller cases.
-/

open Equiv
open scoped Pointwise

namespace Shifts

universe u

/-- `D` is a set of involutions closed under conjugation, and any two elements `d`, `e` of `D` that are
conjugate commute or satisfy the braid relation; in the second case every conjugate of `d` commutes with
one of `d`, `e`, `d * e * d`. -/
structure Classwise {G : Type*} [Group G] (D : Set G) : Prop where
  conj : ∀ g : G, ∀ d ∈ D, g * d * g⁻¹ ∈ D
  sq : ∀ d ∈ D, d * d = 1
  braid : ∀ d ∈ D, ∀ e ∈ D, IsConj d e → ¬ Commute d e → d * e * d = e * d * e
  third : ∀ d ∈ D, ∀ e ∈ D, ∀ f ∈ D, IsConj d e → IsConj d f → ¬ Commute d e →
    Commute f d ∨ Commute f e ∨ Commute f (d * e * d)

namespace Classwise
variable {G H : Type*} [Group G] [Group H] {D : Set G}

lemma inv (hD : Classwise D) {d : G} (hd : d ∈ D) : d⁻¹ = d := inv_eq_of_mul_eq_one_left (hD.sq d hd)

/-- One class of `D`. -/
lemma cls (hD : Classwise D) {r : G} (hr : r ∈ D) : Sympl {t | IsConj r t} := by
  have hsub : ∀ t, IsConj r t → t ∈ D := fun t ht => by
    obtain ⟨g, rfl⟩ := isConj_iff.1 ht; exact hD.conj g r hr
  exact
  { conj := fun g d hd => hd.trans (isConj_iff.2 ⟨g, rfl⟩)
    sq := fun d hd => hD.sq d (hsub d hd)
    braid := fun d hd e he => hD.braid d (hsub d hd) e (hsub e he) (hd.symm.trans he)
    third := fun d hd e he f hf => hD.third d (hsub d hd) e (hsub e he) f (hsub f hf) (hd.symm.trans he)
      (hd.symm.trans hf) }

lemma comap (hD : Classwise D) (φ : H →* G) (hφ : Function.Injective φ) : Classwise (φ ⁻¹' D) := by
  have hc : ∀ {a b : H}, Commute (φ a) (φ b) ↔ Commute a b := fun {a b} => by
    constructor
    · intro h; exact hφ (by rw [map_mul, map_mul]; exact h)
    · intro h; exact h.map φ
  have hi : ∀ {a b : H}, IsConj a b → IsConj (φ a) (φ b) := fun {a b} h => by
    obtain ⟨g, rfl⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨φ g, by simp only [map_mul, map_inv]⟩
  exact
  { conj := fun g d hd => by
      show φ _ ∈ D
      rw [map_mul, map_mul, map_inv]; exact hD.conj _ _ hd
    sq := fun d hd => hφ (by rw [map_mul, map_one]; exact hD.sq _ hd)
    braid := fun d hd e he h1 h2 => hφ (by
      simp only [map_mul]; exact hD.braid _ hd _ he (hi h1) (fun h => h2 (hc.1 h)))
    third := fun d hd e he f hf h1 h2 h3 => by
      have := hD.third _ hd _ he _ hf (hi h1) (hi h2) (fun h => h3 (hc.1 h))
      rwa [← map_mul, ← map_mul, hc, hc, hc] at this }

lemma map (hD : Classwise D) (φ : G →* H) (hφ : Function.Surjective φ) : Classwise (φ '' D) := by
  have hi : ∀ a ∈ D, ∀ b ∈ D, IsConj (φ a) (φ b) → ∃ b' ∈ D, φ b' = φ b ∧ IsConj a b' := by
    intro a ha b _ h
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    obtain ⟨g, rfl⟩ := hφ g
    exact ⟨g * a * g⁻¹, hD.conj g a ha, by rw [← hg]; simp only [map_mul, map_inv], isConj_iff.2 ⟨g, rfl⟩⟩
  exact
  { conj := by
      rintro g _ ⟨d, hd, rfl⟩
      obtain ⟨g, rfl⟩ := hφ g
      exact ⟨g * d * g⁻¹, hD.conj g d hd, by simp only [map_mul, map_inv]⟩
    sq := by
      rintro _ ⟨d, hd, rfl⟩
      rw [← map_mul, hD.sq d hd, map_one]
    braid := by
      rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ h1 h2
      obtain ⟨e', he', h3, h4⟩ := hi d hd e he h1
      rw [← h3] at h2 ⊢
      simp only [← map_mul]
      rw [hD.braid d hd e' he' h4 fun h => h2 (h.map φ)]
    third := by
      rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h1 h2 h3
      obtain ⟨e', he', h4, h5⟩ := hi d hd e he h1
      obtain ⟨f', hf', h6, h7⟩ := hi d hd f hf h2
      rw [← h4] at h3 ⊢
      rw [← h6]
      simp only [← map_mul]
      rcases hD.third d hd e' he' f' hf' h5 h7 fun h => h3 (h.map φ) with h | h | h
      · exact Or.inl (h.map φ)
      · exact Or.inr (Or.inl (h.map φ))
      · exact Or.inr (Or.inr (h.map φ)) }

end Classwise

lemma Sympl.classwise {G : Type*} [Group G] {D : Set G} (hD : Sympl D) : Classwise D :=
  ⟨hD.conj, hD.sq, fun d hd e he _ => hD.braid d hd e he, fun d hd e he f hf _ _ => hD.third d hd e he f hf⟩

/-- In all cases smaller than `n`, each edge is on a tour. -/
def BelowC (n : ℕ) : Prop :=
  ∀ (G V : Type u) [Group G] [Finite G] [MulAction G V] [Finite V] [MulAction.IsPretransitive G V]
    (D : Set G), Classwise D → Subgroup.closure D = ⊤ → Nat.card G + Nat.card V < n →
    AllEdges (insert 1 D) V

lemma steps_inv {G : Type*} [Group G] {D : Set G} (hD : Classwise D) : ∀ s ∈ insert 1 D, s⁻¹ ∈ insert 1 D := by
  rintro s (rfl | hs)
  · rw [inv_one]; exact Or.inl rfl
  · rw [hD.inv hs]; exact Or.inr hs

lemma steps_conj {G : Type*} [Group G] {D : Set G} (hD : Classwise D) : ∀ g : G, ∀ s ∈ insert 1 D, g * s * g⁻¹ ∈ insert 1 D := by
  rintro g s (rfl | hs)
  · rw [mul_one, mul_inv_cancel]; exact Or.inl rfl
  · exact Or.inr (hD.conj g s hs)

section
variable {G V : Type u} [Group G] [Finite G] [MulAction G V] [Finite V] {D : Set G}

lemma card_lt_of_ne_top {H : Subgroup G} (hne : H ≠ ⊤) : Nat.card H < Nat.card G := by
  rw [← Subgroup.card_top (G := G)]
  exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 (lt_top_iff_ne_top.2 hne)) (Set.toFinite _)

/-- Proper subgroups generated by elements of `D` have tours through each edge of each orbit. -/
lemma edgeFull_of_below (hD : Classwise D) (ih : BelowC.{u} (Nat.card G + Nat.card V)) {H : Subgroup G}
    (hgen : H ≤ Subgroup.closure (D ∩ H)) (hne : H ≠ ⊤) : EdgeFull (insert 1 D) H V := by
  have h := edgeFull_range (V := V) (S := insert 1 D) H.subtype fun A _ _ _ i hi _ => by
    have h1 := ih H A (H.subtype ⁻¹' D) (hD.comap H.subtype Subtype.val_injective)
      (closure_subtype hgen) (add_lt_add_of_lt_of_le (card_lt_of_ne_top hne)
        (Nat.card_le_card_of_injective i hi))
    have h2 : H.subtype ⁻¹' (insert 1 D) = insert 1 (H.subtype ⁻¹' D) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_insert_iff, Subgroup.subtype_apply, OneMemClass.coe_eq_one]
    rw [h2]; exact h1
  rwa [Subgroup.range_subtype] at h

/-- **Blocks.** If some `s ∈ D` maps a block `B ≠ V` to itself and moves the point `x` of `B`, every edge
at `x` is on a tour. -/
theorem edge_of_block [MulAction.IsPretransitive G V] (hD : Classwise D)
    (hgen : Subgroup.closure D = ⊤) (ih : BelowC.{u} (Nat.card G + Nat.card V)) {B : Set V}
    (hB : MulAction.IsBlock G B) (hBne : B ≠ Set.univ) {s : G} (hs : s ∈ D) (hsB : s • B = B) {x : V}
    (hx : x ∈ B) (hsx : s • x ≠ x) {r : G} (hr : r ∈ insert 1 D) (hrx : r • x ≠ x) :
    ∃ σ : Perm V, Tour (insert 1 D) ⊤ (Set.univ : Set V) σ ∧ σ x = r • x := by
  classical
  set L := MulAction.stabilizer G B with hL
  set H := Subgroup.closure (D ∩ L) with hH
  have hHL : H ≤ L := (Subgroup.closure_le _).2 Set.inter_subset_right
  have hgenH : H ≤ Subgroup.closure (D ∩ H) :=
    Subgroup.closure_mono fun t ht => ⟨ht.1, Subgroup.subset_closure ht⟩
  have hsH : s ∈ H := Subgroup.subset_closure ⟨hs, hsB⟩
  have hnorm : ∀ g ∈ L, ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g hg h hh
    have : H ≤ H.comap (MulAut.conj g).toMonoidHom := by
      conv_lhs => rw [hH]
      refine (Subgroup.closure_le _).2 fun x hx => ?_
      exact Subgroup.subset_closure ⟨hD.conj g x hx.1, L.mul_mem (L.mul_mem hg hx.2) (L.inv_mem hg)⟩
    exact this hh
  set O : Set V := MulAction.orbit H x with hO
  have hxO : x ∈ O := MulAction.mem_orbit_self x
  have hOB : O ⊆ B := by
    rintro _ ⟨⟨h, hh⟩, rfl⟩
    have : h • B = B := hHL hh
    rw [← this]; exact Set.smul_mem_smul_set hx
  have hOblock : MulAction.IsBlock G O := by
    rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
    rintro g ⟨z, ⟨w, hw, rfl⟩, hz⟩
    have hgL : g ∈ L := by
      show g • B = B
      exact MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB
        ⟨g • w, Set.smul_mem_smul_set (hOB hw), hOB hz⟩
    have h1 : ∀ d, d ∈ O → g • d ∈ O := by
      intro d hd
      have hdx : d ∈ MulAction.orbit H w := by rw [MulAction.orbit_eq_iff.2 hw]; exact hd
      obtain ⟨⟨h, hh⟩, rfl⟩ := hdx
      rw [hO, ← MulAction.orbit_eq_iff.2 hz]
      exact ⟨⟨g * h * g⁻¹, hnorm g hgL h hh⟩, by simp [Subgroup.mk_smul, mul_smul]⟩
    apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
    · rintro _ ⟨d, hd, rfl⟩; exact h1 d hd
    · rw [Set.ncard_smul_set]
  -- the translates of `O`
  let Q := MulAction.orbit G O
  have hrep : ∀ v : V, ∃ d : Q, v ∈ (d : Set V) := by
    intro v
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x v
    exact ⟨⟨g • O, g, rfl⟩, Set.smul_mem_smul_set hxO⟩
  choose q hq using hrep
  have huniq : ∀ (v : V) (d : Q), v ∈ (d : Set V) → d = q v := by
    rintro v ⟨_, g, rfl⟩ hv
    have h2 := hq v
    obtain ⟨g', hg'⟩ := (q v).2
    apply Subtype.ext
    rw [← hg'] at h2 ⊢
    by_contra hne
    exact Set.disjoint_left.1 (hOblock hne) hv h2
  have hqs : ∀ (g : G) x, q (g • x) = g • q x := fun g x =>
    (huniq _ _ (Set.smul_mem_smul_set (hq x))).symm
  have hsurj : Function.Surjective q := by
    rintro ⟨_, g, rfl⟩
    exact ⟨g • x, (huniq _ _ (Set.smul_mem_smul_set hxO)).symm⟩
  have hfib : ∀ z, q z = q x ↔ z ∈ O := by
    have e : q x = ⟨O, 1, one_smul _ _⟩ := (huniq x ⟨O, 1, one_smul _ _⟩ hxO).symm
    intro z
    constructor
    · intro hz
      have := hq z
      rw [hz, e] at this
      exact this
    · intro hz
      rw [e]; exact (huniq z ⟨O, 1, one_smul _ _⟩ hz).symm
  have hsxO : s • x ∈ O := ⟨⟨s, hsH⟩, rfl⟩
  have : Finite Q := Finite.of_surjective q hsurj
  have hcardQ : Nat.card Q < Nat.card V := by
    by_contra hle
    have hb := (Nat.bijective_iff_surjective_and_card q).2
      ⟨hsurj, le_antisymm (not_lt.1 hle) (Nat.card_le_card_of_surjective q hsurj)⟩
    exact hsx (hb.1 ((hfib _).2 hsxO))
  have hne : H ≠ ⊤ := by
    intro h
    apply hBne
    ext z
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x z
    have hg : g • B = B := hHL (h ▸ Subgroup.mem_top g)
    simp only [Set.mem_univ, iff_true]
    rw [← hg]; exact Set.smul_mem_smul_set hx
  have hfull := edgeFull_of_below hD ih hgenH hne
  have hQ : AllEdges (insert 1 D) Q := ih G Q D hD hgen (by omega)
  have hset : ∀ a, q a = q x → {z | q z = q a} = O := fun a ha => by
    ext z
    rw [Set.mem_ofPred_eq, ha]; exact hfib z
  by_cases hc : q (r • x) = q x
  · -- the edge lies in the block
    have hrD : r ∈ D := hr.resolve_left fun h => hrx (by rw [h, one_smul])
    have hrxO : r • x ∈ O := (hfib _).1 hc
    have hrL : r ∈ L := MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB
      ⟨r • x, Set.smul_mem_smul_set hx, hOB hrxO⟩
    obtain ⟨κ, k1, k2⟩ := hfull x r hr (Subgroup.subset_closure ⟨hrD, hrL⟩) hrx
    have hmove : κ (r • x) ≠ r • x := by
      intro h
      obtain ⟨i, hi⟩ := (k1.one (r • x) hrxO x).1 hxO
      rw [Function.IsFixedPt.perm_zpow h i] at hi
      exact hrx hi
    obtain ⟨t, ht, -, htq⟩ : ∃ t ∈ insert 1 D, t ∈ (⊤ : Subgroup G) ∧ t • q x ≠ q x := by
      refine exists_move (S := insert 1 D) (H := ⊤) ?_ ?_
      · rw [← hgen]
        exact Subgroup.closure_mono fun t ht => ⟨Or.inr ht, Subgroup.subset_closure ht⟩
      · by_contra h
        push Not at h
        apply hBne
        ext z
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x z
        simp only [Set.mem_univ, iff_true]
        exact hOB ((hfib _).1 (by rw [hqs, h g trivial]))
    obtain ⟨τ, t1, t2⟩ := hQ (q x) t ht htq
    obtain ⟨σ, s1, -, s3⟩ := lift_fiber_edge (steps_inv hD) (steps_conj hD) q hqs t1 (a := r • x) (κ₀ := κ)
      (by rw [hset _ hc]; exact k1.mono le_top) hmove ht (by rw [hc]; exact t2) (by rw [hc, t2]; exact htq)
    exact ⟨σ, s1, by rw [s3 x hc.symm (Ne.symm hrx), k2]⟩
  · obtain ⟨κ, k1, k2⟩ := hfull x s (Or.inr hs) hsH hsx
    rw [hqs] at hc
    obtain ⟨τ, t1, t2⟩ := hQ (q x) r hr hc
    obtain ⟨σ, s1, s2, -⟩ := lift_fiber_edge (steps_inv hD) (steps_conj hD) q hqs t1 (a := x) (κ₀ := κ)
      (by rw [hset _ rfl]; exact k1.mono le_top) (by rw [k2]; exact hsx) hr t2 (by rw [t2]; exact hc)
    exact ⟨σ, s1, s2⟩

/-- The same for all edges: one point that is moved inside a block is enough. -/
theorem allEdges_of_block [MulAction.IsPretransitive G V] (hD : Classwise D)
    (hgen : Subgroup.closure D = ⊤) (ih : BelowC.{u} (Nat.card G + Nat.card V)) {B : Set V}
    (hB : MulAction.IsBlock G B) (hBne : B ≠ Set.univ) {s : G} (hs : s ∈ D) (hsB : s • B = B) {y : V}
    (hy : y ∈ B) (hsy : s • y ≠ y) : AllEdges (insert 1 D) V := by
  intro x r hr hrx
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y x
  refine edge_of_block hD hgen ih (B := g • B) (hB.translate g) (fun h => hBne ?_) (hD.conj g s hs) ?_
    (Set.smul_mem_smul_set hy) ?_ hr hrx
  · rw [← inv_smul_smul g B, h, Set.smul_set_univ]
  · rw [smul_smul, inv_mul_cancel_right, mul_smul, hsB]
  · rw [smul_smul, inv_mul_cancel_right, mul_smul]
    exact fun h => hsy (MulAction.injective g h)

end

end Shifts

#print axioms Shifts.allEdges_of_block
