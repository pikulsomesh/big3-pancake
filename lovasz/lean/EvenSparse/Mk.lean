import EvenSparse.Sys

/-! The tree on the vertices, as a set of elements of `G`. -/

namespace EvenSparse

open HardCase PathTheorem CoreLoop OddOverlap OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open EvenRefl (RotN)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {m : ℕ} {col : G → G}

/-- The three elements of a hexagon that stand for its points. -/
def Leg (a b e u : G) : Prop := u = e ∨ u = e * a ∨ u = e * b * a

/-- Lines on the points of `G` with a lift `l t` of each. -/
structure Lin [Fintype G] (T : Ctx a b c D χ m col) {Ln : Type u} [Fintype Ln] (tr₀ : Ln → Finset (G ⧸ D))
    (l : Ln → G) (X : Finset (G ⧸ D)) (M B : ℕ) : Prop where
  legs : ∀ t p, p ∈ tr₀ t ↔ ∃ u, Leg a b (l t) u ∧ (u : G ⧸ D) = p
  deg : ∀ p, (univ.filter fun t => p ∈ tr₀ t).card = M
  two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr₀ t ∧ q ∈ tr₀ t).card ≤ 2
  cut₀ : ∀ C : Finset (G ⧸ D), M ≤ 100 * C.card → M ≤ 100 * Cᶜ.card →
    M * M ≤ 200 * (univ.filter fun t => (∃ p ∈ tr₀ t, p ∈ C) ∧ ∃ p ∈ tr₀ t, p ∉ C).card
  big : 2 * M + X.card ≤ Fintype.card (G ⧸ D)
  hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m col z
  inj : ∀ t t', ∀ κ ∈ Ker b c m, l t = κ * l t' → t = t'
  good : ∀ t, Disjoint (tr₀ t) X → ∀ u u', Leg a b (l t) u → Leg a b (l t) u' → (u : G ⧸ D) ≠ u' →
    Quotient.mk T.setd u ≠ Quotient.mk T.setd u'
  few : (univ.filter fun t => Disjoint (tr₀ t) X ∧ ∀ q ∈ tr₀ t, BandPt a b c D m col q).card ≤ B * M

/-- A vertex with nice elements. -/
def Ctx.Outv (T : Ctx a b c D χ m col) (v : Quotient T.setd) : Prop :=
  ∃ z, Nice a b c D m col z ∧ Quotient.mk T.setd z = v

/-- The two lifts. -/
def lif (b c : G) (m : ℕ) (σ : Bool) (z : G) : G := if σ then (c * b) ^ (m : ℤ) * z else z

section
variable [Fintype G] (T : Ctx a b c D χ m col) {Ln : Type u} [Fintype Ln] {tr₀ : Ln → Finset (G ⧸ D)}
  {l : Ln → G} {X : Finset (G ⧸ D)} {M B : ℕ} (L : Lin T tr₀ l X M B)

omit [Fintype G] in
lemma lif_pt (T : Ctx a b c D χ m col) (σ : Bool) (z : G) : ((lif b c m σ z : G) : G ⧸ D) = z := by
  cases σ
  · rfl
  · exact T.zeta_pt z

omit [Fintype G] in
lemma lif_iff (T : Ctx a b c D χ m col) (σ : Bool) (x y : G) :
    Quotient.mk T.setd (lif b c m σ x) = Quotient.mk T.setd (lif b c m σ y) ↔
      Quotient.mk T.setd x = Quotient.mk T.setd y := by
  cases σ
  · rfl
  · exact T.zeta_iff

/-- The vertex of a nice element. -/
noncomputable def vz (T : Ctx a b c D χ m col) (v₀ : {v // T.Outv v}) (z : G) : {v // T.Outv v} :=
  if h : Nice a b c D m col z then ⟨Quotient.mk T.setd z, z, h, rfl⟩ else v₀

omit [Fintype G] in
lemma vz_val (T : Ctx a b c D χ m col) (v₀ : {v // T.Outv v}) {z : G} (h : Nice a b c D m col z) :
    (vz T v₀ z).1 = Quotient.mk T.setd z := by unfold vz; rw [dite_eq_left h]

/-- The element of a line at a point. -/
noncomputable def leg (a b : G) (D : Subgroup G) (l : Ln → G) (t : Ln) (p : G ⧸ D) : G :=
  if h : ∃ u, Leg a b (l t) u ∧ (u : G ⧸ D) = p then h.choose else 1

include L

lemma Lin.leg_spec {t : Ln} {p : G ⧸ D} (h : p ∈ tr₀ t) : Leg a b (l t) (leg a b D l t p) ∧
    ((leg a b D l t p : G) : G ⧸ D) = p := by
  have h1 := (L.legs t p).1 h
  unfold leg; rw [dite_eq_left h1]; exact h1.choose_spec

lemma Lin.nice {t : Ln} (ht : Disjoint (tr₀ t) X) {p : G ⧸ D} (h : p ∈ tr₀ t) {z : G} (hz : (z : G ⧸ D) = p) :
    Nice a b c D m col z := by
  by_contra h1
  exact disjoint_left.1 ht h (hz ▸ (L.hX z).2 h1)

noncomputable instance : Fintype {v // T.Outv v} := Fintype.ofFinite _

/-- The system. -/
theorem Lin.dbl (v₀ : {v // T.Outv v}) : Dbl tr₀ X (oth a b c D m col)
    (fun v : {v // T.Outv v} => univ.filter fun p => ∃ z', ((z' : G) : G ⧸ D) = p ∧
      Nice a b c D m col z' ∧ Quotient.mk T.setd z' = v.1)
    (fun t σ p => vz T v₀ (lif b c m σ (leg a b D l t p))) M B := by
  have H := T.H
  have nl : ∀ {t p} σ, Disjoint (tr₀ t) X → p ∈ tr₀ t → Nice a b c D m col (lif b c m σ (leg a b D l t p)) :=
    fun σ ht h => L.nice T ht h ((lif_pt T σ _).trans (L.leg_spec T h).2)
  refine ⟨fun t => ?_, L.deg, L.two, L.cut₀, L.big, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : tr₀ t = {((l t : G) : G ⧸ D), ((l t * a : G) : G ⧸ D), ((l t * b * a : G) : G ⧸ D)} := by
      ext p
      rw [L.legs, mem_insert, mem_insert, mem_singleton]
      constructor
      · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr (Or.inl rfl), rfl⟩, ⟨_, Or.inr (Or.inr rfl), rfl⟩]
    rw [this]
    exact card_eq_three.2 ⟨_, _, _, H.ne1 _, H.ne2 _, H.ne3 _, rfl⟩
  · rintro ⟨v, z, hz, rfl⟩
    exact ⟨(z : G ⧸ D), mem_filter.2 ⟨mem_univ _, z, rfl, hz, rfl⟩⟩
  · rintro v p hp h
    obtain ⟨-, z, rfl, hz, -⟩ := mem_filter.1 hp
    exact (L.hX z).1 h hz
  · rintro ⟨v, hv⟩ p hp
    obtain ⟨-, z, rfl, hz, rfl⟩ := mem_filter.1 hp
    ext q
    rw [mem_filter, mem_insert, mem_singleton, ← T.pts_eq hz]
    exact and_iff_right (mem_univ _)
  · intro t ht σ p hp
    exact mem_filter.2 ⟨mem_univ _, _, (lif_pt T σ _).trans (L.leg_spec T hp).2, nl σ ht hp,
      (vz_val T v₀ (nl σ ht hp)).symm⟩
  · rintro t ht p hp ⟨v, hv⟩ hpv
    obtain ⟨-, z, h1, hz, rfl⟩ := mem_filter.1 hpv
    rcases T.two_v hz ((L.leg_spec T hp).2.trans h1.symm) with h | h
    · exact ⟨false, Subtype.ext ((vz_val T v₀ (nl false ht hp)).trans h)⟩
    · exact ⟨true, Subtype.ext ((vz_val T v₀ (nl true ht hp)).trans h)⟩
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ p h1 h2 hb
    obtain ⟨-, z, rfl, hz, rfl⟩ := mem_filter.1 h1
    obtain ⟨-, z', e, hz', rfl⟩ := mem_filter.1 h2
    have hc := hz.resolve_right fun h => T.oth_ne h hb
    exact Subtype.ext (T.rel_iff.2 ⟨1, one_mem _, by rw [one_mul]; exact hc.reach T.I T.h0 H.D_eq e.symm⟩)
  · intro t ht p hp hb h
    have h := congrArg Subtype.val h
    rw [vz_val T v₀ (nl true ht hp), vz_val T v₀ (nl false ht hp)] at h
    exact T.two_ne (by rw [(L.leg_spec T hp).2]; exact T.oth_eq.1 hb) h
  · intro t ht σ p hp q hq hne h
    have h := congrArg Subtype.val h
    rw [vz_val T v₀ (nl σ ht hp), vz_val T v₀ (nl σ ht hq)] at h
    have h1 := L.leg_spec T hp
    have h2 := L.leg_spec T hq
    exact L.good t ht _ _ h1.1 h2.1 (by rw [h1.2, h2.2]; exact hne) ((lif_iff T σ _ _).1 h)
  · refine (card_le_card fun t ht => ?_).trans L.few
    obtain ⟨-, h2, h3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, h2, fun q hq => T.oth_eq.1 (h3 q hq)⟩

/-- **The tree** on the vertices at nice points; `R` are pairs of vertices that are joined. -/
theorem Lin.tree (hM : 10 ^ 9 ≤ M) {ι : Type*} (R : Finset ι) (z : ι → Bool → G)
    (hz : ∀ i ∈ R, ∀ s, Nice a b c D m col (z i s))
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', Quotient.mk T.setd (z i s) = Quotient.mk T.setd (z j s') → i = j ∧ s = s')
    (hX : 10 ^ 6 * (X.card + R.card + 1) ≤ M) (hB : 10 ^ 5 * B ≤ M)
    (hodd : Odd (Nat.card {v // T.Outv v} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∃ t, Disjoint (tr₀ t) X ∧ ∃ σ, e = lif b c m σ (l t)) ∧
      2 * S.card + 1 = Nat.card {v // T.Outv v} - R.card ∧
      ∀ Q : Setoid (Quotient T.setd), (∀ e ∈ S, Q (Quotient.mk T.setd e) (Quotient.mk T.setd (e * a)) ∧
          Q (Quotient.mk T.setd e) (Quotient.mk T.setd (e * b * a))) →
        (∀ i ∈ R, Q (Quotient.mk T.setd (z i false)) (Quotient.mk T.setd (z i true))) →
        ∀ p q, T.Outv p → T.Outv q → Q p q := by
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  have hne : Nonempty {v // T.Outv v} := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Fintype.card_eq_zero] at hodd
    exact absurd hodd (by simp)
  obtain ⟨v₀⟩ := hne
  have N := L.dbl T v₀
  obtain ⟨S, s1, s2⟩ := N.tree hM R (fun i s => vz T v₀ (z i s)) (fun i hi j hj s s' h => by
    have h := congrArg Subtype.val h
    rw [vz_val T v₀ (hz i hi s), vz_val T v₀ (hz j hj s')] at h
    exact hdis i hi j hj s s' h) hX hB hodd
  let f : {t : Ln // Disjoint (tr₀ t) X} × Bool → G := fun t => lif b c m t.2 (l t.1.1)
  have hf : Function.Injective f := by
    rintro ⟨⟨t, ht⟩, σ⟩ ⟨⟨t', ht'⟩, σ'⟩ h
    have z1 := T.zeta_mem
    have key : t = t' := by
      cases σ <;> cases σ' <;> simp only [f, lif, ite_true, ite_false, Bool.false_eq_true] at h
      · exact L.inj t t' 1 (one_mem _) (by rw [one_mul]; exact h)
      · exact L.inj t t' _ z1 h
      · exact (L.inj t' t _ z1 h.symm).symm
      · exact L.inj t t' 1 (one_mem _) (by rw [one_mul]; exact mul_left_cancel h)
    subst key
    have n1 := T.zeta_ne
    congr 1
    cases σ <;> cases σ' <;> simp only [f, lif, ite_true, ite_false, Bool.false_eq_true] at h
    · rfl
    · exact absurd (mul_eq_right.1 h.symm) n1
    · exact absurd (mul_eq_right.1 h) n1
    · rfl
  refine ⟨S.image f, fun e he => ?_, by rw [card_image_of_injective _ hf]; exact s1, fun Q h1 h2 p q hp hq => ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact ⟨t.1.1, t.1.2, t.2, rfl⟩
  · refine s2 (Q.comap Subtype.val) (fun t ht x hx y hy => ?_) (fun i hi => ?_) ⟨p, hp⟩ ⟨q, hq⟩
    · have h3 := h1 (f t) (mem_image_of_mem _ ht)
      have key : ∀ x ∈ dtr tr₀ X (fun t σ p => vz T v₀ (lif b c m σ (leg a b D l t p))) t,
          Q (Quotient.mk T.setd (f t)) x.1 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have h4 := L.leg_spec T hp
        rw [vz_val T v₀ (L.nice T t.1.2 hp ((lif_pt T _ _).trans h4.2))]
        have e : ∀ u v : G, lif b c m t.2 (u * v) = lif b c m t.2 u * v := fun u v => by
          unfold lif; split_ifs
          · rw [mul_assoc]
          · rfl
        rcases h4.1 with h5 | h5 | h5 <;> rw [h5]
        · rw [e]; exact h3.1
        · rw [e, e]; exact h3.2
      exact Q.trans (Q.symm (key x hx)) (key y hy)
    · change Q (vz T v₀ (z i false)).1 (vz T v₀ (z i true)).1
      rw [vz_val T v₀ (hz i hi _), vz_val T v₀ (hz i hi _)]
      exact h2 i hi

end

end EvenSparse
