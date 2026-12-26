import TheoremD.Switching
import TheoremD.Main

/-! Switching a forest of triples when only `(ab)³ = 1` is known. The proofs are those of
`TheoremD/Switching.lean`, which assumes `(abac)² = 1` as well but does not use it. Functions on points may take values in any type. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected
open Module

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `a`, `b` are involutions with `(ab)³ = 1`, and `b ∈ D`. -/
structure Hex (a b : G) (D : Subgroup G) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  braid : a * b * a = b * a * b
  b_mem : b ∈ D

namespace Hex
variable (H : Hex a b D)
include H

lemma pb (g : G) : ((g * b : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.b_mem
lemma aa (g : G) : g * a * a = g := by rw [mul_assoc, H.a2, mul_one]
lemma bb (g : G) : g * b * b = g := by rw [mul_assoc, H.b2, mul_one]
lemma aba (g : G) : g * a * b * a = g * b * a * b := by
  simpa only [mul_assoc] using congrArg (g * ·) H.braid
lemma paba (g : G) : ((g * a * b * a : G) : G ⧸ D) = (g * b * a : G) := by rw [H.aba, H.pb]

end Hex

/-- `R` relates all points of `Z` to each other, and for `g ∈ T` the points `gD, gaD, gbaD` of the
triple of `g` to each other. -/
def Glues (a b : G) (Z : Set (G ⧸ D)) (T : Finset G) (R : Setoid (G ⧸ D)) : Prop :=
  (∀ x ∈ Z, ∀ y ∈ Z, R x y) ∧ ∀ g ∈ T, R (g : G) (g * a : G) ∧ R (g : G) (g * b * a : G)

/-- What we know about the 2-factor after switching the triples of `T`. This is `TheoremD.Good`
with equivalence relations in place of rational functions. -/
structure Good (a b c : G) (Z : Set (G ⧸ D)) (T : Finset G) (col : G → G) : Prop where
  valid : Valid a b c col
  rb : ∀ g, (fac a b c col).Reachable g (g * b)
  rc : ∀ g, (fac a b c col).Reachable g (g * c)
  rZ : ∀ g g' : G, (g : G ⧸ D) ∈ Z → (g' : G ⧸ D) ∈ Z → (fac a b c col).Reachable g g'
  rT : ∀ e ∈ T, (fac a b c col).Reachable e (e * a) ∧ (fac a b c col).Reachable e (e * b * a)
  free : ∀ g, col g = a ∨ ∀ R, Glues a b Z T R → R (g : G ⧸ D) (g * a : G)

lemma Good.const {L : Type*} {Z : Set (G ⧸ D)} {T : Finset G} {col : G → G}
    (hG : Good a b c Z T col) (hb : b ∈ D) (hc : c ∈ D) {f : G ⧸ D → L}
    (hf : Glues a b Z T (Setoid.ker f)) {u v : G}
    (h : (fac a b c col).Adj u v) : f (u : G ⧸ D) = f (v : G ⧸ D) := by
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
  rcases hs with rfl | rfl | rfl
  · exact ((hG.free u).resolve_left (Ne.symm h1)) _ hf
  · rw [QuotientGroup.mk_mul_of_mem u hb]
  · rw [QuotientGroup.mk_mul_of_mem u hc]

open Classical in
/-- Switching one more triple whose three points lie in different components. The colour is `b` on the
hexagon of the triple and unchanged elsewhere. -/
lemma Hex.insert_col {L : Type*} [Finite G] (H : Hex a b D) (I : Invs a b c) (hcD : c ∈ D)
    {Z : Set (G ⧸ D)} {T : Finset G} {col : G → G} (hG : Good a b c Z T col) (e : G)
    (f : G ⧸ D → L) (hf : Glues a b Z T (Setoid.ker f)) (h1 : f (e : G) ≠ f (e * a : G))
    (h2 : f (e : G) ≠ f (e * b * a : G)) (h3 : f (e * a : G) ≠ f (e * b * a : G)) :
    ∃ col', Good a b c Z (insert e T) col' ∧
      (∀ g, (g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨ g = e * b * a * b) →
        col' g = b) ∧
      ∀ g, ¬ (g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨ g = e * b * a * b) →
        col' g = col g := by
  -- the hexagon
  let O : Set G := {e, e * b, e * a, e * a * b, e * b * a, e * b * a * b}
  have hO : ∀ g, g ∈ O ↔ g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨
      g = e * b * a * b := fun g => by simp [O]
  have hOb : ∀ g, g ∈ O → g * b ∈ O := by
    intro g hg
    rw [hO] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have hOa : ∀ g, g ∈ O → g * a ∈ O := by
    intro g hg
    rw [hO] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [H.aa, H.aba, H.bb, true_or, or_true]
  have hfb : ∀ g : G, f (g * b : G) = f (g : G) := fun g => by rw [H.pb]
  have hfO : ∀ g ∈ O, f (g : G) ≠ f (g * a : G) := by
    intro g hg
    rw [hO] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [H.aa, H.aba, H.bb, hfb]) <;>
      first | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm
  have hcolO : ∀ g ∈ O, col g = a := fun g hg =>
    (hG.free g).resolve_right fun h => hfO g hg (h _ hf)
  let col' : G → G := fun g => if g ∈ O then b else col g
  have hin : ∀ g ∈ O, col' g = b := fun g hg => by simp [col', hg]
  have hout : ∀ g, g ∉ O → col' g = col g := fun g hg => by simp [col', hg]
  have hv : Valid a b c col' := by
    intro g
    by_cases hg : g ∈ O
    · rw [hin g hg]
      exact ⟨by simp, hin _ (hOb g hg)⟩
    · rw [hout g hg]
      refine ⟨(hG.valid g).1, ?_⟩
      by_cases hg' : g * col g ∈ O
      · exfalso
        have h3 := (hG.valid g).2
        rw [hcolO _ hg'] at h3
        apply hg
        have := hOa _ hg'
        rwa [← h3, H.aa] at this
      · rw [hout _ hg', (hG.valid g).2]
  -- lost edges are `b`-edges of the hexagon
  have hlost : ∀ u v, (fac a b c col).Adj u v → ¬ (fac a b c col').Adj u v →
      u ∈ O ∧ v = u * b := by
    intro u v huv hn
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
    have h4 : s = col' u := by
      by_contra h
      exact hn (I.adj hv hs u h)
    by_cases hu : u ∈ O
    · rw [hin u hu] at h4; exact ⟨hu, by rw [h4]⟩
    · rw [hout u hu] at h4; exact absurd h4 h3
  have hsame : ∀ u ∈ O, ∀ u' ∈ O, f (u : G) = f (u' : G) → u' = u ∨ u' = u * b := by
    intro u hu u' hu' h
    rw [hO] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [hfb] at h) <;>
      first
        | exact absurd h h1
        | exact absurd h h2
        | exact absurd h h3
        | exact absurd h.symm h1
        | exact absurd h.symm h2
        | exact absurd h.symm h3
        | simp [H.bb]
  have hkeep : ∀ u v, (fac a b c col).Reachable u v → (fac a b c col').Reachable u v := by
    intro u v huv
    refine reach_of_toggle (I.isCycles hG.valid) (fun g => f (g : G))
      (fun u v h => hG.const H.b_mem hcD hf h) ?_ huv
    intro u v u' v' h3 h4 h5 h6 h7
    obtain ⟨hu, rfl⟩ := hlost u v h3 h4
    obtain ⟨hu', rfl⟩ := hlost u' v' h5 h6
    rcases hsame u hu u' hu' h7 with rfl | rfl
    · rfl
    · rw [H.bb]; exact Sym2.eq_swap
  have hnew : ∀ g ∈ O, (fac a b c col').Reachable g (g * a) := fun g hg =>
    (I.adj hv (by simp) g (by rw [hin g hg]; exact I.ab)).reachable
  refine ⟨col', ⟨hv, fun g => hkeep _ _ (hG.rb g), fun g => hkeep _ _ (hG.rc g),
    fun g g' hg hg' => hkeep _ _ (hG.rZ g g' hg hg'), ?_, ?_⟩,
    fun g hg => hin g ((hO g).2 hg), fun g hg => hout g fun h => hg ((hO g).1 h)⟩
  · intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · refine ⟨hnew _ ((hO _).2 (by simp)), ?_⟩
      exact (hkeep _ _ (hG.rb e')).trans (hnew _ ((hO _).2 (by simp)))
    · exact ⟨hkeep _ _ (hG.rT e' he').1, hkeep _ _ (hG.rT e' he').2⟩
  · intro g
    by_cases hg : g ∈ O
    · right
      intro R hR
      obtain ⟨e1, e2⟩ := hR.2 e (Finset.mem_insert_self _ _)
      have e3 := R.trans (R.symm e1) e2
      rw [hO] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [H.aa, H.aba, H.bb, H.pb] ) <;>
        first | exact e1 | exact e2 | exact e3 | exact R.symm e1 | exact R.symm e2 | exact R.symm e3
    · rw [hout g hg]
      refine (hG.free g).imp id fun h R hR => h R ⟨hR.1, fun e' he' => ?_⟩
      exact hR.2 e' (Finset.mem_insert_of_mem he')

open Classical in
/-- Switching one more triple whose three points lie in different components. Only the hexagon of
the triple changes. -/
lemma Hex.insert' {L : Type*} [Finite G] (H : Hex a b D) (I : Invs a b c) (hcD : c ∈ D)
    {Z : Set (G ⧸ D)} {T : Finset G} {col : G → G} (hG : Good a b c Z T col) (e : G)
    (f : G ⧸ D → L) (hf : Glues a b Z T (Setoid.ker f)) (h1 : f (e : G) ≠ f (e * a : G))
    (h2 : f (e : G) ≠ f (e * b * a : G)) (h3 : f (e * a : G) ≠ f (e * b * a : G)) :
    ∃ col', Good a b c Z (insert e T) col' ∧ ∀ g, col' g = col g ∨ col' g = b ∧
      (g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨ g = e * b * a * b) := by
  obtain ⟨col', h, h4, h5⟩ := H.insert_col I hcD hG e f hf h1 h2 h3
  refine ⟨col', h, fun g => ?_⟩
  by_cases hg : g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨ g = e * b * a * b
  · exact Or.inr ⟨h4 g hg, hg⟩
  · exact Or.inl (h5 g hg)

open Classical in
/-- Switching one more triple whose three points lie in different components. -/
lemma Hex.insert {L : Type*} [Finite G] (H : Hex a b D) (I : Invs a b c) (hcD : c ∈ D)
    {Z : Set (G ⧸ D)} {T : Finset G} {col : G → G} (hG : Good a b c Z T col) (e : G)
    (f : G ⧸ D → L) (hf : Glues a b Z T (Setoid.ker f)) (h1 : f (e : G) ≠ f (e * a : G))
    (h2 : f (e : G) ≠ f (e * b * a : G)) (h3 : f (e * a : G) ≠ f (e * b * a : G)) :
    ∃ col', Good a b c Z (insert e T) col' :=
  (H.insert' I hcD hG e f hf h1 h2 h3).imp fun _ h => h.1

open Classical in
/-- Switching a whole forest of triples. It is enough that for every `e ∈ S` some function on the
points, with values in any type, is constant on `Z` and on the other triples of `S` and takes three
different values on the triple of `e`. -/
lemma Hex.forest {L : Type*} [Finite G] (H : Hex a b D) (I : Invs a b c) (hcD : c ∈ D)
    {Z : Set (G ⧸ D)} {col : G → G} (hG : Good a b c Z ∅ col) (S : Finset G)
    (hS : ∀ e ∈ S, ∃ f : G ⧸ D → L, Glues a b Z (S.erase e) (Setoid.ker f) ∧
      f (e : G) ≠ f (e * a : G) ∧ f (e : G) ≠ f (e * b * a : G) ∧
      f (e * a : G) ≠ f (e * b * a : G)) :
    ∃ col', Good a b c Z S col' := by
  have key : ∀ T : Finset G, T ⊆ S → ∃ col', Good a b c Z T col' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col, hG⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col', h'⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨f, hf, h1, h2, h3⟩ := hS e (hT (Finset.mem_insert_self _ _))
      refine H.insert I hcD h' e f ⟨hf.1, fun e' he' => hf.2 e' ?_⟩ h1 h2 h3
      exact Finset.mem_erase.2 ⟨fun h => he (h ▸ he'), hT (Finset.mem_insert_of_mem he')⟩
  exact key S subset_rfl

/-- If the switched triples and `Z` connect all points, the 2-factor is connected. -/
lemma Good.connected {Z : Set (G ⧸ D)} {T : Finset G} {col : G → G}
    (hG : Good a b c Z T col) (hD : D = Subgroup.closure {b, c}) (I : Invs a b c)
    (hspan : ∀ R : Setoid (G ⧸ D), Glues a b Z T R → ∀ x y, R x y) (g : G) :
    (fac a b c col).Reachable 1 g := by
  have hcoset : ∀ d ∈ D, ∀ g, (fac a b c col).Reachable g (g * d) := by
    intro d hd
    rw [hD] at hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ g, (fac a b c col).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left I.b2, hG.rb⟩, ⟨inv_eq_of_mul_eq_one_left I.c2, hG.rc⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  have hmk : ∀ g g' : G, (g : G ⧸ D) = g' → (fac a b c col).Reachable g g' := by
    intro g g' h
    have := hcoset _ (QuotientGroup.eq.1 h) g
    simpa using this
  let R : Setoid (G ⧸ D) := Setoid.comap (Quotient.out : G ⧸ D → G)
    (fac a b c col).reachableSetoid
  have hR : ∀ g g' : G, (fac a b c col).Reachable g g' → R (g : G) (g' : G) := by
    intro g g' h
    exact ((hmk _ _ (QuotientGroup.out_eq' _)).trans h).trans
      (hmk _ _ (QuotientGroup.out_eq' _).symm)
  have h1 := hspan R ⟨fun x hx y hy => ?_, fun e he => ⟨hR _ _ (hG.rT e he).1,
    hR _ _ (hG.rT e he).2⟩⟩ ((1 : G) : G ⧸ D) (g : G ⧸ D)
  · have h2 : (fac a b c col).Reachable ((1 : G) : G ⧸ D).out (g : G ⧸ D).out := h1
    exact ((hmk _ _ (QuotientGroup.out_eq' _).symm).trans h2).trans
      (hmk _ _ (QuotientGroup.out_eq' _))
  · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k', rfl⟩ := QuotientGroup.mk_surjective y
    exact hR _ _ (hG.rZ k k' hx hy)

/-- `Z` and the triples `gD, gaD, gbaD`, `g ∈ S`, join all points: an equivalence relation that
relates all points of `Z` to each other, and the points of each of these triples to each other,
relates everything. -/
def JoinsAll (a b : G) (Z : Set (G ⧸ D)) (S : Finset G) : Prop :=
  ∀ R : Setoid (G ⧸ D), Glues a b Z S R → ∀ x y, R x y

open Classical in
/-- A set of triples that joins everything and has the size of a forest is free: the values on
its triples can be prescribed. -/
lemma JoinsAll.free [Fintype G] {Z : Finset (G ⧸ D)} {S : Finset G} (hZ : Z.Nonempty)
    (h : JoinsAll a b (Z : Set (G ⧸ D)) S)
    (hS : 2 * S.card + Z.card = Nat.card (G ⧸ D)) (x y : G → ℚ) :
    ∃ f : G ⧸ D → ℚ, (∀ p ∈ Z, ∀ q ∈ Z, f p = f q) ∧
      ∀ e ∈ S, f (e * a : G) - f (e : G) = x e ∧ f (e * b * a : G) - f (e : G) = y e := by
  let L : constOn Z →ₗ[ℚ] (S → ℚ) × (S → ℚ) :=
    { toFun := fun f => (fun e => f.1 (e.1 * a : G) - f.1 (e.1 : G),
        fun e => f.1 (e.1 * b * a : G) - f.1 (e.1 : G))
      map_add' := fun f g => by
        ext e <;> simp <;> ring
      map_smul' := fun q f => by
        ext e <;> simp <;> ring }
  have hker : finrank ℚ (LinearMap.ker L) ≤ 1 := by
    let one : constOn Z := ⟨fun _ => 1, fun _ _ _ _ => rfl⟩
    have : LinearMap.ker L ≤ Submodule.span ℚ {one} := by
      intro f hf
      rw [LinearMap.mem_ker] at hf
      have h1 := congrArg Prod.fst hf
      have h2 := congrArg Prod.snd hf
      have hc := h (Setoid.ker f.1) ⟨fun x hx y hy => f.2 x hx y hy, fun g hg =>
        ⟨(sub_eq_zero.1 (congrFun h1 ⟨g, hg⟩)).symm, (sub_eq_zero.1 (congrFun h2 ⟨g, hg⟩)).symm⟩⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨f.1 ((1 : G) : G ⧸ D), Subtype.ext (funext fun x => ?_)⟩
      have : f.1 ((1 : G) : G ⧸ D) = f.1 x := hc _ _
      simp [one, this]
    exact (Submodule.finrank_mono this).trans ((finrank_span_le_card ({one} : Set (constOn Z))).trans (by simp))
  have hW := finrank_constOn Z hZ
  have hrn := L.finrank_range_add_finrank_ker
  have hcod : finrank ℚ ((S → ℚ) × (S → ℚ)) = 2 * S.card := by
    rw [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe]; ring
  rw [Nat.card_eq_fintype_card] at hS
  have htop : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 htop (fun e => x e.1, fun e => y e.1)
  exact ⟨f.1, f.2, fun e he => ⟨congrFun (congrArg Prod.fst hf) ⟨e, he⟩,
    congrFun (congrArg Prod.snd hf) ⟨e, he⟩⟩⟩

open Classical in
/-- A good 2-factor on `Z` and a forest of triples that joins everything give a Hamilton
cycle. -/
theorem Hex.hamiltonian_classical [Fintype G] (H : Hex a b D) (I : Invs a b c)
    (hD : D = Subgroup.closure {b, c}) {Z : Finset (G ⧸ D)} (hZ : Z.Nonempty) {col : G → G}
    (hG : Good a b c (Z : Set (G ⧸ D)) ∅ col) {S : Finset G} (hS : JoinsAll a b (Z : Set (G ⧸ D)) S)
    (hcard : 2 * S.card + Z.card = Nat.card (G ⧸ D)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hcD : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  obtain ⟨col', hG'⟩ := H.forest (L := ℚ) I hcD hG S fun e he => by
    obtain ⟨f, hf1, hf2⟩ := hS.free hZ hcard (fun e' => if e' = e then 1 else 0)
      (fun e' => if e' = e then 2 else 0)
    have h3 := hf2 e he
    simp only [ite_true] at h3
    refine ⟨f, ⟨fun x hx y hy => hf1 x hx y hy, fun e' he' => ?_⟩, ?_, ?_, ?_⟩
    · have h4 := hf2 e' (Finset.mem_of_mem_erase he')
      simp only [Finset.ne_of_mem_erase he', ite_false] at h4
      exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩
    all_goals intro h; linarith [h3.1, h3.2]
  exact I.hamiltonian hG'.valid (hG'.connected hD I hS)

/-- The same for any way to decide equality. -/
theorem Hex.hamiltonian [Fintype G] [DecidableEq G] (H : Hex a b D) (I : Invs a b c)
    (hD : D = Subgroup.closure {b, c}) {Z : Finset (G ⧸ D)} (hZ : Z.Nonempty) {col : G → G}
    (hG : Good a b c (Z : Set (G ⧸ D)) ∅ col) {S : Finset G} (hS : JoinsAll a b (Z : Set (G ⧸ D)) S)
    (hcard : 2 * S.card + Z.card = Nat.card (G ⧸ D)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  convert H.hamiltonian_classical I hD hZ hG hS hcard

end HardCase
