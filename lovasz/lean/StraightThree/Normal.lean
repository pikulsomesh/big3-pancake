import StraightThree.Merge
import Straight.CountColour

/-! Three hexagons at every point: what the count says about normal partitions, and about colours of
the triples (`STRAIGHT_THREE.md`, section 3). At the end the same for a system in which triples may
be repeated, if the different triples are as in `Sys3`. -/

namespace StraightThree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (comp join_eq)
open Classical

section
variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ}

/-- Only the partition into single points is normal with the number 2. -/
theorem normal_inj (H : Sys3 τ w) (N : Normal τ 2) : Function.Injective N.π := by
  let _ := N.fin
  let b : T → Finset N.P := fun t => if h : ∃ B ∈ N.𝓑, (τ t).image N.π ⊆ B then h.choose else ∅
  have hb : ∀ i, ∀ t ∈ TB τ N.π b i, i ∈ N.𝓑 ∧ (τ t).image N.π ⊆ i := by
    intro i t ht
    obtain ⟨h1, h2⟩ := mem_TB.1 ht
    have h3 : ((τ t).image N.π).card = 3 := h1
    have h4 := N.cover t (by omega)
    have h5 : b t = h4.choose := dite_eq_left h4
    rw [← h2, h5]
    exact h4.choose_spec
  have hPB : ∀ i, PB τ N.π b i ⊆ i := by
    intro i Y hY
    obtain ⟨t, ht, hYt⟩ := mem_PB.1 hY
    exact (hb i t ht).2 hYt
  have h0 : ∀ i, i ∉ N.𝓑 → wt (PB τ N.π b i).card = 0 := by
    intro i hi
    rw [PB_empty (eq_empty_of_forall_notMem fun t ht => hi (hb i t ht).1), card_empty]
    rfl
  have hin : Ineq τ N.π b := by
    have h1 : ∑ i, wt (PB τ N.π b i).card ≤ ∑ B ∈ N.𝓑, wt B.card := by
      rw [← sum_subset (subset_univ N.𝓑) fun i _ hi => h0 i hi]
      exact sum_le_sum fun i _ => wt_mono (card_le_card (hPB i))
    have h2 := N.count
    unfold Ineq; omega
  exact (count H b _ N.P N.π rfl N.surj hin).1

/-- If the ranks of the colours, each rounded down to an even number, add up to at most `|V| - 2`,
then the triples of one colour connect all vertices. -/
theorem colour_one {C : Type u} [Fintype C] (H : Sys3 τ w) (p : T → C)
    (h : ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V) :
    ∃ c, classes (joinS τ {t | p t = c}) = 1 := by
  let I := Σ c, Quotient (joinS τ {t | p t = c})
  let K : I → Finset V := fun i => comp τ p i.1 i.2
  have mK : ∀ c q x, x ∈ comp τ p c q ↔ Quotient.mk (joinS τ {t | p t = c}) x = q :=
    fun c q x => by simp [comp]
  have Kpos : ∀ i, 0 < (K i).card := fun ⟨c, q⟩ => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have Kc : ∀ c, ∑ q : Quotient (joinS τ {t | p t = c}), (comp τ p c q).card = Fintype.card V := fun c => by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Quotient.mk (joinS τ {t | p t = c})) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)]
    rfl
  have hw : ∑ i, wt (K i).card + 2 ≤ Fintype.card V := by
    refine le_trans (Nat.add_le_add_right ?_ 2) h
    rw [Fintype.sum_sigma]
    refine sum_le_sum fun c _ => ?_
    have e1 : ∑ q : Quotient (joinS τ {t | p t = c}), ((comp τ p c q).card - 1) + classes (joinS τ {t | p t = c}) =
        Fintype.card V := by
      rw [← Kc c, classes, Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by have := Kpos ⟨c, q⟩; change 0 < (comp τ p c q).card at this; omega
    have e2 : ∑ q : Quotient (joinS τ {t | p t = c}), wt (comp τ p c q).card =
        2 * ∑ q : Quotient (joinS τ {t | p t = c}), ((comp τ p c q).card - 1) / 2 := by rw [mul_sum]; rfl
    have e3 : ∑ q : Quotient (joinS τ {t | p t = c}), wt (comp τ p c q).card ≤
        ∑ q : Quotient (joinS τ {t | p t = c}), ((comp τ p c q).card - 1) :=
      sum_le_sum fun q _ => by unfold wt; omega
    change ∑ q : Quotient (joinS τ {t | p t = c}), wt (comp τ p c q).card ≤ _
    omega
  have hx : ∀ t, ∃ x, x ∈ τ t := fun t => card_pos.1 (by rw [H.card3 t]; decide)
  choose x₀ hx₀ using hx
  let b : T → I := fun t => ⟨p t, Quotient.mk _ (x₀ t)⟩
  have hPB : ∀ i, PB τ (id : V → V) b i ⊆ K i := by
    intro i y hy
    obtain ⟨t, ht, hyt⟩ := mem_PB.1 hy
    obtain ⟨-, rfl⟩ := mem_TB.1 ht
    rw [image_id] at hyt
    exact (mK _ _ y).2 (join_eq p hyt (hx₀ t))
  have hin : Ineq τ (id : V → V) b := by
    have h1 : ∑ i, wt (PB τ (id : V → V) b i).card ≤ ∑ i, wt (K i).card :=
      sum_le_sum fun i _ => wt_mono (card_le_card (hPB i))
    unfold Ineq; omega
  obtain ⟨-, ⟨c, q⟩, hi⟩ := count H b _ V id rfl Function.surjective_id hin
  refine ⟨c, ?_⟩
  rw [classes, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨q⟩⟩
  have key : ∀ a, a = q := fun a => by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    exact (mK c q x).1 (hPB ⟨c, q⟩ (by rw [hi]; exact mem_univ _))
  rw [key a, key b]

end

/-! ### Repeated triples -/

section
variable {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) {w : V → ℕ}

/-- The different triples. -/
def Tr : Type u := {S : Finset V // ∃ t, τ t = S}

noncomputable instance : Fintype (Tr τ) := inferInstanceAs (Fintype {S : Finset V // ∃ t, τ t = S})

/-- The vertices of one of them. -/
def trv (S : Tr τ) : Finset V := S.1

variable {τ}

/-- If every triple is there `k` times, then so are the triples with a property. -/
lemma card_tr' {k : ℕ} (hk : ∀ t, (univ.filter fun s => τ s = τ t).card = k) (P : Finset V → Prop) :
    (univ.filter fun t => P (τ t)).card = k * (univ.filter fun S : Tr τ => P (trv τ S)).card := by
  have h1 := card_eq_sum_card_fiberwise (s := univ.filter fun t => P (τ t))
    (f := fun t => (⟨τ t, t, rfl⟩ : Tr τ)) (t := univ.filter fun S : Tr τ => P (trv τ S)) fun t ht =>
      mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 ht)).2⟩)
  rw [h1, mul_comm]
  refine sum_const_nat fun S hS => ?_
  obtain ⟨S, t, rfl⟩ := S
  have hS' : P (τ t) := (mem_filter.1 hS).2
  rw [← hk t, filter_filter]
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩; exact congrArg Subtype.val h
  · intro h; exact ⟨h ▸ hS', Subtype.ext h⟩

/-- The same for all decision procedures. -/
lemma card_tr {k : ℕ} (hk : ∀ t, (univ.filter fun s => τ s = τ t).card = k) (P : Finset V → Prop)
    (i : DecidablePred fun t => P (τ t)) (j : DecidablePred fun S : Tr τ => P (trv τ S)) :
    (@filter _ _ i univ).card = k * (@filter _ _ j univ).card := by
  convert card_tr' hk P

theorem normal_rep (H : Sys3 (trv τ) w) (N : Normal τ 2) : Function.Injective N.π := by
  let _ := N.fin
  exact normal_inj H ⟨N.P, N.π, N.surj, N.𝓑, N.two_le, fun ⟨_, t, ht⟩ h => by
    subst ht; exact N.cover t h, N.inter, N.count⟩

theorem colour_rep {C : Type u} [Fintype C] (H : Sys3 (trv τ) w) (p : T → C)
    (h : ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V) :
    ∃ c, classes (joinS τ {t | p t = c}) = 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hσ : ∀ S : Tr τ, ∃ t, τ t = trv τ S := fun S => S.2
  choose σ hσ using hσ
  have hle : ∀ c, joinS (trv τ) {S | p (σ S) = c} ≤ joinS τ {t | p t = c} := by
    intro c
    refine Setoid.eqvGen_le ?_
    rintro x y ⟨S, hS, hx, hy⟩
    exact Relation.EqvGen.rel _ _ ⟨σ S, hS, by rw [hσ]; exact hx, by rw [hσ]; exact hy⟩
  have hcl : ∀ c, classes (joinS τ {t | p t = c}) ≤ classes (joinS (trv τ) {S | p (σ S) = c}) := by
    intro c
    exact Nat.card_le_card_of_surjective (Quotient.map' id (hle c))
      (fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨Quotient.mk _ x, rfl⟩)
  obtain ⟨c, hc⟩ := colour_one H (fun S => p (σ S)) (by
    refine le_trans (Nat.add_le_add_right (sum_le_sum fun c _ => ?_) 2) h
    have := hcl c
    omega)
  refine ⟨c, le_antisymm (hc ▸ hcl c) ?_⟩
  have : Nonempty (Quotient (joinS τ {t | p t = c})) := hne.map (Quotient.mk _)
  exact Nat.card_pos

/-- All triples together connect all vertices. -/
lemma conn_rep (H : Sys3 (trv τ) w) : classes (joinS τ Set.univ) = 1 := by
  by_contra h
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by have := H.big; omega)
  have h1 : 1 ≤ classes (joinS τ Set.univ) := by
    have : Nonempty (Quotient (joinS τ Set.univ)) := hne.map (Quotient.mk _)
    exact Nat.card_pos
  have h2 : classes (joinS τ Set.univ) ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective
  have h3 : ({t | (fun _ : T => PUnit.unit) t = PUnit.unit} : Set T) = Set.univ := by ext; simp
  obtain ⟨c, hc⟩ := colour_rep H (fun _ => (PUnit.unit : PUnit.{u+1})) (by
    rw [univ_unique, sum_singleton]
    change 2 * ((Fintype.card V - classes (joinS τ {t | (fun _ : T => PUnit.unit) t = PUnit.unit})) / 2) + 2 ≤ _
    rw [h3]; omega)
  exact h (by rw [← h3]; exact hc)

end

end StraightThree
