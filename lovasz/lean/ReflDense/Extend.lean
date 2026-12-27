import ReflDense.Pick
import ReflDense.Third
import ReflDense.Contra

/-! More chosen hexagons: each point of a given small set is on a cycle that is removed. The points
that are over many bands are few. -/

namespace ReflDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

variable [Finite G]

/-- One more hexagon. -/
lemma extend_one {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)} (K : Red a b c D g i neg E₀ Rm)
    (hin : ∀ e ∈ E₀, cyl a b c g i neg e ∈ Rm) (p : G ⧸ D)
    (hm : 4 * ({q | Av a b c D g i neg Rm q}.ncard + 2) < orderOf (c * b)) :
    ∃ (E₁ : Finset G) (R₁ : Set (Cyl a b c g i neg)), E₀ ⊆ E₁ ∧ Red a b c D g i neg E₁ R₁ ∧
      (∀ e ∈ E₁, cyl a b c g i neg e ∈ R₁) ∧
      {q | Av a b c D g i neg Rm q} ⊆ {q | Av a b c D g i neg R₁ q} ∧ Av a b c D g i neg R₁ p ∧
      {q | Av a b c D g i neg R₁ q}.ncard ≤ {q | Av a b c D g i neg Rm q}.ncard + 4 := by
  by_cases hp : Av a b c D g i neg Rm p
  · exact ⟨E₀, Rm, subset_rfl, K, hin, subset_rfl, hp, Nat.le_add_right _ _⟩
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨cp, zp⟩ := not_or.1 hp
  have nP : ∀ k, (g k : G ⧸ D) ≠ v := fun k h => cp (by rw [← h]; exact dirtyP k)
  let X : Set (G ⧸ D) := {q | Av a b c D g i neg Rm q} ∪ {q | Sm a b c D g i (v : G ⧸ D) q}
  have hX : X.ncard ≤ {q | Av a b c D g i neg Rm q}.ncard + 2 :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (card_sm H xb xc E R cp) _)
  have hhalf := half H xa xb xc E R nP
  obtain ⟨j, hj, f⟩ := pick2 (a := a) (D := D) H xb xc E (u := v)
    (N := Finset.range (orderOf (c * b)) \ Nn a b c D g i v)
    (fun j hj => Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1) X (by
      have h1 := Finset.le_card_sdiff (Nn a b c D g i v) (Finset.range (orderOf (c * b)))
      rw [Finset.card_range] at h1
      omega)
  obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.1 hj
  set e := v * (c * b) ^ j with he
  have ev : (e : G ⧸ D) = v := p_pow H _ _
  have cn : ∀ s, ¬ Dirty a b c D g i neg (nb a b e s : G) := fun s h => f s (Or.inl (Or.inl h))
  have ce : ¬ Dirty a b c D g i neg (e : G ⧸ D) := by rw [ev]; exact cp
  have re : ∀ {x y : G}, ¬ Dirty a b c D g i neg (x : G ⧸ D) → ¬ Dirty a b c D g i neg (y : G ⧸ D) →
      cyl a b c g i neg x = cyl a b c g i neg y → Sm a b c D g i (x : G ⧸ D) (y : G ⧸ D) :=
    fun hx' hy h => (reach_iff H I xa xb xc E R hx' hy).1 (cyl_eq.1 h)
  have ne0 : ∀ s, cyl a b c g i neg e ≠ cyl a b c g i neg (nb a b e s) := fun s h => by
    have := re ce (cn s) h
    rw [ev] at this
    exact f s (Or.inr this)
  have ne1 : cyl a b c g i neg (nb a b e false) ≠ cyl a b c g i neg (nb a b e true) := fun h => by
    rcases re (cn _) (cn _) h with h | h
    · exact nb_ne' H e true h
    · exact hj2 (Finset.mem_filter.2 ⟨hj1, h⟩)
  have nr : ∀ s, cyl a b c g i neg (nb a b e s) ∉ Rm := fun s h => f s (Or.inl (Or.inr (by
    rw [cy_eq H I xa xb xc E R (cn s)]; exact h)))
  have nr0 : cyl a b c g i neg e ∉ Rm := fun h => zp (by
    rw [← ev, cy_eq H I xa xb xc E R ce]; exact h)
  have eE : e ∉ E₀ := fun h => nr0 (hin e h)
  refine ⟨insert e E₀, insert (cyl a b c g i neg e) (insert (cyl a b c g i neg (nb a b e false)) Rm),
    Finset.subset_insert _ _, ⟨?_, fun z hz => Or.inr (Or.inr (K.spc z hz)), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem eE, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem (nr _),
      K.card]
    · ring
    · rintro (h | h)
      exacts [ne0 _ h, nr0 h]
  · intro x hx'
    rcases Finset.mem_insert.1 hx' with rfl | hx'
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨s, hs⟩ := on_nb H hk (by rw [ev]; exact nP k)
      exact cn s (by rw [← hs]; exact dirtyP k)
    · exact K.free x hx'
  · intro Q hQ
    have q := hQ e (Finset.mem_insert_self _ _)
    have hw : cyl a b c g i neg (nb a b e true) ∉ insert (cyl a b c g i neg e)
        (insert (cyl a b c g i neg (nb a b e false)) Rm) := by
      rintro (h | h | h)
      exacts [ne0 _ h.symm, ne1 h.symm, nr _ h]
    have k0 : Q (cyl a b c g i neg e) (cyl a b c g i neg (nb a b e true)) := q.2
    have k1 : Q (cyl a b c g i neg (nb a b e false)) (cyl a b c g i neg (nb a b e true)) :=
      Q.trans (Q.symm q.1) q.2
    rintro z (rfl | rfl | hz)
    · exact ⟨_, hw, k0⟩
    · exact ⟨_, hw, k1⟩
    · obtain ⟨w, h1, h2⟩ := K.join Q (fun e he => hQ e (Finset.mem_insert_of_mem he)) z hz
      by_cases h3 : w = cyl a b c g i neg e
      · subst h3; exact ⟨_, hw, Q.trans h2 k0⟩
      by_cases h4 : w = cyl a b c g i neg (nb a b e false)
      · subst h4; exact ⟨_, hw, Q.trans h2 k1⟩
      refine ⟨w, ?_, h2⟩
      rintro (h | h | h)
      exacts [h3 h, h4 h, h1 h]
  · intro x hx'
    rcases Finset.mem_insert.1 hx' with rfl | hx'
    exacts [Or.inl rfl, Or.inr (Or.inr (hin x hx'))]
  · exact fun q hq => hq.imp id fun h => Or.inr (Or.inr h)
  · refine Or.inr (Or.inl ?_)
    rw [← ev, cy_eq H I xa xb xc E R ce]
  · have h : {q | Av a b c D g i neg (insert (cyl a b c g i neg e)
        (insert (cyl a b c g i neg (nb a b e false)) Rm)) q} ⊆ {q | Av a b c D g i neg Rm q} ∪
          ({q | Sm a b c D g i (e : G ⧸ D) q} ∪ {q | Sm a b c D g i (nb a b e false : G) q}) := by
      rintro q hq
      by_cases hd : Dirty a b c D g i neg q
      · exact Or.inl (Or.inl hd)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rcases hq.resolve_left hd with h | h | h
      · rw [cy_eq H I xa xb xc E R hd] at h
        exact Or.inr (Or.inl (re ce hd h.symm))
      · rw [cy_eq H I xa xb xc E R hd] at h
        exact Or.inr (Or.inr (re (cn _) hd h.symm))
      · exact Or.inl (Or.inr h)
    have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h2 := Set.ncard_union_le {q | Sm a b c D g i (e : G ⧸ D) q}
      {q | Sm a b c D g i (nb a b e false : G) q}
    have h3 := card_sm H xb xc E R ce
    have h4 := card_sm H xb xc E R (cn false)
    omega

/-- **Hexagons for the points of a small set.** -/
theorem extend {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)} (K : Red a b c D g i neg E₀ Rm)
    (hin : ∀ e ∈ E₀, cyl a b c g i neg e ∈ Rm) (X : Finset (G ⧸ D))
    (hm : 4 * ({q | Av a b c D g i neg Rm q}.ncard + 4 * X.card + 2) < orderOf (c * b)) :
    ∃ (E₁ : Finset G) (R₁ : Set (Cyl a b c g i neg)), E₀ ⊆ E₁ ∧ Red a b c D g i neg E₁ R₁ ∧
      (∀ e ∈ E₁, cyl a b c g i neg e ∈ R₁) ∧ (∀ p ∈ X, Av a b c D g i neg R₁ p) ∧
      {q | Av a b c D g i neg R₁ q}.ncard ≤ {q | Av a b c D g i neg Rm q}.ncard + 4 * X.card := by
  induction X using Finset.induction_on with
  | empty => exact ⟨E₀, Rm, subset_rfl, K, hin, by simp, by simp⟩
  | insert p X hp ih =>
    rw [Finset.card_insert_of_notMem hp] at hm ⊢
    obtain ⟨E₁, R₁, h1, h2, h3, h4, h5⟩ := ih (by omega)
    obtain ⟨E₂, R₂, k1, k2, k3, k4, k5, k6⟩ := extend_one H I xa xb xc E R h2 h3 p (by omega)
    refine ⟨E₂, R₂, h1.trans k1, k2, k3, fun q hq => ?_, by omega⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    exacts [k5, k4 (h4 q hq)]

omit I xa xb xc E in
/-- **Few points are over many bands.** -/
lemma few_over [Fintype G] (T : ℕ) : (Finset.univ.filter fun p : G ⧸ D =>
    T ≤ (Lk a b c r D g i 0 p).card + (Lk a b c r D g i 1 p).card).card * T ≤ orderOf (c * b) := by
  refine few_large _ _ ?_
  rw [Finset.sum_add_distrib]
  have h : ∀ k, ∑ p : G ⧸ D, (Lk a b c r D g i k p).card = i k := fun k => by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 (i k))
      (t := (Finset.univ : Finset (G ⧸ D)))
      (f := fun l => ((g k * (c * b) ^ l * (a * b * r * b * a) : G) : G ⧸ D))
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this.symm
  rw [h, h]
  have := R.wide 0
  have := R.wide 1
  omega

end

end ReflDense
