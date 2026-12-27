import Explode.CountEven

/-! A double cover of a system of triples: the vertices with two points are replaced by two vertices. -/

namespace Explode

universe u

open Finset HardCase
open Classical

/-- `V'` covers `V` by `π`, with two vertices `x, κ x` over each vertex with two points and one vertex
over the others. -/
structure Dbl {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] (σ : T → Finset V) (w : V → ℕ)
    (τ : T → Finset V') (π : V' → V) (κ : V' → V') (kT : T → T) : Prop where
  im : ∀ t, σ t = (τ t).image π
  le3 : ∀ t, (τ t).card ≤ 3
  surj : Function.Surjective π
  one : ∀ x y, w (π x) = 1 → π x = π y → y = x
  two : ∀ x y, w (π x) = 2 → π x = π y → κ x ≠ x ∧ (y = x ∨ y = κ x)
  pk : ∀ x, π (κ x) = π x
  inj : Function.Injective kT
  tk : ∀ t, τ (kT t) = (τ t).image κ

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

section
variable (E : Dbl σ w τ π κ kT) (h3 : ∀ t, (σ t).card = 3) (hw : ∀ x, w x = 1 ∨ w x = 2)
include E

lemma Dbl.fib (hw : ∀ x, w x = 1 ∨ w x = 2) (W : V) : (univ.filter fun x => π x = W).card = w W := by
  obtain ⟨x, rfl⟩ := E.surj W
  rcases hw (π x) with h | h
  · rw [h, card_eq_one]
    refine ⟨x, ?_⟩
    ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' => E.one x y h h'.symm, fun h' => by rw [h']⟩
  · rw [h, card_eq_two]
    refine ⟨x, κ x, (E.two x x h rfl).1.symm, ?_⟩
    ext y; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun h' => (E.two x y h h'.symm).2, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, E.pk x]

lemma Dbl.card (hw : ∀ x, w x = 1 ∨ w x = 2) : Fintype.card V' = ∑ x, w x := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  exact sum_congr rfl fun W _ => E.fib hw W

include h3

lemma Dbl.card3 (t : T) : (τ t).card = 3 := by
  have h1 := h3 t
  rw [E.im] at h1
  have := (card_image_le (s := τ t) (f := π))
  have := E.le3 t
  omega

lemma Dbl.injOn (t : T) {x y : V'} (hx : x ∈ τ t) (hy : y ∈ τ t) (h : π x = π y) : x = y := by
  have h1 : ((τ t).image π).card = (τ t).card := by rw [← E.im, h3, E.card3 h3]
  exact (card_image_iff.1 h1) hx hy h

omit h3 in
lemma Dbl.kk {x : V'} (h : w (π x) = 2) : κ (κ x) = x := by
  have h1 := E.two (κ x) x (by rwa [E.pk]) (E.pk x)
  rcases h1.2 with h2 | h2
  · exact absurd h2.symm (E.two x x h rfl).1
  · exact h2.symm

/-- The degree of a vertex. -/
lemma Dbl.deg (hw : ∀ x, w x = 1 ∨ w x = 2) (x : V') :
    w (π x) * (univ.filter fun t => x ∈ τ t).card = (univ.filter fun t => π x ∈ σ t).card := by
  have hm : ∀ t, π x ∈ σ t ↔ ∃ y ∈ τ t, π y = π x := fun t => by rw [E.im, mem_image]
  rcases hw (π x) with h | h
  · rw [h, one_mul]
    congr 1; ext t
    simp only [mem_filter, mem_univ, true_and, hm]
    exact ⟨fun h' => ⟨x, h', rfl⟩, fun ⟨y, hy, h'⟩ => by rwa [← E.one x y h h'.symm]⟩
  · have e1 : (univ.filter fun t => π x ∈ σ t) =
        (univ.filter fun t => x ∈ τ t) ∪ univ.filter fun t => κ x ∈ τ t := by
      ext t
      simp only [mem_filter, mem_univ, true_and, hm, mem_union]
      constructor
      · rintro ⟨y, hy, h'⟩
        rcases (E.two x y h h'.symm).2 with rfl | rfl
        exacts [Or.inl hy, Or.inr hy]
      · rintro (h' | h')
        exacts [⟨x, h', rfl⟩, ⟨κ x, h', E.pk x⟩]
    have hd : Disjoint (univ.filter fun t => x ∈ τ t) (univ.filter fun t => κ x ∈ τ t) := by
      refine disjoint_left.2 fun t h1 h2 => (E.two x x h rfl).1 ?_
      exact (E.injOn h3 t (mem_filter.1 h1).2 (mem_filter.1 h2).2 (E.pk x).symm).symm
    have le : ∀ y, (univ.filter fun t => y ∈ τ t).card ≤ (univ.filter fun t => κ y ∈ τ t).card := fun y =>
      card_le_card_of_injOn kT (fun t ht => by
        have := (mem_filter.1 ht).2
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, E.tk]
        exact mem_image_of_mem _ this) E.inj.injOn
    have h4 := le x
    have h5 := le (κ x)
    rw [E.kk h] at h5
    rw [e1, card_union_of_disjoint hd, h]
    omega

omit h3 in
/-- Cut triples. -/
lemma Dbl.cut (hw : ∀ x, w x = 1 ∨ w x = 2) (A : Finset V') :
    A.card ≤ ∑ W ∈ A.image π, w W ∧
    (univ.filter fun t => (∃ x ∈ σ t, x ∈ A.image π) ∧ ∃ x ∈ σ t, x ∉ A.image π).card ≤
      2 * (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card := by
  constructor
  · rw [card_eq_sum_card_image π A]
    refine sum_le_sum fun W _ => ?_
    rw [← E.fib hw W]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  · set X := univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A
    have h1 : (univ.filter fun t => (∃ x ∈ σ t, x ∈ A.image π) ∧ ∃ x ∈ σ t, x ∉ A.image π) ⊆
        X ∪ univ.filter fun t => kT t ∈ X := by
      intro t ht
      obtain ⟨-, ⟨W, hW, hWA⟩, W', hW', hWA'⟩ := mem_filter.1 ht
      rw [E.im, mem_image] at hW hW'
      obtain ⟨x, hx, rfl⟩ := hW
      obtain ⟨y, hy, rfl⟩ := hW'
      have hy1 : ∀ z, π z = π y → z ∉ A := fun z hz h => hWA' (mem_image.2 ⟨z, h, hz⟩)
      obtain ⟨z, hz, hzx⟩ := mem_image.1 hWA
      have hzx' : z = x ∨ z = κ x := by
        rcases hw (π x) with h | h
        · exact Or.inl (E.one x z h hzx.symm)
        · exact (E.two x z h hzx.symm).2
      rcases hzx' with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨_, hx, hz⟩, _, hy, hy1 _ rfl⟩)
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)
        rw [E.tk]
        exact ⟨⟨_, mem_image_of_mem _ hx, hz⟩, _, mem_image_of_mem _ hy, hy1 _ (E.pk y)⟩
    have h2 : (univ.filter fun t => kT t ∈ X).card ≤ X.card :=
      card_le_card_of_injOn kT (fun t ht => (mem_filter.1 ht).2) E.inj.injOn
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    omega

omit h3 in
/-- The conditions of the abstract count for the double cover. -/
lemma Dbl.toSysY (S : SysX σ w n u) (htot : 202 * n ≤ 100 * ∑ x, w x)
    (hcut : ∀ A : Finset V, n ≤ 100 * ∑ x ∈ A, w x → n ≤ 100 * ∑ x ∈ Aᶜ, w x →
      u * (200 * n) ≤ (univ.filter fun t => (∃ x ∈ σ t, x ∈ A) ∧ ∃ x ∈ σ t, x ∉ A).card) :
    SysY τ n u := by
  have hw := S.w12
  refine ⟨E.card3 S.card3, S.upos, S.hn, fun x => ?_, fun x y hxy => ?_, ?_, fun A h1 h2 => ?_⟩
  · have h1 := E.deg S.card3 hw x
    have h2 := S.deg (π x)
    have h3 : 1 * u ≤ n * u := Nat.mul_le_mul_right _ (by have := S.hn; omega)
    have h4 : u * n = n * u := mul_comm _ _
    rcases hw (π x) with h | h
    · rw [h] at h1 h2
      simp only [Nat.sub_self, mul_zero, mul_one, one_mul, add_zero] at h1 h2
      omega
    · rw [h] at h1 h2
      have h5 : u * (n * 2) = 2 * (n * u) := by ring
      omega
  · by_cases h : π x = π y
    · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun t _ ⟨h1, h2⟩ => hxy (E.injOn S.card3 t h1 h2 h)
    · refine le_trans (card_le_card fun t ht => ?_) ((S.cod _ _ h).trans
        (Nat.mul_le_mul_left u (?_ : w (π x) * w (π y) ≤ 4)))
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
        rw [mem_filter, E.im]
        exact ⟨mem_univ _, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
      · rcases hw (π x) with h | h <;> rcases hw (π y) with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [E.card hw]; omega
  · have fin : ∀ A : Finset V', n ≤ 100 * A.card → n ≤ 100 * ∑ W ∈ (A.image π)ᶜ, w W →
        u * (100 * n) ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card := by
      intro A h1 h2
      obtain ⟨h3, h4⟩ := E.cut hw A
      have h5 := hcut (A.image π) (by omega) h2
      have h6 : u * (200 * n) = 2 * (u * (100 * n)) := by ring
      omega
    by_cases h3 : n ≤ 100 * ∑ W ∈ (A.image π)ᶜ, w W
    · exact fin A h1 h3
    by_cases h4 : n ≤ 100 * ∑ W ∈ (Aᶜ.image π)ᶜ, w W
    · refine (fin Aᶜ h2 h4).trans (le_of_eq ?_)
      congr 1; ext t
      simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
      exact and_comm
    -- a vertex with one point is over `A` or over the complement, not both
    exfalso
    have h5 : univ.filter (fun W => w W = 1) ⊆ (A.image π)ᶜ ∪ (Aᶜ.image π)ᶜ := by
      intro W hW
      have hW := (mem_filter.1 hW).2
      rw [mem_union, mem_compl, mem_compl, ← not_and_or]
      rintro ⟨h6, h7⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h6
      obtain ⟨y, hy, hxy⟩ := mem_image.1 h7
      rw [E.one x y hW hxy.symm] at hy
      exact mem_compl.1 hy hx
    have h6 : ∑ W ∈ univ.filter (fun W => w W = 1), w W ≤
        ∑ W ∈ (A.image π)ᶜ, w W + ∑ W ∈ (Aᶜ.image π)ᶜ, w W := by
      rw [← sum_union_inter]
      exact (sum_le_sum_of_subset h5).trans (Nat.le_add_right _ _)
    have h7 : ∑ x, w x = ∑ W ∈ univ.filter (fun W => w W = 1), w W +
        ∑ W ∈ univ.filter (fun W => w W = 2), w W := by
      rw [← sum_filter_add_sum_filter_not univ (fun W => w W = 1)]
      congr 1
      refine sum_congr (filter_congr fun W _ => ?_) fun _ _ => rfl
      rcases hw W with h | h <;> omega
    have h8 : ∑ W ∈ univ.filter (fun W => w W = 2), w W ≤ 2 * n := by
      rw [sum_congr rfl fun A hA => (mem_filter.1 hA).2, sum_const, smul_eq_mul]
      have := S.two
      omega
    omega

end

end Explode
