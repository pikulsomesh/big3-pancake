import ExplodeSharp.Count
import EvenAll.Sheet

/-! The double cover of a system of triples: degrees, common triples and cuts, for degree `2n ≥ 44`. -/

namespace EvenRot

universe u

open Finset HardCase Explode EvenAll
open Classical

set_option linter.unusedSectionVars false

/-- A system of triples whose vertices stand for one or two points of a system of degree `2n`. -/
structure SysB {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop where
  card3 : ∀ t, (σ t).card = 3
  upos : 0 < u
  hn : 22 ≤ n
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg : ∀ x, (univ.filter fun t => x ∈ σ t).card + 2 * u * (w x - 1) = u * (n * w x)
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card ≤ u * (w x * w y)
  two : (univ.filter fun x => w x = 2).card = n
  one : 3 ≤ (univ.filter fun x => w x = 1).card
  cut : ∀ A : Finset V, 2 * n ≤ 3 * ∑ x ∈ A, w x → 2 * n ≤ 3 * ∑ x ∈ Aᶜ, w x →
    u * (4 * n * n) ≤ 9 * (univ.filter fun t => (∃ x ∈ σ t, x ∈ A) ∧ ∃ x ∈ σ t, x ∉ A).card +
      9 * (u * n)

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

lemma cutc_compl {X : Type u} [Fintype X] (ρ : T → Finset X) (A : Finset X) :
    cutc ρ Aᶜ = cutc ρ A := by
  unfold cutc
  congr 1; ext t
  simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
  exact and_comm

/-- Cuts by counting pairs. -/
lemma SysB.cut_pairs (S : SysB σ w n u) (X : Finset V) :
    u * (2 * n * ∑ x ∈ X, w x) ≤ 2 * cutc σ X + u * ((∑ x ∈ X, w x) * ∑ x ∈ X, w x) := by
  -- the triples, by the number of their vertices in `X`
  have h1 : 2 * ∑ x ∈ X, (univ.filter fun t => x ∈ σ t).card ≤
      2 * cutc σ X + ∑ x ∈ X, ∑ y ∈ X.erase x, (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card := by
    have e1 : ∑ x ∈ X, (univ.filter fun t => x ∈ σ t).card = ∑ t, (σ t ∩ X).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← card_filter]; congr 1; ext x; simp [and_comm]
    have e2 : ∑ x ∈ X, ∑ y ∈ X.erase x, (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card =
        ∑ t, (σ t ∩ X).card * ((σ t ∩ X).card - 1) := by
      simp only [card_filter]
      have : ∀ x ∈ X, ∑ y ∈ X.erase x, ∑ t, (if x ∈ σ t ∧ y ∈ σ t then 1 else 0) =
          ∑ t, ∑ y ∈ X.erase x, (if x ∈ σ t ∧ y ∈ σ t then 1 else 0) := fun x _ => sum_comm
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter_add_sum_filter_not X (fun x => x ∈ σ t)]
      have z : ∑ x ∈ X.filter (fun x => ¬ x ∈ σ t),
          ∑ y ∈ X.erase x, (if x ∈ σ t ∧ y ∈ σ t then 1 else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y _ =>
          ite_eq_right fun h => (mem_filter.1 hx).2 h.1
      rw [z, add_zero, ← smul_eq_mul]
      have e : X.filter (fun x => x ∈ σ t) = σ t ∩ X := by ext x; simp [and_comm]
      rw [e, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      rw [← card_erase_of_mem hx, ← card_filter]
      congr 1; ext y
      simp only [mem_filter, mem_erase, mem_inter]
      have := (mem_inter.1 hx).1
      tauto
    rw [e1, e2, cutc, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have h3 : (σ t ∩ X).card ≤ 3 := S.card3 t ▸ card_le_card inter_subset_left
    by_cases hc : (∃ x ∈ σ t, x ∈ X) ∧ ∃ x ∈ σ t, x ∉ X
    · rw [ite_eq_left hc]
      have : (σ t ∩ X).card < 3 := by
        rw [← S.card3 t]
        obtain ⟨-, x, hx, hxX⟩ := hc
        exact card_lt_card ⟨inter_subset_left, fun h => hxX (mem_inter.1 (h hx)).2⟩
      generalize (σ t ∩ X).card = i at *
      interval_cases i <;> omega
    · rw [ite_eq_right hc]
      have : (σ t ∩ X).card = 0 ∨ (σ t ∩ X).card = 3 := by
        by_cases h : ∃ x ∈ σ t, x ∈ X
        · right
          have h' : ∀ x ∈ σ t, x ∈ X := fun x hx => by
            by_contra hxX; exact hc ⟨h, x, hx, hxX⟩
          rw [inter_eq_left.2 h', S.card3]
        · left
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          exact fun x hx => h ⟨x, mem_inter.1 hx⟩
      rcases this with h | h <;> simp [h]
  have h2 : ∀ x ∈ X, u * (2 * n * w x) + ∑ y ∈ X.erase x, (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card ≤
      2 * (univ.filter fun t => x ∈ σ t).card + u * (w x * ∑ y ∈ X, w y) := by
    intro x hx
    have k1 : ∑ y ∈ X.erase x, (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card ≤
        u * (w x * ∑ y ∈ X.erase x, w y) := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun y hy => S.cod x y (ne_of_mem_erase hy).symm
    rw [← add_sum_erase X w hx]
    have k2 := S.deg x
    have k3 : u * (2 * n * w x) = 2 * (u * (n * w x)) := by ring
    have k4 : u * (w x * (w x + ∑ y ∈ X.erase x, w y)) =
        u * (w x * w x) + u * (w x * ∑ y ∈ X.erase x, w y) := by ring
    rw [k3, k4]
    rcases S.w12 x with h | h <;> rw [h] at k1 k2 ⊢ <;> omega
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul] at h3
  omega

section
variable (E : Dbl σ w τ π κ kT) (S : SysB σ w n u)
include E S

/-- The degree of a vertex of the cover. -/
lemma deg_eq (x : V') : (univ.filter fun t => x ∈ τ t).card + u * (w (π x) - 1) = u * n := by
  have h1 := E.deg S.card3 S.w12 x
  have h2 := S.deg (π x)
  rcases S.w12 (π x) with h | h
  · rw [h] at h1 h2 ⊢; simp only [Nat.sub_self, mul_zero, mul_one, one_mul, add_zero] at h1 h2 ⊢; omega
  · rw [h] at h1 h2 ⊢
    have : u * (n * 2) = 2 * (u * n) := by ring
    simp only [Nat.reduceSub, mul_one] at h1 h2 ⊢; omega

lemma im_kT (t : T) : σ (kT t) = σ t := by
  rw [E.im, E.tk, E.im, image_image]
  exact image_congr fun x _ => E.pk x

/-- The triples at `y` that have a vertex over `W`. -/
lemma cod_fib (y : V') {W : V} (hW : π y ≠ W) :
    (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t).card ≤ u * w W := by
  have h0 := S.cod _ _ hW
  have hm : ∀ {z t}, z ∈ τ t → π z ∈ σ t := fun {z t} h => by rw [E.im]; exact mem_image_of_mem _ h
  rcases S.w12 (π y) with h | h
  · rw [h, one_mul] at h0
    refine (card_le_card fun t ht => ?_).trans h0
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, hm h1, h2⟩
  · rw [h] at h0
    have h1 : (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t).card ≤
        (univ.filter fun t => κ y ∈ τ t ∧ W ∈ σ t).card := by
      refine card_le_card_of_injOn kT (fun t ht => ?_) E.inj.injOn
      obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
      · rw [E.tk]; exact mem_image_of_mem _ h1
      · rwa [im_kT E S]
    have h2 : Disjoint (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t)
        (univ.filter fun t => κ y ∈ τ t ∧ W ∈ σ t) := by
      refine disjoint_left.2 fun t h1 h2 => (E.two y y h rfl).1 ?_
      exact (E.injOn S.card3 t (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.1 (E.pk y).symm).symm
    have h3 : (univ.filter fun t => y ∈ τ t ∧ W ∈ σ t) ∪ (univ.filter fun t => κ y ∈ τ t ∧ W ∈ σ t) ⊆
        univ.filter fun t => π y ∈ σ t ∧ W ∈ σ t := by
      intro t ht
      rcases mem_union.1 ht with ht | ht <;> obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      · exact mem_filter.2 ⟨mem_univ _, hm h1, h2⟩
      · exact mem_filter.2 ⟨mem_univ _, E.pk y ▸ hm h1, h2⟩
    have h4 := (card_le_card h3).trans h0
    rw [card_union_of_disjoint h2] at h4
    have : u * (2 * w W) = 2 * (u * w W) := by ring
    omega

/-- Two vertices of the cover have at most `2u` common triples. -/
lemma cod_two {x y : V'} (h : x ≠ y) : (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ u * 2 := by
  by_cases hxy : π x = π y
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun t _ ⟨h1, h2⟩ => h (E.injOn S.card3 t h1 h2 hxy)
  · refine ((card_le_card fun t ht => ?_).trans (cod_fib E S x hxy)).trans
      (Nat.mul_le_mul_left _ (by rcases S.w12 (π y) with h | h <;> omega))
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨mem_univ _, h1, ?_⟩
    rw [E.im]; exact mem_image_of_mem _ h2

/-- the weight of the points met by `A` -/
lemma met_add_missed (A : Finset V') :
    ∑ W ∈ A.image π, w W + ∑ W ∈ (A.image π)ᶜ, w W = ∑ W, w W := sum_add_sum_compl _ _

lemma cut_met (A : Finset V') : u * (2 * n * ∑ W ∈ A.image π, w W) ≤
    4 * cutc τ A + u * ((∑ W ∈ A.image π, w W) * ∑ W ∈ A.image π, w W) := by
  have h1 := S.cut_pairs (A.image π)
  have h2 : cutc σ (A.image π) ≤ 2 * cutc τ A := (E.cut S.w12 A).2
  omega

lemma cut_missed (A : Finset V') : u * (2 * n * ∑ W ∈ (A.image π)ᶜ, w W) ≤
    4 * cutc τ A + u * ((∑ W ∈ (A.image π)ᶜ, w W) * ∑ W ∈ (A.image π)ᶜ, w W) := by
  have h1 := S.cut_pairs (A.image π)ᶜ
  have h2 : cutc σ (A.image π) ≤ 2 * cutc τ A := (E.cut S.w12 A).2
  rw [cutc_compl] at h1
  omega

omit E S in
/-- From the bound by pairs, for a weight between `12` and `2n - 12`. -/
lemma cut_mid {k c : ℕ} (hn : 22 ≤ n) (h : u * (2 * n * k) ≤ 4 * c + u * (k * k)) (h1 : 12 ≤ k)
    (h2 : k + 12 ≤ 2 * n) : u * (4 * n + 5) ≤ c := by
  have h3 : 4 * (4 * n + 5) + k * k ≤ 2 * n * k := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h2
    have : 2 * n * (12 + i) = (12 + i) * (12 + i) + 12 * (12 + i) + j * (12 + i) := by rw [hj]; ring
    nlinarith [Nat.zero_le (i * j)]
  have h4 := Nat.mul_le_mul_left u h3
  have h5 : u * (4 * (4 * n + 5) + k * k) = 4 * (u * (4 * n + 5)) + u * (k * k) := by ring
  omega

/-- A set of vertices that misses points of weight at least `12` and meets points of weight at least
`n - 6` is cut by many triples. -/
lemma cut_big (A : Finset V') (h1 : 12 ≤ ∑ W ∈ (A.image π)ᶜ, w W) (h2 : n ≤ ∑ W ∈ A.image π, w W + 6) :
    u * (4 * n + 5) ≤ cutc τ A := by
  have hn := S.hn
  by_cases h3 : ∑ W ∈ (A.image π)ᶜ, w W + 12 ≤ 2 * n
  · exact cut_mid hn (cut_missed E S A) h1 h3
  by_cases h4 : ∑ W ∈ A.image π, w W + 12 ≤ 2 * n
  · exact cut_mid hn (cut_met E S A) (by omega) h4
  have h5 := S.cut (A.image π) (by omega) (by omega)
  have h6 : cutc σ (A.image π) ≤ 2 * cutc τ A := (E.cut S.w12 A).2
  change _ ≤ 9 * cutc σ (A.image π) + _ at h5
  have h7 : u * (18 * (4 * n + 5) + 9 * n) ≤ u * (4 * n * n) := Nat.mul_le_mul_left _ (by nlinarith)
  have h8 : u * (18 * (4 * n + 5) + 9 * n) = 18 * (u * (4 * n + 5)) + 9 * (u * n) := by ring
  omega

/-- A set that takes one vertex over almost every point is still cut, by the points with one vertex. -/
lemma cut_sheet (A : Finset V') (h1 : ∑ W ∈ (A.image π)ᶜ, w W ≤ 11)
    (h2 : ∑ W ∈ (Aᶜ.image π)ᶜ, w W ≤ 11) : u * n ≤ cutc τ A + u := by
  have hn := S.hn
  have key : ∀ k c : ℕ, u * (2 * n * k) ≤ 4 * c + u * (k * k) → 2 ≤ k → k ≤ 11 → u * n ≤ c + u := by
    intro k c h h3 h4
    have h5 : 4 * n + k * k ≤ 2 * n * k + 4 := by
      interval_cases k <;> omega
    have h6 := Nat.mul_le_mul_left u h5
    have h7 : u * (4 * n + k * k) = 4 * (u * n) + u * (k * k) := by ring
    have h8 : u * (2 * n * k + 4) = u * (2 * n * k) + 4 * u := by ring
    omega
  have h3 : univ.filter (fun W => w W = 1) ⊆ (A.image π)ᶜ ∪ (Aᶜ.image π)ᶜ := by
    intro W hW
    have hW := (mem_filter.1 hW).2
    rw [mem_union, mem_compl, mem_compl, ← not_and_or]
    rintro ⟨h6, h7⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h6
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h7
    rw [E.one x y hW hxy.symm] at hy
    exact mem_compl.1 hy hx
  have h4 : ∀ X : Finset V, X.card ≤ ∑ W ∈ X, w W := fun X => by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun W _ => by rcases S.w12 W with h | h <;> omega
  have h5 := (S.one.trans (card_le_card h3)).trans (card_union_le _ _)
  have h6 := h4 (A.image π)ᶜ
  have h7 := h4 (Aᶜ.image π)ᶜ
  rcases (by omega : 2 ≤ ∑ W ∈ (A.image π)ᶜ, w W ∨ 2 ≤ ∑ W ∈ (Aᶜ.image π)ᶜ, w W) with h | h
  · exact key _ _ (cut_missed E S A) h h1
  · have := cut_missed E S Aᶜ
    rw [cutc_compl] at this
    exact key _ _ this h h2

/-- The number of vertices of the cover. -/
lemma card_ge : 2 * n + 3 ≤ Fintype.card V' := by
  rw [E.card S.w12, ← sum_filter_add_sum_filter_not univ (fun W => w W = 1)]
  have h1 : ∑ W ∈ univ.filter (fun W => w W = 1), w W = (univ.filter fun W => w W = 1).card := by
    rw [card_eq_sum_ones]; exact sum_congr rfl fun W hW => (mem_filter.1 hW).2
  have h2 : ∑ W ∈ univ.filter (fun W => ¬ w W = 1), w W = 2 * (univ.filter fun W => w W = 2).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr (filter_congr fun W _ => ?_) fun W hW => ?_
    · rcases S.w12 W with h | h <;> omega
    · exact (mem_filter.1 hW).2
  have := S.one
  rw [h1, h2, S.two]; omega

/-- A set that misses points of weight at most `11` has a vertex over all but `5` of the points with
two vertices. -/
lemma pairs_ge (A : Finset V') (h : ∑ W ∈ (A.image π)ᶜ, w W ≤ 11) :
    n ≤ (A.filter fun x => w (π x) = 2).card + 5 := by
  have h1 : (univ.filter fun W => w W = 2) ⊆
      ((A.filter fun x => w (π x) = 2).image π) ∪ (A.image π)ᶜ.filter fun W => w W = 2 := by
    intro W hW
    have hW := (mem_filter.1 hW).2
    by_cases h : W ∈ A.image π
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hx, hW⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨mem_compl.2 h, hW⟩)
  have h2 : 2 * ((A.image π)ᶜ.filter fun W => w W = 2).card ≤ ∑ W ∈ (A.image π)ᶜ, w W := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset (filter_subset (fun W => w W = 2) _))
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun W hW => (mem_filter.1 hW).2.symm
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 : ((A.filter fun x => w (π x) = 2).image π).card ≤ _ := card_image_le
  rw [S.two] at h3
  omega

/-- There are `2n` vertices over the points with two vertices. -/
lemma card_pairs : (univ.filter fun x : V' => w (π x) = 2).card = 2 * n := by
  rw [card_filter_fib E S.w12 (fun W => w W = 2), sum_congr rfl fun W hW => (mem_filter.1 hW).2,
    sum_const, S.two, smul_eq_mul, mul_comm]

end

end EvenRot
