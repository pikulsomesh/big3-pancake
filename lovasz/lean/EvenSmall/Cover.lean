import ExplodeSharp.Eight
import EvenAll.Sheet
import EvenSmall.Facts

/-! Cuts on the double cover of a system of triples, for degree `2n ≥ 10`. -/

namespace EvenSmall

universe u

open Finset HardCase Explode EvenAll ExplodeSharp
open Classical

set_option linter.unusedSectionVars false

/-- number of vertices of weight one -/
noncomputable def ow {V : Type u} (w : V → ℕ) (A : Finset V) : ℕ := (A.filter fun x => w x = 1).card

/-- A system of triples whose vertices stand for one or two points of a system of degree `2n`, in
which two points have at most `u` common triples. -/
structure SysC {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop where
  card3 : ∀ t, (σ t).card = 3
  upos : 0 < u
  hn4 : 4 ≤ n
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg : ∀ x, (univ.filter fun t => x ∈ σ t).card + 2 * u * (w x - 1) = u * (n * w x)
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card ≤ u * (w x * w y)
  two : (univ.filter fun x => w x = 2).card ≤ n

/-- There are `n` vertices of weight two and three others. -/
structure SysB {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop extends SysC σ w n u where
  two' : n ≤ pw w univ
  one : 3 ≤ ow w univ

/-- Large cuts are bounded, with only those triples at the exploded point taken off that cross. -/
structure SysD {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (w : V → ℕ) (n u : ℕ) :
    Prop extends SysB σ w n u where
  hn : 5 ≤ n
  cut' : ∀ A : Finset V, 2 * n + 1 ≤ 3 * ∑ x ∈ A, w x → 2 * n + 1 ≤ 3 * (∑ x ∈ Aᶜ, w x + 1) →
    u * (5 * n - 13 + n / 2) ≤
      (univ.filter fun t => (∃ x ∈ σ t, x ∈ A) ∧ ∃ x ∈ σ t, x ∉ A).card + u * pw w A

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

lemma cutc_compl {X : Type u} [Fintype X] (ρ : T → Finset X) (A : Finset X) :
    cutc ρ Aᶜ = cutc ρ A := by
  unfold cutc
  congr 1; ext t
  simp only [mem_filter, mem_univ, true_and, mem_compl, not_not]
  exact and_comm

lemma wt_eq (S : SysC σ w n u) (X : Finset V) : ∑ x ∈ X, w x = 2 * pw w X + ow w X := by
  rw [pw, ow, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases S.w12 x with h | h <;> simp [h]

/-- Cuts by counting pairs. -/
lemma cut_pairs (S : SysC σ w n u) (X : Finset V) :
    u * (2 * n * ∑ x ∈ X, w x + ow w X) ≤ 2 * cutc σ X + u * ((∑ x ∈ X, w x) * ∑ x ∈ X, w x) := by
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
  have h2 : ∀ x ∈ X, u * (2 * n * w x) + u * (if w x = 1 then 1 else 0) +
      ∑ y ∈ X.erase x, (univ.filter fun t => x ∈ σ t ∧ y ∈ σ t).card ≤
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
    rcases S.w12 x with h | h <;> rw [h] at k1 k2 ⊢ <;> norm_num at k1 k2 ⊢ <;> omega
  have h3 := sum_le_sum h2
  have h4 : ow w X = ∑ x ∈ X, if w x = 1 then 1 else 0 := by rw [ow, card_filter]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum, ← sum_mul, ← h4] at h3
  rw [mul_add]
  omega

lemma pw_le (S : SysB σ w n u) (X : Finset V) : pw w X ≤ n :=
  (card_le_card (filter_subset_filter _ (subset_univ _))).trans S.two

lemma pw_compl (S : SysB σ w n u) (X : Finset V) : pw w X + pw w Xᶜ = n := by
  have h := le_antisymm S.two S.two'
  unfold pw at h ⊢
  rw [← h, ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl]

lemma ow_compl (X : Finset V) : ow w X + ow w Xᶜ = ow w univ := by
  unfold ow
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl]

/-- The cut of a set with at most half of the pairs. -/
lemma cut_half (S : SysD σ w n u) (X : Finset V) (h : 2 * pw w X ≤ n) :
    u * G n (pw w X) (ow w X) ≤ cutc σ X := by
  have hn := S.hn
  have h1 := cut_pairs S.toSysC X
  have h2 := wt_eq S.toSysC X
  have h3 := wt_eq S.toSysC Xᶜ
  have h4 := pw_compl S.toSysB X
  have h5 := S.cut' X
  change _ → _ → _ ≤ cutc σ X + _ at h5
  rw [h2] at h1 h5
  rw [h3] at h5
  generalize pw w X = p at *
  generalize ow w X = x at *
  -- it is enough to compare numbers
  have key : ∀ g : ℕ, 2 * g + (2 * p + x) * (2 * p + x) ≤ 2 * n * (2 * p + x) + x →
      u * g ≤ cutc σ X := by
    intro g hg
    have := Nat.mul_le_mul_left u hg
    rw [mul_add] at this
    have e : u * (2 * g) = 2 * (u * g) := by ring
    omega
  rcases (by omega : 2 * p + x = 0 ∨ 2 * p + x = 1 ∨ 2 * p + x = 2 ∨ 2 * p + x = 3 ∨ 2 * p + x = 4 ∨
    5 ≤ 2 * p + x) with h6 | h6 | h6 | h6 | h6 | h6
  · refine key _ ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ x = 0 := by omega
    simp [G]
  · refine key _ ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ x = 1 := by omega
    simp [G]
  · refine key _ ?_
    rw [h6]; unfold G
    split_ifs <;> omega
  · refine key _ ?_
    rw [h6]; unfold G
    split_ifs <;> omega
  · refine key _ ?_
    rw [h6]; unfold G
    split_ifs <;> omega
  · by_cases h7 : 2 * n + 1 ≤ 3 * (2 * p + x)
    · have h8 := h5 h7 (by omega)
      have h9 : G n p x + p ≤ 5 * n - 13 + n / 2 := by
        unfold G; split_ifs <;> omega
      have := Nat.mul_le_mul_left u h9
      rw [mul_add] at this
      omega
    · refine key _ ?_
      have h9 : 2 * G n p x + 25 ≤ 10 * n + x := by
        unfold G; split_ifs <;> omega
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h6
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 * p + x + 5 ≤ 2 * n by omega)
      rw [hi] at hj ⊢
      have : 2 * n * (5 + i) = (5 + i) * (5 + i) + 10 * n + i * j - 25 + 0 := by
        rw [Nat.add_zero]
        refine (Nat.sub_eq_of_eq_add ?_).symm
        have : 10 * n = 5 * (2 * n) := by ring
        rw [this, hj]; ring
      have h10 : 25 ≤ 10 * n := by omega
      have h11 : 0 ≤ i * j := Nat.zero_le _
      omega

/-- The cut of any set. -/
lemma cut_any (S : SysD σ w n u) (X : Finset V) :
    u * Gc n (pw w X) (ow w X) (ow w Xᶜ) ≤ cutc σ X := by
  unfold Gc
  split_ifs with h
  · exact cut_half S X h
  · have h1 := pw_compl S.toSysB X
    rw [← cutc_compl, show n - pw w X = pw w Xᶜ by omega]
    exact cut_half S _ (by omega)

/-- The points over which all vertices are in `A`. -/
noncomputable def full (π : V' → V) (A : Finset V') : Finset V := univ.filter fun W => ∀ x, π x = W → x ∈ A

/-- number of vertices over points of weight two -/
noncomputable def av (π : V' → V) (w : V → ℕ) (A : Finset V') : ℕ := (A.filter fun x => w (π x) = 2).card
/-- number of vertices over points of weight one -/
noncomputable def ov (π : V' → V) (w : V → ℕ) (A : Finset V') : ℕ := (A.filter fun x => w (π x) = 1).card

section
variable (E : Dbl σ w τ π κ kT) (S : SysB σ w n u)
include E S

lemma kappa_cases (x y : V') (h : π y = π x) : y = x ∨ y = κ x := by
  rcases S.w12 (π x) with h1 | h1
  · exact Or.inl (E.one x y h1 h.symm)
  · exact (E.two x y h1 h.symm).2

lemma mem_full (A : Finset V') (x : V') : π x ∈ full π A ↔ x ∈ A ∧ κ x ∈ A := by
  simp only [full, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ⟨h x rfl, h _ (E.pk x)⟩, fun ⟨h1, h2⟩ y hy => ?_⟩
  rcases kappa_cases E S x y hy with rfl | rfl
  exacts [h1, h2]

lemma mem_met (A : Finset V') (x : V') : π x ∈ A.image π ↔ x ∈ A ∨ κ x ∈ A := by
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    rcases kappa_cases E S x y h with rfl | rfl
    exacts [Or.inl hy, Or.inr hy]
  · rintro (h | h)
    exacts [⟨_, h, rfl⟩, ⟨_, h, E.pk x⟩]

omit E S in
lemma ite_sub {p1 p2 p3 p4 r1 r2 r3 r4 : Prop} [Decidable (p1 ∧ p2)] [Decidable (p3 ∧ p4)]
    [Decidable (r3 ∧ r4)] [Decidable (r1 ∧ r2)]
    (q1 : p1 → r1 ∧ r3) (q2 : p4 → r2 ∧ r4) (q3 : p2 → r2 ∨ r4) (q4 : p3 → r1 ∨ r3) :
    ((if p1 ∧ p2 then 1 else 0) + if p3 ∧ p4 then 1 else 0 : ℕ) ≤
      (if r3 ∧ r4 then 1 else 0) + if r1 ∧ r2 then 1 else 0 := by
  by_cases h1 : p1 ∧ p2 <;> by_cases h2 : p3 ∧ p4 <;> by_cases h3 : r3 ∧ r4 <;>
    by_cases h4 : r1 ∧ r2 <;> simp only [h1, h2, h3, h4, ite_true, ite_false] <;>
    first | omega | (exfalso; tauto)

/-- A set and its copy are cut at least as often as the full points and the points met. -/
lemma cut_two (A : Finset V') : cutc σ (full π A) + cutc σ (A.image π) ≤ 2 * cutc τ A := by
  have h1 : ∑ t, (if (∃ x ∈ τ (kT t), x ∈ A) ∧ ∃ x ∈ τ (kT t), x ∉ A then 1 else 0) = cutc τ A := by
    have := Function.Injective.bijective_of_finite E.inj
    rw [cutc, card_filter]
    exact Fintype.sum_bijective kT this _ _ fun t => rfl
  rw [two_mul]
  nth_rw 1 [← h1]
  simp only [cutc, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have k1 : ∀ P : V → Prop, (∃ W ∈ σ t, P W) ↔ ∃ x ∈ τ t, P (π x) := fun P => by
    rw [E.im]; simp
  have k2 : ∀ P : V' → Prop, (∃ x ∈ τ (kT t), P x) ↔ ∃ x ∈ τ t, P (κ x) := fun P => by
    rw [E.tk]; simp
  refine le_of_eq_of_le (congrArg₂ _
    (if_congr (and_congr (k1 fun W => W ∈ full π A) (k1 fun W => W ∉ full π A)) rfl rfl)
    (if_congr (and_congr (k1 fun W => W ∈ A.image π) (k1 fun W => W ∉ A.image π)) rfl rfl))
    (le_of_le_of_eq ?_ (congrArg₂ _
      (if_congr (and_congr (k2 fun x => x ∈ A) (k2 fun x => x ∉ A)) rfl rfl) rfl).symm)
  simp only [mem_full E S, mem_met E S]
  have q1 : (∃ x ∈ τ t, x ∈ A ∧ κ x ∈ A) → (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, κ x ∈ A :=
    fun ⟨x, h, h1, h2⟩ => ⟨⟨x, h, h1⟩, x, h, h2⟩
  have q2 : (∃ x ∈ τ t, ¬ (x ∈ A ∨ κ x ∈ A)) → (∃ x ∈ τ t, x ∉ A) ∧ ∃ x ∈ τ t, κ x ∉ A :=
    fun ⟨x, h, h1⟩ => ⟨⟨x, h, fun h' => h1 (Or.inl h')⟩, x, h, fun h' => h1 (Or.inr h')⟩
  have q3 : (∃ x ∈ τ t, ¬ (x ∈ A ∧ κ x ∈ A)) → (∃ x ∈ τ t, x ∉ A) ∨ ∃ x ∈ τ t, κ x ∉ A := by
    rintro ⟨x, h, h1⟩
    by_cases h2 : x ∈ A
    · exact Or.inr ⟨x, h, fun h3 => h1 ⟨h2, h3⟩⟩
    · exact Or.inl ⟨x, h, h2⟩
  have q4 : (∃ x ∈ τ t, x ∈ A ∨ κ x ∈ A) → (∃ x ∈ τ t, x ∈ A) ∨ ∃ x ∈ τ t, κ x ∈ A := by
    rintro ⟨x, h, h1 | h1⟩
    exacts [Or.inl ⟨x, h, h1⟩, Or.inr ⟨x, h, h1⟩]
  exact ite_sub q1 q2 q3 q4

/-- Counting by the points, for one kind of points. -/
lemma card_over (A : Finset V') (i : ℕ) :
    (A.filter fun x => w (π x) = i).card =
      ∑ W ∈ univ.filter fun W => w W = i, (A.filter fun x => π x = W).card := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ.filter fun W => w W = i) fun x hx => by
    simpa using (mem_filter.1 hx).2]
  refine sum_congr rfl fun W hW => ?_
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and] at hW ⊢
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨h, hW⟩, rfl⟩

lemma av_eq (A : Finset V') : av π w A = pw w (full π A) + pw w (A.image π) := by
  have e : ∀ X : Finset V, pw w X = ∑ W ∈ univ.filter fun W => w W = 2, if W ∈ X then 1 else 0 := by
    intro X
    rw [pw, ← card_filter, filter_filter]
    congr 1; ext W; simp [and_comm]
  rw [av, card_over E S, e, e, ← sum_add_distrib]
  refine sum_congr rfl fun W hW => ?_
  obtain ⟨x, rfl⟩ := E.surj W
  have h := E.two x x (mem_filter.1 hW).2 rfl
  rw [if_congr (mem_full E S A x) rfl rfl, if_congr (mem_met E S A x) rfl rfl]
  have h2 : (A.filter fun y => π y = π x) = ({x, κ x} : Finset V').filter fun y => y ∈ A := by
    ext y
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact fun h => ⟨kappa_cases E S x y h.2, h.1⟩
    · rintro ⟨rfl | rfl, h'⟩
      exacts [⟨h', rfl⟩, ⟨h', E.pk _⟩]
  rw [h2, filter_insert, filter_singleton]
  have h3 : x ∉ ({κ x} : Finset V') := by simpa using h.1.symm
  by_cases h4 : x ∈ A <;> by_cases h5 : κ x ∈ A <;> simp [h4, h5, h.1.symm]

lemma ov_eq (A : Finset V') : ov π w A = ow w (full π A) ∧ ov π w A = ow w (A.image π) := by
  have e : ∀ X : Finset V, ow w X = ∑ W ∈ univ.filter fun W => w W = 1, if W ∈ X then 1 else 0 := by
    intro X
    rw [ow, ← card_filter, filter_filter]
    congr 1; ext W; simp [and_comm]
  rw [ov, card_over E S, e, e]
  have key : ∀ W ∈ univ.filter fun W => w W = 1, (A.filter fun x => π x = W).card =
      (if W ∈ full π A then 1 else 0) ∧ (A.filter fun x => π x = W).card =
      (if W ∈ A.image π then 1 else 0) := by
    intro W hW
    obtain ⟨x, rfl⟩ := E.surj W
    have h := E.one x (κ x) (mem_filter.1 hW).2 (E.pk x).symm
    rw [if_congr (mem_full E S A x) rfl rfl, if_congr (mem_met E S A x) rfl rfl, h]
    have h2 : (A.filter fun y => π y = π x) = ({x} : Finset V').filter fun y => y ∈ A := by
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h' => ⟨E.one x y (mem_filter.1 hW).2 h'.2.symm, h'.1⟩
      · rintro ⟨rfl, h'⟩; exact ⟨h', rfl⟩
    rw [h2, filter_singleton]
    by_cases h4 : x ∈ A <;> simp [h4]
  exact ⟨sum_congr rfl fun W hW => (key W hW).1, sum_congr rfl fun W hW => (key W hW).2⟩

omit S in
/-- **The cuts on the double cover.** -/
lemma cut_cover (S : SysD σ w n u) (A : Finset V') :
    ∃ c, Facts n (av π w A) (ov π w A) c ∧ u * c ≤ 2 * cutc τ A := by
  obtain ⟨h1, h2⟩ := ov_eq E S.toSysB A
  have h3 := ow_compl (w := w) (full π A)
  have h4 := ow_compl (w := w) (A.image π)
  have h5 : pw w (full π A) ≤ pw w (A.image π) := by
    refine card_le_card (filter_subset_filter _ fun W hW => ?_)
    obtain ⟨x, rfl⟩ := E.surj W
    exact (mem_met E S.toSysB A x).2 (Or.inl ((mem_full E S.toSysB A x).1 hW).1)
  have h6 := cut_any S (full π A)
  have h7 := cut_any S (A.image π)
  have h8 := cut_two E S.toSysB A
  have h9 := S.one
  rw [← h1] at h3 h6
  rw [← h2] at h4 h7
  rw [show ow w (full π A)ᶜ = ow w (A.image π)ᶜ by omega] at h6
  refine ⟨_, av_eq E S.toSysB A ▸ facts (y := ow w (A.image π)ᶜ) S.hn h5 (pw_le S.toSysB _) (by omega), ?_⟩
  rw [mul_add]
  exact (Nat.add_le_add h6 h7).trans h8

end

end EvenSmall
