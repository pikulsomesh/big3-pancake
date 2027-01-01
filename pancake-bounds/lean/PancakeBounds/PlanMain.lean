import PancakeBounds.PlanTarget
import PancakeBounds.PlanSplit
import PancakeBounds.PlanData

/-!
# Theorem 1 of Qin, Sun and Wang from their Lemma 3

Sections 3 and 4 of arXiv 2612.29200. The data of `PlanData` are put into `input_plan`, `target_plan` and `chop`;
the rest is counting.
-/

namespace Pancake.FT
open Pancake.Rows

/-! ### Counting -/

/-- `A` is not larger than `B` if every `a` has a partner in `B` that determines `a`. -/
theorem card_rel {X Y : Type*} {A : Set X} {B : Set Y} (hB : B.Finite) (R : X → Y → Prop)
    (h1 : ∀ a ∈ A, ∃ b ∈ B, R a b) (h2 : ∀ a a' b, a ∈ A → a' ∈ A → R a b → R a' b → a = a') :
    A.ncard ≤ B.ncard := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  obtain ⟨y, _⟩ := h1 a ha
  have : Nonempty Y := ⟨y⟩
  choose! f hf using h1
  exact Set.ncard_le_ncard_of_injOn f (fun a ha => (hf a ha).1)
    (fun a ha a' ha' e => h2 a a' _ ha ha' (hf a ha).2 (e ▸ (hf a' ha').2)) hB

theorem card_dvd {Y : Type*} {K m : ℕ} (hK : 0 < K) (A : Set Y) (v : Y → ℕ) (hv : Function.Injective v)
    (h : ∀ a ∈ A, K ∣ v a ∧ v a ≤ m) : A.ncard ≤ m / K + 1 := by
  have := card_rel (A := A) (B := (Finset.range (m / K + 1) : Set ℕ)) (Finset.finite_toSet _)
    (fun a q => v a = K * q) (fun a ha => by
      obtain ⟨⟨q, hq⟩, h2⟩ := h a ha
      refine ⟨q, ?_, hq⟩
      simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
      exact (Nat.le_div_iff_mul_le hK).2 (by rw [mul_comm, ← hq]; exact h2))
    fun a a' q _ _ h h' => hv (h.trans h'.symm)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

namespace Pos
variable {t K : ℕ} {pos : Pos t}

theorem div3 (hK : 0 < K) : 3 * t / K ≤ 3 * (t / K) + 2 := by
  have h1 := Nat.lt_mul_div_succ t hK
  have : 3 * t / K < 3 * (t / K) + 3 := Nat.div_lt_of_lt_mul (by nlinarith)
  omega

theorem card_wall (hK : 0 < K) : {a | Wall K pos a}.ncard ≤ 4 * (t / K + 1) := by
  have h1 := card_dvd hK {a | K ∣ (pos a : ℕ) + 1} (fun a => (pos a : ℕ) + 1)
    (fun a b h => pos.injective (Fin.ext (by simpa using h))) (m := 3 * t)
    fun a ha => ⟨ha, (pos a).2⟩
  have h2 : {a | (pos a : ℕ) + 1 = 3 * t}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb =>
      pos.injective (Fin.ext (by simp only [Set.mem_ofPred_eq] at ha hb; omega))
  have h3 := Set.ncard_union_le {a | (pos a : ℕ) + 1 = 3 * t} {a | K ∣ (pos a : ℕ) + 1}
  have h4 := div3 (t := t) hK
  have : {a | Wall K pos a} = {a | (pos a : ℕ) + 1 = 3 * t} ∪ {a | K ∣ (pos a : ℕ) + 1} := rfl
  rw [this]; omega

theorem card_broken (hK : 0 < K) : {i | Broken K pos i}.ncard ≤ 4 * (t / K + 1) :=
  (card_rel (Set.toFinite _) (fun i (a : Lt t) => a.1 = i)
    (fun _ h => h.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, rfl⟩)
    fun _ _ _ _ _ h h' => h.symm.trans h').trans (card_wall hK)

theorem card_V (hK : 0 < K) : {i : Fin t | K ∣ (i : ℕ)}.ncard ≤ t / K + 1 :=
  card_dvd hK _ (fun i => (i : ℕ)) Fin.val_injective fun i h => ⟨h, i.2.le⟩
theorem card_V' (hK : 0 < K) : {i : Fin t | K ∣ (i : ℕ) + 1}.ncard ≤ t / K + 1 :=
  card_dvd hK _ (fun i => (i : ℕ) + 1) (fun a b h => Fin.ext (by simpa using h)) fun i h => ⟨h, i.2⟩

/-- the pancakes at which no arrow may arrive -/
def Shut (K : ℕ) (b : Lt t) : Prop :=
  (b.2 = 0 ∧ K ∣ (b.1 : ℕ)) ∨ (b.2 = 1 ∧ K ∣ (b.1 : ℕ)) ∨ (b.2 = 2 ∧ K ∣ (b.1 : ℕ) + 1) ∨
    (b.2 = 2 ∧ (b.1 : ℕ) + 1 = t)

theorem card_shut (hK : 0 < K) : {b : Lt t | Shut K b}.ncard ≤ 4 * (t / K + 1) := by
  have key : ∀ (k : Fin 3) (S : Set (Fin t)), {b : Lt t | b.2 = k ∧ b.1 ∈ S}.ncard ≤ S.ncard := fun k S =>
    card_rel (Set.toFinite _) (fun b i => b.1 = i) (fun b h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have h1 := (key 0 _).trans (card_V (t := t) hK)
  have h2 := (key 1 _).trans (card_V (t := t) hK)
  have h3 := (key 2 _).trans (card_V' (t := t) hK)
  have h4 : {b : Lt t | b.2 = 2 ∧ (b.1 : ℕ) + 1 = t}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => Prod.ext (Fin.ext (by
      have := ha.2; have := hb.2; omega)) (ha.1.trans hb.1.symm)
  have e : {b : Lt t | Shut K b} = {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}} ∪
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}} ∪
    ({b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}} ∪
      {b : Lt t | b.2 = 2 ∧ (b.1 : ℕ) + 1 = t})) := rfl
  rw [e]
  have := Set.ncard_union_le {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}
    {b : Lt t | b.2 = 2 ∧ (b.1 : ℕ) + 1 = t}
  have := Set.ncard_union_le {b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}}
    ({b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}} ∪
      {b : Lt t | b.2 = 2 ∧ (b.1 : ℕ) + 1 = t})
  refine (Set.ncard_union_le _ _).trans ?_
  generalize t / K = q at *
  omega

theorem exists_Q {i : Fin t} {b : Lt t} (h1 : ¬ K ∣ (i : ℕ)) (h2 : ¬ Wall K pos (i, 0))
    (hb : (pos b : ℕ) = pos (i, 0) + 1) (h3 : ¬ Shut K b) : ∃ τ, Q K pos i τ := by
  have h1 : (i : ℕ) % K ≠ 0 := fun h => h1 (Nat.dvd_of_mod_eq_zero h)
  simp only [Shut, not_or, not_and] at h3
  obtain ⟨a1, a2, a3, a4⟩ := h3
  obtain ⟨j, k⟩ := b
  fin_cases k
  · exact ⟨.x j, h1, h2, fun h => a1 rfl (Nat.dvd_of_mod_eq_zero h), hb⟩
  · exact ⟨.w (j, true), h1, h2, fun h => a2 rfl (Nat.dvd_of_mod_eq_zero h), hb⟩
  · refine ⟨.w (⟨j + 1, by have := a4 rfl; simp at this; omega⟩, false), h1, h2,
      fun h => a3 rfl (Nat.dvd_of_mod_eq_zero h), ?_⟩
    simpa [Tg.pk, sw] using hb

theorem card_arrows (hK : 0 < K) (X : Finset (Fin t)) :
    {i | ¬ Kept K pos X (i, 0)}.ncard ≤ 13 * (t / K + 1) + 2 * X.card := by
  have h1 := card_V (t := t) hK
  have h2 : {i | Wall K pos (i, 0)}.ncard ≤ 4 * (t / K + 1) :=
    (card_rel (Set.toFinite _) (fun i (a : Lt t) => a = (i, 0)) (fun i h => ⟨_, h, rfl⟩)
      fun a b i _ _ h h' => congrArg Prod.fst (h.symm.trans h')).trans (card_wall hK)
  have h3 : {i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b}.ncard ≤ 4 * (t / K + 1) :=
    (card_rel (Set.toFinite _) (fun i (b : Lt t) => (pos b : ℕ) = pos (i, 0) + 1)
      (fun i h => h.elim fun b h => ⟨b, h.2, h.1⟩) fun a b i _ _ h h' => congrArg Prod.fst
        (pos.injective (Fin.ext (by omega : (pos (a, 0) : ℕ) = pos (b, 0))))).trans (card_shut hK)
  have h4 := card_broken (pos := pos) hK
  have h5 : (X : Set (Fin t)).ncard = X.card := Set.ncard_coe_finset X
  have h6 : {i | ∃ j ∈ X, Fc K pos i j}.ncard ≤ (X : Set (Fin t)).ncard :=
    card_rel (Set.toFinite _) (fun i j => Fc K pos i j) (fun i ⟨j, h, h'⟩ => ⟨j, h, h'⟩)
      fun a b j _ _ h h' => by simpa using h.2.2.2.symm.trans h'.2.2.2
  have hs : {i | ¬ Kept K pos X (i, 0)} ⊆ {i : Fin t | K ∣ (i : ℕ)} ∪ ({i | Wall K pos (i, 0)} ∪
      ({i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b} ∪ ({i | Broken K pos i} ∪
      ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K pos i j})))) := by
    intro i hi
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and] at hc hi
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    rw [kept_zero, not_or, not_or, not_not] at hi
    obtain ⟨d1, d2, d3⟩ := hi
    obtain ⟨b, hb⟩ := exists_next fun h => c2 (Or.inl h)
    obtain ⟨τ, hτ⟩ := exists_Q c1 c2 hb (c3 b hb)
    have : tg K pos X i = some τ :=
      tg_iff.2 ⟨ar_iff.2 ⟨hτ, fun h => d2 ⟨h, c4⟩, d3⟩, c5, c6⟩
    rw [d1] at this; simp at this
  refine (Set.ncard_le_ncard hs (Set.toFinite _)).trans ?_
  have u1 := Set.ncard_union_le (X : Set (Fin t)) {i | ∃ j ∈ X, Fc K pos i j}
  have u2 := Set.ncard_union_le {i | Broken K pos i} ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K pos i j})
  have u3 := Set.ncard_union_le {i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b}
    ({i | Broken K pos i} ∪ ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K pos i j}))
  have u4 := Set.ncard_union_le {i | Wall K pos (i, 0)}
    ({i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b} ∪
    ({i | Broken K pos i} ∪ ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K pos i j})))
  refine (Set.ncard_union_le _ _).trans ?_
  omega

/-- links that remain, listed by the pancakes `x_i` and `y_i` -/
theorem card_EF (X : Finset (Fin t)) : 2 * t ≤ (input K pos X).E.ncard + (input K pos X).F.ncard +
    {i | ¬ Kept K pos X (i, 0)}.ncard + {i | Broken K pos i}.ncard := by
  have h1 : {p : Fin t × Bool | Kept K pos X (p.1, if p.2 then 1 else 0)}.ncard ≤
      ((input K pos X).E ∪ (input K pos X).F).ncard := by
    refine card_rel (Set.toFinite _) (fun p l =>
      (p.2 = false ∧ ∃ e, l = s(((p.1, 0), true), e) ∧ ∀ j, e ≠ ((j, 0), true)) ∨
      (p.2 = true ∧ ∃ b, l = s(((p.1, 1), b), ((p.1, 2), b)))) ?_ ?_
    · rintro ⟨i, _ | _⟩ h
      · replace h : Kept K pos X (i, 0) := h
        by_cases hx : ∀ j, ¬ Ex K pos i j ∧ ¬ Ex K pos j i
        · obtain ⟨b, hb⟩ := exists_next fun h' => h.wall (Or.inl h')
          exact ⟨_, .inr ⟨i, b, h, hx, hb, rfl⟩, .inl ⟨rfl, _, rfl, by simp⟩⟩
        · push Not at hx
          obtain ⟨j, hx⟩ := hx
          by_cases h' : Ex K pos i j
          · exact ⟨_, .inl (.inr ⟨i, j, h', .inl rfl⟩), .inl ⟨rfl, _, Sym2.eq_swap, by simp⟩⟩
          · exact ⟨_, .inl (.inr ⟨j, i, hx h', .inr (.inr rfl)⟩), .inl ⟨rfl, _, rfl, by simp⟩⟩
      · replace h : Kept K pos X (i, 1) := h
        by_cases hx : ∀ j, ¬ Ex K pos i j
        · exact ⟨_, .inl (.inl ⟨i, h, hx, rfl⟩), .inr ⟨rfl, _, rfl⟩⟩
        · push Not at hx
          obtain ⟨j, hx⟩ := hx
          exact ⟨_, .inl (.inr ⟨i, j, hx, .inr (.inl rfl)⟩), .inr ⟨rfl, false, Sym2.eq_swap⟩⟩
    · rintro ⟨i, b⟩ ⟨j, b'⟩ l _ _ (⟨h1, e, rfl, he⟩ | ⟨h1, c, rfl⟩) (⟨h2, f, h, hf⟩ | ⟨h2, d, h⟩) <;>
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  have h2 := Set.ncard_union_le (input K pos X).E (input K pos X).F
  have h3 : {p : Fin t × Bool | p.2 = false ∧ ¬ Kept K pos X (p.1, 0)}.ncard ≤
      {i | ¬ Kept K pos X (i, 0)}.ncard :=
    card_rel (Set.toFinite _) (fun p i => p.1 = i) (fun p h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have h4 : {p : Fin t × Bool | p.2 = true ∧ Broken K pos p.1}.ncard ≤ {i | Broken K pos i}.ncard :=
    card_rel (Set.toFinite _) (fun p i => p.1 = i) (fun p h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have h5 : (Set.univ : Set (Fin t × Bool)).ncard = t * 2 := by simp [Set.ncard_univ]
  have h6 : (Set.univ : Set (Fin t × Bool)) ⊆ {p | Kept K pos X (p.1, if p.2 then 1 else 0)} ∪
      ({p | p.2 = false ∧ ¬ Kept K pos X (p.1, 0)} ∪ {p | p.2 = true ∧ Broken K pos p.1}) := by
    rintro ⟨i, _ | _⟩ _
    · by_cases h : Kept K pos X (i, 0)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, h⟩)
    · by_cases h : Broken K pos i
      · exact .inr (.inr ⟨rfl, h⟩)
      · exact .inl ((kept_one (X := X)).2 h)
  have h7 := Set.ncard_le_ncard h6 (Set.toFinite _)
  have h8 := Set.ncard_union_le {p : Fin t × Bool | Kept K pos X (p.1, if p.2 then 1 else 0)}
    ({p | p.2 = false ∧ ¬ Kept K pos X (p.1, 0)} ∪ {p | p.2 = true ∧ Broken K pos p.1})
  have h9 := Set.ncard_union_le {p : Fin t × Bool | p.2 = false ∧ ¬ Kept K pos X (p.1, 0)}
    {p | p.2 = true ∧ Broken K pos p.1}
  omega

/-! ### The links that are not used at the start -/

theorem input_links (X : Finset (Fin t)) : (input K pos X).G ⊆ links (lineStack pos fun _ => false) := by
  rintro l ⟨a, b, _, hb, rfl⟩
  exact (mem_links_lineStack _ _ _).2 ⟨a, b, hb, rfl⟩

theorem input_loss (hK : 0 < K) (X : Finset (Fin t)) :
    (links (lineStack pos fun _ => false) \ (input K pos X).G).ncard ≤ 21 * (t / K + 1) + 2 * X.card := by
  have h1 : (links (lineStack pos fun _ => false) \ (input K pos X).G).ncard ≤
      {a | ¬ Kept K pos X a}.ncard := by
    refine card_rel (Set.toFinite _) (fun l a => ∃ b, (pos b : ℕ) = pos a + 1 ∧
      l = s((a, true), (b, false))) ?_ ?_
    · rintro l ⟨h, h'⟩
      obtain ⟨a, b, hb, rfl⟩ := (mem_links_lineStack _ _ _).1 h
      exact ⟨a, fun hk => h' ⟨a, b, hk, hb, rfl⟩, b, hb, rfl⟩
    · rintro l l' a _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      rw [pos.injective (Fin.ext (hb.trans hb'.symm))]
  have key : ∀ k : Fin 3, {a : Lt t | a.2 = k ∧ ¬ Kept K pos X a}.ncard ≤
      {i | ¬ Kept K pos X (i, k)}.ncard := fun k =>
    card_rel (Set.toFinite _) (fun a i => a.1 = i) (fun ⟨i, k'⟩ ⟨h, h'⟩ => ⟨i, h ▸ h', rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have k0 := (key 0).trans (card_arrows hK X)
  have k1 : _ ≤ 4 * (t / K + 1) := (key 1).trans ((Set.ncard_le_ncard (fun i h => by
    by_contra h'; exact h (kept_one.2 h')) (Set.toFinite _)).trans (card_broken (pos := pos) hK))
  have k2 : _ ≤ 4 * (t / K + 1) := (key 2).trans ((Set.ncard_le_ncard (fun i h => by
    by_contra h'; exact h (kept_two.2 h')) (Set.toFinite _)).trans (card_broken (pos := pos) hK))
  have h2 : {a | ¬ Kept K pos X a} ⊆ {a : Lt t | a.2 = 0 ∧ ¬ Kept K pos X a} ∪
      ({a : Lt t | a.2 = 1 ∧ ¬ Kept K pos X a} ∪ {a : Lt t | a.2 = 2 ∧ ¬ Kept K pos X a}) := by
    rintro ⟨i, k⟩ h
    fin_cases k
    exacts [.inl ⟨rfl, h⟩, .inr (.inl ⟨rfl, h⟩), .inr (.inr ⟨rfl, h⟩)]
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  have h4 := Set.ncard_union_le {a : Lt t | a.2 = 0 ∧ ¬ Kept K pos X a}
    ({a : Lt t | a.2 = 1 ∧ ¬ Kept K pos X a} ∪ {a : Lt t | a.2 = 2 ∧ ¬ Kept K pos X a})
  have h5 := Set.ncard_union_le {a : Lt t | a.2 = 1 ∧ ¬ Kept K pos X a}
    {a : Lt t | a.2 = 2 ∧ ¬ Kept K pos X a}
  omega

/-- the places in the target -/
abbrev goal (t : ℕ) : Lt t ≃ Fin (t * 3) := finProdFinEquiv

theorem goal_val (a : Lt t) : (goal t a : ℕ) = a.2 + 3 * a.1 := by
  obtain ⟨i, k⟩ := a; simp [goal, finProdFinEquiv]

variable (K pos) in
/-- the pancakes whose link to the next one in the target is not used -/
def Lost (a : Lt t) : Prop :=
  (a.2 = 0 ∧ K ∣ (a.1 : ℕ)) ∨ (a.2 = 1 ∧ Broken K pos a.1) ∨ (a.2 = 2 ∧ K ∣ (a.1 : ℕ) + 1)

theorem tw_cut_true (ch : Fin t → Bool) (i : Fin t) : Sym2.map (tw (sg K pos ch)) (cutL (i, true)) =
    s(((i, 0), !sg K pos ch (i, 0)), ((i, 1), sg K pos ch (i, 1))) := by
  rw [Sym2.eq_swap]; simp [tw, cutL, sw, sx]

theorem tw_cut_false (ch : Fin t → Bool) {i j : Fin t} (h : (j : ℕ) = i + 1) :
    Sym2.map (tw (sg K pos ch)) (cutL (j, false)) =
    s(((i, 2), !sg K pos ch (i, 2)), ((j, 0), sg K pos ch (j, 0))) := by
  have : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp; omega)
  simp [tw, cutL, sw, sx, this]

theorem tw_yz (ch : Fin t → Bool) (i : Fin t) :
    Sym2.map (tw (sg K pos ch)) s(((i, 1), true), ((i, 2), false)) =
    s(((i, 1), !sg K pos ch (i, 1)), ((i, 2), sg K pos ch (i, 2))) := by
  simp [tw]

theorem mod_pos {j : Fin t} (h : (j : ℕ) % K ≠ 0) : (j : ℕ) ≠ 0 :=
  fun e => h (by rw [e]; exact Nat.zero_mod _)

theorem target_links (X : Finset (Fin t)) (ch : Fin t → Bool) :
    twL (sg K pos ch) (target K pos X).G ⊆ links (lineStack (goal t) (sg K pos ch)) := by
  rintro _ ⟨_, ⟨⟨i, b⟩, h, rfl⟩ | ⟨i, _, rfl⟩, rfl⟩ <;> rw [mem_links_lineStack]
  · cases b
    · have h0 := mod_pos ((target K pos X).inside _ h)
      simp only at h0
      have h1 : (i : ℕ) = (⟨i - 1, by omega⟩ : Fin t) + 1 := by simp; omega
      exact ⟨_, _, by rw [goal_val, goal_val]; simp; omega, tw_cut_false ch h1⟩
    · exact ⟨_, _, by rw [goal_val, goal_val]; simp; omega, tw_cut_true ch i⟩
  · exact ⟨_, _, by rw [goal_val, goal_val]; simp; omega, tw_yz ch i⟩

theorem target_loss (hK : 0 < K) (X : Finset (Fin t)) (ch : Fin t → Bool) :
    (links (lineStack (goal t) (sg K pos ch)) \ twL (sg K pos ch) (target K pos X).G).ncard ≤
      6 * (t / K + 1) := by
  have h1 : (links (lineStack (goal t) (sg K pos ch)) \ twL (sg K pos ch) (target K pos X).G).ncard ≤
      {a | Lost K pos a}.ncard := by
    refine card_rel (Set.toFinite _) (fun l a => ∃ b, (goal t b : ℕ) = goal t a + 1 ∧
      l = s((a, !sg K pos ch a), (b, sg K pos ch b))) ?_ ?_
    · rintro l ⟨h, h'⟩
      obtain ⟨a, b, hb, rfl⟩ := (mem_links_lineStack _ _ _).1 h
      refine ⟨a, ?_, b, hb, rfl⟩
      by_contra hl
      replace hl : ¬ Lost K pos a := hl
      simp only [Lost, not_or, not_and] at hl
      obtain ⟨l1, l2, l3⟩ := hl
      apply h'
      have cutmem : ∀ c : Ct t, (c.1 : ℕ) % K ≠ 0 → c ∈ (target K pos X).cutsIn ∨ c ∈ (target K pos X).glue :=
        fun c hc => by
          by_cases h : c ∈ glue K pos
          · exact .inr h
          · exact .inl ⟨hc, h⟩
      rw [goal_val, goal_val] at hb
      obtain ⟨i, k⟩ := a; obtain ⟨j, k'⟩ := b
      fin_cases k <;> fin_cases k' <;> simp at hb l1 l2 l3 <;> try omega
      · obtain rfl : j = i := Fin.ext (by omega)
        exact ⟨_, .inl ⟨(j, true), cutmem _ fun h => l1 (Nat.dvd_of_mod_eq_zero h), rfl⟩, tw_cut_true ch j⟩
      · obtain rfl : j = i := Fin.ext (by omega)
        exact ⟨_, .inr ⟨j, l2, rfl⟩, tw_yz ch j⟩
      · have hj : (j : ℕ) = i + 1 := by omega
        exact ⟨_, .inl ⟨(j, false), cutmem _ fun h => l3 (hj ▸ Nat.dvd_of_mod_eq_zero h), rfl⟩,
          tw_cut_false ch hj⟩
    · rintro l l' a _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      rw [(goal t).injective (Fin.ext (hb.trans hb'.symm))]
  have key : ∀ (k : Fin 3) (S : Set (Fin t)), {b : Lt t | b.2 = k ∧ b.1 ∈ S}.ncard ≤ S.ncard := fun k S =>
    card_rel (Set.toFinite _) (fun b i => b.1 = i) (fun b h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have k0 := (key 0 _).trans (card_V (t := t) hK)
  have k1 := (key 1 _).trans (card_broken (pos := pos) hK)
  have k2 := (key 2 _).trans (card_V' (t := t) hK)
  have e : {a : Lt t | Lost K pos a} = {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}} ∪
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K pos i}} ∪
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}) := rfl
  have h2 := Set.ncard_union_le {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}}
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K pos i}} ∪
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}})
  have h3 := Set.ncard_union_le {b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K pos i}}
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}
  rw [e] at h1
  omega

/-! ### Chopping -/

open Classical in
/-- the graph to be chopped: follow the arrow, but the left one of two facing `x_i`, `x_j` goes to `i + 1` -/
noncomputable def nxt (K : ℕ) (pos : Pos t) (i : Fin t) : Option (Fin t) :=
  if h : ∃ v : Fin t, (v : ℕ) = i + 1 ∧ ∃ j, Fc K pos i j then some h.choose else (ar K pos i).map Tg.owner

theorem nxt_left {i j v : Fin t} (h : Fc K pos i j) (hv : (v : ℕ) = i + 1) : nxt K pos i = some v := by
  have h' : ∃ v : Fin t, (v : ℕ) = i + 1 ∧ ∃ j, Fc K pos i j := ⟨v, hv, j, h⟩
  rw [nxt, dite_eq_left h', Option.some_inj]
  exact Fin.ext (h'.choose_spec.1.trans hv.symm)

theorem nxt_other {i : Fin t} (h : ∀ j, ¬ Fc K pos i j) : nxt K pos i = (ar K pos i).map Tg.owner := by
  rw [nxt, dite_eq_right]; rintro ⟨_, _, j, h'⟩; exact h j h'

theorem ar_inj {i i' : Fin t} {τ : Tg t} (h : ar K pos i = some τ) (h' : ar K pos i' = some τ) : i = i' :=
  (ar_iff.1 h).1.inj (ar_iff.1 h').1

theorem nxt_deg (v : Fin t) : (Finset.univ.filter fun u => nxt K pos u = some v).card ≤ 4 := by
  have key : ∀ k : Fin 4, {u : Fin t | (k = 0 ∧ (v : ℕ) = u + 1) ∨ (k = 1 ∧ ar K pos u = some (.x v)) ∨
      (k = 2 ∧ ar K pos u = some (.w (v, true))) ∨ (k = 3 ∧ ar K pos u = some (.w (v, false)))}.ncard ≤ 1 :=
    fun k => (Set.ncard_le_one (Set.toFinite _)).2 (by
      rintro a (⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩) b (⟨h', hb⟩ | ⟨h', hb⟩ | ⟨h', hb⟩ | ⟨h', hb⟩) <;>
        first
        | exact Fin.ext (by omega)
        | exact ar_inj ha hb)
  have h1 : {u | nxt K pos u = some v}.ncard ≤ (Set.univ : Set (Fin 4)).ncard :=
    card_rel (Set.toFinite _) (fun u k => (k = 0 ∧ (v : ℕ) = u + 1) ∨ (k = 1 ∧ ar K pos u = some (.x v)) ∨
      (k = 2 ∧ ar K pos u = some (.w (v, true))) ∨ (k = 3 ∧ ar K pos u = some (.w (v, false))))
      (fun u h => by
        by_cases hf : ∃ w : Fin t, (w : ℕ) = u + 1 ∧ ∃ j, Fc K pos u j
        · obtain ⟨w, hw, j, hj⟩ := hf
          have h : nxt K pos u = some v := h
          rw [nxt_left hj hw, Option.some_inj] at h
          exact ⟨0, trivial, .inl ⟨rfl, h ▸ hw⟩⟩
        · have h : nxt K pos u = some v := h
          rw [nxt, dite_eq_right hf, Option.map_eq_some_iff] at h
          clear * - h
          obtain ⟨⟨j, _ | _⟩ | j, h, rfl⟩ := h
          · exact ⟨3, trivial, .inr (.inr (.inr ⟨rfl, h⟩))⟩
          · exact ⟨2, trivial, .inr (.inr (.inl ⟨rfl, h⟩))⟩
          · exact ⟨1, trivial, .inr (.inl ⟨rfl, h⟩)⟩)
      fun a b k _ _ ha hb => (Set.ncard_le_one (Set.toFinite _)).1 (key k) a ha b hb
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  rw [← Set.ncard_coe_finset]
  simpa using h1

variable {X : Finset (Fin t)} {lab : Fin t → Fin t}

theorem lab_facing (hl : ∀ u, u ∉ X → ∀ w, nxt K pos u = some w → lab u = lab w) {i j : Fin t}
    (h : (target K pos X).Facing i j) : lab ((target K pos X).mid i) = lab i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h3 := tg_iff.1 h3; have h4 := tg_iff.1 h4
  exact (hl i h3.2.1 _ (nxt_left ⟨h1, h2, h3.1, h4.1⟩ (nextT_val h1))).symm

theorem lab_arrow (hl : ∀ u, u ∉ X → ∀ w, nxt K pos u = some w → lab u = lab w) {i : Fin t} {τ : Tg t}
    (h : (target K pos X).tg i = some τ) : lab τ.owner = lab i := by
  obtain ⟨h1, h2, h3⟩ := tg_iff.1 h
  by_cases hf : ∃ j, Fc K pos i j
  · -- the partner points back
    obtain ⟨j, hj⟩ := hf
    have hjX : j ∉ X := fun h => h3 j h hj
    have : ∀ k, ¬ Fc K pos j k := fun k hk => by
      have := hk.2.2.1.symm.trans hj.2.2.2; simp at this
    have h4 := hl j hjX i (by rw [nxt_other this, hj.2.2.2]; rfl)
    obtain rfl : τ = .w (j, false) := by simpa using h1.symm.trans hj.2.2.1
    exact h4
  · push Not at hf
    exact (hl i h2 _ (by rw [nxt_other hf, h1]; rfl)).symm

end Pos

/-! ### The bound -/

theorem Flexible.mono {α : Type} {G : Links α} {ops : List (List (Row α))} {B D B' D' : ℕ}
    (h : Flexible G ops B D) (hB : B ≤ B') (hD : D ≤ D') : Flexible G ops B' D' where
  size o ho := (h.size o ho).trans hB
  order := h.order
  conflict := by
    obtain ⟨K, h1, h2⟩ := h.conflict
    exact ⟨K, fun i => (h1 i).trans hD, h2⟩

open Pos in
/-- every order of `3 t` pancakes is close enough to the target -/
theorem all_orders (h : Joining) (ε : ℚ) (hε : 0 < ε) : ∃ (C : ℚ) (n₀ : ℕ), ∀ t, n₀ ≤ 3 * t →
    ∀ pos : Pos t, ∃ m : ℕ, Reach m (List.ofFn pos.symm) (List.ofFn (goal t).symm) ∧
      (m : ℚ) ≤ (4 / 3 + ε) * (3 * t) + C := by
  obtain ⟨c, h⟩ := h
  set c' := max c 0
  have hc : 0 ≤ c' := le_max_right _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (25 * (1 + c') / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKn : 0 < K := by exact_mod_cast hK0
  obtain ⟨D₁, hD₁⟩ := input_plan K hKn
  obtain ⟨D₂, hD₂⟩ := target_plan K ((4 + 1) * K + 1) hKn
  obtain ⟨n₀, hn⟩ := h (max 4 (2 * ((4 + 1) * K + 1))) (max D₁ D₂) (ε / 3) (by positivity)
  refine ⟨22 * (1 + c'), n₀, fun t ht pos => ?_⟩
  obtain ⟨X, lab, hX, hl, hs⟩ := chop 4 K (nxt K pos) nxt_deg
  rw [Fintype.card_fin] at hX
  obtain ⟨opsP, p1, p2⟩ := hD₁ t (input K pos X)
  obtain ⟨ch, opsQ, hch, q1, q2⟩ := hD₂ t (target K pos X) lab (fun i τ => lab_arrow hl)
    (fun i j => lab_facing hl) hs
  have q1 := q1.tw (sg K pos ch)
  rw [twL_F, twL_E hch] at q1
  have l1 := input_loss (pos := pos) hKn X
  have l2 := target_loss (pos := pos) hKn X ch
  have card : Fintype.card (Lt t) = 3 * t := by simp; ring
  obtain ⟨m, hm, hb⟩ := hn (Lt t) (by rw [card]; exact ht) (lineStack pos fun _ => false)
    (lineStack (goal t) (sg K pos ch)) _ _ _ _ _ _ (21 * (t / K + 1) + 2 * X.card)
    (lineStack_full _ _) (lineStack_full _ _) (input_links X) (target_links X ch) l1 (l2.trans (by omega))
    disjoint_EF p1 q1 (p2.mono (le_max_left _ _) (le_max_left _ _))
    ((q2.tw _).mono (le_max_right _ _) (le_max_right _ _))
  rw [map_fst_lineStack, map_fst_lineStack] at hm
  refine ⟨m, hm, hb.trans ?_⟩
  have e1 := card_EF (K := K) (pos := pos) X
  have e2 := card_arrows (pos := pos) hKn X
  have e3 := card_broken (pos := pos) hKn
  have e4 : 2 * t ≤ (input K pos X).E.ncard + (input K pos X).F.ncard + (17 * (t / K + 1) + 2 * X.card) := by
    omega
  have e4 : (2 * t : ℚ) ≤ (input K pos X).E.ncard + (input K pos X).F.ncard +
    (17 * ((t / K : ℕ) + 1) + 2 * X.card) := by exact_mod_cast e4
  rw [card]
  push_cast
  have f1 : ((t / K : ℕ) : ℚ) ≤ t / K := Nat.cast_div_le
  have f2 : (X.card : ℚ) ≤ 2 * (t / K) := by
    have : (K * X.card : ℚ) ≤ 2 * t := by exact_mod_cast hX
    rw [← mul_div_assoc, le_div_iff₀ hK0]; linarith
  have f3 : (25 * (1 + c')) * (t / K : ℚ) ≤ ε * t := by
    rw [div_lt_iff₀ hε] at hK
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    have : (0 : ℚ) ≤ t := t.cast_nonneg
    nlinarith
  set q := ((t / K : ℕ) : ℚ)
  set x := (X.card : ℚ)
  set r := (t / K : ℚ)
  have hx : 0 ≤ x := by positivity
  have hq : 0 ≤ q := by positivity
  have g1 : c * (21 * (q + 1) + 2 * x + 1) ≤ c' * (21 * (q + 1) + 2 * x + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have g2 : (1 + c') * (21 * (q + 1) + 2 * x + 1) ≤ (1 + c') * (25 * r + 22) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-! `P` is monotone. This is `P_mono` of `Lower`, repeated here so that the upper bound does not depend on the
file with the lower bounds. -/

private theorem filter_flips' (f : ℕ → Bool) (ks : List ℕ) (s : List ℕ) :
    ∃ js : List ℕ, js.length = ks.length ∧ (flips ks s).filter f = flips js (s.filter f) := by
  induction ks generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨js, h1, h2⟩ := ih (flip k s)
    refine ⟨((s.take k).filter f).length :: js, by simp [h1], ?_⟩
    have e : s.filter f = (s.take k).filter f ++ (s.drop k).filter f := by
      rw [← List.filter_append, List.take_append_drop]
    rw [flips, h2, flips, e, flip_app, flip, List.filter_append, List.filter_reverse]

private theorem P_mono' {n k : ℕ} (h : n ≤ k) : P n ≤ P k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans (P_le fun s hs => ?_)
    obtain ⟨ks, h1, h2⟩ := sortsIn_P (k + 1) (s ++ [k])
      (by rw [List.range_succ]; exact hs.append_right _)
    obtain ⟨js, h3, h4⟩ := filter_flips' (fun x => decide (x < k)) ks (s ++ [k])
    have e1 : (s ++ [k]).filter (fun x => decide (x < k)) = s := by
      rw [List.filter_append, List.filter_eq_self.2]
      · simp
      · intro x hx; simpa using List.mem_range.1 (hs.mem_iff.1 hx)
    have e2 : (List.range (k + 1)).filter (fun x => decide (x < k)) = List.range k := by
      rw [List.range_succ, List.filter_append, List.filter_eq_self.2]
      · simp
      · intro x hx; simpa using hx
    rw [h2, e1, e2] at h4
    exact ⟨js, by omega, h4.symm⟩

/-- the places of the pancakes in a given stack of `0, …, 3 t - 1` -/
theorem exists_pos {t : ℕ} {s : List ℕ} (hs : s.Perm (List.range (3 * t))) : ∃ pos : Pos t,
    (List.ofFn pos.symm).map (fun a : Lt t => (Pos.goal t a : ℕ)) = s := by
  have hl : s.length = 3 * t := by simpa using hs.length_eq
  have hn : s.Nodup := hs.nodup_iff.2 List.nodup_range
  have hlt : ∀ k : Fin (3 * t), s[k]'(by omega) < t * 3 := fun k => by
    have := List.mem_range.1 (hs.mem_iff.1 (List.getElem_mem (l := s) (n := k.1) (by omega)))
    exact this.trans_eq (mul_comm _ _)
  let f : Fin (3 * t) → Lt t := fun k => (Pos.goal t).symm ⟨s[k]'(by omega), hlt k⟩
  have hf : Function.Injective f := fun a b h => by
    have h := congrArg Fin.val ((Pos.goal t).symm.injective h)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hn).1 h)
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp; ring⟩
  refine ⟨(Equiv.ofBijective f hb).symm, List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_⟩
  simp [f, Nat.mod_add_div]

/-- **Theorem 1 of Qin, Sun and Wang from their Lemma 3** (Sections 3 and 4 of arXiv 2612.29200). -/
theorem fourThirds_of_joining (h : Joining) : FourThirds := by
  intro ε hε
  obtain ⟨C, n₀, h⟩ := all_orders h ε hε
  have key : ∀ t : ℕ, (P (3 * t) : ℚ) ≤ (4 / 3 + ε) * (3 * t) + (max C 0 + 2 * n₀) := by
    intro t
    have hC := le_max_left C 0
    have hC' := le_max_right C 0
    have hn : (0 : ℚ) ≤ n₀ := n₀.cast_nonneg
    by_cases ht : n₀ ≤ 3 * t
    · obtain ⟨s, hs, hw⟩ := exists_worst (3 * t)
      obtain ⟨pos, hp⟩ := exists_pos hs
      obtain ⟨m, ⟨ks, h1, h2⟩, h3⟩ := h t ht pos
      have h4 : (List.ofFn (Pos.goal t).symm).map (fun a : Lt t => (Pos.goal t a : ℕ)) = List.range (3 * t) :=
        List.ext_getElem (by simp; ring) fun k _ _ => by simp [Nat.mod_add_div]
      have h5 := flips_map (fun a : Lt t => (Pos.goal t a : ℕ)) ks (List.ofFn pos.symm)
      rw [hp, h2, h4] at h5
      have h6 : ((P (3 * t) : ℕ) : ℚ) ≤ m := by exact_mod_cast (hw ks h5).trans h1
      linarith
    · have h1 : P (3 * t) ≤ 2 * (3 * t) := P_le (sortsIn_two_mul _)
      have h2 : (P (3 * t) : ℚ) ≤ 2 * n₀ := by exact_mod_cast h1.trans (by omega)
      have : 0 ≤ (4 / 3 + ε) * (3 * t) := by positivity
      linarith
  refine ⟨(4 / 3 + ε) * 3 + (max C 0 + 2 * n₀), fun n => ?_⟩
  have h1 : P n ≤ P (3 * (n / 3 + 1)) := P_mono' (by omega)
  have h2 := key (n / 3 + 1)
  have h3 : (3 * ((n / 3 + 1 : ℕ) : ℚ)) ≤ n + 3 := by exact_mod_cast (by omega : 3 * (n / 3 + 1) ≤ n + 3)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / 3 + ε)
  have h5 : (P n : ℚ) ≤ P (3 * (n / 3 + 1)) := by exact_mod_cast h1
  linarith

end Pancake.FT
