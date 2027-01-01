import PancakeBounds.LayoutFit
import PancakeBounds.LayoutGlue

/-!
# Counting the links of a layout

This follows the counting in `PlanMain`. `kind_bound` puts `lay_input_plan`, `target_plan`, `chop` and `glued_joining` together.
-/

namespace Pancake.FT
open Pancake.Rows

namespace Kind
open Pos (Wall Shut exists_next)
variable {t K : ℕ} {pos : Pos t} {κ : Kind pos}

theorem card_broken (hK : 0 < K) : {i | Broken K κ i}.ncard ≤ 4 * (t / K + 1) :=
  (card_rel (Set.toFinite _) (fun i (a : Lt t) => a.1 = i)
    (fun _ h => h.elim (fun h => ⟨_, h, rfl⟩) fun h => h.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h.2, rfl⟩)
    fun _ _ _ _ _ h h' => h.symm.trans h').trans (Pos.card_wall (pos := pos) hK)

theorem exists_Q {i : Fin t} {b : Lt t} (h0 : i ∉ κ.dum) (h1 : ¬ K ∣ (i : ℕ)) (h2 : ¬ Wall K pos (i, 0))
    (hb : (pos b : ℕ) = pos (i, 0) + 1) (h3 : ¬ Shut K b) : ∃ τ, Q K κ i τ := by
  have h1 : (i : ℕ) % K ≠ 0 := fun h => h1 (Nat.dvd_of_mod_eq_zero h)
  simp only [Shut, not_or, not_and] at h3
  obtain ⟨a1, a2, a3, a4⟩ := h3
  obtain ⟨j, k⟩ := b
  fin_cases k
  · exact ⟨.x j, h0, h1, h2, fun h => a1 rfl (Nat.dvd_of_mod_eq_zero h), hb⟩
  · exact ⟨.w (j, true), h0, h1, h2, fun h => a2 rfl (Nat.dvd_of_mod_eq_zero h), hb⟩
  · refine ⟨.w (⟨j + 1, by have := a4 rfl; simp at this; omega⟩, false), h0, h1, h2,
      fun h => a3 rfl (Nat.dvd_of_mod_eq_zero h), ?_⟩
    simpa [Tg.pk, sw] using hb

theorem card_arrows (hK : 0 < K) (X : Finset (Fin t)) :
    {i | i ∉ κ.dum ∧ ¬ Kept K κ X (i, 0)}.ncard ≤ 13 * (t / K + 1) + 2 * X.card := by
  have h1 := Pos.card_V (t := t) hK
  have h2 : {i | Wall K pos (i, 0)}.ncard ≤ 4 * (t / K + 1) :=
    (card_rel (Set.toFinite _) (fun i (a : Lt t) => a = (i, 0)) (fun i h => ⟨_, h, rfl⟩)
      fun a b i _ _ h h' => congrArg Prod.fst (h.symm.trans h')).trans (Pos.card_wall (pos := pos) hK)
  have h3 : {i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b}.ncard ≤ 4 * (t / K + 1) :=
    (card_rel (Set.toFinite _) (fun i (b : Lt t) => (pos b : ℕ) = pos (i, 0) + 1)
      (fun i h => h.elim fun b h => ⟨b, h.2, h.1⟩) fun a b i _ _ h h' => congrArg Prod.fst
        (pos.injective (Fin.ext (by omega : (pos (a, 0) : ℕ) = pos (b, 0))))).trans (Pos.card_shut hK)
  have h4 := card_broken (κ := κ) hK
  have h5 : (X : Set (Fin t)).ncard = X.card := Set.ncard_coe_finset X
  have h6 : {i | ∃ j ∈ X, Fc K κ i j}.ncard ≤ (X : Set (Fin t)).ncard :=
    card_rel (Set.toFinite _) (fun i j => Fc K κ i j) (fun i ⟨j, h, h'⟩ => ⟨j, h, h'⟩)
      fun a b j _ _ h h' => by simpa using h.2.2.2.symm.trans h'.2.2.2
  have hs : {i | i ∉ κ.dum ∧ ¬ Kept K κ X (i, 0)} ⊆ {i : Fin t | K ∣ (i : ℕ)} ∪ ({i | Wall K pos (i, 0)} ∪
      ({i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b} ∪ ({i | Broken K κ i} ∪
      ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K κ i j})))) := by
    intro i hi
    by_contra hc
    obtain ⟨h0, hi⟩ := hi
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and] at hc hi
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    rw [kept_zero, not_or, not_or, not_or, not_not] at hi
    obtain ⟨⟨d1, d2, d3⟩, d4⟩ := hi
    obtain ⟨b, hb⟩ := exists_next fun h => c2 (Or.inl h)
    obtain ⟨τ, hτ⟩ := exists_Q h0 c1 c2 hb (c3 b hb)
    have : tg K κ X i = some τ :=
by
      refine tg_iff.2 ⟨ar_iff.2 ⟨hτ, fun h => ?_, d3⟩, c5, c6⟩
      by_cases h' : i ∈ κ.rig
      · exact d4 (.inr ⟨h, c4, h'⟩)
      · exact d2 ⟨h, c4, h'⟩
    rw [d1] at this; simp at this
  refine (Set.ncard_le_ncard hs (Set.toFinite _)).trans ?_
  have u1 := Set.ncard_union_le (X : Set (Fin t)) {i | ∃ j ∈ X, Fc K κ i j}
  have u2 := Set.ncard_union_le {i | Broken K κ i} ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K κ i j})
  have u3 := Set.ncard_union_le {i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b}
    ({i | Broken K κ i} ∪ ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K κ i j}))
  have u4 := Set.ncard_union_le {i | Wall K pos (i, 0)}
    ({i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b} ∪
    ({i | Broken K κ i} ∪ ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, Fc K κ i j})))
  refine (Set.ncard_union_le _ _).trans ?_
  omega

/-- the bad blocks: they would have to be turned over -/
def Bad (κ : Kind pos) : Set (Fin t) := {i | i ∈ κ.rig ∧ i ∉ κ.dum ∧ (pos (i, 2) : ℕ) = pos (i, 0) + 1 ∧
  ∃ j : Fin t, (j : ℕ) = i + 1 ∧ j ∉ κ.dum ∧ (pos (i, 1) : ℕ) = pos (j, 0) + 1}

theorem Self.bad {i : Fin t} (h : Self K κ i) (h' : i ∈ κ.rig) : i ∈ Bad κ := by
  obtain ⟨j, hj, h1, h2⟩ := h
  exact ⟨h', h1.1, self_z hj h1, j, hj, h2.1, self_y h2⟩

theorem card_dum (hK : 0 < K) : {i | i ∈ κ.dum ∧ ¬ Gl K κ i}.ncard ≤ 5 * (t / K + 1) := by
  have h1 := Pos.card_V (t := t) hK
  have h2 := card_broken (κ := κ) hK
  have h3 : {i | i ∈ κ.dum ∧ ¬ Gl K κ i} ⊆ {i : Fin t | K ∣ (i : ℕ)} ∪ {i | Broken K κ i} := by
    rintro i ⟨h, h'⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hc
    exact h' ⟨h, fun h => hc.1 (Nat.dvd_of_mod_eq_zero h), hc.2⟩
  have h4 := (Set.ncard_le_ncard h3 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  omega

/-- the glued links -/
theorem card_glued (hK : 0 < K) : κ.dum.ncard + κ.idP.ncard + κ.idM.ncard ≤ (GLk K κ).ncard + 9 * (t / K + 1) := by
  have h1 : {p : Fin t × Bool | ¬ Broken K κ p.1 ∧ ((p.2 = false ∧ Gl K κ p.1) ∨
      (p.2 = true ∧ (p.1 ∈ κ.idP ∨ p.1 ∈ κ.idM)))}.ncard ≤ (GLk K κ).ncard := by
    refine card_rel (Set.toFinite _) (fun p l => ∃ a b, l = s((a, true), (b, false)) ∧ a.1 = p.1 ∧
      ((p.2 = false ∧ p.1 ∉ κ.idM ∧ a.2 = 0) ∨ (p.2 = false ∧ p.1 ∈ κ.idM ∧ a.2 = 1) ∨
        (p.2 = true ∧ p.1 ∈ κ.idP ∧ a.2 = 1) ∨ (p.2 = true ∧ p.1 ∈ κ.idM ∧ a.2 = 2))) ?_ ?_
    · rintro ⟨i, c⟩ ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩⟩ <;> simp only at h1 h2 h0 <;> subst h1
      · by_cases hM : i ∈ κ.idM
        · exact ⟨_, mem_GLk ⟨h0, .inr (.inr (.inl ⟨rfl, hM, h2⟩))⟩ (κ.posDM i h2.1 hM), (i, 1), _, rfl, rfl,
            .inr (.inl ⟨rfl, hM, rfl⟩)⟩
        · exact ⟨_, mem_GLk ⟨h0, .inr (.inr (.inr ⟨rfl, hM, h2⟩))⟩ (κ.posD i h2.1 hM), (i, 0), _, rfl, rfl,
            .inl ⟨rfl, hM, rfl⟩⟩
      · exact ⟨_, mem_GLk ⟨h0, .inl ⟨rfl, h2⟩⟩ (κ.posP i h2), (i, 1), _, rfl, rfl, .inr (.inr (.inl ⟨rfl, h2, rfl⟩))⟩
      · exact ⟨_, mem_GLk ⟨h0, .inr (.inl ⟨rfl, h2⟩)⟩ (κ.posM i h2), (i, 2), _, rfl, rfl,
          .inr (.inr (.inr ⟨rfl, h2, rfl⟩))⟩
    · rintro ⟨i, c⟩ ⟨j, c'⟩ l - - ⟨a, b, rfl, h1, h2⟩ ⟨a', b', h3, h4, h5⟩
      have : a = a' := by
        rcases Sym2.eq_iff.1 h3 with ⟨h, -⟩ | ⟨h, -⟩
        · exact congrArg Prod.fst h
        · simp at h
      subst this
      obtain rfl : i = j := h1.symm.trans h4
      have ap := κ.apart i
      simp only at h2 h5
      rcases h2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
        rcases h5 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> simp_all
  have h2 := card_dum (κ := κ) hK
  have h3 := card_broken (κ := κ) hK
  have key : ∀ (c : Bool) (S : Set (Fin t)), {p : Fin t × Bool | p.2 = c ∧ p.1 ∈ S}.ncard = S.ncard := fun c S => by
    rw [show {p : Fin t × Bool | p.2 = c ∧ p.1 ∈ S} = (fun i => (i, c)) '' S by
      ext ⟨i, d⟩; simp [eq_comm, and_comm]]
    exact Set.ncard_image_of_injective _ fun i j h => congrArg Prod.fst h
  have h4 : {p : Fin t × Bool | p.2 = false ∧ p.1 ∈ κ.dum} ∪ {p : Fin t × Bool | p.2 = true ∧ p.1 ∈ κ.idP ∪ κ.idM} ⊆
      {p : Fin t × Bool | ¬ Broken K κ p.1 ∧ ((p.2 = false ∧ Gl K κ p.1) ∨ (p.2 = true ∧ (p.1 ∈ κ.idP ∨ p.1 ∈ κ.idM)))} ∪
      ({p : Fin t × Bool | p.2 = false ∧ p.1 ∈ {i | i ∈ κ.dum ∧ ¬ Gl K κ i}} ∪
        {p : Fin t × Bool | p.2 = true ∧ p.1 ∈ {i | Broken K κ i}}) := by
    rintro ⟨i, c⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · by_cases h : Gl K κ i
      · exact .inl ⟨h.2.2, .inl ⟨h1, h⟩⟩
      · exact .inr (.inl ⟨h1, h2, h⟩)
    · by_cases h : Broken K κ i
      · exact .inr (.inr ⟨h1, h⟩)
      · exact .inl ⟨h, .inr ⟨h1, h2⟩⟩
  have h5 := Set.ncard_le_ncard h4 (Set.toFinite _)
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun p a b => by simp [a.1] at b) (Set.toFinite _) (Set.toFinite _), key, key,
    Set.ncard_union_eq (Set.disjoint_left.2 κ.apart) (Set.toFinite _) (Set.toFinite _)] at h5
  have h6 := h5.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add h1 (Set.ncard_union_le _ _)))
  rw [key, key] at h6
  omega

/-- the contacts and the arrows, listed by the pancakes `x_i` and `y_i` -/
theorem card_EF (X : Finset (Fin t)) : 2 * t ≤ (input K κ X).E.ncard + (AR K κ X).ncard + κ.dum.ncard + κ.idP.ncard +
    κ.idM.ncard + (Bad κ).ncard + {i | i ∉ κ.dum ∧ ¬ Kept K κ X (i, 0)}.ncard + {i | Broken K κ i}.ncard := by
  have h1 : {p : Fin t × Bool | (p.2 = false ∧ (tg K κ X p.1 ≠ none ∨ L K κ p.1 ∨ R K κ p.1)) ∨
      (p.2 = true ∧ p.1 ∈ (input K κ X).pair)}.ncard ≤ ((input K κ X).E ∪ AR K κ X).ncard := by
    refine card_rel (Set.toFinite _) (fun p l =>
      (p.2 = false ∧ ∃ e, l = s(((p.1, 0), true), e) ∧ ∀ j, e ≠ ((j, 0), true)) ∨
      (p.2 = true ∧ ∃ b, l = s(((p.1, 1), b), ((p.1, 2), b)))) ?_ ?_
    · rintro ⟨i, _ | _⟩ h
      · obtain ⟨-, h⟩ | ⟨h, -⟩ := h
        swap
        · simp at h
        rcases h with h | h | ⟨m, hm, h⟩
        · obtain ⟨b, hb⟩ := exists_next fun h' => (kept_zero.2 (.inl (.inl h)) : Kept K κ X (i, 0)).wall (Or.inl h')
          exact ⟨_, .inr ⟨i, b, h, hb, rfl⟩, .inl ⟨rfl, _, rfl, by simp⟩⟩
        · obtain ⟨j, hj, -⟩ := h.1
          exact ⟨_, .inl ⟨.inl i, ⟨h.2.1, h.1.pure⟩, .inr ⟨j, ⟨hj, h⟩, .inl rfl⟩⟩, .inl ⟨rfl, _, Sym2.eq_swap, by simp⟩⟩
        · exact ⟨_, .inl ⟨.inl m, ⟨h.2.1, h.1.pure⟩, .inr ⟨i, ⟨hm, h⟩, .inr (.inr rfl)⟩⟩, .inl ⟨rfl, _, rfl, by simp⟩⟩
      · obtain ⟨h, -⟩ | ⟨-, h⟩ := h
        · simp at h
        by_cases hx : ∀ j, ¬ Ex K κ i j
        · exact ⟨_, .inl ⟨.inl i, h, .inl ⟨hx, rfl⟩⟩, .inr ⟨rfl, _, rfl⟩⟩
        · push Not at hx
          obtain ⟨j, hx⟩ := hx
          exact ⟨_, .inl ⟨.inl i, h, .inr ⟨j, hx, .inr (.inl rfl)⟩⟩, .inr ⟨rfl, false, Sym2.eq_swap⟩⟩
    · rintro ⟨i, b⟩ ⟨j, b'⟩ l _ _ (⟨h1, e, rfl, he⟩ | ⟨h1, c, rfl⟩) (⟨h2, f, h, hf⟩ | ⟨h2, d, h⟩) <;>
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  have h2 := Set.ncard_union_le (input K κ X).E (AR K κ X)
  have key : ∀ (c : Bool) (S : Set (Fin t)), {p : Fin t × Bool | p.2 = c ∧ p.1 ∈ S}.ncard ≤ S.ncard := fun c S =>
    card_rel (Set.toFinite _) (fun p i => p.1 = i) (fun p h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have h5 : (Set.univ : Set (Fin t × Bool)).ncard = t * 2 := by simp [Set.ncard_univ]
  have h6 : (Set.univ : Set (Fin t × Bool)) ⊆ {p | (p.2 = false ∧ (tg K κ X p.1 ≠ none ∨ L K κ p.1 ∨ R K κ p.1)) ∨
      (p.2 = true ∧ p.1 ∈ (input K κ X).pair)} ∪ (({p | p.2 = false ∧ p.1 ∈ κ.dum} ∪ ({p | p.2 = false ∧ p.1 ∈ Bad κ} ∪
      {p | p.2 = false ∧ p.1 ∈ {i | i ∉ κ.dum ∧ ¬ Kept K κ X (i, 0)}})) ∪ ({p | p.2 = true ∧ p.1 ∈ κ.idP} ∪
      ({p | p.2 = true ∧ p.1 ∈ κ.idM} ∪ {p | p.2 = true ∧ p.1 ∈ {i | Broken K κ i}}))) := by
    rintro ⟨i, _ | _⟩ _
    · by_cases hd : i ∈ κ.dum
      · exact .inr (.inl (.inl ⟨rfl, hd⟩))
      by_cases h : Kept K κ X (i, 0)
      · rcases kept_zero.1 h with h | h | h
        · exact .inl (.inl ⟨rfl, h⟩)
        · exact absurd h.1 hd
        · exact .inr (.inl (.inr (.inl ⟨rfl, h.1.bad h.2.2⟩)))
      · exact .inr (.inl (.inr (.inr ⟨rfl, hd, h⟩)))
    · by_cases h : Broken K κ i
      · exact .inr (.inr (.inr (.inr ⟨rfl, h⟩)))
      by_cases hP : i ∈ κ.idP
      · exact .inr (.inr (.inl ⟨rfl, hP⟩))
      by_cases hM : i ∈ κ.idM
      · exact .inr (.inr (.inr (.inl ⟨rfl, hM⟩)))
      exact .inl (.inr ⟨rfl, h, hP, hM⟩)
  have h7 := Set.ncard_le_ncard h6 (Set.toFinite _)
  have u1 := h7.trans (Set.ncard_union_le _ _)
  have u2 := u1.trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  have u3 := u2.trans (Nat.add_le_add_left (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
    (Set.ncard_union_le _ _) _)) ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))) _)
  have k1 := key false κ.dum; have k2 := key false (Bad κ)
  have k3 := key false {i | i ∉ κ.dum ∧ ¬ Kept K κ X (i, 0)}
  have k4 := key true κ.idP; have k5 := key true κ.idM; have k6 := key true {i | Broken K κ i}
  omega

/-! ### The links that are not used at the start -/

theorem input_links (X : Finset (Fin t)) : (input K κ X).G ⊆ links (lineStack pos fun _ => false) := by
  rintro l ⟨a, b, _, hb, rfl⟩
  exact (mem_links_lineStack _ _ _).2 ⟨a, b, hb, rfl⟩

theorem input_loss (hK : 0 < K) (X : Finset (Fin t)) :
    (links (lineStack pos fun _ => false) \ (input K κ X).G).ncard ≤ 26 * (t / K + 1) + 2 * X.card := by
  have h1 : (links (lineStack pos fun _ => false) \ (input K κ X).G).ncard ≤
      {a | ¬ Kept K κ X a}.ncard := by
    refine card_rel (Set.toFinite _) (fun l a => ∃ b, (pos b : ℕ) = pos a + 1 ∧
      l = s((a, true), (b, false))) ?_ ?_
    · rintro l ⟨h, h'⟩
      obtain ⟨a, b, hb, rfl⟩ := (mem_links_lineStack _ _ _).1 h
      exact ⟨a, fun hk => h' ⟨a, b, hk, hb, rfl⟩, b, hb, rfl⟩
    · rintro l l' a _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      rw [pos.injective (Fin.ext (hb.trans hb'.symm))]
  have key : ∀ k : Fin 3, {a : Lt t | a.2 = k ∧ ¬ Kept K κ X a}.ncard ≤
      {i | ¬ Kept K κ X (i, k)}.ncard := fun k =>
    card_rel (Set.toFinite _) (fun a i => a.1 = i) (fun ⟨i, k'⟩ ⟨h, h'⟩ => ⟨i, h ▸ h', rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have k0 : _ ≤ 18 * (t / K + 1) + 2 * X.card := (key 0).trans (by
    have a1 := card_arrows (κ := κ) hK X
    have a2 := card_dum (κ := κ) hK
    have a3 : {i | ¬ Kept K κ X (i, 0)} ⊆ {i | i ∉ κ.dum ∧ ¬ Kept K κ X (i, 0)} ∪ {i | i ∈ κ.dum ∧ ¬ Gl K κ i} := by
      intro i h
      by_cases hd : i ∈ κ.dum
      · exact .inr ⟨hd, fun h' => h (kept_zero.2 (.inr (.inl h')))⟩
      · exact .inl ⟨hd, h⟩
    have a4 := (Set.ncard_le_ncard a3 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega)
  have k1 : _ ≤ 4 * (t / K + 1) := (key 1).trans ((Set.ncard_le_ncard (fun i h => by
    by_contra h'; exact h (kept_one.2 h')) (Set.toFinite _)).trans (card_broken (κ := κ) hK))
  have k2 : _ ≤ 4 * (t / K + 1) := (key 2).trans ((Set.ncard_le_ncard (fun i h => by
    by_contra h'; exact h (kept_two.2 h')) (Set.toFinite _)).trans (card_broken (κ := κ) hK))
  have h2 : {a | ¬ Kept K κ X a} ⊆ {a : Lt t | a.2 = 0 ∧ ¬ Kept K κ X a} ∪
      ({a : Lt t | a.2 = 1 ∧ ¬ Kept K κ X a} ∪ {a : Lt t | a.2 = 2 ∧ ¬ Kept K κ X a}) := by
    rintro ⟨i, k⟩ h
    fin_cases k
    exacts [.inl ⟨rfl, h⟩, .inr (.inl ⟨rfl, h⟩), .inr (.inr ⟨rfl, h⟩)]
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  have h4 := Set.ncard_union_le {a : Lt t | a.2 = 0 ∧ ¬ Kept K κ X a}
    ({a : Lt t | a.2 = 1 ∧ ¬ Kept K κ X a} ∪ {a : Lt t | a.2 = 2 ∧ ¬ Kept K κ X a})
  have h5 := Set.ncard_union_le {a : Lt t | a.2 = 1 ∧ ¬ Kept K κ X a}
    {a : Lt t | a.2 = 2 ∧ ¬ Kept K κ X a}
  omega

variable (K κ) in
/-- the pancakes whose link to the next one in the target is not used -/
def Lost (a : Lt t) : Prop :=
  (a.2 = 0 ∧ K ∣ (a.1 : ℕ)) ∨ (a.2 = 1 ∧ Broken K κ a.1) ∨ (a.2 = 2 ∧ K ∣ (a.1 : ℕ) + 1)

theorem cut_true' (ch : Fin t → Bool) (i : Fin t) : Sym2.map (tw (sg K κ ch)) (cutL (i, true)) =
    s(((i, 0), !sg K κ ch (i, 0)), ((i, 1), sg K κ ch (i, 1))) := (cut_true i).trans Sym2.eq_swap

theorem target_links (X : Finset (Fin t)) (ch : Fin t → Bool) :
    twL (sg K κ ch) (target K κ X).G ⊆ links (lineStack (Pos.goal t) (sg K κ ch)) := by
  rintro _ ⟨_, ⟨⟨i, b⟩, h, rfl⟩ | ⟨i, _, rfl⟩, rfl⟩ <;> rw [mem_links_lineStack]
  · cases b
    · have h0 := Pos.mod_pos ((target K κ X).inside _ h)
      simp only at h0
      have h1 : (i : ℕ) = (⟨i - 1, by omega⟩ : Fin t) + 1 := by simp; omega
      exact ⟨_, _, by rw [Pos.goal_val, Pos.goal_val]; simp; omega, cut_false h1⟩
    · exact ⟨_, _, by rw [Pos.goal_val, Pos.goal_val]; simp; omega, cut_true' ch i⟩
  · exact ⟨_, _, by rw [Pos.goal_val, Pos.goal_val]; simp; omega, block_eq i⟩

theorem target_loss (hK : 0 < K) (X : Finset (Fin t)) (ch : Fin t → Bool) :
    (links (lineStack (Pos.goal t) (sg K κ ch)) \ twL (sg K κ ch) (target K κ X).G).ncard ≤
      6 * (t / K + 1) := by
  have h1 : (links (lineStack (Pos.goal t) (sg K κ ch)) \ twL (sg K κ ch) (target K κ X).G).ncard ≤
      {a | Lost K κ a}.ncard := by
    refine card_rel (Set.toFinite _) (fun l a => ∃ b, (Pos.goal t b : ℕ) = Pos.goal t a + 1 ∧
      l = s((a, !sg K κ ch a), (b, sg K κ ch b))) ?_ ?_
    · rintro l ⟨h, h'⟩
      obtain ⟨a, b, hb, rfl⟩ := (mem_links_lineStack _ _ _).1 h
      refine ⟨a, ?_, b, hb, rfl⟩
      by_contra hl
      replace hl : ¬ Lost K κ a := hl
      simp only [Lost, not_or, not_and] at hl
      obtain ⟨l1, l2, l3⟩ := hl
      apply h'
      have cutmem : ∀ c : Ct t, (c.1 : ℕ) % K ≠ 0 → c ∈ (target K κ X).cutsIn ∨ c ∈ (target K κ X).glue :=
        fun c hc => by
          by_cases h : c ∈ glue K κ
          · exact .inr h
          · exact .inl ⟨hc, h⟩
      rw [Pos.goal_val, Pos.goal_val] at hb
      obtain ⟨i, k⟩ := a; obtain ⟨j, k'⟩ := b
      fin_cases k <;> fin_cases k' <;> simp at hb l1 l2 l3 <;> try omega
      · obtain rfl : j = i := Fin.ext (by omega)
        exact ⟨_, .inl ⟨(j, true), cutmem _ fun h => l1 (Nat.dvd_of_mod_eq_zero h), rfl⟩, cut_true' ch j⟩
      · obtain rfl : j = i := Fin.ext (by omega)
        exact ⟨_, .inr ⟨j, l2, rfl⟩, block_eq j⟩
      · have hj : (j : ℕ) = i + 1 := by omega
        exact ⟨_, .inl ⟨(j, false), cutmem _ fun h => l3 (hj ▸ Nat.dvd_of_mod_eq_zero h), rfl⟩,
          cut_false hj⟩
    · rintro l l' a _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      rw [(Pos.goal t).injective (Fin.ext (hb.trans hb'.symm))]
  have key : ∀ (k : Fin 3) (S : Set (Fin t)), {b : Lt t | b.2 = k ∧ b.1 ∈ S}.ncard ≤ S.ncard := fun k S =>
    card_rel (Set.toFinite _) (fun b i => b.1 = i) (fun b h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have k0 := (key 0 _).trans (Pos.card_V (t := t) hK)
  have k1 := (key 1 _).trans (card_broken (κ := κ) hK)
  have k2 := (key 2 _).trans (Pos.card_V' (t := t) hK)
  have e : {a : Lt t | Lost K κ a} = {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}} ∪
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K κ i}} ∪
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}) := rfl
  have h2 := Set.ncard_union_le {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}}
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K κ i}} ∪
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}})
  have h3 := Set.ncard_union_le {b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K κ i}}
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}
  rw [e] at h1
  omega

/-! ### Chopping -/

open Classical in
/-- the graph to be chopped: follow the arrow, but the left one of two facing `x_i`, `x_j` goes to `i + 1` -/
noncomputable def nxt (K : ℕ) {pos : Pos t} (κ : Kind pos) (i : Fin t) : Option (Fin t) :=
  if h : ∃ v : Fin t, (v : ℕ) = i + 1 ∧ ∃ j, Fc K κ i j then some h.choose else (ar K κ i).map Tg.owner

theorem nxt_left {i j v : Fin t} (h : Fc K κ i j) (hv : (v : ℕ) = i + 1) : nxt K κ i = some v := by
  have h' : ∃ v : Fin t, (v : ℕ) = i + 1 ∧ ∃ j, Fc K κ i j := ⟨v, hv, j, h⟩
  rw [nxt, dite_eq_left h', Option.some_inj]
  exact Fin.ext (h'.choose_spec.1.trans hv.symm)

theorem nxt_other {i : Fin t} (h : ∀ j, ¬ Fc K κ i j) : nxt K κ i = (ar K κ i).map Tg.owner := by
  rw [nxt, dite_eq_right]; rintro ⟨_, _, j, h'⟩; exact h j h'

theorem ar_inj {i i' : Fin t} {τ : Tg t} (h : ar K κ i = some τ) (h' : ar K κ i' = some τ) : i = i' :=
  (ar_iff.1 h).1.inj (ar_iff.1 h').1

theorem nxt_deg (v : Fin t) : (Finset.univ.filter fun u => nxt K κ u = some v).card ≤ 4 := by
  have key : ∀ k : Fin 4, {u : Fin t | (k = 0 ∧ (v : ℕ) = u + 1) ∨ (k = 1 ∧ ar K κ u = some (.x v)) ∨
      (k = 2 ∧ ar K κ u = some (.w (v, true))) ∨ (k = 3 ∧ ar K κ u = some (.w (v, false)))}.ncard ≤ 1 :=
    fun k => (Set.ncard_le_one (Set.toFinite _)).2 (by
      rintro a (⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩) b (⟨h', hb⟩ | ⟨h', hb⟩ | ⟨h', hb⟩ | ⟨h', hb⟩) <;>
        first
        | exact Fin.ext (by omega)
        | exact ar_inj ha hb)
  have h1 : {u | nxt K κ u = some v}.ncard ≤ (Set.univ : Set (Fin 4)).ncard :=
    card_rel (Set.toFinite _) (fun u k => (k = 0 ∧ (v : ℕ) = u + 1) ∨ (k = 1 ∧ ar K κ u = some (.x v)) ∨
      (k = 2 ∧ ar K κ u = some (.w (v, true))) ∨ (k = 3 ∧ ar K κ u = some (.w (v, false))))
      (fun u h => by
        by_cases hf : ∃ w : Fin t, (w : ℕ) = u + 1 ∧ ∃ j, Fc K κ u j
        · obtain ⟨w, hw, j, hj⟩ := hf
          have h : nxt K κ u = some v := h
          rw [nxt_left hj hw, Option.some_inj] at h
          exact ⟨0, trivial, .inl ⟨rfl, h ▸ hw⟩⟩
        · have h : nxt K κ u = some v := h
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

theorem lab_facing (hl : ∀ u, u ∉ X → ∀ w, nxt K κ u = some w → lab u = lab w) {i j : Fin t}
    (h : (target K κ X).Facing i j) : lab ((target K κ X).mid i) = lab i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h3 := tg_iff.1 h3; have h4 := tg_iff.1 h4
  exact (hl i h3.2.1 _ (nxt_left ⟨h1, h2, h3.1, h4.1⟩ (nextT_val h1))).symm

theorem lab_arrow (hl : ∀ u, u ∉ X → ∀ w, nxt K κ u = some w → lab u = lab w) {i : Fin t} {τ : Tg t}
    (h : (target K κ X).tg i = some τ) : lab τ.owner = lab i := by
  obtain ⟨h1, h2, h3⟩ := tg_iff.1 h
  by_cases hf : ∃ j, Fc K κ i j
  · -- the partner points back
    obtain ⟨j, hj⟩ := hf
    have hjX : j ∉ X := fun h => h3 j h hj
    have : ∀ k, ¬ Fc K κ j k := fun k hk => by
      have := hk.2.2.1.symm.trans hj.2.2.2; simp at this
    have h4 := hl j hjX i (by rw [nxt_other this, hj.2.2.2]; rfl)
    obtain rfl : τ = .w (j, false) := by simpa using h1.symm.trans hj.2.2.1
    exact h4
  · push Not at hf
    exact (hl i h2 _ (by rw [nxt_other hf, h1]; rfl)).symm

end Kind

/-- **The bound for a line of triples with dummies.** The signs `σ` are those of the target. -/
theorem kind_bound (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, 0 ≤ C ∧ ∀ (t : ℕ) (pos : Pos t) (κ : Kind pos),
    ∃ (σ : Lt t → Bool) (m : ℕ), SReach m (lineStack pos fun _ => false) (lineStack (Pos.goal t) σ) ∧
      (∀ i ∈ κ.rig, (i ∉ κ.idM → σ (i, 1) = false) ∧ (i ∉ κ.idP → σ (i, 2) = true)) ∧
      (m : ℚ) ≤ 4 * t - κ.dum.ncard - κ.idP.ncard - κ.idM.ncard + (Kind.Bad κ).ncard + ε * t + C := by
  obtain ⟨c, hc, h⟩ := Restart.glued_joining
  obtain ⟨K, hK⟩ := exists_nat_gt (60 * (1 + c) / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  have hKn : 0 < K := by exact_mod_cast hK0
  obtain ⟨D₁, hD₁⟩ := lay_input_plan K hKn
  obtain ⟨D₂, hD₂⟩ := target_plan K ((4 + 1) * K + 1) hKn
  obtain ⟨C₀, hC₀, hn⟩ := h (max 4 (2 * ((4 + 1) * K + 1))) (max D₁ D₂) (ε / 9) (by positivity)
  refine ⟨60 * (1 + c) + C₀, by positivity, fun t pos κ => ?_⟩
  obtain ⟨X, lab, hX, hl, hs⟩ := chop 4 K (Kind.nxt K κ) Kind.nxt_deg
  rw [Fintype.card_fin] at hX
  obtain ⟨opsP, p1, p2⟩ := hD₁ t (Kind.input K κ X)
  obtain ⟨ch, opsQ, hch, q1, q2⟩ := hD₂ t (Kind.target K κ X) lab (fun i τ => Kind.lab_arrow hl)
    (fun i j => Kind.lab_facing hl) hs
  have q1 := q1.tw (Kind.sg K κ ch)
  rw [Kind.twL_F, Kind.twL_E hch] at q1
  rw [Kind.input_F] at p1
  have l1 := Kind.input_loss (κ := κ) hKn X
  have l2 := Kind.target_loss (κ := κ) hKn X ch
  have card : Fintype.card (Lt t) = 3 * t := by simp; ring
  obtain ⟨m, hm, hb⟩ := hn _ (Lt t) (lineStack pos fun _ => false) (lineStack (Pos.goal t) (Kind.sg K κ ch)) _ _ _ _ _ _ _
    (26 * (t / K + 1) + 2 * X.card) rfl
    (lineStack_full _ _) (lineStack_full _ _) (Kind.input_links X) (Kind.target_links X ch) l1 (l2.trans (by omega))
    Kind.disjoint_EF p1 q1 (p2.mono (le_max_left _ _) (le_max_left _ _))
    ((q2.tw _).mono (le_max_right _ _) (le_max_right _ _))
  refine ⟨_, m, hm, fun i hi => ⟨fun h => Kind.sg_y (fun h' => h'.2.2 hi) h, fun h => Kind.sg_z (fun h' => h'.2.2 hi) h⟩,
    hb.trans ?_⟩
  have e1 := Kind.card_EF (K := K) (κ := κ) X
  have e2 := Kind.card_arrows (κ := κ) hKn X
  have e3 := Kind.card_broken (κ := κ) hKn
  have e5 := Kind.card_glued (κ := κ) hKn
  have e4 : 2 * t + κ.dum.ncard + κ.idP.ncard + κ.idM.ncard ≤ (Kind.input K κ X).E.ncard + (Kind.AR K κ X).ncard +
    2 * (Kind.GLk K κ).ncard + (Kind.Bad κ).ncard + (35 * (t / K + 1) + 2 * X.card) := by omega
  have e4 : (2 * t + κ.dum.ncard + κ.idP.ncard + κ.idM.ncard : ℚ) ≤ (Kind.input K κ X).E.ncard + (Kind.AR K κ X).ncard +
    2 * (Kind.GLk K κ).ncard + (Kind.Bad κ).ncard + (35 * ((t / K : ℕ) + 1) + 2 * X.card) := by exact_mod_cast e4
  rw [card]
  push_cast
  have f1 : ((t / K : ℕ) : ℚ) ≤ t / K := Nat.cast_div_le
  have f2 : (X.card : ℚ) ≤ 2 * (t / K) := by
    have : (K * X.card : ℚ) ≤ 2 * t := by exact_mod_cast hX
    rw [← mul_div_assoc, le_div_iff₀ hK0]; linarith
  have f3 : (60 * (1 + c)) * (t / K : ℚ) ≤ ε * t := by
    rw [div_lt_iff₀ hε] at hK
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    have : (0 : ℚ) ≤ t := t.cast_nonneg
    nlinarith
  set q := ((t / K : ℕ) : ℚ)
  set x := (X.card : ℚ)
  set r := (t / K : ℚ)
  have hx : 0 ≤ x := by positivity
  have hq : 0 ≤ q := by positivity
  have hq' : q ≤ r := f1
  have g1 : c * (26 * (q + 1) + 2 * x + 1) ≤ c * (30 * r + 27) := mul_le_mul_of_nonneg_left (by linarith) hc
  have g2 : 0 ≤ c * r := mul_nonneg hc (hq.trans hq')
  nlinarith [mul_nonneg hc hq]

end Pancake.FT
