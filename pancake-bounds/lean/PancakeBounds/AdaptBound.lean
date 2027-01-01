import PancakeBounds.AdaptWin
import PancakeBounds.BatchingProof

/-!
# The plan theorem

`plan_theorem`: a layout divides the target line into kept singles and blocks. If between two kept singles there is a block (up to few exceptions),
no block is crossed, and every operation can be carried out in every state of the others, then the stack is sorted with
`2 n - (kept links inside blocks) - (kept singles)` flips, that is `n` plus the number of blocks, up to `ε n` and a constant.
-/

namespace Pancake.FT.Adapt
open Pancake.Rows Long

/-- few numbers are multiples of `K` -/
theorem card_mod {n K : ℕ} (S : Set (Fin n)) (f : Fin n → ℕ) (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hb : ∀ a ∈ S, f a ≤ n ∧ f a % K = 0) : S.ncard ≤ n / K + 1 := by
  have h1 : S.ncard ≤ (Finset.range (n / K + 1) : Set ℕ).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun a => f a / K) (fun a ha => ?_) (fun a ha b hb' h => ?_) (Finset.finite_toSet _)
    · simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (hb a ha).1)
    · refine hf a ha b hb' ?_
      have h1 := Nat.div_add_mod (f a) K; have h2 := Nat.div_add_mod (f b) K
      rw [(hb a ha).2] at h1; rw [(hb b hb').2] at h2
      have h : f a / K = f b / K := h
      rw [h] at h1; omega
  rwa [Set.ncard_coe_finset, Finset.card_range] at h1

theorem card_not_in {n K : ℕ} : {z : Fin n | ¬ In K z}.ncard ≤ 3 * (n / K + 1) + 1 := by
  have h1 : {z : Fin n | ¬ In K z} ⊆ ({z | (z : ℕ) % K = 0} ∪ {z | ((z : ℕ) + 1) % K = 0}) ∪
      ({z | 1 ≤ (z : ℕ) ∧ ((z : ℕ) - 1) % K = 0} ∪ {z | (z : ℕ) + 1 = n}) := by
    intro z hz
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at h hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have h5 : 1 ≤ (z : ℕ) := by
      by_contra h5
      exact h1 (by rw [show (z : ℕ) = 0 by omega]; exact Nat.zero_mod K)
    exact hz ⟨h3 h5, h1, h2, h5, by have := z.2; omega⟩
  have h2 := card_mod {z : Fin n | (z : ℕ) % K = 0} (fun z => z) (fun a _ b _ h => Fin.ext h) fun a ha => ⟨a.2.le, ha⟩
  have h3 := card_mod {z : Fin n | ((z : ℕ) + 1) % K = 0} (fun z => z + 1) (fun a _ b _ h => Fin.ext (by simpa using h)) fun a ha => ⟨a.2, ha⟩
  have h4 := card_mod {z : Fin n | 1 ≤ (z : ℕ) ∧ ((z : ℕ) - 1) % K = 0} (fun z => z - 1)
    (fun a ha b hb h => Fin.ext (by have h1 := ha.1; have h2 := hb.1; omega)) fun a ha => ⟨by have := a.2; omega, ha.2⟩
  have h5 : {z : Fin n | (z : ℕ) + 1 = n}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => Fin.ext (by have h1 : (a : ℕ) + 1 = n := ha; have h2 : (b : ℕ) + 1 = n := hb; omega)
  have h6 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h7 := Set.ncard_union_le ({z : Fin n | (z : ℕ) % K = 0} ∪ {z | ((z : ℕ) + 1) % K = 0})
    ({z | 1 ≤ (z : ℕ) ∧ ((z : ℕ) - 1) % K = 0} ∪ {z | (z : ℕ) + 1 = n})
  have h8 := Set.ncard_union_le {z : Fin n | (z : ℕ) % K = 0} {z | ((z : ℕ) + 1) % K = 0}
  have h9 := Set.ncard_union_le {z : Fin n | 1 ≤ (z : ℕ) ∧ ((z : ℕ) - 1) % K = 0} {z | (z : ℕ) + 1 = n}
  omega

variable {n K N : ℕ} {d : Line (Fin n) n K}
namespace Lay
variable (L : Lay d N)

/-- What is asked of a layout for the plan theorem. -/
structure Fair (Df : ℕ) : Prop where
  all : ∀ a, (d.pos a : ℕ) + 1 < n → a ∈ d.kept
  next : ∀ x ∈ L.gl, (x : ℕ) + 1 < n
  /-- between two kept singles there is a block, with few exceptions -/
  alt : {a : Fin n | ¬ L.Bl a ∧ ∃ b : Fin n, (b : ℕ) = a + 1 ∧ ¬ L.Bl b}.ncard ≤ Df
  /-- no block is crossed -/
  free : ∀ a b : Fin n, ¬ L.Bl a → ¬ L.Bl b → a < b → (∀ x : Fin n, a < x → (x : ℕ) + 1 < b → x ∈ L.gl) →
    a ∈ d.kept → b ∈ d.kept → (d.nx a : ℕ) + 1 = b → (d.nx b : ℕ) ≠ a + 1

/-- the operations that meet a wall -/
def dead (K' : ℕ) : Set (Fin N) := {i | (∃ a, L.Bl a ∧ L.own a = i ∧ ((d.pos a : ℕ) + 1) % K' = 0) ∨
  ∃ x ∈ L.gl, L.own x = i ∧ ((x : ℕ) + 1) % K' = 0}
/-- their letters -/
def deadL (K' : ℕ) : Set (Fin n) := {a | L.Bl a ∧ L.own a ∈ L.dead K'}
/-- a letter of a block that is made -/
def Liv (K' : ℕ) (a : Fin n) : Prop := L.Bl a ∧ L.own a ∉ L.dead K'
/-- a kept single that can be used -/
def Ok (K' : ℕ) (a : Fin n) : Prop := (In K' a ∧ In K' (d.nx a)) ∧ (∀ x : Fin n, (a : ℕ) = x + 1 → L.Liv K' x) ∧
  (∀ y : Fin n, (y : ℕ) = a + 1 → L.Liv K' y) ∧ (¬ L.Liv K' (d.nx a) → ∀ x : Fin n, (d.nx a : ℕ) = x + 1 → L.Liv K' x)
def WW (K' : ℕ) : Set (Fin n) := {a | a ∈ d.kept ∧ ¬ L.Bl a ∧ ¬ L.Ok K' a}

variable {L}

theorem dead_ok {K' : ℕ} : ∀ a, L.Bl a → L.own a ∉ L.dead K' → ((d.pos a : ℕ) + 1) % K' ≠ 0 :=
  fun a h1 h2 h3 => h2 (.inl ⟨a, h1, rfl, h3⟩)

/-- the layout with walls -/
def wall (L : Lay d N) (K' : ℕ) := L.red K' (L.dead K') (L.WW K') dead_ok

theorem wall_Bl {K' : ℕ} {a : Fin n} : (L.wall K').Bl a ↔ L.Liv K' a := red_Bl

theorem wall_fit {Df K' : ℕ} (hL : L.Fair Df) : (L.wall K').Fit := by
  have key : ∀ {a}, ¬ (L.wall K').Bl a → a ∈ (down d K' (L.stay (L.dead K') (L.WW K'))).kept → a ∈ d.kept ∧ ¬ L.Bl a ∧ L.Ok K' a := by
    intro a h1 h2
    obtain ⟨h3, h4, h5, -⟩ := (red_kept_single (h := dead_ok) h1).1 h2
    exact ⟨h3, h4, by by_contra h6; exact h5 ⟨h3, h4, h6⟩⟩
  refine ⟨fun x hx h => hx.2 (.inr ⟨x, hx.1, rfl, h⟩), fun x hx => hL.next x hx.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h1 h2 h3 h4 h5 h6
    exact hL.free a b (key h1 h5).2.1 (key h2 h6).2.1 h3 (fun x h7 h8 => (h4 x h7 h8).1) (key h1 h5).1 (key h2 h6).1
  · exact fun a h1 h2 => (key h2 h1).2.2.1
  · exact fun a h1 h2 x hx => wall_Bl.2 ((key h2 h1).2.2.2.1 x hx)
  · exact fun a h1 h2 x hx => wall_Bl.2 ((key h2 h1).2.2.2.2.1 x hx)
  · intro a h1 h2 h3 x hx
    exact wall_Bl.2 ((key h2 h1).2.2.2.2.2 (fun h => h3 (wall_Bl.2 h)) x hx)

/-! ### Counting what is lost -/

open Classical in
theorem card_deadL {B K' : ℕ} (hL : ∀ x ∈ L.gl, (x : ℕ) + 1 < n)
    (hB : ∀ i, (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card ≤ B) : (L.deadL K').ncard ≤ 2 * (n / K' + 1) * B := by
  have h1 := card_mod {a : Fin n | L.Bl a ∧ ((d.pos a : ℕ) + 1) % K' = 0} (fun a => d.pos a + 1)
    (fun a _ b _ h => d.pos_inj (by simpa using h)) fun a ha => ⟨(d.pos a).2, ha.2⟩
  have h2 := card_mod {x : Fin n | x ∈ L.gl ∧ ((x : ℕ) + 1) % K' = 0} (fun a => a + 1)
    (fun a _ b _ h => Fin.ext (by simpa using h)) fun a ha => ⟨(hL a ha.1).le, ha.2⟩
  have h3 : (L.dead K').ncard ≤ 2 * (n / K' + 1) := by
    have h4 : L.dead K' ⊆ L.own '' {a : Fin n | L.Bl a ∧ ((d.pos a : ℕ) + 1) % K' = 0} ∪ L.own '' {x : Fin n | x ∈ L.gl ∧ ((x : ℕ) + 1) % K' = 0} := by
      rintro i (⟨a, h4, h5, h6⟩ | ⟨x, h4, h5, h6⟩)
      · exact .inl ⟨a, ⟨h4, h6⟩, h5⟩
      · exact .inr ⟨x, ⟨h4, h6⟩, h5⟩
    have h5 := (Set.ncard_le_ncard h4 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h6 := Set.ncard_image_le (f := L.own) (Set.toFinite {a : Fin n | L.Bl a ∧ ((d.pos a : ℕ) + 1) % K' = 0})
    have h7 := Set.ncard_image_le (f := L.own) (Set.toFinite {x : Fin n | x ∈ L.gl ∧ ((x : ℕ) + 1) % K' = 0})
    omega
  let D : Finset (Fin N) := (L.dead K').toFinite.toFinset
  have h4 : (L.deadL K').ncard ≤ (D.biUnion fun i => Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) (Finset.finite_toSet _)
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨L.own a, by simpa [D] using ha.2, ha.1, rfl⟩
  refine h4.trans ((Finset.card_biUnion_le_card_mul _ _ B fun i _ => hB i).trans (Nat.mul_le_mul_right _ ?_))
  rw [← Set.ncard_eq_toFinset_card]; exact h3

theorem card_WW {Df K' : ℕ} (hL : L.Fair Df) :
    (L.WW K').ncard ≤ 2 * (3 * (n / K' + 1) + 1) + 3 * Df + 4 * (L.deadL K').ncard := by
  have h0 := card_not_in (n := n) (K := K')
  set A1 := {a : Fin n | ¬ In K' a}
  set A2 := {a : Fin n | a ∈ d.kept ∧ ¬ In K' (d.nx a)}
  set Z := {a : Fin n | ¬ L.Bl a ∧ ∃ b : Fin n, (b : ℕ) = a + 1 ∧ ¬ L.Bl b} with hZ
  set A3 := {a : Fin n | ∃ x ∈ Z, (a : ℕ) = x + 1}
  set A4 := {a : Fin n | ∃ x ∈ L.deadL K', (a : ℕ) = x + 1}
  set A5 := {a : Fin n | ∃ y ∈ L.deadL K', (y : ℕ) = a + 1}
  set A6 := {a : Fin n | a ∈ d.kept ∧ d.nx a ∈ L.deadL K'}
  set A7 := {a : Fin n | a ∈ d.kept ∧ ∃ x ∈ L.deadL K', (d.nx a : ℕ) = x + 1}
  set A8 := {a : Fin n | a ∈ d.kept ∧ ∃ x ∈ Z, (d.nx a : ℕ) = x + 1}
  have nl : ∀ {x}, ¬ L.Liv K' x → ¬ L.Bl x ∨ x ∈ L.deadL K' := fun {x} h => by
    by_cases h1 : L.Bl x
    · right; exact ⟨h1, by by_contra h2; exact h ⟨h1, h2⟩⟩
    · exact .inl h1
  have hsub : L.WW K' ⊆ ((A1 ∪ A2) ∪ (Z ∪ A3)) ∪ ((A4 ∪ A5) ∪ ((A6 ∪ A7) ∪ A8)) := by
    rintro a ⟨h1, h2, h3⟩
    by_contra h4
    simp only [Set.mem_union, not_or] at h4
    obtain ⟨⟨⟨a1, a2⟩, a0, a3⟩, ⟨a4, a5⟩, ⟨a6, a7⟩, a8⟩ := h4
    refine h3 ⟨⟨by by_contra h; exact a1 h, by by_contra h; exact a2 ⟨h1, h⟩⟩, fun x hx => ?_, fun y hy => ?_, fun hu x hx => ?_⟩
    · by_contra h
      rcases nl h with h | h
      · exact a3 ⟨x, ⟨h, a, hx, h2⟩, hx⟩
      · exact a4 ⟨x, h, hx⟩
    · by_contra h
      rcases nl h with h | h
      · exact a0 ⟨h2, y, hy, h⟩
      · exact a5 ⟨y, h, hy⟩
    · by_contra h
      rcases nl hu with hu | hu
      · rcases nl h with h | h
        · exact a8 ⟨h1, x, ⟨h, _, hx, hu⟩, hx⟩
        · exact a7 ⟨h1, x, h, hx⟩
      · exact a6 ⟨h1, hu⟩
  -- each of these sets is mapped into a small one
  have mp : ∀ (A B : Set (Fin n)) (f : Fin n → Fin n), (∀ a ∈ A, f a ∈ B) → (∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b) → A.ncard ≤ B.ncard :=
    fun A B f h1 h2 => Set.ncard_le_ncard_of_injOn f h1 h2 (Set.toFinite _)
  have rel : ∀ (A B : Set (Fin n)) (R : Fin n → Fin n → Prop), (∀ a ∈ A, ∃ b ∈ B, R a b) →
      (∀ a ∈ A, ∀ a' ∈ A, ∀ b, R a b → R a' b → a = a') → A.ncard ≤ B.ncard := by
    intro A B R h1 h2
    choose! f hf using h1
    exact mp A B f (fun a ha => (hf a ha).1) fun a ha b hb h => h2 a ha b hb _ (hf a ha).2 (h ▸ (hf b hb).2)
  have inj : ∀ {a b : Fin n}, a ∈ d.kept → b ∈ d.kept → (d.nx a : ℕ) = d.nx b → a = b := fun ha hb h => nx_inj ha hb (Fin.ext h)
  have c2 : A2.ncard ≤ A1.ncard := mp _ _ d.nx (fun a ha => ha.2) fun a ha b hb h => nx_inj ha.1 hb.1 h
  have c3 : A3.ncard ≤ Z.ncard := rel _ _ (fun a x => (a : ℕ) = x + 1) (fun a ⟨x, hx, h⟩ => ⟨x, hx, h⟩) fun a _ b _ x h h' => Fin.ext (by omega)
  have c4 : A4.ncard ≤ (L.deadL K').ncard := rel _ _ (fun a x => (a : ℕ) = x + 1) (fun a ⟨x, hx, h⟩ => ⟨x, hx, h⟩) fun a _ b _ x h h' => Fin.ext (by omega)
  have c5 : A5.ncard ≤ (L.deadL K').ncard := rel _ _ (fun a x => (x : ℕ) = a + 1) (fun a ⟨x, hx, h⟩ => ⟨x, hx, h⟩) fun a _ b _ x h h' => Fin.ext (by omega)
  have c6 : A6.ncard ≤ (L.deadL K').ncard := mp _ _ d.nx (fun a ha => ha.2) fun a ha b hb h => nx_inj ha.1 hb.1 h
  have c7 : A7.ncard ≤ (L.deadL K').ncard := rel _ _ (fun a x => (d.nx a : ℕ) = x + 1) (fun a ⟨_, x, hx, h⟩ => ⟨x, hx, h⟩)
    fun a ha b hb x h h' => inj ha.1 hb.1 (by omega)
  have c8 : A8.ncard ≤ Z.ncard := rel _ _ (fun a x => (d.nx a : ℕ) = x + 1) (fun a ⟨_, x, hx, h⟩ => ⟨x, hx, h⟩)
    fun a ha b hb x h h' => inj ha.1 hb.1 (by omega)
  have cZ : Z.ncard ≤ Df := hL.alt
  have u0 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have u1 := Set.ncard_union_le ((A1 ∪ A2) ∪ (Z ∪ A3)) ((A4 ∪ A5) ∪ ((A6 ∪ A7) ∪ A8))
  have u2 := Set.ncard_union_le (A1 ∪ A2) (Z ∪ A3)
  have u3 := Set.ncard_union_le (A4 ∪ A5) ((A6 ∪ A7) ∪ A8)
  have u4 := Set.ncard_union_le A1 A2
  have u5 := Set.ncard_union_le Z A3
  have u6 := Set.ncard_union_le A4 A5
  have u7 := Set.ncard_union_le (A6 ∪ A7) A8
  have u8 := Set.ncard_union_le A6 A7
  omega

/-- the letters whose links below are lost in the first half -/
def lose (L : Lay d N) (K' : ℕ) (X : Set (Fin n)) : Set (Fin n) :=
  (L.deadL K' ∪ L.WW K') ∪ ({a | ((d.pos a : ℕ) + 1) % K' = 0} ∪ (L.wall K').lost X)

theorem card_lose {Df K' : ℕ} (hL : L.Fair Df) (X : Finset (Fin n)) :
    (L.lose K' X).ncard ≤ 7 * (n / K' + 1) + 2 + 3 * Df + 5 * (L.deadL K').ncard + 2 * X.card := by
  have h1 := card_mod {a : Fin n | ((d.pos a : ℕ) + 1) % K' = 0} (fun a => d.pos a + 1)
    (fun a _ b _ h => d.pos_inj (by simpa using h)) fun a ha => ⟨(d.pos a).2, ha⟩
  have h2 := lost_card (L := L.wall K') (X := X)
  have h3 := card_WW (K' := K') hL
  have u1 := Set.ncard_union_le (L.deadL K' ∪ L.WW K') ({a | ((d.pos a : ℕ) + 1) % K' = 0} ∪ (L.wall K').lost X)
  have u2 := Set.ncard_union_le (L.deadL K') (L.WW K')
  have u3 := Set.ncard_union_le {a | ((d.pos a : ℕ) + 1) % K' = 0} ((L.wall K').lost (X : Set (Fin n)))
  rw [lose]; omega

/-- the layout of the plan: walls, and few contacts given up -/
def fin (L : Lay d N) (K' : ℕ) (X : Set (Fin n)) := (L.wall K').less X fun a ha _ => ((L.wall K').kept a ha).2.2

variable {K' : ℕ} {X : Finset (Fin n)}

theorem fin_Bl {a : Fin n} : (L.fin K' X).Bl a ↔ L.Liv K' a := less_Bl.trans wall_Bl

theorem fin_kept {a : Fin n} (h1 : a ∈ d.kept) (h2 : a ∉ L.lose K' X) :
    a ∈ (down (down d K' (L.stay (L.dead K') (L.WW K'))) K' ((L.wall K').stay ∅ ((L.wall K').lost X))).kept := by
  simp only [lose, Set.mem_union, not_or] at h2
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h2
  refine ⟨⟨h1, ?_, h5⟩, ?_, h5⟩
  · by_cases h7 : L.Bl a
    · exact .inl ⟨h7, fun h8 => h3 ⟨h7, h8⟩⟩
    · exact .inr ⟨h7, h4⟩
  · by_cases h7 : (L.wall K').Bl a
    · exact .inl ⟨h7, by simp⟩
    · exact .inr ⟨h7, h6⟩

theorem fin_loss {Df : ℕ} (hL : L.Fair Df) :
    (links (lineStack d.pos fun _ => false) \ (down (down d K' (L.stay (L.dead K') (L.WW K'))) K' ((L.wall K').stay ∅ ((L.wall K').lost X))).G).ncard ≤
      (L.lose K' X).ncard := by
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_image_le (f := d.lk) (Set.toFinite (L.lose K' X)))
  rintro l ⟨h1, h2⟩
  obtain ⟨a, b, h3, rfl⟩ := (mem_links_lineStack _ _ _).1 h1
  have h4 : s((a, !false), (b, false)) = d.lk a := by rw [Line.lk, d.nx_eq h3]; rfl
  rw [h4] at h2 ⊢
  refine ⟨a, ?_, rfl⟩
  by_contra h5
  exact h2 ⟨a, fin_kept (hL.all a (by rw [← h3]; exact (d.pos b).2)) h5, rfl⟩

theorem fin_loss2 {Df : ℕ} (hL : L.Fair Df) (τ : Fin n → Bool) :
    (links (lineStack (Equiv.refl (Fin n)) τ) \ (L.fin K' X).GQ τ).ncard ≤ 2 * (n / K' + 1) + Df + 2 * (L.deadL K').ncard := by
  set Z := {a : Fin n | ¬ L.Bl a ∧ ∃ b : Fin n, (b : ℕ) = a + 1 ∧ ¬ L.Bl b} with hZ
  set A5 := {a : Fin n | ∃ y ∈ L.deadL K', (y : ℕ) = a + 1}
  let T := ({a : Fin n | (a : ℕ) % K' = 0} ∪ {a | ((a : ℕ) + 1) % K' = 0}) ∪ (Z ∪ (L.deadL K' ∪ A5))
  let g : Fin n → Sym2 (End (Fin n)) := fun a => s((a, !τ a), (nextT a, τ (nextT a)))
  have h1 : links (lineStack (Equiv.refl (Fin n)) τ) \ (L.fin K' X).GQ τ ⊆ g '' T := by
    rintro l ⟨h1, h2⟩
    obtain ⟨a, b, h3, rfl⟩ := (mem_links_lineStack _ _ _).1 h1
    have h3 : (b : ℕ) = a + 1 := h3
    refine ⟨a, ?_, by simp only [g, nextT_eq h3]⟩
    by_contra h4
    simp only [T, Set.mem_union, not_or] at h4
    obtain ⟨⟨h5, h6⟩, h7, h8, h9⟩ := h4
    refine h2 (GQ_of h3 h5 (by rw [h3]; exact h6) ?_)
    rw [fin_Bl, fin_Bl]
    by_contra h10
    rw [not_or] at h10
    have nl : ∀ {x}, ¬ L.Liv K' x → ¬ L.Bl x ∨ x ∈ L.deadL K' := fun {x} h => by
      by_cases h1 : L.Bl x
      · right; exact ⟨h1, by by_contra h2; exact h ⟨h1, h2⟩⟩
      · exact .inl h1
    have h11 := (nl h10.1).resolve_right h8
    have h12 := (nl h10.2).resolve_right fun h => h9 ⟨b, h, h3⟩
    exact h7 ⟨h11, b, h3, h12⟩
  have c1 := card_mod {a : Fin n | (a : ℕ) % K' = 0} (fun z => z) (fun a _ b _ h => Fin.ext h) fun a ha => ⟨a.2.le, ha⟩
  have c2 := card_mod {a : Fin n | ((a : ℕ) + 1) % K' = 0} (fun z => z + 1) (fun a _ b _ h => Fin.ext (by simpa using h)) fun a ha => ⟨a.2, ha⟩
  have c5 : A5.ncard ≤ (L.deadL K').ncard := by
    choose! f hf using fun a (ha : a ∈ A5) => ha
    exact Set.ncard_le_ncard_of_injOn f (fun a ha => (hf a ha).1) (fun a ha b hb h => Fin.ext (by
      have h1 := (hf a ha).2; have h2 := (hf b hb).2; rw [h] at h1; omega)) (Set.toFinite _)
  have cZ : Z.ncard ≤ Df := hL.alt
  have u0 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite T))
  have u1 := Set.ncard_union_le ({a : Fin n | (a : ℕ) % K' = 0} ∪ {a | ((a : ℕ) + 1) % K' = 0}) (Z ∪ (L.deadL K' ∪ A5))
  have u2 := Set.ncard_union_le {a : Fin n | (a : ℕ) % K' = 0} {a | ((a : ℕ) + 1) % K' = 0}
  have u3 := Set.ncard_union_le Z (L.deadL K' ∪ A5)
  have u4 := Set.ncard_union_le (L.deadL K') A5
  have u5 : T.ncard = (({a : Fin n | (a : ℕ) % K' = 0} ∪ {a | ((a : ℕ) + 1) % K' = 0}) ∪ (Z ∪ (L.deadL K' ∪ A5))).ncard := rfl
  omega

theorem fin_gl : L.gl.ncard ≤ (L.fin K' X).gl.ncard + (L.deadL K').ncard := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  intro x hx
  by_cases h1 : L.own x ∈ L.dead K'
  · exact .inr ⟨.inl hx, h1⟩
  · exact .inl ⟨⟨hx, h1⟩, by simp⟩

theorem fin_F {Df : ℕ} (hL : L.Fair Df) : {a : Fin n | ¬ L.Bl a}.ncard ≤ (L.fin K' X).F.ncard + (L.lose K' X).ncard + 1 := by
  have h0 : {a : Fin n | (d.pos a : ℕ) + 1 = n}.ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).2 fun a ha b hb => d.pos_inj (by
      have h1 : (d.pos a : ℕ) + 1 = n := ha; have h2 : (d.pos b : ℕ) + 1 = n := hb; omega)
  have h1 : d.lk '' ({a : Fin n | ¬ L.Bl a} \ (L.lose K' X ∪ {a | (d.pos a : ℕ) + 1 = n})) ⊆ (L.fin K' X).F := by
    rintro _ ⟨a, ⟨h1, h2⟩, rfl⟩
    rw [Set.mem_union, not_or] at h2
    have h3 : a ∈ d.kept := hL.all a (by have h4 : (d.pos a : ℕ) + 1 ≠ n := h2.2; have := (d.pos a).2; omega)
    exact ⟨a, fin_kept h3 h2.1, fun h4 => h1 (fin_Bl.1 h4).1, rfl⟩
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Set.ncard_image_of_injective _ fun a b h => d.lk_inj h] at h2
  have h3 := Set.ncard_le_ncard_sdiff_add_ncard {a : Fin n | ¬ L.Bl a} (L.lose K' X ∪ {a | (d.pos a : ℕ) + 1 = n}) (Set.toFinite _)
  have h4 := Set.ncard_union_le (L.lose K' X) {a | (d.pos a : ℕ) + 1 = n}
  omega

theorem count_aux {c ε B q D S x g G f z Df n K : ℚ} (hc : 0 ≤ c) (hKq : 0 < K) (hn : 0 ≤ n) (hB0 : 0 ≤ B) (hq0 : 0 ≤ q) (hDf : 0 ≤ Df)
    (hε : 0 < ε) (hK : (1 + c) * (14 * B + 13) / (ε / 2) < K) (hq : q ≤ n / K + 1) (a1 : D ≤ 2 * q * B)
    (a2 : S ≤ 7 * q + 2 + 3 * Df + 5 * D + 2 * x) (a3 : x ≤ 2 * q) (a4 : G ≤ g + D) (a5 : z ≤ f + S + 1) :
    2 * n - g - f + c * (S + (2 * q + Df + 2 * D) + 1) + ε / 2 * n ≤ 2 * n - G - z + (1 + c) * (14 * B + 20) * (Df + 1) + ε * n := by
  obtain ⟨T, hT⟩ : ∃ T : ℚ, T = 13 * q + 3 + 4 * Df + 14 * (q * B) := ⟨_, rfl⟩
  have b0 := mul_nonneg hq0 hB0
  have b1 : D + S + 1 ≤ T := by rw [hT]; linarith
  have b2 : S + (2 * q + Df + 2 * D) + 1 ≤ T := by rw [hT]; linarith
  have b3 : c * (S + (2 * q + Df + 2 * D) + 1) ≤ c * T := mul_le_mul_of_nonneg_left b2 hc
  have b4 : T ≤ (14 * B + 13) * (n / K) + (14 * B + 16 + 4 * Df) := by
    have h1 : q * (14 * B + 13) ≤ (n / K + 1) * (14 * B + 13) := mul_le_mul_of_nonneg_right hq (by positivity)
    rw [hT]; linarith
  have b5 : (1 + c) * (14 * B + 13) * (n / K) ≤ ε / 2 * n := by
    rw [div_lt_iff₀ (by positivity)] at hK
    rw [← mul_div_assoc, div_le_iff₀ hKq]
    have := mul_le_mul_of_nonneg_right hK.le hn
    linarith
  have b6 : (1 + c) * T ≤ (1 + c) * ((14 * B + 13) * (n / K) + (14 * B + 16 + 4 * Df)) := mul_le_mul_of_nonneg_left b4 (by positivity)
  have b7 : (1 + c) * (14 * B + 16 + 4 * Df) ≤ (1 + c) * (14 * B + 20) * (Df + 1) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_nonneg hB0 hDf
    linarith
  linarith

open Classical in
/-- **The plan theorem.** `L.gl` are the letters that stay together with the next one, so `2 n - |gl| - (number of kept singles)` is `n` plus
the number of blocks. -/
theorem plan_theorem (B : ℕ) : ∃ C : ℚ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ n₀ : ℕ, ∀ (n N K Df : ℕ) (d : Line (Fin n) n K) (L : Lay d N),
    n₀ ≤ n → N ≤ n → L.Fair Df → L.Poss → (∀ i, (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card ≤ B) →
    ∃ m : ℕ, Reach m (List.ofFn d.pos.symm) (List.finRange n) ∧
      (m : ℚ) ≤ 2 * n - L.gl.ncard - {a | ¬ L.Bl a}.ncard + C * (Df + 1) + ε * n := by
  obtain ⟨c, hc, hw⟩ := win_bound batching
  refine ⟨(1 + c) * (14 * B + 20), by positivity, fun ε hε => ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((1 + c) * (14 * B + 13) / (ε / 2))
  have hKq : (0 : ℚ) < K₀ := lt_of_le_of_lt (by positivity) hK₀
  have hK : 0 < K₀ := by exact_mod_cast hKq
  obtain ⟨n₀, hn₀⟩ := hw B ((4 + 1) * K₀ + 1) K₀ (ε / 2) hK (by positivity)
  refine ⟨n₀, fun n N K Df d L hn hN hL hP hB => ?_⟩
  have hF₁ : (L.wall K₀).Fit := wall_fit hL
  obtain ⟨X, lab, hX, hl, hs⟩ := chop 4 K₀ (L.wall K₀).nxt (nxt_deg hF₁)
  rw [Fintype.card_fin] at hX
  have hF₂ : (L.fin K₀ X).Fit := less_fit hF₁
  have hP₁ : (L.wall K₀).Poss := Poss.red hP
  have hP₂ : (L.fin K₀ X).Poss := Poss.red (h := fun a ha _ => ((L.wall K₀).kept a ha).2.2) hP₁
  have hB₂ : ∀ i, (Finset.univ.filter fun a => (L.fin K₀ X).Bl a ∧ (L.fin K₀ X).own a = i).card ≤ B := fun i => by
    refine (Finset.card_le_card fun a ha => ?_).trans (hB i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨(fin_Bl.1 ha.1).1, ha.2⟩
  have e0 : (L.deadL K₀).ncard ≤ 2 * (n / K₀ + 1) * B := card_deadL hL.next hB
  have e1 := card_lose (K' := K₀) hL X
  have e2 := fin_gl (L := L) (K' := K₀) (X := X)
  have e3 := fin_F (K' := K₀) (X := X) hL
  have e4 := fin_loss (K' := K₀) (X := X) hL
  have e5 := fin_loss2 (K' := K₀) (X := X) hL
  have hXc : X.card ≤ 2 * (n / K₀ + 1) := by
    have h1 : K₀ * X.card ≤ K₀ * (2 * (n / K₀ + 1)) := by
      have h2 := Nat.div_add_mod n K₀; have h3 := Nat.mod_lt n hK
      calc K₀ * X.card ≤ 2 * n := hX
        _ ≤ K₀ * (2 * (n / K₀ + 1)) := by rw [show K₀ * (2 * (n / K₀ + 1)) = 2 * (K₀ * (n / K₀)) + 2 * K₀ by ring]; omega
    exact Nat.le_of_mul_le_mul_left h1 hK
  have hq : ((n / K₀ + 1 : ℕ) : ℚ) ≤ n / K₀ + 1 := by push_cast; exact add_le_add_left (Nat.cast_div_le) 1
  set q := n / K₀ + 1
  set D := (L.deadL K₀).ncard
  set S := (L.lose K₀ X).ncard
  obtain ⟨m, τ, hr, hm⟩ := hn₀ n N ((L.lose K₀ X).ncard + (2 * q + Df + 2 * D)) _ (L.fin K₀ X) hF₂ lab hn hN hP₂ hB₂
    (fun i τ => lab_arrow hF₁ hl) (fun i j => lab_facing hF₁ hl) hs (e4.trans (Nat.le_add_right _ _))
    fun τ => (e5 τ).trans (Nat.le_add_left _ _)
  refine ⟨m, ?_, hm.trans ?_⟩
  · have := hr.reach
    rw [map_fst_lineStack, map_fst_lineStack] at this
    rw [show List.finRange n = List.ofFn (Equiv.refl (Fin n)).symm from (List.ofFn_id n).symm]
    exact this
  · have h := count_aux (g := (L.fin K₀ X).gl.ncard) (f := (L.fin K₀ X).F.ncard) (z := {a | ¬ L.Bl a}.ncard) (G := L.gl.ncard) (n := n)
      (Df := Df) (B := B) (x := X.card) (D := D) (S := S) (q := q) (ε := ε) hc hKq n.cast_nonneg B.cast_nonneg q.cast_nonneg Df.cast_nonneg
      hε hK₀ hq (by exact_mod_cast e0) (by exact_mod_cast e1) (by exact_mod_cast hXc) (by exact_mod_cast e2) (by exact_mod_cast e3)
    refine le_trans (le_of_eq ?_) h
    push_cast; ring

end Lay
end Pancake.FT.Adapt
