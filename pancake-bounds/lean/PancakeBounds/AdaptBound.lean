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

theorem card_not_in {n K : ℕ} (hK : 0 < K) : {z : Fin n | ¬ In K z}.ncard ≤ 3 * (n / K + 1) + 1 := by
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
theorem card_deadL {B K' : ℕ} (hK : 0 < K') (hL : ∀ x ∈ L.gl, (x : ℕ) + 1 < n)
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

theorem card_WW {Df K' : ℕ} (hK : 0 < K') (hL : L.Fair Df) :
    (L.WW K').ncard ≤ 2 * (3 * (n / K' + 1) + 1) + 3 * Df + 4 * (L.deadL K').ncard := by
  have h0 := card_not_in (n := n) hK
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

end Lay
end Pancake.FT.Adapt
