import PancakeBounds.PlanWorks
import PancakeBounds.PlanLine
import Mathlib.Tactic

/-!
# The input plan

Towards the 4/3 upper bound of Qin, Sun and Wang (arXiv 2612.29200). `input_plan` is their Lemma 4: a plan
that starts from the links `G` inside the intervals of the input, keeps `F` and makes the contacts `E`. Every
operation is one row of two or four cuts. The key is `partner`: whatever other operations are finished, the
piece that ends at the right end of a pancake begins at a left end which is not further right.
-/

namespace Pancake.FT
open Pancake.Rows

/-! ### The two kinds of rows -/

section rows
variable {α : Type}

/-- a computable form of `Facing` -/
def faceB {ι : Type} [DecidableEq ι] : List (Cut ι) → Slot ι → Slot ι → Bool
  | x :: y :: B, s, t =>
    decide ((lower x = s ∧ upper y = t) ∨ (lower x = t ∧ upper y = s)) || faceB (y :: B) s t
  | _, _, _ => false

theorem facing_of_faceB {ι : Type} [DecidableEq ι] :
    ∀ (L : List (Cut ι)) (s t : Slot ι), faceB L s t = true → Facing L s t
  | [], _, _, h => by simp [faceB] at h
  | [_], _, _, h => by simp [faceB] at h
  | x :: y :: B, s, t, h => by
    rw [faceB, Bool.or_eq_true, decide_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨[], x, y, B, rfl, h⟩
    · obtain ⟨A, x', y', B', h1, h2⟩ := facing_of_faceB (y :: B) s t h
      exact ⟨x :: A, x', y', B', by rw [h1]; rfl, h2⟩

theorem cut_mem_cuts (r : Row α) (i : Fin r.length) : cut r[i] ∈ cuts r := ⟨_, List.getElem_mem _, rfl⟩

theorem slot_partner (r : Row α) (x : Fin r.length × Bool) :
    s(slot r x, slot r (x.1, !x.2)) = cut r[x.1] := by
  obtain ⟨i, _ | _⟩ := x
  · rfl
  · exact Sym2.eq_swap

theorem slot_inj {G : Links α} {r : Row α} (hM : IsMatching G) (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup) {x y : Fin r.length × Bool} (h : slot r x = slot r y) : x = y := by
  have hx := slot_partner r x
  have hy := slot_partner r y
  have e := hM.1 _ _ _ (hx ▸ hc (cut_mem_cuts r _)) (h ▸ hy ▸ hc (cut_mem_cuts r _))
  rw [e, h, hy] at hx
  have h1 : y.1 = x.1 := by
    have := List.nodup_iff_injective_getElem.1 hn (a₁ := ⟨y.1, by simp⟩) (a₂ := ⟨x.1, by simp⟩)
      (by simpa using hx)
    exact Fin.ext (by simpa using this)
  obtain ⟨i, b⟩ := x
  obtain ⟨j, c⟩ := y
  obtain rfl : j = i := h1
  by_contra hne
  have hb : c = !b := by cases b <;> cases c <;> simp_all
  subst hb
  have := hc (cut_mem_cuts r j)
  rw [← slot_partner r (j, b), h] at this
  exact hM.2 _ this

theorem slot_free {G : Links α} {r : Row α} (hM : IsMatching G) (hc : cuts r ⊆ G)
    (x : Fin r.length × Bool) : Free (G \ cuts r) (slot r x) := by
  intro f hf
  have h := cut_mem_cuts r x.1
  have e := hM.1 _ _ _ hf.1 (slot_partner r x ▸ hc h)
  exact hf.2 (by rw [e, slot_partner]; exact h)

theorem IsMatching.mono {G H : Links α} (h : G ⊆ H) (hM : IsMatching H) : IsMatching G :=
  ⟨fun e f g h1 h2 => hM.1 e f g (h h1) (h h2), fun e h1 => hM.2 e (h h1)⟩

theorem slot_unique {G : Links α} {r : Row α} (hM : IsMatching G) (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup) {x y z : Fin r.length × Bool} (h1 : x ≠ y) (h2 : x ≠ z)
    (h : SamePiece (G \ cuts r) (slot r x).1 (slot r y).1)
    (h' : SamePiece (G \ cuts r) (slot r x).1 (slot r z).1) : y = z :=
  slot_inj hM hc hn (free_unique (hM.mono Set.sdiff_subset) (slot_free hM hc x) (slot_free hM hc y)
    (slot_free hM hc z) (fun e => h1 (slot_inj hM hc hn e)) (fun e => h2 (slot_inj hM hc hn e)) h h')

/-- the row of an ordinary operation; `y` lies to the left of `z` -/
def ordRow (y y' z z' : α) : Row α := [((z', false), (z, true)), ((y, true), (y', false))]
/-- the row of an exchanged pair -/
def exRow (x₁ w₁ q₁ x₂ w₂ q₂ : α) : Row α :=
  [((q₁, false), (w₁, true)), ((x₁, true), (w₂, false)), ((w₁, false), (x₂, true)),
    ((w₂, true), (q₂, false))]

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem works_ordRow [DecidableEq α] {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G)
    (y y' z z' : α) (hc : cuts (ordRow y y' z z') ⊆ G) (hn : ((ordRow y y' z z').map cut).Nodup)
    (hy : ∀ x : Fin 2 × Bool, x ≠ (1, false) →
      ¬ SamePiece (G \ cuts (ordRow y y' z z')) y (slot (ordRow y y' z z') x).1) :
    Works G (ordRow y y' z z') := by
  have hM := matching_of_realizes hT hG
  let Q : Fin 2 × Bool → Fin 2 × Bool → Prop := fun x x' =>
    SamePiece (G \ cuts (ordRow y y' z z')) (slot (ordRow y y' z z') x).1 (slot (ordRow y y' z z') x').1
  have sym : ∀ x x', Q x x' → Q x' x := fun x x' h => .symm _ _ h
  have uni : ∀ x a b : Fin 2 × Bool, x ≠ a → x ≠ b → Q x a → Q x b → a = b :=
    fun x a b h1 h2 h h' => slot_unique hM hc hn h1 h2 h h'
  by_cases h : Q (0, true) (1, true)
  · refine works_of_arrangement hT hG hc hn [((1 : Fin 2), false), ((0 : Fin 2), true)]
      (.cons [((1 : Fin 2), false)] [] (.cons [] [] .nil)) fun x x' hne hQ => facing_of_faceB _ _ _ ?_
    have key : ∀ x x' : Fin 2 × Bool, x.1 ≠ x'.1 →
        faceB [((1 : Fin 2), false), ((0 : Fin 2), true)] x x' = true ∨
        (x = (1, false) ∧ x' ≠ (1, false)) ∨ (x' = (1, false) ∧ x ≠ (1, false)) ∨
        (x = (1, true) ∧ x' = (0, false)) ∨ (x' = (1, true) ∧ x = (0, false)) := by decide
    rcases key x x' hne with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact absurd hQ (hy _ h1)
    · exact absurd (sym _ _ hQ) (hy _ h1)
    · exact absurd (uni _ _ _ (by decide) (by decide) hQ (sym _ _ h)) (by decide)
    · exact absurd (uni _ _ _ (by decide) (by decide) (sym _ _ hQ) (sym _ _ h)) (by decide)
  · refine works_of_arrangement hT hG hc hn [((0 : Fin 2), true), ((1 : Fin 2), true)]
      (.cons [] [((1 : Fin 2), true)] (.cons [] [] .nil)) fun x x' hne hQ => facing_of_faceB _ _ _ ?_
    have key : ∀ x x' : Fin 2 × Bool, x.1 ≠ x'.1 →
        faceB [((0 : Fin 2), true), ((1 : Fin 2), true)] x x' = true ∨
        (x = (1, false) ∧ x' ≠ (1, false)) ∨ (x' = (1, false) ∧ x ≠ (1, false)) ∨
        (x = (0, true) ∧ x' = (1, true)) ∨ (x' = (0, true) ∧ x = (1, true)) := by decide
    rcases key x x' hne with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact absurd hQ (hy _ h1)
    · exact absurd (sym _ _ hQ) (hy _ h1)
    · exact absurd hQ h
    · exact absurd (sym _ _ hQ) h

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
theorem works_exRow [DecidableEq α] {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G)
    (x₁ w₁ q₁ x₂ w₂ q₂ : α) {r : Row α} (hr : r = exRow x₁ w₁ q₁ x₂ w₂ q₂) (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup)
    (h1 : ∀ x : Fin 4 × Bool, x ≠ (1, false) →
      ¬ SamePiece (G \ cuts r) x₁ (slot (exRow x₁ w₁ q₁ x₂ w₂ q₂) x).1)
    (h2 : ¬ SamePiece (G \ cuts r) x₂ q₁) :
    Works G r := by
  subst hr
  have hM := matching_of_realizes hT hG
  let Q : Fin 4 × Bool → Fin 4 × Bool → Prop := fun x x' =>
    SamePiece (G \ cuts (exRow x₁ w₁ q₁ x₂ w₂ q₂)) (slot (exRow x₁ w₁ q₁ x₂ w₂ q₂) x).1
      (slot (exRow x₁ w₁ q₁ x₂ w₂ q₂) x').1
  have sym : ∀ x x', Q x x' → Q x' x := fun x x' h => .symm _ _ h
  have uni : ∀ x a b : Fin 4 × Bool, x ≠ a → x ≠ b → Q x a → Q x b → a = b :=
    fun x a b h1 h2 h h' => slot_unique hM hc hn h1 h2 h h'
  have q1 : Q (0, true) (2, false) := .refl w₁
  have q2 : Q (1, true) (3, false) := .refl w₂
  -- the exceptions common to both cases
  let Ex : Fin 4 × Bool → Fin 4 × Bool → Prop := fun x x' => x ≠ x' ∧
    (x = (1, false) ∨ (x = (0, true) ∧ x' ≠ (2, false)) ∨ (x = (2, false) ∧ x' ≠ (0, true)) ∨
    (x = (1, true) ∧ x' ≠ (3, false)) ∨ (x = (3, false) ∧ x' ≠ (1, true)) ∨
    (x = (2, true) ∧ x' = (0, false)))
  have hEx : ∀ x x', Ex x x' → ¬ Q x x' := by
    rintro x x' ⟨hne, rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩⟩ hQ
    · exact h1 _ hne.symm hQ
    · exact h (uni _ _ _ hne (by decide) hQ q1)
    · exact h (uni _ _ _ hne (by decide) hQ (sym _ _ q1))
    · exact h (uni _ _ _ hne (by decide) hQ q2)
    · exact h (uni _ _ _ hne (by decide) hQ (sym _ _ q2))
    · exact h2 hQ
  by_cases h : Q (2, true) (3, true)
  · let L : List (Cut (Fin 4)) := [(1, false), (3, false), (2, true), (0, true)]
    have hL : Run [(0 : Fin 4), 1, 2, 3] L :=
      .cons [(1, false), (3, false), (2, true)] [] (.cons [(2, false), (3, true)] []
        (.cons [(3, false)] [] (.cons [] [] .nil)))
    refine works_of_arrangement hT hG hc hn L hL fun x x' hne hQ => facing_of_faceB _ _ _ ?_
    have key : ∀ x x' : Fin 4 × Bool, x.1 ≠ x'.1 → faceB L x x' = true ∨ Ex x x' ∨ Ex x' x ∨
        (x = (3, true) ∧ x' = (0, false)) ∨ (x' = (3, true) ∧ x = (0, false)) := by
      simp only [L, Ex]; decide
    rcases key x x' hne with h1 | h1 | h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact absurd hQ (hEx _ _ h1)
    · exact absurd (sym _ _ hQ) (hEx _ _ h1)
    · exact absurd (uni _ _ _ (by decide) (by decide) hQ (sym _ _ h)) (by decide)
    · exact absurd (uni _ _ _ (by decide) (by decide) (sym _ _ hQ) (sym _ _ h)) (by decide)
  · let L : List (Cut (Fin 4)) := [(2, true), (0, true), (3, true), (1, true)]
    have hL : Run [(0 : Fin 4), 1, 2, 3] L :=
      .cons [(2, true)] [(3, true), (1, true)] (.cons [(2, false), (3, true)] []
        (.cons [(3, false)] [] (.cons [] [] .nil)))
    refine works_of_arrangement hT hG hc hn L hL fun x x' hne hQ => facing_of_faceB _ _ _ ?_
    have key : ∀ x x' : Fin 4 × Bool, x.1 ≠ x'.1 → faceB L x x' = true ∨ Ex x x' ∨ Ex x' x ∨
        (x = (2, true) ∧ x' = (3, true)) ∨ (x' = (2, true) ∧ x = (3, true)) := by
      simp only [L, Ex]; decide
    rcases key x x' hne with h1 | h1 | h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact absurd hQ (hEx _ _ h1)
    · exact absurd (sym _ _ hQ) (hEx _ _ h1)
    · exact absurd hQ h
    · exact absurd (sym _ _ hQ) h
end rows

/-- the pancakes: `(i, 0)`, `(i, 1)`, `(i, 2)` are `x`, `y`, `z` of the `i`-th triple of the target -/
abbrev Lt (t : ℕ) := Fin t × Fin 3

/-- Data for the input plan. `pos` gives the places in the input, `kept` says for which pancakes the link to
the next one is used. All used links lie inside intervals of length `K`. -/
structure InputData (t K : ℕ) where
  pos : Lt t ≃ Fin (3 * t)
  kept : Set (Lt t)
  inside : ∀ a ∈ kept, ∃ b, (pos b : ℕ) = pos a + 1 ∧ (pos b : ℕ) / K = pos a / K
  yz : ∀ i, (i, 1) ∈ kept ↔ (i, 2) ∈ kept
  /-- the exchanged pairs: the input contains `x_i z_i` and `x_j y_i` -/
  ex : Fin t → Fin t → Prop
  ex_ne : ∀ i j, ex i j → i ≠ j
  ex_z : ∀ i j, ex i j → (pos (i, 2) : ℕ) = pos (i, 0) + 1
  ex_y : ∀ i j, ex i j → (pos (i, 1) : ℕ) = pos (j, 0) + 1
  ex_kept : ∀ i j, ex i j → (i, 0) ∈ kept ∧ (j, 0) ∈ kept ∧ (i, 1) ∈ kept

namespace InputData
variable {t K : ℕ} (d : InputData t K)

def G : Links (Lt t) :=
  {l | ∃ a b, a ∈ d.kept ∧ (d.pos b : ℕ) = d.pos a + 1 ∧ l = s((a, true), (b, false))}
def F : Links (Lt t) :=
  {l | ∃ i b, (i, 0) ∈ d.kept ∧ (∀ j, ¬ d.ex i j ∧ ¬ d.ex j i) ∧ (d.pos b : ℕ) = d.pos (i, 0) + 1 ∧
    l = s(((i, 0), true), (b, false))}
def E : Links (Lt t) :=
  {l | (∃ i, (i, 1) ∈ d.kept ∧ (∀ j, ¬ d.ex i j) ∧ l = s(((i, 1), true), ((i, 2), true))) ∨
    ∃ i j, d.ex i j ∧ (l = s(((i, 1), true), ((i, 0), true)) ∨ l = s(((i, 2), false), ((i, 1), false)) ∨
      l = s(((j, 0), true), ((i, 2), true)))}

/-! ### Operations and their cuts -/

/-- the next pancake of the input -/
def nx (a : Lt t) : Lt t :=
  if h : (d.pos a : ℕ) + 1 < 3 * t then d.pos.symm ⟨d.pos a + 1, h⟩ else a
/-- the link on the right of `a` -/
def lk (a : Lt t) : Sym2 (End (Lt t)) := s((a, true), (d.nx a, false))

variable {d}

theorem pos_inj {a b : Lt t} (h : (d.pos a : ℕ) = d.pos b) : a = b := d.pos.injective (Fin.ext h)

theorem nx_eq {a b : Lt t} (h : (d.pos b : ℕ) = d.pos a + 1) : d.nx a = b := by
  have h1 : (d.pos a : ℕ) + 1 < 3 * t := h ▸ (d.pos b).2
  rw [nx, dite_eq_left h1]
  exact d.pos.injective (Fin.ext (by simp [h]))

theorem pos_nx {a : Lt t} (h : a ∈ d.kept) : (d.pos (d.nx a) : ℕ) = d.pos a + 1 := by
  obtain ⟨b, hb, _⟩ := d.inside a h
  rw [nx_eq hb, hb]

theorem int_nx {a : Lt t} (h : a ∈ d.kept) : (d.pos (d.nx a) : ℕ) / K = d.pos a / K := by
  obtain ⟨b, hb, h2⟩ := d.inside a h
  rw [nx_eq hb, h2]

theorem lk_inj {a b : Lt t} (h : d.lk a = d.lk b) : a = b := by
  simp [lk] at h
  exact h.1

theorem mem_G {l} : l ∈ d.G ↔ ∃ a ∈ d.kept, l = d.lk a := by
  constructor
  · rintro ⟨a, b, h, hb, rfl⟩
    exact ⟨a, h, by rw [lk, nx_eq hb]⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨a, _, h, pos_nx h, rfl⟩

theorem ex_fun {i j j' : Fin t} (h : d.ex i j) (h' : d.ex i j') : j = j' := by
  have h1 := d.ex_y _ _ h
  have h2 := d.ex_y _ _ h'
  exact congrArg Prod.fst (pos_inj (d := d) (a := (j, 0)) (b := (j', 0)) (by omega))

theorem ex_inj {i i' j : Fin t} (h : d.ex i j) (h' : d.ex i' j) : i = i' := by
  have h1 := d.ex_y _ _ h
  have h2 := d.ex_y _ _ h'
  exact congrArg Prod.fst (pos_inj (d := d) (a := (i, 1)) (b := (i', 1)) (by omega))

theorem ex_ex {i j k : Fin t} (h : d.ex i j) (h' : d.ex j k) : False := by
  have h1 := d.ex_y _ _ h
  have h2 := d.ex_z _ _ h'
  have := congrArg Prod.snd (pos_inj (d := d) (a := (i, 1)) (b := (j, 2)) (by omega))
  simp at this

variable (d) in
/-- operation `i` cuts the link on the right of `a` -/
def C (i : Fin t) (a : Lt t) : Prop :=
  a = (i, 1) ∨ a = (i, 2) ∨ ∃ j, d.ex i j ∧ (a = (i, 0) ∨ a = (j, 0))

theorem C_disj {i j : Fin t} {a : Lt t} (h : d.C i a) (h' : d.C j a) : i = j := by
  rcases h with rfl | rfl | ⟨k, hk, rfl | rfl⟩ <;> rcases h' with h' | h' | ⟨m, hm, h' | h'⟩ <;>
    simp at h' <;> try exact h'
  · subst h'; exact (ex_ex hm hk).elim
  · subst h'; exact (ex_ex hk hm).elim
  · subst h'; exact ex_inj hk hm

theorem C_kept {i : Fin t} (hi : (i, 1) ∈ d.kept) {a : Lt t} (h : d.C i a) : a ∈ d.kept := by
  rcases h with rfl | rfl | ⟨k, hk, rfl | rfl⟩
  · exact hi
  · exact (d.yz i).1 hi
  · exact (d.ex_kept _ _ hk).1
  · exact (d.ex_kept _ _ hk).2.1

variable (d) in
/-- `r` is a row for operation `i`; which of the two it is depends on the order of the places -/
def Spec (i : Fin t) (r : Row (Lt t)) : Prop :=
  (∃ y z, ((y = (i, 1) ∧ z = (i, 2)) ∨ (y = (i, 2) ∧ z = (i, 1))) ∧ (∀ j, ¬ d.ex i j) ∧
    (d.pos y : ℕ) < d.pos z ∧ r = ordRow y (d.nx y) z (d.nx z)) ∨
  ∃ j x₁ w₁ x₂ w₂, d.ex i j ∧ ((x₁ = (i, 0) ∧ w₂ = (i, 2) ∧ x₂ = (j, 0) ∧ w₁ = (i, 1)) ∨
      (x₁ = (j, 0) ∧ w₂ = (i, 1) ∧ x₂ = (i, 0) ∧ w₁ = (i, 2))) ∧
    (d.pos x₁ : ℕ) < d.pos x₂ ∧ r = exRow x₁ w₁ (d.nx w₁) x₂ w₂ (d.nx w₂)

theorem exists_spec (i : Fin t) : ∃ r, d.Spec i r := by
  by_cases h : ∃ j, d.ex i j
  · obtain ⟨j, h⟩ := h
    have hne : (d.pos (i, 0) : ℕ) ≠ d.pos (j, 0) := fun e =>
      d.ex_ne _ _ h (congrArg Prod.fst (pos_inj e))
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨_, .inr ⟨j, _, _, _, _, h, .inl ⟨rfl, rfl, rfl, rfl⟩, h1, rfl⟩⟩
    · exact ⟨_, .inr ⟨j, _, _, _, _, h, .inr ⟨rfl, rfl, rfl, rfl⟩, h1, rfl⟩⟩
  · have hne : (d.pos (i, 1) : ℕ) ≠ d.pos (i, 2) := fun e => by
      simpa using congrArg Prod.snd (pos_inj e)
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨_, .inl ⟨_, _, .inl ⟨rfl, rfl⟩, fun j hj => h ⟨j, hj⟩, h1, rfl⟩⟩
    · exact ⟨_, .inl ⟨_, _, .inr ⟨rfl, rfl⟩, fun j hj => h ⟨j, hj⟩, h1, rfl⟩⟩

theorem ex_nx {i j : Fin t} (h : d.ex i j) : d.nx (i, 0) = (i, 2) ∧ d.nx (j, 0) = (i, 1) :=
  ⟨nx_eq (d.ex_z _ _ h), nx_eq (d.ex_y _ _ h)⟩

/-- the cuts of a row, as a list of pancakes -/
theorem Spec.cuts_list {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) :
    ∃ L : List (Lt t), L.Nodup ∧ (∀ a, a ∈ L ↔ d.C i a) ∧ r.map cut = L.map d.lk := by
  rcases h with ⟨y, z, h1, h2, -, rfl⟩ | ⟨j, x₁, w₁, x₂, w₂, h1, h2, -, rfl⟩
  · refine ⟨[z, y], ?_, fun a => ?_, ?_⟩
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C, h2, or_comm]
    · simp only [ordRow, cut, lk, List.map_cons, List.map_nil]
      rw [Sym2.eq_swap]
  · have hj := d.ex_ne _ _ h1
    refine ⟨[w₁, x₁, x₂, w₂], ?_, fun a => ?_, ?_⟩
    · rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [hj, hj.symm]
    · have : (∃ k, d.ex i k ∧ (a = (i, 0) ∨ a = (k, 0))) ↔ (a = (i, 0) ∨ a = (j, 0)) :=
        ⟨fun ⟨k, hk, h⟩ => ex_fun hk h1 ▸ h, fun h => ⟨j, h1, h⟩⟩
      rw [C, this]
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp <;> tauto
    · have hn : d.nx x₁ = w₂ ∧ d.nx x₂ = w₁ := by
        rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · exact ex_nx h1
        · exact (ex_nx h1).symm
      simp only [exRow, cut, lk, List.map_cons, List.map_nil, hn]
      rw [Sym2.eq_swap (a := (d.nx w₁, false)), Sym2.eq_swap (a := (w₁, false))]

theorem Spec.nodup {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) : (r.map cut).Nodup := by
  obtain ⟨L, h1, -, h3⟩ := h.cuts_list
  rw [h3]
  exact h1.map fun _ _ => lk_inj

theorem Spec.mem_cuts {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) {l} :
    l ∈ cuts r ↔ ∃ a, d.C i a ∧ l = d.lk a := by
  obtain ⟨L, -, h2, h3⟩ := h.cuts_list
  have : l ∈ cuts r ↔ l ∈ r.map cut := by simp [cuts, eq_comm]
  rw [this, h3]
  simp [h2, eq_comm]

theorem Spec.length {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) : r ≠ [] ∧ r.length ≤ 4 := by
  rcases h with ⟨y, z, -, -, -, rfl⟩ | ⟨j, x₁, w₁, x₂, w₂, -, -, -, rfl⟩ <;> simp [ordRow, exRow]

/-- the input end of a visit lies at a cut of the operation -/
theorem Spec.input {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) {v} (hv : v ∈ r) :
    ∃ a, d.C i a ∧ (v.1.1 = a ∨ v.1.1 = d.nx a) := by
  obtain ⟨a, h1, h2⟩ := h.mem_cuts.1 ⟨v, hv, rfl⟩
  refine ⟨a, h1, ?_⟩
  rcases Sym2.eq_iff.1 h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

theorem Spec.mem_contacts {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) {l} : l ∈ contacts r ↔
    ((∀ j, ¬ d.ex i j) ∧ l = s(((i, 1), true), ((i, 2), true))) ∨
    ∃ j, d.ex i j ∧ (l = s(((i, 1), true), ((i, 0), true)) ∨ l = s(((i, 2), false), ((i, 1), false)) ∨
      l = s(((j, 0), true), ((i, 2), true))) := by
  rcases h with ⟨y, z, h1, h2, -, rfl⟩ | ⟨j, x₁, w₁, x₂, w₂, h1, h2, -, rfl⟩
  · simp only [ordRow, contacts, List.mem_singleton, h2, not_false_eq_true, implies_true, true_and,
      false_and, exists_false, or_false]
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Sym2.eq_swap]
    · rfl
  · have : ∀ p : Fin t → Prop, (∃ k, d.ex i k ∧ p k) ↔ p j :=
      fun p => ⟨fun ⟨k, hk, h⟩ => ex_fun hk h1 ▸ h, fun h => ⟨j, h1, h⟩⟩
    rw [this, or_iff_right fun h => h.1 j h1]
    simp only [exRow, contacts, List.mem_cons, List.not_mem_nil, or_false]
    rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · rw [Sym2.eq_swap (a := (((i, 2) : Lt t), true)), Sym2.eq_swap (a := (((i, 1) : Lt t), false)),
        Sym2.eq_swap (a := (((i, 0) : Lt t), true))]
      tauto

/-- contacts join two ends of the same kind, of pancakes whose right link is cut -/
theorem Spec.contact {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) {l} (hl : l ∈ contacts r) :
    ∃ a b c, d.C i a ∧ d.C i b ∧ l = s((a, c), (b, c)) := by
  rcases h.mem_contacts.1 hl with ⟨-, rfl⟩ | ⟨j, hj, rfl | rfl | rfl⟩
  · exact ⟨_, _, _, .inl rfl, .inr (.inl rfl), rfl⟩
  · exact ⟨_, _, _, .inl rfl, .inr (.inr ⟨j, hj, .inl rfl⟩), rfl⟩
  · exact ⟨_, _, _, .inr (.inl rfl), .inl rfl, rfl⟩
  · exact ⟨_, _, _, .inr (.inr ⟨j, hj, .inr rfl⟩), .inr (.inl rfl), rfl⟩

/-! ### The states -/

variable (d) in
/-- the links on the right of the pancakes outside `R`, and the contacts of the operations of `J` -/
def HS (row : Fin t → Row (Lt t)) (R : Set (Lt t)) (J : List (Fin t)) : Links (Lt t) :=
  {l | (∃ a, a ∉ R ∧ l = d.lk a) ∨ ∃ j ∈ J, l ∈ contacts (row j)}

variable (d) in
/-- the pancakes without a link on the right after the operations of `J` -/
def RR (J : List (Fin t)) : Set (Lt t) := {a | a ∉ d.kept ∨ ∃ j ∈ J, d.C j a}

theorem after_eq {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) (J : List (Fin t)) :
    afterRows d.G (J.map row) = d.HS row (d.RR J) J := by
  ext l
  simp only [afterRows, HS, RR, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_map, mem_G,
    exists_exists_and_eq_and, (hrow _).mem_cuts]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨a, h, rfl⟩, h2⟩
    exact ⟨a, fun h3 => h3.elim (· h) fun ⟨j, hj, hc⟩ => h2 ⟨j, hj, a, hc, rfl⟩, rfl⟩
  · rintro ⟨a, h, rfl⟩
    refine ⟨⟨a, by tauto, rfl⟩, ?_⟩
    rintro ⟨j, hj, b, hb, e⟩
    exact h (.inr ⟨j, hj, lk_inj e ▸ hb⟩)

theorem contact_not_G {i : Fin t} {r : Row (Lt t)} (h : d.Spec i r) {l} (hl : l ∈ contacts r) (a) :
    l ≠ d.lk a := by
  obtain ⟨b, c, x, -, -, rfl⟩ := h.contact hl
  intro e
  rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases x <;> simp at h1 h2

theorem HS_diff {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) (J : List (Fin t))
    (i : Fin t) : d.HS row (d.RR J) J \ cuts (row i) = d.HS row (d.RR (i :: J)) J := by
  ext l
  simp only [HS, Set.mem_sdiff, Set.mem_ofPred_eq, (hrow _).mem_cuts]
  constructor
  · rintro ⟨⟨a, h, rfl⟩ | h, h2⟩
    · refine .inl ⟨a, ?_, rfl⟩
      rintro (h3 | ⟨j, hj, h3⟩)
      · exact h (.inl h3)
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h2 ⟨a, h3, rfl⟩
        · exact h (.inr ⟨j, hj, h3⟩)
    · exact .inr h
  · rintro (⟨a, h, rfl⟩ | ⟨j, hj, h⟩)
    · refine ⟨.inl ⟨a, fun h3 => h (h3.imp id fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩),
        rfl⟩, ?_⟩
      rintro ⟨b, hb, e⟩
      exact h (.inr ⟨i, List.mem_cons_self, lk_inj e ▸ hb⟩)
    · exact ⟨.inr ⟨j, hj, h⟩, fun ⟨a, _, e⟩ => contact_not_G (hrow j) h a e⟩

/-- the first pancake of the run of links that contains `a` -/
theorem exists_start (row : Fin t → Row (Lt t)) (J J' : List (Fin t)) : ∀ (n : ℕ) (a : Lt t),
    (d.pos a : ℕ) = n → ∃ s, (d.pos s : ℕ) ≤ d.pos a ∧ SamePiece (d.HS row (d.RR J) J') a s ∧
      (∀ p, (d.pos s : ℕ) = d.pos p + 1 → p ∈ d.RR J) ∧ (s = a ∨ s ∉ d.RR J) := by
  intro n
  induction n with
  | zero => exact fun a ha => ⟨a, le_rfl, .refl _, fun p hp => by omega, .inl rfl⟩
  | succ n ih =>
    intro a ha
    have hp : n < 3 * t := by have := (d.pos a).2; omega
    have hp1 : (d.pos (d.pos.symm ⟨n, hp⟩) : ℕ) = n := by simp
    generalize d.pos.symm ⟨n, hp⟩ = p at hp1
    by_cases h : p ∈ d.RR J
    · refine ⟨a, le_rfl, .refl _, fun q hq => ?_, .inl rfl⟩
      rwa [pos_inj (d := d) (a := q) (b := p) (by omega)]
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih p hp1
      refine ⟨s, by omega, .trans _ _ _ (.rel _ _ ⟨false, true, .inl ⟨p, h, ?_⟩⟩) h2, h3, .inr ?_⟩
      · rw [lk, nx_eq (by omega : (d.pos a : ℕ) = d.pos p + 1)]; exact Sym2.eq_swap
      · exact h4.elim (· ▸ h) id

/-- **The partner of a right end.** If the right link of `a` is missing but not cut by an operation of `J`,
then the other free end of the piece of `a` is a left end, not to the right of `a`. -/
theorem partner {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) {J J' : List (Fin t)}
    (hJ : ∀ j ∈ J', j ∈ J) (hM : IsMatching (d.HS row (d.RR J) J')) {a : Lt t} (ha : a ∈ d.RR J)
    (haJ : ∀ j ∈ J', ¬ d.C j a) {e : End (Lt t)} (hf : Free (d.HS row (d.RR J) J') e)
    (hne : (a, true) ≠ e) (h : SamePiece (d.HS row (d.RR J) J') a e.1) :
    e.2 = false ∧ (d.pos e.1 : ℕ) ≤ d.pos a := by
  obtain ⟨s, h1, h2, h3, h4⟩ := exists_start (d := d) row J J' _ a rfl
  have hC : ∀ j ∈ J', ∀ b c, ∀ f, s((b, c), f) ∈ contacts (row j) → d.C j b := by
    intro j hj b c f hl
    obtain ⟨u, v, x, hu, hv, e⟩ := (hrow j).contact hl
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1 <;> assumption
  have fa : Free (d.HS row (d.RR J) J') (a, true) := by
    rintro f (⟨b, hb, e⟩ | ⟨j, hj, hl⟩)
    · rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1
      exact hb (h1 ▸ ha)
    · exact haJ j hj (hC j hj _ _ _ hl)
  have fs : Free (d.HS row (d.RR J) J') (s, false) := by
    rintro f (⟨b, hb, e⟩ | ⟨j, hj, hl⟩)
    · rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1
      have hk : b ∈ d.kept := by by_contra h; exact hb (.inl h)
      exact hb (h3 b (h1 ▸ pos_nx hk))
    · have hs := hC j hj _ _ _ hl
      rcases h4 with rfl | h4
      · exact haJ j hj hs
      · exact h4 (.inr ⟨j, hJ j hj, hs⟩)
  have := free_unique hM fa fs hf (by simp) hne h2 h
  subst this
  exact ⟨rfl, h1⟩


/-- **Every operation works after any others.** -/
theorem spec_works {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) {J : List (Fin t)}
    {i : Fin t} (hi : (i, 1) ∈ d.kept) (hiJ : i ∉ J) {T : Stack (Lt t)} (hT : Full T)
    (hG : Realizes T (afterRows d.G (J.map row))) : Works (afterRows d.G (J.map row)) (row i) := by
  classical
  have hM := matching_of_realizes hT hG
  have hdis : ∀ a, d.C i a → ∀ j ∈ J, ¬ d.C j a := fun a ha j hj h => hiJ (C_disj ha h ▸ hj)
  have hc : cuts (row i) ⊆ afterRows d.G (J.map row) := by
    intro l hl
    obtain ⟨a, ha, rfl⟩ := (hrow i).mem_cuts.1 hl
    rw [after_eq hrow]
    exact .inl ⟨a, fun h => h.elim (· (C_kept hi ha)) fun ⟨j, hj, h⟩ => hdis a ha j hj h, rfl⟩
  have key : ∀ a, d.C i a → ∀ e : End (Lt t), (∃ x, slot (row i) x = e) → (a, true) ≠ e →
      SamePiece (afterRows d.G (J.map row) \ cuts (row i)) a e.1 →
      e.2 = false ∧ (d.pos e.1 : ℕ) ≤ d.pos a := by
    rintro a ha _ ⟨x, rfl⟩ hne h
    have hf := slot_free hM hc x
    have hM' := hM.mono (Set.sdiff_subset (s := afterRows d.G (J.map row)) (t := cuts (row i)))
    rw [after_eq hrow, HS_diff hrow] at hf hM' h
    exact partner hrow (fun j => List.mem_cons_of_mem _) hM' (.inr ⟨i, List.mem_cons_self, ha⟩)
      (hdis a ha) hf hne h
  have hn := (hrow i).nodup
  have hs := hrow i
  generalize row i = r at hs hc hn key
  rcases hs with ⟨y, z, h1, h2, hlt, rfl⟩ | ⟨j, x₁, w₁, x₂, w₂, h1, h2, hlt, rfl⟩
  · have hy : d.C i y ∧ d.C i z := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C]
    have py := pos_nx (C_kept hi hy.1)
    have pz := pos_nx (C_kept hi hy.2)
    refine works_ordRow hT hG _ _ _ _ hc hn ?_
    rintro ⟨x, b⟩ hx h
    fin_cases x <;> cases b
    · have := (key y hy.1 (d.nx z, false) ⟨((0 : Fin 2), false), rfl⟩ (by simp) h).2
      simp only at this; omega
    · have := (key y hy.1 (z, true) ⟨((0 : Fin 2), true), rfl⟩ (by
        rintro e; cases e; omega) h).1
      simp at this
    · exact hx rfl
    · have := (key y hy.1 (d.nx y, false) ⟨((1 : Fin 2), true), rfl⟩ (by simp) h).2
      simp only at this; omega
  · have hC : d.C i x₁ ∧ d.C i w₁ ∧ d.C i x₂ ∧ d.C i w₂ := by
      have := h1
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [C, true_or, or_true] <;>
        exact .inr (.inr ⟨j, this, by simp⟩)
    have hn' : d.nx x₁ = w₂ ∧ d.nx x₂ = w₁ := by
      rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ex_nx h1
      · exact (ex_nx h1).symm
    have p1 := pos_nx (C_kept hi hC.1)
    have p2 := pos_nx (C_kept hi hC.2.2.1)
    have p3 := pos_nx (C_kept hi hC.2.1)
    have p4 := pos_nx (C_kept hi hC.2.2.2)
    rw [hn'.1] at p1
    rw [hn'.2] at p2
    refine works_exRow hT hG x₁ w₁ (d.nx w₁) x₂ w₂ (d.nx w₂) rfl hc hn ?_ fun h => ?_
    · rintro ⟨x, b⟩ hx h
      fin_cases x <;> cases b
      · have := (key x₁ hC.1 (d.nx w₁, false) ⟨((0 : Fin 4), false), rfl⟩ (by simp) h).2
        simp only at this; omega
      · have := (key x₁ hC.1 (w₁, true) ⟨((0 : Fin 4), true), rfl⟩ (by
          rintro e; cases e; omega) h).1
        simp at this
      · exact hx rfl
      · have := (key x₁ hC.1 (w₂, false) ⟨((1 : Fin 4), true), rfl⟩ (by simp) h).2
        simp only at this; omega
      · have := (key x₁ hC.1 (w₁, false) ⟨((2 : Fin 4), false), rfl⟩ (by simp) h).2
        simp only at this; omega
      · have := (key x₁ hC.1 (x₂, true) ⟨((2 : Fin 4), true), rfl⟩ (by
          rintro e; cases e; omega) h).1
        simp at this
      · have := (key x₁ hC.1 (w₂, true) ⟨((3 : Fin 4), false), rfl⟩ (by
          rintro e; cases e; omega) h).1
        simp at this
      · have := (key x₁ hC.1 (d.nx w₂, false) ⟨((3 : Fin 4), true), rfl⟩ (by simp) h).2
        simp only at this; omega
    · have := (key x₂ hC.2.2.1 (d.nx w₁, false) ⟨((0 : Fin 4), false), rfl⟩ (by simp) h).2
      simp only at this; omega

/-- different operations cut different links -/
theorem rows_proper {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) {J : List (Fin t)}
    (hJ : J.Nodup) (hk : ∀ i ∈ J, (i, 1) ∈ d.kept) : Proper d.G (J.map row) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_flatten, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · simp only [List.map_map, List.mem_map, Function.comp]
      rintro _ ⟨i, -, rfl⟩
      exact (hrow i).nodup
    · rw [List.map_map, List.pairwise_map]
      refine hJ.imp fun {i j} hij => ?_
      intro l h1 h2
      have h1 : l ∈ cuts (row i) := by simpa [cuts, eq_comm] using h1
      have h2 : l ∈ cuts (row j) := by simpa [cuts, eq_comm] using h2
      obtain ⟨a, ha, rfl⟩ := (hrow i).mem_cuts.1 h1
      obtain ⟨b, hb, e⟩ := (hrow j).mem_cuts.1 h2
      exact hij (C_disj ha (lk_inj e ▸ hb))
  · simp only [List.mem_map]
    rintro _ ⟨i, hi, rfl⟩ l hl
    obtain ⟨a, ha, rfl⟩ := (hrow i).mem_cuts.1 hl
    exact mem_G.2 ⟨a, C_kept (hk i hi) ha, rfl⟩
  · simp only [List.mem_map]
    rintro _ ⟨i, hi, rfl⟩ l hl h
    obtain ⟨a, -, e⟩ := mem_G.1 h
    exact contact_not_G (hrow i) hl a e
  · simp only [List.mem_map]
    rintro _ ⟨i, hi, rfl⟩
    exact (hrow i).length.1

/-! ### The conflicts -/

variable (d) in
/-- the interval of a pancake -/
def int (a : Lt t) : ℕ := (d.pos a : ℕ) / K

/-- the last pancake of the run of links that contains `a` -/
theorem exists_end (J : List (Fin t)) : ∀ (n : ℕ) (a : Lt t), 3 * t - (d.pos a : ℕ) = n →
    ∃ e, e ∈ d.RR J ∧ (d.pos a : ℕ) ≤ d.pos e ∧ d.int e = d.int a ∧
      ∀ c, (d.pos a : ℕ) ≤ d.pos c → (d.pos c : ℕ) < d.pos e → c ∉ d.RR J := by
  intro n
  induction n with
  | zero => intro a ha; have := (d.pos a).2; omega
  | succ n ih =>
    intro a ha
    by_cases h : a ∈ d.RR J
    · exact ⟨a, h, le_rfl, rfl, fun c h1 h2 => by omega⟩
    · have hk : a ∈ d.kept := by by_contra h'; exact h (.inl h')
      have hp := pos_nx hk
      obtain ⟨e, h1, h2, h3, h4⟩ := ih (d.nx a) (by omega)
      refine ⟨e, h1, by omega, h3.trans (int_nx hk), fun c h5 h6 => ?_⟩
      rcases Nat.eq_or_lt_of_le h5 with h5 | h5
      · exact pos_inj h5 ▸ h
      · exact h4 c (by omega) h6

/-- Pancakes on one piece lie in one interval, or in two intervals with cuts of one finished operation. -/
theorem piece_int {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) (J : List (Fin t))
    {a b : Lt t} (h : SamePiece (d.HS row (d.RR J) J) a b) :
    d.int a = d.int b ∨ ∃ o ∈ J, ∃ u v, d.C o u ∧ d.C o v ∧ d.int u = d.int a ∧ d.int v = d.int b := by
  classical
  choose e e1 e2 e3 e4 using fun a => exists_end (d := d) J _ a rfl
  have uniq : ∀ a b, (d.pos a : ℕ) ≤ d.pos (e b) → (d.pos b : ℕ) ≤ d.pos (e a) → e a = e b := by
    intro a b h1 h2
    rcases Nat.lt_trichotomy (d.pos (e a)) (d.pos (e b)) with h | h | h
    · exact absurd (e1 a) (e4 b _ h2 h)
    · exact pos_inj h
    · exact absurd (e1 b) (e4 a _ h1 h)
  let φ : Lt t → Fin t ⊕ Lt t := fun a =>
    if h : ∃ o ∈ J, d.C o (e a) then .inl h.choose else .inr (e a)
  have hφ : ∀ a o, o ∈ J → d.C o (e a) → φ a = .inl o := by
    intro a o ho hc
    have h : ∃ o ∈ J, d.C o (e a) := ⟨o, ho, hc⟩
    have : φ a = .inl h.choose := dite_eq_left h
    rw [this, C_disj h.choose_spec.2 hc]
  have self : ∀ a, a ∈ d.RR J → e a = a := by
    intro a ha
    by_contra hne
    refine e4 a a le_rfl (Nat.lt_of_le_of_ne (e2 a) fun h => hne (pos_inj h).symm) ha
  have hconst : φ a = φ b := by
    refine SamePiece.const φ ?_ h
    have hl : ∀ a, a ∉ d.RR J → φ a = φ (d.nx a) := by
      intro a ha
      have hk : a ∈ d.kept := by by_contra h'; exact ha (.inl h')
      have hp := pos_nx hk
      have h1 := e2 a
      have h2 := e2 (d.nx a)
      have hne : (d.pos a : ℕ) ≠ d.pos (e a) := fun h => ha (pos_inj h ▸ e1 a)
      have : e a = e (d.nx a) := uniq _ _ (by omega) (by omega)
      simp only [φ, this]
    rintro f g (⟨a, ha, h⟩ | ⟨j, hj, h⟩)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl a ha
      · exact (hl a ha).symm
    · obtain ⟨u, v, c, hu, hv, h⟩ := (hrow j).contact h
      have hu' := hφ u j hj (by rwa [self u (.inr ⟨j, hj, hu⟩)])
      have hv' := hφ v j hj (by rwa [self v (.inr ⟨j, hj, hv⟩)])
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu'.trans hv'.symm
      · exact hv'.trans hu'.symm
  by_cases ha : ∃ o ∈ J, d.C o (e a)
  · obtain ⟨o, ho, hc⟩ := ha
    rw [hφ a o ho hc] at hconst
    by_cases hb : ∃ o ∈ J, d.C o (e b)
    · obtain ⟨o', ho', hc'⟩ := hb
      rw [hφ b o' ho' hc'] at hconst
      cases hconst
      exact .inr ⟨o, ho, _, _, hc, hc', e3 a, e3 b⟩
    · have : φ b = .inr (e b) := dite_eq_right hb
      rw [this] at hconst; cases hconst
  · have h1 : φ a = .inr (e a) := dite_eq_right ha
    by_cases hb : ∃ o ∈ J, d.C o (e b)
    · obtain ⟨o', ho', hc'⟩ := hb
      rw [hφ b o' ho' hc', h1] at hconst; cases hconst
    · have : φ b = .inr (e b) := dite_eq_right hb
      rw [this, h1] at hconst
      exact .inl (by rw [← e3 a, ← e3 b, Sum.inr.inj hconst])

variable (d) in
/-- the fixed graph: both operations have cuts in intervals where one operation has cuts -/
def Conf (o₁ o₂ : Fin t) : Prop := ∃ o u₁ v₁ v₂ u₂, d.C o₁ u₁ ∧ d.int v₁ = d.int u₁ ∧ d.C o v₁ ∧ d.C o v₂ ∧
  d.int u₂ = d.int v₂ ∧ d.C o₂ u₂

theorem conf_degree (hK : 0 < K) (o₁ : Fin t) : {o₂ | d.Conf o₁ o₂}.ncard ≤ 4 * K * 4 * K := by
  classical
  have hC : ∀ o, (Finset.univ.filter (d.C o)).card ≤ 4 := by
    intro o
    obtain ⟨r, hr⟩ := exists_spec (d := d) o
    obtain ⟨L, h1, h2, h3⟩ := hr.cuts_list
    have : Finset.univ.filter (d.C o) = L.toFinset := by ext a; simp [h2]
    rw [this]
    refine (List.toFinset_card_le L).trans ?_
    have := congrArg List.length h3
    simp only [List.length_map] at this
    exact this ▸ hr.length.2
  have hcell : ∀ a, (Finset.univ.filter fun b => d.int b = d.int a).card ≤ K := by
    intro a
    have : (Finset.Ico (d.int a * K) (d.int a * K + K)).card = K := by simp
    refine (Finset.card_le_card_of_injOn (fun b => (d.pos b : ℕ)) ?_ ?_).trans this.le
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
      have h1 := Nat.div_add_mod (d.pos b) K
      have h2 := Nat.mod_lt (d.pos b) hK
      have h3 : (d.pos b : ℕ) / K = d.int a := hb
      rw [h3, Nat.mul_comm] at h1
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · exact fun b _ c _ h => pos_inj h
  -- the operation that cuts the right link of `a`
  let own : Lt t → Fin t := fun a => if h : ∃ o, d.C o a then h.choose else o₁
  have hown : ∀ o a, d.C o a → own a = o := by
    intro o a h
    have h' : ∃ o, d.C o a := ⟨o, h⟩
    have : own a = h'.choose := dite_eq_left h'
    rw [this]; exact C_disj h'.choose_spec h
  let A := (Finset.univ.filter (d.C o₁)).biUnion fun u => Finset.univ.filter fun b => d.int b = d.int u
  let B := A.biUnion fun v => Finset.univ.filter (d.C (own v))
  let D := B.biUnion fun u => Finset.univ.filter fun b => d.int b = d.int u
  have cA : A.card ≤ 4 * K := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hcell a).trans
    (Nat.mul_le_mul_right _ (hC _))
  have cB : B.card ≤ 4 * K * 4 := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hC _).trans
    (Nat.mul_le_mul_right _ cA)
  have cD : D.card ≤ 4 * K * 4 * K := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hcell a).trans
    (Nat.mul_le_mul_right _ cB)
  refine le_trans ?_ (Finset.card_image_le.trans cD : (D.image own).card ≤ _)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro o₂ ⟨o, u₁, v₁, v₂, u₂, h1, h2, h3, h4, h5, h6⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨u₂, ?_, hown _ _ h6⟩
  simp only [D, B, A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨v₂, ⟨v₁, ⟨u₁, h1, h2⟩, by rwa [hown _ _ h3]⟩, h5⟩

theorem conf_of_meet {row : Fin t → Row (Lt t)} (hrow : ∀ i, d.Spec i (row i)) {J : List (Fin t)}
    {i j : Fin t} (hi : (i, 1) ∈ d.kept) (hj : (j, 1) ∈ d.kept)
    (h : Meet (afterRows d.G (J.map row)) (row i) (row j)) : d.Conf i j := by
  obtain ⟨v, hv, v', hv', h⟩ := h
  rw [after_eq hrow] at h
  obtain ⟨a, ha, h1⟩ := (hrow i).input hv
  obtain ⟨b, hb, h2⟩ := (hrow j).input hv'
  have h1 : d.int v.1.1 = d.int a := by
    rcases h1 with h1 | h1 <;> rw [h1]; exact int_nx (C_kept hi ha)
  have h2 : d.int v'.1.1 = d.int b := by
    rcases h2 with h2 | h2 <;> rw [h2]; exact int_nx (C_kept hj hb)
  rcases piece_int hrow J h with h | ⟨o, -, u, w, hu, hw, h3, h4⟩
  · exact ⟨i, a, a, a, b, ha, rfl, ha, ha, by rw [← h1, ← h2, h], hb⟩
  · exact ⟨o, a, u, w, b, ha, h3.trans h1, hu, hw, (h4.trans h2).symm, hb⟩

theorem mem_diff_iff {l} : l ∈ d.G \ d.F ↔ ∃ i, (i, 1) ∈ d.kept ∧ ∃ a, d.C i a ∧ l = d.lk a := by
  constructor
  · rintro ⟨hG, hF⟩
    obtain ⟨⟨i, k⟩, hk, rfl⟩ := mem_G.1 hG
    fin_cases k
    · by_contra hno
      refine hF ⟨i, d.nx (i, 0), hk, fun j => ⟨fun h => hno ?_, fun h => hno ?_⟩, pos_nx hk, rfl⟩
      · exact ⟨i, (d.ex_kept _ _ h).2.2, _, .inr (.inr ⟨j, h, .inl rfl⟩), rfl⟩
      · exact ⟨j, (d.ex_kept _ _ h).2.2, _, .inr (.inr ⟨i, h, .inr rfl⟩), rfl⟩
    · exact ⟨i, hk, _, .inl rfl, rfl⟩
    · exact ⟨i, (d.yz i).2 hk, _, .inr (.inl rfl), rfl⟩
  · rintro ⟨i, hi, a, ha, rfl⟩
    refine ⟨mem_G.2 ⟨a, C_kept hi ha, rfl⟩, ?_⟩
    rintro ⟨k, b, hk, hno, hb, e⟩
    rw [← nx_eq hb] at e
    obtain rfl := lk_inj (b := (k, 0)) e
    rcases ha with h | h | ⟨j, hj, h | h⟩ <;> simp at h
    · subst h; exact (hno j).1 hj
    · subst h; exact (hno i).2 hj
end InputData

/-- **The input plan (Lemma 4 of the paper).** -/
theorem input_plan (K : ℕ) (hK : 0 < K) : ∃ D : ℕ, ∀ (t : ℕ) (d : InputData t K),
    ∃ ops, IsPlan d.G d.F d.E ops ∧ Flexible d.G ops 4 D := by
  classical
  refine ⟨4 * K * 4 * K, fun t d => ?_⟩
  choose row hrow using InputData.exists_spec (d := d)
  let I := (List.finRange t).filter fun i => (i, 1) ∈ d.kept
  have hI : ∀ i, i ∈ I ↔ (i, 1) ∈ d.kept := by simp [I]
  have hIn : I.Nodup := (List.nodup_finRange t).filter _
  have flat : ∀ J : List (Fin t), (J.map fun i => [row i]).flatten = J.map row := by
    intro J; induction J with
    | nil => rfl
    | cons a J ih => simp [ih]
  have hG : Realizes (lineStack d.pos fun _ => false) d.G := by
    rintro l ⟨a, b, -, hb, rfl⟩
    exact (mem_links_lineStack _ _ _).2 ⟨a, b, hb, rfl⟩
  have hT := lineStack_full d.pos fun _ => false
  have hP := InputData.rows_proper hrow hIn fun i => (hI i).1
  refine ⟨I.map fun i => [row i], ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro l ⟨i, b, h, -, hb, rfl⟩
    exact ⟨_, b, h, hb, rfl⟩
  · rw [flat]; exact hP.nodup
  · intro l
    rw [flat, InputData.mem_diff_iff]
    simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and, ← hI, ← (hrow _).mem_cuts]
    exact ⟨fun ⟨i, hi, v, hv, e⟩ => ⟨v, ⟨i, hi, hv⟩, e⟩, fun ⟨v, ⟨i, hi, hv⟩, e⟩ => ⟨i, hi, v, hv, e⟩⟩
  · intro l
    rw [flat]
    simp only [List.mem_map, exists_exists_and_eq_and, (hrow _).mem_contacts, hI, InputData.E,
      Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i, h1, h2⟩ | ⟨i, j, h1, h2⟩)
      · exact ⟨i, h1, .inl h2⟩
      · exact ⟨i, (d.ex_kept _ _ h1).2.2, .inr ⟨j, h1, h2⟩⟩
    · rintro ⟨i, h1, h2 | ⟨j, h2⟩⟩
      · exact .inl ⟨i, h1, h2⟩
      · exact .inr ⟨i, j, h2⟩
  · rw [flat]; exact hP.nonempty
  · simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    simpa using (hrow i).length.2
  · intro ops' hperm
    obtain ⟨J, hJ, rfl⟩ : ∃ J : List (Fin t), J.Perm I ∧ ops' = J.map fun i => [row i] := by
      obtain ⟨J, h1, h2⟩ := (congrFun₂ (List.eq_map_comp_perm fun i => [row i]) ops' I).mpr hperm
      exact ⟨J, h2, h1⟩
    have hJn : J.Nodup := hJ.nodup_iff.2 hIn
    have hJk : ∀ i ∈ J, (i, 1) ∈ d.kept := fun i hi => (hI i).1 (hJ.mem_iff.1 hi)
    rw [flat]
    refine workAll_of (InputData.rows_proper hrow hJn hJk) hT hG ?_
    intro rs₁ r rs₂ e T' hT' hG'
    obtain ⟨J₁, J₂, rfl, rfl, h2⟩ := List.map_eq_append_iff.1 e
    obtain ⟨i, J₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h2
    refine InputData.spec_works hrow (hJk i (by simp)) (fun h => ?_) hT' hG'
    exact (List.nodup_append.1 hJn).2.2 _ h _ List.mem_cons_self rfl
  · have hlen : (I.map fun i => [row i]).length = I.length := List.length_map _
    let g : Fin (I.map fun i => [row i]).length → Fin t := fun k => I[k.1]'(hlen ▸ k.2)
    have hg : ∀ k, (I.map fun i => [row i])[k] = [row (g k)] := fun k => by simp [g]
    have hgi : Function.Injective g := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hIn).1 h)
    have hgk : ∀ k, (g k, 1) ∈ d.kept := fun k => (hI _).1 (List.getElem_mem _)
    refine ⟨fun a b => d.Conf (g a) (g b), fun a => ?_, ?_⟩
    · refine le_trans ?_ (InputData.conf_degree (d := d) hK (g a))
      exact Set.ncard_le_ncard_of_injOn g (fun b hb => hb) hgi.injOn (Set.toFinite _)
    · rintro S a b hS - - - ⟨r, hr, r', hr', h⟩
      have e : (S.map ((I.map fun i => [row i])[·])).flatten = (S.map g).map row := by
        rw [← flat, List.map_map]
        exact congrArg _ (List.map_congr_left fun k _ => hg k)
      have hS' : ∀ i ∈ S.map g, (i, 1) ∈ d.kept := by
        intro i hi
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
        exact hgk k
      rw [e, performAll_eq_afterRows (InputData.rows_proper hrow (hS.map hgi) hS')] at h
      rw [hg, List.mem_singleton] at hr hr'
      subst hr hr'
      exact InputData.conf_of_meet hrow (hgk a) (hgk b) h
end Pancake.FT
