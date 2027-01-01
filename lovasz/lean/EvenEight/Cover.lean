import EvenSmall.Count

/-! Cuts on the double cover of a system of triples, for degree 8, when small sets have large cuts. -/

namespace EvenEight

universe u

open Finset HardCase Explode EvenAll ExplodeSharp EvenSmall
open Classical

set_option linter.unusedSectionVars false

/-- A system of triples of degree 8 with better bounds for small sets. -/
structure SysE {V T : Type u} [Fintype V] [Fintype T] (σ : T → Finset V) (w : V → ℕ) (u : ℕ) :
    Prop extends SysB σ w 4 u where
  cut4 : ∀ A : Finset V, ∑ x ∈ A, w x = 4 → u * 11 ≤ cutc σ A + u * pw w A
  cut5 : ∀ A : Finset V, 5 ≤ ∑ x ∈ A, w x → 4 ≤ ∑ x ∈ Aᶜ, w x → u * 12 ≤ cutc σ A + u * pw w A
  two4 : ∀ F : Finset V, (∀ x ∈ F, w x = 1) → F.card = 4 →
    (univ.filter fun t => (σ t ∩ F).card = 2).card ≤ u * 4
  two5 : ∀ F : Finset V, (∀ x ∈ F, w x = 1) → F.card = 5 →
    (univ.filter fun t => (σ t ∩ F).card = 2).card ≤ u * 7

/-- lower bound for the cut of a set with `p ≤ 2` pairs and `x` single points -/
def G4 (p x : ℕ) : ℕ := ([0, 4, 7, 9, 11, 12].getD (min (2 * p + x) 5) 0) - p

/-- The same for any number of pairs, where `y` single points are outside. -/
def Gc4 (p x y : ℕ) : ℕ := if p ≤ 2 then G4 p x else G4 (4 - p) y

/-- lower bound for twice the cut of a set with `a` vertices over pairs and `o` others -/
def T4 (a o : ℕ) : ℕ := ([[0, 8, 14, 18, 22, 24], [6, 12, 17, 20, 22, 23], [9, 14, 17, 19, 21, 22],
  [11, 14, 15, 15, 17, 18], [9, 11, 11, 9, 11, 12], [15, 15, 14, 11, 11, 11], [18, 17, 14, 10, 10, 10],
  [20, 17, 12, 6, 6, 6], [18, 14, 8, 0, 0, 0]].getD a []).getD (min o 5) 0

lemma G4_min (p x : ℕ) : G4 p x = G4 p (min x 5) := by
  unfold G4
  rw [show min (2 * p + x) 5 = min (2 * p + min x 5) 5 by omega]

lemma Gc4_min (p x y : ℕ) : Gc4 p x y = Gc4 p (min x 5) (min y 5) := by
  unfold Gc4; rw [G4_min p x, G4_min (4 - p) y]

lemma T4_min (a o : ℕ) : T4 a o = T4 a (min o 5) := by
  unfold T4; rw [Nat.min_assoc, Nat.min_self]

lemma facts4 {f m o y : ℕ} (hfm : f ≤ m) (hm : m ≤ 4) (he : 3 ≤ o + y) :
    T4 (f + m) o ≤ Gc4 f o y + Gc4 m o y := by
  have key : ∀ m : Fin 5, ∀ f : Fin 5, ∀ o : Fin 6, ∀ y : Fin 6, f.1 ≤ m.1 → 3 ≤ o.1 + y.1 →
      T4 (f.1 + m.1) o.1 ≤ Gc4 f.1 o.1 y.1 + Gc4 m.1 o.1 y.1 := by decide
  rw [T4_min, Gc4_min f, Gc4_min m]
  exact key ⟨m, by omega⟩ ⟨f, by omega⟩ ⟨min o 5, by omega⟩ ⟨min y 5, by omega⟩ hfm
    (by simp only; omega)

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {u : ℕ}

/-- The cut of a set with at most half of the pairs. -/
lemma cut_half4 (S : SysE σ w u) (X : Finset V) (h : pw w X ≤ 2) :
    u * G4 (pw w X) (ow w X) ≤ cutc σ X := by
  have h1 := cut_pairs S.toSysC X
  have h2 := wt_eq S.toSysC X
  have h3 := wt_eq S.toSysC Xᶜ
  have h4 := pw_compl S.toSysB X
  have h5 := S.cut4 X
  have h6 := S.cut5 X
  rw [h2] at h1 h5 h6
  rw [h3] at h6
  generalize pw w X = p at *
  generalize ow w X = x at *
  have key : ∀ g : ℕ, 2 * g + (2 * p + x) * (2 * p + x) ≤ 2 * 4 * (2 * p + x) + x →
      u * g ≤ cutc σ X := by
    intro g hg
    have := Nat.mul_le_mul_left u hg
    rw [mul_add] at this
    have e : u * (2 * g) = 2 * (u * g) := by ring
    omega
  have fin : ∀ g : ℕ, u * (g + p) ≤ cutc σ X + u * p → u * g ≤ cutc σ X := by
    intro g hg; rw [mul_add] at hg; omega
  rcases (by omega : 2 * p + x = 0 ∨ 2 * p + x = 1 ∨ 2 * p + x = 2 ∨ 2 * p + x = 3 ∨ 2 * p + x = 4 ∨
    5 ≤ 2 * p + x) with h7 | h7 | h7 | h7 | h7 | h7
  · refine key _ ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ x = 0 := by omega
    decide
  · refine key _ ?_
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ x = 1 := by omega
    decide
  · refine key _ ?_
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : p = 0 ∧ x = 2 ∨ p = 1 ∧ x = 0 := by omega
    all_goals decide
  · refine key _ ?_
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : p = 0 ∧ x = 3 ∨ p = 1 ∧ x = 1 := by omega
    all_goals decide
  · refine fin _ (le_of_eq_of_le ?_ (h5 h7))
    congr 1
    unfold G4; rw [h7]; simp; omega
  · refine fin _ (le_of_eq_of_le ?_ (h6 h7 (by omega)))
    congr 1
    unfold G4; rw [Nat.min_eq_right h7]; simp; omega

/-- The cut of any set. -/
lemma cut_any4 (S : SysE σ w u) (X : Finset V) :
    u * Gc4 (pw w X) (ow w X) (ow w Xᶜ) ≤ cutc σ X := by
  have h1 := pw_compl S.toSysB X
  unfold Gc4
  split_ifs with h
  · exact cut_half4 S X h
  · rw [← cutc_compl, show 4 - pw w X = pw w Xᶜ by omega]
    exact cut_half4 S _ (by omega)

/-- **The cuts on the double cover.** -/
lemma cut_cover4 (E : Dbl σ w τ π κ kT) (S : SysE σ w u) (A : Finset V') :
    ∃ c, T4 (av π w A) (ov π w A) ≤ c ∧ u * c ≤ 2 * cutc τ A := by
  have S' := S.toSysB
  obtain ⟨h1, h2⟩ := ov_eq E S' A
  have h3 := ow_compl (w := w) (full π A)
  have h4 := ow_compl (w := w) (A.image π)
  have h5 : pw w (full π A) ≤ pw w (A.image π) := by
    refine card_le_card (filter_subset_filter _ fun W hW => ?_)
    obtain ⟨x, rfl⟩ := E.surj W
    exact (mem_met E S' A x).2 (Or.inl ((mem_full E S' A x).1 hW).1)
  have h6 := cut_any4 S (full π A)
  have h7 := cut_any4 S (A.image π)
  have h8 := cut_two E S' A
  have h9 := S.one
  rw [← h1] at h3 h6
  rw [← h2] at h4 h7
  rw [show ow w (full π A)ᶜ = ow w (A.image π)ᶜ by omega] at h6
  refine ⟨_, av_eq E S' A ▸ facts4 (y := ow w (A.image π)ᶜ) h5 (pw_le S' _) (by omega), ?_⟩
  rw [mul_add]
  exact (Nat.add_le_add h6 h7).trans h8

/-- Few triples with two vertices in a small part without vertices over pairs. -/
lemma cQ_small (E : Dbl σ w τ π κ kT) (S : SysE σ w u) (N : Normal τ) (Y : N.P)
    (h0 : ap N π w Y = 0) : (sz N Y = 4 → cQ N Y ≤ u * 4) ∧ (sz N Y = 5 → cQ N Y ≤ u * 7) := by
  set F := univ.filter fun x => N.π x = Y with hF
  have h1 : ∀ x ∈ F, w (π x) = 1 := by
    intro x hx
    refine (S.w12 (π x)).resolve_right fun h => ?_
    rw [ap, av, card_eq_zero] at h0
    exact notMem_empty x (h0 ▸ mem_filter.2 ⟨hx, h⟩)
  have h2 : Set.InjOn π F := fun x hx y _ h => (E.one x y (h1 x hx) h).symm
  have h3 : (F.image π).card = sz N Y := card_image_of_injOn h2
  have h4 : ∀ x ∈ F.image π, w x = 1 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.1 hx; exact h1 y hy
  have h5 : ∀ t, (σ t ∩ F.image π).card = ct N Y t := by
    intro t
    have e : σ t ∩ F.image π = ((τ t).filter fun x => N.π x = Y).image π := by
      ext W
      rw [mem_inter, E.im, mem_image, mem_image, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, y, hy, h⟩
        obtain rfl := E.one y x (h1 y hy) h
        exact ⟨x, mem_filter.2 ⟨hx, (mem_filter.1 hy).2⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hx, h⟩ := mem_filter.1 hx
        exact ⟨⟨x, hx, rfl⟩, x, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
    rw [e, card_image_of_injOn (h2.mono fun x hx => ?_), ct]
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hx)).2⟩)
  have h6 : cQ N Y = (univ.filter fun t => (σ t ∩ F.image π).card = 2).card := by
    rw [cQ, card_filter]
    exact sum_congr rfl fun t _ => by rw [h5]
  rw [h6, ← h3]
  exact ⟨S.two4 _ h4, S.two5 _ h4⟩

end EvenEight
