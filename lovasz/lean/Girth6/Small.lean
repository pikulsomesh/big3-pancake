import Girth6.Cut

/-! A block has at least four hexagons. -/

open Finset

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

omit [DecidableEq H] [Fintype H] in
/-- A symmetry that rotates a given hexagon by a third of a turn. -/
lemma exists_rot (tr : ∀ x y, ∃ g : Sym τ, g.app x = y) (h : H) :
    ∃ g : Sym τ, g.σ h = h ∧ g.fl h = false ∧ ∀ x, g.π h x ≠ x := by
  obtain ⟨g, hg⟩ := tr (h, 0) (h, 2)
  obtain ⟨g', hg'⟩ := tr (h, 0) (h, 1)
  simp only [Sym.app, Prod.mk.injEq] at hg hg'
  have a1 := g.ha h 0; have a2 := g.hb h 0
  have b1 := g'.ha h 0; have b2 := g'.hb h 0
  rw [hg.2] at a1 a2
  rw [hg'.2] at b1 b2
  have key1 : ∀ e : Equiv.Perm (Fin 3), sa 2 = e (sa 0) → sb 2 = e (sb 0) → ∀ x, e x ≠ x := by
    decide
  have key2 : ∀ e : Equiv.Perm (Fin 3), sa 1 = e (sb 0) → sb 1 = e (sa 0) → ∀ x, e (e x) ≠ x := by
    decide
  have key3 : ∀ e : Equiv.Perm (Fin 3), sa 2 = e (sb 0) → sb 2 = e (sa 0) →
      ∀ e' : Equiv.Perm (Fin 3), sa 1 = e' (sa 0) → sb 1 = e' (sb 0) →
      ∀ x, e (e' (e (e' x))) ≠ x := by decide
  cases f : g.fl h
  · rw [f] at a1 a2
    exact ⟨g, hg.1, f, key1 _ (by simpa using a1) (by simpa using a2)⟩
  cases f' : g'.fl h
  · rw [f] at a1 a2
    rw [f'] at b1 b2
    refine ⟨(g.comp g').comp (g.comp g'), ?_, ?_, ?_⟩
    · simp [Sym.comp, hg.1, hg'.1]
    · simp [Sym.comp, hg.1, hg'.1, f, f']
    · have := key3 _ (by simpa using a1) (by simpa using a2) _ (by simpa using b1)
        (by simpa using b2)
      simpa [Sym.comp, hg.1, hg'.1] using this
  · rw [f'] at b1 b2
    refine ⟨g'.comp g', ?_, ?_, ?_⟩
    · simp [Sym.comp, hg'.1]
    · simp [Sym.comp, hg'.1, f']
    · have := key2 _ (by simpa using b1) (by simpa using b2)
      simpa [Sym.comp, hg'.1] using this

open Classical in
/-- The block of `h`. -/
noncomputable def blk (P : H → Fin 3 → Rat2 (H × Bool)) (h : H) : Finset H :=
  univ.filter (Relation.ReflTransGen (Lk P) h)

lemma mem_blk {P : H → Fin 3 → Rat2 (H × Bool)} {h k : H} :
    k ∈ blk P h ↔ Relation.ReflTransGen (Lk P) h k := by simp [blk]

variable {P : H → Fin 3 → Rat2 (H × Bool)}

theorem Good.four_le (G : Good τ) (hP : P ∈ GSol τ) (hn : ∀ h, NC (P h)) (h : H) :
    4 ≤ (blk P h).card := by
  by_contra hlt
  obtain ⟨g, h1, h2, h3⟩ := exists_rot G.trans h
  have hh : h ∈ blk P h := mem_blk.2 .refl
  have hmap : ∀ k ∈ blk P h, g.σ k ∈ blk P h := fun k hk => by
    rw [mem_blk] at *
    have : Relation.ReflTransGen (Lk P) (g.σ h) (g.σ k) :=
      Relation.ReflTransGen.lift g.σ (fun a b hab => g.lk_act G.inv G.ne hP hn hab) _ _ hk
    rwa [h1] at this
  -- the square fixes every hexagon of the block
  have hsq : ∀ k ∈ blk P h, g.σ (g.σ k) = k := by
    intro k hk
    by_contra hne
    have n1 : g.σ k ≠ k := fun e => hne (by rw [e, e])
    have n2 : k ≠ h := fun e => n1 (by rw [e, h1])
    have n3 : g.σ k ≠ h := fun e => n2 (g.σ.injective (by rw [e, h1]))
    have n4 : g.σ (g.σ k) ≠ h := fun e => n3 (g.σ.injective (by rw [e, h1]))
    have n5 : g.σ (g.σ k) ≠ g.σ k := fun e => n1 (g.σ.injective e)
    have hsub : ({h, k, g.σ k, g.σ (g.σ k)} : Finset H) ⊆ blk P h := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hh, hk, hmap _ hk, hmap _ (hmap _ hk)]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n5.symm] at this
    · omega
    · simp [n1.symm, Ne.symm hne]
    · simp [n2.symm, n3.symm, n4.symm]
  let g2 := g.comp g
  refine Sym.no_rot G.inv G.ne (g2.comp g2) hP hn (D := {k | k ∈ blk P h}) ?_ hh
    (fun k hk => mem_blk.1 hk) ?_ ?_
  · intro a ha b hab
    exact mem_blk.2 ((mem_blk.1 ha).tail hab)
  · intro k hk
    have e1 := hsq k hk
    constructor
    · simp [g2, Sym.comp, e1]
    · simp only [g2, Sym.comp, Equiv.trans_apply, e1]
      cases g.fl k <;> cases g.fl (g.σ k) <;> rfl
  · have key : ∀ e : Equiv.Perm (Fin 3), (∀ x, e x ≠ x) → ∀ x, e (e (e (e x))) ≠ x := by decide
    simpa [g2, Sym.comp, h1] using key _ h3

end Girth6
