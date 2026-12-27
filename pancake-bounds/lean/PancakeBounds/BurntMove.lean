import PancakeBounds.BurntPlay

/-!
# A piece has a move, or it waits for a used piece
-/

namespace Pancake.FT
open Pancake.Rows
open scoped Classical

variable {α : Type} {P : Par} {G H X₀ E₀ X E : Links α} {Q : Stack α} {n₀ : ℕ} {v₀ : ℤ} {U F T W D : List (Stack α)}
  {c₁ c₂ : List (Row α)} {j : ℕ}

theorem suff {A M N : Stack α} {a : End α} (h : A ++ [a] = M ++ N) (hN : N ≠ []) : ∃ N₂, N = N₂ ++ [a] := by
  rcases List.eq_nil_or_concat N with rfl | ⟨N₂, b, rfl⟩
  · exact absurd rfl hN
  · rw [List.concat_eq_append, ← List.append_assoc] at h
    have := (List.append_inj' h rfl).2
    exact ⟨N₂, by rw [this, List.concat_eq_append]⟩

theorem mem_end {p : Stack α} {y : End α} (h : y.1 ∈ p.map Prod.fst) : y ∈ p ∨ ∃ w ∈ p, y = lower w := by
  obtain ⟨w, hw, h⟩ := List.mem_map.1 h
  rcases eq_or_lower_end h.symm with h | h
  · exact .inl (h ▸ hw)
  · exact .inr ⟨w, hw, h⟩

/-- the end `y` waits in a used piece for the piece `p` -/
def Waits (H X : Links α) (L : List (Stack α)) (p : Stack α) : Prop :=
  ∃ y ∈ Al H X, y.1 ∈ nm L ∧ ∃ z : End α, s(z, y) ∈ H ∧ z.1 ∈ p.map Prod.fst

/-- the partner lies in the other piece `p'` -/
theorem Game.other [Fintype α] {A₀ B p' : Stack α} {a z w f' : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((A₀ ++ [a] ++ z :: B) :: p' :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (h1 : s(lower a, z) ∈ X) (hw : w ∈ p') (h2 : s(lower w, f') ∈ X) (hH : s(z, lower w) ∈ H)
    (hB : ∀ x ∈ B, x ∉ Al H X) (hs : al (Al H X) (z :: B) ≤ P.s) :
    Moved P G H X₀ E₀ n₀ v₀ (U.length + 2) j := by
  obtain ⟨M, V₀, rfl⟩ := List.append_of_mem hw
  have hm : M ++ w :: V₀ ∈ ((A₀ ++ [a] ++ z :: B) :: (M ++ w :: V₀) :: U) ++ F ++ D := by simp
  obtain ⟨V, rfl⟩ := nbr_right (g.R.pnd hm) (g.R.piece hm (.inl h2) (by simp [lower]))
  rw [show M ++ w :: f' :: V = M ++ [w] ++ f' :: V by simp] at g
  exact g.touch C h1 h2 hH hB hs

theorem Game.move₁ [Fintype α] {p : Stack α} (g : Game P G H X₀ E₀ n₀ v₀ (p :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (hc : 4 * P.a + 4 * P.b + 1 ≤ P.b * (P.s - 6)) (h : ∃ z ∈ p, z ∈ Al H X) :
    Waits H X (F ++ D) p ∨ Moved P G H X₀ E₀ n₀ v₀ (U.length + 1) j := by
  obtain ⟨P₀, z, B, rfl, hz, hB⟩ := last_split h
  by_cases hs : P.s ≤ al (Al H X) (z :: B)
  · exact .inr (g.tail C hc hz hB hs)
  have hs : al (Al H X) (z :: B) ≤ P.s := by omega
  have hm : P₀ ++ z :: B ∈ (P₀ ++ z :: B) :: U ++ F ++ D := by simp
  have hnd := g.R.pnd hm
  obtain ⟨⟨f, hf⟩, y, hH, f', hf'⟩ := id hz
  have hy := Al.mate hH C.mH hz
  obtain ⟨A₀, a, rfl, rfl⟩ := nbr_left hnd (g.R.piece hm (.inl hf) (by simp))
  have h1 : s(lower a, z) ∈ X := by rw [Sym2.eq_swap]; exact hf
  have hyU := g.R.full₂.2 y.1
  rw [List.append_assoc, nm_append, List.mem_append] at hyU
  rcases hyU with hyU | hyU
  swap
  · exact .inl ⟨y, hy, hyU, z, hH, by simp⟩
  right
  obtain ⟨p', hp', hyp⟩ := nm_mem.1 hyU
  rcases List.mem_cons.1 hp' with rfl | hp'
  · -- in the same piece
    have hzy : z.1 ≠ y.1 := link_ne C.hQ (C.sub hH)
    have hsplit : y.1 ∈ (A₀ ++ [a]).map Prod.fst ∨ y.1 ∈ B.map Prod.fst := by
      rw [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hyp
      rcases hyp with h | h | h
      · exact .inl h
      · exact absurd h.symm hzy
      · exact .inr h
    rcases hsplit with h | h
    · rcases mem_end h with h0 | ⟨w, h0, rfl⟩
      · obtain ⟨M₀, N₀, h3⟩ := List.append_of_mem h0
        have e : A₀ ++ [a] ++ z :: B = M₀ ++ y :: (N₀ ++ z :: B) := by rw [h3]; simp
        have hl := g.R.piece hm (.inl hf') (by rw [e]; simp)
        rw [e] at hl hnd
        obtain ⟨M, u, rfl, rfl⟩ := nbr_left hnd hl
        obtain ⟨N₂, h4⟩ := suff h3 (by simp)
        rw [show A₀ ++ [a] ++ z :: B = M ++ [u] ++ (y :: N₀ ++ z :: B) by rw [h3]; simp] at g
        exact g.turn C rfl h4 h1 (by rw [Sym2.eq_swap]; exact hf') hH hB
      · obtain ⟨M₀, N₀, h3⟩ := List.append_of_mem h0
        have e : A₀ ++ [a] ++ z :: B = M₀ ++ w :: (N₀ ++ z :: B) := by rw [h3]; simp
        have hl := g.R.piece hm (.inl hf') (by rw [e]; simp [lower])
        rw [e] at hl hnd
        obtain ⟨V, h4⟩ := nbr_right hnd hl
        cases N₀ with
        | nil =>
          have h5 : a = w := by simpa using (List.append_inj' h3 rfl).2
          subst h5
          exact absurd hH fun h => Set.disjoint_left.1 (g.disH C) hf h
        | cons c N₀ =>
          obtain rfl := (List.cons.inj h4).1
          obtain ⟨N₂, h5⟩ := suff (M := M₀ ++ [w]) (N := c :: N₀) (by rw [h3]; simp) (by simp)
          rw [show A₀ ++ [a] ++ z :: B = M₀ ++ [w] ++ (c :: N₀ ++ z :: B) by rw [h3]; simp] at g
          exact g.same C rfl h5 h1 hf' hH
    · rcases mem_end h with h0 | ⟨w, h0, rfl⟩
      · exact absurd hy (hB y h0)
      · obtain ⟨K, V₀, rfl⟩ := List.append_of_mem h0
        have e : A₀ ++ [a] ++ z :: (K ++ w :: V₀) = (A₀ ++ [a] ++ z :: K) ++ w :: V₀ := by simp
        have hl := g.R.piece hm (.inl hf') (by rw [e]; simp [lower])
        rw [e] at hl hnd
        obtain ⟨V, rfl⟩ := nbr_right hnd hl
        have hin : links (z :: K ++ [w]) ⊆ X ∪ E := by
          refine Set.Subset.trans ?_ (g.R.pieceX hm)
          intro l hl
          have := links_append_right (A₀ ++ [a]) (links_append_left (f' :: V) hl)
          simpa using this
        obtain ⟨l, hl1, hl2⟩ : ∃ l ∈ links (z :: K ++ [w]), l ∈ X := by
          by_contra h5
          push Not at h5
          have hEH : E ⊆ H := by rw [g.R.hE]; exact Set.union_subset g.hEH g.R.h₂
          exact no_ring C.hQ (N := z :: K ++ [w]) rfl rfl
            (fun l hl => C.sub (hEH ((hin hl).resolve_left (h5 l hl)))) (C.sub hH)
        obtain ⟨M₁, x, y', M₂, h6, rfl⟩ := links_iff.1 hl1
        have h6' : z :: K ++ [w] = (M₁ ++ [x]) ++ y' :: M₂ := by rw [h6]; simp
        obtain ⟨K₂, h7⟩ := suff (A := z :: K) h6' (by simp)
        obtain ⟨K₁, h8⟩ : ∃ K₁, M₁ ++ [x] = z :: K₁ := by
          cases M₁ with
          | nil => exact ⟨[], by rw [(List.cons.inj h6').1]; rfl⟩
          | cons c M₁ => exact ⟨M₁ ++ [x], by rw [(List.cons.inj h6').1]; rfl⟩
        have h9 : K ++ [w] = K₁ ++ y' :: M₂ := by
          rw [h8] at h6'; exact (List.cons.inj h6').2
        have hy' : y' ∈ K ++ w :: f' :: V := by
          have : y' ∈ K ++ [w] := by rw [h9]; simp
          simp at this ⊢; tauto
        have e2 : A₀ ++ [a] ++ z :: (K ++ w :: f' :: V) = A₀ ++ [a] ++ (M₁ ++ [x] ++ (y' :: M₂ ++ f' :: V)) := by
          have : z :: (K ++ w :: f' :: V) = (z :: K ++ [w]) ++ f' :: V := by simp
          rw [this, h6']; simp
        rw [e2] at g
        exact g.ring C h8 h7 hl2 h1 hf' hH (hB f' (by simp)) (hB y' hy')
  · -- in another piece
    obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem hp'
    have g1 := g.perm (U' := p' :: (A₀ ++ [a] ++ z :: B) :: (U₁ ++ U₂)) (by
      exact (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _))
    have hlen : (U₁ ++ p' :: U₂).length + 1 = (U₁ ++ U₂).length + 2 := by simp; omega
    rw [hlen]
    rcases mem_end hyp with h0 | ⟨w, h0, rfl⟩
    · have g2 := g1.flip.perm (List.Perm.swap _ _ _)
      have h3 : lower y ∈ rv p' := by
        simp only [rv, List.mem_reverse, List.mem_map]; exact ⟨y, h0, rfl⟩
      exact g2.other C (w := lower y) h1 h3 (by rw [lower_lower_end]; exact hf') (by rw [lower_lower_end]; exact hH) hB hs
    · exact (g1.perm (List.Perm.swap _ _ _)).other C h1 h0 hf' hH hB hs

/-- **Every piece with an end that is alive has a move, or it waits for a used piece.** -/
theorem Game.move [Fintype α] {p : Stack α} (g : Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (hc : 4 * P.a + 4 * P.b + 1 ≤ P.b * (P.s - 6)) (hp : p ∈ U) (h : 0 < al (Al H X) p) :
    Waits H X (F ++ D) p ∨ Moved P G H X₀ E₀ n₀ v₀ U.length j := by
  obtain ⟨U₁, U₂, rfl⟩ := List.append_of_mem hp
  have g1 := g.perm (U' := p :: (U₁ ++ U₂)) List.perm_middle
  have hlen : (U₁ ++ p :: U₂).length = (U₁ ++ U₂).length + 1 := by simp; omega
  rw [hlen]
  rcases al_pos h with h | ⟨z, hz, h⟩
  · exact g1.move₁ C hc h
  · rcases g1.flip.move₁ C hc ⟨lower z, by simp only [rv, List.mem_reverse, List.mem_map]; exact ⟨z, hz, rfl⟩, h⟩ with h | h
    · obtain ⟨y, h1, h2, z, h3, h4⟩ := h
      exact .inl ⟨y, h1, h2, z, h3, mem_rv_fst.1 h4⟩
    · exact .inr h

end Pancake.FT
