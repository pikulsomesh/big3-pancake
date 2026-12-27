import PancakeBounds.ScatterFree

/-!
# Links that point down

`turn_down`: the runs of a stack can be turned so that all signs are `true` and the links from a lower to an upper end stay.
-/

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game

variable {α : Type}

def Adj (L : Stack α) (x y : End α) : Prop := ∃ A B, L = A ++ x :: y :: B

theorem Adj.cons {L : Stack α} {x y : End α} (h : Adj L x y) (z : End α) : Adj (z :: L) x y := by
  obtain ⟨A, B, rfl⟩ := h; exact ⟨z :: A, B, rfl⟩
theorem Adj.app {L : Stack α} {x y : End α} (h : Adj L x y) (M : Stack α) : Adj (L ++ M) x y := by
  obtain ⟨A, B, rfl⟩ := h; exact ⟨A, B ++ M, by simp⟩
theorem Adj.pre {L : Stack α} {x y : End α} (h : Adj L x y) (M : Stack α) : Adj (M ++ L) x y := by
  obtain ⟨A, B, rfl⟩ := h; exact ⟨M ++ A, B, by simp⟩
theorem Adj.uncons {L : Stack α} {z x y : End α} (h : Adj (z :: L) x y) : (x = z ∧ ∃ B, L = y :: B) ∨ Adj L x y := by
  obtain ⟨A, B, h⟩ := h
  cases A with
  | nil => simp at h; exact .inl ⟨h.1.symm, B, h.2⟩
  | cons a A => simp at h; exact .inr ⟨A, B, h.2⟩

def tt (x : End α) : End α := (x.1, true)

/-- the runs of `false` are turned over; `acc` is the run that is being read -/
def go : Stack α → Stack α → Stack α
  | [], acc => acc
  | x :: L, acc => if x.2 then acc ++ x :: go L [] else go L (tt x :: acc)

theorem go_pos (L acc : Stack α) (h : ∀ x ∈ acc, x.2 = true) : ∀ x ∈ go L acc, x.2 = true := by
  induction L generalizing acc with
  | nil => exact h
  | cons x L ih =>
    unfold go
    split_ifs with h1
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h y hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact h1
        · exact ih [] (by simp) y hy
    · exact ih _ (by intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exacts [rfl, h y hy])

theorem go_perm (L acc : Stack α) : ((go L acc).map Prod.fst).Perm ((acc ++ L).map Prod.fst) := by
  induction L generalizing acc with
  | nil => simp [go]
  | cons x L ih =>
    unfold go
    split_ifs with h1
    · have := ih []
      simp only [List.map_append, List.map_cons, List.nil_append] at *
      exact (this.cons _).append_left _
    · refine (ih _).trans ?_
      simp only [List.map_append, List.map_cons, List.cons_append, tt]
      exact List.perm_middle.symm

theorem go_acc (L acc : Stack α) {x y : End α} (h : Adj acc x y) : Adj (go L acc) x y := by
  induction L generalizing acc with
  | nil => exact h
  | cons z L ih =>
    unfold go
    split_ifs
    · exact h.app _
    · exact ih _ (h.cons _)

theorem go_adj (L acc : Stack α) : (∀ x y, Adj L x y → x.2 = true → y.2 = true → Adj (go L acc) x y) ∧
    (∀ x y, Adj L x y → x.2 = false → y.2 = false → Adj (go L acc) (tt y) (tt x)) := by
  induction L generalizing acc with
  | nil => constructor <;> · rintro x y ⟨A, B, h⟩; simp at h
  | cons z L ih =>
    constructor
    · intro x y h hx hy
      unfold go
      rcases h.uncons with ⟨rfl, B, rfl⟩ | h
      · rw [ite_eq_left hx]
        refine Adj.pre ⟨[], ?_⟩ _
        exact ⟨go B [], by simp [go, hy]⟩
      · split_ifs with h1
        · exact (((ih []).1 x y h hx hy).cons _).pre _
        · exact (ih _).1 x y h hx hy
    · intro x y h hx hy
      unfold go
      rcases h.uncons with ⟨rfl, B, rfl⟩ | h
      · rw [ite_eq_right (by simp [hx])]
        rw [go, ite_eq_right (by simp [hy])]
        exact go_acc _ _ ⟨[], acc, rfl⟩
      · split_ifs with h1
        · exact (((ih []).2 x y h hx hy).cons _).pre _
        · exact (ih _).2 x y h hx hy

theorem turn_down {T : Stack α} (hT : Full T) : ∃ T' : Stack α, Full T' ∧ (∀ x ∈ T', x.2 = true) ∧ ∀ a b, dl a b ∈ links T → dl a b ∈ links T' := by
  refine ⟨go T [], hT.of_perm (by simpa using go_perm T []), go_pos T [] (by simp), fun a b h => ?_⟩
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
  have h3 : Adj T x y := ⟨A, B, h1⟩
  rcases x with ⟨x, sx⟩; rcases y with ⟨y, sy⟩
  rcases Sym2.eq_iff.1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · simp [lower] at h4 h5
    obtain ⟨rfl, rfl⟩ := h4; obtain ⟨rfl, rfl⟩ := h5
    obtain ⟨A, B, h6⟩ := (go_adj T []).1 _ _ h3 rfl rfl
    exact links_iff.2 ⟨A, _, _, B, h6, rfl⟩
  · simp [lower] at h4 h5
    obtain ⟨rfl, rfl⟩ := h4; obtain ⟨rfl, rfl⟩ := h5
    obtain ⟨A, B, h6⟩ := (go_adj T []).2 _ _ h3 rfl rfl
    exact links_iff.2 ⟨A, _, _, B, h6, rfl⟩

theorem link_eq {x y : End α} (hx : x.2 = true) (hy : y.2 = true) : s(lower x, y) = dl x.1 y.1 := by
  rcases x with ⟨x, sx⟩; rcases y with ⟨y, sy⟩
  simp only at hx hy; subst hx; subst hy; rfl

/-- the links of a stack with all signs `true` -/
theorem dl_below {T : Stack α} (hT : ∀ x ∈ T, x.2 = true) {a b : α} : dl a b ∈ links T ↔ Below T a b := by
  constructor
  · intro h
    obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
    have hx := hT x (by rw [h1]; simp)
    have hy := hT y (by rw [h1]; simp)
    rcases Sym2.eq_iff.1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨A.map Prod.fst, B.map Prod.fst, by rw [h1]; simp [← h5, show x.1 = a from (congrArg Prod.fst h4).symm]⟩
    · have := congrArg Prod.snd h4; simp [hy] at this
  · rintro ⟨A, B, h⟩
    obtain ⟨A', C, h1, h2, h3⟩ := List.map_eq_append_iff.1 h
    obtain ⟨x, C, rfl, h4, h5⟩ := List.map_eq_cons_iff.1 h3
    obtain ⟨y, C, rfl, h6, h7⟩ := List.map_eq_cons_iff.1 h5
    refine links_iff.2 ⟨A', x, y, C, h1, ?_⟩
    have hx := hT x (by rw [h1]; simp)
    have hy := hT y (by rw [h1]; simp)
    rw [← h4, ← h6]
    exact (link_eq hx hy).symm

theorem dir_links {T : Stack α} (hT : ∀ x ∈ T, x.2 = true) {l : Sym2 (End α)} (hl : l ∈ links T) : ∃ a b, l = dl a b ∧ Below T a b := by
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 hl
  have hx := hT x (by rw [h1]; simp)
  have hy := hT y (by rw [h1]; simp)
  have : l = dl x.1 y.1 := h2.trans (link_eq hx hy)
  exact ⟨x.1, y.1, this, (dl_below hT).1 (this ▸ hl)⟩

end Pancake.FT.Scat
