import PancakeBounds.LongInput
import PancakeBounds.JoinWindow

/-!
# The first half with rows chosen from the state: layouts and states

The letters are `0, …, n - 1`, the target is the line of the letters, and `d` is the start stack, cut at walls. A layout (`Lay`) says which
neighbours of the target stay together in a block, and to which operation a block belongs. `Lay.sta S σ` are the links after
the operations `S`, if the letters inside the blocks lie as `σ` says. Every such state is that of a stack (`Lay.real`), and its
pieces are simple (`Lay.piece`): going down from two letters of a piece one comes to the same missing link, or to two
letters of one finished block.
-/

namespace Pancake.FT
open Pancake.Rows

/-- two free ends of different pieces can be joined -/
theorem real_add {α : Type} {H : Links α} (hH : ∃ T, Full T ∧ Realizes T H) {e f : End α} (he : Free H e) (hf : Free H f)
    (h : ¬ SamePiece H e.1 f.1) : ∃ T, Full T ∧ Realizes T (H ∪ {s(e, f)}) := by
  obtain ⟨T, hT, hR⟩ := hH
  obtain ⟨U, X, x, h1, h2, h3, h4⟩ := extract he (hT.2 e.1)
  have hf' : f.1 ∈ U.map Prod.fst := by
    have := h2.symm.subset (hT.2 f.1)
    rw [List.map_append, List.mem_append] at this
    refine this.resolve_right fun hc => ?_
    obtain ⟨p, hp, hp'⟩ := List.mem_map.1 hc
    exact h (hp' ▸ h4 p hp)
  obtain ⟨V, Y, y, g1, g2, g3, -⟩ := extract hf hf'
  have e1 : rv (Y ++ [y]) = f :: rv Y := by rw [← g1]; simp [rv, lower]
  have hp : ((V ++ ((X ++ [x]) ++ rv (Y ++ [y]))).map Prod.fst).Perm (T.map Prod.fst) := by
    refine .trans ?_ h2
    have a1 : ((V ++ ((X ++ [x]) ++ rv (Y ++ [y]))).map Prod.fst).Perm ((V ++ (Y ++ [y]) ++ (X ++ [x])).map Prod.fst) := by
      rw [List.append_assoc V (Y ++ [y]), List.map_append, List.map_append (l₁ := V)]
      refine List.Perm.append_left _ ?_
      rw [List.map_append (l₁ := X ++ [x]), List.map_append (l₁ := Y ++ [y])]
      exact ((map_rv _).append_left _).trans List.perm_append_comm
    refine a1.trans ?_
    rw [List.map_append, List.map_append (l₁ := U)]
    exact g2.append_right _
  refine ⟨_, ⟨hp.nodup_iff.2 hT.1, fun a => hp.symm.subset (hT.2 a)⟩, ?_⟩
  rintro l (hl | hl)
  · rcases h3 l hl (hR hl) with a | a
    · rcases g3 l hl a with a | a
      · exact links_left _ a
      · exact links_right _ (links_right _ (links_turned a))
    · exact links_right _ (links_left _ a)
  · rw [Set.mem_singleton_iff.1 hl, e1]
    exact links_right _ ⟨e, f, rfl, X, x, f, rv Y, by simp, .inl ⟨h1, rfl⟩⟩

namespace Adapt
open Long
variable {n K N : ℕ}

/-- `gl`: the letters that stay together with the next one in the target; `own`: the operation of a block -/
structure Lay (d : Line (Fin n) n K) (N : ℕ) where
  gl : Set (Fin n)
  own : Fin n → Fin N
  own_eq : ∀ x ∈ gl, ∀ y : Fin n, (y : ℕ) = x + 1 → own y = own x
  kept : ∀ x, (x ∈ gl ∨ ∃ x' ∈ gl, (x : ℕ) = x' + 1) → x ∈ d.kept
  /-- the letter above an inner letter lies in a block of the same operation -/
  above : ∀ w ∈ gl, (∃ x ∈ gl, (w : ℕ) = x + 1) →
    ∃ a, (a ∈ gl ∨ ∃ x ∈ gl, (a : ℕ) = x + 1) ∧ d.nx a = w ∧ own a = own w

/-- the contacts of the letters in `A` with the next ones -/
def con (A : Set (Fin n)) (σ : Fin n → Bool) : Links (Fin n) :=
  {l | ∃ x ∈ A, ∃ y : Fin n, (y : ℕ) = x + 1 ∧ l = s((x, !σ x), (y, σ y))}

/-- how many letters before `z` are not in `A`: this number is the same for two letters exactly if they are joined by contacts -/
noncomputable def ph (A : Set (Fin n)) (z : Fin n) : ℕ := {y : Fin n | y < z ∧ y ∉ A}.ncard

theorem ph_mono {A : Set (Fin n)} {u v : Fin n} (h : u ≤ v) : ph A u ≤ ph A v :=
  Set.ncard_le_ncard (fun _ hy => ⟨hy.1.trans_le h, hy.2⟩) (Set.toFinite _)
theorem ph_lt {A : Set (Fin n)} {u v : Fin n} (h : u < v) (hu : u ∉ A) : ph A u < ph A v :=
  Set.ncard_lt_ncard ⟨fun _ hy => ⟨hy.1.trans h, hy.2⟩, fun hs => lt_irrefl u (hs ⟨h, hu⟩).1⟩ (Set.toFinite _)
theorem ph_succ {A : Set (Fin n)} {x y : Fin n} (h : (y : ℕ) = x + 1) (hx : x ∈ A) : ph A y = ph A x := by
  unfold ph; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Fin.lt_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : (z : ℕ) ≠ x := fun e => h2 (Fin.ext e ▸ hx)
    omega
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
/-- a letter without contacts is alone -/
theorem ph_eq {A : Set (Fin n)} {u v : Fin n} (h : ph A u = ph A v) (h1 : v ∉ A) (h2 : ∀ x ∈ A, (v : ℕ) ≠ x + 1) : u = v := by
  rcases lt_trichotomy u v with h3 | h3 | h3
  · have hv : 0 < (v : ℕ) := by have : (u : ℕ) < v := h3; omega
    let x : Fin n := ⟨v - 1, by omega⟩
    have hx : x ∉ A := fun hx => h2 x hx (by simp [x]; omega)
    have a1 : u ≤ x := by have : (u : ℕ) < v := h3; simp only [Fin.le_def, x]; omega
    have a2 : x < v := by simp only [Fin.lt_def, x]; omega
    have := ph_lt a2 hx; have := ph_mono (A := A) a1; omega
  · exact h3
  · have := ph_lt h3 h1; omega

variable {d : Line (Fin n) n K}

/-- **Pieces.** Going down from two letters of one piece one comes to letters that are joined by contacts. -/
theorem piece_con {R A : Set (Fin n)} (hR : ∀ a, a ∉ d.kept → a ∈ R) (σ : Fin n → Bool)
    (hA : ∀ x ∈ A, x ∈ R ∧ ∀ y : Fin n, (y : ℕ) = x + 1 → y ∈ R) {a b u v : Fin n} (h : SamePiece (d.H R (con A σ)) a b)
    (hu : d.Stop R a u) (hv : d.Stop R b v) : ph A u = ph A v := by
  refine Line.piece_const hR (ph A) ?_ h hu hv
  have key : ∀ x ∈ A, ∀ y : Fin n, (y : ℕ) = x + 1 → ∀ u v, d.Stop R x u → d.Stop R y v → ph A u = ph A v := by
    intro x hx y hy u v h1 h2
    obtain ⟨h3, h4⟩ := hA x hx
    rw [h1.unique (.self h3), h2.unique (.self (h4 y hy)), ph_succ hy hx]
  rintro e f ⟨x, hx, y, hy, h⟩ u v h1 h2
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key x hx y hy u v h1 h2
  · exact (key x hx y hy v u h2 h1).symm

namespace Lay
variable (L : Lay d N)

/-- a letter of a block -/
def Bl (a : Fin n) : Prop := a ∈ L.gl ∨ ∃ x ∈ L.gl, (a : ℕ) = x + 1

/-- the first letter of a block has its lower end inside, and so has the last one -/
def Sg (σ : Fin n → Bool) : Prop :=
  (∀ x ∈ L.gl, (¬ ∃ x' ∈ L.gl, (x : ℕ) = x' + 1) → σ x = false) ∧
    ∀ y, y ∉ L.gl → (∃ x ∈ L.gl, (y : ℕ) = x + 1) → σ y = true

/-- the letters whose lower link is missing after the operations `S` -/
def R (S : Set (Fin N)) : Set (Fin n) := {a | a ∉ d.kept ∨ L.Bl a ∧ L.own a ∈ S}
def A (S : Set (Fin N)) : Set (Fin n) := {x | x ∈ L.gl ∧ L.own x ∈ S}
/-- the links after the operations `S` -/
def sta (S : Set (Fin N)) (σ : Fin n → Bool) : Links (Fin n) := d.H (L.R S) (con (L.A S) σ)

variable {L}

theorem R_walls (S : Set (Fin N)) : ∀ a, a ∉ d.kept → a ∈ L.R S := fun _ h => .inl h
theorem A_R {S : Set (Fin N)} : ∀ x ∈ L.A S, x ∈ L.R S ∧ ∀ y : Fin n, (y : ℕ) = x + 1 → y ∈ L.R S := fun x hx =>
  ⟨.inr ⟨.inl hx.1, hx.2⟩, fun y hy => .inr ⟨.inr ⟨x, hx.1, hy⟩, by rw [L.own_eq x hx.1 y hy]; exact hx.2⟩⟩

theorem nx_inj {a b : Fin n} (ha : a ∈ d.kept) (hb : b ∈ d.kept) (h : d.nx a = d.nx b) : a = b := by
  apply d.pos_inj
  have h1 := d.pos_nx ha; have h2 := d.pos_nx hb
  rw [h] at h1; omega

/-- the links that are not cut leave all ends free that the contacts need -/
theorem free_upper {S : Set (Fin N)} {x : Fin n} (hx : L.Bl x) (hS : L.own x ∈ S) (b : Bool)
    (h1 : x ∈ L.gl → (¬ ∃ x' ∈ L.gl, (x : ℕ) = x' + 1) → b = true) (h2 : x ∉ L.gl → b = true) {a : Fin n}
    (ha : a ∉ L.R S) (f : End (Fin n)) : s((x, b), f) ≠ d.lk a := by
  have hk : a ∈ d.kept := by by_contra h; exact ha (.inl h)
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h3
    exact ha (.inr ⟨hx, hS⟩)
  · obtain ⟨h4, rfl⟩ := Prod.mk.inj h3
    have h5 : x ∈ L.gl := by by_contra h5; exact absurd (h2 h5) (by simp)
    have h6 : ∃ x' ∈ L.gl, (x : ℕ) = x' + 1 := by by_contra h6; exact absurd (h1 h5 h6) (by simp)
    obtain ⟨a', h7, h8, h9⟩ := L.above x h5 h6
    have := nx_inj hk (L.kept a' h7) (h4.symm.trans h8.symm)
    subst this
    exact ha (.inr ⟨h7, h9 ▸ hS⟩)

theorem line_real : Realizes (lineStack d.pos fun _ => false) d.G := by
  rintro l ⟨a, ha, rfl⟩
  exact (mem_links_lineStack _ _ _).2 ⟨a, d.nx a, d.pos_nx ha, rfl⟩

/-- **Every state is that of a stack.** -/
theorem real {σ : Fin n → Bool} (hσ : L.Sg σ) (S : Set (Fin N)) : ∃ T, Full T ∧ Realizes T (L.sta S σ) := by
  classical
  have key : ∀ A : Finset (Fin n), (∀ x ∈ A, x ∈ L.A S) → ∃ T, Full T ∧ Realizes T (d.H (L.R S) (con (A : Set (Fin n)) σ)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨_, lineStack_full d.pos fun _ => false, fun l hl => line_real ?_⟩
      rcases hl with ⟨a, ha, rfl⟩ | ⟨x, hx, -⟩
      · exact ⟨a, by by_contra h; exact ha (.inl h), rfl⟩
      · simp at hx
    | insert x A hxA ih =>
      intro hA
      have hA' : ∀ x ∈ A, x ∈ L.A S := fun y hy => hA y (Finset.mem_insert_of_mem hy)
      have hx := hA x (Finset.mem_insert_self _ _)
      by_cases hlt : (x : ℕ) + 1 < n
      swap
      · obtain ⟨T, h1, h2⟩ := ih hA'
        refine ⟨T, h1, fun l hl => h2 ?_⟩
        rcases hl with h | ⟨z, hz, y, hy, rfl⟩
        · exact .inl h
        · refine .inr ⟨z, ?_, y, hy, rfl⟩
          rcases Finset.mem_insert.1 hz with rfl | hz
          · have := y.2; omega
          · exact hz
      let y : Fin n := ⟨x + 1, hlt⟩
      have hy : (y : ℕ) = x + 1 := rfl
      have hyB : L.Bl y := .inr ⟨x, hx.1, hy⟩
      have hyS : L.own y ∈ S := by rw [L.own_eq x hx.1 y hy]; exact hx.2
      have hfe : Free (d.H (L.R S) (con (A : Set (Fin n)) σ)) (x, !σ x) := by
        rintro f (⟨a, ha, h⟩ | ⟨z, hz, y', hy', h⟩)
        · refine free_upper (.inl hx.1) hx.2 (!σ x) (fun h3 h4 => by rw [hσ.1 x h3 h4]; rfl) (fun h3 => absurd hx.1 h3) ha f h
        · rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
          · obtain rfl := (Prod.mk.inj h3).1; exact hxA hz
          · obtain ⟨rfl, h4⟩ := Prod.mk.inj h3; simp at h4
      have hff : Free (d.H (L.R S) (con (A : Set (Fin n)) σ)) (y, σ y) := by
        rintro f (⟨a, ha, h⟩ | ⟨z, hz, y', hy', h⟩)
        · refine free_upper hyB hyS (σ y) (fun h3 h4 => absurd ⟨x, hx.1, hy⟩ h4) (fun h3 => hσ.2 y h3 ⟨x, hx.1, hy⟩) ha f h
        · rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
          · obtain ⟨h5, h4⟩ := Prod.mk.inj h3
            rw [← h5] at h4; simp at h4
          · obtain h5 := (Prod.mk.inj h3).1
            obtain rfl : x = z := Fin.ext (by rw [← h5] at hy'; omega)
            exact hxA hz
      have hns : ¬ SamePiece (d.H (L.R S) (con (A : Set (Fin n)) σ)) x y := by
        intro h
        have hxR : x ∈ L.R S := (A_R x hx).1
        have hyR : y ∈ L.R S := (A_R x hx).2 y hy
        have h3 := piece_con (R_walls S) σ (A := (A : Set (Fin n))) (fun z hz => A_R z (hA' z hz)) h (.self hxR) (.self hyR)
        have h4 : x < y := by simp only [Fin.lt_def, hy]; omega
        have := ph_lt (A := (A : Set (Fin n))) h4 (by simpa using hxA)
        omega
      obtain ⟨T, h1, h2⟩ := real_add (ih hA') hfe hff hns
      refine ⟨T, h1, fun l hl => h2 ?_⟩
      rcases hl with h | ⟨z, hz, y', hy', rfl⟩
      · exact .inl (.inl h)
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · obtain rfl : y' = y := Fin.ext (by rw [hy', hy])
          exact .inr rfl
        · exact .inl (.inr ⟨z, hz, y', hy', rfl⟩)
  obtain ⟨T, h1, h2⟩ := key (Finset.univ.filter fun x => x ∈ L.A S) (by simp)
  exact ⟨T, h1, by simpa [sta] using h2⟩

/-- the pieces of a state -/
theorem piece {σ : Fin n → Bool} {S : Set (Fin N)} {a b u v : Fin n} (h : SamePiece (L.sta S σ) a b)
    (hu : d.Stop (L.R S) a u) (hv : d.Stop (L.R S) b v) : ph (L.A S) u = ph (L.A S) v :=
  piece_con (R_walls S) σ A_R h hu hv

/-- letters that are joined by contacts belong to one operation -/
theorem own_run {S : Set (Fin N)} {u v : Fin n} (h : ph (L.A S) u = ph (L.A S) v) :
    u = v ∨ L.own u = L.own v ∧ L.Bl u ∧ L.Bl v := by
  have key : ∀ (m : ℕ) (u v : Fin n), (v : ℕ) = u + m → ph (L.A S) u = ph (L.A S) v →
      u = v ∨ L.own u = L.own v ∧ L.Bl u ∧ L.Bl v := by
    intro m
    induction m with
    | zero => intro u v h1 _; exact .inl (Fin.ext (by omega))
    | succ m ih =>
      intro u v h1 h2
      have hu : u ∈ L.A S := by
        by_contra hu
        have := ph_lt (u := u) (v := v) (by simp only [Fin.lt_def]; omega) hu
        omega
      let y : Fin n := ⟨u + 1, by have := v.2; omega⟩
      have hy : (y : ℕ) = u + 1 := rfl
      have h3 := ph_succ hy hu
      have hyB : L.Bl y := .inr ⟨u, hu.1, hy⟩
      have h4 := L.own_eq u hu.1 y hy
      rcases ih y v (by rw [hy]; omega) (h3.trans h2) with h5 | ⟨h5, -, h6⟩
      · rw [← h5]; exact .inr ⟨h4.symm, .inl hu.1, hyB⟩
      · exact .inr ⟨h4.symm.trans h5, .inl hu.1, h6⟩
  rcases le_total u v with h1 | h1
  · exact key (v - u) u v (by have : (u : ℕ) ≤ v := h1; omega) h
  · rcases key (u - v) v u (by have : (v : ℕ) ≤ u := h1; omega) h.symm with h2 | ⟨h2, h3, h4⟩
    · exact .inl h2.symm
    · exact .inr ⟨h2.symm, h4, h3⟩
end Lay
end Adapt
end Pancake.FT
