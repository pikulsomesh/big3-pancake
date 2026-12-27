import PancakeBounds.Game

/-!
# Gluing one link of two stacks, together with a plan

If `s(e, f)` is a link of `P` and of `T`, then the pancake of `f` is taken out (`del`): the pancake of `e` now stands for
both. A plan that keeps the link becomes a plan for the smaller stacks (`works_del`, `classes_del`), and flips
of the smaller stacks are flips of the stacks (`reach_ins`).
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Restart
open Pancake.Rows Pancake.FT.Game

variable {α : Type} [DecidableEq α]

section Glue
variable (e f : End α) (hne : e.1 ≠ f.1)

/-- the end `lower f` becomes the end `e`; the other pancakes keep their ends -/
def ps (x : End α) : End {a // a ≠ f.1} := if hx : x.1 = f.1 then (⟨e.1, hne⟩, e.2) else (⟨x.1, hx⟩, x.2)

/-- the stack without the pancake of `f` -/
def del (T : Stack α) : Stack {a // a ≠ f.1} :=
  T.filterMap fun x => if hx : x.1 = f.1 then none else some (⟨x.1, hx⟩, x.2)

/-- the links after gluing -/
def dn (G : Links α) : Links {a // a ≠ f.1} := {l | ∃ m ∈ G, m ≠ s(e, f) ∧ l = m.map (ps e f hne)}

def pv (v : Visit α) : Visit {a // a ≠ f.1} := (ps e f hne v.1, ps e f hne v.2)
def pr (r : Row α) : Row {a // a ≠ f.1} := r.map (pv e f hne)

variable {e f hne}

theorem ps_ne {x : End α} (hx : x.1 ≠ f.1) : ps e f hne x = (⟨x.1, hx⟩, x.2) := dite_eq_right hx
theorem ps_eq {x : End α} (hx : x.1 = f.1) : ps e f hne x = (⟨e.1, hne⟩, e.2) := dite_eq_left hx

theorem end_cases {x y : End α} (h : x.1 = y.1) : x = y ∨ x = lower y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only at h; subst h
  cases b <;> cases d <;> simp [lower]

theorem ps_inj {x y : End α} (h1 : x ≠ e) (h2 : x ≠ f) (h3 : y ≠ e) (h4 : y ≠ f)
    (h : ps e f hne x = ps e f hne y) : x = y := by
  by_cases hx : x.1 = f.1 <;> by_cases hy : y.1 = f.1
  · rcases end_cases hx with rfl | rfl
    · exact absurd rfl h2
    · rcases end_cases hy with rfl | rfl
      · exact absurd rfl h4
      · rfl
  · rw [ps_eq hx, ps_ne hy] at h
    have := Prod.ext_iff.1 h
    exact absurd (Prod.ext (congrArg Subtype.val this.1).symm this.2.symm) h3
  · rw [ps_ne hx, ps_eq hy] at h
    have := Prod.ext_iff.1 h
    exact absurd (Prod.ext (congrArg Subtype.val this.1) this.2) h1
  · rw [ps_ne hx, ps_ne hy] at h
    have := Prod.ext_iff.1 h
    exact Prod.ext (congrArg Subtype.val this.1) this.2

/-! ### Stacks -/

theorem del_append (A B : Stack α) : del f (A ++ B) = del f A ++ del f B := List.filterMap_append

theorem del_cons (x : End α) (B : Stack α) :
    del f (x :: B) = (if hx : x.1 = f.1 then [] else [(⟨x.1, hx⟩, x.2)]) ++ del f B := by
  unfold del
  by_cases hx : x.1 = f.1 <;> simp [hx]

theorem del_rv (A : Stack α) : del f (rv A) = rv (del f A) := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    have e1 : rv (x :: A) = rv A ++ [(x.1, !x.2)] := by simp [rv]
    rw [e1, del_append, ih, del_cons, del_cons]
    by_cases hx : x.1 = f.1 <;> simp [hx, rv, del]

theorem del_fst (T : Stack α) : ((del f T).map Prod.fst).map Subtype.val = (T.map Prod.fst).filter (· ≠ f.1) := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    rw [del_cons, List.map_append, List.map_append, ih]
    by_cases hx : x.1 = f.1 <;> simp [hx]

theorem del_full {T : Stack α} (hT : Full T) : Full (del f T) := by
  refine ⟨List.Nodup.of_map Subtype.val (del_fst (f := f) T ▸ hT.1.filter _), fun a => ?_⟩
  have : a.1 ∈ ((del f T).map Prod.fst).map Subtype.val := by
    rw [del_fst, List.mem_filter]; exact ⟨hT.2 a.1, by simpa using a.2⟩
  obtain ⟨b, h1, h2⟩ := List.mem_map.1 this
  rwa [← Subtype.ext h2]

/-- what is above and below a place, after gluing -/
theorem del_split {T : Stack α} (hT : Full T) (hl : s(e, f) ∈ links T) {A B : Stack α} {x y : End α}
    (h : T = A ++ x :: y :: B) (hxy : s(lower x, y) ≠ s(e, f)) :
    ∃ A' B' x' y', del f (A ++ [x]) = A' ++ [x'] ∧ del f (y :: B) = y' :: B' ∧
      lower x' = ps e f hne (lower x) ∧ y' = ps e f hne y := by
  have hM := hT.matching
  have hin : s(lower x, y) ∈ links T := links_iff.2 ⟨A, x, y, B, h, rfl⟩
  obtain ⟨U, u, w, V, h1, h2⟩ := links_iff.1 hl
  have hu : u ∈ T := by rw [h1]; simp
  have hw : w ∈ T := by rw [h1]; simp
  have hx : x ∈ T := by rw [h]; simp
  have hy : y ∈ T := by rw [h]; simp
  have up : ∃ A' x', del f (A ++ [x]) = A' ++ [x'] ∧ lower x' = ps e f hne (lower x) := by
    by_cases hxf : x.1 = f.1
    · have e1 : lower x = lower f := by
        rcases end_cases (x := lower x) (y := f) hxf with h3 | h3
        · rw [h3] at hin
          have : y = e := hM f _ _ hin (by rw [Sym2.eq_swap]; exact hl)
          exact absurd (by rw [h3, this]; exact Sym2.eq_swap) hxy
        · exact h3
      have e2 : x = f := by rw [← lower_lower_end x, e1, lower_lower_end]
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · -- `u` lies above `f`
        subst h4
        have h5 : T.map Prod.fst = (U ++ [u]).map Prod.fst ++ f.1 :: V.map Prod.fst := by rw [h1]; simp
        have h6 : T.map Prod.fst = A.map Prod.fst ++ f.1 :: (y :: B).map Prod.fst := by rw [h, e2]; simp
        have h7 := (Game.split_unique hT.1 h5 h6).1
        have h8 : A = U ++ [u] := by
          have h9 : A ++ x :: y :: B = (U ++ [u]) ++ f :: V := by rw [← h, h1]; simp
          exact (List.append_inj h9 (by simpa using (congrArg List.length h7).symm)).1
        have hu1 : u.1 ≠ f.1 := by
          have : u.1 = e.1 := by rw [h3]; rfl
          rw [this]; exact hne
        refine ⟨del f U, (⟨u.1, hu1⟩, u.2), ?_, ?_⟩
        · rw [h8, del_append, del_append, del_cons, del_cons]; simp [hu1, hxf, del]
        · rw [ps_eq (by exact hxf)]
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h3).symm) (congrArg Prod.snd h3).symm
      · -- then `u` is `lower f`
        have h5 : u = x := entry_unique hT hu hx (by rw [hxf, h4]; rfl)
        rw [h5, e1] at h4
        exact absurd (congrArg Prod.snd h4) (by simp [lower])
    · refine ⟨del f A, (⟨x.1, hxf⟩, x.2), ?_, ?_⟩
      · rw [del_append, del_cons]; simp [hxf, del]
      · rw [ps_ne (by exact hxf)]; rfl
  have dow : ∃ B' y', del f (y :: B) = y' :: B' ∧ y' = ps e f hne y := by
    by_cases hyf : y.1 = f.1
    · have e1 : y = lower f := by
        rcases end_cases (x := y) (y := f) hyf with h3 | h3
        · rw [h3, Sym2.eq_swap] at hin
          have : lower x = e := hM f _ _ hin (by rw [Sym2.eq_swap]; exact hl)
          exact absurd (by rw [h3, this]) hxy
        · exact h3
      rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have h5 : w = y := entry_unique hT hw hy (by rw [hyf, h4])
        rw [← h4, e1] at h5
        exact absurd (congrArg Prod.snd h5) (by simp [lower])
      · have e2 : u = y := by rw [e1, h4, lower_lower_end]
        have h5 : T.map Prod.fst = U.map Prod.fst ++ y.1 :: (w :: V).map Prod.fst := by rw [h1, e2]; simp
        have h6 : T.map Prod.fst = (A ++ [x]).map Prod.fst ++ y.1 :: B.map Prod.fst := by rw [h]; simp
        have h7 := (Game.split_unique hT.1 h5 h6).1
        have h8 : B = w :: V := by
          have h9 : (A ++ [x]) ++ y :: B = U ++ u :: w :: V := by rw [← h1, h]; simp
          have := (List.append_inj h9 (by simpa using (congrArg List.length h7).symm)).2
          exact (List.cons.inj this).2
        refine ⟨del f V, (⟨e.1, hne⟩, e.2), ?_, ?_⟩
        · rw [h8, ← h3, del_cons, del_cons]; simp [hyf, hne]
        · rw [ps_eq hyf]
    · refine ⟨del f B, (⟨y.1, hyf⟩, y.2), ?_, ?_⟩
      · rw [del_cons]; simp [hyf]
      · rw [ps_ne hyf]
  obtain ⟨A', x', h3, h4⟩ := up
  obtain ⟨B', y', h5, h6⟩ := dow
  exact ⟨A', B', x', y', h3, h5, h4, h6⟩

theorem links_del {T : Stack α} (hT : Full T) (hl : s(e, f) ∈ links T) : dn e f hne (links T) ⊆ links (del f T) := by
  rintro _ ⟨m, hm, hml, rfl⟩
  obtain ⟨A, x, y, B, h1, rfl⟩ := links_iff.1 hm
  obtain ⟨A', B', x', y', h2, h3, h4, h5⟩ := del_split (hne := hne) hT hl h1 hml
  refine links_iff.2 ⟨A', x', y', B', ?_, ?_⟩
  · rw [h1, show A ++ x :: y :: B = (A ++ [x]) ++ y :: B by simp, del_append, h2, h3]; simp
  · rw [Sym2.map_mk, h4, h5]

theorem links_del_eq {T : Stack α} (hT : Full T) (hl : s(e, f) ∈ links T) : links (del f T) = dn e f hne (links T) := by
  refine Set.Subset.antisymm (fun l h => ?_) (links_del hT hl)
  obtain ⟨A', x', y', B', h1, rfl⟩ := links_iff.1 h
  -- the letters `x'` and `y'` are neighbours, or the pancake of `f` lay between them
  obtain ⟨L, R, h2, h3, h4⟩ := List.filterMap_eq_append_iff.1 h1
  obtain ⟨L₁, x, R₁, rfl, h5, h6, h7⟩ := List.filterMap_eq_cons_iff.1 h4
  obtain ⟨L₂, y, R₂, rfl, h8, h9, h10⟩ := List.filterMap_eq_cons_iff.1 h7
  have hxf : x.1 ≠ f.1 := by
    intro hx; simp [hx] at h6
  have hyf : y.1 ≠ f.1 := by
    intro hx; simp [hx] at h9
  have ex : x' = (⟨x.1, hxf⟩, x.2) := by simpa [hxf] using h6.symm
  have ey : y' = (⟨y.1, hyf⟩, y.2) := by simpa [hyf] using h9.symm
  have hL : ∀ z ∈ L₂, z.1 = f.1 := by
    intro z hz
    have := h8 z hz
    by_contra hcon
    simp [hcon] at this
  have hM := hT.matching
  match L₂, hL with
  | [], _ =>
    have hin : s(lower x, y) ∈ links T := links_iff.2 ⟨L ++ L₁, x, y, R₂, by rw [h2]; simp, rfl⟩
    refine ⟨_, hin, ?_, ?_⟩
    · intro h11
      rcases Sym2.eq_iff.1 h11 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hyf (by rw [h])
      · exact hxf (by rw [← h]; rfl)
    · rw [Sym2.map_mk, ps_ne (show (lower x).1 ≠ f.1 from hxf), ps_ne hyf, ex, ey]; rfl
  | [z], hL =>
    have hz : z.1 = f.1 := hL z (by simp)
    have hin1 : s(lower x, z) ∈ links T := links_iff.2 ⟨L ++ L₁, x, z, y :: R₂, by rw [h2]; simp, rfl⟩
    have hin2 : s(lower z, y) ∈ links T := links_iff.2 ⟨L ++ L₁ ++ [x], z, y, R₂, by rw [h2]; simp, rfl⟩
    rcases end_cases hz with rfl | hz'
    · have hx : lower x = e := hM z _ _ (by rw [Sym2.eq_swap]; exact hin1) (by rw [Sym2.eq_swap]; exact hl)
      refine ⟨_, hin2, fun h11 => ?_, ?_⟩
      · rcases Sym2.eq_iff.1 h11 with ⟨-, h⟩ | ⟨h, -⟩
        · exact hyf (by rw [h])
        · exact absurd (congrArg Prod.snd h) (by simp [lower])
      · rw [Sym2.map_mk, ps_eq (show (lower z).1 = z.1 from rfl), ps_ne hyf, ex, ey]
        subst hx; rfl
    · have hy : y = e := by
        rw [hz', lower_lower_end] at hin2
        exact hM f _ _ hin2 (by rw [Sym2.eq_swap]; exact hl)
      refine ⟨_, hin1, fun h11 => ?_, ?_⟩
      · rcases Sym2.eq_iff.1 h11 with ⟨-, h⟩ | ⟨h, -⟩
        · rw [hz'] at h; exact absurd (congrArg Prod.snd h) (by simp [lower])
        · exact hxf (by rw [← h]; rfl)
      · rw [Sym2.map_mk, ps_ne (show (lower x).1 ≠ f.1 from hxf), ps_eq hz, ex, ey]
        subst hy; rfl
  | z :: z' :: L₃, hL =>
    exfalso
    have hn := hT.1
    rw [h2] at hn
    have e1 := hL z (by simp)
    have e2 := hL z' (by simp)
    simp only [List.map_append, List.map_cons, List.cons_append, List.nodup_append, List.nodup_cons] at hn
    simp [e1, e2] at hn

theorem run_del {r : Row α} {T T' : Stack α} (h : RunS r T T') (hT : Full T) (hl : s(e, f) ∈ links T)
    (hr : ∀ v ∈ r, cut v ≠ s(e, f)) : RunS (pr e f hne r) (del f T) (del f T') := by
  induction h with
  | nil T => exact .nil _
  | @cons r T' A B x y h ih =>
    have h0 : s(lower x, y) ≠ s(e, f) := fun h1 => hr (y, lower x) List.mem_cons_self (Sym2.eq_swap.trans h1)
    obtain ⟨A', B', x', y', h2, h3, h4, h5⟩ := del_split (hne := hne) hT hl rfl h0
    have hT1 : Full (rv (A ++ [x]) ++ y :: B) := by
      have := RunS.full (RunS.cons (r := []) A B x y (.nil _)) hT
      exact this
    have ih := ih hT1 (links_turn A B x y hl fun h1 => h0 (Sym2.eq_swap.trans h1.symm))
      fun v hv => hr v (List.mem_cons_of_mem _ hv)
    rw [del_append, del_rv, h2, h3] at ih
    have key := RunS.cons A' B' x' y' ih
    rw [show A ++ x :: y :: B = (A ++ [x]) ++ y :: B by simp, del_append, h2, h3]
    have e1 : pr e f hne ((y, lower x) :: r) = (y', lower x') :: pr e f hne r := by
      simp only [pr, List.map_cons, pv, h4, h5]
    rw [e1]; simpa using key

/-! ### Rows -/

theorem cut_pv (v : Visit α) : cut (pv e f hne v) = (cut v).map (ps e f hne) := rfl

theorem contacts_pr : ∀ r : Row α, contacts (pr e f hne r) = (contacts r).map (Sym2.map (ps e f hne))
  | [] => rfl
  | [_] => rfl
  | v :: v' :: r => by
    have := contacts_pr (v' :: r)
    simp only [pr, List.map_cons, contacts] at this ⊢
    rw [this]; rfl

theorem realizes_del {T : Stack α} (hT : Full T) (hl : s(e, f) ∈ links T) {G : Links α} (hG : Realizes T G) :
    Realizes (del f T) (dn e f hne G) := by
  rintro _ ⟨m, h1, h2, rfl⟩
  exact links_del hT hl ⟨m, hG h1, h2, rfl⟩

theorem works_del {G : Links α} {r : Row α} (hw : Works G r) (hl : s(e, f) ∈ G) (hr : ∀ v ∈ r, cut v ≠ s(e, f)) :
    Works (dn e f hne G) (pr e f hne r) := by
  obtain ⟨h1, T, T', h2, h3, h4⟩ := hw
  refine ⟨?_, _, _, del_full h2, realizes_del h2 (h3 hl) h3, run_del h4 h2 (h3 hl) hr⟩
  rintro _ ⟨v', hv', rfl⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
  exact ⟨cut v, h1 (cut_mem hv), hr v hv, rfl⟩

theorem same_ps {G : Links α} (hl : s(e, f) ∈ G) (x : End α) : SamePiece G x.1 (ps e f hne x).1.1 := by
  by_cases hx : x.1 = f.1
  · rw [ps_eq hx, hx]; exact (SamePiece.link hl).symm'
  · rw [ps_ne hx]; exact .refl' _

theorem same_del {G : Links α} (hl : s(e, f) ∈ G) {i j : {a // a ≠ f.1}} (h : SamePiece (dn e f hne G) i j) :
    SamePiece G i.1 j.1 := by
  induction h with
  | rel a b h =>
    obtain ⟨s, t, m, h1, h2, h3⟩ := h
    induction m with
    | h x y =>
      rw [Sym2.map_mk] at h3
      have h4 := SamePiece.link h1
      have hx := same_ps (hne := hne) hl x
      have hy := same_ps (hne := hne) hl y
      rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · rw [← h5] at hx; rw [← h6] at hy
        exact (hx.symm'.trans' h4).trans' hy
      · rw [← h6] at hx; rw [← h5] at hy
        exact ((hx.symm'.trans' h4).trans' hy).symm'
  | refl a => exact .refl' _
  | symm a b _ ih => exact ih.symm'
  | trans a b c _ _ ih ih' => exact ih.trans' ih'

theorem meet_del {G : Links α} (hl : s(e, f) ∈ G) {r r' : Row α}
    (h : Meet (dn e f hne G) (pr e f hne r) (pr e f hne r')) : Meet G r r' := by
  obtain ⟨_, h1, _, h2, h3⟩ := h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
  obtain ⟨v', hv', rfl⟩ := List.mem_map.1 h2
  exact ⟨v, hv, v', hv', ((same_ps hl v.1).trans' (same_del hl h3)).trans' (same_ps hl v'.1).symm'⟩

/-- links other than `s(e, f)` have other ends -/
theorem avoid {G : Links α} (hG : Matching G) (hl : s(e, f) ∈ G) {x y : End α} (h : s(x, y) ∈ G)
    (hn : s(x, y) ≠ s(e, f)) : x ≠ e ∧ x ≠ f := by
  constructor
  · rintro rfl; exact hn (by rw [hG _ _ _ h hl])
  · rintro rfl
    exact hn (by rw [hG _ _ _ h (by rw [Sym2.eq_swap]; exact hl)]; exact Sym2.eq_swap)

/-- the ends of `m` are neither `e` nor `f` -/
def Av (e f : End α) (m : Sym2 (End α)) : Prop := ∀ x ∈ m, x ≠ e ∧ x ≠ f

theorem av_link {G : Links α} (hG : Matching G) (hl : s(e, f) ∈ G) {m : Sym2 (End α)} (h : m ∈ G)
    (hn : m ≠ s(e, f)) : Av e f m := by
  intro x hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
  exact avoid hG hl h hn

theorem av_inj {m m' : Sym2 (End α)} (h : Av e f m) (h' : Av e f m')
    (hh : m.map (ps e f hne) = m'.map (ps e f hne)) : m = m' := by
  induction m with
  | h x y =>
    induction m' with
    | h x' y' =>
      have a1 := h x (by simp)
      have a2 := h y (by simp)
      have a3 := h' x' (by simp)
      have a4 := h' y' (by simp)
      rw [Sym2.map_mk, Sym2.map_mk] at hh
      rcases Sym2.eq_iff.1 hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ps_inj a1.1 a1.2 a3.1 a3.2 h1, ps_inj a2.1 a2.2 a4.1 a4.2 h2]
      · rw [ps_inj a1.1 a1.2 a4.1 a4.2 h1, ps_inj a2.1 a2.2 a3.1 a3.2 h2]; exact Sym2.eq_swap

theorem av_contact {G : Links α} (hG : Matching G) (hl : s(e, f) ∈ G) {r : Row α} (hc : cuts r ⊆ G)
    (hr : ∀ v ∈ r, cut v ≠ s(e, f)) {m : Sym2 (End α)} (h : m ∈ contacts r) : Av e f m := by
  have key : ∀ v ∈ r, ∀ x, x = v.1 ∨ x = v.2 → x ≠ e ∧ x ≠ f := by
    intro v hv x hx
    refine av_link hG hl (hc (cut_mem hv)) (hr v hv) x ?_
    rcases hx with rfl | rfl <;> simp [cut]
  intro x hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
  obtain ⟨⟨v, hv, h1⟩, -⟩ := contact_ends h
  exact key v hv x h1

theorem perform_del {G : Links α} (hG : Matching G) (hl : s(e, f) ∈ G) {r : Row α} (hc : cuts r ⊆ G)
    (hr : ∀ v ∈ r, cut v ≠ s(e, f)) : dn e f hne (perform G r) = perform (dn e f hne G) (pr e f hne r) := by
  have hself : ¬ Av e f s(e, f) := fun h => (h e (by simp)).1 rfl
  ext l
  constructor
  · rintro ⟨m, ⟨h1, h2⟩ | h1, h3, rfl⟩
    · refine .inl ⟨⟨m, h1, h3, rfl⟩, ?_⟩
      rintro ⟨_, hv', h4⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv'
      rw [cut_pv] at h4
      have := av_inj (av_link hG hl h1 h3) (av_link hG hl (hc (cut_mem hv)) (hr v hv)) h4
      exact h2 (this ▸ cut_mem hv)
    · refine .inr ?_
      show _ ∈ contacts _
      rw [contacts_pr]; exact List.mem_map_of_mem h1
  · rintro (⟨⟨m, h1, h2, rfl⟩, h3⟩ | h1)
    · exact ⟨m, .inl ⟨h1, fun ⟨v, hv, h4⟩ => h3 ⟨_, List.mem_map_of_mem hv, by rw [h4]; rfl⟩⟩, h2, rfl⟩
    · change _ ∈ contacts _ at h1
      rw [contacts_pr] at h1
      obtain ⟨m, h2, rfl⟩ := List.mem_map.1 h1
      exact ⟨m, .inr h2, fun h => hself (h ▸ av_contact hG hl hc hr h2), rfl⟩

theorem perform_keeps {G : Links α} (hl : s(e, f) ∈ G) {r : Row α} (hr : ∀ v ∈ r, cut v ≠ s(e, f)) :
    s(e, f) ∈ perform G r := .inl ⟨hl, fun ⟨v, hv, h⟩ => hr v hv h.symm⟩

theorem class_del : ∀ {c : List (Row α)} {G : Links α}, IsClass G c → (c.flatten.map cut).Nodup →
    (∃ T, Full T ∧ Realizes T G) → s(e, f) ∈ G → (∀ r ∈ c, ∀ v ∈ r, cut v ≠ s(e, f)) →
    dn e f hne (performAll G c) = performAll (dn e f hne G) (c.map (pr e f hne)) ∧ s(e, f) ∈ performAll G c := by
  intro c
  induction c with
  | nil => intro G _ _ _ hl _; exact ⟨rfl, hl⟩
  | cons r c ih =>
    intro G h hn hR hl hr
    obtain ⟨h1, h2⟩ := class_step h hn
    have h3 := hr r List.mem_cons_self
    have hc := (h.1 r List.mem_cons_self).1
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hn
    have := ih h2 hn.2.1 h1 (perform_keeps hl h3) fun r' h' => hr r' (List.mem_cons_of_mem _ h')
    refine ⟨?_, this.2⟩
    change dn e f hne (performAll (perform G r) c) = performAll (perform (dn e f hne G) (pr e f hne r)) _
    rw [this.1, perform_del (.of_real hR) hl hc h3]

theorem classes_del : ∀ {C : List (List (Row α))} {G : Links α}, Classes G C → (C.flatten.flatten.map cut).Nodup →
    (∃ T, Full T ∧ Realizes T G) → s(e, f) ∈ G → (∀ v ∈ C.flatten.flatten, cut v ≠ s(e, f)) →
    Classes (dn e f hne G) (C.map (List.map (pr e f hne)))
  | [], _, _, _, _, _, _ => trivial
  | c :: C, G, h, hn, hR, hl, hr => by
    rw [List.flatten_cons, List.flatten_append, List.map_append, List.nodup_append] at hn
    have hr1 : ∀ r ∈ c, ∀ v ∈ r, cut v ≠ s(e, f) := fun r h1 v h2 => hr v (by simp; exact .inl ⟨r, h1, h2⟩)
    obtain ⟨h1, h2⟩ := class_del (hne := hne) h.1 hn.1 hR hl hr1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ h3
      obtain ⟨r, h4, rfl⟩ := List.mem_map.1 h3
      exact works_del (h.1.1 r h4) hl (hr1 r h4)
    · rw [List.pairwise_map]
      exact h.1.2.imp fun h3 h4 => h3 (meet_del hl h4)
    · rw [← h1]
      exact classes_del h.2 hn.2.1 (class_realize h.1 hn.1 hR) h2 fun v hv => hr v (by
        rw [List.flatten_cons, List.flatten_append]; exact List.mem_append_right _ hv)

/-! ### Back -/

variable (e f hne) in
/-- what a pancake of the smaller stack stands for -/
def yy (i : {a // a ≠ f.1}) : Stack α := if i.1 = e.1 then sgn e.2 [lower f, e] else [(i.1, true)]

theorem flat_other : ∀ A : Stack α, (∀ x ∈ A, x.1 ≠ e.1 ∧ x.1 ≠ f.1) → flat (yy e f) (del f A) = A
  | [], _ => rfl
  | x :: A, h => by
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    rw [del_cons, Burnt.flat_append, flat_other A fun y hy => h y (List.mem_cons_of_mem _ hy)]
    obtain ⟨a, b⟩ := x
    simp only at h1 h2
    cases b <;> simp [h1, h2, flat, yy, sgn, rv]

theorem flat_del {T : Stack α} (hT : Full T) (hl : s(e, f) ∈ links T) : flat (yy e f) (del f T) = T := by
  have hne := link_ne hT hl
  obtain ⟨U, u, w, V, h1, h2⟩ := links_iff.1 hl
  have huw : u.1 = e.1 ∧ w.1 = f.1 ∨ u.1 = f.1 ∧ w.1 = e.1 := by
    rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl ⟨by rw [h3]; rfl, by rw [h4]⟩
    · exact .inr ⟨by rw [h4]; rfl, by rw [h3]⟩
  have hn := hT.1
  rw [h1] at hn
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons] at hn
  have hU : ∀ x ∈ U, x.1 ≠ e.1 ∧ x.1 ≠ f.1 := by
    intro x hx
    have a := hn.2.2 _ (List.mem_map_of_mem hx) u.1 (.inl rfl)
    have b := hn.2.2 _ (List.mem_map_of_mem hx) w.1 (.inr (.inl rfl))
    rcases huw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h3, ← h4]; exact ⟨a, b⟩
    · rw [← h3, ← h4]; exact ⟨b, a⟩
  have hV : ∀ x ∈ V, x.1 ≠ e.1 ∧ x.1 ≠ f.1 := by
    intro x hx
    have a : x.1 ≠ u.1 := fun h => hn.2.1.1 (.inr (h ▸ List.mem_map_of_mem hx))
    have b : x.1 ≠ w.1 := fun h => hn.2.1.2.1 (h ▸ List.mem_map_of_mem hx)
    rcases huw with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h3, ← h4]; exact ⟨a, b⟩
    · rw [← h3, ← h4]; exact ⟨b, a⟩
  rw [h1, del_append, del_cons, del_cons, Burnt.flat_append, Burnt.flat_append, Burnt.flat_append, flat_other U hU,
    flat_other V hV]
  congr 1
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := e; obtain ⟨c', d'⟩ := f
    simp only [lower, Prod.mk.injEq] at h3 h4 hne ⊢
    obtain ⟨rfl, rfl⟩ := h3
    subst h4
    cases b <;> cases d' <;> simp [hne, flat, yy, sgn, rv, lower]
  · obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := e; obtain ⟨c', d'⟩ := f
    simp only [lower, Prod.mk.injEq] at h3 h4 hne ⊢
    obtain ⟨rfl, rfl⟩ := h4
    subst h3
    cases b <;> cases d <;> simp [hne, flat, yy, sgn, rv, lower]

theorem reach_ins {P T : Stack α} (hP : Full P) (hT : Full T) (h1 : s(e, f) ∈ links P) (h2 : s(e, f) ∈ links T)
    {k : ℕ} (h : SReach k (del f P) (del f T)) : SReach k P T := by
  have := Burnt.reach_flat (yy e f) h
  rwa [flat_del hP h1, flat_del hT h2] at this

/-! ### A plan that keeps the link -/

theorem dn_eq (X : Links α) : dn e f hne X = Sym2.map (ps e f hne) '' (X \ {s(e, f)}) := by
  ext l; constructor
  · rintro ⟨m, h1, h2, rfl⟩; exact ⟨m, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; exact ⟨m, h1, h2, rfl⟩

theorem dn_mono {X Y : Links α} (h : X ⊆ Y) : dn e f hne X ⊆ dn e f hne Y := by
  rintro _ ⟨m, h1, h2, rfl⟩; exact ⟨m, h h1, h2, rfl⟩

theorem dn_card {X : Links α} (h : ∀ m ∈ X, m ≠ s(e, f) → Av e f m) :
    (dn e f hne X).ncard = (X \ {s(e, f)}).ncard := by
  rw [dn_eq]
  exact Set.InjOn.ncard_image fun m h1 m' h2 h3 => av_inj (h m h1.1 h1.2) (h m' h2.1 h2.2) h3

theorem dn_card_le [Finite α] (X : Links α) : (dn e f hne X).ncard ≤ X.ncard := by
  rw [dn_eq]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _))

theorem flatten_pr (C : List (List (Row α))) :
    (C.map (List.map (pr e f hne))).flatten = C.flatten.map (pr e f hne) := by
  rw [List.map_flatten]

theorem flatten_pv (C : List (Row α)) : (C.map (pr e f hne)).flatten = C.flatten.map (pv e f hne) := by
  rw [List.map_flatten]; rfl

theorem plan_del {G F E : Links α} {C : List (List (Row α))} (h : IsPlan G F E C) (hG : Matching G)
    (hl : s(e, f) ∈ F) : IsPlan (dn e f hne G) (dn e f hne F) (dn e f hne E) (C.map (List.map (pr e f hne))) ∧
      (∀ v ∈ C.flatten.flatten, cut v ≠ s(e, f)) ∧ ∀ m ∈ E, m ≠ s(e, f) ∧ Av e f m := by
  have hlG := h.keep hl
  have h1 : ∀ v ∈ C.flatten.flatten, cut v ∈ G \ F := fun v hv => (h.all _).2 ⟨v, hv, rfl⟩
  have h2 : ∀ v ∈ C.flatten.flatten, cut v ≠ s(e, f) := fun v hv h3 => (h1 v hv).2 (h3 ▸ hl)
  have h3 : ∀ v ∈ C.flatten.flatten, Av e f (cut v) := fun v hv => av_link hG hlG (h1 v hv).1 (h2 v hv)
  have h4 : ∀ m ∈ E, m ≠ s(e, f) ∧ Av e f m := by
    intro m hm
    obtain ⟨r, hr, h5⟩ := (h.contacts m).1 hm
    have : Av e f m := av_contact hG hlG (r := r) (by
      rintro _ ⟨v, hv, rfl⟩; exact (h1 v (List.mem_flatten.2 ⟨r, hr, hv⟩)).1)
      (fun v hv => h2 v (List.mem_flatten.2 ⟨r, hr, hv⟩)) h5
    exact ⟨by rintro rfl; exact (this e (by simp)).1 rfl, this⟩
  refine ⟨⟨dn_mono h.keep, ?_, ?_, ?_, ?_⟩, h2, h4⟩
  · rw [flatten_pr, flatten_pv, List.map_map]
    have : (cut ∘ pv e f hne) = Sym2.map (ps e f hne) ∘ cut := rfl
    rw [this, ← List.map_map]
    refine h.once.map_on ?_
    intro m hm m' hm' he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
    obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hm'
    exact av_inj (h3 v hv) (h3 v' hv') he
  · intro l
    rw [flatten_pr, flatten_pv]
    constructor
    · rintro ⟨⟨m, a1, a2, rfl⟩, a3⟩
      obtain ⟨v, hv, rfl⟩ := (h.all m).1 ⟨a1, fun a4 => a3 ⟨m, a4, a2, rfl⟩⟩
      exact ⟨_, List.mem_map_of_mem hv, rfl⟩
    · rintro ⟨_, hv0, rfl⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hv0
      refine ⟨⟨_, (h1 v hv).1, h2 v hv, rfl⟩, ?_⟩
      rintro ⟨m, a1, a2, a3⟩
      rw [cut_pv] at a3
      have := av_inj (h3 v hv) (av_link hG hlG (h.keep a1) a2) a3
      exact (h1 v hv).2 (this ▸ a1)
  · intro l
    rw [flatten_pr]
    constructor
    · rintro ⟨m, a1, -, rfl⟩
      obtain ⟨r, hr, a2⟩ := (h.contacts m).1 a1
      exact ⟨_, List.mem_map_of_mem hr, by rw [contacts_pr]; exact List.mem_map_of_mem a2⟩
    · rintro ⟨_, hr0, a1⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr0
      rw [contacts_pr] at a1
      obtain ⟨m, a2, rfl⟩ := List.mem_map.1 a1
      have := (h.contacts m).2 ⟨r, hr, a2⟩
      exact ⟨m, this, (h4 m this).1, rfl⟩
  · rw [flatten_pr]
    intro r hr0
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr0
    simpa [pr] using h.nonempty r hr

end Glue

/-! ### Joining when most links are kept -/

theorem card_ne [Fintype α] (c : α) : Fintype.card {a // a ≠ c} + 1 = Fintype.card α := by
  have h1 := Fintype.card_subtype_compl (fun a : α => a = c)
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨c⟩
  have h3 : Fintype.card {a // a ≠ c} = Fintype.card α - 1 := h1
  omega

omit [DecidableEq α] in
/-- **A short way between close stacks.** `T` is reached from `P` by a plan in classes that keeps the links `F` of both
stacks. The cost only counts the pancakes that are left when the links `F` are glued. -/
theorem short_joining : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B K m : ℕ) (ε : ℚ), 0 < ε → ∃ D : ℚ, 0 ≤ D ∧
    ∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α] (P T : Stack α) (GP GQ F E : Links α)
      (C : List (List (Row α))) (blk : α → ℕ) (L : ℕ), F.ncard = k → Full P → Full T →
      GP ⊆ links P → GQ ⊆ links T → (links P \ GP).ncard ≤ L → (links T \ GQ).ncard ≤ L →
      IsPlan GP F E C → F ⊆ GQ → E ⊆ GQ → Classes GP C → C.length ≤ m → (∀ c ∈ C, ∀ r ∈ c, r.length ≤ B) →
      (∀ e f : End α, s(e, f) ∈ GQ → blk e.1 = blk f.1) → (∀ c, {a | blk a = c}.ncard ≤ K) →
      ∃ q : ℕ, SReach q P T ∧
        (q : ℚ) ≤ 2 * (Fintype.card α - k) - E.ncard + c * (L + 1) + ε * Fintype.card α + D := by
  classical
  obtain ⟨c, hj⟩ := joining_phases batching
  refine ⟨max c 0, le_max_right _ _, fun B K m ε hε => ?_⟩
  obtain ⟨n₀, hn⟩ := hj B K m ε hε
  refine ⟨6 * n₀ + 3, by positivity, fun k => ?_⟩
  induction k with
  | zero =>
    intro α _ _ P T GP GQ F E C blk L h0 hP hT gP gQ lP lQ hp hFQ hEQ hC hm hB hb hK
    have hF : F = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 h0
    subst hF
    have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg _
    have hc : c * ((L : ℚ) + 1) ≤ max c 0 * (L + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    by_cases hN : n₀ ≤ Fintype.card α
    · obtain ⟨q, h1, h2⟩ := hn α hN P T GP GQ E C blk L hP hT gP gQ lP lQ hp hC hm hB hEQ hb hK
      refine ⟨q, h1, h2.trans ?_⟩
      have : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
      push_cast; linarith
    · obtain ⟨q, h1, h2⟩ := near_sort hP hT
      have h3 := (Set.ncard_le_ncard (Set.sdiff_subset (s := links T) (t := links P)) (Set.toFinite _)).trans
        (links_card hT)
      have h4 := (Set.ncard_le_ncard (hEQ.trans gQ) (Set.toFinite _)).trans (links_card hT)
      refine ⟨q, h1, ?_⟩
      have h5 : (q : ℚ) ≤ 3 * n₀ + 3 := by exact_mod_cast (by omega : q ≤ 3 * n₀ + 3)
      have h6 : (E.ncard : ℚ) ≤ n₀ := by exact_mod_cast (by omega : E.ncard ≤ n₀)
      have h7 : 0 ≤ max c 0 * ((L : ℚ) + 1) := mul_nonneg (le_max_right _ _) (by linarith)
      have h8 : 0 ≤ ε * (Fintype.card α : ℚ) := by positivity
      have h9 : (0 : ℚ) ≤ Fintype.card α := Nat.cast_nonneg _
      push_cast; linarith
  | succ k ih =>
    intro α _ _ P T GP GQ F E C blk L h0 hP hT gP gQ lP lQ hp hFQ hEQ hC hm hB hb hK
    obtain ⟨l, hl⟩ : F.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _)]; omega
    induction l with
    | h e f =>
      have h1 : s(e, f) ∈ links P := gP (hp.keep hl)
      have h2 : s(e, f) ∈ links T := gQ (hFQ hl)
      have hne := link_ne hP h1
      have hMP := hP.matching
      have hMT := hT.matching
      obtain ⟨p1, p2, p3⟩ := plan_del (hne := hne) hp (hMP.mono gP) hl
      have loss : ∀ {X : Stack α} {G : Links α}, Full X → s(e, f) ∈ links X → s(e, f) ∈ G → (links X \ G).ncard ≤ L →
          (links (del f X) \ dn e f hne G).ncard ≤ L := by
        intro X G hX hx _ hL
        refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) ((dn_card_le (hne := hne) (links X \ G)).trans hL)
        rintro l ⟨a1, a2⟩
        rw [links_del_eq (hne := hne) hX hx] at a1
        obtain ⟨m, a3, a4, rfl⟩ := a1
        exact ⟨m, ⟨a3, fun h => a2 ⟨m, h, a4, rfl⟩⟩, a4, rfl⟩
      have hcF : (dn e f hne F).ncard = k := by
        rw [dn_card fun m a1 a2 => av_link hMP h1 (gP (hp.keep a1)) a2, Set.ncard_sdiff_singleton_of_mem hl]; omega
      have hcE : (dn e f hne E).ncard = E.ncard := by
        rw [dn_card fun m a1 _ => (p3 m a1).2, Set.sdiff_singleton_eq_self fun h => (p3 _ h).1 rfl]
      obtain ⟨q, q1, q2⟩ := ih {a // a ≠ f.1} (del f P) (del f T) (dn e f hne GP) (dn e f hne GQ) (dn e f hne F)
        (dn e f hne E) (C.map (List.map (pr e f hne))) (fun i => blk i.1) L hcF (del_full hP) (del_full hT)
        ((dn_mono gP).trans (links_del hP h1)) ((dn_mono gQ).trans (links_del hT h2)) (loss hP h1 (hp.keep hl) lP)
        (loss hT h2 (hFQ hl) lQ) p1 (dn_mono hFQ) (dn_mono hEQ)
        (classes_del hC hp.once ⟨P, hP, gP⟩ (hp.keep hl) p2) (by simpa using hm)
        (by
          intro c hc0 r hr0
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc0
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr0
          simpa [pr] using hB c hc r hr)
        (by
          have key : ∀ x : End α, blk (ps e f hne x).1.1 = blk x.1 := by
            intro x
            by_cases hx : x.1 = f.1
            · rw [ps_eq hx, hx]; exact hb e f (hFQ hl)
            · rw [ps_ne hx]
          rintro x' y' ⟨m, a1, a2, a3⟩
          induction m with
          | h x y =>
            rw [Sym2.map_mk] at a3
            have a4 := hb x y a1
            rcases Sym2.eq_iff.1 a3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [key, key, a4]
            · rw [key, key, a4])
        (fun c => by
          refine le_trans ?_ (hK c)
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro _ ⟨i, hi, rfl⟩; exact hi)
      refine ⟨q, reach_ins hP hT h1 h2 q1, q2.trans ?_⟩
      rw [hcE]
      have h3 : (Fintype.card {a // a ≠ f.1} : ℚ) + 1 = Fintype.card α := by exact_mod_cast card_ne f.1
      rw [← h3]
      push_cast
      linarith

end Pancake.FT.Restart
