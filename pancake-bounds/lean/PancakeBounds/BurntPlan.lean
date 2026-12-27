import PancakeBounds.PlanInput
import PancakeBounds.JoinPlan

/-!
# One of the two plans for burnt pancakes

An end `x` is a role: the row pair `[(p x', x')]`, `[(p (q x), q x), (x, p x)]` cuts the pancake of `x` out and puts
the end `q x` on `x`. Here `p` gives the partner of an end in `G` and `q` the partner that is wanted. All other links
that are not kept are cut one by one. `burnt_plan`: if the cuts of the roles are disjoint, this is a flexible plan.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

/-! ### The two kinds of rows -/

theorem works_one [DecidableEq α] {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G)
    (v : Visit α) (hv : cut v ∈ G) : Works G [v] := by
  refine works_of_arrangement hT hG ?_ (by simp) _ (run_ups _) fun x y h => absurd ?_ h
  · rintro l ⟨w, hw, rfl⟩
    rw [List.mem_singleton.1 hw]; exact hv
  · exact Subsingleton.elim (α := Fin 1) x.1 y.1

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- two cuts, where the pancake at the second input is a piece of its own -/
theorem works_two [DecidableEq α] {G : Links α} {T : Stack α} (hT : Full T) (hG : Realizes T G)
    (w t s u : End α) (hc : cuts [(w, t), (s, u)] ⊆ G) (hn : (([(w, t), (s, u)] : Row α).map cut).Nodup)
    (hy : ∀ x : Fin 2 × Bool, x ≠ (1, false) →
      ¬ SamePiece (G \ cuts [(w, t), (s, u)]) s.1 (slot [(w, t), (s, u)] x).1) :
    Works G [(w, t), (s, u)] := by
  have hM := matching_of_realizes hT hG
  let Q : Fin 2 × Bool → Fin 2 × Bool → Prop := fun x x' =>
    SamePiece (G \ cuts [(w, t), (s, u)]) (slot [(w, t), (s, u)] x).1 (slot [(w, t), (s, u)] x').1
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

/-! ### The operations -/

namespace Burnt

/-- the three links that the role `x` cuts -/
def tri (p q : End α → End α) (x : End α) : List (Sym2 (End α)) :=
  [s(p (lower x), lower x), s(p (q x), q x), s(x, p x)]

/-- an operation is a role or a single link -/
noncomputable def op (p q : End α → End α) : End α ⊕ Sym2 (End α) → List (Row α)
  | .inl x => [[(p (lower x), lower x)], [(p (q x), q x), (x, p x)]]
  | .inr l => [[l.out]]

def cl (p q : End α → End α) : End α ⊕ Sym2 (End α) → List (Sym2 (End α))
  | .inl x => tri p q x
  | .inr l => [l]

variable {p q : End α → End α}

theorem cut_out (l : Sym2 (End α)) : cut l.out = l := by
  induction l with
  | h a b =>
    have h := Quot.out_eq s(a, b)
    exact h

theorem op_cl (i) : (op p q i).flatten.map cut = cl p q i := by
  cases i with
  | inl x => rfl
  | inr l => simp [op, cl, cut_out]

theorem op_flat (J : List (End α ⊕ Sym2 (End α))) :
    ((J.map (op p q)).flatten.flatten.map cut) = J.flatMap (cl p q) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_append, List.map_append, ih, op_cl, List.flatMap_cons]

theorem mem_cuts_op {i} {r : Row α} (hr : r ∈ op p q i) {l} (hl : l ∈ cuts r) : l ∈ cl p q i := by
  obtain ⟨v, hv, rfl⟩ := hl
  rw [← op_cl]
  exact List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hr, hv⟩)

theorem cl_mem_op {i} {l} (hl : l ∈ cl p q i) : ∃ r ∈ op p q i, l ∈ cuts r := by
  rw [← op_cl] at hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
  obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
  exact ⟨r, hr, v, hv, rfl⟩

theorem contact_op {i} {r : Row α} (hr : r ∈ op p q i) {l} (hl : l ∈ contacts r) :
    ∃ x, i = .inl x ∧ l = s(q x, x) := by
  cases i with
  | inl x =>
    simp only [op, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [contacts] at hl
    · exact ⟨x, rfl, by simpa [contacts] using hl⟩
  | inr l' =>
    simp only [op, List.mem_singleton] at hr
    subst hr
    simp [contacts] at hl

/-- what the operations of the list `J` need -/
structure Ok (G : Links α) (p q : End α → End α) (J : List (End α ⊕ Sym2 (End α))) : Prop where
  nodup : J.Nodup
  sub : ∀ i ∈ J, ∀ l ∈ cl p q i, l ∈ G
  own : ∀ i ∈ J, (cl p q i).Nodup
  disj : ∀ i ∈ J, ∀ j ∈ J, ∀ l, l ∈ cl p q i → l ∈ cl p q j → i = j
  new : ∀ x, .inl x ∈ J → s(q x, x) ∉ G
  ne : ∀ x, .inl x ∈ J → (q x).1 ≠ x.1

variable {G : Links α} {J : List (End α ⊕ Sym2 (End α))}

theorem Ok.mono (h : Ok G p q J) {J' : List (End α ⊕ Sym2 (End α))} (h1 : J'.Nodup) (h2 : ∀ i ∈ J', i ∈ J) :
    Ok G p q J' :=
  ⟨h1, fun i hi => h.sub i (h2 i hi), fun i hi => h.own i (h2 i hi),
    fun i hi j hj => h.disj i (h2 i hi) j (h2 j hj), fun x hx => h.new x (h2 _ hx), fun x hx => h.ne x (h2 _ hx)⟩

theorem mem_rows {r : Row α} : r ∈ (J.map (op p q)).flatten ↔ ∃ i ∈ J, r ∈ op p q i := by
  simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and]

theorem Ok.proper (h : Ok G p q J) : Proper G (J.map (op p q)).flatten where
  nodup := by
    rw [op_flat, List.nodup_flatMap]
    refine ⟨h.own, h.nodup.imp_of_mem fun {i j} hi hj hij => ?_⟩
    exact List.disjoint_left.2 fun l h1 h2 => hij (h.disj i hi j hj l h1 h2)
  sub r hr l hl := by
    obtain ⟨i, hi, hr⟩ := mem_rows.1 hr
    exact h.sub i hi l (mem_cuts_op hr hl)
  new r hr l hl := by
    obtain ⟨i, hi, hr⟩ := mem_rows.1 hr
    obtain ⟨x, rfl, rfl⟩ := contact_op hr hl
    exact h.new x hi
  nonempty r hr := by
    obtain ⟨i, hi, hr⟩ := mem_rows.1 hr
    cases i <;> simp [op] at hr
    · rcases hr with rfl | rfl <;> simp
    · simp [hr]

theorem split_rows {r : Row α} {rs₁ rs₂ : List (Row α)} : ∀ (J : List (End α ⊕ Sym2 (End α))),
    (J.map (op p q)).flatten = rs₁ ++ r :: rs₂ → ∃ J₁ i J₂ o₁ o₂, J = J₁ ++ i :: J₂ ∧
      op p q i = o₁ ++ r :: o₂ ∧ rs₁ = (J₁.map (op p q)).flatten ++ o₁ := by
  intro J
  induction J generalizing rs₁ with
  | nil => intro h; simp at h
  | cons i J ih =>
    intro h
    rw [List.map_cons, List.flatten_cons, List.append_eq_append_iff] at h
    rcases h with ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩
    · obtain ⟨J₁, j, J₂, o₁, o₂, rfl, h3, rfl⟩ := ih h2
      exact ⟨i :: J₁, j, J₂, o₁, o₂, rfl, h3, by simp [h1]⟩
    · cases M with
      | nil =>
        obtain ⟨J₁, j, J₂, o₁, o₂, rfl, h3, h4⟩ := ih (rs₁ := []) (by simpa using h2.symm)
        exact ⟨i :: J₁, j, J₂, o₁, o₂, rfl, h3, by
          rw [List.append_nil] at h1; rw [List.map_cons, List.flatten_cons, List.append_assoc, ← h4, h1]; simp⟩
      | cons m M =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact ⟨[], i, J, rs₁, M, rfl, h1, by simp⟩

/-- **The rows work, whatever the order of the operations.** -/
theorem Ok.workAll [DecidableEq α] (h : Ok G p q J) {T : Stack α} (hT : Full T) (hG : Realizes T G) :
    WorkAll G (J.map (op p q)).flatten := by
  refine workAll_of h.proper hT hG ?_
  intro rs₁ r rs₂ hsp T' hT' hG'
  have hP := h.proper
  have hMG := matching_of_realizes hT hG
  have hM := matching_of_realizes hT' hG'
  have hsub : cuts r ⊆ afterRows G rs₁ := by
    intro l hl
    refine Or.inl ⟨hP.sub r (by rw [hsp]; simp) hl, ?_⟩
    rintro ⟨r', hr', hl'⟩
    have hn := hP.nodup
    rw [hsp] at hn
    simp only [List.flatten_append, List.flatten_cons, List.map_append] at hn
    obtain ⟨v, hv, rfl⟩ := hl
    obtain ⟨v', hv', e'⟩ := hl'
    refine (List.nodup_append.1 hn).2.2 _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨r', hr', hv'⟩)) _ ?_ e'.symm
    exact List.mem_append_left _ (List.mem_map_of_mem hv)
  obtain ⟨J₁, i, J₂, o₁, o₂, rfl, ho, rfl⟩ := split_rows J hsp
  cases i with
  | inr l =>
    obtain ⟨rfl, rfl⟩ : r = [l.out] ∧ o₁ = [] := by
      cases o₁ <;> simp_all [op]
    exact works_one hT' hG' _ (hsub ⟨_, by simp, rfl⟩)
  | inl x =>
    rcases o₁ with _ | ⟨o, _ | ⟨o', o₁⟩⟩
    · simp only [op, List.nil_append, List.cons.injEq] at ho
      obtain ⟨rfl, -⟩ := ho
      exact works_one hT' hG' _ (hsub ⟨_, by simp, rfl⟩)
    · simp only [op, List.cons_append, List.nil_append, List.cons.injEq] at ho
      obtain ⟨rfl, rfl, -⟩ := ho
      set H := afterRows G ((J₁.map (op p q)).flatten ++ [[(p (lower x), lower x)]]) with hH
      have hx : (Sum.inl x : End α ⊕ Sym2 (End α)) ∈ J₁ ++ .inl x :: J₂ := by simp
      have own : (tri p q x).Nodup := h.own _ hx
      simp only [tri, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true] at own
      obtain ⟨⟨n1, n2⟩, n3⟩ := own
      have c1 : s(p (lower x), lower x) ∈ G := h.sub _ hx _ (by simp [cl, tri])
      have c2 : s(p (q x), q x) ∈ G := h.sub _ hx _ (by simp [cl, tri])
      have c3 : s(x, p x) ∈ G := h.sub _ hx _ (by simp [cl, tri])
      -- the pancake of `x` has no link left
      have alone : ∀ e f : End α, s(e, f) ∈ H \ cuts [(p (q x), q x), (x, p x)] → e.1 ≠ x.1 := by
        rintro e f ⟨h1, h2⟩ he
        rcases eq_or_lower_end he with rfl | rfl
        · refine h2 ⟨(e, p e), by simp, ?_⟩
          rw [hM.1 _ _ _ h1 (hsub ⟨(e, p e), by simp, rfl⟩)]; rfl
        · rcases h1 with ⟨h1, h3⟩ | ⟨r, hr, h1⟩
          · refine h3 ⟨[(p (lower x), lower x)], by simp, _, List.mem_singleton_self _, ?_⟩
            rw [hMG.1 _ _ _ h1 (by rw [Sym2.eq_swap]; exact c1)]; exact Sym2.eq_swap
          · rcases List.mem_append.1 hr with hr | hr
            · obtain ⟨j, hj, hr⟩ := mem_rows.1 hr
              obtain ⟨y, rfl, h4⟩ := contact_op hr h1
              have hy : (Sum.inl y : End α ⊕ Sym2 (End α)) ∈ J₁ ++ .inl x :: J₂ := by simp [hj]
              have key : s(p (lower x), lower x) ∈ cl p q (.inl y) := by
                rcases Sym2.eq_iff.1 h4 with ⟨h5, -⟩ | ⟨h5, -⟩
                · rw [h5]; simp [cl, tri]
                · rw [h5, Sym2.eq_swap]; simp [cl, tri]
              have := h.disj _ hy _ hx _ key (by simp [cl, tri])
              rw [this] at hj
              exact (List.nodup_append.1 h.nodup).2.2 _ hj _ List.mem_cons_self rfl
            · rw [List.mem_singleton.1 hr] at h1; simp [contacts] at h1
      have iso : ∀ a, SamePiece (H \ cuts [(p (q x), q x), (x, p x)]) x.1 a → a = x.1 := by
        intro a ha
        have := SamePiece.const (fun a => a = x.1) (fun e f hef => propext
          ⟨fun h => absurd h (alone e f hef), fun h => absurd h (alone f e (by rwa [Sym2.eq_swap]))⟩) ha
        exact this.mp rfl
      refine works_two hT' hG' _ _ _ _ hsub (by simpa [cut] using n3) ?_
      rintro ⟨k, b⟩ hk hp
      have hp := iso _ hp
      fin_cases k <;> cases b
      · -- the partner of `q x` lies on the pancake of `x`
        have hp : (p (q x)).1 = x.1 := hp
        rcases eq_or_lower_end hp with h5 | h5
        · rw [h5] at c2 n3
          rw [hMG.1 _ _ _ c3 c2] at n3
          exact n3 rfl
        · rw [h5] at c2 n1
          rw [Sym2.eq_swap] at c1
          rw [hMG.1 _ _ _ c1 c2] at n1
          exact n1 Sym2.eq_swap
      · exact h.ne x hx hp
      · exact hk rfl
      · have hp : (p x).1 = x.1 := hp
        exact link_ne hT (hG c3) hp.symm
    · simp [op] at ho

/-! ### Conflicts stay in one block -/

/-- the operations have cuts in one block -/
def Conf (p q : End α → End α) (blk : α → ℕ) (i j : End α ⊕ Sym2 (End α)) : Prop :=
  ∃ v ∈ (op p q i).flatten, ∃ v' ∈ (op p q j).flatten, blk v.1.1 = blk v'.1.1

theorem Ok.touch (h : Ok G p q J) (hMG : IsMatching G) {x e f : End α} (hx : .inl x ∈ J) (hef : s(e, f) ∈ G)
    (he : x.1 = e.1) : s(e, f) ∈ cl p q (.inl x) := by
  have c1 : s(p (lower x), lower x) ∈ G := h.sub _ hx _ (by simp [cl, tri])
  have c3 : s(x, p x) ∈ G := h.sub _ hx _ (by simp [cl, tri])
  rcases eq_or_lower_end he.symm with rfl | rfl
  · rw [hMG.1 _ _ _ hef c3]; simp [cl, tri]
  · rw [hMG.1 _ _ _ hef (by rw [Sym2.eq_swap]; exact c1), Sym2.eq_swap]; simp [cl, tri]

theorem Ok.conf_of_meet (h : Ok G p q J) (hMG : IsMatching G) {blk : α → ℕ}
    (hb : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) {A : List (End α ⊕ Sym2 (End α))} (hA : A.Nodup)
    (hAJ : ∀ i ∈ A, i ∈ J) {i j} (hi : i ∈ J) (hj : j ∈ J) (hiA : i ∉ A) (hjA : j ∉ A) {r r' : Row α}
    (hr : r ∈ op p q i) (hr' : r' ∈ op p q j)
    (hm : Meet (performAll G (A.map (op p q)).flatten) r r') : Conf p q blk i j := by
  classical
  rw [performAll_eq_afterRows (h.mono hA hAJ).proper] at hm
  obtain ⟨v, hv, v', hv', hm⟩ := hm
  let φ : α → ℕ := fun a => if h : ∃ x : End α, .inl x ∈ A ∧ x.1 = a then blk (q h.choose).1 else blk a
  have uniq : ∀ x y : End α, .inl x ∈ A → .inl y ∈ A → x.1 = y.1 → x = y := by
    intro x y hx hy hxy
    have c3 : s(x, p x) ∈ G := h.sub _ (hAJ _ hx) _ (by simp [cl, tri])
    have h1 := h.touch hMG (hAJ _ hy) c3 hxy.symm
    exact Sum.inl_injective (h.disj _ (hAJ _ hx) _ (hAJ _ hy) _ (by simp [cl, tri]) h1)
  have φ1 : ∀ x : End α, .inl x ∈ A → φ x.1 = blk (q x).1 := by
    intro x hx
    have hh : ∃ y : End α, .inl y ∈ A ∧ y.1 = x.1 := ⟨x, hx, rfl⟩
    have : φ x.1 = blk (q hh.choose).1 := dite_eq_left hh
    rw [this, uniq _ _ hh.choose_spec.1 hx hh.choose_spec.2]
  have φ2 : ∀ a, (∀ x : End α, .inl x ∈ A → x.1 ≠ a) → φ a = blk a := by
    intro a ha
    exact dite_eq_right fun ⟨x, h1, h2⟩ => ha x h1 h2
  have uncut : ∀ e f : End α, s(e, f) ∈ G → (∀ i ∈ A, s(e, f) ∉ cl p q i) → φ e.1 = blk e.1 := by
    intro e f hef hn
    exact φ2 _ fun x hx he => hn _ hx (h.touch hMG (hAJ _ hx) hef he)
  have key := SamePiece.const φ (fun e f hef => ?_) hm
  · refine ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, v', List.mem_flatten.2 ⟨r', hr', hv'⟩, ?_⟩
    have c1 : s(v.1, v.2) ∈ cl p q i := mem_cuts_op hr ⟨v, hv, rfl⟩
    have c2 : s(v'.1, v'.2) ∈ cl p q j := mem_cuts_op hr' ⟨v', hv', rfl⟩
    rwa [uncut _ _ (h.sub i hi _ c1) fun k hk hc => hiA (h.disj _ hi _ (hAJ _ hk) _ c1 hc ▸ hk),
      uncut _ _ (h.sub j hj _ c2) fun k hk hc => hjA (h.disj _ hj _ (hAJ _ hk) _ c2 hc ▸ hk)] at key
  · rcases hef with ⟨h1, h2⟩ | ⟨r₀, hr₀, h1⟩
    · have h3 : ∀ i ∈ A, s(e, f) ∉ cl p q i := fun i hi hc => by
        obtain ⟨r₁, h4, h5⟩ := cl_mem_op hc
        exact h2 ⟨r₁, mem_rows.2 ⟨i, hi, h4⟩, h5⟩
      rw [uncut e f h1 h3, uncut f e (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]), hb e f h1]
    · obtain ⟨k, hk, hr₀⟩ := mem_rows.1 hr₀
      obtain ⟨x, rfl, h4⟩ := contact_op hr₀ h1
      have h5 : φ (q x).1 = blk (q x).1 := by
        refine φ2 _ fun y hy hyx => ?_
        have c2 : s(p (q x), q x) ∈ G := h.sub _ (hAJ _ hk) _ (by simp [cl, tri])
        have h6 := h.touch (e := q x) (f := p (q x)) hMG (hAJ _ hy) (by rwa [Sym2.eq_swap]) hyx
        rw [Sym2.eq_swap] at h6
        have := Sum.inl_injective (h.disj _ (hAJ _ hy) _ (hAJ _ hk) _ h6 (by simp [cl, tri]))
        rw [this] at hyx
        exact h.ne x (hAJ _ hk) hyx.symm
      rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h5, φ1 _ hk]
      · rw [h5, φ1 _ hk]

theorem op_length (i) : (op p q i).flatten.length ≤ 3 := by
  cases i <;> simp [op]

theorem Ok.conf_degree [Fintype α] (h : Ok G p q J) (hMG : IsMatching G) {blk : α → ℕ} {K : ℕ}
    (hK : ∀ c, {a | blk a = c}.ncard ≤ K) (i) {m : ℕ} (g : Fin m → End α ⊕ Sym2 (End α))
    (hg : Function.Injective g) (hgJ : ∀ k, g k ∈ J) :
    {k | Conf p q blk i (g k)}.ncard ≤ 3 * (2 * K) := by
  classical
  let B : Finset (End α) := (op p q i).flatten.toFinset.biUnion fun v =>
    Finset.univ.filter fun e : End α => blk v.1.1 = blk e.1
  have hB : B.card ≤ 3 * (2 * K) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (2 * K) fun v _ => ?_).trans
      (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (op_length i)))
    have h1 : (Finset.univ.filter fun e : End α => blk v.1.1 = blk e.1) =
        (Finset.univ.filter fun a : α => blk a = blk v.1.1) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have h2 := hK (blk v.1.1)
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h2
    rw [h1, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_bool]
    omega
  rw [← Set.ncard_coe_finset] at hB
  refine le_trans ?_ hB
  have h1 : ∀ k ∈ {k | Conf p q blk i (g k)}, ∃ e ∈ (B : Set (End α)), ∃ v ∈ (op p q (g k)).flatten, v.1 = e := by
    rintro k ⟨v, hv, v', hv', e⟩
    refine ⟨v'.1, ?_, v', hv', rfl⟩
    simp only [B, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
    exact ⟨v, hv, Finset.mem_univ _, e⟩
  rcases Set.eq_empty_or_nonempty {k | Conf p q blk i (g k)} with h0 | ⟨k₀, hk₀⟩
  · rw [h0]; simp
  obtain ⟨e₀, -⟩ := h1 k₀ hk₀
  have : Nonempty (End α) := ⟨e₀⟩
  choose! f hf hf' using h1
  refine Set.ncard_le_ncard_of_injOn f hf (fun k hk k' hk' e => ?_) (Finset.finite_toSet _)
  obtain ⟨v, hv, h1⟩ := hf' k hk
  obtain ⟨v', hv', h2⟩ := hf' k' hk'
  have c1 : s(v.1, v.2) ∈ cl p q (g k) := by rw [← op_cl]; exact List.mem_map_of_mem hv
  have c2 : s(v'.1, v'.2) ∈ cl p q (g k') := by rw [← op_cl]; exact List.mem_map_of_mem hv'
  have h3 : v'.1 = v.1 := by rw [h1, h2, e]
  have h4 := hMG.1 _ _ _ (h.sub _ (hgJ k) _ c1) (h3 ▸ h.sub _ (hgJ k') _ c2)
  rw [h3, ← h4] at c2
  exact hg (h.disj _ (hgJ k) _ (hgJ k') _ c1 c2)

/-! ### The plan -/

/-- **The plan.** `X` are the roles. Their cuts are disjoint and not in `F`. The plan keeps `F` and makes the
links `s(q x, x)`. The size and the degree do not depend on the number of pancakes. -/
theorem burnt_plan [Fintype α] [DecidableEq α] {G F : Links α} {T : Stack α} (hT : Full T) (hG : G ⊆ links T)
    (hF : F ⊆ G) (p q : End α → End α) (X : Finset (End α))
    (own : ∀ x ∈ X, (tri p q x).Nodup) (sub : ∀ x ∈ X, ∀ l ∈ tri p q x, l ∈ G \ F)
    (new : ∀ x ∈ X, s(q x, x) ∉ G) (ne : ∀ x ∈ X, (q x).1 ≠ x.1)
    (disj : ∀ x ∈ X, ∀ y ∈ X, ∀ l, l ∈ tri p q x → l ∈ tri p q y → x = y)
    (blk : α → ℕ) (hb : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) {K : ℕ}
    (hK : ∀ c, {a | blk a = c}.ncard ≤ K) :
    ∃ ops, IsPlan G F {l | ∃ x ∈ X, l = s(q x, x)} ops ∧ Flexible G ops 3 (3 * (2 * K)) := by
  classical
  have hMG := matching_of_realizes hT hG
  let R : Finset (Sym2 (End α)) := (Set.toFinite {l | l ∈ G \ F ∧ ∀ x ∈ X, l ∉ tri p q x}).toFinset
  have hR : ∀ l, l ∈ R ↔ l ∈ G \ F ∧ ∀ x ∈ X, l ∉ tri p q x := fun l => by simp [R]
  let J : List (End α ⊕ Sym2 (End α)) := X.toList.map .inl ++ R.toList.map .inr
  have J1 : ∀ x, .inl x ∈ J ↔ x ∈ X := fun x => by simp [J]
  have J2 : ∀ l, .inr l ∈ J ↔ l ∈ R := fun x => by simp [J]
  have subJ : ∀ i ∈ J, ∀ l ∈ cl p q i, l ∈ G \ F := by
    rintro (x | l') hi l hl
    · exact sub x ((J1 x).1 hi) l hl
    · rw [List.mem_singleton.1 hl]; exact ((hR _).1 ((J2 _).1 hi)).1
  have ok : Ok G p q J := by
    refine ⟨?_, fun i hi l hl => (subJ i hi l hl).1, ?_, ?_, fun x hx => new x ((J1 x).1 hx),
      fun x hx => ne x ((J1 x).1 hx)⟩
    · refine List.nodup_append.2 ⟨X.nodup_toList.map Sum.inl_injective, R.nodup_toList.map Sum.inr_injective, ?_⟩
      intro a ha b hb
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      simp
    · rintro (x | l) hi
      · exact own x ((J1 x).1 hi)
      · simp [cl]
    · rintro (x | l₁) hi (y | l₂) hj l hl hl'
      · rw [disj x ((J1 x).1 hi) y ((J1 y).1 hj) l hl hl']
      · rw [List.mem_singleton.1 hl'] at hl
        exact absurd hl (((hR _).1 ((J2 _).1 hj)).2 x ((J1 x).1 hi))
      · rw [List.mem_singleton.1 hl] at hl'
        exact absurd hl' (((hR _).1 ((J2 _).1 hi)).2 y ((J1 y).1 hj))
      · rw [← List.mem_singleton.1 hl, ← List.mem_singleton.1 hl']
  refine ⟨J.map (op p q), ⟨hF, ok.proper.nodup, ?_, ?_, ok.proper.nonempty⟩, ⟨?_, ?_, ?_⟩⟩
  · intro l
    have e : (∃ v ∈ (J.map (op p q)).flatten.flatten, l = cut v) ↔ ∃ i ∈ J, l ∈ cl p q i := by
      rw [← List.mem_flatMap, ← op_flat, List.mem_map]
      simp only [eq_comm]
    rw [e]
    constructor
    · intro hl
      by_cases h : ∃ x ∈ X, l ∈ tri p q x
      · obtain ⟨x, hx, h⟩ := h
        exact ⟨.inl x, (J1 x).2 hx, h⟩
      · push Not at h
        exact ⟨.inr l, (J2 l).2 ((hR l).2 ⟨hl, h⟩), by simp [cl]⟩
    · rintro ⟨i, hi, hl⟩
      exact subJ i hi l hl
  · intro l
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨[(p (q x), q x), (x, p x)], mem_rows.2 ⟨.inl x, (J1 x).2 hx, by simp [op]⟩, by simp [contacts]⟩
    · rintro ⟨r, hr, hl⟩
      obtain ⟨i, hi, hr⟩ := mem_rows.1 hr
      obtain ⟨x, rfl, rfl⟩ := contact_op hr hl
      exact ⟨x, (J1 x).1 hi, rfl⟩
  · intro o ho
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ho
    exact op_length i
  · intro ops' hperm
    obtain ⟨J', hJ, rfl⟩ : ∃ J' : List (End α ⊕ Sym2 (End α)), J'.Perm J ∧ ops' = J'.map (op p q) := by
      obtain ⟨J', h1, h2⟩ := (congrFun₂ (List.eq_map_comp_perm (op p q)) ops' J).mpr hperm
      exact ⟨J', h2, h1⟩
    exact (ok.mono (hJ.nodup_iff.2 ok.nodup) fun i hi => hJ.mem_iff.1 hi).workAll hT hG
  · have hlen : (J.map (op p q)).length = J.length := List.length_map _
    let g : Fin (J.map (op p q)).length → End α ⊕ Sym2 (End α) := fun k => J[k.1]'(hlen ▸ k.2)
    have hg : ∀ k, (J.map (op p q))[k] = op p q (g k) := fun k => by simp [g]
    have hgi : Function.Injective g := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff ok.nodup).1 h)
    have hgJ : ∀ k, g k ∈ J := fun k => List.getElem_mem _
    refine ⟨fun a b => Conf p q blk (g a) (g b), fun a => ok.conf_degree hMG hK _ g hgi hgJ, ?_⟩
    rintro S a b hS haS hbS - ⟨r, hr, r', hr', h⟩
    have e : (S.map ((J.map (op p q))[·])) = (S.map g).map (op p q) := by
      rw [List.map_map]
      exact List.map_congr_left fun k _ => hg k
    rw [e] at h
    rw [hg] at hr hr'
    have nm : ∀ c, c ∉ S → g c ∉ S.map g := fun c hc hh => by
      obtain ⟨d, h1, h2⟩ := List.mem_map.1 hh
      exact hc (hgi h2 ▸ h1)
    refine ok.conf_of_meet hMG hb (hS.map hgi) (fun i hi => ?_) (hgJ a) (hgJ b) (nm a haS) (nm b hbS) hr hr' h
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    exact hgJ k

end Burnt
end Pancake.FT
