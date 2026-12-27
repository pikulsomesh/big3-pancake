import PancakeBounds.Copies
import PancakeBounds.Tiles

/-!
# Many copies of one row (Lemma 12 of Qin, Sun and Wang, arXiv 2612.29200)

`batch`: for every row that works there is a number `N` such that for every `a` the pieces of `a` copies
can be placed in at most `N` segments, each made of copies of one piece only, so that all copies run
one after another without extra flips. Unlike `copies` this has no limit on the number of cuts.

The proof is the paper's: running one copy permutes the gaps around its pieces by a signed permutation that
does not depend on what lies in the gaps, and the tile ends chosen in `Tiles.lean` supply the pieces.
-/

namespace Pancake.Batch
open Pancake.Rows Pancake.Tiles Equiv

/-! ### One copy permutes the gaps -/

section
variable {ι γ : Type*}

def act (x : Cut (ι ⊕ γ)) : Option (Cut ι) := match x with
  | (Sum.inl i, b) => some (i, b)
  | (Sum.inr _, _) => none
def gapOf (x : Cut (ι ⊕ γ)) : Option γ := match x with
  | (Sum.inl _, _) => none
  | (Sum.inr j, _) => some j

theorem act_inl (i : ι) (b : Bool) : act ((Sum.inl i, b) : Cut (ι ⊕ γ)) = some (i, b) := rfl
theorem act_inr (j : γ) (b : Bool) : act ((Sum.inr j, b) : Cut (ι ⊕ γ)) = none := rfl
theorem gapOf_inl (i : ι) (b : Bool) : gapOf ((Sum.inl i, b) : Cut (ι ⊕ γ)) = none := rfl
theorem gapOf_inr (j : γ) (b : Bool) : gapOf ((Sum.inr j, b) : Cut (ι ⊕ γ)) = some j := rfl

theorem act_rv (L : List (Cut (ι ⊕ γ))) : (rv L).filterMap act = rv (L.filterMap act) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h : rv (x :: L) = rv L ++ [(x.1, !x.2)] := by simp [rv]
    rw [h, List.filterMap_append, ih]
    obtain ⟨i | j, b⟩ := x <;> simp [act_inl, act_inr, rv, List.filterMap_cons]
theorem gap_rv (L : List (Cut (ι ⊕ γ))) : (rv L).filterMap gapOf = (L.filterMap gapOf).reverse := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h : rv (x :: L) = rv L ++ [(x.1, !x.2)] := by simp [rv]
    rw [h, List.filterMap_append, ih]
    obtain ⟨i | j, b⟩ := x <;> simp [gapOf_inl, gapOf_inr, List.filterMap_cons]

theorem run_gaps {vs : List ι} {L : List (Cut ι)} (h : Run vs L) :
    ∀ K : List (Cut (ι ⊕ γ)), K.filterMap act = L →
      ∃ K', Steps (vs.map Sum.inl) K K' ∧ K'.filterMap act = [] ∧
        (K'.filterMap gapOf).Perm (K.filterMap gapOf) := by
  induction h with
  | nil => exact fun K hK => ⟨K, Steps.nil K, hK, List.Perm.refl _⟩
  | @cons t vs A B _ ih =>
    intro K hK
    obtain ⟨K1, K2, rfl, h1, h2⟩ := List.filterMap_eq_append_iff.1 hK
    obtain ⟨M1, x, M2, rfl, h3, h4, h5⟩ := List.filterMap_eq_cons_iff.1 h2
    obtain rfl : x = (Sum.inl t, true) := by
      obtain ⟨i | j, b⟩ := x <;> simp [act] at h4
      simp [h4]
    have h6 : (K1 ++ M1).filterMap act = A := by
      rw [List.filterMap_append, h1, List.filterMap_eq_nil_iff.2 h3, List.append_nil]
    obtain ⟨K', g1, g2, g3⟩ := ih (rv (K1 ++ M1) ++ M2) (by
      rw [List.filterMap_append, act_rv, h6, h5])
    refine ⟨K', ?_, g2, g3.trans ?_⟩
    · have := Steps.cons (t := (Sum.inl t : ι ⊕ γ)) (K1 ++ M1) M2 g1
      simpa using this
    · rw [List.filterMap_append, gap_rv]
      simp only [List.filterMap_append, List.filterMap_cons, gapOf, ← List.append_assoc]
      exact (List.reverse_perm _).append_right _

variable {κ : Type*}
/-- put lists for the gap symbols, and new names for the cuts -/
def fill (f : ι → κ) (G : γ → List (Cut κ)) (x : Cut (ι ⊕ γ)) : List (Cut κ) := match x with
  | (Sum.inl i, b) => [(f i, b)]
  | (Sum.inr j, b) => sgn b (G j)

theorem sgn_not (b : Bool) (L : List (Cut κ)) : sgn (!b) L = rv (sgn b L) := by
  cases b <;> simp [sgn, rv_rv]

theorem fill_rv (f : ι → κ) (G : γ → List (Cut κ)) (L : List (Cut (ι ⊕ γ))) :
    (rv L).flatMap (fill f G) = rv (L.flatMap (fill f G)) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h : rv (x :: L) = rv L ++ [(x.1, !x.2)] := by simp [rv]
    rw [h, List.flatMap_append, ih, List.flatMap_cons (xs := L), rv_append]
    congr 1
    obtain ⟨i | j, b⟩ := x
    · simp [fill, rv]
    · simp [fill, sgn_not]

theorem Steps.fill (f : ι → κ) (G : γ → List (Cut κ)) {us : List (ι ⊕ γ)} {K K' : List (Cut (ι ⊕ γ))}
    (h : Steps us K K') : ∀ vs : List ι, us = vs.map Sum.inl →
      Steps (vs.map f) (K.flatMap (fill f G)) (K'.flatMap (fill f G)) := by
  induction h with
  | nil L => intro vs hv; obtain rfl : vs = [] := by simpa using hv.symm
             exact Steps.nil _
  | @cons t us L' A B _ ih =>
    intro vs hv
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at hv
      obtain ⟨rfl, hv⟩ := hv
      have := Steps.cons (t := f v) (A.flatMap (Batch.fill f G)) (B.flatMap (Batch.fill f G))
        (by have := ih vs hv; rwa [List.flatMap_append, fill_rv] at this)
      simpa [List.flatMap_append, List.flatMap_cons, Batch.fill] using this
end

/-- the pieces `β` with the gaps `G` around them -/
def weave {κ : Type*} {r : ℕ} (β : Fin r → List (Cut κ)) (G : Fin (r + 1) → List (Cut κ)) :
    List (Cut κ) :=
  G 0 ++ (List.finRange r).flatMap fun b => β b ++ G b.succ

/-- the gaps after a signed permutation -/
def after {κ : Type*} {n : ℕ} (π : Perm (Fin n)) (ε : Fin n → Bool) (G : Fin n → List (Cut κ)) :
    List (Cut κ) :=
  (List.finRange n).flatMap fun k => sgn (ε (π.symm k)) (G (π.symm k))

theorem one_copy {ι : Type*} {r : ℕ} {vs : List ι} (β : Fin r → List (Cut ι))
    (h : Run vs ((List.finRange r).flatMap β)) : ∃ (π : Perm (Fin (r + 1))) (ε : Fin (r + 1) → Bool),
    ∀ {κ : Type} (f : ι → κ) (G : Fin (r + 1) → List (Cut κ)),
      Steps (vs.map f) (weave (fun b => (β b).map fun x => (f x.1, x.2)) G) (after π ε G) := by
  let K : List (Cut (ι ⊕ Fin (r + 1))) := weave (fun b => (β b).map fun x => (Sum.inl x.1, x.2))
    (fun j => [(Sum.inr j, true)])
  have hact : ∀ b, ((β b).map fun x => ((Sum.inl x.1, x.2) : Cut (ι ⊕ Fin (r + 1)))).filterMap act =
      β b := fun b => by
    rw [List.filterMap_map]
    exact List.filterMap_some
  have hgap : ∀ b, ((β b).map fun x => ((Sum.inl x.1, x.2) : Cut (ι ⊕ Fin (r + 1)))).filterMap gapOf =
      [] := fun b => by simp [gapOf]
  have h1 : K.filterMap act = (List.finRange r).flatMap β := by
    simp only [K, weave, List.filterMap_append, List.filterMap_flatMap, hact]
    simp [act_inr, List.filterMap_cons]
  have h2 : K.filterMap gapOf = List.finRange (r + 1) := by
    simp only [K, weave, List.filterMap_append, List.filterMap_flatMap, hgap, List.finRange_succ]
    simp [gapOf, ← List.map_eq_flatMap]
  obtain ⟨K', g1, g2, g3⟩ := run_gaps h K h1
  rw [h2] at g3
  -- read off the signed permutation
  obtain ⟨M, rfl⟩ : ∃ M : List (Cut (Fin (r + 1))), K' = M.map fun x => (Sum.inr x.1, x.2) := by
    clear g1 g3
    induction K' with
    | nil => exact ⟨[], rfl⟩
    | cons x K' ih =>
      obtain ⟨i | j, b⟩ := x
      · simp [act] at g2
      · obtain ⟨M, rfl⟩ := ih (by simpa [act] using g2)
        exact ⟨(j, b) :: M, rfl⟩
  have g4 : (M.map Prod.fst).Perm (List.finRange (r + 1)) := by
    have : (M.map fun x => ((Sum.inr x.1, x.2) : Cut (ι ⊕ Fin (r + 1)))).filterMap gapOf =
        M.map Prod.fst := by
      rw [List.filterMap_map, ← List.filterMap_eq_map]; rfl
    rwa [this] at g3
  have hlen : M.length = r + 1 := by simpa using g4.length_eq
  have hnd : (M.map Prod.fst).Nodup := g4.nodup_iff.2 (List.nodup_finRange _)
  let e : Fin (r + 1) → Fin (r + 1) := fun k => (M[k.1]'(by omega)).1
  have he : Function.Injective e := by
    intro k k' hk
    have := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨k.1, by simp; omega⟩)
      (a₂ := ⟨k'.1, by simp; omega⟩) (by simpa [e] using hk)
    exact Fin.ext (by simpa using this)
  let E : Perm (Fin (r + 1)) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 he)
  refine ⟨E.symm, fun j => (M[(E.symm j).1]'(by omega)).2, fun {κ} f G => ?_⟩
  have g5 := Steps.fill f G g1 vs rfl
  have e1 : K.flatMap (fill f G) = weave (fun b => (β b).map fun x => (f x.1, x.2)) G := by
    simp [K, weave, List.flatMap_append, List.flatMap_assoc, fill, sgn, List.flatMap_map,
      ← List.map_eq_flatMap]
  have e2 : (M.map fun x => ((Sum.inr x.1, x.2) : Cut (ι ⊕ Fin (r + 1)))).flatMap (fill f G) =
      after E.symm (fun j => (M[(E.symm j).1]'(by omega)).2) G := by
    rw [List.flatMap_map]
    have : M = (List.finRange (r + 1)).map fun k => M[k.1]'(by omega) := by
      apply List.ext_getElem (by simp [hlen]); intro i h1 h2; simp
    conv_lhs => rw [this]
    rw [List.flatMap_map]
    simp only [after, Equiv.symm_symm, Equiv.symm_apply_apply]
    rfl
  rwa [e1, e2] at g5

/-! ### Tiles that hold lists of pieces -/

section
variable {r : ℕ} {κ : Type*} {n : ℕ} {w : Fin n → ℕ}

/-- is this end the left end of its tile (`true`) or the right end? -/
def lft (m : ℕ) : Bool := decide (m % 2 = 0)

/-- the content of gap `j`, if the end `l` of a tile holds the list `E l`, read inwards from there -/
def gapL (E : Lab w → List (Cut κ)) (j : Fin n) : List (Cut κ) :=
  (List.finRange (2 * w j)).flatMap fun m => sgn (lft m.1) (E ⟨j, m⟩)

/-- the content of all gaps after a signed permutation, by the positions of the ends -/
noncomputable def line (π : Perm (Fin n)) (ε : Fin n → Bool) (E : Lab w → List (Cut κ)) :
    List (Cut κ) :=
  (List.finRange (∑ i, 2 * w i)).flatMap fun z => sgn (lft z.1) (E ((posE π ε w).symm z))

theorem after_eq_line (π : Perm (Fin n)) (ε : Fin n → Bool) (E : Lab w → List (Cut κ)) :
    after π ε (gapL E) = line π ε E := by
  let Z : List (Lab w) := (List.finRange n).flatMap fun k =>
    (if ε (π.symm k) then List.finRange (2 * w (π.symm k))
      else (List.finRange (2 * w (π.symm k))).reverse).map fun m => (⟨π.symm k, m⟩ : Lab w)
  have h1 : after π ε (gapL E) = Z.flatMap fun l => sgn (lft (pos π ε w l)) (E l) := by
    simp only [after, Z, List.flatMap_assoc, List.flatMap_map]
    congr 1; funext k
    have e := sum_even (w := w) (Finset.univ.filter fun i => π i < π (π.symm k))
    cases hε : ε (π.symm k)
    · show rv (gapL E _) = _
      simp only [Bool.false_eq_true, ite_false, gapL]
      rw [← rv_flatMap]
      congr 1; funext m
      have hm := m.2
      have : lft (pos π ε w ⟨π.symm k, m⟩) = !lft m.1 := by
        simp only [lft, pos, hε, Bool.false_eq_true, ite_false]
        by_cases h : m.1 % 2 = 0
        · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
      rw [this]; exact (sgn_not _ _).symm
    · simp only [sgn, ite_true, gapL]
      congr 1; funext m
      have : lft (pos π ε w ⟨π.symm k, m⟩) = lft m.1 := by
        simp only [lft, pos, hε, ite_true]
        congr 1; apply propext; omega
      rw [this]
  have hp : Z.Pairwise fun l l' => pos π ε w l < pos π ε w l' := by
    simp only [Z, List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, (List.pairwise_lt_finRange n).imp ?_⟩
    · cases hε : ε (π.symm k)
      · simp only [Bool.false_eq_true, ite_false, List.pairwise_map, List.pairwise_reverse]
        refine (List.pairwise_lt_finRange _).imp fun {a b} hab => ?_
        have := b.2; have : a.1 < b.1 := hab
        simp only [pos, hε, Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true, List.pairwise_map]
        refine (List.pairwise_lt_finRange _).imp fun {a b} hab => ?_
        have : a.1 < b.1 := hab
        simp only [pos, hε, ite_true]; omega
    · intro k k' hk l hl l' hl'
      obtain ⟨m, _, rfl⟩ := List.mem_map.1 hl
      obtain ⟨m', _, rfl⟩ := List.mem_map.1 hl'
      exact pos_lt_of_rank π ε w (by simpa using hk)
  have hmem : ∀ l, l ∈ Z := by
    rintro ⟨j, m⟩
    simp only [Z, List.mem_flatMap]
    refine ⟨π j, List.mem_finRange _, ?_⟩
    rw [Equiv.symm_apply_apply]
    refine List.mem_map.2 ⟨m, ?_, rfl⟩
    split_ifs <;> simp
  have h2 : Z.map (posE π ε w) = List.finRange (∑ i, 2 * w i) := by
    have hp' : (Z.map (posE π ε w)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact hp.imp fun h => by simpa [posE, Fin.lt_def] using h
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h g => absurd (h.trans g) (lt_irrefl _))
      hp' (List.pairwise_lt_finRange _) ?_
    rw [List.perm_ext_iff_of_nodup (hp'.imp ne_of_lt) (List.nodup_finRange _)]
    intro z
    simp only [List.mem_finRange, iff_true, List.mem_map]
    exact ⟨(posE π ε w).symm z, hmem _, by simp⟩
  rw [h1, line, ← h2, List.flatMap_map]
  congr 1; funext l
  rw [Equiv.symm_apply_apply]; rfl

theorem line_mv (π : Perm (Fin n)) (ε : Fin n → Bool) (E : Lab w → List (Cut κ)) :
    line π ε (fun l => E (mv π ε w l)) = line 1 (fun _ => true) E := by
  simp [line, mv]

theorem line_one (E : Lab w → List (Cut κ)) :
    line 1 (fun _ => true) E = (List.finRange n).flatMap (gapL E) := by
  rw [← after_eq_line]; rfl

theorem flat_ends {β : Type*} {n : ℕ} (hn : 2 ≤ n) (f g : Fin n → List β) (a b : List β)
    (h0 : g ⟨0, by omega⟩ = a ++ f ⟨0, by omega⟩)
    (h1 : g ⟨n - 1, by omega⟩ = f ⟨n - 1, by omega⟩ ++ b)
    (h : ∀ m : Fin n, m.1 ≠ 0 → m.1 ≠ n - 1 → g m = f m) :
    (List.finRange n).flatMap g = a ++ (List.finRange n).flatMap f ++ b := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e : List.finRange (n + 2) = 0 :: ((List.finRange n).map (fun i => i.castSucc.succ) ++
      [Fin.last (n + 1)]) := by
    rw [List.finRange_succ, List.finRange_succ_last]; simp
  have hm : (List.finRange n).flatMap (fun i => g i.castSucc.succ) =
      (List.finRange n).flatMap (fun i => f i.castSucc.succ) := by
    congr 1; funext i
    exact h _ (by simp) (by have := i.2; simp; omega)
  have h0 : g 0 = a ++ f 0 := h0
  have h1 : g (Fin.last (n + 1)) = f (Fin.last (n + 1)) ++ b := h1
  simp only [e, List.flatMap_cons, List.flatMap_append, List.flatMap_map, List.flatMap_nil,
    List.append_nil, hm, h0, h1, List.append_assoc]

theorem telescope {β : Type*} : ∀ {r : ℕ} (B : Fin r → List β) (G p q : Fin (r + 1) → List β),
    q (Fin.last r) = [] → (∀ b : Fin r, q b.castSucc ++ p b.succ = B b) →
    (List.finRange (r + 1)).flatMap (fun j => p j ++ G j ++ q j) =
      p 0 ++ (G 0 ++ (List.finRange r).flatMap fun b => B b ++ G b.succ)
  | 0, B, G, p, q, hq, h => by
    have : q 0 = [] := hq
    simp [List.finRange_succ, this]
  | r + 1, B, G, p, q, hq, h => by
    have ih := telescope (fun b => B b.succ) (fun j => G j.succ) (fun j => p j.succ)
      (fun j => q j.succ) hq (fun b => h b.succ)
    have h0 : q 0 ++ p (Fin.succ 0) = B 0 := h 0
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih, List.finRange_succ (n := r),
      List.flatMap_cons, List.flatMap_map, ← h0]
    simp only [List.append_assoc]

end

section
variable {r : ℕ} {κ : Type*} {w : Fin (r + 1) → ℕ} (hw : ∀ j, 0 < w j) (s : Fin r → Bool)
  (B : Fin r → List (Cut κ))

/-- piece `b` is added at the selected end of boundary `b` -/
def add (l : Lab w) : List (Cut κ) :=
  if l.2.1 = 0 then Fin.cases (motive := fun _ => List (Cut κ)) [] (fun b => if s b then B b else []) l.1
  else if l.2.1 = 2 * w l.1 - 1 then
    Fin.lastCases (motive := fun _ => List (Cut κ)) [] (fun b => if s b then [] else rv (B b)) l.1
  else []

theorem add_eq (l : Lab w) :
    add s B l = [] ∨ ∃ b, l = bd hw (b, s b) ∧ add s B l = sgn (s b) (B b) := by
  obtain ⟨j, m⟩ := l
  by_cases h0 : m.1 = 0
  · induction j using Fin.cases with
    | zero => left; simp [add, h0]
    | succ b =>
      cases hs : s b
      · left; simp [add, h0, hs]
      · refine Or.inr ⟨b, ?_, by simp [add, h0, hs, sgn]⟩
        rw [hs]; show _ = (⟨b.succ, _⟩ : Lab w)
        congr 1; exact Fin.ext h0
  · by_cases h1 : m.1 = 2 * w j - 1
    · have h2 : 2 * w j - 1 ≠ 0 := by omega
      induction j using Fin.lastCases with
      | last => left; simp [add, h1, h2]
      | cast b =>
        cases hs : s b
        · refine Or.inr ⟨b, ?_, by simp only [add, h1, h2, ite_false, ite_true]; simp [hs, sgn]⟩
          rw [hs]; show _ = (⟨b.castSucc, _⟩ : Lab w)
          congr 1; exact Fin.ext h1
        · left; simp only [add, h1, h2, ite_false, ite_true]; simp [hs]
    · left; simp [add, h0, h1]

include hw in
theorem weave_eq (E : Lab w → List (Cut κ)) :
    weave B (gapL E) = line 1 (fun _ => true) fun l => add s B l ++ E l := by
  rw [line_one]
  let p : Fin (r + 1) → List (Cut κ) := fun j =>
    Fin.cases (motive := fun _ => List (Cut κ)) [] (fun b => if s b then B b else []) j
  let q : Fin (r + 1) → List (Cut κ) := fun j =>
    Fin.lastCases (motive := fun _ => List (Cut κ)) [] (fun b => if s b then [] else B b) j
  have h : ∀ j, gapL (fun l => add s B l ++ E l) j = p j ++ gapL E j ++ q j := by
    intro j
    have hj := hw j
    apply flat_ends (by omega)
    · simp [add, p, lft, sgn]
    · have h2 : lft (2 * w j - 1) = false := decide_eq_false (by omega)
      have h3 : 2 * w j - 1 ≠ 0 := by omega
      simp only [h2, sgn, Bool.false_eq_true, ite_false, rv_append, add, h3, ite_true, q]
      congr 1
      induction j using Fin.lastCases with
      | last => simp [rv]
      | cast b =>
        cases hs : s b
        · simp [hs, rv_rv]
        · simp [hs, rv]
    · intro m h0 h1
      simp [add, h0, h1]
  rw [show gapL (fun l => add s B l ++ E l) = fun j => p j ++ gapL E j ++ q j from funext h,
    telescope B (gapL E) p q (by simp [q]) (fun b => by cases hs : s b <;> simp [p, q, hs])]
  simp [p, weave]
end

/-! ### The batch -/

/-- copy `c` of a piece -/
def cop {ι : Type*} (p : List (Cut ι)) (c : ℕ) : List (Cut (ι × ℕ)) := p.map fun x => ((x.1, c), x.2)

/-- A segment: copies `T` of piece `b`, each turned over unless `o`, the whole turned over unless `d`. -/
def seg {ι : Type*} {r : ℕ} (β : Fin r → List (Cut ι)) (g : Fin r × Bool × Bool × List ℕ) :
    List (Cut (ι × ℕ)) := sgn g.2.2.1 (g.2.2.2.flatMap fun c => sgn g.2.1 (cop (β g.1) c))

theorem exists_segs {ι : Type*} {r : ℕ} (β : Fin r → List (Cut ι)) (S : List ℕ) {α : Type*}
    (F : α → List (Cut (ι × ℕ))) : ∀ Z : List α,
      (∀ z ∈ Z, F z = [] ∨ ∃ g : Fin r × Bool × Bool × List ℕ, g.2.2.2.Sublist S ∧ F z = seg β g) →
      ∃ segs : List (Fin r × Bool × Bool × List ℕ), segs.length ≤ Z.length ∧
        (∀ g ∈ segs, g.2.2.2.Sublist S) ∧ segs.flatMap (seg β) = Z.flatMap F
  | [], _ => ⟨[], by simp, by simp, by simp⟩
  | z :: Z, h => by
    obtain ⟨segs, h1, h2, h3⟩ := exists_segs β S F Z fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h z List.mem_cons_self with h4 | ⟨g, h4, h5⟩
    · exact ⟨segs, by simp; omega, h2, by simp [h3, h4]⟩
    · refine ⟨g :: segs, by simp; omega, ?_, by simp [h3, h5]⟩
      intro g' hg'
      rcases List.mem_cons.1 hg' with rfl | hg'
      · exact h4
      · exact h2 g' hg'

/-- **Lemma 12.** Let a row with the visits `vs` run on the pieces `β`. Then there is `N`, and for every
list `S` of copies a placement of their pieces in at most `N` segments, such that all copies run one
after another in the order of `S`, with one flip per visit. -/
theorem batch {ι : Type} {r : ℕ} {vs : List ι} (β : Fin r → List (Cut ι))
    (h : Run vs ((List.finRange r).flatMap β)) : ∃ N, ∀ S : List ℕ,
      ∃ segs : List (Fin r × Bool × Bool × List ℕ), segs.length ≤ N ∧
        (∀ g ∈ segs, g.2.2.2.Sublist S) ∧
        Run (S.flatMap fun c => vs.map fun v => (v, c)) (segs.flatMap (seg β)) := by
  obtain ⟨π, ε, hπ⟩ := one_copy β h
  obtain ⟨w, hw, s, hs⟩ := exists_ends π ε
  refine ⟨∑ i, 2 * w i, fun S => ?_⟩
  obtain ⟨E, h1, h2⟩ : ∃ E : Lab w → List (Cut (ι × ℕ)),
      Run (S.flatMap fun c => vs.map fun v => (v, c)) (line 1 (fun _ => true) E) ∧
      ∀ l, E l = [] ∨ ∃ (b : Fin r) (T : List ℕ), T.Sublist S ∧ (mv π ε w).SameCycle l (bd hw (b, s b)) ∧
        E l = T.flatMap fun c => sgn (s b) (cop (β b) c) := by
    induction S with
    | nil =>
      refine ⟨fun _ => [], ?_, fun _ => Or.inl rfl⟩
      have : line 1 (fun _ => true) (fun _ : Lab w => ([] : List (Cut (ι × ℕ)))) = [] := by
        simp only [line, List.flatMap_eq_nil_iff]
        intro z _; cases lft z.1 <;> rfl
      rw [this]; exact Run.nil
    | cons c S ih =>
      obtain ⟨E, h1, h2⟩ := ih
      refine ⟨fun l => add s (fun b => cop (β b) c) l ++ E (mv π ε w l), ?_, fun l => ?_⟩
      · rw [← weave_eq hw s (fun b => cop (β b) c) (fun l => E (mv π ε w l)), List.flatMap_cons]
        have := hπ (fun v => (v, c)) (gapL fun l => E (mv π ε w l))
        rw [after_eq_line, line_mv] at this
        exact this.run h1
      · have hl : (mv π ε w).SameCycle l (mv π ε w l) :=
          Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ l)
        rcases add_eq hw s (fun b => cop (β b) c) l with h3 | ⟨b, rfl, h3⟩
        · rcases h2 (mv π ε w l) with h4 | ⟨b, T, h5, h6, h7⟩
          · left; simp [h3, h4]
          · exact Or.inr ⟨b, T, h5.cons c, hl.trans h6, by simp [h3, h7]⟩
        · right
          rcases h2 (mv π ε w (bd hw (b, s b))) with h4 | ⟨b', T, h5, h6, h7⟩
          · exact ⟨b, [c], by simp, Perm.SameCycle.refl _ _, by simp [h3, h4]⟩
          · obtain rfl := hs b b' (hl.trans h6)
            exact ⟨b, c :: T, h5.cons_cons c, Perm.SameCycle.refl _ _, by simp [h3, h7]⟩
  obtain ⟨segs, g1, g2, g3⟩ := exists_segs β S
    (fun z : Fin (∑ i, 2 * w i) => sgn (lft z.1) (E ((posE 1 (fun _ => true) w).symm z)))
    (List.finRange _) fun z _ => by
      rcases h2 ((posE 1 (fun _ => true) w).symm z) with h3 | ⟨b, T, h3, _, h4⟩
      · left; rw [h3]; cases lft z.1 <;> rfl
      · exact Or.inr ⟨(b, s b, lft z.1, T), h3, by rw [h4]; rfl⟩
  refine ⟨segs, by simpa using g1, g2, ?_⟩
  rw [g3]; exact h1

/-- the placement holds exactly the cuts that are visited -/
theorem run_perm {ι : Type*} {vs : List ι} {L : List (Cut ι)} (h : Run vs L) :
    (L.map Prod.fst).Perm vs := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons A B _ ih =>
    have e : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
      simp [rv, List.map_reverse, Function.comp_def]
    rw [List.map_append, e] at ih
    rw [List.map_append, List.map_cons]
    exact List.perm_middle.trans
      ((((List.reverse_perm _).symm.append_right _).trans ih).cons _)

end Pancake.Batch
