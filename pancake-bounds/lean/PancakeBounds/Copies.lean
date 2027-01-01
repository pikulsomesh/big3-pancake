import PancakeBounds.CopiesData

/-!
# Many copies of a sequence of rows run without extra flips

Take a sequence of rows, each with at most three cuts and each able to run alone. Then the pieces of
`M` copies of the whole sequence can be placed in the stack so that all copies run one after another,
with at most one flip per cut, for every `M` (`copies`, `copies_real`). In this placement every piece
of the sequence has its own zone, holding that piece from all copies in order. Here a piece is a block
of cuts that lie next to each other; in `Rows.lean` a piece is an uncut run of pancakes.

The statement and the idea of the proof (follow the zones as blocks, and add rows one at a time) are
from the project's own written notes on the 4/3 upper bound; the paper of Qin, Sun and Wang
(arXiv 2612.29200) uses a lemma of this kind.
-/

namespace Pancake.Rows

variable {ι κ : Type*}

/-- part of a run: the visits `vs` lead from `L` to `L'` -/
inductive Steps : List ι → List (Cut ι) → List (Cut ι) → Prop
  | nil (L) : Steps [] L L
  | cons {t vs L'} (A B : List (Cut ι)) (h : Steps vs (rv A ++ B) L') :
      Steps (t :: vs) (A ++ (t, true) :: B) L'

theorem Steps.trans {vs ws : List ι} {L L' L'' : List (Cut ι)} (h : Steps vs L L')
    (g : Steps ws L' L'') : Steps (vs ++ ws) L L'' := by
  induction h with
  | nil L => exact g
  | cons A B _ ih => exact Steps.cons A B (ih g)
theorem Steps.right {vs : List ι} {L L' : List (Cut ι)} (h : Steps vs L L') (R : List (Cut ι)) :
    Steps vs (L ++ R) (L' ++ R) := by
  induction h with
  | nil L => exact Steps.nil _
  | @cons t vs L' A B _ ih =>
    have := Steps.cons (t := t) A (B ++ R) (by simpa using ih)
    simpa using this
theorem Steps.run {vs ws : List ι} {L L' : List (Cut ι)} (h : Steps vs L L') (g : Run ws L') :
    Run (vs ++ ws) L := by
  induction h with
  | nil L => exact g
  | cons A B _ ih => exact Run.cons A B (ih g)

theorem exec_steps [DecidableEq κ] : ∀ {vs : List κ} {L L' : List (Cut κ)},
    exec vs L = some L' → Steps vs L L'
  | [], L, L', h => by simp [exec] at h; subst h; exact Steps.nil _
  | t :: vs, L, L', h => by
    rw [exec] at h
    cases e : cutAt t L with
    | none => rw [e] at h; simp at h
    | some r =>
      obtain ⟨A, B⟩ := r
      rw [e] at h
      rw [cutAt_eq e]
      exact Steps.cons A B (exec_steps h)

theorem flatMap_rv (φ : Cut κ → List (Cut ι)) (hφ : ∀ x : Cut κ, φ (x.1, !x.2) = rv (φ x))
    (L : List (Cut κ)) : (rv L).flatMap φ = rv (L.flatMap φ) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : rv (x :: L) = rv L ++ [(x.1, !x.2)] := by simp [rv]
    rw [e, List.flatMap_append, ih, List.flatMap_cons (xs := L), rv_append]; simp [hφ]
theorem flatMap_sgn (φ : Cut κ → List (Cut ι)) (hφ : ∀ x : Cut κ, φ (x.1, !x.2) = rv (φ x))
    (b : Bool) (L : List (Cut κ)) : (sgn b L).flatMap φ = sgn b (L.flatMap φ) := by
  cases b
  · exact flatMap_rv φ hφ L
  · rfl

/-- replace symbols by parts of the stack -/
theorem Steps.map {vs : List κ} {L L' : List (Cut κ)} (h : Steps vs L L') (f : κ → ι)
    (φ : Cut κ → List (Cut ι)) (hφ : ∀ x : Cut κ, φ (x.1, !x.2) = rv (φ x))
    (hv : ∀ t ∈ vs, φ (t, true) = [(f t, true)]) :
    Steps (vs.map f) (L.flatMap φ) (L'.flatMap φ) := by
  induction h with
  | nil L => exact Steps.nil _
  | @cons t vs L' A B _ ih =>
    have := ih (fun s hs => hv s (List.mem_cons_of_mem _ hs))
    rw [List.flatMap_append, flatMap_rv φ hφ] at this
    rw [List.flatMap_append, List.flatMap_cons, hv t (by simp)]
    exact Steps.cons _ _ this

/-! ### zones -/

/-- a cut of one copy: number of the row, number of the cut in the row, number of the copy -/
abbrev Name := ℕ × ℕ × ℕ
/-- a zone: the piece as it lies in each copy, and are later copies below earlier ones? -/
abbrev Zone := (ℕ → List (Cut Name)) × Bool

def exZ (z : Zone) (S : List ℕ) : List (Cut Name) :=
  if z.2 then S.flatMap z.1 else S.reverse.flatMap z.1
/-- the cuts of the copies `S`, from top to bottom, when the zones lie in the order `Zs` -/
def ex (Zs : List Zone) (S : List ℕ) : List (Cut Name) := Zs.flatMap (exZ · S)
def nz (z : Zone) : Zone := (fun c => rv (z.1 c), !z.2)
/-- all zones turned over as one block -/
def neg (Zs : List Zone) : List Zone := (Zs.map nz).reverse

theorem rv_flatMap {β : Type*} (f : β → List (Cut ι)) (S : List β) :
    S.reverse.flatMap (fun c => rv (f c)) = rv (S.flatMap f) := by
  induction S with
  | nil => rfl
  | cons c S ih => rw [List.reverse_cons, List.flatMap_append, ih, List.flatMap_cons (xs := S), rv_append]; simp

theorem exZ_nz (z : Zone) (S : List ℕ) : exZ (nz z) S = rv (exZ z S) := by
  obtain ⟨p, d⟩ := z
  cases d
  · have := rv_flatMap p S.reverse
    simpa [exZ, nz] using this
  · exact rv_flatMap p S
theorem ex_neg (Zs : List Zone) (S : List ℕ) : ex (neg Zs) S = rv (ex Zs S) := by
  rw [ex, ex, ← rv_flatMap, neg, ← List.map_reverse, List.flatMap_map]
  simp only [exZ_nz]
theorem ex_append (Y Z : List Zone) (S : List ℕ) : ex (Y ++ Z) S = ex Y S ++ ex Z S := by simp [ex]
theorem exZ_cons (z : Zone) (c : ℕ) (S : List ℕ) :
    exZ z (c :: S) = if z.2 then z.1 c ++ exZ z S else exZ z S ++ z.1 c := by
  unfold exZ; split_ifs <;> simp

/-- one copy runs through, with result `o`, whatever lies above and however many copies follow -/
def Has (vs : ℕ → List Name) (Zs : List Zone) (o : Out) : Prop :=
  ∀ (c : ℕ) (S : List ℕ) (U : List (Cut Name)),
    Steps (vs c) (U ++ ex Zs (c :: S)) (out o U (ex Zs S))

/-- the zones `Zs` are exactly the pieces `Ps`, in some order, each perhaps turned over -/
def Placed (Ps : List (ℕ → List (Cut Name))) (Zs : List Zone) : Prop :=
  ∃ Qs : List (ℕ → List (Cut Name)), Qs.Perm Ps ∧
    List.Forall₂ (fun q z => z.1 = q ∨ z.1 = fun c => rv (q c)) Qs Zs

theorem Placed.neg {Ps Zs} (h : Placed Ps Zs) : Placed Ps (neg Zs) := by
  obtain ⟨Qs, h1, h2⟩ := h
  refine ⟨Qs.reverse, (List.reverse_perm _).trans h1, ?_⟩
  rw [Rows.neg, List.forall₂_reverse_iff, List.forall₂_map_right_iff]
  refine h2.imp fun q z h => ?_
  rcases h with h | h
  · right; simp [nz, h]
  · left; funext c; simp [nz, h, rv_rv]
theorem Placed.insert {Ps Ps' Y A B} (h : Placed Ps' Y) (g : Placed Ps (A ++ B)) :
    Placed (Ps ++ Ps') (A ++ (Y ++ B)) := by
  obtain ⟨Qs, h1, h2⟩ := h
  obtain ⟨Rs, g1, g2⟩ := g
  have e1 := List.forall₂_take_append _ _ _ g2
  have e2 := List.forall₂_drop_append _ _ _ g2
  refine ⟨Rs.take A.length ++ (Qs ++ Rs.drop A.length), ?_, List.rel_append e1 (List.rel_append h2 e2)⟩
  have : (Rs.take A.length ++ (Qs ++ Rs.drop A.length)).Perm (Rs ++ Qs) := by
    conv_rhs => rw [← List.take_append_drop A.length Rs, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  exact this.trans (g1.append h1)

/-! ### one step -/

/-- name the cuts of a piece -/
def nm (r c : ℕ) (p : List (Cut ℕ)) : List (Cut Name) := p.map fun x => ((r, x.1, c), x.2)
theorem nm_rv (r c : ℕ) (p : List (Cut ℕ)) : nm r c (rv p) = rv (nm r c p) := by
  simp [nm, rv, List.map_reverse, Function.comp_def]
theorem nm_sgn (r c : ℕ) (b : Bool) (p : List (Cut ℕ)) : nm r c (sgn b p) = sgn b (nm r c p) := by
  cases b
  · exact nm_rv r c p
  · rfl

def zoneOf (W : List (List (Cut ℕ))) (r : ℕ) (a : Arr) : Zone :=
  (fun c => nm r c (sgn a.2.1 (W.getD a.1 [])), a.2.2)

/-- what the symbols stand for -/
def phi (r c : ℕ) (U Y : List (Cut Name)) (z : ℕ → List (Cut Name)) (x : Cut ℕ) : List (Cut Name) :=
  if x.1 < 100 then [((r, x.1, c), x.2)]
  else sgn x.2 (if x.1 = 100 then U else if x.1 = 101 then Y else z (x.1 - 200))

theorem phi_rv (r c U Y z) (x : Cut ℕ) : phi r c U Y z (x.1, !x.2) = rv (phi r c U Y z x) := by
  have hs : ∀ (b : Bool) (L : List (Cut Name)), sgn (!b) L = rv (sgn b L) := by
    intro b L; cases b <;> simp [sgn, rv_rv]
  unfold phi
  simp only [hs]
  split_ifs <;> rfl

theorem phi_nm {r c U Y z} {p : List (Cut ℕ)} (h : ∀ x ∈ p, x.1 < 100) :
    p.flatMap (phi r c U Y z) = nm r c p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    rw [List.flatMap_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy), phi,
      ite_eq_left (h x (by simp))]; rfl

theorem phi_z {r c U Y z} (j : ℕ) : phi r c U Y z (200 + j, true) = z j := by
  unfold phi
  rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
  simp [sgn]

theorem getD_lt {W : List (List (Cut ℕ))} (hW : ∀ p ∈ W, ∀ x ∈ p, x.1 < 100) (i : ℕ) (b : Bool) :
    ∀ x ∈ sgn b (W.getD i []), x.1 < 100 := by
  have h : ∀ x ∈ W.getD i [], x.1 < 100 := by
    intro x hx
    rw [List.getD_eq_getElem?_getD] at hx
    cases e : W[i]? with
    | none => rw [e] at hx; simp at hx
    | some p => rw [e] at hx; exact hW p (List.mem_of_getElem? e) x hx
  cases b
  · intro x hx
    simp only [sgn, rv, Bool.false_eq_true, ite_false, List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h y hy
  · exact h

theorem symI_phi {W : List (List (Cut ℕ))} (hW : ∀ p ∈ W, ∀ x ∈ p, x.1 < 100) {r c U Y z}
    {S : List ℕ} : ∀ (as : List Arr) (j : ℕ),
      (∀ i, i < as.length → z (j + i) = ((as.map fun a => exZ (zoneOf W r a) S).getD i [])) →
      (symI W j as).flatMap (phi r c U Y z) = ex (as.map (zoneOf W r)) (c :: S) ∧
      (symR j as).flatMap (phi r c U Y z) = ex (as.map (zoneOf W r)) S
  | [], j, _ => ⟨rfl, rfl⟩
  | a :: as, j, h => by
    obtain ⟨i1, i2⟩ := symI_phi hW (r := r) (c := c) (U := U) (Y := Y) (z := z) (S := S) as (j + 1)
      (fun i hi => by
        have := h (i + 1) (by simp; omega)
        rw [show j + 1 + i = j + (i + 1) by omega, this]; simp)
    have h0 : z j = exZ (zoneOf W r a) S := by simpa using h 0 (by simp)
    have hz : phi r c U Y z (200 + j, true) = exZ (zoneOf W r a) S := by rw [phi_z, h0]
    have hp := phi_nm (r := r) (c := c) (U := U) (Y := Y) (z := z) (getD_lt hW a.1 a.2.1)
    constructor
    · rw [symI, List.flatMap_append, i1, List.map_cons, ex, ex, List.flatMap_cons, exZ_cons]
      congr 1
      by_cases hd : a.2.2 = true
      · have hd' : (zoneOf W r a).2 = true := hd
        rw [ite_eq_left hd, ite_eq_left hd', List.flatMap_append, hp]; simp [hz, zoneOf]
      · have hd' : ¬ (zoneOf W r a).2 = true := hd
        rw [ite_eq_right hd, ite_eq_right hd', List.flatMap_cons, hp, hz]; rfl
    · rw [symR, List.flatMap_cons, i2, hz]; rfl

theorem out_phi (φ : Cut κ → List (Cut ι)) (hφ : ∀ x : Cut κ, φ (x.1, !x.2) = rv (φ x)) (o : Out)
    (U Z : List (Cut κ)) : (out o U Z).flatMap φ = out o (U.flatMap φ) (Z.flatMap φ) := by
  unfold out
  split_ifs <;> simp only [List.flatMap_append, flatMap_sgn φ hφ, flatMap_rv φ hφ]

/-- the visits of a row with `k` cuts, in copy `c` -/
def vis (r k c : ℕ) : List Name := (List.range k).map fun i => (r, i, c)

theorem step {W : List (List (Cut ℕ))} {k : ℕ} (hk : k ≤ 3) (hW : ∀ p ∈ W, ∀ x ∈ p, x.1 < 100)
    {b a : List Arr} {s : Bool} {y o : Out} (h : chk W k (b, s, a, y, o) = true)
    {vY : ℕ → List Name} {Ys : List Zone} (hY : Has vY Ys y) (r : ℕ) :
    Has (fun c => vis r k c ++ vY c)
      (b.map (zoneOf W r) ++ ((if s then Ys else neg Ys) ++ a.map (zoneOf W r))) o := by
  intro c S U
  unfold chk at h
  cases e1 : exec (List.range k)
      ((100, true) :: (symI W 0 b ++ (101, s) :: symI W b.length a)) with
  | none => simp only [e1] at h; exact absurd h (by decide)
  | some st =>
  simp only [e1] at h
  cases e2 : cutAt 101 st with
  | none => simp only [e2] at h; exact absurd h (by decide)
  | some PR =>
  obtain ⟨P, R⟩ := PR
  simp only [e2, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, _⟩ := h
  have h1 : ∀ x ∈ P ++ R, x.1 ≠ 101 := fun x hx => by simpa using h1 x hx
  let z : ℕ → List (Cut Name) := fun j => ((b ++ a).map fun a => exZ (zoneOf W r a) S).getD j []
  have hzb : ∀ i, i < b.length → z (0 + i) = ((b.map fun a => exZ (zoneOf W r a) S).getD i []) := by
    intro i hi
    simp only [z, zero_add, List.map_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using hi)]
  have hza : ∀ i, i < a.length →
      z (b.length + i) = ((a.map fun a => exZ (zoneOf W r a) S).getD i []) := by
    intro i _
    simp only [z, List.map_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]; simp
  have hYs : ∀ (T : List ℕ) (z' : ℕ → List (Cut Name)), phi r c U (ex Ys T) z' (101, s) =
      ex (if s then Ys else neg Ys) T := by
    intro T z'
    cases s
    · simp [phi, sgn, ex_neg]
    · simp [phi, sgn]
  have hU : ∀ Y z', phi r c U Y z' (100, true) = U := by intro Y z'; simp [phi, sgn]
  have s1 := (exec_steps e1).map (fun i => (r, i, c)) (phi r c U (ex Ys (c :: S)) z)
    (phi_rv _ _ _ _ _) (fun t ht => by
      rw [List.mem_range] at ht; unfold phi; rw [ite_eq_left (by simp; omega)])
  rw [cutAt_eq e2, List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_append,
    List.flatMap_cons, hU, (symI_phi hW b 0 hzb).1, (symI_phi hW a b.length hza).1, hYs] at s1
  have hY1 : phi r c U (ex Ys (c :: S)) z (101, true) = ex Ys (c :: S) := by simp [phi, sgn]
  rw [hY1] at s1
  have s2 := (hY c S (P.flatMap (phi r c U (ex Ys (c :: S)) z))).right
    (R.flatMap (phi r c U (ex Ys (c :: S)) z))
  rw [List.append_assoc] at s2
  have s3 := s1.trans s2
  -- outside symbol `101` nothing has changed
  have hsame : ∀ Q : List (Cut ℕ), (∀ x ∈ Q, x.1 ≠ 101) →
      Q.flatMap (phi r c U (ex Ys (c :: S)) z) = Q.flatMap (phi r c U (ex Ys S) z) := by
    intro Q hQ
    apply List.flatMap_congr
    intro x hx
    unfold phi; simp only [ite_eq_right (hQ x hx)]
  rw [hsame P fun x hx => h1 x (by simp [hx]), hsame R fun x hx => h1 x (by simp [hx])] at s3
  have e := congrArg (List.flatMap (phi r c U (ex Ys S) z)) h2
  rw [out_phi _ (phi_rv _ _ _ _ _), List.flatMap_append, List.flatMap_cons (x := (101, s)),
    (symI_phi hW b 0 hzb).2, (symI_phi hW a b.length hza).2, hYs] at e
  have hU' : ([(100, true)] : List (Cut ℕ)).flatMap (phi r c U (ex Ys S) z) = U := by simp [hU]
  have hY2 : phi r c U (ex Ys S) z (101, true) = ex Ys S := by simp [phi, sgn]
  have hY3 : phi r c U (ex Ys S) z (101, false) = rv (ex Ys S) := by simp [phi, sgn]
  rw [hU'] at e
  rw [ex_append, ex_append, ex_append, ex_append, ← e]
  have e' : List.flatMap (phi r c U (ex Ys S) z) (if y.1 = true then sgn y.2 P ++ (101, true) :: R
      else (101, false) :: sgn y.2 P ++ R) =
      out y (P.flatMap (phi r c U (ex Ys S) z)) (ex Ys S) ++ R.flatMap (phi r c U (ex Ys S) z) := by
    unfold out
    split_ifs
    · rw [List.flatMap_append, List.flatMap_cons, hY2, flatMap_sgn _ (phi_rv _ _ _ _ _)]; simp
    · rw [List.flatMap_append, List.flatMap_cons, hY3, flatMap_sgn _ (phi_rv _ _ _ _ _)]
  rw [e']
  simpa [vis] using s3

theorem placed_row {W : List (List (Cut ℕ))} {as : List Arr} (r : ℕ)
    (h : (as.map Prod.fst).Perm (List.range W.length)) :
    Placed (W.map fun p c => nm r c p) (as.map (zoneOf W r)) := by
  refine ⟨as.map fun a c => nm r c (W.getD a.1 []), ?_, ?_⟩
  · have e : W.map (fun p c => nm r c p) =
        (List.range W.length).map (fun i c => nm r c (W.getD i [])) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp at h1
      simp [h1]
    rw [e]
    have := h.map (fun i (c : ℕ) => nm r c (W.getD i []))
    simpa [Function.comp_def] using this
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun a _ => ?_
    cases h : a.2.1
    · right; funext c; simp only [zoneOf, h]; exact nm_rv _ _ _
    · left; funext c; simp only [zoneOf, h]; rfl

/-! ### every row with at most three cuts is in the table -/

theorem mem_allRuns {vs : List ℕ} {L : List (Cut ℕ)} (h : Run vs L) : L ∈ allRuns vs := by
  induction h with
  | nil => simp [allRuns]
  | @cons t vs A B _ ih =>
    rw [allRuns, List.mem_flatMap]
    refine ⟨_, ih, List.mem_map.2 ⟨A.length, ?_, ?_⟩⟩
    · simp [rv]
    · have e : (rv A).length = A.length := by simp [rv]
      rw [← e, List.take_left, List.drop_left, rv_rv]

theorem mem_comps {β : Type*} : ∀ (W : List (List β)), [] ∉ W → W ∈ comps W.flatten
  | [], _ => by simp [comps]
  | [] :: W, h => by simp at h
  | [x] :: W, h => by
    have hW : [] ∉ W := fun g => h (List.mem_cons_of_mem _ g)
    have ih := mem_comps W hW
    cases W with
    | nil => simp [comps]
    | cons p W =>
      cases p with
      | nil => simp at hW
      | cons y p =>
        simp only [List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
        rw [comps, List.mem_flatMap]
        exact ⟨_, ih, by simp⟩
  | (x :: y :: p) :: W, h => by
    have ih := mem_comps ((y :: p) :: W) (by simp at h ⊢; exact h)
    simp only [List.flatten_cons, List.cons_append] at ih ⊢
    rw [comps, List.mem_flatMap]
    exact ⟨_, ih, by simp⟩

theorem table_covers : ∀ k ∈ List.range 4, ∀ L ∈ allRuns (List.range k), ∀ W ∈ comps L,
    ∃ f ∈ table, okFacts k W f = true := by decide +kernel

/-! ### the lemma -/

/-- a row: number of cuts, and its pieces with the cuts of each from top to bottom. Cut `i` is the
`i`-th to be visited. -/
abbrev Row := ℕ × List (List (Cut ℕ))

/-- at most three cuts, no empty piece, and the row runs when its pieces lie as listed -/
def GoodRow (w : Row) : Prop := w.1 ≤ 3 ∧ [] ∉ w.2 ∧ Run (List.range w.1) w.2.flatten

/-- all visits of copy `c` of a sequence of rows, numbered from `r` -/
def visits : ℕ → List Row → ℕ → List Name
  | _, [], _ => []
  | r, w :: ws, c => vis r w.1 c ++ visits (r + 1) ws c
/-- all pieces of a sequence of rows -/
def pcs : ℕ → List Row → List (ℕ → List (Cut Name))
  | _, [] => []
  | r, w :: ws => (w.2.map fun p c => nm r c p) ++ pcs (r + 1) ws

def Can (r : ℕ) (ws : List Row) (o : Out) : Prop :=
  ∃ Zs, Placed (pcs r ws) Zs ∧ Has (visits r ws) Zs o

theorem can_step {w : Row} {ws : List Row} {r : ℕ} (hk : w.1 ≤ 3)
    (hW : ∀ p ∈ w.2, ∀ x ∈ p, x.1 < 100) {d : Step} (h : chk w.2 w.1 d = true)
    (hY : Can (r + 1) ws d.2.2.2.1) : Can r (w :: ws) d.2.2.2.2 := by
  obtain ⟨b, s, a, y, o⟩ := d
  obtain ⟨Ys, h1, h2⟩ := hY
  have hp : ((b ++ a).map Prod.fst).Perm (List.range w.2.length) := by
    unfold chk at h
    split at h
    · exact absurd h (by decide)
    · split at h
      · exact absurd h (by decide)
      · rw [Bool.and_eq_true] at h; exact List.isPerm_iff.1 h.2
  refine ⟨_, ?_, step hk hW h h2 r⟩
  have g := placed_row r hp
  rw [List.map_append] at g
  refine Placed.insert ?_ g
  cases s
  · exact h1.neg
  · exact h1

theorem can (ws : List Row) (h : ∀ w ∈ ws, GoodRow w) : ∀ r, Can r ws (true, true) ∨
    (Can r ws (true, false) ∧ Can r ws (false, false)) := by
  induction ws with
  | nil =>
    intro r
    exact Or.inl ⟨[], ⟨[], List.Perm.refl _, List.Forall₂.nil⟩, fun c S U => by
      simpa [visits, ex, out, sgn] using Steps.nil U⟩
  | cons w ws ih =>
    intro r
    obtain ⟨hk, h0, hrun⟩ := h w (by simp)
    obtain ⟨f, _, hf⟩ := table_covers w.1 (by rw [List.mem_range]; omega) _ (mem_allRuns hrun) _
      (mem_comps _ h0)
    simp only [okFacts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
      decide_eq_true_eq] at hf
    obtain ⟨⟨⟨⟨⟨_, hW⟩, f1⟩, f2⟩, g1⟩, g2⟩ := hf
    have fin : ∀ ds : List Step, goal (ds.map fun d => d.2.2.2.2) = true →
        (∀ d ∈ ds, Can r (w :: ws) d.2.2.2.2) → Can r (w :: ws) (true, true) ∨
          (Can r (w :: ws) (true, false) ∧ Can r (w :: ws) (false, false)) := by
      intro ds hg hd
      have get : ∀ o, o ∈ ds.map (fun d => d.2.2.2.2) → Can r (w :: ws) o := by
        intro o ho
        obtain ⟨d, h1, rfl⟩ := List.mem_map.1 ho
        exact hd d h1
      simp only [goal, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hg
      rcases hg with hg | ⟨hg, hg'⟩
      · exact Or.inl (get _ hg)
      · exact Or.inr ⟨get _ hg, get _ hg'⟩
    rcases ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) (r + 1) with g | ⟨g, g'⟩
    · exact fin _ g2 fun d hd => can_step hk hW (f2 d hd).1 (by rw [(f2 d hd).2]; exact g)
    · refine fin _ g1 fun d hd => can_step hk hW (f1 d hd).1 ?_
      rcases (f1 d hd).2 with e | e
      · rw [e]; exact g
      · rw [e]; exact g'

/-- **Copies lemma.** The pieces of all copies can be placed, each in its own zone, so that the
copies in the list `S` run one after another. The placement of the zones does not depend on `S`. -/
theorem copies (ws : List Row) (h : ∀ w ∈ ws, GoodRow w) :
    ∃ Zs, Placed (pcs 0 ws) Zs ∧ ∀ S : List ℕ, Run (S.flatMap (visits 0 ws)) (ex Zs S) := by
  have key : ∀ v, Can 0 ws (true, v) →
      ∃ Zs, Placed (pcs 0 ws) Zs ∧ ∀ S : List ℕ, Run (S.flatMap (visits 0 ws)) (ex Zs S) := by
    rintro v ⟨Zs, h1, h2⟩
    refine ⟨Zs, h1, fun S => ?_⟩
    induction S with
    | nil =>
      have : ex Zs [] = [] := by simp [ex, exZ]
      rw [this]; exact Run.nil
    | cons c S ih =>
      have := h2 c S []
      have e : out (true, v) ([] : List (Cut Name)) (ex Zs S) = ex Zs S := by
        cases v <;> simp [out, sgn, rv]
      rw [e] at this
      exact this.run ih
  rcases can ws h 0 with g | ⟨g, _⟩
  · exact key _ g
  · exact key _ g

/-- **Copies lemma for real stacks.** Whenever the cuts of a stack lie as in that placement, at most one flip
per cut runs all copies and makes all contacts. Other pancakes may lie anywhere between the cuts. -/
theorem copies_real {α : Type*} (ws : List Row) (h : ∀ w ∈ ws, GoodRow w) :
    ∃ Zs, Placed (pcs 0 ws) Zs ∧ ∀ (S : List ℕ) (i o : Name → α) (T : List α)
      (D : List (Cut Name × List α)) (x : α), D.map Prod.fst = ex Zs S → Valid i o T D →
      T.head? = some x → ∃ s, Reach (S.flatMap (visits 0 ws)).length (whole T D) s ∧
        Contacts i o s x (S.flatMap (visits 0 ws)) ∧ ∀ y z, Inside T D y z → Touch s y z := by
  obtain ⟨Zs, h1, h2⟩ := copies ws h
  exact ⟨Zs, h1, fun S i o T D x hD hV hx => run_real i o (h2 S) T D x hD hV hx⟩

end Pancake.Rows
