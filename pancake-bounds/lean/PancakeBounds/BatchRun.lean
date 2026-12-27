import PancakeBounds.Pieces

/-!
# Running a batch of equal rows on a real stack

`batch_run`: `a` rows of one type have their pieces in separate columns of the stack, each column in the
order that Lemma 12 asks for. Then boundedly many flips, each just below a known piece with a known piece on
top, prepare the stack so that all `a` rows run one after another without another extra flip.
-/

namespace Pancake.FT
open Pancake.Rows Pancake.Batch

variable {α ι ι' π : Type}

theorem CL.map {vis : ι → Visit α} {vis' : ι' → Visit α} (g : ι → ι') (hg : ∀ i, vis' (g i) = vis i)
    {T : Stack α} {L : List (Cut ι)} (h : CL vis T L) : CL vis' T (L.map fun x => (g x.1, x.2)) := by
  induction h with
  | nil T => exact .nil T
  | cut c _ _ hc ih ih' =>
    rw [List.map_append, List.map_cons]
    exact .cut _ ih ih' (by simpa [Bd, hg] using hc)

theorem CL.sgn {vis : ι → Visit α} {T : Stack α} {L : List (Cut ι)} (h : CL vis T L) (b : Bool) :
    CL vis (Rows.sgn b T) (Rows.sgn b L) := by
  cases b
  · exact h.rv
  · exact h

theorem sgn_sgn {κ : Type} (b c : Bool) (L : List (Cut κ)) : sgn b (sgn c L) = sgn (b == c) L := by
  cases b <;> cases c <;> simp [sgn, rv_rv]

theorem rv_flatMap {κ : Type} (g : ι' → List (Cut κ)) : ∀ T : List ι',
    rv (T.flatMap g) = T.reverse.flatMap fun c => rv (g c)
  | [] => rfl
  | c :: T => by simp [rv_append, rv_flatMap g T]

theorem cop_sgn (b : Bool) (L : List (Cut ι)) (c : ℕ) : cop (sgn b L) c = sgn b (cop L c) := by
  cases b <;> simp [sgn, cop, rv, List.map_reverse]

/-- the cuts of a signed order of blocks, read off from the marked blocks -/
theorem CL.flat {vis : ι → Visit α} {B : π → Stack α} (K : π → Bool) (f : End π → List (Cut ι)) :
    ∀ W : Stack π, (∀ m ∈ marked K W, CL vis (Rows.sgn m.2 (B m.1)) (f m)) →
      CL vis (FT.flat B W) ((marked K W).flatMap f)
  | [], _ => .nil _
  | w :: W, h => by
    by_cases hw : K w.1 = true
    · have e : marked K (w :: W) = w :: marked K W := by simp [marked, hw]
      rw [e] at h ⊢
      exact (h w List.mem_cons_self).append (CL.flat K f W fun m hm => h m (List.mem_cons_of_mem _ hm))
    · have e : marked K (w :: W) = marked K W := by simp [marked, hw]
      rw [e] at h ⊢
      exact (CL.flat K f W h).over _

/-! ### The orders of the columns -/

section
variable {r t : ℕ} (β : Fin r → List (Cut (Fin t)))

abbrev Seg (r : ℕ) := Fin r × Bool × Bool × List ℕ

/-- the order in which the copies of piece `b` have to stand, if they all have the sign `s` -/
def ord (segs : List (Seg r)) (s : Bool) (b : Fin r) : List ℕ :=
  (segs.filter fun g => g.1 = b).flatMap fun g => if g.2.1 = s then g.2.2.2 else g.2.2.2.reverse

theorem count_seg (hβ : (((List.finRange r).flatMap β).map Prod.fst).Nodup) (b : Fin r) (v : Fin t)
    (hv : v ∈ (β b).map Prod.fst) (c : ℕ) (g : Seg r) :
    ((seg β g).map Prod.fst).count (v, c) = if g.1 = b then g.2.2.2.count c else 0 := by
  have h1 : (((seg β g).map Prod.fst)).Perm (g.2.2.2.flatMap fun c => (β g.1).map fun x => (x.1, c)) := by
    refine (sgn_fst _ _).trans ?_
    rw [List.map_flatMap]
    refine List.Perm.flatMap_left _ fun c _ => (sgn_fst _ _).trans ?_
    simp [cop, Function.comp_def]
  rw [h1.count_eq, List.count_flatMap]
  have h2 : ∀ c', ((β g.1).map fun x => (x.1, c')).count (v, c) = if g.1 = b ∧ c' = c then 1 else 0 := by
    intro c'
    rw [List.map_flatMap, List.nodup_flatMap] at hβ
    split_ifs with h
    · obtain ⟨h3, rfl⟩ := h
      have h4 := hβ.1 b (List.mem_finRange b)
      have h5 : ((β b).map fun x => (x.1, c')) = ((β b).map Prod.fst).map fun u => (u, c') := by simp
      rw [h3, h5]
      refine List.count_eq_one_of_mem (h4.map fun u u' h => by simpa using h) ?_
      exact List.mem_map.2 ⟨v, hv, rfl⟩
    · refine List.count_eq_zero_of_not_mem fun hm => h ?_
      obtain ⟨x, hx, h3⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at h3
      refine ⟨?_, h3.2⟩
      by_contra hne
      have h4 := List.pairwise_iff_getElem.1 hβ.2
      rcases lt_or_gt_of_ne hne with h5 | h5
      · have := h4 g.1 b (by simp) (by simp) h5
        simp only [List.getElem_finRange, Function.onFun] at this
        exact this (List.mem_map.2 ⟨x, by simpa using hx, h3.1⟩) (by simpa using hv)
      · have := h4 b g.1 (by simp) (by simp) h5
        simp only [List.getElem_finRange, Function.onFun] at this
        exact this (by simpa using hv) (List.mem_map.2 ⟨x, by simpa using hx, h3.1⟩)
  simp only [Function.comp_def, h2]
  by_cases h : g.1 = b
  · simp only [h, true_and, ite_true]
    generalize g.2.2.2 = T
    induction T with
    | nil => simp
    | cons d T ih => simp only [List.map_cons, List.sum_cons, ih, List.count_cons]; by_cases hd : d = c <;> simp [hd, add_comm]
  · simp [h]

theorem ord_perm {a : ℕ} {segs : List (Seg r)} (hβ : (((List.finRange r).flatMap β).map Prod.fst).Nodup)
    (hne : ∀ b, β b ≠ [])
    (h : Run ((List.range a).flatMap fun c => (List.finRange t).map fun v => (v, c)) (segs.flatMap (seg β)))
    (s : Bool) (b : Fin r) : (ord segs s b).Perm (List.range a) := by
  obtain ⟨x, V, hx⟩ := List.exists_cons_of_ne_nil (hne b)
  have hv : x.1 ∈ (β b).map Prod.fst := by simp [hx]
  rw [List.perm_iff_count]
  intro c
  have h1 := (run_perm h).count_eq (x.1, c)
  have h2 : ((segs.flatMap (seg β)).map Prod.fst).count (x.1, c) = (ord segs s b).count c := by
    rw [List.map_flatMap, List.count_flatMap, ord, List.count_flatMap]
    clear h h1
    induction segs with
    | nil => rfl
    | cons g segs ih =>
      rw [List.map_cons, List.sum_cons, ih, Function.comp_apply, count_seg β hβ b x.1 hv]
      by_cases hg : g.1 = b
      · rw [List.filter_cons_of_pos (by simpa using hg), List.map_cons, List.sum_cons, ite_eq_left hg]
        congr 1
        simp only [Function.comp_apply]
        split_ifs <;> simp
      · rw [List.filter_cons_of_neg (by simpa using hg), ite_eq_right hg, Nat.zero_add]
  have h3 : ((List.range a).flatMap fun c => (List.finRange t).map fun v => (v, c)).count (x.1, c) =
      (List.range a).count c := by
    rw [List.count_flatMap]
    generalize List.range a = S
    induction S with
    | nil => rfl
    | cons d S ih =>
      rw [List.map_cons, List.sum_cons, ih, List.count_cons, Function.comp_apply, add_comm]
      congr 1
      by_cases hd : d = c
      · subst hd
        simp only [beq_self_eq_true, ite_true]
        refine List.count_eq_one_of_mem ((List.nodup_finRange t).map fun u u' h => by simpa using h) ?_
        exact List.mem_map.2 ⟨x.1, List.mem_finRange _, rfl⟩
      · simp only [beq_iff_eq, hd, ite_false]
        refine List.count_eq_zero_of_not_mem fun hm => hd ?_
        obtain ⟨_, _, h⟩ := List.mem_map.1 hm
        exact congrArg Prod.snd h
  rw [← h2, ← h3]
  exact h1

end

/-! ### The batch -/

section
variable [DecidableEq π]

/-- the place of a block in a signed order -/
def place (W : Stack π) (p : π) : ℕ := (W.map Prod.fst).idxOf p

theorem place_pairwise {W : Stack π} (h : (W.map Prod.fst).Nodup) :
    W.Pairwise fun x y => place W x.1 < place W y.1 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have key : ∀ k (hk : k < W.length), place W W[k].1 = k := by
    intro k hk
    have := List.Nodup.idxOf_getElem h k (by simpa using hk)
    simpa [place] using this
  rw [key i hi, key j hj]; exact hij

/-- the cuts on the pieces `x` of a row are those of the pattern `β`, up to turning pieces over -/
def Fits {r t : ℕ} (B : π → Stack α) (β : Fin r → List (Cut (Fin t))) (vis : Fin t → Visit α) (x : Fin r → π)
    (ω : Fin r → Bool) : Prop := ∀ b, CL vis (Rows.sgn (ω b) (B (x b))) (β b)

/-- `a` rows whose pieces stand in separate columns of `W`, column `b` in the order `pos b` and with signs `s b` -/
structure Columns {r : ℕ} (a : ℕ) (W : Stack π) (z : π) (w : ℕ → Fin r → π) (ω : ℕ → Fin r → Bool)
    (s : Fin r → Bool) (pos : Fin r → List ℕ) (τ : Equiv.Perm (Fin r)) : Prop where
  inj : ∀ c < a, ∀ c' < a, ∀ b b', w c b = w c' b' → c = c' ∧ b = b'
  ne : ∀ c < a, ∀ b, w c b ≠ z
  sign : ∀ c < a, ∀ b, (w c b, s b == ω c b) ∈ W
  sep : ∀ i i', i < i' → ∀ c < a, ∀ c' < a, place W (w c (τ i)) < place W (w c' (τ i'))
  order : ∀ b, (pos b).Pairwise fun c c' => place W (w c b) < place W (w c' b)

theorem marked_columns {r a : ℕ} {W W1 : Stack π} {z : π} {w : ℕ → Fin r → π} {ω : ℕ → Fin r → Bool}
    {s : Fin r → Bool} {pos : Fin r → List ℕ} {τ : Equiv.Perm (Fin r)} (h : Columns a W z w ω s pos τ)
    (hW : Full W) (hz : W = (z, true) :: W1) (hp : ∀ b, (pos b).Perm (List.range a)) (K : π → Bool)
    (hK : ∀ p, K p = true ↔ p = z ∨ ∃ c < a, ∃ b, w c b = p) :
    marked K W = (z, true) :: (List.finRange r).flatMap fun i => (pos (τ i)).map fun c =>
      (w c (τ i), s (τ i) == ω c (τ i)) := by
  have hmem : ∀ b, ∀ c ∈ pos b, c < a := fun b c hc => List.mem_range.1 ((hp b).mem_iff.1 hc)
  have h1 : (marked K W).Pairwise fun x y => place W x.1 < place W y.1 :=
    (place_pairwise hW.1).filter _
  have h2 : ((z, true) :: (List.finRange r).flatMap fun i => (pos (τ i)).map fun c =>
      (w c (τ i), s (τ i) == ω c (τ i))).Pairwise fun x y => place W x.1 < place W y.1 := by
    rw [List.pairwise_cons]
    constructor
    · intro y hy
      simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨i, _, c, hc, rfl⟩ := hy
      have := h.ne c (hmem _ c hc) (τ i)
      rw [place, place, hz, List.map_cons, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm this)]
      exact Nat.succ_pos _
    · rw [List.flatMap, List.pairwise_flatten]
      constructor
      · intro L hL
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hL
        rw [List.pairwise_map]; exact h.order _
      · rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange r).imp fun {i i'} hi x hx y hy => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hy
        exact h.sep i i' hi c (hmem _ c hc) c' (hmem _ c' hc')
  have nd : ∀ {L : Stack π}, (L.Pairwise fun x y => place W x.1 < place W y.1) → L.Nodup := fun hL =>
    hL.imp fun {x y} hxy e => by rw [e] at hxy; exact lt_irrefl _ hxy
  refine List.Perm.eq_of_pairwise (le := fun x y => place W x.1 < place W y.1)
    (fun x y _ _ h3 h4 => absurd (h3.trans h4) (lt_irrefl _)) h1 h2 ?_
  rw [List.perm_ext_iff_of_nodup (nd h1) (nd h2)]
  have huniq : ∀ p b b', (p, b) ∈ W → (p, b') ∈ W → b = b' := by
    intro p b b' h3 h4
    obtain ⟨i, hi, h5⟩ := List.getElem_of_mem h3
    obtain ⟨j, hj, h6⟩ := List.getElem_of_mem h4
    have := (List.Nodup.getElem_inj_iff hW.1 (hi := by simpa using hi) (hj := by simpa using hj)).1
      (by simp [h5, h6])
    subst this
    rw [h5] at h6; exact congrArg Prod.snd h6
  intro x
  simp only [marked, List.mem_filter, hK, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨h3, h4 | ⟨c, hc, b, h4⟩⟩
    · left
      refine Prod.ext h4 (huniq z _ _ (by rw [← h4]; exact h3) (by rw [hz]; simp))
    · right
      refine ⟨τ.symm b, c, ?_, ?_⟩
      · rw [Equiv.apply_symm_apply]; exact (hp b).mem_iff.2 (List.mem_range.2 hc)
      · rw [Equiv.apply_symm_apply]
        exact Prod.ext h4 (huniq x.1 _ _ (by rw [← h4]; exact h.sign c hc b) h3)
  · rintro (rfl | ⟨i, c, hc, rfl⟩)
    · exact ⟨by rw [hz]; simp, Or.inl rfl⟩
    · exact ⟨h.sign c (hmem _ c hc) _, Or.inr ⟨c, hmem _ c hc, _, rfl⟩⟩

/-- **A batch.** The number of preparing flips does not depend on the number `a` of rows. -/
theorem batch_run {r t : ℕ} (β : Fin r → List (Cut (Fin t))) (hne : ∀ b, β b ≠ [])
    (hβ : Run (List.finRange t) ((List.finRange r).flatMap β)) : ∃ N, ∀ a : ℕ,
    ∃ pos : (Fin r → Bool) → Fin r → List ℕ, (∀ s b, (pos s b).Perm (List.range a)) ∧
      ∀ {α π : Type} [DecidableEq π] (B : π → Stack α) (W W1 : Stack π) (z : π) (w : ℕ → Fin r → π)
        (ω : ℕ → Fin r → Bool) (s : Fin r → Bool) (τ : Equiv.Perm (Fin r)) (vis : ℕ → Fin t → Visit α),
        Full W → W = (z, true) :: W1 → Columns a W z w ω s (pos s) τ →
        (∀ c < a, Fits B β (vis c) (w c) (ω c)) →
        ∃ (c : List π) (W0 : Stack π) (T' : Stack α), c.length ≤ N ∧
          KReach {p | p = z ∨ ∃ c < a, ∃ b, w c b = p} c W ((z, true) :: W0) ∧
          RunS ((List.range a).flatMap fun c => (List.finRange t).map (vis c)) (flat B ((z, true) :: W0)) T' := by
  obtain ⟨N, hN⟩ := Batch.batch β hβ
  refine ⟨3 * (N + 1), fun a => ?_⟩
  obtain ⟨segs, hs1, hs2, hs3⟩ := hN (List.range a)
  -- drop the empty segments
  obtain ⟨segs, hs1, hs2, hs3, hs4⟩ : ∃ segs : List (Seg r), segs.length ≤ N ∧
      (∀ g ∈ segs, g.2.2.2.Sublist (List.range a)) ∧
      Run ((List.range a).flatMap fun c => (List.finRange t).map fun v => (v, c)) (segs.flatMap (seg β)) ∧
      ∀ g ∈ segs, g.2.2.2 ≠ [] := by
    refine ⟨segs.filter fun g => g.2.2.2 ≠ [], (List.length_filter_le _ _).trans hs1,
      fun g hg => hs2 g (List.mem_of_mem_filter hg), ?_, fun g hg => by simpa using (List.mem_filter.1 hg).2⟩
    have : (segs.filter fun g => g.2.2.2 ≠ []).flatMap (seg β) = segs.flatMap (seg β) := by
      clear hs1 hs2 hs3
      induction segs with
      | nil => rfl
      | cons g segs ih =>
        by_cases hg : g.2.2.2 = []
        · rw [List.filter_cons_of_neg (by simpa using hg), ih, List.flatMap_cons]
          have : seg β g = [] := by simp [seg, hg, sgn, rv]
          rw [this]; rfl
        · rw [List.filter_cons_of_pos (by simpa using hg), List.flatMap_cons, ih, List.flatMap_cons]
    rw [this]; exact hs3
  have hnd : (((List.finRange r).flatMap β).map Prod.fst).Nodup :=
    (Batch.run_perm hβ).nodup_iff.2 (List.nodup_finRange t)
  refine ⟨fun s b => ord segs (s b) b, fun s b => ord_perm β hnd hne hs3 (s b) b, ?_⟩
  intro α π _ B W W1 z w ω s τ vis hW hz hC hfit
  classical
  let K : π → Bool := fun p => decide (p = z ∨ ∃ c < a, ∃ b, w c b = p)
  have hK : ∀ p, K p = true ↔ p = z ∨ ∃ c < a, ∃ b, w c b = p := fun p => by simp [K]
  have h1 := marked_columns hC hW hz (fun b => ord_perm β hnd hne hs3 (s b) b) K hK
  -- the segments, as lists of blocks
  let el : Fin r → Bool → ℕ → End π := fun b o c => (w c b, o == ω c b)
  let Y : Option (Fin segs.length) → Stack π := fun i => match i with
    | none => [(z, true)]
    | some i => segs[i].2.2.2.map (el segs[i].1 segs[i].2.1)
  have hY : ∀ i, Y i ≠ [] := by
    intro i
    cases i with
    | none => simp [Y]
    | some i => simpa [Y] using hs4 _ (List.getElem_mem i.2)
  let V : Stack (Option (Fin segs.length)) := (none, true) :: (List.finRange r).flatMap fun i =>
    ((List.finRange segs.length).filter fun j => segs[j].1 = τ i).map fun j => (some j, segs[j].2.1 == s (τ i))
  let V' : Stack (Option (Fin segs.length)) := (none, true) :: (List.finRange segs.length).map fun j =>
    (some j, segs[j].2.2.1)
  have hel : ∀ b o c, el b (!o) c = ((el b o c).1, !(el b o c).2) := by
    intro b o c; cases o <;> cases h : ω c b <;> simp [el, h]
  have rvmap : ∀ b o (T : List ℕ), rv (T.map (el b o)) = T.reverse.map (el b (!o)) := by
    intro b o T; simp only [rv, List.map_map, List.map_reverse]
    congr 1; exact List.map_congr_left fun c _ => (hel b o c).symm
  have h2 : marked K W = flat Y V := by
    rw [h1]
    change _ = sgn true (Y none) ++ flat Y _
    change _ = [(z, true)] ++ flat Y _
    rw [List.singleton_append]; congr 1
    rw [flat, List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.flatMap_map]
    have e1 : segs.filter (fun g => g.1 = τ i) =
        ((List.finRange segs.length).filter fun j => segs[j].1 = τ i).map fun j => segs[j] := by
      conv_lhs => rw [show segs = (List.finRange segs.length).map fun j => segs[j] from
        List.ext_getElem (by simp) (by simp)]
      rw [List.filter_map]; rfl
    have e2 : ord segs (s (τ i)) (τ i) = ((List.finRange segs.length).filter fun j => segs[j].1 = τ i).flatMap
        fun j => if segs[j].2.1 = s (τ i) then segs[j].2.2.2 else segs[j].2.2.2.reverse := by
      unfold ord; rw [e1, List.flatMap_map]
    beta_reduce
    rw [e2, List.map_flatMap]
    refine List.flatMap_congr fun j hj => ?_
    have hj : segs[j].1 = τ i := by simpa using (List.mem_filter.1 hj).2
    simp only [Y]
    rw [hj]
    cases ho : segs[j].2.1 <;> cases hs : s (τ i) <;>
      simp only [sgn, ite_true, ite_false, beq_self_eq_true, Bool.false_eq_true, reduceCtorEq,
        show (false == true) = false from rfl, show (true == false) = false from rfl, rvmap] <;> rfl
  have h3 : (V.map Prod.fst).Perm (V'.map Prod.fst) := by
    simp only [V, V', List.map_cons]
    refine List.Perm.cons _ ?_
    rw [List.map_flatMap, List.map_map]
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.map_map, List.mem_map, List.mem_filter,
        Function.comp_def, decide_eq_true_eq]
      constructor
      · rintro ⟨i, j, _, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨τ.symm segs[j].1, j, by simp, rfl⟩
    · rw [List.nodup_flatMap]
      constructor
      · intro i _
        rw [List.map_map]
        exact ((List.nodup_finRange _).filter _).map fun j j' h => by simpa using h
      · refine (List.pairwise_lt_finRange r).imp fun {i i'} hi x hx hx' => ?_
        simp only [List.map_map, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Function.comp_def,
          decide_eq_true_eq] at hx hx'
        obtain ⟨j, h4, rfl⟩ := hx
        obtain ⟨j', h5, h6⟩ := hx'
        obtain rfl : j' = j := by simpa using h6
        exact hi.ne (τ.injective (h4.symm.trans h5))
    · exact (List.nodup_finRange _).map fun j j' h => by simpa using h
  obtain ⟨c, W0, h4, h5, h6, h6'⟩ := sort K Y hY h3 h2 (by
    rw [hz]; intro x hx; simp at hx; rw [← hx, hK]; exact Or.inl rfl)
  -- the landmark is still on top
  obtain ⟨W0, rfl⟩ : ∃ W2, W0 = (z, true) :: W2 := by
    have h7 : marked K W0 = (z, true) :: flat Y ((List.finRange segs.length).map fun j => (some j, segs[j].2.2.1)) := h6
    cases W0 with
    | nil => simp [marked] at h7
    | cons x W2 =>
      have h8 : marked K (x :: W2) = x :: marked K W2 := by
        simp [marked, h6' x (by simp)]
      rw [h8, List.cons.injEq] at h7
      exact ⟨W2, by rw [h7.1]⟩
  -- read off the cuts of the new stack
  let vis' : Fin t × ℕ → Visit α := fun v => vis v.2 v.1
  let f : End π → List (Cut (Fin t × ℕ)) := fun x =>
    if h : ∃ q : ℕ × Fin r, q.1 < a ∧ w q.1 q.2 = x.1 then
      sgn (x.2 == ω h.choose.1 h.choose.2) (cop (β h.choose.2) h.choose.1) else []
  have hf : ∀ c < a, ∀ b e, f (w c b, e) = sgn (e == ω c b) (cop (β b) c) := by
    intro c hc b e
    have h : ∃ q : ℕ × Fin r, q.1 < a ∧ w q.1 q.2 = w c b := ⟨(c, b), hc, rfl⟩
    have h7 := hC.inj _ h.choose_spec.1 _ hc _ _ h.choose_spec.2
    simp only [f]
    rw [dite_eq_left h, h7.1, h7.2]
  have hf0 : ∀ e, f (z, e) = [] := by
    intro e
    simp only [f]
    rw [dite_eq_right]
    rintro ⟨q, hq, h⟩; exact hC.ne _ hq _ h
  have h7 : CL vis' (flat B ((z, true) :: W0)) ((marked K ((z, true) :: W0)).flatMap f) := by
    refine CL.flat K f _ fun m hm => ?_
    have hm := (hK _).1 (List.mem_filter.1 hm).2
    obtain ⟨p, e⟩ := m
    rcases hm with rfl | ⟨c, hc, b, rfl⟩
    · rw [hf0]; exact .nil _
    · rw [hf c hc]
      have := ((hfit c hc b).map (vis' := vis') (fun v => (v, c)) fun _ => rfl).sgn (e == ω c b)
      rw [sgn_sgn] at this
      have h8 : ((e == ω c b) == ω c b) = e := by cases e <;> cases ω c b <;> rfl
      rw [h8] at this
      exact this
  have h8 : (marked K ((z, true) :: W0)).flatMap f = segs.flatMap (seg β) := by
    rw [h6, flat, List.flatMap_assoc]
    simp only [V', List.flatMap_cons, List.flatMap_map]
    have e0 : (sgn true (Y none)).flatMap f = [] := by simp [sgn, Y, hf0]
    rw [e0, List.nil_append]
    conv_rhs => rw [show segs = (List.finRange segs.length).map fun j => segs[j] from
        List.ext_getElem (by simp) (by simp)]
    rw [List.flatMap_map]
    refine List.flatMap_congr fun j _ => ?_
    have hT : ∀ c ∈ segs[j].2.2.2, c < a := fun c hc =>
      List.mem_range.1 ((hs2 _ (List.getElem_mem j.2)).subset hc)
    have h9 : ∀ o (T : List ℕ), (∀ c ∈ T, c < a) → (T.map (el segs[j].1 o)).flatMap f =
        T.flatMap fun c => sgn o (cop (β segs[j].1) c) := by
      intro o T hT
      rw [List.flatMap_map]
      refine List.flatMap_congr fun c hc => ?_
      rw [hf c (hT c hc)]
      congr 1
      cases o <;> cases ω c segs[j].1 <;> rfl
    simp only [Y, seg]
    cases segs[j].2.2.1
    · simp only [sgn, Bool.false_eq_true, ite_false]
      rw [rvmap, h9 _ _ (fun c hc => hT c (List.mem_reverse.1 hc))]
      rw [rv_flatMap]
      refine List.flatMap_congr fun c _ => ?_
      cases segs[j].2.1 <;> simp [sgn, rv_rv]
    · simp only [sgn, ite_true]
      exact h9 _ _ hT
  rw [h8] at h7
  obtain ⟨T', h9⟩ := CL.run hs3 h7
  refine ⟨c, W0, T', ?_, h5.mono fun p hp => (hK p).1 hp, ?_⟩
  · refine h4.trans ?_
    simp only [V', List.length_cons, List.length_map, List.length_finRange]; omega
  · have : ((List.range a).flatMap fun c => (List.finRange t).map fun v => (v, c)).map vis' =
        (List.range a).flatMap fun c => (List.finRange t).map (vis c) := by
      rw [List.map_flatMap]; refine List.flatMap_congr fun c _ => ?_
      rw [List.map_map]; rfl
    rw [← this]; exact h9

end
end Pancake.FT
