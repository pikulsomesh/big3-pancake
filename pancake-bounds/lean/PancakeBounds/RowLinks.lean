import PancakeBounds.Rows

/-!
# Rows with several links

`Rows.lean` treats one link. Here: rows one after the other (`Run.append`), exactly when one link can be
respected in the given direction (`one_link_iff`), any number of links with disjoint spans
(`disjoint_links`), and any number of links in any position whose first cuts are not close to each other
(`links_work`).
-/

namespace Pancake.Rows
variable {ι : Type*}

theorem Run.append {vs ws : List ι} {L K : List (Cut ι)} (h : Run vs L) (h' : Run ws K) :
    Run (vs ++ ws) (L ++ K) := by
  induction h with
  | nil => exact h'
  | @cons t vs A B _ ih =>
    have : Run (vs ++ ws) (rv A ++ (B ++ K)) := by simpa using ih
    simpa using Run.cons (t := t) A (B ++ K) this

theorem Facing.left {L : List (Cut ι)} {s t : Slot ι} (h : Facing L s t) (K : List (Cut ι)) :
    Facing (L ++ K) s t := by
  obtain ⟨A, x, y, B, rfl, h⟩ := h
  exact ⟨A, x, y, B ++ K, by simp, h⟩
theorem Facing.right {L : List (Cut ι)} {s t : Slot ι} (h : Facing L s t) (K : List (Cut ι)) :
    Facing (K ++ L) s t := by
  obtain ⟨A, x, y, B, rfl, h⟩ := h
  exact ⟨K ++ A, x, y, B, by simp, h⟩
theorem Facing.turn {L : List (Cut ι)} {s t : Slot ι} (h : Facing L s t) : Facing (rv L) s t := by
  obtain ⟨A, x, y, B, rfl, h⟩ := h
  refine ⟨rv B, (y.1, !y.2), (x.1, !x.2), rv A, by simp [rv], ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by simpa [lower, upper] using h2, by simpa [lower, upper] using h1⟩
  · exact Or.inl ⟨by simpa [lower, upper] using h2, by simpa [lower, upper] using h1⟩

/-- a facing pair of `X ++ Y` lies in `X`, in `Y`, or at the border -/
theorem Facing.split {X Y : List (Cut ι)} {s t : Slot ι} (h : Facing (X ++ Y) s t) :
    Facing X s t ∨ Facing Y s t ∨ ∃ X' x y Y', X = X' ++ [x] ∧ Y = y :: Y' ∧
      ((lower x = s ∧ upper y = t) ∨ (lower x = t ∧ upper y = s)) := by
  obtain ⟨A, x, y, B, h1, h⟩ := h
  rcases List.append_eq_append_iff.1 h1 with ⟨M, rfl, h2⟩ | ⟨M, rfl, h2⟩
  · exact Or.inr (Or.inl ⟨M, x, y, B, h2, h⟩)
  · match M, h2 with
    | [], h2 => exact Or.inr (Or.inl ⟨[], x, y, B, by simpa using h2.symm, h⟩)
    | [m], h2 =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      exact Or.inr (Or.inr ⟨A, x, y, B, rfl, h2.symm, h⟩)
    | m :: m' :: M, h2 =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact Or.inl ⟨A, x, y, M, rfl, h⟩

/-- inserting a visit keeps a facing pair, unless the pair is torn apart at the border -/
theorem Facing.insert {X Y : List (Cut ι)} {s t : Slot ι} (h : Facing (X ++ Y) s t) (c : Cut ι)
    (hb : (∀ X' x, X = X' ++ [x] → lower x ≠ s ∧ lower x ≠ t) ∨
      ∀ y Y', Y = y :: Y' → upper y ≠ s ∧ upper y ≠ t) : Facing (rv X ++ c :: Y) s t := by
  rcases h.split with h | h | ⟨X', x, y, Y', h1, h2, h⟩
  · exact h.turn.left _
  · have := h.right (rv X ++ [c]); simpa using this
  · rcases hb with hb | hb
    · have := hb _ _ h1; rcases h with h | h <;> exact absurd h.1 (by tauto)
    · have := hb _ _ h2; rcases h with h | h <;> exact absurd h.2 (by tauto)

/-- the cuts of a run are the visits -/
theorem Run.mem {vs : List ι} {L : List (Cut ι)} (h : Run vs L) (i : ι) :
    i ∈ L.map Prod.fst ↔ i ∈ vs := by
  induction h with
  | nil => simp
  | @cons t vs A B _ ih =>
    have e : i ∈ (rv A ++ B).map Prod.fst ↔ i ∈ A.map Prod.fst ∨ i ∈ B.map Prod.fst := by
      simp [rv]
    rw [e] at ih
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, ← ih]
    tauto

/-! ### One link: the exact condition, and disjoint links -/

/-- the slot `(a, sa)` can be linked to `(b, sb)` when the visits `M` lie between those of `a` and `b` -/
def Fits (M : List ι) (sa sb : Bool) : Prop :=
  (sa = false ∧ sb = true) ∨ (M ≠ [] ∧ sb = false) ∨ (M.length ≠ 1 ∧ sa = true ∧ sb = true)

theorem fits_block (M : List ι) (a b : ι) (sa sb : Bool) (h : Fits M sa sb) :
    ∃ L, Run (a :: (M ++ [b])) L ∧ Facing L (a, sa) (b, sb) := by
  by_cases hf : (sa = false ∧ sb = true) ∨ (M ≠ [] ∧ sb = false) ∨ (M = [] ∧ sa = true ∧ sb = true)
  · simpa using forward [] M [] a b sa sb hf
  · match M, h, hf with
    | [], h, hf => simp [Fits] at h hf; grind
    | [m], h, hf => simp [Fits] at h hf; grind
    | m :: m' :: M, h, hf =>
      obtain ⟨rfl, rfl⟩ : sa = true ∧ sb = true := by simp [Fits] at h hf; grind
      have h0 : Run (M ++ [b]) ((ups M ++ [(b, true)]) ++ []) := by
        simpa [ups] using (run_ups [b]).push M
      have h1 := h0.insert m'
      rw [rv_append] at h1
      have h2 : Run (m' :: (M ++ [b])) ([(b, false)] ++ (rv (ups M) ++ [(m', true)])) := by
        simpa [rv] using h1
      have h3 := h2.insert m
      have h4 : Run (m :: m' :: (M ++ [b])) ([(b, true)] ++ ((m, true) :: (rv (ups M) ++ [(m', true)]))) := by
        simpa [rv] using h3
      exact ⟨_, h4.insert a, [], (b, false), (a, true), _, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- a row `vs` cut into quiet visits and stretches from the first to the second cut of a link -/
inductive Clear : List ι → List (Slot ι × Slot ι) → Prop
  | nil : Clear [] []
  | quiet (v : ι) {vs l} : Clear vs l → Clear (v :: vs) l
  | link (a : ι) (M : List ι) (b : ι) (sa sb : Bool) {vs l} : Fits M sa sb → Clear vs l →
      Clear (a :: (M ++ [b]) ++ vs) (((a, sa), (b, sb)) :: l)

/-- **Any number of links with disjoint spans** can be respected together if each one can alone. -/
theorem disjoint_links {vs : List ι} {l : List (Slot ι × Slot ι)} (h : Clear vs l) :
    ∃ L, Run vs L ∧ ∀ p ∈ l, Facing L p.1 p.2 := by
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | quiet v _ ih =>
    obtain ⟨L, h1, h2⟩ := ih
    exact ⟨_, h1.push [v], fun p hp => (h2 p hp).right [(v, true)]⟩
  | link a M b sa sb hf _ ih =>
    obtain ⟨L, h1, h2⟩ := ih
    obtain ⟨K, h3, h4⟩ := fits_block M a b sa sb hf
    refine ⟨K ++ L, h3.append h1, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h4.left L
    · exact (h2 p hp).right K

theorem Run.perm {vs : List ι} {L : List (Cut ι)} (h : Run vs L) : (L.map Prod.fst).Perm vs := by
  induction h with
  | nil => exact .refl _
  | @cons t vs A B _ ih =>
    rw [List.map_append, List.map_cons]
    refine List.perm_middle.trans (.cons t (.trans ?_ ih))
    rw [List.map_append]
    have e : (rv A).map Prod.fst = (A.map Prod.fst).reverse := by
      simp [rv, List.map_reverse, Function.comp_def]
    rw [e]
    exact (List.reverse_perm _).symm.append_right _

/-- a cut lies in one way only -/
theorem Run.one_way {vs : List ι} {L : List (Cut ι)} (h : Run vs L) (hn : vs.Nodup) (b : ι)
    (h1 : (b, true) ∈ L) (h2 : (b, false) ∈ L) : False := by
  have := List.inj_on_of_nodup_map (h.perm.nodup_iff.2 hn) h1 h2 rfl
  simp at this

/-- the next visit finds `out` above -/
theorem Run.head {b : ι} {vs : List ι} {L : List (Cut ι)} (h : Run (b :: vs) L) : (b, true) ∈ L := by
  cases h with | cons A B h => simp

/-- a visit keeps the links of the other cuts -/
theorem Run.keep {v : ι} {vs : List ι} {L : List (Cut ι)} {s t : Slot ι} (h : Run (v :: vs) L)
    (hf : Facing L s t) (hs : s.1 ≠ v) (ht : t.1 ≠ v) : ∃ K, Run vs K ∧ Facing K s t := by
  cases h with
  | cons A B h =>
    refine ⟨_, h, ?_⟩
    rcases hf.split with hf | hf | ⟨X', x, y, Y', -, h2, h3⟩
    · exact hf.turn.left _
    · rcases (show Facing ([(v, true)] ++ B) s t from hf).split with hf | hf | ⟨X', x, y, Y', h2, -, h3⟩
      · obtain ⟨A', x, y, B', h2, -⟩ := hf
        have := congrArg List.length h2
        simp at this; omega
      · exact hf.right _
      · obtain rfl : (v, true) = x := by
          simpa using (List.append_inj' (show [] ++ [(v, true)] = X' ++ [x] from h2) rfl).2
        rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩
        · exact absurd (by rw [← h3]; rfl) hs
        · exact absurd (by rw [← h3]; rfl) ht
    · simp only [List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rcases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact absurd (by rw [← h3]; rfl) ht
      · exact absurd (by rw [← h3]; rfl) hs

/-- after the first cut of a link, the second one shows the linked slot above; it is on top if the link
starts at `out` -/
theorem Run.first {a b : ι} {vs : List ι} {L : List (Cut ι)} {sa sb : Bool} (h : Run (a :: vs) L)
    (hn : (a :: vs).Nodup) (hab : a ≠ b) (hf : Facing L (a, sa) (b, sb)) :
    ∃ K, Run vs K ∧ (b, sb) ∈ K ∧ (sa = true → ∃ K', K = (b, sb) :: K') := by
  have hL := h.perm.nodup_iff.2 hn
  cases h with
  | cons A B h =>
    refine ⟨_, h, ?_⟩
    have hA : ∀ d, (a, d) ∉ A := fun d hd => by
      rw [List.map_append, List.nodup_append] at hL
      exact hL.2.2 a (List.mem_map.2 ⟨_, hd, rfl⟩) a (by simp) rfl
    have hB : ∀ d, (a, d) ∉ B := fun d hd => by
      rw [List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hL
      exact hL.2.1.1 (List.mem_map.2 ⟨_, hd, rfl⟩)
    have nof : ∀ C : List (Cut ι), (∀ d, (a, d) ∉ C) → ¬ Facing C (a, sa) (b, sb) := by
      rintro C hC ⟨P, x, y, Q, rfl, ⟨h1, -⟩ | ⟨-, h1⟩⟩
      · exact hC x.2 (by have : x.1 = a := congrArg Prod.fst h1; simp [← this])
      · exact hC y.2 (by have : y.1 = a := congrArg Prod.fst h1; simp [← this])
    rcases hf.split with hf | hf | ⟨X', x, y, Y', h1, h2, h3⟩
    · exact absurd hf (nof A hA)
    · rcases (show Facing ([(a, true)] ++ B) _ _ from hf).split with hf | hf | ⟨X', x, y, Y', h2, h4, h3⟩
      · obtain ⟨A', x, y, B', h2, -⟩ := hf
        have := congrArg List.length h2
        simp at this; omega
      · exact absurd hf (nof B hB)
      · obtain rfl : (a, true) = x := by
          simpa using (List.append_inj' (show [] ++ [(a, true)] = X' ++ [x] from h2) rfl).2
        rcases h3 with ⟨h3, h5⟩ | ⟨h3, -⟩
        · obtain rfl : y = (b, sb) := h5
          obtain rfl : false = sa := congrArg Prod.snd h3
          exact ⟨by simp [h4], by simp⟩
        · exact absurd (congrArg Prod.fst h3) hab
    · simp only [List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rcases h3 with ⟨-, h3⟩ | ⟨h3, h4⟩
      · exact absurd (congrArg Prod.fst h3) hab
      · obtain ⟨x1, x2⟩ := x
        obtain ⟨rfl, rfl⟩ : x1 = b ∧ (!x2) = sb := by simpa [lower] using h3
        subst h1
        exact ⟨by simp [rv], fun _ => ⟨rv X' ++ B, by simp [rv]⟩⟩

/-- **One link: the exact condition.** In a given direction a link between the slot `(a, sa)` of the earlier
cut and `(b, sb)` of the later one can be respected if and only if `Fits`. -/
theorem one_link_iff (V M W : List ι) (a b : ι) (sa sb : Bool) (hn : (V ++ a :: (M ++ b :: W)).Nodup) :
    (∃ L, Run (V ++ a :: (M ++ b :: W)) L ∧ Facing L (a, sa) (b, sb)) ↔ Fits M sa sb := by
  constructor
  · rintro ⟨L, h1, h2⟩
    induction V generalizing L with
    | cons v V ih =>
      rw [List.cons_append, List.nodup_cons] at hn
      obtain ⟨K, h3, h4⟩ := h1.keep h2 (fun h => hn.1 (by simp [← h])) (fun h => hn.1 (by simp [← h]))
      exact ih hn.2 K h3 h4
    | nil =>
      rw [List.nil_append] at hn h1
      have hab : a ≠ b := fun h => (List.nodup_cons.1 hn).1 (by simp [h])
      obtain ⟨K, h3, h4, h5⟩ := h1.first hn hab h2
      have hn' := (List.nodup_cons.1 hn).2
      match M, hn', h3 with
      | [], hn', h3 =>
        cases sb
        · exact (h3.one_way hn' b h3.head h4).elim
        · cases sa <;> simp [Fits]
      | [m], hn', h3 =>
        cases sa
        · cases sb <;> simp [Fits]
        · cases sb
          · simp [Fits]
          · exfalso
            obtain ⟨K', rfl⟩ := h5 rfl
            have hmb : m ≠ b := fun h => (List.nodup_cons.1 hn').1 (by simp [h])
            generalize hK : (b, true) :: K' = K at h3
            cases h3 with
            | cons A B h =>
              cases A with
              | nil => simp at hK; exact hmb hK.1.symm
              | cons x A =>
                simp only [List.cons_append, List.cons.injEq] at hK
                obtain ⟨rfl, -⟩ := hK
                exact h.one_way (List.nodup_cons.1 hn').2 b h.head (by simp [rv])
      | m :: m' :: M, _, _ => cases sa <;> cases sb <;> simp [Fits]
  · intro h
    obtain ⟨L, h1, h2⟩ := fits_block M a b sa sb h
    have h3 := (h1.append (run_ups W)).push V
    exact ⟨_, by simpa using h3, (h2.left _).right _⟩

/-! ### Links in any position -/

/-- **Links whose first cuts are not close to each other never block each other.** `f t = some (b, s)`: the
slot `(t, b)` is linked to the slot `s` of a cut visited later. Suppose the two visits right after such a `t`
have no link to a later cut, and a link of span one or two fits by itself (`Fits`; longer ones always do).
Then the row works, for any number of links in any position: beside, inside or across each other. -/
theorem links_work (f : ι → Option (Bool × Slot ι)) (inj : ∀ t t' b b' s, f t = some (b, s) →
      f t' = some (b', s) → t = t')
    (own : ∀ t b s b' s', f t = some (b, s) → f s.1 = some (b', s') → b' ≠ s.2)
    (vs : List ι) (hn : vs.Nodup)
    (far : ∀ V t W b s, vs = V ++ t :: W → f t = some (b, s) →
      (∃ u u' W', W = u :: u' :: W' ∧ f u = none ∧ f u' = none ∧ s.1 ∈ W') ∨
      (∃ W', W = s.1 :: W' ∧ f s.1 = none ∧ Fits ([] : List ι) b s.2) ∨
      ∃ u W', W = u :: s.1 :: W' ∧ f u = none ∧ f s.1 = none ∧ Fits [u] b s.2) :
    ∃ L, Run vs L ∧ ∀ t ∈ vs, ∀ b s, f t = some (b, s) → Facing L (t, b) s := by
  induction hk : vs.length using Nat.strong_induction_on generalizing vs with
  | _ k ih =>
  subst hk
  match vs with
  | [] => exact ⟨[], .nil, by simp⟩
  | t :: W =>
    have farW : ∀ V U, W = U ++ V → ∀ V' t W' b s, V = V' ++ t :: W' → f t = some (b, s) →
        (∃ u u' W'', W' = u :: u' :: W'' ∧ f u = none ∧ f u' = none ∧ s.1 ∈ W'') ∨
        (∃ W'', W' = s.1 :: W'' ∧ f s.1 = none ∧ Fits ([] : List ι) b s.2) ∨
        ∃ u W'', W' = u :: s.1 :: W'' ∧ f u = none ∧ f s.1 = none ∧ Fits [u] b s.2 := by
      rintro V U rfl V' t' W' b s rfl h
      exact far (t :: U ++ V') t' W' b s (by simp) h
    cases ht : f t with
    | none =>
      obtain ⟨L, h1, h2⟩ := ih W.length (by simp) W hn.of_cons (farW W [] rfl) rfl
      refine ⟨(t, true) :: L, h1.push [t], fun t' ht' b s h => ?_⟩
      rcases List.mem_cons.1 ht' with rfl | ht'
      · simp [ht] at h
      · exact (h2 t' ht' b s h).right [(t, true)]
    | some bs =>
      obtain ⟨b, j, e⟩ := bs
      -- a link of span one or two is made on top of the rest
      have near : ∀ (U W' : List ι) (K : List (Cut ι)), W = U ++ W' → W' ≠ W → (∀ u ∈ U, f u = none) →
          Run (t :: U) K → Facing K (t, b) (j, e) →
          ∃ L, Run (t :: W) L ∧ ∀ t' ∈ t :: W, ∀ b s, f t' = some (b, s) → Facing L (t', b) s := by
        rintro U W' K rfl hne hU hK hF
        have hl : W'.length < (t :: (U ++ W')).length := by simp
        have hnW : W'.Nodup := (List.nodup_append.1 hn.of_cons).2.1
        obtain ⟨L, h1, h2⟩ := ih W'.length hl W' hnW (farW W' U rfl) rfl
        refine ⟨K ++ L, by simpa using hK.append h1, fun t' ht' b' s' h => ?_⟩
        rcases List.mem_cons.1 ht' with rfl | ht'
        · rw [ht] at h; cases h; exact hF.left L
        · rcases List.mem_append.1 ht' with ht' | ht'
          · simp [hU _ ht'] at h
          · exact (h2 t' ht' b' s' h).right K
      rcases far [] t W b (j, e) rfl ht with ⟨u, u', W', rfl, hu, hu', hj⟩ | ⟨W', rfl, hj, hfit⟩ |
        ⟨u, W', rfl, hu, hj, hfit⟩
      rotate_left
      · obtain ⟨K, k1, k2⟩ := fits_block [] t j b e hfit
        exact near [j] W' K rfl (by simp) (by simpa using hj) k1 k2
      · obtain ⟨K, k1, k2⟩ := fits_block [u] t j b e hfit
        refine near [u, j] W' K rfl (fun h => ?_) (by simpa using ⟨hu, hj⟩) k1 k2
        have := congrArg List.length h; simp at this; omega
      simp only at hj
      obtain ⟨L, h1, h2⟩ := ih W'.length (by simp; omega) W' hn.of_cons.of_cons.of_cons
        (farW W' [u, u'] rfl) rfl
      have htW : t ∉ W' := fun h => (List.nodup_cons.1 hn).1 (by simp [h])
      -- the slot `(j, e)` is not used by the links inside `W'`
      have free : ∀ t' ∈ W', ∀ b' s', f t' = some (b', s') → (j, e) ≠ (t', b') ∧ (j, e) ≠ s' := by
        intro t' ht' b' s' h
        refine ⟨?_, ?_⟩
        · intro h3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
          exact own t b (j, e) e s' ht h rfl
        · rintro rfl
          exact htW (inj _ _ _ _ _ ht h ▸ ht')
      -- after two more visits `j` is on top, with `e` above
      obtain ⟨R, r1, r2⟩ : ∃ R, Run (u :: u' :: W') ((j, e) :: R) ∧
          ∀ t' ∈ W', ∀ b' s', f t' = some (b', s') → Facing ((j, e) :: R) (t', b') s' := by
        obtain ⟨⟨j', d⟩, hj1, hj2⟩ := List.mem_map.1 ((h1.mem j).2 hj)
        simp only at hj2; subst hj2
        obtain ⟨P, Q, rfl⟩ := List.append_of_mem hj1
        by_cases hd : d = e
        · subst hd
          have a1 : Run (u' :: W') (rv (P ++ (j', d) :: Q) ++ [(u', true)]) :=
            Run.insert (B := []) (by simpa using h1) u'
          have a2 : Run (u' :: W') ((rv Q ++ [(j', !d)]) ++ (rv P ++ [(u', true)])) := by
            simpa [rv] using a1
          have a3 := a2.insert u
          have e1 : rv (rv Q ++ [(j', !d)]) = (j', d) :: Q := by rw [rv_append, rv_rv]; simp [rv]
          rw [e1] at a3
          refine ⟨_, a3, fun t' ht' b' s' h => ?_⟩
          have g1 := (h2 t' ht' b' s' h).turn.left [(u', true)]
          have g2 : Facing ((rv Q ++ [(j', !d)]) ++ (rv P ++ [(u', true)])) (t', b') s' := by
            simpa [rv] using g1
          have g3 := g2.insert (u, true) (Or.inl fun X' x hx => by
            have : (j', !d) = x := by simpa using (List.append_inj' hx rfl).2
            subst this
            simpa [lower] using free t' ht' b' s' h)
          rw [e1] at g3; exact g3
        · obtain rfl : e = !d := (by decide : ∀ x y : Bool, x ≠ y → y = !x) d e hd
          have a2 : Run (u' :: W') (((u', true) :: P ++ [(j', d)]) ++ Q) := by
            simpa [ups] using h1.push [u']
          have a3 := a2.insert u
          have e1 : rv ((u', true) :: P ++ [(j', d)]) = (j', !d) :: rv ((u', true) :: P) := by
            rw [rv_append]; simp [rv]
          rw [e1] at a3
          refine ⟨_, a3, fun t' ht' b' s' h => ?_⟩
          have g2 : Facing (((u', true) :: P ++ [(j', d)]) ++ Q) (t', b') s' := by
            simpa using (h2 t' ht' b' s' h).right [(u', true)]
          have g3 := g2.insert (u, true) (Or.inl fun X' x hx => by
            have : (j', d) = x := by simpa using (List.append_inj' hx rfl).2
            subst this
            simpa [lower] using free t' ht' b' s' h)
          rw [e1] at g3; exact g3
      have old : ∀ L', Facing L' (t, b) (j, e) → (∀ x y, Facing ((j, e) :: R) x y → Facing L' x y) →
          ∀ t' ∈ t :: u :: u' :: W', ∀ b' s', f t' = some (b', s') → Facing L' (t', b') s' := by
        intro L' g1 g2 t' ht' b' s' h
        simp only [List.mem_cons] at ht'
        rcases ht' with rfl | rfl | rfl | ht'
        · rw [ht] at h; cases h; exact g1
        · simp [hu] at h
        · simp [hu'] at h
        · exact g2 _ _ (r2 t' ht' b' s' h)
      cases b
      · exact ⟨_, r1.push [t], old _ ⟨[], (t, true), (j, e), R, rfl, Or.inl ⟨rfl, rfl⟩⟩
          fun x y h => h.right [(t, true)]⟩
      · refine ⟨_, Run.insert (X := (j, e) :: R) (B := []) (by simpa using r1) t, old _ ?_
          fun x y h => h.turn.left _⟩
        exact ⟨rv R, (j, !e), (t, true), [], by simp [rv], Or.inr ⟨by simp [lower], rfl⟩⟩

/-- **Links far apart never block each other**: the case in which every link has span three or more. -/
theorem far_links (f : ι → Option (Bool × Slot ι)) (inj : ∀ t t' b b' s, f t = some (b, s) →
      f t' = some (b', s) → t = t')
    (own : ∀ t b s b' s', f t = some (b, s) → f s.1 = some (b', s') → b' ≠ s.2)
    (vs : List ι) (hn : vs.Nodup)
    (far : ∀ V t W b s, vs = V ++ t :: W → f t = some (b, s) →
      ∃ u u' W', W = u :: u' :: W' ∧ f u = none ∧ f u' = none ∧ s.1 ∈ W') :
    ∃ L, Run vs L ∧ ∀ t ∈ vs, ∀ b s, f t = some (b, s) → Facing L (t, b) s :=
  links_work f inj own vs hn fun V t W b s h h' => Or.inl (far V t W b s h h')

end Pancake.Rows
#print axioms Pancake.Rows.disjoint_links
#print axioms Pancake.Rows.one_link_iff
#print axioms Pancake.Rows.links_work
