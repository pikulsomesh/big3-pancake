import PancakeBounds.LayoutCount
import PancakeBounds.GameSigns

/-!
# The layout theorem, for a list of units

A *unit* is a block (a pair of neighbours in `Q`, or one idle pancake) with or without an arrow pancake `x` before it.
`units_bound`: the bound for two stacks when the pancakes of `Q` are divided into units. Dummies are put in, `kind_bound` is
applied, and the dummies are erased with `Burnt.reach_flat`.
-/

namespace Pancake.FT.Lay
open Pancake.Rows Pancake.FT.Game
variable {α : Type}

/-- a block: a pair, or one idle pancake that lies in `Q` as in `P` (`op`) or the other way round (`om`) -/
inductive Blk (α : Type) where
  | p (a b : α)
  | op (a : α)
  | om (a : α)

def Blk.list : Blk α → List α
  | .p a b => [a, b]
  | .op a => [a]
  | .om a => [a]
def Blk.isPair : Blk α → Bool
  | .p _ _ => true
  | _ => false

def Blk.isOp : Blk α → Bool
  | .op _ => true
  | _ => false
def Blk.isOm : Blk α → Bool
  | .om _ => true
  | _ => false

/-- a block, perhaps with an arrow pancake before it -/
abbrev Unt (α : Type) := Option α × Blk α
def Unt.list (u : Unt α) : List α := u.1.toList ++ u.2.list

/-- the same direction in both stacks -/
def Same (P Q : Stack α) (a : α) : Prop := ∃ s, (a, s) ∈ P ∧ (a, s) ∈ Q
def Opp (P Q : Stack α) (a : α) : Prop := ∃ s, (a, s) ∈ P ∧ (a, !s) ∈ Q

/-- the signs allow the unit -/
def UOk (S : Set α) (P Q : Stack α) (u : Unt α) : Prop :=
  (∀ x, u.1 = some x → x ∉ S) ∧ match u.2 with
    | .p a b => (a ∈ S → Same P Q a) ∧ (b ∈ S → Opp P Q b)
    | .op a => a ∈ S → Same P Q a
    | .om a => a ∈ S → Opp P Q a

/-- two units that lose a link -/
def UBad (S : Set α) (P : Stack α) (u v : Unt α) : Prop :=
  ∃ x a b y, u = (some x, .p a b) ∧ v.1 = some y ∧ (a ∈ S ∨ b ∈ S) ∧ Below P x b ∧ Below P y a

open Classical in
noncomputable def ubad (S : Set α) (P : Stack α) : List (Unt α) → ℕ
  | u :: v :: r => (if UBad S P u v then 1 else 0) + ubad S P (v :: r)
  | _ => 0

/-! ### Counting along a list -/

open Classical in
theorem ncard_get (us : List (Unt α)) (f : Unt α → Bool) : {i : Fin us.length | f (us.get i) = true}.ncard = us.countP f := by
  induction us with
  | nil => simp [Set.eq_empty_of_isEmpty]
  | cons u us ih =>
    have e : {i : Fin (u :: us).length | f ((u :: us).get i) = true} =
        (if f u = true then {0} else ∅) ∪ Fin.succ '' {i : Fin us.length | f (us.get i) = true} := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · by_cases h : f u = true <;> simp [h]
      · by_cases h : f u = true <;> simp [h, Fin.succ_ne_zero]
    rw [e, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ (Fin.succ_injective _), ih,
      List.countP_cons]
    · by_cases h : f u = true <;> simp [h, add_comm]
    · rw [Set.disjoint_left]
      rintro i h ⟨j, -, rfl⟩
      split_ifs at h <;> simp [Fin.succ_ne_zero] at h

theorem ncard_bad (S : Set α) (P : Stack α) : ∀ us : List (Unt α),
    {i : Fin us.length | ∃ j : Fin us.length, (j : ℕ) = i + 1 ∧ UBad S P (us.get i) (us.get j)}.ncard ≤ ubad S P us
  | [] => by simp [Set.eq_empty_of_isEmpty]
  | [u] => by
    refine (Set.ncard_le_ncard (t := ∅) ?_ (Set.toFinite _)).trans (by simp)
    rintro i ⟨j, h, -⟩
    have := i.2; have := j.2; simp only [List.length_cons, List.length_nil] at *; omega
  | u :: v :: r => by
    classical
    have ih := ncard_bad S P (v :: r)
    have e : {i : Fin (u :: v :: r).length | ∃ j : Fin (u :: v :: r).length, (j : ℕ) = i + 1 ∧
        UBad S P ((u :: v :: r).get i) ((u :: v :: r).get j)} ⊆ (if UBad S P u v then {0} else ∅) ∪
        Fin.succ '' {i : Fin (v :: r).length | ∃ j : Fin (v :: r).length, (j : ℕ) = i + 1 ∧
          UBad S P ((v :: r).get i) ((v :: r).get j)} := by
      rintro i ⟨j, hj, h⟩
      revert hj h
      refine Fin.cases ?_ (fun i => ?_) i
      · intro hj h
        obtain rfl : j = 1 := Fin.ext (by simpa using hj)
        exact .inl (by rw [ite_eq_left (show UBad S P u v from h)]; rfl)
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro hj; simp at hj
        · intro hj h
          exact .inr ⟨i, ⟨j, by simpa using hj, h⟩, rfl⟩
    refine (Set.ncard_le_ncard e (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_image_of_injective _ (Fin.succ_injective _), ubad]
    refine Nat.add_le_add ?_ ih
    split_ifs <;> simp

theorem perm_lift {β γ : Type} (f : β → γ) {L L' : List γ} (h : L.Perm L') : ∀ M : List β, M.map f = L →
    ∃ M' : List β, M'.Perm M ∧ M'.map f = L' := by
  induction h with
  | nil => intro M hM; exact ⟨M, .refl _, hM⟩
  | cons x _ ih =>
    intro M hM
    obtain ⟨m, M, rfl, h1, h2⟩ := List.map_eq_cons_iff.1 hM
    obtain ⟨M', h3, h4⟩ := ih M h2
    exact ⟨m :: M', h3.cons _, by simp [h1, h4]⟩
  | swap x y l =>
    intro M hM
    obtain ⟨m, M, rfl, h1, h2⟩ := List.map_eq_cons_iff.1 hM
    obtain ⟨m', M, rfl, h3, h4⟩ := List.map_eq_cons_iff.1 h2
    exact ⟨m' :: m :: M, .swap _ _ _, by simp [h1, h3, h4]⟩
  | trans _ _ ih ih' =>
    intro M hM
    obtain ⟨M', h1, h2⟩ := ih M hM
    obtain ⟨M'', h3, h4⟩ := ih' M' h2
    exact ⟨M'', h3.trans h1, h4⟩

/-! ### A place for everything on a list -/

theorem pos_of_list {β : Type} {n : ℕ} (L : List β) (h1 : L.Nodup) (h2 : ∀ b, b ∈ L) (hn : L.length = n) :
    ∃ pos : β ≃ Fin n, List.ofFn pos.symm = L ∧ (∀ A a B, L = A ++ a :: B → (pos a : ℕ) = A.length) ∧
      ∀ a b, (pos b : ℕ) = pos a + 1 → ∃ A B, L = A ++ a :: b :: B := by
  classical
  subst hn
  have key : ∀ A a B, L = A ++ a :: B → ((h1.getEquivOfForallMemList L h2).symm a : ℕ) = A.length := by
    intro A a B h
    have : (h1.getEquivOfForallMemList L h2) ⟨A.length, by rw [h]; simp⟩ = a := by
      simp only [List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem]
      simp [h]
    rw [← this, Equiv.symm_apply_apply]
  refine ⟨(h1.getEquivOfForallMemList L h2).symm, ?_, key, ?_⟩
  · rw [Equiv.symm_symm]
    exact List.ofFn_get L
  · intro a b h
    obtain ⟨A, R, e⟩ := List.append_of_mem (h2 a)
    obtain ⟨A', B', e'⟩ := List.append_of_mem (h2 b)
    rw [key _ _ _ e, key _ _ _ e'] at h
    have e2 : (A ++ [a]) ++ R = A' ++ b :: B' := by rw [← e', e]; simp
    obtain ⟨rfl, rfl⟩ := List.append_inj e2 (by simp [h])
    exact ⟨A, B', e⟩

/-! ### The dummies -/

/-- the real pancake at a place of the target -/
def ell (us : List (Unt α)) (q : Lt us.length) : Option α :=
  match q.2, us.get q.1 with
  | 0, u => u.1
  | 1, (_, .p a _) => some a
  | 1, (_, .op a) => some a
  | 1, (_, .om _) => none
  | 2, (_, .p _ b) => some b
  | 2, (_, .op _) => none
  | 2, (_, .om a) => some a

/-- the pancakes of a unit, each with the dummies glued to it in the order of the input -/
def part {ι : Type} (i : ι) : Unt α → List (α × List (ι × Fin 3))
  | (some x, .p a b) => [(x, [(i, 0)]), (a, [(i, 1)]), (b, [(i, 2)])]
  | (none, .p a b) => [(a, [(i, 0), (i, 1)]), (b, [(i, 2)])]
  | (some x, .op a) => [(x, [(i, 0)]), (a, [(i, 1), (i, 2)])]
  | (none, .op a) => [(a, [(i, 0), (i, 1), (i, 2)])]
  | (some x, .om a) => [(x, [(i, 0)]), (a, [(i, 2), (i, 1)])]
  | (none, .om a) => [(a, [(i, 2), (i, 1), (i, 0)])]

theorem part_fst {ι : Type} (i : ι) (u : Unt α) : (part i u).map Prod.fst = Unt.list u := by
  rcases u with ⟨_ | x, _ | _ | _⟩ <;> rfl

theorem part_perm {ι : Type} (i : ι) (u : Unt α) : ((part i u).flatMap Prod.snd).Perm [(i, 0), (i, 1), (i, 2)] := by
  rcases u with ⟨_ | x, _ | _ | _⟩ <;> simp only [part, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, List.Perm.refl]
  · exact (List.reverse_perm [(i, (0 : Fin 3)), (i, 1), (i, 2)])
  · exact (List.Perm.swap _ _ _).cons _

theorem part_ell {us : List (Unt α)} (i : Fin us.length) : ∀ c ∈ part i (us.get i), c.2.filterMap (ell us) = [c.1] := by
  intro c hc
  rcases hu : us.get i with ⟨_ | x, _ | _ | _⟩ <;> rw [hu] at hc <;> simp only [part, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    (try rcases hc with rfl | rfl | rfl) <;>
    simp [ell, List.filterMap_cons, List.get_eq_getElem] <;> simp only [List.get_eq_getElem] at hu <;> simp [hu]

theorem flatMap_get {β γ : Type} (us : List β) (f : β → List γ) :
    (List.finRange us.length).flatMap (fun i => f (us.get i)) = us.flatMap f := by
  conv_rhs => rw [← List.map_get_finRange us]
  rw [List.flatMap_map]

theorem turned_of {S : Set α} {Q : Stack α} (hQ : Full Q) {T : Stack α} (h1 : T.map Prod.fst = Q.map Prod.fst)
    (h2 : ∀ x ∈ T, x.1 ∈ S → x ∈ Q) : Turned S Q T := by
  unfold Turned
  have key : ∀ (L : Stack α) (T : Stack α), T.map Prod.fst = L.map Prod.fst → (∀ x ∈ T, x.1 ∈ S → x ∈ Q) → (∀ x ∈ L, x ∈ Q) →
      List.Forall₂ (fun x y : End α => x.1 = y.1 ∧ (x.1 ∈ S → x = y)) L T := by
    intro L
    induction L with
    | nil => intro T h _ _; rw [List.map_eq_nil_iff.1 h]; exact .nil
    | cons x L ih =>
      intro T h h3 h4
      obtain ⟨y, T, rfl, e1, e2⟩ := List.map_eq_cons_iff.1 h
      refine .cons ⟨e1.symm, fun hs => entry_unique hQ (h4 _ (by simp)) (h3 _ (by simp) (e1 ▸ hs)) e1.symm⟩
        (ih T e2 (fun z hz => h3 z (by simp [hz])) fun z hz => h4 z (by simp [hz]))
  exact key Q T h1 h2 fun x h => h

theorem eq_of_all {Q : Stack α} (hQ : Full Q) {T : Stack α} (h1 : T.map Prod.fst = Q.map Prod.fst)
    (h2 : ∀ x ∈ T, x ∈ Q) : T = Q := by
  have := turned_of (S := Set.univ) hQ h1 fun x hx _ => h2 x hx
  unfold Turned at this
  exact (List.forall₂_eq_eq_eq ▸ this.imp fun _ _ h => h.2 trivial : Q = T).symm

/-- the stack without the dummies; `s` are the signs of `P` -/
theorem flat_ell {β : Type} (f : β → Option α) (s : α → Bool) (W : Stack β) :
    flat (fun q => (f q).toList.map fun a => (a, !s a)) W = W.filterMap fun w => (f w.1).map fun a => (a, xor (s a) w.2) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [show flat (fun q => (f q).toList.map fun a => (a, !s a)) (w :: W) =
      sgn w.2 ((f w.1).toList.map fun a => (a, !s a)) ++ flat (fun q => (f q).toList.map fun a => (a, !s a)) W from rfl, ih]
    rcases w with ⟨w, _ | _⟩ <;> cases h : f w <;> simp [sgn, rv, h]

/-- the target, without the dummies -/
theorem goal_ell (us : List (Unt α)) : (List.ofFn (Pos.goal us.length).symm).filterMap (ell us) = us.flatMap Unt.list := by
  have h : List.ofFn (Pos.goal us.length).symm =
      (List.finRange us.length).flatMap fun i => [((i, 0) : Lt us.length), (i, 1), (i, 2)] := by
    rw [List.ofFn_mul, List.ofFn_eq_map, List.flatMap_def]
    congr 2; funext i
    have key : ∀ k : Fin 3, ∀ h, (Pos.goal us.length).symm ⟨i * 3 + k, h⟩ = (i, k) := fun k h => by
      rw [Equiv.symm_apply_eq]; ext; rw [Pos.goal_val]; simp; omega
    simp only [key, List.ofFn_succ, List.ofFn_zero]; rfl
  rw [h, List.filterMap_flatMap, ← flatMap_get us Unt.list]
  refine List.flatMap_congr fun i _ => ?_
  rcases hu : us.get i with ⟨_ | x, _ | _ | _⟩ <;> simp only [List.get_eq_getElem] at hu <;>
    simp [ell, hu, Unt.list, Blk.list]

/-- the block has a pancake with a sign -/
def Rig (S : Set α) : Blk α → Prop
  | .p a b => a ∈ S ∨ b ∈ S
  | .op a => a ∈ S
  | .om a => a ∈ S

theorem counts (us : List (Unt α)) : (us.flatMap Unt.list).length = us.length + us.countP (fun u => u.1.isSome) +
    us.countP (fun u => u.2.isPair) ∧ us.countP (fun u => u.1.isSome) + us.countP (fun u => u.1.isNone) = us.length ∧
    us.countP (fun u => u.2.isPair) + us.countP (fun u => u.2.isOp) +
      us.countP (fun u => u.2.isOm) = us.length := by
  induction us with
  | nil => simp
  | cons u us ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rcases u with ⟨_ | x, _ | _ | _⟩ <;> simp [Unt.list, Blk.list, Blk.isPair, Blk.isOp, Blk.isOm] at * <;> omega

/-- **The layout theorem for units.** -/
theorem units_bound (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α),
    Full P → Full Q → ∀ us : List (Unt α), us.flatMap Unt.list = Q.map Prod.fst → (∀ u ∈ us, UOk S P Q u) →
    ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
      (k : ℚ) ≤ 2 * Fintype.card α - us.countP (fun u => u.1.isSome) - us.countP (fun u => u.2.isPair) + ubad S P us
        + ε * Fintype.card α + C := by
  obtain ⟨C, hC, h⟩ := kind_bound ε hε
  refine ⟨C, hC, fun α _ _ S P Q hP hQ us hus hok => ?_⟩
  -- the input with the dummies
  let asg : List (α × List (Lt us.length)) := (List.finRange us.length).flatMap fun i => part i (us.get i)
  have a1 : asg.map Prod.fst = Q.map Prod.fst := by
    rw [← hus, ← flatMap_get, List.map_flatMap]
    simp only [part_fst]
  obtain ⟨asg', a2, a3⟩ := perm_lift Prod.fst ((List.perm_ext_iff_of_nodup hQ.1 hP.1).2 fun a =>
    ⟨fun _ => hP.2 a, fun _ => hQ.2 a⟩) asg a1
  let L := asg'.flatMap Prod.snd
  have a4 : L.Perm ((List.finRange us.length).flatMap fun i => [(i, 0), (i, 1), (i, 2)]) := by
    refine (a2.flatMap_right _).trans ?_
    rw [List.flatMap_assoc]
    exact List.Perm.flatMap_left _ fun i _ => part_perm i _
  have a5 : ((List.finRange us.length).flatMap fun i => [((i, 0) : Lt us.length), (i, 1), (i, 2)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp, (List.nodup_finRange _).imp fun {i j} hij => ?_⟩
    simp only [Function.onFun, List.disjoint_left]
    intro q h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    exact hij ((show q.1 = i by rcases h1 with rfl | rfl | rfl <;> rfl).symm.trans
      (by rcases h2 with rfl | rfl | rfl <;> rfl))
  have a6 : ∀ q, q ∈ L := fun ⟨i, k⟩ => a4.mem_iff.2 (List.mem_flatMap.2 ⟨i, List.mem_finRange _, by
    fin_cases k <;> simp⟩)
  obtain ⟨pos, b1, b2, b3⟩ := pos_of_list (n := 3 * us.length) L (a4.nodup_iff.2 a5) a6 (by
    rw [a4.length_eq]; simp [mul_comm])
  have adj : ∀ i, ∀ c ∈ part i (us.get i), ∀ A a b B, c.2 = A ++ a :: b :: B → (pos b : ℕ) = pos a + 1 := by
    intro i c hc A a b B e
    have hc : c ∈ asg' := a2.mem_iff.2 (List.mem_flatMap.2 ⟨i, List.mem_finRange _, hc⟩)
    obtain ⟨X, Y, e'⟩ := List.append_of_mem hc
    have e2 : L = (X.flatMap Prod.snd ++ A) ++ a :: b :: (B ++ Y.flatMap Prod.snd) := by
      simp [L, e', e, List.flatMap_append, List.flatMap_cons]
    have e3 : L = (X.flatMap Prod.snd ++ A ++ [a]) ++ b :: (B ++ Y.flatMap Prod.snd) := by rw [e2]; simp
    rw [b2 _ _ _ e2, b2 _ _ _ e3]; simp; omega
  have b4 : L.filterMap (ell us) = P.map Prod.fst := by
    rw [← a3, List.filterMap_flatMap]
    have : ∀ c ∈ asg', c.2.filterMap (ell us) = [c.1] := by
      intro c hc
      obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 (a2.mem_iff.1 hc)
      exact part_ell i c hc
    rw [List.flatMap_congr this, ← List.map_eq_flatMap]
  have below : ∀ {q r : Lt us.length} {a b : α}, (pos r : ℕ) = pos q + 1 → ell us q = some a → ell us r = some b →
      Below P a b := by
    intro q r a b h1 h2 h3
    obtain ⟨A, B, e⟩ := b3 _ _ h1
    exact ⟨A.filterMap (ell us), B.filterMap (ell us), by rw [← b4, e]; simp [h2, h3]⟩
  let κ : Kind pos :=
    { dum := {i | (us.get i).1.isNone = true}
      idP := {i | (us.get i).2.isOp = true}
      idM := {i | (us.get i).2.isOm = true}
      rig := {i | Rig S (us.get i).2}
      apart := fun i h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        cases h : (us.get i).2 <;> rw [h] at h1 h2 <;> simp [Blk.isOp, Blk.isOm] at h1 h2
      posP := fun i h1 => by
        have := adj i
        simp only [Set.mem_ofPred_eq] at h1
        rcases h : us.get i with ⟨_ | x, _ | _ | _⟩ <;> rw [h] at h1 this <;> simp [Blk.isOp] at h1
        · exact this _ (List.mem_singleton_self _) [(i, 0)] _ _ [] rfl
        · exact this _ (by simp only [part]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) [] _ _ [] rfl
      posM := fun i h1 => by
        have := adj i
        simp only [Set.mem_ofPred_eq] at h1
        rcases h : us.get i with ⟨_ | x, _ | _ | _⟩ <;> rw [h] at h1 this <;> simp [Blk.isOm] at h1
        · exact this _ (List.mem_singleton_self _) [] _ _ [(i, 0)] rfl
        · exact this _ (by simp only [part]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)) [] _ _ [] rfl
      posD := fun i h1 h2 => by
        have := adj i
        simp only [Set.mem_ofPred_eq] at h1 h2
        rcases h : us.get i with ⟨_ | x, _ | _ | _⟩ <;> rw [h] at h1 h2 this <;> simp [Blk.isOm] at h1 h2
        · exact this _ (by simp only [part]; exact List.mem_cons_self) [] _ _ [] rfl
        · exact this _ (List.mem_singleton_self _) [] _ _ [(i, 2)] rfl
      posDM := fun i h1 h2 => by
        have := adj i
        simp only [Set.mem_ofPred_eq] at h1 h2
        rcases h : us.get i with ⟨_ | x, _ | _ | _⟩ <;> rw [h] at h1 h2 this <;> simp [Blk.isOm] at h1 h2
        exact this _ (List.mem_singleton_self _) [(i, 2)] _ _ [] rfl }
  obtain ⟨σ, m, h1, h2, h3⟩ := h us.length pos κ
  -- the signs of `P`
  have hs : ∀ a, ∃ s, (a, s) ∈ P := fun a => by
    obtain ⟨x, hx, rfl⟩ := exists_entry hP a; exact ⟨x.2, hx⟩
  choose s hs using hs
  have su : ∀ {a s'}, (a, s') ∈ P → s' = s a := fun h => congrArg Prod.snd (entry_unique hP h (hs _) rfl)
  have h4 := Burnt.reach_flat (fun q => (ell us q).toList.map fun a => (a, !s a)) h1
  rw [flat_ell, flat_ell] at h4
  have mf : ∀ W : Stack (Lt us.length), (W.filterMap fun w => (ell us w.1).map fun a => (a, xor (s a) w.2)).map Prod.fst =
      (W.map Prod.fst).filterMap (ell us) := by
    intro W
    rw [List.map_filterMap, List.filterMap_map]
    congr 1; funext w; simp [Function.comp_def]
  rw [show ((lineStack pos fun _ => false).filterMap fun w => (ell us w.1).map fun a => (a, xor (s a) w.2)) = P from
    eq_of_all hP (by rw [mf, map_fst_lineStack, b1, b4]) (by
      intro x hx
      obtain ⟨w, hw, hx⟩ := List.mem_filterMap.1 hx
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hw
      simpa using hs a)] at h4
  refine ⟨m, _, turned_of hQ (by rw [mf, map_fst_lineStack, goal_ell, hus]) ?_, h4, ?_⟩
  · -- the signs
    intro x hx hxS
    obtain ⟨w, hw, hx⟩ := List.mem_filterMap.1 hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    simp only at ha hxS ⊢
    generalize (Pos.goal us.length).symm k = q at ha
    obtain ⟨i, c⟩ := q
    have ho := hok _ (List.get_mem us i)
    have h2 := h2 i
    simp only [κ, Set.mem_ofPred_eq] at h2
    have same : ∀ {b}, Same P Q b → (b, s b) ∈ Q := fun ⟨s', g1, g2⟩ => su g1 ▸ g2
    have opp : ∀ {b}, Opp P Q b → (b, !s b) ∈ Q := fun ⟨s', g1, g2⟩ => su g1 ▸ g2
    rcases hu : us.get i with ⟨x, u⟩
    rw [hu] at ho h2
    simp only [ell, hu] at ha
    fin_cases c <;> cases u <;> simp only [Option.some.injEq, reduceCtorEq] at ha
    all_goals first
      | exact absurd hxS (ho.1 _ ha)
      | subst ha
    all_goals simp only [Fin.mk_one, Fin.reduceFinMk]
    · rw [(h2 (.inl hxS)).1 (by simp [Blk.isOm]), Bool.xor_false]; exact same (ho.2.1 hxS)
    · rw [(h2 hxS).1 (by simp [Blk.isOm]), Bool.xor_false]; exact same (ho.2 hxS)
    · rw [(h2 (.inr hxS)).2 (by simp [Blk.isOp]), Bool.xor_true]; exact opp (ho.2.2 hxS)
    · rw [(h2 hxS).2 (by simp [Blk.isOp]), Bool.xor_true]; exact opp (ho.2 hxS)
  · -- the count
    have c1 := ncard_get us (fun u => u.1.isNone)
    have c2 := ncard_get us (fun u => u.2.isOp)
    have c3 := ncard_get us (fun u => u.2.isOm)
    obtain ⟨c4, c5, c6⟩ := counts us
    have c7 : (Q.map Prod.fst).length = Fintype.card α := by
      rw [← List.toFinset_card_of_nodup hQ.1, ← Finset.card_univ]
      congr 1; ext a; simpa using hQ.2 a
    rw [hus, c7] at c4
    have c8 : (Kind.Bad κ).ncard ≤ ubad S P us := by
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (ncard_bad S P us)
      rintro i ⟨d1, d2, d3, j, d4, d5, d6⟩
      refine ⟨j, d4, ?_⟩
      have ne : ∀ {a b : Lt us.length}, (pos a : ℕ) = pos b → a = b := fun h => pos.injective (Fin.ext h)
      have n1 : i ∉ κ.idP := fun h => by
        have := κ.posP i h
        have := ne (show (pos (i, 1) : ℕ) = pos (i, 0) by omega)
        simp at this
      have n2 : i ∉ κ.idM := fun h => by
        have := κ.posM i h
        have := ne (show (pos (i, 2) : ℕ) = pos (j, 0) by omega)
        simp at this
      simp only [κ, Set.mem_ofPred_eq] at d1 d2 d5 n1 n2
      rcases hu : us.get i with ⟨_ | x, a | a | a⟩ <;> rw [hu] at d1 d2 n1 n2 <;> simp [Blk.isOp, Blk.isOm] at d1 d2 n1 n2
      rename_i b
      rcases hv : us.get j with ⟨_ | y, v⟩ <;> rw [hv] at d5 <;> simp at d5
      exact ⟨x, a, b, y, rfl, rfl, d1, below d3 (by simp only [ell, hu]) (by simp only [ell, hu]),
        below d6 (by simp only [ell, hv]) (by simp only [ell, hu])⟩
    have e1 : κ.dum.ncard = _ := c1
    have e2 : κ.idP.ncard = _ := c2
    have e3 : κ.idM.ncard = _ := c3
    rw [e1, e2, e3] at h3
    have c8 : ((Kind.Bad κ).ncard : ℚ) ≤ ubad S P us := by exact_mod_cast c8
    have c4 := congrArg (Nat.cast (R := ℚ)) c4
    have c5 := congrArg (Nat.cast (R := ℚ)) c5
    have c6 := congrArg (Nat.cast (R := ℚ)) c6
    push_cast at c4 c5 c6
    have : ε * us.length ≤ ε * Fintype.card α := mul_le_mul_of_nonneg_left (by rw [c4]; linarith [
      (Nat.cast_nonneg (us.countP fun u => u.1.isSome) : (0 : ℚ) ≤ _),
      (Nat.cast_nonneg (us.countP fun u => u.2.isPair) : (0 : ℚ) ≤ _)]) hε.le
    linarith

end Pancake.FT.Lay
