import BurntStack.LowerBound

/-!
# The insertion step: from `n` to `n + 4` with 6 more flips

Every pancake of the old stack is replaced by a short pile of pancakes (`sub`); turning a top part
of the old stack is the same as turning its image. Pancakes `v` and `v + 1` get the four new ones.
Three times during the run the four new pancakes are moved from one place to another,
each time with two extra flips.
-/

namespace BurntStack

/-- the pancakes `a + 1, ..., a + k` in order -/
def seg (a : ℤ) (k : ℕ) : List ℤ := (List.range k).map fun i : ℕ => a + 1 + (i : ℤ)
/-- the sorted stack -/
def sorted (n : ℕ) : List ℤ := seg 0 n
/-- the all-burnt stack: sizes in order, every pancake upside down -/
def allBurnt (n : ℕ) : List ℤ := (sorted n).map (- ·)

theorem seg_add (a : ℤ) (j k : ℕ) : seg a (j + k) = seg a j ++ seg (a + j) k := by
  simp only [seg, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp; ring
theorem mem_seg {a x : ℤ} {k : ℕ} (h : x ∈ seg a k) : a < x ∧ x ≤ a + k := by
  simp only [seg, List.mem_map, List.mem_range] at h; omega
@[simp] theorem seg_length (a : ℤ) (k : ℕ) : (seg a k).length = k := by simp [seg]

theorem flip_len (A B : List ℤ) {k : ℕ} (h : k = A.length) : flip k (A ++ B) = rn A ++ B := by
  subst h; simp [flip]
@[simp] theorem flip_length (k : ℕ) (s : List ℤ) : (flip k s).length = s.length := by
  simp [flip, rn]; omega
theorem flips_append (u w : List ℕ) (s : List ℤ) : flips (u ++ w) s = flips w (flips u s) := by
  simp [flips]
theorem flips_cons (k : ℕ) (w : List ℕ) (s : List ℤ) : flips (k :: w) s = flips w (flip k s) := rfl
@[simp] theorem flips_length (w : List ℕ) (s : List ℤ) : (flips w s).length = s.length := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => rw [flips_cons, ih, flip_length]

/-- replace each pancake by a pile -/
def sub (f : ℤ → List ℤ) (s : List ℤ) : List ℤ := s.flatMap f

theorem sub_append (f : ℤ → List ℤ) (p q : List ℤ) : sub f (p ++ q) = sub f p ++ sub f q := by
  simp [sub]
theorem sub_cons (f : ℤ → List ℤ) (x : ℤ) (q : List ℤ) : sub f (x :: q) = f x ++ sub f q := by
  simp [sub]
theorem sub_rn {f : ℤ → List ℤ} (hf : ∀ x, f (-x) = rn (f x)) (p : List ℤ) :
    sub f (rn p) = rn (sub f p) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [rn_cons, sub_append, ih, sub_cons, sub_cons f a, rn_append, hf]; simp [sub]

theorem sub_flips {f : ℤ → List ℤ} (hf : ∀ x, f (-x) = rn (f x)) (h0 : ∀ x, f x ≠ []) :
    ∀ (w : List ℕ) {s : List ℤ}, s ≠ [] → (∀ k ∈ w, 1 ≤ k) →
    ∃ w' : List ℕ, w'.length = w.length ∧ (∀ k ∈ w', 1 ≤ k ∧ k ≤ (sub f s).length) ∧
      flips w' (sub f s) = sub f (flips w s)
  | [], s, _, _ => ⟨[], rfl, by simp, rfl⟩
  | k :: w, s, hs, hk => by
    have h1 : flip (sub f (s.take k)).length (sub f s) = sub f (flip k s) := by
      conv_lhs => rw [← List.take_append_drop k s, sub_append]
      rw [flip_len _ _ (by simp), flip, sub_append, sub_rn hf]
    have hs' : flip k s ≠ [] := by
      intro g; have := congrArg List.length g; rw [flip_length] at this
      exact hs (List.length_eq_zero_iff.1 this)
    obtain ⟨w', a, b, c⟩ := sub_flips hf h0 w hs' (fun j hj => hk j (by simp [hj]))
    refine ⟨(sub f (s.take k)).length :: w', by simp [a], ?_, by rw [flips_cons, h1, c, flips_cons]⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · constructor
      · have k1 := hk k (by simp)
        match s, k, hs, k1 with
        | x :: s, k + 1, _, _ =>
          rw [List.take_succ_cons, sub_cons, List.length_append]
          have := List.length_pos_iff.2 (h0 x); omega
      · conv_rhs => rw [← List.take_append_drop k s, sub_append, List.length_append]
        omega
    · have := b j hj
      rw [← h1, flip_length] at this; exact this

/-- make room for four new sizes above `v` -/
def shift (v x : ℤ) : ℤ := if v < x then x + 4 else if x < -v then x - 4 else x
/-- `v` becomes `X`, `v + 1` becomes `Y`, all others only change their number -/
def ins (v : ℤ) (X Y : List ℤ) (x : ℤ) : List ℤ :=
  if x = v then X else if x = -v then rn X else if x = v + 1 then Y else if x = -(v + 1) then rn Y
  else [shift v x]

theorem ins_neg {v : ℤ} (hv : 1 ≤ v) (X Y : List ℤ) (x : ℤ) : ins v X Y (-x) = rn (ins v X Y x) := by
  unfold ins shift
  split_ifs <;> first | omega | simp [rn_rn] | (simp [rn]; try omega)
theorem ins_ne {v : ℤ} {X Y : List ℤ} (hX : X ≠ []) (hY : Y ≠ []) (x : ℤ) : ins v X Y x ≠ [] := by
  unfold ins
  split_ifs <;> first | assumption | exact rn_ne ‹_› | simp

/-- `v` and `v + 1` do not occur -/
def Free (v : ℤ) (l : List ℤ) : Prop := ∀ x ∈ l, x ≠ v ∧ x ≠ -v ∧ x ≠ v + 1 ∧ x ≠ -(v + 1)

theorem sub_free {v : ℤ} (X Y : List ℤ) {l : List ℤ} (h : Free v l) :
    sub (ins v X Y) l = l.map (shift v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := h a (by simp)
    rw [sub_cons, ih fun x hx => h x (by simp [hx])]
    have g : ins v X Y a = [shift v a] := by unfold ins; split_ifs <;> first | omega | rfl
    rw [g]; rfl

theorem Free.rn {v : ℤ} {l : List ℤ} (h : Free v l) : Free v (rn l) := by
  intro x hx
  simp only [BurntStack.rn, List.mem_map, List.mem_reverse] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := h y hy; omega
theorem rn_shift {v : ℤ} (hv : 1 ≤ v) (l : List ℤ) : (rn l).map (shift v) = rn (l.map (shift v)) := by
  rw [rn, rn, ← List.map_reverse, List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp, shift]; split_ifs <;> omega

/-- in a stack with different sizes, the pancakes around `±v` and `±(v+1)` are free -/
theorem free_of {n : ℕ} {s p q r : List ℤ} {v x y : ℤ} (hs : Good n s) (e : s = p ++ x :: (q ++ y :: r))
    (hx : x.natAbs = v.natAbs ∧ y.natAbs = (v + 1).natAbs ∨ y.natAbs = v.natAbs ∧ x.natAbs = (v + 1).natAbs) :
    Free v p ∧ Free v q ∧ Free v r := by
  have := hs.diff
  subst e
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_append,
    List.mem_cons, List.mem_map] at this
  obtain ⟨h1, ⟨h2, h3, ⟨h4, h5⟩, h6⟩, h7⟩ := this
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have a := h7 _ ⟨z, hz, rfl⟩ x.natAbs (Or.inl rfl)
    have b := h7 _ ⟨z, hz, rfl⟩ y.natAbs (Or.inr (Or.inr (Or.inl rfl)))
    clear h1 h2 h3 h4 h5 h6 h7
    omega
  · have a : z.natAbs ≠ x.natAbs := fun g => h2 (Or.inl ⟨z, hz, g⟩)
    have b := h6 _ ⟨z, hz, rfl⟩ y.natAbs (Or.inl rfl)
    clear h1 h2 h3 h4 h5 h6 h7
    omega
  · have a : z.natAbs ≠ x.natAbs := fun g => h2 (Or.inr (Or.inr ⟨z, hz, g⟩))
    have b : z.natAbs ≠ y.natAbs := fun g => h4 ⟨z, hz, g⟩
    clear h1 h2 h3 h4 h5 h6 h7
    omega

/-- A run of `m` flips from the all-burnt stack to the sorted one, with three marked flips:
before the first, `-v | -(v+1)` meet at the cut; before the second, `-v` is on top and `v+1` just
below the cut; before the third, `-(v+1), -v` lie just below the cut. -/
def Star (n : ℕ) (v : ℤ) (m : ℕ) : Prop := 1 ≤ v ∧ v + 1 ≤ n ∧
  ∃ (w1 w2 w3 w4 : List ℕ) (P R S R2 Q R3 : List ℤ),
    (∀ k ∈ w1 ++ w2 ++ w3 ++ w4, 1 ≤ k ∧ k ≤ n) ∧
    flips w1 (allBurnt n) = P ++ -v :: -(v + 1) :: R ∧
    flips w2 (v :: rn P ++ -(v + 1) :: R) = -v :: S ++ (v + 1) :: R2 ∧
    flips w3 (rn S ++ v :: (v + 1) :: R2) = Q ++ -(v + 1) :: -v :: R3 ∧
    flips w4 (rn Q ++ -(v + 1) :: -v :: R3) = sorted n ∧
    Q ≠ [] ∧ w1.length + w2.length + w3.length + w4.length + 3 = m

theorem flip_eq {k : ℕ} {s t : List ℤ} (A B : List ℤ) (hs : s = A ++ B) (hk : k = A.length)
    (ht : t = rn A ++ B) : flip k s = t := by rw [hs, ht, flip_len A B hk]

theorem Good.flips {n : ℕ} : ∀ (w : List ℕ) {s : List ℤ}, Good n s → Good n (flips w s)
  | [], _, h => h
  | k :: w, _, h => Good.flips w (h.flip k)

theorem good_allBurnt (n : ℕ) : Good n (allBurnt n) := by
  refine ⟨by simp [allBurnt, sorted], ?_, fun x hx => ?_⟩
  · rw [allBurnt, sorted, seg, List.map_map, List.map_map]
    refine List.Nodup.map_on (fun x _ y _ h => ?_) List.nodup_range
    simp only [Function.comp] at h; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := mem_seg hy; omega

theorem sub_seg (f : ℤ → List ℤ) (g : ℤ → ℤ) (c a : ℤ) (k : ℕ)
    (h : ∀ x, a < x → x ≤ a + k → f (g x) = [g (x + c)]) :
    sub f ((seg a k).map g) = (seg (a + c) k).map g := by
  have e : seg (a + c) k = (seg a k).map (· + c) := by
    simp only [seg, List.map_map]; refine List.map_congr_left fun i _ => ?_
    simp; ring
  rw [e, sub, List.flatMap_map, List.map_map, List.map_eq_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  have := mem_seg hx
  exact h x this.1 this.2

theorem sorted_split {n : ℕ} {v : ℤ} (h1 : 1 ≤ v) (h2 : v + 1 ≤ n) : ∃ j k : ℕ, v = j + 1 ∧ n = j + 2 + k ∧
    sorted n = seg 0 j ++ v :: (v + 1) :: seg (v + 1) k ∧
    sorted (n + 4) = seg 0 j ++ v :: (v + 1) :: (v + 2) :: (v + 3) :: (v + 4) :: (v + 5) :: seg (v + 5) k := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, v = j + 1 := ⟨(v - 1).toNat, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = j + 2 + k := ⟨n - j - 2, by omega⟩
  refine ⟨j, k, rfl, rfl, ?_, ?_⟩
  · have : seg (0 + j) 2 = [(j : ℤ) + 1, j + 1 + 1] := by simp [seg, List.range_succ]
    rw [sorted, seg_add, seg_add, this]
    simp [add_assoc]
  · have : seg (0 + j) 6 = [(j : ℤ) + 1, j + 1 + 1, j + 1 + 2, j + 1 + 3, j + 1 + 4, j + 1 + 5] := by
      simp [seg, List.range_succ]
    rw [show j + 2 + k + 4 = j + 6 + k by omega, sorted, seg_add, seg_add, this]
    simp [add_assoc]

theorem start_eq {n : ℕ} {v : ℤ} (h1 : 1 ≤ v) (h2 : v + 1 ≤ n) :
    sub (ins v [v + 4, v + 3, v + 2, v + 1, v] [v + 5]) (allBurnt n) = allBurnt (n + 4) := by
  obtain ⟨j, k, hj, -, e1, e2⟩ := sorted_split h1 h2
  rw [allBurnt, allBurnt, e1, e2]
  simp only [List.map_append, List.map_cons, sub_append, sub_cons]
  rw [sub_seg _ _ 0 0 j, sub_seg _ _ 4 (v + 1) k]
  · have g1 : ins v [v + 4, v + 3, v + 2, v + 1, v] [v + 5] (-v) =
        [-v, -(v + 1), -(v + 2), -(v + 3), -(v + 4)] := by
      unfold ins; split_ifs <;> first | omega | rfl
    have g2 : ins v [v + 4, v + 3, v + 2, v + 1, v] [v + 5] (-(v + 1)) = [-(v + 5)] := by
      unfold ins; split_ifs <;> first | omega | rfl
    rw [g1, g2, show v + 1 + 4 = v + 5 by ring]; simp
  all_goals
    intro x hx hx'
    unfold ins shift; split_ifs <;> first | omega | (congr 1; omega)

theorem end_eq {n : ℕ} {v : ℤ} (h1 : 1 ≤ v) (h2 : v + 1 ≤ n) :
    sub (ins v [v, v + 1, v + 2, v + 3, v + 4] [v + 5]) (sorted n) = sorted (n + 4) := by
  obtain ⟨j, k, hj, -, e1, e2⟩ := sorted_split h1 h2
  rw [e1, e2]
  simp only [sub_append, sub_cons]
  have a1 := sub_seg (ins v [v, v + 1, v + 2, v + 3, v + 4] [v + 5]) (fun x => x) 0 0 j
  have a2 := sub_seg (ins v [v, v + 1, v + 2, v + 3, v + 4] [v + 5]) (fun x => x) 4 (v + 1) k
  simp only [List.map_id'] at a1 a2
  rw [a1, a2]
  · have g1 : ins v [v, v + 1, v + 2, v + 3, v + 4] [v + 5] v = [v, v + 1, v + 2, v + 3, v + 4] := by
      unfold ins; split_ifs <;> first | omega | rfl
    have g2 : ins v [v, v + 1, v + 2, v + 3, v + 4] [v + 5] (v + 1) = [v + 5] := by
      unfold ins; split_ifs <;> first | omega | rfl
    rw [g1, g2, show v + 1 + 4 = v + 5 by ring]; simp
  all_goals
    intro x hx hx'
    unfold ins shift; split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- equality of explicit piles -/
macro "piles" : tactic => `(tactic| (simp [rn, Function.comp_def, add_assoc] <;> (repeat' apply And.intro) <;> omega))

/-- **The insertion step.** -/
theorem Star.step {n : ℕ} {v : ℤ} {m : ℕ} (h : Star n v m) : Star (n + 4) (v + 2) (m + 6) := by
  obtain ⟨hv, hvn, w1, w2, w3, w4, P, R, S, R2, Q, R3, hk, e1, e2, e3, e4, hQ, hm⟩ := h
  -- the three stacks at the marked flips, and which entries are free
  have G0 := good_allBurnt n
  have G1 := Good.flips w1 G0
  have G1' : Good n (v :: rn P ++ -(v + 1) :: R) := by
    have := G1.flip (P.length + 1)
    rwa [flip_eq (P ++ [-v]) (-(v + 1) :: R) (by rw [e1]; simp) (by simp) (t := v :: rn P ++ -(v + 1) :: R)
      (by rw [rn_append]; simp [rn])] at this
  have G2 := Good.flips w2 G1'
  have G2' : Good n (rn S ++ v :: (v + 1) :: R2) := by
    have := G2.flip (S.length + 1)
    rwa [flip_eq (-v :: S) ((v + 1) :: R2) (by rw [e2]) (by simp) (t := rn S ++ v :: (v + 1) :: R2)
      (by rw [rn_cons]; simp)] at this
  have G3 := Good.flips w3 G2'
  obtain ⟨fP, -, fR⟩ := free_of (v := v) (q := []) G1 e1 (by omega)
  obtain ⟨-, fS, fR2⟩ := free_of (v := v) (p := []) G2 e2 (by omega)
  obtain ⟨fQ, -, fR3⟩ := free_of (v := v) (q := []) G3 e3 (by omega)
  have l1 : P.length + R.length + 2 = n := by
    have := G1.len; rw [e1] at this; simp at this; omega
  have l2 : S.length + R2.length + 2 = n := by
    have := G2.len; rw [e2] at this; simp at this; omega
  have l3 : Q.length + R3.length + 2 = n := by
    have := G3.len; rw [e3] at this; simp at this; omega
  simp only [List.mem_append] at hk
  -- values of the substitutions at `±v`, `±(v+1)`
  have i1 : ∀ X Y, ins v X Y v = X := fun X Y => by simp [ins]
  have i2 : ∀ X Y, ins v X Y (-v) = rn X := fun X Y => by rw [ins_neg hv, i1]
  have i3 : ∀ X Y, ins v X Y (v + 1) = Y := fun X Y => by
    unfold ins; split_ifs <;> first | omega | rfl
  have i4 : ∀ X Y, ins v X Y (-(v + 1)) = rn Y := fun X Y => by rw [ins_neg hv, i3]
  -- the four translated runs
  obtain ⟨u1, a1, b1, c1⟩ := sub_flips (ins_neg hv [v + 4, v + 3, v + 2, v + 1, v] [v + 5])
    (ins_ne (by simp) (by simp)) w1 (s := allBurnt n)
    (by intro g; have := G0.len; rw [g] at this; simp at this; omega) (fun k g => (hk k (by simp [g])).1)
  obtain ⟨u2, a2, b2, c2⟩ := sub_flips (ins_neg hv [v] [v + 5, v + 2, v + 1, v + 4, v + 3])
    (ins_ne (by simp) (by simp)) w2 (s := v :: rn P ++ -(v + 1) :: R) (by simp)
    (fun k g => (hk k (by simp [g])).1)
  obtain ⟨u3, a3, b3, c3⟩ := sub_flips (ins_neg hv [v, v + 1, v + 4] [v + 5, v + 2, v + 3])
    (ins_ne (by simp) (by simp)) w3 (s := rn S ++ v :: (v + 1) :: R2) (by simp)
    (fun k g => (hk k (by simp [g])).1)
  obtain ⟨u4, a4, b4, c4⟩ := sub_flips (ins_neg hv [v, v + 1, v + 2, v + 3, v + 4] [v + 5])
    (ins_ne (by simp) (by simp)) w4 (s := rn Q ++ -(v + 1) :: -v :: R3) (by simp)
    (fun k g => (hk k (by simp [g])).1)
  rw [start_eq hv hvn] at b1 c1
  rw [e1] at c1
  rw [e2] at c2
  rw [e3] at c3
  rw [e4, end_eq hv hvn] at c4
  simp only [sub_append, sub_cons, i1, i2, i3, i4, sub_free _ _ fP, sub_free _ _ fP.rn, sub_free _ _ fR,
    sub_free _ _ fS, sub_free _ _ fS.rn, sub_free _ _ fR2, sub_free _ _ fQ, sub_free _ _ fQ.rn,
    sub_free _ _ fR3, rn_shift hv] at b2 b3 b4 c1 c2 c3 c4
  have hall : (allBurnt (n + 4)).length = n + 4 := (good_allBurnt _).len
  rw [hall] at b1
  simp only [List.length_append, rn_length, List.length_map, List.length_cons, List.length_nil] at b2 b3 b4
  refine ⟨by omega, by push_cast; omega, u1, (P.length + 5) :: (P.length + 3) :: (u2 ++ [S.length + 3]),
    (S.length + 3) :: (u3 ++ [Q.length + 2, Q.length + 4]), u4,
    P.map (shift v) ++ [-v, -(v + 1)], -(v + 4) :: -(v + 5) :: R.map (shift v),
    -(v + 5) :: (rn (S.map (shift v)) ++ [v, v + 1, v + 4]), R2.map (shift v),
    (v + 4) :: (v + 5) :: Q.map (shift v), -(v + 1) :: -v :: R3.map (shift v),
    ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · intro k g
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at g
    rcases g with ((g | g | g | g | g) | g | g | g | g) | g
    · exact b1 k g
    · omega
    · omega
    · have := b2 k g; omega
    · omega
    · omega
    · have := b3 k g; omega
    · omega
    · omega
    · have := b4 k g; omega
  · rw [c1]; piles
  · rw [flips_cons, flips_cons, flips_append,
      flip_eq (k := P.length + 5) ((v + 2) :: (v + 1) :: v :: rn (P.map (shift v)) ++ [-(v + 3), -(v + 4)])
        (-(v + 5) :: R.map (shift v)) (t := (v + 4) :: (v + 3) :: P.map (shift v) ++
          -v :: -(v + 1) :: -(v + 2) :: -(v + 5) :: R.map (shift v))
        (by piles) (by simp) (by piles),
      flip_eq (k := P.length + 3) ((v + 4) :: (v + 3) :: P.map (shift v) ++ [-v])
        (-(v + 1) :: -(v + 2) :: -(v + 5) :: R.map (shift v)) (t := [v] ++ rn (P.map (shift v)) ++
          (rn [v + 5, v + 2, v + 1, v + 4, v + 3] ++ R.map (shift v)))
        (by piles) (by simp) (by piles), c2, flips_cons]
    exact flip_eq (-v :: S.map (shift v) ++ [v + 5, v + 2]) ((v + 1) :: (v + 4) :: (v + 3) :: R2.map (shift v))
      (by piles) (by simp) (by piles)
  · rw [List.cons_append, flips_cons, flips_append,
      flip_eq (k := S.length + 3) (-(v + 4) :: -(v + 1) :: -v :: S.map (shift v)) ((v + 5) :: (v + 2) :: (v + 3) :: R2.map (shift v))
        (t := rn (S.map (shift v)) ++ ([v, v + 1, v + 4] ++ ([v + 5, v + 2, v + 3] ++ R2.map (shift v))))
        (by piles) (by simp) (by piles), c3, flips_cons, flips_cons,
      flip_eq (k := Q.length + 2) (Q.map (shift v) ++ [-(v + 3), -(v + 2)])
        (-(v + 5) :: -(v + 4) :: -(v + 1) :: -v :: R3.map (shift v))
        (t := (v + 2) :: (v + 3) :: rn (Q.map (shift v)) ++ [-(v + 5), -(v + 4)] ++
          -(v + 1) :: -v :: R3.map (shift v))
        (by piles) (by simp) (by piles)]
    exact flip_eq ((v + 2) :: (v + 3) :: rn (Q.map (shift v)) ++ [-(v + 5), -(v + 4)])
      (-(v + 1) :: -v :: R3.map (shift v)) (by piles) (by simp) (by piles)
  · rw [← c4]; congr 1; piles
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

end BurntStack
