import PancakeBounds.UpperStep

/-!
# `P n ≤ (5 n + 5) / 3` (Gates and Papadimitriou, 1979)
-/

namespace Pancake.Upper

variable {n : ℕ}

theorem S_cut' {p q : List (ZMod n)} (h : ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, ¬ Ad x y) :
    S (p ++ q) = S p + S q := by
  rcases List.eq_nil_or_concat' p with rfl | ⟨p, x, rfl⟩
  · simp
  cases q with
  | nil => simp
  | cons y q =>
    rw [S_append, J_concat, ite_eq_right (h x (by simp) y (by simp)), add_zero]

theorem cast_ne {i : ℕ} (h0 : 0 < i) (h : i < n) : (i : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun g => absurd (Nat.le_of_dvd h0 g) (by omega)

theorem not_mem_top {o t : ZMod n} (ho : o = 1 ∨ o = -1) {K : ℕ} (hK : K < n) :
    t + K * o ∉ ap o t K ∧ t - o ∉ ap o t K := by
  constructor
  · rw [mem_ap]
    rintro ⟨i, hi, e⟩
    apply cast_ne (i := K - i) (n := n) (by omega) (by omega)
    rw [Nat.cast_sub hi.le]
    rcases ho with rfl | rfl <;> linear_combination (norm := ring_nf) e
    linear_combination (norm := ring_nf) (-2) * e
  · rw [mem_ap]
    rintro ⟨i, hi, e⟩
    apply cast_ne (i := i + 1) (n := n) (by omega) (by omega)
    push_cast
    rcases ho with rfl | rfl <;> linear_combination (norm := ring_nf) -e
    linear_combination (norm := ring_nf) 2 * e

theorem ad_o {o t : ZMod n} (ho : o = 1 ∨ o = -1) : Ad t (t + o) ∧ Ad t (t - o) := by
  unfold Ad; rcases ho with rfl | rfl <;> constructor <;> simp [sub_eq_add_neg]

/-- the top run has at least two pancakes, and something lies below it -/
theorem round_run {o t : ZMod n} (ho : o = 1 ∨ o = -1) {k : ℕ} {R : List (ZMod n)}
    (hk : k + 2 < n) (hl : (ap o t (k + 2) ++ R).length = n)
    (hnd : (ap o t (k + 2) ++ R).Nodup) (hall : ∀ x, x ∈ ap o t (k + 2) ++ R)
    (hR : ∀ x R', R = x :: R' → x ≠ t + (k + 2 : ℕ) * o) : Progress (ap o t (k + 2) ++ R) := by
  obtain ⟨hu, hy⟩ := not_mem_top (t := t) ho hk
  obtain ⟨T, hT⟩ : ∃ T, T = ap o t (k + 2) := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u, u = t + (k + 2 : ℕ) * o := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = t - o := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = t + (k + 1 : ℕ) * o := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = t + k * o := ⟨_, rfl⟩
  have T1 : T = t :: (t + o) :: ap o (t + o + o) k := hT
  have T2 : T = ap o t k ++ [e', e] := by
    rw [hT, ap_succ, ap_succ, he, he']; simp
  have a0 : Ad t (t + o) := (ad_o ho).1
  have a1 : Ad e' e := by
    have := (ad_o (t := e') ho).1
    rwa [show e' + o = e by rw [he, he']; push_cast; ring] at this
  have a2 : Ad e u := by
    have := (ad_o (t := e) ho).1
    rwa [show e + o = u by rw [he, hu']; push_cast; ring] at this
  have a3 : Ad t y := hy' ▸ (ad_o ho).2
  rw [← hT, ← hu'] at hu
  rw [← hT, ← hy'] at hy
  rw [← hT] at hl hnd hall ⊢
  rw [← hu'] at hR
  have uR : u ∈ R := by
    rcases List.mem_append.1 (hall u) with h | h
    · exact absurd h hu
    · exact h
  have yR : y ∈ R := by
    rcases List.mem_append.1 (hall y) with h | h
    · exact absurd h hy
    · exact h
  have eT : e ∈ T := by rw [T2]; simp
  have e'T : e' ∈ T := by rw [T2]; simp
  have tT : t ∈ T := by rw [T1]; simp
  have dis : ∀ {x v}, x ∈ T → v ∈ R → v ≠ x := fun hx hv h =>
    (List.nodup_append.1 hnd).2.2 _ hx _ hv h.symm
  have hRnd : R.Nodup := (List.nodup_append.1 hnd).2.1
  obtain ⟨A, B, rfl⟩ := List.append_of_mem uR
  rcases List.eq_nil_or_concat' A with rfl | ⟨A', z, rfl⟩
  · exact absurd rfl (hR u B rfl)
  have lT : T.length = k + 2 := by rw [hT, ap_length]
  have yu : y ≠ u := by
    intro h
    apply cast_ne (i := k + 3) (n := n) (by omega) (by simp [lT] at hl; omega)
    rw [hu', hy'] at h
    push_cast at h ⊢
    rcases ho with rfl | rfl
    · linear_combination (norm := ring_nf) -h
    · linear_combination (norm := ring_nf) h
  -- the only neighbours of `e` are `e'` and `u`
  have ne : ∀ v ∈ A' ++ [z] ++ u :: B, v ≠ u → ¬ Ad e v := fun v hv h g => by
    rcases nbr a1.symm a2 g (Ne.symm (dis e'T uR)) with h' | h'
    · exact dis e'T hv h'
    · exact h h'
  have Anu : ∀ v ∈ A' ++ [z], v ≠ u := fun v hv h => by
    rw [List.nodup_append] at hRnd
    exact hRnd.2.2 v hv u (by simp) h
  have Bnu : ∀ v ∈ B, v ≠ u := fun v hv h => by
    rw [List.nodup_append] at hRnd
    exact (List.nodup_cons.1 hRnd.2.1).1 (h ▸ hv)
  have AB : ∀ v ∈ A' ++ [z], ∀ w ∈ B, v ≠ w := fun v hv w hw => by
    rw [List.nodup_append] at hRnd
    exact hRnd.2.2 v hv w (by simp [hw])
  have hA : ∀ v ∈ (A' ++ [z]).head?, ¬ Ad e v := fun v hv =>
    ne v (List.mem_append_left _ (List.mem_of_mem_head? hv)) (Anu v (List.mem_of_mem_head? hv))
  by_cases c1 : Ad z u
  · have := run_above (T := ap o t k) (A := A') (B := B) a1 a2 c1 hA (fun v hv g => by
      have hv := List.mem_of_mem_head? hv
      rcases nbr a2.symm c1.symm g (Ne.symm (dis eT (by simp))) with h | h
      · exact dis eT (by simp [hv]) h
      · exact AB z (by simp) v hv h.symm)
    rw [← T2] at this; simpa using this
  by_cases c2 : ∃ w B', B = w :: B' ∧ Ad u w
  · obtain ⟨w, B', rfl, c2⟩ := c2
    have := run_below (T := ap o t k) (A := A') (B := B') a1 a2 c2 hA c1
    rw [← T2] at this; simpa using this
  have c2' : ∀ v ∈ B.head?, ¬ Ad u v := fun v hv g => by
    cases B with
    | nil => simp at hv
    | cons w B' => exact c2 ⟨w, B', rfl, by simp at hv; rwa [hv]⟩
  have hTR : ∀ v ∈ (A' ++ [z]).head?, ∀ x ∈ T.getLast?, ¬ Ad x v := fun v hv x hx => by
    rw [T2] at hx; simp at hx; subst hx; exact hA v hv
  have T3 : T = t :: (ap o (t + o) k ++ [e]) := by
    rw [hT, ap, ap_succ]; congr 3; rw [he]; push_cast; ring
  rcases List.mem_append.1 yR with h | h
  · obtain ⟨A1, A2, hA12⟩ := List.append_of_mem h
    rw [hA12] at hRnd Anu hTR ne AB ⊢
    rcases List.eq_nil_or_concat' A1 with rfl | ⟨Y, y', rfl⟩
    · have := simple (t := t) (y := y) (z := e) (A := ap o (t + o) k) (B := A2 ++ u :: B) a3
        (ne y (by simp) yu)
      rw [T3]; simpa using this
    by_cases c3 : Ad y' y
    swap
    · have := simple (t := t) (y := y) (z := y') (A := (t + o) :: ap o (t + o + o) k ++ Y)
        (B := A2 ++ u :: B) a3 c3
      rw [T1]; simpa using this
    have yA2 : ∀ v ∈ A2.head?, ¬ Ad y v := fun v hv g => by
      have hv := List.mem_of_mem_head? hv
      rcases nbr a3.symm c3.symm g (Ne.symm (dis tT (by rw [hA12]; simp))) with h | h
      · exact dis tT (by rw [hA12]; simp [hv]) h
      · have := (List.nodup_append.1 (List.nodup_append.1 hRnd).1).2.2 y' (by simp) v (by simp [hv])
        exact this h.symm
    have b : S (T ++ (Y ++ [y', y]) ++ A2 ++ [u] ++ B) = S T + S (Y ++ [y', y]) + S A2 + S B := by
      rw [S_cut' (p := T ++ (Y ++ [y', y]) ++ A2 ++ [u]) (fun x hx v hv => by
          rw [List.getLast?_concat] at hx; simp at hx; subst hx; exact c2' v hv),
        S_cut' (p := T ++ (Y ++ [y', y]) ++ A2) (q := [u]), S_cut' (q := A2), S_cut' (p := T)]
      · simp
      · intro x hx v hv; refine hTR v ?_ x hx
        cases Y <;> simpa using hv
      · intro x hx v hv
        rw [show T ++ (Y ++ [y', y]) = (T ++ Y ++ [y']) ++ [y] by simp, List.getLast?_concat] at hx
        simp at hx; subst hx; exact yA2 v hv
      · intro x hx v hv
        rw [show T ++ (Y ++ [y', y]) ++ A2 = T ++ (Y ++ [y'] ++ y :: A2) by simp, ← hA12,
          ← List.append_assoc, List.getLast?_concat] at hx
        simp at hx hv; subst hx; subst hv; exact c1
    have := free_below T1 T2 a0 a1 a2 a3 c3 b
    simpa using this
  · have h : y ∈ B := by simpa [yu] using h
    obtain ⟨B1, B2, rfl⟩ := List.append_of_mem h
    rcases List.eq_nil_or_concat' B1 with rfl | ⟨Y, y', rfl⟩
    · have := simple (t := t) (y := y) (z := u)
        (A := (t + o) :: ap o (t + o + o) k ++ (A' ++ [z])) (B := B2) a3 (c2' y (by simp))
      rw [T1]; simpa using this
    by_cases c3 : Ad y' y
    swap
    · have := simple (t := t) (y := y) (z := y')
        (A := (t + o) :: ap o (t + o + o) k ++ (A' ++ [z]) ++ [u] ++ Y) (B := B2) a3 c3
      rw [T1]; simpa using this
    have yB2 : ∀ v ∈ B2.head?, ¬ Ad y v := fun v hv g => by
      have hv := List.mem_of_mem_head? hv
      rcases nbr a3.symm c3.symm g (Ne.symm (dis tT (by simp))) with h | h
      · exact dis tT (by simp [hv]) h
      · have := (List.nodup_append.1 (List.nodup_cons.1 (List.nodup_append.1 hRnd).2.1).2).2.2
          y' (by simp) v (by simp [hv])
        exact this h.symm
    have b : S (T ++ (A' ++ [z]) ++ [u] ++ (Y ++ [y', y]) ++ B2) =
        S T + S (A' ++ [z]) + S (Y ++ [y', y]) + S B2 := by
      rw [S_cut' (q := B2), S_cut' (q := Y ++ [y', y]), S_cut' (q := [u]), S_cut' (p := T)]
      · simp
      · intro x hx v hv; exact hTR v hv x hx
      · intro x hx v hv
        rw [← List.append_assoc, List.getLast?_concat] at hx
        simp at hx hv; subst hx; subst hv; exact c1
      · intro x hx v hv
        rw [List.getLast?_concat] at hx
        simp at hx; subst hx; refine c2' v ?_
        cases Y <;> simpa using hv
      · intro x hx v hv
        rw [show T ++ (A' ++ [z]) ++ [u] ++ (Y ++ [y', y]) =
          (T ++ (A' ++ [z]) ++ [u] ++ Y ++ [y']) ++ [y] by simp, List.getLast?_concat] at hx
        simp at hx; subst hx; exact yB2 v hv
    have := free_above T1 T2 a0 a1 a2 a3 c3 b
    simpa using this

/-- the top pancake does not touch a neighbour -/
theorem round_single {t x y : ZMod n} {A M C : List (ZMod n)} (h1 : Ad t x) (h2 : Ad t y)
    (hxy : ¬ Ad x y) (hA : ∀ v ∈ (A ++ x :: M ++ y :: C).head?, ¬ Ad t v)
    (hnd : (t :: (A ++ x :: M ++ y :: C)).Nodup) : Progress (t :: (A ++ x :: M ++ y :: C)) := by
  rcases List.eq_nil_or_concat' A with rfl | ⟨A, x', rfl⟩
  · exact absurd h1 (hA x (by simp))
  by_cases c1 : Ad x' x
  swap
  · have := simple (t := t) (y := x) (z := x') (A := A) (B := M ++ y :: C) h1 c1
    simpa using this
  rcases List.eq_nil_or_concat' M with rfl | ⟨M, y', rfl⟩
  · have := simple (t := t) (y := y) (z := x) (A := A ++ [x']) (B := C) h2 hxy
    simpa using this
  by_cases c2 : Ad y' y
  swap
  · have := simple (t := t) (y := y) (z := y') (A := A ++ [x', x] ++ M) (B := C) h2 c2
    simpa using this
  have e : t :: (A ++ [x'] ++ x :: (M ++ [y']) ++ y :: C) =
      t :: (A ++ [x', x]) ++ (M ++ [y', y]) ++ C := by simp
  rw [e] at hnd ⊢
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons,
    List.cons_append] at hnd
  refine two_blocks h1 h2 c1 c2 ?_ ?_ ?_
  · intro v hv; refine hA v ?_
    cases A <;> simpa using hv
  · intro v hv g
    have hv := List.mem_of_mem_head? hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases nbr h1.symm c1.symm g (by rintro rfl; exact hnd.1 (by simp)) with rfl | rfl
    · exact hnd.1 (by rcases hv with hv | hv <;> simp [hv])
    · exact hnd.2.1.2.2 v (by simp) v (by rcases hv with hv | hv <;> simp [hv]) rfl
  · intro v hv g
    have hv := List.mem_of_mem_head? hv
    rcases nbr h2.symm c2.symm g (by rintro rfl; exact hnd.1 (by simp)) with rfl | rfl
    · exact hnd.1 (by simp [hv])
    · exact hnd.2.2.2 v (by simp) v hv rfl

/-- one round, or the stack is one run -/
theorem round (hn : 4 ≤ n) {s : List (ZMod n)} (hl : s.length = n) (hnd : s.Nodup)
    (hall : ∀ x, x ∈ s) : Progress s ∨ ∃ o t, (o = 1 ∨ o = -1) ∧ s = ap o t n := by
  cases s with
  | nil => simp at hl; omega
  | cons t l =>
    by_cases hc : ∃ a l', l = a :: l' ∧ Ad t a
    · obtain ⟨a, l', rfl, ha⟩ := hc
      obtain ⟨o, ho, rfl⟩ : ∃ o : ZMod n, (o = 1 ∨ o = -1) ∧ a = t + o := by
        rcases ha with h | h
        · exact ⟨1, Or.inl rfl, h⟩
        · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
      obtain ⟨k, R, e, g⟩ := top_run o t ((t + o) :: l')
      cases k with
      | zero =>
        simp only [ap, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
        exact absurd (by simp) (g _ _ e.symm)
      | succ k =>
        rw [e] at hl hnd hall ⊢
        cases R with
        | nil =>
          right; refine ⟨o, t, ho, ?_⟩
          simp at hl; simp [hl]
        | cons r R =>
          left
          exact round_run ho (by simp at hl; omega) hl hnd hall g
    · left
      have hh : ∀ v ∈ l.head?, ¬ Ad t v := fun v hv g => by
        cases l with
        | nil => simp at hv
        | cons w l' => exact hc ⟨w, l', rfl, by simp at hv; rwa [hv]⟩
      have o1 : (1 : ZMod n) ≠ 0 := by simpa using cast_ne (n := n) (i := 1) (by omega) (by omega)
      have o2 : (2 : ZMod n) ≠ 0 := by simpa using cast_ne (n := n) (i := 2) (by omega) (by omega)
      have o3 : (3 : ZMod n) ≠ 0 := by simpa using cast_ne (n := n) (i := 3) (by omega) (by omega)
      have m1 : t + 1 ∈ l := by
        have := hall (t + 1); simpa [o1] using this
      have m2 : t - 1 ∈ l := by
        have := hall (t - 1); simpa [o1] using this
      have ne : t - 1 ≠ t + 1 := fun h => o2 (by linear_combination -h)
      have na : ¬ Ad (t + 1) (t - 1) := by
        rintro (h | h)
        · exact o3 (by linear_combination -h)
        · exact o1 (by linear_combination -h)
      obtain ⟨A, B, rfl⟩ := List.append_of_mem m1
      rcases List.mem_append.1 m2 with h | h
      · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h
        have hd2 := hnd
        exact round_single (Or.inr rfl) (Or.inl rfl) (fun h => na h.symm) hh hnd
      · have h : t - 1 ∈ B := by simpa [ne] using h
        obtain ⟨B1, B2, rfl⟩ := List.append_of_mem h
        have := round_single (t := t) (x := t + 1) (y := t - 1) (A := A) (M := B1) (C := B2)
          (Or.inl rfl) (Or.inr rfl) na (by simpa using hh) (by simpa using hnd)
        simpa using this

/-- a stack that is one run is sorted by at most four flips -/
theorem finish [NeZero n] {o t : ZMod n} (ho : o = 1 ∨ o = -1) :
    Reach 4 (ap o t n) (ap 1 0 n) := by
  have up : ∀ t : ZMod n, Reach 3 (ap 1 t n) (ap 1 0 n) := by
    intro t
    obtain ⟨a, b, hab, ha⟩ : ∃ a b : ℕ, a + b = n ∧ (a : ZMod n) = -t :=
      ⟨(-t).val, n - (-t).val, by have := ZMod.val_lt (-t); omega, ZMod.natCast_zmod_val _⟩
    have hb : (b : ZMod n) = t := by
      have : ((a + b : ℕ) : ZMod n) = 0 := by rw [hab]; simp
      push_cast at this; rw [ha] at this; linear_combination this
    have e : ap 1 t n = ap 1 t a ++ ap 1 0 b := by
      have := (congrArg (ap (1 : ZMod n) t) hab.symm).trans (ap_add 1 t a b)
      rw [this, ha]; simp
    have e' : ap 1 0 n = ap 1 0 b ++ ap 1 t a := by
      have := (congrArg (ap (1 : ZMod n) 0) ((add_comm b a).trans hab).symm).trans
        (ap_add 1 0 b a)
      rw [this, hb]; simp
    rw [e, e']
    generalize ap (1 : ZMod n) t a = X
    generalize ap (1 : ZMod n) 0 b = Y
    have e1 : Reach 1 (X ++ Y) (X.reverse ++ Y) := flipR rfl rfl
    have e2 : Reach 1 (X.reverse ++ Y) (Y.reverse ++ X) :=
      flipR (p := X.reverse ++ Y) (q := []) (by simp) (by simp)
    have e3 : Reach 1 (Y.reverse ++ X) (Y ++ X) := flipR rfl (by simp)
    exact (e1.trans e2).trans e3
  rcases ho with rfl | rfl
  · exact (up t).mono (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
    have h1 : Reach 1 (ap (-1) t n) (ap (-1) t n).reverse := flipR (p := ap (-1) t n) (q := []) (by simp) (by simp)
    have h2 : (ap (-1) t n).reverse = ap 1 (t + (m : ZMod n) * (-1)) n := by
      have := ap_reverse (-1 : ZMod n) t m
      rw [neg_neg] at this
      exact (congrArg (fun k => (ap (-1 : ZMod n) t k).reverse) hm).trans
        (this.trans (congrArg (ap (1 : ZMod n) _) hm.symm))
    rw [h2] at h1
    exact h1.trans (up _)

theorem sort_all (hn : 4 ≤ n) : ∀ (f : ℕ) (s : List (ZMod n)), 5 * n ≤ S s + f →
    s.length = n → s.Nodup → (∀ x, x ∈ s) →
    ∃ m, 3 * m + S s ≤ 5 * n + 5 ∧ Reach m s (ap 1 0 n) := by
  have : NeZero n := ⟨by omega⟩
  intro f
  induction f with
  | zero =>
    intro s hf hl hnd hall
    rcases round hn hl hnd hall with ⟨m, s', hm, hr, hS⟩ | ⟨o, t, ho, rfl⟩
    · have := S_le s'
      rw [hr.perm.length_eq, hl] at this; omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have := S_ap_le o t k
      exact ⟨4, by omega, finish ho⟩
  | succ f ih =>
    intro s hf hl hnd hall
    rcases round hn hl hnd hall with ⟨m, s', hm, hr, hS⟩ | ⟨o, t, ho, rfl⟩
    · obtain ⟨m', h1, h2⟩ := ih s' (by omega) (by rw [hr.perm.length_eq, hl])
        (hr.perm.nodup_iff.2 hnd) (fun x => hr.perm.mem_iff.2 (hall x))
      exact ⟨m + m', by omega, hr.trans h2⟩
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have := S_ap_le o t k
      exact ⟨4, by omega, finish ho⟩

theorem cast_range (k : ℕ) : (List.range k).map (Nat.cast : ℕ → ZMod n) = ap 1 0 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, ih, ap_succ]; simp

theorem sortsIn_upper (hn : 4 ≤ n) (s : List ℕ) (h : s.Perm (List.range n)) :
    SortsIn n ((5 * n + 5) / 3) s := by
  have : NeZero n := ⟨by omega⟩
  have hv : ∀ l : List ℕ, l.Perm (List.range n) →
      (l.map (Nat.cast : ℕ → ZMod n)).map ZMod.val = l := by
    intro l hl
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun x hx => ?_
    have : x < n := List.mem_range.1 (hl.mem_iff.1 hx)
    simp [ZMod.val_cast_of_lt this]
  have hl : (s.map (Nat.cast : ℕ → ZMod n)).length = n := by simpa using h.length_eq
  have hnd : (s.map (Nat.cast : ℕ → ZMod n)).Nodup := by
    apply List.Nodup.of_map ZMod.val
    rw [hv s h]; exact h.nodup_iff.2 List.nodup_range
  have hall : ∀ x, x ∈ s.map (Nat.cast : ℕ → ZMod n) := fun x =>
    List.mem_map.2 ⟨x.val, h.mem_iff.2 (List.mem_range.2 (ZMod.val_lt x)), by simp⟩
  obtain ⟨m, hm, ks, hk, e⟩ := sort_all hn (5 * n) _ (by omega) hl hnd hall
  refine ⟨ks, by omega, ?_⟩
  rw [flips_map, ← cast_range] at e
  have := congrArg (List.map ZMod.val) e
  rwa [hv _ ((flips_perm ks s).trans h), hv _ (List.Perm.refl _)] at this

end Upper

/-- **Gates and Papadimitriou**: every stack of `n` pancakes can be sorted with at most
`(5 n + 5) / 3` flips. -/
theorem P_upper (n : ℕ) : 3 * P n ≤ 5 * n + 5 := by
  by_cases hn : 4 ≤ n
  · have := P_le (Upper.sortsIn_upper hn); omega
  · have := P_le (sortsIn_two_mul n); omega

/-- flips of the upper part do not touch the bottom pancake -/
theorem reach_above {m : ℕ} {s t : List ℕ} (h : Reach m s t) (b : ℕ) :
    Reach m (s ++ [b]) (t ++ [b]) := by
  obtain ⟨ks, hk, rfl⟩ := h
  induction ks generalizing s m with
  | nil => exact (Reach.refl _).mono (Nat.zero_le _)
  | cons k ks ih =>
    have h1 : Reach 1 (s ++ [b]) (flip k s ++ [b]) :=
      Upper.flipR (p := s.take k) (q := s.drop k ++ [b])
        (by rw [← List.append_assoc, List.take_append_drop]) (by simp [flip])
    simp only [List.length_cons] at hk
    exact (h1.trans (ih (m := ks.length) (s := flip k s) le_rfl)).mono (by omega)

theorem P_succ_le (n : ℕ) : P (n + 1) ≤ P n + 2 := by
  refine P_le fun s h => ?_
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (h.mem_iff.2 (by simp) : n ∈ s)
  have e1 := Reach.one (a ++ [n]) b
  have e2 := Reach.one ((a ++ [n]).reverse ++ b) []
  have h1 : Reach 2 (a ++ n :: b) (b.reverse ++ a ++ [n]) := by
    simpa using e1.trans (by simpa using e2)
  have hp : (b.reverse ++ a).Perm (List.range n) := by
    have := h1.perm.trans h
    rw [List.range_succ] at this
    exact (List.perm_append_right_iff _).1 this
  have := h1.trans (reach_above (sortsIn_P n _ hp) n)
  rw [← List.range_succ] at this
  exact this.mono (by omega)

/-- bringing the largest pancake down again and again: at most `2 n - 3` flips -/
theorem P_le_two_mul_sub (n : ℕ) (hn : 2 ≤ n) : P n ≤ 2 * n - 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine P_le fun s h => ?_
    have h : s = [0, 1] ∨ s = [1, 0] := by
      have := List.mem_permutations.2 h
      simpa [List.range_succ, List.permutations, List.permutationsAux,
        List.permutationsAux.rec, List.permutationsAux2] using this
    rcases h with rfl | rfl
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[2], by simp, rfl⟩
  | succ n hn ih => have := P_succ_le n; omega

end Pancake

#print axioms Pancake.P_upper
#print axioms Pancake.P_le_two_mul_sub
