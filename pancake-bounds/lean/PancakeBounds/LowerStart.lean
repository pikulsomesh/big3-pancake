import PancakeBounds.LowerCount

/-!
# The bad stack, and the sorted stack, seen from one block

`start m`: pancake 1, then `m` shifted copies of Shapko's block
`1 9 3 6 12 4 7 10 2 8 11 5`, then two more pancakes; the last one plays the role of the plate.
-/

namespace Pancake.Lower

def shape : List ℤ := [1, 9, 3, 6, 12, 4, 7, 10, 2, 8, 11, 5]
def blk (a : ℤ) : List ℤ := shape.map (a + ·)
def tl (a : ℤ) : ℕ → List ℤ
  | 0 => [a + 1, a + 2]
  | m + 1 => blk a ++ tl (a + 12) m
def start (m : ℕ) : List ℤ := 1 :: tl 1 m
/-- the sorted stack -/
def srt (N : ℕ) : List ℤ := (List.range' 1 N).map (fun k : ℕ => (k : ℤ))

theorem tl_head (m : ℕ) (a : ℤ) : ∃ r, tl a m = (a + 1) :: r ∧ r ≠ [] ∧ ∀ x ∈ r, a + 1 < x := by
  induction m generalizing a with
  | zero => exact ⟨[a + 2], rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨r, h1, _, h3⟩ := ih (a + 12)
    refine ⟨(blk a).tail ++ tl (a + 12) m, rfl, by simp [blk, shape], fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · simp [blk, shape] at hx; omega
    · rw [h1] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h3 x hx; omega

theorem tl_shift (m : ℕ) (a : ℤ) : tl a m = (tl (a + 12) m).map (· - 12) := by
  induction m generalizing a with
  | zero => simp [tl]; omega
  | succ m ih =>
    rw [tl, tl, List.map_append, ← ih (a + 12), blk, blk, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _; simp; omega

theorem tl_last (m : ℕ) (a : ℤ) : (tl a m).getLast? = some (a + 12 * m + 2) := by
  induction m generalizing a with
  | zero => simp [tl]
  | succ m ih =>
    rw [tl, List.getLast?_append, ih]
    simp; omega

/-- cut out block `i` -/
theorem tl_split (k i : ℕ) (a : ℤ) : ∃ X r, tl a (i + 1 + k) = X ++ (blk (a + 12 * i) ++
      (a + 12 * i + 13) :: r) ∧ (∀ x ∈ X, a < x ∧ x ≤ a + 12 * i) ∧ r ≠ [] ∧
      (∀ x ∈ r, a + 12 * i + 13 < x) ∧
      tl a (i + k) = X ++ (a + 12 * i + 1) :: r.map (· - 12) := by
  induction i generalizing a with
  | zero =>
    obtain ⟨r, h1, h2, h3⟩ := tl_head k (a + 12)
    refine ⟨[], r, ?_, by simp, h2, fun x hx => ?_, ?_⟩
    · rw [show 0 + 1 + k = k + 1 by omega, tl, h1]; simp; omega
    · have := h3 x hx; simp; omega
    · rw [zero_add, tl_shift, h1]; simp; omega
  | succ i ih =>
    obtain ⟨X, r, h1, h2, h3, h4, h5⟩ := ih (a + 12)
    have e : a + 12 + 12 * (i : ℤ) = a + 12 * ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h1 h2 h4 h5
    refine ⟨blk a ++ X, r, ?_, fun x hx => ?_, h3, h4, ?_⟩
    · rw [show i + 1 + 1 + k = (i + 1 + k) + 1 by omega, tl, h1, List.append_assoc]
    · rcases List.mem_append.1 hx with hx | hx
      · simp [blk, shape] at hx; push_cast; omega
      · have := h2 x hx; omega
    · rw [show i + 1 + k = (i + k) + 1 by omega, tl, h5, List.append_assoc]

theorem codes_zero {a : ℤ} {X : List ℤ} (h : ∀ x ∈ X, code a x = 0) :
    X.map (code a) = List.replicate X.length 0 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact h x hx

theorem pack_rep (n : ℕ) : pack (List.replicate (n + 1) 0) = [0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, pack, ite_eq_left ⟨rfl, by simp [List.replicate_succ]⟩, ih]

theorem Q_rep (n : ℕ) : Q (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ, Q, ← List.replicate_succ, ih]; rfl

theorem rep_ne {X : List ℤ} (h : X ≠ []) : ∃ n, X.length = n + 1 :=
  ⟨X.length - 1, by have := List.length_pos_iff.2 h; omega⟩

/-- a stack whose word is `w` between two runs of outside pancakes -/
theorem sandwich {n k : ℕ} {w : List ℕ} {x y : ℕ} (hx : w.head? = some x) (hy : w.getLast? = some y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    pack (List.replicate (n + 1) 0 ++ (w ++ List.replicate (k + 1) 0)) = 0 :: (pack w ++ [0]) ∧
    Q (List.replicate (n + 1) 0 ++ (w ++ List.replicate (k + 1) 0)) = pot 0 x + Q w + pot y 0 := by
  have h1 : (w ++ List.replicate (k + 1) 0).head? = some x := by
    cases w with
    | nil => simp at hx
    | cons a t => simpa using hx
  have h2 : (List.replicate (n + 1) 0).getLast? = some 0 := by simp [List.getLast?_replicate]
  have h3 : (List.replicate (k + 1) 0).head? = some 0 := by simp [List.replicate_succ]
  constructor
  · rw [pack_append, ite_eq_right (by rw [h1]; simp [hx0]), pack_append,
      ite_eq_right (by rw [hy]; simp [hy0]), pack_rep, pack_rep]; rfl
  · rw [Q_append h2 h1, Q_append hy h3, Q_rep, Q_rep]; omega

def startWord : List ℕ := [0, 1, 9, 3, 6, 12, 4, 7, 10, 2, 8, 11, 5, 13, 0]

theorem start_facts {m i : ℕ} (hi : i < m) : word (base i) (start m) = startWord ∧
    Q ((start m).map (code (base i))) = 0 ∧ del (base i) (start m) = start (m - 1) := by
  obtain ⟨X, r, h1, h2, h3, h4, h5⟩ := tl_split (m - 1 - i) i 1
  rw [show i + 1 + (m - 1 - i) = m by omega] at h1
  rw [show i + (m - 1 - i) = m - 1 by omega] at h5
  have hb : (1 : ℤ) + 12 * i = base i := rfl
  rw [hb] at h1 h2 h4 h5
  have hb0 := base_pos i
  generalize base i = a at *
  have hs : start m = (1 :: X) ++ ((blk a ++ [a + 13]) ++ r) := by rw [start, h1]; simp
  have c1 : (1 :: X).map (code a) = List.replicate (X.length + 1) 0 := by
    apply codes_zero
    intro x hx
    unfold code
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have := h2 x hx
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨k, hk⟩ := rep_ne h3
  have c3 : r.map (code a) = List.replicate (k + 1) 0 := by
    rw [← hk]; apply codes_zero
    intro x hx
    have := h4 x hx
    unfold code
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have cc : ∀ j : ℤ, 1 ≤ j → j ≤ 13 → code a (a + j) = j.toNat := by
    intro j h h'; unfold code; rw [ite_eq_left (by omega)]; congr 1; omega
  have c2 : (blk a ++ [a + 13]).map (code a) = [1, 9, 3, 6, 12, 4, 7, 10, 2, 8, 11, 5, 13] := by
    simp [blk, shape, cc]
  have key := sandwich (n := X.length) (k := k) (w := [1, 9, 3, 6, 12, 4, 7, 10, 2, 8, 11, 5, 13])
    (x := 1) (y := 13) rfl rfl (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [word, hs, List.map_append, List.map_append, c1, c2, c3, key.1]; rfl
  · rw [hs, List.map_append, List.map_append, c1, c2, c3, key.2]; decide +kernel
  · have d1 : del a (1 :: X) = 1 :: X := by
      rw [del, List.filterMap_congr (g := some) ?_, List.filterMap_some]
      intro x hx
      unfold rho
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [ite_eq_left (by omega)]
      · have := h2 x hx
        rw [ite_eq_left (by omega)]
    have d3 : del a r = r.map (· - 12) := by
      rw [del, List.filterMap_congr (g := fun x => some (x - 12)) ?_, List.filterMap_eq_map']
      intro x hx
      have := h4 x hx
      unfold rho
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have r1 : rho a (a + 1) = some (a + 1) := by unfold rho; rw [ite_eq_left (by omega)]
    have r2 : ∀ j : ℤ, 2 ≤ j → j ≤ 13 → rho a (a + j) = none := by
      intro j h h'; unfold rho
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have d2 : del a (blk a ++ [a + 13]) = [a + 1] := by
      simp [del, blk, shape, r1, r2]
    rw [hs, del_append, del_append, d1, d2, d3, start, h5]; simp

/-! ### the sorted stack -/

theorem ab_code {a : ℤ} (ha : 0 < a) (x : ℤ) : ab (code a x) = code a |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have : code a x ≤ 13 := by unfold code; split_ifs <;> omega
    unfold ab; rw [Nat.ble_eq_true_of_le this]; rfl
  · rw [abs_of_nonpos h, code_neg ha]
    have : ∀ y ≤ 26, y = 0 ∨ 13 < y → ab y = ng y := by decide +kernel
    apply this _ code_lt
    unfold code; split_ifs <;> omega

theorem ab_zero {x : ℕ} : ab x = 0 ↔ x = 0 := by
  unfold ab
  cases h : Nat.ble x 13
  · have : ¬ x ≤ 13 := fun g => by rw [Nat.ble_eq_true_of_le g] at h; exact absurd h (by decide)
    simp only [Bool.cond_false]; omega
  · rfl

theorem pack_ab (p : List ℕ) : (pack p).map ab = pack (p.map ab) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have h : ((xs.map ab).head? = some 0) ↔ xs.head? = some 0 := by
      cases xs <;> simp [ab_zero]
    rw [pack, List.map_cons, pack]
    simp only [h, ab_zero]
    split_ifs
    · exact ih
    · rw [List.map_cons, ih]

/-- weight of both sides of a label -/
def both (k : ℕ) : ℕ := if k = 1 ∨ k = 13 then 1 else 2

theorem Q_chain : ∀ (c : List ℕ) (j : ℕ), c.map ab = List.range' j c.length → 1 ≤ j →
    j + c.length ≤ 14 → (∀ x ∈ c, x ≤ 26) → ∀ h l, c.head? = some h → c.getLast? = some l →
    Q c + own h + own (ng l) = ((c.map ab).map both).sum
  | [], _, _, _, _, _, _, _, h, _ => by simp at h
  | [x], j, h1, h2, h3, h4, h, l, e1, e2 => by
    simp at e1 e2; subst e1 e2
    have k : ∀ x ≤ 26, x ≠ 0 → own x + own (ng x) = both (ab x) := by decide +kernel
    have := k x (h4 x (by simp)) (fun g => by subst g; simp at h1; simp [ab] at h1; omega)
    simp [Q, this]
  | x :: y :: t, j, h1, h2, h3, h4, h, l, e1, e2 => by
    simp at e1; subst e1
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h1
    have ih := Q_chain (y :: t) (j + 1)
      (by simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq]; exact h1.2)
      (by omega) (by simp at h3 ⊢; omega) (fun z hz => h4 z (List.mem_cons_of_mem _ hz)) y l rfl
      (by simpa using e2)
    have k : ∀ x ≤ 26, ∀ y ≤ 26, x ≠ 0 → ab y = ab x + 1 →
        pot x y + own x = both (ab x) + own y := by decide +kernel
    have := k x (h4 x (by simp)) y (h4 y (by simp)) (fun g => by
      subst g; have := h1.1; simp [ab] at this; omega) (by rw [h1.1, h1.2.1])
    simp only [List.map_cons, List.sum_cons, Q] at ih ⊢
    omega

theorem zeros_of_ab {c : List ℕ} {n : ℕ} (h : c.map ab = List.replicate n 0) :
    c = List.replicate n 0 := by
  rw [List.eq_replicate_iff] at h ⊢
  refine ⟨by simpa using h.1, fun x hx => ab_zero.1 (h.2 _ (List.mem_map_of_mem hx))⟩

theorem range'_split (s m n : ℕ) :
    List.range' s (m + n) = List.range' s m ++ List.range' (s + m) n := by
  rw [List.range'_append_1]

theorem rho_abs {a : ℤ} (ha : 0 < a) (x : ℤ) : (rho a x).map (|·|) = rho a |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; unfold rho
    split_ifs <;> simp <;> omega
  · rw [abs_of_nonpos h, rho_neg ha]
    unfold rho
    split_ifs <;> simp <;> first | omega | (rw [abs_of_nonpos (by omega)]; try omega)

theorem end_facts {A k : ℕ} (hA : 1 ≤ A) {t : List ℤ}
    (ht : t.map (|·|) = srt (A + 13 + (k + 1))) :
    isGoal (word A t) = true ∧ Q (t.map (code A)) = 24 ∧
      (del A t).map (|·|) = srt (A + 1 + (k + 1)) := by
  have ha : (0 : ℤ) < A := by omega
  have hc : (t.map (code A)).map ab = List.replicate A 0 ++
      (List.range' 1 13 ++ List.replicate (k + 1) 0) := by
    have e1 : (t.map (code A)).map ab = (t.map (|·|)).map (code A) := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun x _ => ab_code ha x
    rw [e1, ht, srt, add_assoc, range'_split, range'_split, List.map_append, List.map_append,
      List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · rw [List.eq_replicate_iff]
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [List.mem_range'_1] at hx
      simp only [Function.comp]
      unfold code; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    · rw [List.range'_eq_map_range, List.map_map, List.range'_eq_map_range]
      apply List.map_congr_left
      intro x hx
      rw [List.mem_range] at hx
      simp only [Function.comp]
      unfold code; rw [ite_eq_left (by push_cast; omega)]; push_cast; omega
    · rw [List.eq_replicate_iff]
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [List.mem_range'_1] at hx
      simp only [Function.comp]
      unfold code; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, A = n + 1 := ⟨A - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [isGoal, word, pack_ab, hc, (sandwich (x := 1) (y := 13) rfl rfl (by decide) (by decide)).1]
    decide +kernel
  · have hle : ∀ x ∈ t.map (code ((n + 1 : ℕ) : ℤ)), x ≤ 26 := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact code_lt
    generalize t.map (code ((n + 1 : ℕ) : ℤ)) = c at hc hle
    obtain ⟨c1, c', rfl, g1, g'⟩ := List.map_eq_append_iff.1 hc
    obtain ⟨c2, c3, rfl, g2, g3⟩ := List.map_eq_append_iff.1 g'
    have g1 := zeros_of_ab g1
    have g3 := zeros_of_ab g3
    have hlen : c2.length = 13 := by have := congrArg List.length g2; simpa using this
    obtain ⟨h, hh⟩ : ∃ h, c2.head? = some h := by
      cases c2 with
      | nil => simp at hlen
      | cons x _ => exact ⟨x, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, c2.getLast? = some l := by
      cases k : c2.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at k; rw [k] at hlen; simp at hlen
      | some l => exact ⟨l, rfl⟩
    have hle2 : ∀ x ∈ c2, x ≤ 26 := fun x hx => hle x (by simp [hx])
    have a1 : ab h = 1 := by
      have := congrArg List.head? g2
      rw [List.head?_map, hh] at this; simpa [List.range'] using this
    have a2 : ab l = 13 := by
      have := congrArg List.getLast? g2
      rw [List.getLast?_map, hl] at this; simpa [List.range'] using this
    have q := Q_chain c2 1 (by rw [hlen]; exact g2) le_rfl (by omega) hle2 h l hh hl
    rw [g2, show ((List.range' 1 13).map both).sum = 24 by decide +kernel] at q
    have k1 : ∀ h ≤ 26, ab h = 1 → pot 0 h = own h := by decide +kernel
    have k2 : ∀ l ≤ 26, ab l = 13 → pot l 0 = own (ng l) := by decide +kernel
    have k1 := k1 h (hle2 h (List.mem_of_mem_head? hh)) a1
    have k2 := k2 l (hle2 l (List.mem_of_getLast? hl)) a2
    rw [g1, g3, (sandwich hh hl (by rintro rfl; simp [ab] at a1)
      (by rintro rfl; simp [ab] at a2)).2]
    omega
  · generalize n + 1 = A at *
    have e1 : (del A t).map (|·|) = del A (t.map (|·|)) := by
      rw [del, del, List.map_filterMap, List.filterMap_map]
      exact List.filterMap_congr fun x _ => rho_abs ha x
    rw [e1, ht, srt, srt, show A + 13 + (k + 1) = (A + 1) + (12 + (k + 1)) by omega,
      range'_split 1 (A + 1) (12 + (k + 1)), range'_split _ 12 (k + 1),
      range'_split 1 (A + 1) (k + 1), List.map_append, List.map_append, List.map_append, del_append,
      del_append]
    congr 1
    · rw [del, List.filterMap_map, List.filterMap_congr (g := fun x : ℕ => some (x : ℤ)) ?_,
        List.filterMap_eq_map']
      intro x hx
      rw [List.mem_range'_1] at hx
      simp only [Function.comp]
      unfold rho; rw [ite_eq_left (by omega)]
    · have : del (A : ℤ) ((List.range' (1 + (A + 1)) 12).map (fun k : ℕ => (k : ℤ))) = [] := by
        rw [del, List.filterMap_map, List.filterMap_eq_nil_iff]
        intro x hx
        rw [List.mem_range'_1] at hx
        simp only [Function.comp]
        unfold rho; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this, List.nil_append, del, List.range'_eq_map_range, List.map_map, List.filterMap_map,
        List.range'_eq_map_range, List.map_map,
        List.filterMap_congr (g := fun x : ℕ => some (((1 + (A + 1) + x : ℕ)) : ℤ)) ?_,
        List.filterMap_eq_map']
      · rfl
      · intro x _
        simp only [Function.comp]
        unfold rho; rw [ite_eq_right (by push_cast; omega), ite_eq_left (by push_cast; omega)]
        congr 1; push_cast; omega

/-- the lower bound for signed stacks standing on a plate -/
theorem lower_signed (m : ℕ) : ∀ {L : ℕ} {t : List ℤ} {c : ℕ → ℕ}, Hist L (start m) t c →
    t.map (|·|) = srt (12 * m + 3) → 13 * m ≤ L := by
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro L t c h ht
    have hend : ∀ i ∈ Finset.range (m + 1), isGoal (word (base i) t) = true ∧
        Q (t.map (code (base i))) = 24 ∧ (del (base i) t).map (|·|) = srt (12 * m + 3) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have := end_facts (A := 1 + 12 * i) (k := 12 * m - 12 * i) (by omega) (t := t)
        (by rw [ht]; congr 1; omega)
      have e : ((1 + 12 * i : ℕ) : ℤ) = base i := by unfold base; push_cast; rfl
      rw [e, show 1 + 12 * i + 1 + (12 * m - 12 * i + 1) = 12 * m + 3 by omega] at this
      exact this
    by_cases hc : ∃ i ∈ Finset.range (m + 1), c i ≤ 1
    · obtain ⟨i, hi, hci⟩ := hc
      obtain ⟨g1, _, g3⟩ := hend i hi
      rw [Finset.mem_range] at hi
      obtain ⟨s1, _, s3⟩ := start_facts hi
      obtain ⟨e, he, w1, w2, w3, w4⟩ : ∃ e ∈ live, e.word = startWord ∧ e.charge = 0 ∧
          e.level = 0 ∧ e.outer = true := by decide +kernel
      have hz : rho (base i) (12 * ((m + 1 : ℕ) : ℤ) + 3) ≠ none := by
        unfold rho base
        rw [ite_eq_right (by push_cast; omega), ite_eq_left (by push_cast; omega)]; simp
      obtain ⟨_, L', c', r1, r2⟩ := live_hist h hz
        (by rw [start, List.getLast?_cons, tl_last]; simp; omega) g1 e he (by rw [s1, w1])
        (by omega) (start m) (by rw [w4, ite_eq_left rfl, s3]; rfl)
      have := ih r1 g3
      omega
    · push Not at hc
      have h1 := account (m + 1) h
      have h2 : ∑ i ∈ Finset.range (m + 1), QS i t = ∑ i ∈ Finset.range (m + 1), 24 :=
        Finset.sum_congr rfl fun i hi => (hend i hi).2.1
      have h3 : ∑ i ∈ Finset.range (m + 1), QS i (start (m + 1)) = 0 :=
        Finset.sum_eq_zero fun i hi => (start_facts (Finset.mem_range.1 hi)).2.1
      have h4 : ∑ i ∈ Finset.range (m + 1), 2 ≤ ∑ i ∈ Finset.range (m + 1), c i :=
        Finset.sum_le_sum fun i hi => hc i hi
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2 h4
      omega

end Pancake.Lower
