import PancakeBounds.LowerGraph

/-!
# From stacks to words

`pack` joins neighbouring outside pancakes to one label `0`. A flip of a stack becomes a flip of the
packed word, where a run of outside pancakes may be cut in two.
-/

namespace Pancake.Lower

/-- turn a word upside down -/
def rw' (p : List ℕ) : List ℕ := (p.map ng).reverse

@[simp] theorem ng_zero : ng 0 = 0 := rfl
theorem ng_eq {x : ℕ} : ng x = if x = 0 then 0 else if x ≤ 13 then x + 13 else x - 13 := by
  unfold ng
  by_cases h : x = 0
  · subst h; rfl
  · have : Nat.beq x 0 = false := by
      rw [Bool.eq_false_iff]; intro g; exact h (Nat.eq_of_beq_eq_true g)
    rw [this, Bool.cond_false, ite_eq_right h]
    by_cases g : x ≤ 13
    · rw [Nat.ble_eq_true_of_le g, ite_eq_left g]; rfl
    · have : Nat.ble x 13 = false := by
        rw [Bool.eq_false_iff]; intro h; exact g (Nat.le_of_ble_eq_true h)
      rw [this, ite_eq_right g]; rfl
theorem ng_eq_zero' {x : ℕ} : ng x = 0 ↔ x = 0 := by
  constructor
  · intro h; rw [ng_eq] at h; split_ifs at h <;> omega
  · rintro rfl; rfl

@[simp] theorem rw'_nil : rw' [] = [] := rfl
theorem rw'_cons (x : ℕ) (p : List ℕ) : rw' (x :: p) = rw' p ++ [ng x] := by simp [rw']
theorem rw'_append (p q : List ℕ) : rw' (p ++ q) = rw' q ++ rw' p := by simp [rw']
theorem rw'_ne {p : List ℕ} : rw' p ≠ [] ↔ p ≠ [] := by simp [rw']

/-- join neighbouring zeros -/
def pack : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = 0 ∧ xs.head? = some 0 then pack xs else x :: pack xs

theorem pack_head? (p : List ℕ) : (pack p).head? = p.head? := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [pack]; split_ifs with h
    · rw [ih, h.2, h.1]; rfl
    · rfl
theorem pack_ne {p : List ℕ} : pack p ≠ [] ↔ p ≠ [] := by
  have := pack_head? p
  cases p with
  | nil => simp [pack]
  | cons x xs =>
    cases e : pack (x :: xs) with
    | nil => rw [e] at this; simp at this
    | cons y t => simp
theorem pack_cons_tail (q : List ℕ) (h : q.head? = some 0) : pack q = 0 :: (pack q).tail := by
  have := pack_head? q
  rw [h] at this
  cases e : pack q with
  | nil => rw [e] at this; simp at this
  | cons y t => rw [e] at this; simp at this; simp [this]

theorem pack_append (p q : List ℕ) : pack (p ++ q) =
    if p.getLast? = some 0 ∧ q.head? = some 0 then pack p ++ (pack q).tail
    else pack p ++ pack q := by
  induction p with
  | nil => simp [pack]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append, pack, List.getLast?_singleton, List.head?_nil,
        Option.some.injEq, reduceCtorEq, and_false, ite_false]
      by_cases h : x = 0 ∧ q.head? = some 0
      · rw [ite_eq_left h, ite_eq_left h, h.1]; exact pack_cons_tail q h.2
      · rw [ite_eq_right h, ite_eq_right h]
    | cons y t =>
      rw [List.cons_append, pack, ih, List.getLast?_cons_cons]
      have : ((y :: t) ++ q).head? = (y :: t).head? := rfl
      rw [this]
      conv_rhs => rw [pack]
      split_ifs <;> simp

theorem pack_append_clean {p q : List ℕ} (h : ¬ (p.getLast? = some 0 ∧ q.head? = some 0)) :
    pack (p ++ q) = pack p ++ pack q := by rw [pack_append, ite_eq_right h]

theorem rw'_getLast? (p : List ℕ) : (rw' p).getLast? = p.head?.map ng := by
  cases p <;> simp [rw']
theorem rw'_head? (p : List ℕ) : (rw' p).head? = p.getLast?.map ng := by
  simp [rw']

theorem pack_rw' (p : List ℕ) : pack (rw' p) = rw' (pack p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [rw'_cons, pack_append, ih, rw'_getLast?]
    have h1 : pack [ng x] = [ng x] := by simp [pack]
    have h2 : xs.head?.map ng = some 0 ↔ xs.head? = some 0 := by
      cases xs.head? <;> simp [ng_eq_zero']
    have h3 : [ng x].head? = some 0 ↔ x = 0 := by simp [ng_eq_zero']
    simp only [h2, h3]
    rw [h1, pack]
    by_cases h : x = 0 ∧ xs.head? = some 0
    · rw [ite_eq_left h.symm, ite_eq_left h]; simp
    · rw [ite_eq_right (fun g => h g.symm), ite_eq_right h, rw'_cons]

theorem mem_pack {x : ℕ} {p : List ℕ} : x ∈ pack p ↔ x ∈ p := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    rw [pack]; split_ifs with h
    · rw [ih, List.mem_cons]
      refine ⟨Or.inr, fun g => g.elim (fun e => ?_) id⟩
      rw [e, h.1]; exact List.mem_of_mem_head? h.2
    · rw [List.mem_cons, List.mem_cons, ih]

theorem pack_len_append (p q : List ℕ) : (pack q).length ≤ (pack (p ++ q)).length := by
  rw [pack_append]
  split_ifs with h
  · have : p ≠ [] := by rintro rfl; simp at h
    have h1 := List.length_pos_iff.2 (pack_ne.2 this)
    simp only [List.length_append, List.length_tail]; omega
  · simp

/-- if extending a stack on top does not lengthen its word, only outside pancakes were added -/
theorem pack_len_eq {p q : List ℕ} (h : (pack (p ++ q)).length ≤ (pack q).length) :
    p = [] ∨ (p.getLast? = some 0 ∧ q.head? = some 0) := by
  by_contra hc
  push Not at hc
  rw [pack_append, ite_eq_right (fun g => hc.2 g.1 g.2)] at h
  have := List.length_pos_iff.2 (pack_ne.2 hc.1)
  rw [List.length_append] at h; omega

/-- a cut of the packed word comes from a cut of the word -/
theorem split_lift : ∀ (q u v : List ℕ), pack q = u ++ v →
    ∃ a b, q = a ++ b ∧ pack a = u ∧ pack b = v
  | q, [], v, h => ⟨[], q, rfl, rfl, h⟩
  | [], c :: u, v, h => by simp [pack] at h
  | x :: xs, c :: u, v, h => by
    rw [pack] at h
    split_ifs at h with g
    · obtain ⟨a, b, e, ha, hb⟩ := split_lift xs (c :: u) v h
      have hne : a ≠ [] := by rintro rfl; simp [pack] at ha
      refine ⟨x :: a, b, by rw [e]; rfl, ?_, hb⟩
      rw [pack, ite_eq_left, ha]
      refine ⟨g.1, ?_⟩
      have := g.2
      rwa [e, List.head?_append_of_ne_nil _ hne] at this
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨a, b, e, ha, hb⟩ := split_lift xs u v h.2
      refine ⟨x :: a, b, by rw [e]; rfl, ?_, hb⟩
      rw [pack, ite_eq_right, ha, h.1]
      rintro ⟨g1, g2⟩
      refine g ⟨g1, ?_⟩
      cases a with
      | nil => simp at g2
      | cons y t => rw [e]; simpa using g2

/-! ### the scan covers every flip -/

theorem scan_clean {f : Test} {t d : ℕ} : ∀ (u rp : List ℕ) (y : ℕ) (v : List ℕ),
    scan f t d rp (u ++ y :: v) = true → ∀ z zs, rw' u ++ rp = z :: zs →
      one f t d (ng z) y (z :: zs) (y :: v) false = true
  | [], rp, y, v, h, z, zs, e => by
    simp only [rw'_nil, List.nil_append] at e
    subst e
    simp only [List.nil_append, scan, Bool.and_eq_true] at h
    exact h.1.1
  | a :: u, rp, y, v, h, z, zs, e => by
    simp only [List.cons_append, scan, Bool.and_eq_true] at h
    exact scan_clean u (ng a :: rp) y v h.2 z zs (by rw [← e, rw'_cons]; simp)

theorem scan_double {f : Test} {t d : ℕ} : ∀ (u rp : List ℕ) (v : List ℕ),
    scan f t d rp (u ++ 0 :: v) = true →
      one f t d 0 0 (0 :: (rw' u ++ rp)) (0 :: v) true = true
  | [], rp, v, h => by
    simp only [List.nil_append, scan, Bool.and_eq_true] at h
    simpa using h.1.2
  | a :: u, rp, v, h => by
    simp only [List.cons_append, scan, Bool.and_eq_true] at h
    have := scan_double u (ng a :: rp) v h.2
    rw [rw'_cons]; simpa using this

theorem join_eq {t y : ℕ} {p q : List ℕ} (hp : p.head? = some t) (hq : q.head? = some y) :
    join t (rw' (pack p)) (pack q) = pack (rw' p ++ q) := by
  rw [pack_append, pack_rw', rw'_getLast?, hp, hq]
  have hq' := pack_head? q
  rw [hq] at hq'
  cases e : pack q with
  | nil => rw [e] at hq'; simp at hq'
  | cons c r =>
    rw [e] at hq'
    simp only [List.head?_cons, Option.some.injEq] at hq'
    subst hq'
    simp only [join, Option.map_some, Option.some.injEq, ng_eq_zero', List.tail_cons]
    by_cases h : t = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h]
      have : (Nat.beq t 0 && Nat.beq c 0) = false := by
        rw [Bool.eq_false_iff]; intro g
        simp only [Bool.and_eq_true, Nat.beq_eq] at g; exact h g
      rw [this]; rfl

/-- the flip of `p` on `q`, seen in the packed word, is one of the flips tested by `scanAll` -/
theorem scanAll_sound {f : Test} {d t x y : ℕ} {p q : List ℕ}
    (ht : p.head? = some t) (hx : p.getLast? = some x) (hy : q.head? = some y)
    (hng : ng (ng x) = x) (h : scanAll f (pack (p ++ q)) d = true)
    (hd : d + price t x y ≤ 1) :
    f (rw' (pack p)) (pack q) (Nat.beq x 0 && Nat.beq y 0) (pack (rw' p ++ q))
      (d + price t x y) = true := by
  have hw : (pack (p ++ q)).head? = some t := by
    rw [pack_head?]; cases p <;> simp_all
  have h' : scan f t d [] (pack (p ++ q)) = true := by
    cases e : pack (p ++ q) with
    | nil => rw [e] at hw; simp at hw
    | cons a r => rw [e] at hw h; simp at hw; subst hw; exact h
  have hq := pack_head? q
  rw [hy] at hq
  have hpr : (rw' (pack p)).head? = some (ng x) := by
    rw [← pack_rw', pack_head?, rw'_head?, hx]; rfl
  rw [← join_eq ht hy]
  have fin : ∀ c, one f t d x y (rw' (pack p)) (pack q) c = true →
      f (rw' (pack p)) (pack q) c (join t (rw' (pack p)) (pack q)) (d + price t x y) = true := by
    intro c hc
    rw [one] at hc
    simpa [Nat.ble_eq_true_of_le hd] using hc
  by_cases hc : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hc
    apply fin
    rw [pack_append, ite_eq_left ⟨hx, hy⟩] at h'
    have e1 := pack_cons_tail q hy
    -- the last label of `pack p` is `0`
    cases e : rw' (pack p) with
    | nil => rw [e] at hpr; simp at hpr
    | cons z zs =>
      rw [e] at hpr
      simp only [List.head?_cons, ng_zero, Option.some.injEq] at hpr
      subst hpr
      have e2 : pack p = rw' zs ++ [0] ∨ True := Or.inr trivial
      obtain ⟨u, hu⟩ : ∃ u, pack p = u ++ [0] := by
        have hl : (pack p).getLast? = some 0 := by
          have := congrArg List.head? e
          rw [rw'_head?] at this
          cases g : (pack p).getLast? with
          | none => rw [g] at this; simp at this
          | some w => rw [g] at this; simp [ng_eq_zero'] at this; rw [this]
        exact ⟨(pack p).dropLast, by
          have := List.dropLast_append_getLast? 0 (by rw [hl]; rfl : 0 ∈ (pack p).getLast?)
          exact this.symm⟩
      have hz : zs = rw' u := by
        rw [hu, rw'_append] at e; simpa [rw'] using e.symm
      rw [hu] at h'
      have := scan_double u [] (pack q).tail (by simpa using h')
      rw [e1, hz]; simpa using this
  · have hcf : (Nat.beq x 0 && Nat.beq y 0) = false := by
      rw [Bool.eq_false_iff]; intro g
      simp only [Bool.and_eq_true, Nat.beq_eq] at g; exact hc g
    rw [hcf]
    apply fin
    rw [pack_append, ite_eq_right (by rw [hx, hy]; simpa using hc)] at h'
    cases e : rw' (pack p) with
    | nil => rw [e] at hpr; simp at hpr
    | cons z zs =>
      cases e1 : pack q with
      | nil => rw [e1] at hq; simp at hq
      | cons c r =>
        rw [e1] at hq h'
        rw [e] at hpr
        simp only [List.head?_cons, Option.some.injEq] at hq hpr
        subst hq hpr
        have := scan_clean _ _ _ _ h' (ng x) zs (by rw [← e]; simp)
        rwa [hng] at this

end Pancake.Lower
