import PancakeBounds.RowLoss

/-!
# How many contacts a row with many links can lose

A row with several links may work in neither direction. Then it can be cut into shorter rows. This loses one
contact at each place where it is cut, and a link between two different parts no longer counts. The linked slots
are `in` for the first visits and `out` for the later ones (`Arms`); this is how links lie when the sides are
chosen by the "outward rule".

* `split_half`: a row with `k` links can be cut at `k / 2` or fewer places so that all parts work.
* `split_third`: `k / 3` if all links have span three or more and no cut has two links.

These are statements about one row by itself. That a link between two parts really no longer counts on the stack,
when the parts are carried out one after the other, is not proved here.
-/

namespace Pancake.Rows
variable {ι : Type*}

/-- the linked slots are `in` up to some visit and `out` from there on -/
def Arms (e : ι → Bool) (vs : List ι) : Prop := vs.Pairwise fun x y => e x = true → e y = true
/-- a link is given by its two cuts; `e` names the linked slot of a cut -/
def slots (e : ι → Bool) (l : List (ι × ι)) : List (Slot ι × Slot ι) :=
  l.map fun p => ((p.1, e p.1), (p.2, e p.2))
/-- `x` and `y` are at least three visits apart -/
def Apart (vs : List ι) (x y : ι) : Prop :=
  ∀ P M S, vs = P ++ x :: (M ++ y :: S) ∨ vs = P ++ y :: (M ++ x :: S) → 2 ≤ M.length

theorem Apart.symm {vs : List ι} {x y : ι} (h : Apart vs x y) : Apart vs y x := fun P M S g => h P M S g.symm
theorem Apart.part {P s S : List ι} {x y : ι} (h : Apart (P ++ s ++ S) x y) : Apart s x y := by
  rintro P' M S' (rfl | rfl)
  · exact h (P ++ P') M (S' ++ S) (Or.inl (by simp))
  · exact h (P ++ P') M (S' ++ S) (Or.inr (by simp))
theorem Arms.part {e : ι → Bool} {P s S : List ι} (h : Arms e (P ++ s ++ S)) : Arms e s :=
  ((List.pairwise_append.1 (List.pairwise_append.1 h).1).2).1

theorem Good.congr {l l' : List (Slot ι × Slot ι)} {vs : List ι} (h : Good l vs)
    (hl : ∀ p ∈ l', p ∈ l ∨ p.swap ∈ l) : Good l' vs := by
  rcases h with ⟨L, h1, h2⟩ | ⟨L, h1, h2⟩
  · refine Or.inl ⟨L, h1, fun p hp => ?_⟩
    rcases hl p hp with h | h
    · exact h2 p h
    · exact (h2 _ h).symm
  · refine Or.inr ⟨L, h1, fun p hp => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    rcases hl q hq with h | h
    · exact h2 _ (List.mem_map_of_mem h)
    · exact (h2 _ (List.mem_map_of_mem h)).symm

/-! ### One link, two long links -/

theorem good_none (vs : List ι) : Good [] vs := Or.inl ⟨_, run_ups vs, by simp⟩

theorem good_one {e : ι → Bool} {vs : List ι} (he : Arms e vs) {x y : ι} (hx : x ∈ vs) (hy : y ∈ vs)
    (hxy : x ≠ y) : Good (slots e [(x, y)]) vs := by
  have key : ¬ IsContact vs (x, e x) (y, e y) := by
    have no : ∀ A (u v : ι) B, vs = A ++ u :: v :: B → e u = true → e v = false → False := by
      rintro A u v B rfl h1 h2
      have := (List.pairwise_cons.1 (List.pairwise_append.1 he).2.1).1 v (by simp) h1
      simp [h2] at this
    rintro ⟨A, u, v, B, h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨rfl, g1⟩ := Prod.mk.inj h1; obtain ⟨rfl, g2⟩ := Prod.mk.inj h2
      exact no A _ _ B h g1 g2
    · obtain ⟨rfl, g1⟩ := Prod.mk.inj h1; obtain ⟨rfl, g2⟩ := Prod.mk.inj h2
      exact no A _ _ B h g1 g2
  rcases row_works vs (x, e x) (y, e y) hx hy hxy key with ⟨L, h1, h2⟩ | ⟨L, h1, h2⟩
  · exact Or.inl ⟨L, h1, by simpa [slots] using h2⟩
  · exact Or.inr ⟨L, h1, by simpa [slots] using h2⟩

theorem core {e : ι → Bool} {A P Q R S : List ι} {a b c d : ι}
    (he : Arms e (A ++ (a :: (P ++ b :: (Q ++ c :: (R ++ [d]))) ++ S))) {m : ℕ} (hm : m < 3)
    (hl : Long m P.length Q.length R.length) :
    Good (slots e [(four a b c d (ends m).1.1, four a b c d (ends m).1.2),
      (four a b c d (ends m).2.1, four a b c d (ends m).2.2)])
      (A ++ (a :: (P ++ b :: (Q ++ c :: (R ++ [d]))) ++ S)) := by
  have he' : Arms e (a :: (P ++ b :: (Q ++ c :: (R ++ [d])))) := by
    rw [← List.append_assoc] at he; exact he.part
  simp only [Arms, List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at he'
  have h1 : e a = true → e b = true := he'.1 b (by simp)
  have h2 : e b = true → e c = true := he'.2.2.1.1 c (by simp)
  have h3 : e c = true → e d = true := he'.2.2.1.2.2.1.1 d (by simp)
  obtain ⟨h, hh, h0⟩ : ∃ h < 5, decide (h ≤ 0) = e a ∧ decide (h ≤ 1) = e b ∧ decide (h ≤ 2) = e c ∧
      decide (h ≤ 3) = e d := by
    cases ha : e a
    · cases hb : e b
      · cases hc : e c
        · cases hd : e d
          · exact ⟨4, by simp⟩
          · exact ⟨3, by simp⟩
        · exact ⟨2, by simp [h3 hc]⟩
      · exact ⟨1, by simp [h2 hb, h3 (h2 hb)]⟩
    · exact ⟨0, by simp [h1 ha, h2 (h1 ha), h3 (h2 (h1 ha))]⟩
  have := (four_good a b c d P Q R hm hh hl).ext A S
  have hm' : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hm' with rfl | rfl | rfl <;>
    simpa only [links, slots, ends, four, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, List.map_cons, List.map_nil] using this

theorem first_of (p : ι → Prop) : ∀ vs : List ι, (∃ x ∈ vs, p x) →
    ∃ P u R, vs = P ++ u :: R ∧ p u ∧ ∀ v ∈ P, ¬ p v
  | [], h => by simp at h
  | v :: vs, h => by
    by_cases hv : p v
    · exact ⟨[], v, vs, rfl, hv, by simp⟩
    · obtain ⟨P, u, R, rfl, h1, h2⟩ := first_of p vs (by
        obtain ⟨x, hx, h⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd h hv
        · exact ⟨x, hx, h⟩)
      exact ⟨v :: P, u, R, rfl, h1, by simpa using ⟨hv, h2⟩⟩

/-- what is not the first one comes later -/
theorem later {P R : List ι} {u x : ι} (p : ι → Prop) (h : ∀ v ∈ P, ¬ p v) (hx : x ∈ P ++ u :: R) (hp : p x)
    (hu : x ≠ u) : x ∈ R := by
  rcases List.mem_append.1 hx with hx | hx
  · exact absurd hp (h x hx)
  · exact (List.mem_cons.1 hx).resolve_left hu

/-- two links; `x` comes first -/
theorem two_first {e : ι → Bool} {A T : List ι} {x y z w : ι} (he : Arms e (A ++ x :: T)) (hy : y ∈ T)
    (hz : z ∈ T) (hw : w ∈ T) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h1 : Apart (A ++ x :: T) x y) (h2 : Apart (A ++ x :: T) z w) :
    Good (slots e [(x, y), (z, w)]) (A ++ x :: T) := by
  -- the case in which `z` comes before `w`
  have key : ∀ z w, z ∈ T → w ∈ T → y ≠ z → y ≠ w → Apart (A ++ x :: T) z w →
      (∃ U V W, T = U ++ z :: (V ++ w :: W)) → Good (slots e [(x, y), (z, w)]) (A ++ x :: T) := by
    rintro z w - - hyz hyw h2 ⟨U, V, W, rfl⟩
    have hy' : y ∈ U ∨ y ∈ V ∨ y ∈ W := by simpa [hyz, hyw] using hy
    rcases hy' with hy' | hy' | hy'
    · obtain ⟨U1, U2, rfl⟩ := List.append_of_mem hy'
      have a1 := h1 A U1 (U2 ++ z :: (V ++ w :: W)) (Or.inl (by simp))
      have a2 := h2 (A ++ x :: (U1 ++ y :: U2)) V W (Or.inl (by simp))
      have := core (e := e) (A := A) (a := x) (P := U1) (b := y) (Q := U2) (c := z) (R := V) (d := w) (S := W)
        (by simpa using he) (m := 0) (by omega) (by simp only [Long, ends, place]; omega)
      simpa [ends, four] using this
    · obtain ⟨V1, V2, rfl⟩ := List.append_of_mem hy'
      have a1 := h1 A (U ++ z :: V1) (V2 ++ w :: W) (Or.inl (by simp))
      have a2 := h2 (A ++ x :: U) (V1 ++ y :: V2) W (Or.inl (by simp))
      simp only [List.length_append, List.length_cons] at a1 a2
      have := core (e := e) (A := A) (a := x) (P := U) (b := z) (Q := V1) (c := y) (R := V2) (d := w) (S := W)
        (by simpa using he) (m := 1) (by omega) (by simp only [Long, ends, place]; omega)
      simpa [ends, four] using this
    · obtain ⟨W1, W2, rfl⟩ := List.append_of_mem hy'
      have a2 := h2 (A ++ x :: U) V (W1 ++ y :: W2) (Or.inl (by simp))
      have := core (e := e) (A := A) (a := x) (P := U) (b := z) (Q := V) (c := w) (R := W1) (d := y) (S := W2)
        (by simpa using he) (m := 2) (by omega) (by simp only [Long, ends, place]; omega)
      simpa [ends, four] using this
  obtain ⟨U, u, R, rfl, hu, hU⟩ := first_of (fun v => v = z ∨ v = w) T ⟨z, hz, Or.inl rfl⟩
  rcases hu with rfl | rfl
  · obtain ⟨V, W, rfl⟩ := List.append_of_mem (later _ hU hw (Or.inr rfl) hzw.symm)
    exact key _ w hz hw hyz hyw h2 ⟨U, V, W, rfl⟩
  · obtain ⟨V, W, rfl⟩ := List.append_of_mem (later _ hU hz (Or.inl rfl) hzw)
    refine (key _ z hw hz hyw hyz h2.symm ⟨U, V, W, rfl⟩).congr fun p hp => ?_
    simp only [slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [slots]

/-- **Two links of span three or more on four different cuts never block a row**, if the linked slots are `in`
up to some visit and `out` from there on (`Arms`). Without `Arms` they can. -/
theorem two_far {e : ι → Bool} {vs : List ι} (he : Arms e vs) {x y z w : ι} (hx : x ∈ vs) (hy : y ∈ vs)
    (hz : z ∈ vs) (hw : w ∈ vs) (hxy : x ≠ y) (hzw : z ≠ w) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (h1 : Apart vs x y) (h2 : Apart vs z w) : Good (slots e [(x, y), (z, w)]) vs := by
  obtain ⟨A, u, T, rfl, hu, hA⟩ :=
    first_of (fun v => v = x ∨ v = y ∨ v = z ∨ v = w) vs ⟨x, hx, Or.inl rfl⟩
  have l : ∀ {v}, v ∈ A ++ u :: T → (v = x ∨ v = y ∨ v = z ∨ v = w) → v ≠ u → v ∈ T :=
    fun h1 h2 h3 => later _ hA h1 h2 h3
  rcases hu with rfl | rfl | rfl | rfl
  · exact two_first he (l hy (by simp) hxy.symm) (l hz (by simp) hxz.symm) (l hw (by simp) hxw.symm)
      hyz hyw hzw h1 h2
  · refine (two_first he (l hx (by simp) hxy) (l hz (by simp) hyz.symm) (l hw (by simp) hyw.symm)
      hxz hxw hzw h1.symm h2).congr fun p hp => ?_
    simp only [slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [slots]
  · refine (two_first he (l hw (by simp) hzw.symm) (l hx (by simp) hxz) (l hy (by simp) hyz)
      hxw.symm hyw.symm hxy h2 h1).congr fun p hp => ?_
    simp only [slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [slots]
  · refine (two_first he (l hz (by simp) hzw) (l hx (by simp) hxw) (l hy (by simp) hyw)
      hxz.symm hyz.symm hxy h2.symm h1).congr fun p hp => ?_
    simp only [slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [slots]

/-! ### Cutting a row -/

variable [DecidableEq ι]

/-- both cuts of the link lie in `s` -/
def inside (s : List ι) (p : ι × ι) : Bool := decide (p.1 ∈ s) && decide (p.2 ∈ s)

theorem cutpoint (l : List (ι × ι)) (j : ℕ) : ∀ (R P : List ι), l.countP (inside P) ≤ j →
    j < l.countP (inside (P ++ R)) →
    ∃ Q v S, P ++ R = Q ++ v :: S ∧ l.countP (inside Q) ≤ j ∧ j < l.countP (inside (Q ++ [v]))
  | [], P, h1, h2 => by rw [List.append_nil] at h2; omega
  | r :: R, P, h1, h2 => by
    by_cases h : l.countP (inside (P ++ [r])) ≤ j
    · obtain ⟨Q, v, S, h3, h4⟩ := cutpoint l j R (P ++ [r]) h (by simpa using h2)
      exact ⟨Q, v, S, by simpa using h3, h4⟩
    · exact ⟨P, r, R, rfl, h1, by omega⟩

theorem count_add {κ : Type*} (p q r : κ → Bool) (l : List κ) (h1 : ∀ x ∈ l, p x = true → r x = true)
    (h2 : ∀ x ∈ l, q x = true → r x = true) (h3 : ∀ x ∈ l, p x = true → q x = true → False) :
    l.countP p + l.countP q ≤ l.countP r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun y hy => h1 y (.tail _ hy)) (fun y hy => h2 y (.tail _ hy)) (fun y hy => h3 y (.tail _ hy))
    have a := h1 x (by simp); have b := h2 x (by simp); have c := h3 x (by simp)
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp [hp, hq, hr] at a b c ⊢ <;> omega

/-- if every stretch with at most `j` links is fine, the row can be cut into fine stretches at one place for
every `j + 1` links -/
theorem cut_row (l : List (ι × ι)) (hne : ∀ p ∈ l, p.1 ≠ p.2) (j : ℕ) (Ok : List ι → Prop) (vs : List ι)
    (hn : vs.Nodup) (ok : ∀ P s S, vs = P ++ s ++ S → l.countP (inside s) ≤ j → Ok s) :
    ∃ s rest, (s :: rest).flatten = vs ∧ (∀ t ∈ s :: rest, Ok t) ∧
      (j + 1) * rest.length ≤ l.countP (inside vs) := by
  induction hk : vs.length using Nat.strong_induction_on generalizing vs with
  | _ k ih =>
  subst hk
  by_cases h : l.countP (inside vs) ≤ j
  · exact ⟨vs, [], by simp, by simpa using ok [] vs [] (by simp) h, by simp⟩
  · have h0 : l.countP (inside []) ≤ j := by
      rw [List.countP_eq_zero.2 (by simp [inside])]; omega
    obtain ⟨Q, v, S, h1, h2, h3⟩ := cutpoint l j vs [] h0 (by simpa using h)
    rw [List.nil_append] at h1
    subst h1
    have hQ : Q ≠ [] := by
      rintro rfl
      rw [List.countP_eq_zero.2 (by
        intro p hp h
        simp only [inside, List.nil_append, List.mem_singleton, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hne p hp (h.1.trans h.2.symm))] at h3
      omega
    have hQ' := List.length_pos_iff.2 hQ
    obtain ⟨s, rest, g1, g2, g3⟩ := ih (v :: S).length (by simp; omega) (v :: S)
      (List.nodup_append.1 hn).2.1 (fun P s T h => ok (Q ++ P) s T (by rw [h]; simp)) rfl
    refine ⟨Q, s :: rest, by rw [List.flatten_cons, g1], ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ok [] _ (v :: S) (by simp) h2
      · exact g2 t ht
    · have := count_add (inside (Q ++ [v])) (inside (v :: S)) (inside (Q ++ v :: S)) l
        (fun p _ h => by
          simp only [inside, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
            decide_eq_true_eq] at h ⊢
          tauto)
        (fun p _ h => by
          simp only [inside, List.mem_append, List.mem_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          tauto)
        (fun p hp h h' => by
          have hd := (List.nodup_append.1 hn).2.2
          have one : ∀ x, x ∈ Q ++ [v] → x ∈ v :: S → x = v := fun x a b => by
            rcases List.mem_append.1 a with a | a
            · exact absurd rfl (hd x a x b)
            · simpa using a
          simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at h h'
          exact hne p hp ((one _ h.1 h'.1).trans (one _ h.2 h'.2).symm))
      rw [List.length_cons, Nat.mul_succ]; omega

/-- **A row with `k` links, whose linked slots lie as in `Arms`, can be cut at `k / 2` or fewer places so that every
part works.** The row `vs` is the parts `s :: rest` one after the other; each part, taken by itself, works in one
of the two directions with all the links inside it. -/
theorem split_half (e : ι → Bool) (vs : List ι) (hn : vs.Nodup) (he : Arms e vs) (l : List (ι × ι))
    (hne : ∀ p ∈ l, p.1 ≠ p.2) :
    ∃ s rest, (s :: rest).flatten = vs ∧ (∀ t ∈ s :: rest, Good (slots e (l.filter (inside t))) t) ∧
      2 * rest.length ≤ l.length := by
  obtain ⟨s, rest, h1, h2, h3⟩ := cut_row l hne 1 (fun t => Good (slots e (l.filter (inside t))) t) vs hn (by
    rintro P t S rfl hc
    rw [List.countP_eq_length_filter] at hc
    match hf : l.filter (inside t), hc with
    | [], _ => exact good_none t
    | [p], _ =>
      have hp : p ∈ l.filter (inside t) := by simp [hf]
      rw [List.mem_filter] at hp
      simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact good_one he.part hp.2.1 hp.2.2 (hne p hp.1)
    | _ :: _ :: _, hc => simp at hc)
  exact ⟨s, rest, h1, h2, h3.trans List.countP_le_length⟩

/-- **The same with `k / 3` places, if all links have span three or more and no cut has two links.** -/
theorem split_third (e : ι → Bool) (vs : List ι) (hn : vs.Nodup) (he : Arms e vs) (l : List (ι × ι))
    (hne : ∀ p ∈ l, p.1 ≠ p.2)
    (hd : l.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (far : ∀ p ∈ l, Apart vs p.1 p.2) :
    ∃ s rest, (s :: rest).flatten = vs ∧ (∀ t ∈ s :: rest, Good (slots e (l.filter (inside t))) t) ∧
      3 * rest.length ≤ l.length := by
  obtain ⟨s, rest, h1, h2, h3⟩ := cut_row l hne 2 (fun t => Good (slots e (l.filter (inside t))) t) vs hn (by
    rintro P t S rfl hc
    rw [List.countP_eq_length_filter] at hc
    have hm : ∀ p, p ∈ l.filter (inside t) → p ∈ l ∧ p.1 ∈ t ∧ p.2 ∈ t := fun p hp => by
      rw [List.mem_filter] at hp
      simpa only [inside, Bool.and_eq_true, decide_eq_true_eq] using hp
    match hf : l.filter (inside t), hc with
    | [], _ => exact good_none t
    | [p], _ =>
      obtain ⟨a, b, c⟩ := hm p (by simp [hf])
      exact good_one he.part b c (hne p a)
    | [p, q], _ =>
      obtain ⟨a, b, c⟩ := hm p (by simp [hf])
      obtain ⟨a', b', c'⟩ := hm q (by simp [hf])
      have hd' := hd.sublist (List.filter_sublist (p := inside t))
      rw [hf] at hd'
      obtain ⟨d1, d2, d3, d4⟩ := (List.pairwise_cons.1 hd').1 q (by simp)
      exact two_far he.part b c b' c' (hne p a) (hne q a') d1 d2 d3 d4 (far p a).part (far q a').part
    | _ :: _ :: _ :: _, hc => simp at hc)
  exact ⟨s, rest, h1, h2, h3.trans List.countP_le_length⟩

end Pancake.Rows
#print axioms Pancake.Rows.split_half
#print axioms Pancake.Rows.split_third
