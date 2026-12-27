import Dense.RingLine
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Joining vertices by triples, step by step: each new triple meets three different classes, so the
number of classes falls by 2. -/

namespace Dense

set_option linter.unusedSectionVars false

open OddOrders CoreLoop
open Classical

universe u v

section
variable {V : Type v}

/-- Two classes become one. -/
def join (R : Setoid V) (p q : V) : Setoid V where
  r x y := R x y ∨ ((R x p ∨ R x q) ∧ (R y p ∨ R y q))
  iseqv := by
    refine ⟨fun x => Or.inl (R.refl x), ?_, ?_⟩
    · rintro x y (h | ⟨h1, h2⟩)
      exacts [Or.inl (R.symm h), Or.inr ⟨h2, h1⟩]
    · rintro x y z (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (R.trans h h')
      · exact Or.inr ⟨h1'.imp (R.trans h) (R.trans h), h2'⟩
      · exact Or.inr ⟨h1, h2.imp (R.trans (R.symm h')) (R.trans (R.symm h'))⟩
      · exact Or.inr ⟨h1, h2'⟩

lemma join_iff {R : Setoid V} {p q x y : V} :
    join R p q x y ↔ R x y ∨ ((R x p ∨ R x q) ∧ (R y p ∨ R y q)) := Iff.rfl

lemma join_card [Finite V] {R : Setoid V} {p q : V} (h : ¬ R p q) :
    Nat.card (Quotient (join R p q)) + 1 = Nat.card (Quotient R) := by
  let q' : Quotient R := Quotient.mk R q
  let f : {z : Quotient R // z ≠ q'} → Quotient (join R p q) := fun z =>
    Quotient.map' (s₁ := R) (s₂ := join R p q) id (fun _ _ h => Or.inl h) z.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨z, hz⟩ e
      induction x using Quotient.inductionOn with | _ x => ?_
      induction z using Quotient.inductionOn with | _ z => ?_
      have hx' : ¬ R x q := fun h => hx (Quotient.sound h)
      have hz' : ¬ R z q := fun h => hz (Quotient.sound h)
      have e' : join R p q x z := Quotient.exact e
      refine Subtype.ext (Quotient.sound ?_)
      rcases e' with e' | ⟨h1, h2⟩
      · exact e'
      · exact R.trans (h1.resolve_right hx') (R.symm (h2.resolve_right hz'))
    · intro z
      induction z using Quotient.inductionOn with | _ z => ?_
      by_cases hz : R z q
      · refine ⟨⟨Quotient.mk R p, fun e => h (Quotient.exact e)⟩, ?_⟩
        exact Quotient.sound (Or.inr ⟨Or.inl (R.refl p), Or.inr hz⟩)
      · exact ⟨⟨Quotient.mk R z, fun e => hz (Quotient.exact e)⟩, rfl⟩
  have h1 := Nat.card_congr (Equiv.ofBijective f hf)
  have h2 := Nat.card_congr (Equiv.optionSubtypeNe q')
  rw [Finite.card_option] at h2
  rw [← h1, h2]

end

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {V : Type v}

/-- The triples `S` were joined one after another, each with three different classes; `R` is the
result. `fr` is a property of the triples. -/
structure Mg (a b : G) (v : G → V) (fr : G → Prop) (S : Finset G) (R : Setoid V) : Prop where
  rel : ∀ e ∈ S, R (v e) (v (e * a)) ∧ R (v e) (v (e * b * a))
  gen : ∀ R' : Setoid V, (∀ e ∈ S, R' (v e) (v (e * a)) ∧ R' (v e) (v (e * b * a))) →
    ∀ x y, R x y → R' x y
  cnt : Nat.card (Quotient R) + 2 * S.card = Nat.card V
  free : ∀ e ∈ S, fr e

/-- Three classes become one. -/
def jn (R : Setoid V) (p q s : V) : Setoid V := join (join R p q) q s

lemma jn_iff {R : Setoid V} {p q s x y : V} :
    jn R p q s x y ↔ R x y ∨ ((R x p ∨ R x q ∨ R x s) ∧ (R y p ∨ R y q ∨ R y s)) := by
  have hq : ∀ {x}, join R p q x q ↔ R x p ∨ R x q := fun {x} => by
    rw [join_iff]
    exact ⟨fun h => h.elim Or.inr fun h => h.1, fun h => Or.inr ⟨h, Or.inr (R.refl q)⟩⟩
  unfold jn
  rw [join_iff, hq, hq, join_iff, join_iff, join_iff]
  constructor
  · rintro ((h | h) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by tauto, by tauto⟩
    · exact Or.inr ⟨by tauto, by tauto⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · right; constructor <;> tauto

variable {v : G → V} {fr : G → Prop} {S : Finset G} {R : Setoid V}

lemma Mg.zero : Mg a b v fr ∅ (⊥ : Setoid V) := by
  refine ⟨by simp, fun R' _ x y h => ?_, ?_, by simp⟩
  · have : x = y := h
    rw [this]
  · rw [Finset.card_empty, mul_zero, add_zero]
    refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (⊥ : Setoid V)) ⟨fun x y h => ?_,
      Quotient.mk_surjective⟩)).symm
    exact Quotient.exact h

lemma Mg.add [Finite V] (M : Mg a b v fr S R) {e : G} (he : fr e) (h1 : ¬ R (v e) (v (e * a)))
    (h2 : ¬ R (v e) (v (e * b * a))) (h3 : ¬ R (v (e * a)) (v (e * b * a))) :
    Mg a b v fr (insert e S) (jn R (v e) (v (e * a)) (v (e * b * a))) := by
  have heS : e ∉ S := fun h => h1 (M.rel e h).1
  refine ⟨fun e' he' => ?_, fun R' hR' x y h => ?_, ?_, fun e' he' => ?_⟩
  · rw [jn_iff, jn_iff]
    rcases Finset.mem_insert.1 he' with rfl | he'
    · exact ⟨Or.inr ⟨Or.inl (R.refl _), Or.inr (Or.inl (R.refl _))⟩,
        Or.inr ⟨Or.inl (R.refl _), Or.inr (Or.inr (R.refl _))⟩⟩
    · exact ⟨Or.inl (M.rel e' he').1, Or.inl (M.rel e' he').2⟩
  · have k := M.gen R' fun e' he' => hR' e' (Finset.mem_insert_of_mem he')
    obtain ⟨r1, r2⟩ := hR' e (Finset.mem_insert_self _ _)
    have key : ∀ x, (R x (v e) ∨ R x (v (e * a)) ∨ R x (v (e * b * a))) → R' x (v e) := by
      rintro x (h | h | h)
      · exact k _ _ h
      · exact R'.trans (k _ _ h) (R'.symm r1)
      · exact R'.trans (k _ _ h) (R'.symm r2)
    rcases jn_iff.1 h with h | ⟨h, h'⟩
    · exact k _ _ h
    · exact R'.trans (key _ h) (R'.symm (key _ h'))
  · have c1 := join_card h1
    have c2 := join_card (R := join R (v e) (v (e * a))) (p := v (e * a)) (q := v (e * b * a)) (by
      rw [join_iff]
      rintro (h | ⟨-, h | h⟩)
      exacts [h3 h, h2 (R.symm h), h3 (R.symm h)])
    have c3 := M.cnt
    rw [Finset.card_insert_of_notMem heS]
    unfold jn
    omega
  · rcases Finset.mem_insert.1 he' with rfl | he'
    exacts [he, M.free e' he']

/-- **The hexagons of the rings.** `c k` is the short cycle of the ring `k`, with hexagons `X k l`,
`l ∈ N k`. The other vertices of the hexagons are no short cycles, each of them occurs at most twice for
one `k`, and there are more hexagons than twice the number of smaller rings. -/
theorem choose_rings [Finite V] {RS : Finset ℕ} {cy : ℕ → V} {N : ℕ → Finset ℕ} {X : ℕ → ℕ → G}
    (h0 : ∀ k ∈ RS, ∀ l ∈ N k, v (X k l) = cy k ∧ fr (X k l))
    (h1 : ∀ k ∈ RS, ∀ k' ∈ RS, cy k = cy k' → k = k')
    (h2 : ∀ k ∈ RS, ∀ l ∈ N k, ∀ t, ∀ k' ∈ RS, v (nb a b (X k l) t) ≠ cy k')
    (h3 : ∀ k ∈ RS, ∀ l ∈ N k, v (nb a b (X k l) false) ≠ v (nb a b (X k l) true))
    (h4 : ∀ k ∈ RS, ∀ z, ((N k ×ˢ (Finset.univ : Finset Bool)).filter fun w =>
      v (nb a b (X k w.1) w.2) = z).card ≤ 2)
    (h5 : ∀ k ∈ RS, 2 * (RS.filter fun k' => k' < k).card < (N k).card) :
    ∃ (f : ℕ → ℕ) (S : Finset G) (R : Setoid V), Mg a b v fr S R ∧ (∀ k ∈ RS, f k ∈ N k) ∧
      (∀ k ∈ RS, X k (f k) ∈ S) ∧
      ∀ z z', R z z' → z ≠ z' → ∃ k ∈ RS, z = cy k ∨ ∃ t, z = v (nb a b (X k (f k)) t) := by
  have key : ∀ n, ∃ (f : ℕ → ℕ) (S : Finset G) (R : Setoid V), Mg a b v fr S R ∧
      (∀ k ∈ RS, k < n → f k ∈ N k) ∧ (∀ k ∈ RS, k < n → X k (f k) ∈ S) ∧
      ∀ z z', R z z' → z ≠ z' → ∃ k ∈ RS, k < n ∧ (z = cy k ∨ ∃ t, z = v (nb a b (X k (f k)) t)) := by
    intro n
    induction n with
    | zero => exact ⟨id, ∅, ⊥, Mg.zero, by simp, by simp, fun z z' h h' => absurd h h'⟩
    | succ n ih =>
      obtain ⟨f, S, R, M, f1, f2, f3⟩ := ih
      by_cases hn : n ∈ RS
      swap
      · have : ∀ k ∈ RS, k < n + 1 → k < n := fun k hk h => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
          exacts [h, absurd hk hn]
        refine ⟨f, S, R, M, fun k hk h => f1 k hk (this k hk h), fun k hk h => f2 k hk (this k hk h),
          fun z z' h h' => ?_⟩
        obtain ⟨k, h1, h2, h3⟩ := f3 z z' h h'
        exact ⟨k, h1, by omega, h3⟩
      -- the vertices used before
      set Q : Finset V := ((RS.filter fun k' => k' < n) ×ˢ (Finset.univ : Finset Bool)).image
        fun w => v (nb a b (X w.1 (f w.1)) w.2) with hQ
      have hQc : Q.card ≤ 2 * (RS.filter fun k' => k' < n).card := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      obtain ⟨l, hl, hlQ⟩ : ∃ l ∈ N n, ∃ t, v (nb a b (X n l) t) ∉ Q := by
        by_contra hcon
        push Not at hcon
        have h6 := Finset.card_le_mul_card_image_of_maps_to (s := N n ×ˢ (Finset.univ : Finset Bool))
          (f := fun w => v (nb a b (X n w.1) w.2)) (t := Q)
          (fun w hw => hcon w.1 (Finset.mem_product.1 hw).1 w.2) 2 (fun z _ => h4 n hn z)
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h6
        have := h5 n hn
        omega
      have hold : ∀ z z', R z z' → z ≠ z' → (∃ k ∈ RS, k < n ∧ z = cy k) ∨ z ∈ Q := by
        intro z z' h h'
        obtain ⟨k, k1, k2, h | ⟨t, h⟩⟩ := f3 z z' h h'
        · exact Or.inl ⟨k, k1, k2, h⟩
        · exact Or.inr (Finset.mem_image.2 ⟨(k, t), Finset.mem_product.2
            ⟨Finset.mem_filter.2 ⟨k1, k2⟩, Finset.mem_univ _⟩, h.symm⟩)
      have hQcy : ∀ k ∈ RS, cy k ∉ Q := by
        intro k hk h
        obtain ⟨⟨k', t⟩, h6, h7⟩ := Finset.mem_image.1 h
        obtain ⟨h8, h9⟩ := Finset.mem_filter.1 (Finset.mem_product.1 h6).1
        exact h2 k' h8 _ (f1 k' h8 h9) t k hk h7
      obtain ⟨e1, e2⟩ := h0 n hn l hl
      have d1 : ∀ t, ¬ R (v (X n l)) (v (nb a b (X n l) t)) := by
        intro t h
        rw [e1] at h
        rcases hold _ _ h (h2 n hn l hl t n hn).symm with ⟨k, k1, k2, h6⟩ | h6
        · have := h1 n hn k k1 h6
          omega
        · exact hQcy n hn h6
      have d2 : ¬ R (v (nb a b (X n l) false)) (v (nb a b (X n l) true)) := by
        intro h
        have h6 := h3 n hn l hl
        obtain ⟨t, hlQ⟩ := hlQ
        have h7 : ∃ z', R (v (nb a b (X n l) t)) z' ∧ v (nb a b (X n l) t) ≠ z' := by
          cases t
          exacts [⟨_, h, h6⟩, ⟨_, R.symm h, h6.symm⟩]
        obtain ⟨z', h7, h8⟩ := h7
        rcases hold _ _ h7 h8 with ⟨k, k1, -, h9⟩ | h9
        · exact h2 n hn l hl t k k1 h9
        · exact hlQ h9
      have fn : ∀ k, k < n → Function.update f n l k = f k := fun k hk =>
        Function.update_of_ne (by omega) _ _
      refine ⟨Function.update f n l, _, _, M.add e2 (d1 false) (d1 true) d2, fun k hk hkn => ?_,
        fun k hk hkn => ?_, fun z z' h h' => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hkn with h | rfl
        · rw [fn k h]; exact f1 k hk h
        · rwa [Function.update_self]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hkn with h | rfl
        · rw [fn k h]; exact Finset.mem_insert_of_mem (f2 k hk h)
        · rw [Function.update_self]; exact Finset.mem_insert_self _ _
      · have old : ∀ z', R z z' → z ≠ z' → ∃ k ∈ RS, k < n + 1 ∧
            (z = cy k ∨ ∃ t, z = v (nb a b (X k (Function.update f n l k)) t)) := by
          intro z' h h'
          obtain ⟨k, k1, k2, h6⟩ := f3 z z' h h'
          exact ⟨k, k1, by omega, by rwa [fn k k2]⟩
        have new : ∀ w, R z w → (w = cy n ∨ ∃ t, w = v (nb a b (X n l) t)) → ∃ k ∈ RS, k < n + 1 ∧
            (z = cy k ∨ ∃ t, z = v (nb a b (X k (Function.update f n l k)) t)) := by
          intro w h6 h7
          by_cases h8 : z = w
          · exact ⟨n, hn, by omega, by rw [Function.update_self, h8]; exact h7⟩
          · exact old w h6 h8
        rcases jn_iff.1 h with h | ⟨h6 | h6 | h6, -⟩
        · exact old z' h h'
        · exact new _ h6 (Or.inl e1)
        · exact new _ h6 (Or.inr ⟨false, rfl⟩)
        · exact new _ h6 (Or.inr ⟨true, rfl⟩)
  obtain ⟨n, hn⟩ : ∃ n, ∀ k ∈ RS, k < n := ⟨RS.sup id + 1, fun k hk =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  obtain ⟨f, S, R, M, f1, f2, f3⟩ := key n
  refine ⟨f, S, R, M, fun k hk => f1 k hk (hn k hk), fun k hk => f2 k hk (hn k hk),
    fun z z' h h' => ?_⟩
  obtain ⟨k, k1, -, k3⟩ := f3 z z' h h'
  exact ⟨k, k1, k3⟩

/-- **The hexagons of the long cycles.** `T₀` contains all points that are not ordinary (`ok`) or were
used before. Each `u i` has more hexagons in `N i` than there are points in the way. Then there are
more hexagons, such that the class of each `u i` contains an ordinary point. -/
theorem choose_long [Finite V] {ι : Type*} [Fintype ι] [Finite G] {ok : G → Prop}
    (hokv : ∀ x x', ok x → ok x' → v x = v x' → (x : G ⧸ D) = x')
    {u : ι → G} {N : ι → Finset ℕ} {Y : ι → ℕ → G} {T₀ : Finset (G ⧸ D)}
    (hY : ∀ i, ∀ l ∈ N i, v (Y i l) = v (u i))
    (hfree : ∀ i, ∀ l ∈ N i, (∀ t, ((nb a b (Y i l) t : G) : G ⧸ D) ∉ T₀) → fr (Y i l))
    (hinj : ∀ i, ∀ l ∈ N i, ∀ l' ∈ N i, ∀ t t',
      ((nb a b (Y i l) t : G) : G ⧸ D) = nb a b (Y i l') t' → l = l')
    (hne : ∀ i, ∀ l ∈ N i, ((nb a b (Y i l) false : G) : G ⧸ D) ≠ nb a b (Y i l) true)
    (hN : ∀ i, T₀.card + 2 * Fintype.card ι < (N i).card)
    (M : Mg a b v fr S R)
    (hT : ∀ x : G, (x : G ⧸ D) ∉ T₀ → ok x ∧ ∀ z, R (v x) z → z = v x) :
    ∃ (S' : Finset G) (R' : Setoid V) (T : Finset (G ⧸ D)), Mg a b v fr S' R' ∧
      (∀ x y, R x y → R' x y) ∧ T.card ≤ T₀.card + 2 * Fintype.card ι ∧
      (∀ x : G, (x : G ⧸ D) ∉ T → ok x ∧ ∀ z, R' (v x) z → z = v x) ∧
      ∀ i, ∃ x, ok x ∧ R' (v (u i)) (v x) := by
  have key : ∀ F : Finset ι, ∃ (S' : Finset G) (R' : Setoid V) (T : Finset (G ⧸ D)),
      Mg a b v fr S' R' ∧ (∀ x y, R x y → R' x y) ∧ T₀ ⊆ T ∧ T.card ≤ T₀.card + 2 * F.card ∧
      (∀ x : G, (x : G ⧸ D) ∉ T → ok x ∧ ∀ z, R' (v x) z → z = v x) ∧
      ∀ i ∈ F, ∃ x, ok x ∧ R' (v (u i)) (v x) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨S, R, T₀, M, fun _ _ h => h, subset_rfl, by simp, hT, by simp⟩
    | insert i F hi ih =>
      obtain ⟨S', R', T, M', r1, r2, r3, r4, r5⟩ := ih
      rw [Finset.card_insert_of_notMem hi]
      by_cases hd : ∃ x, ok x ∧ R' (v (u i)) (v x)
      · refine ⟨S', R', T, M', r1, r2, by omega, r4, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [hd, r5 j hj]
      obtain ⟨l, hl, hlT⟩ : ∃ l ∈ N i, ∀ t, ((nb a b (Y i l) t : G) : G ⧸ D) ∉ T := by
        by_contra hcon
        push Not at hcon
        choose! t ht using hcon
        have h1 := Finset.card_le_card_of_injOn (s := N i) (t := T)
          (fun l => ((nb a b (Y i l) (t l) : G) : G ⧸ D)) (fun l hl => ht l hl)
          (fun l hl l' hl' h => hinj i l hl l' hl' _ _ h)
        have h2 := hN i
        have h3 := Finset.card_le_univ (insert i F)
        rw [Finset.card_insert_of_notMem hi] at h3
        omega
      have hv := hY i l hl
      have d1 : ∀ t, ¬ R' (v (Y i l)) (v (nb a b (Y i l) t)) := fun t h => by
        rw [hv] at h
        exact hd ⟨_, (r4 _ (hlT t)).1, h⟩
      have d2 : ¬ R' (v (nb a b (Y i l) false)) (v (nb a b (Y i l) true)) := fun h =>
        hne i l hl (hokv _ _ (r4 _ (hlT false)).1 (r4 _ (hlT true)).1 ((r4 _ (hlT false)).2 _ h).symm)
      have hM := M'.add (hfree i l hl fun t h => hlT t (r2 h)) (d1 false) (d1 true) d2
      let pt : Bool → G ⧸ D := fun t => (nb a b (Y i l) t : G)
      have le : ∀ x y, R' x y → jn R' (v (Y i l)) (v (Y i l * a)) (v (Y i l * b * a)) x y :=
        fun x y h => jn_iff.2 (Or.inl h)
      refine ⟨_, _, insert (pt false) (insert (pt true) T), hM, fun x y h => le _ _ (r1 _ _ h),
        fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (r2 hp)), ?_, fun x hx => ?_,
        fun j hj => ?_⟩
      · have h1 := Finset.card_insert_le (pt false) (insert (pt true) T)
        have h2 := Finset.card_insert_le (pt true) T
        omega
      · simp only [Finset.mem_insert, not_or] at hx
        obtain ⟨x1, x2, x3⟩ := hx
        obtain ⟨o1, o2⟩ := r4 x x3
        refine ⟨o1, fun z hz => ?_⟩
        have new : ∀ t, ((x : G) : G ⧸ D) ≠ pt t → ¬ R' (v x) (v (nb a b (Y i l) t)) := fun t h1 h =>
          h1 (hokv _ _ (r4 _ (hlT t)).1 o1 (o2 _ h)).symm
        rcases jn_iff.1 hz with h | ⟨h | h | h, -⟩
        · exact o2 z h
        · rw [hv] at h; exact absurd ⟨x, o1, R'.symm h⟩ hd
        · exact absurd h (new false x1)
        · exact absurd h (new true x2)
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · refine ⟨_, (r4 _ (hlT false)).1, ?_⟩
          rw [← hv, jn_iff]
          exact Or.inr ⟨Or.inl (R'.refl _), Or.inr (Or.inl (R'.refl _))⟩
        · obtain ⟨x, h1, h2⟩ := r5 j hj
          exact ⟨x, h1, le _ _ h2⟩
  obtain ⟨S', R', T, M', r1, -, r3, r4, r5⟩ := key Finset.univ
  exact ⟨S', R', T, M', r1, r3, r4, fun i => r5 i (Finset.mem_univ i)⟩

end Dense
