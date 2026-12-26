import Tutte.Vosperian

/-! **Theorem 6** of `CONNECTED.md`, for abstract digraphs. `T g h k` says that a ring that enters `h`
from `g` and leaves it to `k` has the letter `aba` there. Take a directed cycle with such a letter and
a connected set `K` outside it that is as large as possible. Then `K` is everything outside the
cycle. -/

set_option linter.unusedVariables false

namespace Tutte

open Finset
open Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {T : V → V → V → Prop}

/-- connected sets (without regard to directions), built by adding one neighbour at a time -/
inductive Con (E : V → V → Prop) : Finset V → Prop
  | single (v : V) : Con E {v}
  | add (K : Finset V) (u v : V) (hK : Con E K) (hu : u ∈ K) (h : E u v ∨ E v u) : Con E (insert v K)

/-- a directed cycle of length `n`, written as a periodic sequence -/
structure Rg (E : V → V → Prop) (n : ℕ) (r : ℤ → V) : Prop where
  pos : 0 < n
  per : ∀ i, r (i + n) = r i
  inj : ∀ i j, r i = r j → i < j + n → j < i + n → i = j
  arc : ∀ i, E (r i) (r (i + 1))

/-- the cycle has the letter `aba` somewhere -/
def HasT (T : V → V → V → Prop) (r : ℤ → V) : Prop := ∃ i, T (r (i - 1)) (r i) (r (i + 1))

lemma Rg.mk' {N : ℕ} (hN : 0 < N) (f : ℕ → V) (h0 : f N = f 0) (hi : ∀ i < N, ∀ j < N, f i = f j → i = j)
    (ha : ∀ i < N, E (f i) (f (i + 1))) (hT : (∃ i, 1 ≤ i ∧ i < N ∧ T (f (i - 1)) (f i) (f (i + 1))) ∨ T (f (N - 1)) (f 0) (f 1)) :
    ∃ r : ℤ → V, Rg E N r ∧ HasT T r ∧ ∀ i, ∃ j < N, r i = f j := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  let r : ℤ → V := fun i => f (i % N).toNat
  have hr : ∀ i : ℤ, ∃ k : ℕ, k < N ∧ (k : ℤ) = i % N ∧ r i = f k := fun i => by
    have h1 := Int.emod_nonneg i hN'.ne'
    have h2 := Int.emod_lt_of_pos i hN'
    exact ⟨(i % N).toNat, by omega, by omega, rfl⟩
  have hs : ∀ (i : ℤ) (k : ℕ), k < N → (k : ℤ) = i % N → r (i + 1) = f (k + 1) := by
    intro i k hk h
    have h1 : (i + 1) % N = (k + 1 : ℤ) % N := by rw [h, Int.emod_add_emod]
    change f ((i + 1) % N).toNat = _
    rw [h1]
    by_cases h2 : k + 1 < N
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; congr 1
    · have h3 : k + 1 = N := by omega
      rw [show (k + 1 : ℤ) = N by exact_mod_cast h3, Int.emod_self, h3, h0]; rfl
  refine ⟨r, ⟨hN, fun i => by simp [r], fun i j h h1 h2 => ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨k, k1, k2, k3⟩ := hr i
    obtain ⟨k', k1', k2', k3'⟩ := hr j
    have h3 := hi k k1 k' k1' (by rw [← k3, ← k3', h])
    subst h3
    have h4 : (N : ℤ) ∣ i - j := Int.ModEq.dvd (k2'.symm.trans k2 : j % N = i % N)
    obtain ⟨c, hc⟩ := h4
    have : c = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith
      · nlinarith
    subst this; omega
  · obtain ⟨k, k1, k2, k3⟩ := hr i
    rw [hs i k k1 k2, k3]; exact ha k k1
  · have e : ∀ j : ℕ, j < N → r j = f j := fun j hj => by
      change f ((j : ℤ) % N).toNat = _
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    rcases hT with ⟨i, i1, i2, i3⟩ | h
    swap
    · refine ⟨(0 : ℤ) + N, ?_⟩
      have p : ∀ i, r (i + N) = r i := fun i => by simp [r]
      rw [show (0 : ℤ) + N - 1 = ((N - 1 : ℕ) : ℤ) by omega, e _ (by omega), p, show (0 : ℤ) + N + 1 = 0 + 1 + N by ring, p,
        hs 0 0 hN (by simp), show r 0 = f 0 from e 0 hN]
      exact h
    refine ⟨i, ?_⟩
    rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, e _ (by omega), e i i2,
      hs i i i2 (Int.emod_eq_of_lt (by omega) (by omega)).symm]
    exact i3
  · obtain ⟨k, k1, k2, k3⟩ := hr i; exact ⟨k, k1, k3⟩

/-- the hypotheses on the letter `aba` -/
structure Letters (E : V → V → Prop) (T : V → V → V → Prop) : Prop where
  arc : ∀ g h k, T g h k → E h k
  arc' : ∀ g h k, T g h k → E g h
  ex : ∀ g h, E g h → ∃ k, T g h k
  ex' : ∀ h k, E h k → ∃ g, T g h k
  /-- the arc in is determined by the arc out -/
  inj : ∀ g g' h k, T g h k → T g' h k → g = g'
  /-- no triangle -/
  tri : ∀ h x k, E h k → ¬ T h x k
  /-- no square -/
  sq : ∀ h j x k, T h j k → T h x k → j = x

/-- a cycle with a letter `aba` and a connected set outside it, as large as possible -/
structure Best (E : V → V → Prop) (T : V → V → V → Prop) (n : ℕ) (r : ℤ → V) (K : Finset V) : Prop where
  R : Rg E n r
  hT : HasT T r
  con : Con E K
  dis : ∀ i, r i ∉ K
  max : ∀ n' r' K', Rg E n' r' → HasT T r' → Con E K' → (∀ i, r' i ∉ K') → K'.card ≤ K.card

namespace Best
variable {n : ℕ} {r : ℤ → V} {K : Finset V} (B : Best E T n r K)
include B

/-- a neighbour of `K` lies in `K` or on the cycle -/
lemma nb {u v : V} (hu : u ∈ K) (h : E u v ∨ E v u) : v ∈ K ∨ ∃ i, r i = v := by
  by_contra hc
  push Not at hc
  have := B.max n r _ B.R B.hT (.add K u v B.con hu h) fun i hi => by
    rcases mem_insert.1 hi with h | h
    exacts [hc.2 i h, B.dis i h]
  rw [card_insert_of_notMem hc.1] at this; omega

lemma idx (h : ℤ) (i : ℤ) : ∃ q, h < q ∧ q ≤ h + n ∧ r q = r i := by
  have hn : (0 : ℤ) < n := by exact_mod_cast B.R.pos
  have hp : ∀ k : ℤ, r (i + k * n) = r i := by
    have h1 : ∀ k : ℕ, ∀ i, r (i + k * n) = r i := by
      intro k; induction k with
      | zero => intro i; simp
      | succ k ih => intro i; rw [show i + ((k + 1 : ℕ) : ℤ) * n = i + k * n + n by push_cast; ring, B.R.per, ih]
    intro k
    rcases le_total 0 k with h | h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact h1 m i
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      have := h1 m (i + k * n)
      rw [← this]; congr 1
      rw [show k = -(m : ℤ) by omega]; ring
  refine ⟨h + 1 + (i - (h + 1)) % n, ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (i - (h + 1)) hn.ne'; omega
  · have := Int.emod_lt_of_pos (i - (h + 1)) hn; omega
  · rw [← hp (-((i - (h + 1)) / n))]
    congr 1
    have := Int.emod_add_mul_ediv (i - (h + 1)) n
    linear_combination this

/-- **Rerouting**, (∗): replace the part of the cycle from `r h` to `r q` by a path outside. If a
letter `aba` is left or made, no point strictly between is a neighbour of `K`. -/
lemma star {h q : ℤ} (h1 : h < q) (h2 : q ≤ h + n) (s : ℕ) (y : ℕ → V) (y0 : y 0 = r h) (ys : y (s + 1) = r q)
    (yo : ∀ j, 1 ≤ j → j ≤ s → y j ∉ K ∧ ∀ i, r i ≠ y j)
    (yi : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ s → y i = y j → i = j)
    (ya : ∀ j ≤ s, E (y j) (y (j + 1)))
    (good : (∃ i, q < i ∧ i < h + n ∧ T (r (i - 1)) (r i) (r (i + 1))) ∨
      (∃ j, 1 ≤ j ∧ j ≤ s ∧ T (y (j - 1)) (y j) (y (j + 1))) ∨ (q < h + n ∧ T (r (h - 1)) (r h) (y 1)) ∨
      (q < h + n ∧ T (y s) (r q) (r (q + 1))))
    {i : ℤ} (hi : h < i) (hi' : i < q) {u : V} (hu : u ∈ K) : ¬ (E u (r i) ∨ E (r i) u) := by
  intro hE
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h + n - q by omega)
  let f : ℕ → V := fun i => if i ≤ m then r (q + i) else y (i - m)
  have f1 : ∀ i : ℕ, i ≤ m → f i = r (q + i) := fun i hi => ite_eq_left hi
  have f2 : ∀ j : ℕ, f (m + j) = y j := fun j => by
    by_cases hj : j = 0
    · subst hj; rw [add_zero, f1 m le_rfl, y0, ← B.R.per h]; congr 1; omega
    · change (if m + j ≤ m then _ else _) = _
      rw [ite_eq_right (by omega)]; congr 1; omega
  have f3 : ∀ i : ℕ, i < m + s + 1 → i ≤ m ∨ ∃ j, 1 ≤ j ∧ j ≤ s ∧ i = m + j := fun i hi => by
    by_cases h : i ≤ m
    · exact Or.inl h
    · exact Or.inr ⟨i - m, by omega, by omega, by omega⟩
  obtain ⟨r', R', T', hr'⟩ := Rg.mk' (E := E) (T := T) (N := m + s + 1) (by omega) f
    (by rw [add_assoc, f2, ys, f1 0 (by omega)]; simp)
    (by
      intro i hi j hj hij
      rcases f3 i hi with hi | ⟨i', i1, i2, rfl⟩ <;> rcases f3 j hj with hj | ⟨j', j1, j2, rfl⟩
      · rw [f1 i hi, f1 j hj] at hij
        have := B.R.inj _ _ hij (by omega) (by omega); omega
      · rw [f1 i hi, f2] at hij; exact absurd hij ((yo j' j1 j2).2 _)
      · rw [f1 j hj, f2] at hij; exact absurd hij.symm ((yo i' i1 i2).2 _)
      · rw [f2, f2] at hij; rw [yi _ _ i1 i2 j1 j2 hij])
    (by
      intro i hi
      by_cases h : i < m
      · rw [f1 i h.le, f1 (i + 1) h]
        have := B.R.arc (q + i)
        rwa [show q + ((i + 1 : ℕ) : ℤ) = q + i + 1 by push_cast; ring]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        rw [add_assoc, f2, f2]; exact ya j (by omega))
    (by
      rcases good with ⟨i, i1, i2, i3⟩ | ⟨j, j1, j2, j3⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - q by omega)
        refine ⟨k, by omega, by omega, ?_⟩
        rw [f1 _ (by omega), f1 _ (by omega), f1 _ (by omega)]
        convert i3 using 2 <;> omega
      · refine Or.inl ⟨m + j, by omega, by omega, ?_⟩
        rw [show m + j - 1 = m + (j - 1) by omega, add_assoc, f2, f2, f2]; exact j3
      · refine Or.inl ⟨m, by omega, by omega, ?_⟩
        rw [f2, show f m = f (m + 0) from rfl, f2, y0, f1 _ (by omega),
          show q + ((m - 1 : ℕ) : ℤ) = h - 1 + n by omega, B.R.per]
        exact h4
      · right
        rw [show m + s + 1 - 1 = m + s by omega, f2, f1 0 (by omega), f1 1 (by omega)]
        simpa using h4)
  have := B.max _ r' _ R' T' (.add K u (r i) B.con hu hE) fun j hj => by
    obtain ⟨k, hk, e⟩ := hr' j
    rw [e] at hj
    rcases f3 k hk with hk | ⟨k', k1, k2, rfl⟩
    · rw [f1 k hk] at hj
      rcases mem_insert.1 hj with h | h
      · have := B.R.inj (q + k) (i + n) (by rw [h, B.R.per]) (by omega) (by omega); omega
      · exact B.dis _ h
    · rw [f2] at hj
      rcases mem_insert.1 hj with h | h
      · exact (yo k' k1 k2).2 _ h.symm
      · exact (yo k' k1 k2).1 h
  rw [card_insert_of_notMem (B.dis i)] at this; omega

end Best

/-- `z` is the end of a path from `y` without repeated points through the set `P` -/
def Rch (E : V → V → Prop) (P : V → Prop) (y z : V) : Prop :=
  ∃ (s : ℕ) (f : ℕ → V), f 0 = y ∧ f s = z ∧ (∀ i ≤ s, P (f i)) ∧ (∀ i ≤ s, ∀ j ≤ s, f i = f j → i = j) ∧
    ∀ i < s, E (f i) (f (i + 1))

lemma Rch.refl {P : V → Prop} {y : V} (h : P y) : Rch E P y y :=
  ⟨0, fun _ => y, rfl, rfl, fun _ _ => h, fun i hi j hj _ => by omega, fun i hi => by omega⟩

lemma Rch.end {P : V → Prop} {y z : V} (h : Rch E P y z) : P z := by
  obtain ⟨s, f, -, rfl, h, -⟩ := h; exact h s le_rfl

lemma Rch.step {P : V → Prop} {y z w : V} (h : Rch E P y z) (hw : P w) (hzw : E z w) : Rch E P y w := by
  obtain ⟨s, f, h0, rfl, h1, h2, h3⟩ := h
  by_cases hc : ∃ i ≤ s, f i = w
  · obtain ⟨i, hi, rfl⟩ := hc
    exact ⟨i, f, h0, rfl, fun j hj => h1 j (by omega), fun j hj k hk => h2 j (by omega) k (by omega),
      fun j hj => h3 j (by omega)⟩
  · push Not at hc
    have e1 : ∀ i ≤ s, (if i ≤ s then f i else w) = f i := fun i hi => ite_eq_left hi
    refine ⟨s + 1, fun i => if i ≤ s then f i else w, by simpa using h0, by simp, fun i hi => ?_, fun i hi j hj h => ?_, fun i hi => ?_⟩
    · by_cases h : i ≤ s
      · simp only [h, ite_true]; exact h1 i h
      · simp only [h, ite_false]; exact hw
    · by_cases hi' : i ≤ s <;> by_cases hj' : j ≤ s <;> simp only [hi', hj', ite_true, ite_false] at h
      · exact h2 i hi' j hj' h
      · exact absurd h (hc i hi')
      · exact absurd h.symm (hc j hj')
      · omega
    · by_cases h : i + 1 ≤ s
      · simp only [h, show i ≤ s by omega, ite_true]; exact h3 i h
      · obtain rfl : i = s := by omega
        simp only [le_refl, ite_true, h, ite_false]; exact hzw

variable {G : Type*} [Group G] [MulAction G V]

namespace Best
variable {n : ℕ} {r : ℤ → V} {K : Finset V} (B : Best E T n r K)
include B

/-- the points neither on the cycle nor in `K` -/
def Fre (r : ℤ → V) (K : Finset V) (v : V) : Prop := v ∉ K ∧ ∀ i, r i ≠ v

lemma cases (v : V) : v ∈ K ∨ Fre r K v ∨ ∃ i, r i = v := by
  unfold Fre
  by_cases h1 : v ∈ K
  · exact Or.inl h1
  by_cases h2 : ∃ i, r i = v
  · exact Or.inr (Or.inr h2)
  · push Not at h2; exact Or.inr (Or.inl ⟨h1, h2⟩)

lemma noK {u v : V} (hv : Fre r K v) (hu : u ∈ K) : ¬ (E u v ∨ E v u) := fun h => by
  rcases B.nb hu h with h | ⟨i, h⟩
  exacts [hv.1 h, hv.2 i h]

omit [Fintype V] in
lemma Kne : K.Nonempty := by
  cases B.con with
  | single v => exact ⟨v, mem_singleton_self v⟩
  | add K u v _ _ _ => exact ⟨v, mem_insert_self _ _⟩

/-- the set reached from a free point `y`, not using the points of `F`: its boundary has at least
three points, and exactly three only if it is `{y}` -/
lemma reach (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) {y : V} {F : Finset V} (hy : Fre r K y) (hyF : y ∉ F)
    {O : Finset V} (hO : ∀ z q, Rch E (fun v => Fre r K v ∧ v ∉ F) y z → E z (r q) → r q ∈ O) :
    3 ≤ (F ∪ O).card ∧ ((F ∪ O).card = 3 → (∃ i, r i ∉ F ∪ O) → ∀ w ∈ F ∪ O, E y w) := by
  let N : Finset V := univ.filter fun z => Rch E (fun v => Fre r K v ∧ v ∉ F) y z
  have hN : ∀ {z}, z ∈ N ↔ Rch E (fun v => Fre r K v ∧ v ∉ F) y z := by simp [N]
  have hyN : y ∈ N := hN.2 (.refl ⟨hy, hyF⟩)
  have hb : bdry E N ⊆ F ∪ O := by
    intro w hw
    obtain ⟨h3, z, hz, hzw⟩ := mem_bdry.1 hw
    rw [mem_union]
    by_contra hc
    push Not at hc
    rcases B.cases w with h | h | ⟨i, rfl⟩
    · exact B.noK (hN.1 hz).end.1 h (Or.inr hzw)
    · exact h3 (hN.2 ((hN.1 hz).step ⟨h, hc.1⟩ hzw))
    · exact hc.2 (hO z i (hN.1 hz) hzw)
  have hKf : ∀ k ∈ K, k ∈ far E N := fun k hk => mem_far.2
    ⟨fun h => (hN.1 h).end.1.1 hk, fun x hx h => B.noK (hN.1 hx).end.1 hk (Or.inr h)⟩
  obtain ⟨k, hk⟩ := B.Kne
  have h3 := H.connectivity N ⟨y, hyN⟩ ⟨k, hKf k hk⟩
  refine ⟨h3.trans (card_le_card hb), fun h4 ⟨i, hi⟩ w hw => ?_⟩
  have h5 : bdry E N = F ∪ O := eq_of_subset_of_card_le hb (by omega)
  have h6 : N.card = 1 := by
    by_contra h
    have := card_pos.2 ⟨y, hyN⟩
    have h7 : 2 ≤ (far E N).card := by
      refine one_lt_card.2 ⟨k, hKf k hk, r i, mem_far.2 ⟨fun h => (hN.1 h).end.1.2 i rfl, fun x hx h => hi ?_⟩, fun h => B.dis i (h ▸ hk)⟩
      rw [← h5]; exact mem_bdry.2 ⟨fun h => (hN.1 h).end.1.2 i rfl, x, hx, h⟩
    have := H.vosperian h2 tw tw' N (by omega) h7
    rw [h5] at this; omega
  rw [← h5] at hw
  obtain ⟨-, x, hx, hxw⟩ := mem_bdry.1 hw
  rwa [← card_le_one.1 h6.le x hx y hyN]

/-- `r i` is a neighbour of `K` -/
def J (E : V → V → Prop) (r : ℤ → V) (K : Finset V) (i : ℤ) : Prop := ∃ u ∈ K, E u (r i) ∨ E (r i) u

/-- a chord -/
lemma chord {h q : ℤ} (h1 : h < q) (h2 : q ≤ h + n) (he : E (r h) (r q)) {k : ℤ} (hk : J E r K k) (h3 : h < k) (h4 : k < q) :
    (∀ i, q < i → i < h + n → ¬ T (r (i - 1)) (r i) (r (i + 1))) ∧ (q < h + n → ¬ T (r (h - 1)) (r h) (r q)) ∧
    (q < h + n → ¬ T (r h) (r q) (r (q + 1))) := by
  obtain ⟨u, hu, hE⟩ := hk
  have key := fun good => B.star (T := T) h1 h2 0 (fun j => if j = 0 then r h else r q) (by simp) (by simp)
    (fun j h h' => by omega) (fun i j _ h _ _ => by omega) (fun j hj => by obtain rfl : j = 0 := by omega
                                                                           simpa using he) good h3 h4 hu hE
  exact ⟨fun i i1 i2 i3 => key (Or.inl ⟨i, i1, i2, i3⟩), fun hq ht => key (Or.inr (Or.inr (Or.inl ⟨hq, by simpa using ht⟩))),
    fun hq ht => key (Or.inr (Or.inr (Or.inr ⟨hq, by simpa using ht⟩)))⟩

/-- a path that starts `r h → x → y` with the letter `aba` at `x` -/
lemma via (L : Letters E T) {h q : ℤ} (h1 : h < q) (h2 : q ≤ h + n) {x y z : V} (hx : Fre r K x) (hhx : E (r h) x) (ht : T (r h) x y)
    (hz : Rch E (fun v => Fre r K v ∧ v ∉ ({x} : Finset V)) y z) (hzq : E z (r q))
    {k : ℤ} (hk : J E r K k) (h3 : h < k) : q ≤ k := by
  by_contra h4
  obtain ⟨u, hu, hE⟩ := hk
  obtain ⟨s, f, f0, fs, fo, fi, fa⟩ := hz
  let g : ℕ → V := fun j => if j = 0 then r h else if j = 1 then x else if j ≤ s + 2 then f (j - 2) else r q
  have g0 : g 0 = r h := rfl
  have g1 : g 1 = x := rfl
  have g2 : ∀ j ≤ s, g (j + 2) = f j := fun j hj => by simp [g, hj]
  have g3 : g (s + 3) = r q := by simp [g]
  have gc : ∀ j, 1 ≤ j → j ≤ s + 2 → j = 1 ∨ ∃ i ≤ s, j = i + 2 := fun j h h' => by
    by_cases h1 : j = 1
    · exact Or.inl h1
    · exact Or.inr ⟨j - 2, by omega, by omega⟩
  refine B.star (T := T) h1 h2 (s + 2) g g0 g3 (fun j h h' => ?_) (fun i j i1 i2 j1 j2 hij => ?_) (fun j hj => ?_)
    (Or.inr (Or.inl ⟨1, le_rfl, by omega, ?_⟩)) h3 (not_le.1 h4) hu hE
  · rcases gc j h h' with rfl | ⟨i, hi, rfl⟩
    · exact hx
    · rw [g2 i hi]; exact (fo i hi).1
  · rcases gc i i1 i2 with rfl | ⟨i, hi, rfl⟩ <;> rcases gc j j1 j2 with rfl | ⟨j, hj, rfl⟩
    · rfl
    · rw [g1, g2 j hj] at hij; exact absurd (mem_singleton.2 hij.symm) (fo j hj).2
    · rw [g1, g2 i hi] at hij; exact absurd (mem_singleton.2 hij) (fo i hi).2
    · rw [g2 i hi, g2 j hj] at hij; rw [fi i hi j hj hij]
  · rcases Nat.eq_zero_or_pos j with rfl | h
    · exact hhx
    rcases gc j h hj with rfl | ⟨i, hi, rfl⟩
    · rw [g1, g2 0 (by omega), f0]; exact L.arc _ _ _ ht
    · rw [g2 i hi]
      by_cases h : i = s
      · subst h; rw [show i + 2 + 1 = i + 3 by omega, g3, fs]; exact hzq
      · rw [show i + 2 + 1 = i + 1 + 2 by omega, g2 _ (by omega)]; exact fa i (by omega)
  · change T (g 0) (g 1) (g 2)
    rw [g0, g1, g2 0 (by omega), f0]; exact ht

/-- a chord of two steps, `r h → x → r q` with the letter `aba` at `x` -/
lemma via' {h q : ℤ} (h1 : h < q) (h2 : q ≤ h + n) {x : V} (hx : Fre r K x) (hhx : E (r h) x) (ht : T (r h) x (r q))
    (hxq : E x (r q)) {k : ℤ} (hk : J E r K k) (h3 : h < k) : q ≤ k := by
  by_contra h4
  obtain ⟨u, hu, hE⟩ := hk
  refine B.star (T := T) h1 h2 1 (fun j => if j = 0 then r h else if j = 1 then x else r q) rfl rfl
    (fun j h h' => ?_) (fun i j _ _ _ _ _ => by omega) (fun j hj => ?_) (Or.inr (Or.inl ⟨1, le_rfl, le_rfl, ht⟩)) h3 (not_le.1 h4) hu hE
  · obtain rfl : j = 1 := by omega
    exact hx
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    exacts [hhx, hxq]

/-- a path that leaves the cycle at `r h` with the letter `aba` -/
lemma out {h q : ℤ} (h1 : h < q) (h2 : q < h + n) {w z : V} (hhw : E (r h) w) (ht : T (r (h - 1)) (r h) w)
    (hz : Rch E (fun v => Fre r K v ∧ v ∉ (∅ : Finset V)) w z) (hzq : E z (r q))
    {k : ℤ} (hk : J E r K k) (h3 : h < k) : q ≤ k := by
  by_contra h4
  obtain ⟨u, hu, hE⟩ := hk
  obtain ⟨s, f, f0, fs, fo, fi, fa⟩ := hz
  let g : ℕ → V := fun j => if j = 0 then r h else if j ≤ s + 1 then f (j - 1) else r q
  have g0 : g 0 = r h := rfl
  have g2 : ∀ j ≤ s, g (j + 1) = f j := fun j hj => by simp [g, hj]
  have g3 : g (s + 2) = r q := by simp [g]
  have gc : ∀ j, 1 ≤ j → j ≤ s + 1 → ∃ i ≤ s, j = i + 1 := fun j h h' => ⟨j - 1, by omega, by omega⟩
  refine B.star (T := T) h1 h2.le (s + 1) g g0 g3 (fun j h h' => ?_) (fun i j i1 i2 j1 j2 hij => ?_) (fun j hj => ?_)
    (Or.inr (Or.inr (Or.inl ⟨h2, ?_⟩))) h3 (not_le.1 h4) hu hE
  · obtain ⟨i, hi, rfl⟩ := gc j h h'
    rw [g2 i hi]; exact (fo i hi).1
  · obtain ⟨i, hi, rfl⟩ := gc i i1 i2
    obtain ⟨j, hj, rfl⟩ := gc j j1 j2
    rw [g2 i hi, g2 j hj] at hij; rw [fi i hi j hj hij]
  · rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [g0, g2 0 (by omega), f0]; exact hhw
    obtain ⟨i, hi, rfl⟩ := gc j h hj
    rw [g2 i hi]
    by_cases h : i = s
    · subst h; rw [show i + 1 + 1 = i + 2 by omega, g3, fs]; exact hzq
    · rw [g2 _ (by omega)]; exact fa i (by omega)
  · change T _ _ (g (0 + 1))
    rw [g2 0 (by omega), f0]; exact ht

variable (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (L : Letters E T)
include H h2 tw tw' L

/-- before a neighbour of `K` no arc leads to a free point -/
lemma lemB {h : ℤ} (hk : J E r K (h + 1)) {x : V} (hx : Fre r K x) : ¬ E (r h) x := by
  intro hhx
  obtain ⟨y, hy⟩ := L.ex _ _ hhx
  have hxy := L.arc _ _ _ hy
  rcases B.cases y with h3 | h3 | ⟨i, rfl⟩
  · exact B.noK hx h3 (Or.inr hxy)
  · have := (B.reach H h2 tw tw' (F := {x}) (O := {r (h + 1)}) h3 (fun h => H.irr x (by rw [mem_singleton.1 h] at hxy; exact hxy)) (by
      intro z q hz hzq
      obtain ⟨q', q1, q2, q3⟩ := B.idx h q
      rw [← q3] at hzq ⊢
      have := B.via L q1 q2 hx hhx hy hz hzq hk (by omega)
      rw [show q' = h + 1 by omega]; exact mem_singleton_self _)).1
    have h4 : ({x} ∪ {r (h + 1)} : Finset V).card ≤ 2 := (card_union_le _ _).trans (by simp)
    omega
  · obtain ⟨q, q1, q2, q3⟩ := B.idx h i
    rw [← q3] at hy hxy
    have := B.via' q1 q2 hx hhx hy hxy hk (by omega)
    obtain rfl : q = h + 1 := by omega
    exact L.tri _ _ _ (B.R.arc h) hy

/-- a point `r h` that is not a neighbour of `K`, before one that is: letter `aba`, two chords -/
lemma lemC {h : ℤ} (hk : J E r K (h + 1)) (hh : ¬ J E r K h) :
    T (r (h - 1)) (r h) (r (h + 1)) ∧ ¬ T (r (h - 2)) (r (h - 1)) (r h) := by
  have hq : ∀ v, E (r h) v → v ≠ r (h + 1) → ∃ q, h + 1 < q ∧ q < h + n ∧ r q = v := by
    intro v hv hne
    rcases B.cases v with h3 | h3 | ⟨i, rfl⟩
    · exact absurd ⟨v, h3, Or.inr hv⟩ hh
    · exact absurd hv (B.lemB H h2 tw tw' L hk h3)
    · obtain ⟨q, q1, q2, q3⟩ := B.idx h i
      refine ⟨q, ?_, ?_, q3⟩
      · rcases (by omega : q = h + 1 ∨ h + 1 < q) with rfl | h
        exacts [absurd q3.symm hne, h]
      · rcases (by omega : q = h + n ∨ q < h + n) with rfl | h
        · rw [B.R.per] at q3; rw [← q3] at hv; exact absurd hv (H.irr _)
        · exact h
  constructor
  · obtain ⟨v, hv⟩ := L.ex _ _ (by have := B.R.arc (h - 1); rwa [sub_add_cancel] at this)
    by_cases hne : v = r (h + 1)
    · rwa [hne] at hv
    · exfalso
      have he := L.arc _ _ _ hv
      obtain ⟨q, q1, q2, rfl⟩ := hq v he hne
      exact (B.chord (T := T) (by omega) q2.le he hk (by omega) q1).2.1 q2 hv
  · intro ht
    obtain ⟨u, v, hu, hv, huv, hhu, hhv, -⟩ := H.outs (B.R.arc h)
    obtain ⟨q, q1, q2, rfl⟩ := hq u hhu hu
    obtain ⟨q', q1', q2', rfl⟩ := hq v hhv hv
    have key : ∀ q, h + 1 < q → q < h + n - 1 → E (r h) (r q) → False := fun q q1 q2 he => by
      refine (B.chord (T := T) (by omega) (by omega) he hk (by omega) q1).1 (h - 1 + n) (by omega) (by omega) ?_
      rw [B.R.per, show h - 1 + n - 1 = h - 2 + n by ring, B.R.per, show h - 1 + n + 1 = h + n by ring, B.R.per]
      exact ht
    rcases lt_trichotomy q q' with h | h | h
    · exact key q q1 (by omega) hhu
    · exact huv (by rw [h])
    · exact key q' q1' (by omega) hhv

/-- two points in a row, one is a neighbour of `K` -/
lemma lemD {h : ℤ} (hk : J E r K (h + 1)) (hh : ¬ J E r K h) : J E r K (h - 1) := by
  obtain ⟨t1, t2⟩ := B.lemC H h2 tw tw' L hk hh
  by_contra hh2
  have a1 : E (r (h - 2)) (r (h - 1)) := by
    have := B.R.arc (h - 2); rwa [show h - 2 + 1 = h - 1 by ring] at this
  have a2 : E (r (h - 1)) (r h) := by have := B.R.arc (h - 1); rwa [sub_add_cancel] at this
  obtain ⟨w, hw⟩ := L.ex _ _ a1
  have he := L.arc _ _ _ hw
  have hw' : T (r (h - 1 - 1)) (r (h - 1)) w := by rwa [show h - 1 - 1 = h - 2 by ring]
  rcases B.cases w with h3 | h3 | ⟨i, rfl⟩
  · exact hh2 ⟨w, h3, Or.inr he⟩
  · have hO : ∀ z q, Rch E (fun v => Fre r K v ∧ v ∉ (∅ : Finset V)) w z → E z (r q) →
        r q ∈ ({r h, r (h + 1), r (h - 1)} : Finset V) := by
      intro z q hz hzq
      obtain ⟨q', q1, q2, q3⟩ := B.idx (h - 1) q
      rw [← q3] at hzq ⊢
      simp only [mem_insert, mem_singleton]
      rcases (by omega : q' = h - 1 + n ∨ q' < h - 1 + n) with rfl | h4
      · rw [B.R.per]; tauto
      · have := B.out q1 h4 he hw' hz hzq hk (by omega)
        rcases (by omega : q' = h ∨ q' = h + 1) with rfl | rfl <;> tauto
    obtain ⟨c1, c2⟩ := B.reach H h2 tw tw' (F := ∅) h3 (notMem_empty _) hO
    rw [empty_union] at c1 c2
    have c3 : ({r h, r (h + 1), r (h - 1)} : Finset V).card = 3 := le_antisymm card_le_three c1
    -- another neighbour of `K`
    have c4 : ∃ i, r i ∉ ({r h, r (h + 1), r (h - 1)} : Finset V) := by
      have c5 := H.connectivity K B.Kne ⟨w, mem_far.2 ⟨h3.1, fun x hx h => B.noK h3 hx (Or.inl h)⟩⟩
      by_contra hc
      push Not at hc
      have c6 : bdry E K ⊆ {r (h + 1)} := by
        intro x hx
        obtain ⟨x1, u, hu, hux⟩ := mem_bdry.1 hx
        obtain ⟨i, rfl⟩ := (B.nb hu (Or.inl hux)).resolve_left x1
        have := hc i
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with h | h | h
        · exact absurd ⟨u, hu, Or.inl (h ▸ hux)⟩ hh
        · exact h
        · exact absurd ⟨u, hu, Or.inl (h ▸ hux)⟩ hh2
      have := c5.trans (card_le_card c6)
      rw [card_singleton] at this; omega
    exact h2 _ _ he (c2 c3 c4 _ (by simp))
  · obtain ⟨q, q1, q2, q3⟩ := B.idx (h - 1) i
    rw [← q3] at he hw'
    have q4 : q < h - 1 + n := by
      rcases (by omega : q = h - 1 + n ∨ q < h - 1 + n) with rfl | h
      · rw [B.R.per] at he; exact absurd he (H.irr _)
      · exact h
    have q5 : q ≤ h + 1 := by
      by_contra h5
      exact (B.chord (T := T) q1 q2 he hk (by omega) (by omega)).2.1 q4 hw'
    rcases (by omega : q = h ∨ q = h + 1) with rfl | rfl
    · rw [q3] at t2; exact t2 hw
    · exact L.tri _ _ _ he t1

/-- **Theorem 6**: everything outside the cycle lies in `K`. -/
theorem all (v : V) : v ∈ K ∨ ∃ i, r i = v := by
  by_contra hc
  push Not at hc
  -- an arc from the cycle to a free point
  obtain ⟨h, x, hx, hhx⟩ : ∃ h x, Fre r K x ∧ E (r h) x := by
    obtain ⟨x, hx⟩ := H.conn (univ.filter fun v => ¬ Fre r K v) ⟨r 0, by simp [Fre]⟩ fun h => by
      have := mem_univ v; rw [← h] at this
      exact (mem_filter.1 this).2 hc
    obtain ⟨x1, u, hu, hux⟩ := mem_bdry.1 hx
    have x2 : Fre r K x := by by_contra h; exact x1 (mem_filter.2 ⟨mem_univ _, h⟩)
    rcases B.cases u with h | h | ⟨i, rfl⟩
    · exact absurd (Or.inl hux) (B.noK x2 h)
    · exact absurd h (mem_filter.1 hu).2
    · exact ⟨i, x, x2, hux⟩
  have j1 : ¬ J E r K (h + 1) := fun hk => B.lemB H h2 tw tw' L hk hx hhx
  -- the next neighbour of `K`
  have hex : ∃ d : ℕ, J E r K (h + 1 + d) := by
    obtain ⟨w, hw⟩ := H.conn K B.Kne fun h => hc.1 (h ▸ mem_univ v)
    obtain ⟨w1, u, hu, huw⟩ := mem_bdry.1 hw
    obtain ⟨i, rfl⟩ := (B.nb hu (Or.inl huw)).resolve_left w1
    obtain ⟨q, q1, -, q3⟩ := B.idx h i
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q - (h + 1) by omega)
    refine ⟨d, u, hu, Or.inl ?_⟩
    rw [show h + 1 + (d : ℤ) = q by omega, q3]; exact huw
  have hd := Nat.find_spec hex
  have hd' : ∀ e < Nat.find hex, ¬ J E r K (h + 1 + e) := fun e he => Nat.find_min hex he
  generalize Nat.find hex = d at hd hd'
  have d0 : d ≠ 0 := by rintro rfl; exact j1 (by simpa using hd)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d0
  have e1 := hd' e (by omega)
  have hd2 : J E r K (h + 1 + e + 1) := by convert hd using 1; push_cast; ring
  have e2 := B.lemD H h2 tw tw' L hd2 e1
  have e0 : e = 0 := by
    by_contra h0
    refine hd' (e - 1) (by omega) ?_
    convert e2 using 1; omega
  subst e0
  simp only [Nat.cast_zero, add_zero, add_sub_cancel_right] at hd2 e1 e2
  obtain ⟨t1, -⟩ := B.lemC H h2 tw tw' L hd2 e1
  rw [add_sub_cancel_right] at t1
  -- the letter `aba` at `x`
  obtain ⟨y, hy⟩ := L.ex _ _ hhx
  have hxy := L.arc _ _ _ hy
  rcases B.cases y with h3 | h3 | ⟨i, rfl⟩
  · exact B.noK hx h3 (Or.inr hxy)
  · obtain ⟨c1, c2⟩ := B.reach H h2 tw tw' (F := {x}) (O := {r (h + 1), r (h + 1 + 1)}) h3 (fun h => H.irr x (by rw [mem_singleton.1 h] at hxy; exact hxy)) (by
      intro z q hz hzq
      obtain ⟨q', q1, q2, q3⟩ := B.idx h q
      rw [← q3] at hzq ⊢
      have := B.via L q1 q2 hx hhx hy hz hzq hd2 (by omega)
      rcases (by omega : q' = h + 1 ∨ q' = h + 1 + 1) with rfl | rfl <;> simp)
    have c3 : ({x} ∪ {r (h + 1), r (h + 1 + 1)} : Finset V).card = 3 := by
      refine le_antisymm ((card_union_le _ _).trans ?_) c1
      rw [card_singleton]
      have := card_le_two (a := r (h + 1)) (b := r (h + 1 + 1)); omega
    refine h2 _ _ hxy (c2 c3 ⟨h, fun hm => ?_⟩ x (by simp))
    simp only [mem_union, mem_insert, mem_singleton] at hm
    have a1 := B.R.arc h
    have a2 := B.R.arc (h + 1)
    rcases hm with hm | hm | hm
    · exact hx.2 h hm
    · rw [← hm] at a1; exact H.irr _ a1
    · rw [← hm] at a2; exact h2 _ _ a1 a2
  · obtain ⟨q, q1, q2, q3⟩ := B.idx h i
    rw [← q3] at hy hxy
    have := B.via' q1 q2 hx hhx hy hxy hd2 (by omega)
    rcases (by omega : q = h + 1 ∨ q = h + 1 + 1) with rfl | rfl
    · exact L.tri _ _ _ (B.R.arc h) hy
    · exact hx.2 _ (L.sq _ _ _ _ t1 hy)

end Best

/-- **Theorem 6** of `CONNECTED.md`, abstract form. Let `G` act transitively on the arcs of a finite
strongly connected digraph with three arcs in and three out at each point, without directed 2-cycles,
twins, triangles or squares. If some directed cycle has the letter `aba`, there is one for which the
points outside it form a connected set, or that contains all points. -/
theorem exists_ring (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (L : Letters E T) (hex : ∃ n r, Rg E n r ∧ HasT T r) :
    ∃ n r, Rg E n r ∧ HasT T r ∧
      ((∀ v, ∃ i, r i = v) ∨ ∃ K, Best E T n r K ∧ ∀ v, v ∈ K ↔ ∀ i, r i ≠ v) := by
  by_cases hall : ∀ n r, Rg E n r → HasT T r → ∀ v, ∃ i, r i = v
  · obtain ⟨n, r, h1, h3⟩ := hex
    exact ⟨n, r, h1, h3, Or.inl (hall n r h1 h3)⟩
  push Not at hall
  obtain ⟨n, r, h1, h3, v, hv⟩ := hall
  obtain ⟨K, hK, hmax⟩ := exists_max_image (univ.filter fun K : Finset V => ∃ n r, Rg E n r ∧ HasT T r ∧ Con E K ∧ ∀ i, r i ∉ K)
    card ⟨{v}, mem_filter.2 ⟨mem_univ _, n, r, h1, h3, .single v, fun i h => hv i (mem_singleton.1 h)⟩⟩
  obtain ⟨-, n, r, k1, k2, k3, k4⟩ := mem_filter.1 hK
  have B : Best E T n r K := ⟨k1, k2, k3, k4, fun n' r' K' a b c d =>
    hmax K' (mem_filter.2 ⟨mem_univ _, n', r', a, b, c, d⟩)⟩
  refine ⟨n, r, k1, k2, Or.inr ⟨K, B, fun v => ⟨fun h i hi => k4 i (hi ▸ h), fun h => ?_⟩⟩⟩
  exact (B.all H h2 tw tw' L v).resolve_right fun ⟨i, hi⟩ => h i hi

end Tutte
#print axioms Tutte.exists_ring
