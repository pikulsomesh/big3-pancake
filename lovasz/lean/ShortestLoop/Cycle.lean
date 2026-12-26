import ShortestLoop.Form

/-! The value of the quadratic form on one closed cycle, from its length and its turns. -/

open Finset

namespace ShortestLoop

variable {V : Type*}

/-- Inversions of a sequence. -/
def invs (c : V × Fin 3 → V × Fin 3 → ZMod 2) (s : ℕ → V × Fin 3) (n : ℕ) : ZMod 2 :=
  ∑ j ∈ range n, ∑ i ∈ range j, c (s i) (s j)

/-- Crossings of the chords `s 0 s 1`, `s 2 s 3`, … and the number of those run to the left. -/
def pairs (c : V × Fin 3 → V × Fin 3 → ZMod 2) (s : ℕ → V × Fin 3) (n : ℕ) : ZMod 2 :=
  ∑ j ∈ range n, (c (s (2 * j)) (s (2 * j + 1)) +
    ∑ i ∈ range j, cr c (s (2 * i)) (s (2 * i + 1)) (s (2 * j)) (s (2 * j + 1)))

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma pairs_eq (c : V × Fin 3 → V × Fin 3 → ZMod 2) (s : ℕ → V × Fin 3) (n : ℕ) :
    pairs c s n = invs c s (2 * n) := by
  unfold pairs invs
  rw [sum_range_two_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_succ, sum_range_two_mul, sum_range_two_mul]
  have : ∑ i ∈ range j, cr c (s (2 * i)) (s (2 * i + 1)) (s (2 * j)) (s (2 * j + 1))
      = ∑ i ∈ range j, (c (s (2 * i)) (s (2 * j)) + c (s (2 * i + 1)) (s (2 * j)))
        + ∑ i ∈ range j, (c (s (2 * i)) (s (2 * j + 1)) + c (s (2 * i + 1)) (s (2 * j + 1))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold cr; ring
  rw [this]; ring

/-- Two families of chords that together form one closed curve. -/
lemma pairs_shift {c : V × Fin 3 → V × Fin 3 → ZMod 2} (hc : Ord c) (s : ℕ → V × Fin 3) (n : ℕ)
    (hn : 0 < n) (hs : s (2 * n) = s 0) (hinj : ∀ i, 0 < i → i < 2 * n → s i ≠ s 0) :
    pairs c s n + pairs c (fun i => s (i + 1)) n = 1 := by
  rw [pairs_eq, pairs_eq]
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  have e1 : invs c s (m + 1) = ∑ j ∈ range m, c (s 0) (s (j + 1))
      + ∑ j ∈ range m, ∑ i ∈ range j, c (s (i + 1)) (s (j + 1)) := by
    unfold invs
    rw [sum_range_succ', range_zero, sum_empty, add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [sum_range_succ', add_comm]
  have e2 : invs c (fun i => s (i + 1)) (m + 1) = ∑ j ∈ range m, c (s (j + 1)) (s 0)
      + ∑ j ∈ range m, ∑ i ∈ range j, c (s (i + 1)) (s (j + 1)) := by
    unfold invs
    rw [sum_range_succ, add_comm]
    simp only [← hm, hs]
  rw [hm, e1, e2]
  have e3 : ∑ j ∈ range m, c (s 0) (s (j + 1)) + ∑ j ∈ range m, c (s (j + 1)) (s 0) = 1 := by
    rw [← sum_add_distrib, sum_congr rfl fun j hj => hc.add _ _ (hinj (j + 1) (by omega)
      (by have := mem_range.1 hj; omega)).symm]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    have : m = 2 * (n - 1) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_mul]
    have : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [this]; simp
  linear_combination e3 + two (∑ j ∈ range m, ∑ i ∈ range j, c (s (i + 1)) (s (j + 1)))

/-- A closed walk without repeated vertex: `N` edges, the `i`-th one from `v i` to `v (i + 1)`,
of colour `κ i`. -/
structure Cyc (r : Fin 3 → V → V) (v : ℕ → V) (κ : ℕ → Fin 3) (N : ℕ) : Prop where
  pos : 0 < N
  step : ∀ i, v (i + 1) = r (κ i) (v i)
  turn : ∀ i, κ (i + 1) ≠ κ i
  v0 : v N = v 0
  κ0 : κ N = κ 0
  inj : ∀ i < N, ∀ j < N, v i = v j → i = j

/-- 1 at one pair. -/
def dl [DecidableEq V] (w : V) (x : Fin 3) (u : V) (y : Fin 3) : ZMod 2 := if u = w ∧ y = x then 1 else 0

/-- The edges of a closed walk. -/
def edgesOf [DecidableEq V] (v : ℕ → V) (κ : ℕ → Fin 3) (N : ℕ) (u : V) (y : Fin 3) : ZMod 2 :=
  ∑ i ∈ range N, (dl (v i) (κ i) u y + dl (v (i + 1)) (κ i) u y)

/-- 1 if the edge of colour 0 lies to the left of a walk that enters a vertex by colour `x` and
leaves it by colour `y`. At the vertices of the class `χ = true` the colours 0, 1, 2 are in
anticlockwise order, at the others in clockwise order. -/
def left (χ : V → Bool) (u : V) (x y : Fin 3) : ZMod 2 :=
  if (χ u = true ∧ x = 1 ∧ y = 2) ∨ (χ u = false ∧ x = 2 ∧ y = 1) then 1 else 0

section
variable [DecidableEq V] {c : V × Fin 3 → V × Fin 3 → ZMod 2} {r : Fin 3 → V → V} {χ : V → Bool}
  {v : ℕ → V} {κ : ℕ → Fin 3} {N : ℕ}

lemma sum_dl (w : V) (x : Fin 3) (u : V) :
    dl w x u 0 + dl w x u 1 + dl w x u 2 = if u = w then 1 else 0 := by
  unfold dl
  by_cases h : u = w
  · simp only [h, true_and, if_true]; revert x; decide
  · simp [h]

lemma Cyc.isZ (h : Col3 r χ) (C : Cyc r v κ N) : IsZ r (edgesOf v κ N) := by
  constructor
  · intro x u
    refine sum_congr rfl fun i _ => ?_
    have h1 : dl (v i) (κ i) (r x u) x = dl (v (i + 1)) (κ i) u x := by
      unfold dl; congr 1
      simp only [eq_iff_iff]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨by rw [C.step, ← h1, h.inv], rfl⟩
      · rintro ⟨h1, rfl⟩; exact ⟨by rw [h1, C.step, h.inv], rfl⟩
    have h2 : dl (v (i + 1)) (κ i) (r x u) x = dl (v i) (κ i) u x := by
      unfold dl; congr 1
      simp only [eq_iff_iff]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨by rw [← h.inv (κ i) u, h1, C.step, h.inv], rfl⟩
      · rintro ⟨h3, rfl⟩; exact ⟨by rw [h3, ← C.step], rfl⟩
    rw [h1, h2, add_comm]
  · intro u
    unfold edgesOf
    rw [← sum_add_distrib, ← sum_add_distrib]
    have : ∀ i ∈ range N, (dl (v i) (κ i) u 0 + dl (v (i + 1)) (κ i) u 0
        + (dl (v i) (κ i) u 1 + dl (v (i + 1)) (κ i) u 1)
        + (dl (v i) (κ i) u 2 + dl (v (i + 1)) (κ i) u 2))
        = (if u = v (i + 1) then 1 else 0) - (if u = v i then 1 else 0) := fun i _ => by
      rw [CharTwo.sub_eq_add]
      linear_combination sum_dl (v i) (κ i) u + sum_dl (v (i + 1)) (κ i) u
    rw [sum_congr rfl this, sum_range_sub (fun i => if u = v i then (1 : ZMod 2) else 0), C.v0,
      sub_self]

lemma Cyc.v_ne (h : Col3 r χ) (C : Cyc r v κ N) (i : ℕ) : v (i + 1) ≠ v i := fun h' => by
  have := congrArg χ h'
  rw [C.step, h.flip] at this
  revert this; cases χ (v i) <;> decide

/-- The end of the `i`-th edge in the class `true`. -/
def ed (h : Col3 r χ) (C : Cyc r v κ N) (i : ℕ) : Ed χ :=
  if hi : χ (v i) = true then (⟨v i, hi⟩, κ i)
  else (⟨v (i + 1), by rw [C.step, h.flip]; simpa using hi⟩, κ i)

lemma edgesOf_ed (h : Col3 r χ) (C : Cyc r v κ N) (e : Ed χ) :
    edgesOf v κ N e.1.1 e.2 = ∑ i ∈ range N, if e = ed h C i then 1 else 0 := by
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨⟨u, hu⟩, x⟩ := e
  have hf : χ (v (i + 1)) = !χ (v i) := by rw [C.step, h.flip]
  unfold ed dl
  by_cases hi : χ (v i) = true
  · have : u ≠ v (i + 1) := fun h' => by rw [← h', hu, hi] at hf; exact absurd hf (by decide)
    simp [hi, this]
  · have : u ≠ v i := fun h' => hi (h' ▸ hu)
    simp [hi, this]

lemma ed_cases (h : Col3 r χ) (C : Cyc r v κ N) (i : ℕ) :
    (χ (v i) = true ∧ e1 χ (ed h C i) = (v i, κ i) ∧ e2 r χ (ed h C i) = (v (i + 1), κ i)) ∨
    (χ (v i) = false ∧ e1 χ (ed h C i) = (v (i + 1), κ i) ∧ e2 r χ (ed h C i) = (v i, κ i)) := by
  by_cases hi : χ (v i) = true
  · refine Or.inl ⟨hi, ?_, ?_⟩ <;> simp [ed, hi, e1, e2, C.step]
  · refine Or.inr ⟨by simpa using hi, ?_, ?_⟩ <;> simp [ed, hi, e1, e2, C.step, h.inv]

/-- The sequence of pairs along the walk. -/
def seq (v : ℕ → V) (κ : ℕ → Fin 3) (i : ℕ) : V × Fin 3 := (v ((i + 1) / 2), κ (i / 2))

lemma seq0 (v : ℕ → V) (κ : ℕ → Fin 3) (i : ℕ) : seq v κ (2 * i) = (v i, κ i) := by
  unfold seq; congr 2 <;> omega
lemma seq1 (v : ℕ → V) (κ : ℕ → Fin 3) (i : ℕ) : seq v κ (2 * i + 1) = (v (i + 1), κ i) := by
  unfold seq; congr 2 <;> omega
lemma seq2 (v : ℕ → V) (κ : ℕ → Fin 3) (i : ℕ) :
    seq v κ (2 * i + 2) = (v (i + 1), κ (i + 1)) := by
  rw [show 2 * i + 2 = 2 * (i + 1) by ring, seq0]

lemma Cyc.v_inj' (C : Cyc r v κ N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (h : v (i + 1) = v (j + 1)) : i = j := by
  have key : ∀ i < N, ∃ i' < N, v (i + 1) = v i' ∧ (i + 1 = i' ∨ (i + 1 = N ∧ i' = 0)) := by
    intro i hi
    by_cases h : i + 1 < N
    · exact ⟨i + 1, h, rfl, Or.inl rfl⟩
    · exact ⟨0, C.pos, by rw [show i + 1 = N by omega, C.v0], Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := key i hi
  obtain ⟨j', h4, h5, h6⟩ := key j hj
  have := C.inj i' h1 j' h4 (by rw [← h2, h, h5])
  omega

lemma Cyc.ed_inj (h : Col3 r χ) (C : Cyc r v κ N) {i j : ℕ} (hi : i < N) (hj : j < N)
    (he : ed h C i = ed h C j) : i = j := by
  have h1 : e1 χ (ed h C i) = e1 χ (ed h C j) := by rw [he]
  have h2 : e2 r χ (ed h C i) = e2 r χ (ed h C j) := by rw [he]
  rcases ed_cases h C i with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases ed_cases h C j with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  rw [a2, b2] at h1 <;> rw [a3, b3] at h2 <;>
  simp only [Prod.mk.injEq] at h1 h2
  · exact C.inj i hi j hj h1.1
  · -- the walk would run through one edge twice
    exfalso
    have key : ∀ i < N, ∀ j < N, v i = v (j + 1) → v (i + 1) = v j → κ i = κ j → False := by
      intro i hi j hj h1 h2 h3
      by_cases hj' : j + 1 < N
      · have := C.inj i hi (j + 1) hj' h1
        exact C.turn j (by rw [← this, h3])
      · have hj2 : j + 1 = N := by omega
        rw [hj2, C.v0] at h1
        have := C.inj i hi 0 C.pos h1
        apply C.turn j
        rw [hj2, C.κ0, ← this, h3]
    exact key i hi j hj h1.1 h2.1 h1.2
  · exfalso
    have key : ∀ i < N, ∀ j < N, v i = v (j + 1) → v (i + 1) = v j → κ i = κ j → False := by
      intro i hi j hj h1 h2 h3
      by_cases hj' : j + 1 < N
      · have := C.inj i hi (j + 1) hj' h1
        exact C.turn j (by rw [← this, h3])
      · have hj2 : j + 1 = N := by omega
        rw [hj2, C.v0] at h1
        have := C.inj i hi 0 C.pos h1
        apply C.turn j
        rw [hj2, C.κ0, ← this, h3]
    exact key i hi j hj h2.1 h1.1 h1.2
  · exact C.inj i hi j hj h2.1

lemma sum_sq (F : ℕ → ℕ → ZMod 2) (N : ℕ) : ∑ i ∈ range N, ∑ j ∈ range N, F i j
    = ∑ j ∈ range N, (F j j + ∑ i ∈ range j, (F i j + F j i)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ (fun j => F j j + _), ← ih]
    simp only [sum_range_succ, sum_add_distrib]
    ring

/-- The edges of the walk, sorted by the vertices. -/
lemma Cyc.edgesOf_vert (C : Cyc r v κ N) (u : V) (k : Fin 3) :
    edgesOf v κ N u k = ∑ i ∈ range N, (if u = v (i + 1) then
      ((if k = κ i then (1 : ZMod 2) else 0) + (if k = κ (i + 1) then 1 else 0)) else 0) := by
  have s : ∑ i ∈ range N, dl (v i) (κ i) u k = ∑ i ∈ range N, dl (v (i + 1)) (κ (i + 1)) u k := by
    have h1 := sum_range_succ (fun i => dl (v i) (κ i) u k) N
    rw [sum_range_succ', C.v0, C.κ0] at h1
    exact (add_right_cancel h1).symm
  unfold edgesOf
  rw [sum_add_distrib, s, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold dl
  by_cases hu : u = v (i + 1) <;> simp [hu, add_comm]

variable [Fintype V]

/-- Crossings among the edges of the walk. -/
lemma Cyc.sumlt_eq (hc : Ord c) (h : Col3 r χ) (C : Cyc r v κ N) :
    sumlt (epos χ) (fun e' e => X c r χ e' e *
      (edgesOf v κ N e'.1.1 e'.2 * edgesOf v κ N e.1.1 e.2))
      = ∑ j ∈ range N, ∑ i ∈ range j, X c r χ (ed h C i) (ed h C j) := by
  have e1 : sumlt (epos χ) (fun e' e => X c r χ e' e *
      (edgesOf v κ N e'.1.1 e'.2 * edgesOf v κ N e.1.1 e.2))
      = ∑ i ∈ range N, ∑ j ∈ range N, if epos χ (ed h C j) < epos χ (ed h C i)
        then X c r χ (ed h C j) (ed h C i) else 0 := by
    unfold sumlt
    simp only [edgesOf_ed h C]
    have : ∀ e e' : Ed χ, (if epos χ e' < epos χ e then X c r χ e' e *
        ((∑ i ∈ range N, if e' = ed h C i then 1 else 0) *
          ∑ i ∈ range N, if e = ed h C i then 1 else 0) else 0)
        = ∑ i ∈ range N, ∑ j ∈ range N, (if e = ed h C i then (if e' = ed h C j then
          (if epos χ e' < epos χ e then X c r χ e' e else 0) else 0) else 0) := by
      intro e e'
      rw [sum_mul_sum, sum_comm]
      split_ifs with hlt
      · rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · simp
    simp only [this]
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun e _ => sum_comm, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp
  rw [e1, sum_sq]
  refine sum_congr rfl fun j hj => ?_
  rw [if_neg (lt_irrefl _), zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hij : epos χ (ed h C i) ≠ epos χ (ed h C j) := fun h' => by
    have h1 := mem_range.1 hi; have h2 := mem_range.1 hj
    have := C.ed_inj h (by omega) h2 (epos_inj χ h')
    omega
  rcases lt_or_gt_of_ne hij with h' | h'
  · rw [if_neg (by omega), if_pos h', zero_add]
  · rw [if_pos h', if_neg (by omega), add_zero, X_symm hc h]

/-- The turns at the vertices. -/
lemma Cyc.sum_vert (C : Cyc r v κ N) (H : V → (Fin 3 → ZMod 2) → ZMod 2) (H0 : ∀ u, H u 0 = 0) :
    ∑ u, H u (edgesOf v κ N u) = ∑ i ∈ range N, H (v (i + 1))
      (fun k => (if k = κ i then 1 else 0) + (if k = κ (i + 1) then 1 else 0)) := by
  have key : ∀ u, edgesOf v κ N u
      = fun k => ∑ i ∈ range N, (if u = v (i + 1) then
        ((if k = κ i then (1 : ZMod 2) else 0) + (if k = κ (i + 1) then 1 else 0)) else 0) := by
    intro u; funext k; exact C.edgesOf_vert u k
  have hinj : Set.InjOn (fun i => v (i + 1)) (range N : Set ℕ) := fun i hi j hj hij =>
    C.v_inj' (by simpa using hi) (by simpa using hj) hij
  rw [← sum_subset (subset_univ ((range N).image fun i => v (i + 1)))]
  · rw [sum_image hinj]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    rw [key]; funext k
    rw [sum_eq_single i]
    · simp
    · intro j hj hji
      rw [if_neg fun h' => hji (C.v_inj' (mem_range.1 hj) (mem_range.1 hi) h'.symm)]
    · intro h'; exact absurd hi h'
  · intro u _ hu
    have : edgesOf v κ N u = 0 := by
      rw [key]; funext k
      refine sum_eq_zero fun i hi => if_neg fun h' => hu ?_
      rw [h']; exact mem_image_of_mem (fun i => v (i + 1)) hi
    rw [this, H0]

lemma turn_table : ∀ (t : Bool) (x y : Fin 3), y ≠ x →
    (if y < x then (1 : ZMod 2) else 0) + (if t = true then
      (((if (0 : Fin 3) = x then 1 else 0) + (if (0 : Fin 3) = y then 1 else 0)) +
        ((if (1 : Fin 3) = x then 1 else 0) + (if (1 : Fin 3) = y then 1 else 0)) *
        ((if (2 : Fin 3) = x then 1 else 0) + (if (2 : Fin 3) = y then 1 else 0))) else 0)
      = (if (t = true ∧ x = 1 ∧ y = 2) ∨ (t = false ∧ x = 2 ∧ y = 1) then 1 else 0)
        + ((if x = 0 ∧ t = true then 1 else 0) + (if y = 0 ∧ t = false then 1 else 0)) := by
  decide

/-- **The value on a cycle**: half the length, plus one, plus the number of vertices at which the
edge of colour 0 leaves to the left. -/
theorem Cyc.QF_eq (hc : Ord c) (h : Col3 r χ) {n : ℕ} (C : Cyc r v κ (2 * n)) :
    QF c r χ (edgesOf v κ (2 * n))
      = n + 1 + ∑ i ∈ range (2 * n), left χ (v (i + 1)) (κ i) (κ (i + 1)) := by
  set N := 2 * n with hN
  have hs := pairs_shift hc (seq v κ) N C.pos
    (by rw [seq0, C.v0, C.κ0, show 0 = 2 * 0 by rfl, seq0])
    (by
      intro i h0 hi h'
      have h0' : seq v κ 0 = (v 0, κ 0) := seq0 v κ 0
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [seq0, h0'] at h'
        have := C.inj j (by omega) 0 C.pos (congrArg Prod.fst h')
        omega
      · rw [seq1, h0'] at h'
        have hv := congrArg Prod.fst h'
        have hk := congrArg Prod.snd h'
        simp only at hv hk
        by_cases hj : j + 1 < N
        · have := C.inj (j + 1) hj 0 C.pos hv; omega
        · have hj : j + 1 = N := by omega
          apply C.turn j
          rw [hj, C.κ0, hk])
  -- the chords at the vertices
  have p2 : pairs c (fun i => seq v κ (i + 1)) N
      = ∑ i ∈ range N, (if κ (i + 1) < κ i then 1 else 0) := by
    unfold pairs
    refine sum_congr rfl fun j hj => ?_
    simp only [seq1, seq2, hc.same]
    rw [sum_eq_zero, add_zero]
    intro i hi
    have hne : v (i + 1) ≠ v (j + 1) := fun h' => by
      have h1 := mem_range.1 hi; have h2 := mem_range.1 hj
      have := C.v_inj' (by omega) h2 h'
      omega
    unfold cr
    rw [hc.ne _ _ hne (κ i) (κ (j + 1)) (κ i) (κ j), hc.ne _ _ hne (κ (i + 1)) (κ (j + 1)) (κ i) (κ j),
      hc.ne _ _ hne (κ (i + 1)) (κ j) (κ i) (κ j), two, zero_add, two]
  -- the chords of the edges
  have p1 : pairs c (seq v κ) N = ∑ j ∈ range N, (c (e1 χ (ed h C j)) (e2 r χ (ed h C j))
      + (if χ (v j) = false then 1 else 0))
      + ∑ j ∈ range N, ∑ i ∈ range j, X c r χ (ed h C i) (ed h C j) := by
    unfold pairs
    rw [sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [seq0, seq1]
      rcases ed_cases h C j with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · rw [a2, a3, a1]; simp
      · rw [a2, a3, a1]
        have h1 := hc.add (v (j + 1), κ j) (v j, κ j)
          (fun h' => C.v_ne h j (congrArg Prod.fst h'))
        simp only [if_true]
        linear_combination h1 - two (c (v (j + 1), κ j) (v j, κ j))
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [seq0, seq1, seq0, seq1]
      unfold X
      rcases ed_cases h C j with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases ed_cases h C i with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
      rw [a2, a3, b2, b3] <;> unfold cr <;> ring
  -- the linear part
  have p3 : ∑ e : Ed χ, c (e1 χ e) (e2 r χ e) * edgesOf v κ N e.1.1 e.2
      = ∑ j ∈ range N, c (e1 χ (ed h C j)) (e2 r χ (ed h C j)) := by
    simp only [edgesOf_ed h C, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp
  -- the class of the vertices alternates
  have p4 : ∀ (m : ℕ), ∑ j ∈ range (2 * m), (if χ (v j) = false then (1 : ZMod 2) else 0) = m := by
    intro m
    rw [sum_range_two_mul]
    have : ∀ i ∈ range m, ((if χ (v (2 * i)) = false then (1 : ZMod 2) else 0)
        + if χ (v (2 * i + 1)) = false then 1 else 0) = 1 := fun i _ => by
      rw [C.step (2 * i), h.flip]
      cases χ (v (2 * i)) <;> simp
    rw [sum_congr rfl this]; simp
  -- the vertices
  have p5 : ∑ g : {u : V // χ u = true}, (edgesOf v κ N g.1 0
      + edgesOf v κ N g.1 1 * edgesOf v κ N g.1 2)
      = ∑ i ∈ range N, (if χ (v (i + 1)) = true then
      (((if (0 : Fin 3) = κ i then 1 else 0) + (if (0 : Fin 3) = κ (i + 1) then 1 else 0)) +
        ((if (1 : Fin 3) = κ i then 1 else 0) + (if (1 : Fin 3) = κ (i + 1) then 1 else 0)) *
        ((if (2 : Fin 3) = κ i then 1 else 0) + (if (2 : Fin 3) = κ (i + 1) then 1 else 0)))
        else 0) := by
    rw [← C.sum_vert (fun u z => if χ u = true then z 0 + z 1 * z 2 else 0) (by simp),
      ← sum_filter, ← sum_subtype_eq_sum_filter]
    simp
  -- edges of colour 0 run against their direction are counted twice
  have p6 : ∑ i ∈ range N, ((if κ i = 0 ∧ χ (v (i + 1)) = true then (1 : ZMod 2) else 0)
      + (if κ (i + 1) = 0 ∧ χ (v (i + 1)) = false then 1 else 0)) = 0 := by
    have s : ∑ i ∈ range N, (if κ (i + 1) = 0 ∧ χ (v (i + 1)) = false then (1 : ZMod 2) else 0)
        = ∑ i ∈ range N, (if κ i = 0 ∧ χ (v i) = false then (1 : ZMod 2) else 0) := by
      have h1 := sum_range_succ
        (fun i => if κ i = 0 ∧ χ (v i) = false then (1 : ZMod 2) else 0) N
      rw [sum_range_succ', C.v0, C.κ0] at h1
      exact add_right_cancel h1
    rw [sum_add_distrib, s, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [C.step, h.flip]
    cases χ (v i) <;> simp [two]
  have p7 := sum_congr (rfl : range N = range N) fun i _ =>
    turn_table (χ (v (i + 1))) (κ i) (κ (i + 1)) (C.turn i)
  rw [sum_add_distrib, sum_add_distrib, p6, add_zero] at p7
  have p4' : ∑ j ∈ range N, (if χ (v j) = false then (1 : ZMod 2) else 0) = n := p4 n
  rw [p2, p1, sum_add_distrib, p4'] at hs
  unfold QF
  rw [C.sumlt_eq hc h, p3, p5]
  have p8 : ∑ i ∈ range N, left χ (v (i + 1)) (κ i) (κ (i + 1)) = _ := p7.symm
  rw [p8]
  linear_combination hs - two (n : ZMod 2)
    - two (∑ i ∈ range N, (if κ (i + 1) < κ i then (1 : ZMod 2) else 0))

end

end ShortestLoop
