import Tutte.Ring

/-! Section 7 of `CONNECTED.md`: the arcs between points of the cycle that are not arcs of the cycle
(chords), and the 2-factor after toggling the cycle. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Tutte

open Finset
open Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {T : V → V → V → Prop}

/-- the cycle has the letter `aba` at position `i` -/
def Tp (T : V → V → V → Prop) (r : ℤ → V) (i : ℤ) : Prop := T (r (i - 1)) (r i) (r (i + 1))

/-- `t'` is the last position before `t` with the letter `aba` -/
def Prev (T : V → V → V → Prop) (r : ℤ → V) (t' t : ℤ) : Prop := Tp T r t' ∧ t' < t ∧ ∀ i, t' < i → i < t → ¬ Tp T r i

/-- An **arm** down to `t'` that starts with the arc from `r i` to `r q`: it runs backwards along
chords (arcs that are not arcs of the cycle), with the letter `aba` at each point inside. -/
inductive Arm (E : V → V → Prop) (T : V → V → V → Prop) (r : ℤ → V) (t' : ℤ) : ℤ → ℤ → Prop
  | last (i : ℤ) (h : E (r i) (r t')) (hi : t' < i - 1) (hne : r t' ≠ r (i + 1)) : Arm E T r t' i t'
  | step (i q q' : ℤ) (h : E (r i) (r q)) (hi : q < i - 1) (hne : r q ≠ r (i + 1)) (ht : T (r i) (r q) (r q')) (ha : Arm E T r t' q q') :
      Arm E T r t' i q

/-- **The 2-factor after toggling the cycle**, seen at the points of the cycle: which two arcs off the
cycle are joined there. At a letter `aba` the two other arcs out are joined, and the two other arcs
in. At a letter `a` or `b`, one arc in is joined to the arc out opposite to it. The other arc in and
the other arc out are joined, that is, the arc in opposite to the exit of the cycle and the arc out
opposite to its entry. -/
inductive Lk (E : V → V → Prop) (T : V → V → V → Prop) (r : ℤ → V) : V × V → V × V → Prop
  | outs (i : ℤ) (x y : V) (h : Tp T r i) (hx : E (r i) x) (hy : E (r i) y) (hxy : x ≠ y) (x1 : x ≠ r (i + 1))
      (y1 : y ≠ r (i + 1)) : Lk E T r (r i, x) (r i, y)
  | inns (i : ℤ) (x y : V) (h : Tp T r i) (hx : E x (r i)) (hy : E y (r i)) (hxy : x ≠ y) (x1 : x ≠ r (i - 1))
      (y1 : y ≠ r (i - 1)) : Lk E T r (x, r i) (y, r i)
  | pass (i : ℤ) (x y : V) (h : ¬ Tp T r i) (ht : T x (r i) y) (x1 : x ≠ r (i - 1)) (y1 : y ≠ r (i + 1)) :
      Lk E T r (x, r i) (r i, y)
  | pass' (i : ℤ) (x y : V) (h : ¬ Tp T r i) (ht : T x (r i) y) (x1 : x ≠ r (i - 1)) (y1 : y ≠ r (i + 1)) :
      Lk E T r (r i, y) (x, r i)
  | corner (i : ℤ) (x y : V) (h : ¬ Tp T r i) (hx : T x (r i) (r (i + 1))) (hy : T (r (i - 1)) (r i) y) :
      Lk E T r (x, r i) (r i, y)
  | corner' (i : ℤ) (x y : V) (h : ¬ Tp T r i) (hx : T x (r i) (r (i + 1))) (hy : T (r (i - 1)) (r i) y) :
      Lk E T r (r i, y) (x, r i)

omit [Fintype V] in
lemma Lk.symm {r : ℤ → V} {e f : V × V} (h : Lk E T r e f) : Lk E T r f e := by
  cases h with
  | outs i x y h hx hy hxy x1 y1 => exact .outs i y x h hy hx hxy.symm y1 x1
  | inns i x y h hx hy hxy x1 y1 => exact .inns i y x h hy hx hxy.symm y1 x1
  | pass i x y h ht x1 y1 => exact .pass' i x y h ht x1 y1
  | pass' i x y h ht x1 y1 => exact .pass i x y h ht x1 y1
  | corner i x y h hx hy => exact .corner' i x y h hx hy
  | corner' i x y h hx hy => exact .corner i x y h hx hy

/-- a sequence of arcs that goes down in the positions -/
inductive Desc (E : V → V → Prop) (r : ℤ → V) : ℤ → ℤ → Prop
  | refl (i : ℤ) : Desc E r i i
  | step (i q j : ℤ) (h : E (r i) (r q)) (hi : q < i) (hd : Desc E r q j) : Desc E r i j

lemma Desc.trans {r : ℤ → V} {i j k : ℤ} (h : Desc E r i j) (h' : Desc E r j k) : Desc E r i k := by
  induction h with
  | refl i => exact h'
  | step i q j h hi _ ih => exact .step i q k h hi (ih h')

lemma Desc.seq {r : ℤ → V} {i j : ℤ} (h : Desc E r i j) : ∃ (s : ℕ) (g : ℕ → ℤ), g 0 = i ∧ g s = j ∧
    ∀ k < s, g (k + 1) < g k ∧ E (r (g k)) (r (g (k + 1))) := by
  induction h with
  | refl i => exact ⟨0, fun _ => i, rfl, rfl, fun k hk => by omega⟩
  | step i q j h hi _ ih =>
    obtain ⟨s, g, g0, gs, hg⟩ := ih
    refine ⟨s + 1, fun k => if k = 0 then i else g (k - 1), rfl, by simpa using gs, fun k hk => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp only [ite_true, zero_add, one_ne_zero, ite_false, Nat.sub_self, g0]; exact ⟨hi, h⟩
    · have := hg (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      simpa [h0.ne'] using this

lemma Arm.desc {r : ℤ → V} {t' i q : ℤ} (h : Arm E T r t' i q) : Desc E r i t' ∧ Desc E r q t' ∧ q < i - 1 ∧ E (r i) (r q) ∧ r q ≠ r (i + 1) := by
  induction h with
  | last i h hi hne => exact ⟨.step i t' t' h (by omega) (.refl _), .refl _, hi, h, hne⟩
  | step i q q' h hi hne ht _ ih => exact ⟨.step i q t' h (by omega) ih.1, ih.1, hi, h, hne⟩

omit [Fintype V] in
/-- two positions of the same point differ by a period -/
lemma Rg.shift {n : ℕ} {r : ℤ → V} (R : Rg E n r) {i j : ℤ} (h : r i = r j) : ∃ s, j = i + s ∧ ∀ k, r (k + s) = r k := by
  have hn : (0 : ℤ) < n := by exact_mod_cast R.pos
  have h1 : ∀ k : ℕ, ∀ i, r (i + k * n) = r i := by
    intro k; induction k with
    | zero => intro i; simp
    | succ k ih => intro i; rw [show i + ((k + 1 : ℕ) : ℤ) * n = i + k * n + n by push_cast; ring, R.per, ih]
  have h2 : ∀ k : ℤ, ∀ i, r (i + k * n) = r i := by
    intro k i
    rcases le_total 0 k with h | h
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact h1 m i
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
      rw [← h1 m (i + k * n)]; congr 1
      rw [show k = -(m : ℤ) by omega]; ring
  have a1 := Int.emod_nonneg (j - i) hn.ne'
  have a2 := Int.emod_lt_of_pos (j - i) hn
  have a3 := Int.emod_add_mul_ediv (j - i) n
  have := R.inj j (i + (j - i) / n * n) (by rw [h2, h]) (by linarith) (by linarith)
  exact ⟨_, this, h2 _⟩

omit [Fintype V] in
lemma Arm.shift {r : ℤ → V} {t' i q s : ℤ} (h : Arm E T r t' i q) (hs : ∀ k, r (k + s) = r k) :
    Arm E T r (t' + s) (i + s) (q + s) := by
  have hs1 : ∀ k, r (k + s + 1) = r (k + 1) := fun k => by rw [show k + s + 1 = k + 1 + s by ring, hs]
  induction h with
  | last i h hi hne => exact .last _ (by rwa [hs, hs]) (by omega) (by rwa [hs, hs1])
  | step i q q' h hi hne ht _ ih =>
    exact .step _ _ _ (by rwa [hs, hs]) (by omega) (by rwa [hs, hs1]) (by rwa [hs, hs, hs]) ih

lemma Con.const {K : Finset V} (h : Con E K) (ε : V → Bool) (hε : ∀ x ∈ K, ∀ y ∈ K, E x y → ε x = ε y) :
    ∀ x ∈ K, ∀ y ∈ K, ε x = ε y := by
  induction h with
  | single v => intro x hx y hy; rw [mem_singleton.1 hx, mem_singleton.1 hy]
  | add K u v _ hu h ih =>
    have ih := ih fun x hx y hy => hε x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    have huv : ε u = ε v := by
      rcases h with h | h
      · exact hε u (mem_insert_of_mem hu) v (mem_insert_self _ _) h
      · exact (hε v (mem_insert_self _ _) u (mem_insert_of_mem hu) h).symm
    have key : ∀ x ∈ insert v K, ε x = ε u := fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      exacts [huv.symm, ih x hx u hu]
    intro x hx y hy; rw [key x hx, key y hy]

variable {G : Type*} [Group G] [MulAction G V]

namespace Best
variable {n : ℕ} {r : ℤ → V} {K : Finset V} (B : Best E T n r K)
include B

lemma tp_per (i : ℤ) : Tp T r (i + n) ↔ Tp T r i := by
  unfold Tp
  rw [show i + n - 1 = i - 1 + n by ring, show i + n + 1 = i + 1 + n by ring, B.R.per, B.R.per, B.R.per]

lemma tp_per' (i : ℤ) : Tp T r (i - n) ↔ Tp T r i := by
  rw [← B.tp_per (i - n), sub_add_cancel]

lemma tp_vertex {i j : ℤ} (h : r i = r j) : Tp T r i ↔ Tp T r j := by
  have hn : (0 : ℤ) < n := by exact_mod_cast B.R.pos
  have hp : ∀ k : ℕ, ∀ i, r (i + k * n) = r i ∧ (Tp T r (i + k * n) ↔ Tp T r i) := by
    intro k; induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [show i + ((k + 1 : ℕ) : ℤ) * n = i + k * n + n by push_cast; ring, B.R.per, B.tp_per]; exact ih i
  have key : ∀ i j, r i = r j → i ≤ j → (Tp T r i ↔ Tp T r j) := by
    intro i j h hij
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg (sub_nonneg.2 hij) hn.le)
    have h1 := Int.emod_add_mul_ediv (j - i) n
    have h2 := Int.emod_nonneg (j - i) hn.ne'
    have h3 := Int.emod_lt_of_pos (j - i) hn
    rw [hk] at h1
    obtain ⟨e1, e2⟩ := hp k i
    have := B.R.inj (i + k * n) j (by rw [e1, h]) (by nlinarith) (by nlinarith)
    rw [this] at e2; exact e2.symm
  rcases le_total i j with h' | h'
  exacts [key i j h h', (key j i h.symm h').symm]

lemma exists_prev (t : ℤ) : ∃ t', Prev T r t' t := by
  obtain ⟨i, hi⟩ := B.hT
  obtain ⟨q, q1, q2, q3⟩ := B.idx (t - n - 1) i
  have hq : Tp T r q := (B.tp_vertex q3).2 hi
  have hex : ∃ d : ℕ, Tp T r (t - 1 - d) := ⟨(t - 1 - q).toNat, by
    rw [show t - 1 - ((t - 1 - q).toNat : ℤ) = q by omega]; exact hq⟩
  refine ⟨t - 1 - (Nat.find hex : ℤ), Nat.find_spec hex, by omega, fun j h1 h2 h3 => ?_⟩
  refine Nat.find_min hex (m := (t - 1 - j).toNat) (by omega) ?_
  rwa [show t - 1 - ((t - 1 - j).toNat : ℤ) = j by omega]

/-- every point is a neighbour of `K` or the next one is -/
lemma chords_aux (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (L : Letters E T) {h : ℤ} (j1 : ¬ J E r K (h + 1)) :
    J E r K (h + 1 + 1) := by
  have hex : ∃ d : ℕ, J E r K (h + 1 + d) := by
    obtain ⟨w, hw⟩ := H.conn K B.Kne fun h => B.dis 0 (h ▸ mem_univ _)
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
  simpa using hd2

variable (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (L : Letters E T)
include H h2 tw tw' L

/-- **Lemma 7**, first part: there are no good chords. -/
theorem no_good {h q : ℤ} (h1 : h + 1 < q) (h3 : q < h + n) (he : E (r h) (r q)) :
    (∀ i, q < i → i < h + n → ¬ Tp T r i) ∧ ¬ T (r (h - 1)) (r h) (r q) ∧ ¬ T (r h) (r q) (r (q + 1)) := by
  by_cases hk : ∃ k, J E r K k ∧ h < k ∧ k < q
  · obtain ⟨k, hk, k1, k2⟩ := hk
    obtain ⟨c1, c2, c3⟩ := B.chord (T := T) (by omega) h3.le he hk k1 k2
    exact ⟨c1, c2 h3, c3 h3⟩
  · exfalso
    push Not at hk
    have j1 : ¬ J E r K (h + 1) := fun hj => by have := hk _ hj (by omega); omega
    have j2 := B.chords_aux H h2 tw tw' L j1
    have := hk _ j2 (by omega)
    obtain rfl : q = h + 1 + 1 := by omega
    obtain ⟨t1, -⟩ := B.lemC H h2 tw tw' L j2 j1
    rw [add_sub_cancel_right] at t1
    exact L.tri _ _ _ he t1

/-- chords lead backwards, and pass no letter `aba` -/
lemma back {i : ℤ} {v : V} (he : E (r i) v) (hv : v ∉ K) (hne : v ≠ r (i + 1)) :
    ∃ q, r q = v ∧ i - n < q ∧ q < i - 1 ∧ (∀ j, q < j → j < i → ¬ Tp T r j) ∧ ¬ T (r (i - 1)) (r i) v ∧
      ¬ T (r i) v (r (q + 1)) := by
  obtain ⟨p, rfl⟩ := (B.all H h2 tw tw' L v).resolve_left hv
  obtain ⟨q, q1, q2, q3⟩ := B.idx i p
  have q4 : q ≠ i + n := fun h => by
    rw [h, B.R.per] at q3; rw [← q3] at he; exact H.irr _ he
  have q5 : q ≠ i + 1 := fun h => hne (by rw [← q3, h])
  rw [← q3] at he
  obtain ⟨c1, c2, c3⟩ := B.no_good H h2 tw tw' L (by omega) (by omega) he
  have hp : ∀ j, r (j - n) = r j := fun j => by rw [← B.R.per (j - n), sub_add_cancel]
  refine ⟨q - n, by rw [hp, q3], by omega, ?_, fun j j1 j2 h => c1 (j + n) (by omega) (by omega) ((B.tp_per j).2 h),
    q3 ▸ c2, ?_⟩
  · by_contra h
    have h5 : q = i - 1 + n := by omega
    rw [h5, B.R.per] at he
    have := B.R.arc (i - 1)
    rw [sub_add_cancel] at this
    exact h2 _ _ this he
  · rw [show q - n + 1 = q + 1 - n by ring, hp, ← q3]; exact c3

/-- **Lemma 7**, second part: at a letter `a` or `b` the arc out opposite to the entry leads to `K`, … -/
theorem out_K {i : ℤ} (hi : ¬ Tp T r i) {v : V} (ht : T (r (i - 1)) (r i) v) : v ∈ K := by
  by_contra hv
  obtain ⟨q, -, -, -, -, h, -⟩ := B.back H h2 tw tw' L (L.arc _ _ _ ht) hv fun h => hi (by rw [h] at ht; exact ht)
  exact h ht

/-- … and the arc in opposite to the exit comes from `K`. -/
theorem in_K {i : ℤ} (hi : ¬ Tp T r i) {v : V} (ht : T v (r i) (r (i + 1))) : v ∈ K := by
  by_contra hv
  obtain ⟨p, rfl⟩ := (B.all H h2 tw tw' L v).resolve_left hv
  have he := L.arc' _ _ _ ht
  by_cases hn : r i = r (p + 1)
  · -- then the arc is the arc of the cycle
    obtain ⟨q, q1, q2, q3⟩ := B.idx (i - 2) p
    have e1 : r (q + 1) = r i := by
      rw [hn]
      have := B.R.arc p
      -- the successor on the cycle depends only on the point
      obtain ⟨k, hk⟩ : ∃ k : ℤ, q - p = k * n := by
        obtain ⟨q', a1, a2, a3⟩ := B.idx (q - 1) p
        have hq := B.R.inj q' q (by rw [a3, q3]) (by omega) (by omega)
        have hn' : (0 : ℤ) < n := by exact_mod_cast B.R.pos
        refine ⟨(q - p) / n, ?_⟩
        have h5 := Int.emod_add_mul_ediv (q - p) n
        have h6 := Int.emod_nonneg (q - p) hn'.ne'
        have h7 := Int.emod_lt_of_pos (q - p) hn'
        have hp : ∀ k : ℤ, r (p + k * n) = r p := by
          have h1 : ∀ k : ℕ, ∀ i, r (i + k * n) = r i := by
            intro k; induction k with
            | zero => intro i; simp
            | succ k ih => intro i; rw [show i + ((k + 1 : ℕ) : ℤ) * n = i + k * n + n by push_cast; ring, B.R.per, ih]
          intro k
          rcases le_total 0 k with h | h
          · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact h1 m p
          · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
            have := h1 m (p + k * n)
            rw [← this]; congr 1
            rw [show k = -(m : ℤ) by omega]; ring
        have h8 := B.R.inj q (p + (q - p) / n * n) (by rw [hp, q3]) (by nlinarith) (by nlinarith)
        linarith
      have h1 : ∀ k : ℕ, ∀ i, r (i + k * n) = r i := by
        intro k; induction k with
        | zero => intro i; simp
        | succ k ih => intro i; rw [show i + ((k + 1 : ℕ) : ℤ) * n = i + k * n + n by push_cast; ring, B.R.per, ih]
      rcases le_total 0 k with h | h
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
        rw [show q + 1 = p + 1 + m * n by linear_combination hk]; exact h1 m _
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
        have := h1 m (q + 1)
        rw [← this]; congr 1
        rw [show (m : ℤ) = -k by omega]; linear_combination hk
    have := B.R.inj _ _ e1 (by omega) (by omega)
    obtain rfl : q = i - 1 := by omega
    exact hi (by unfold Tp; rw [q3]; exact ht)
  · obtain ⟨q, q1, -, -, -, -, q6⟩ := B.back H h2 tw tw' L he (B.dis i) hn
    obtain ⟨q', b1, b2, b3⟩ := B.idx (i - 1) q
    have hqi := B.R.inj q' i (by rw [b3, q1]) (by omega) (by omega)
    subst hqi
    -- `r (q + 1) = r (i + 1)`: `T` at the exit, by the arcs of `no_good`
    obtain ⟨p', c1, c2, c3⟩ := B.idx q' p
    rw [← c3] at he ht
    have c4 : p' ≠ q' + n := fun h => by rw [h, B.R.per] at he; exact H.irr _ he
    have c5 : p' + 1 ≠ q' + n := fun h => hi (by
      unfold Tp
      rw [show q' - 1 = p' - n by omega, ← B.R.per (p' - n), sub_add_cancel]; exact ht)
    have he' : E (r p') (r (q' + n)) := by rw [B.R.per]; exact he
    refine (B.no_good H h2 tw tw' L (by omega) (by omega) he').2.2 ?_
    rw [show q' + n + 1 = q' + 1 + n by ring, B.R.per, B.R.per]; exact ht

/-- a cycle that goes down along chords, with a letter `aba` after a chord, is impossible -/
lemma no_down {i q q' : ℤ} (he : E (r i) (r q)) (h1 : q < i - 1) (ht : T (r i) (r q) (r q')) (h3 : q' < q)
    (hd : Desc E r q' (i - n)) : False := by
  obtain ⟨s, g, g0, gs, hg⟩ := hd.seq
  have mono : ∀ j k, j ≤ k → k ≤ s → g k ≤ g j - (k - j) := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; omega
    | succ k hk ih => intro hks; have := ih (by omega); have := (hg k (by omega)).1; push_cast; omega
  let f : ℕ → ℤ := fun k => if k = 0 then i else if k = 1 then q else g (k - 2)
  have f0 : f 0 = i := rfl
  have f1 : f 1 = q := rfl
  have f2 : ∀ k, f (k + 2) = g k := fun k => by simp [f]
  have hc : ∀ k, k = 0 ∨ k = 1 ∨ ∃ j, k = j + 2 := fun k => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨k - 2, by omega⟩)]
  have dn : ∀ k < s + 2, f (k + 1) < f k ∧ E (r (f k)) (r (f (k + 1))) := by
    intro k hk
    rcases hc k with rfl | rfl | ⟨j, rfl⟩
    · rw [f0, f1]; exact ⟨by omega, he⟩
    · rw [f1, show 1 + 1 = 0 + 2 by rfl, f2, g0]; exact ⟨h3, L.arc _ _ _ ht⟩
    · rw [show j + 2 + 1 = j + 1 + 2 by omega, f2, f2]; exact hg j (by omega)
  have mf : ∀ j k, j < k → k ≤ s + 2 → f k < f j := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro h; exact (dn j (by omega)).1
    | succ k hk ih => intro h; exact (dn k (by omega)).1.trans (ih (by omega))
  have fN : f (s + 2) = i - n := by rw [f2, gs]
  have hlow : ∀ k < s + 2, i - n < f k := fun k hk => fN ▸ mf k (s + 2) hk le_rfl
  have hup : ∀ k ≤ s + 2, f k ≤ i := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    exacts [f0.le, (mf 0 k h hk).le]
  obtain ⟨r', R', T', hr'⟩ := Rg.mk' (E := E) (T := T) (N := s + 2) (by omega) (fun k => r (f k))
    (by
      rw [fN, f0, ← B.R.per (i - n), sub_add_cancel])
    (fun j hj k hk h => by
      have a1 := hlow j hj; have a2 := hlow k hk; have a3 := hup j hj.le; have a4 := hup k hk.le
      have := B.R.inj _ _ h (by omega) (by omega)
      rcases lt_trichotomy j k with h | h | h
      · have := mf j k h hk.le; omega
      · exact h
      · have := mf k j h hj.le; omega)
    (fun k hk => (dn k hk).2)
    (Or.inl ⟨1, le_rfl, by omega, by
      change T (r (f 0)) (r (f 1)) (r (f (0 + 2)))
      rw [f0, f1, f2, g0]; exact ht⟩)
  have B' : Best E T (s + 2) r' K := ⟨R', T', B.con, fun j => by
    obtain ⟨k, -, h⟩ := hr' j; rw [h]; exact B.dis _, B.max⟩
  rcases B'.all H h2 tw tw' L (r (i - 1)) with h | ⟨j, hj⟩
  · exact B.dis _ h
  · obtain ⟨k, hk, h⟩ := hr' j
    rw [h] at hj
    have a1 := hlow k hk; have a3 := hup k hk.le
    have a5 := hlow 1 (by omega)
    rw [f1] at a5
    have h5 := B.R.inj _ _ hj (by omega) (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [f0] at h5; omega
    · have : f k ≤ q := by
        rcases (by omega : k = 1 ∨ 1 < k) with rfl | h
        exacts [f1.le, f1 ▸ (mf 1 k h hk.le).le]
      omega

/-- If every gap has an arm, one can go down all the way. -/
lemma down_all (hall : ∀ t, Tp T r t → ∃ t' q, Prev T r t' t ∧ Arm E T r t' t q) (d : ℕ) :
    ∀ t, Tp T r t → Tp T r (t - d) → Desc E r t (t - d) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t ht ht'
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, sub_zero]; exact .refl _
    obtain ⟨t', q, ⟨p1, p2, p3⟩, ha⟩ := hall t ht
    have h3 : t - d ≤ t' := by by_contra h; exact p3 _ (not_le.1 h) (by omega) ht'
    have h4 := ih (t' - (t - d)).toNat (by omega) t' p1 (by
      rwa [show t' - ((t' - (t - d)).toNat : ℤ) = t - d by omega])
    rw [show t' - ((t' - (t - d)).toNat : ℤ) = t - d by omega] at h4
    exact ha.desc.1.trans h4

/-- If every gap has an arm, all arms are single chords. -/
lemma arms_single (hall : ∀ t, Tp T r t → ∃ t' q, Prev T r t' t ∧ Arm E T r t' t q) {t t' q : ℤ}
    (ht : Tp T r t) (hp : Prev T r t' t) (ha : Arm E T r t' t q) : q = t' := by
  cases ha with
  | last => rfl
  | step _ _ q' h hi _ ht2 ha' =>
    exfalso
    have h3 : t - n ≤ t' := by
      by_contra h
      exact hp.2.2 _ (not_le.1 h) (by have := B.R.pos; omega) ((B.tp_per' t).2 ht)
    have h4 := B.down_all H h2 tw tw' L hall (t' - (t - n)).toNat t' hp.1 (by
      rw [show t' - ((t' - (t - n)).toNat : ℤ) = t - n by omega]; exact (B.tp_per' t).2 ht)
    rw [show t' - ((t' - (t - n)).toNat : ℤ) = t - n by omega] at h4
    have h5 := ha'.desc
    exact B.no_down H h2 tw tw' L h hi ht2 (by omega) (h5.2.1.trans h4)

/-- **The case that every gap has an arm**: all arms are single chords, the cycle made of them has
no letter `aba`, and `R` has at least three letters `aba`. -/
theorem all_arms (hall : ∀ t, Tp T r t → ∃ t' q, Prev T r t' t ∧ Arm E T r t' t q) :
    (∀ t t' q, Tp T r t → Prev T r t' t → Arm E T r t' t q → q = t') ∧
    ∀ t t' t'', Tp T r t → Prev T r t' t → Prev T r t'' t' →
      ¬ T (r t) (r t') (r t'') ∧ t - n < t'' := by
  refine ⟨fun t t' q => B.arms_single H h2 tw tw' L hall, fun t t' t'' ht hp hp' => ?_⟩
  have chord : ∀ t t', Tp T r t → Prev T r t' t → E (r t) (r t') ∧ t' < t - 1 := by
    intro t t' ht hp
    obtain ⟨u, q, hu, ha⟩ := hall t ht
    have : u = t' := by
      rcases lt_trichotomy u t' with h | h | h
      · exact absurd hp.1 (hu.2.2 _ h hp.2.1)
      · exact h
      · exact absurd hu.1 (hp.2.2 _ h hu.2.1)
    subst this
    have h3 := B.arms_single H h2 tw tw' L hall ht hu ha
    have h4 := ha.desc
    rw [h3] at h4; exact ⟨h4.2.2.2.1, h4.2.2.1⟩
  obtain ⟨c1, c2⟩ := chord t t' ht hp
  obtain ⟨c3, c4⟩ := chord t' t'' hp.1 hp'
  have htn := (B.tp_per' t).2 ht
  have hr : r (t - n) = r t := by rw [← B.R.per (t - n), sub_add_cancel]
  have hn := B.R.pos
  have a1 : t - n < t' := by
    rcases lt_trichotomy (t - n) t' with h | h | h
    · exact h
    · rw [← h, hr] at c1; exact absurd c1 (H.irr _)
    · exact absurd htn (hp.2.2 _ h (by omega))
  have a2 : t - n < t'' := by
    rcases lt_trichotomy (t - n) t'' with h | h | h
    · exact h
    · rw [← h, hr] at c3; exact absurd c3 (h2 _ _ c1)
    · exact absurd htn (hp'.2.2 _ h a1)
  refine ⟨fun h => ?_, a2⟩
  have h4 := B.down_all H h2 tw tw' L hall (t'' - (t - n)).toNat t'' hp'.1 (by
    rwa [show t'' - ((t'' - (t - n)).toNat : ℤ) = t - n by omega])
  rw [show t'' - ((t'' - (t - n)).toNat : ℤ) = t - n by omega] at h4
  exact B.no_down H h2 tw tw' L c1 c2 h (by omega) h4

end Best

/-- the arcs reached from the first arc `r t → x` by going on with the letter `aba` -/
inductive Reach (T : V → V → V → Prop) (r : ℤ → V) (t : ℤ) (x : V) : V → V → Prop
  | start : Reach T r t x (r t) x
  | snoc (u w : V) (j : ℤ) (h : Reach T r t x u (r j)) (hj : ¬ Tp T r j) (ht : T u (r j) w) (hu : u ≠ r (j - 1))
      (hw : w ≠ r (j + 1)) : Reach T r t x (r j) w

lemma Reach.lk {r : ℤ → V} {t : ℤ} {x u v : V} (h : Reach T r t x u v) :
    Relation.ReflTransGen (Lk E T r) (r t, x) (u, v) := by
  induction h with
  | start => exact .refl
  | snoc u w j _ hj ht hu hw ih => exact ih.tail (.pass j u w hj ht hu hw)

namespace Best
variable {n : ℕ} {r : ℤ → V} {K : Finset V} (B : Best E T n r K)
include B

lemma reach_inj (L : Letters E T) {t : ℤ} (ht : Tp T r t) {x y : V} {u v : V} (h : Reach T r t x u v) (h' : Reach T r t y u v) :
    x = y := by
  induction h with
  | start =>
    generalize hu : r t = u at h'
    cases h' with
    | start => rfl
    | snoc u w j _ hj => exact absurd ((B.tp_vertex hu).1 ht) hj
  | snoc u w j h1 hj ht1 hu1 hw1 ih =>
    generalize hu : r j = z at h'
    cases h' with
    | start => exact absurd ((B.tp_vertex hu).2 ht) hj
    | snoc u' w j' h2 hj' ht2 =>
      rw [← hu] at h2 ht2
      rw [L.inj _ _ _ _ ht1 ht2] at ih
      exact ih h2

variable (H : ArcTr G E 3) (h2 : ∀ x y, E x y → ¬ E y x) (tw : ∀ x y, (∀ z, E x z ↔ E y z) → x = y)
    (tw' : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (L : Letters E T)
include H h2 tw tw' L

/-- Going on with the letter `aba` from a chord, one reaches `K` or the previous `aba` of the cycle. -/
lemma go {t t' : ℤ} (hp : Prev T r t' t) {x : V} (d : ℕ) : ∀ i v, i ≤ t → t' < i → (i - t').toNat ≤ d →
    Reach T r t x (r i) v → E (r i) v → v ≠ r (i + 1) →
    (∃ u z, Reach T r t x u z ∧ z ∈ K ∧ u ∉ K) ∨ ∃ q, r q = v ∧ Arm E T r t' i q := by
  induction d with
  | zero => intro i v h1 h3 h4; omega
  | succ d ih =>
    intro i v h1 h3 h4 hr he hne
    by_cases hv : v ∈ K
    · exact Or.inl ⟨_, v, hr, hv, B.dis i⟩
    obtain ⟨q, rfl, q1, q2, q3, -, q4⟩ := B.back H h2 tw tw' L he hv hne
    have q5 : t' ≤ q := by by_contra h; exact q3 t' (not_le.1 h) h3 hp.1
    rcases q5.eq_or_lt with rfl | q5
    · exact Or.inr ⟨_, rfl, .last i he q2 hne⟩
    have hq : ¬ Tp T r q := hp.2.2 q q5 (by omega)
    obtain ⟨w, hw⟩ := L.ex _ _ he
    have hw1 : w ≠ r (q + 1) := fun h => q4 (h ▸ hw)
    have hi1 : r i ≠ r (q - 1) := fun h => by
      have := B.R.inj i (q - 1 + n) (by rw [B.R.per, h]) (by omega) (by omega)
      exact hne (by rw [show i + 1 = q + n by omega, B.R.per])
    rcases ih q w (by omega) q5 (by omega) (.snoc _ _ q hr hq hw hi1 hw1) (L.arc _ _ _ hw) hw1 with h | ⟨q', rfl, ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, rfl, .step i q q' he q2 hne hw ha⟩

/-- the two arcs off the cycle at a letter `aba` -/
lemma two_outs (t : ℤ) : ∃ x y, x ≠ y ∧ x ≠ r (t + 1) ∧ y ≠ r (t + 1) ∧ E (r t) x ∧ E (r t) y ∧
    ∀ w, E (r t) w → w = r (t + 1) ∨ w = x ∨ w = y := by
  obtain ⟨x, y, a, b, c, d, e, f⟩ := H.outs (B.R.arc t)
  exact ⟨x, y, c, a, b, d, e, f⟩

/-- **Proposition 9.** Let `C` be a nonempty set of arcs off the cycle that is closed in the toggled
graph and does not meet `K` (for example a cycle of the toggled graph). Then at some letter `aba` of
`R`, at position `t`, both arcs out off the cycle lie in `C` and start arms, and the gap of some other
letter `aba` has no arm. -/
theorem prop9 (C : V × V → Prop) (hne : ∃ e, C e) (hcl : ∀ e f, C e → Lk E T r e f → C f)
    (hC : ∀ u v, C (u, v) → E u v ∧ u ∉ K ∧ v ∉ K ∧ ∀ i, r i = u → v ≠ r (i + 1)) :
    (∃ t t' q q', Tp T r t ∧ Prev T r t' t ∧ r q ≠ r q' ∧ C (r t, r q) ∧ C (r t, r q') ∧
      Arm E T r t' t q ∧ Arm E T r t' t q') ∧
    ∃ t, Tp T r t ∧ ∀ t' q, Prev T r t' t → ¬ Arm E T r t' t q := by
  -- go backwards to a letter `aba`
  have up : ∀ d : ℕ, ∀ i v, Tp T r (i + d) → C (r i, v) → ∃ t x, Tp T r t ∧ C (r t, x) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i v hd hc
      by_cases hi : Tp T r i
      · exact ⟨i, v, hi, hc⟩
      obtain ⟨he, -, hvK, hv⟩ := hC _ _ hc
      have hv1 := hv i rfl
      obtain ⟨g, hg⟩ := L.ex' _ _ he
      have hg1 : g ≠ r (i - 1) := fun h => hvK (B.out_K H h2 tw tw' L hi (h ▸ hg))
      have hcg := hcl _ _ hc (.pass' i g v hi hg hg1 hv1)
      obtain ⟨hge, hgK, -, hg2⟩ := hC _ _ hcg
      obtain ⟨p, rfl⟩ := (B.all H h2 tw tw' L g).resolve_left hgK
      obtain ⟨p', c1, c2, c3⟩ := B.idx i p
      rw [← c3] at hge hcg hg1
      have c4 : p' ≠ i + n := fun h => by rw [h, B.R.per] at hge; exact H.irr _ hge
      have c5 : p' + 1 ≠ i + n := fun h => hg1 (by
        rw [show i - 1 = p' - n by omega, ← B.R.per (p' - n), sub_add_cancel])
      have he' : E (r p') (r (i + n)) := by rw [B.R.per]; exact hge
      have c6 := (B.no_good H h2 tw tw' L (by omega) (by omega) he').1
      have c7 : p' ≤ i + d := by
        by_contra h
        have d0 : d ≠ 0 := by rintro rfl; exact hi (by simpa using hd)
        exact c6 (i + d + n) (by omega) (by omega) ((B.tp_per _).2 hd)
      exact ih (i + d - p').toNat (by omega) p' _ (by rwa [show p' + ((i + d - p').toNat : ℤ) = i + d by omega]) hcg
  obtain ⟨t, x, ht, hx⟩ : ∃ t x, Tp T r t ∧ C (r t, x) := by
    obtain ⟨⟨u, v⟩, hc⟩ := hne
    obtain ⟨-, hu, -, -⟩ := hC _ _ hc
    obtain ⟨i, rfl⟩ := (B.all H h2 tw tw' L u).resolve_left hu
    obtain ⟨j, hj⟩ := B.hT
    obtain ⟨q, q1, q2, q3⟩ := B.idx i j
    exact up (q - i).toNat i v (by rw [show i + ((q - i).toNat : ℤ) = q by omega]; exact (B.tp_vertex q3).2 hj) hc
  obtain ⟨x', y', a1, a2, a3, a4, a5, a6⟩ := B.two_outs H h2 tw tw' L t
  have hboth : C (r t, x') ∧ C (r t, y') := by
    have hx1 := (hC _ _ hx).2.2.2 t rfl
    rcases (a6 x (hC _ _ hx).1).resolve_left hx1 with rfl | rfl
    · exact ⟨hx, hcl _ _ hx (.outs t _ _ ht a4 a5 a1 a2 a3)⟩
    · exact ⟨hcl _ _ hx (.outs t _ _ ht a5 a4 a1.symm a3 a2), hx⟩
  obtain ⟨t', hp⟩ := B.exists_prev t
  have arm : ∀ x, C (r t, x) → ∃ q, r q = x ∧ Arm E T r t' t q := by
    intro x hx
    have hx0 := hC _ _ hx
    refine (B.go H h2 tw tw' L hp _ t x le_rfl hp.2.1 le_rfl .start hx0.1 (hx0.2.2.2 t rfl)).resolve_left ?_
    rintro ⟨u, z, hr, hz, -⟩
    have : C (u, z) := by
      have key : ∀ e f, Relation.ReflTransGen (Lk E T r) e f → C e → C f := fun e f h he => by
        induction h with
        | refl => exact he
        | tail _ h ih => exact hcl _ _ ih h
      exact key _ _ hr.lk hx
    exact (hC _ _ this).2.2.1 hz
  obtain ⟨q, rfl, hq⟩ := arm x' hboth.1
  obtain ⟨q', rfl, hq'⟩ := arm y' hboth.2
  refine ⟨⟨t, t', q, q', ht, hp, a1, hboth.1, hboth.2, hq, hq'⟩, ?_⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ t, Tp T r t → ∃ t' q, Prev T r t' t ∧ Arm E T r t' t q := hcon
  exact a1 (by rw [B.arms_single H h2 tw tw' L hall ht hp hq, B.arms_single H h2 tw tw' L hall ht hp hq'])

omit H h2 tw tw' L in
/-- The cycles of the toggled graph can be **directed consistently**: there is a sign `ε` for each point
of `K` such that points joined by an arc have the same sign, and a path of the toggled graph that
leaves `K` and comes back joins ends that fit. (Go along the cycle in its direction. At a point of `K`
with sign `true` one arrives along arcs in and leaves along arcs out; with sign `false` the other way
round. So a path that ends in two arcs into `K` needs different signs, and so on.) -/
structure Dir (E : V → V → Prop) (T : V → V → V → Prop) (r : ℤ → V) (K : Finset V) (ε : V → Bool) : Prop where
  arc : ∀ x ∈ K, ∀ y ∈ K, E x y → ε x = ε y
  ins : ∀ u z u' z', u ∉ K → u' ∉ K → z ∈ K → z' ∈ K → (u, z) ≠ (u', z') →
    Relation.ReflTransGen (Lk E T r) (u, z) (u', z') → ε z ≠ ε z'
  outs : ∀ u z u' z', u ∈ K → u' ∈ K → z ∉ K → z' ∉ K → (u, z) ≠ (u', z') →
    Relation.ReflTransGen (Lk E T r) (u, z) (u', z') → ε u ≠ ε u'
  mixed : ∀ u z u' z', u ∉ K → z ∈ K → u' ∈ K → z' ∉ K →
    Relation.ReflTransGen (Lk E T r) (u, z) (u', z') → ε z = ε u'

/-- **Proposition 10.** If some gap has no arm, the cycles cannot be directed consistently. -/
theorem prop10 {t : ℤ} (ht : Tp T r t) (hno : ∀ t' q, Prev T r t' t → ¬ Arm E T r t' t q) (ε : V → Bool) :
    ¬ Dir E T r K ε := by
  intro hD
  obtain ⟨x, y, a1, a2, a3, a4, a5, a6⟩ := B.two_outs H h2 tw tw' L t
  obtain ⟨t', hp⟩ := B.exists_prev t
  have key : ∀ x, E (r t) x → x ≠ r (t + 1) → ∃ u z, Reach T r t x u z ∧ z ∈ K ∧ u ∉ K := by
    intro x hx hne
    refine (B.go H h2 tw tw' L hp _ t x le_rfl hp.2.1 le_rfl .start hx hne).resolve_right ?_
    rintro ⟨q, -, ha⟩; exact hno t' q hp ha
  obtain ⟨u, z, b1, b2, b3⟩ := key x a4 a2
  obtain ⟨u', z', c1, c2, c3⟩ := key y a5 a3
  refine hD.ins u z u' z' b3 c3 b2 c2 (fun h => a1 ?_) ?_ (B.con.const ε hD.arc z b2 z' c2)
  · rw [Prod.mk.injEq] at h
    rw [← h.1, ← h.2] at c1
    exact B.reach_inj L ht b1 c1
  · have s : ∀ {e f}, Relation.ReflTransGen (Lk E T r) e f → Relation.ReflTransGen (Lk E T r) f e := by
      intro e f h
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact (Relation.ReflTransGen.single h.symm).trans ih
    exact ((s (b1.lk (E := E))).tail (.outs t x y ht a4 a5 a1 a2 a3)).trans (c1.lk (E := E))

/-- **Lemma 8.** A ring with a letter `aba` outside `K` passes through all points outside `K`. -/
theorem lemma8 {n' : ℕ} {w : ℤ → V} (hw : Rg E n' w) (ht : HasT T w) (hK : ∀ i, w i ∉ K) (v : V) (hv : v ∉ K) :
    ∃ i, w i = v :=
  ((⟨hw, ht, B.con, hK, B.max⟩ : Best E T n' w K).all H h2 tw tw' L v).resolve_left hv

/-- In Proposition 9, `R` has at least two letters `aba`. -/
theorem prop9_two (C : V × V → Prop) (hne : ∃ e, C e) (hcl : ∀ e f, C e → Lk E T r e f → C f)
    (hC : ∀ u v, C (u, v) → E u v ∧ u ∉ K ∧ v ∉ K ∧ ∀ i, r i = u → v ≠ r (i + 1)) :
    ∃ t t₁, Tp T r t ∧ Tp T r t₁ ∧ r t ≠ r t₁ := by
  obtain ⟨⟨t, t', q, q', h1, h3, -, -, -, ha, -⟩, t₁, h4, h5⟩ := B.prop9 H h2 tw tw' L C hne hcl hC
  refine ⟨t, t₁, h1, h4, fun h => ?_⟩
  obtain ⟨s, rfl, hs⟩ := B.R.shift h
  have hs' : ∀ j, Tp T r (j + s) ↔ Tp T r j := fun j => by
    unfold Tp
    rw [show j + s - 1 = j - 1 + s by ring, show j + s + 1 = j + 1 + s by ring, hs, hs, hs]
  refine h5 (t' + s) (q + s) ⟨(hs' _).2 h3.1, by have := h3.2.1; omega, fun i i1 i2 hi => ?_⟩ (ha.shift hs)
  exact h3.2.2 (i - s) (by omega) (by omega) ((hs' _).1 (by rwa [sub_add_cancel]))

end Best

/-- **Proposition 3** of section 5. Let a ring with a letter `aba` have no chord, and let the set `K` of
points outside it be connected. Then every arc that is not on the ring has an end in `K`, so every cycle of
the toggled graph meets `K`, and the cycles cannot be directed consistently. -/
theorem prop3 (H : ArcTr G E 3) {n : ℕ} {r : ℤ → V} {K : Finset V} (R : Rg E n r) (hT : HasT T r) (hcon : Con E K)
    (hK : ∀ v, v ∈ K ↔ ∀ i, r i ≠ v) (hch : ∀ i j, E (r i) (r j) → r j = r (i + 1)) :
    (∀ u v, E u v → (∀ i, r i = u → v ≠ r (i + 1)) → u ∈ K ∨ v ∈ K) ∧ ∀ ε, ¬ Best.Dir E T r K ε := by
  constructor
  · intro u v he hv
    by_contra hc
    rw [hK, hK] at hc
    push Not at hc
    obtain ⟨⟨i, rfl⟩, j, rfl⟩ := hc
    exact hv i rfl (hch i j he)
  · obtain ⟨t, ht⟩ := hT
    obtain ⟨x, y, a, b, c, d, e, -⟩ := H.outs (R.arc t)
    have key : ∀ x, E (r t) x → x ≠ r (t + 1) → x ∈ K := fun x hx hne => (hK x).2 fun i hi => by
      subst hi; exact hne (hch t i hx)
    have hx := key x d a; have hy := key y e b
    have hr : r t ∉ K := fun h => (hK _).1 h t rfl
    intro ε hD
    exact hD.ins (r t) x (r t) y hr hr hx hy (fun h => c (Prod.mk.inj h).2)
      (.single (.outs t x y ht d e c a b)) (hcon.const ε hD.arc x hx y hy)

end Tutte

#print axioms Tutte.Best.prop9
#print axioms Tutte.Best.prop10
#print axioms Tutte.prop3
#print axioms Tutte.Best.prop9_two
#print axioms Tutte.Best.lemma8
#print axioms Tutte.Best.all_arms
