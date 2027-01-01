import EvenEight.TurnData
import EvenEight.Few12

/-! Relations `a x a y a z = 1` with `x, y, z ∈ D` when a reflection `r ∈ D` commutes with `a` and `b`, and
`|bc| = m` is even. Certificates settle all of them except for `x ∈ {1, b, r, rb}`. -/

namespace EvenEight

universe u

open HardCase PathTheorem TheoremD

/-- multiply the word `wd i` by a letter -/
def st (m i g : ℕ) : ℕ := if g = 1 + i % 2 then (i + 1) % (2 * m) else (i + 2 * m - 1) % (2 * m)

/-- the number of the word `wd i` with the value of `w` -/
def nf (m : ℕ) (w : List ℕ) : ℕ := w.foldl (st m) 0

/-- the reflection that commutes with `a`, or nothing -/
def rr (m e : ℕ) : List ℕ := if e = 1 then wd (m + 1) else []

/-- the relation for `i, j, k` with the reflection moved through the letters `a` -/
def var (m i j k e : ℕ) : List ℕ :=
  rel3 (nf m (rr m (e / 4 % 2) ++ wd i ++ rr m (e % 2)))
    (nf m (rr m (e % 2) ++ wd j ++ rr m (e / 2 % 2)))
    (nf m (rr m (e / 2 % 2) ++ wd k ++ rr m (e / 4 % 2)))

/-- the relations that hold in every group here -/
def rbase (m : ℕ) : List (List ℕ) :=
  [[0, 1, 0, 1, 0, 1], (List.replicate m [1, 2]).flatten, 0 :: (wd (m + 1) ++ 0 :: wd (m + 1))]

/-- One relation is settled by the certificate that `q` names. -/
def good1 (m : ℕ) (Cs : List Cert) (i j k q : ℕ) : Bool :=
  (i + j + k) % 2 == 0 || match Cs[q / 16 / 64]? with
    | none => false
    | some C => let w := C.rels.getD 3 []
      C.rels == rbase m ++ [w] &&
        (if q / 8 % 2 = 1 then w.reverse else w).rotate (q / 16 % 64) == var m i j k (q % 8)

/-- a test for all entries of a list, with their places -/
def allIdx {α : Type*} (p : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | n, x :: l => p n x && allIdx p (n + 1) l

lemma allIdx_get {α : Type*} {p : ℕ → α → Bool} : ∀ {l : List α} {n i : ℕ} {x : α},
    allIdx p n l = true → l[i]? = some x → p (n + i) x = true
  | [], _, _, _, _, h => by simp at h
  | y :: l, n, 0, x, h, h' => by
    rw [allIdx, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact h' ▸ h.1
  | y :: l, n, i + 1, x, h, h' => by
    rw [allIdx, Bool.and_eq_true] at h
    have := allIdx_get h.2 (by simpa using h')
    rwa [show n + 1 + i = n + (i + 1) by omega] at this

/-- All relations are settled. -/
def goodAll (m : ℕ) (Cs : List Cert) (ks : List (List (List ℕ))) : Bool :=
  ks.length == 2 * m && allIdx (fun i l => i < 2 || i == m || i == m + 1 ||
    l.length == 2 * m && allIdx (fun j l => l.length == 2 * m &&
      allIdx (fun k q => good1 m Cs i j k q) 0 l) 0 l) 0 ks

lemma goodAll_get {m : ℕ} {Cs : List Cert} {ks : List (List (List ℕ))} (h : goodAll m Cs ks = true)
    {i j k : ℕ} (hi : i < 2 * m) (hj : j < 2 * m) (hk : k < 2 * m) (hi' : 2 ≤ i) (h1 : i ≠ m)
    (h2 : i ≠ m + 1) : ∃ q, good1 m Cs i j k q = true := by
  rw [goodAll, Bool.and_eq_true, beq_iff_eq] at h
  have h3 := allIdx_get h.2 (List.getElem?_eq_getElem (h.1 ▸ hi))
  simp only [zero_add, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true] at h3
  have h4 := h3.resolve_left (by omega)
  have h5 := allIdx_get h4.2 (List.getElem?_eq_getElem (h4.1 ▸ hj))
  simp only [zero_add, beq_iff_eq, Bool.and_eq_true] at h5
  have h6 := allIdx_get h5.2 (List.getElem?_eq_getElem (h5.1 ▸ hk))
  rw [zero_add] at h6
  exact ⟨_, h6⟩

set_option maxRecDepth 100000 in
lemma rs8_ok : (rs8.all fun C => C.ok && decide (C.live.length ≤ 1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma ks8_ok : goodAll 8 rs8 ks8 = true := by decide +kernel

lemma wd_succ (i : ℕ) : wd (i + 1) = wd i ++ [1 + i % 2] := by simp [wd, List.range_succ]

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (I : Invs a b c) {m : ℕ} (h0 : 0 < m) (hm : (b * c) ^ m = 1)
include I

lemma ev_two (i : ℕ) : Cert.ev a b c (wd (2 * i)) = (b * c) ^ i := by
  induction i with
  | zero => simp [wd]
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, wd_succ, wd_succ, Cert.ev_append, Cert.ev_append, ih,
      show 1 + 2 * i % 2 = 1 by omega, show 1 + (2 * i + 1) % 2 = 2 by omega, pow_succ]
    simp [Cert.ev, Cert.lt, mul_assoc]

include h0 hm

lemma ev_st {i g : ℕ} (hi : i < 2 * m) (hg : g = 1 ∨ g = 2) :
    st m i g < 2 * m ∧ Cert.ev a b c (wd (st m i g)) = Cert.ev a b c (wd i) * Cert.lt a b c g := by
  have hsq := Cert.lt_sq I.a2 I.b2 I.c2
  have e : Cert.ev a b c (wd (2 * m)) = 1 := by rw [ev_two I, hm]
  refine ⟨by unfold st; split_ifs <;> exact Nat.mod_lt _ (by omega), ?_⟩
  unfold st
  split_ifs with h
  · have h1 : Cert.ev a b c (wd (i + 1)) = Cert.ev a b c (wd i) * Cert.lt a b c g := by
      rw [wd_succ, Cert.ev_append, ← h]; simp [Cert.ev]
    rw [← h1]
    rcases (by omega : i + 1 < 2 * m ∨ i + 1 = 2 * m) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2]
    · rw [h2, Nat.mod_self, e]; rfl
  · rcases i with _ | i
    · have h2 : g = 2 := by omega
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have h3 := wd_succ (2 * m - 1)
      rw [show 2 * m - 1 + 1 = 2 * m by omega, show 1 + (2 * m - 1) % 2 = 2 by omega] at h3
      rw [h3, Cert.ev_append] at e
      have h4 : Cert.ev a b c (wd (2 * m - 1)) * c = 1 := by simpa [Cert.ev, Cert.lt] using e
      rw [h2, eq_inv_of_mul_eq_one_left h4, inv_eq_of_mul_eq_one_left I.c2]
      simp [Cert.ev, wd, Cert.lt]
    · rw [show i + 1 + 2 * m - 1 = i + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        wd_succ, Cert.ev_append]
      have h2 : g = 1 + i % 2 := by omega
      rw [← h2]
      simp [Cert.ev, mul_assoc, hsq]

lemma ev_nf {w : List ℕ} (hw : ∀ g ∈ w, g = 1 ∨ g = 2) :
    nf m w < 2 * m ∧ Cert.ev a b c (wd (nf m w)) = Cert.ev a b c w := by
  have key : ∀ (w : List ℕ) (i : ℕ), (∀ g ∈ w, g = 1 ∨ g = 2) → i < 2 * m →
      w.foldl (st m) i < 2 * m ∧
        Cert.ev a b c (wd (w.foldl (st m) i)) = Cert.ev a b c (wd i) * Cert.ev a b c w := by
    intro w
    induction w with
    | nil => intro i _ hi; exact ⟨hi, by simp⟩
    | cons g w ih =>
      intro i hw hi
      obtain ⟨h1, h2⟩ := ev_st I h0 hm hi (hw g (by simp))
      obtain ⟨h3, h4⟩ := ih _ (fun g hg => hw g (by simp [hg])) h1
      exact ⟨h3, by rw [List.foldl_cons, h4, h2, Cert.ev_cons, mul_assoc]⟩
  have := key w 0 hw (by omega)
  simpa [wd, nf] using this

/-- The elements of `D` as words. -/
lemma exists_wd' (hD : D = Subgroup.closure {b, c}) {x : G} (hx : x ∈ D) :
    ∃ i < 2 * m, x = Cert.ev a b c (wd i) := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  rw [hD] at hx
  have key : ∀ y : G, (∃ i < 2 * m, y = Cert.ev a b c (wd i)) → ∀ s, (s = b ∨ s = c) →
      ∃ i < 2 * m, y * s = Cert.ev a b c (wd i) := by
    rintro _ ⟨i, hi, rfl⟩ s (rfl | rfl)
    · obtain ⟨h1, h2⟩ := ev_st I h0 hm hi (Or.inl rfl)
      exact ⟨_, h1, h2.symm⟩
    · obtain ⟨h1, h2⟩ := ev_st I h0 hm hi (Or.inr rfl)
      exact ⟨_, h1, h2.symm⟩
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨0, by omega, rfl⟩
  | mul_right x _ y hy h => exact key x h y hy
  | mul_inv_cancel x _ y hy h =>
    have : y⁻¹ = y := by rcases hy with rfl | rfl <;> assumption
    rw [this]; exact key x h y hy

end

lemma wd_mem (i : ℕ) : ∀ g ∈ wd i, g = 1 ∨ g = 2 := by
  intro g hg
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
  omega

lemma rr_mem (m e : ℕ) : ∀ g ∈ rr m e, g = 1 ∨ g = 2 := by
  unfold rr; split_ifs
  · exact wd_mem _
  · simp

lemma ev_rel3 (i j k : ℕ) : Cert.ev a b c (rel3 i j k) =
    a * Cert.ev a b c (wd i) * a * Cert.ev a b c (wd j) * a * Cert.ev a b c (wd k) := by
  rw [rel3, Cert.ev_cons, Cert.ev_append, Cert.ev_cons, Cert.ev_append, Cert.ev_cons]
  simp only [Cert.lt, mul_assoc]

/-- **Relations with three letters `a`.** -/
theorem card_le_of_rel3 [Finite G] (H : Pts a b c D) (I : Invs a b c) {m B : ℕ} (h0 : 0 < m)
    (hm : (b * c) ^ m = 1) (hr : a * Cert.ev a b c (wd (m + 1)) * a = Cert.ev a b c (wd (m + 1)))
    (hr2 : Cert.ev a b c (wd (m + 1)) * Cert.ev a b c (wd (m + 1)) = 1) {Cs : List Cert}
    {ks : List (List (List ℕ))} (hC : (Cs.all fun C => C.ok && decide (C.live.length ≤ B)) = true)
    (hks : goodAll m Cs ks = true) {i j k : ℕ} (hi : i < 2 * m) (hj : j < 2 * m) (hk : k < 2 * m)
    (hi' : 2 ≤ i) (h1 : i ≠ m) (h2 : i ≠ m + 1) (hodd : (i + j + k) % 2 = 1)
    (h : Cert.ev a b c (rel3 i j k) = 1) : Nat.card (G ⧸ D) ≤ B := by
  obtain ⟨q, hq⟩ := goodAll_get hks hi hj hk hi' h1 h2
  obtain ⟨r, hrr⟩ : ∃ r, r = Cert.ev a b c (wd (m + 1)) := ⟨_, rfl⟩
  rw [← hrr] at hr hr2
  have hra : ∀ e, Cert.ev a b c (rr m e) * a * Cert.ev a b c (rr m e) = a ∧
      Cert.ev a b c (rr m e) * Cert.ev a b c (rr m e) = 1 := by
    intro e
    unfold rr
    split_ifs
    · rw [← hrr]
      refine ⟨?_, hr2⟩
      nth_rw 1 [← hr]
      rw [mul_assoc (a * r) a a, I.a2, mul_one, mul_assoc, hr2, mul_one]
    · simp
  have hv : ∀ e, Cert.ev a b c (var m i j k e) = 1 := by
    intro e
    have hnf : ∀ e e' i, Cert.ev a b c (wd (nf m (rr m e ++ wd i ++ rr m e'))) =
        Cert.ev a b c (rr m e) * Cert.ev a b c (wd i) * Cert.ev a b c (rr m e') := fun e e' i => by
      rw [(ev_nf I h0 hm (w := rr m e ++ wd i ++ rr m e') (fun g hg => by
        rcases List.mem_append.1 hg with hg | hg
        · rcases List.mem_append.1 hg with hg | hg
          exacts [rr_mem _ _ g hg, wd_mem _ g hg]
        · exact rr_mem _ _ g hg)).2, Cert.ev_append, Cert.ev_append]
    rw [var, ev_rel3, hnf, hnf, hnf]
    rw [ev_rel3] at h
    obtain ⟨p1, p1'⟩ := hra (e % 2)
    obtain ⟨p2, -⟩ := hra (e / 2 % 2)
    obtain ⟨p3, p3'⟩ := hra (e / 4 % 2)
    generalize Cert.ev a b c (rr m (e % 2)) = r1 at *
    generalize Cert.ev a b c (rr m (e / 2 % 2)) = r2 at *
    generalize Cert.ev a b c (rr m (e / 4 % 2)) = r3 at *
    generalize Cert.ev a b c (wd i) = x at *
    generalize Cert.ev a b c (wd j) = y at *
    generalize Cert.ev a b c (wd k) = z at *
    have p4 : a * r3 = r3 * a := by
      nth_rw 1 [← p3]; rw [mul_assoc, p3', mul_one]
    calc a * (r3 * x * r1) * a * (r1 * y * r2) * a * (r2 * z * r3) =
        (a * r3) * x * (r1 * a * r1) * y * (r2 * a * r2) * z * r3 := by group
      _ = r3 * (a * x * a * y * a * z) * r3 := by rw [p1, p2, p4]; group
      _ = 1 := by rw [h, mul_one, p3']
  unfold good1 at hq
  rw [Bool.or_eq_true, beq_iff_eq] at hq
  have hq := hq.resolve_left (by omega)
  split at hq
  · exact absurd hq (by simp)
  rename_i C hCq
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  have h3 := List.all_eq_true.1 hC C (List.mem_of_getElem? hCq)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h3
  generalize C.rels.getD 3 [] = w at hq
  have hw : Cert.ev a b c w = 1 := by
    have h4 := hv (q % 8)
    rw [← hq.2] at h4
    -- rotate back
    have h5 : ∀ (u : List ℕ) (n : ℕ), Cert.ev a b c (u.rotate n) = 1 → Cert.ev a b c u = 1 := by
      intro u n hu
      rw [← List.rotate_mod] at hu
      have h6 := Cert.ev_rotate hu (u.length - n % u.length)
      rcases u.eq_nil_or_concat with rfl | ⟨_, _, hu'⟩
      · rfl
      have h7 : n % u.length ≤ u.length := (Nat.mod_lt _ (by rw [hu']; simp)).le
      rwa [List.rotate_rotate, Nat.add_sub_cancel' h7, List.rotate_length] at h6
    have h6 := h5 _ _ h4
    split_ifs at h6
    · rwa [Cert.ev_reverse I.a2 I.b2 I.c2, inv_eq_one] at h6
    · exact h6
  refine (Cert.sound I.a2 I.b2 I.c2 C H.b_mem H.c_mem H.gen (fun s hs => ?_) h3.1).trans h3.2
  rw [hq.1] at hs
  simp only [rbase, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · have h4 : a * b * a = b * a * b := by simpa [mul_assoc] using H.braid
    simp only [Cert.ev, Cert.lt, List.map, List.prod_cons, List.prod_nil, mul_one]
    calc a * (b * (a * (b * (a * b)))) = (a * b * a) * (b * a * b) := by group
      _ = (a * b * a) * (a * b * a) := by rw [h4]
      _ = a * b * (a * a) * b * a := by group
      _ = 1 := by rw [I.a2, mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  · rw [← hm]
    clear * -
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, Cert.ev_append, ih, pow_succ']
      simp [Cert.ev, Cert.lt]
  · rw [Cert.ev_cons, Cert.ev_append, Cert.ev_cons, ← hrr]
    simp only [Cert.lt]
    rw [← mul_assoc, ← mul_assoc, hr, hr2]
  · exact hw

end EvenEight
