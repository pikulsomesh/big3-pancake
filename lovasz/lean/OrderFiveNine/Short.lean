import OrderFiveNine.Relations

/-! Which relations with 3 or 4 letters `a` can hold: all but a list, the open ones, are excluded. A table says for which
pairs of paths with at most two steps an open relation gives equal ends. -/

namespace OrderFiveNine

universe u

open OrderSix PathTheorem OrderFive

def bits (L : List ℕ) : ℕ := L.foldr (fun n s => Nat.lor s (Nat.shiftLeft 1 n)) 0

lemma testBit_bits {L : List ℕ} {i : ℕ} : Nat.testBit (bits L) i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons m L ih =>
    change Nat.testBit (bits L ||| 1 <<< m) i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]; tauto

/-- a bit, as the kernel computes it fast -/
def bit (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1
lemma bit_eq (m i : ℕ) : bit m i = Nat.testBit m i := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by unfold bit; rw [show Nat.mod (Nat.shiftRight m i) 2 = 1 from h]; rfl⟩

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: l, y :: l' => Nat.beq x y && eqL l l'
  | _, _ => false
lemma eqL_spec : ∀ {l l' : List ℕ}, eqL l l' = true → l = l'
  | [], [], _ => rfl
  | x :: l, y :: l', h => by
    rw [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_spec h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

/-- the data for the relations with 3 or 4 letters `a` -/
structure Tab where
  /-- the numbers of the excluded relations, as bits -/
  ex : ℕ
  /-- the open relations, and for each one the pairs of paths that get equal ends -/
  opens : List (ℕ × List ℕ)

/-- the open relation `n` has the pair of paths `t` in its list -/
def isOpen (t n : ℕ) (L : List (ℕ × List ℕ)) : Bool := L.any fun o => Nat.beq o.1 n && o.2.any (Nat.beq t)

/-- the reduced relation is impossible, or it is an open relation with `t` in its list -/
def tup (m : ℕ) (T : Tab) (t : ℕ) (r : Bool × List ℕ) : Bool :=
  bif r.1 then
    match r.2 with
    | [] => false
    | [_] => true
    | [y, _] => !Nat.beq y 0
    | l => (fun k => (fun n => eqL (dig n) k && (bit T.ex n || isOpen t n T.opens)) (enc k)) (canon m l)
  else !Nat.beq (r.2.headD 0) 0

/-- the relation for equal ends of the path with steps `d`, `e + 2` and the path with steps `dz`, `f + 2`, where `e` or `f`
equal to `2m - 2` stands for no second step -/
def wd (m z e f y : ℕ) : List ℕ :=
  (bif Nat.beq e (Nat.sub (Nat.mul 2 m) 2) then [] else [invD m (Nat.add e 2)]) ++
    z :: ((bif Nat.beq f (Nat.sub (Nat.mul 2 m) 2) then [] else [Nat.add f 2]) ++ [y])
def key (z e f : ℕ) : ℕ := Nat.add (Nat.mul 1024 z) (Nat.add (Nat.mul 32 e) f)

def par (l : List ℕ) : Bool := Nat.beq (Nat.mod (Nat.add l.sum l.length) 2) 1

def allN (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i r => p i && r) n
lemma allN_spec {p : ℕ → Bool} {n : ℕ} (h : allN n p = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (p n && allN n p) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    exacts [ih h'.2 h1, h'.1]

/-- all relations for one `z` -/
def tabOk (m : ℕ) (T : Tab) (z : ℕ) : Bool :=
  allN (Nat.sub (Nat.mul 2 m) 1) fun e => allN (Nat.sub (Nat.mul 2 m) 1) fun f =>
    (Nat.beq z 0 && Nat.beq e f) || allN (Nat.mul 2 m) fun y => (fun l => par l || tup m T (key z e f) (red m 12 l)) (wd m z e f y)

/-- the number of pairs of paths for the first difference `z` in the lists of the relations in `M` -/
def cc (T : Tab) (M z : ℕ) : ℕ :=
  ((List.range T.opens.length).map fun i => bif bit M i then ((T.opens.getD i (0, [])).2.filter fun t => Nat.beq (Nat.div t 1024) z).length else 0).sum

/-- `κ` bounds the number of pairs of paths with equal ends through two of `n` exits, if there are `w z` such pairs for
two exits with the difference `z` -/
def KB (m : ℕ) (w κ : ℕ → ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ d ∈ S, d < 2 * m) → ∑ d ∈ S, ∑ d' ∈ S, w (mulD m (invD m d) d') ≤ κ S.card

/-- the bounds for the number of elements that leave a set `C`, for the number of those among them for which also the other edge
of the triple leaves `C`, for the size of `C`, and for the size of the ball of radius 2 -/
def Em (m : ℕ) : ℕ := 4 * (m - 1) ^ 2
def Lm (m : ℕ) : ℕ := 2 * m - 2
def Nm (m : ℕ) : ℕ := if m = 9 then 51 else 22
def Bm (m : ℕ) : ℕ := if m = 9 then 150 else 66

/-- a linear bound that excludes a set of `n` points -/
def capAt (m : ℕ) (κ : ℕ → ℕ) (n α β : ℕ) : Bool :=
  (List.range (Nat.min n (2 * m + 1))).all (fun d => Nat.ble (α * d + κ d + 4 * d) (β + 4 * m + 2 * (d * d) + 2)) &&
    (Nat.blt (2 * (n * n) + 2 * Lm m + n * β + α * Em m) (α * (2 * m * n)) ||
      Nat.blt (2 * (2 * (n * n) + 2 * Lm m) + 2 * (n * β) + α * Lm m) (α * (2 * m * n)))

/-- the linear bounds for `n`, `n + 1`, … -/
def capL (m : ℕ) (κ : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, x :: r => capAt m κ n x.1 x.2 && capL m κ (n + 1) r

/-- the bound `κ` is good enough for the count -/
structure Cap (m : ℕ) (κ : ℕ → ℕ) : Prop where
  at' : ∀ n, 2 ≤ n → n ≤ Nm m → ∃ α β, capAt m κ n α β = true
  ball : κ (2 * m) + 2 * Bm m ≤ 2 * (2 * m * (2 * m - 1)) + 2

lemma capL_spec {m : ℕ} {κ : ℕ → ℕ} : ∀ {r : List (ℕ × ℕ)} {n : ℕ}, capL m κ n r = true → ∀ k, n ≤ k → k < n + r.length →
    ∃ α β, capAt m κ k α β = true
  | [], n, _, k, h1, h2 => by simp at h2; omega
  | x :: r, n, h, k, h1, h2 => by
    rw [capL, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact ⟨_, _, h.1⟩
    · exact capL_spec h.2 k h3 (by rw [List.length_cons] at h2; omega)

lemma Cap.of_list {m : ℕ} {κ : ℕ → ℕ} (r : List (ℕ × ℕ)) (h : capL m κ 2 r = true) (hr : Nm m < 2 + r.length)
    (hb : κ (2 * m) + 2 * Bm m ≤ 2 * (2 * m * (2 * m - 1)) + 2) : Cap m κ :=
  ⟨fun n h1 h2 => capL_spec h n h1 (by omega), hb⟩

section
variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

/-- the open relation number `i` holds -/
def Hol (T : Tab) (a b c : G) (i : ℕ) : Prop := i < T.opens.length ∧ ev a b c (cyc (dig (T.opens.getD i (0, [])).1)) = 1

lemma cyc_parity {χ : G →* ℤˣ} (X : Odd3 χ a b c) {l : List ℕ} (h : ev a b c (cyc l) = 1) : (l.sum + l.length) % 2 = 0 := by
  have h1 : (cyc l).length % 2 = (l.sum + l.length) % 2 := by
    clear h
    induction l with
    | nil => rfl
    | cons y l ih =>
      have h2 : (dw y).length % 2 = y % 2 := by
        unfold dw
        rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h, List.length_flatten] <;> omega
      rw [cyc, List.flatMap_cons, List.length_append, List.length_cons, List.sum_cons, List.length_cons]
      rw [cyc] at ih; omega
  rw [← h1]
  refine even_length X (fun g hg => ?_) h
  simp only [cyc, List.mem_flatMap] at hg
  obtain ⟨y, -, hg⟩ := hg
  rcases List.mem_cons.1 hg with rfl | hg
  · norm_num
  · unfold dw at hg
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hg
    rcases hg with ⟨l, ⟨-, rfl⟩, hg⟩ | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; omega
    · simp at hg; omega

/-- What the count uses: the relations with bits in `T.ex` do not hold, the table covers all pairs of paths, and the relations that
hold are in one set `M` with few pairs. -/
structure TabH (a b c : G) (m : ℕ) (T : Tab) : Prop where
  ex : ∀ n, bit T.ex n = true → ev a b c (cyc (dig n)) ≠ 1
  tab : ∀ z < 2 * m, tabOk m T z = true
  clique : ∃ M κ, (∀ i, Hol T a b c i → bit M i = true) ∧ KB m (cc T M) κ ∧ Cap m κ

variable (O : OkS a b c l m) {T : Tab} (hT : TabH a b c m T)
include O hT

lemma tup_spec {t : ℕ} {w : List ℕ} (hl : ∀ y ∈ w, y < 2 * m) (h : ev a b c (cyc w) = 1) (ht : tup m T t (red m 12 w) = true) :
    ∃ i, Hol T a b c i ∧ t ∈ (T.opens.getD i (0, [])).2 := by
  have a1 := O.I.a1
  have ha : a ∉ Subgroup.closure {b, c} := fun h => a1 (O.free a h (by rw [O.I.a2, one_mul]; exact h))
  obtain ⟨hv, hr⟩ := red_spec O 12 hl h
  generalize red m 12 w = r at hv hr ht
  obtain ⟨f, r⟩ := r
  cases f with
  | false =>
    simp only [Val, Bool.false_eq_true, if_false] at hv
    simp only [tup, cond_false, Bool.not_eq_true'] at ht
    refine (dw_ne O.I (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false ht)) ?_ hv).elim
    rw [O.hm]
    cases r with
    | nil => have := O.pos; simp; omega
    | cons y r => exact hr y (by simp)
  | true =>
    simp only [Val, if_true] at hv
    have gen : ∀ k, k = canon m r → (eqL (dig (enc k)) k && (bit T.ex (enc k) || isOpen t (enc k) T.opens)) = true →
        ∃ i, Hol T a b c i ∧ t ∈ (T.opens.getD i (0, [])).2 := by
      intro k hk h1
      rw [Bool.and_eq_true, Bool.or_eq_true] at h1
      obtain ⟨h1, h2⟩ := h1
      have h3 : ev a b c (cyc (dig (enc k))) = 1 := by rw [eqL_spec h1, hk]; exact canon_spec O hr hv
      rcases h2 with h2 | h2
      · exact (hT.ex _ h2 h3).elim
      · obtain ⟨o, ho, h4⟩ := List.any_eq_true.1 h2
        rw [Bool.and_eq_true] at h4
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
        have e : T.opens.getD i (0, []) = T.opens[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        refine ⟨i, ⟨hi, ?_⟩, ?_⟩ <;> rw [e]
        · rw [Nat.eq_of_beq_eq_true h4.1]; exact h3
        · obtain ⟨t', ht', h5⟩ := List.any_eq_true.1 h4.2
          rw [Nat.eq_of_beq_eq_true h5]; exact ht'
    match r, hv, hr, ht, gen with
    | [], _, _, ht, _ => simp [tup] at ht
    | [y], hv, _, _, _ =>
      rw [cyc_cons, cyc_nil, mul_one] at hv
      refine (ha ?_).elim
      rw [mul_eq_one_iff_eq_inv.1 hv]; exact inv_mem (dw_mem y)
    | [y, z], hv, hr, ht, _ =>
      rw [cyc_cons, cyc_cons, cyc_nil, mul_one, ← mul_assoc] at hv
      have h0 : y ≠ 0 := Nat.ne_of_beq_eq_false (by simpa [tup] using ht)
      refine (dw_ne O.I (Nat.pos_of_ne_zero h0) (by rw [O.hm]; exact hr y (by simp)) (O.free _ (dw_mem y) ?_)).elim
      rw [mul_eq_one_iff_eq_inv.1 hv]; exact inv_mem (dw_mem z)
    | x :: y :: z :: r, _, _, ht, gen => exact gen _ rfl ht

/-- The reason for equal ends. -/
lemma reason {χ : G →* ℤˣ} (X : Odd3 χ a b c) {z e f y : ℕ} (hz : z < 2 * m) (he : e < 2 * m - 1) (hf : f < 2 * m - 1) (hy : y < 2 * m)
    (h0 : ¬ (z = 0 ∧ e = f)) (h : ev a b c (cyc (wd m z e f y)) = 1) :
    ∃ i, Hol T a b c i ∧ key z e f ∈ (T.opens.getD i (0, [])).2 := by
  have h1 := allN_spec (allN_spec (hT.tab z hz) he) hf
  rw [Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with h1 | h1
  · exact absurd ⟨Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2⟩ h0
  have h2 := allN_spec h1 hy
  simp only [Bool.or_eq_true] at h2
  rcases h2 with h2 | h2
  · have h3 := cyc_parity X h
    have h4 : ((wd m z e f y).sum + (wd m z e f y).length) % 2 = 1 := Nat.eq_of_beq_eq_true h2
    omega
  · refine tup_spec O hT ?_ h h2
    have p := O.pos
    intro w hw
    have k1 : ∀ e, e < 2 * m - 1 → Nat.beq e (Nat.sub (Nat.mul 2 m) 2) = false → e + 2 < 2 * m := by
      intro e he h
      have := Nat.ne_of_beq_eq_false h
      change e ≠ 2 * m - 2 at this; omega
    simp only [wd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | hw | rfl
    · cases h5 : Nat.beq e (Nat.sub (Nat.mul 2 m) 2) with
      | true => rw [h5] at hw; simp at hw
      | false =>
        rw [h5, cond_false, List.mem_singleton] at hw
        rw [hw]; exact invD_lt O (k1 e he h5)
    · exact hz
    · cases h5 : Nat.beq f (Nat.sub (Nat.mul 2 m) 2) with
      | true => rw [h5] at hw; simp at hw
      | false =>
        rw [h5, cond_false, List.mem_singleton] at hw
        rw [hw]; exact k1 f hf h5
    · exact hy

end

end OrderFiveNine
