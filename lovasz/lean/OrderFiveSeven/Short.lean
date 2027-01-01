import OrderFiveSeven.Relations

/-! Which relations with 3 or 4 letters `a` can hold (section 3 of `ORDER57.md`): all but a short list, the open ones,
are excluded, and the open relations that hold are contained in one of the sets `cliques`. A table says for which pairs of
paths with at most two steps an open relation gives equal ends. -/

namespace OrderFiveSeven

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
  /-- for each open relation the relations with smaller number that are excluded together with it -/
  no : List (List ℕ)
  /-- the maximal sets of open relations -/
  cliques : List ℕ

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
def key (z e f : ℕ) : ℕ := Nat.add (Nat.mul 256 z) (Nat.add (Nat.mul 16 e) f)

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

/-- every set without excluded pairs is in one of the sets `cl` -/
def cov (cl : List ℕ) (no : List ℕ) : ℕ → ℕ → Bool
  | 0, c => cl.any fun M => Nat.beq (Nat.land c M) c
  | n + 1, c => (cl.any fun M => Nat.beq (Nat.land c M) c) ||
      bif bit c n then cov cl no n (Nat.xor c (Nat.land c (no.getD n 0))) && cov cl no n (Nat.xor c (Nat.shiftLeft 1 n))
      else cov cl no n c

lemma sub_spec {cl : List ℕ} {c : ℕ} {H : ℕ → Prop} (hc : ∀ i, H i → bit c i = true)
    (h : (cl.any fun M => Nat.beq (Nat.land c M) c) = true) : ∃ M ∈ cl, ∀ i, H i → bit M i = true := by
  obtain ⟨M, hM, h1⟩ := List.any_eq_true.1 h
  refine ⟨M, hM, fun i hi => ?_⟩
  have h3 := hc i hi
  have h4 : c &&& M = c := Nat.eq_of_beq_eq_true h1
  rw [bit_eq, ← h4, Nat.testBit_and, Bool.and_eq_true, ← bit_eq, ← bit_eq] at h3
  exact h3.2

lemma cov_spec {cl no : List ℕ} {H : ℕ → Prop} (hno : ∀ i j, H i → H j → bit (no.getD j 0) i = false) (n : ℕ) :
    ∀ {c : ℕ}, (∀ i, H i → bit c i = true) → cov cl no n c = true → ∃ M ∈ cl, ∀ i, H i → bit M i = true := by
  induction n with
  | zero => intro c hc h; exact sub_spec hc h
  | succ n ih =>
    intro c hc h
    rw [cov, Bool.or_eq_true] at h
    rcases h with h | h
    · exact sub_spec hc h
    · cases hb : bit c n with
      | false => rw [hb, cond_false] at h; exact ih hc h
      | true =>
        rw [hb, _root_.cond_true, Bool.and_eq_true] at h
        by_cases hn : H n
        · refine ih (fun i hi => ?_) h.1
          have h1 := hno i n hi hn
          have h2 := hc i hi
          rw [bit_eq] at h1 h2 ⊢
          change Nat.testBit (c ^^^ (c &&& _)) i = true
          rw [Nat.testBit_xor, Nat.testBit_and, h1, h2]; rfl
        · refine ih (fun i hi => ?_) h.2
          have h2 := hc i hi
          have h3 : n ≠ i := fun e => hn (e ▸ hi)
          rw [bit_eq] at h2 ⊢
          change Nat.testBit (c ^^^ 1 <<< n) i = true
          rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne h3, h2]; rfl

/-- the number of pairs of paths for the first difference `z` in the lists of the relations in `M` -/
def cc (T : Tab) (M z : ℕ) : ℕ :=
  ((List.range T.opens.length).map fun i => bif bit M i then ((T.opens.getD i (0, [])).2.filter fun t => Nat.beq (Nat.div t 256) z).length else 0).sum

/-- there are at most `V` pairs, and at most `E` more than the number of `z` that occur -/
def cliqueOk (m : ℕ) (T : Tab) (V E M : ℕ) : Bool :=
  (fun L => Nat.ble L.sum V && Nat.ble (L.map fun x => Nat.sub x 1).sum E) ((List.range (2 * m)).map (cc T M)) &&
    Nat.beq (cc T M 0) 0

/-- All checks. -/
structure TabOk (l m : ℕ) (T : Tab) (V E : ℕ) : Prop where
  ex : ∀ n, bit T.ex n = true → ∃ C, CD.ok l m [cyc (dig n)] C = true
  no : ∀ j, ∀ i ∈ T.no.getD j [], ∃ C, CD.ok l m [cyc (dig (T.opens.getD i (0, [])).1), cyc (dig (T.opens.getD j (0, [])).1)] C = true
  tab : ∀ z < 2 * m, tabOk m T z = true
  cov : cov T.cliques (T.no.map bits) T.opens.length (Nat.sub (Nat.shiftLeft 1 T.opens.length) 1) = true
  cl : ∀ M ∈ T.cliques, cliqueOk m T V E M = true

/-- from lists of certificates to single ones -/
lemma exists_cert {l m : ℕ} {ws : List (List (List ℕ))} (h : ∃ cs, runL l m [] ws cs = true) {w : List (List ℕ)} (hw : w ∈ ws) :
    ∃ C, CD.ok l m w C = true := by
  obtain ⟨cs, h⟩ := h
  induction ws generalizing cs with
  | nil => simp at hw
  | cons v ws ih =>
    cases cs with
    | nil => simp [runL] at h
    | cons C cs =>
      rw [runL, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨C, h.1⟩
      · exact ih hw cs h.2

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
structure TabH (a b c : G) (m : ℕ) (T : Tab) (V E : ℕ) : Prop where
  ex : ∀ n, bit T.ex n = true → ev a b c (cyc (dig n)) ≠ 1
  tab : ∀ z < 2 * m, tabOk m T z = true
  clique : ∃ M, (∀ i, Hol T a b c i → bit M i = true) ∧ cliqueOk m T V E M = true

/-- one of the sets contains all relations that hold -/
theorem clique (O : Ok a b c l m) {T : Tab} {V E : ℕ} (hT : TabOk l m T V E) : ∃ M ∈ T.cliques, ∀ i, Hol T a b c i → bit M i = true := by
  refine cov_spec (H := Hol T a b c) (fun i j hi hj => ?_) _ (fun i hi => ?_) hT.cov
  · by_contra h
    rw [Bool.not_eq_false, bit_eq, List.getD_eq_getElem?_getD, List.getElem?_map] at h
    have h1 : i ∈ T.no.getD j [] := by
      rw [List.getD_eq_getElem?_getD]
      cases h2 : T.no[j]? with
      | none => rw [h2] at h; simp at h
      | some L => rw [h2] at h; simpa using testBit_bits.1 h
    obtain ⟨C, hC⟩ := hT.no j i h1
    exact excluded O hC (by simpa using ⟨hi.2, hj.2⟩)
  · rw [bit_eq]
    change Nat.testBit (1 <<< T.opens.length - 1) i = true
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hi.1

lemma TabOk.toH (O : Ok a b c l m) {T : Tab} {V E : ℕ} (hT : TabOk l m T V E) : TabH a b c m T V E where
  ex n h h1 := by
    obtain ⟨C, hC⟩ := hT.ex n h
    exact excluded O hC (by simpa using h1)
  tab := hT.tab
  clique := by
    obtain ⟨M, hM, h⟩ := clique O hT
    exact ⟨M, h, hT.cl M hM⟩

variable (O : OkS a b c l m) {T : Tab} {V E : ℕ} (hT : TabH a b c m T V E)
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

end OrderFiveSeven
