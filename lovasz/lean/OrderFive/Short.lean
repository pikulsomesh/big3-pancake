import OrderFive.Checked.Short1
import OrderFive.Checked.Short2
import OrderFive.Checked.Short3
import OrderFive.Checked.Short4
import OrderFive.Checked.ShortFinite
import OrderFive.Checked.ShortPairs
import OrderFive.Data.Colours

/-! Which relations with 3 or 4 letters `a` can hold (sections 4 and 8 of `lovasz/order5/ORDER5.md`): if there is no
Hamilton cycle, they are among 13 relations, and one of the 11 sets `cliques` contains all that hold. -/

set_option maxRecDepth 100000

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase

def bits (L : List ℕ) : ℕ := L.foldr (fun n s => Nat.lor s (Nat.shiftLeft 1 n)) 0

lemma bits_spec {L : List ℕ} {n : ℕ} (h : Nat.testBit (bits L) n = true) : n ∈ L := by
  induction L with
  | nil => simp [bits] at h
  | cons m L ih =>
    change Nat.testBit (bits L ||| 1 <<< m) n = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [Nat.testBit_shiftLeft] at h
      simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      have h3 : n - m = 0 := by
        by_contra h3
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
        rw [hk] at h2; simp [Nat.testBit_succ] at h2
      have : n = m := by omega
      simp [this]

/-- a bit, as the kernel computes it fast -/
def bit (m i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m i) 2) 1
lemma bit_eq (m i : ℕ) : bit m i = Nat.testBit m i := by
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by unfold bit; rw [show Nat.mod (Nat.shiftRight m i) 2 = 1 from h]; rfl⟩

theorem exBits_eq : exBits = bits (ex1 ++ (ex2 ++ (ex3 ++ (ex4 ++ fins)))) := by decide +kernel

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

/-- `n` is an open relation, number `j ≥ i`, and the bit `j` of `m` is set -/
def isOpen (m n : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | o :: os, i => (Nat.beq o n && bit m i) || isOpen m n os (i + 1)
lemma isOpen_spec {m n : ℕ} : ∀ {os : List ℕ} {i : ℕ}, isOpen m n os i = true → ∃ j, os[j]? = some n ∧ bit m (i + j) = true
  | [], _, h => by simp [isOpen] at h
  | o :: os, i, h => by
    rw [isOpen, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨0, by rw [Nat.eq_of_beq_eq_true h1]; rfl, h2⟩
    · obtain ⟨j, h1, h2⟩ := isOpen_spec h
      exact ⟨j + 1, h1, by rwa [show i + (j + 1) = i + 1 + j by ring]⟩

/-- the reduced relation is impossible, or `m` has the bit of the reason -/
def tup (m : ℕ) (r : Bool × List ℕ) : Bool :=
  bif r.1 then
    match r.2 with
    | [] => bit m 13
    | [_] => true
    | [y, _] => !Nat.beq y 0
    | l => (fun k => (fun n => eqL (dig n) k && (bit exBits n || isOpen m n opens 0)) (enc k)) (canon l)
  else !Nat.beq (r.2.headD 0) 0 || bit m 13

section
variable {G : Type u} [Group G] {a b c : G}

/-- the open relation number `i` holds, or `i = 13` -/
def Hol (a b c : G) (i : ℕ) : Prop := i = 13 ∨ ∃ n, opens[i]? = some n ∧ ev a b c (cyc (dig n)) = 1

lemma dw_mem (O : Ok a b c 5 5) (x : ℕ) : ev a b c (dw x) ∈ Subgroup.closure {b, c} := by
  have hb : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  rw [ev_dw]
  exact mul_mem (pow_mem (mul_mem hb hc) _) (pow_mem hb _)

variable [Fintype G] [DecidableEq G] (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
include O X hgen hne

lemma tup_spec {m : ℕ} {l : List ℕ} (hl : ∀ y ∈ l, y < 10) (h : ev a b c (cyc l) = 1) (ht : tup m (red 12 l) = true) :
    ∃ i, bit m i = true ∧ Hol a b c i := by
  have a1 := O.I.a1
  have ha : a ∉ Subgroup.closure {b, c} := fun h => a1 (O.free a h (by rw [O.I.a2, one_mul]; exact h))
  obtain ⟨hv, hr⟩ := red_spec O 12 hl h
  generalize red 12 l = r at hv hr ht
  obtain ⟨f, r⟩ := r
  cases f with
  | false =>
    simp only [Val, Bool.false_eq_true, if_false] at hv
    simp only [tup, cond_false, Bool.or_eq_true, Bool.not_eq_true'] at ht
    rcases ht with ht | ht
    · refine (dw_ne O.I (Nat.pos_of_ne_zero (Nat.ne_of_beq_eq_false ht)) ?_ hv).elim
      rw [O.hm]
      cases r with
      | nil => simp
      | cons y r => exact hr y (by simp)
    · exact ⟨13, ht, Or.inl rfl⟩
  | true =>
    simp only [Val, if_true] at hv
    have gen : ∀ k, k = canon r → (eqL (dig (enc k)) k && (bit exBits (enc k) || isOpen m (enc k) opens 0)) = true →
        ∃ i, bit m i = true ∧ Hol a b c i := by
      intro k hk h1
      rw [Bool.and_eq_true, Bool.or_eq_true] at h1
      obtain ⟨h1, h2⟩ := h1
      have h3 : ev a b c (cyc (dig (enc k))) = 1 := by rw [eqL_spec h1, hk]; exact canon_spec O hr hv
      rcases h2 with h2 | h2
      · exfalso
        rw [bit_eq, exBits_eq] at h2
        have h4 := bits_spec h2
        simp only [List.mem_append] at h4
        rcases h4 with h4 | h4 | h4 | h4 | h4
        · exact runN_spec O ex1_ok h4 h3
        · exact runN_spec O ex2_ok h4 h3
        · exact runN_spec O ex3_ok h4 h3
        · exact runN_spec O ex4_ok h4 h3
        · exact hne (fins_ok O X hgen h4 h3)
      · obtain ⟨j, h4, h5⟩ := isOpen_spec h2
        exact ⟨j, by simpa using h5, Or.inr ⟨_, h4, h3⟩⟩
    match r, hv, hr, ht, gen with
    | [], _, _, ht, _ => exact ⟨13, ht, Or.inl rfl⟩
    | [y], hv, _, _, _ =>
      rw [cyc_cons, cyc_nil, mul_one] at hv
      refine (ha ?_).elim
      rw [mul_eq_one_iff_eq_inv.1 hv]; exact inv_mem (dw_mem O y)
    | [y, z], hv, hr, ht, _ =>
      rw [cyc_cons, cyc_cons, cyc_nil, mul_one, ← mul_assoc] at hv
      have h0 : y ≠ 0 := Nat.ne_of_beq_eq_false (by simpa [tup] using ht)
      refine (dw_ne O.I (Nat.pos_of_ne_zero h0) (by rw [O.hm]; exact hr y (by simp)) (O.free _ (dw_mem O y) ?_)).elim
      rw [mul_eq_one_iff_eq_inv.1 hv]; exact inv_mem (dw_mem O z)
    | x :: y :: z :: r, _, _, ht, gen => exact gen _ rfl ht

omit hne O hgen [Fintype G] [DecidableEq G] in
lemma cyc_parity {l : List ℕ} (h : ev a b c (cyc l) = 1) : (l.sum + l.length) % 2 = 0 := by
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
end

/-! ### The tables -/

def allN (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i r => p i && r) n
lemma allN_spec {p : ℕ → Bool} {n : ℕ} (h : allN n p = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (p n && allN n p) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    exacts [ih h'.2 h1, h'.1]

/-- reasons for `a e⁻¹ a x a f a ∈ D` and for `a e⁻¹ a x a ∈ D` -/
def get4 (e x f : ℕ) : ℕ := Nat.mod (Nat.shiftRight tab4 (14 * (80 * e + 8 * x + f))) 16384
def get3 (e x : ℕ) : ℕ := Nat.mod (Nat.shiftRight tab3 (14 * (10 * e + x))) 16384

def par (l : List ℕ) : Bool := Nat.beq (Nat.mod (Nat.add l.sum l.length) 2) 1

theorem tab4_ok : allN 8 (fun e => allN 10 fun x => allN 8 fun f => (fun m => allN 10 fun y =>
    (fun l => par l || tup m (red 12 l)) [invD (e + 2), x, f + 2, y]) (get4 e x f)) = true := by decide +kernel

theorem tab3_ok : allN 8 (fun e => allN 10 fun x => (fun m => allN 10 fun y =>
    (fun l => par l || tup m (red 12 l)) [invD (e + 2), x, y]) (get3 e x)) = true := by decide +kernel

/-- every set of numbers below 13 without an excluded or finite pair is in one of the sets `cliques` -/
def badPair (s : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => (bit s p.1 && bit s p.2) || badPair s ps

section
variable {G : Type u} [Group G] {a b c : G}
variable [Fintype G] [DecidableEq G] (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
include O X hgen hne

lemma of_par {m : ℕ} {l : List ℕ} (hl : ∀ y ∈ l, y < 10) (h : ev a b c (cyc l) = 1)
    (ht : (par l || tup m (red 12 l)) = true) : ∃ i, bit m i = true ∧ Hol a b c i := by
  rw [Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · have h1 := cyc_parity X h
    have h2 : (l.sum + l.length) % 2 = 1 := Nat.eq_of_beq_eq_true ht
    omega
  · exact tup_spec O X hgen hne hl h ht

lemma reason4 {e x f y : ℕ} (he : e < 8) (hx : x < 10) (hf : f < 8) (hy : y < 10)
    (h : a * (ev a b c (dw (e + 2)))⁻¹ * a * ev a b c (dw x) * a * ev a b c (dw (f + 2)) * a * ev a b c (dw y) = 1) :
    ∃ i, bit (get4 e x f) i = true ∧ Hol a b c i := by
  have ht := allN_spec (allN_spec (allN_spec (allN_spec tab4_ok he) hx) hf) hy
  refine of_par O X hgen hne ?_ ?_ ht
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [invD_lt O (by omega), hx, by omega, hy]
  · simp only [cyc_cons, cyc_nil, mul_one]
    rw [ev_invD O (by omega)]; simpa only [mul_assoc] using h

lemma reason3 {e x y : ℕ} (he : e < 8) (hx : x < 10) (hy : y < 10)
    (h : a * (ev a b c (dw (e + 2)))⁻¹ * a * ev a b c (dw x) * a * ev a b c (dw y) = 1) :
    ∃ i, bit (get3 e x) i = true ∧ Hol a b c i := by
  have ht := allN_spec (allN_spec (allN_spec tab3_ok he) hx) hy
  refine of_par O X hgen hne ?_ ?_ ht
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    exacts [invD_lt O (by omega), hx, hy]
  · simp only [cyc_cons, cyc_nil, mul_one]
    rw [ev_invD O (by omega)]; simpa only [mul_assoc] using h
end

/-- the pairs of numbers `i < j` of open relations that are excluded or finite -/
def pairOk (i j : ℕ) : Bool :=
  (fun p => (exPairs ++ finPairs).elem p) (opens.getD i 0, opens.getD j 0)

def pairMask (j : ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.lor r (bif pairOk i j then Nat.shiftLeft 1 i else 0)) j

lemma pairMask_spec {j i : ℕ} (h : bit (pairMask j) i = true) : i < j ∧ pairOk i j = true := by
  have : ∀ n, bit (Nat.rec 0 (fun i r => Nat.lor r (bif pairOk i j then Nat.shiftLeft 1 i else 0)) n) i = true →
      i < n ∧ pairOk i j = true := by
    intro n
    induction n with
    | zero => intro h; rw [bit_eq] at h; simp at h
    | succ n ih =>
      intro h
      rw [bit_eq] at h
      change Nat.testBit (_ ||| _) i = true at h
      rw [Nat.testBit_or, Bool.or_eq_true, ← bit_eq] at h
      rcases h with h | h
      · exact ⟨(ih h).1.trans (Nat.lt_succ_self _), (ih h).2⟩
      · cases hp : pairOk n j with
        | false => rw [hp] at h; simp at h
        | true =>
          rw [hp] at h
          have h1 : i = n := by
            have : Nat.testBit (bits [n]) i = true := by
              change Nat.testBit (0 ||| 1 <<< n) i = true; rw [Nat.zero_or]; exact h
            simpa using bits_spec this
          subst h1; exact ⟨Nat.lt_succ_self _, hp⟩
  exact this j h

/-- `s` has a pair of bits that is not allowed, or is contained in one of the sets -/
def cliqueOk (P : List ℕ) (s : ℕ) : Bool :=
  (Nat.rec false (fun j r => (bit s j && !Nat.beq (Nat.land s (P.getD j 0)) 0) || r) 13 : Bool) ||
    cliques.any fun m => Nat.beq (Nat.land s m) s

theorem cliques_ok : (fun P => allN 128 fun s => allN 64 fun t => cliqueOk P (64 * s + t)) ((List.range 13).map pairMask) = true := by
  decide +kernel

section
variable {G : Type u} [Group G] {a b c : G}
variable [Fintype G] [DecidableEq G] (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
include O X hgen hne

lemma no_pair {i j : ℕ} (hj : j < 13) (h : pairOk i j = true) (hi : Hol a b c i) (hj' : Hol a b c j) (hij : i < j) : False := by
  rcases hi with rfl | ⟨n, h1, h2⟩
  · omega
  rcases hj' with rfl | ⟨n', h1', h2'⟩
  · omega
  unfold pairOk at h
  simp only [List.getD_eq_getElem?_getD, h1, h1', Option.getD_some, List.elem_eq_mem, decide_eq_true_eq, List.mem_append] at h
  rcases h with h | h
  · exact runP_spec O exPairs_ok h h2 h2'
  · exact hne (finPairs_ok O X hgen h h2 h2')

/-- one of the 11 sets contains all relations that hold -/
theorem clique : ∃ m ∈ cliques, ∀ i, Hol a b c i → bit m i = true := by
  classical
  have h13 : ∀ m ∈ cliques, bit m 13 = true := by decide +kernel
  let s := bits ((List.range 13).filter fun i => decide (Hol a b c i))
  have hs : ∀ i, bit s i = true → i < 13 ∧ Hol a b c i := fun i h => by
    rw [bit_eq] at h; simpa using bits_spec h
  have hs' : ∀ i < 13, Hol a b c i → bit s i = true := by
    have key : ∀ (L : List ℕ) (i : ℕ), i ∈ L → Nat.testBit (bits L) i = true := by
      intro L i hi
      induction L with
      | nil => simp at hi
      | cons n L ih =>
        change Nat.testBit (bits L ||| 1 <<< n) i = true
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases List.mem_cons.1 hi with rfl | hi
        · right; simp [Nat.testBit_shiftLeft]
        · exact Or.inl (ih hi)
    intro i hi h
    rw [bit_eq]; exact key _ _ (by simpa using ⟨hi, h⟩)
  have hlt : s < 8192 := by
    refine Nat.lt_pow_two_of_testBit (n := 13) s fun i hi => ?_
    by_contra h
    rw [Bool.not_eq_false, ← bit_eq] at h
    exact absurd (hs i h).1 (by omega)
  have h := allN_spec (allN_spec cliques_ok (show s / 64 < 128 by omega)) (show s % 64 < 64 by omega)
  rw [Nat.div_add_mod] at h
  rw [cliqueOk, Bool.or_eq_true] at h
  rcases h with h | h
  · exfalso
    have key : ∀ n ≤ 13, (Nat.rec false (fun j r => (bit s j && !Nat.beq (Nat.land s (((List.range 13).map pairMask).getD j 0)) 0) || r) n : Bool) = true → False := by
      intro n hn
      induction n with
      | zero => intro h; exact absurd h (by simp)
      | succ n ih =>
        intro h
        change ((bit s n && !Nat.beq (Nat.land s (((List.range 13).map pairMask).getD n 0)) 0) || _) = true at h
        rw [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨h1, h2⟩ | h
        · have e : ((List.range 13).map pairMask).getD n 0 = pairMask n := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show n < 13 by omega)]
          rw [e, Bool.not_eq_true'] at h2
          have h3 : s &&& pairMask n ≠ 0 := Nat.ne_of_beq_eq_false h2
          obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h3
          rw [Nat.testBit_and, Bool.and_eq_true, ← bit_eq, ← bit_eq] at hi
          obtain ⟨h4, h5⟩ := pairMask_spec hi.2
          exact no_pair O X hgen hne (by omega) h5 (hs i hi.1).2 (hs n h1).2 h4
        · exact ih (by omega) h
    exact key 13 le_rfl h
  · obtain ⟨m, hm, h1⟩ := List.any_eq_true.1 h
    refine ⟨m, hm, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i 13 with h2 | h2
    · have h3 := hs' i h2 hi
      have h4 : s &&& m = s := Nat.eq_of_beq_eq_true h1
      rw [bit_eq, ← h4, Nat.testBit_and, Bool.and_eq_true, ← bit_eq] at h3
      rw [bit_eq]; exact h3.2
    · rcases hi with rfl | ⟨n, h3, -⟩
      · exact h13 m hm
      · obtain ⟨h4, -⟩ := List.getElem?_eq_some_iff.1 h3
        rw [show opens.length = 13 by rfl] at h4; omega
end

end OrderFive
