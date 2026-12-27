import OrderFiveSeven.Relations
import OrderFive.Power

/-! The group with 24360 elements (section 8 of `ORDER57.md`), group theory: a word that runs once through the cosets of
`⟨abac⟩` and generates this subgroup, repeated, is a Hamilton cycle; powers of `abac` in `⟨b, c⟩` are 1; the number of
elements. -/

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase
open OrderFive (HC ac ac_mul Act cc_t ss_t)

/-! ### Words -/

/-- free reduction -/
def redW (w : List ℕ) : List ℕ := w.foldr (fun g s => match s with
  | [] => [g]
  | h :: t => bif Nat.beq g h then t else g :: h :: t) []

/-- remove equal letters at both ends -/
def strip : ℕ → List ℕ → List ℕ
  | 0, w => w
  | _ + 1, [] => []
  | _ + 1, [g] => [g]
  | n + 1, g :: h :: t => bif Nat.beq g ((h :: t).getLastD 0) then strip n (h :: t).dropLast else g :: h :: t
def cycW (w : List ℕ) : List ℕ := strip w.length (redW w)

/-- the numbers of the rows that a word visits, as a set of bits -/
noncomputable def mask (A : OrderFive.Data) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | g :: w, x => force (A.go x g) fun y => Nat.lor (Nat.shiftLeft 1 x) (mask A w y)

lemma mask_spec (A : OrderFive.Data) {w : List ℕ} {x y : ℕ} (h : (mask A w x).testBit y = true) :
    ∃ i < w.length, A.follow (w.take i) x = y := by
  induction w generalizing x with
  | nil => simp [mask] at h
  | cons g w ih =>
    rw [mask, force_eq] at h
    change ((1 <<< x) ||| mask A w (A.go x g)).testBit y = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨0, by simp, ?_⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      simpa [OrderFive.Data.follow] using h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i + 1, by simpa using hi, by rw [List.take_succ_cons, OrderFive.Data.follow_cons, e]⟩

section
variable {G : Type u} [Group G] {a b c : G}

lemma ev_redW (I : TheoremD.Invs a b c) (w : List ℕ) : ev a b c (redW w) = ev a b c w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [ev_cons, ← ih]
    change ev a b c (match redW w with
      | [] => [g]
      | h :: t => bif Nat.beq g h then t else g :: h :: t) = _
    cases redW w with
    | nil => simp [ev_cons]
    | cons h t =>
      cases e : Nat.beq g h with
      | false =>
        change ev a b c (bif Nat.beq g h then t else g :: h :: t) = _
        rw [e, _root_.cond_false, ev_cons, ev_cons]
      | true =>
        change ev a b c (bif Nat.beq g h then t else g :: h :: t) = _
        rw [e, _root_.cond_true, ← Nat.eq_of_beq_eq_true e, ev_cons, ← mul_assoc, OrderFive.Facts.sq I.a2 I.b2 I.c2, one_mul]

lemma strip_spec (I : TheoremD.Invs a b c) (n : ℕ) : ∀ {w : List ℕ}, ev a b c w = 1 → ev a b c (strip n w) = 1 := by
  induction n with
  | zero => intro w h; exact h
  | succ n ih =>
    intro w h
    match w, h with
    | [], h => exact h
    | [g], h => exact h
    | g :: k :: t, h =>
      rw [strip]
      cases e : Nat.beq g ((k :: t).getLastD 0) with
      | false => exact h
      | true =>
        rw [_root_.cond_true]
        refine ih ?_
        have e1 := Nat.eq_of_beq_eq_true e
        have hne : k :: t ≠ [] := by simp
        have e2 : (k :: t).getLastD 0 = (k :: t).getLast hne := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]; rfl
        rw [← List.dropLast_append_getLast hne, ← e2, ← e1, ev_cons, ev_append, ev_cons, ev_nil, mul_one] at h
        have s := OrderFive.Facts.sq I.a2 I.b2 I.c2 g
        calc _ = let3 a b c g * let3 a b c g * ev a b c (k :: t).dropLast * (let3 a b c g * let3 a b c g) := by rw [s]; group
          _ = let3 a b c g * (let3 a b c g * (ev a b c (k :: t).dropLast * let3 a b c g)) * let3 a b c g := by simp only [mul_assoc]
          _ = 1 := by rw [h, mul_one, s]

lemma cycW_spec (I : TheoremD.Invs a b c) {w : List ℕ} (h : ev a b c w = 1) : ev a b c (cycW w) = 1 :=
  strip_spec I _ (by rw [ev_redW I, h])

/-! ### Powers of `t` and of `a d` in `⟨b, c⟩` -/

variable {l m : ℕ}

/-- **A power of `t` in `⟨b, c⟩` is 1.** -/
lemma pow_mem_D (O : OkS a b c l m) {χ : G →* ℤˣ} (X : Odd3 χ a b c) {n : ℤ}
    (h : turn a b c ^ n ∈ Subgroup.closure {b, c}) : turn a b c ^ n = 1 := by
  have I := O.I
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hbr : a * b * a = b * a * b := braid_of_pow I O.h3
  have h1 := ss_t I n
  rw [zpow_neg] at h1
  have hχ : χ (turn a b c ^ n) = 1 := by
    rw [map_zpow, show χ (turn a b c) = 1 by simp [turn, X.xa, X.xb, X.xc], one_zpow]
  generalize turn a b c ^ n = τ at *
  -- `τ` is a power of `bc`, so `b` inverts it
  have h2 : b * τ * b = τ⁻¹ := by
    obtain ⟨x, hx, rfl⟩ := exists_dw I (a := a) (by rw [O.hm]; exact O.pos) h
    have hx2 : x % 2 = 0 := by
      rw [X.dw] at hχ; exact neg_pow_even hχ
    rw [ev_dw, hx2, pow_zero, mul_one]
    have : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by rw [mul_inv_rev, ib, ic, ← mul_assoc, I.b2, one_mul]
    calc _ = b * (b * c) ^ (x / 2) * b⁻¹ := by rw [ib]
      _ = _ := by rw [← conj_pow, this, inv_pow]
  have h3 : a * τ⁻¹ * a = τ := by
    rw [hbr] at h1
    have h4 : b * (a * (b * τ * b) * a) * b = τ⁻¹ := by rw [← h1]; simp only [mul_assoc]
    rw [h2] at h4
    calc a * τ⁻¹ * a = b * (b * (a * τ⁻¹ * a) * b) * b := by
          simp only [mul_assoc, I.b2, mul_one]; rw [← mul_assoc b b, I.b2, one_mul]
      _ = b * τ⁻¹ * b := by rw [h4]
      _ = (b * τ * b)⁻¹ := by simp only [mul_inv_rev, ib, mul_assoc]
      _ = τ := by rw [h2, inv_inv]
  have := O.free τ⁻¹ (inv_mem h) (by rw [h3]; exact h)
  exact inv_eq_one.1 this

/-- a power of `a d` in `⟨b, c⟩` is 1, for `d` in `⟨b, c⟩` -/
lemma ad_pow (O : OkS a b c l m) {d : G} (hd : d ∈ Subgroup.closure {b, c}) {n : ℕ}
    (h : (a * d) ^ n ∈ Subgroup.closure {b, c}) : (a * d) ^ n = 1 := by
  have a2 := O.I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
  have e : a * (d * (a * d) ^ n * d⁻¹) * a = (a * d) ^ n := by
    have : a * d * (a * d) ^ n * (a * d)⁻¹ = (a * d) ^ n := by rw [← pow_succ', pow_succ]; group
    rw [mul_inv_rev, ia] at this
    calc _ = a * d * (a * d) ^ n * (d⁻¹ * a) := by simp only [mul_assoc]
      _ = _ := this
  have h1 := O.free _ (mul_mem (mul_mem hd h) (inv_mem hd)) (by rw [e]; exact h)
  rw [h1, mul_one, a2] at e
  exact e.symm

/-! ### The cycle -/

/-- **A word that runs once through the rows of a table for the cosets of `⟨t⟩`.** If its value is `tʲ`, `t` has order
`p`, and `j e = 1` modulo `p`, then the word repeated `p` times meets every element. -/
lemma meets [Finite G] (I : TheoremD.Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    {T : OrderFive.Data} {R : List (List ℕ)} (h : T.Ok R [OrderFive.tw]) (hR : ∀ w ∈ R, ev a b c w = 1) {H : List ℕ} {p j e : ℕ}
    (h0 : 0 < T.N) (hp : 3 ≤ p) (hH : ∀ g ∈ H, g < 3) (hmask : mask T H 0 = 2 ^ T.N - 1) (ht : turn a b c ^ p = 1)
    (hj : ev a b c H = turn a b c ^ j) (he : j * e % p = 1) :
    ∀ u : G, ∃ k < p, ∃ i < H.length, u = ev a b c H ^ k * ev a b c (H.take i) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  set K : Subgroup G := Subgroup.zpowers (turn a b c) with hK
  obtain ⟨V, V0, HS⟩ := h.spec I.a2 I.b2 I.c2 hR (((1 : G) : G ⧸ K)) (by
    intro w hw
    rw [List.mem_singleton.1 hw]
    simp only [ac, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    refine QuotientGroup.eq.2 ?_
    rw [mul_one, inv_inv, show ev a b c OrderFive.tw = turn a b c by simp [OrderFive.tw, ev_cons, turn, mul_assoc]]
    exact Subgroup.mem_zpowers _)
  have hx3 : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ ∃ g < 3, s = let3 a b c g := by
    rintro s (rfl | rfl | rfl)
    · exact ⟨ia, 0, by norm_num, rfl⟩
    · exact ⟨ib, 1, by norm_num, rfl⟩
    · exact ⟨ic, 2, by norm_num, rfl⟩
  -- every coset has a row
  have hsurj : ∀ g : G, ∃ x < T.N, V x = ac ((1 : G) : G ⧸ K) g := by
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
    have key : ∀ g, ∀ s ∈ ({a, b, c} : Set G), (∃ x < T.N, V x = ac ((1 : G) : G ⧸ K) g) →
        ∃ x < T.N, V x = ac ((1 : G) : G ⧸ K) (g * s) := by
      rintro g s hs ⟨x, hx, e⟩
      obtain ⟨-, i, hi, rfl⟩ := hx3 s hs
      exact ⟨T.go x i, (h.inv' x hx i hi).1, by rw [ac_mul, ← e, HS.mul x hx i hi]⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, h0, by rw [V0]; simp⟩
    | mul_right g hg s hs ih => exact key g s hs ih
    | mul_inv_cancel g hg s hs ih => rw [(hx3 s hs).1]; exact key g s hs ih
  intro u
  obtain ⟨x, hx, e1⟩ := hsurj u
  obtain ⟨i, hi, e2⟩ := mask_spec T (w := H) (x := 0) (y := x) (by rw [hmask, Nat.testBit_two_pow_sub_one]; simpa using hx)
  have e3 := HS.follow h (fun g hg => hH g (List.mem_of_mem_take hg)) h0 (w := H.take i)
  rw [e2, e1, V0] at e3
  simp only [ac, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at e3
  have e4 := QuotientGroup.eq.1 e3
  rw [inv_inv] at e4
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.1 e4
  have p0 : (0 : ℤ) < p := by omega
  refine ⟨((s * e) % p).toNat, by have := Int.emod_lt_of_pos (s * e) p0; have := Int.emod_nonneg (s * e) p0.ne'; omega, i, hi, ?_⟩
  have e5 : turn a b c ^ s = ev a b c H ^ ((s * e) % p).toNat := by
    rw [hj, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ p0.ne')]
    have h7 : (p : ℤ) ∣ s - j * (s * e % p) := by
      have h8 : (p : ℤ) ∣ j * e - 1 := by
        have : ((j * e % p : ℕ) : ℤ) = 1 := by rw [he]; rfl
        push_cast at this
        exact Int.dvd_self_sub_of_emod_eq this
      have h9 := Int.mul_ediv_add_emod (s * e) p
      obtain ⟨q, hq⟩ := h8
      refine ⟨j * (s * e / p) - s * q, ?_⟩
      linear_combination (-(j : ℤ)) * h9 - s * hq
    obtain ⟨q, hq⟩ := h7
    calc turn a b c ^ s = turn a b c ^ ((p : ℤ) * q + j * (s * e % p)) := by congr 1; linarith
      _ = _ := by rw [zpow_add, zpow_mul, zpow_natCast, ht, one_zpow, one_mul]
  rw [← e5, hs]; group

lemma card_le [Finite G] (I : TheoremD.Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    {T : OrderFive.Data} {R : List (List ℕ)} (h : T.Ok R [OrderFive.tw]) (hR : ∀ w ∈ R, ev a b c w = 1) {H : List ℕ} {p j e : ℕ}
    (h0 : 0 < T.N) (hp : 3 ≤ p) (hH : ∀ g ∈ H, g < 3) (hmask : mask T H 0 = 2 ^ T.N - 1) (ht : turn a b c ^ p = 1)
    (hj : ev a b c H = turn a b c ^ j) (he : j * e % p = 1) : Nat.card G ≤ p * H.length := by
  have hall := meets I hgen h hR h0 hp hH hmask ht hj he
  have : Function.Surjective (fun x : Fin p × Fin H.length => ev a b c H ^ (x.1 : ℕ) * ev a b c (H.take x.2)) := by
    intro u
    obtain ⟨k, hk, i, hi, e⟩ := hall u
    exact ⟨(⟨k, hk⟩, ⟨i, hi⟩), e.symm⟩
  simpa using Nat.card_le_card_of_surjective _ this

/-- In a group with `p |H|` elements the word is a Hamilton cycle. -/
theorem cycle_of_word [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    {T : OrderFive.Data} {R : List (List ℕ)} (h : T.Ok R [OrderFive.tw]) (hR : ∀ w ∈ R, ev a b c w = 1) {H : List ℕ} {p j e : ℕ}
    (h0 : 0 < T.N) (hp : 3 ≤ p) (hH : ∀ g ∈ H, g < 3) (hmask : mask T H 0 = 2 ^ T.N - 1) (ht : turn a b c ^ p = 1)
    (hj : ev a b c H = turn a b c ^ j) (he : j * e % p = 1) (hcard : p * H.length = Nat.card G) : HC a b c := by
  have hall := meets I hgen h hR h0 hp hH hmask ht hj he
  have hLp : ∀ w : List ℕ, (w.map (let3 a b c)).prod = ev a b c w := fun w => rfl
  have hl : ((List.replicate p H).flatten).length = p * H.length := by simp
  have hl3 : 0 < H.length := by
    obtain ⟨k, -, i, hi, -⟩ := hall 1
    omega
  refine HexWords.ham_of_word ({a, b, c} : Set G) ?_ (((List.replicate p H).flatten).map (let3 a b c)) ?_ ?_ ?_ ?_ ?_
  · rintro (h | h | h)
    · exact I.a1 h.symm
    · exact I.b1 h.symm
    · exact I.c1 h.symm
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    obtain ⟨L, hL, hg⟩ := List.mem_flatten.1 hg
    rw [List.eq_of_mem_replicate hL] at hg
    have := hH g hg
    interval_cases g <;> simp [let3]
  · rw [List.length_map, hl, hcard, Nat.card_eq_fintype_card]
  · rw [← Nat.card_eq_fintype_card, ← hcard]
    exact hp.trans (Nat.le_mul_of_pos_right _ hl3)
  · rw [hLp, ev_rep, hj, ← pow_mul, mul_comm, pow_mul, ht, one_pow]
  · intro u
    obtain ⟨k, hk, i, hi, e⟩ := hall u
    refine HexWords.mem_visits.2 ⟨k * H.length + i, ?_, ?_⟩
    · rw [List.length_map, hl]
      calc k * H.length + i < k * H.length + H.length := by omega
        _ = (k + 1) * H.length := by ring
        _ ≤ p * H.length := Nat.mul_le_mul_right _ hk
    · rw [one_mul, ← List.map_take, hLp, e]
      have : (List.replicate p H).flatten = (List.replicate k H).flatten ++ (H ++ (List.replicate (p - k - 1) H).flatten) := by
        have h1 : p = k + (1 + (p - k - 1)) := by omega
        conv_lhs => rw [h1]
        rw [List.replicate_add, List.replicate_add, List.flatten_append, List.flatten_append]; simp
      have h2 : (List.replicate k H).flatten.length = k * H.length := by simp
      rw [this, List.take_append, List.take_of_length_le (l := (List.replicate k H).flatten) (by omega), h2, Nat.add_sub_cancel_left, List.take_append_of_le_length hi.le, ev_append, ev_rep]
end

end OrderFiveSeven
