import OrderFive.Checked.Colour0
import OrderFive.Checked.Colour4
import OrderFive.Checked.Colour8

/-! A small set of points does not violate the cut condition when `|ac| = |bc| = 5`, also if some of the 13 relations of
`Short.lean` hold (section 7 of `lovasz/order5/ORDER5.md`, case (b)). For a point `p` of the set `C` the paths inside `C`
with at most two steps lead to at least `K - (number of paths that leave C)` points, where `K` is the number of colours. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase Finset

variable {G : Type u} [Group G] {a b c : G}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "D[" x "]" => ev a b c (dw x)

section
variable (O : Ok a b c 5 5)
include O

lemma D_ne {x : ℕ} (h0 : x ≠ 0) (hx : x < 10) : D[x] ≠ 1 := dw_ne O.I (Nat.pos_of_ne_zero h0) (by rw [O.hm]; exact hx)

lemma D_ex {y : G} (hy : y ∈ 𝔻) : ∃ x < 10, D[x] = y := by
  have := exists_dw O.I (a := a) (by rw [O.hm]; norm_num) hy
  rwa [O.hm] at this

lemma D_inv_mul {x y : ℕ} (hx : x < 10) (hy : y < 10) : D[mulD (invD x) y] = (D[x])⁻¹ * D[y] := by
  change ev a b c _ = _
  rw [ev_mulD O _ hy, ev_invD O hx]

lemma D_inj {x y : ℕ} (hx : x < 10) (hy : y < 10) (h : D[x] = D[y]) : x = y := by
  have h1 : D[mulD (invD x) y] = 1 := by rw [D_inv_mul O hx hy, h, inv_mul_cancel]
  have h2 : mulD (invD x) y = 0 := by
    by_contra h2; exact D_ne O h2 (mulD_lt O _ _) h1
  clear h h1
  revert h2; interval_cases x <;> interval_cases y <;> decide

omit O in
lemma D_sw (I : TheoremD.Invs a b c) (x : ℕ) : D[sw x] = D[x] * b := by
  have e : sw x = if x % 2 = 0 then x + 1 else x - 1 := by
    change (bif Nat.beq (x % 2) 0 then _ else _) = _
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl
  simp only [ev_dw, e]
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [if_pos h, h]
    rw [show (x + 1) / 2 = x / 2 by omega, show (x + 1) % 2 = 1 by omega]; simp
  · rw [if_neg (by omega), h]
    rw [show (x - 1) / 2 = x / 2 by omega, show (x - 1) % 2 = 0 by omega]; simp [mul_assoc, I.b2]

omit O in
lemma sw_lt {x : ℕ} (h : x < 10) : sw x < 10 := by interval_cases x <;> decide

lemma free' {x : ℕ} (h0 : x ≠ 0) (hx : x < 10) (h : a * D[x] * a ∈ 𝔻) : False :=
  D_ne O h0 hx (O.free _ (dw_mem O x) h)

lemma a_not : a ∉ 𝔻 := fun h => O.I.a1 (O.free a h (by rw [O.I.a2, one_mul]; exact h))
end

/-- the end of the path number `i` from the coset of `g` -/
def pt (a b c g : G) (i : ℕ) : G ⧸ (Subgroup.closure {b, c} : Subgroup G) :=
  if i < 10 then QuotientGroup.mk (g * ev a b c (dw i) * a) else if i = 10 then QuotientGroup.mk g else
    QuotientGroup.mk (g * ev a b c (dw ((i - 11) / 8)) * a * ev a b c (dw ((i - 11) % 8 + 2)) * a)

lemma pt_n {g : G} {d : ℕ} (hd : d < 10) : pt a b c g d = ((g * D[d] * a : G) : G ⧸ 𝔻) := by rw [pt, if_pos hd]
lemma pt_c {g : G} : pt a b c g 10 = (g : G ⧸ 𝔻) := by simp [pt]
lemma pt_p {g : G} {d e : ℕ} (he : e < 8) : pt a b c g (pth d e) = ((g * D[d] * a * D[e + 2] * a : G) : G ⧸ 𝔻) := by
  have h : pth d e = 11 + 8 * d + e := rfl
  rw [pt, h, if_neg (by omega), if_neg (by omega), show (11 + 8 * d + e - 11) / 8 = d by omega,
    show (11 + 8 * d + e - 11) % 8 = e by omega]

lemma cases91 {i : ℕ} (hi : i < 91) : i < 10 ∨ i = 10 ∨ ∃ d < 10, ∃ e < 8, i = pth d e := by
  rcases Nat.lt_or_ge i 11 with h | h
  · omega
  · refine Or.inr (Or.inr ⟨(i - 11) / 8, by omega, (i - 11) % 8, by omega, ?_⟩)
    change i = 11 + 8 * _ + _; omega

section
variable [Fintype G] [DecidableEq G] (O : Ok a b c 5 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
  (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
  {m t : ℕ} (hm : ∀ i, Hol a b c i → bit m i = true) (s3 : same3 m t = true) (s4 : same4 m t = true)
include O X hgen hne hm s3 s4

omit O X hgen hne s3 s4 [Fintype G] [DecidableEq G] in
lemma land_ne {n : ℕ} (h : ∃ i, bit n i = true ∧ Hol a b c i) : Nat.beq (Nat.land n m) 0 = false := by
  obtain ⟨i, h1, h2⟩ := h
  have h3 := hm i h2
  rw [bit_eq] at h1 h3
  have h4 : Nat.testBit (n &&& m) i = true := by rw [Nat.testBit_and, h1, h3]; rfl
  cases h5 : Nat.beq (Nat.land n m) 0 with
  | false => rfl
  | true =>
    have h6 : n &&& m = 0 := Nat.eq_of_beq_eq_true h5
    rw [h6] at h4; simp at h4

/-- Paths with the same end have the same colour. -/
theorem compat (g : G) {i j : ℕ} (hi : i < 91) (hj : j < 91) (h : pt a b c g i = pt a b c g j) : colr t i = colr t j := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left O.I.a2
  have aa : ∀ x : G, x * a * a = x := fun x => by rw [mul_assoc, O.I.a2, mul_one]
  have pn : ∀ {d e d' : ℕ}, d < 10 → e < 8 → d' < 10 → pt a b c g (pth d e) = pt a b c g d' → colr t (pth d e) = colr t d' := by
    intro d e d' hd he hd' h
    rw [pt_p he, pt_n hd'] at h
    obtain ⟨y, hy, hy'⟩ := D_ex O (inv_mem (QuotientGroup.eq.1 h))
    have h1 := land_ne (m := m) hm (reason3 O X hgen hne (e := e) (x := mulD (invD d) d') (y := y) he (mulD_lt O _ _) hy (by
      rw [D_inv_mul O hd hd', hy']; simp only [mul_inv_rev, ia, mul_assoc, inv_inv, inv_mul_cancel_left, mul_inv_cancel_left]
      simp only [← mul_assoc, aa, inv_mul_cancel_right, mul_inv_cancel_right, O.I.a2, one_mul, mul_inv_cancel]))
    have h2 := allN_spec (allN_spec (allN_spec s3 hd) hd') he
    simp only [h1, Bool.false_or] at h2
    exact Nat.eq_of_beq_eq_true h2
  have pc : ∀ {d e : ℕ}, d < 10 → e < 8 → pt a b c g (pth d e) = pt a b c g 10 → False := by
    intro d e hd he h
    rw [pt_p he, pt_c] at h
    have h1 := QuotientGroup.eq.1 h.symm
    refine free' O (x := e + 2) (by omega) (by omega) ((Subgroup.mul_mem_cancel_left _ (dw_mem O d)).1 ?_)
    convert h1 using 1; simp only [mul_assoc, inv_mul_cancel_left]
  have nn : ∀ {d d' : ℕ}, d < 10 → d' < 10 → pt a b c g d = pt a b c g d' → d = d' := by
    intro d d' hd hd' h
    rw [pt_n hd, pt_n hd'] at h
    have h1 := QuotientGroup.eq.1 h
    have h2 : a * D[mulD (invD d) d'] * a ∈ 𝔻 := by
      convert h1 using 1
      rw [D_inv_mul O hd hd']; simp only [mul_inv_rev, ia, mul_assoc, inv_mul_cancel_left]
    have h3 : mulD (invD d) d' = 0 := by
      by_contra h3; exact free' O h3 (mulD_lt O _ _) h2
    refine D_inj O hd hd' ?_
    have h4 := D_inv_mul O hd hd'
    rw [h3] at h4
    rw [ev_dw0] at h4
    exact inv_mul_eq_one.1 h4.symm
  have nc : ∀ {d : ℕ}, d < 10 → pt a b c g d = pt a b c g 10 → False := by
    intro d hd h
    rw [pt_n hd, pt_c] at h
    have h1 := QuotientGroup.eq.1 h.symm
    rw [mul_assoc, inv_mul_cancel_left] at h1
    exact a_not O ((Subgroup.mul_mem_cancel_left _ (dw_mem O d)).1 h1)
  rcases cases91 hi with hi | rfl | ⟨d, hd, e, he, rfl⟩ <;> rcases cases91 hj with hj | rfl | ⟨d', hd', f, hf, rfl⟩
  · rw [nn hi hj h]
  · exact (nc hi h).elim
  · exact (pn hd' hf hi h.symm).symm
  · exact (nc hj h.symm).elim
  · rfl
  · exact (pc hd' hf h.symm).elim
  · exact pn hd he hj h
  · exact (pc hd he h).elim
  · rw [pt_p he, pt_p hf] at h
    obtain ⟨y, hy, hy'⟩ := D_ex O (inv_mem (QuotientGroup.eq.1 h))
    have h1 := land_ne (m := m) hm (reason4 O X hgen hne (e := e) (x := mulD (invD d) d') (f := f) (y := y) he (mulD_lt O _ _) hf hy (by
      rw [D_inv_mul O hd hd', hy']; simp only [mul_inv_rev, ia, mul_assoc, inv_inv, inv_mul_cancel_left, mul_inv_cancel_left]
      simp only [← mul_assoc, aa, inv_mul_cancel_right, mul_inv_cancel_right, O.I.a2, one_mul, mul_inv_cancel]))
    have h2 := allN_spec (allN_spec (allN_spec (allN_spec s4 hd) hd') he) hf
    simp only [h1, Bool.false_or] at h2
    exact Nat.eq_of_beq_eq_true h2

omit O X hgen hne hm s3 s4 [Fintype G] [DecidableEq G] [Group G] in
lemma card_image_le_of {α β : Type*} [DecidableEq α] [DecidableEq β] (I : Finset ℕ) (f : ℕ → α) (h : ℕ → β)
    (hf : ∀ i ∈ I, ∀ j ∈ I, f i = f j → h i = h j) : (I.image h).card ≤ (I.image f).card := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, -⟩
  · simp
  let F : α → β := fun p => if hp : ∃ i ∈ I, f i = p then h hp.choose else h i0
  have : I.image h ⊆ (I.image f).image F := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨f i, mem_image_of_mem _ hi, ?_⟩
    have hp : ∃ j ∈ I, f j = f i := ⟨i, hi, rfl⟩
    simp only [F, dif_pos hp]
    exact hf _ hp.choose_spec.1 _ hi hp.choose_spec.2
  exact (card_le_card this).trans card_image_le

omit O X hgen hne hm s3 s4 [Fintype G] [DecidableEq G] [Group G] in
lemma testBit_bits {L : List ℕ} {i : ℕ} : Nat.testBit (bits L) i = true ↔ i ∈ L := by
  refine ⟨bits_spec, fun hi => ?_⟩
  induction L with
  | nil => simp at hi
  | cons n L ih =>
    change Nat.testBit (bits L ||| 1 <<< n) i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hi with rfl | hi
    · right; simp [Nat.testBit_shiftLeft]
    · exact Or.inl (ih hi)

/-- the paths through the exits in `S` -/
def pathSet (S : Finset ℕ) : Finset ℕ := insert 10 (S ∪ (S ×ˢ range 8).image fun x => pth x.1 x.2)

omit O X hgen hne hm s3 s4 [Fintype G] [DecidableEq G] [Group G] in
lemma cMask_sub {Dl : List ℕ} (hD : dOk t Dl = true) {S : Finset ℕ} {s i : ℕ} (hs : ∀ d < 10, bit s d = true → d ∈ S)
    (h : Nat.testBit (cMask Dl s) i = true) : i ∈ (pathSet S).image (colr t) := by
  rw [dOk, Bool.and_eq_true] at hD
  obtain ⟨h0, hD⟩ := hD
  have key : ∀ n ≤ 10, Nat.testBit (Nat.rec (Nat.shiftLeft 1 10) (fun d r => Nat.lor r (bif bit s d then Dl.getD d 0 else 0)) n : ℕ) i = true →
      i ∈ (pathSet S).image (colr t) := by
    intro n hn
    induction n with
    | zero =>
      intro h
      have h1 : Nat.testBit (bits [10]) i = true := h
      have h2 : i = 10 := by simpa using bits_spec h1
      exact mem_image.2 ⟨10, mem_insert_self _ _, by rw [h2, Nat.eq_of_beq_eq_true h0]⟩
    | succ n ih =>
      intro h
      change Nat.testBit (_ ||| _) i = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih (by omega) h
      · cases hb : bit s n with
        | false => rw [hb] at h; simp at h
        | true =>
          rw [hb, _root_.cond_true, Nat.eq_of_beq_eq_true (allN_spec hD (show n < 10 by omega))] at h
          have hS := hs n (by omega) hb
          rcases List.mem_cons.1 (bits_spec h) with rfl | h
          · exact mem_image.2 ⟨n, mem_insert_of_mem (mem_union_left _ hS), rfl⟩
          · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
            refine mem_image.2 ⟨pth n e, mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨(n, e), ?_, rfl⟩)), rfl⟩
            refine mem_product.2 ⟨hS, mem_range.2 ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he; omega
  exact key 10 le_rfl h

omit O X hgen hne hm s3 s4 [Fintype G] [DecidableEq G] [Group G] in
lemma popc_mask {Dl : List ℕ} (hD : dOk t Dl = true) {S : Finset ℕ} {s : ℕ} (hs : ∀ d < 10, bit s d = true → d ∈ S) :
    popc 91 (nbit (cMask Dl s)) ≤ ((pathSet S).image (colr t)).card := by
  rw [popc_card 91 (fun i => Nat.testBit (cMask Dl s) i = true) _ fun i _ => nbit_eq _ _]
  exact card_le_card fun i hi => cMask_sub hD hs (mem_filter.1 hi).2

omit O X hgen hne hm s3 s4 [Fintype G] [DecidableEq G] [Group G] in
lemma pathSet_lt {S : Finset ℕ} (hS : ∀ d ∈ S, d < 10) : ∀ i ∈ pathSet S, i < 91 := by
  intro i hi
  rcases mem_insert.1 hi with rfl | hi
  · norm_num
  rcases mem_union.1 hi with hi | hi
  · have := hS i hi; omega
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    have := hS _ h1; have := mem_range.1 h2
    change 11 + 8 * x.1 + x.2 < 91; omega

open Classical in
/-- The number of points of `C` against the number of colours. -/
theorem colours_le {Dl : List ℕ} (hD : dOk t Dl = true) {S : Finset ℕ} (hS : ∀ d ∈ S, d < 10) {s : ℕ}
    (hs : ∀ d < 10, bit s d = true → d ∈ S) (g : G) (C : Finset (G ⧸ 𝔻)) (hg : (g : G ⧸ 𝔻) ∈ C)
    (hSC : ∀ d ∈ S, ((g * D[d] * a : G) : G ⧸ 𝔻) ∈ C) :
    popc 91 (nbit (cMask Dl s)) ≤ C.card +
      ((S ×ˢ range 8).filter fun x => ((g * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∉ C).card := by
  refine (popc_mask hD hs).trans ?_
  set I := pathSet S with hI
  have hlt := pathSet_lt hS
  have h1 : (I.image (colr t)).card ≤ (I.image (pt a b c g)).card :=
    card_image_le_of I _ _ fun i hi j hj h => compat O X hgen hne hm s3 s4 g (hlt i hi) (hlt j hj) h
  refine h1.trans ?_
  have h2 : I.image (pt a b c g) ⊆ C ∪ ((S ×ˢ range 8).filter fun x => ((g * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∉ C).image
      fun x => pt a b c g (pth x.1 x.2) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    rcases mem_insert.1 hi with rfl | hi
    · rw [pt_c]; exact mem_union_left _ hg
    rcases mem_union.1 hi with hi | hi
    · rw [pt_n (hS i hi)]; exact mem_union_left _ (hSC i hi)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
      by_cases h : ((g * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C
      · rw [pt_p (mem_range.1 (mem_product.1 hx).2)]; exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h⟩, rfl⟩)
  exact (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
end

end OrderFive
