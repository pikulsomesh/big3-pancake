import OrderSix.Lists
import OrderSix.Forest

/-! From the lists of relations to the conditions of Theorem B (`lovasz/order6/ORDER6.md`, sections 6.2,
6.4 and 7). -/

namespace OrderSix

universe u

open HardCase PathTheorem
open TheoremD (Invs)
open FaceAny (Arc arcTr)

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

lemma swap_invs (I : Invs a b c) : Invs b a c :=
  ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩

/-- `a, b, c` are odd: the Cayley graph is bipartite. -/
structure Odd3 (χ : G →* ℤˣ) (a b c : G) : Prop where
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1

lemma Odd3.dw {χ : G →* ℤˣ} (X : Odd3 χ a b c) (x : ℕ) : χ (ev a b c (dw x)) = (-1) ^ x := by
  rw [ev_dw, map_mul, map_pow, map_pow, map_mul, X.xb, X.xc]
  conv_rhs => rw [← Nat.div_add_mod x 2, pow_add, pow_mul]
  norm_num

lemma neg_pow_odd {x : ℕ} (h : ((-1 : ℤˣ)) ^ x = -1) : x % 2 = 1 := by
  rcases Nat.even_or_odd x with h1 | h1
  · rw [h1.neg_one_pow] at h; exact absurd h (by decide)
  · exact Nat.odd_iff.1 h1
lemma neg_pow_even {x : ℕ} (h : ((-1 : ℤˣ)) ^ x = 1) : x % 2 = 0 := by
  rcases Nat.even_or_odd x with h1 | h1
  · exact Nat.even_iff.1 h1
  · rw [h1.neg_one_pow] at h; exact absurd h (by decide)

variable (O : Ok a b c l m) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
include O

lemma Ok.b_mem : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
lemma Ok.c_mem : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)

lemma Ok.a_notMem : a ∉ Subgroup.closure {b, c} := fun h =>
  O.I.b1 (O.free b O.b_mem (Subgroup.mul_mem _ (Subgroup.mul_mem _ h O.b_mem) h))

/-- the elements of `⟨b, c⟩` by numbers -/
lemma Ok.num (hm : 0 < m) {y : G} (hy : y ∈ Subgroup.closure {b, c}) :
    ∃ x < 2 * m, ev a b c (dw x) = y := by
  obtain ⟨x, hx, h⟩ := exists_dw O.I (by rw [O.hm]; exact hm) hy
  exact ⟨x, by rwa [O.hm] at hx, h⟩

include X

/-- a relation `(ac)^i y a d = 1` -/
lemma Ok.relJ (hm : 0 < m) {i : ℕ}
    (hJ : ∀ x y, x < 2 * m → y < 2 * m → (x + y) % 2 = 1 → ev a b c (jw i x y) ≠ 1) {y d : G} (hy : y ∈ Subgroup.closure {b, c})
    (hd : d ∈ Subgroup.closure {b, c}) (h : (a * c) ^ i * y * a * d = 1) : False := by
  obtain ⟨s, hs, rfl⟩ := O.num hm hy
  obtain ⟨t, ht, rfl⟩ := O.num hm hd
  refine hJ s t hs ht ?_ ?_
  · have := congrArg χ h
    rw [map_mul, map_mul, map_mul, map_pow, map_mul, X.xa, X.xc, X.dw, X.dw, map_one] at this
    apply neg_pow_odd
    rw [pow_add]
    have h1 : ((-1 : ℤˣ) * -1) ^ i = 1 := by simp
    rw [h1, one_mul, mul_assoc, mul_comm (-1 : ℤˣ), ← mul_assoc, mul_neg_one, neg_eq_iff_eq_neg] at this
    exact this
  · rw [← h, jw, ev_append, ev_append, ev_rep]
    simp [mul_assoc]

/-- The conditions on the face. -/
theorem Ok.faceG [Finite G] (hgen : Subgroup.closure {a, b, c} = ⊤) (hm : 5 ≤ m) (hl : 6 ≤ l)
    (hlm : l + 2 ≤ 2 * m) (hev : Even l)
    (hJ : ∀ i x y, 2 ≤ i → i ≤ l / 2 → x < 2 * m → y < 2 * m → (x + y) % 2 = 1 → ev a b c (jw i x y) ≠ 1)
    (hB : ∀ i k, 1 ≤ i → i < l → k < m → ev a b c (bw i k) ≠ 1) :
    FaceG a b c (Subgroup.closure {b, c}) m l := by
  have I := O.I
  have hbD := O.b_mem
  have hcD := O.c_mem
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  -- the relation for all exponents
  have key : ∀ j < l, ∀ y ∈ Subgroup.closure {b, c}, ∀ d ∈ Subgroup.closure {b, c},
      (a * c) ^ j * y * a * d = 1 → y = 1 ∨ y = c := by
    have low : ∀ j ≤ l / 2, ∀ y ∈ Subgroup.closure {b, c}, ∀ d ∈ Subgroup.closure {b, c},
        (a * c) ^ j * y * a * d = 1 → j = 1 ∧ y = c := by
      intro j hj y hy d hd h
      rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h2
      · rw [pow_zero, one_mul] at h
        have h1 : a = y⁻¹ * d⁻¹ := by
          have : a = y⁻¹ * (y * a * d) * d⁻¹ := by group
          rwa [h, mul_one] at this
        exact absurd (h1 ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) (Subgroup.inv_mem _ hd)) O.a_notMem
      · refine ⟨rfl, ?_⟩
        have h1 : a * (c * y) * a = d⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← h, pow_one]; simp only [mul_assoc]
        have := O.free (c * y) (Subgroup.mul_mem _ hcD hy) (h1 ▸ Subgroup.inv_mem _ hd)
        rw [eq_inv_of_mul_eq_one_right this, ic]
      · exact (O.relJ X (by omega) (fun x y => hJ j x y h2 hj) hy hd h).elim
    intro j hj y hy d hd h
    rcases Nat.lt_or_ge (l / 2) j with h2 | h2
    swap
    · exact Or.inr (low j h2 y hy d hd h).2
    · -- invert `ac` by conjugation with `c`
      have h3 : c * (a * c) ^ j * c = (a * c) ^ (l - j) := by
        have h4 : (a * c) ^ (l - j) = ((a * c) ^ j)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← pow_add, show l - j + j = l by omega, ← O.hl, pow_orderOf_eq_one]
        rw [h4, ← inv_pow, mul_inv_rev, ia, ic]
        have h5 := conj_pow (i := j) (a := c) (b := a * c)
        rw [ic] at h5
        rw [← h5]
        congr 1
        rw [mul_assoc, mul_assoc, I.c2, mul_one]
      left
      have h6 := low (l - j) (by obtain ⟨k, rfl⟩ := hev; omega) (c * y) (Subgroup.mul_mem _ hcD hy) (d * c)
        (Subgroup.mul_mem _ hd hcD) (by
          rw [← h3]
          have : c * (a * c) ^ j * c * (c * y) * a * (d * c) =
              c * ((a * c) ^ j * (c * c) * y * a * d) * c := by group
          rw [this, I.c2, mul_one, h, mul_one, I.c2])
      exact mul_left_cancel (h6.2.trans (mul_one c).symm)
  have hfin : IsOfFinOrder (a * c) := isOfFinOrder_of_finite _
  have hz : ∀ r ∈ Subgroup.zpowers (a * c), ∃ i < l, (a * c) ^ i = r := by
    intro r hr
    classical
    rw [← hfin.mem_powers_iff_mem_zpowers, hfin.mem_powers_iff_mem_range_orderOf] at hr
    obtain ⟨k, hk, h⟩ := Finset.mem_image.1 hr
    exact ⟨k, O.hl ▸ Finset.mem_range.1 hk, h⟩
  refine
    { a2 := I.a2, b2 := I.b2, braid := braid_of_pow I O.h3, b_mem := hbD, c2 := I.c2, D_eq := rfl
      gen := hgen, a_notMem := O.a_notMem, free := O.free, cardD := by rw [card_dihedral I, O.hm]
      I := I, order := O.hl, hn := hm, hl := hl, hln := hlm, even := hev, nbr := ?_, third := ?_ }
  · intro y hy e he h
    -- `e` may be replaced by a rotation
    obtain ⟨r, hr, hre⟩ : ∃ r ∈ Subgroup.zpowers (a * c), ∃ d ∈ Subgroup.closure {b, c}, e = r * d := by
      have J := swap_invs I
      rcases ((dihedral J).2.2 e).1 he with h1 | h1
      · exact ⟨e, h1, 1, Subgroup.one_mem _, (mul_one e).symm⟩
      · refine ⟨e * c, ?_, c, hcD, by rw [mul_assoc, I.c2, mul_one]⟩
        rw [show e * c = e * a * (a * c) by rw [mul_assoc, ← mul_assoc a a, I.a2, one_mul]]
        exact Subgroup.mul_mem _ (by
          have := (dihedral J).2.1 _ h1
          rwa [← mul_assoc, I.a2, one_mul] at this) (Subgroup.mem_zpowers _)
    obtain ⟨d, hd, rfl⟩ := hre
    have h1 := QuotientGroup.eq.1 h
    obtain ⟨j, hj, h2⟩ := hz r⁻¹ (Subgroup.inv_mem _ hr)
    refine key j hj y hy ((y * a)⁻¹ * (r * d) * d⁻¹) (Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ hd)) ?_
    rw [h2]; group
  · intro r hr h
    obtain ⟨i, hi, rfl⟩ := hz r hr
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp
    exfalso
    obtain ⟨x, hx, h1⟩ := O.num (by omega) (Subgroup.inv_mem _ h)
    have hx2 : x % 2 = 0 := by
      apply neg_pow_even
      rw [← X.dw, h1]
      simp [X.xa, X.xb, X.xc]
    refine hB i (x / 2) h0 hi (by omega) ?_
    rw [bw, show 2 * (x / 2) = x by omega, ev_cons, ev_cons, ev_append, ev_cons, ev_cons, ev_rep, h1]
    simp only [ev_cons, let0, let1, let2, ev_nil, mul_one, mul_inv_rev, ia, ib, mul_assoc]
    simp only [← mul_assoc a a, ← mul_assoc b b, I.a2, I.b2, one_mul, mul_inv_cancel_left]

/-! Complete subgraphs -/

/-- `yaD` is a common neighbour of `D` and `aD` -/
def Tri (a : G) (D : Subgroup G) (y : G) : Prop :=
  y ∈ D ∧ y ≠ 1 ∧ ∃ z ∈ D, ∃ w ∈ D, a * y * a * z * a * w = 1

omit O X in
/-- In a complete subgraph with `s + 2` points, two of them are moved to `D` and `aD`. -/
lemma exists_tri [Fintype G] {D : Subgroup G} (H : Pts a b c D)
    {K : Finset (G ⧸ D)} (hK : Clique a D K) (s : ℕ)
    (hs : K.card = s + 2) : ∃ Y : Finset G, Y.card = s ∧ (∀ y ∈ Y, Tri a D y) ∧
      ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → Tri a D (y⁻¹ * z) := by
  classical
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have T := arcTr H
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
  obtain ⟨g, h1, h2⟩ := T.tr p q ((1 : G) : G ⧸ D) (a : G) (hK p hp q hq hpq) ⟨1, rfl, by rw [one_mul]⟩
  -- the third points
  have ex : ∀ x ∈ (K.erase p).erase q, ∃ y ∈ D, g • x = (y * a : G) := by
    intro x hx
    obtain ⟨hxq, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨hxp, hx⟩ := Finset.mem_erase.1 hx
    obtain ⟨y, hy, h⟩ := T.inv g _ _ (hK p hp x hx hxp.symm)
    refine ⟨y, ?_, h.symm⟩
    have := QuotientGroup.eq.1 ((hy.trans h1).symm)
    simpa using this
  choose! f hf hfg using ex
  have hinj : Set.InjOn f ((K.erase p).erase q : Finset _) := fun x hx y hy h =>
    MulAction.injective g (by change g • x = g • y; rw [hfg x hx, hfg y hy, h])
  -- `aD` and `yaD` are neighbours
  have tri : ∀ y ∈ D, Arc a D ((a : G) : G ⧸ D) (y * a : G) → Tri a D y := by
    rintro y hy ⟨e, h3, h4⟩
    refine ⟨hy, ?_, ?_⟩
    · rintro rfl
      rw [one_mul] at h4
      exact T.irr (a : G) ⟨e, h3, h4⟩
    · have h5 := QuotientGroup.eq.1 h3
      have h6 := QuotientGroup.eq.1 h4
      refine ⟨((e * a)⁻¹ * (y * a))⁻¹, Subgroup.inv_mem _ h6, e⁻¹ * a, h5, ?_⟩
      have : a * y * a * ((e * a)⁻¹ * (y * a))⁻¹ * a * (e⁻¹ * a) = a * e * (a * a) * e⁻¹ * a := by group
      rw [this, H.a2, mul_one, mul_inv_cancel_right, H.a2]
  refine ⟨((K.erase p).erase q).image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩),
      Finset.card_erase_of_mem hp]
    omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    refine tri _ (hf x hx) ?_
    rw [← hfg x hx, ← h2]
    have hx' := Finset.mem_erase.1 hx
    exact T.inv g _ _ (hK q hq x (Finset.mem_of_mem_erase hx'.2) hx'.1.symm)
  · intro y hy z hz hyz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hz
    refine tri _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hf x hx)) (hf x' hx')) ?_
    have h3 := T.inv ((f x)⁻¹ * g) _ _ (hK x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) x'
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx')) fun h => hyz (by rw [h]))
    rw [mul_smul, mul_smul, hfg x hx, hfg x' hx'] at h3
    have e1 : ((f x)⁻¹ • ((f x * a : G) : G ⧸ D)) = (a : G) := by
      change (((f x)⁻¹ * (f x * a) : G) : G ⧸ D) = _
      rw [inv_mul_cancel_left]
    rw [e1] at h3
    rw [mul_assoc]
    exact h3

end OrderSix
