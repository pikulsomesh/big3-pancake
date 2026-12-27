import VertexLink.Gather

/-! Why the number of lifted cycles is odd (`lovasz/VERTEX_LINK.md`, Lemma 7).

`φ : G → Q` has the kernel `⟨ν⟩`, `ν = (bc)ᴹ`. In `Q` a 2-factor comes from the hexagon-free one by toggling the face
`⟨a, c⟩` and switching hexagons. If the cycles above `Z` could be numbered modulo 2 so that `ν` changes the number, then
adding up the changes along all `b`- and `c`-edges at `Z` shows that `Z` has an odd number of points. -/

namespace VertexLink

open Finset HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u v

variable {G : Type u} [Group G] {Q : Type v} [Group Q]

/-- `G` lies over `Q`, with kernel `⟨(bc)ᴹ⟩`. -/
structure Over (a b c : G) (D : Subgroup G) (M : ℕ) (φ : G →* Q) : Prop extends Central a b c D M where
  gen : Subgroup.closure {a, b, c} = ⊤
  surj : Function.Surjective φ
  ker : ∀ g, φ g = 1 ↔ g ∈ Subgroup.zpowers ((b * c) ^ M)
  I' : Invs (φ a) (φ b) (φ c)

/-- The 2-factor of `Q` comes from toggling the face and switching hexagons. -/
structure Toggle (a b c : Q) (l : ℕ) (col : Q → Q) : Prop where
  hexs : ∀ g, col g = b → col (g * a) = b
  face : ∀ g, col g = c ↔ ∃ i : ℕ, g = (c * a) ^ i ∨ g = (c * a) ^ i * c
  pow : (c * a) ^ l = 1
  l0 : 0 < l
  inj : ∀ i < l, ∀ k < l, (c * a) ^ i = (c * a) ^ k → i = k

lemma two_eq (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- Telescoping modulo 2. -/
lemma tele (F : ℕ → ZMod 2) (n : ℕ) : ∑ k ∈ range n, (F (k + 1) + F k) = F n + F 0 := by
  induction n with
  | zero => simp [two_eq]
  | succ n ih =>
    rw [sum_range_succ, ih]
    linear_combination two_eq (F n)

namespace Over
variable {a b c : G} {D : Subgroup G} {M : ℕ} {φ : G →* Q} (O : Over a b c D M φ)
include O

lemma φν : φ ((b * c) ^ M) = 1 := (O.ker _).2 (Subgroup.mem_zpowers _)

/-- Two elements over the same one differ by a power of `ν`. -/
lemma same {g g' : G} (h : φ g = φ g') : ∃ k : ℤ, g' = ((b * c) ^ M) ^ k * g := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((O.ker (g' * g⁻¹)).1 (by rw [map_mul, map_inv, h, mul_inv_cancel]))
  exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩

variable {Z : Finset (Q ⧸ Subgroup.closure {φ b, φ c})} {h : G → ZMod 2}
  (hν : ∀ g, ((φ g : Q) : Q ⧸ Subgroup.closure {φ b, φ c}) ∈ Z → h ((b * c) ^ M * g) = h g + 1)
include hν

local notation "ν" => (b * c) ^ M
local notation "pt" => fun x : Q => (x : Q ⧸ Subgroup.closure {φ b, φ c})

lemma num (g : G) (hg : pt (φ g) ∈ Z) (k : ℤ) : h (ν ^ k * g) = h g + k := by
  have hk : ∀ k : ℤ, pt (φ (ν ^ k * g)) ∈ Z := fun k => by
    rw [map_mul, map_zpow, O.φν, one_zpow, one_mul]; exact hg
  have step : ∀ k : ℤ, h (ν ^ (k + 1) * g) = h (ν ^ k * g) + 1 := fun k => by
    rw [add_comm, zpow_add, zpow_one, mul_assoc]; exact hν _ (hk k)
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]; push_cast; ring
  | pred k ih =>
    have := step (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    push_cast at this ⊢
    linear_combination -this

/-- The change along two edges does not depend on the element of `G`. -/
lemma rep {g g' s t : G} (hg : φ g = φ g') (h1 : pt (φ g * φ s) ∈ Z) (h2 : pt (φ g * φ t) ∈ Z) :
    h (g * s) + h (g * t) = h (g' * s) + h (g' * t) := by
  obtain ⟨k, rfl⟩ := O.same hg
  rw [mul_assoc, mul_assoc, O.num hν _ (by rw [map_mul]; exact h1), O.num hν _ (by rw [map_mul]; exact h2)]
  linear_combination -(two_eq (k : ZMod 2))

variable {col : Q → Q} {l : ℕ} {χ : Q →* ℤˣ}

/-- The switched hexagons contribute nothing. -/
lemma sum_hexs [Fintype Q] (hv : Valid (φ a) (φ b) (φ c) col) (T : Toggle (φ a) (φ b) (φ c) l col)
    (stay : ∀ x, col x ≠ φ a → pt x ∈ Z ∧ pt (x * φ a) ∈ Z)
    (xa : χ (φ a) = -1) (xb : χ (φ b) = -1) (out : Q → G) (hout : ∀ x, φ (out x) = x) :
    ∑ x ∈ univ.filter (fun x => χ x = 1 ∧ col x = φ b), (h (out x * b) + h (out x * a)) = 0 := by
  set S := univ.filter (fun x => χ x = 1 ∧ col x = φ b) with hS
  set f : Q → ZMod 2 := fun x => h (out x * b) + h (out x * a) with hf
  have bD : φ b ∈ Subgroup.closure {φ b, φ c} := Subgroup.subset_closure (by simp)
  have hmem : ∀ x ∈ S, x * (φ b * φ a) ∈ S := fun x hx => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_univ _, by simp [h1, xa, xb], ?_⟩
    rw [← mul_assoc]
    refine T.hexs _ ?_
    have := (hv x).2; rwa [h2] at this
  have himg : S.image (· * (φ b * φ a)) = S := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_of_injective _ (mul_left_injective _)])
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hmem x hx
  have inv : ∀ f : Q → ZMod 2, ∑ x ∈ S, f (x * (φ b * φ a)) = ∑ x ∈ S, f x := fun f => by
    conv_rhs => rw [← himg]
    rw [sum_image fun x _ y _ h => mul_left_injective _ h]
  have ev : ∀ g : G, φ g ∈ S → f (φ g) = h (g * b) + h (g * a) := fun g hg => by
    obtain ⟨-, -, h2⟩ := mem_filter.1 hg
    have h3 := stay (φ g) (by rw [h2]; exact O.I'.ab.symm)
    refine O.rep hν (hout _) ?_ ?_ <;> rw [hout]
    · change ((_ : Q) : Q ⧸ _) ∈ Z; rw [QuotientGroup.mk_mul_of_mem _ bD]; exact h3.1
    · exact h3.2
  have key : ∀ x ∈ S, f x + f (x * (φ b * φ a)) + f (x * (φ b * φ a) * (φ b * φ a)) = 0 := by
    intro x hx
    obtain ⟨g, rfl⟩ := O.surj x
    have e1 : φ g * (φ b * φ a) = φ (g * (b * a)) := by simp
    have e2 : φ g * (φ b * φ a) * (φ b * φ a) = φ (g * (b * a) * (b * a)) := by simp [mul_assoc]
    have m1 := hmem _ hx
    have m2 := hmem _ m1
    rw [e2] at m2 ⊢; rw [e1] at m1 ⊢
    rw [ev _ hx, ev _ m1, ev _ m2]
    have aa := O.hex.aa; have bb := O.hex.bb; have aba := O.hex.aba
    have w1 : g * (b * a) * b = g * a * b * a := by rw [aba]; simp only [mul_assoc]
    have w2 : g * (b * a) * a = g * b := by rw [← mul_assoc, aa]
    have w3 : g * (b * a) * (b * a) = g * a * b := by
      calc g * (b * a) * (b * a) = g * b * a * b * a := by simp only [mul_assoc]
        _ = g * a * b := by rw [aba, bb]
    rw [w3, w1, w2, bb]
    linear_combination two_eq (h (g * b)) + two_eq (h (g * a)) + two_eq (h (g * a * b * a))
  have h1 := sum_congr rfl key
  rw [sum_const_zero, sum_add_distrib, sum_add_distrib, inv f, inv fun x => f (x * (φ b * φ a)), inv f] at h1
  linear_combination h1 - two_eq (∑ x ∈ S, f x)

/-- The face contributes the number of `ν` in `(ca)ˡ`. -/
lemma sum_face [Fintype Q] (T : Toggle (φ a) (φ b) (φ c) l col)
    (stay : ∀ x, col x ≠ φ a → pt x ∈ Z ∧ pt (x * φ a) ∈ Z)
    (xa : χ (φ a) = -1) (xc : χ (φ c) = -1) (out : Q → G) (hout : ∀ x, φ (out x) = x)
    {σ : ℤ} (hσ : (c * a) ^ l = ν ^ σ) :
    ∑ x ∈ univ.filter (fun x => χ x = 1 ∧ col x = φ c), (h (out x * c) + h (out x * a)) = σ := by
  have cD : φ c ∈ Subgroup.closure {φ b, φ c} := Subgroup.subset_closure (by simp)
  have xp : ∀ i : ℕ, χ ((φ c * φ a) ^ i) = 1 := fun i => by rw [map_pow, map_mul, xa, xc]; norm_num
  have hS : univ.filter (fun x => χ x = 1 ∧ col x = φ c) = (range l).image fun i => (φ c * φ a) ^ i := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, rfl | rfl⟩ := (T.face x).1 h2
      · refine ⟨i % l, Nat.mod_lt _ T.l0, ?_⟩
        conv_rhs => rw [← Nat.mod_add_div i l, pow_add, pow_mul, T.pow, one_pow, mul_one]
      · rw [map_mul, xp, xc] at h1; exact absurd h1 (by decide)
    · rintro ⟨i, -, rfl⟩
      exact ⟨xp i, (T.face _).2 ⟨i, Or.inl rfl⟩⟩
  rw [hS, sum_image fun i hi k hk h => T.inj i (by simpa using hi) k (by simpa using hk) h]
  have mem : ∀ i : ℕ, pt ((φ c * φ a) ^ i) ∈ Z ∧ pt ((φ c * φ a) ^ i * φ a) ∈ Z := fun i =>
    stay _ (by rw [(T.face _).2 ⟨i, Or.inl rfl⟩]; exact O.I'.ac.symm)
  have ev : ∀ i ∈ range l, h (out ((φ c * φ a) ^ i) * c) + h (out ((φ c * φ a) ^ i) * a) =
      h ((c * a) ^ (i + 1) * a) + h ((c * a) ^ i * a) := fun i _ => by
    have e : (c * a) ^ (i + 1) * a = (c * a) ^ i * c := by
      rw [pow_succ, mul_assoc, mul_assoc c, O.I.a2, mul_one]
    rw [e]
    refine O.rep hν (by rw [hout]; simp) ?_ ?_ <;> rw [hout]
    · change ((_ : Q) : Q ⧸ _) ∈ Z; rw [QuotientGroup.mk_mul_of_mem _ cD]; exact (mem i).1
    · exact (mem i).2
  rw [sum_congr rfl ev, tele fun i => h ((c * a) ^ i * a), hσ, pow_zero, one_mul,
    O.num hν a (by have := (mem 0).2; rwa [pow_zero, one_mul] at this)]
  linear_combination two_eq (h a)

/-- One turn around each point of `Z`. -/
lemma sum_points [Fintype Q] (hord : orderOf (φ b * φ c) = M)
    (xb : χ (φ b) = -1) (xc : χ (φ c) = -1) (out : Q → G) (hout : ∀ x, φ (out x) = x) :
    ∑ x ∈ univ.filter (fun x => χ x = 1 ∧ pt x ∈ Z), (h (out x * b) + h (out x * c)) = Z.card := by
  have bD : φ b ∈ Subgroup.closure {φ b, φ c} := Subgroup.subset_closure (by simp)
  have cD : φ c ∈ Subgroup.closure {φ b, φ c} := Subgroup.subset_closure (by simp)
  have ρD : ∀ k : ℕ, (φ b * φ c) ^ k ∈ Subgroup.closure {φ b, φ c} := fun k =>
    Subgroup.pow_mem _ (mul_mem bD cD) k
  have xp : ∀ k : ℕ, χ ((φ b * φ c) ^ k) = 1 := fun k => by rw [map_pow, map_mul, xb, xc]; norm_num
  have cc : ∀ g : G, g * c * c = g := fun g => by rw [mul_assoc, O.I.c2, mul_one]
  rw [← sum_fiberwise_of_maps_to (t := Z) (g := pt) fun x hx => (mem_filter.1 hx).2.2]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [Nat.cast_one]
  obtain ⟨y, hy1, rfl⟩ : ∃ y : Q, χ y = 1 ∧ pt y = p := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    rcases Int.units_eq_one_or (χ y) with h1 | h1
    · exact ⟨y, h1, rfl⟩
    · exact ⟨y * φ b, by rw [map_mul, h1, xb]; norm_num, QuotientGroup.mk_mul_of_mem _ bD⟩
  obtain ⟨g, rfl⟩ := O.surj y
  have hS : (univ.filter (fun x => χ x = 1 ∧ pt x ∈ Z)).filter (fun x => pt x = pt (φ g)) =
      (range M).image fun k => φ g * (φ b * φ c) ^ k := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      have h3 := QuotientGroup.eq.1 h2.symm
      obtain ⟨n, h4 | h4⟩ := (mem_dihedral O.I'.b2 O.I'.c2).1 h3
      · have hM : (0 : ℤ) < M := by exact_mod_cast O.M0
        have h5 := Int.emod_nonneg n hM.ne'; have h6 := Int.emod_lt_of_pos n hM
        refine ⟨(n % M).toNat, by omega, ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg h5, ← hord, zpow_mod_orderOf, ← h4, mul_inv_cancel_left]
      · exfalso
        have h5 := congrArg χ h4
        simp only [map_mul, map_inv, map_zpow, h1, hy1, xb, xc] at h5
        norm_num at h5
    · rintro ⟨k, -, rfl⟩
      have h1 : pt (φ g * (φ b * φ c) ^ k) = pt (φ g) := QuotientGroup.mk_mul_of_mem _ (ρD k)
      exact ⟨⟨by rw [map_mul, xp, hy1, one_mul], by change pt _ ∈ Z; rw [h1]; exact hp⟩, h1⟩
  rw [hS, sum_image fun i hi k hk h => pow_injOn_Iio_orderOf (by simpa [hord] using hi) (by simpa [hord] using hk)
    (mul_left_cancel h)]
  have ev : ∀ k ∈ range M, h (out (φ g * (φ b * φ c) ^ k) * b) + h (out (φ g * (φ b * φ c) ^ k) * c) =
      h (g * (b * c) ^ (k + 1) * c) + h (g * (b * c) ^ k * c) := fun k _ => by
    have e : g * (b * c) ^ (k + 1) * c = g * (b * c) ^ k * b := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc _ b c, cc]
    rw [e]
    refine O.rep hν (by rw [hout]; simp) ?_ ?_ <;> rw [hout] <;> change ((_ : Q) : Q ⧸ _) ∈ Z
    · rw [QuotientGroup.mk_mul_of_mem _ bD, QuotientGroup.mk_mul_of_mem _ (ρD k)]; exact hp
    · rw [QuotientGroup.mk_mul_of_mem _ cD, QuotientGroup.mk_mul_of_mem _ (ρD k)]; exact hp
  rw [sum_congr rfl ev, tele fun k => h (g * (b * c) ^ k * c), pow_zero, mul_one]
  have hgc : pt (φ (g * c)) ∈ Z := by
    change ((_ : Q) : Q ⧸ _) ∈ Z; rw [map_mul, QuotientGroup.mk_mul_of_mem _ cD]; exact hp
  rcases O.comm_or O.gen g with h1 | h1
  · rw [h1, mul_assoc, hν _ hgc]; linear_combination two_eq (h (g * c))
  · have := O.num hν _ hgc (-1)
    rw [zpow_neg_one] at this
    rw [h1, mul_assoc, this]; push_cast; linear_combination two_eq (h (g * c)) - two_eq 1

/-- **Parity.** If the flags above `Z` can be numbered modulo 2 such that `ν` changes the number and the edges of the
2-factor do not, and `(ca)ˡ` is an odd power of `ν`, then `Z` has an odd number of points. -/
theorem odd_card [Finite Q] (hord : orderOf (φ b * φ c) = M) (hv : Valid (φ a) (φ b) (φ c) col)
    (T : Toggle (φ a) (φ b) (φ c) l col) (stay : ∀ x, col x ≠ φ a → pt x ∈ Z ∧ pt (x * φ a) ∈ Z)
    (along : ∀ g s, (s = a ∨ s = b ∨ s = c) → pt (φ g) ∈ Z → φ s ≠ col (φ g) → h (g * s) = h g)
    (xa : χ (φ a) = -1) (xb : χ (φ b) = -1) (xc : χ (φ c) = -1) {σ : ℤ} (hσ : (c * a) ^ l = ν ^ σ) (ho : Odd σ) :
    Odd Z.card := by
  have := Fintype.ofFinite Q
  choose out hout using O.surj
  have h1 := O.sum_points hν hord xb xc out hout
  have h2 := O.sum_hexs hν hv T stay xa xb out hout
  have h3 := O.sum_face hν T stay xa xc out hout hσ
  have I := O.I'
  have h4 : ∑ x ∈ univ.filter (fun x => χ x = 1 ∧ pt x ∈ Z), (h (out x * b) + h (out x * c)) =
      ∑ x ∈ univ.filter (fun x => χ x = 1 ∧ col x = φ b), (h (out x * b) + h (out x * a)) +
      ∑ x ∈ univ.filter (fun x => χ x = 1 ∧ col x = φ c), (h (out x * c) + h (out x * a)) := by
    have e : ∀ x, χ x = 1 ∧ pt x ∈ Z → h (out x * b) + h (out x * c) =
        (if col x = φ b then h (out x * b) + h (out x * a) else 0) +
          (if col x = φ c then h (out x * c) + h (out x * a) else 0) := by
      rintro x ⟨-, hx⟩
      have al : ∀ s, (s = a ∨ s = b ∨ s = c) → φ s ≠ col x → h (out x * s) = h (out x) := fun s hs hne =>
        along _ s hs (by rw [hout]; exact hx) (by rwa [hout])
      rcases (hv x).1 with h5 | h5 | h5
      · rw [al b (by simp) (by rw [h5]; exact I.ab.symm), al c (by simp) (by rw [h5]; exact I.ac.symm), h5,
          ite_eq_right I.ab, ite_eq_right I.ac]
        linear_combination two_eq (h (out x))
      · rw [al a (by simp) (by rw [h5]; exact I.ab), al c (by simp) (by rw [h5]; exact I.bc.symm), h5,
          ite_eq_left rfl, ite_eq_right I.bc, add_zero]
      · rw [al a (by simp) (by rw [h5]; exact I.ac), al b (by simp) (by rw [h5]; exact I.bc), h5,
          ite_eq_left rfl, ite_eq_right I.bc.symm, zero_add, add_comm]
    rw [sum_congr rfl fun x hx => e x (mem_filter.1 hx).2, sum_add_distrib]
    congr 1
    · rw [← sum_filter, filter_filter]
      refine sum_congr (filter_congr fun x _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩) fun _ _ => rfl
      exact (stay x (by rw [h.2]; exact I.ab.symm)).1
    · rw [← sum_filter, filter_filter]
      refine sum_congr (filter_congr fun x _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩) fun _ _ => rfl
      exact (stay x (by rw [h.2]; exact I.ac.symm)).1
  rw [h1, h2, h3, zero_add] at h4
  obtain ⟨t, rfl⟩ := ho
  rw [← ZMod.natCast_eq_one_iff_odd, h4]
  push_cast
  linear_combination two_eq (t : ZMod 2)

end Over
end VertexLink
