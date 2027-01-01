import ThreeLift.Turn

/-! One copy of the curve (`THREE_ORDERS.md`, section 7). In the group `Q` the overlap is `{1, r}`, and `π` maps `M` onto
`Q`. Over the points of the curve there are several copies of the curve in `M`. If one of them is closed, only the links of
this copy are left out. The circles of the pattern still lie over the bags of `Q`. -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes const_coset)
open ReflMap (Ch bagC)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- A closed copy of the curve: `s k` lies over `g k`, and the copy closes in `M`. -/
structure Sheet {M Q : Type u} [Group M] [Group Q] (a b c : M) (D : Subgroup M) (χ : M →* ℤˣ) (π : M →* Q)
    (D' : Subgroup Q) (χ' : Q →* ℤˣ) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (s : ZMod 2 → M) : Prop
    extends Down a b c D χ π D' χ' where
  lift : ∀ k, π (s k) = g k
  next : ∀ k, ou b c s i k * a = s (k + 1)

variable {M Q : Type u} [Group M] [Group Q] {a b c : M} {D : Subgroup M} {χ : M →* ℤˣ} {π : M →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  {s : ZMod 2 → M}

section
variable (J : Invs a (a * b * a) c) (hJ : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J' : Invs (π a) (π a * π b * π a) (π c))
  (hJ' : π a * (π a * π b * π a) * π a = π a * π b * π a * π a * (π a * π b * π a))

lemma cov : Cover (hexes3 J hJ) (hexes3 J' hJ') π where
  τ x := map_mul π x c
  α x := map_mul π x a
  β x := by
    change π (x * (a * b * a)) = π x * (π a * π b * π a)
    simp only [map_mul]

end

lemma π_nb (x : M) (t : Bool) : π (nb a b x t) = nb (π a) (π b) (π x) t := by
  cases t <;> simp [nb]

section
variable (T : Sheet a b c D χ π D' χ' g i s)
include T

lemma Sheet.pow (k : ZMod 2) (j : ℕ) : π (s k * (c * b) ^ j) = g k * (π c * π b) ^ j := by
  rw [map_mul, T.lift, map_pow, map_mul]

lemma Sheet.inner {x : M} (h : Inner b c s i x) : Inner (π b) (π c) g i (π x) := by
  obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
  · exact ⟨k, j, h0, hj, Or.inl (T.pow k j)⟩
  · exact ⟨k, j, h0, hj, Or.inr (by rw [map_mul _ _ b, T.pow])⟩

lemma Sheet.inC {x : M} (h : InC b c s i x) : InC (π b) (π c) g i (π x) := by
  obtain ⟨k, j, hj, rfl | rfl⟩ := h
  · exact ⟨k, j, hj, Or.inl (T.pow k j)⟩
  · exact ⟨k, j, hj, Or.inr (by rw [map_mul _ _ c, T.pow])⟩

lemma Sheet.ends {x : M} (h : Ends b c s i x) : Ends (π b) (π c) g i (π x) := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, Or.inl (T.lift k)⟩
  · exact ⟨k, Or.inr (by rw [ou, ou, map_mul _ _ b, T.pow])⟩

lemma Sheet.split {x : M} : InC b c s i x ↔ Ends b c s i x ∨ Inner b c s i x := by
  constructor
  · rintro ⟨k, j, hj, h | h⟩
    · rcases Nat.eq_zero_or_pos j with rfl | h0
      · exact Or.inl ⟨k, Or.inl (by rw [h, pow_zero, mul_one])⟩
      · exact Or.inr ⟨k, j, h0, hj, Or.inl h⟩
    · rcases Nat.lt_or_ge j (i k) with h1 | h1
      · exact Or.inr ⟨k, j + 1, by omega, h1, Or.inr (by rw [h, pow_b T.H])⟩
      · obtain rfl : j = i k := le_antisymm hj h1
        exact Or.inl ⟨k, Or.inr (by rw [h, ou, pow_b T.H])⟩
  · rintro (⟨k, rfl | rfl⟩ | h)
    · exact ⟨k, 0, Nat.zero_le _, Or.inl (by rw [pow_zero, mul_one])⟩
    · exact ⟨k, i k, le_rfl, Or.inr (by rw [ou, pow_b T.H])⟩
    · exact Inner.inC T.H h

lemma Sheet.s_a (k : ZMod 2) : s k * a = ou b c s i (k + 1) := by
  have := T.next (k + 1)
  rw [(u1 k).2] at this
  rw [← this, T.H.aa]

lemma Sheet.ends_a {x : M} (h : Ends b c s i x) : Ends b c s i (x * a) := by
  obtain ⟨k, rfl | rfl⟩ := h
  exacts [⟨k + 1, Or.inr (T.s_a k)⟩, ⟨k + 1, Or.inl (T.next k)⟩]

end

section
variable (S : Down a b c D χ π D' χ')
include S

lemma Down.map_D : D' = D.map π := by rw [S.H'.D_eq, S.H.D_eq, MonoidHom.map_closure, Set.image_pair]

/-- The points of `M` are the points of `Q`. -/
lemma Down.pt {x y : M} : (π x : Q ⧸ D') = π y ↔ (x : M ⧸ D) = y := by
  have hk : π.ker ≤ D := S.ker.trans (ReflEvenCore.zpowers_le S.H S.I S.xa S.xb S.xc)
  rw [QuotientGroup.eq, QuotientGroup.eq, S.map_D, ← map_inv, ← map_mul]
  constructor
  · rintro ⟨z, hz, h⟩
    have h1 : z⁻¹ * (x⁻¹ * y) ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have := D.mul_mem hz (hk h1)
    rwa [mul_inv_cancel_left] at this
  · exact fun h => ⟨_, h, rfl⟩

end

section
variable (T : Sheet a b c D χ π D' χ' g i s)
  (E : Fl (π a) (π b) (π c) D' χ' r n) (R : Ring (π a) (π b) (π c) D' χ' g i neg) (hn : ∀ k, ¬ neg k)
include T E R hn

/-- The two other points of a hexagon with two inner vertices are off the curve. -/
lemma Sheet.off {y : M} (hy : Inner b c s i y) :
    ¬ OnC (π a) (π b) (π c) D' g i neg (π (y * a) : Q ⧸ D') ∧
      ¬ OnC (π a) (π b) (π c) D' g i neg (π (y * b * a) : Q ⧸ D') := by
  have := inner_off T.H' T.xb' T.xc' E R hn (T.inner hy)
  simpa only [map_mul] using this

lemma Sheet.nends {x : M} (h : Inner b c s i x) : ¬ Ends b c s i x := fun h1 =>
  inner_ends T.H' T.xb' T.xc' E R hn (T.inner h) (T.ends h1)

lemma Sheet.ends_b {x : M} (h : Ends b c s i x) : ¬ InC b c s i (x * b) := fun h1 =>
  ThreeRefl.ends_b T.H' T.xb' T.xc' E R hn (T.ends h) (by rw [← map_mul]; exact T.inC h1)

lemma Sheet.not_inC {x : M} (h : ∀ k, (π x : Q ⧸ D') ≠ g k) : ¬ InC b c s i x := fun h1 =>
  ThreeRefl.not_inC T.H' T.xb' T.xc' E R hn h (T.inC h1)

/-- A vertex over the curve that is not left out is not joined by an `a`-edge to a left-out one. -/
lemma Sheet.no_cross {x : M} (h : ¬ InC b c s i x) (hx : OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D')) :
    ¬ InC b c s i (x * a) := fun h1 => by
  rcases T.split.1 h1 with h2 | h2
  · have h3 := T.ends_a h2
    rw [T.H.aa] at h3
    exact h (T.split.2 (Or.inl h3))
  · have h3 := (T.off E R hn h2).1
    rw [T.H.aa] at h3; exact h3 hx

/-- Inner vertices with the same image are equal. -/
lemma Sheet.inner_inj {x y : M} (hx : Inner b c s i x) (hy : Inner b c s i y) (hxy : π x = π y) : x = y := by
  have key : ∀ (k l : ZMod 2) (j j' : ℕ), j ≤ i k → j' ≤ i l → g k * (π c * π b) ^ j = g l * (π c * π b) ^ j' →
      s k * (c * b) ^ j = s l * (c * b) ^ j' := by
    intro k l j j' hj hj' h
    obtain rfl : k = l := R.inj _ _ (by rw [← p_pow T.H' (g k) j, h, p_pow T.H'])
    have := R.turn k
    rw [pow_inj (b := π b) (c := π c) (by omega) (by omega) h]
  have sg : ∀ k j, χ' (g k * (π c * π b) ^ j) = 1 := fun k j => by rw [chi_pow T.xb' T.xc', R.sign]
  obtain ⟨k, j, -, hj, e⟩ := hx
  obtain ⟨l, j', -, hj', e'⟩ := hy
  rcases e with rfl | rfl <;> rcases e' with rfl | rfl
  · rw [T.pow, T.pow] at hxy; exact key _ _ _ _ hj hj' hxy
  · rw [map_mul _ _ b, T.pow, T.pow] at hxy
    have := congrArg χ' hxy
    rw [chi_b T.xb', sg, sg] at this; exact absurd this (by decide)
  · rw [map_mul _ _ b, T.pow, T.pow] at hxy
    have := congrArg χ' hxy
    rw [chi_b T.xb', sg, sg] at this; exact absurd this (by decide)
  · rw [map_mul _ _ b, map_mul _ _ b, T.pow, T.pow] at hxy
    rw [key _ _ _ _ hj hj' (mul_right_cancel hxy)]

variable (J : Invs a (a * b * a) c) (hJ : a * (a * b * a) * a = a * b * a * a * (a * b * a))

/-- **The pattern of one copy of the curve.** -/
theorem Sheet.pat : Pat (hexes3 J hJ) (InC b c s i) (Ends b c s i) where
  Qτ x h := ShortChains.InC.mul_c T.H h
  AQ x h := T.split.2 (Or.inl h)
  Aα x h := T.ends_a h
  Aβ x h := by
    rw [be J hJ T.H]
    refine T.not_inC E R hn fun k => ?_
    have := ends_third T.H' T.xb' T.xc' E R hn (T.ends h) k
    rwa [map_mul _ _ b, T.H'.pb, map_mul, map_mul]
  Ao x h := by rw [oo J hJ T.H]; exact T.ends_b E R hn h
  Io x h hA := by
    rw [oo J hJ T.H]; exact Inner.inC T.H ((Inner.mul_b T.H).2 ((T.split.1 h).resolve_left hA))
  Iα x h hA := T.not_inC E R hn fun k hk =>
    (T.off E R hn ((T.split.1 h).resolve_left hA)).1 (Or.inl ⟨k, hk⟩)
  Iβ x h hA := by
    rw [be J hJ T.H]
    refine T.not_inC E R hn fun k hk => ?_
    rw [map_mul _ _ b, T.H'.pb] at hk
    exact (T.off E R hn ((T.split.1 h).resolve_left hA)).2 (Or.inl ⟨k, hk⟩)

/-- A pair goes straight across the hexagon, or lies over the pair in the quotient. -/
lemma Sheet.base_or (J' : Invs (π a) (π a * π b * π a) (π c))
    (hJ' : π a * (π a * π b * π a) * π a = π a * π b * π a * π a * (π a * π b * π a)) (x : M) :
    base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x = x * b ∨
    π (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x) =
      base (hexes3 J' hJ') (InC (π b) (π c) g i) (Ends (π b) (π c) g i) (π x) := by
  have W := T.pat E R hn J hJ
  have W' := ThreeRefl.pat T.H' T.xb' T.xc' E R hn J' hJ'
  have C := cov (π := π) J hJ J' hJ'
  have hin : ∀ {y : M}, InC b c s i y → ¬ Ends b c s i y →
      InC (π b) (π c) g i (π y) ∧ ¬ Ends (π b) (π c) g i (π y) := fun h h1 => by
    have h2 := T.inner ((T.split.1 h).resolve_left h1)
    exact ⟨Inner.inC T.H' h2, inner_ends T.H' T.xb' T.xc' E R hn h2⟩
  rcases W.cases x with ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, h1⟩ | ⟨h, h1, h2, h3⟩ | h | ⟨h, h1, h2, h3⟩
  · right; rw [Pat.base_A h hA, C.α, Pat.base_A (T.inC h) (T.ends hA)]
  · left; rw [Pat.base_I h hA, oo J hJ T.H]
  · right
    obtain ⟨k1, k2⟩ := hin h1 (W.nA h)
    rw [C.α] at k1 k2
    have k3 := W'.Iα _ k1 k2
    rw [(hexes3 J' hJ').αα] at k3
    rw [Pat.base_α h h1, C.β, C.α, Pat.base_α k3 k1]
  · right
    obtain ⟨k1, k2⟩ := hin h2 h3
    rw [C.β] at k1 k2
    have k3 := W'.Iβ _ k1 k2
    rw [(hexes3 J' hJ').ββ] at k3
    have k4 : ¬ InC (π b) (π c) g i ((hexes3 J' hJ').α (π x)) := fun h5 => by
      have h6 : InC (π b) (π c) g i ((hexes3 J' hJ').α ((hexes3 J' hJ').β ((hexes3 J' hJ').β (π x)))) := by
        rwa [(hexes3 J' hJ').ββ]
      rcases W'.Qαβ h6 with h7 | h7
      · exact W'.Iα _ k1 k2 h7
      · exact W'.Iβ _ k1 k2 (W'.AQ _ h7)
    rw [Pat.base_β h h1 h2 h3, C.α, C.β, Pat.base_β k3 k4 k1 k2]
  · right
    have h1 := T.ends h
    rw [C.o] at h1
    rw [(W.base_o h).1, C.β, (W'.base_o h1).1]
  · left; rw [Pat.base_else h h1 h2 h3, oo J hJ T.H]

/-- The pairs at a vertex whose opposite vertex is not an end, and that is not left out. -/
lemma Sheet.base_cases {x : M} (h : ¬ InC b c s i x) (h1 : ¬ Ends b c s i (x * b)) :
    base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x = x * b ∨
    (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x = x * a * b * a * b ∧ Inner b c s i (x * a)) ∨
    (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x = x * b * a * b * a ∧ Inner b c s i (x * b * a)) := by
  rcases (T.pat E R hn J hJ).base_cases h (by rwa [oo J hJ T.H]) with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [h1, oo J hJ T.H]
  · right; left
    rw [al] at h1 h2
    exact ⟨by rw [h3, al, be J hJ T.H], (T.split.1 h1).resolve_left h2⟩
  · right; right
    rw [be J hJ T.H] at h1 h2
    exact ⟨by rw [h3, al, be J hJ T.H], (Inner.mul_b T.H).1 ((T.split.1 h1).resolve_left h2)⟩

end

end ThreeRefl
