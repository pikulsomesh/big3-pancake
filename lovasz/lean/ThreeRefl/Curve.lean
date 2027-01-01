import ThreeRefl.Pat
import Straight.Three
import ReflMap.Bag

/-! The closed curve through `P₀`, `P₁` for the letters `a`, `aba`, `c`, where `D = ⟨b, c⟩` and `D ∩ aDa = {1, r}`.
It leaves out the same links as for the letters `a`, `b`, `c`, and its circles cover the same points
(`THREE_ORDERS.md`, section 6). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o const_coset)
open ReflMap (Ch bagC)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The vertices at the ends of the two parts of the curve: each is joined to another one by an
`a`-edge. -/
def Ends (b c : G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (x : G) : Prop :=
  ∃ k, x = g k ∨ x = ou b c g i k

section
variable (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))

lemma al (x : G) : (hexes3 I' h').α x = x * a := rfl

lemma be (H : Pts a b c D) (x : G) : (hexes3 I' h').β x = x * b * a * b := by
  change x * (a * b * a) = _
  rw [← mul_assoc, ← mul_assoc, H.aba]

lemma oo (H : Pts a b c D) (x : G) : (hexes3 I' h').o x = x * b := by
  rw [hexes3_o, show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], H.a2, one_mul,
    mul_one]

end

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
include H xb xc E R hn

/-! ### The ends -/

lemma ou_a (k : ZMod 2) : ou b c g i k * a = g (k + 1) := by rw [R.next k (hn k)]; rfl

lemma g_a (k : ZMod 2) : g k * a = ou b c g i (k + 1) := by
  have := ou_a H xb xc E R hn (k + 1)
  rw [(u1 k).2] at this
  rw [← this, H.aa]

lemma ends_a {x : G} (h : Ends b c g i x) : Ends b c g i (x * a) := by
  obtain ⟨k, rfl | rfl⟩ := h
  exacts [⟨k + 1, Or.inr (g_a H xb xc E R hn k)⟩, ⟨k + 1, Or.inl (ou_a H xb xc E R hn k)⟩]

lemma ends_pt {x : G} (h : Ends b c g i x) :
    ∃ k, (x : G ⧸ D) = g k ∧ ((x * a : G) : G ⧸ D) = g (k + 1) := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, rfl, by rw [g_a H xb xc E R hn, ou_p H xb xc E R]⟩
  · exact ⟨k, ou_p H xb xc E R k, by rw [ou_a H xb xc E R hn]⟩

lemma ends_third {x : G} (h : Ends b c g i x) (l : ZMod 2) : ((x * b * a : G) : G ⧸ D) ≠ g l := by
  obtain ⟨k, h1, h2⟩ := ends_pt H xb xc E R hn h
  rcases t2 k l with rfl | rfl
  · rw [← h1]; exact (H.ne2 x).symm
  · rw [← h2]; exact (H.ne3 x).symm

lemma ends_b {x : G} (h : Ends b c g i x) : ¬ InC b c g i (x * b) := by
  obtain ⟨k, rfl | rfl⟩ := h <;> intro h1 <;> have t := R.turn k
  · rcases (inC_iff H xb xc E R).1 h1 with ⟨l, h2⟩ | ⟨l, h2⟩ | h2
    · have := congrArg χ h2
      rw [chi_b xb, R.sign, R.sign] at this
      exact absurd this (by decide)
    · obtain rfl : k = l := R.inj _ _ (by rw [← H.pb (g k), h2, ou_p H xb xc E R])
      have := pow_inj (b := b) (c := c) (u := g k) (j := 0) (l := i k + 1) (by omega) (by omega)
        (by rw [pow_zero, mul_one]; exact mul_right_cancel h2)
      omega
    · exact g_not_inner H xb xc E R _ ((Inner.mul_b H).1 h2)
  · rcases (inC_iff H xb xc E R).1 h1 with ⟨l, h2⟩ | ⟨l, h2⟩ | h2
    · obtain rfl : k = l := R.inj _ _ (by rw [← h2, H.pb, ou_p H xb xc E R])
      rw [ou, H.bb] at h2
      have := pow_inj (b := b) (c := c) (u := g k) (j := 0) (l := i k + 1) (by omega) (by omega)
        (by rw [pow_zero, mul_one]; exact h2.symm)
      omega
    · have := congrArg χ h2
      rw [chi_b xb, ou_chi H xb xc E R, ou_chi H xb xc E R] at this
      exact absurd this (by decide)
    · exact ou_not_inner H xb xc E R _ ((Inner.mul_b H).1 h2)

lemma not_inC {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ InC b c g i x := fun h1 => by
  obtain ⟨k, hk⟩ := InC.on H (cv H xb xc E R) h1
  exact h k hk

/-- The two other points of a hexagon with two inner vertices are off the curve. -/
lemma inner_off {x : G} (h : Inner b c g i x) : ¬ OnC a b c D g i neg ((x * a : G) : G ⧸ D) ∧
    ¬ OnC a b c D g i neg ((x * b * a : G) : G ⧸ D) := by
  obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
  · exact ⟨exOff H xb xc E R h0 hj false, exOff H xb xc E R h0 hj true⟩
  · rw [H.bb]; exact ⟨exOff H xb xc E R h0 hj true, exOff H xb xc E R h0 hj false⟩

lemma inner_ends {x : G} (h : Inner b c g i x) : ¬ Ends b c g i x := by
  rintro ⟨k, rfl | rfl⟩
  exacts [g_not_inner H xb xc E R _ h, ou_not_inner H xb xc E R _ h]

lemma inC_split {x : G} : InC b c g i x ↔ Ends b c g i x ∨ Inner b c g i x := by
  rw [inC_iff H xb xc E R]
  constructor
  · rintro (⟨k, h⟩ | ⟨k, h⟩ | h)
    exacts [Or.inl ⟨k, Or.inl h⟩, Or.inl ⟨k, Or.inr h⟩, Or.inr h]
  · rintro (⟨k, h | h⟩ | h)
    exacts [Or.inl ⟨k, h⟩, Or.inr (Or.inl ⟨k, h⟩), Or.inr (Or.inr h)]

/-- **The curve.** -/
theorem pat (I' : Invs a (a * b * a) c)
    (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a)) :
    Pat (hexes3 I' h') (InC b c g i) (Ends b c g i) where
  Qτ x h := (inC_c H xb xc E R).2 h
  AQ x h := (inC_split H xb xc E R hn).2 (Or.inl h)
  Aα x h := ends_a H xb xc E R hn h
  Aβ x h := by
    rw [be I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb]; exact ends_third H xb xc E R hn h k
  Ao x h := by rw [oo I' h' H]; exact ends_b H xb xc E R hn h
  Io x h hA := by
    rw [oo I' h' H]
    exact Inner.inC H ((Inner.mul_b H).2 (((inC_split H xb xc E R hn).1 h).resolve_left hA))
  Iα x h hA := not_inC H xb xc E R hn fun k hk =>
    (inner_off H xb xc E R hn (((inC_split H xb xc E R hn).1 h).resolve_left hA)).1 (Or.inl ⟨k, hk⟩)
  Iβ x h hA := by
    rw [be I' h' H]
    refine not_inC H xb xc E R hn fun k hk => ?_
    rw [H.pb] at hk
    exact (inner_off H xb xc E R hn (((inC_split H xb xc E R hn).1 h).resolve_left hA)).2
      (Or.inl ⟨k, hk⟩)

/-- The two other points of a hexagon with two inner vertices form a band. -/
lemma bd_inner {y : G} (h : Inner b c g i y) :
    Bd a b c D g i ((y * a : G) : G ⧸ D) ((y * b * a : G) : G ⧸ D) := by
  obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
  · exact ⟨k, j, false, h0, hj, rfl, rfl⟩
  · exact ⟨k, j, true, h0, hj, rfl, by rw [H.bb]; rfl⟩

lemma inner_nb {x : G} (h : Inner b c g i (x * a)) :
    ∃ k j s, 0 < j ∧ j ≤ i k ∧ x = nb a b (g k * (c * b) ^ j) s := by
  obtain ⟨k, j, h0, hj, h1 | h1⟩ := h
  · exact ⟨k, j, false, h0, hj, by rw [nb, ← h1]; simp [H.aa]⟩
  · exact ⟨k, j, true, h0, hj, by rw [nb, ← h1]; simp [H.aa]⟩

/-- Two vertices of a point next to inner vertices: the point is in two bands. -/
lemma cm_of_two {x z : G} (hz : (z : G ⧸ D) = x) (h : Inner b c g i (x * a))
    (h1 : Inner b c g i (z * a)) (hne : z ≠ x) : Cm a b c D g i (x : G ⧸ D) := by
  obtain ⟨k, j, s, h0, hj, rfl⟩ := inner_nb H xb xc E R hn h
  obtain ⟨k', j', s', h0', hj', rfl⟩ := inner_nb H xb xc E R hn h1
  have hk : k' = k + 1 := by
    rcases t2 k k' with rfl | h2
    · obtain ⟨rfl, rfl⟩ := mid' H xb xc E R h0' hj' h0 hj hz
      exact absurd rfl hne
    · exact h2
  subst hk
  intro l
  rcases t2 k l with rfl | rfl
  · exact ⟨_, j, s, h0, hj, rfl, rfl⟩
  · exact ⟨_, j', s', h0', hj', hz.symm, rfl⟩

lemma pow_not_inC {k : ZMod 2} {j : ℕ} (h1 : i k < j) (h2 : j < orderOf (c * b)) :
    ¬ InC b c g i (g k * (c * b) ^ j) := by
  rintro ⟨l, j', hj', h | h⟩
  · obtain rfl : k = l := R.inj _ _ (by rw [← p_pow H (g k) j, h, p_pow H])
    have := pow_inj h2 (by omega) h
    omega
  · have := congrArg χ h
    rw [map_mul _ _ c, chi_pow xb xc, chi_pow xb xc, R.sign, R.sign, xc] at this
    exact absurd this (by decide)

/-- The other hexagons at `P_k` do not contain `P_{k+1}`. -/
lemma far_pt {k : ZMod 2} {l : ℕ} (h1 : i k + 1 < l) (h2 : l < orderOf (c * b)) (s : Bool)
    (k' : ZMod 2) : ((nb a b (g k * (c * b) ^ l) s : G) : G ⧸ D) ≠ g k' := by
  rcases t2 k k' with rfl | rfl
  · exact nb_neP H _ l s
  · intro h
    rcases both H xb xc E R h2 ⟨_, hx_nb H _ s, h⟩ with h3 | h3 <;> omega

end

/-! ### The circles -/

section
variable [Finite G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
  (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include H xb xc E R hn

lemma base_out {x : G} (h : ¬ InC b c g i x) (h1 : ¬ InC b c g i (x * a))
    (h2 : ¬ Inner b c g i (x * b * a)) (h3 : ¬ Ends b c g i (x * b)) :
    base (hexes3 I' h') (InC b c g i) (Ends b c g i) x = x * b := by
  rw [Pat.base_else h h1 (fun h4 => ?_) (by rwa [oo I' h' H]), oo I' h' H]
  rw [be I' h' H, inC_split H xb xc E R hn] at h4
  exact h2 ((Inner.mul_b H).1 (h4.1.resolve_left h4.2))

section
variable {f : G → ZMod 2} (fc : ∀ x, f (x * c) = f x)
  (fb : ∀ x, f (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x) = f x)
include fb

/-- The values at a hexagon with two inner vertices. -/
lemma band_val {y : G} (h : Inner b c g i y) :
    f (y * a) = f (y * b * a * b) ∧ f (y * a * b) = f (y * b * a) := by
  have key : ∀ y, Inner b c g i y → f (y * a) = f (y * b * a * b) := by
    intro y h
    have := fb (y * a)
    rw [Pat.base_α (fun h1 => (inner_off H xb xc E R hn h).1 (Or.inl (InC.on H (cv H xb xc E R) h1)))
      (by rw [al, H.aa]; exact Inner.inC H h), al, H.aa, be I' h' H] at this
    exact this.symm
  refine ⟨key y h, ?_⟩
  have := key (y * b) ((Inner.mul_b H).2 h)
  rw [H.bb] at this; exact this.symm

lemma off_b {x : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) (h1 : ¬ Inner b c g i (x * a))
    (h2 : ¬ Inner b c g i (x * b * a)) : f (x * b) = f x := by
  have hP : ∀ k, (x : G ⧸ D) ≠ g k := fun k hk => h (Or.inl ⟨k, hk⟩)
  have hE : ∀ {z : G}, Ends b c g i z → (z : G ⧸ D) ≠ x := fun hz hx => by
    obtain ⟨k, hk, -⟩ := ends_pt H xb xc E R hn hz
    exact hP k (hx.symm.trans hk)
  have := fb x
  rwa [base_out H xb xc E R hn I' h' (not_inC H xb xc E R hn hP) (fun h3 => ?_) h2
    fun h3 => hE h3 (H.pb x)] at this
  rcases (inC_split H xb xc E R hn).1 h3 with h3 | h3
  · have := ends_a H xb xc E R hn h3
    rw [H.aa] at this; exact hE this rfl
  · exact h1 h3

include fc in
/-- Only one pair is changed at the point: the two ends have the same value. -/
lemma single {x₀ : G} (h : ¬ OnC a b c D g i neg (x₀ : G ⧸ D))
    (h2 : ∀ z : G, (z : G ⧸ D) = x₀ → Inner b c g i (z * a) → z = x₀) : f (x₀ * b) = f x₀ := by
  have := Fintype.ofFinite G
  have c1 : c ≠ 1 := fun h => by
    have := xc; rw [h, map_one] at this; exact absurd this (by decide)
  have b1 : b ≠ 1 := fun h => by
    have := xb; rw [h, map_one] at this; exact absurd this (by decide)
  by_contra hne
  let L := Finset.univ.filter fun z : G => (z : G ⧸ D) = x₀ ∧ f z = f x₀
  have hL : ∀ z, z ∈ L ↔ (z : G ⧸ D) = x₀ ∧ f z = f x₀ := fun z => by simp [L]
  have hx₀ : x₀ ∈ L := (hL _).2 ⟨rfl, rfl⟩
  have e1 : ∑ x ∈ L, (1 : ZMod 2) = 0 := by
    rw [Straight.half (σ := (· * c)) (c := 0) (g := fun _ => 1) (fun z hz => ?_)
      (fun z _ => cc H z) (fun z _ h => c1 (by simpa using h)) fun z _ => by rw [add_zero], zero_mul]
    rw [hL] at hz ⊢; exact ⟨(pc H z).trans hz.1, (fc z).trans hz.2⟩
  have e2 : ∑ x ∈ L.erase x₀, (1 : ZMod 2) = 0 := by
    rw [Straight.half (σ := (· * b)) (c := 0) (g := fun _ => 1) (fun z hz' => ?_)
      (fun z _ => H.bb z) (fun z _ h => b1 (by simpa using h)) fun z _ => by rw [add_zero], zero_mul]
    obtain ⟨n1, h3⟩ := Finset.mem_erase.1 hz'
    obtain ⟨h4, h5⟩ := (hL _).1 h3
    have n2 : z * b ≠ x₀ := fun h6 => hne (by rw [← h6, H.bb, h5, h6])
    refine Finset.mem_erase.2 ⟨n2, (hL _).2 ⟨(H.pb z).trans h4, ?_⟩⟩
    rw [off_b H xb xc E R hn I' h' fb (by rwa [h4]) (fun h6 => n1 (h2 z h4 h6))
      (fun h6 => n2 (h2 _ ((H.pb z).trans h4) h6)), h5]
  rw [← Finset.add_sum_erase _ _ hx₀, e2, add_zero] at e1
  exact one_ne_zero e1

include xa fc

/-- A function that is constant on the links and the pairs is constant along `b` off the curve. -/
lemma pt_b {x : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) : f (x * b) = f x := by
  have key : ∀ x : G, ¬ OnC a b c D g i neg (x : G ⧸ D) → ¬ Cm a b c D g i (x : G ⧸ D) →
      f (x * b) = f x := by
    intro x h hC
    by_cases h1 : Inner b c g i (x * a)
    · exact single H xb xc E R hn I' h' fc fb h fun z hz hz' => by_contra fun hne =>
        hC (cm_of_two H xb xc E R hn hz h1 hz' hne)
    by_cases h2 : Inner b c g i (x * b * a)
    · have := single H xb xc E R hn I' h' fc fb (x₀ := x * b) (by rwa [H.pb]) fun z hz hz' =>
        by_contra fun hne => hC (by
          have := cm_of_two H xb xc E R hn hz h2 hz' hne
          rwa [H.pb] at this)
      rw [H.bb] at this; exact this.symm
    · exact off_b H xb xc E R hn I' h' fb h h1 h2
  by_cases hC : Cm a b c D g i (x : G ⧸ D)
  swap
  · exact key x h hC
  have k2 : ∀ x : G, Cm a b c D g i (x : G ⧸ D) → Inner b c g i (x * a) → f (x * b) = f x := by
    intro x hC h1
    obtain ⟨e1, e2⟩ := band_val H xb xc E R hn I' h' fb h1
    rw [H.aa] at e1 e2
    have h3 := bd_inner H xb xc E R hn h1
    rw [H.aa] at h3
    rw [e1, e2, key _ (inner_off H xb xc E R hn h1).2 (ReflMap.no_rg H xa xb xc E R h3 hC)]
  by_cases h1 : Inner b c g i (x * a)
  · exact k2 x hC h1
  by_cases h2 : Inner b c g i (x * b * a)
  · have := k2 (x * b) (by rwa [H.pb]) h2
    rw [H.bb] at this; exact this.symm
  · exact off_b H xb xc E R hn I' h' fb h h1 h2

lemma const_off {x y : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) (hxy : (y : G ⧸ D) = x) :
    f y = f x := by
  refine const_coset (s := {b, c}) H.D_eq f (x : G ⧸ D) (fun z hz w hw => ?_) y x hxy rfl
  rcases hw with rfl | rfl
  · exact pt_b H xa xb xc E R hn I' h' fc fb (by rwa [hz])
  · exact fc z

lemma const_bd {x y : G} (h : Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D)) : f y = f x := by
  obtain ⟨k, j, s, h0, hj, h1, h2⟩ := h
  have hi : Inner b c g i (g k * (c * b) ^ j) := ⟨k, j, h0, hj, Or.inl rfl⟩
  have e1 := (band_val H xb xc E R hn I' h' fb hi).1
  rw [pt_b H xa xb xc E R hn I' h' fc fb (inner_off H xb xc E R hn hi).2] at e1
  have hx := const_off H xa xb xc E R hn I' h' fc fb (x := nb a b (g k * (c * b) ^ j) s) (y := x)
    (exOff H xb xc E R h0 hj s) h1
  have hy := const_off H xa xb xc E R hn I' h' fc fb (x := nb a b (g k * (c * b) ^ j) (!s)) (y := y)
    (exOff H xb xc E R h0 hj _) h2
  rw [hx, hy]
  cases s
  exacts [e1.symm, e1]

lemma const_ch {x y : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D))
    (h1 : Ch a b c D g i (x : G ⧸ D) (y : G ⧸ D)) : f y = f x := by
  rcases h1 with h1 | h1 | ⟨s, -, h1, h2⟩
  · exact const_off H xa xb xc E R hn I' h' fc fb h h1
  · exact const_bd H xa xb xc E R hn I' h' fc fb h1
  · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective s
    rw [const_bd H xa xb xc E R hn I' h' fc fb h2, const_bd H xa xb xc E R hn I' h' fc fb h1]

omit xa in
/-- The rest of `P_k`. -/
lemma long_arc (k : ZMod 2) {j : ℕ} (h1 : i k + 1 ≤ j) : j < orderOf (c * b) →
    f (g k * (c * b) ^ j) = f (g k * (c * b) ^ (i k + 1)) := by
  induction j, h1 using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j hj ih =>
    intro h2
    have e : g k * (c * b) ^ j * c = g k * (c * b) ^ (j + 1) * b := (pow_b H _ _).symm
    have h3 := fb (g k * (c * b) ^ j * c)
    rw [base_out H xb xc E R hn I' h'
      (fun h => pow_not_inC H xb xc E R hn (by omega) (by omega) ((inC_c H xb xc E R).1 h))
      (by rw [e]; exact not_inC H xb xc E R hn (far_pt H xb xc E R hn (by omega) h2 true))
      (by
        rw [e, H.bb]
        exact fun h => not_inC H xb xc E R hn (far_pt H xb xc E R hn (by omega) h2 false)
          (Inner.inC H h))
      (by
        rw [e, H.bb]
        exact fun h => pow_not_inC H xb xc E R hn (by omega) h2
          ((inC_split H xb xc E R hn).2 (Or.inl h))), fc, ih (by omega), e, H.bb] at h3
    exact h3

omit xa in
lemma long_end (k : ZMod 2) : f (g k * b) = f (g k * (c * b) ^ (i k + 1)) := by
  have t := R.turn k
  obtain ⟨j, hj⟩ : ∃ j, orderOf (c * b) = j + 1 := ⟨orderOf (c * b) - 1, by omega⟩
  have h1 := pow_b H (g k) j
  rw [← hj, pow_orderOf_eq_one, mul_one] at h1
  rw [h1, fc, long_arc H xb xc E R hn I' h' fc fb k (by omega) (by omega)]

omit xa in
lemma long_next (k : ZMod 2) : f (g (k + 1) * b) = f (g k * b) := by
  have h1 : Ends b c g i ((hexes3 I' h').o (g k * b)) := by
    rw [oo I' h' H, H.bb]; exact ⟨k, Or.inl rfl⟩
  have h2 := fb (g k * b)
  rw [((pat H xb xc E R hn I' h').base_o h1).1, be I' h' H, H.bb, g_a H xb xc E R hn, ou, H.bb] at h2
  rw [long_end H xb xc E R hn I' h' fc fb, h2]

omit xa in
/-- The rest of `P₀` and `P₁` is one circle. -/
lemma const_long {x : G} (h : OnC a b c D g i neg (x : G ⧸ D)) (h1 : ¬ InC b c g i x) :
    f x = f (g 0 * b) := by
  obtain ⟨k, hk⟩ : ∃ k, (x : G ⧸ D) = g k := h.resolve_right fun ⟨k, hk, _⟩ => hn k hk
  have h2 : f (g k * b) = f (g 0 * b) := by
    rcases t2 0 k with rfl | rfl
    exacts [rfl, long_next H xb xc E R hn I' h' fc fb 0]
  rw [← h2, long_end H xb xc E R hn I' h' fc fb]
  obtain ⟨j, hj, rfl | rfl⟩ := mem_coset H hk
  · refine long_arc H xb xc E R hn I' h' fc fb k ?_ hj
    by_contra h3
    exact h1 ⟨k, j, by omega, Or.inl rfl⟩
  · rw [fc]
    refine long_arc H xb xc E R hn I' h' fc fb k ?_ hj
    by_contra h3
    exact h1 ⟨k, j, by omega, Or.inr rfl⟩

include I in
/-- **The circles of the pairing are the bags.** -/
theorem const_bag {x y : G} (hx : ¬ InC b c g i x) (hy : ¬ InC b c g i y)
    (h : bagC a b c D g i neg (x : G ⧸ D) = bagC a b c D g i neg (y : G ⧸ D)) : f x = f y := by
  by_cases h1 : OnC a b c D g i neg (x : G ⧸ D)
  · have h2 := (ReflMap.bagC_on H I xa xb xc E R h1).1 h.symm
    rw [const_long H xb xc E R hn I' h' fc fb h1 hx, const_long H xb xc E R hn I' h' fc fb h2 hy]
  · exact (const_ch H xa xb xc E R hn I' h' fc fb h1
      ((ReflMap.ch_iff H I xa xb xc E R h1).1 h.symm)).symm

end

include I xa in
/-- The pairing does not leave a bag. -/
theorem bag_base (x : G) :
    bagC a b c D g i neg ((base (hexes3 I' h') (InC b c g i) (Ends b c g i) x : G) : G ⧸ D) =
      bagC a b c D g i neg (x : G ⧸ D) := by
  have W := pat H xb xc E R hn I' h'
  have hon : ∀ {y : G} {k : ZMod 2}, (y : G ⧸ D) = g k → OnC a b c D g i neg (y : G ⧸ D) :=
    fun h => Or.inl ⟨_, h⟩
  have hin : ∀ {y : G}, InC b c g i y → ¬ Ends b c g i y → Inner b c g i y := fun h h1 =>
    ((inC_split H xb xc E R hn).1 h).resolve_left h1
  have hbd : ∀ {y : G}, Inner b c g i y → bagC a b c D g i neg ((y * a : G) : G ⧸ D) =
      bagC a b c D g i neg ((y * b * a : G) : G ⧸ D) := fun h =>
    (ReflMap.ch_iff H I xa xb xc E R (inner_off H xb xc E R hn h).2).2
      (Or.inr (Or.inl (bd_inner H xb xc E R hn h).symm))
  rcases W.cases x with ⟨h, hA⟩ | ⟨h, hA⟩ | ⟨h, h1⟩ | ⟨h, h1, h2, h3⟩ | h | ⟨h, h1, h2, h3⟩
  · rw [Pat.base_A h hA, al]
    obtain ⟨k, k1, k2⟩ := ends_pt H xb xc E R hn hA
    exact (ReflMap.bagC_on H I xa xb xc E R (hon k1)).2 (hon k2)
  · rw [Pat.base_I h hA, oo I' h' H, H.pb]
  · rw [Pat.base_α h h1, be I' h' H, al, H.pb]
    have h2 := hbd (hin h1 (W.nA h))
    rw [al, H.aa] at h2; exact h2.symm
  · rw [Pat.base_β h h1 h2 h3, al, be I' h' H]
    have h4 := hin h2 h3
    rw [be I' h' H] at h4
    have h5 := hbd h4
    rw [h5, H.bb, H.aa, H.pb]
  · obtain ⟨e, -⟩ := W.base_o h
    rw [oo I' h' H] at h
    obtain ⟨k, k1, k2⟩ := ends_pt H xb xc E R hn h
    rw [e, be I' h' H, H.pb]
    rw [H.pb] at k1
    exact (ReflMap.bagC_on H I xa xb xc E R (hon k1)).2 (hon k2)
  · rw [Pat.base_else h h1 h2 h3, oo I' h' H, H.pb]

end

end ThreeRefl
