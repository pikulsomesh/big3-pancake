import ThreeLift.Sheet
import ThreeLift.Circle

/-! The circles of the pattern for one copy of the curve lie over the bags of the quotient (`THREE_ORDERS.md`,
section 7). -/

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

variable {M Q : Type u} [Group M] [Group Q] {a b c : M} {D : Subgroup M} {χ : M →* ℤˣ} {π : M →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  {s : ZMod 2 → M}

section
variable [Finite M] [Finite Q] (T : Sheet a b c D χ π D' χ' g i s)
  (E : Fl (π a) (π b) (π c) D' χ' r n) (R : Ring (π a) (π b) (π c) D' χ' g i neg) (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (hJ : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include T E R hn

lemma Sheet.on {x : M} (h : InC b c s i x) : OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D') :=
  Or.inl (InC.on T.H' (cv T.H' T.xb' T.xc' E R) (T.inC h))

/-- The two other points of a hexagon with two inner vertices form a band. -/
lemma Sheet.bd {x : M} (h : Inner b c s i (x * a)) :
    Bd (π a) (π b) (π c) D' g i (π x : Q ⧸ D') ((π x * π a * π b * π a : Q) : Q ⧸ D') := by
  have h1 := bd_inner T.H' T.xb' T.xc' E R hn (T.inner h)
  rwa [map_mul, T.H'.aa] at h1

/-- Two vertices of a point next to inner vertices: the point is in two bands. -/
lemma Sheet.cm_of_two {x z : M} (hz : (z : M ⧸ D) = x) (h : Inner b c s i (x * a)) (h1 : Inner b c s i (z * a))
    (hne : z ≠ x) : Cm (π a) (π b) (π c) D' g i (π x : Q ⧸ D') := by
  refine ThreeRefl.cm_of_two T.H' T.xb' T.xc' E R hn (z := π z) (T.pt.2 hz) ?_ ?_ fun h2 => hne ?_
  · rw [← map_mul]; exact T.inner h
  · rw [← map_mul]; exact T.inner h1
  · exact mul_right_cancel (T.inner_inj E R hn h1 h (by rw [map_mul, map_mul, h2]))

lemma Sheet.ord_le : orderOf (π c * π b) ≤ orderOf (c * b) := by
  have h1 : orderOf (π (c * b)) ∣ orderOf (c * b) := orderOf_map_dvd π _
  rw [map_mul] at h1
  exact Nat.le_of_dvd (orderOf_pos _) h1

lemma Sheet.turn (k : ZMod 2) : i k + 2 ≤ orderOf (c * b) := (R.turn k).trans (T.ord_le E R hn)

/-- The rest of `P_k` is not left out. -/
lemma Sheet.pow_not_inC {k : ZMod 2} {j : ℕ} (h1 : i k < j) (h2 : j < orderOf (c * b)) :
    ¬ InC b c s i (s k * (c * b) ^ j) := by
  have sg : ∀ k j, χ' (g k * (π c * π b) ^ j) = 1 := fun k j => by rw [chi_pow T.xb' T.xc', R.sign]
  rintro ⟨l, j', hj', h | h⟩
  · have h3 := congrArg π h
    rw [T.pow, T.pow] at h3
    obtain rfl : k = l := R.inj _ _ (by rw [← p_pow T.H' (g k) j, h3, p_pow T.H'])
    have := T.turn E R hn k
    have := pow_inj h2 (by omega) h
    omega
  · have h3 := congrArg χ' (congrArg π h)
    rw [T.pow, map_mul _ _ c, T.pow, map_mul _ _ (π c), sg, sg, T.xc'] at h3
    exact absurd h3 (by decide)

section
variable {f : M → ZMod 2} (fc : ∀ x, f (x * c) = f x)
  (fb : ∀ x, f (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x) = f x)
include fb

lemma Sheet.base_out {x : M} (h : ¬ InC b c s i x) (h1 : ¬ InC b c s i (x * a))
    (h2 : ¬ Inner b c s i (x * b * a)) (h3 : ¬ Ends b c s i (x * b)) : f (x * b) = f x := by
  have := fb x
  rwa [Pat.base_else h h1 (fun h4 => ?_) (by rwa [oo J hJ T.H]), oo J hJ T.H] at this
  rw [be J hJ T.H, T.split] at h4
  exact h2 ((Inner.mul_b T.H).1 (h4.1.resolve_left h4.2))

/-- The values at a hexagon with two inner vertices. -/
lemma Sheet.band_val {y : M} (h : Inner b c s i y) :
    f (y * a) = f (y * b * a * b) ∧ f (y * a * b) = f (y * b * a) := by
  have key : ∀ y, Inner b c s i y → f (y * a) = f (y * b * a * b) := by
    intro y h
    have := fb (y * a)
    rw [Pat.base_α (fun h1 => (T.off E R hn h).1 (T.on E R hn h1))
      (by rw [al, T.H.aa]; exact Inner.inC T.H h), al, T.H.aa, be J hJ T.H] at this
    exact this.symm
  refine ⟨key y h, ?_⟩
  have := key (y * b) ((Inner.mul_b T.H).2 h)
  rw [T.H.bb] at this; exact this.symm

lemma Sheet.off_b {x : M} (h : ¬ OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D'))
    (h1 : ¬ Inner b c s i (x * a)) (h2 : ¬ Inner b c s i (x * b * a)) : f (x * b) = f x := by
  have hE : ∀ {z : M}, InC b c s i z → (z : M ⧸ D) ≠ x := fun hz hx =>
    h (by rw [← T.pt.2 hx]; exact T.on E R hn hz)
  refine T.base_out E R hn J hJ fb (fun h3 => hE h3 rfl) (fun h3 => ?_) h2
    fun h3 => hE (T.split.2 (Or.inl h3)) (T.H.pb x)
  rcases T.split.1 h3 with h3 | h3
  · have := T.ends_a h3
    rw [T.H.aa] at this; exact hE (T.split.2 (Or.inl this)) rfl
  · exact h1 h3

include fc in
/-- Only one pair is changed at the point: the two ends have the same value. -/
lemma Sheet.single {x₀ : M} (h : ¬ OnC (π a) (π b) (π c) D' g i neg (π x₀ : Q ⧸ D'))
    (h2 : ∀ z : M, (z : M ⧸ D) = x₀ → Inner b c s i (z * a) → z = x₀) : f (x₀ * b) = f x₀ := by
  have := Fintype.ofFinite M
  have c1 : c ≠ 1 := T.I.c1
  have b1 : b ≠ 1 := T.I.b1
  by_contra hne
  let L := Finset.univ.filter fun z : M => (z : M ⧸ D) = x₀ ∧ f z = f x₀
  have hL : ∀ z, z ∈ L ↔ (z : M ⧸ D) = x₀ ∧ f z = f x₀ := fun z => by simp [L]
  have hx₀ : x₀ ∈ L := (hL _).2 ⟨rfl, rfl⟩
  have e1 : ∑ x ∈ L, (1 : ZMod 2) = 0 := by
    rw [Straight.half (σ := (· * c)) (c := 0) (g := fun _ => 1) (fun z hz => ?_)
      (fun z _ => cc T.H z) (fun z _ h => c1 (by simpa using h)) fun z _ => by rw [add_zero], zero_mul]
    rw [hL] at hz ⊢; exact ⟨(pc T.H z).trans hz.1, (fc z).trans hz.2⟩
  have e2 : ∑ x ∈ L.erase x₀, (1 : ZMod 2) = 0 := by
    rw [Straight.half (σ := (· * b)) (c := 0) (g := fun _ => 1) (fun z hz' => ?_)
      (fun z _ => T.H.bb z) (fun z _ h => b1 (by simpa using h)) fun z _ => by rw [add_zero], zero_mul]
    obtain ⟨n1, h3⟩ := Finset.mem_erase.1 hz'
    obtain ⟨h4, h5⟩ := (hL _).1 h3
    have n2 : z * b ≠ x₀ := fun h6 => hne (by rw [← h6, T.H.bb, h5, h6])
    refine Finset.mem_erase.2 ⟨n2, (hL _).2 ⟨(T.H.pb z).trans h4, ?_⟩⟩
    rw [T.off_b E R hn J hJ fb (by rwa [T.pt.2 h4]) (fun h6 => n1 (h2 z h4 h6))
      (fun h6 => n2 (h2 _ ((T.H.pb z).trans h4) h6)), h5]
  rw [← Finset.add_sum_erase _ _ hx₀, e2, add_zero] at e1
  exact one_ne_zero e1

include fc

/-- A function that is constant on the links and the pairs is constant along `b` off the curve. -/
lemma Sheet.pt_b {x : M} (h : ¬ OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D')) : f (x * b) = f x := by
  have pbe : ∀ x : M, (π (x * b) : Q ⧸ D') = π x := fun x => T.pt.2 (T.H.pb x)
  have key : ∀ x : M, ¬ OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D') →
      ¬ Cm (π a) (π b) (π c) D' g i (π x : Q ⧸ D') → f (x * b) = f x := by
    intro x h hC
    by_cases h1 : Inner b c s i (x * a)
    · exact T.single E R hn J hJ fc fb h fun z hz hz' => by_contra fun hne =>
        hC (T.cm_of_two E R hn hz h1 hz' hne)
    by_cases h2 : Inner b c s i (x * b * a)
    · have := T.single E R hn J hJ fc fb (x₀ := x * b) (by rwa [pbe]) fun z hz hz' =>
        by_contra fun hne => hC (by
          have := T.cm_of_two E R hn hz h2 hz' hne
          rwa [pbe] at this)
      rw [T.H.bb] at this; exact this.symm
    · exact T.off_b E R hn J hJ fb h h1 h2
  by_cases hC : Cm (π a) (π b) (π c) D' g i (π x : Q ⧸ D')
  swap
  · exact key x h hC
  have k2 : ∀ x : M, Cm (π a) (π b) (π c) D' g i (π x : Q ⧸ D') → Inner b c s i (x * a) → f (x * b) = f x := by
    intro x hC h1
    obtain ⟨e1, e2⟩ := T.band_val E R hn J hJ fb h1
    rw [T.H.aa] at e1 e2
    have h3 := bd_inner T.H' T.xb' T.xc' E R hn (T.inner h1)
    have h4 : π (x * a) * π a = π x := by rw [← map_mul, T.H.aa]
    have h5 : π (x * a) * π b * π a = π (x * a * b * a) := by simp only [map_mul]
    rw [h4, h5] at h3
    rw [e1, e2, key _ (T.off E R hn h1).2 (ReflMap.no_rg T.H' T.xa' T.xb' T.xc' E R h3 hC)]
  by_cases h1 : Inner b c s i (x * a)
  · exact k2 x hC h1
  by_cases h2 : Inner b c s i (x * b * a)
  · have := k2 (x * b) (by rwa [pbe]) h2
    rw [T.H.bb] at this; exact this.symm
  · exact T.off_b E R hn J hJ fb h h1 h2

lemma Sheet.const_off {x y : M} (h : ¬ OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D'))
    (hxy : (y : M ⧸ D) = x) : f y = f x := by
  refine const_coset (s := {b, c}) T.H.D_eq f (x : M ⧸ D) (fun z hz w hw => ?_) y x hxy rfl
  rcases hw with rfl | rfl
  · exact T.pt_b E R hn J hJ fc fb (by rwa [T.pt.2 hz])
  · exact fc z

lemma Sheet.const_bd {x y : M} (h : Bd (π a) (π b) (π c) D' g i (π x : Q ⧸ D') (π y : Q ⧸ D')) : f y = f x := by
  obtain ⟨k, j, t, h0, hj, h1, h2⟩ := h
  have hi : Inner b c s i (s k * (c * b) ^ j) := ⟨k, j, h0, hj, Or.inl rfl⟩
  have e1 := (T.band_val E R hn J hJ fb hi).1
  rw [T.pt_b E R hn J hJ fc fb (T.off E R hn hi).2] at e1
  have en : ∀ t, π (nb a b (s k * (c * b) ^ j) t) = nb (π a) (π b) (g k * (π c * π b) ^ j) t := fun t => by
    rw [π_nb, T.pow]
  have hx := T.const_off E R hn J hJ fc fb (x := nb a b (s k * (c * b) ^ j) t) (y := x)
    (by rw [en]; exact exOff T.H' T.xb' T.xc' E R h0 hj t) (T.pt.1 (by rw [en]; exact h1))
  have hy := T.const_off E R hn J hJ fc fb (x := nb a b (s k * (c * b) ^ j) (!t)) (y := y)
    (by rw [en]; exact exOff T.H' T.xb' T.xc' E R h0 hj _) (T.pt.1 (by rw [en]; exact h2))
  rw [hx, hy]
  cases t
  exacts [e1.symm, e1]

lemma Sheet.const_ch {x y : M} (h : ¬ OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D'))
    (h1 : Ch (π a) (π b) (π c) D' g i (π x : Q ⧸ D') (π y : Q ⧸ D')) : f y = f x := by
  rcases h1 with h1 | h1 | ⟨p, -, h1, h2⟩
  · exact T.const_off E R hn J hJ fc fb h (T.pt.1 h1)
  · exact T.const_bd E R hn J hJ fc fb h1
  · obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨z, rfl⟩ := T.surj z
    rw [T.const_bd E R hn J hJ fc fb (x := z) h2, T.const_bd E R hn J hJ fc fb h1]

/-- The rest of `P_k`, all the way round in `M`. -/
lemma Sheet.long_arc (k : ZMod 2) {j : ℕ} (h1 : i k + 1 ≤ j) : j < orderOf (c * b) →
    f (s k * (c * b) ^ j) = f (s k * (c * b) ^ (i k + 1)) := by
  induction j, h1 using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j hj ih =>
    intro h2
    have e : s k * (c * b) ^ j * c = s k * (c * b) ^ (j + 1) * b := (pow_b T.H _ _).symm
    have on : ∀ {y : M}, (y : M ⧸ D) = s k → OnC (π a) (π b) (π c) D' g i neg (π y : Q ⧸ D') := fun h => by
      rw [T.pt.2 h, T.lift]; exact Or.inl ⟨k, rfl⟩
    have n0 : ¬ InC b c s i (s k * (c * b) ^ j * c) := fun h => by
      have h3 := ShortChains.InC.mul_c T.H h
      rw [cc T.H] at h3
      exact T.pow_not_inC E R hn (by omega) (by omega) h3
    have n1 : ¬ InC b c s i (s k * (c * b) ^ (j + 1)) := T.pow_not_inC E R hn (by omega) h2
    have h3 := T.base_out E R hn J hJ fb n0
      (T.no_cross E R hn n0 (on (by rw [pc T.H, p_pow T.H])))
      (fun h => T.no_cross E R hn (x := s k * (c * b) ^ j * c * b)
        (by rw [pow_c_b]; exact n1) (on (by rw [T.H.pb, pc T.H, p_pow T.H])) (Inner.inC T.H h))
      (fun h => n1 (by rw [← pow_c_b]; exact T.split.2 (Or.inl h)))
    rw [pow_c_b, fc, ih (by omega)] at h3
    exact h3

lemma Sheet.long_end (k : ZMod 2) : f (s k * b) = f (s k * (c * b) ^ (i k + 1)) := by
  have t := T.turn E R hn k
  obtain ⟨j, hj⟩ : ∃ j, orderOf (c * b) = j + 1 := ⟨orderOf (c * b) - 1, by omega⟩
  have h1 := pow_b T.H (s k) j
  rw [← hj, pow_orderOf_eq_one, mul_one] at h1
  rw [h1, fc, T.long_arc E R hn J hJ fc fb k (by omega) (by omega)]

omit fc in
/-- The pair at the two ends. -/
lemma Sheet.end_val {x : M} (h : Ends b c s i x) : f (x * b) = f (x * a * b) := by
  have h1 : Ends b c s i ((hexes3 J hJ).o (x * b)) := by rw [oo J hJ T.H, T.H.bb]; exact h
  have h2 := fb (x * b)
  rw [((T.pat E R hn J hJ).base_o h1).1, be J hJ T.H, T.H.bb] at h2
  exact h2.symm

lemma Sheet.long_next (k : ZMod 2) : f (s (k + 1) * b) = f (s k * b) := by
  rw [T.end_val E R hn J hJ fb ⟨k, Or.inl rfl⟩, T.s_a, ou, T.H.bb, T.long_end E R hn J hJ fc fb]

/-- The rest of `P₀` and `P₁` is one circle. -/
lemma Sheet.const_long {x : M} (h : OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D')) (h1 : ¬ InC b c s i x) :
    f x = f (s 0 * b) := by
  obtain ⟨k, hk⟩ : ∃ k, (π x : Q ⧸ D') = g k := h.resolve_right fun ⟨k, hk, _⟩ => hn k hk
  have h2 : f (s k * b) = f (s 0 * b) := by
    rcases t2 0 k with rfl | rfl
    exacts [rfl, T.long_next E R hn J hJ fc fb 0]
  rw [← h2, T.long_end E R hn J hJ fc fb]
  obtain ⟨j, hj, rfl | rfl⟩ := mem_coset T.H (T.pt.1 (hk.trans (by rw [T.lift])))
  · refine T.long_arc E R hn J hJ fc fb k ?_ hj
    by_contra h3
    exact h1 ⟨k, j, by omega, Or.inl rfl⟩
  · rw [fc]
    refine T.long_arc E R hn J hJ fc fb k ?_ hj
    by_contra h3
    exact h1 ⟨k, j, by omega, Or.inr rfl⟩

/-- **The circles of the pairing lie over the bags.** -/
theorem Sheet.const_bag {x y : M} (hx : ¬ InC b c s i x) (hy : ¬ InC b c s i y)
    (h : bagC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D') = bagC (π a) (π b) (π c) D' g i neg (π y : Q ⧸ D')) :
    f x = f y := by
  by_cases h1 : OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D')
  · have h2 := (ReflMap.bagC_on T.H' T.I' T.xa' T.xb' T.xc' E R h1).1 h.symm
    rw [T.const_long E R hn J hJ fc fb h1 hx, T.const_long E R hn J hJ fc fb h2 hy]
  · exact (T.const_ch E R hn J hJ fc fb h1
      ((ReflMap.ch_iff T.H' T.I' T.xa' T.xb' T.xc' E R h1).1 h.symm)).symm

end

/-- The pairing does not leave a bag. -/
theorem Sheet.bag_base (x : M) :
    bagC (π a) (π b) (π c) D' g i neg (π (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) x) : Q ⧸ D') =
      bagC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D') := by
  rcases T.base_or E R hn J hJ (invs_aba T.H' T.I') (braid_aba T.H') x with h | h
  · rw [h, T.pt.2 (T.H.pb x)]
  · rw [h]; exact ThreeRefl.bag_base T.H' T.I' T.xa' T.xb' T.xc' E R hn _ _ _

/-- **The circles of the pattern for one copy of the curve.** -/
theorem Sheet.bags : (T.pat E R hn J hJ).sys.Bags (InC b c s i)
    (fun x => bagC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D')) where
  PF x h := h.1
  bτ x := by
    change bagC _ _ _ _ _ _ _ (π (x * c) : Q ⧸ D') = _
    rw [T.pt.2 (pc T.H x)]
  bb x := T.bag_base E R hn J hJ x
  const f fτ fb x y hx hy hxy := by
    have h3 := T.const_bag E R hn J hJ (f := fun z => if f z = f x then 1 else 0)
      (fun z => by rw [show f (z * c) = f z from fτ z]) (fun z => by
        rw [show f (base (hexes3 J hJ) (InC b c s i) (Ends b c s i) z) = f z from fb z]) hx hy hxy
    by_contra hne
    have h4 : ¬ f y = f x := fun h => hne h.symm
    simp only [h4, ite_true, ite_false] at h3
    exact one_ne_zero h3

end

end ThreeRefl
