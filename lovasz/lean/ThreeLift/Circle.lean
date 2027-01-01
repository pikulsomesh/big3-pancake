import ThreeRefl.Curve
import ReflMap.Lines
import ThreeLift.Absorb

/-! The hexagons that are switched: for a merged pair of points, for the curve, and the one in reserve
(`THREE_ORDERS.md`, section 7). Here `D = ⟨b, c⟩` and `D ∩ aDa = {1, r}`; the letters are `a`, `aba`, `c`. -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o const_coset Hexes)
open ReflMap (Ch bagC At lnk)
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The pair of a vertex that is not left out and is not opposite to an end. -/
lemma Pat.base_cases {E : Type*} {Z : Hexes E} {Q A : E → Prop} (W : Pat Z Q A) {x : E} (h : ¬ Q x)
    (h2 : ¬ A (Z.o x)) : base Z Q A x = Z.o x ∨ (Q (Z.α x) ∧ ¬ A (Z.α x) ∧ base Z Q A x = Z.β (Z.α x)) ∨
      (Q (Z.β x) ∧ ¬ A (Z.β x) ∧ base Z Q A x = Z.α (Z.β x)) := by
  rcases W.cases x with ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨-, h1⟩ | ⟨-, h1, h3, h4⟩ | h3 | ⟨-, h1, h3, h4⟩
  · exact absurd h3 h
  · exact absurd h3 h
  · exact Or.inr (Or.inl ⟨h1, W.nA h, Pat.base_α h h1⟩)
  · exact Or.inr (Or.inr ⟨h3, h4, Pat.base_β h h1 h3 h4⟩)
  · exact absurd h3 h2
  · exact Or.inl (Pat.base_else h h1 h3 h4)

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
include H xb xc E R hn

omit xb xc E in
lemma offC {p : G ⧸ D} (h : ∀ k, p ≠ g k) : ¬ OnC a b c D g i neg p := by
  rintro (⟨k, hk⟩ | ⟨k, hk, -⟩)
  exacts [h k hk, hn k hk]

/-- The third point of a hexagon at the end of the curve is in no band. -/
lemma third_off_band {x : G} (h : Ends b c g i x) (q : G ⧸ D) :
    ¬ Bd a b c D g i ((x * b * a : G) : G ⧸ D) q := by
  have key : ∀ (k : ZMod 2) (x : G), (x = g k ∨ x = ou b c g i k) → ∀ j s, 0 < j → j ≤ i k →
      ((x * b * a : G) : G ⧸ D) ≠ (nb a b (g k * (c * b) ^ j) s : G) := by
    intro k x hx j s h0 hj h1
    rcases hx with rfl | rfl
    · refine mid H xb xc E R h0 hj (Or.inl rfl) s true (h1.symm.trans ?_)
      rw [pow_zero, mul_one]; rfl
    · refine mid H xb xc E R h0 hj (Or.inr rfl) s false (h1.symm.trans ?_)
      rw [ou, H.bb]; rfl
  rintro ⟨k', j, s, h0, hj, h1, -⟩
  obtain ⟨k, hk⟩ := h
  rcases t2 k k' with rfl | rfl
  · exact key _ x hk j s h0 hj h1
  · refine key _ (x * a) ?_ j s h0 hj ((H.paba x).trans h1)
    rcases hk with rfl | rfl
    exacts [Or.inr (g_a H xb xc E R hn k), Or.inl (ou_a H xb xc E R hn k)]

/-- At a point with only one band only the hexagon of this band meets the curve through the `a`-edge. -/
lemma off_band {x₁ x : G} (h : Inner b c g i (x₁ * a)) (hC : ¬ Cm a b c D g i (x₁ : G ⧸ D))
    (hx : (x : G ⧸ D) = x₁) (hne : x ≠ x₁) : ¬ InC b c g i (x * a) := by
  intro h1
  rcases (inC_split H xb xc E R hn).1 h1 with h2 | h2
  · have h3 := ends_a H xb xc E R hn h2
    rw [H.aa] at h3
    obtain ⟨k, hk, -⟩ := ends_pt H xb xc E R hn h3
    have hb := (inner_off H xb xc E R hn h).1
    rw [H.aa] at hb
    exact hb (Or.inl ⟨k, hx.symm.trans hk⟩)
  · exact hC (cm_of_two H xb xc E R hn hx h h2 hne)

lemma off_band' {x₁ x : G} (h : Inner b c g i (x₁ * a)) (hC : ¬ Cm a b c D g i (x₁ : G ⧸ D))
    (hx : (x : G ⧸ D) = x₁) (hne : x ≠ x₁) : ¬ InC b c g i (x * a * b) := by
  intro h1
  rcases (inC_split H xb xc E R hn).1 h1 with h2 | h2
  · have h3 := third_off_band H xb xc E R hn h2 ((x₁ * a * b * a : G) : G ⧸ D)
    rw [H.bb, H.aa, hx] at h3
    have h4 := bd_inner H xb xc E R hn h
    rw [H.aa] at h4; exact h3 h4
  · exact off_band H xb xc E R hn h hC hx hne (Inner.inC H ((Inner.mul_b H).1 h2))

/-- The two vertices next to the curve at a point in two bands. -/
lemma cm_vertices {s : G ⧸ D} (h : Cm a b c D g i s) : ∃ v₀ v₁ : G, (v₀ : G ⧸ D) = s ∧ (v₁ : G ⧸ D) = s ∧
    Inner b c g i (v₀ * a) ∧ Inner b c g i (v₁ * a) ∧ v₁ ≠ v₀ ∧ v₁ ≠ v₀ * b ∧
      ∀ z : G, (z : G ⧸ D) = s → Inner b c g i (z * a) → z = v₀ ∨ z = v₁ := by
  have hv : ∀ k, ∃ v : G, (v : G ⧸ D) = s ∧ Inner b c g i (v * a) ∧ ((v * a : G) : G ⧸ D) = g k ∧
      ∃ j s, 0 < j ∧ j ≤ i k ∧ v = nb a b (g k * (c * b) ^ j) s := by
    intro k
    obtain ⟨q, j, t, h0, hj, e, -⟩ := h k
    refine ⟨_, e.symm, ?_, ?_, j, t, h0, hj, rfl⟩
    · cases t
      · exact ⟨k, j, h0, hj, Or.inl (by simp [nb, H.aa])⟩
      · exact ⟨k, j, h0, hj, Or.inr (by simp [nb, H.aa])⟩
    · cases t
      · simp only [nb, Bool.false_eq_true, ite_false, H.aa, p_pow H]
      · simp only [nb, ite_true, H.aa, H.pb, p_pow H]
  obtain ⟨v₀, e0, I0, a0, j0, t0, k0, l0, n0⟩ := hv 0
  obtain ⟨v₁, e1, I1, a1, j1, t1, k1, l1, n1⟩ := hv 1
  refine ⟨v₀, v₁, e0, e1, I0, I1, fun h1 => ?_, fun h1 => ?_, fun z hz hz' => ?_⟩
  · rw [h1, a0] at a1
    exact absurd (R.inj _ _ a1) (by decide)
  · refine (inner_off H xb xc E R hn I0).2 (Or.inl ⟨1, ?_⟩)
    rw [← a1, h1, H.paba]
  · obtain ⟨k, j, t, h0, hj, rfl⟩ := inner_nb H xb xc E R hn hz'
    rcases t2 0 k with rfl | rfl
    · left
      obtain ⟨rfl, rfl⟩ := mid' H xb xc E R h0 hj k0 l0 (by rw [hz, ← e0, n0])
      exact n0.symm
    · right
      obtain ⟨rfl, rfl⟩ := mid' H xb xc E R h0 hj k1 l1 (by rw [hz, ← e1, n1]; rfl)
      exact n1.symm

end

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg) (hn : ∀ k, ¬ neg k)
  (I' : Invs a (a * b * a) c) (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a))
include H I xa xb xc E R hn

/-- **The circles of the pattern are the bags.** -/
theorem bags : (pat H xb xc E R hn I' h').sys.Bags (InC b c g i)
    (fun x => bagC a b c D g i neg (x : G ⧸ D)) where
  PF x h := h.1
  bτ x := by
    change bagC a b c D g i neg ((x * c : G) : G ⧸ D) = _
    rw [pc H]
  bb x := bag_base H I xa xb xc E R hn I' h' x
  const f fτ fb x y hx hy hxy := by
    have h3 := const_bag H I xa xb xc E R hn I' h' (f := fun z => if f z = f x then 1 else 0)
      (fun z => by rw [show f (z * c) = f z from fτ z]) (fun z => by
        rw [show f (base (hexes3 I' h') (InC b c g i) (Ends b c g i) z) = f z from fb z]) hx hy hxy
    by_contra hne
    have h4 : ¬ f y = f x := fun h => hne h.symm
    simp only [h4, ite_true, ite_false] at h3
    exact one_ne_zero h3

/-- A point in no band is a bag. -/
lemma bag_single {p q : G ⧸ D} (hp : ¬ OnC a b c D g i neg p) (h : ∀ q, ¬ Bd a b c D g i p q)
    (hq : bagC a b c D g i neg q = bagC a b c D g i neg p) : q = p := by
  rcases (ReflMap.ch_iff H I xa xb xc E R hp).1 hq with h1 | h1 | ⟨s, -, h1, -⟩
  exacts [h1, absurd h1 (h q), absurd h1 (h s)]

/-- Two points that are joined by one band, and are in no other band, form a bag. -/
lemma bag_pair {p p' q : G ⧸ D} (h : Bd a b c D g i p p') (hC : ¬ Cm a b c D g i p) (hC' : ¬ Cm a b c D g i p')
    (hq : bagC a b c D g i neg q = bagC a b c D g i neg p) : q = p ∨ q = p' := by
  have hp : ¬ OnC a b c D g i neg p := h.choose_spec.off H xb xc E R
  have hu : ∀ q, Bd a b c D g i p q → q = p' := fun q h1 => by
    by_contra hne; exact hC (cm_of H xb xc E R h h1 hne)
  rcases (ReflMap.ch_iff H I xa xb xc E R hp).1 hq with h1 | h1 | ⟨s, h2, h1, -⟩
  · exact Or.inl h1
  · exact Or.inr (hu q h1)
  · rw [hu s h1] at h2; exact absurd h2 hC'

omit I xa [Fintype G] in
/-- The pairs off the curve: either along `b`, or across the band, and then the parity is kept. -/
lemma base_off {x : G} (h : ¬ OnC a b c D g i neg (x : G ⧸ D)) :
    base (hexes3 I' h') (InC b c g i) (Ends b c g i) x = x * b ∨
    (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x = x * a * b * a * b ∧ Inner b c g i (x * a) ∧
      Bd a b c D g i (x : G ⧸ D) ((x * a * b * a : G) : G ⧸ D)) ∨
    (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x = x * b * a * b * a ∧ Inner b c g i (x * b * a) ∧
      Bd a b c D g i (x : G ⧸ D) ((x * b * a * b * a : G) : G ⧸ D)) := by
  have hP : ∀ k, (x : G ⧸ D) ≠ g k := fun k hk => h (Or.inl ⟨k, hk⟩)
  have hE : ∀ {z : G}, Ends b c g i z → (z : G ⧸ D) ≠ x := fun hz hx => by
    obtain ⟨k, hk, -⟩ := ends_pt H xb xc E R hn hz
    exact hP k (hx.symm.trans hk)
  rcases (pat H xb xc E R hn I' h').base_cases (not_inC H xb xc E R hn hP) (fun h3 => by
    rw [oo I' h' H] at h3; exact hE h3 (H.pb x)) with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [h1, oo I' h' H]
  · right; left
    rw [al] at h1 h2
    have h4 := ((inC_split H xb xc E R hn).1 h1).resolve_left h2
    have h5 := bd_inner H xb xc E R hn h4
    rw [H.aa] at h5
    exact ⟨by rw [h3, al, be I' h' H], h4, h5⟩
  · right; right
    rw [be I' h' H] at h1 h2
    have h4 := (Inner.mul_b H).1 (((inC_split H xb xc E R hn).1 h1).resolve_left h2)
    have h5 := bd_inner H xb xc E R hn h4
    rw [H.aa, H.pb] at h5
    exact ⟨by rw [h3, al, be I' h' H], h4, h5⟩

/-- **The next hexagon for a pair.** The points `x₁D` and `x₁abaD` are joined by one band, and `S` contains the
bag of the curve but not the bag of this pair. Then a free hexagon has one point in `S`, and its two other points in
bags off `S`. If these bags agree, a sign that alternates along the bag is different at the two points. -/
theorem pair_hex {x₁ : G} (h : Inner b c g i (x₁ * a)) (hC : ¬ Cm a b c D g i (x₁ : G ⧸ D))
    (hC' : ¬ Cm a b c D g i ((x₁ * a * b * a : G) : G ⧸ D)) {S : Set (Cyl a b c g i neg)}
    (h0 : ∀ k, bagC a b c D g i neg (g k : G ⧸ D) ∈ S) (hv : bagC a b c D g i neg (x₁ : G ⧸ D) ∉ S) :
    ∃ t : G, (pat H xb xc E R hn I' h').sys.Fr t ∧ bagC a b c D g i neg (t : G ⧸ D) ∈ S ∧
      bagC a b c D g i neg (((pat H xb xc E R hn I' h').sys.α t : G) : G ⧸ D) ∉ S ∧
      bagC a b c D g i neg (((pat H xb xc E R hn I' h').sys.β t : G) : G ⧸ D) ∉ S ∧
      (bagC a b c D g i neg (((pat H xb xc E R hn I' h').sys.β t : G) : G ⧸ D) =
          bagC a b c D g i neg (((pat H xb xc E R hn I' h').sys.α t : G) : G ⧸ D) → ∃ σ : G → ℚ,
        (∀ x : G, bagC a b c D g i neg (x : G ⧸ D) =
            bagC a b c D g i neg (((pat H xb xc E R hn I' h').sys.α t : G) : G ⧸ D) →
          σ ((pat H xb xc E R hn I' h').sys.τ x) = - σ x ∧ σ ((pat H xb xc E R hn I' h').sys.b x) = - σ x) ∧
        (∀ x, σ (x * b) = - σ x) ∧
        σ ((pat H xb xc E R hn I' h').sys.α t) = 1 ∧ σ ((pat H xb xc E R hn I' h').sys.β t) = -1) := by
  have hbd : Bd a b c D g i (x₁ : G ⧸ D) ((x₁ * a * b * a : G) : G ⧸ D) := by
    have := bd_inner H xb xc E R hn h
    rwa [H.aa] at this
  have hoff : ¬ OnC a b c D g i neg (x₁ : G ⧸ D) := hbd.choose_spec.off H xb xc E R
  have rb : r * b ∈ D := D.mul_mem E.mem H.b_mem
  have ra : ∀ x : G, ((x * r * a : G) : G ⧸ D) = (x * a : G) := fun x => by
    rw [mul_assoc, ← E.com, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ E.mem
  let w : ℕ → G := fun l => x₁ * (r * b) ^ l
  have hw : ∀ l, (w l : G ⧸ D) = x₁ := fun l => QuotientGroup.mk_mul_of_mem _ (D.pow_mem rb l)
  have hstep : ∀ l, ((w (l + 1) * b * a : G) : G ⧸ D) = (w l * a : G) := fun l => by
    have : w (l + 1) * b = w l * r := by
      simp only [w, pow_succ]
      rw [show x₁ * ((r * b) ^ l * (r * b)) * b = x₁ * (r * b) ^ l * r * b * b by simp only [mul_assoc], H.bb]
    rw [this]; exact ra _
  have M0 : 0 < orderOf (r * b) := orderOf_pos _
  have hlast : bagC a b c D g i neg ((w (orderOf (r * b) - 1) * a : G) : G ⧸ D) =
      bagC a b c D g i neg (x₁ : G ⧸ D) := by
    have h1 : w (orderOf (r * b) - 1) * (r * b) = x₁ := by
      simp only [w]
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel M0, pow_orderOf_eq_one, mul_one]
    have h2 : w (orderOf (r * b) - 1) = x₁ * b * r := by
      have h3 : w (orderOf (r * b) - 1) * (r * b) * b * r = x₁ * b * r := by rw [h1]
      rw [← h3, show w (orderOf (r * b) - 1) * (r * b) * b * r = w (orderOf (r * b) - 1) * (r * (b * b) * r) by
        simp only [mul_assoc], H.b2, mul_one, E.sq, mul_one]
    rw [h2, ra, ← H.paba]
    exact (ReflMap.ch_iff H I xa xb xc E R hoff).2 (Or.inr (Or.inl hbd))
  obtain ⟨l, hl, hl0, hl1⟩ : ∃ l, l + 1 < orderOf (r * b) ∧
      bagC a b c D g i neg ((w l * a : G) : G ⧸ D) ∈ S ∧
      bagC a b c D g i neg ((w (l + 1) * a : G) : G ⧸ D) ∉ S := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ l, l < orderOf (r * b) → bagC a b c D g i neg ((w l * a : G) : G ⧸ D) ∈ S := by
      intro l
      induction l with
      | zero =>
        intro _
        obtain ⟨k, hk⟩ := InC.on H (cv H xb xc E R) (Inner.inC H h)
        simp only [w, pow_zero, mul_one, hk]; exact h0 k
      | succ l ih => exact fun hl => hcon l hl (ih (by omega))
    have h2 := h1 (orderOf (r * b) - 1) (by omega)
    rw [hlast] at h2; exact hv h2
  have xr : χ (r * b) = 1 := by rw [map_mul, E.sg, xb]; decide
  obtain ⟨z, hz⟩ : ∃ z, z = w (l + 1) := ⟨_, rfl⟩
  rw [← hz] at hl1
  have hzp : (z : G ⧸ D) = x₁ := by rw [hz]; exact hw _
  have hz1 : z ≠ x₁ := fun h1 => by
    rw [hz] at h1
    exact pow_ne_one_of_lt_orderOf (Nat.succ_ne_zero l) hl (by simpa [w] using h1)
  have hz2 : z * b ≠ x₁ := fun h1 => by
    have h2 := congrArg χ h1
    rw [chi_b xb, hz] at h2
    simp only [w, map_mul χ x₁, map_pow, xr, one_pow, mul_one] at h2
    rcases Int.units_eq_one_or (χ x₁) with h3 | h3 <;> rw [h3] at h2 <;> exact absurd h2 (by decide)
  have hzb : ((z * b : G) : G ⧸ D) = x₁ := (H.pb z).trans hzp
  set W := pat H xb xc E R hn I' h' with hW
  have eα : W.sys.α (z * b * a * b) = z * a * b := by
    change z * b * a * b * a = _
    rw [H.aba, H.bb]
  have eβ : W.sys.β (z * b * a * b) = z := by
    change (hexes3 I' h').β (z * b * a * b) = z
    rw [be I' h' H, H.bb, H.aa, H.bb]
  have hF : W.sys.Fr (z * b * a * b) := by
    refine ⟨off_band' H xb xc E R hn h hC hzb hz2, ?_, ?_, ?_⟩
    · change ¬ InC b c g i (W.sys.α (z * b * a * b))
      rw [eα]; exact off_band' H xb xc E R hn h hC hzp hz1
    · change ¬ InC b c g i (W.sys.β (z * b * a * b))
      rw [eβ]; exact not_inC H xb xc E R hn fun k hk => hoff (Or.inl ⟨k, hzp.symm.trans hk⟩)
    · rw [oo I' h' H, H.bb]; exact off_band H xb xc E R hn h hC hzb hz2
  refine ⟨z * b * a * b, hF, ?_, ?_, ?_, ?_⟩
  · rw [H.pb, hz, hstep]; exact hl0
  · rw [eα, H.pb]; exact hl1
  · rw [eβ, hzp]; exact hv
  rw [eα, eβ]
  intro hab
  have hpq : ((z * a * b : G) : G ⧸ D) = ((x₁ * a * b * a : G) : G ⧸ D) := by
    rcases bag_pair H I xa xb xc E R hn hbd hC hC' (hab.symm.trans (by rw [hzp])) with h1 | h1
    · rw [H.pb, ← hzp] at h1; exact absurd h1.symm (H.ne1 z)
    · exact h1
  have hne : ((x₁ * a * b * a : G) : G ⧸ D) ≠ x₁ := (Bd.ne H hbd).symm
  -- the sign
  let s : G → ℚ := fun x => ((χ x : ℤ) : ℚ)
  have ss : ∀ x, s x * s x = 1 := fun x => by
    rcases Int.units_eq_one_or (χ x) with h1 | h1 <;> simp [s, h1]
  have sb : ∀ x, s (x * b) = - s x := fun x => by simp [s, xb]
  have sc : ∀ x, s (x * c) = - s x := fun x => by simp [s, xc]
  have sa : ∀ x, s (x * a) = - s x := fun x => by simp [s, xa]
  refine ⟨fun x => if (x : G ⧸ D) = x₁ then -(s z * s x) else s z * s x, fun x hx => ?_, fun x => ?_, ?_, ?_⟩
  · have hx' : (x : G ⧸ D) = x₁ ∨ (x : G ⧸ D) = ((x₁ * a * b * a : G) : G ⧸ D) :=
      bag_pair H I xa xb xc E R hn hbd hC hC' (hx.trans (hab.symm.trans (by rw [hzp])))
    have hxo : ¬ OnC a b c D g i neg (x : G ⧸ D) := by
      rcases hx' with h1 | h1 <;> rw [h1]
      exacts [hoff, hbd.symm.choose_spec.off H xb xc E R]
    constructor
    · change (if ((x * c : G) : G ⧸ D) = x₁ then -(s z * s (x * c)) else s z * s (x * c)) = _
      rw [pc H]; simp only [sc]
      split_ifs <;> ring
    -- the partner across the band is the other point
    have hoth : ∀ q : G ⧸ D, Bd a b c D g i (x : G ⧸ D) q →
        ((x : G ⧸ D) = x₁ → q = ((x₁ * a * b * a : G) : G ⧸ D)) ∧ ((x : G ⧸ D) ≠ x₁ → q = x₁) := by
      intro q hq
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · rw [h1] at hq
        by_contra h2; exact hC (cm_of H xb xc E R hbd hq h2)
      · have h3 := hx'.resolve_left h1
        rw [h3] at hq
        by_contra h2; exact hC' (cm_of H xb xc E R hbd.symm hq h2)
    have hcross : ∀ y : G, Bd a b c D g i (x : G ⧸ D) (y : G ⧸ D) → s y = s x →
        (if (y : G ⧸ D) = x₁ then -(s z * s y) else s z * s y) =
          -(if (x : G ⧸ D) = x₁ then -(s z * s x) else s z * s x) := by
      intro y hy hs
      obtain ⟨k1, k2⟩ := hoth _ hy
      by_cases h1 : (x : G ⧸ D) = x₁
      · simp only [k1 h1, h1, hne, ite_true, ite_false, hs, neg_neg]
      · simp only [k2 h1, h1, ite_true, ite_false, hs]
    rcases base_off H xb xc E R hn I' h' hxo with h1 | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
    · change (if ((base (hexes3 I' h') (InC b c g i) (Ends b c g i) x : G) : G ⧸ D) = x₁ then
        -(s z * s (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x)) else
          s z * s (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x)) = _
      rw [h1, H.pb]; simp only [sb]
      split_ifs <;> ring
    · refine hcross _ ?_ ?_
      · change Bd a b c D g i (x : G ⧸ D) ((base (hexes3 I' h') (InC b c g i) (Ends b c g i) x : G) : G ⧸ D)
        rw [h1, H.pb]; exact h3
      · change s (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x) = s x
        rw [h1]; simp only [sa, sb, neg_neg]
    · refine hcross _ ?_ ?_
      · change Bd a b c D g i (x : G ⧸ D) ((base (hexes3 I' h') (InC b c g i) (Ends b c g i) x : G) : G ⧸ D)
        rw [h1]; exact h3
      · change s (base (hexes3 I' h') (InC b c g i) (Ends b c g i) x) = s x
        rw [h1]; simp only [sa, sb, neg_neg]
  · simp only [H.pb, sb]; split_ifs <;> ring
  · simp only [hpq, hne, ite_false, sa, sb, neg_neg, ss]
  · simp only [hzp, ite_true, ss]

omit I xa [Fintype G] in
/-- **The first hexagon at the curve.** A free hexagon contains `P₀`, a point in no band that is next to `P₀` and
`P₁`, and a third point off the curve. -/
theorem first_hex_eq : ∃ t : G, t = g 0 * b * r ∧ (pat H xb xc E R hn I' h').sys.Fr t ∧ (t : G ⧸ D) = g 0 ∧
    ¬ OnC a b c D g i neg ((t * a : G) : G ⧸ D) ∧ (∀ q, ¬ Bd a b c D g i ((t * a : G) : G ⧸ D) q) ∧
    ¬ OnC a b c D g i neg ((t * b * a : G) : G ⧸ D) ∧ ∀ k, Nb a D (g k : G ⧸ D) ((t * a : G) : G ⧸ D) := by
  have rD := E.mem
  have hE : Ends b c g i (g 0) := ⟨0, Or.inl rfl⟩
  have hT : ((g 0 * b * r * a : G) : G ⧸ D) = (g 0 * b * a : G) := by
    rw [mul_assoc _ r, ← E.com, ← mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ rD
  have hP : ((g 0 * b * r : G) : G ⧸ D) = g 0 := by
    rw [mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem H.b_mem rD)
  have hTP : ∀ l, ((g 0 * b * r * a : G) : G ⧸ D) ≠ g l := fun l => by
    rw [hT]; exact ends_third H xb xc E R hn hE l
  have hTB : ∀ q, ¬ Bd a b c D g i ((g 0 * b * r * a : G) : G ⧸ D) q := fun q => by
    rw [hT]; exact third_off_band H xb xc E R hn hE q
  have h1a : ((g 0 * a : G) : G ⧸ D) = g 1 := by
    rw [g_a H xb xc E R hn 0, ou_p H xb xc E R]; rfl
  have hX : ∀ l, ((g 0 * b * r * b * a : G) : G ⧸ D) ≠ g l := by
    intro l h
    rcases t2 0 l with rfl | rfl
    · rw [← hP] at h; exact H.ne2 _ h.symm
    · rw [zero_add, ← h1a] at h
      rcases E.flag H (x := g 0) (y := g 0 * b * r * b) (by rw [H.pb, hP]) h.symm with h1 | h1
      · have h2 := congrArg χ h1
        rw [chi_b xb, map_mul, chi_b xb, E.sg, R.sign] at h2
        exact absurd h2 (by decide)
      · have h2 : (c * b) ^ (2 * n) = 1 := by
          have h3 : r * b = (c * b) ^ n := by rw [E.eq, H.bb]
          have h4 : b * r * b = r := by
            have := mul_left_cancel (show g 0 * (b * r * b) = g 0 * r by rw [← h1]; simp only [mul_assoc])
            exact this
          rw [two_mul, pow_add, ← h3, show r * b * (r * b) = r * (b * r * b) by simp only [mul_assoc], h4, E.sq]
        have h3 := orderOf_dvd_of_pow_eq_one h2
        have := E.n0
        have := E.nm
        have := E.n2
        obtain ⟨d, hd⟩ := h3
        have : d < 2 := by
          by_contra h5
          have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 h5)
          omega
        interval_cases d <;> omega
  refine ⟨g 0 * b * r, rfl, ⟨fun h => ?_, ?_, ?_, fun h => ?_⟩, hP, offC H R hn hTP, hTB, offC H R hn hX, fun k => ?_⟩
  · rcases (inC_split H xb xc E R hn).1 h with h1 | h1
    · obtain ⟨k, -, h2⟩ := ends_pt H xb xc E R hn h1
      exact hTP _ h2
    · exact hTB _ (bd_inner H xb xc E R hn h1)
  · exact not_inC H xb xc E R hn hTP
  · rw [be I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb]; exact hX k
  · rw [oo I' h' H] at h
    rcases (inC_split H xb xc E R hn).1 h with h1 | h1
    · obtain ⟨k, -, h2⟩ := ends_pt H xb xc E R hn h1
      exact hX _ h2
    · exact hTB _ (bd_inner H xb xc E R hn ((Inner.mul_b H).1 h1))
  · rcases t2 0 k with rfl | rfl
    · exact ⟨_, hP, rfl⟩
    · exact ⟨g 0 * a * b, by rw [H.pb, h1a]; rfl, by rw [H.paba, hT]⟩

omit I xa [Fintype G] xb xc hn R in
/-- Two elements with the same point and the same hexagon as `x` and `x * r`. -/
lemma flags_ne {x y : G} (hxy : (x : G ⧸ D) = y) (hne : ((x * a : G) : G ⧸ D) ≠ (y * a : G))
    (h1 : hx a b y = hx a b x ∨ hx a b y = hx a b (x * r)) :
    ¬ (hx a b (y * r) = hx a b x ∨ hx a b (y * r) = hx a b (x * r)) := by
  have pr : ∀ z : G, ((z * r : G) : G ⧸ D) = z := fun z => QuotientGroup.mk_mul_of_mem z E.mem
  have par : ∀ z : G, ((z * r * a : G) : G ⧸ D) = (z * a : G) := fun z => by
    rw [mul_assoc, ← E.com, ← mul_assoc]; exact pr _
  have hbr : b * r ≠ r * b := fun h => by
    have h2 : r * b = (c * b) ^ n := by rw [E.eq, H.bb]
    have h3 : (c * b) ^ (2 * n) = 1 := by
      rw [two_mul, pow_add, ← h2, show r * b * (r * b) = r * (b * r) * b by simp only [mul_assoc], h,
        ← mul_assoc, E.sq, one_mul, H.b2]
    have h4 := orderOf_dvd_of_pow_eq_one h3
    have := E.n0
    have := E.nm
    have := E.n2
    obtain ⟨d, hd⟩ := h4
    have : d < 2 := by
      by_contra h5
      have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 h5)
      omega
    interval_cases d <;> omega
  have e1 : y = x * b ∨ y = x * r * b := by
    rcases h1 with h1 | h1
    · rcases same H h1.symm hxy with h2 | h2
      · exact absurd (by rw [h2]) hne
      · exact Or.inl h2
    · rcases same H h1.symm ((pr x).trans hxy) with h2 | h2
      · exact absurd (by rw [h2, par]) hne
      · exact Or.inr h2
  have hy : ((y * r : G) : G ⧸ D) = x := (pr y).trans hxy.symm
  have hne' : ((x * a : G) : G ⧸ D) ≠ (y * r * a : G) := by rw [par]; exact hne
  have e2 : ∀ h : hx a b (y * r) = hx a b x ∨ hx a b (y * r) = hx a b (x * r), y * r = x * b ∨ y * r = x * r * b := by
    rintro (h | h)
    · rcases same H h.symm hy.symm with h2 | h2
      · exact absurd (by rw [h2]) hne'
      · exact Or.inl h2
    · rcases same H h.symm ((pr x).trans hy.symm) with h2 | h2
      · exact absurd (by rw [h2, par]) hne'
      · exact Or.inr h2
  intro h
  have r1 : r ≠ 1 := fun h => hbr (by rw [h, mul_one, one_mul])
  rcases e1 with rfl | rfl <;> rcases e2 h with h3 | h3
  · exact r1 (mul_left_cancel (h3.trans (mul_one _).symm))
  · exact hbr (mul_left_cancel (a := x) (by simpa only [mul_assoc] using h3))
  · refine hbr ?_
    have h4 : r * b * r = b := mul_left_cancel (a := x) (by simpa only [mul_assoc] using h3)
    calc b * r = r * b * r * r := by rw [h4]
      _ = r * b := by rw [mul_assoc, E.sq, mul_one]
  · exact r1 (mul_left_cancel (h3.trans (mul_one _).symm))

omit I xa in
/-- **The hexagon in reserve, sharp count.** A point `p` off the curve that is next to `P₀` and `P₁` is on a hexagon
whose two other points are in no band and next to neither `P₀` nor `P₁`. -/
theorem reserve_hex_sharp {L : ℕ} (hL : ColCommon a D L) (hm : 4 * L < orderOf (c * b) + 3) {p : G ⧸ D}
    (hp : ¬ OnC a b c D g i neg p) (h : ∀ k, Nb a D (g k : G ⧸ D) p) :
    ∃ t : G, (pat H xb xc E R hn I' h').sys.Fr t ∧ (t : G ⧸ D) = p ∧
      ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ¬ OnC a b c D g i neg q ∧
        (∀ q', ¬ Bd a b c D g i q q') ∧ ∀ k, ¬ Nb a D (g k : G ⧸ D) q := by
  let X : ZMod 2 → Finset (G ⧸ D) := fun k => Finset.univ.filter fun q => Nb a D (g k : G ⧸ D) q
  let A : ZMod 2 → Finset (Hx a b) := fun k => (At (trh a b D) p).filter fun t => ∃ q ∈ trh a b D t, q ≠ p ∧ q ∈ X k
  have h1 : ∀ k, (A k).card ≤ 2 * L := fun k =>
    ReflMap.lnk_nb H xb xc E hL (ReflMap.nb_symm H (h k)) (X k) fun x hx => (Finset.mem_filter.1 hx).2
  have hpP : ∀ k, p ≠ g k := fun k hk => hp (Or.inl ⟨k, hk⟩)
  -- three hexagons are counted twice
  have h3 : 3 ≤ (A 0 ∩ A 1).card := by
    have pr : ∀ z : G, ((z * r : G) : G ⧸ D) = z := fun z => QuotientGroup.mk_mul_of_mem z E.mem
    have par : ∀ z : G, ((z * r * a : G) : G ⧸ D) = (z * a : G) := fun z => by
      rw [mul_assoc, ← E.com, ← mul_assoc]; exact pr _
    -- a hexagon with `p` and `P_k`
    have key : ∀ (k : ZMod 2) (x : G), (x : G ⧸ D) = p → ((x * a : G) : G ⧸ D) = g k → hx a b x ∈ A 0 ∩ A 1 := by
      intro k x hxp hxa
      have m1 : p ∈ trh a b D (hx a b x) := by rw [trh_hx H]; simp [tri, hxp]
      have m2 : (g k : G ⧸ D) ∈ trh a b D (hx a b x) := by rw [trh_hx H]; simp [tri, hxa]
      have m3 : ((x * b * a : G) : G ⧸ D) ∈ trh a b D (hx a b x) := by rw [trh_hx H]; simp [tri]
      have a1 : hx a b x ∈ A (k + 1) := Finset.mem_filter.2 ⟨ReflMap.mem_At.2 m1, _, m2, (hpP k).symm,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have := adj_P H R (k + 1)
          rwa [(u1 k).2] at this⟩⟩
      have a2 : hx a b x ∈ A k := Finset.mem_filter.2 ⟨ReflMap.mem_At.2 m1, _, m3, by rw [← hxp]; exact (H.ne2 x).symm,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, nb_of_on H (by rw [← hxa]; exact H.ne3 x) (mem_trh.1 m2) (mem_trh.1 m3)⟩⟩
      rcases t2 0 k with rfl | rfl
      · exact Finset.mem_inter.2 ⟨a2, a1⟩
      · exact Finset.mem_inter.2 ⟨by rw [(u1 0).2] at a1; exact a1, by rw [zero_add] at a2; exact a2⟩
    obtain ⟨x, x1, x2⟩ := ReflMap.nb_symm H (h 0)
    obtain ⟨y, y1, y2⟩ := ReflMap.nb_symm H (h 1)
    have hne : ((x * a : G) : G ⧸ D) ≠ (y * a : G) := by rw [x2, y2]; exact (pne H R 0).symm
    have kx := key 0 x x1 x2
    have kx' := key 0 (x * r) ((pr x).trans x1) ((par x).trans x2)
    have ky := key 1 y y1 y2
    have ky' := key 1 (y * r) ((pr y).trans y1) ((par y).trans y2)
    have hxx : hx a b x ≠ hx a b (x * r) := fun h5 => by
      rcases same H h5 (pr x).symm with h6 | h6
      · have : r = 1 := mul_left_cancel (h6.trans (mul_one _).symm)
        have h7 := E.sg
        rw [this, map_one] at h7
        exact absurd h7 (by decide)
      · have h7 : r = b := mul_left_cancel h6
        have h8 := E.eq
        rw [h7] at h8
        have h9 : (c * b) ^ n = 1 := mul_right_cancel (h8.symm.trans (one_mul _).symm)
        have := Nat.le_of_dvd E.n0 (orderOf_dvd_of_pow_eq_one h9)
        have := E.nm
        omega
    rw [Nat.succ_le_iff, Finset.two_lt_card]
    by_cases h5 : hx a b y = hx a b x ∨ hx a b y = hx a b (x * r)
    · have h6 := flags_ne H E (x1.trans y1.symm) hne h5
      push Not at h6
      exact ⟨_, kx, _, kx', _, ky', hxx, h6.1.symm, h6.2.symm⟩
    · push Not at h5
      exact ⟨_, kx, _, kx', _, ky, hxx, h5.1.symm, h5.2.symm⟩
  have h2 : (A 0 ∪ A 1).card < (At (trh a b D) p).card := by
    have h4 : (At (trh a b D) p).card = orderOf (c * b) := deg_hx H xb xc p
    have := Finset.card_union_add_card_inter (A 0) (A 1)
    have := h1 0
    have := h1 1
    omega
  obtain ⟨e, he, he'⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  obtain ⟨t, rfl, ht⟩ := mem_trh.1 (ReflMap.mem_At.1 he)
  have hq : ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ∀ k, ¬ Nb a D (g k : G ⧸ D) q := by
    intro q hq k hk
    have h5 : hx a b t ∈ A k := Finset.mem_filter.2 ⟨he, q, by
      rw [trh_hx H]
      rcases hq with rfl | rfl <;> simp [tri], by
      rw [← ht]
      rcases hq with rfl | rfl
      exacts [(H.ne1 t).symm, (H.ne2 t).symm], Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    rcases t2 0 k with rfl | rfl
    exacts [he' (Finset.mem_union_left _ h5), he' (Finset.mem_union_right _ (by simpa using h5))]
  have hoff : ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ∀ k, q ≠ g k := by
    intro q hq' k hk
    have h3 := adj_P H R (k + 1)
    rw [(u1 k).2, ← hk] at h3
    exact hq q hq' (k + 1) h3
  refine ⟨t, ⟨not_inC H xb xc E R hn fun k => by rw [ht]; exact hpP k, ?_, ?_, ?_⟩, ht, fun q hq' =>
    ⟨offC H R hn (hoff q hq'), fun q' hb => ?_, hq q hq'⟩⟩
  · exact not_inC H xb xc E R hn (hoff _ (Or.inl rfl))
  · rw [be I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb]; exact hoff _ (Or.inr rfl) k
  · rw [oo I' h' H]
    exact not_inC H xb xc E R hn fun k => by rw [H.pb, ht]; exact hpP k
  · obtain ⟨k, hb⟩ := hb
    exact hq q hq' k (hb.nbr H xb xc E R)

omit I xa in
/-- The same with a simpler condition. -/
theorem reserve_hex {L : ℕ} (hL : ColCommon a D L) (hm : 4 * L < orderOf (c * b)) {p : G ⧸ D}
    (hp : ¬ OnC a b c D g i neg p) (h : ∀ k, Nb a D (g k : G ⧸ D) p) :
    ∃ t : G, (pat H xb xc E R hn I' h').sys.Fr t ∧ (t : G ⧸ D) = p ∧
      ∀ q : G ⧸ D, q = (t * a : G) ∨ q = (t * b * a : G) → ¬ OnC a b c D g i neg q ∧
        (∀ q', ¬ Bd a b c D g i q q') ∧ ∀ k, ¬ Nb a D (g k : G ⧸ D) q :=
  reserve_hex_sharp H xb xc E R hn I' h' hL (by omega) hp h

end

end ThreeRefl
