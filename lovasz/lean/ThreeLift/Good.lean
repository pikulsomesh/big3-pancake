import ThreeLift.Turn

/-! Points in no band and points in two bands are good; the factor across one cut (`THREE_ORDERS.md`, section 7).
`π` divides out the rotations of the overlap. The pattern is that of the quotient, pulled back. -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o Hexes Sys)
open ReflMap (Ch bagC)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J' : Invs (π a) (π a * π b * π a) (π c))
  (h' : π a * (π a * π b * π a) * π a = π a * π b * π a * π a * (π a * π b * π a))

lemma cov : Cover (hexes3 J h) (hexes3 J' h') π where
  τ x := map_mul π x c
  α x := map_mul π x a
  β x := by
    change π (x * (a * b * a)) = π x * (π a * π b * π a)
    simp only [map_mul]

end

section
variable (S : Down a b c D χ π D' χ')
include S

lemma Down.nu_gen [Finite G] {u : G} (hu : π u = 1) : ∃ j : ℕ, u = nu b c π ^ j := by
  have h1 := S.ker (π.mem_ker.2 hu)
  rw [← Subgroup.zpowers_inv, mul_inv_rev, inv_eq_of_mul_eq_one_left S.H.b2, inv_eq_of_mul_eq_one_left S.H.c2] at h1
  obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 h1
  simp only [map_pow, map_mul] at hu
  obtain ⟨l, rfl⟩ := orderOf_dvd_of_pow_eq_one hu
  exact ⟨l, pow_mul _ _ _⟩

omit S in
lemma iter_mul (u : G) (j : ℕ) (x : G) : (fun x => u * x)^[j] x = u ^ j * x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

lemma Down.fib [Finite G] (x y : G) (h : π x = π y) : ∃ j : ℕ, y = (fun x => nu b c π * x)^[j] x := by
  obtain ⟨j, hj⟩ := S.nu_gen (u := y * x⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨j, by rw [iter_mul, ← hj, inv_mul_cancel_right]⟩

lemma Down.odd_fib [Fintype G] (ho : Odd (Nat.card π.ker)) (y : Q) :
    Odd (Finset.univ.filter fun x => π x = y).card := by
  obtain ⟨x₀, rfl⟩ := S.surj y
  have h1 : (Finset.univ.filter fun x => π x = π x₀).card = Nat.card π.ker := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Finset.card_bij (fun (u : π.ker) _ => (u : G) * x₀) (fun u _ => ?_) (fun u _ v _ h2 => ?_) fun x hx => ?_).symm
    · rw [Finset.mem_filter, map_mul, π.mem_ker.1 u.2, one_mul]; exact ⟨Finset.mem_univ _, rfl⟩
    · exact Subtype.ext (mul_right_cancel h2)
    · rw [Finset.mem_filter] at hx
      exact ⟨⟨x * x₀⁻¹, π.mem_ker.2 (by rw [map_mul, map_inv, hx.2, mul_inv_cancel])⟩, Finset.mem_univ _,
        inv_mul_cancel_right _ _⟩
  rwa [h1]

omit S in
lemma nu_card [Finite G] (x : G) : (fun x => nu b c π * x)^[Nat.card π.ker] x = x := by
  have h1 : (⟨nu b c π, π.mem_ker.2 π_nu⟩ : π.ker) ^ Nat.card π.ker = 1 := pow_card_eq_one'
  rw [iter_mul, show nu b c π ^ Nat.card π.ker = 1 from congrArg Subtype.val h1, one_mul]

end

section
variable [Fintype G] [Fintype Q] (S : Down a b c D χ π D' χ')
  (E : Fl (π a) (π b) (π c) D' χ' r n) (R : Ring (π a) (π b) (π c) D' χ' g i neg) (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J' : Invs (π a) (π a * π b * π a) (π c))
  (h' : π a * (π a * π b * π a) * π a = π a * π b * π a * π a * (π a * π b * π a))

set_option quotPrecheck false in
/-- the pattern in the quotient -/
local notation "Yd" => (pat S.H' S.xb' S.xc' E R hn J' h').sys
set_option quotPrecheck false in
/-- the pattern in the group -/
local notation "Yu" => (Pat.pull (cov J h J' h') (pat S.H' S.xb' S.xc' E R hn J' h')).sys
set_option quotPrecheck false in
/-- the bag of an element of the quotient -/
local notation "bg" => (fun x : Q => bagC (π a) (π b) (π c) D' g i neg (x : Q ⧸ D'))

include S E R hn

omit [Fintype G] [Fintype Q] in
/-- The pairs over points off the curve. -/
lemma up_base {x : G} (hx : ¬ OnC (π a) (π b) (π c) D' g i neg (π x : Q ⧸ D')) :
    (Yu).b x = x * b ∨ Inner (π b) (π c) g i (π x * π a) ∨ Inner (π b) (π c) g i (π x * π b * π a) := by
  have hP : ∀ k, (π x : Q ⧸ D') ≠ g k := fun k hk => hx (Or.inl ⟨k, hk⟩)
  have hQ : ¬ InC (π b) (π c) g i (π x) := not_inC S.H' S.xb' S.xc' E R hn hP
  rcases (Pat.pull (cov J h J' h') (pat S.H' S.xb' S.xc' E R hn J' h')).base_cases hQ (fun h3 => by
    rw [oo J h S.H, map_mul] at h3
    obtain ⟨k, hk, -⟩ := ends_pt S.H' S.xb' S.xc' E R hn h3
    rw [S.H'.pb] at hk; exact hP k hk) with h1 | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · left; exact h1.trans (oo J h S.H x)
  · right; left
    rw [al, map_mul] at h1 h2
    exact ((inC_split S.H' S.xb' S.xc' E R hn).1 h1).resolve_left h2
  · right; right
    rw [be J h S.H] at h1 h2
    simp only [map_mul] at h1 h2
    exact (Inner.mul_b S.H').1 (((inC_split S.H' S.xb' S.xc' E R hn).1 h1).resolve_left h2)

omit [Fintype G] [Fintype Q] in
/-- The pairs over a band. -/
lemma up_special {x : G} (hx : Inner (π b) (π c) g i (π x * π a)) :
    (Yu).b x = x * a * b * a * b ∧ (Yu).b (x * b) = x * a * b * a := by
  obtain ⟨h1, h2⟩ := inner_off S.H' S.xb' S.xc' E R hn hx
  rw [S.H'.aa] at h1
  rw [S.H'.paba] at h2
  have q1 : ¬ InC (π b) (π c) g i (π x) := not_inC S.H' S.xb' S.xc' E R hn fun k hk => h1 (Or.inl ⟨k, hk⟩)
  have q2 : ¬ InC (π b) (π c) g i (π (x * b)) := not_inC S.H' S.xb' S.xc' E R hn fun k hk =>
    h1 (Or.inl ⟨k, by rw [← hk, map_mul, S.H'.pb]⟩)
  have q3 : ¬ InC (π b) (π c) g i (π (x * b * a)) := not_inC S.H' S.xb' S.xc' E R hn fun k hk =>
    h2 (Or.inl ⟨k, by rw [← hk, map_mul, map_mul]⟩)
  have e : x * b * b * a * b = x * a * b := by rw [S.H.bb]
  constructor
  · refine (Pat.base_α (Z := hexes3 J h) (Q := fun x => InC (π b) (π c) g i (π x))
      (A := fun x => Ends (π b) (π c) g i (π x)) (x := x) q1 ?_).trans ?_
    · rw [al, map_mul]; exact Inner.inC S.H' hx
    · rw [be J h S.H]; rfl
  · refine (Pat.base_β (Z := hexes3 J h) (Q := fun x => InC (π b) (π c) g i (π x))
      (A := fun x => Ends (π b) (π c) g i (π x)) (x := x * b) q2 q3 ?_ ?_).trans ?_
    · rw [be J h S.H, e, map_mul, map_mul]; exact Inner.inC S.H' ((Inner.mul_b S.H').2 hx)
    · rw [be J h S.H, e, map_mul, map_mul]
      exact inner_ends S.H' S.xb' S.xc' E R hn ((Inner.mul_b S.H').2 hx)
    · rw [be J h S.H, e]; rfl

/-- **Points in no band are good.** -/
theorem good_single {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1) {p : Q ⧸ D'}
    (hp : ¬ OnC (π a) (π b) (π c) D' g i neg p) (hb : ∀ q, ¬ Bd (π a) (π b) (π c) D' g i p q) :
    Sys.Good Yu π (fun x => nu b c π * x) (InC (π b) (π c) g i) bg (fun _ => 2) k
      {bagC (π a) (π b) (π c) D' g i neg p} := by
  intro f hf x hx
  have hx' : (π x : Q ⧸ D') = p := bag_single S.H' S.I' S.xa' S.xb' S.xc' E R hn hp hb hx
  have hfb : ∀ z : G, (π z : Q ⧸ D') = p → f (z * b) = f z := by
    intro z hz
    have h1 := hf.pr z (show bagC (π a) (π b) (π c) D' g i neg (π z : Q ⧸ D') = _ by rw [hz])
    have e : (Yu).pair (fun _ => 2) z = (Yu).b z := Sys.pair_two rfl
    rw [e] at h1
    rcases up_base S E R hn J h J' h' (x := z) (by rw [hz]; exact hp) with h2 | h2 | h2
    · rwa [h2] at h1
    · have h3 := bd_inner S.H' S.xb' S.xc' E R hn h2
      rw [S.H'.aa, hz] at h3; exact absurd h3 (hb _)
    · have h3 := bd_inner S.H' S.xb' S.xc' E R hn h2
      rw [S.H'.aa, S.H'.pb, hz] at h3; exact absurd h3 (hb _)
  have h1 := S.one k0 hf.lk hf.tw (x := x) fun z hz _ _ => hfb z (hz.trans hx')
  rw [hfb x hx'] at h1
  have h2 : (kap k (χ x) - 1) * f x = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (kap_one k1 _))

/-- **The factor across one cut** at a point in no band. -/
theorem cut_single {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) {u : Q}
    (hp : ¬ OnC (π a) (π b) (π c) D' g i neg (u : Q ⧸ D')) (hb : ∀ q, ¬ Bd (π a) (π b) (π c) D' g i (u : Q ⧸ D') q)
    {f : G → F} (fc : ∀ x, f ((Yu).τ x) = f x) (ft : ∀ x, f (nu b c π * x) = k * f x)
    (fb : ∀ x, bg (π x) = bg u → π x ≠ u → π x ≠ (Yd).b u → f ((Yu).b x) = f x) {x : G} (hx : π x = u) :
    f ((Yu).b x) = kap k (-χ' u) * f x := by
  have eb : ∀ z : G, (π z : Q ⧸ D') = u → (Yu).b z = z * b := fun z hz => by
    rcases up_base S E R hn J h J' h' (x := z) (by rw [hz]; exact hp) with h2 | h2 | h2
    · exact h2
    · have h3 := bd_inner S.H' S.xb' S.xc' E R hn h2
      rw [S.H'.aa, hz] at h3; exact absurd h3 (hb _)
    · have h3 := bd_inner S.H' S.xb' S.xc' E R hn h2
      rw [S.H'.aa, S.H'.pb, hz] at h3; exact absurd h3 (hb _)
  have ed : (Yd).b u = u * π b := by
    rcases base_off S.H' S.xb' S.xc' E R hn J' h' hp with h1 | ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    exacts [h1, absurd h3 (hb _), absurd h3 (hb _)]
  have h1 := S.one k0 fc ft (x := x) fun z hz n1 n2 => by
    rw [hx] at hz n1 n2
    rw [← eb z hz]
    exact fb z (by change bagC _ _ _ _ _ _ _ _ = bagC _ _ _ _ _ _ _ _; rw [hz]) n1 (by rwa [ed])
  have h2 : χ' u = χ x := by rw [← hx, S.χπ]
  rw [eb x (by rw [hx]), h1, ← mul_assoc, h2, kap_neg k0, one_mul]

omit [Fintype G] [Fintype Q] hn in
lemma pζ (x : G) : π (nu b c π * x) = π x := by rw [map_mul, π_nu, one_mul]

/-- The pattern in the group lies over the pattern in the quotient. -/
theorem over_nu (ho : Odd (Nat.card π.ker)) : Sys.Over Yu Yd π (fun x => nu b c π * x) :=
  Cover.over (pat S.H' S.xb' S.xc' E R hn J' h') (cov J h J' h') (fun x => by rw [map_mul, π_nu, one_mul])
    (fun _ => (mul_assoc _ _ _).symm) (fun _ => (mul_assoc _ _ _).symm) S.fib S.surj fun y => by
      convert S.odd_fib ho y

/-- **Points in two bands are good**, with the two points joined to them. -/
theorem good_triple (ho : Odd (Nat.card π.ker)) {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    {s : Q ⧸ D'} (hs : Cm (π a) (π b) (π c) D' g i s) :
    Sys.Good Yu π (fun x => nu b c π * x) (InC (π b) (π c) g i) bg (fun _ => 2) k
      {bagC (π a) (π b) (π c) D' g i neg s} := by
  intro f hf
  have hf2 : ∀ z : G, bg (π z) = bagC (π a) (π b) (π c) D' g i neg s → f ((Yu).b z) = f z := fun z hz => by
    have h1 := hf.pr z hz
    have e : (Yu).pair (fun _ => 2) z = (Yu).b z := Sys.pair_two rfl
    rwa [e] at h1
  obtain ⟨v₀, v₁, e0, e1, I0, I1, n1, n2, hall⟩ := cm_vertices S.H' S.xb' S.xc' E R hn hs
  have hsC : ¬ OnC (π a) (π b) (π c) D' g i neg s := by
    have h1 := (inner_off S.H' S.xb' S.xc' E R hn I0).1
    rwa [S.H'.aa, e0] at h1
  -- the factor at a vertex next to the curve, from the turn around the other end of the band
  have hA : ∀ (v : Q), (v : Q ⧸ D') = s → Inner (π b) (π c) g i (v * π a) → ∀ x : G, π x = v →
      f x = kap k (χ x) * f (x * b) := by
    intro v hv hI x hx
    have hI' : Inner (π b) (π c) g i (π x * π a) := by rw [hx]; exact hI
    obtain ⟨b1, b2⟩ := up_special S E R hn J h J' h' hI'
    have hbd : Bd (π a) (π b) (π c) D' g i s ((v * π a * π b * π a : Q) : Q ⧸ D') := by
      have h1 := bd_inner S.H' S.xb' S.xc' E R hn hI
      rwa [S.H'.aa, hv] at h1
    have hbg : bagC (π a) (π b) (π c) D' g i neg ((v * π a * π b * π a : Q) : Q ⧸ D') =
        bagC (π a) (π b) (π c) D' g i neg s :=
      (ReflMap.ch_iff S.H' S.I' S.xa' S.xb' S.xc' E R hsC).2 (Or.inr (Or.inl hbd))
    have hnC : ¬ Cm (π a) (π b) (π c) D' g i ((v * π a * π b * π a : Q) : Q ⧸ D') :=
      ReflMap.no_rg S.H' S.xa' S.xb' S.xc' E R hbd hs
    have hoff : ¬ OnC (π a) (π b) (π c) D' g i neg ((v * π a * π b * π a : Q) : Q ⧸ D') :=
      hbd.symm.choose_spec.off S.H' S.xb' S.xc' E R
    -- `y = xabab` is the vertex across the band, and `yb` is next to the curve
    have ey : π (x * a * b * a * b) = v * π a * π b * π a * π b := by simp only [map_mul, hx]
    have py : (π (x * a * b * a * b) : Q ⧸ D') = ((v * π a * π b * π a : Q) : Q ⧸ D') := by rw [ey, S.H'.pb]
    have Iy : Inner (π b) (π c) g i (v * π a * π b * π a * π a) := by
      rw [S.H'.aa]; exact (Inner.mul_b S.H').2 hI
    have h1 := S.one k0 hf.lk hf.tw (x := x * a * b * a * b) fun z hz m1 m2 => by
      rw [py] at hz
      have hz' : bg (π z) = bagC (π a) (π b) (π c) D' g i neg s := by
        change bagC _ _ _ _ _ _ _ (π z : Q ⧸ D') = _
        rw [hz, hbg]
      have h2 := hf2 z hz'
      rcases up_base S E R hn J h J' h' (x := z) (by rw [hz]; exact hoff) with h3 | h3 | h3
      · rwa [h3] at h2
      · refine absurd (cm_of_two S.H' S.xb' S.xc' E R hn hz Iy h3 fun h4 => m2 ?_) hnC
        rw [h4, ey, S.H'.bb]
      · refine absurd (cm_of_two S.H' S.xb' S.xc' E R hn ((S.H'.pb _).trans hz) Iy h3 fun h4 => m1 ?_) hnC
        rw [ey, ← h4, S.H'.bb]
    have cx : χ (x * a * b * a * b) = χ x := by simp [S.xa, S.xb]
    have h2 := hf2 x (by change bagC _ _ _ _ _ _ _ (π x : Q ⧸ D') = _; rw [hx, hv])
    have h3 := hf2 (x * b) (by
      change bagC _ _ _ _ _ _ _ (π (x * b) : Q ⧸ D') = _; rw [map_mul, S.H'.pb, hx, hv])
    rw [b1] at h2
    rw [b2] at h3
    rw [h2, cx, S.H.bb, h3] at h1
    exact h1
  -- the same at the other vertex of the pair along `b`
  have hA' : ∀ (v : Q), (v : Q ⧸ D') = s → Inner (π b) (π c) g i (v * π a) → ∀ x : G, π x = v ∨ π x = v * π b →
      f x = kap k (χ x) * f (x * b) := by
    intro v hv hI x hx
    rcases hx with hx | hx
    · exact hA v hv hI x hx
    · have h1 := hA v hv hI (x * b) (by rw [map_mul, hx, S.H'.bb])
      rw [S.H.bb, chi_b S.xb] at h1
      rw [h1, ← mul_assoc, mul_comm (kap k (χ x)), kap_neg k0, one_mul]
  obtain ⟨x, hx⟩ := S.surj v₀
  have hxs : (π x : Q ⧸ D') = s := by rw [hx, e0]
  obtain ⟨j₁, hj₁, hj₁'⟩ := strand S.H' S.I' S.xa' S.xb' S.xc' (e1.trans e0.symm) n1 n2
  have h1 := S.turn k0 hf.lk hf.tw (x := x) (μ := fun j => if j = j₁ then kap k (χ x) else 1) fun j hj => by
    set z := x * (c * b) ^ j * c with hz
    have ez : π z = v₀ * (π c * π b) ^ j * π c := by simp only [hz, map_mul, map_pow, hx]
    have pz : (π z : Q ⧸ D') = s := by rw [ez, pc S.H', p_pow S.H', e0]
    have cz : χ z = -χ x := by rw [hz, map_mul _ _ c, chi_pow S.xb S.xc, S.xc, mul_neg_one]
    have hj2 := hj₁' j hj
    rw [← ez] at hj2
    by_cases hjj : j = j₁
    · have h2 := hA' v₁ e1 I1 z (hj2.2 hjj)
      simp only [hjj, ite_true]
      rw [h2, cz, ← mul_assoc, mul_comm (kap k (χ x)), kap_neg k0, one_mul]
    · simp only [hjj, ite_false, one_mul]
      have h3 : π z ≠ v₁ ∧ π z ≠ v₁ * π b := not_or.1 fun h4 => hjj (hj2.1 h4)
      have h4 : π z ≠ v₀ := fun h5 => by
        have h6 := congrArg χ' h5
        rw [S.χπ, cz, ← hx, S.χπ] at h6
        rcases Int.units_eq_one_or (χ x) with h7 | h7 <;> rw [h7] at h6 <;> exact absurd h6 (by decide)
      have h5 : π z ≠ v₀ * π b := fun h5 => by
        rw [ez, ← pow_b S.H'] at h5
        have h6 : (π c * π b) ^ (j + 1) = 1 := mul_left_cancel ((mul_right_cancel h5).trans (mul_one _).symm)
        have := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h6)
        omega
      have h2 := hf2 z (by change bagC _ _ _ _ _ _ _ (π z : Q ⧸ D') = _; rw [pz])
      rcases up_base S E R hn J h J' h' (x := z) (by rw [pz]; exact hsC) with h6 | h6 | h6
      · rwa [h6] at h2
      · rcases hall _ pz h6 with h7 | h7
        exacts [absurd h7 h4, absurd h7 h3.1]
      · rcases hall _ ((S.H'.pb _).trans pz) h6 with h7 | h7
        · exact absurd (by rw [← h7, S.H'.bb]) h5
        · exact absurd (by rw [← h7, S.H'.bb]) h3.2
  rw [Finset.prod_ite_eq' (Finset.range (orderOf (π c * π b) - 1)) j₁, ite_eq_left (Finset.mem_range.2 (by omega))] at h1
  have h2 : f x = f (x * b) := mul_left_cancel₀ (kap_ne k0 _) h1
  have h3 := hA v₀ e0 I0 x hx
  rw [← h2] at h3
  have h4 : f x = 0 := by
    have h5 : (kap k (χ x) - 1) * f x = 0 := by linear_combination -h3
    exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (kap_one k1 _))
  intro y hy
  exact Sys.Lw.vanish (v := bagC (π a) (π b) (π c) D' g i neg s) (over_nu S E R hn J h J' h' ho)
    (bags S.H' S.I' S.xa' S.xb' S.xc' E R hn J' h') hf.lk hf.tw hf.out hf2
    (by rw [hxs])
    (not_inC S.H' S.xb' S.xc' E R hn fun k hk => hsC (Or.inl ⟨k, by rw [← hxs, hk]⟩)) h4 hy

end

end ThreeRefl
