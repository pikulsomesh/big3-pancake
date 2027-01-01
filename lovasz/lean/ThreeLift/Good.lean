import ThreeLift.SheetHex

/-! Points in no band and points in two bands are good; the factor across one cut (`THREE_ORDERS.md`, section 7).
`φ` divides out some of the rotations of the overlap, and `π` the others. The pattern is that of one copy of the curve in
the middle group, pulled back. -/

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

omit S in
lemma nu_card [Finite G] (x : G) : (fun x => nu b c π * x)^[Nat.card π.ker] x = x := by
  have h1 : (⟨nu b c π, π.mem_ker.2 π_nu⟩ : π.ker) ^ Nat.card π.ker = 1 := pow_card_eq_one'
  rw [iter_mul, show nu b c π ^ Nat.card π.ker = 1 from congrArg Subtype.val h1, one_mul]

end

variable {M : Type u} [Group M] {φ : G →* M} {D₁ : Subgroup M} {χ₁ : M →* ℤˣ} {π : M →* Q} {s : ZMod 2 → M}

section
variable [Fintype G] [Fintype M] [Fintype Q] (S : Down a b c D χ φ D₁ χ₁)
  (T : Sheet (φ a) (φ b) (φ c) D₁ χ₁ π D' χ' g i s)
  (E : Fl (π (φ a)) (π (φ b)) (π (φ c)) D' χ' r n) (R : Ring (π (φ a)) (π (φ b)) (π (φ c)) D' χ' g i neg)
  (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J₁ : Invs (φ a) (φ a * φ b * φ a) (φ c))
  (h₁ : φ a * (φ a * φ b * φ a) * φ a = φ a * φ b * φ a * φ a * (φ a * φ b * φ a))

set_option quotPrecheck false in
/-- the pattern in the middle group -/
local notation "Yd" => (Sheet.pat T E R hn J₁ h₁).sys
set_option quotPrecheck false in
/-- the pattern in the group -/
local notation "Yu" => (Pat.pull (cov J h J₁ h₁) (Sheet.pat T E R hn J₁ h₁)).sys
set_option quotPrecheck false in
/-- the bag of a point -/
local notation "bC" => bagC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg
set_option quotPrecheck false in
/-- the bag of an element of the middle group -/
local notation "bg" => (fun x : M => bagC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (π x : Q ⧸ D'))

include S T E R hn

omit [Fintype G] in
/-- The pairs over points off the curve. -/
lemma up_base {x : G} (hx : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (π (φ x) : Q ⧸ D')) :
    (Yu).b x = x * b ∨ Inner (φ b) (φ c) s i (φ x * φ a) ∨ Inner (φ b) (φ c) s i (φ x * φ b * φ a) := by
  have hQ : ¬ InC (φ b) (φ c) s i (φ x) := fun h1 => hx (T.on E R hn h1)
  rcases (Pat.pull (cov J h J₁ h₁) (T.pat E R hn J₁ h₁)).base_cases hQ (fun h3 => by
    rw [oo J h S.H, map_mul] at h3
    exact hx (by rw [← T.pt.2 (T.H.pb (φ x))]; exact T.on E R hn (T.split.2 (Or.inl h3)))) with
    h1 | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · left; exact h1.trans (oo J h S.H x)
  · right; left
    rw [al, map_mul] at h1 h2
    exact (T.split.1 h1).resolve_left h2
  · right; right
    rw [be J h S.H] at h1 h2
    simp only [map_mul] at h1 h2
    exact (Inner.mul_b T.H).1 ((T.split.1 h1).resolve_left h2)

omit [Fintype G] in
/-- The pairs over a band. -/
lemma up_special {x : G} (hx : Inner (φ b) (φ c) s i (φ x * φ a)) :
    (Yu).b x = x * a * b * a * b ∧ (Yu).b (x * b) = x * a * b * a := by
  obtain ⟨h1, h2⟩ := T.off E R hn hx
  rw [T.H.aa] at h1
  rw [T.pt.2 (T.H.paba (φ x))] at h2
  have q1 : ¬ InC (φ b) (φ c) s i (φ x) := fun h3 => h1 (T.on E R hn h3)
  have q2 : ¬ InC (φ b) (φ c) s i (φ (x * b)) := fun h3 =>
    h1 (by rw [← T.pt.2 (T.H.pb (φ x)), ← map_mul φ]; exact T.on E R hn h3)
  have q3 : ¬ InC (φ b) (φ c) s i (φ (x * b * a)) := fun h3 =>
    h2 (by rw [← map_mul φ, ← map_mul φ]; exact T.on E R hn h3)
  have e : x * b * b * a * b = x * a * b := by rw [S.H.bb]
  constructor
  · refine (Pat.base_α (Z := hexes3 J h) (Q := fun x => InC (φ b) (φ c) s i (φ x))
      (A := fun x => Ends (φ b) (φ c) s i (φ x)) (x := x) q1 ?_).trans ?_
    · rw [al, map_mul]; exact Inner.inC T.H hx
    · rw [be J h S.H]; rfl
  · refine (Pat.base_β (Z := hexes3 J h) (Q := fun x => InC (φ b) (φ c) s i (φ x))
      (A := fun x => Ends (φ b) (φ c) s i (φ x)) (x := x * b) q2 q3 ?_ ?_).trans ?_
    · rw [be J h S.H, e, map_mul, map_mul]; exact Inner.inC T.H ((Inner.mul_b T.H).2 hx)
    · rw [be J h S.H, e, map_mul, map_mul]
      exact T.nends E R hn ((Inner.mul_b T.H).2 hx)
    · rw [be J h S.H, e]; rfl

omit [Fintype G] in
/-- At a point in no band all pairs are along `b`. -/
lemma up_plain {p : Q ⧸ D'} (hp : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg p)
    (hb : ∀ q, ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i p q) {z : G} (hz : (π (φ z) : Q ⧸ D') = p) :
    (Yu).b z = z * b := by
  rcases up_base S T E R hn J h J₁ h₁ (x := z) (by rw [hz]; exact hp) with h2 | h2 | h2
  · exact h2
  · have h3 := T.bd E R hn h2
    rw [hz] at h3; exact absurd h3 (hb _)
  · have h3 := T.bd E R hn h2
    rw [T.pt.2 (T.H.pb (φ z)), hz] at h3; exact absurd h3 (hb _)

/-- **Points in no band are good.** -/
theorem good_single {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1) {p : Q ⧸ D'}
    (hp : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg p)
    (hb : ∀ q, ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i p q) :
    Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg (fun _ => 2) k {bC p} := by
  intro f hf x hx
  have hx' : (π (φ x) : Q ⧸ D') = p := bag_single T.H' T.I' T.xa' T.xb' T.xc' E R hn hp hb hx
  have hfb : ∀ z : G, (π (φ z) : Q ⧸ D') = p → f (z * b) = f z := by
    intro z hz
    have h1 := hf.pr z (show bC (π (φ z) : Q ⧸ D') = _ by rw [hz])
    have e : (Yu).pair (fun _ => 2) z = (Yu).b z := Sys.pair_two rfl
    rwa [e, up_plain S T E R hn J h J₁ h₁ hp hb hz] at h1
  have h1 := S.one k0 hf.lk hf.tw (x := x) fun z hz _ _ => hfb z ((T.pt.2 hz).trans hx')
  rw [hfb x hx'] at h1
  have h2 : (kap k (χ x) - 1) * f x = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (kap_one k1 _))

/-- **The factor across one cut** at a point in no band. -/
theorem cut_single {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) {u : M}
    (hp : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (π u : Q ⧸ D'))
    (hb : ∀ q, ¬ Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i (π u : Q ⧸ D') q)
    {f : G → F} (fc : ∀ x, f ((Yu).τ x) = f x) (ft : ∀ x, f (nu b c φ * x) = k * f x)
    (fb : ∀ x, bg (φ x) = bg u → φ x ≠ u → φ x ≠ (Yd).b u → f ((Yu).b x) = f x) {x : G} (hx : φ x = u) :
    f ((Yu).b x) = kap k (-χ₁ u) * f x := by
  have eb : ∀ z : G, (π (φ z) : Q ⧸ D') = π u → (Yu).b z = z * b := fun z hz =>
    up_plain S T E R hn J h J₁ h₁ hp hb hz
  have ed : (Yd).b u = u * φ b := by
    have h2 := eb x (by rw [hx])
    have h3 := base_pull (cov J h J₁ h₁) (Q := InC (φ b) (φ c) s i) (A := Ends (φ b) (φ c) s i) x
    have h4 : φ ((Yu).b x) = (Yd).b (φ x) := h3
    rw [h2, hx, map_mul, hx] at h4
    exact h4.symm
  have h1 := S.one k0 fc ft (x := x) fun z hz n1 n2 => by
    rw [hx] at hz n1 n2
    rw [← eb z (T.pt.2 hz)]
    exact fb z (by change bagC _ _ _ _ _ _ _ _ = bagC _ _ _ _ _ _ _ _; rw [T.pt.2 hz]) n1 (by rwa [ed])
  have h2 : χ₁ u = χ x := by rw [← hx, S.χπ]
  rw [eb x (by rw [hx]), h1, ← mul_assoc, h2, kap_neg k0, one_mul]

/-- The pattern in the group lies over the pattern in the middle group. -/
theorem over_nu : Sys.Over Yu Yd φ (fun x => nu b c φ * x) :=
  Cover.over (T.pat E R hn J₁ h₁) (cov J h J₁ h₁) (fun x => by rw [map_mul, π_nu, one_mul])
    (fun _ => (mul_assoc _ _ _).symm) (fun _ => (mul_assoc _ _ _).symm) S.fib S.surj

/-- **Points in two bands are good**, with the two points joined to them. -/
theorem good_triple {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1)
    {p : Q ⧸ D'} (hs : Cm (π (φ a)) (π (φ b)) (π (φ c)) D' g i p) :
    Sys.Good Yu φ (fun x => nu b c φ * x) (InC (φ b) (φ c) s i) bg (fun _ => 2) k {bC p} := by
  intro f hf
  have hf2 : ∀ z : G, bg (φ z) = bC p → f ((Yu).b z) = f z := fun z hz => by
    have h1 := hf.pr z hz
    have e : (Yu).pair (fun _ => 2) z = (Yu).b z := Sys.pair_two rfl
    rwa [e] at h1
  obtain ⟨v₀, v₁, e0, e1, I0, I1, n1, n2, hall⟩ := T.cm_vertices E R hn hs
  have hsC : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg p := by
    have h1 := (T.off E R hn I0).1
    rwa [T.H.aa, e0] at h1
  -- the factor at a vertex next to the curve, from the turn around the other end of the band
  have hA : ∀ (v : M), (π v : Q ⧸ D') = p → Inner (φ b) (φ c) s i (v * φ a) → ∀ x : G, φ x = v →
      f x = kap k (χ x) * f (x * b) := by
    intro v hv hI x hx
    have hI' : Inner (φ b) (φ c) s i (φ x * φ a) := by rw [hx]; exact hI
    obtain ⟨b1, b2⟩ := up_special S T E R hn J h J₁ h₁ hI'
    have hbd : Bd (π (φ a)) (π (φ b)) (π (φ c)) D' g i p (π (v * φ a * φ b * φ a) : Q ⧸ D') := by
      have h1 := T.bd E R hn hI
      rw [hv] at h1
      simpa only [map_mul] using h1
    have hbg : bC (π (v * φ a * φ b * φ a) : Q ⧸ D') = bC p :=
      (ReflMap.ch_iff T.H' T.I' T.xa' T.xb' T.xc' E R hsC).2 (Or.inr (Or.inl hbd))
    have hnC : ¬ Cm (π (φ a)) (π (φ b)) (π (φ c)) D' g i (π (v * φ a * φ b * φ a) : Q ⧸ D') :=
      ReflMap.no_rg T.H' T.xa' T.xb' T.xc' E R hbd hs
    have hoff : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (π (v * φ a * φ b * φ a) : Q ⧸ D') :=
      hbd.symm.choose_spec.off T.H' T.xb' T.xc' E R
    -- `y = xabab` is the vertex across the band, and `yb` is next to the curve
    have ey : φ (x * a * b * a * b) = v * φ a * φ b * φ a * φ b := by simp only [map_mul, hx]
    have py : (φ (x * a * b * a * b) : M ⧸ D₁) = ((v * φ a * φ b * φ a : M) : M ⧸ D₁) := by rw [ey, T.H.pb]
    have Iy : Inner (φ b) (φ c) s i (v * φ a * φ b * φ a * φ a) := by
      rw [T.H.aa]; exact (Inner.mul_b T.H).2 hI
    have h1 := S.one k0 hf.lk hf.tw (x := x * a * b * a * b) fun z hz m1 m2 => by
      rw [py] at hz
      have hz2 := T.pt.2 hz
      have hz' : bg (φ z) = bC p := by
        change bagC _ _ _ _ _ _ _ (π (φ z) : Q ⧸ D') = _
        rw [hz2, hbg]
      have h2 := hf2 z hz'
      rcases up_base S T E R hn J h J₁ h₁ (x := z) (by rw [hz2]; exact hoff) with h3 | h3 | h3
      · rwa [h3] at h2
      · refine absurd (T.cm_of_two E R hn hz Iy h3 fun h4 => m2 ?_) hnC
        rw [h4, ey, T.H.bb]
      · refine absurd (T.cm_of_two E R hn ((T.H.pb _).trans hz) Iy h3 fun h4 => m1 ?_) hnC
        rw [ey, ← h4, T.H.bb]
    have cx : χ (x * a * b * a * b) = χ x := by simp [S.xa, S.xb]
    have h2 := hf2 x (by change bagC _ _ _ _ _ _ _ (π (φ x) : Q ⧸ D') = _; rw [hx, hv])
    have h3 := hf2 (x * b) (by
      change bagC _ _ _ _ _ _ _ (π (φ (x * b)) : Q ⧸ D') = _; rw [map_mul φ, T.pt.2 (T.H.pb (φ x)), hx, hv])
    rw [b1] at h2
    rw [b2] at h3
    rw [h2, cx, S.H.bb, h3] at h1
    exact h1
  -- the same at the other vertex of the pair along `b`
  have hA' : ∀ (v : M), (π v : Q ⧸ D') = p → Inner (φ b) (φ c) s i (v * φ a) → ∀ x : G, φ x = v ∨ φ x = v * φ b →
      f x = kap k (χ x) * f (x * b) := by
    intro v hv hI x hx
    rcases hx with hx | hx
    · exact hA v hv hI x hx
    · have h1 := hA v hv hI (x * b) (by rw [map_mul, hx, T.H.bb])
      rw [S.H.bb, chi_b S.xb] at h1
      rw [h1, ← mul_assoc, mul_comm (kap k (χ x)), kap_neg k0, one_mul]
  obtain ⟨x, hx⟩ := S.surj v₀
  have hxs : (π (φ x) : Q ⧸ D') = p := by rw [hx, e0]
  obtain ⟨j₁, hj₁, hj₁'⟩ := strand T.H T.I T.xa T.xb T.xc (T.pt.1 (e1.trans e0.symm)) n1 n2
  have h1 := S.turn k0 hf.lk hf.tw (x := x) (μ := fun j => if j = j₁ then kap k (χ x) else 1) fun j hj => by
    set z := x * (c * b) ^ j * c with hz
    have ez : φ z = v₀ * (φ c * φ b) ^ j * φ c := by simp only [hz, map_mul, map_pow, hx]
    have pz : (π (φ z) : Q ⧸ D') = p := by rw [← e0]; exact T.pt.2 (by rw [ez, pc T.H, p_pow T.H])
    have cz : χ z = -χ x := by rw [hz, map_mul _ _ c, chi_pow S.xb S.xc, S.xc, mul_neg_one]
    have hj2 := hj₁' j hj
    rw [← ez] at hj2
    by_cases hjj : j = j₁
    · have h2 := hA' v₁ e1 I1 z (hj2.2 hjj)
      simp only [hjj, ite_true]
      rw [h2, cz, ← mul_assoc, mul_comm (kap k (χ x)), kap_neg k0, one_mul]
    · simp only [hjj, ite_false, one_mul]
      have h3 : φ z ≠ v₁ ∧ φ z ≠ v₁ * φ b := not_or.1 fun h4 => hjj (hj2.1 h4)
      have h4 : φ z ≠ v₀ := fun h5 => by
        have h6 := congrArg χ₁ h5
        rw [S.χπ, cz, ← hx, S.χπ] at h6
        rcases Int.units_eq_one_or (χ x) with h7 | h7 <;> rw [h7] at h6 <;> exact absurd h6 (by decide)
      have h5 : φ z ≠ v₀ * φ b := fun h5 => by
        rw [ez, ← pow_b T.H] at h5
        have h6 : (φ c * φ b) ^ (j + 1) = 1 := mul_left_cancel ((mul_right_cancel h5).trans (mul_one _).symm)
        have := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h6)
        omega
      have h2 := hf2 z (by change bagC _ _ _ _ _ _ _ (π (φ z) : Q ⧸ D') = _; rw [pz])
      rcases up_base S T E R hn J h J₁ h₁ (x := z) (by rw [pz]; exact hsC) with h6 | h6 | h6
      · rwa [h6] at h2
      · rcases hall _ pz h6 with h7 | h7
        exacts [absurd h7 h4, absurd h7 h3.1]
      · rcases hall _ ((T.pt.2 (T.H.pb _)).trans pz) h6 with h7 | h7
        · exact absurd (by rw [← h7, T.H.bb]) h5
        · exact absurd (by rw [← h7, T.H.bb]) h3.2
  rw [Finset.prod_ite_eq' (Finset.range (orderOf (φ c * φ b) - 1)) j₁, ite_eq_left (Finset.mem_range.2 (by omega))] at h1
  have h2 : f x = f (x * b) := mul_left_cancel₀ (kap_ne k0 _) h1
  have h3 := hA v₀ e0 I0 x hx
  rw [← h2] at h3
  have h4 : f x = 0 := by
    have h5 : (kap k (χ x) - 1) * f x = 0 := by linear_combination -h3
    exact (mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (kap_one k1 _))
  intro y hy
  exact Sys.Lw.vanish (v := bC p) (over_nu S T E R hn J h J₁ h₁)
    (T.bags E R hn J₁ h₁) hf.lk hf.tw hf.out hf2
    (by rw [hxs]) (fun h5 => hsC (by rw [← hxs]; exact T.on E R hn h5)) h4 hy

end

end ThreeRefl
