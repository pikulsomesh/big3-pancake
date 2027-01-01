import ThreeLift.State

/-! No function grows by 1 under one turn around the points: a count modulo 2 (`THREE_ORDERS.md`, section 7). -/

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

variable {G M Q : Type u} [Group G] [Group M] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {φ : G →* M}
  {D₁ : Subgroup M} {χ₁ : M →* ℤˣ} {π : M →* Q} {D' : Subgroup Q} {χ' : Q →* ℤˣ} {r : Q} {n : ℕ} {g : ZMod 2 → Q}
  {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {s : ZMod 2 → M} {F : Type*} [Field F]

/-- The sum of `f` over a diagonal of a hexagon, and zero if a vertex of the diagonal is left out. -/
noncomputable def dg (b c : G) (φ : G →* M) (s : ZMod 2 → M) (i : ZMod 2 → ℕ) (f : G → F) (x : G) : F :=
  if InC (φ b) (φ c) s i (φ x) ∨ InC (φ b) (φ c) s i (φ (x * b)) then 0 else f x + f (x * b)

lemma dg_b (H : Pts a b c D) (f : G → F) (x : G) : dg b c φ s i f (x * b) = dg b c φ s i f x := by
  unfold dg
  rw [H.bb]; exact if_congr or_comm rfl (add_comm _ _)

lemma dg_out {f : G → F} {x : G} (h : InC (φ b) (φ c) s i (φ x) ∨ InC (φ b) (φ c) s i (φ (x * b))) :
    dg b c φ s i f x = 0 := ite_eq_left h

lemma dg_in {f : G → F} {x : G} (h : ¬ InC (φ b) (φ c) s i (φ x)) (h' : ¬ InC (φ b) (φ c) s i (φ (x * b))) :
    dg b c φ s i f x = f x + f (x * b) := ite_eq_right (not_or.2 ⟨h, h'⟩)

/-- A telescope in characteristic two. -/
lemma tele_two [CharP F 2] (u : ℕ → F) (N : ℕ) : ∑ j ∈ Finset.range N, (u (j + 1) + u j) = u 0 + u N := by
  have h2 : ∀ z : F, z + z = 0 := CharTwo.add_self_eq_zero
  induction N with
  | zero => simp [h2]
  | succ N ih => rw [Finset.sum_range_succ, ih]; linear_combination h2 (u N)

section
variable [Fintype G] [Fintype M] [Fintype Q] (S : Down a b c D χ φ D₁ χ₁)
  (T : Sheet (φ a) (φ b) (φ c) D₁ χ₁ π D' χ' g i s)
  (E : Fl (π (φ a)) (π (φ b)) (π (φ c)) D' χ' r n) (R : Ring (π (φ a)) (π (φ b)) (π (φ c)) D' χ' g i neg)
  (hn : ∀ k, ¬ neg k)
  (J : Invs a (a * b * a) c) (h : a * (a * b * a) * a = a * b * a * a * (a * b * a))
  (J₁ : Invs (φ a) (φ a * φ b * φ a) (φ c))
  (h₁ : φ a * (φ a * φ b * φ a) * φ a = φ a * φ b * φ a * φ a * (φ a * φ b * φ a)) [CharP F 2]
  {f : G → F}

include S T E R hn

section
variable (fb : ∀ x, ¬ Free (hexes3 J₁ h₁) (InC (φ b) (φ c) s i) (φ x) → f (base (hexes3 J h)
    (fun x => InC (φ b) (φ c) s i (φ x)) (fun x => Ends (φ b) (φ c) s i (φ x)) x) = f x)
  (fs : ∀ x, Free (hexes3 J₁ h₁) (InC (φ b) (φ c) s i) (φ x) →
    f x + (f (x * a) + (f (x * b * a * b) + (f (x * a * b) + (f (x * b * a) + f (x * b))))) = 0)
include fb

/-- The three diagonals of a hexagon with a vertex that is left out. -/
lemma hex_out {x : G} (hx : InC (φ b) (φ c) s i (φ x)) :
    dg b c φ s i f x + dg b c φ s i f (x * a * b) + dg b c φ s i f (x * b * a) = 0 := by
  have W := T.pat E R hn J₁ h₁
  rw [dg_out (Or.inl hx), zero_add]
  rcases T.split.1 hx with hA | hI
  · have hA' : Ends (φ b) (φ c) s i (φ (x * a)) := by rw [map_mul]; exact T.ends_a hA
    have q1 : ¬ InC (φ b) (φ c) s i (φ (x * b * a)) := by
      have := W.Aβ _ hA'
      rw [be J₁ h₁ T.H] at this
      simp only [← map_mul] at this
      rwa [S.H.aba, S.H.bb] at this
    have q2 : ¬ InC (φ b) (φ c) s i (φ (x * b)) := by
      have := W.Ao _ hA
      rwa [oo J₁ h₁ T.H, ← map_mul] at this
    have q3 : ¬ InC (φ b) (φ c) s i (φ (x * b * a * b)) := by
      have := W.Aβ _ hA
      rw [be J₁ h₁ T.H] at this
      simpa only [← map_mul] using this
    have e1 : (hexes3 J h).β (x * b * a) = x * a := by rw [be J h S.H, S.H.aba, S.H.bb, S.H.bb]
    have e2 : base (hexes3 J h) (fun x => InC (φ b) (φ c) s i (φ x)) (fun x => Ends (φ b) (φ c) s i (φ x))
        (x * b * a) = x * b * a * b := by
      refine (Pat.base_else (Z := hexes3 J h) (Q := fun x => InC (φ b) (φ c) s i (φ x))
        (A := fun x => Ends (φ b) (φ c) s i (φ x)) (x := x * b * a) q1 ?_ ?_ ?_).trans (oo J h S.H _)
      · rw [al, S.H.aa]; exact q2
      · rw [e1]; exact fun h4 => h4.2 hA'
      · rw [oo J h S.H]; exact fun h4 => q3 (T.split.2 (Or.inl h4))
    have h3 := fb (x * b * a) fun h4 => h4.2.2.1 (by
      rw [← (cov J h J₁ h₁).β, e1]; exact T.split.2 (Or.inl hA'))
    rw [e2] at h3
    rw [dg_out (Or.inr (by rw [S.H.bb]; exact T.split.2 (Or.inl hA'))), zero_add, dg_in q1 q3, h3]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨k1, k2⟩ := T.off E R hn hI
    have ea : φ (x * a) * φ a = φ x := by rw [map_mul, T.H.aa]
    obtain ⟨b1, b2⟩ := up_special S T E R hn J h J₁ h₁ (x := x * a) (by rw [ea]; exact hI)
    rw [S.H.aa] at b1 b2
    have q1 : ¬ InC (φ b) (φ c) s i (φ (x * a)) := fun h3 => k1 (by rw [← map_mul φ]; exact T.on E R hn h3)
    have q2 : ¬ InC (φ b) (φ c) s i (φ (x * a * b)) := fun h3 =>
      k1 (by rw [← T.pt.2 (T.H.pb _), ← map_mul φ, ← map_mul φ]; exact T.on E R hn h3)
    have q3 : ¬ InC (φ b) (φ c) s i (φ (x * b * a)) := fun h3 =>
      k2 (by rw [← map_mul φ, ← map_mul φ]; exact T.on E R hn h3)
    have q4 : ¬ InC (φ b) (φ c) s i (φ (x * b * a * b)) := fun h3 =>
      k2 (by rw [← T.pt.2 (T.H.pb _), ← map_mul φ, ← map_mul φ, ← map_mul φ]; exact T.on E R hn h3)
    have h3 := fb (x * a) fun h4 => h4.2.1 (by rw [al, ea]; exact hx)
    have h4 := fb (x * a * b) fun h4 => h4.2.2.1 (by
      rw [be J₁ h₁ T.H, map_mul, T.H.bb, ea, ← map_mul φ]
      rw [map_mul]; exact Inner.inC T.H ((Inner.mul_b T.H).2 hI))
    have b1' : base (hexes3 J h) (fun x => InC (φ b) (φ c) s i (φ x)) (fun x => Ends (φ b) (φ c) s i (φ x))
        (x * a) = x * b * a * b := b1
    have b2' : base (hexes3 J h) (fun x => InC (φ b) (φ c) s i (φ x)) (fun x => Ends (φ b) (φ c) s i (φ x))
        (x * a * b) = x * b * a := b2
    rw [b1'] at h3
    rw [b2'] at h4
    rw [dg_in q2 (by rwa [S.H.bb]), dg_in q3 q4, S.H.bb, h3, h4]
    exact CharTwo.add_self_eq_zero _

include fs

/-- **The three diagonals of each hexagon have sum zero.** -/
lemma hex_zero (x : G) : dg b c φ s i f x + dg b c φ s i f (x * a * b) + dg b c φ s i f (x * b * a) = 0 := by
  have W := T.pat E R hn J₁ h₁
  have db : ∀ x, dg b c φ s i f (x * b) = dg b c φ s i f x := dg_b S.H f
  have da : ∀ x, dg b c φ s i f (x * a) + dg b c φ s i f (x * a * a * b) + dg b c φ s i f (x * a * b * a) =
      dg b c φ s i f x + dg b c φ s i f (x * a * b) + dg b c φ s i f (x * b * a) := fun x => by
    rw [S.H.aa, db x, S.H.aba, db (x * b * a), db (x * a)]; ring
  have dbb : ∀ x, dg b c φ s i f (x * b) + dg b c φ s i f (x * b * a * b) + dg b c φ s i f (x * b * b * a) =
      dg b c φ s i f x + dg b c φ s i f (x * a * b) + dg b c φ s i f (x * b * a) := fun x => by
    rw [S.H.bb, db x, db (x * b * a), db (x * a)]; ring
  by_cases hF : Free (hexes3 J₁ h₁) (InC (φ b) (φ c) s i) (φ x)
  · have F1 := W.free_α hF
    have F2 := W.free_β hF
    have q1 : ¬ InC (φ b) (φ c) s i (φ x) := hF.1
    have q2 : ¬ InC (φ b) (φ c) s i (φ (x * b)) := by
      have := hF.2.2.2; rwa [oo J₁ h₁ T.H, ← map_mul] at this
    have q3 : ¬ InC (φ b) (φ c) s i (φ (x * a)) := by
      have := hF.2.1; rwa [al, ← map_mul] at this
    have q4 : ¬ InC (φ b) (φ c) s i (φ (x * a * b)) := by
      have := F1.2.2.2; rwa [oo J₁ h₁ T.H, al, ← map_mul, ← map_mul] at this
    have q5 : ¬ InC (φ b) (φ c) s i (φ (x * b * a * b)) := by
      have := hF.2.2.1
      rw [be J₁ h₁ T.H] at this
      simpa only [← map_mul] using this
    have q6 : ¬ InC (φ b) (φ c) s i (φ (x * b * a)) := by
      have := F2.2.2.2
      rw [oo J₁ h₁ T.H, be J₁ h₁ T.H, T.H.bb] at this
      simpa only [← map_mul] using this
    rw [dg_in q1 q2, dg_in q4 (by rwa [S.H.bb]), dg_in q6 q5, S.H.bb]
    linear_combination fs x hF
  · have h3 : InC (φ b) (φ c) s i (φ x) ∨ InC (φ b) (φ c) s i (φ (x * a)) ∨
        InC (φ b) (φ c) s i (φ (x * b * a * b)) ∨ InC (φ b) (φ c) s i (φ (x * b)) := by
      by_contra h4
      push Not at h4
      refine hF ⟨h4.1, ?_, ?_, ?_⟩
      · rw [al, ← map_mul]; exact h4.2.1
      · rw [be J₁ h₁ T.H]; simpa only [map_mul] using h4.2.2.1
      · rw [oo J₁ h₁ T.H, ← map_mul]; exact h4.2.2.2
    rcases h3 with h3 | h3 | h3 | h3
    · exact hex_out S T E R hn J h J₁ h₁ fb h3
    · rw [← da]; exact hex_out S T E R hn J h J₁ h₁ fb h3
    · rw [← dbb, ← da, ← dbb]; exact hex_out S T E R hn J h J₁ h₁ fb h3
    · rw [← dbb]; exact hex_out S T E R hn J h J₁ h₁ fb h3

end

/-- The pair at the two ends of the curve. -/
lemma end_up (fb : ∀ x, ¬ Free (hexes3 J₁ h₁) (InC (φ b) (φ c) s i) (φ x) → f (base (hexes3 J h)
    (fun x => InC (φ b) (φ c) s i (φ x)) (fun x => Ends (φ b) (φ c) s i (φ x)) x) = f x) {x : G}
    (hx : Ends (φ b) (φ c) s i (φ x)) : f (x * b) = f (x * a * b) := by
  have W := Pat.pull (cov J h J₁ h₁) (T.pat E R hn J₁ h₁)
  have h1 : Ends (φ b) (φ c) s i (φ ((hexes3 J h).o (x * b))) := by rw [oo J h S.H, S.H.bb]; exact hx
  have h2 := fb (x * b) fun h3 => h3.2.2.2 (by
    rw [oo J₁ h₁ T.H, map_mul, T.H.bb]; exact T.split.2 (Or.inl hx))
  rw [(W.base_o h1).1, be J h S.H, S.H.bb] at h2
  exact h2.symm

section
variable (fc : ∀ x, f (x * c) = f x) (f1 : ∀ x, ¬ InC (φ b) (φ c) s i (φ x) → f (nu b c φ * x) = f x + 1)

omit [Fintype G] [Fintype M] [Fintype Q] S E R hn T in
include f1 in
lemma up_pow (j : ℕ) {x : G} (hx : ¬ InC (φ b) (φ c) s i (φ x)) : f (nu b c φ ^ j * x) = f x + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, f1 _ (by rwa [map_mul, map_pow, π_nu, one_pow, one_mul]), ih]
    push_cast; ring

omit E R hn T in
include f1 in
/-- The sum over a diagonal is a function on the middle group. -/
lemma dg_fib {x y : G} (hxy : φ x = φ y) : dg b c φ s i f x = dg b c φ s i f y := by
  have h3 : ∀ x, dg b c φ s i f (nu b c φ * x) = dg b c φ s i f x := fun x => by
    have e1 : φ (nu b c φ * x) = φ x := by rw [map_mul, π_nu, one_mul]
    have e2 : φ (nu b c φ * x * b) = φ (x * b) := by rw [map_mul _ _ b, e1, map_mul]
    by_cases hx : InC (φ b) (φ c) s i (φ x) ∨ InC (φ b) (φ c) s i (φ (x * b))
    · rw [dg_out hx, dg_out (by rwa [e1, e2])]
    · obtain ⟨q1, q2⟩ := not_or.1 hx
      rw [dg_in q1 q2, dg_in (by rwa [e1]) (by rwa [e2]), f1 _ q1, mul_assoc, f1 _ q2]
      linear_combination CharTwo.add_self_eq_zero (1 : F)
  obtain ⟨j, rfl⟩ := S.fib x y hxy
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', h3]
    exact ih (by rw [hxy, Function.iterate_succ_apply', map_mul, π_nu, one_mul])

omit E R hn T in
/-- One turn at an even vertex. -/
lemma turn_nu {x : G} (hx : χ x = 1) : x * (c * b) ^ orderOf (φ c * φ b) = nu b c φ * x :=
  (conj_sign (K₀ := φ.ker) S.H S.I S.xa S.xb S.xc S.ker x).1 hx _ (φ.mem_ker.2 π_nu)

include fc f1

/-- The sum over a point off the curve. -/
lemma sum_off {x : G} (hx : χ x = 1)
    (hp : ¬ OnC (π (φ a)) (π (φ b)) (π (φ c)) D' g i neg (π (φ x) : Q ⧸ D')) :
    ∑ j ∈ Finset.range (orderOf (φ c * φ b)), dg b c φ s i f (x * (c * b) ^ (j + 1)) = 1 := by
  have hq : ∀ z : G, (φ z : M ⧸ D₁) = φ x → ¬ InC (φ b) (φ c) s i (φ z) := fun z hz h3 =>
    hp (by rw [← T.pt.2 hz]; exact T.on E R hn h3)
  have hpp : ∀ j, (φ (x * (c * b) ^ j) : M ⧸ D₁) = φ x := fun j => by
    rw [map_mul, map_pow, map_mul, p_pow T.H]
  have h3 : ∀ j ∈ Finset.range (orderOf (φ c * φ b)), dg b c φ s i f (x * (c * b) ^ (j + 1)) =
      f (x * (c * b) ^ (j + 1)) + f (x * (c * b) ^ j) := fun j _ => by
    rw [dg_in (hq _ (hpp _)) (hq _ (by rw [map_mul, T.H.pb, hpp])), pow_b S.H, fc]
  rw [Finset.sum_congr rfl h3, tele_two fun j => f (x * (c * b) ^ j), pow_zero, mul_one, turn_nu S hx,
    f1 _ (hq _ rfl)]
  linear_combination CharTwo.add_self_eq_zero (f x)

/-- The sum over a point of the curve. -/
lemma sum_on {k : ZMod 2} {x : G} (hx : χ x = 1) (hk : φ x = s k) :
    ∑ j ∈ Finset.range (orderOf (φ c * φ b)), dg b c φ s i f (x * (c * b) ^ (j + 1)) =
      f (x * (c * b) ^ (i k + 1)) + f (x * b) + 1 := by
  have t := T.turn E R hn k
  obtain ⟨N, hN⟩ : ∃ N, orderOf (φ c * φ b) = i k + 1 + N + 1 := ⟨orderOf (φ c * φ b) - i k - 2, by omega⟩
  have ep : ∀ j, φ (x * (c * b) ^ j) = s k * (φ c * φ b) ^ j := fun j => by rw [map_mul, map_pow, map_mul, hk]
  have hin : ∀ j, j ≤ i k → InC (φ b) (φ c) s i (φ (x * (c * b) ^ j)) := fun j hj => ⟨k, j, hj, Or.inl (ep j)⟩
  have hout : ∀ j, i k < j → j < orderOf (φ c * φ b) → ¬ InC (φ b) (φ c) s i (φ (x * (c * b) ^ j)) :=
    fun j h3 h4 => by rw [ep]; exact T.pow_not_inC E R hn h3 h4
  have hc : ∀ j, InC (φ b) (φ c) s i (φ (x * (c * b) ^ (j + 1) * b)) ↔ InC (φ b) (φ c) s i (φ (x * (c * b) ^ j)) :=
    fun j => by
      rw [pow_b S.H, map_mul]
      refine ⟨fun h3 => ?_, ShortChains.InC.mul_c T.H⟩
      have := ShortChains.InC.mul_c T.H h3
      rwa [cc T.H] at this
  rw [hN, Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_eq_zero fun j hj => ?_, zero_add]
  · rw [Finset.sum_congr rfl fun j hj => ?_, tele_two fun j => f (x * (c * b) ^ (i k + 1 + j))]
    · rw [← hN, turn_nu S hx, dg_out (Or.inl ?_), add_zero, add_zero]
      · have e1 : x * (c * b) ^ (i k + 1 + N) * c = nu b c φ * (x * b) := by
          rw [← pow_b S.H, ← hN, turn_nu S hx, mul_assoc]
        have h3 := fc (x * (c * b) ^ (i k + 1 + N))
        rw [e1, f1 _ (by rw [map_mul, hk]; exact T.ends_b E R hn ⟨k, Or.inl rfl⟩)] at h3
        rw [← h3, add_assoc]
      · have := hin 0 (Nat.zero_le _)
        rw [pow_zero, mul_one] at this
        rwa [map_mul, π_nu, one_mul]
    · have hj' := Finset.mem_range.1 hj
      rw [dg_in (hout _ (by omega) (by omega)) (fun h3 => hout _ (by omega) (by omega) ((hc _).1 h3)), pow_b S.H, fc]
      rfl
  · have hj' := Finset.mem_range.1 hj
    exact dg_out (Or.inr ((hc j).2 (hin j (by omega))))

end

set_option maxHeartbeats 1000000 in
/-- **No flip.** The points are even in number, the copy of the curve closes up in the middle group, and it
closes up to `u` in `G`. If `u` generates the kernel, no function that is constant on the links and on the forced pairs and
has sum zero on the free hexagons grows by 1 along `ν` off the vertices that are left out. -/
theorem no_flip (hv : Even (Nat.card (M ⧸ D₁))) (fc : ∀ x, f (x * c) = f x)
    (fb : ∀ x, ¬ Free (hexes3 J₁ h₁) (InC (φ b) (φ c) s i) (φ x) → f (base (hexes3 J h)
      (fun x => InC (φ b) (φ c) s i (φ x)) (fun x => Ends (φ b) (φ c) s i (φ x)) x) = f x)
    (fs : ∀ x, Free (hexes3 J₁ h₁) (InC (φ b) (φ c) s i) (φ x) →
      f x + (f (x * a) + (f (x * b * a * b) + (f (x * a * b) + (f (x * b * a) + f (x * b))))) = 0)
    (f1 : ∀ x, ¬ InC (φ b) (φ c) s i (φ x) → f (nu b c φ * x) = f x + 1)
    {x₀ x₁ u : G} (hx₀ : φ x₀ = s 0) (hx₁ : x₀ * (c * b) ^ (i 0 + 1) * b * a = x₁)
    (hx₂ : x₁ * (c * b) ^ (i 1 + 1) * b * a = u * x₀) (hu : φ.ker ≤ Subgroup.zpowers u) : False := by
  have h2 : ∀ z : F, z + z = 0 := CharTwo.add_self_eq_zero
  have o1 : ∀ (k : ZMod 2) (x : G), φ x = s k → φ (x * (c * b) ^ (i k + 1) * b) = ou (φ b) (φ c) s i k := fun k x hx => by
    simp only [map_mul, map_pow, hx]; rfl
  have hx₁' : φ x₁ = s 1 := by
    rw [← hx₁, map_mul, o1 0 x₀ hx₀]; exact T.next 0
  have sg : ∀ k, χ₁ (s k) = 1 := fun k => by rw [← T.χπ, T.lift, R.sign]
  have c0 : χ x₀ = 1 := by rw [← S.χπ, hx₀, sg]
  have c1 : χ x₁ = 1 := by rw [← S.χπ, hx₁', sg]
  have hu1 : φ u = 1 := by
    have h3 := congrArg φ hx₂
    rw [map_mul, o1 1 x₁ hx₁', map_mul, hx₀] at h3
    have h4 : s 0 = φ u * s 0 := (T.next 1).symm.trans h3
    exact (mul_eq_right.1 h4.symm)
  -- the function on the middle group
  let σ : M → G := Function.surjInv S.surj
  have hσ : ∀ y, φ (σ y) = y := Function.surjInv_eq S.surj
  let H : M → F := fun y => dg b c φ s i f (σ y)
  have hH : ∀ x, H (φ x) = dg b c φ s i f x := fun x => dg_fib S f1 (hσ _)
  let A : Finset M := Finset.univ.filter fun y => χ₁ y = 1
  have hA : ∀ y, y ∈ A ↔ χ₁ y = 1 := fun y => by simp [A]
  -- the sum by hexagons
  have e1 : ∑ y ∈ A, H y = 0 := by
    have h3 : ∀ w : M, χ₁ w = 1 → ∑ y ∈ A, H (y * w) = ∑ y ∈ A, H y := fun w hw =>
      Finset.sum_equiv (Equiv.mulRight w) (fun y => by simp [hA, hw]) fun y _ => rfl
    have h4 : ∑ y ∈ A, (H y + H (y * (φ a * φ b)) + H (y * (φ b * φ a))) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      obtain ⟨x, rfl⟩ := S.surj y
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hH, hH, hH]
      exact hex_zero S T E R hn J h J₁ h₁ fb fs x
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3 _ (by rw [map_mul, T.xa, T.xb]; decide),
      h3 _ (by rw [map_mul, T.xa, T.xb]; decide), h2, zero_add] at h4
    exact h4
  -- the sum over one point
  have e2 : ∀ x : G, χ x = 1 → ∑ y ∈ A.filter (fun y : M => (y : M ⧸ D₁) = φ x), H y =
      ∑ j ∈ Finset.range (orderOf (φ c * φ b)), dg b c φ s i f (x * (c * b) ^ (j + 1)) := by
    intro x hx
    have M0 : 0 < orderOf (φ c * φ b) := orderOf_pos _
    have hset : (A.filter fun y : M => (y : M ⧸ D₁) = φ x) =
        (Finset.range (orderOf (φ c * φ b))).image fun j => φ (x * (c * b) ^ (j + 1)) := by
      ext y
      have ep : ∀ j, φ (x * (c * b) ^ j) = φ x * (φ c * φ b) ^ j := fun j => by rw [map_mul, map_pow, map_mul]
      simp only [Finset.mem_filter, hA, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨j, hj, rfl | rfl⟩ := mem_coset T.H h4
        · cases j with
          | zero => exact ⟨orderOf (φ c * φ b) - 1, by omega, by
              rw [ep, Nat.sub_add_cancel M0, pow_orderOf_eq_one, pow_zero]⟩
          | succ j => exact ⟨j, by omega, ep _⟩
        · rw [map_mul _ _ (φ c), chi_pow T.xb T.xc, S.χπ, hx, T.xc] at h3
          exact absurd h3 (by decide)
      · rintro ⟨j, hj, rfl⟩
        rw [ep, chi_pow T.xb T.xc, S.χπ, p_pow T.H]
        exact ⟨hx, rfl⟩
    rw [hset, Finset.sum_image fun j hj j' hj' h3 => ?_]
    · exact Finset.sum_congr rfl fun j _ => hH _
    · simp only [map_mul φ x, map_pow, map_mul φ c] at h3
      have h4 : φ x * (φ c * φ b) * (φ c * φ b) ^ j = φ x * (φ c * φ b) * (φ c * φ b) ^ j' := by
        rw [mul_assoc (φ x) (φ c * φ b), mul_assoc (φ x) (φ c * φ b), ← pow_succ', ← pow_succ']; exact h3
      exact pow_inj (b := φ b) (c := φ c) (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') h4
  -- the two points of the curve
  have hne : (s 0 : M ⧸ D₁) ≠ s 1 := fun h3 => by
    have h4 := T.pt.2 h3
    rw [T.lift, T.lift] at h4
    exact absurd (R.inj _ _ h4) (by decide)
  have e3 : ∀ p : M ⧸ D₁, p ≠ s 0 ∧ p ≠ s 1 → ∑ y ∈ A.filter (fun y : M => (y : M ⧸ D₁) = p), H y + 1 = 0 := by
    rintro p ⟨p0, p1⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x : G, χ x = 1 ∧ (φ x : M ⧸ D₁) = p := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨x, rfl⟩ := S.surj y
      rcases Int.units_eq_one_or (χ x) with h3 | h3
      · exact ⟨x, h3, rfl⟩
      · exact ⟨x * c, by rw [map_mul, h3, S.xc]; decide, by rw [map_mul, pc T.H]⟩
    rw [e2 x hx, sum_off S T E R hn fc f1 hx fun h3 => ?_, h2]
    obtain ⟨k, hk⟩ := h3.resolve_right fun ⟨k, hk, _⟩ => hn k hk
    rw [← T.lift, T.pt] at hk
    rcases t2 0 k with rfl | rfl
    exacts [p0 hk, p1 hk]
  have e4 : ∑ p : M ⧸ D₁, (∑ y ∈ A.filter (fun y : M => (y : M ⧸ D₁) = p), H y + 1) =
      (∑ y ∈ A.filter (fun y : M => (y : M ⧸ D₁) = s 0), H y + 1) + (∑ y ∈ A.filter (fun y : M => (y : M ⧸ D₁) = s 1), H y + 1) :=
    Finset.sum_eq_add _ _ hne (fun p _ hp => e3 p hp) (fun h3 => absurd (Finset.mem_univ _) h3)
      fun h3 => absurd (Finset.mem_univ _) h3
  have e6 : ∑ p : M ⧸ D₁, ∑ y ∈ A.filter (fun y : M => (y : M ⧸ D₁) = p), H y = ∑ y ∈ A, H y := by
    convert Finset.sum_fiberwise A (fun y : M => (y : M ⧸ D₁)) H
  rw [Finset.sum_add_distrib, e6, e1, zero_add, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, ← hx₀, ← hx₁', e2 _ c0, e2 _ c1,
    sum_on S T E R hn fc f1 c0 hx₀, sum_on S T E R hn fc f1 c1 hx₁'] at e4
  have e5 : ((Nat.card (M ⧸ D₁) : ℕ) : F) = 0 := by
    obtain ⟨k, hk⟩ := hv
    rw [hk]; push_cast; exact h2 _
  -- the two ends of the curve
  have hend : ∀ (k : ZMod 2) (x : G), φ x = s k →
      f (x * (c * b) ^ (i k + 1)) = f (x * (c * b) ^ (i k + 1) * b * a * b) := fun k x hx => by
    have h3 := end_up S T E R hn J h J₁ h₁ fb (x := x * (c * b) ^ (i k + 1) * b) ⟨k, Or.inr (o1 k x hx)⟩
    rwa [S.H.bb] at h3
  obtain ⟨j, hj⟩ := S.nu_gen hu1
  have hb0 : ¬ InC (φ b) (φ c) s i (φ (x₀ * b)) := by
    rw [map_mul, hx₀]; exact T.ends_b E R hn ⟨0, Or.inl rfl⟩
  rw [hend 0 x₀ hx₀, hx₁, hend 1 x₁ hx₁', hx₂, hj, mul_assoc, up_pow f1 j hb0, e5] at e4
  have hj0 : (j : F) = 0 := by linear_combination -e4 - h2 (f (x₀ * b)) - h2 (f (x₁ * b)) - 2 * h2 (1 : F)
  -- so `ν` itself does not move `f`
  obtain ⟨l, hl⟩ := mem_powers_iff_mem_zpowers.2 (hu (φ.mem_ker.2 (π_nu (b := b) (c := c) (π := φ))))
  have h3 := f1 _ hb0
  have h4 : nu b c φ = nu b c φ ^ (j * l) := by
    have h5 : u ^ l = nu b c φ := hl
    rw [pow_mul, ← hj, h5]
  rw [h4, up_pow f1 _ hb0] at h3
  push_cast at h3
  rw [hj0, zero_mul] at h3
  exact one_ne_zero (add_left_cancel h3).symm

end

end ThreeRefl
