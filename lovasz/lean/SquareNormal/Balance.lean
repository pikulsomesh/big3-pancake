import SquareNormal.Signed
import SquareNormal.PowerOfTwo

/-! If `c` commutes with `t = (a * b) ^ 2`, there is a Hamilton cycle, except perhaps if the number of lines is
odd and `a * c * b * c * a` lies in `⟨b, c, t⟩`. The Cayley graph need not be bipartite. Here the case with at
least two lines: we find a spanning tree of lines with a balanced sum of signs. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- `c` commutes with `t`, and the order of `t` is at least 3. -/
structure Cen (a b c : G) : Prop where
  ct : c * (a * b * a * b) * c⁻¹ = a * b * a * b
  o3 : 3 ≤ orderOf (a * b * a * b)

/-- `g` is a power of `b * c` times a power of `t`. -/
def Rt (a b c g : G) : Prop := ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers (a * b * a * b), g = (b * c) ^ m * z

/-- A sign on every line. -/
noncomputable def o₀ (a b c u : G) : ℤ := if Rt a b c ((u : Line a b c).out⁻¹ * u) then 1 else -1

/-- The sign that tells whether `u` commutes with `t`. -/
noncomputable def e₀ (a b u : G) : ℤ := if u * (a * b * a * b) * u⁻¹ = a * b * a * b then 1 else -1

/-- The sign of an end of an `ab`-cycle. -/
noncomputable def s₀ (a b c u : G) : ℤ := o₀ a b c u * e₀ a b u

namespace Setup
variable {a b c : G} (H : Setup a b c) (X : Cen a b c)
include H X

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma ne_inv : t ≠ t⁻¹ := by
  intro h
  have h1 : t ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [h]; exact mul_inv_cancel _
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h1)
  have := X.o3
  omega

/-- Every conjugate of `t` is `t` or its inverse. -/
lemma conj_or (y : G) : y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹ := by
  have : y ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top y
  have key : ∀ s ∈ ({a, b, c} : Set G), ∀ y, (y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹) →
      (y * s * t * (y * s)⁻¹ = t ∨ y * s * t * (y * s)⁻¹ = t⁻¹) := by
    intro s hs y hy
    have e : y * s * t * (y * s)⁻¹ = y * (s * t * s⁻¹) * y⁻¹ := by group
    have e' : y * t⁻¹ * y⁻¹ = (y * t * y⁻¹)⁻¹ := by group
    rw [e]
    rcases hs with h | h | h <;> rw [h]
    · rw [H.ata, e']
      rcases hy with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
    · rw [H.btb, e']
      rcases hy with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
    · rw [X.ct]; exact hy
  induction this using Subgroup.closure_induction_right with
  | one => left; simp
  | mul_right x _ s hs ih => exact key s hs x ih
  | mul_inv_cancel x _ s hs ih =>
    have : s⁻¹ = s := by rcases hs with rfl | rfl | rfl; exacts [H.ai, H.bi, H.ci]
    rw [this]; exact key s hs x ih

lemma e_flip (u : G) {s : G} (hs : s * t * s⁻¹ = t⁻¹) : e₀ a b (u * s) = - e₀ a b u := by
  have e : u * s * t * (u * s)⁻¹ = (u * t * u⁻¹)⁻¹ := by
    calc u * s * t * (u * s)⁻¹ = u * (s * t * s⁻¹) * u⁻¹ := by group
      _ = _ := by rw [hs]; group
  unfold e₀
  rw [e]
  have h1 := H.ne_inv X
  rcases H.conj_or X u with h | h <;> rw [h]
  · rw [ite_eq_right h1.symm, ite_eq_left rfl]
  · rw [inv_inv, ite_eq_left rfl, ite_eq_right h1.symm, neg_neg]

lemma e_keep (u : G) {s : G} (hs : s * t * s⁻¹ = t) : e₀ a b (u * s) = e₀ a b u := by
  have e : u * s * t * (u * s)⁻¹ = u * t * u⁻¹ := by
    calc u * s * t * (u * s)⁻¹ = u * (s * t * s⁻¹) * u⁻¹ := by group
      _ = _ := by rw [hs]
  unfold e₀; rw [e]

lemma e_left (u : G) : e₀ a b (c * u) = e₀ a b u := by
  have e : c * u * t * (c * u)⁻¹ = c * (u * t * u⁻¹) * c⁻¹ := by group
  have h2 : c * t⁻¹ * c⁻¹ = t⁻¹ := by
    calc c * t⁻¹ * c⁻¹ = (c * t * c⁻¹)⁻¹ := by group
      _ = _ := by rw [X.ct]
  unfold e₀
  rw [e]
  rcases H.conj_or X u with h | h <;> rw [h]
  · rw [X.ct]
  · rw [h2]

lemma e_pm (u : G) : e₀ a b u = 1 ∨ e₀ a b u = -1 := by unfold e₀; split_ifs <;> simp

lemma o_pm (u : G) : o₀ a b c u = 1 ∨ o₀ a b c u = -1 := by unfold o₀; split_ifs <;> simp

/-- Exactly one of `d` and `b * d` is a rotation. -/
lemma rt_xor {d : G} (hd : d ∈ D a b c) : Rt a b c d ↔ ¬ Rt a b c (b * d) := by
  constructor
  · rintro ⟨m, z, hz, e⟩ ⟨m', z', hz', e'⟩
    obtain ⟨w, hw, e2⟩ := H.z_swap (Subgroup.mul_mem _ hz' (Subgroup.inv_mem _ hz)) (ρ ^ (-m))
    refine H.ρ_ne_b (m' - m) (Subgroup.inv_mem _ hw) ?_
    have h1 : b = ρ ^ m' * (z' * z⁻¹) * ρ ^ (-m) := by
      rw [e] at e'
      calc b = b * (ρ ^ m * z) * z⁻¹ * ρ ^ (-m) := by rw [zpow_neg]; group
        _ = _ := by rw [e']; group
    rw [mul_assoc, e2, ← mul_assoc, ← zpow_add, ← sub_eq_add_neg] at h1
    rw [eq_mul_inv_iff_mul_eq]; exact h1.symm
  · intro h
    obtain ⟨m, z, hz, e | e⟩ := H.D_form hd
    · exact ⟨m, z, hz, e⟩
    · refine absurd ⟨m, z, hz, ?_⟩ h
      rw [e, ← mul_assoc, ← mul_assoc, H.bb, one_mul]

lemma rt_b {d : G} (hd : d ∈ D a b c) : Rt a b c (d * b) ↔ ¬ Rt a b c d := by
  have key : ∀ d ∈ D a b c, Rt a b c d → Rt a b c (b * (d * b)) := by
    rintro d - ⟨m, z, hz, e⟩
    obtain ⟨w, hw, e2⟩ := H.z_swap hz b
    refine ⟨-m, w, hw, ?_⟩
    have hbρ : b * ρ * b⁻¹ = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.bb, one_mul]
    have h3 : b * ρ ^ m * b = ρ ^ (-m) := by
      have : b * ρ ^ m * b⁻¹ = ρ ^ (-m) := by rw [← conj_zpow, hbρ, inv_zpow, zpow_neg]
      rwa [H.bi] at this
    rw [e, mul_assoc (ρ ^ m), e2, ← h3]; simp only [mul_assoc]
  constructor
  · intro h1 h2
    have := key d hd h2
    exact (H.rt_xor X (Subgroup.mul_mem _ hd H.bD)).1 h1 this
  · intro h
    have h1 : Rt a b c (b * d) := by
      by_contra h2; exact h ((H.rt_xor X hd).2 h2)
    have := key _ (Subgroup.mul_mem _ H.bD hd) h1
    rwa [← mul_assoc, ← mul_assoc, H.bb, one_mul] at this

lemma rt_c {d : G} (hd : d ∈ D a b c) : Rt a b c (d * c) ↔ ¬ Rt a b c d := by
  have key : ∀ d, Rt a b c d → Rt a b c (b * (d * c)) := by
    rintro d ⟨m, z, hz, e⟩
    obtain ⟨w, hw, e2⟩ := H.z_swap hz c
    refine ⟨-m + 1, w, hw, ?_⟩
    have hbρ : b * ρ * b⁻¹ = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.bb, one_mul]
    have h3 : b * ρ ^ m * b = ρ ^ (-m) := by
      have : b * ρ ^ m * b⁻¹ = ρ ^ (-m) := by rw [← conj_zpow, hbρ, inv_zpow, zpow_neg]
      rwa [H.bi] at this
    rw [e, mul_assoc (ρ ^ m), e2, zpow_add, zpow_one, ← h3]
    simp only [mul_assoc]
    rw [← mul_assoc b b, H.bb, one_mul]
  constructor
  · intro h1 h2
    exact (H.rt_xor X (Subgroup.mul_mem _ hd H.cD)).1 h1 (key d h2)
  · intro h
    have h1 : Rt a b c (b * d) := by
      by_contra h2; exact h ((H.rt_xor X hd).2 h2)
    have := key _ h1
    rwa [← mul_assoc, ← mul_assoc, H.bb, one_mul] at this

lemma rt_t (d : G) : Rt a b c (d * t) ↔ Rt a b c d := by
  constructor
  · rintro ⟨m, z, hz, e⟩
    refine ⟨m, z * t⁻¹, Subgroup.mul_mem _ hz (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)), ?_⟩
    rw [← mul_assoc, ← e, mul_inv_cancel_right]
  · rintro ⟨m, z, hz, e⟩
    exact ⟨m, z * t, Subgroup.mul_mem _ hz (Subgroup.mem_zpowers _), by rw [e, mul_assoc]⟩

lemma out_mem (u : G) : (u : Line a b c).out⁻¹ * u ∈ D a b c :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (u : Line a b c))

lemma mk_D {g d : G} (hd : d ∈ D a b c) : ((g * d : G) : Line a b c) = g := by
  rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]; exact hd

lemma o_b (u : G) : o₀ a b c (u * b) = - o₀ a b c u := by
  unfold o₀
  rw [H.mk_D X H.bD, ← mul_assoc]
  have := H.rt_b X (H.out_mem X u)
  split_ifs with h1 h2 h2 <;> tauto

lemma o_c (u : G) : o₀ a b c (u * c) = - o₀ a b c u := by
  unfold o₀
  rw [H.mk_D X H.cD, ← mul_assoc]
  have := H.rt_c X (H.out_mem X u)
  split_ifs with h1 h2 h2 <;> tauto

lemma o_t (u : G) : o₀ a b c (u * t) = o₀ a b c u := by
  unfold o₀
  rw [H.mk_D X H.tD, ← mul_assoc, H.rt_t X]

/-- On each line the sign changes in the same way. -/
lemma o_mul {d : G} (hd : d ∈ D a b c) :
    ∀ u v, o₀ a b c (u * d) * o₀ a b c u = o₀ a b c (v * d) * o₀ a b c v := by
  have sq : ∀ u, o₀ a b c u * o₀ a b c u = 1 := fun u => by
    rcases H.o_pm X u with h | h <;> rw [h] <;> norm_num
  induction hd using Subgroup.closure_induction with
  | mem d hd =>
    intro u v
    rcases hd with h | h | h <;> rw [h]
    · rw [H.o_b X, H.o_b X]; linear_combination sq v - sq u
    · rw [H.o_c X, H.o_c X]; linear_combination sq v - sq u
    · have e : ∀ u, o₀ a b c (u * (a * b * a)) = - o₀ a b c u := fun u => by
        have := H.o_b X (u * (a * b * a))
        rw [mul_assoc u (a * b * a) b, H.o_t X] at this
        linarith
      rw [e, e]; linear_combination sq v - sq u
  | one => intro u v; rw [mul_one, mul_one, sq, sq]
  | mul x y _ _ hx hy =>
    intro u v
    rw [← mul_assoc, ← mul_assoc]
    linear_combination o₀ a b c (u * x * y) * o₀ a b c u * (- sq (u * x)) +
      o₀ a b c (v * x * y) * o₀ a b c v * sq (v * x) +
      o₀ a b c (u * x) * o₀ a b c u * hy (u * x) (v * x) +
      o₀ a b c (v * x * y) * o₀ a b c (v * x) * hx u v
  | inv x _ hx =>
    intro u v
    have := hx (u * x⁻¹) (v * x⁻¹)
    rw [inv_mul_cancel_right, inv_mul_cancel_right] at this
    linarith

lemma s_pm (u : G) : s₀ a b c u = 1 ∨ s₀ a b c u = -1 := by
  unfold s₀
  rcases H.o_pm X u with h | h <;> rcases H.e_pm X u with h' | h' <;> rw [h, h'] <;> norm_num

lemma s_b (u : G) : s₀ a b c (u * b) = s₀ a b c u := by
  unfold s₀; rw [H.o_b X, H.e_flip X u H.btb, neg_mul_neg]

lemma s_c (u : G) : s₀ a b c (u * c) = - s₀ a b c u := by
  unfold s₀; rw [H.o_c X, H.e_keep X u X.ct, neg_mul]

lemma s_t (u : G) : s₀ a b c (u * t) = s₀ a b c u := by
  unfold s₀; rw [H.o_t X, H.e_keep X u (mul_inv_cancel_right t t)]

/-- The sign is constant on each side of an `ab`-cycle. -/
lemma s_E {x : G} (hx : x ∈ E a b) : ∀ u, s₀ a b c (u * x) = s₀ a b c u := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    intro u
    rcases hx with h | h <;> rw [h]
    · exact H.s_b X u
    · have := H.s_b X (u * (a * b * a))
      rw [mul_assoc u (a * b * a) b, H.s_t X] at this
      exact this.symm
  | one => intro u; rw [mul_one]
  | mul x y _ _ hx hy => intro u; rw [← mul_assoc, hy, hx]
  | inv x _ hx => intro u; rw [← hx (u * x⁻¹), inv_mul_cancel_right]

variable [Fintype G]

lemma conn_lines : Signed.Conn (fun g : G => (g : Line a b c)) (fun g => g * a) ((1 : G) : Line a b c) univ := by
  intro S _ hr hS
  by_contra hno
  push Not at hno
  have h1 : ∀ g : G, ((g * a : G) : Line a b c) ∈ S → (g : Line a b c) ∈ S := fun g hg => by
    by_contra h
    exact hno g (mem_univ _) h hg
  have h2 : ∀ g : G, (g : Line a b c) ∈ S → ((g * a : G) : Line a b c) ∈ S := fun g hg =>
    h1 _ (by rwa [H.raa])
  refine hS (eq_univ_iff_forall.2 fun v => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  have st : ∀ x : G, ∀ s ∈ ({a, b, c} : Set G), (x : Line a b c) ∈ S → ((x * s : G) : Line a b c) ∈ S := by
    intro x s hs hx
    rcases hs with h | h | h <;> rw [h]
    · exact h2 x hx
    · rwa [H.mk_D X H.bD]
    · rwa [H.mk_D X H.cD]
  have : g ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top g
  induction this using Subgroup.closure_induction_right with
  | one => exact hr
  | mul_right x _ s hs ih => exact st x s hs ih
  | mul_inv_cancel x _ s hs ih =>
    have : s⁻¹ = s := by rcases hs with h | h | h <;> rw [h]; exacts [H.ai, H.bi, H.ci]
    rw [this]; exact st x s hs ih

lemma trans_lines (v w : Line a b c) : ∃ (m : Line a b c → Line a b c) (μ : G → G), m v = w ∧
    Function.Bijective m ∧ (∀ x : G, ((μ x : G) : Line a b c) = m (x : Line a b c)) ∧ ∀ x, μ x * a = μ (x * a) := by
  refine ⟨fun q => (w.out * v.out⁻¹) • q, fun x => w.out * v.out⁻¹ * x, ?_, MulAction.bijective _, fun x => rfl,
    fun x => mul_assoc _ _ _⟩
  have h1 : (v.out : Line a b c) = v := QuotientGroup.out_eq' v
  have h2 : (w.out : Line a b c) = w := QuotientGroup.out_eq' w
  change (w.out * v.out⁻¹) • v = w
  nth_rw 2 [← h1]
  change ((w.out * v.out⁻¹ * v.out : G) : Line a b c) = w
  rw [inv_mul_cancel_right, h2]

lemma mirror : Signed.Mirror (fun g : G => (g : Line a b c)) (fun g => g * a) (s₀ a b c) ((1 : G) : Line a b c)
    (fun v => c • v) (fun x => c * x) (fun v => o₀ a b c (c * v.out) * o₀ a b c v.out) where
  mm := fun v => by rw [smul_smul, H.cc, one_smul]
  pr := fun x => rfl
  tr := fun x => mul_assoc _ _ _
  root := by
    change ((c * 1 : G) : Line a b c) = (1 : G)
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]; exact H.cD
  pm := fun v => by
    rcases H.o_pm X (c * v.out) with h | h <;> rcases H.o_pm X v.out with h' | h' <;>
      simp only [h, h'] <;> norm_num
  er := by
    set q := ((1 : G) : Line a b c).out with hq
    have h1 : q ∈ D a b c := by
      have := Subgroup.inv_mem _ (H.out_mem X (1 : G))
      rwa [mul_one, inv_inv] at this
    have h2 := H.o_mul X h1 c 1
    have h3 := H.o_c X 1
    rw [one_mul] at h2 h3
    rw [h3] at h2
    have sq : ∀ u, o₀ a b c u * o₀ a b c u = 1 := fun u => by
      rcases H.o_pm X u with h | h <;> rw [h] <;> norm_num
    linear_combination - o₀ a b c q * o₀ a b c 1 * h2 - o₀ a b c (c * q) * o₀ a b c q * sq 1 -
      o₀ a b c q * o₀ a b c q * sq 1 - sq q
  sg := fun x => by
    have h1 := H.o_mul X (H.out_mem X x) (c * (x : Line a b c).out) (x : Line a b c).out
    rw [mul_assoc c, mul_inv_cancel_left] at h1
    have sq : ∀ u, o₀ a b c u * o₀ a b c u = 1 := fun u => by
      rcases H.o_pm X u with h | h <;> rw [h] <;> norm_num
    unfold s₀
    rw [H.e_left X]
    linear_combination e₀ a b x * o₀ a b c (c * (x : Line a b c).out) * h1 -
      e₀ a b x * o₀ a b c (c * x) * sq (c * (x : Line a b c).out)

/-- From every line there are ends of both signs that do not lead to a given other line. -/
lemma both (h : a * c * b * c * a ∉ D a b c) (v w : Line a b c) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ x : G, (x : Line a b c) = v ∧ s₀ a b c x = ε ∧ ((x * a : G) : Line a b c) ≠ w := by
  obtain ⟨x, h1, h2⟩ : ∃ x : G, (x : Line a b c) = v ∧ s₀ a b c x = ε := by
    have h1 : (v.out : Line a b c) = v := QuotientGroup.out_eq' v
    by_cases h2 : s₀ a b c v.out = ε
    · exact ⟨_, h1, h2⟩
    · refine ⟨v.out * c, by rw [H.mk_D X H.cD, h1], ?_⟩
      rw [H.s_c X]
      rcases H.s_pm X v.out with h3 | h3 <;> rcases hε with h4 | h4 <;> rw [h3] at h2 ⊢ <;> rw [h4] at h2 ⊢ <;>
        first | rfl | exact absurd rfl h2
  by_cases h3 : ((x * a : G) : Line a b c) = w
  · refine ⟨x * c * b * c, ?_, ?_, fun h4 => h ?_⟩
    · rw [H.mk_D X H.cD, H.mk_D X H.bD, H.mk_D X H.cD, h1]
    · rw [H.s_c X, H.s_b X, H.s_c X, neg_neg, h2]
    · have h5 := QuotientGroup.eq.1 (h3.trans h4.symm)
      have e : (x * a)⁻¹ * (x * c * b * c * a) = a * c * b * c * a := by
        rw [mul_inv_rev, H.ai]; group
      rwa [e] at h5
  · exact ⟨x, h1, h2, h3⟩

/-- A spanning tree of lines with a balanced sum of signs. -/
theorem exists_balanced (haD : a ∉ D a b c)
    (h : Even (Fintype.card (Line a b c)) ∨ a * c * b * c * a ∉ D a b c) :
    ∃ (p : Line a b c → G) (rk : Line a b c → ℕ) (ω : Line a b c → ℤ),
      Signed.On (fun g : G => (g : Line a b c)) (fun g => g * a) (s₀ a b c) ((1 : G) : Line a b c) univ p rk ω ∧
      ∃ z : ℤ, (z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2) ∧
        ∑ v ∈ univ.erase ((1 : G) : Line a b c), ω v * s₀ a b c (p v) = z := by
  have hnl : ∀ x : G, ((x * a : G) : Line a b c) ≠ (x : Line a b c) := by
    intro x hx
    have := QuotientGroup.eq.1 hx.symm
    rw [inv_mul_cancel_left] at this
    exact haD this
  have hτ : ∀ x : G, x * a * a = x := H.raa
  have hs := H.s_pm X
  obtain ⟨p, rk, ω, T, hz⟩ := Signed.balanced hs hτ hnl (H.conn_lines X)
    (Signed.conn_erase hs hτ (H.conn_lines X) (H.trans_lines X)) (H.mirror X) ⟨_, hnl 1⟩
    (h.imp id fun h v w ε _ hε => H.both X h v w ε hε)
  exact ⟨p, rk, ω, T, _, hz, rfl⟩

end Setup
end SquareNormal
