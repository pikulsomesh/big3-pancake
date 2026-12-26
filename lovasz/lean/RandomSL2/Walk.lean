import RandomSL2.FreeWalk
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! The random walk on a finite group with generators `x₁^{±1}, …, x_k^{±1}`. -/

set_option linter.unusedSectionVars false

namespace RandGen
open Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {k : ℕ} (x : Fin k → G)

/-- The generator belonging to a letter. -/
def gen (a : Lt k) : G := cond a.2 (x a.1) (x a.1)⁻¹

lemma lift_ltr (a : Lt k) : FreeGroup.lift x (ltr a) = gen x a := by
  simp [ltr, gen, FreeGroup.lift_mk]

/-- Number of words of length `l` in the letters whose product in `G` is `g`. -/
def W : ℕ → G → ℕ
  | 0, g => if g = 1 then 1 else 0
  | l + 1, g => ∑ a : Lt k, W l ((gen x a)⁻¹ * g)

lemma W_one (g : G) : W x 1 g = ∑ a : Lt k, if g = gen x a then 1 else 0 := by
  simp only [W]
  refine sum_congr rfl fun a _ => ?_
  have : (gen x a)⁻¹ * g = 1 ↔ g = gen x a := by rw [inv_mul_eq_one, eq_comm]
  simp only [this]

/-- Translation of the sum: `∑_g W(l+1,g) F(g) = ∑_a ∑_g W(l,g) F(gen a * g)`. -/
lemma sum_W_succ {R : Type*} [Semiring R] (l : ℕ) (F : G → R) :
    ∑ g, (W x (l + 1) g : R) * F g = ∑ a : Lt k, ∑ g, (W x l g : R) * F (gen x a * g) := by
  simp only [W, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft (gen x a)⁻¹) _ _ (fun g => by simp)

lemma W_add (m n : ℕ) (g : G) : W x (m + n) g = ∑ u, W x m u * W x n (u⁻¹ * g) := by
  induction m generalizing g with
  | zero => simp [W]
  | succ m ih =>
    have := sum_W_succ x m (fun u => W x n (u⁻¹ * g))
    simp only [Nat.cast_id] at this
    rw [this, show m + 1 + n = (m + n) + 1 by ring]
    simp only [W]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    refine sum_congr rfl fun u _ => ?_
    simp [mul_assoc]

/-- The letter for the inverse generator. -/
def flip : Lt k ≃ Lt k where
  toFun a := (a.1, !a.2)
  invFun a := (a.1, !a.2)
  left_inv a := by simp
  right_inv a := by simp

lemma gen_flip (a : Lt k) : gen x (flip a) = (gen x a)⁻¹ := by
  rcases a with ⟨i, _ | _⟩ <;> simp [gen, flip]

lemma W_one_inv (g : G) : W x 1 g⁻¹ = W x 1 g := by
  rw [W_one, W_one]
  refine Fintype.sum_equiv flip _ _ fun a => ?_
  simp only [gen_flip, inv_eq_iff_eq_inv]

lemma W_inv (l : ℕ) (g : G) : W x l g⁻¹ = W x l g := by
  induction l generalizing g with
  | zero => simp [W]
  | succ l ih =>
    rw [W_add x l 1, add_comm l 1, W_add x 1 l]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
    have h1 : W x 1 (u⁻¹ * g⁻¹) = W x 1 (g * u) := by rw [← W_one_inv x (g * u)]; simp
    have h2 : W x l ((g * u)⁻¹ * g) = W x l u := by rw [← ih u]; congr 1; group
    simp only [Equiv.coe_mulLeft]
    rw [h1, h2, mul_comm]

lemma sum_W (l : ℕ) : ∑ g, W x l g = (2 * k) ^ l := by
  induction l with
  | zero => simp [W]
  | succ l ih =>
    have := sum_W_succ x l (fun _ => (1 : ℕ))
    simp only [Nat.cast_id, mul_one, ih, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at this
    rw [this]; ring

/-! ### Comparison with the free group -/

/-- No nontrivial reduced word of length at most `M` is trivial in `G`: girth more than `M`. -/
def Girth (M : ℕ) : Prop := ∀ w : FreeGroup (Fin k), w ≠ 1 → w.norm ≤ M → FreeGroup.lift x w ≠ 1

variable {x}

lemma W_lift {M : ℕ} (hM : Girth x M) (l : ℕ) (w : FreeGroup (Fin k)) (h : w.norm + l ≤ M) :
    W x l (FreeGroup.lift x w) = cnt l w := by
  induction l generalizing w with
  | zero =>
    simp only [W, cnt]
    by_cases hw : w = 1
    · simp [hw]
    · simp [hw, hM w hw (by omega)]
  | succ l ih =>
    simp only [W, cnt]
    refine sum_congr rfl fun a _ => ?_
    rw [← lift_ltr, ← map_inv, ← map_mul]
    refine ih _ ?_
    rcases norm_step a w with h1 | ⟨_, h2⟩ <;> omega

lemma norm_ltr (a : Lt k) : (ltr a).norm ≤ 1 := by
  simpa [ltr] using FreeGroup.norm_mk_le (L₁ := [a])

lemma W_support (l : ℕ) (g : G) (h : W x l g ≠ 0) :
    ∃ w : FreeGroup (Fin k), w.norm ≤ l ∧ FreeGroup.lift x w = g := by
  induction l generalizing g with
  | zero =>
    have : g = 1 := by by_contra h1; simp [W, h1] at h
    exact ⟨1, by simp, by simp [this]⟩
  | succ l ih =>
    simp only [W] at h
    obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨w, hw, hg⟩ := ih _ ha
    refine ⟨ltr a * w, ?_, ?_⟩
    · have := FreeGroup.norm_mul_le (ltr a) w
      have := norm_ltr a
      omega
    · rw [map_mul, hg, lift_ltr]; group

lemma W_le {M : ℕ} (hM : Girth x M) {s : ℝ} (hs : 1 ≤ s) (hk : s ^ 2 = 2 * k) {l : ℕ}
    (hl : 2 * l ≤ M) (g : G) : (W x l g : ℝ) ≤ 2 ^ l * s ^ l := by
  by_cases h : W x l g = 0
  · rw [h]; simp; positivity
  · obtain ⟨w, hw, rfl⟩ := W_support l g h
    rw [W_lift hM l w (by omega)]
    have h1 := cnt_le s hs hk l w
    have h2 : (1:ℝ) ≤ s ^ w.norm := one_le_pow₀ hs
    nlinarith [Nat.cast_nonneg (α := ℝ) (cnt l w)]

/-- The metabelian law on a subgroup. -/
def Metab {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H,
    Commute (a * b * a⁻¹ * b⁻¹) (c * d * c⁻¹ * d⁻¹)

lemma norm_comm_le (u v : FreeGroup (Fin k)) :
    (u * v * u⁻¹ * v⁻¹).norm ≤ 2 * u.norm + 2 * v.norm := by
  have h1 := FreeGroup.norm_mul_le (u * v * u⁻¹) v⁻¹
  have h2 := FreeGroup.norm_mul_le (u * v) u⁻¹
  have h3 := FreeGroup.norm_mul_le u v
  rw [FreeGroup.norm_inv_eq] at h1 h2
  omega

lemma commute_of_lift {M : ℕ} (hM : Girth x M) {u v : FreeGroup (Fin k)}
    (h : 2 * u.norm + 2 * v.norm ≤ M)
    (hc : Commute (FreeGroup.lift x u) (FreeGroup.lift x v)) : Commute u v := by
  by_contra hne
  refine hM (u * v * u⁻¹ * v⁻¹) ?_ ((norm_comm_le u v).trans h) ?_
  · intro h1
    apply hne
    have := congrArg (fun z => z * (v * u)) h1
    have h2 : u * v = v * u := by simpa [mul_assoc] using this
    exact h2
  · simp only [map_mul, map_inv]
    rw [hc.eq]; group

/-- Words of length at most `l` landing in a metabelian subgroup commute in the free group. -/
lemma commute_of_mem {M l : ℕ} (hM : Girth x M) (hl : 20 * l ≤ M) {H : Subgroup G} (hH : Metab H)
    {u v : FreeGroup (Fin k)} (hu : u.norm ≤ l) (hv : v.norm ≤ l)
    (h1 : FreeGroup.lift x u ∈ H) (h2 : FreeGroup.lift x v ∈ H) : Commute u v := by
  have n0 := norm_comm_le u v
  apply commute_of_metabelian
  · have e : u⁻¹ * (u * v * u⁻¹ * v⁻¹) * u = v * u⁻¹ * v⁻¹ * u⁻¹⁻¹ := by group
    rw [e]
    have n1 := norm_comm_le v u⁻¹
    rw [FreeGroup.norm_inv_eq] at n1
    refine commute_of_lift hM (by omega) ?_
    simpa only [map_mul, map_inv] using hH _ h1 _ h2 _ h2 _ (inv_mem h1)
  · have e : v⁻¹ * (u * v * u⁻¹ * v⁻¹) * v = v⁻¹ * u * v⁻¹⁻¹ * u⁻¹ := by group
    rw [e]
    have n1 := norm_comm_le v⁻¹ u
    rw [FreeGroup.norm_inv_eq] at n1
    refine commute_of_lift hM (by omega) ?_
    simpa only [map_mul, map_inv] using hH _ h1 _ h2 _ (inv_mem h2) _ h1

open Classical in
/-- Few words of length `l` land in a subgroup that is metabelian or has at most 120 elements. -/
lemma W_subgroup {M : ℕ} (hM : Girth x M) {s : ℝ} (hs : 1 ≤ s) (hk : s ^ 2 = 2 * k) {l : ℕ}
    (hl : 20 * l ≤ M) (H : Subgroup G) (hH : Metab H ∨ Nat.card H ≤ 120) :
    ∑ g with g ∈ H, (W x l g : ℝ) ≤ (2 * l + 121) * (2 ^ l * s ^ l) := by
  let T : Finset G := univ.filter fun g => g ∈ H ∧ W x l g ≠ 0
  have hsum : ∑ g with g ∈ H, (W x l g : ℝ) = ∑ g ∈ T, (W x l g : ℝ) := by
    symm
    apply sum_subset
    · intro g hg; simp [T] at hg ⊢; exact hg.1
    · intro g hg hg2; simp [T] at hg hg2 ⊢; exact hg2 hg
  have hcard : T.card ≤ 2 * l + 121 := by
    rcases hH with hH | hH
    · choose! f hf1 hf2 using fun g (h : W x l g ≠ 0) => W_support l g h
      have hinj : Set.InjOn f T := by
        intro g hg g' hg' he
        simp [T] at hg hg'
        rw [← hf2 g hg.2, ← hf2 g' hg'.2, he]
      have := card_commuting_le (T.image f) l (by
        intro a ha b hb
        obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
        obtain ⟨g', hg', rfl⟩ := mem_image.1 hb
        simp [T] at hg hg'
        exact commute_of_mem hM hl hH (hf1 g hg.2) (hf1 g' hg'.2)
          (by rw [hf2 g hg.2]; exact hg.1) (by rw [hf2 g' hg'.2]; exact hg'.1)) (by
        intro a ha
        obtain ⟨g, hg, rfl⟩ := mem_image.1 ha
        simp [T] at hg
        exact hf1 g hg.2)
      rw [card_image_of_injOn hinj] at this
      omega
    · have h1 : T.card ≤ (univ.filter fun g => g ∈ H).card :=
        card_le_card (by intro g hg; simp [T] at hg ⊢; exact hg.1)
      have h2 : (univ.filter fun g => g ∈ H).card = Nat.card H := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
  rw [hsum]
  calc _ ≤ ∑ _g ∈ T, (2:ℝ) ^ l * s ^ l := sum_le_sum fun g _ => W_le hM hs hk (by omega) g
    _ = T.card * (2 ^ l * s ^ l) := by simp
    _ ≤ _ := by
      have : (T.card : ℝ) ≤ 2 * l + 121 := by exact_mod_cast hcard
      gcongr

/-! ### The walk as a probability measure -/

variable (x) in
/-- The distribution of the walk after `l` steps. -/
noncomputable def nu (l : ℕ) (g : G) : ℝ := W x l g / (2 * k : ℝ) ^ l

/-- Convolution. -/
noncomputable def conv (f h : G → ℝ) (g : G) : ℝ := ∑ u, f u * h (u⁻¹ * g)

lemma nu_nonneg (l : ℕ) (g : G) : 0 ≤ nu x l g := by unfold nu; positivity

lemma nu_inv (l : ℕ) (g : G) : nu x l g⁻¹ = nu x l g := by rw [nu, W_inv, nu]

lemma nu_sum (hk : 0 < k) (l : ℕ) : ∑ g, nu x l g = 1 := by
  unfold nu
  rw [← sum_div, ← Nat.cast_sum, sum_W]
  push_cast
  have : (0:ℝ) < k := by exact_mod_cast hk
  exact div_self (by positivity)

lemma nu_add (m n : ℕ) : nu x (m + n) = conv (nu x m) (nu x n) := by
  funext g
  unfold nu conv
  rw [W_add, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun u _ => ?_
  push_cast
  rw [pow_add, div_mul_div_comm]

lemma nu_le {M : ℕ} (hM : Girth x M) {s : ℝ} (hs : 1 ≤ s) (hk : s ^ 2 = 2 * k) {l : ℕ}
    (hl : 2 * l ≤ M) (g : G) : nu x l g ≤ (2 / s) ^ l := by
  have hs0 : 0 < s := by linarith
  unfold nu
  rw [← hk, div_le_iff₀ (by positivity)]
  refine (W_le hM hs hk hl g).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm 2 l, pow_mul]; field_simp

open Classical in
/-- Mass of a set. -/
noncomputable def mass (f : G → ℝ) (H : Subgroup G) (u : G) : ℝ := ∑ g, if u * g ∈ H then f g else 0

open Classical in
lemma nu_subgroup {M : ℕ} (hM : Girth x M) {s : ℝ} (hs : 1 ≤ s) (hk : s ^ 2 = 2 * k) {l : ℕ}
    (hl : 20 * l ≤ M) (H : Subgroup G) (hH : Metab H ∨ Nat.card H ≤ 120) :
    mass (nu x l) H 1 ≤ (2 * l + 121) * (2 / s) ^ l := by
  have hs0 : 0 < s := by linarith
  unfold mass nu
  simp only [one_mul]
  rw [← sum_filter, ← sum_div, ← hk, div_le_iff₀ (by positivity)]
  refine (W_subgroup hM hs hk hl H hH).trans (le_of_eq ?_)
  rw [div_pow, ← pow_mul, mul_comm 2 l, pow_mul]; field_simp

/-- `ν_{m+n}(H) = ∑_u ν_m(u) ν_n(u⁻¹H)`. -/
lemma mass_add (m n : ℕ) (H : Subgroup G) :
    mass (nu x (m + n)) H 1 = ∑ u, nu x m u * mass (nu x n) H u := by
  classical
  unfold mass
  simp only [nu_add, conv, one_mul, mul_sum]
  have : ∀ g : G, (if g ∈ H then ∑ u, nu x m u * nu x n (u⁻¹ * g) else 0) =
      ∑ u, if g ∈ H then nu x m u * nu x n (u⁻¹ * g) else 0 := by
    intro g; split_ifs <;> simp
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun g => ?_
  simp

lemma mass_nonneg (n : ℕ) (H : Subgroup G) (u : G) : 0 ≤ mass (nu x n) H u := by
  classical
  unfold mass
  refine sum_nonneg fun g _ => ?_
  split_ifs
  · exact nu_nonneg n g
  · exact le_rfl

lemma mass_sq_le (n : ℕ) (H : Subgroup G) (u : G) :
    mass (nu x n) H u ^ 2 ≤ mass (nu x (n + n)) H 1 := by
  classical
  rw [mass_add]
  have h1 : mass (nu x n) H u = ∑ v, if v * u⁻¹ ∈ H then nu x n v else 0 := by
    unfold mass
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun v => ?_
    have : (v⁻¹ * u⁻¹ ∈ H) ↔ (u * v ∈ H) := by
      rw [← mul_inv_rev]; exact inv_mem_iff
    simp only [Equiv.inv_apply, this, nu_inv]
  have h2 : ∀ v, v * u⁻¹ ∈ H → mass (nu x n) H v = mass (nu x n) H u := by
    intro v hv
    unfold mass
    refine sum_congr rfl fun g _ => ?_
    have : v * g = (v * u⁻¹) * (u * g) := by group
    simp only [this, Subgroup.mul_mem_cancel_left H hv]
  calc mass (nu x n) H u ^ 2 = ∑ v, (if v * u⁻¹ ∈ H then nu x n v else 0) * mass (nu x n) H u := by
        rw [← sum_mul, ← h1, pow_two]
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      split_ifs with h
      · rw [h2 v h]
      · rw [zero_mul]; exact mul_nonneg (nu_nonneg n v) (mass_nonneg n H v)

lemma mass_le_sqrt (hk : 0 < k) {l n : ℕ} (hn : l ≤ n) (H : Subgroup G) {B : ℝ}
    (hB : mass (nu x (l + l)) H 1 ≤ B) : mass (nu x n) H 1 ≤ Real.sqrt B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [mass_add]
  calc _ ≤ ∑ u, nu x m u * Real.sqrt B := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (nu_nonneg m u)
        exact Real.le_sqrt_of_sq_le ((mass_sq_le l H u).trans hB)
    _ = _ := by rw [← sum_mul, nu_sum hk, one_mul]

lemma nu_sup_mono (hk : 0 < k) {l n : ℕ} (hn : l ≤ n) {B : ℝ} (hB : ∀ g, nu x l g ≤ B) (g : G) :
    nu x n g ≤ B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [nu_add]
  calc _ ≤ ∑ u, nu x m u * B :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hB _) (nu_nonneg m u)
    _ = _ := by rw [← sum_mul, nu_sum hk, one_mul]

/-! ### Eigenfunctions -/

lemma eig_pow {f : G → ℂ} {t : ℂ} (hf : ∀ u, ∑ a : Lt k, f (u * gen x a) = t * f u) (l : ℕ)
    (u : G) : ∑ g, (W x l g : ℂ) * f (u * g) = t ^ l * f u := by
  induction l generalizing u with
  | zero => simp [W]
  | succ l ih =>
    rw [sum_W_succ x l (fun g => f (u * g))]
    simp only [← mul_assoc, ih]
    rw [← mul_sum, hf, pow_succ, mul_assoc]

/-- The space of eigenfunctions with eigenvalue `t`. -/
def eig (x : Fin k → G) (t : ℂ) : Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f | ∀ u, ∑ a : Lt k, f (u * gen x a) = t * f u}
  add_mem' := by
    intro f g hf hg u
    simp only [PiLp.add_apply, sum_add_distrib, hf u, hg u, mul_add]
  zero_mem' := by intro u; simp
  smul_mem' := by
    intro c f hf u
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sum, hf u]; ring

/-- The trace bound: (dimension of the eigenspace) · |t|^{2l} ≤ |G| · ∑ W(l,g)². -/
lemma trace_bound (t : ℂ) (l : ℕ) :
    (Module.finrank ℂ (eig x t) : ℝ) * (‖t‖ ^ l) ^ 2 ≤
      Fintype.card G * ∑ g, (W x l g : ℝ) ^ 2 := by
  let b := stdOrthonormalBasis ℂ (eig x t)
  let e : Fin (Module.finrank ℂ (eig x t)) → EuclideanSpace ℂ G := fun i => (b i : EuclideanSpace ℂ G)
  have he : Orthonormal ℂ e := b.orthonormal.comp_linearIsometry (eig x t).subtypeₗᵢ
  let row : G → EuclideanSpace ℂ G := fun u => WithLp.toLp 2 fun v => (W x l (u⁻¹ * v) : ℂ)
  have hrow : ∀ u, ‖row u‖ ^ 2 = ∑ g, (W x l g : ℝ) ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun v => ?_
    simp [row]
  have hin : ∀ u i, ‖inner ℂ (e i) (row u)‖ = ‖t‖ ^ l * ‖e i u‖ := by
    intro u i
    have h1 := eig_pow (f := fun g => e i g) (b i).2 l u
    rw [← norm_inner_symm, PiLp.inner_apply, ← norm_pow, ← norm_mul, ← h1]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ fun v => ?_
    simp [row, mul_comm]
  have hb : ∀ u, ∑ i, (‖t‖ ^ l * ‖e i u‖) ^ 2 ≤ ∑ g, (W x l g : ℝ) ^ 2 := by
    intro u
    have := he.sum_inner_products_le (row u) (s := univ)
    simpa only [hin, hrow] using this
  have hnorm : ∀ i, ∑ u, ‖e i u‖ ^ 2 = 1 := by
    intro i
    rw [← EuclideanSpace.norm_sq_eq, he.1 i, one_pow]
  have h2 := sum_le_sum fun u (_ : u ∈ (univ : Finset G)) => hb u
  rw [sum_comm] at h2
  simp only [mul_pow, ← mul_sum, hnorm, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  exact h2

lemma nu_sq_sum (l : ℕ) : ∑ g, nu x l g ^ 2 = (∑ g, (W x l g : ℝ) ^ 2) / ((2 * k : ℝ) ^ l) ^ 2 := by
  unfold nu
  simp only [div_pow, ← sum_div]

end RandGen
