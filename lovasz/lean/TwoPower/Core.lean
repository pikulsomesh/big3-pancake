import Klein.SpanningTree

/-! Switching the `ab`-cycles of a spanning tree when `a * b * a` is a reflection of `⟨b, c⟩`.

`a, b, c` are involutions, `ρ = b * c` and `a * b * a = b * ρ ^ j`. Then `t = (a * b) ^ 2` is a power
of `ρ`, and `a, b, c` all invert it. A *line* is a left coset of `D = ⟨b, c⟩`; an `ab`-cycle meets
exactly two lines. If `t` has order a power of two, the 2-factor of a spanning tree is one cycle. -/

set_option linter.unusedSectionVars false

namespace TwoPower
open Klein (Line lineGraph Lists two)

universe u
variable {G : Type u} [Group G]

structure Setup (a b c : G) (j : ℤ) : Prop where
  aa : a * a = 1
  bb : b * b = 1
  cc : c * c = 1
  b1 : b ≠ 1
  c1 : c ≠ 1
  rel : a * b * a = b * (b * c) ^ j
  aD : a ∉ Subgroup.closure ({b, c} : Set G)
  gen : Subgroup.closure ({a, b, c} : Set G) = ⊤

/-- The elements of a dihedral group. -/
lemma form {b t x : G} {m : ℤ} (bb : b * b = 1) (h : ∀ k : ℤ, t ^ k * b = b * t ^ (-k))
    (hx : x = b * t ^ m) {v : G} (hv : v ∈ Subgroup.closure ({b, x} : Set G)) :
    ∃ k : ℤ, v = t ^ k ∨ v = b * t ^ k := by
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
  induction hv using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    exacts [⟨0, Or.inr (by simp)⟩, ⟨m, Or.inr hx⟩]
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, rfl | rfl⟩ := hx <;> obtain ⟨l, rfl | rfl⟩ := hy
    · exact ⟨k + l, Or.inl (zpow_add _ _ _).symm⟩
    · exact ⟨-k + l, Or.inr (by rw [← mul_assoc, h, mul_assoc, ← zpow_add])⟩
    · exact ⟨k + l, Or.inr (by rw [mul_assoc, ← zpow_add])⟩
    · exact ⟨-k + l, Or.inl (by
        rw [mul_assoc, ← mul_assoc (t ^ k), h, mul_assoc, ← mul_assoc, bb, one_mul, ← zpow_add])⟩
  | inv x _ hx =>
    obtain ⟨k, rfl | rfl⟩ := hx
    · exact ⟨-k, Or.inl (zpow_neg _ _).symm⟩
    · exact ⟨k, Or.inr (by rw [mul_inv_rev, bi, ← zpow_neg, h, neg_neg])⟩

/-- The part of `⟨a, b⟩` that is used on a line. -/
abbrev E (a b : G) : Subgroup G := Subgroup.closure ({b, a * b * a} : Set G)

/-- A family of `ab`-cycles `g i * ⟨a, b⟩` that forms a spanning tree of the graph of lines. -/
structure Tree [Fintype G] (a b c : G) (I : Finset ℕ) (g : ℕ → G) [DecidableEq (Line b c)] : Prop where
  simple : ∀ i ∈ I, ∀ j ∈ I, ((g i : Line b c) = g j ∧ ((g i * a : G) : Line b c) = (g j * a : G)) ∨
    ((g i : Line b c) = (g j * a : G) ∧ ((g i * a : G) : Line b c) = g j) → i = j
  acyclic : ∀ δ : ℕ → ZMod 2, (∀ p : Line b c, ∑ i ∈ I, ((if (g i : Line b c) = p then δ i else 0) +
    if ((g i * a : G) : Line b c) = p then δ i else 0) = 0) → ∀ i ∈ I, δ i = 0
  card : I.card + 1 = Nat.card (Line b c)
  conn : ∀ x : Line b c → ZMod 2, (∀ i ∈ I, x (g i) = x (g i * a : G)) → ∀ p q, x p = x q

/-- `u` lies on a switched `ab`-cycle. -/
def Tog (a b : G) (I : Finset ℕ) (g : ℕ → G) (u : G) : Prop :=
  ∃ i ∈ I, (g i)⁻¹ * u ∈ E a b ∨ (g i * a)⁻¹ * u ∈ E a b

/-- `f` is constant along the 2-factor. -/
structure Good (a b c : G) (I : Finset ℕ) (g : ℕ → G) (f : G → ZMod 2) : Prop where
  kc : ∀ u, f (u * c) = f u
  ka : ∀ u, Tog a b I g u → f (u * a) = f u
  kb : ∀ u, ¬ Tog a b I g u → f (u * b) = f u

namespace Setup
variable {a b c : G} {j : ℤ} (H : Setup a b c j)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.aa
lemma bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.bb
lemma ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.cc
lemma raa (g : G) : g * a * a = g := by rw [mul_assoc, H.aa, mul_one]
lemma rbb (g : G) : g * b * b = g := by rw [mul_assoc, H.bb, mul_one]
lemma rcc (g : G) : g * c * c = g := by rw [mul_assoc, H.cc, mul_one]

lemma ρb (k : ℤ) : ρ ^ k * b = b * ρ ^ (-k) := by
  have h1 : b * ρ * b⁻¹ = ρ⁻¹ := by
    rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.bb, one_mul]
  have h2 : b * ρ ^ (-k) * b⁻¹ = ρ ^ k := by rw [← conj_zpow, h1, inv_zpow, zpow_neg, inv_inv]
  rw [← h2, inv_mul_cancel_right]

lemma t_eq : t = ρ ^ (-j) := by rw [H.rel, mul_assoc, H.ρb, ← mul_assoc, H.bb, one_mul]

lemma tb (k : ℤ) : t ^ k * b = b * t ^ (-k) := by
  rw [H.t_eq, ← zpow_mul, H.ρb, ← zpow_mul, mul_neg]

lemma aba_eq : a * b * a = b * t ^ (-1 : ℤ) := by
  rw [← H.tb, zpow_one, H.rbb]

lemma ρ_ne_b (k : ℤ) : ρ ^ k ≠ b := by
  intro h
  have h1 := H.ρb 1
  have h2 : ρ * b = b * ρ := by
    have := ((Commute.refl ρ).zpow_right k).eq
    rwa [h] at this
  rw [zpow_one, h2] at h1
  have h3 : ρ = ρ⁻¹ := by simpa using mul_left_cancel h1
  have h4 : ρ * ρ = 1 := by nth_rw 1 [h3]; simp
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [zpow_mul, zpow_two, h4, one_zpow] at h; exact H.b1 h.symm
  · rw [zpow_add, zpow_mul, zpow_two, h4, one_zpow, one_mul, zpow_one] at h
    exact H.c1 (by simpa using h)

lemma b_mem : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
lemma c_mem : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
lemma ρ_mem (k : ℤ) : ρ ^ k ∈ Subgroup.closure ({b, c} : Set G) :=
  Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.b_mem H.c_mem) k

lemma bE : b ∈ E a b := Subgroup.subset_closure (by simp)
lemma aE : a * b * a ∈ E a b := Subgroup.subset_closure (by simp)
lemma tE : t ∈ E a b := Subgroup.mul_mem _ H.aE H.bE

lemma E_le {v : G} (h : v ∈ E a b) : v ∈ Subgroup.closure ({b, c} : Set G) := by
  refine (Subgroup.closure_le _).2 ?_ h
  rintro x (rfl | rfl)
  · exact H.b_mem
  · rw [H.rel]; exact Subgroup.mul_mem _ H.b_mem (H.ρ_mem j)

lemma E_conj {v : G} (h : v ∈ E a b) : a * v * a ∈ E a b := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact H.aE
    · rw [show a * (a * b * a) * a = b by rw [← mul_assoc, ← mul_assoc, H.aa, one_mul, H.raa]]
      exact H.bE
  | one => rw [mul_one, H.aa]; exact Subgroup.one_mem _
  | mul x y _ _ hx hy =>
    have : a * (x * y) * a = (a * x * a) * (a * y * a) := by
      simp only [← mul_assoc, H.raa]
    rw [this]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx =>
    have : a * x⁻¹ * a = (a * x * a)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, H.ai, mul_assoc]
    rw [this]; exact Subgroup.inv_mem _ hx

lemma E_a (g u : G) : (g * a)⁻¹ * (u * a) ∈ E a b ↔ g⁻¹ * u ∈ E a b := by
  have e : (g * a)⁻¹ * (u * a) = a * (g⁻¹ * u) * a := by rw [mul_inv_rev, H.ai]; group
  rw [e]
  refine ⟨fun h => ?_, H.E_conj⟩
  have := H.E_conj h
  rwa [show a * (a * (g⁻¹ * u) * a) * a = (a * a) * (g⁻¹ * u) * (a * a) by group, H.aa, one_mul,
    mul_one] at this

lemma E_r {v e : G} (he : e ∈ E a b) : v * e ∈ E a b ↔ v ∈ E a b := Subgroup.mul_mem_cancel_right _ he

/-- Every conjugate of `t` is `t` or its inverse. -/
lemma t_conj (y : G) : y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹ := by
  have : y ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top y
  have key : ∀ s ∈ ({a, b, c} : Set G), s * t * s⁻¹ = t⁻¹ := by
    have hb : b * t * b⁻¹ = t⁻¹ := by
      have := H.tb (-1)
      rw [neg_neg, zpow_one, zpow_neg, zpow_one] at this
      rw [← this, mul_inv_cancel_right]
    have ha : a * t * a⁻¹ = t⁻¹ := by
      simp only [mul_inv_rev, H.ai, H.bi, ← mul_assoc, H.aa, one_mul]
    have hc : c * t * c⁻¹ = t⁻¹ := by
      have h1 : c = b * ρ := by rw [← mul_assoc, H.bb, one_mul]
      have h2 : ρ * t * ρ⁻¹ = t := by
        rw [H.t_eq, ((Commute.refl ρ).zpow_right _).eq, mul_inv_cancel_right]
      calc c * t * c⁻¹ = (b * ρ) * t * (b * ρ)⁻¹ := by rw [← h1]
        _ = b * (ρ * t * ρ⁻¹) * b⁻¹ := by group
        _ = _ := by rw [h2, hb]
    rintro s (h | h | h) <;> rw [h]
    exacts [ha, hb, hc]
  have key2 : ∀ s, s * t * s⁻¹ = t⁻¹ → ∀ y, (y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹) →
      (y * s * t * (y * s)⁻¹ = t ∨ y * s * t * (y * s)⁻¹ = t⁻¹) := by
    intro s hs y hy
    have e : y * s * t * (y * s)⁻¹ = (y * t * y⁻¹)⁻¹ := by
      calc _ = y * (s * t * s⁻¹) * y⁻¹ := by group
        _ = _ := by rw [hs]; group
    rw [e]
    rcases hy with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl (inv_inv _)
  induction this using Subgroup.closure_induction_right with
  | one => left; simp
  | mul_right x _ s hs ih => exact key2 s (key s hs) x ih
  | mul_inv_cancel x _ s hs ih =>
    have : s⁻¹ = s := by rcases hs with rfl | rfl | rfl; exacts [H.ai, H.bi, H.ci]
    rw [this]; exact key2 s (key s hs) x ih

lemma E_t (g u : G) : g⁻¹ * (t * u) ∈ E a b ↔ g⁻¹ * u ∈ E a b := by
  have e : g⁻¹ * (t * u) = (g⁻¹ * t * g⁻¹⁻¹) * (g⁻¹ * u) := by group
  rw [e]
  refine Subgroup.mul_mem_cancel_left _ ?_
  rcases H.t_conj g⁻¹ with h | h <;> rw [h]
  exacts [H.tE, Subgroup.inv_mem _ H.tE]

/-- The rotations of a line that lie in `E` are the powers of one of them. -/
lemma exists_s [Finite G] : ∃ s : ℕ, 0 < s ∧ ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k := by
  classical
  have hex : ∃ s : ℕ, 0 < s ∧ ρ ^ (s : ℤ) ∈ E a b := ⟨orderOf ρ, orderOf_pos _, by
    rw [zpow_natCast, pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  obtain ⟨h0, h1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h0, fun k => ⟨fun h => ?_, ?_⟩⟩
  · set s := Nat.find hex
    have hs : (0 : ℤ) < s := by exact_mod_cast h0
    have h2 : ρ ^ (k % s) ∈ E a b := by
      have e : ρ ^ (k % s) = ρ ^ k * ((ρ ^ (s : ℤ)) ^ (k / s))⁻¹ := by
        rw [← zpow_mul, ← zpow_neg, ← zpow_add]; congr 1
        have := Int.emod_add_mul_ediv k s; omega
      rw [e]; exact Subgroup.mul_mem _ h (Subgroup.inv_mem _ (Subgroup.zpow_mem _ h1 _))
    have h3 := Int.emod_nonneg k hs.ne'
    have h4 := Int.emod_lt_of_pos k hs
    refine Int.dvd_of_emod_eq_zero ?_
    by_contra h5
    refine Nat.find_min hex (m := (k % s).toNat) (by omega) ⟨by omega, ?_⟩
    rwa [Int.toNat_of_nonneg h3]
  · rintro ⟨m, rfl⟩
    rw [zpow_mul]; exact Subgroup.zpow_mem _ h1 _

/-- One stretch of a line meets each coset of `E` on it exactly once. -/
lemma count_one {s : ℕ} (s0 : 0 < s) (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) {d : G}
    (hd : d ∈ Subgroup.closure ({b, c} : Set G)) (x : ZMod 2) [DecidablePred (· ∈ E a b)] :
    ∑ k ∈ Finset.range s, (if d * ρ ^ (k : ℤ) ∈ E a b then x else 0) = x := by
  obtain ⟨m, hm⟩ := form (m := 1) H.bb H.ρb (by rw [zpow_one, ← mul_assoc, H.bb, one_mul]) hd
  have e : ∀ k : ℕ, d * ρ ^ (k : ℤ) ∈ E a b ↔ (s : ℤ) ∣ m + k := by
    intro k
    rcases hm with rfl | rfl
    · rw [← zpow_add, hs]
    · rw [mul_assoc, Subgroup.mul_mem_cancel_left _ H.bE, ← zpow_add, hs]
  have hs' : (0 : ℤ) < s := by exact_mod_cast s0
  have h3 := Int.emod_nonneg (-m) hs'.ne'
  have h4 := Int.emod_lt_of_pos (-m) hs'
  have key : ∀ k ∈ Finset.range s, ((s : ℤ) ∣ m + k ↔ k = ((-m) % s).toNat) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h5 : (k : ℤ) % s = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [show m + k = (k : ℤ) - (-m) by ring, ← Int.modEq_iff_dvd, Int.ModEq]
    omega
  rw [Finset.sum_congr rfl fun k hk => by rw [if_congr ((e k).trans (key k hk)) rfl rfl],
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))]

variable {I : Finset ℕ} {g : ℕ → G}

lemma tog_E {e : G} (he : e ∈ E a b) (u : G) : Tog a b I g (u * e) ↔ Tog a b I g u := by
  simp only [Tog, ← mul_assoc, H.E_r he]
lemma tog_t (u : G) : Tog a b I g (t * u) ↔ Tog a b I g u := by simp only [Tog, H.E_t]
lemma tog_a (u : G) : Tog a b I g (u * a) ↔ Tog a b I g u := by
  have h1 : ∀ i, (g i)⁻¹ * (u * a) ∈ E a b ↔ (g i * a)⁻¹ * u ∈ E a b := by
    intro i
    have := H.E_a (g i * a) u
    rwa [H.raa] at this
  simp only [Tog, h1, H.E_a, or_comm]

lemma line_eq {g u : G} (h : g⁻¹ * u ∈ E a b) : (g : Line b c) = u :=
  QuotientGroup.eq.2 (H.E_le h)

lemma line_ne (g : G) : (g : Line b c) ≠ (g * a : G) := by
  intro h
  have := QuotientGroup.eq.1 h
  rw [← mul_assoc, inv_mul_cancel, one_mul] at this
  exact H.aD this

variable [Fintype G] [DecidableEq (Line b c)] (T : Tree a b c I g)
include T

open Classical in
/-- Sum over the switched cycles met in one stretch of the line of `y`. -/
lemma count {s : ℕ} (s0 : 0 < s) (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) (y : G)
    (φ : G → ZMod 2) (hφ' : ∀ e ∈ E a b, ∀ u, φ (u * e) = φ u) :
    ∑ k ∈ Finset.range s, (if Tog a b I g (y * ρ ^ (k : ℤ)) then φ (y * ρ ^ (k : ℤ)) else 0) =
    ∑ i ∈ I, ((if (g i : Line b c) = (y : Line b c) then φ (g i) else 0) +
      if ((g i * a : G) : Line b c) = (y : Line b c) then φ (g i * a) else 0) := by
  have hφ : ∀ h u, h⁻¹ * u ∈ E a b → φ u = φ h := by
    intro h u hv
    rw [← hφ' _ hv h, mul_inv_cancel_left]
  have ea : ∀ h u, (h * a)⁻¹ * u ∈ E a b → h⁻¹ * (u * a) ∈ E a b := fun h u hh => by
    have := (H.E_a (h * a) u).2 hh
    rwa [H.raa] at this
  have hpt : ∀ u, (if Tog a b I g u then φ u else 0) =
      ∑ i ∈ I, ((if (g i)⁻¹ * u ∈ E a b then φ (g i) else 0) +
        if (g i * a)⁻¹ * u ∈ E a b then φ (g i * a) else 0) := by
    intro u
    by_cases hu : Tog a b I g u
    · rw [ite_eq_left hu]
      obtain ⟨i, hi, hiu⟩ := hu
      rw [Finset.sum_eq_single_of_mem i hi]
      · rcases hiu with h | h
        · have h' : ¬ (g i * a)⁻¹ * u ∈ E a b := fun h' =>
            H.line_ne (g i) ((H.line_eq h).trans (H.line_eq h').symm)
          rw [ite_eq_left h, ite_eq_right h', add_zero, hφ _ _ h]
        · have h' : ¬ (g i)⁻¹ * u ∈ E a b := fun h' =>
            H.line_ne (g i) ((H.line_eq h').trans (H.line_eq h).symm)
          rw [ite_eq_right h', ite_eq_left h, zero_add, hφ _ _ h]
      · intro j hj hji
        have h1 : ¬ (g j)⁻¹ * u ∈ E a b := by
          intro h
          refine hji (T.simple j hj i hi ?_)
          have h2 := H.line_eq ((H.E_a _ _).2 h)
          rcases hiu with h3 | h3
          · exact Or.inl ⟨(H.line_eq h).trans (H.line_eq h3).symm,
              h2.trans (H.line_eq ((H.E_a _ _).2 h3)).symm⟩
          · exact Or.inr ⟨(H.line_eq h).trans (H.line_eq h3).symm,
              h2.trans (H.line_eq (ea _ _ h3)).symm⟩
        have h1' : ¬ (g j * a)⁻¹ * u ∈ E a b := by
          intro h
          refine hji (T.simple j hj i hi ?_)
          have h2 := H.line_eq (ea _ _ h)
          rcases hiu with h3 | h3
          · exact Or.inr ⟨h2.trans (H.line_eq ((H.E_a _ _).2 h3)).symm,
              (H.line_eq h).trans (H.line_eq h3).symm⟩
          · exact Or.inl ⟨h2.trans (H.line_eq (ea _ _ h3)).symm,
              (H.line_eq h).trans (H.line_eq h3).symm⟩
        rw [ite_eq_right h1, ite_eq_right h1', add_zero]
    · rw [ite_eq_right hu]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right fun h => hu ⟨i, hi, Or.inl h⟩, ite_eq_right fun h => hu ⟨i, hi, Or.inr h⟩, add_zero]
  have hline : ∀ h, ∑ k ∈ Finset.range s, (if h⁻¹ * (y * ρ ^ (k : ℤ)) ∈ E a b then φ h else 0) =
      if (h : Line b c) = (y : Line b c) then φ h else 0 := by
    intro h
    simp only [← mul_assoc h⁻¹ y]
    split_ifs with hl
    · exact H.count_one s0 hs (QuotientGroup.eq.1 hl) _
    · refine Finset.sum_eq_zero fun k _ => ite_eq_right fun hv => hl (QuotientGroup.eq.2 ?_)
      have := Subgroup.mul_mem _ (H.E_le hv) (Subgroup.inv_mem _ (H.ρ_mem k))
      rwa [mul_inv_cancel_right] at this
  simp only [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, hline, hline]

/-- The main step: a function that is constant along the 2-factor and changes by a constant `ε`
under `t` is constant. -/
theorem const_of_shift (f : G → ZMod 2) (hf : Good a b c I g f) (ε : ZMod 2)
    (hε : ∀ y, f (t * y) = f y + ε) (u v : G) : f u = f v := by
  classical
  have ft : ∀ y, f (y * t) = f y + ε := by
    intro y
    have e : y * t = (y * t * y⁻¹) * y := by group
    rw [e]
    rcases H.t_conj y with h | h <;> rw [h]
    · exact hε y
    · have := hε (t⁻¹ * y)
      rw [mul_inv_cancel_left] at this
      rw [this, add_assoc, two, add_zero]
  have fz : ∀ (i : ℤ) y, f (y * t ^ i) = f y + i * ε := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => intro y; rw [zpow_add_one, ← mul_assoc, ft, ih]; push_cast; ring
    | pred i ih =>
      intro y
      have h1 := ft (y * t ^ (-(i : ℤ) - 1))
      rw [mul_assoc y (t ^ (-(i : ℤ) - 1)) t, ← zpow_add_one, sub_add_cancel, ih] at h1
      have h2 : f (y * t ^ (-(i : ℤ) - 1)) = f y + ((-(i : ℤ) : ℤ) : ZMod 2) * ε + ε := by
        rw [h1, add_assoc, two, add_zero]
      rw [h2]; push_cast
      have := two ε
      linear_combination this
  -- the jumps of `f`
  set J : G → ZMod 2 := fun y => f y + f (y * b) with hJ
  have J0 : ∀ u, ¬ Tog a b I g u → J u = 0 := fun u hu => by simp only [hJ, hf.kb u hu]; exact two _
  have Jb : ∀ u, J (u * b) = J u := fun u => by simp only [hJ, H.rbb, add_comm]
  have Jt : ∀ (i : ℤ) u, J (u * t ^ i) = J u := fun i u => by
    simp only [hJ]
    rw [mul_assoc u (t ^ i) b, H.tb, ← mul_assoc, fz, fz]
    have := two ((i : ZMod 2) * ε)
    push_cast
    linear_combination (0 : ZMod 2) * this
  have JE : ∀ e ∈ E a b, ∀ u, J (u * e) = J u := by
    intro e he u
    obtain ⟨k, rfl | rfl⟩ := form H.bb H.tb H.aba_eq he
    · exact Jt k u
    · rw [← mul_assoc, Jt, Jb]
  have Ja : ∀ u, Tog a b I g u → J (u * a) = J u + ε := by
    intro u hu
    have e1 : f (u * a * b) = f (u * b) + ε := by
      have h1 : Tog a b I g (u * a * b) := (H.tog_E H.bE _).2 ((H.tog_a u).2 hu)
      rw [← hf.ka _ h1]
      have h2 : u * a * b * a = u * b * t ^ (-1 : ℤ) := by
        have h3 : u * (a * b * a) = u * (b * t ^ (-1 : ℤ)) := congrArg (u * ·) H.aba_eq
        rw [mul_assoc u b, ← h3]; simp only [mul_assoc]
      rw [h2, fz]
      push_cast; have := two ε; linear_combination -this
    simp only [hJ, hf.ka u hu, e1]; ring
  have step : ∀ y (n : ℕ), f (y * ρ ^ (n : ℤ)) = f y + ∑ k ∈ Finset.range n, J (y * ρ ^ (k : ℤ)) := by
    intro y n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : f (y * ρ ^ ((n + 1 : ℕ) : ℤ)) = f (y * ρ ^ (n : ℤ) * b) := by
        push_cast
        rw [zpow_add_one, ← mul_assoc, ← mul_assoc, hf.kc]
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, e, hJ]
      simp only
      rw [← add_assoc, two, zero_add]
  have tg : ∀ i ∈ I, Tog a b I g (g i) := fun i hi =>
    ⟨i, hi, Or.inl (by rw [inv_mul_cancel]; exact Subgroup.one_mem _)⟩
  obtain ⟨s, s0, hs⟩ := H.exists_s
  -- the shift along a line
  have shift : ∀ y, f (y * ρ ^ (s : ℤ)) = f y + ε := by
    have hsE := (hs s).2 (dvd_refl _)
    obtain ⟨i, hi⟩ := form H.bb H.tb H.aba_eq hsE
    have hi : ρ ^ (s : ℤ) = t ^ i := by
      refine hi.resolve_right fun h => ?_
      rw [H.t_eq, ← zpow_mul] at h
      refine H.ρ_ne_b (s - (-j * i)) ?_
      rw [zpow_sub, h, mul_inv_cancel_right]
    obtain ⟨m, hm⟩ := (hs (-j)).1 (by rw [← H.t_eq]; exact H.tE)
    have h1 : t = t ^ (i * m) := by
      rw [zpow_mul, ← hi, ← zpow_mul, ← hm, ← H.t_eq]
    have h2 := ft 1
    rw [h1, fz] at h2
    have h3 : ((i * m : ℤ) : ZMod 2) * ε = ε := add_left_cancel h2
    intro y
    rw [hi, fz]
    congr 1
    push_cast at h3
    generalize (i : ZMod 2) = x at *
    generalize (m : ZMod 2) = w at *
    clear * - h3
    revert x w ε; decide
  -- the sum of the jumps at a line is `ε`
  have lsum : ∀ p : Line b c, ∑ i ∈ I, ((if (g i : Line b c) = p then J (g i) else 0) +
      if ((g i * a : G) : Line b c) = p then J (g i) + ε else 0) = ε := by
    intro p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
    have h1 := step y s
    rw [shift] at h1
    have h1 := (add_left_cancel h1).symm
    rw [Finset.sum_congr rfl (g := fun k : ℕ => if Tog a b I g (y * ρ ^ (k : ℤ)) then
      J (y * ρ ^ (k : ℤ)) else 0) fun k _ => by
        split_ifs with h
        exacts [rfl, J0 _ h], H.count T s0 hs y J JE] at h1
    refine (Finset.sum_congr rfl fun i hi => ?_).trans h1
    rw [Ja _ (tg i hi)]
  -- hence `ε = 0`: there is one line more than there are switched cycles
  have ε0 : ε = 0 := by
    have h1 : ∑ p : Line b c, ε = ∑ p : Line b c, _ := Finset.sum_congr rfl fun p _ => (lsum p).symm
    rw [Finset.sum_comm] at h1
    have h2 : ∀ i ∈ I, ∑ p : Line b c, ((if (g i : Line b c) = p then J (g i) else 0) +
        if ((g i * a : G) : Line b c) = p then J (g i) + ε else 0) = ε := by
      intro i _
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true]
      rw [← add_assoc, two, zero_add]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← T.card, add_smul, one_smul] at h1
    exact add_eq_left.1 h1
  subst ε0
  have Jg : ∀ i ∈ I, J (g i) = 0 := T.acyclic (fun i => J (g i)) fun p => by
    simpa using lsum p
  have Jall : ∀ u, J u = 0 := by
    intro u
    by_cases hu : Tog a b I g u
    · obtain ⟨i, hi, hv⟩ := hu
      have inv : ∀ h u, h⁻¹ * u ∈ E a b → J u = J h := by
        intro h u hv
        rw [← JE _ hv h, mul_inv_cancel_left]
      rcases hv with hv | hv
      · rw [inv _ _ hv, Jg i hi]
      · rw [inv _ _ hv, Ja _ (tg i hi), Jg i hi, add_zero]
    · exact J0 u hu
  have hfb : ∀ u, f (u * b) = f u := by
    intro u
    have h1 : f u + f (u * b) = 0 := Jall u
    calc f (u * b) = (f u + f u) + f (u * b) := by rw [two, zero_add]
      _ = f u := by rw [add_assoc, h1, add_zero]
  have h3 : ∀ d ∈ Subgroup.closure ({b, c} : Set G), ∀ u, f (u * d) = f u := by
    intro d hd
    induction hd using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [hfb, hf.kc]
    | one => simp
    | mul x y _ _ hx hy => intro u; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro u; rw [← hx (u * x⁻¹), inv_mul_cancel_right]
  have hq : ∀ u v : G, (QuotientGroup.leftRel (Subgroup.closure ({b, c} : Set G))).r u v → f u = f v := by
    intro u v huv
    rw [← h3 _ (QuotientGroup.leftRel_apply.1 huv) u, mul_inv_cancel_left]
  exact T.conn (Quotient.lift f hq) (fun i hi => (hf.ka _ (tg i hi)).symm) (u : Line b c) (v : Line b c)

/-- If the order of `t` is a power of two, a function that is constant along the 2-factor is constant. -/
theorem const {m : ℕ} (hm : t ^ 2 ^ m = 1) (f : G → ZMod 2) (hf : Good a b c I g f) (u v : G) :
    f u = f v := by
  have tk : ∀ (k : ℕ) u, Tog a b I g (t ^ k * u) ↔ Tog a b I g u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro u; rw [pow_succ, mul_assoc, ih, H.tog_t]
  have good : ∀ (k : ℕ) (f : G → ZMod 2), Good a b c I g f →
      Good a b c I g fun y => f (t ^ k * y) + f y := by
    intro k f hf
    refine ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · simp only [← mul_assoc _ u, hf.kc]
    · simp only [← mul_assoc _ u]; rw [hf.ka _ ((tk k u).2 hu), hf.ka u hu]
    · simp only [← mul_assoc _ u]; rw [hf.kb _ fun h => hu ((tk k u).1 h), hf.kb u hu]
  have shift : ∀ (k : ℕ) (f : G → ZMod 2), (∀ u v, f (t ^ k * u) + f u = f (t ^ k * v) + f v) →
      ∀ y, f (t ^ k * y) = f y + (f (t ^ k * 1) + f 1) := by
    intro k f h y
    rw [← h y 1]
    have := two (f y)
    linear_combination -this
  have key : ∀ (k : ℕ) (f : G → ZMod 2), Good a b c I g f → (∀ y, f (t ^ 2 ^ k * y) = f y) →
      ∀ u v, f u = f v := by
    intro k
    induction k with
    | zero =>
      intro f hf h
      exact H.const_of_shift T f hf 0 fun y => by simpa using h y
    | succ k ih =>
      intro f hf h
      have h1 := shift _ f (ih _ (good (2 ^ k) f hf) fun y => by
        rw [← mul_assoc, ← pow_add, ← two_mul, ← pow_succ', h, add_comm])
      have h2 := shift 1 f (ih _ (good 1 f hf) fun y => by
        have e : t ^ 1 * (t ^ 2 ^ k * y) = t ^ 2 ^ k * (t ^ 1 * y) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm]
        rw [e, h1 (t ^ 1 * y), h1 y]
        have := two (f (t ^ 2 ^ k * 1) + f 1)
        linear_combination this)
      exact H.const_of_shift T f hf _ fun y => by simpa using h2 y
  exact key m f hf (fun y => by rw [hm, one_mul]) u v

end Setup
end TwoPower
