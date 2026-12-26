import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-! The group facts behind the zigzag: the dihedral group `D` and the set `C = D ∪ Dx ∪ Dx²`. -/

namespace Zigzag

universe u
variable {G : Type u} [Group G] {a x : G}

/-- The hypotheses of the open case, in the form used below. -/
structure Setup (a x : G) : Prop where
  a2 : a * a = 1
  t3 : a * x * (a * x) * (a * x) = 1
  gen : Subgroup.closure {a, x} = ⊤
  s4 : orderOf x % 4 = 2
  card4 : 4 ∣ Nat.card G
  a1 : a ≠ 1
  t1 : a * x ≠ 1

/-- The commutator of `a` and `x`. -/
def zz (a x : G) : G := a * x * a * x⁻¹

/-- A set closed under right multiplication by `a` and `ax` is everything. -/
lemma Setup.univ [Finite G] (H : Setup a x) {A : Set G} (hne : A.Nonempty)
    (ha : ∀ g ∈ A, g * a ∈ A) (ht : ∀ g ∈ A, g * (a * x) ∈ A) (g : G) : g ∈ A := by
  obtain ⟨g₀, h₀⟩ := hne
  have hx : ∀ g ∈ A, g * x ∈ A := fun g hg => by
    have := ht _ (ha g hg)
    rwa [mul_assoc, ← mul_assoc a a x, H.a2, one_mul] at this
  have key : ∀ y ∈ Subgroup.closure {a, x}, ∀ g ∈ A, g * y ∈ A := by
    intro y hy
    rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite] at hy
    induction hy using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      exacts [ha, hx]
    | one => intro g hg; rwa [mul_one]
    | mul y y' _ _ h h' => intro g hg; rw [← mul_assoc]; exact h' _ (h _ hg)
  have := key (g₀⁻¹ * g) (by rw [H.gen]; trivial) g₀ h₀
  simpa using this

lemma mem_eq {S : Subgroup G} {g h : G} (m : h ∈ S) (e : g = h) : g ∈ S := e ▸ m

namespace Setup
variable (H : Setup a x)
include H

lemma ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2

lemma aa (g : G) : g * a * a = g := by rw [mul_assoc, H.a2, mul_one]

lemma aat (g : G) : g * a * (a * x) = g * x := by rw [← mul_assoc, H.aa]

lemma ttt (g : G) : g * (a * x) * (a * x) * (a * x) = g := by
  have := H.t3
  rw [mul_assoc, mul_assoc, ← mul_assoc (a * x), this, mul_one]

lemma xax : x * a * x = a * x⁻¹ * a := by
  have : x * a * x = a⁻¹ * (a * x * (a * x) * (a * x)) * x⁻¹ * a⁻¹ := by group
  rw [this, H.t3, H.ai, mul_one]

lemma axa : a * x * a = x⁻¹ * a * x⁻¹ := by
  have : a * x * a = (a * x * (a * x) * (a * x)) * x⁻¹ * a⁻¹ * x⁻¹ := by group
  rw [this, H.t3, H.ai, one_mul]

omit H in
lemma z_x : zz a x * x = a * x * a := by simp [zz]

lemma z_xx : zz a x * (x * x) = x⁻¹ * a := by
  rw [← mul_assoc, z_x, mul_assoc a, mul_assoc a, H.xax, ← mul_assoc, ← mul_assoc, H.a2, one_mul]

lemma z_eq : zz a x = x⁻¹ * a * x⁻¹ * x⁻¹ := by rw [zz, H.axa]

lemma a_z : a * zz a x * a = (zz a x)⁻¹ := by
  simp only [zz, mul_inv_rev, inv_inv, H.ai, ← mul_assoc, H.a2, one_mul]

lemma a_zpow (i : ℤ) : a * zz a x ^ i = zz a x ^ (-i) * a := by
  have h : ∀ i : ℤ, (a * zz a x * a⁻¹) ^ i = a * zz a x ^ i * a⁻¹ := fun i => conj_zpow
  have := h i
  rw [H.ai, H.a_z, inv_zpow, ← zpow_neg] at this
  rw [this, H.aa]

lemma a_notMem_x [Finite G] : a ∉ Subgroup.zpowers x := by
  intro h
  have h1 : Subgroup.zpowers x = ⊤ := by
    rw [eq_top_iff, ← H.gen, Subgroup.closure_le]
    rintro y (rfl | rfl)
    exacts [h, Subgroup.mem_zpowers _]
  have h2 := H.card4
  rw [← Subgroup.card_top, ← h1, Nat.card_zpowers] at h2
  have := H.s4
  omega

lemma order_ge [Finite G] : 6 ≤ orderOf x := by
  have h4 := H.s4
  by_contra hlt
  have hs : orderOf x = 2 := by omega
  have hxx : x * x = 1 := by rw [← sq, ← hs, pow_orderOf_eq_one]
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_left hxx
  -- everything is `tⁱ` or `tⁱa`
  let f : Fin 3 × Bool → G := fun q => (a * x) ^ (q.1 : ℕ) * (if q.2 then a else 1)
  have hall : ∀ g : G, g ∈ Set.range f := by
    refine H.univ ⟨1, ⟨(0, false), by simp [f]⟩⟩ ?_ ?_
    · rintro _ ⟨⟨i, b⟩, rfl⟩
      cases b
      · exact ⟨(i, true), by simp [f]⟩
      · exact ⟨(i, false), by simp [f, mul_assoc, H.a2]⟩
    · have hta : a * (a * x) = (a * x) * (a * x) * a := by
        have h1 : (a * x) * (a * x) * a = a * (x * a * x) * a := by group
        rw [h1, H.xax, hxi]
        simp only [← mul_assoc, H.a2, one_mul]
        rw [mul_assoc, H.a2, mul_one]
      rintro _ ⟨⟨i, b⟩, rfl⟩
      cases b
      · fin_cases i
        · exact ⟨(1, false), by simp [f]⟩
        · exact ⟨(2, false), by simp [f, pow_two]⟩
        · exact ⟨(0, false), by simp [f, pow_two, H.t3]⟩
      · have h1 : f (i, true) * (a * x) = (a * x) ^ (i : ℕ) * (a * x) * (a * x) * a := by
          simp only [f, ite_true]
          rw [mul_assoc, hta]; simp only [mul_assoc]
        rw [h1]
        fin_cases i
        · exact ⟨(2, true), by simp [f, pow_two]⟩
        · exact ⟨(0, true), by simp [f, H.t3]⟩
        · refine ⟨(1, true), ?_⟩
          simp [f, pow_two, H.t3]
  have hcard : Nat.card G ≤ 6 := by
    have h1 : (Set.univ : Set G).ncard ≤ 6 := by
      rw [← Set.eq_univ_of_forall hall, ← Set.image_univ]
      refine (Set.ncard_image_le (Set.finite_univ)).trans ?_
      rw [Set.ncard_univ]; simp
    rwa [Set.ncard_univ] at h1
  have h3 : orderOf (a * x) = 3 := orderOf_eq_prime (by rw [pow_succ, pow_two]; exact H.t3) H.t1
  have h5 := orderOf_dvd_natCard (a * x)
  rw [h3] at h5
  have h6 := H.card4
  have h7 : 0 < Nat.card G := Nat.card_pos
  omega

lemma x_pow_ne [Finite G] {i : ℕ} (h0 : 0 < i) (h : i < 6) : x ^ i ≠ 1 := fun h1 =>
  absurd (Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one h1)) (by have := H.order_ge; omega)

lemma z_ne [Finite G] : zz a x ≠ 1 := by
  intro h
  have h1 : a * x = x * a := by
    have : a * x * a = x := by rw [← z_x, h, one_mul]
    calc a * x = a * x * a * a := (H.aa _).symm
      _ = x * a := by rw [this]
  have h2 := H.t3
  apply H.a_notMem_x
  have hc : Commute a x := h1
  have h3 : (a * x) ^ 3 = 1 := by rw [pow_succ, pow_two]; exact h2
  rw [hc.mul_pow, show a ^ 3 = a by rw [pow_succ, pow_two, H.a2, one_mul]] at h3
  rw [eq_inv_of_mul_eq_one_left h3]
  exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)

lemma a_notMem_z [Finite G] : a ∉ Subgroup.zpowers (zz a x) := by
  rintro ⟨i, hi⟩
  have hi : zz a x ^ i = a := hi
  have h1 : a * zz a x = zz a x * a := by
    have h0 := (Commute.refl (zz a x)).zpow_left i
    rw [hi] at h0; exact h0
  have h2 : zz a x * zz a x = 1 := by
    have := H.a_z
    rw [h1, H.aa] at this
    nth_rw 1 [this]; simp
  have h3 : a = zz a x := by
    rcases Int.even_or_odd' i with ⟨j, rfl | rfl⟩
    · exfalso; apply H.a1
      rw [← hi, zpow_mul, zpow_two, h2, one_zpow]
    · rw [zpow_add, zpow_mul, zpow_two, h2, one_zpow, one_mul, zpow_one] at hi
      exact hi.symm
  apply H.a1
  have h4 : x * a * x⁻¹ = 1 := by
    have : a * (x * a * x⁻¹) = a := by
      calc a * (x * a * x⁻¹) = zz a x := by simp only [zz, mul_assoc]
        _ = a := h3.symm
    simpa using this
  simpa using h4

/-- The dihedral group of the zigzag. -/
def D (H : Setup a x) : Subgroup G where
  carrier := {g | ∃ i : ℤ, g = zz a x ^ i ∨ g = zz a x ^ i * a}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
    · exact ⟨i + j, Or.inl (zpow_add _ _ _).symm⟩
    · exact ⟨i + j, Or.inr (by rw [zpow_add, mul_assoc])⟩
    · exact ⟨i - j, Or.inr (by rw [mul_assoc, H.a_zpow, ← mul_assoc, ← zpow_add]; rfl)⟩
    · refine ⟨i - j, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc a, H.a_zpow, H.aa, ← zpow_add]; rfl
  inv_mem' := by
    rintro _ ⟨i, rfl | rfl⟩
    · exact ⟨-i, Or.inl (zpow_neg _ _).symm⟩
    · exact ⟨i, Or.inr (by rw [mul_inv_rev, H.ai, ← zpow_neg, H.a_zpow, neg_neg])⟩

lemma mem_D {g : G} : g ∈ H.D ↔ ∃ i : ℤ, g = zz a x ^ i ∨ g = zz a x ^ i * a := Iff.rfl

lemma z_mem : zz a x ∈ H.D := ⟨1, by simp⟩
lemma a_mem : a ∈ H.D := ⟨0, by simp⟩
lemma zpow_mem (i : ℤ) : zz a x ^ i ∈ H.D := ⟨i, Or.inl rfl⟩

/-- An element of `D` whose square is not one is a power of `z`, so `a` inverts it. -/
lemma rot {g : G} (hg : g ∈ H.D) (h2 : g * g ≠ 1) : ∃ i : ℤ, g = zz a x ^ i := by
  obtain ⟨i, h | h⟩ := hg
  · exact ⟨i, h⟩
  · exfalso; apply h2
    rw [h, mul_assoc, ← mul_assoc a, H.a_zpow, H.aa, ← zpow_add]; simp

lemma a_inv_rot {g : G} {i : ℤ} (hg : g = zz a x ^ i) : a * g * a = g⁻¹ := by
  rw [hg, H.a_zpow, H.aa, zpow_neg]

lemma x_notMem [Finite G] : x ∉ H.D := by
  intro h
  obtain ⟨i, hi⟩ := H.rot h (by have := H.x_pow_ne (i := 2) (by omega) (by omega); rwa [sq] at this)
  have h1 := H.a_inv_rot hi
  rw [H.axa, mul_assoc] at h1
  apply H.a_notMem_x
  have h2 : a = x := by
    have h3 : a * x⁻¹ = 1 := by simpa using h1
    exact mul_inv_eq_one.1 h3
  rw [h2]; exact Subgroup.mem_zpowers _

lemma xx_notMem [Finite G] : x * x ∉ H.D := by
  intro h
  obtain ⟨i, hi⟩ := H.rot h (by
    have := H.x_pow_ne (i := 4) (by omega) (by omega)
    rwa [show x ^ 4 = x * x * (x * x) by simp [pow_succ, mul_assoc]] at this)
  have h1 := H.a_inv_rot hi
  have h2 : a * (x * x) * a = x⁻¹ * (a * (x * x)⁻¹ * a) * x⁻¹ := by
    calc a * (x * x) * a = (a * x * a) * (a⁻¹ * a⁻¹) * (a * x * a) := by group
      _ = (x⁻¹ * a * x⁻¹) * (x⁻¹ * a * x⁻¹) := by rw [H.ai, H.a2, mul_one, H.axa]
      _ = _ := by group
  rw [h2] at h1
  have h3 : a * (x * x)⁻¹ * a = 1 := by
    have h4 : a * (x * x)⁻¹ * a = x * (x⁻¹ * (a * (x * x)⁻¹ * a) * x⁻¹) * x := by group
    rw [h4, h1]; group
  have h5 := H.x_pow_ne (i := 2) (by omega) (by omega)
  apply h5
  have h6 : (x * x)⁻¹ = a⁻¹ * (a * (x * x)⁻¹ * a) * a⁻¹ := by group
  rw [h3, mul_one, H.ai, H.a2, inv_eq_one] at h6
  rwa [sq]

/-- The union of the cosets `D`, `Dx`, `Dx²`: the arcs of the hexagon graph at the zigzag. -/
def C (H : Setup a x) : Set G := {g | ∃ d ∈ H.D, g = d ∨ g = d * x ∨ g = d * (x * x)}

lemma D_C {d g : G} (hd : d ∈ H.D) (hg : g ∈ H.C) : d * g ∈ H.C := by
  obtain ⟨e, he, h⟩ := hg
  refine ⟨d * e, H.D.mul_mem hd he, ?_⟩
  rcases h with rfl | rfl | rfl <;> simp [mul_assoc]

lemma D_C_iff {d g : G} (hd : d ∈ H.D) : d * g ∈ H.C ↔ g ∈ H.C :=
  ⟨fun h => by simpa using H.D_C (H.D.inv_mem hd) h, H.D_C hd⟩

lemma xx_ax : x * x * (a * x) = (zz a x)⁻¹ := by
  have h1 : zz a x * (x * x) * (a * x) = 1 := by
    rw [H.z_xx, H.aat]; simp
  rw [mul_assoc] at h1
  exact (inv_eq_of_mul_eq_one_right h1).symm

lemma x_ax : x * (a * x) = a * zz a x * (x * x) := by
  rw [mul_assoc a, H.z_xx, ← mul_assoc, H.xax, ← mul_assoc]

lemma x_a : x * a = a * zz a x * x := by
  rw [mul_assoc, z_x, ← mul_assoc, ← mul_assoc, H.a2, one_mul]

lemma xx_a : x * x * a = (zz a x)⁻¹ * x⁻¹ := by
  rw [← H.xx_ax]; group

lemma C_t {g : G} (hg : g ∈ H.C) : g * (a * x) ∈ H.C := by
  obtain ⟨d, hd, rfl | rfl | rfl⟩ := hg
  · exact ⟨g * a, H.D.mul_mem hd H.a_mem, by simp [mul_assoc]⟩
  · refine ⟨d * (a * zz a x), H.D.mul_mem hd (H.D.mul_mem H.a_mem H.z_mem), ?_⟩
    right; right; rw [mul_assoc, H.x_ax]; simp only [mul_assoc]
  · refine ⟨d * (zz a x)⁻¹, H.D.mul_mem hd (H.D.inv_mem H.z_mem), Or.inl ?_⟩
    rw [mul_assoc, H.xx_ax]

lemma C_t_iff {g : G} : g * (a * x) ∈ H.C ↔ g ∈ H.C :=
  ⟨fun h => by have := H.C_t (H.C_t h); rwa [H.ttt] at this, H.C_t⟩

lemma D_mem_C {d : G} (hd : d ∈ H.D) : d ∈ H.C := ⟨d, hd, Or.inl rfl⟩

lemma Dx_a {d : G} (hd : d ∈ H.D) : ∃ d' ∈ H.D, d * x * a = d' * x :=
  ⟨d * (a * zz a x), H.D.mul_mem hd (H.D.mul_mem H.a_mem H.z_mem), by
    rw [mul_assoc, H.x_a]; simp only [mul_assoc]⟩

lemma disj1 [Finite G] {d e : G} (hd : d ∈ H.D) (he : e ∈ H.D) : d ≠ e * x := fun h =>
  H.x_notMem (mem_eq (H.D.mul_mem (H.D.inv_mem he) hd) (by rw [h]; group))

lemma disj2 [Finite G] {d e : G} (hd : d ∈ H.D) (he : e ∈ H.D) : d ≠ e * (x * x) := fun h =>
  H.xx_notMem (mem_eq (H.D.mul_mem (H.D.inv_mem he) hd) (by rw [h]; group))

lemma disj3 [Finite G] {d e : G} (hd : d ∈ H.D) (he : e ∈ H.D) : d * x ≠ e * (x * x) := fun h =>
  H.disj1 hd he (by rw [← mul_assoc] at h; exact mul_right_cancel h)

lemma card_D [Finite G] : Nat.card H.D = 2 * orderOf (zz a x) := by
  let f : Subgroup.zpowers (zz a x) × Bool → H.D := fun q =>
    ⟨q.1 * (if q.2 then a else 1), by
      obtain ⟨⟨_, i, rfl⟩, b⟩ := q
      cases b
      · exact ⟨i, Or.inl (by simp)⟩
      · exact ⟨i, Or.inr (by simp)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨p, hp⟩, b⟩ ⟨⟨q, hq⟩, c⟩ h
      have h : p * (if b then a else 1) = q * (if c then a else 1) := congrArg Subtype.val h
      cases b <;> cases c
      · simp at h; subst h; rfl
      · exfalso; simp at h
        exact H.a_notMem_z (mem_eq (Subgroup.mul_mem _ (Subgroup.inv_mem _ hq) hp) (by rw [h]; group))
      · exfalso; simp at h
        exact H.a_notMem_z (mem_eq (Subgroup.mul_mem _ (Subgroup.inv_mem _ hp) hq) (by rw [← h]; group))
      · simp at h; subst h; rfl
    · rintro ⟨g, i, rfl | rfl⟩
      · exact ⟨(⟨_, i, rfl⟩, false), Subtype.ext (by simp [f])⟩
      · exact ⟨(⟨_, i, rfl⟩, true), Subtype.ext (by simp [f])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_zpowers, mul_comm]
  simp

lemma ncard_C [Finite G] : H.C.ncard = 3 * Nat.card H.D := by
  have h1 : H.C = (H.D : Set G) ∪ ((fun g => g * x) '' H.D ∪ (fun g => g * (x * x)) '' H.D) := by
    ext g
    simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨d, hd, rfl | rfl | rfl⟩
      exacts [Or.inl hd, Or.inr (Or.inl ⟨d, hd, rfl⟩), Or.inr (Or.inr ⟨d, hd, rfl⟩)]
    · rintro (hd | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      exacts [⟨g, hd, by simp⟩, ⟨d, hd, by simp⟩, ⟨d, hd, by simp⟩]
  have h2 : (H.D : Set G).ncard = Nat.card H.D := rfl
  rw [h1, Set.ncard_union_eq, Set.ncard_union_eq,
    Set.ncard_image_of_injective _ (mul_left_injective _),
    Set.ncard_image_of_injective _ (mul_left_injective _), h2]
  · ring
  · rw [Set.disjoint_left]
    rintro _ ⟨d, hd, rfl⟩ ⟨e, he, h⟩
    exact H.disj3 hd he h.symm
  · rw [Set.disjoint_left]
    rintro d hd (⟨e, he, h⟩ | ⟨e, he, h⟩)
    exacts [H.disj1 hd he h.symm, H.disj2 hd he h.symm]

/-- Lemma 2: the third edges at the zigzag leave it. -/
lemma xxx_notMem [Finite G] : x * x * x ∉ H.D := by
  intro h
  set z := zz a x with hz
  -- then the zigzag is everything
  have hxi : x⁻¹ ∈ H.C := ⟨(x * x * x)⁻¹, H.D.inv_mem h, by right; right; group⟩
  have huniv : H.C = Set.univ := by
    refine Set.eq_univ_of_forall (H.univ ⟨1, H.D_mem_C H.D.one_mem⟩ ?_ fun g hg => H.C_t hg)
    rintro _ ⟨d, hd, rfl | rfl | rfl⟩
    · exact H.D_mem_C (H.D.mul_mem hd H.a_mem)
    · obtain ⟨d', hd', h'⟩ := H.Dx_a hd
      exact ⟨d', hd', Or.inr (Or.inl h')⟩
    · rw [mul_assoc, H.xx_a, ← mul_assoc]
      exact H.D_C (H.D.mul_mem hd (H.D.inv_mem H.z_mem)) hxi
  have hcard : Nat.card G = 6 * orderOf z := by
    rw [← Set.ncard_univ, ← huniv, H.ncard_C, H.card_D]; ring
  set y := x⁻¹ * a * x with hy
  have hy1 : y = (x * x * x)⁻¹ * z⁻¹ := by
    have : z⁻¹ = x * x * a * x := by rw [← H.xx_ax]; group
    rw [this, hy]; group
  have hyD : y ∈ H.D := by
    rw [hy1]; exact H.D.mul_mem (H.D.inv_mem h) (H.D.inv_mem H.z_mem)
  have hyy : y * y = 1 := by
    have : y * y = x⁻¹ * (a * a) * x := by rw [hy]; group
    rw [this, H.a2]; group
  have hy0 : y ≠ 1 := fun h0 => H.a1 (by
    have : a = x * y * x⁻¹ := by rw [hy]; group
    rw [this, h0]; group)
  have hxz : x⁻¹ * z * x = y * a := by rw [hz, hy, zz]; group
  obtain ⟨j, hj | hj⟩ := hyD
  · -- `y` is a rotation
    have hya : a * y = y * a := by
      have h1 := H.a_inv_rot hj
      rw [inv_eq_of_mul_eq_one_left hyy] at h1
      calc a * y = a * y * a * a := (H.aa _).symm
        _ = y * a := by rw [h1]
    have h1 : (y * a) * (y * a) = 1 := by
      calc (y * a) * (y * a) = y * (a * y) * a := by group
        _ = y * y * (a * a) := by rw [hya]; group
        _ = 1 := by rw [hyy, H.a2, one_mul]
    have hzz : z * z = 1 := by
      have : z * z = x * ((x⁻¹ * z * x) * (x⁻¹ * z * x)) * x⁻¹ := by group
      rw [this, hxz, h1]; group
    have hyz : y = z := by
      rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
      · exfalso; apply hy0
        rw [hj, zpow_mul, zpow_two, hzz, one_zpow]
      · rw [hj, zpow_add, zpow_mul, zpow_two, hzz, one_zpow, one_mul, zpow_one]
    have h3 := H.x_pow_ne (i := 3) (by omega) (by omega)
    apply h3
    have h4 : (x * x * x)⁻¹ = y * z := by rw [hy1]; group
    rw [hyz, hzz, inv_eq_one] at h4
    rw [pow_succ, pow_two]; exact h4
  · -- `y` is a reflection
    have e1 : x⁻¹ * z * x = z ^ j := by rw [hxz, hj, H.aa]
    set t := a * x with ht
    have t1 : ∀ i : ℤ, t⁻¹ * z ^ i * t = z ^ (-j * i) := by
      intro i
      have : t⁻¹ * z ^ i * t = x⁻¹ * (a⁻¹ * z ^ i * a) * x := by rw [ht]; group
      rw [this, H.ai, H.a_zpow, H.aa]
      have h5 : x⁻¹ * z ^ (-i) * x = (x⁻¹ * z * x) ^ (-i) := by
        have := (conj_zpow (a := x⁻¹) (b := z) (i := -i)).symm
        simpa using this
      rw [h5, e1, ← zpow_mul]
      congr 1; ring
    have t2 : t⁻¹ * a * t = z ^ j * a := by
      rw [← hj, hy, ht]
      have : (a * x)⁻¹ * a * (a * x) = x⁻¹ * (a⁻¹ * a * a) * x := by group
      rw [this]; group
    have t3 : t * t * t = 1 := H.t3
    have c : ∀ g : G, t⁻¹ * (t⁻¹ * (t⁻¹ * g * t) * t) * t = g := by
      intro g
      have : t⁻¹ * (t⁻¹ * (t⁻¹ * g * t) * t) * t = (t * t * t)⁻¹ * g * (t * t * t) := by group
      rw [this, t3]; simp
    have s1 : ∀ i : ℤ, t⁻¹ * (z ^ i * a) * t = z ^ (-j * i + j) * a := by
      intro i
      have : t⁻¹ * (z ^ i * a) * t = (t⁻¹ * z ^ i * t) * (t⁻¹ * a * t) := by group
      rw [this, t1, t2, ← mul_assoc, ← zpow_add]
    have e2 : z ^ (-j * (-j * j + j) + j) = 1 := by
      have := c a
      rw [t2, s1, s1] at this
      simpa using this
    have e3 : z ^ (-j * (-j * (-j * 1)) - 1) = 1 := by
      have := c (z ^ (1 : ℤ))
      rw [t1, t1, t1] at this
      rw [zpow_sub, this]; simp
    have e4 : z ^ (j * j - j + 1) = 1 := by
      have : j * j - j + 1 = -((-j * (-j * j + j) + j) + (-j * (-j * (-j * 1)) - 1)) := by ring
      rw [this, zpow_neg, zpow_add, e2, e3]; simp
    have h6 := orderOf_dvd_iff_zpow_eq_one.2 e4
    have h7 := H.card4
    rw [hcard] at h7
    have h8 : (2 : ℤ) ∣ orderOf z := by
      have : 2 ∣ orderOf z := by omega
      exact_mod_cast this
    have h9 := h8.trans h6
    rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have : 2 * i * (2 * i) - 2 * i + 1 = 2 * (2 * i * i - i) + 1 := by ring
      omega
    · have : (2 * i + 1) * (2 * i + 1) - (2 * i + 1) + 1 = 2 * (2 * i * i + i) + 1 := by ring
      omega

/-- The outer ends of the third edges are off the zigzag. -/
lemma xi_notMem [Finite G] {d : G} (hd : d ∈ H.D) : d * x⁻¹ ∉ H.C := by
  rw [H.D_C_iff hd]
  rintro ⟨e, he, h | h | h⟩
  · exact H.x_notMem (mem_eq (H.D.inv_mem he) (by rw [← h]; group))
  · exact H.xx_notMem (mem_eq (H.D.inv_mem he)
      (by rw [eq_mul_inv_of_mul_eq h.symm]; simp))
  · exact H.xxx_notMem (mem_eq (H.D.inv_mem he)
      (by rw [eq_mul_inv_of_mul_eq h.symm]; simp))

/-- Off the zigzag, an edge reaches the zigzag exactly at `Dx⁻¹`. -/
lemma site_iff [Finite G] {g : G} (hg : g ∉ H.C) :
    g * a ∈ H.C ↔ ∃ d ∈ H.D, g = d * x⁻¹ := by
  constructor
  · rintro ⟨d, hd, h | h | h⟩
    · exact absurd (by rw [← H.aa g, h]; exact H.D_mem_C (H.D.mul_mem hd H.a_mem)) hg
    · obtain ⟨d', hd', h'⟩ := H.Dx_a hd
      exact absurd (by rw [← H.aa g, h]; exact ⟨d', hd', Or.inr (Or.inl h')⟩) hg
    · refine ⟨d * (zz a x)⁻¹, H.D.mul_mem hd (H.D.inv_mem H.z_mem), ?_⟩
      rw [← H.aa g, h, mul_assoc, H.xx_a, mul_assoc]
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d * zz a x, H.D.mul_mem hd H.z_mem, Or.inr (Or.inr ?_)⟩
    rw [mul_assoc, mul_assoc, H.z_xx]

end Setup
end Zigzag
