import EvenAll.Sheet

/-! A sheet is cut by many triples if the exchange `κ` of the two vertices over a point is the
square of a symmetry `χ`. Then `χ` maps a sheet `A` to a sheet that is almost `A` or almost its
complement, and in both cases `χ² = κ` maps `A` almost to itself, which is false. -/

namespace EvenAll

universe u

open Finset HardCase Explode
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

/-- `χ` is a symmetry of the double cover with `χ² = κ`. -/
structure Root (π : V' → V) (τ : T → Finset V') (κ : V' → V') (χ : V' → V') (χT : T → T) :
    Prop where
  inj : Function.Injective χ
  surjT : Function.Surjective χT
  tau : ∀ t, τ (χT t) = (τ t).image χ
  sq : ∀ x, χ (χ x) = κ x
  fib : ∀ x y, π (χ x) = π (χ y) ↔ π x = π y

variable {χ : V' → V'} {χT : T → T}

lemma Root.out_image (R : Root π τ κ χ χT) (S : Finset V') :
    out π (S.image χ) = (out π S).image χ := by
  ext y
  obtain ⟨x, rfl⟩ := Finite.surjective_of_injective R.inj y
  rw [R.inj.mem_finset_image, mem_out, mem_out]
  constructor
  · intro h z hz hzx
    exact h _ (mem_image_of_mem _ hz) ((R.fib z x).2 hzx)
  · intro h z hz hzx
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hz
    exact h z' hz' ((R.fib z' x).1 hzx)

lemma Root.card_out (R : Root π τ κ χ χT) (S : Finset V') :
    (out π (S.image χ)).card = (out π S).card := by
  rw [R.out_image, card_image_of_injective _ R.inj]

lemma Root.compl_image (R : Root π τ κ χ χT) (S : Finset V') : (S.image χ)ᶜ = Sᶜ.image χ := by
  ext y
  obtain ⟨x, rfl⟩ := Finite.surjective_of_injective R.inj y
  rw [mem_compl, R.inj.mem_finset_image, R.inj.mem_finset_image, mem_compl]

lemma mem_image_kappa (E : Dbl σ w τ π κ kT) {A : Finset V'} {y : V'} (h : w (π y) = 2) :
    y ∈ A.image κ ↔ κ y ∈ A := by
  constructor
  · rintro h'
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h'
    rw [E.pk] at h
    rwa [E.kk h]
  · intro h'
    exact mem_image.2 ⟨κ y, h', E.kk h⟩

lemma Root.mem_sq (R : Root π τ κ χ χT) {A : Finset V'} {y : V'} :
    y ∈ (A ∩ A.image χ).image χ ↔ y ∈ A.image χ ∧ y ∈ A.image κ := by
  constructor
  · rintro h
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    obtain ⟨hzA, hzc⟩ := mem_inter.1 hz
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hzc
    exact ⟨mem_image_of_mem _ hzA, mem_image.2 ⟨z', hz', (R.sq z').symm⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h1
    obtain ⟨z'', hz'', he⟩ := mem_image.1 h2
    rw [← R.sq] at he
    have := R.inj he
    exact mem_image.2 ⟨z, mem_inter.2 ⟨hz, mem_image.2 ⟨z'', hz'', this⟩⟩, rfl⟩

/-- **Sheets and square roots of `κ`.** -/
lemma sheet_root (E : Dbl σ w τ π κ kT) (hw : ∀ x, w x = 1 ∨ w x = 2) (R : Root π τ κ χ χT)
    (htot : 2 * n ≤ Fintype.card V')
    (hcut : ∀ B : Finset V, n ≤ 100 * ∑ x ∈ B, w x → n ≤ 100 * ∑ x ∈ Bᶜ, w x →
      u * (400 * n) ≤ cutc σ B)
    (A : Finset V') (h1 : 100 * (out π A).card < n) (h2 : 100 * (out π Aᶜ).card < n) :
    u * (100 * n) ≤ cutc τ A := by
  by_contra hlt
  push Not at hlt
  -- the dichotomy for sets with a small cut
  have dich : ∀ S : Finset V', cutc τ S < u * (200 * n) →
      100 * (Fintype.card V' - (out π S).card) < n ∨ 100 * (out π S).card < n := by
    intro S hS
    by_contra h
    push Not at h
    have e1 := sum_image_out E hw S
    have e2 := card_out E hw S
    have h3 := hcut (S.image π) (by omega) (by omega)
    have h4 := (E.cut hw S).2
    change cutc σ (S.image π) ≤ 2 * cutc τ S at h4
    have : u * (400 * n) = 2 * (u * (200 * n)) := by ring
    omega
  set χA := A.image χ with hχA
  have c1 : cutc τ χA ≤ cutc τ A := cutc_image R.surjT R.tau R.inj A
  set E1 := A ∩ χA with hE1
  have c2 : cutc τ E1 ≤ 2 * cutc τ A := (cutc_inter (τ := τ) A χA).trans (by omega)
  set E2 := E1.image χ with hE2
  have c3 : cutc τ E2 ≤ cutc τ E1 := cutc_image R.surjT R.tau R.inj E1
  have e100 : u * (200 * n) = 2 * (u * (100 * n)) := by ring
  have d1 := dich E1 (by omega)
  have oc : (out π E2).card = (out π E1).card := R.card_out E1
  have o3 : (out π χA).card = (out π A).card := R.card_out A
  have o4 : (out π χAᶜ).card = (out π Aᶜ).card := by rw [hχA, R.compl_image, R.card_out]
  -- the good vertices
  set Gd := (out π A ∪ out π Aᶜ ∪ out π χA ∪ out π χAᶜ)ᶜ with hGd
  have hGc : Fintype.card V' ≤ Gd.card + (out π A).card + (out π Aᶜ).card + (out π χA).card +
      (out π χAᶜ).card := by
    have := card_add_card_compl (out π A ∪ out π Aᶜ ∪ out π χA ∪ out π χAᶜ)
    have := card_union_le (out π A ∪ out π Aᶜ ∪ out π χA) (out π χAᶜ)
    have := card_union_le (out π A ∪ out π Aᶜ) (out π χA)
    have := card_union_le (out π A) (out π Aᶜ)
    rw [hGd]; omega
  have key : ∀ x ∈ Gd, (x ∈ out π E1 ↔ x ∉ out π E2) := by
    intro x hx
    simp only [hGd, mem_compl, mem_union, not_or] at hx
    obtain ⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩ := hx
    obtain ⟨hw2, hA⟩ := good E hw ha1 ha2
    obtain ⟨-, hC⟩ := good E hw ha3 ha4
    have hw2' : w (π (κ x)) = 2 := by rw [E.pk]; exact hw2
    have k1 : x ∈ E1 ↔ x ∈ A ∧ x ∈ χA := mem_inter
    have k2 : κ x ∈ E1 ↔ κ x ∈ A ∧ κ x ∈ χA := mem_inter
    have k3 : x ∈ E2 ↔ x ∈ χA ∧ κ x ∈ A := by
      rw [hE2, hE1, R.mem_sq, mem_image_kappa E hw2]
    have k4 : κ x ∈ E2 ↔ κ x ∈ χA ∧ x ∈ A := by
      rw [hE2, hE1, R.mem_sq, mem_image_kappa E hw2', E.kk hw2]
    rw [mem_out_two E hw2, mem_out_two E hw2, k1, k2, k3, k4]
    have np : κ x ∈ A ↔ x ∉ A := ⟨fun h h' => hA.1 h' h, fun h => not_not.1 (mt hA.2 h)⟩
    have nq : κ x ∈ χA ↔ x ∉ χA := ⟨fun h h' => hC.1 h' h, fun h => not_not.1 (mt hC.2 h)⟩
    rw [np, nq]
    by_cases p : x ∈ A <;> by_cases q : x ∈ χA <;> simp [p, q]
  have s1 : Gd.card ≤ (out π E1).card + (out π E2).card := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    by_cases h : x ∈ out π E1
    · exact mem_union_left _ h
    · exact mem_union_right _ (not_not.1 fun h' => h ((key x hx).2 h'))
  have s2 : Gd.card ≤ (out π E1)ᶜ.card + (out π E2)ᶜ.card := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    by_cases h : x ∈ out π E1
    · exact mem_union_right _ (mem_compl.2 ((key x hx).1 h))
    · exact mem_union_left _ (mem_compl.2 h)
  rw [card_compl (out π E1), card_compl (out π E2)] at s2
  have := card_le_univ (out π E1)
  omega

end EvenAll
