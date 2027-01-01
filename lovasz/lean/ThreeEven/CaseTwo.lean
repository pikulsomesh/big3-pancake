import ThreeEven.Pick

/-! The case in which no hexagon away from `D` has two neighbours of `D` (`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase Explode EvenOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open ThreeRefl (Down nu π_nu)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℤ}

/-- A set of hexagons that is closed under the kernel gives a state of the quotient. -/
lemma exists_st {Q : Type u} [Group Q] {φ : G →* Q} (D' : Subgroup Q) (hφ : Function.Surjective φ)
    (H : Pts a b c D) {O : G → Prop} (v : Fin 3)
    (hO : ∀ x u, φ u = 1 → (O (u * x) ↔ O x)) (ha : ∀ x, O x → O (x * a)) (hb : ∀ x, O x → O (x * b)) :
    ∃ st : Q → Fin 3, Hst (φ a) (φ b) D' st ∧ ∀ x, st (φ x) = if O x then v else 2 := by
  have key : ∀ x, (∃ y, φ y = φ x ∧ O y) ↔ O x := fun x => by
    refine ⟨?_, fun h => ⟨x, rfl, h⟩⟩
    rintro ⟨y, h1, h2⟩
    have h3 := (hO x (y * x⁻¹) (by rw [map_mul, map_inv, h1, mul_inv_cancel])).1
    rw [inv_mul_cancel_right] at h3
    exact h3 h2
  have ha' : ∀ x, O (x * a) ↔ O x := fun x => ⟨fun h => by have := ha _ h; rwa [H.aa] at this, ha x⟩
  have hb' : ∀ x, O (x * b) ↔ O x := fun x => ⟨fun h => by have := hb _ h; rwa [H.bb] at this, hb x⟩
  have h1 : ∀ x, (if ∃ y, φ y = φ x ∧ O y then v else 2 : Fin 3) = if O x then v else 2 := fun x => by
    rw [if_congr (key x) rfl rfl]
  refine ⟨fun y => if ∃ x, φ x = y ∧ O x then v else 2, fun y _ => ?_, h1⟩
  obtain ⟨x, rfl⟩ := hφ y
  simp only [← map_mul]
  rw [h1, h1, h1, if_congr (ha' x) rfl rfl, if_congr ((hb' _).trans ((ha' _).trans (hb' x))) rfl rfl]
  exact ⟨rfl, rfl⟩

section
variable (H : Pts a b c D) (R : Ref a b c D n)
include H

/-- A vertex of a hexagon at `D` is in `D` or at a neighbour of `D`. -/
lemma tri_cases {x : G} (h : ((1 : G) : G ⧸ D) ∈ tri a b D x) :
    x ∈ D ∨ ∃ d ∈ D, x = d * a ∨ x = d * a * b := by
  rcases (one_mem_tri H).1 h with h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, h, Or.inl (by rw [H.aa])⟩
  · exact Or.inr ⟨_, h, Or.inr (by rw [H.aa, H.bb])⟩

include R

/-- The neighbours of `D` are `sᵉaD`. -/
lemma nbr_form {d : G} (hd : d ∈ D) : ∃ e : ℤ, ((d * a : G) : G ⧸ D) = ((c * b) ^ e * a : G) := by
  obtain ⟨j, rfl | rfl⟩ := D_form H hd
  · exact ⟨j, rfl⟩
  · refine ⟨j + 1 - n, ?_⟩
    have e : (c * b) ^ j * c * a = (c * b) ^ (j + 1 - n) * a * ((c * b) ^ (-n) * b) := by
      have h1 := sc H (j + 1)
      rw [add_sub_cancel_right] at h1
      rw [← h1, ba' H R, ← zpow_add, ← sub_eq_add_neg, mul_assoc _ _ b]
    rw [e]
    exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (s_mem H _) H.b_mem)

/-- If no hexagon away from `D` has two neighbours of `D`, the point `sⁱa s^q aD` is not a neighbour of `D`. -/
lemma pt_ne (hS : ¬ Special a b c D n) {i q e : ℤ} (hq : ¬ n ∣ q) :
    pt a b c D i q ≠ ((c * b) ^ e * a : G) := fun h => by
  have h1 := QuotientGroup.eq.1 h.symm
  refine hS ⟨-q, e - i, fun h2 => hq (dvd_neg.1 h2), ?_⟩
  have h2 := D.inv_mem h1
  have e1 : (((c * b) ^ e * a)⁻¹ * ((c * b) ^ i * a * (c * b) ^ q * a))⁻¹ =
      a * (c * b) ^ (-q) * a * (c * b) ^ (e - i) * a := by
    rw [show e - i = -i + e by ring, zpow_add, zpow_neg, zpow_neg]
    simp only [mul_inv_rev, ia H, inv_inv, mul_assoc]
  rwa [e1] at h2

lemma pt_ne_one {i q : ℤ} (hq : ¬ n ∣ q) : pt a b c D i q ≠ ((1 : G) : G ⧸ D) := fun h => by
  have h1 : (c * b) ^ i * a * (c * b) ^ q * a ∈ D := by
    have := QuotientGroup.eq.1 h.symm; rwa [inv_one, one_mul] at this
  have h2 : (c * b) ^ i * (a * (c * b) ^ q * a) ∈ D := by simpa only [mul_assoc] using h1
  exact hq ((Dvd.intro_left 2 rfl).trans ((R.rot q).1 ((D.mul_mem_cancel_left (s_mem H i)).1 h2)))

/-- Away from `D`. -/
lemma free_out (hS : ¬ Special a b c D n) {x : G} {i q : ℤ} (hq : ¬ n ∣ q) (hx : (x : G ⧸ D) = pt a b c D i q) :
    ((1 : G) : G ⧸ D) ∉ tri a b D x := fun h => by
  rcases tri_cases H h with h1 | ⟨d, hd, h1⟩
  · refine pt_ne_one H R hq (hx.symm.trans ?_)
    rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]; exact h1
  · obtain ⟨e, he⟩ := nbr_form H R hd
    refine pt_ne H R hS hq (hx.symm.trans ((?_ : (x : G ⧸ D) = (d * a : G)).trans he))
    rcases h1 with rfl | rfl
    exacts [rfl, QuotientGroup.mk_mul_of_mem _ H.b_mem]

end

section
variable (H : Pts a b c D) (R : Ref a b c D n) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (hS : ¬ Special a b c D n) {ι : Type*} {i p : ι → ℤ}
  (hp : ∀ j, 0 < p j ∧ p j < n)
  (hdis : ∀ j l, j ≠ l → ∀ q q' : ℤ, n ∣ q - p j → n ∣ q' - p l → pt a b c D (i j) q ≠ pt a b c D (i l) q')

/-- The vertices of the chosen hexagons and of their images under the reflection. -/
def Ov (a b c : G) (n : ℤ) (i p : ι → ℤ) (g : G) : Prop :=
  ∃ j, ∃ q : ℤ, ∃ h, n ∣ q - p j ∧ Six a b h ∧ g = (c * b) ^ (i j) * a * (c * b) ^ q * h

include H

lemma Ov.mul_a {g : G} (h : Ov a b c n i p g) : Ov a b c n i p (g * a) := by
  obtain ⟨j, q, h, h1, h2, rfl⟩ := h
  exact ⟨j, q, h * a, h1, h2.mul_a H, by simp only [mul_assoc]⟩

lemma Ov.mul_b {g : G} (h : Ov a b c n i p g) : Ov a b c n i p (g * b) := by
  obtain ⟨j, q, h, h1, h2, rfl⟩ := h
  exact ⟨j, q, h * b, h1, h2.mul_b H, by simp only [mul_assoc]⟩

include R

omit H in
lemma nd {j : ι} (hp : ∀ j, 0 < p j ∧ p j < n) {q : ℤ} (h : n ∣ q - p j) : ¬ n ∣ q := fun h1 => by
  have h2 := dvd_sub h1 h
  rw [sub_sub_cancel] at h2
  have := Int.le_of_dvd (hp j).1 h2
  have := (hp j).2
  omega

/-- The other two points of the hexagon at `sⁱa s^q`. -/
lemma pt_b {i q : ℤ} : (((c * b) ^ i * a * (c * b) ^ q * (b * a) : G) : G ⧸ D) = pt a b c D i (q - n) := by
  have e : (c * b) ^ i * a * (c * b) ^ q * (b * a) = (c * b) ^ i * a * (c * b) ^ (q - n) * a * ((c * b) ^ (-n) * b) := by
    rw [← mul_assoc, ba' H R, sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
  rw [e]; exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (s_mem H _) H.b_mem)

include xa xb xc hS hp

/-- The chosen vertices at the neighbours of `D`. -/
lemma Ov.at {e q : ℤ} (h : Ov a b c n i p ((c * b) ^ e * a * (c * b) ^ q)) :
    ∃ j, 2 * n ∣ e - i j ∧ n ∣ q - p j := by
  obtain ⟨j, q', h, h1, h2, h3⟩ := h
  have hq' := nd R hp h1
  have hq'' : ¬ n ∣ q' - n := fun h4 => hq' (by have := dvd_add h4 (dvd_refl n); rwa [sub_add_cancel] at this)
  have hx := congrArg χ h3
  have hpt : (((c * b) ^ e * a * (c * b) ^ q : G) : G ⧸ D) = ((c * b) ^ e * a : G) :=
    QuotientGroup.mk_mul_of_mem _ (s_mem H _)
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the same vertex
    refine ⟨j, ?_⟩
    have h4 : (c * b) ^ (e - i j) = a * (c * b) ^ (q' - q) * a := by
      have h5 : (c * b) ^ (-i j) * ((c * b) ^ e * a * (c * b) ^ q) * ((c * b) ^ (-q) * a) =
          (c * b) ^ (-i j) * ((c * b) ^ (i j) * a * (c * b) ^ q' * 1) * ((c * b) ^ (-q) * a) := by rw [h3]
      have h6 : (c * b) ^ (-i j) * ((c * b) ^ e * a * (c * b) ^ q) * ((c * b) ^ (-q) * a) = (c * b) ^ (e - i j) := by
        rw [show e - i j = -i j + e by ring, zpow_add, zpow_neg (c * b) q]
        simp only [mul_assoc, mul_inv_cancel_left, H.a2, mul_one]
      have h7 : (c * b) ^ (-i j) * ((c * b) ^ (i j) * a * (c * b) ^ q' * 1) * ((c * b) ^ (-q) * a) =
          a * (c * b) ^ (q' - q) * a := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg (c * b) (i j)]
        simp only [mul_assoc, inv_mul_cancel_left, one_mul]
      rw [← h6, h5, h7]
    have h5 : 2 * n ∣ q' - q := (R.rot _).1 (h4 ▸ s_mem H _)
    have h6 : 2 * n ∣ e - i j := (R.rot _).1 (by
      rw [h4, show a * (a * (c * b) ^ (q' - q) * a) * a = (c * b) ^ (q' - q) by
        simp only [mul_assoc, H.a2, mul_one, ← mul_assoc a a, one_mul]]
      exact s_mem H _)
    refine ⟨h6, ?_⟩
    have h7 := dvd_sub h1 ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h5)
    rwa [show q' - p j - (q' - q) = q - p j by ring] at h7
  · simp [xa, xb, xc] at hx
  · simp [xa, xb, xc] at hx
  · refine absurd ?_ (pt_ne H R hS (i := i j) (e := e) hq')
    rw [← hpt, h3, ← mul_assoc]; exact (QuotientGroup.mk_mul_of_mem _ H.b_mem).symm
  · refine absurd ?_ (pt_ne H R hS (i := i j) (e := e) hq'')
    rw [← hpt, h3, pt_b H R]
  · simp [xa, xb, xc] at hx

include hdis

/-- The chosen vertices at the other points. -/
lemma Ov.out {j : ι} {q q' : ℤ} (hq : n ∣ q - p j)
    (h : Ov a b c n i p ((c * b) ^ (i j) * a * (c * b) ^ q * a * (c * b) ^ q')) : n ∣ q' := by
  obtain ⟨l, q₂, h, h1, h2, h3⟩ := h
  have hq0 := nd R hp hq
  have hq₂ := nd R hp h1
  have hx := congrArg χ h3
  have hpt : (((c * b) ^ (i j) * a * (c * b) ^ q * a * (c * b) ^ q' : G) : G ⧸ D) = pt a b c D (i j) q :=
    QuotientGroup.mk_mul_of_mem _ (s_mem H _)
  have cancel : ∀ x y z : G, x * (a * y * a) * z = x * (a * (y * (a * z))) := fun x y z => by simp only [mul_assoc]
  rcases h2 with rfl | h2 | h2 | rfl | rfl | rfl
  · simp [xa, xb, xc] at hx
  · -- the same hexagon
    rw [h2] at h3
    have h4 : pt a b c D (i j) q = pt a b c D (i l) q₂ := by rw [← hpt, h3]; rfl
    obtain rfl : j = l := by
      by_contra hne
      exact hdis j l hne q q₂ hq h1 h4
    have h5 := (pt_eq H R).1 h4
    have h6 : (c * b) ^ q' = a * (c * b) ^ (q₂ - q) * a := by
      have h7 : (c * b) ^ (i j) * a * (c * b) ^ q * a * (c * b) ^ q' =
          (c * b) ^ (i j) * a * (c * b) ^ q * a * (a * (c * b) ^ (q₂ - q) * a) := by
        rw [h3, sub_eq_neg_add, zpow_add, zpow_neg]
        simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, mul_inv_cancel_left]
      exact mul_left_cancel h7
    refine (Dvd.intro_left 2 rfl : n ∣ 2 * n).trans ((R.rot _).1 ?_)
    rw [h6, show a * (a * (c * b) ^ (q₂ - q) * a) * a = (c * b) ^ (q₂ - q) by
      simp only [mul_assoc, H.a2, mul_one, ← mul_assoc a a, one_mul]]
    exact s_mem H _
  · rw [h2] at h3
    refine absurd ?_ (pt_ne H R hS (i := i j) (e := i l) hq0)
    rw [← hpt, h3, mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (s_mem H _) H.b_mem)
  · simp [xa, xb, xc] at hx
  · simp [xa, xb, xc] at hx
  · -- the image under the reflection
    have e1 : (c * b) ^ (i l) * a * (c * b) ^ q₂ * (a * b * a) =
        (c * b) ^ (i l) * a * (c * b) ^ (q₂ - n) * a * (c * b) ^ (-n) := by
      rw [H.braid, ← mul_assoc, ← mul_assoc, bab' H R, sub_eq_add_neg, zpow_add]; simp only [mul_assoc]
    rw [e1] at h3
    have h4 : pt a b c D (i j) q = pt a b c D (i l) (q₂ - n) := by
      rw [← hpt, h3]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H _)
    obtain rfl : j = l := by
      by_contra hne
      exact hdis j l hne q (q₂ - n) hq (by
        have := dvd_sub h1 (dvd_refl n); rwa [show q₂ - p l - n = q₂ - n - p l by ring] at this) h4
    have h5 := (pt_eq H R).1 h4
    have h6 : (c * b) ^ (q' + n) = a * (c * b) ^ (q₂ - n - q) * a := by
      have h7 : (c * b) ^ (i j) * a * (c * b) ^ q * a * (c * b) ^ q' =
          (c * b) ^ (i j) * a * (c * b) ^ q * a * (a * (c * b) ^ (q₂ - n - q) * a * (c * b) ^ (-n)) := by
        rw [h3, show q₂ - n - q = -q + (q₂ - n) by ring, zpow_add, zpow_neg _ q]
        simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, mul_inv_cancel_left]
      rw [zpow_add, mul_left_cancel h7, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have h7 : 2 * n ∣ q' + n := (R.rot _).1 (by
      rw [h6, show a * (a * (c * b) ^ (q₂ - n - q) * a) * a = (c * b) ^ (q₂ - n - q) by
        simp only [mul_assoc, H.a2, mul_one, ← mul_assoc a a, one_mul]]
      exact s_mem H _)
    have h8 := dvd_sub ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h7) (dvd_refl n)
    rwa [add_sub_cancel_right] at h8

end

end ThreeEven
