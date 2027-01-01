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

/-- The function is zero if it is zero on the hexagons at `D` and on the changed hexagons. -/
lemma Fk.zero_of (H : Pts a b c D) (R : Ref a b c D n) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    {F : Type*} [Field F] {k : F} {f : G → F} {st : G → Fin 3} (S : Fk a b c D ((c * b) ^ (2 * n)) st k f) (k0 : k ≠ 0)
    (k1 : k ≠ 1) {O : G → Prop} (hO : ∀ x, O x → O (x * b)) (hst : ∀ x, ¬ O x → st x = 2) (z : ∀ x, O x → f x = 0)
    (hD : ∀ e : ℤ, f ((c * b) ^ e * a * (c * b) ^ (0 : ℤ)) = 0 ∧ f ((c * b) ^ e * a * (c * b) ^ (n - 1)) = 0 ∧
      f ((c * b) ^ e * a * (c * b) ^ n) = 0 ∧ f ((c * b) ^ e * a * (c * b) ^ (2 * n - 1)) = 0) : ∀ x, f x = 0 := by
  have hs : ∀ i : ℤ, χ ((c * b) ^ i * a) = -1 := fun i => by simp [xa, xb, xc]
  have h1 : ∀ e : ℤ, f ((c * b) ^ e * a * b) = 0 := fun e => by
    have h2 := S.rz_odd k0 H R xa xb xc (hs e) (-1) 1
    rw [show -1 + 2 * n * 1 = 2 * n - 1 by ring, (hD e).2.2.2] at h2
    have h3 := S.sb H ((c * b) ^ e * a) 0
    rw [zpow_zero, mul_one, zero_sub] at h3
    rw [h3]
    exact (mul_eq_zero.1 h2.symm).resolve_left (zpow_ne_zero _ k0)
  have h0 : ∀ e : ℤ, f ((c * b) ^ e * a) = 0 := fun e => by
    have := (hD e).1; rwa [zpow_zero, mul_one] at this
  have h2 : ∀ e : ℤ, f ((c * b) ^ e * b * a) = 0 := fun e => by
    have h3 := S.rz_odd k0 H R xa xb xc (hs (e - n)) (-n - 1) 1
    rw [show -n - 1 + 2 * n * 1 = n - 1 by ring, (hD _).2.1] at h3
    rw [ba' H R, ← zpow_add, S.sb H, ← sub_eq_add_neg]
    exact (mul_eq_zero.1 h3.symm).resolve_left (zpow_ne_zero _ k0)
  have h3 : ∀ e : ℤ, f ((c * b) ^ e * b * a * b) = 0 := fun e => by
    have h3 := S.rz_odd k0 H R xa xb xc (hs (e - n)) (-n) 1
    rw [show -n + 2 * n * 1 = n by ring, (hD _).2.2.1] at h3
    rw [bab' H R, ← zpow_add, ← sub_eq_add_neg]
    exact (mul_eq_zero.1 h3.symm).resolve_left (zpow_ne_zero _ k0)
  have h4 : ∀ d ∈ D, f (d * a) = 0 ∧ f (d * a * b) = 0 := fun d hd => by
    obtain ⟨j, rfl | rfl⟩ := D_form H hd
    · exact ⟨h0 j, h1 j⟩
    · have e := sc H (j + 1)
      rw [add_sub_cancel_right] at e
      rw [← e]; exact ⟨h2 _, h3 _⟩
  intro x
  refine S.zero_pt k0 H R xa xb xc k1 fun i => ?_
  generalize x * (c * b) ^ i = y
  by_cases hy : ((1 : G) : G ⧸ D) ∈ tri a b D y
  · right
    rcases tri_cases H hy with h | ⟨d, hd, rfl | rfl⟩
    · exact S.zero _ (D.mul_mem h H.b_mem)
    · exact (h4 d hd).2
    · rw [H.bb]; exact (h4 d hd).1
  · by_cases hy' : O y
    · exact Or.inr (z _ (hO y hy'))
    · exact Or.inl ⟨hy, hst y hy'⟩

lemma tri_six (H : Pts a b c D) {x h : G} (hh : Six a b h) : tri a b D (x * h) = tri a b D x := by
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [← mul_assoc, mul_one, H.tri_a, H.tri_b]

set_option maxHeartbeats 1000000 in
/-- **The main family.** If no hexagon away from `D` has two neighbours of `D`, there is a state of the quotient for which
every function with a factor `k ≠ 1` is zero. -/
theorem case_two {Q : Type u} [Group Q] {φ : G →* Q} (D' : Subgroup Q) (hφ : Function.Surjective φ)
    (hker : ∀ u, φ u = 1 → ∃ m : ℤ, u = (c * b) ^ (2 * n * m)) (H : Pts a b c D) (R : Ref a b c D n)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (h4 : 4 ≤ n) (hS : ¬ Special a b c D n) :
    ∃ st : Q → Fin 3, Hst (φ a) (φ b) D' st ∧ ∀ {F : Type} [Field F] (k : F), k ≠ 0 → k ≠ 1 → ∀ f : G → F,
      Fk a b c D ((c * b) ^ (2 * n)) (fun x => st (φ x)) k f → ∀ x, f x = 0 := by
  obtain ⟨i, p, hip, hdis⟩ := exists_pick H R xa xb xc h4 hS
  have hp : ∀ j, 0 < p j ∧ p j < n := fun j => (hip j).2
  have hinv : ∀ (m : ℤ) x, Ov a b c n i p x → Ov a b c n i p ((c * b) ^ (2 * n * m) * x) := by
    rintro m _ ⟨j, q, h, h1, h2, rfl⟩
    refine ⟨j, q - 2 * n * m, h, ?_, h2, ?_⟩
    · have := dvd_sub h1 (Dvd.intro (2 * m) (by ring) : n ∣ 2 * n * m)
      rwa [show q - p j - 2 * n * m = q - 2 * n * m - p j by ring] at this
    · have h3 := as H R (j := -(2 * n * m)) (dvd_neg.2 (Dvd.intro m rfl))
      rw [neg_neg] at h3
      have h4 : (c * b) ^ (2 * n * m) * ((c * b) ^ i j * a * (c * b) ^ q * h) =
          (c * b) ^ i j * ((c * b) ^ (2 * n * m) * a) * (c * b) ^ q * h := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm]
      rw [h4, ← h3, show q - 2 * n * m = -(2 * n * m) + q by ring, zpow_add]; simp only [mul_assoc]
  obtain ⟨st, hst, hst'⟩ := exists_st (φ := φ) D' hφ H (O := Ov a b c n i p) 0 (fun x u hu => by
    obtain ⟨m, rfl⟩ := hker u hu
    refine ⟨fun h => ?_, hinv m x⟩
    have h5 := hinv (-m) _ h
    rwa [← mul_assoc, ← zpow_add, show 2 * n * -m + 2 * n * m = 0 by ring, zpow_zero, one_mul] at h5)
    (fun x h => h.mul_a H) fun x h => h.mul_b H
  refine ⟨st, hst, fun {F} _ k k0 k1 f S => ?_⟩
  have hn := R.pos
  have st2 : ∀ x, ¬ Ov a b c n i p x → st (φ x) = 2 := fun x h => by rw [hst', ite_eq_right h]
  have st0 : ∀ x, Ov a b c n i p x → st (φ x) = 0 := fun x h => by rw [hst', ite_eq_left h]
  -- the index of a class
  have hidx : ∀ j l, n ∣ i j - i l → j = l := fun j l h => by
    have hj := j.2
    have hl := l.2
    have h5 : n ∣ ((j : ℕ) : ℤ) - ((l : ℕ) : ℤ) := by
      rcases (hip j).1 with h6 | h6 <;> rcases (hip l).1 with h7 | h7 <;> rw [h6, h7] at h
      · exact h
      · have := dvd_add h (dvd_refl n); rwa [show ((j : ℕ) : ℤ) - (((l : ℕ) : ℤ) + n) + n = j - l by ring] at this
      · have := dvd_sub h (dvd_refl n); rwa [show ((j : ℕ) : ℤ) + n - ((l : ℕ) : ℤ) - n = j - l by ring] at this
      · rwa [show ((j : ℕ) : ℤ) + n - (((l : ℕ) : ℤ) + n) = j - l by ring] at h
    obtain ⟨t, ht⟩ := h5
    refine Fin.ext ?_
    have ht0 : t = 0 := by
      rcases lt_trichotomy t 0 with h8 | h8 | h8
      · have : n * t ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · exact h8
      · have : n * 1 ≤ n * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    rw [ht0] at ht; omega
  have hsm : ∀ q : ℤ, 0 < q → q < n → ¬ n ∣ q := fun q h1 h2 h3 => by
    have := Int.le_of_dvd h1 h3; omega
  have hsm' : ∀ q : ℤ, n < q → q < 2 * n → ¬ n ∣ q := fun q h1 h2 h3 =>
    hsm (q - n) (by omega) (by omega) (dvd_sub h3 (dvd_refl n))
  -- the values at one class
  have cls : ∀ j, (∀ q h, n ∣ q - p j → Six a b h → f ((c * b) ^ (i j) * a * (c * b) ^ q * h) = 0) ∧
      ∀ e : ℤ, e = i j ∨ e = i j - n → f ((c * b) ^ e * a * (c * b) ^ (0 : ℤ)) = 0 ∧
        f ((c * b) ^ e * a * (c * b) ^ (n - 1)) = 0 ∧ f ((c * b) ^ e * a * (c * b) ^ n) = 0 ∧
          f ((c * b) ^ e * a * (c * b) ^ (2 * n - 1)) = 0 := by
    intro j
    obtain ⟨p0, p1⟩ := hp j
    have hR : ∀ q : ℤ, ¬ n ∣ q → ¬ n ∣ q - p j → Pl a b D (fun x => st (φ x)) ((c * b) ^ (i j) * a * (c * b) ^ q) :=
      fun q h1 h2 => ⟨fun h3 => h1 ((tog H R (s_mem H _) q).1 h3), st2 _ fun h3 => by
        obtain ⟨l, h5, h6⟩ := Ov.at H R xa xb xc hS hp h3
        obtain rfl := hidx j l ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h5)
        exact h2 h6⟩
    have hR' : ∀ q : ℤ, ¬ n ∣ q → Pl a b D (fun x => st (φ x)) ((c * b) ^ (i j - n) * a * (c * b) ^ q) :=
      fun q h1 => ⟨fun h3 => h1 ((tog H R (s_mem H _) q).1 h3), st2 _ fun h3 => by
        obtain ⟨l, h5, h6⟩ := Ov.at H R xa xb xc hS hp h3
        have h7 : n ∣ i j - i l := by
          have := dvd_add ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h5) (dvd_refl n)
          rwa [show i j - n - i l + n = i j - i l by ring] at this
        obtain rfl := hidx j l h7
        obtain ⟨t, ht⟩ := h5
        have h8 : n * (2 * t + 1) = 0 := by linear_combination -ht
        rcases mul_eq_zero.1 h8 with h9 | h9 <;> omega⟩
    -- the strands
    have t1 := S.strand H (x := (c * b) ^ (i j) * a) (p := 0) (q := p j - 1) (by omega) fun q h1 h2 =>
      hR q (hsm q h1 (by omega)) fun h3 => hsm (p j - q) (by omega) (by omega) (by
        rw [← neg_sub]; exact dvd_neg.2 h3)
    have t2 := S.strand H (x := (c * b) ^ (i j) * a) (p := p j) (q := n - 1) (by omega) fun q h1 h2 =>
      hR q (hsm q (by omega) (by omega)) (hsm _ (by omega) (by omega))
    have t3 := S.strand H (x := (c * b) ^ (i j) * a) (p := n) (q := p j + n - 1) (by omega) fun q h1 h2 =>
      hR q (hsm' q h1 (by omega)) (hsm _ (by omega) (by omega))
    have t4 := S.strand H (x := (c * b) ^ (i j) * a) (p := p j + n) (q := 2 * n - 1) (by omega) fun q h1 h2 =>
      hR q (hsm' q (by omega) (by omega)) (hsm' _ (by omega) (by omega))
    have t5 := S.strand H (x := (c * b) ^ (i j - n) * a) (p := 0) (q := n - 1) (by omega) fun q h1 h2 =>
      hR' q (hsm q h1 (by omega))
    have t6 := S.strand H (x := (c * b) ^ (i j - n) * a) (p := n) (q := 2 * n - 1) (by omega) fun q h1 h2 =>
      hR' q (hsm' q h1 (by omega))
    obtain ⟨u1, u2, u3, u4⟩ := S.ends k0 H R xa xb xc (i j)
    -- the chosen hexagon
    obtain ⟨w, hw⟩ : ∃ w, w = (c * b) ^ (i j) * a * (c * b) ^ (p j) := ⟨_, rfl⟩
    have hwn : w * (c * b) ^ n = (c * b) ^ (i j) * a * (c * b) ^ (p j + n) := by rw [hw, zpow_add]; simp only [mul_assoc]
    have hnp : ¬ n ∣ p j := hsm _ p0 p1
    have hnp' : ¬ n ∣ p j + n := fun h => hnp (by have := dvd_sub h (dvd_refl n); rwa [add_sub_cancel_right] at this)
    have v1 : f (w * b) = f w := by rw [hw, S.sb H, t1, u1, ← t6, ← u2, t2]
    have v2 : f (w * (c * b) ^ n * b) = f (w * (c * b) ^ n) := by rw [hwn, S.sb H, t3, ← u3, ← t5, u4, t4]
    have A : ∀ x, Six a b x → f (w * x * a) = f (w * x) := fun x hx => by
      refine S.s0 _ ?_ (st0 _ ⟨j, p j, x, by simp, hx, by rw [hw]⟩)
      rw [tri_six H hx, hw]; exact fun h3 => hnp ((tog H R (s_mem H _) _).1 h3)
    have A' : ∀ x, Six a b x → f (w * (c * b) ^ n * x * a) = f (w * (c * b) ^ n * x) := fun x hx => by
      rw [hwn]
      refine S.s0 _ ?_ (st0 _ ⟨j, p j + n, x, by simp, hx, rfl⟩)
      rw [tri_six H hx]; exact fun h3 => hnp' ((tog H R (s_mem H _) _).1 h3)
    have cw : χ w = -1 := by rw [hw]; simp [xa, xb, xc]
    obtain ⟨z1, z2, z3, z4⟩ := S.outer k0 H R xa xb xc k1 cw v1 v2 A A'
      (fun q hq => by
        have hpt : ((w * a * (c * b) ^ q : G) : G ⧸ D) = pt a b c D (i j) (p j) := by
          rw [hw]; exact QuotientGroup.mk_mul_of_mem _ (s_mem H _)
        refine ⟨free_out H R hS hnp hpt, st2 _ fun h3 => hq ?_⟩
        rw [hw] at h3
        exact Ov.out H R xa xb xc hS hp hdis (by simp) h3)
      (fun q hq => by
        have hnp'' : ¬ n ∣ p j - n := fun h => hnp (by have := dvd_add h (dvd_refl n); rwa [sub_add_cancel] at this)
        have e : w * b * a * (c * b) ^ q = (c * b) ^ (i j) * a * (c * b) ^ (p j - n) * a * (c * b) ^ (-n - q) * b := by
          rw [ba' H R, hw, mul_assoc _ b, bs H, sub_eq_add_neg (p j), sub_eq_add_neg (-n), zpow_add, zpow_add]
          simp only [mul_assoc]
        have hpt : ((w * b * a * (c * b) ^ q : G) : G ⧸ D) = pt a b c D (i j) (p j - n) := by
          rw [e, mul_assoc]; exact QuotientGroup.mk_mul_of_mem _ (D.mul_mem (s_mem H _) H.b_mem)
        refine ⟨free_out H R hS hnp'' hpt, st2 _ fun h3 => hq ?_⟩
        have h5 := h3.mul_b H
        rw [e, H.bb] at h5
        have h6 := Ov.out H R xa xb xc hS hp hdis (j := j) (q := p j - n) (by simp) h5
        have h7 := dvd_neg.2 (dvd_add h6 (dvd_refl n))
        rwa [show -(-n - q + n) = q by ring] at h7)
    have six0 : ∀ h, Six a b h → f (w * h) = 0 ∧ f (w * (c * b) ^ n * h) = 0 := by
      have b1 := A 1 (Or.inl rfl)
      have b2 := A b (Or.inr (Or.inr (Or.inl rfl)))
      have b3 := A (a * b) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have b1' := A' 1 (Or.inl rfl)
      have b2' := A' b (Or.inr (Or.inr (Or.inl rfl)))
      have b3' := A' (a * b) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rw [mul_one] at b1 b1'
      rw [v1] at b2
      rw [v2] at b2'
      rw [← mul_assoc] at b3 b3'
      rintro h (rfl | h5 | h5 | rfl | rfl | rfl)
      · rw [mul_one, mul_one]; exact ⟨z1, z3⟩
      · rw [h5, b1, b1']; exact ⟨z1, z3⟩
      · rw [h5, v1, v2]; exact ⟨z1, z3⟩
      · rw [← mul_assoc, ← mul_assoc]; exact ⟨z2, z4⟩
      · rw [← mul_assoc, ← mul_assoc, b2, b2']; exact ⟨z1, z3⟩
      · rw [← mul_assoc, ← mul_assoc (w * (c * b) ^ n), ← mul_assoc w, ← mul_assoc (w * (c * b) ^ n), b3, b3']
        exact ⟨z2, z4⟩
    refine ⟨fun q h hq hh => ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hq
      have hq' : q = p j + n * t := by linear_combination ht
      have sh : ∀ (m q₀ : ℤ), f ((c * b) ^ (i j) * a * (c * b) ^ (q₀ + 2 * n * m) * h) =
          k ^ (-m) * f ((c * b) ^ (i j) * a * (c * b) ^ q₀ * h) := fun m q₀ => by
        rw [← S.nz k0 H (-m)]
        congr 1
        have h3 := as H R (j := 2 * n * m) (Dvd.intro m rfl)
        rw [add_comm, zpow_add, ← mul_assoc, mul_assoc _ a, h3, show -(2 * n * m) = 2 * n * -m by ring,
          ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, add_comm]
      rcases Int.even_or_odd' t with ⟨m, rfl | rfl⟩
      · rw [hq', show p j + n * (2 * m) = p j + 2 * n * m by ring, sh, ← hw, (six0 h hh).1, mul_zero]
      · rw [hq', show p j + n * (2 * m + 1) = p j + n + 2 * n * m by ring, sh, ← hwn, (six0 h hh).2, mul_zero]
    · have y1 : f ((c * b) ^ (i j) * a * (c * b) ^ (0 : ℤ)) = 0 := by rw [← t1, ← S.sb H, ← hw, v1, z1]
      have y2 : f ((c * b) ^ (i j) * a * (c * b) ^ (n - 1)) = 0 := by rw [t2, ← hw, z1]
      have y3 : f ((c * b) ^ (i j) * a * (c * b) ^ n) = 0 := by rw [← t3, ← S.sb H, ← hwn, v2, z3]
      have y4 : f ((c * b) ^ (i j) * a * (c * b) ^ (2 * n - 1)) = 0 := by rw [t4, ← hwn, z3]
      rintro e (rfl | rfl)
      · exact ⟨y1, y2, y3, y4⟩
      · rw [y1] at u1
        rw [y2] at u2
        exact ⟨by rw [u3, y3], by rw [u4, y4], (mul_eq_zero.1 u1.symm).resolve_left k0,
          (mul_eq_zero.1 u2.symm).resolve_left k0⟩
  refine S.zero_of H R xa xb xc k0 k1 (O := Ov a b c n i p) (fun x h => h.mul_b H) st2 ?_ fun e => ?_
  · rintro _ ⟨j, q, h, h1, h2, rfl⟩
    exact (cls j).1 q h h1 h2
  · -- the class of `e`
    have he0 := Int.emod_nonneg e hn.ne'
    have he1 := Int.emod_lt_of_pos e hn
    obtain ⟨j, hj⟩ : ∃ j : Fin n.toNat, ((j : ℕ) : ℤ) = e % n :=
      ⟨⟨(e % n).toNat, by omega⟩, by simp only [Int.toNat_of_nonneg he0]⟩
    have he : e = n * (e / n) + e % n := (Int.mul_ediv_add_emod e n).symm
    obtain ⟨e', m, h1, h2⟩ : ∃ e' m : ℤ, (e' = i j ∨ e' = i j - n) ∧ e = e' + 2 * n * m := by
      rcases (hip j).1 with h3 | h3 <;> rcases Int.even_or_odd' (e / n) with ⟨t, ht | ht⟩ <;> rw [hj] at h3 <;>
        rw [ht] at he
      · exact ⟨_, t, Or.inl rfl, by rw [h3]; linear_combination he⟩
      · exact ⟨_, t + 1, Or.inr rfl, by rw [h3]; linear_combination he⟩
      · exact ⟨_, t, Or.inr rfl, by rw [h3]; linear_combination he⟩
      · exact ⟨_, t, Or.inl rfl, by rw [h3]; linear_combination he⟩
    have sh : ∀ q : ℤ, f ((c * b) ^ e * a * (c * b) ^ q) = k ^ m * f ((c * b) ^ e' * a * (c * b) ^ q) := fun q => by
      rw [← S.nz k0 H m]; congr 1
      rw [h2, add_comm, zpow_add]; simp only [mul_assoc]
    obtain ⟨y1, y2, y3, y4⟩ := (cls j).2 e' h1
    rw [sh, sh, sh, sh, y1, y2, y3, y4, mul_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩

end ThreeEven
