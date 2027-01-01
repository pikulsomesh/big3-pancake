import PancakeBounds.BlankShuffle

/-!
# Many rows on different slots

`D` is a quantity that one flip changes by at most one, and `X i` are many disjoint sets of at most `R` letters. For every `i` fix a signed
order `w i` of `X i`, and compare the mean of `D` over the orders in which `X i` lies as in `w i` with the mean over all orders. For one `i`
the two can differ by a constant. `mean_many` says that the sum of the differences over `i` is at most `ε` times the number of sets, once
there are enough sets. The number of letters does not matter.

Proof. Let `dev (X i) (w i) W` be `wt |X i|` if `X i` lies in `W` as in `w i`, minus one. The sum of the differences is the mean of
`D W * Z W`, where `Z W` is the sum of these numbers over `i`. They are independent, so `|Z|` is small in the mean (`sum_sq`, `sum_abs`).
Cut `W` into `Q` pieces and shuffle them. This changes `D` by at most `3 Q`, so at a small cost `Z W` can be replaced by its mean over all
shuffles of `W` (`rows_small`). Renaming the letters of `X i` changes `D` by at most a constant, and over all renamings these means add up
to `0`, so the part of `X i` is at most a constant times the mean of their absolute values (`lab_bound`). They are `0` if the letters of
`X i` lie in different pieces of `W`, and this is so for all but few `W` (`row_small`).
-/

namespace Pancake.Blank.Avg
open Pancake.Rows Pancake.FT Finset Shuf

variable {S : Type}

theorem wt_pos (j : ℕ) : 0 < wt j := Nat.mul_pos (by positivity) j.factorial_pos

theorem wt_mono {i j : ℕ} (h : i ≤ j) : wt i ≤ wt j :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h) (Nat.factorial_le h)

open Classical in
/-- `wt |X|` if the letters of `X` lie in the order `w`, minus one. The mean of this is `0`. -/
noncomputable def dev (X : Finset S) (w W : Stack S) : ℚ := (if res X W = w then (wt X.card : ℚ) else 0) - 1

theorem dev_abs (X : Finset S) (w W : Stack S) : |dev X w W| ≤ wt X.card := by
  have h : (1 : ℚ) ≤ wt X.card := by exact_mod_cast wt_pos _
  rw [dev, abs_le]
  split_ifs <;> constructor <;> linarith

variable [Fintype S]

open Classical in
theorem card_res' {X : Finset S} {w : Stack S} (h : OrderOf X w) :
    (((allSt S).filter fun W => res X W = w).card : ℚ) * wt X.card = (allSt S).card := by exact_mod_cast card_res h

open Classical in
theorem sum_mul_dev (X : Finset S) (w : Stack S) (D : Stack S → ℚ) :
    ∑ W ∈ allSt S, D W * dev X w W = (∑ W ∈ (allSt S).filter (fun W => res X W = w), D W) * wt X.card - ∑ W ∈ allSt S, D W := by
  rw [sum_mul, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun W _ => ?_
  rw [dev]
  split_ifs <;> ring

/-- the change of the mean as a sum over all orders -/
theorem cmean_sub {X : Finset S} {w : Stack S} (h : OrderOf X w) (D : Stack S → ℚ) :
    cmean X w D - mean D = (∑ W ∈ allSt S, D W * dev X w W) / (allSt S).card := by
  classical
  have h1 := card_res' h
  have h2 : (0 : ℚ) < (allSt S).card := by exact_mod_cast allSt_pos
  have h3 : (0 : ℚ) < wt X.card := by exact_mod_cast wt_pos _
  have h4 : (((allSt S).filter fun W => res X W = w).card : ℚ) ≠ 0 := by
    intro h5
    rw [h5, zero_mul] at h1
    exact h2.ne h1
  rw [sum_mul_dev, cmean, mean, ← h1]
  field_simp

theorem sum_dev {X : Finset S} {w : Stack S} (h : OrderOf X w) : ∑ W ∈ allSt S, dev X w W = 0 := by
  classical
  have h1 := sum_mul_dev X w fun _ => 1
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1, card_res' h, sub_self]

theorem sum_dev_sq {X : Finset S} {w : Stack S} (h : OrderOf X w) :
    ∑ W ∈ allSt S, dev X w W * dev X w W = (wt X.card - 1) * (allSt S).card := by
  classical
  have h1 : ∀ W, dev X w W * dev X w W = (if res X W = w then (wt X.card : ℚ) else 0) * (wt X.card - 2) + 1 := by
    intro W
    rw [dev]
    split_ifs <;> ring
  rw [sum_congr rfl fun W _ => h1 W, sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_res' h]
  ring

/-- disjoint sets are independent -/
theorem sum_dev_mul {X X' : Finset S} (hX : Disjoint X X') {w w' : Stack S} (h : OrderOf X w) (h' : OrderOf X' w') :
    ∑ W ∈ allSt S, dev X w W * dev X' w' W = 0 := by
  classical
  have h1 : ∀ W, dev X w W * dev X' w' W = (if res X W = w ∧ res X' W = w' then (wt X.card * wt X'.card : ℚ) else 0) -
      dev X w W - dev X' w' W - 1 := by
    intro W
    rw [dev, dev]
    by_cases h2 : res X W = w <;> by_cases h3 : res X' W = w' <;> simp [h2, h3]; ring
  have h2 : (((allSt S).filter fun W => res X W = w ∧ res X' W = w').card : ℚ) * (wt X.card * wt X'.card) = (allSt S).card := by
    exact_mod_cast card_res₂ hX h h'
  rw [sum_congr rfl fun W _ => h1 W, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_dev h, sum_dev h', ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, h2]
  ring

/-- the second moment of many rows -/
theorem sum_sq {ι : Type} {I : Finset ι} {X : ι → Finset S} {w : ι → Stack S} (hw : ∀ i ∈ I, OrderOf (X i) (w i))
    (hX : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j)) {K : ℚ} (hK : ∀ i ∈ I, (wt (X i).card : ℚ) ≤ K) :
    ∑ W ∈ allSt S, (∑ i ∈ I, dev (X i) (w i) W) ^ 2 ≤ I.card * K * (allSt S).card := by
  have h1 : ∑ W ∈ allSt S, (∑ i ∈ I, dev (X i) (w i) W) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, ∑ W ∈ allSt S, dev (X i) (w i) W * dev (X j) (w j) W := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have h2 : ∀ i ∈ I, ∑ j ∈ I, ∑ W ∈ allSt S, dev (X i) (w i) W * dev (X j) (w j) W ≤ K * (allSt S).card := by
    intro i hi
    rw [sum_eq_single i (fun j hj hij => sum_dev_mul (hX i hi j hj hij.symm) (hw i hi) (hw j hj)) fun h => absurd hi h,
      sum_dev_sq (hw i hi)]
    exact mul_le_mul_of_nonneg_right (by linarith [hK i hi]) (Nat.cast_nonneg _)
  rw [h1, mul_assoc, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h2

/-- a bound for the first moment from the second moment -/
theorem sum_abs (f : Stack S → ℚ) (c : ℚ) :
    2 * c * ∑ W ∈ allSt S, |f W| ≤ c ^ 2 * (allSt S).card + ∑ W ∈ allSt S, f W ^ 2 := by
  have h1 : ∀ W ∈ allSt S, 2 * c * |f W| ≤ c ^ 2 + f W ^ 2 := fun W _ => by
    nlinarith [sq_nonneg (c - |f W|), sq_abs (f W)]
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h2
  linarith

/-! ### Two one-to-one maps of all orders -/

/-- renaming letters permutes the signed orders -/
theorem sum_relabel (g : Equiv.Perm S × (S → Bool)) (f : Stack S → ℚ) :
    ∑ W ∈ allSt S, f (relabel g W) = ∑ W ∈ allSt S, f W := by
  refine sum_nbij (relabel g) (fun W hW => ?_) (fun V _ W _ h => relabel_inj g h) (fun W hW => ?_) fun _ _ => rfl
  · exact mem_allSt.2 (relabel_full.2 (mem_allSt.1 hW))
  · obtain ⟨V, hV, h⟩ := relabel_surj g (mem_allSt.1 (mem_coe.1 hW))
    exact ⟨V, mem_coe.2 (mem_allSt.2 hV), h⟩

/-- a fixed shuffle permutes the signed orders -/
theorem sum_shuf {b Q : ℕ} (h : Fintype.card S ≤ Q * b) {σ : Stack (Fin Q)} (hσ : Full σ) (f : Stack S → ℚ) :
    ∑ W ∈ allSt S, f (shuf b σ W) = ∑ W ∈ allSt S, f W := by
  have hm : Set.MapsTo (shuf b σ) (allSt S : Set (Stack S)) (allSt S : Set (Stack S)) := fun W hW => by
    have hW := mem_allSt.1 (mem_coe.1 hW)
    exact mem_coe.2 (mem_allSt.2 (shuf_full (hW.length.trans_le h) hσ hW))
  have hi : Set.InjOn (shuf b σ) (allSt S : Set (Stack S)) := fun V hV W hW e => by
    have hV := mem_allSt.1 (mem_coe.1 hV)
    have hW := mem_allSt.1 (mem_coe.1 hW)
    exact shuf_inj (hV.length.trans_le h) (hV.length.trans hW.length.symm) hσ e
  exact sum_nbij (shuf b σ) hm hi (surjOn_of_injOn_of_card_le _ hm hi le_rfl) fun _ _ => rfl

/-! ### One row after a shuffle -/

/-- over all renamings of the letters of `X` the numbers `dev` add up to `0` -/
theorem sum_lab {X : Finset S} {w W : Stack S} (hw : OrderOf X w) (hW : Full W) : ∑ g ∈ Lab X, dev X w (relabel g W) = 0 := by
  classical
  obtain ⟨g, hg, h1, h2⟩ := exists_unique_lab hw hW
  have h3 : ∑ g ∈ Lab X, (if res X (relabel g W) = w then (wt X.card : ℚ) else 0) = wt X.card := by
    rw [sum_eq_single g (fun g' hg' h => ite_eq_right fun h3 => h (h2 g' hg' h3)) fun h => absurd hg h, ite_eq_left h1]
  simp only [dev]
  rw [sum_sub_distrib, h3, sum_const, lab_card]
  simp

/-- a function with mean `0` over the renamings of `X` is nearly orthogonal to `D` -/
theorem lab_bound {X : Finset S} {D g : Stack S → ℚ} (hD : Lip D) (hg : ∀ W, Full W → ∑ h ∈ Lab X, g (relabel h W) = 0) :
    |∑ W ∈ allSt S, D W * g W| ≤ (6 * X.card + 3) * ∑ W ∈ allSt S, |g W| := by
  have hL : (0 : ℚ) < (Lab X).card := by rw [lab_card]; exact_mod_cast wt_pos _
  have h1 : ((Lab X).card : ℚ) * ∑ W ∈ allSt S, D W * g W =
      ∑ h ∈ Lab X, ∑ W ∈ allSt S, (D (relabel h W) - D W) * g (relabel h W) := by
    have h2 : ∑ h ∈ Lab X, ∑ W ∈ allSt S, D W * g (relabel h W) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun W hW => ?_
      rw [← mul_sum, hg W (mem_allSt.1 hW), mul_zero]
    simp only [sub_mul, sum_sub_distrib]
    rw [h2, sub_zero, sum_congr rfl fun h _ => sum_relabel h fun W => D W * g W, sum_const, nsmul_eq_mul]
  have h3 : ∀ h ∈ Lab X, |∑ W ∈ allSt S, (D (relabel h W) - D W) * g (relabel h W)| ≤ (6 * X.card + 3) * ∑ W ∈ allSt S, |g W| := by
    intro h hh
    rw [← sum_relabel h fun W => |g W|, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun W hW => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    obtain ⟨m, hm, h4⟩ := relabel_near hh (mem_allSt.1 hW)
    rw [abs_sub_comm]
    exact (lip_reach hD h4).trans (by exact_mod_cast hm)
  refine le_of_mul_le_mul_left ?_ hL
  calc ((Lab X).card : ℚ) * |∑ W ∈ allSt S, D W * g W| = |((Lab X).card : ℚ) * ∑ W ∈ allSt S, D W * g W| := by
        rw [abs_mul, abs_of_pos hL]
    _ ≤ ∑ h ∈ Lab X, |∑ W ∈ allSt S, (D (relabel h W) - D W) * g (relabel h W)| := by rw [h1]; exact abs_sum_le_sum_abs _ _
    _ ≤ (Lab X).card • ((6 * X.card + 3) * ∑ W ∈ allSt S, |g W|) := sum_le_card_nsmul _ _ _ h3
    _ = _ := by rw [nsmul_eq_mul]

/-- if the letters of `X` lie in different pieces, the mean over the orders of the pieces is `0` -/
theorem sum_shuf_dev {X : Finset S} {w W : Stack S} (hw : OrderOf X w) (hW : Full W) {b Q : ℕ} (h : Fintype.card S ≤ Q * b)
    (hs : ¬ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Same b Q W x y) : ∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ W) = 0 := by
  classical
  have h1 := card_shuf (hW.length.trans_le h) hW hw fun j x hx y hy h2 h3 => by
    by_contra h4
    exact hs ⟨x, hx, y, hy, h4, j, h2, h3⟩
  have h2 : (((allSt (Fin Q)).filter fun σ => res X (shuf b σ W) = w).card : ℚ) * wt X.card = (allSt (Fin Q)).card := by
    exact_mod_cast h1
  simp only [dev]
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, h2, sub_self]

/-- **One row.** After a shuffle of `Q` pieces the order of few letters says little about `D`. -/
theorem row_small {X : Finset S} {w : Stack S} (hw : OrderOf X w) {D : Stack S → ℚ} (hD : Lip D) {b Q : ℕ}
    (h : Fintype.card S ≤ Q * b) (hb : (b - 1) * Q ≤ Fintype.card S - 1) :
    Q * |∑ W ∈ allSt S, D W * ∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ W)| ≤
      (6 * X.card + 3) * (wt X.card * X.card ^ 2) * ((allSt (Fin Q)).card * (allSt S).card) := by
  classical
  have h1 : ∀ W, Full W → ∑ g ∈ Lab X, ∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ (relabel g W)) = 0 := by
    intro W hW
    rw [sum_comm]
    refine sum_eq_zero fun σ hσ => ?_
    rw [sum_congr rfl fun g _ => by rw [shuf_relabel]]
    exact sum_lab hw (shuf_full (hW.length.trans_le h) (mem_allSt.1 hσ) hW)
  have h2 := lab_bound (g := fun W => ∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ W)) hD h1
  set bad := (allSt S).filter fun W => ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Same b Q W x y with hbad
  have h3 : ∑ W ∈ allSt S, |∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ W)| ≤ bad.card * ((allSt (Fin Q)).card * wt X.card) := by
    have h4 : ∑ W ∈ allSt S, |∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ W)| =
        ∑ W ∈ bad, |∑ σ ∈ allSt (Fin Q), dev X w (shuf b σ W)| := by
      refine (sum_subset (filter_subset _ _) fun W hW hn => ?_).symm
      rw [sum_shuf_dev hw (mem_allSt.1 hW) h fun h5 => hn (mem_filter.2 ⟨hW, h5⟩), abs_zero]
    rw [h4, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun W _ => ?_
    rw [← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun σ _ => dev_abs X w _)
  have h4 : (Q : ℚ) * bad.card ≤ X.card ^ 2 * (allSt S).card := by exact_mod_cast card_bad hb X
  calc _ ≤ (Q : ℚ) * ((6 * X.card + 3) * (bad.card * ((allSt (Fin Q)).card * wt X.card))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (Nat.cast_nonneg _)
    _ = (6 * X.card + 3) * ((allSt (Fin Q)).card * wt X.card) * (Q * bad.card) := by ring
    _ ≤ (6 * X.card + 3) * ((allSt (Fin Q)).card * wt X.card) * (X.card ^ 2 * (allSt S).card) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **Many rows.** The sum of the changes of the mean, compared with the shuffled orders. -/
theorem rows_small {ι : Type} {I : Finset ι} {X : ι → Finset S} {w : ι → Stack S} (hw : ∀ i ∈ I, OrderOf (X i) (w i)) {R : ℕ}
    (hR : ∀ i ∈ I, (X i).card ≤ R) {D : Stack S → ℚ} (hD : Lip D) {Q : ℕ} (hQ : 0 < Q) :
    Q * |∑ W ∈ allSt S, D W * ∑ i ∈ I, dev (X i) (w i) W| ≤
      3 * Q ^ 2 * ∑ W ∈ allSt S, |∑ i ∈ I, dev (X i) (w i) W| + I.card * ((6 * R + 3) * (wt R * R ^ 2)) * (allSt S).card := by
  obtain ⟨b, h, hb⟩ := exists_length (Fintype.card S) hQ
  set Z : Stack S → ℚ := fun W => ∑ i ∈ I, dev (X i) (w i) W with hZ
  have hM : (0 : ℚ) < (allSt (Fin Q)).card := by exact_mod_cast allSt_pos
  have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
  have h1 : ((allSt (Fin Q)).card : ℚ) * ∑ W ∈ allSt S, D W * Z W =
      ∑ σ ∈ allSt (Fin Q), ∑ W ∈ allSt S, (D (shuf b σ W) - D W) * Z (shuf b σ W) +
        ∑ i ∈ I, ∑ W ∈ allSt S, D W * ∑ σ ∈ allSt (Fin Q), dev (X i) (w i) (shuf b σ W) := by
    have h2 : ∑ i ∈ I, ∑ W ∈ allSt S, D W * ∑ σ ∈ allSt (Fin Q), dev (X i) (w i) (shuf b σ W) =
        ∑ σ ∈ allSt (Fin Q), ∑ W ∈ allSt S, D W * Z (shuf b σ W) := by
      rw [sum_comm, sum_comm (s := allSt (Fin Q))]
      refine sum_congr rfl fun W _ => ?_
      rw [← mul_sum, ← mul_sum, sum_comm]
    rw [h2, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun σ hσ => ?_
    rw [← sum_shuf h (mem_allSt.1 hσ) fun W => D W * Z W, ← sum_add_distrib]
    exact sum_congr rfl fun W _ => by ring
  have h3 : ∀ σ ∈ allSt (Fin Q), |∑ W ∈ allSt S, (D (shuf b σ W) - D W) * Z (shuf b σ W)| ≤ 3 * Q * ∑ W ∈ allSt S, |Z W| := by
    intro σ hσ
    rw [← sum_shuf h (mem_allSt.1 hσ) fun W => |Z W|, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun W hW => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    obtain ⟨m, hm, h4⟩ := shuf_near ((mem_allSt.1 hW).length.trans_le h) (mem_allSt.1 hσ)
    rw [abs_sub_comm]
    exact (lip_reach hD h4).trans (by exact_mod_cast hm)
  have h4 : ∀ i ∈ I, Q * |∑ W ∈ allSt S, D W * ∑ σ ∈ allSt (Fin Q), dev (X i) (w i) (shuf b σ W)| ≤
      (6 * R + 3) * (wt R * R ^ 2) * ((allSt (Fin Q)).card * (allSt S).card) := by
    intro i hi
    refine (row_small (hw i hi) hD h hb).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h5 : ((X i).card : ℚ) ≤ R := by exact_mod_cast hR i hi
    have h6 : (wt (X i).card : ℚ) ≤ wt R := by exact_mod_cast wt_mono (hR i hi)
    gcongr
  refine le_of_mul_le_mul_left ?_ hM
  calc ((allSt (Fin Q)).card : ℚ) * (Q * |∑ W ∈ allSt S, D W * Z W|) =
        Q * |((allSt (Fin Q)).card : ℚ) * ∑ W ∈ allSt S, D W * Z W| := by rw [abs_mul, abs_of_pos hM]; ring
    _ ≤ Q * (∑ σ ∈ allSt (Fin Q), |∑ W ∈ allSt S, (D (shuf b σ W) - D W) * Z (shuf b σ W)| +
          ∑ i ∈ I, |∑ W ∈ allSt S, D W * ∑ σ ∈ allSt (Fin Q), dev (X i) (w i) (shuf b σ W)|) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))) hQ'.le
    _ ≤ Q * ((allSt (Fin Q)).card • (3 * Q * ∑ W ∈ allSt S, |Z W|)) +
          I.card • ((6 * R + 3) * (wt R * R ^ 2) * ((allSt (Fin Q)).card * (allSt S).card)) := by
        rw [mul_add, mul_sum (s := I)]
        exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ h3) hQ'.le) (sum_le_card_nsmul _ _ _ h4)
    _ = _ := by rw [nsmul_eq_mul, nsmul_eq_mul]; ring

/-- the sum of the changes of the mean as a sum over all orders -/
theorem sum_cmean {ι : Type} {I : Finset ι} {X : ι → Finset S} {w : ι → Stack S} (hw : ∀ i ∈ I, OrderOf (X i) (w i)) (D : Stack S → ℚ) :
    ∑ i ∈ I, (cmean (X i) (w i) D - mean D) = (∑ W ∈ allSt S, D W * ∑ i ∈ I, dev (X i) (w i) W) / (allSt S).card := by
  rw [sum_congr rfl fun i hi => cmean_sub (hw i hi) D, ← sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun W _ => (mul_sum _ _ _).symm

end Pancake.Blank.Avg

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset

/-- **Many rows on different slots.** For most of many disjoint small sets `X i`, fixing the order of `X i` does not change the mean. -/
theorem mean_many (R : ℕ) {ε : ℚ} (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (S : Type) [Fintype S] (ι : Type) (I : Finset ι) (X : ι → Finset S)
    (w : ι → Stack S) (D : Stack S → ℚ), q₀ ≤ I.card → (∀ i ∈ I, (X i).card ≤ R) → (∀ i ∈ I, OrderOf (X i) (w i)) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (X i) (X j)) → Lip D →
    |∑ i ∈ I, (cmean (X i) (w i) D - mean D)| ≤ ε * I.card := by
  -- first the number `Q` of pieces, then the number of rows
  obtain ⟨n, hn⟩ := exists_nat_ge (3 * ((6 * R + 3) * (wt R * R ^ 2) : ℚ) / ε)
  rw [div_le_iff₀ hε] at hn
  set Q := n + 1 with hQ
  have hQ0 : (0 : ℚ) < Q := by positivity
  have hnQ : (n : ℚ) ≤ Q := by rw [hQ]; push_cast; linarith
  set δ : ℚ := 2 * ε / (9 * Q) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨q₀, hq₀⟩ := exists_nat_ge ((wt R : ℚ) / δ ^ 2)
  rw [div_le_iff₀ (by positivity)] at hq₀
  refine ⟨q₀ + 1, fun S _ ι I X w D hI hR hw hX hD => ?_⟩
  have hN : (0 : ℚ) < (allSt S).card := by exact_mod_cast allSt_pos
  have hq : (0 : ℚ) < I.card := by exact_mod_cast (Nat.succ_pos _).trans_le hI
  have hq' : (q₀ : ℚ) ≤ I.card := by exact_mod_cast (Nat.le_succ _).trans hI
  have h1 := Avg.rows_small hw hR hD (Nat.succ_pos n)
  have h2 := Avg.sum_sq hw hX (K := wt R) fun i hi => by exact_mod_cast Avg.wt_mono (hR i hi)
  have h3 := Avg.sum_abs (fun W => ∑ i ∈ I, Avg.dev (X i) (w i) W) (δ * I.card)
  rw [Avg.sum_cmean hw D, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  set A := ∑ W ∈ allSt S, |∑ i ∈ I, Avg.dev (X i) (w i) W|
  set B := |∑ W ∈ allSt S, D W * ∑ i ∈ I, Avg.dev (X i) (w i) W|
  have h4 : A ≤ δ * I.card * (allSt S).card := by
    have h5 : (wt R : ℚ) ≤ I.card * δ ^ 2 := hq₀.trans (mul_le_mul_of_nonneg_right hq' (by positivity))
    have h6 : (I.card : ℚ) * wt R * (allSt S).card ≤ I.card * (I.card * δ ^ 2) * (allSt S).card := by gcongr
    have h7 : 2 * (δ * I.card) * A ≤ 2 * (δ * I.card) * (δ * I.card * (allSt S).card) := by linarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  refine le_of_mul_le_mul_left ?_ hQ0
  have h5 : 3 * (Q : ℚ) ^ 2 * A ≤ 3 * (Q : ℚ) ^ 2 * (δ * I.card * (allSt S).card) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : 3 * (Q : ℚ) ^ 2 * (δ * I.card * (allSt S).card) = 2 / 3 * ε * Q * (I.card * (allSt S).card) := by
    rw [hδ]; field_simp; ring
  have h7 : ((6 * R + 3) * (wt R * R ^ 2) : ℚ) * (I.card * (allSt S).card) ≤ 1 / 3 * ε * Q * (I.card * (allSt S).card) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right hnQ hε.le
    linarith
  calc (Q : ℚ) * B ≤ _ := h1
    _ ≤ 2 / 3 * ε * Q * (I.card * (allSt S).card) + 1 / 3 * ε * Q * (I.card * (allSt S).card) := by
      refine add_le_add (h5.trans h6.le) (le_trans (le_of_eq ?_) h7)
      ring
    _ = Q * (ε * I.card * (allSt S).card) := by ring

end Pancake.Blank
