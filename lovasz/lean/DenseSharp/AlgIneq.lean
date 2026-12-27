import DenseSharp.AlgSq

/-! The basic inequalities for the numbers `P` of pure and `M` of mixed values:
`(M (M - N_Q))² ≤ m Q · M m τ₂(m)`, and, unless a coset of a subgroup of order `> W`
consists of pure values, `(P (P - N_Q))² ≤ m Q · W² P²`. -/

namespace DenseSharp

open Finset Dense
open scoped Classical

variable {G : Type*} [Group G] {a b r s u w : G} {m : ℕ} [NeZero m]

theorem mixed_ineq (H : Sys a b r s u w) (hm : orderOf r = m) (hodd : Odd m) {Q : ℝ} (hQ : 0 ≤ Q)
    (hN : bigCount m Q ≤ (Sys.mset r s w m).card) :
    (((Sys.mset r s w m).card : ℝ) * ((Sys.mset r s w m).card - bigCount m Q)) ^ 2 ≤
      m * Q * (((Sys.mset r s w m).card : ℝ) * (m * tau2 m)) := by
  choose! Y hY using fun (x : ZMod m) (hx : x ∈ Sys.mset r s w m) => (mem_filter.1 hx).2
  have hY' : ∀ x : ZMod m, x ∈ Sys.mset r s w m → ∀ X : ℤ, x = (X : ZMod m) →
      r ^ X * s ^ X * (r ^ Y x * w) = 1 := by
    intro x hx X e
    have h : r ^ (x.val : ℤ) = r ^ X := (zpow_eq_iff hm).2 (by rw [← e]; simp)
    exact (H.mx_congr h _).1 (hY x hx)
  let φ : ZMod m → ZMod m → ZMod m := fun x d => ((Y x - Y (x + d) : ℤ) : ZMod m)
  let g : ZMod m → ℕ := fun d => if h : (overlap (Sys.mset r s w m) d).Nonempty then
    Nat.gcd (φ h.choose d).val m else m
  have ind : ∀ d x x', x ∈ overlap (Sys.mset r s w m) d → x' ∈ overlap (Sys.mset r s w m) d →
      Nat.gcd (φ x d).val m ∣ Nat.gcd (φ x' d).val m := by
    intro d x x' hx hx'
    rw [mem_shift] at hx hx'
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨X', rfl⟩ := ZMod.intCast_surjective x'
    simp only [φ, gcd_cast]
    have h := H.mixed_order (hY' _ hx.1 X rfl) (hY' _ hx.2 (X + D) (by push_cast; rfl))
      (hY' _ hx'.1 X' rfl) (hY' _ hx'.2 (X' + D) (by push_cast; rfl))
      ((m / Int.gcd (Y (X : ZMod m) - Y ((X : ZMod m) + (D : ZMod m))) m : ℕ) : ℤ)
    have h2 := gcd_dvd_of hm (h.1 (one_of_gcd hm _))
    have h3 : ((Int.gcd (Y (X : ZMod m) - Y ((X : ZMod m) + (D : ZMod m))) m : ℕ) : ℤ) ∣ (m : ℤ) :=
      Int.gcd_dvd_right _ _
    exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd h2 h3)
  have ge : ∀ d x, x ∈ overlap (Sys.mset r s w m) d → g d = Nat.gcd (φ x d).val m := by
    intro d x hx
    have hne : (overlap (Sys.mset r s w m) d).Nonempty := ⟨x, hx⟩
    simp only [g, dite_eq_left hne]
    exact Nat.dvd_antisymm (ind d _ _ hne.choose_spec hx) (ind d _ _ hx hne.choose_spec)
  have hpc := pair_count (Sys.mset r s w m) (Sys.cset r s m) g ?_ ?_ ?_ hQ hN
  rotate_left
  · intro d
    by_cases h : (overlap (Sys.mset r s w m) d).Nonempty
    · simp only [g, dite_eq_left h]; exact Nat.gcd_pos_of_pos_right _ (NeZero.pos m)
    · simp only [g, dite_eq_right h]; exact NeZero.pos m
  · intro d x hx x' hx' hg
    have g1 := ge d x hx
    have g2 := ge d x' hx'
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨X, hX⟩ : ∃ X : ℤ, X = x.val := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X : ℤ, X = x'.val := ⟨_, rfl⟩
    have eX : x = (X : ZMod m) := by rw [hX]; simp
    have eX' : x' = (X' : ZMod m) := by rw [hX']; simp
    rw [← hX, ← hX'] at hg
    rw [mem_shift] at hx hx'
    simp only [φ, gcd_cast] at g1 g2
    obtain ⟨k, hk⟩ := bez (r := r) hm (g1 ▸ hg)
    obtain ⟨l, hl⟩ := bez (r := r) hm (g2 ▸ hg)
    have := H.mixed_comm (hY' _ hx.1 X eX) (hY' _ hx.2 (X + D) (by rw [eX]; push_cast; rfl))
      (hY' _ hx'.1 X' eX') (hY' _ hx'.2 (X' + D) (by rw [eX']; push_cast; rfl)) hk hl
    rw [eX, eX', ← Int.cast_sub, H.mem_cset hm]
    exact this
  · intro x hx
    refine ⟨φ x, fun d d' hd hd' e => ?_, fun d hd => ge d x (mem_shift.2 ⟨hx, hd⟩)⟩
    have e1 : r ^ (Y (x + d) - Y (x + d')) = 1 := by
      have := (zpow_eq_iff (r := r) hm).2 e
      rw [zpow_sub, zpow_sub, mul_right_inj, inv_inj] at this
      rw [zpow_sub, this, mul_inv_cancel]
    obtain ⟨D, rfl⟩ := ZMod.intCast_surjective d
    obtain ⟨D', rfl⟩ := ZMod.intCast_surjective d'
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    have h := H.inj_y (d := D' - D) (hY' _ hd (X + D) (by push_cast; rfl))
      (hY' _ hd' (X + D + (D' - D)) (by push_cast; ring)) e1
    have h2 : r ^ D' = r ^ D := by rwa [zpow_sub, mul_inv_eq_one] at h
    exact ((zpow_eq_iff hm).1 h2).symm
  refine hpc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set M := (Sys.mset r s w m).card
  have term : ∀ t ∈ Sys.cset r s m, ((overlap (Sys.mset r s w m) t).card : ℝ) ^ 2 ≤
      M * (if m ∣ Nat.gcd t.val m * Nat.gcd t.val m then (Nat.gcd t.val m : ℝ) else 0) := by
    intro t ht
    rcases Finset.eq_empty_or_nonempty (overlap (Sys.mset r s w m) t) with he | hne
    · rw [he]; simp only [card_empty, Nat.cast_zero]; norm_num
      split_ifs <;> positivity
    · have hd : m ∣ Nat.gcd t.val m * Nat.gcd t.val m := by
        rw [← pow_two]; exact sq_dvd H hm hodd ht hne
      simp only [hd, ↓reduceIte]
      have c1 : (overlap (Sys.mset r s w m) t).card ≤ M :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have c2 := Sys.card_shift_mset H hm hodd ht
      have c1' : ((overlap (Sys.mset r s w m) t).card : ℝ) ≤ M := by exact_mod_cast c1
      have c2' : ((overlap (Sys.mset r s w m) t).card : ℝ) ≤ Nat.gcd t.val m := by exact_mod_cast c2
      rw [pow_two]
      exact mul_le_mul c1' c2' (by positivity) (by positivity)
  refine (Finset.sum_le_sum term).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => ?_).trans
    sum_gcd_sq_dvd
  split_ifs <;> positivity

/-- Unless a coset of a subgroup of order `> W` consists of pure values. -/
theorem pure_ineq (H : Sys a b r s u w) (hm : orderOf r = m) (W : ℕ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hN : bigCount m Q ≤ (Sys.pset r s u m).card) :
    (∃ g : ℕ, g ∣ m ∧ g * W < m ∧ ∃ x : ℤ, ∀ k : ℤ,
      r ^ (x + g * k) * u ^ (x + g * k) * s ^ (x + g * k) = 1) ∨
    (((Sys.pset r s u m).card : ℝ) * ((Sys.pset r s u m).card - bigCount m Q)) ^ 2 ≤
      m * Q * ((W : ℝ) * W * ((Sys.pset r s u m).card : ℝ) ^ 2) := by
  by_cases hc : ∃ t ∈ Sys.cset r s m, (overlap (Sys.pset r s u m) t).Nonempty ∧
      Nat.gcd t.val m * W < m
  · left
    obtain ⟨t, ht, ⟨x, hx⟩, hW⟩ := hc
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    rw [mem_shift, ← Int.cast_add, H.mem_pset hm, H.mem_pset hm] at hx
    rw [H.mem_cset hm] at ht
    rw [gcd_cast] at hW
    refine ⟨_, by exact_mod_cast Int.gcd_dvd_right t (m : ℤ), hW, x, fun k => ?_⟩
    obtain ⟨j, hj⟩ := bez (r := r) (m := m) hm (e := t) (t := Int.gcd t m * k) (dvd_mul_right _ _)
    refine (H.pr_congr ?_).2 (H.coset ht hx.1 hx.2 j)
    rw [zpow_add, zpow_add, hj]
  · right
    push Not at hc
    have h0 := pair_count (Sys.pset r s u m) (Sys.cset r s m) (fun d => Nat.gcd d.val m)
      (fun d => Nat.gcd_pos_of_pos_right _ (NeZero.pos m)) ?_
      (fun x _ => ⟨id, fun _ _ _ _ h => h, fun _ _ => rfl⟩) hQ hN
    · refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      set P := (Sys.pset r s u m).card
      have h1 : ∑ t ∈ Sys.cset r s m, ((overlap (Sys.pset r s u m) t).card : ℝ) ^ 2 ≤
          ∑ t ∈ univ.filter (fun e : ZMod m => m ≤ Nat.gcd e.val m * W), (P : ℝ) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (Sys.cset r s m)
          (fun e : ZMod m => m ≤ Nat.gcd e.val m * W)]
        have z : ∑ t ∈ (Sys.cset r s m).filter (fun e : ZMod m => ¬ m ≤ Nat.gcd e.val m * W),
            ((overlap (Sys.pset r s u m) t).card : ℝ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          obtain ⟨h1, h2⟩ := mem_filter.1 ht
          rcases Finset.eq_empty_or_nonempty (overlap (Sys.pset r s u m) t) with h | h
          · rw [h]; simp
          · exact absurd (hc t h1 h) h2
        rw [z, add_zero]
        refine (Finset.sum_le_sum fun t _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset_filter _ (subset_univ _)) fun _ _ _ => by positivity)
        have : (overlap (Sys.pset r s u m) t).card ≤ P :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have : ((overlap (Sys.pset r s u m) t).card : ℝ) ≤ P := by exact_mod_cast this
        gcongr
      refine h1.trans ?_
      rw [sum_const, nsmul_eq_mul]
      have := card_big_gcd (m := m) W
      have : ((univ.filter fun e : ZMod m => m ≤ Nat.gcd e.val m * W).card : ℝ) ≤ W * W := by
        exact_mod_cast this
      gcongr
    · intro d x hx x' hx' hg
      obtain ⟨d, rfl⟩ := ZMod.intCast_surjective d
      obtain ⟨X, hX⟩ : ∃ X : ℤ, X = x.val := ⟨_, rfl⟩
      obtain ⟨X', hX'⟩ : ∃ X : ℤ, X = x'.val := ⟨_, rfl⟩
      have eX : x = (X : ZMod m) := by rw [hX]; simp
      have eX' : x' = (X' : ZMod m) := by rw [hX']; simp
      rw [← hX, ← hX', gcd_cast] at hg
      rw [mem_shift, eX, ← Int.cast_add, H.mem_pset hm, H.mem_pset hm] at hx
      rw [mem_shift, eX', ← Int.cast_add, H.mem_pset hm, H.mem_pset hm] at hx'
      rw [eX, eX', ← Int.cast_sub, H.mem_cset hm]
      obtain ⟨k, hk⟩ := bez (r := r) hm hg
      rw [hk, zpow_mul]
      exact ((H.p2 hx.1 hx'.1 hx.2 hx'.2).zpow_right k).symm

end DenseSharp
