import BurntStack.Insertion

/-!
# Sorting the all-burnt stack of `n` pancakes, `n` even and at least 24

The value `3n/2 + 1` is **not a new result**: it is due to Laurent Pierre (arXiv 1601.06278).
The lower bound is Theorem 1 of Josef Cibulka (arXiv 0901.3119). The two starting sequences are those
of G. Jäger and N. Oijid (arXiv 2601.09447). Nothing is assumed: all of it is proved here.
-/

namespace BurntStack

/-- `ks` is a list of flips (each of between 1 and `n` pancakes) from the all-burnt to the sorted stack -/
def Solves (n : ℕ) (ks : List ℕ) : Prop :=
  (∀ k ∈ ks, 1 ≤ k ∧ k ≤ n) ∧ flips ks (allBurnt n) = sorted n

/-- the least number of flips from `-1, -2, ..., -n` to `1, 2, ..., n` -/
noncomputable def fewest (n : ℕ) : ℕ := sInf {m | ∃ ks, Solves n ks ∧ ks.length = m}

/-! ## Lower bound -/

/-- the stack `e, 2e, ..., ne`: sorted for `e = 1`, all burnt for `e = -1` -/
def ladder (e a : ℤ) (n : ℕ) : List ℤ := (seg a n).map (e * ·)

theorem ladder_succ (e a : ℤ) (n : ℕ) : ladder e a (n + 1) = e * (a + 1) :: ladder e (a + 1) n := by
  rw [ladder, Nat.add_comm, seg_add]; simp [ladder, seg]
theorem ladder_two (e : ℤ) (n : ℕ) :
    ladder e 0 (n + 2) = ladder e 0 n ++ [e * (n + 1)] ++ [e * (n + 2)] := by
  rw [ladder, seg_add]; simp [ladder, seg, List.range_succ, add_assoc]

theorem ad_ladder {e : ℤ} (he : e = 1 ∨ e = -1) (a : ℤ) :
    ad e (e * (a + 1)) (e * (a + 1 + 1)) = 1 ∧ ad (-e) (e * (a + 1)) (e * (a + 1 + 1)) = 0 := by
  unfold ad; rcases he with rfl | rfl <;> constructor <;> split_ifs <;> omega

theorem S_ladder {e : ℤ} (he : e = 1 ∨ e = -1) : ∀ (j : ℕ) (a : ℤ),
    S e (ladder e a (j + 2)) = 3 * (j + 1) - 1 ∧ S (-e) (ladder e a (j + 2)) = 0
  | 0, a => by
    have := ad_ladder he a
    simp only [ladder_succ, S, this]; simp [ladder, seg, S, fp]
  | j + 1, a => by
    have h1 := ad_ladder he a
    have h2 := ad_ladder he (a + 1)
    have ih := S_ladder he j (a + 1)
    rw [ladder_succ, ladder_succ] at ih
    rw [ladder_succ, ladder_succ, ladder_succ, S, ih.1, h1.1, S, ih.2, h1.2]
    simp [fp, h2]; ring

theorem Occ_ladder {e : ℤ} (he : e = 1 ∨ e = -1) : ∀ (j : ℕ) (a : ℤ), ¬ Occ (-e) (ladder e a j)
  | 0, a => by simp [ladder, seg, Occ]
  | 1, a => by simp [ladder, seg, Occ]
  | j + 2, a => by
    have ih := Occ_ladder he (j + 1) (a + 1)
    rw [ladder_succ] at ih
    rw [ladder_succ, ladder_succ, Occ]
    refine not_or.2 ⟨?_, ih⟩
    unfold Pr; rcases he with rfl | rfl <;> omega

theorem V_ladder {e : ℤ} (he : e = 1 ∨ e = -1) (j : ℕ) :
    V (j + 2) e (ladder e 0 (j + 2)) = 3 * (j + 2) + 2 ∧ V (j + 2) (-e) (ladder e 0 (j + 2)) = 0 := by
  have h1 := ad_ladder he 0
  have h2 := ad_ladder he j
  have hS := S_ladder he j 0
  have hO := Occ_ladder he (j + 2) 0
  have l1 : lst (ladder e 0 (j + 2)) = e * (j + 2) := by rw [ladder_two, lst_concat]
  have l2 : pen (ladder e 0 (j + 2)) = e * (j + 1) := by rw [ladder_two, pen_concat, lst_concat]
  have l3 : hd (ladder e 0 (j + 2)) = e * (0 + 1) := by rw [ladder_succ, hd_cons]
  have l4 : sec (ladder e 0 (j + 2)) = e * (0 + 1 + 1) := by rw [ladder_succ, sec_cons, ladder_succ, hd_cons]
  have l5 : 2 ≤ (ladder e 0 (j + 2)).length := by simp [ladder]
  have hf : ∀ e', fp e' (ladder e 0 (j + 2)) = ad e' (e * (0 + 1)) (e * (0 + 1 + 1)) := fun e' => by
    rw [fp, ite_eq_left l5, l3, l4]
  have hB : B (j + 2) e (ladder e 0 (j + 2)) = 4 := by
    rw [B, l1, ite_eq_left (by push_cast; ring), lp, ite_eq_left l5, l1, l2,
      show e * ((j : ℤ) + 2) = e * (j + 1 + 1) by ring, h2.1]; rfl
  have hB' : B (j + 2) (-e) (ladder e 0 (j + 2)) = 0 := by
    rw [B, l1, ite_eq_right]
    push_cast; rcases he with rfl | rfl <;> omega
  have hO1 : O e (ladder e 0 (j + 2)) = 1 := by
    rw [O, ite_eq_left]
    left
    rw [ladder_succ, ladder_succ, Occ]
    left; left; constructor <;> ring
  have hO2 : O (-e) (ladder e 0 (j + 2)) = 0 := by
    rw [O, ite_eq_right]
    rintro (g | ⟨-, g⟩)
    · exact hO g
    · rw [l4] at g; exact g (by ring)
  constructor
  · rw [V, hS.1, hf, h1.1, hB, hO1]; ring
  · rw [V, hS.2, hf, h1.2, hB', hO2]; rfl

theorem W_allBurnt {n : ℕ} (hn : 2 ≤ n) : W n (allBurnt n) = -(3 * n + 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have e : allBurnt (j + 2) = ladder (-1) 0 (j + 2) := by simp [allBurnt, sorted, ladder]
  have := V_ladder (Or.inr rfl) j
  rw [neg_neg] at this
  rw [W, e, this.1, this.2]; push_cast; ring

theorem W_sorted {n : ℕ} (hn : 2 ≤ n) : W n (sorted n) = 3 * n + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have e : sorted (j + 2) = ladder 1 0 (j + 2) := by simp [sorted, ladder]
  have := V_ladder (Or.inl rfl) j
  rw [W, e, this.1, this.2]; push_cast; ring

/-- **Cibulka's lower bound**: at least `(3n + 2) / 2` flips, for every `n ≥ 2`. -/
theorem lower_bound {n : ℕ} (hn : 2 ≤ n) {ks : List ℕ} (h : Solves n ks) : 3 * n + 2 ≤ 2 * ks.length := by
  have := W_flips hn ks (good_allBurnt n) (fun k hk => (h.1 k hk).1)
  rw [h.2, W_allBurnt hn, W_sorted hn] at this
  omega

/-! ## Upper bound -/

theorem Star.solves {n : ℕ} {v : ℤ} {m : ℕ} (h : Star n v m) : ∃ ks, Solves n ks ∧ ks.length = m := by
  obtain ⟨-, -, w1, w2, w3, w4, P, R, S, R2, Q, R3, hk, e1, e2, e3, e4, hQ, hm⟩ := h
  have hn : (allBurnt n).length = n := (good_allBurnt n).len
  have l1 := congrArg List.length e1
  have l2 := congrArg List.length e2
  have l3 := congrArg List.length e3
  simp at l1 l2 l3
  have hQ' := List.length_pos_iff.2 hQ
  refine ⟨w1 ++ (P.length + 1) :: (w2 ++ (S.length + 1) :: (w3 ++ Q.length :: w4)), ⟨?_, ?_⟩, ?_⟩
  · intro k g
    simp only [List.mem_append, List.mem_cons] at g hk
    rcases g with g | g | g | g | g | g | g
    · exact hk k (by simp [g])
    · omega
    · exact hk k (by simp [g])
    · omega
    · exact hk k (by simp [g])
    · omega
    · exact hk k (by simp [g])
  · rw [flips_append, flips_cons, e1,
      flip_eq (k := P.length + 1) (P ++ [-v]) (-(v + 1) :: R) (t := v :: rn P ++ -(v + 1) :: R)
        (by simp) (by simp) (by rw [rn_append]; simp [rn]), flips_append, flips_cons, e2,
      flip_eq (k := S.length + 1) (-v :: S) ((v + 1) :: R2) (t := rn S ++ v :: (v + 1) :: R2)
        rfl (by simp) (by rw [rn_cons]; simp), flips_append, flips_cons, e3, flip_len _ _ rfl, e4]
  · simp only [List.length_append, List.length_cons]; omega

set_option maxRecDepth 4000

theorem star24 : Star 24 9 37 := by
  refine ⟨by decide, by decide, [24, 10, 12, 20], [15, 5, 8, 19, 17, 5, 10, 14, 7, 22, 17],
    [13, 10, 21, 23, 18, 11, 20, 6, 18, 24, 9, 7, 19], [16, 23, 9, 15, 11, 18],
    [-5, -6, -7, -8], [-11, -12, -15, -16, -17, -18, -19, -20, -21, -22, -23, -24, 14, 13, 4, 3, 2, 1],
    [-22, -21, 16, 17, 11], [-5, -6, -23, -24, 14, 15, 12, 13, 4, 3, 8, 7, -18, -19, -20, 2, 1],
    [11, 12, 13, 4, 5], [-8, -3, -2, -1, 19, 20, 21, 22, 23, 6, 7, -18, -17, -16, -15, -14, 24], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem star26 : Star 26 17 40 := by
  refine ⟨by decide, by decide, [12, 8, 25, 10, 14, 26, 21, 18, 13, 8, 24, 9, 12, 8, 22], [7, 23, 19, 25, 11, 23],
    [6, 11, 13, 9, 6, 22, 10, 14, 12, 18], [24, 7, 14, 18, 21, 26],
    [3, 2, -16], [-19, 11, 10, 9, 8, -22, -23, -24, 6, 7, -20, -21, -14, -15, 25, 26, -5, -4, 12, 13, -1],
    [10, 9, 8, -22, -23, -24, 6, 7, -20, -21, -14, -13, -12, -11, 19], [3, 4, 5, -26, -25, 15, 16, -2, -1],
    [19, 20, 21, 22, 23, -9, -8, -7, -6, 24, 25, 26, -5, -4, -3], [10, 11, 12, 13, 14, 15, 16, -2, -1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem star_all (k : ℕ) : (∃ v, Star (24 + 4 * k) v (37 + 6 * k)) ∧ ∃ v, Star (26 + 4 * k) v (40 + 6 * k) := by
  induction k with
  | zero => exact ⟨⟨_, star24⟩, _, star26⟩
  | succ k ih =>
    obtain ⟨⟨v, h⟩, v', h'⟩ := ih
    exact ⟨⟨_, h.step⟩, _, h'.step⟩

/-- **Theorem** (Pierre). For every even `n ≥ 24`, turning the all-burnt stack into the sorted stack
takes exactly `3n/2 + 1` flips: that many suffice, and no fewer do. -/
theorem fewest_even {n : ℕ} (h : Even n) (hn : 24 ≤ n) :
    (∃ ks, Solves n ks ∧ ks.length = 3 * n / 2 + 1) ∧ (∀ ks, Solves n ks → 3 * n / 2 + 1 ≤ ks.length) ∧
      fewest n = 3 * n / 2 + 1 := by
  have hlow : ∀ ks, Solves n ks → 3 * n / 2 + 1 ≤ ks.length := fun ks hk => by
    have := lower_bound (by omega) hk; omega
  have hup : ∃ ks, Solves n ks ∧ ks.length = 3 * n / 2 + 1 := by
    obtain ⟨r, rfl⟩ := h
    obtain ⟨k, hk⟩ : ∃ k, r + r = 24 + 4 * k ∨ r + r = 26 + 4 * k := ⟨(r - 12) / 2, by omega⟩
    rcases hk with hk | hk
    · obtain ⟨v, g⟩ := (star_all k).1
      rw [hk]; obtain ⟨ks, a, b⟩ := g.solves; exact ⟨ks, a, by omega⟩
    · obtain ⟨v, g⟩ := (star_all k).2
      rw [hk]; obtain ⟨ks, a, b⟩ := g.solves; exact ⟨ks, a, by omega⟩
  refine ⟨hup, hlow, le_antisymm (Nat.sInf_le hup) (le_csInf ⟨_, hup⟩ ?_)⟩
  rintro m ⟨ks, a, rfl⟩
  exact hlow ks a

end BurntStack
