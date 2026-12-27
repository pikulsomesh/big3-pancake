import PancakeBounds.ScatterProb
import PancakeBounds.ScatterGap
import PancakeBounds.ScatterFree

/-!
# A random background of rows

A row starts at every `x` with `ω x = 0` and visits `x, r x, …, r ^ (N₀ - 1) x`, where `r = p * q`. `Oc` is the set of the visited places.
Around a free letter the places are visited independently.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.FT.Restart Finset Equiv

variable {α : Type} {p q : Perm α}

/-! ### Places visited by the same row -/

theorem rr_word (m : ℕ) (y : α) : ((p * q) ^ m) y = Wd p q (List.replicate m 1) y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih => rw [pow_succ, Perm.mul_apply, ih, List.replicate_succ]; simp [Wd]

/-- the starts of the rows that visit `y` -/
def Hit (p q : Perm α) (N₀ : ℕ) (y : α) : Set α := {x | ∃ i < N₀, ((p * q) ^ i) x = y}

/-- two places near a free letter, visited by one row -/
theorem same_row {L N₀ : ℕ} {a : α} (H : Fr p q L a) {d d' : ℤ} {u u' : List ℤ} (hd : |d| + 1 ≤ L) (hd' : |d'| + 1 ≤ L)
    (hu : u.length + N₀ ≤ L) (hu' : u'.length + N₀ ≤ L) (he : ∀ e ∈ u, |e| ≤ L) (he' : ∀ e ∈ u', |e| ≤ L) {x : α}
    (h : x ∈ Hit p q N₀ ((q ^ d) (Wd p q u a))) (h' : x ∈ Hit p q N₀ ((q ^ d') (Wd p q u' a))) :
    (d = d' ∧ u = u') ∨ (d = 0 ∧ u'.length < u.length) ∨ (d' = 0 ∧ u.length < u'.length) := by
  have hL : (1 : ℤ) ≤ L := by linarith [abs_nonneg d]
  have key : ∀ {d d' : ℤ} {u u' : List ℤ}, |d| + 1 ≤ L → |d'| + 1 ≤ L → u.length + N₀ ≤ L → u'.length + N₀ ≤ L → (∀ e ∈ u, |e| ≤ L) →
      (∀ e ∈ u', |e| ≤ L) → ∀ m < N₀, ((p * q) ^ m) ((q ^ d) (Wd p q u a)) = (q ^ d') (Wd p q u' a) →
      (d = d' ∧ u = u') ∨ (d' = 0 ∧ u.length < u'.length) := by
    intro d d' u u' hd hd' hu hu' he he' m hm h
    cases m with
    | zero =>
      simp only [pow_zero, Perm.one_apply] at h
      exact .inl (H d d' u u' (by linarith) (by linarith) (by omega) (by omega) he he' h)
    | succ m =>
      have h1 : Wd p q (u ++ (1 + d) :: List.replicate m 1) a = (q ^ d') (Wd p q u' a) := by
        rw [Wd_append, Wd, zpow_add, Perm.mul_apply, ← h, pow_succ, Perm.mul_apply, rr_word]; simp
      have h2 := H 0 d' (u ++ (1 + d) :: List.replicate m 1) u' (by simp) (by linarith) (by simp; omega) (by omega) (by
        intro e h
        rcases List.mem_append.1 h with h | h
        · exact he e h
        · rcases List.mem_cons.1 h with rfl | h
          · exact (abs_add_le _ _).trans (by simp; linarith)
          · rw [List.eq_of_mem_replicate h]; simpa using hL) he' (by simpa using h1)
      refine .inr ⟨h2.1.symm, ?_⟩
      rw [← h2.2]; simp
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨j, hj, h'⟩ := h'
  rcases le_total i j with hij | hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rcases key hd hd' hu hu' he he' m (by omega) (by rw [← h, ← h', Nat.add_comm, pow_add, Perm.mul_apply]) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rcases key hd' hd hu' hu he' he m (by omega) (by rw [← h, ← h', Nat.add_comm, pow_add, Perm.mul_apply]) with h | h
    · exact .inl ⟨h.1.symm, h.2.symm⟩
    · exact .inr (.inl h)

theorem hit_card {L N₀ : ℕ} {a : α} (H : Fr p q L a) {d : ℤ} {u : List ℤ} (hd : |d| + 1 ≤ L) (hu : u.length + N₀ ≤ L) (he : ∀ e ∈ u, |e| ≤ L)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N₀) : ((p * q) ^ i) ((q ^ d) (Wd p q u a)) ≠ ((p * q) ^ j) ((q ^ d) (Wd p q u a)) := by
  have hL : (1 : ℤ) ≤ L := by linarith [abs_nonneg d]
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [show i + m + 1 = i + (m + 1) by omega, pow_add, Perm.mul_apply] at h
  have h := ((p * q) ^ i).injective h
  have h1 : Wd p q (u ++ (1 + d) :: List.replicate m 1) a = (q ^ d) (Wd p q u a) := by
    rw [Wd_append, Wd, zpow_add, Perm.mul_apply]
    conv_rhs => rw [h, pow_succ, Perm.mul_apply, rr_word]
    simp
  have h2 := H 0 d (u ++ (1 + d) :: List.replicate m 1) u (by simp) (by linarith) (by simp; omega) (by omega) (by
    intro e h
    rcases List.mem_append.1 h with h | h
    · exact he e h
    · rcases List.mem_cons.1 h with rfl | h
      · exact (abs_add_le _ _).trans (by simp; linarith)
      · rw [List.eq_of_mem_replicate h]; simpa using hL) he (by simpa using h1)
  simp at h2

/-! ### One direction -/

variable [Fintype α] [DecidableEq α] {K : ℕ}

/-- the visited places -/
def Oc (p q : Perm α) (N₀ : ℕ) (ω : α → Fin K) : Set α := {y | ∃ x ∈ Hit p q N₀ y, (ω x).val = 0}

/-- the starts that matter for the next `M` places in the direction `s` -/
def DW (p q s : Perm α) (N₀ M : ℕ) (c : α) : Set α := {x | ∃ d : ℕ, 1 ≤ d ∧ d ≤ M ∧ x ∈ Hit p q N₀ ((s ^ d) c)}

/-- the places in the direction `s` are visited independently -/
structure Ind (p q s : Perm α) (N₀ M : ℕ) (c : α) : Prop where
  inj : ∀ d ≤ M, 1 ≤ d → ∀ i j, i < j → j ≤ N₀ → ((p * q) ^ i) ((s ^ d) c) ≠ ((p * q) ^ j) ((s ^ d) c)
  disj : ∀ d ≤ M, 1 ≤ d → ∀ d' ≤ M, 1 ≤ d' → ∀ x, x ∈ Hit p q N₀ ((s ^ d) c) → x ∈ Hit p q N₀ ((s ^ d') c) → d = d'

/-- the next `x` places are free -/
noncomputable def nx (p q s : Perm α) (N₀ : ℕ) (c : α) (x : ℕ) (ω : α → Fin K) : ℚ := ind (∀ d, 1 ≤ d → d ≤ x → (s ^ d) c ∉ Oc p q N₀ ω)

theorem nx_on (p q s : Perm α) (N₀ : ℕ) (c : α) {x M : ℕ} (hx : x ≤ M) : On (nx (K := K) p q s N₀ c x) (DW p q s N₀ M c) := by
  intro ω ω' h
  unfold nx
  congr 1
  refine propext (forall_congr' fun d => forall_congr' fun h1 => forall_congr' fun h2 => not_congr ?_)
  constructor <;> rintro ⟨y, h3, h4⟩ <;> refine ⟨y, h3, ?_⟩
  · rw [← h y ⟨d, h1, by omega, h3⟩]; exact h4
  · rw [h y ⟨d, h1, by omega, h3⟩]; exact h4

theorem nx_mean (hK : 0 < K) {s : Perm α} {N₀ M : ℕ} {c : α} (H : Ind p q s N₀ M c) {x : ℕ} (hx : x ≤ M) :
    Ex (nx (K := K) p q s N₀ c x) = ((1 - 1 / K) ^ N₀) ^ x := by
  classical
  let Hf : ℕ → Finset α := fun d => (range N₀).image fun i => (((p * q) ^ i)⁻¹ : Perm α) ((s ^ d) c)
  have hHf : ∀ d y, y ∈ Hf d ↔ y ∈ Hit p q N₀ ((s ^ d) c) := by
    intro d y
    simp only [Hf, mem_image, mem_range, Hit, Set.mem_ofPred_eq]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [Perm.inv_eq_iff_eq, eq_comm]
  have hc : ∀ d ≤ M, 1 ≤ d → (Hf d).card = N₀ := by
    intro d h1 h2
    rw [card_image_of_injOn, card_range]
    have key : ∀ i j, i < j → j < N₀ → (((p * q) ^ i)⁻¹ : Perm α) ((s ^ d) c) ≠ (((p * q) ^ j)⁻¹ : Perm α) ((s ^ d) c) := by
      intro i j hij hj h
      refine H.inj d h1 h2 0 (j - i) (by omega) (by omega) ?_
      have h0 := h
      rw [Perm.inv_eq_iff_eq] at h
      have e : (p * q) ^ j = (p * q) ^ (j - i) * (p * q) ^ i := by rw [← pow_add]; congr 1; omega
      have h4 : ((p * q) ^ j) ((((p * q) ^ i)⁻¹ : Perm α) ((s ^ d) c)) = ((p * q) ^ (j - i)) ((s ^ d) c) := by
        rw [e, Perm.mul_apply]; simp
      rw [← h4]
      rw [h0]; simp
    intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact key i j h1 (mem_range.1 hj) h
    · exact key j i h1 (mem_range.1 hi) h.symm
  have e : nx (K := K) p q s N₀ c x = fun ω => ind (∀ y ∈ (Icc 1 x).biUnion Hf, (ω y).val ≠ 0) := by
    funext ω
    unfold nx; congr 1
    refine propext ⟨fun h y hy => ?_, fun h d h1 h2 => ?_⟩
    · obtain ⟨d, hd, hy⟩ := mem_biUnion.1 hy
      rw [mem_Icc] at hd
      exact fun h' => h d hd.1 hd.2 ⟨y, (hHf d y).1 hy, h'⟩
    · rintro ⟨y, h3, h4⟩
      exact h y (mem_biUnion.2 ⟨d, mem_Icc.2 ⟨h1, h2⟩, (hHf d y).2 h3⟩) h4
  rw [e, Ex_none hK, card_biUnion, sum_congr rfl (fun d hd => hc d (by rw [mem_Icc] at hd; omega) (mem_Icc.1 hd).1)]
  · rw [sum_const, Nat.card_Icc, smul_eq_mul, ← pow_mul]; congr 1; rw [Nat.mul_comm]; congr 1
  · intro d hd d' hd' hne
    show Disjoint (Hf d) (Hf d')
    rw [disjoint_left]
    rw [mem_coe, mem_Icc] at hd hd'
    exact fun y hy hy' => hne (H.disj d (by omega) hd.1 d' (by omega) hd'.1 y ((hHf d y).1 hy) ((hHf d' y).1 hy'))

/-- the distance is `1` or `2` modulo `3`, and at most `3 m`; `j = 1` or `j = 2` -/
noncomputable def jj (p q s : Perm α) (N₀ : ℕ) (c : α) (m j : ℕ) (ω : α → Fin K) : ℚ :=
  ∑ t ∈ range m, (nx p q s N₀ c (3 * t + (j - 1)) ω - nx p q s N₀ c (3 * t + j) ω)

theorem jj_on (p q s : Perm α) (N₀ : ℕ) (c : α) {m j : ℕ} (hj : j ≤ 2) : On (jj (K := K) p q s N₀ c m j) (DW p q s N₀ (3 * m) c) := by
  intro ω ω' h
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [nx_on p q s N₀ c (M := 3 * m) (by omega) ω ω' h, nx_on p q s N₀ c (M := 3 * m) (by omega) ω ω' h]

theorem jj_mean (hK : 0 < K) {s : Perm α} {N₀ m : ℕ} {c : α} (H : Ind p q s N₀ (3 * m) c) {j : ℕ} (hj : j ≤ 2) (hj' : 1 ≤ j) :
    Ex (jj (K := K) p q s N₀ c m j) = ((1 - 1 / K) ^ N₀) ^ (j - 1) * ((1 - (1 - 1 / K) ^ N₀) * ∑ t ∈ range m, (((1 - 1 / K : ℚ) ^ N₀) ^ 3) ^ t) := by
  unfold jj
  rw [Ex_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  rw [Ex_sub, nx_mean hK H (by omega), nx_mean hK H (by omega)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj'
  rw [Nat.add_sub_cancel, ← pow_mul ((1 - 1 / K : ℚ) ^ N₀) 3 t, show 3 * t + (j + 1) = (3 * t + j) + 1 by ring, pow_succ, pow_add]
  ring

/-- the meaning of `nx`, `jj` -/
theorem nx_eq {s : Perm α} (N₀ : ℕ) (c : α) (x : ℕ) (ω : α → Fin K) :
    nx p q s N₀ c x ω = ind (up s (Oc p q N₀ ω) c = 0 ∨ x < up s (Oc p q N₀ ω) c) := by
  unfold nx; congr 1
  set O := Oc p q N₀ ω
  by_cases h : ∃ u, 1 ≤ u ∧ (s ^ u) c ∈ O
  · have h1 : 1 ≤ up s O c ∧ (s ^ up s O c) c ∈ O := Nat.sInf_mem h
    refine propext ⟨fun h2 => .inr ?_, fun h2 d h3 h4 => up_min h3 (by omega)⟩
    by_contra h3
    exact h2 _ h1.1 (by omega) h1.2
  · have h1 : up s O c = 0 := by
      unfold up
      rw [Nat.sInf_eq_zero]; right
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun h' => h ⟨u, h'⟩
    exact propext ⟨fun _ => .inl h1, fun _ d h3 _ h4 => h ⟨d, h3, h4⟩⟩

theorem jj_eq {s : Perm α} (N₀ : ℕ) (c : α) (m : ℕ) {j : ℕ} (hj : j ≤ 2) (hj' : 1 ≤ j) (ω : α → Fin K) :
    jj p q s N₀ c m j ω = ind (1 ≤ up s (Oc p q N₀ ω) c ∧ up s (Oc p q N₀ ω) c ≤ 3 * m ∧ up s (Oc p q N₀ ω) c % 3 = j) := by
  unfold jj
  simp only [nx_eq]
  generalize up s (Oc p q N₀ ω) c = u
  induction m with
  | zero => rw [ind_neg (by omega)]; rfl
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h1 : u = 3 * m + j
    · rw [ind_neg (by omega), ind_pos (by omega), ind_neg (by omega), ind_pos (by omega)]; norm_num
    · by_cases h2 : u = 0 ∨ 3 * m + j < u
      · rw [ind_neg (by omega), ind_pos (by omega), ind_pos h2, ind_neg (by omega)]; norm_num
      · rw [ind_neg h2, ind_neg (by omega : ¬(u = 0 ∨ 3 * m + (j - 1) < u)), sub_zero, add_zero]
        congr 1; exact propext ⟨fun h => ⟨h.1, by omega, h.2.2⟩, fun h => ⟨h.1, by omega, h.2.2⟩⟩

/-! ### The gain at a place -/

/-- the gain at `c`, or `-1` when a neighbour is too far -/
noncomputable def Fw (p q : Perm α) (N₀ m : ℕ) (ω : α → Fin K) (c : α) : ℚ :=
  if (1 ≤ up q⁻¹ (Oc p q N₀ ω) c ∧ up q⁻¹ (Oc p q N₀ ω) c ≤ 3 * m) ∧ (1 ≤ up q (Oc p q N₀ ω) c ∧ up q (Oc p q N₀ ω) c ≤ 3 * m)
  then (gn (up q⁻¹ (Oc p q N₀ ω) c) (up q (Oc p q N₀ ω) c) : ℚ) else -1

theorem up_on {s : Perm α} {N₀ M : ℕ} {c : α} {ω ω' : α → Fin K} (h : ∀ a ∈ DW p q s N₀ M c, ω a = ω' a) :
    (1 ≤ up s (Oc p q N₀ ω) c ∧ up s (Oc p q N₀ ω) c ≤ M) → up s (Oc p q N₀ ω') c = up s (Oc p q N₀ ω) c := by
  rintro ⟨h1, h2⟩
  have key : ∀ x ≤ M, nx p q s N₀ c x ω = nx p q s N₀ c x ω' := fun x hx => nx_on p q s N₀ c hx ω ω' h
  simp only [nx_eq] at key
  generalize up s (Oc p q N₀ ω) c = u at *
  generalize up s (Oc p q N₀ ω') c = u' at *
  have h3 := key u h2
  have h4 := key (u - 1) (by omega)
  rw [ind_neg (by omega)] at h3
  rw [ind_pos (by omega)] at h4
  by_contra hne
  by_cases h5 : u' = 0 ∨ u < u'
  · rw [ind_pos h5] at h3; norm_num at h3
  · rw [ind_neg (by omega)] at h4; norm_num at h4

theorem Fw_on (p q : Perm α) (N₀ m : ℕ) (c : α) : On (fun ω : α → Fin K => Fw p q N₀ m ω c) (DW p q q⁻¹ N₀ (3 * m) c ∪ DW p q q N₀ (3 * m) c) := by
  have key : ∀ ω ω' : α → Fin K, (∀ a ∈ DW p q q⁻¹ N₀ (3 * m) c ∪ DW p q q N₀ (3 * m) c, ω a = ω' a) →
      ((1 ≤ up q⁻¹ (Oc p q N₀ ω) c ∧ up q⁻¹ (Oc p q N₀ ω) c ≤ 3 * m) ∧ (1 ≤ up q (Oc p q N₀ ω) c ∧ up q (Oc p q N₀ ω) c ≤ 3 * m)) →
      Fw p q N₀ m ω c = Fw p q N₀ m ω' c := by
    intro ω ω' h h1
    have h2 := up_on (fun a ha => h a (.inl ha)) h1.1
    have h3 := up_on (fun a ha => h a (.inr ha)) h1.2
    unfold Fw
    rw [h2, h3]
  intro ω ω' h
  show Fw p q N₀ m ω c = Fw p q N₀ m ω' c
  by_cases h1 : (1 ≤ up q⁻¹ (Oc p q N₀ ω) c ∧ up q⁻¹ (Oc p q N₀ ω) c ≤ 3 * m) ∧ (1 ≤ up q (Oc p q N₀ ω) c ∧ up q (Oc p q N₀ ω) c ≤ 3 * m)
  · exact key ω ω' h h1
  · by_cases h2 : (1 ≤ up q⁻¹ (Oc p q N₀ ω') c ∧ up q⁻¹ (Oc p q N₀ ω') c ≤ 3 * m) ∧ (1 ≤ up q (Oc p q N₀ ω') c ∧ up q (Oc p q N₀ ω') c ≤ 3 * m)
    · exact (key ω' ω (fun a ha => (h a ha).symm) h2).symm
    · unfold Fw; rw [ite_eq_right h1, ite_eq_right h2]

theorem Fw_ge (N₀ m : ℕ) (ω : α → Fin K) (c : α) : -1 ≤ Fw p q N₀ m ω c := by
  unfold Fw; split_ifs
  · exact_mod_cast gn_ge _ _
  · exact le_rfl
theorem Fw_le (N₀ m : ℕ) (ω : α → Fin K) (c : α) : Fw p q N₀ m ω c ≤ 1 := by
  unfold Fw; split_ifs
  · exact_mod_cast gn_le _ _
  · norm_num

/-- gain `1`; at least the indicator of gain `-1` -/
noncomputable def f1 (p q : Perm α) (N₀ m : ℕ) (c : α) (ω : α → Fin K) : ℚ := jj p q q⁻¹ N₀ c m 1 ω * jj p q q N₀ c m 1 ω
noncomputable def f2 (p q : Perm α) (N₀ m : ℕ) (c : α) (ω : α → Fin K) : ℚ :=
  jj p q q⁻¹ N₀ c m 2 ω * jj p q q N₀ c m 2 ω + (nx p q q⁻¹ N₀ c (3 * m) ω + nx p q q N₀ c (3 * m) ω)

theorem f1_f2 (N₀ m : ℕ) (c : α) (ω : α → Fin K) : (f1 p q N₀ m c ω = 1 ∧ Fw p q N₀ m ω c = 1 ∧ 0 ≤ f2 p q N₀ m c ω) ∨
    (f1 p q N₀ m c ω = 0 ∧ Fw p q N₀ m ω c = 0 ∧ 0 ≤ f2 p q N₀ m c ω) ∨ (f1 p q N₀ m c ω = 0 ∧ 1 ≤ f2 p q N₀ m c ω) := by
  unfold f1 f2 Fw
  simp only [jj_eq (p := p) (q := q) N₀ c m (by norm_num : 1 ≤ 2) le_rfl ω, jj_eq (p := p) (q := q) N₀ c m le_rfl (by norm_num : 1 ≤ 2) ω, nx_eq]
  generalize up q⁻¹ (Oc p q N₀ ω) c = u
  generalize up q (Oc p q N₀ ω) c = v
  have nn : ∀ a b c d : Prop, 0 ≤ ind a * ind b + (ind c + ind d) := fun a b c d => by
    have := ind_nonneg a; have := ind_nonneg b; have := ind_nonneg c; have := ind_nonneg d; positivity
  by_cases hu : 1 ≤ u ∧ u ≤ 3 * m
  · by_cases hv : 1 ≤ v ∧ v ≤ 3 * m
    · rw [ite_eq_left ⟨hu, hv⟩]
      unfold gn
      by_cases h1 : u % 3 = 1 ∧ v % 3 = 1
      · left
        rw [ind_pos ⟨hu.1, hu.2, h1.1⟩, ind_pos ⟨hv.1, hv.2, h1.2⟩, ite_eq_left h1]
        exact ⟨by norm_num, by norm_num, nn _ _ _ _⟩
      · right
        have h0 : ind (1 ≤ u ∧ u ≤ 3 * m ∧ u % 3 = 1) * ind (1 ≤ v ∧ v ≤ 3 * m ∧ v % 3 = 1) = 0 := by
          by_cases h2 : u % 3 = 1
          · rw [ind_neg (p := 1 ≤ v ∧ v ≤ 3 * m ∧ v % 3 = 1) (fun h => h1 ⟨h2, h.2.2⟩), mul_zero]
          · rw [ind_neg (p := 1 ≤ u ∧ u ≤ 3 * m ∧ u % 3 = 1) (fun h => h2 h.2.2), zero_mul]
        rw [ite_eq_right h1]
        by_cases h2 : u % 3 = 2 ∧ v % 3 = 2
        · right
          refine ⟨h0, ?_⟩
          rw [ind_pos ⟨hu.1, hu.2, h2.1⟩, ind_pos ⟨hv.1, hv.2, h2.2⟩]
          have := ind_nonneg (u = 0 ∨ 3 * m < u); have := ind_nonneg (v = 0 ∨ 3 * m < v); linarith
        · left
          rw [ite_eq_right h2]
          exact ⟨h0, by norm_num, nn _ _ _ _⟩
    · right; right
      refine ⟨by rw [ind_neg (p := 1 ≤ v ∧ v ≤ 3 * m ∧ v % 3 = 1) (fun h => hv ⟨h.1, h.2.1⟩), mul_zero], ?_⟩
      rw [ind_pos (p := v = 0 ∨ 3 * m < v) (by omega)]
      have := ind_nonneg (u = 0 ∨ 3 * m < u)
      have := mul_nonneg (ind_nonneg (1 ≤ u ∧ u ≤ 3 * m ∧ u % 3 = 2)) (ind_nonneg (1 ≤ v ∧ v ≤ 3 * m ∧ v % 3 = 2)); linarith
  · right; right
    refine ⟨by rw [ind_neg (p := 1 ≤ u ∧ u ≤ 3 * m ∧ u % 3 = 1) (fun h => hu ⟨h.1, h.2.1⟩), zero_mul], ?_⟩
    rw [ind_pos (p := u = 0 ∨ 3 * m < u) (by omega)]
    have := ind_nonneg (v = 0 ∨ 3 * m < v)
    have := mul_nonneg (ind_nonneg (1 ≤ u ∧ u ≤ 3 * m ∧ u % 3 = 2)) (ind_nonneg (1 ≤ v ∧ v ≤ 3 * m ∧ v % 3 = 2)); linarith

theorem max_ge (N₀ m : ℕ) (c c' : α) (ω : α → Fin K) :
    f1 p q N₀ m c ω + f1 p q N₀ m c' ω - f1 p q N₀ m c ω * f1 p q N₀ m c' ω - f2 p q N₀ m c ω * f2 p q N₀ m c' ω ≤
      max (Fw p q N₀ m ω c) (Fw p q N₀ m ω c') := by
  have hg := Fw_ge (p := p) (q := q) N₀ m ω c
  have hg' := Fw_ge (p := p) (q := q) N₀ m ω c'
  rcases f1_f2 (p := p) (q := q) N₀ m c ω with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
    rcases f1_f2 (p := p) (q := q) N₀ m c' ω with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5⟩ <;> rw [h1, h4]
  all_goals first
    | (refine le_trans ?_ (le_max_left _ _); rw [h2]; have := mul_nonneg h3 h6; linarith)
    | (refine le_trans ?_ (le_max_right _ _); rw [h5]; have := mul_nonneg h3 h6; linarith)
    | (refine le_trans ?_ (le_max_left _ _); rw [h2]; have := mul_nonneg h3 (zero_le_one.trans h5); linarith)
    | (refine le_trans ?_ (le_max_right _ _); rw [h5]; have := mul_nonneg (zero_le_one.trans h2) h6; linarith)
    | (refine le_trans ?_ (le_max_left _ _); have := mul_le_mul h2 h5 zero_le_one (zero_le_one.trans h2); linarith)

end Pancake.FT.Scat
