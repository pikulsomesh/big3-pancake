import PancakeBounds.ScatterMean

/-!
# A row that chooses its way

From `z` a row may go to `p (q z)` or to `p (q⁻¹ z)`. It takes the place with the larger gain. `Gs_mean`: the mean gain is at least `1/10` for a step.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.FT.Restart Finset Equiv

variable {α : Type} {p q : Perm α}

/-- the starts that matter for the gain at `c` -/
def Win (p q : Perm α) (N₀ m : ℕ) (c : α) : Set α := DW p q q⁻¹ N₀ (3 * m) c ∪ DW p q q N₀ (3 * m) c

theorem mem_dw {N₀ M : ℕ} {c x : α} : (x ∈ DW p q q N₀ M c → ∃ d : ℤ, 0 < d ∧ d ≤ M ∧ x ∈ Hit p q N₀ ((q ^ d) c)) ∧
    (x ∈ DW p q q⁻¹ N₀ M c → ∃ d : ℤ, d < 0 ∧ -d ≤ M ∧ x ∈ Hit p q N₀ ((q ^ d) c)) := by
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨d, by omega, by omega, by rw [zpow_natCast]; exact h3⟩
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨-d, by omega, by omega, by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact h3⟩

theorem mem_win {N₀ m : ℕ} {c x : α} (h : x ∈ Win p q N₀ m c) : ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (3 * m : ℕ) ∧ x ∈ Hit p q N₀ ((q ^ d) c) := by
  rcases h with h | h
  · obtain ⟨d, h1, h2, h3⟩ := mem_dw.2 h
    exact ⟨d, by omega, abs_le.2 ⟨by omega, by omega⟩, h3⟩
  · obtain ⟨d, h1, h2, h3⟩ := mem_dw.1 h
    exact ⟨d, by omega, abs_le.2 ⟨by omega, by omega⟩, h3⟩

/-- what is needed at one place -/
structure FreeAt (p q : Perm α) (N₀ m : ℕ) (c : α) : Prop where
  left : Ind p q q⁻¹ N₀ (3 * m) c
  right : Ind p q q N₀ (3 * m) c
  sides : Disjoint (DW p q q⁻¹ N₀ (3 * m) c) (DW p q q N₀ (3 * m) c)
  self : Disjoint (Hit p q N₀ c) (DW p q q N₀ (3 * m) c)

theorem Fr.at {L N₀ m : ℕ} {c : α} (H : Fr p q L c) (hL : N₀ + 3 * m + 1 ≤ L) : FreeAt p q N₀ m c := by
  have hz : ∀ d : ℤ, |d| ≤ (3 * m : ℕ) → |d| + 1 ≤ (L : ℤ) := fun d hd => by omega
  have sr : ∀ {d d' : ℤ} {x : α}, |d| ≤ (3 * m : ℕ) → |d'| ≤ (3 * m : ℕ) → x ∈ Hit p q N₀ ((q ^ d) c) → x ∈ Hit p q N₀ ((q ^ d') c) → d = d' := by
    intro d d' x h1 h2 h3 h4
    rcases same_row H (u := []) (u' := []) (hz d h1) (hz d' h2) (by simp; omega) (by simp; omega) (by simp) (by simp) h3 h4 with h | h | h
    · exact h.1
    · simp at h
    · simp at h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro d h1 h2 i j hij hj
    have := hit_card H (d := -d) (u := []) (hz _ (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast h1)) (by simp; omega) (by simp) hij hj
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  · intro d h1 h2 d' h3 h4 x h5 h6
    have := sr (d := -d) (d' := -d') (x := x) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast h1)
      (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact_mod_cast h3) (by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact h5)
      (by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact h6)
    omega
  · intro d h1 h2 i j hij hj
    have := hit_card H (d := d) (u := []) (hz _ (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h1)) (by simp; omega) (by simp) hij hj
    rwa [zpow_natCast] at this
  · intro d h1 h2 d' h3 h4 x h5 h6
    have := sr (d := d) (d' := d') (x := x) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h1)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h3) (by rw [zpow_natCast]; exact h5) (by rw [zpow_natCast]; exact h6)
    omega
  · rw [Set.disjoint_left]
    intro x h1 h2
    obtain ⟨d, h3, h4, h5⟩ := mem_dw.2 h1
    obtain ⟨d', h6, h7, h8⟩ := mem_dw.1 h2
    have := sr (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) h5 h8
    omega
  · rw [Set.disjoint_left]
    intro x h1 h2
    obtain ⟨d', h6, h7, h8⟩ := mem_dw.1 h2
    have := sr (d := 0) (d' := d') (x := x) (by simp) (abs_le.2 ⟨by omega, by omega⟩) (by simpa using h1) h8
    omega

variable [Fintype α] [DecidableEq α] {K : ℕ}

/-- the probability that a place is not visited -/
def sig (K N₀ : ℕ) : ℚ := (1 - 1 / K) ^ N₀
/-- the probability that the distance is at most `3 m` and `1` modulo `3` -/
def al (K N₀ m : ℕ) : ℚ := (1 - sig K N₀) * ∑ t ∈ range m, (sig K N₀ ^ 3) ^ t

theorem al_eq (K N₀ m : ℕ) : (1 + sig K N₀ + sig K N₀ ^ 2) * al K N₀ m = 1 - sig K N₀ ^ (3 * m) := by
  unfold al
  generalize sig K N₀ = s
  rw [pow_mul]
  have := mul_neg_geom_sum (s ^ 3) m
  linear_combination this

theorem f1_on (N₀ m : ℕ) (c : α) : On (f1 (K := K) p q N₀ m c) (Win p q N₀ m c) :=
  ((jj_on p q q⁻¹ N₀ c (by norm_num)).mono Set.subset_union_left).mul ((jj_on p q q N₀ c (by norm_num)).mono Set.subset_union_right)
theorem f2_on (N₀ m : ℕ) (c : α) : On (f2 (K := K) p q N₀ m c) (Win p q N₀ m c) :=
  (((jj_on p q q⁻¹ N₀ c le_rfl).mono Set.subset_union_left).mul ((jj_on p q q N₀ c le_rfl).mono Set.subset_union_right)).add
    (((nx_on p q q⁻¹ N₀ c le_rfl).mono Set.subset_union_left).add ((nx_on p q q N₀ c le_rfl).mono Set.subset_union_right))

theorem f1_mean (hK : 0 < K) {N₀ m : ℕ} {c : α} (H : FreeAt p q N₀ m c) : Ex (f1 (K := K) p q N₀ m c) = al K N₀ m ^ 2 := by
  have := Ex_mul hK (jj_on (K := K) p q q⁻¹ N₀ c (m := m) (j := 1) (by norm_num)) (jj_on p q q N₀ c (m := m) (j := 1) (by norm_num)) H.sides
  rw [jj_mean hK H.left (by norm_num) le_rfl, jj_mean hK H.right (by norm_num) le_rfl] at this
  refine this.trans ?_
  unfold al sig; ring

theorem f2_mean (hK : 0 < K) {N₀ m : ℕ} {c : α} (H : FreeAt p q N₀ m c) :
    Ex (f2 (K := K) p q N₀ m c) = (sig K N₀ * al K N₀ m) ^ 2 + 2 * sig K N₀ ^ (3 * m) := by
  have h1 := Ex_mul hK (jj_on (K := K) p q q⁻¹ N₀ c (m := m) (j := 2) le_rfl) (jj_on p q q N₀ c (m := m) (j := 2) le_rfl) H.sides
  rw [jj_mean hK H.left le_rfl (by norm_num), jj_mean hK H.right le_rfl (by norm_num)] at h1
  have h2 := nx_mean (K := K) hK H.left le_rfl
  have h3 := nx_mean (K := K) hK H.right le_rfl
  unfold f2
  rw [Ex_add, h1, Ex_add, h2, h3]
  unfold al sig; ring

theorem sig_le {K : ℕ} (hK : 0 < K) (N₀ : ℕ) : sig K N₀ ≤ 1 := by
  have h : (1 : ℚ) / K ≤ 1 := by rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
  exact pow_le_one₀ (by linarith) (by have : (0 : ℚ) ≤ 1 / K := by positivity
                                      linarith)

theorem num {s a μ : ℚ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 1) (hμ : 0 ≤ μ) (hμ' : μ ≤ 1 / 64) (h : (1 + s + s ^ 2) * a = 1 - μ) :
    1 / 10 ≤ a ^ 2 + a ^ 2 - a ^ 2 * a ^ 2 - ((s * a) ^ 2 + 2 * μ) * ((s * a) ^ 2 + 2 * μ) := by
  have p1 : 7 / 4 ≤ 1 + s + s ^ 2 := by nlinarith
  have p2 : 1 + s + s ^ 2 ≤ 3 := by nlinarith
  have a0 : 0 < a := by by_contra h3; push Not at h3; nlinarith
  have a1 : 21 / 64 ≤ a := by nlinarith
  have a2 : a ≤ 4 / 7 := by nlinarith
  set b := a ^ 2 with hb
  have b1 : (21 / 64) ^ 2 ≤ b := by rw [hb]; exact pow_le_pow_left₀ (by norm_num) a1 2
  have b2 : b ≤ (4 / 7) ^ 2 := by rw [hb]; exact pow_le_pow_left₀ a0.le a2 2
  have b3 : (s * a) ^ 2 + 2 * μ ≤ b + 1 / 32 := by
    have : (s * a) ^ 2 ≤ b := by rw [hb]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    linarith
  have b4 : 0 ≤ (s * a) ^ 2 + 2 * μ := by positivity
  have b5 : ((s * a) ^ 2 + 2 * μ) * ((s * a) ^ 2 + 2 * μ) ≤ (b + 1 / 32) * (b + 1 / 32) := mul_le_mul b3 b3 b4 (b4.trans b3)
  norm_num at b1 b2
  nlinarith

/-- **The better of two free places.** -/
theorem max_mean (hK : 0 < K) {N₀ m : ℕ} {c c' : α} (H : FreeAt p q N₀ m c) (H' : FreeAt p q N₀ m c')
    (h : Disjoint (Win p q N₀ m c) (Win p q N₀ m c')) (h1 : 1 / 2 ≤ sig K N₀) (h2 : sig K N₀ ^ (3 * m) ≤ 1 / 64) :
    1 / 10 ≤ Ex (fun ω : α → Fin K => max (Fw p q N₀ m ω c) (Fw p q N₀ m ω c')) := by
  refine le_trans ?_ (Ex_mono (max_ge N₀ m c c'))
  rw [Ex_sub, Ex_sub, Ex_add, Ex_mul hK (f1_on N₀ m c) (f1_on N₀ m c') h, Ex_mul hK (f2_on N₀ m c) (f2_on N₀ m c') h,
    f1_mean hK H, f1_mean hK H', f2_mean hK H, f2_mean hK H']
  exact num h1 (sig_le hK N₀) (pow_nonneg (by linarith) _) h2 (al_eq K N₀ m)

/-! ### The way of a row -/

abbrev ch (p q : Perm α) (z : α) (b : Bool) : α := p ((q ^ sg b) z)

open Classical in
noncomputable def bt (p q : Perm α) (N₀ m : ℕ) (ω : α → Fin K) (z : α) : Bool := decide (Fw p q N₀ m ω (ch p q z false) ≤ Fw p q N₀ m ω (ch p q z true))

/-- the choices -/
noncomputable def pb (p q : Perm α) (N₀ m : ℕ) (ω : α → Fin K) : ℕ → α → List Bool
  | 0, _ => []
  | N + 1, z => bt p q N₀ m ω z :: pb p q N₀ m ω N (ch p q z (bt p q N₀ m ω z))
/-- the gain -/
noncomputable def Gs (p q : Perm α) (N₀ m : ℕ) (ω : α → Fin K) : ℕ → α → ℚ
  | 0, _ => 0
  | N + 1, z => Fw p q N₀ m ω (ch p q z (bt p q N₀ m ω z)) + Gs p q N₀ m ω N (ch p q z (bt p q N₀ m ω z))

/-- the starts that matter for the gain of the row -/
def Desc (p q : Perm α) (N₀ m N : ℕ) (z : α) : Set α := {x | ∃ u : List ℤ, u ≠ [] ∧ u.length ≤ N ∧ (∀ e ∈ u, |e| = 1) ∧ x ∈ Win p q N₀ m (Wd p q u z)}

theorem desc_sub (N₀ m N : ℕ) (z : α) (b : Bool) : Win p q N₀ m (ch p q z b) ⊆ Desc p q N₀ m (N + 1) z ∧
    Desc p q N₀ m N (ch p q z b) ⊆ Desc p q N₀ m (N + 1) z := by
  constructor
  · intro x hx
    exact ⟨[sg b], by simp, by simp, by simp [sg_abs], hx⟩
  · rintro x ⟨u, h1, h2, h3, h4⟩
    refine ⟨sg b :: u, by simp, by simp; omega, ?_, h4⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    exacts [sg_abs b, h3 e he]

theorem bt_on {N₀ m : ℕ} {z : α} {A : Set α} (h : ∀ b, Win p q N₀ m (ch p q z b) ⊆ A) {ω ω' : α → Fin K} (h' : ∀ a ∈ A, ω a = ω' a) :
    bt p q N₀ m ω z = bt p q N₀ m ω' z ∧ ∀ b, Fw p q N₀ m ω (ch p q z b) = Fw p q N₀ m ω' (ch p q z b) := by
  have h1 : ∀ b, Fw p q N₀ m ω (ch p q z b) = Fw p q N₀ m ω' (ch p q z b) := fun b => Fw_on p q N₀ m _ ω ω' fun a ha => h' a (h b ha)
  exact ⟨by unfold bt; rw [h1, h1], h1⟩

theorem Gs_on (N₀ m : ℕ) : ∀ (N : ℕ) (z : α), On (fun ω : α → Fin K => Gs p q N₀ m ω N z) (Desc p q N₀ m N z)
  | 0, _ => fun _ _ _ => rfl
  | N + 1, z => fun ω ω' h => by
    obtain ⟨h1, h2⟩ := bt_on (fun b => (desc_sub N₀ m N z b).1) h
    show Fw p q N₀ m ω _ + Gs p q N₀ m ω N _ = Fw p q N₀ m ω' _ + Gs p q N₀ m ω' N _
    rw [h1, h2]
    congr 1
    exact Gs_on N₀ m N _ ω ω' fun a ha => h a ((desc_sub N₀ m N z _).2 ha)

/-- **The gain of a row.** -/
theorem Gs_mean (hK : 0 < K) {N₀ m : ℕ} (h1 : 1 / 2 ≤ sig K N₀) (h2 : sig K N₀ ^ (3 * m) ≤ 1 / 64) : ∀ (N : ℕ) (z : α),
    Fr p q (N + N₀ + 3 * m + 2) z → (N : ℚ) / 10 ≤ Ex (fun ω : α → Fin K => Gs p q N₀ m ω N z)
  | 0, z, _ => by simp [Gs, Ex_const hK]
  | N + 1, z, H => by
    have hL : ∀ b, Fr p q (N + N₀ + 3 * m + 2) (ch p q z b) := fun b =>
      (H.mono (show N + N₀ + 3 * m + 2 + 1 ≤ N + 1 + N₀ + 3 * m + 2 by omega)).step (by rw [sg_abs]; linarith [Nat.cast_nonneg (α := ℤ) (N + N₀ + 3 * m + 2)])
    have ih := fun b => Gs_mean hK h1 h2 N _ (hL b)
    have hA : ∀ b, FreeAt p q N₀ m (ch p q z b) := fun b => (hL b).at (by omega)
    -- places on different ways
    have apart : ∀ (u u' : List ℤ), u.length ≤ N + 1 → u'.length ≤ N + 1 → (∀ e ∈ u, |e| = 1) → (∀ e ∈ u', |e| = 1) → u ≠ u' →
        ∀ x, x ∈ Win p q N₀ m (Wd p q u z) → x ∈ Win p q N₀ m (Wd p q u' z) → False := by
      intro u u' a1 a2 a3 a4 hne x h3 h4
      obtain ⟨d, b1, b2, b3⟩ := mem_win h3
      obtain ⟨d', b4, b5, b6⟩ := mem_win h4
      rcases same_row H (by omega) (by omega) (by omega) (by omega) (fun e he => by rw [a3 e he]; omega) (fun e he => by rw [a4 e he]; omega) b3 b6 with h | h | h
      · exact hne h.2
      · exact b1 h.1
      · exact b4 h.1
    have d1 : Disjoint (Win p q N₀ m (ch p q z false)) (Win p q N₀ m (ch p q z true)) := by
      rw [Set.disjoint_left]
      exact fun x h3 h4 => apart [sg false] [sg true] (by simp) (by simp) (by simp [sg_abs]) (by simp [sg_abs]) (by decide) x h3 h4
    have d2 : ∀ b, Disjoint (Win p q N₀ m (ch p q z false) ∪ Win p q N₀ m (ch p q z true)) (Desc p q N₀ m N (ch p q z b)) := by
      intro b
      rw [Set.disjoint_left]
      rintro x h3 ⟨u, a1, a2, a3, h4⟩
      have key : ∀ b', x ∈ Win p q N₀ m (ch p q z b') → False := fun b' h3 =>
        apart [sg b'] (sg b :: u) (by simp) (by simp; omega) (by simp [sg_abs]) (by
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          exacts [sg_abs b, a3 e he]) (by intro h; exact a1 (List.cons.inj h).2.symm) x h3 h4
      rcases h3 with h3 | h3
      exacts [key _ h3, key _ h3]
    have e : (fun ω : α → Fin K => Gs p q N₀ m ω (N + 1) z) = fun ω => max (Fw p q N₀ m ω (ch p q z false)) (Fw p q N₀ m ω (ch p q z true)) +
        (ind (bt p q N₀ m ω z = true) * Gs p q N₀ m ω N (ch p q z true) + ind (bt p q N₀ m ω z = false) * Gs p q N₀ m ω N (ch p q z false)) := by
      funext ω
      rw [Gs]
      by_cases h : Fw p q N₀ m ω (ch p q z false) ≤ Fw p q N₀ m ω (ch p q z true)
      · have hb : bt p q N₀ m ω z = true := by unfold bt; exact decide_eq_true h
        rw [hb, max_eq_right h, ind_pos rfl, ind_neg (by decide)]; ring
      · have hb : bt p q N₀ m ω z = false := by unfold bt; exact decide_eq_false h
        rw [hb, max_eq_left (le_of_not_ge h), ind_pos rfl, ind_neg (by decide)]; ring
    have on : ∀ b, On (fun ω : α → Fin K => ind (bt p q N₀ m ω z = b)) (Win p q N₀ m (ch p q z false) ∪ Win p q N₀ m (ch p q z true)) := fun b ω ω' h => by
      show ind (bt p q N₀ m ω z = b) = ind (bt p q N₀ m ω' z = b)
      rw [(bt_on (fun b' => by cases b'; exacts [Set.subset_union_left, Set.subset_union_right]) h).1]
    rw [e, Ex_add, Ex_add, Ex_mul hK (on true) (Gs_on N₀ m N _) (d2 true), Ex_mul hK (on false) (Gs_on N₀ m N _) (d2 false)]
    have h3 := max_mean hK (hA false) (hA true) d1 h1 h2
    have h4 : Ex (fun ω : α → Fin K => ind (bt p q N₀ m ω z = true)) + Ex (fun ω : α → Fin K => ind (bt p q N₀ m ω z = false)) = 1 := by
      rw [← Ex_add, ← Ex_const (α := α) hK 1]
      congr 1; funext ω
      cases bt p q N₀ m ω z
      · rw [ind_neg (by decide), ind_pos rfl]; norm_num
      · rw [ind_pos rfl, ind_neg (by decide)]; norm_num
    have h5 := mul_le_mul_of_nonneg_left (ih true) (Ex_nonneg (α := α) (K := K) fun ω => ind_nonneg (bt p q N₀ m ω z = true))
    have h6 := mul_le_mul_of_nonneg_left (ih false) (Ex_nonneg (α := α) (K := K) fun ω => ind_nonneg (bt p q N₀ m ω z = false))
    have h7 : (Ex (fun ω : α → Fin K => ind (bt p q N₀ m ω z = true)) + Ex (fun ω : α → Fin K => ind (bt p q N₀ m ω z = false))) * ((N : ℚ) / 10) = N / 10 := by
      rw [h4, one_mul]
    push_cast
    linarith

/-! ### The value of the background -/

theorem occ_mean (hK : 0 < K) (N₀ : ℕ) (y : α) : Ex (fun ω : α → Fin K => ind (y ∈ Oc p q N₀ ω)) ≤ N₀ / K := by
  have h1 : ∀ ω : α → Fin K, ind (y ∈ Oc p q N₀ ω) ≤ ∑ i ∈ range N₀, ind ((ω ((((p * q) ^ i)⁻¹ : Perm α) y)).val = 0) := by
    intro ω
    refine le_trans (ind_mono ?_) (ind_ex (range N₀) _)
    rintro ⟨x, ⟨i, hi, h⟩, h'⟩
    exact ⟨i, mem_range.2 hi, by rw [show (((p * q) ^ i)⁻¹ : Perm α) y = x by rw [Perm.inv_eq_iff_eq, h]]; exact h'⟩
  refine (Ex_mono h1).trans ?_
  rw [Ex_sum, sum_congr rfl fun i _ => Ex_one hK _, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- a bound for the value at `c`, by what is near `c` -/
noncomputable def lowf (p q : Perm α) (N₀ m : ℕ) (c : α) (ω : α → Fin K) : ℚ :=
  ind (c ∈ Oc p q N₀ ω) * (jj p q q N₀ c m 1 ω - jj p q q N₀ c m 2 ω - nx p q q N₀ c (3 * m) ω)

theorem lowf_le (N₀ m : ℕ) (c : α) (ω : α → Fin K) : lowf p q N₀ m c ω ≤ ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ) := by
  have h1 : ∀ ω : α → Fin K, jj p q q N₀ c m 1 ω - jj p q q N₀ c m 2 ω - nx p q q N₀ c (3 * m) ω ≤ (ee (up q (Oc p q N₀ ω) c) : ℚ) := by
    intro ω
    rw [jj_eq N₀ c m (by norm_num) le_rfl, jj_eq N₀ c m le_rfl (by norm_num), nx_eq]
    generalize up q (Oc p q N₀ ω) c = u
    by_cases hu : 1 ≤ u ∧ u ≤ 3 * m
    · rw [ind_neg (p := u = 0 ∨ 3 * m < u) (by omega)]
      unfold ee
      have h3 : u % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with h | h | h
      · rw [ind_neg (by omega), ind_neg (by omega), h]; norm_num
      · rw [ind_pos ⟨hu.1, hu.2, h⟩, ind_neg (by omega), h]; norm_num
      · rw [ind_neg (by omega), ind_pos ⟨hu.1, hu.2, h⟩, h]; norm_num
    · rw [ind_neg (by omega), ind_neg (by omega), ind_pos (p := u = 0 ∨ 3 * m < u) (by omega)]
      have : (-1 : ℚ) ≤ ee u := by exact_mod_cast ee_ge u
      linarith
  exact mul_le_mul_of_nonneg_left (h1 ω) (ind_nonneg _)

theorem occ_on (N₀ : ℕ) (c : α) : On (fun ω : α → Fin K => ind (c ∈ Oc p q N₀ ω)) (Hit p q N₀ c) := by
  intro ω ω' h
  show ind _ = ind _
  congr 1
  refine propext ⟨?_, ?_⟩ <;> rintro ⟨x, h3, h4⟩ <;> refine ⟨x, h3, ?_⟩
  · rw [← h x h3]; exact h4
  · rw [h x h3]; exact h4

theorem near_on (N₀ m : ℕ) (c : α) : On (fun ω : α → Fin K => jj p q q N₀ c m 1 ω - jj p q q N₀ c m 2 ω - nx p q q N₀ c (3 * m) ω) (DW p q q N₀ (3 * m) c) := by
  intro ω ω' h
  show _ - _ - _ = _ - _ - _
  rw [jj_on p q q N₀ c (by norm_num) ω ω' h, jj_on p q q N₀ c le_rfl ω ω' h, nx_on p q q N₀ c le_rfl ω ω' h]

theorem lowf_on (N₀ m : ℕ) (c : α) : On (lowf (K := K) p q N₀ m c) (Hit p q N₀ c ∪ DW p q q N₀ (3 * m) c) :=
  ((occ_on N₀ c).mono Set.subset_union_left).mul ((near_on N₀ m c).mono Set.subset_union_right)

theorem lowf_mean (hK : 0 < K) {N₀ m : ℕ} {c : α} (H : FreeAt p q N₀ m c) : -(sig K N₀ ^ (3 * m) * (N₀ / K)) ≤ Ex (lowf (K := K) p q N₀ m c) := by
  have hs : 0 ≤ sig K N₀ := by
    refine pow_nonneg ?_ _
    have h : (1 : ℚ) / K ≤ 1 := by rw [div_le_one (by exact_mod_cast hK)]; exact_mod_cast hK
    linarith
  have h2 : Ex (fun ω : α → Fin K => ind (c ∈ Oc p q N₀ ω) * (jj p q q N₀ c m 1 ω - jj p q q N₀ c m 2 ω - nx p q q N₀ c (3 * m) ω)) =
      Ex (fun ω : α → Fin K => ind (c ∈ Oc p q N₀ ω)) * (al K N₀ m - sig K N₀ * al K N₀ m - sig K N₀ ^ (3 * m)) := by
    rw [Ex_mul hK (occ_on N₀ c) (near_on N₀ m c) H.self, Ex_sub, Ex_sub, jj_mean hK H.right (by norm_num) le_rfl,
      jj_mean hK H.right le_rfl (by norm_num), nx_mean hK H.right le_rfl]
    congr 1; unfold al sig; ring
  refine le_trans ?_ h2.symm.le
  have h3 := occ_mean (p := p) (q := q) hK N₀ c
  have h4 := Ex_nonneg (α := α) (K := K) fun ω => ind_nonneg (c ∈ Oc p q N₀ ω)
  have h5 : 0 ≤ al K N₀ m := mul_nonneg (by linarith [sig_le hK N₀]) (sum_nonneg fun t _ => by positivity)
  have h6 : 0 ≤ (1 - sig K N₀) * al K N₀ m := mul_nonneg (by linarith [sig_le hK N₀]) h5
  have h7 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hs (3 * m))
  nlinarith [mul_nonneg h4 h6]

/-- a visited place adds little to the loss -/
theorem ee_mean (hK : 0 < K) {N₀ m : ℕ} {c : α} (H : FreeAt p q N₀ m c) :
    -(sig K N₀ ^ (3 * m) * (N₀ / K)) ≤ Ex (fun ω : α → Fin K => ind (c ∈ Oc p q N₀ ω) * (ee (up q (Oc p q N₀ ω) c) : ℚ)) :=
  (lowf_mean hK H).trans (Ex_mono fun ω => lowf_le N₀ m c ω)

end Pancake.FT.Scat
