import Flips2.Window6
import Flips2.Large

/-!
# Two explicit trees: from width 6 to width 7, and from width 6 to nine pancakes
-/

namespace Flips2
open List

def sevenJ : List (List ℕ) := [[], [2, 1, 3, 2, 6, 5, 4, 3, 5, 4, 5], [3, 2, 1, 4, 3, 2, 3, 4, 6, 5, 6], [4, 3, 2, 1, 5, 4, 3, 2, 5, 4, 3, 6, 5, 4, 6, 5], [5, 4, 3, 2, 1, 5, 4, 3, 4, 6, 5], [1, 5, 4, 3, 2, 5, 4, 5, 6], [5, 4, 3, 6, 5, 4]]
def sevenP : List ℕ := [0, 0, 1, 2, 3, 0, 4]
def sevenX : List Item := [.K, .J 0, .J 0, .J 1, .J 1, .J 1, .J 1]
def sevenE : List Item := [.K, .J 1, .J 0, .J 0, .J 0, .J 0, .J 0]
def nineJ : List (List ℕ) := [[3, 2, 1, 0, 1, 3, 2, 4, 3], [3, 2, 1, 0, 3, 2, 1, 3, 6], [4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 2, 5, 4, 3, 4], [3, 2, 1, 0, 3, 2, 1, 5, 4, 3, 2, 3, 4, 6], [1, 0, 6, 5, 4, 3, 2, 1, 3, 2, 4, 3, 5, 4, 5], [0, 6, 5, 4, 3, 2, 1, 3, 2, 4, 3, 6], [0, 2, 1, 5, 4, 3, 2, 6, 5, 4, 3, 4, 6], [1, 0, 2, 1, 6, 5, 4, 3, 5, 6], [0, 5, 4, 3, 2, 1, 5, 4, 3, 2, 4, 3], [2, 1, 0, 3, 2, 1, 5, 4, 3, 2, 3, 4], [2, 1, 0, 1, 2, 6, 5, 4, 3, 6, 5], [0, 3, 2, 6, 5, 4, 3, 6, 5, 4, 6, 5], [2, 1, 0, 2, 1, 5, 4, 3, 6, 5, 6], [0, 3, 2, 1, 4, 3, 6], [0, 3, 2, 1, 5, 4, 3, 2, 5, 4, 3, 6, 5, 6], [4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 5, 4, 3, 2, 3, 5, 4, 5], [2, 1, 0, 4, 3, 2, 3, 6, 5, 4], [1, 0, 5, 4, 3, 2, 3, 5, 4], [1, 0, 5, 4, 3, 2, 1, 4, 3, 2, 5, 6], [6, 5, 4, 3, 2, 1, 6, 5, 4, 3, 2, 3, 6, 5, 4, 6], [5, 4, 3, 2, 1, 4, 3, 2, 6, 5, 4, 3, 6, 5, 6], [1, 4, 3, 2, 3, 5, 6], [3, 2, 1, 3, 2, 5, 4, 3, 5, 4], [4, 3, 2, 1, 2, 6, 5, 4, 3, 5, 4, 5], [6, 5, 4, 3, 2, 1, 4, 3, 2, 6, 5, 4, 3, 5, 4, 5, 6], [5, 4, 3, 2, 1, 0, 2, 1, 4, 3, 2, 5], [3, 2, 1, 3, 2, 3, 6, 5, 4, 6, 5], [1, 0, 1, 3, 2, 5, 4, 6, 5]]
def nineP : List ℕ := [0, 0, 0, 0, 1, 3, 5, 4, 6, 8, 9, 8, 10, 5, 11, 13, 12, 7, 17, 18, 19, 19, 20, 22, 23, 22, 24, 26]
def nineX : List Item := [.K, .J 0, .L 0, .J 1, .L 0, .L 0, .J 1, .J 1, .J 1, .L 0, .J 0, .J 1, .J 0, .J 0, .J 0, .L 0, .J 1, .J 1, .J 1, .L 0, .J 1, .J 0, .J 1, .J 1, .J 0, .L 0, .J 0, .L 0]
def nineE : List Item := [.K, .J 0, .L 0, .J 0, .L 0, .L 0, .J 0, .J 0, .J 0, .L 0, .J 1, .J 1, .J 0, .J 1, .J 0, .L 0, .J 0, .J 0, .J 0, .L 0, .J 0, .J 1, .J 0, .J 1, .J 1, .L 0, .J 0, .L 0]

/-- the conditions on tree data, in a form the kernel can check -/
structure Data (N : ℕ) (Js : List (List ℕ)) (Ps : List ℕ) (Xs Es : List Item) : Prop where
  lt : ∀ k < N, ∀ j ∈ Js.getD k [], j < 7
  par : ∀ k < N, 0 < k → Ps.getD k 0 < k
  side : ∀ k < N, 0 < k → (Xs.getD k .K = .L 0 ∧ Es.getD k .K = .L 0) ∨
    ((Xs.getD k .K = .J 0 ∨ Xs.getD k .K = .J 1) ∧ (Es.getD k .K = .J 0 ∨ Es.getD k .K = .J 1))
  id : ∀ k < N, 0 < k → evl (Js.getD k [] ++ jsB (Es.getD k .K)) =
    evl (Js.getD (Ps.getD k 0) [] ++ jsB (Xs.getD k .K) ++ zj (Xs.getD k .K) ++ [tj (Xs.getD k .K)] ++
      [if Xs.getD k .K = .L 0 then 0 else 6])
  u1 : ∀ k < N, ∀ k' < N, 0 < k → 0 < k' → Ps.getD k 0 = Ps.getD k' 0 → Xs.getD k .K = Xs.getD k' .K → k = k'
  u2 : ∀ k < N, ∀ k' < N, 0 < k → 0 < k' → Ps.getD k' 0 = k → Xs.getD k' .K ≠ Es.getD k .K
  cos : ∀ k < N, ∀ k' < N, (evl (Js.getD k []))[0]? = (evl (Js.getD k' []))[0]? →
    (evl (Js.getD k []))[7]? = (evl (Js.getD k' []))[7]? → k = k'

section
variable {N : ℕ} [NeZero N] {Js : List (List ℕ)} {Ps : List ℕ} {Xs Es : List Item}

def cD (Js : List (List ℕ)) (k : Fin N) : W := pr (Js.getD k [])
def pD (Ps : List ℕ) (k : Fin N) : Fin N := Fin.ofNat N (Ps.getD k 0)

theorem jsB_lt : ∀ a : Item, ∀ j ∈ jsB a, j < 7
  | .K => by decide
  | .J 0 => by decide
  | .J (_ + 1) => by simp [jsB]
  | .L _ => by simp [jsB]

theorem pos_of_ne {k : Fin N} (h : k ≠ 0) : 0 < k.1 :=
  Nat.pos_of_ne_zero fun h' => h (Fin.ext (by simpa using h'))

theorem pD_val (h : Data N Js Ps Xs Es) {k : Fin N} (hk : k ≠ 0) : (pD Ps k).1 = Ps.getD k 0 := by
  have := h.par k k.2 (pos_of_ne hk)
  have := k.2
  simp only [pD, Fin.ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem word_app {a : List ℕ} (ha : ∀ j ∈ a, j < 7) : word 8 (pr a) = evl a := word_pr ha

omit [NeZero N] in
theorem cD_get (h : Data N Js Ps Xs Es) (k : Fin N) {i : ℕ} (hi : i < 8) :
    (evl (Js.getD k []))[i]? = some (cD Js k i + 1) := by
  rw [← word_pr (h.lt k k.2)]; exact word_get hi

theorem tree_of_data (h : Data N Js Ps Xs Es) :
    Tree 4 BB bB (cD (N := N) Js) 0 (pD Ps) (fun k => Xs.getD k .K) (fun k => Es.getD k .K) := by
  have side := fun (k : Fin N) (hk : k ≠ 0) => h.side k k.2 (pos_of_ne hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases side k hk with ⟨h1, _⟩ | ⟨h1 | h1, _⟩ <;> simp only [h1] <;> simp [BB]
  · intro k hk
    rcases side k hk with ⟨_, h1⟩ | ⟨_, h1 | h1⟩ <;> simp only [h1] <;> simp [BB]
  · intro k hk
    rcases side k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨0, 0, h1, h2⟩
    · refine .inl ?_
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact ⟨_, _, h1, h2⟩
  · intro k hk
    have e := h.id k k.2 (pos_of_ne hk)
    have hz : pr (zj (Xs.getD k .K)) = (Xs.getD k .K).z := by cases Xs.getD k .K <;> simp [pr, zj, Item.z]
    have ht : pr [tj (Xs.getD k .K)] = (Xs.getD k .K).t 4 := by cases Xs.getD k .K <;> simp [pr, tj, Item.t]
    have ho : pr [if Xs.getD k .K = .L 0 then 0 else 6] = (Xs.getD k .K).o 4 := by
      rcases side k hk with ⟨h1, _⟩ | ⟨h1 | h1, _⟩ <;> rw [h1] <;> simp [pr, Item.o]
    have l1 : ∀ j ∈ zj (Xs.getD k .K), j < 7 := by cases Xs.getD k .K <;> simp [zj]
    have l2 : ∀ j ∈ [tj (Xs.getD k .K)], j < 7 := by cases Xs.getD k .K <;> simp [tj]
    have l3 : ∀ j ∈ [if Xs.getD k .K = .L 0 then 0 else 6], j < 7 := by split <;> simp
    have hp := (pD_val h hk)
    have L1 : ∀ j ∈ Js.getD k [] ++ jsB (Es.getD k .K), j < 7 := by
      intro j hj; rcases mem_append.1 hj with hj | hj
      · exact h.lt k k.2 j hj
      · exact jsB_lt _ j hj
    have L2 : ∀ j ∈ Js.getD (Ps.getD k 0) [] ++ jsB (Xs.getD k .K) ++ zj (Xs.getD k .K) ++ [tj (Xs.getD k .K)] ++
        [if Xs.getD k .K = .L 0 then 0 else 6], j < 7 := by
      intro j hj
      rcases mem_append.1 hj with hj | hj
      · rcases mem_append.1 hj with hj | hj
        · rcases mem_append.1 hj with hj | hj
          · rcases mem_append.1 hj with hj | hj
            · exact h.lt _ (by rw [← hp]; exact (pD Ps k).2) j hj
            · exact jsB_lt _ j hj
          · exact l1 j hj
        · exact l2 j hj
      · exact l3 j hj
    have := word_inj (pr_sup L1) (pr_sup L2) (by rw [word_pr L1, word_pr L2, e])
    rw [pr_append, pr_append, pr_append, pr_append, pr_append, hz, ht, ho] at this
    show pr (Js.getD k []) * pr (jsB _) = pr (Js.getD (pD Ps k) []) * pr (jsB _) * _ * _ * _
    rw [hp]; exact this
  · intro k k' hk hk' h1 h2
    refine Fin.ext (h.u1 k k.2 k' k'.2 (pos_of_ne hk) (pos_of_ne hk') ?_ h2)
    rw [← pD_val h hk, ← pD_val h hk', h1]
  · intro k k' hk hk' h1
    refine h.u2 k k.2 k' k'.2 (pos_of_ne hk) (pos_of_ne hk') ?_
    rw [← pD_val h hk', h1]
  · intro k k' hk
    have h0 := hk 0 (.inl rfl)
    have h1 := hk 7 (.inr (by omega))
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at h0 h1
    refine Fin.ext (h.cos k k.2 k' k'.2 ?_ ?_)
    · rw [cD_get h k (by omega), cD_get h k' (by omega), h0]
    · rw [cD_get h k (by omega), cD_get h k' (by omega), h1]

theorem built_of_data (h : Data N Js Ps Xs Es) : Built 0 (pD (N := N) Ps) Set.univ :=
  built_fin fun k hk => by
    rw [Fin.lt_def, pD_val h hk]; exact h.par k k.2 (pos_of_ne hk)

omit [NeZero N] in
theorem cD_sup (h : Data N Js Ps Xs Es) (k : Fin N) : Sup 8 (cD Js k) := pr_sup (h.lt k k.2)
end

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
theorem seven_data : Data 7 sevenJ sevenP sevenX sevenE :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nine_data : Data 28 nineJ nineP nineX nineE :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem seven_ends : ∀ k < 7, (evl (sevenJ.getD k []))[0]? = some 1 := by decide +kernel
theorem seven_last : ∀ q < 8, 0 < q → ∃ k < 7, (evl (sevenJ.getD k []))[7]? = some (q + 1) := by decide +kernel
theorem seven_first : ∀ f < 8, 0 < f → ∃ k < 7, (evl (sevenJ.getD k [] ++ jsB (.L 0)))[1]? = some (f + 1) := by
  decide +kernel
theorem seven_J : ∀ k < 7, 0 < k → sevenX.getD k .K = .J 0 ∨ sevenX.getD k .K = .J 1 := by decide +kernel
theorem nine_lt : ∀ k < 28, ∃ p < 8, ∃ q < 8, p < q ∧ (evl (nineJ.getD k []))[0]? = some (p + 1) ∧
    (evl (nineJ.getD k []))[7]? = some (q + 1) := by decide +kernel
theorem nine_all : ∀ p < 8, ∀ q < 8, p < q → ∃ k < 28, (evl (nineJ.getD k []))[0]? = some (p + 1) ∧
    (evl (nineJ.getD k []))[7]? = some (q + 1) := by decide +kernel

/-- the full window of width 7 -/
theorem full7 : ∃ T b tJ tK, Full 5 T b tJ tK ∧ Ty3 tJ ∧ Ty3 tK := by
  have h0 : ∀ k : Fin 7, cD sevenJ k 0 = 0 := by
    intro k
    have := seven_ends k k.2
    rw [cD_get seven_data k (by omega)] at this; simpa using this
  obtain ⟨T', b', h⟩ := grow (ι := Fin 7) (m := 4) (k1 := 1) (by omega) win6 (tree_of_data seven_data) ok0 nu0
    (by simp [BB]) (fun k hk => by
      rcases seven_J k k.2 (pos_of_ne hk) with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩) (built_of_data seven_data)
    (fun k i hi => by
      rcases hi with rfl | hi
      · exact h0 k
      · exact cD_sup seven_data k i (by omega))
    (fun x hx => by
      have x0 : x 0 = 0 := hx 0 (.inl rfl)
      have h7 : 0 < x 7 := by
        by_contra hc
        have := x.injective (show x 7 = x 0 by omega); omega
      have h8 : x 7 < 8 := by
        by_contra hc
        have := x.injective (hx (x 7) (.inr (by omega))); omega
      obtain ⟨k, hk, e⟩ := seven_last (x 7) h8 h7
      have e' := cD_get seven_data ⟨k, hk⟩ (show 7 < 8 by omega)
      rw [e, Option.some.injEq, Nat.add_right_cancel_iff] at e'
      exact ⟨⟨k, hk⟩, same_window (m := 4) (cD_sup seven_data _) (G_sup (by omega) hx) (by rw [h0, x0]) e'.symm⟩)
    (by decide)
    (fun f h1 h2 => by
      obtain ⟨k, hk, e⟩ := seven_first f (by omega) h1
      refine ⟨⟨k, hk⟩, 0, by simp [BB], ?_⟩
      have hl : ∀ j ∈ sevenJ.getD k [] ++ jsB (.L 0), j < 7 := by
        intro j hj; rcases mem_append.1 hj with hj | hj
        · exact seven_data.lt k hk j hj
        · exact jsB_lt _ j hj
      rw [← word_pr hl, word_get (by omega), Option.some.injEq, Nat.add_right_cancel_iff, pr_append] at e
      exact e)
  exact ⟨T', b', _, _, h, .inl rfl, .inr (.inl rfl)⟩

/-- nine pancakes -/
theorem ham_nine : ∃ p, ∃ w : (flipGraph 9 2).Walk p p, w.IsHamiltonianCycle := by
  refine close (ι := Fin 28) (m := 4) (k1 := 1) (by omega) win6 (tree_of_data nine_data) ok0 nu0
    (built_of_data nine_data) (cD_sup nine_data) ?_ ?_ (by decide) (by simp [T1])
  · intro k
    obtain ⟨p, _, q, _, hpq, h1, h2⟩ := nine_lt k k.2
    rw [cD_get nine_data k (by omega)] at h1 h2
    simp only [Option.some.injEq, Nat.add_right_cancel_iff] at h1 h2
    show cD nineJ k 0 < cD nineJ k 7
    omega
  · intro x hx hlt
    have h8 : x 7 < 8 := by
      by_contra hc
      have := x.injective (hx (x 7) (by omega)); omega
    obtain ⟨k, hk, h1, h2⟩ := nine_all (x 0) (by simp only [Nat.reduceAdd] at hlt; omega) (x 7) h8 hlt
    have e1 := cD_get nine_data ⟨k, hk⟩ (show 0 < 8 by omega)
    have e2 := cD_get nine_data ⟨k, hk⟩ (show 7 < 8 by omega)
    rw [h1, Option.some.injEq, Nat.add_right_cancel_iff] at e1
    rw [h2, Option.some.injEq, Nat.add_right_cancel_iff] at e2
    exact ⟨⟨k, hk⟩, same_window (m := 4) (cD_sup nine_data _) hx e1.symm e2.symm⟩

/-- ten and more pancakes -/
theorem ham_ten {n : ℕ} (hn : 10 ≤ n) : ∃ p, ∃ w : (flipGraph n 2).Walk p p, w.IsHamiltonianCycle := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  obtain ⟨T, b, tJ, tK, h, h1, h2⟩ := all_widths full7 m (by omega)
  obtain ⟨tN, k, h3, h4⟩ := h1.ok
  refine ham_large (by omega) h h3 h2.good ?_
  rcases h4 with rfl | rfl | rfl <;> simp [T0, T1, T2]

end Flips2
