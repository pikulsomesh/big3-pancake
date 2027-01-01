import PancakeBounds.BlankBasic
import PancakeBounds.RestartRandom

/-!
# Free blanks: markers, scales, and leaving out a few letters

* `exists_marks`: at most `2 |H| / K` letters can be marked such that the given lists have, on average, at most `2 K` letters before
  the first marked one. The proof takes the mean over all maps from `H` to `K` values; the letters with value `0` are marked.
* `exists_scale`: at one of `G` scales few letters have two uses that are parted at this scale and joined at the next one. Each time
  this happens, the uses of the letter lie in fewer intervals than before.
* `dist_comm'`, `dist_le`, `dist_spec`: first facts about `dist`.
* `dist_remove`, `blocks_remove`: leaving out `k` letters of `H` lowers a distance by at most `10 k`, and adds at most `k` stretches.

The lemmas that are only used here have names that start with `Mark`.
-/

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Pancake.FT.Restart Finset

/-! ### Markers -/

section
variable {L : Type} [Fintype L] [DecidableEq L] {K : ℕ}

/-- a letter is marked with probability `1 / K` -/
theorem Mark.mark_mean (hK : 0 < K) :
    K * ∑ f : L → Fin K, ((univ.filter fun a => (f a).val = 0).card : ℚ) = Fintype.card L * Fintype.card (L → Fin K) := by
  have h1 : ∀ a : L, K * ∑ f : L → Fin K, ind ((f a).val = 0) = Fintype.card (L → Fin K) := by
    intro a
    have h2 := sum_update (fun f : L → Fin K => ind ((f a).val = 0)) a
    rw [Fintype.card_fin] at h2
    rw [← h2]
    have h3 : ∀ f : L → Fin K, ∑ b : Fin K, ind ((Function.update f a b a).val = 0) = 1 := by
      intro f
      rw [sum_eq_single (⟨0, hK⟩ : Fin K)]
      · exact ind_pos (by rw [Function.update_self])
      · intro b _ hb
        rw [Function.update_self]; exact ind_neg fun h => hb (Fin.ext h)
      · simp
    rw [sum_congr rfl fun f _ => h3 f]; simp
  simp only [← sum_ind]
  rw [sum_comm, mul_sum, sum_congr rfl fun a _ => h1 a]; simp

/-- the part of a list before the first marked letter has mean length at most `K` -/
theorem Mark.before_mean (hK : 0 < K) {l : List L} (hl : l.Nodup) :
    ∑ f : L → Fin K, ((l.takeWhile fun a => decide ((f a).val ≠ 0)).length : ℚ) ≤ K * Fintype.card (L → Fin K) := by
  rcases l with _ | ⟨x, l⟩
  · simp; positivity
  set l' := x :: l with hl'
  have h1 := run_mean hK (fun q => if h : q < l'.length then l'[q] else x) l'.length fun q hq q' hq' e => by
    simp only [dite_eq_left hq, dite_eq_left hq'] at e
    exact (hl.getElem_inj_iff).1 e
  refine le_trans (sum_le_sum fun f _ => ?_) h1
  have h2 : (l'.takeWhile fun a => decide ((f a).val ≠ 0)).length ≤ l'.length + 1 :=
    (List.takeWhile_prefix _).length_le.trans (Nat.le_succ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h2) fun _ _ _ => ind_nonneg _)
  rw [sum_congr rfl fun d hd => ind_pos ?_]
  · simp
  intro q hq
  have hq' : q < (l'.takeWhile fun a => decide ((f a).val ≠ 0)).length := hq.trans (mem_range.1 hd)
  have h3 := List.all_eq_true.1 (List.all_takeWhile (p := fun a => decide ((f a).val ≠ 0)) (l := l')) _ (List.getElem_mem hq')
  rw [(List.takeWhile_prefix _).getElem hq'] at h3
  rw [dite_eq_left (hq'.trans_le (List.takeWhile_prefix _).length_le)]
  simpa using h3

end

/-- the marked letters -/
def Mark.marks {α : Type} [DecidableEq α] {H : Finset α} {K : ℕ} (f : H → Fin K) : Finset α :=
  (univ.filter fun a : H => (f a).val = 0).image Subtype.val

theorem Mark.mem_marks {α : Type} [DecidableEq α] {H : Finset α} {K : ℕ} (f : H → Fin K) (a : H) : a.1 ∈ Mark.marks f ↔ (f a).val = 0 := by
  simp [Mark.marks]

/-- the same for a list of letters of `H` -/
theorem Mark.marks_before {α : Type} [DecidableEq α] {H : Finset α} {K : ℕ} (hK : 0 < K) {l : List α} (h : l.Nodup ∧ ∀ a ∈ l, a ∈ H) :
    ∑ f : H → Fin K, ((l.takeWhile fun a => decide (a ∉ Mark.marks f)).length : ℚ) ≤ K * Fintype.card (H → Fin K) := by
  obtain ⟨l', rfl⟩ : ∃ l' : List H, l = l'.map Subtype.val := ⟨l.attachWith _ h.2, (List.attachWith_map_subtype_val h.2).symm⟩
  refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) (Mark.before_mean hK (List.Nodup.of_map _ h.1))
  rw [List.takeWhile_map, List.length_map]
  congr 3
  funext a
  simp [Mark.mem_marks]

/-- the lists together -/
theorem Mark.marks_sum {α : Type} [DecidableEq α] {H : Finset α} {K : ℕ} (hK : 0 < K) :
    ∀ Ls : List (List α), (∀ L ∈ Ls, L.Nodup ∧ ∀ a ∈ L, a ∈ H) →
    ∑ f : H → Fin K, (((Ls.map fun L => (L.takeWhile fun a => decide (a ∉ Mark.marks f)).length).sum : ℕ) : ℚ) ≤
      Ls.length * (K * Fintype.card (H → Fin K))
  | [], _ => by simp
  | L :: Ls, h => by
    have h1 := Mark.marks_sum hK Ls fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    have h2 := Mark.marks_before hK (h L List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, sum_add_distrib, List.length_cons, Nat.cast_one]
    linarith

/-- **Markers.** A few letters can be marked so that the lists are short, on average, up to the first marked letter. -/
theorem exists_marks {α : Type} [DecidableEq α] (H : Finset α) {K : ℕ} (hK : 0 < K) (Ls : List (List α))
    (h : ∀ L ∈ Ls, L.Nodup ∧ ∀ a ∈ L, a ∈ H) :
    ∃ Z ⊆ H, Z.card * K ≤ 2 * H.card ∧ (Ls.map fun L => (L.takeWhile fun a => decide (a ∉ Z)).length).sum ≤ 2 * K * Ls.length := by
  have hS := Mark.marks_sum hK Ls h
  by_contra hc
  push Not at hc
  have h0 := hc ∅ (empty_subset _) (by simp)
  have hN : 0 < Ls.length := by
    refine Nat.pos_of_ne_zero fun e => ?_
    rw [List.length_eq_zero_iff.1 e] at h0; simp at h0
  have hH : 0 < H.card := by
    refine Nat.pos_of_ne_zero fun e => ?_
    rw [card_eq_zero.1 e] at h
    have e2 : ∀ L ∈ Ls, L = [] := fun L hL => List.eq_nil_iff_forall_not_mem.2 fun a ha => by simpa using (h L hL).2 a ha
    have e3 : (Ls.map fun L => (L.takeWhile fun a => decide (a ∉ (∅ : Finset α))).length).sum = 0 :=
      List.sum_eq_zero fun x hx => by obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hx; simp [e2 L hL]
    omega
  have hM := Mark.mark_mean (L := H) hK
  rw [Fintype.card_coe] at hM
  -- every choice of marks is too expensive
  have h1 : ∀ f : H → Fin K, (2 * (H.card * (K * Ls.length)) : ℚ) < (K * Ls.length) * (K * (univ.filter fun a => (f a).val = 0).card) +
      H.card * (((Ls.map fun L => (L.takeWhile fun a => decide (a ∉ Mark.marks f)).length).sum : ℕ) : ℚ) := by
    intro f
    have e : (Mark.marks f).card = (univ.filter fun a => (f a).val = 0).card := card_image_of_injective _ Subtype.val_injective
    have h2 := hc (Mark.marks f) fun a ha => by
      obtain ⟨b, -, rfl⟩ := mem_image.1 ha; exact b.2
    rw [e] at h2
    generalize (Ls.map fun L => (L.takeWhile fun a => decide (a ∉ Mark.marks f)).length).sum = s at h2 ⊢
    generalize (univ.filter fun a => (f a).val = 0).card = z at h2 ⊢
    norm_cast
    rcases le_or_gt (z * K) (2 * H.card) with h3 | h3
    · have := Nat.mul_lt_mul_of_pos_left (h2 h3) hH
      nlinarith [Nat.zero_le (K * Ls.length * (K * z))]
    · have := Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos hK hN)
      nlinarith [Nat.zero_le (H.card * s)]
  have : Nonempty (H → Fin K) := ⟨fun _ => ⟨0, hK⟩⟩
  have h2 := sum_lt_sum_of_nonempty (univ_nonempty (α := H → Fin K)) fun f _ => h1 f
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hM] at h2
  have h3 := mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℚ) H.card)
  linarith

/-! ### Scales -/

/-- joining values never makes more of them, and makes fewer if two values become equal -/
theorem Mark.card_image_step (V : Finset ℕ) (B : ℕ) (p : Prop) [Decidable p] (hp : p → ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x / B = y / B) :
    (V.image (· / B)).card + (if p then 1 else 0) ≤ V.card := by
  split_ifs with h
  · refine Nat.succ_le_of_lt (lt_of_le_of_ne card_image_le fun e => ?_)
    obtain ⟨x, hx, y, hy, h1, h2⟩ := hp h
    exact h1 (card_image_iff.1 e hx hy h2)
  · simpa using card_image_le

open Classical in
/-- two uses of one letter are parted at scale `g` and joined at the next one: this happens at few scales -/
theorem Mark.few_scales (V : Finset ℕ) (A B : ℕ) (G : ℕ) :
    (V.image fun j => j / (A * B ^ G)).card + ∑ g ∈ range G, (if ∃ j ∈ V, ∃ j' ∈ V, j / (A * B ^ g) ≠ j' / (A * B ^ g) ∧
      j / (A * B ^ (g + 1)) = j' / (A * B ^ (g + 1)) then 1 else 0) ≤ V.card := by
  induction G with
  | zero => simpa using card_image_le
  | succ G ih =>
    rw [sum_range_succ]
    have e : ∀ j, j / (A * B ^ (G + 1)) = j / (A * B ^ G) / B := fun j => by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_assoc]
    have h := Mark.card_image_step (V.image fun j => j / (A * B ^ G)) B (∃ j ∈ V, ∃ j' ∈ V, j / (A * B ^ G) ≠ j' / (A * B ^ G) ∧
      j / (A * B ^ (G + 1)) = j' / (A * B ^ (G + 1))) (by
        rintro ⟨j, hj, j', hj', h1, h2⟩
        exact ⟨_, mem_image_of_mem _ hj, _, mem_image_of_mem _ hj', h1, by rw [← e, ← e, h2]⟩)
    rw [image_image] at h
    have e2 : (V.image fun j => j / (A * B ^ (G + 1))) = V.image ((· / B) ∘ fun j => j / (A * B ^ G)) :=
      image_congr fun j _ => e j
    rw [e2]
    omega

set_option linter.unusedVariables false in -- `hA` and `hB` are not needed
open Classical in
/-- **Scales.** At one of the scales `A B ^ g`, few letters have two uses in different intervals of length `A B ^ g` but in the same
interval of length `A B ^ (g + 1)`. -/
theorem exists_scale {α : Type} (H : Finset α) (U : α → Finset ℕ) {A B G : ℕ} (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) :
    ∃ g < G, (H.filter fun h => ∃ j ∈ U h, ∃ j' ∈ U h, j / (A * B ^ g) ≠ j' / (A * B ^ g) ∧
      j / (A * B ^ (g + 1)) = j' / (A * B ^ (g + 1))).card * G ≤ ∑ h ∈ H, (U h).card := by
  by_contra hc
  push Not at hc
  have h1 : ∑ g ∈ range G, (H.filter fun h => ∃ j ∈ U h, ∃ j' ∈ U h, j / (A * B ^ g) ≠ j' / (A * B ^ g) ∧
      j / (A * B ^ (g + 1)) = j' / (A * B ^ (g + 1))).card ≤ ∑ h ∈ H, (U h).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_le_sum fun h _ => (Nat.le_add_left _ _).trans (Mark.few_scales (U h) A B G)
  have h2 := sum_lt_sum_of_nonempty (nonempty_range_iff.2 hG.ne') fun g hg => hc g (mem_range.1 hg)
  rw [← sum_mul, sum_const, card_range, smul_eq_mul, mul_comm G] at h2
  exact absurd (Nat.mul_le_mul_right G h1) (not_le.2 h2)

/-! ### Distances -/

variable {α : Type}

theorem dist_comm' {T T' : Stack α} : dist T T' = dist T' T :=
  congrArg sInf (Set.ext fun _ => ⟨fun h => SReach.symm' h, fun h => SReach.symm' h⟩)

/-- every way is at least as long as the distance -/
theorem dist_le {m : ℕ} {T T' : Stack α} (h : SReach m T T') : dist T T' ≤ m := Nat.sInf_le h

/-- two signed orders of the same letters are joined by a shortest way, with at most three flips for each letter -/
theorem dist_spec {T T' : Stack α} (h : (T.map Prod.fst).Perm (T'.map Prod.fst)) :
    SReach (dist T T') T T' ∧ dist T T' ≤ 3 * T'.length := by
  obtain ⟨m, hm, h1⟩ := ssort T' T h
  exact ⟨Nat.sInf_mem (s := {m | SReach m T T'}) ⟨m, h1⟩, (dist_le h1).trans hm⟩

/-- five flips bring the letter `z` to the bottom and leave the others as they are -/
theorem Mark.to_bottom (P Q : Stack α) (z : α) (b : Bool) : ∃ m ≤ 5, SReach m (P ++ (z, b) :: Q) ((P ++ Q) ++ [(z, true)]) := by
  have h1 : SReach 1 (P ++ (z, b) :: Q) ((z, !b) :: (rv P ++ Q)) := by
    simpa [rv] using SReach.one (P ++ [(z, b)]) Q
  obtain ⟨m, hm, h2⟩ : ∃ m ≤ 1, SReach m ((z, !b) :: (rv P ++ Q)) ((z, false) :: (rv P ++ Q)) := by
    cases b
    · exact ⟨1, le_rfl, by simpa [rv] using SReach.one [(z, true)] (rv P ++ Q)⟩
    · exact ⟨0, by omega, .refl _⟩
  have h3 : SReach 1 ((z, false) :: (rv P ++ Q)) ((rv Q ++ P) ++ [(z, true)]) := by
    simpa [rv, List.map_reverse, Function.comp_def] using SReach.one ((z, false) :: (rv P ++ Q)) []
  have h4 : SReach 1 (rv Q ++ P) (rv P ++ Q) := by
    simpa [rv, List.map_reverse, Function.comp_def] using SReach.one (rv Q ++ P) []
  have h5 : SReach 1 (rv P ++ Q) (P ++ Q) := by simpa [rv_rv] using SReach.one (rv P) Q
  exact ⟨1 + m + 1 + (1 + 1), by omega, ((h1.trans h2).trans h3).trans ((h4.trans h5).append _)⟩

/-- the parts of two orders of the same letters are orders of the same letters -/
theorem Mark.res_perm (X : Finset α) {T T' : Stack α} (hp : (T.map Prod.fst).Perm (T'.map Prod.fst)) :
    ((res X T).map Prod.fst).Perm ((res X T').map Prod.fst) := by
  classical
  have e : ∀ T : Stack α, (res X T).map Prod.fst = (T.map Prod.fst).filter fun a => decide (a ∈ X) := by
    intro T; unfold res; rw [List.filter_map]; congr 1
  rw [e, e]; exact hp.filter _

/-- a letter that does not occur can be removed from the set -/
theorem Mark.res_erase [DecidableEq α] (X : Finset α) {z : α} {T : Stack α} (h : z ∉ T.map Prod.fst) : res (X.erase z) T = res X T := by
  unfold res
  refine List.filter_congr fun x hx => ?_
  have : x.1 ≠ z := fun e => h (e ▸ List.mem_map_of_mem hx)
  simp [Finset.mem_erase, this]

/-- five flips move the letter `z` out of the way -/
theorem Mark.out_of_way [DecidableEq α] {X : Finset α} {z : α} {T : Stack α} (hT : (T.map Prod.fst).Nodup) (hz : z ∈ X)
    (h : z ∈ T.map Prod.fst) : ∃ m ≤ 5, SReach m (res X T) (res (X.erase z) T ++ [(z, true)]) := by
  obtain ⟨⟨a, b⟩, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have h1 := hT
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at h1
  have e1 : res X (A ++ (a, b) :: B) = res X A ++ (a, b) :: res X B := by
    have : a ∈ X := hz
    simp [res, this]
  have e2 : res (X.erase a) (A ++ (a, b) :: B) = res X A ++ res X B := by
    rw [← Mark.res_erase X h1.1.1, ← Mark.res_erase X h1.1.2]
    simp [res]
  rw [e1, e2]
  exact Mark.to_bottom _ _ _ _

/-- leaving out one letter -/
theorem Mark.dist_erase [DecidableEq α] {T T' : Stack α} (X : Finset α) (z : α) (hT : (T.map Prod.fst).Nodup) (hT' : (T'.map Prod.fst).Nodup)
    (hp : (T.map Prod.fst).Perm (T'.map Prod.fst)) :
    dist (res X T) (res X T') ≤ dist (res (X.erase z) T) (res (X.erase z) T') + 10 := by
  by_cases hz : z ∈ X
  · by_cases h : z ∈ T.map Prod.fst
    · obtain ⟨m, hm, h1⟩ := Mark.out_of_way hT hz h
      obtain ⟨m', hm', h2⟩ := Mark.out_of_way hT' hz (hp.mem_iff.1 h)
      have h3 := (dist_spec (Mark.res_perm (X.erase z) hp)).1
      have := dist_le ((h1.trans (h3.append _)).trans (SReach.symm' h2))
      omega
    · rw [Mark.res_erase X h, Mark.res_erase X fun h' => h (hp.mem_iff.2 h')]; omega
  · rw [Finset.erase_eq_of_notMem hz]; omega

/-- **Leaving out letters.** Without the letters `Z` the distance is smaller by at most `10 |Z|`. -/
theorem dist_remove [DecidableEq α] {T T' : Stack α} {H Z : Finset α} (hT : (T.map Prod.fst).Nodup) (hT' : (T'.map Prod.fst).Nodup)
    (hp : (T.map Prod.fst).Perm (T'.map Prod.fst)) (hZ : Z ⊆ H) :
    dist (res H T) (res H T') ≤ dist (res (H \ Z) T) (res (H \ Z) T') + 10 * Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    have h1 := ih ((Finset.subset_insert z Z).trans hZ)
    have h2 := Mark.dist_erase (H \ Z) z hT hT' hp
    rw [Finset.sdiff_insert, Finset.card_insert_of_notMem hz]
    omega

/-! ### Stretches -/

/-- each new stretch ends right before a letter of `Z` -/
theorem Mark.blocks_tail [DecidableEq α] (H Z : Finset α) : ∀ T : Stack α,
    blocks (H \ Z) T ≤ blocks H T + (T.tail.filter fun x => decide (x.1 ∈ Z)).length
  | [] => by simp [blocks]
  | [x] => by
    simp only [blocks, Finset.mem_sdiff]
    split_ifs <;> simp_all
  | x :: y :: T => by
    have ih := Mark.blocks_tail H Z (y :: T)
    rw [List.tail_cons] at ih ⊢
    rw [List.filter_cons]
    simp only [blocks, Finset.mem_sdiff]
    by_cases h1 : y.1 ∈ Z <;> by_cases h2 : x.1 ∈ H ∧ y.1 ∉ H <;> split_ifs <;> simp_all <;> omega

/-- Without the letters `Z` there are at most `|Z|` more stretches. -/
theorem blocks_remove [DecidableEq α] {T : Stack α} {H Z : Finset α} (hT : (T.map Prod.fst).Nodup) :
    blocks (H \ Z) T ≤ blocks H T + Z.card := by
  refine (Mark.blocks_tail H Z T).trans (Nat.add_le_add_left ?_ _)
  have h1 : ((T.tail.filter fun x => decide (x.1 ∈ Z)).map Prod.fst).Nodup :=
    hT.sublist ((List.filter_sublist.trans (List.tail_sublist T)).map _)
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup h1]
  refine Finset.card_le_card fun a ha => ?_
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨x, ⟨-, h⟩, rfl⟩ := ha
  exact h

end Pancake.Blank
