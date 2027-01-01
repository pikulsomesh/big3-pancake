import PancakeBounds.AttachAgents
import PancakeBounds.AttachTurn
import PancakeBounds.AttachOffset
import PancakeBounds.PlanInsert

/-!
# Free ends and signs

`free_end`: an end at a cut of a row that no contact uses is the first input or the last output. `count_ends`: the free ends of the start plan are the
ends of its one-cut rows and the pairs `UV`. `shift`: the surplus of the ticks, written with the surplus of the rows.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart Finset

variable {α : Type}

theorem free_end {r : Row α} {v : Visit α} {e : End α} (hv : v ∈ r) (he : IsEnd e v) (hf : ∀ f, s(e, f) ∉ contacts r) :
    (∃ v, r.head? = some v ∧ e = v.1) ∨ ∃ w, r.getLast? = some w ∧ e = w.2 := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
  rcases he with rfl | rfl
  · rcases List.eq_nil_or_concat A with rfl | ⟨A', u, rfl⟩
    · exact .inl ⟨v, by simp, rfl⟩
    · exact absurd (mem_contacts_iff.2 ⟨A', u, v, B, by simp, Sym2.eq_swap⟩) (hf u.2)
  · cases B with
    | nil => exact .inr ⟨v, by simp, rfl⟩
    | cons u B => exact absurd (mem_contacts_iff.2 ⟨A, v, u, B, by simp, rfl⟩) (hf u.1)

/-- how the pairs (first input, last output) of the turned rows arise -/
def Rel (H : Finset (Sym2 (End α))) : Sym2 (End α) ⊕ (End α × End α) → Row α → Prop
  | .inl l, r => r = [dir H l]
  | .inr y, r => 2 ≤ r.length ∧ ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ y = (v.1, w.2)

/-- the pair (first input, last output) -/
noncomputable def pairOf (H : Finset (Sym2 (End α))) : Sym2 (End α) ⊕ (End α × End α) → End α × End α := Sum.elim (dir H) id

theorem Rel.ends {H : Finset (Sym2 (End α))} {q} {r : Row α} (h : Rel H q r) :
    ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ pairOf H q = (v.1, w.2) := by
  match q with
  | .inl l => obtain rfl : r = [dir H l] := h; exact ⟨_, _, rfl, rfl, rfl⟩
  | .inr y => obtain ⟨-, v, w, h1, h2, h3⟩ := h; exact ⟨v, w, h1, h2, h3⟩

theorem Rel.fun {H : Finset (Sym2 (End α))} {q q'} {r : Row α} (h : Rel H q r) (h' : Rel H q' r) : q = q' := by
  match q, q' with
  | .inl l, .inl l' =>
    obtain rfl : r = [dir H l] := h
    have h' : [dir H l] = [dir H l'] := h'
    have := congrArg cut (List.cons.inj h').1
    rw [cut_dir, cut_dir] at this; rw [this]
  | .inl l, .inr y => obtain rfl : r = [dir H l] := h; exact absurd h'.1 (by simp)
  | .inr y, .inl l => obtain rfl : r = [dir H l] := h'; exact absurd h.1 (by simp)
  | .inr y, .inr y' =>
    obtain ⟨-, v, w, h1, h2, rfl⟩ := h
    obtain ⟨-, v', w', h1', h2', rfl⟩ := h'
    rw [h1, Option.some_inj] at h1'; rw [h2, Option.some_inj] at h2'
    rw [h1', h2']

/-- counting the free ends of the turned plan: `pr` is the first or the second projection -/
theorem count_ends {H : Finset (Sym2 (End α))} (S : Finset (Sym2 (End α))) (UV : Finset (End α × End α)) (rows : Set (Row α))
    (h1 : ∀ r ∈ rows, ∃ q ∈ S.disjSum UV, Rel H q r) (h2 : ∀ q ∈ S.disjSum UV, ∃ r ∈ rows, Rel H q r) (pr : End α × End α → End α)
    (inj : ∀ r ∈ rows, ∀ r' ∈ rows, ∀ v w v' w', r.head? = some v → r.getLast? = some w → r'.head? = some v' → r'.getLast? = some w' →
      pr (v.1, w.2) = pr (v'.1, w'.2) → r = r') (p : End α → Prop) :
    (({e | p e ∧ ∃ r ∈ rows, ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ e = pr (v.1, w.2)}.ncard : ℕ) : ℚ) =
      ∑ l ∈ S, ind (p (pr (dir H l))) + ∑ y ∈ UV, ind (p (pr y)) := by
  classical
  have e1 : {e | p e ∧ ∃ r ∈ rows, ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ e = pr (v.1, w.2)} =
      (((S.disjSum UV).filter fun q => p (pr (pairOf H q))).image fun q => pr (pairOf H q) : Finset (End α)) := by
    ext e
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, mem_filter]
    constructor
    · rintro ⟨hp, r, hr, v, w, a1, a2, rfl⟩
      obtain ⟨q, hq, hrel⟩ := h1 r hr
      obtain ⟨v', w', b1, b2, b3⟩ := hrel.ends
      rw [a1, Option.some_inj] at b1; rw [a2, Option.some_inj] at b2
      subst b1 b2
      exact ⟨q, ⟨hq, by rwa [b3]⟩, by rw [b3]⟩
    · rintro ⟨q, ⟨hq, hp⟩, rfl⟩
      obtain ⟨r, hr, hrel⟩ := h2 q hq
      obtain ⟨v, w, b1, b2, b3⟩ := hrel.ends
      exact ⟨hp, r, hr, v, w, b1, b2, by rw [b3]⟩
  rw [e1, Set.ncard_coe_finset, card_image_of_injOn, ← sum_ind, sum_disjSum]
  · rfl
  · intro q hq q' hq' e
    obtain ⟨r, hr, a⟩ := h2 q (mem_filter.1 (mem_coe.1 hq)).1
    obtain ⟨r', hr', a'⟩ := h2 q' (mem_filter.1 (mem_coe.1 hq')).1
    obtain ⟨v, w, b1, b2, b3⟩ := a.ends
    obtain ⟨v', w', b1', b2', b3'⟩ := a'.ends
    have e : pr (pairOf H q) = pr (pairOf H q') := e
    rw [b3, b3'] at e
    obtain rfl := inj r hr r' hr' v w v' w' b1 b2 b1' b2' e
    exact a.fun a'

/-- `e` lies at a cut of row `k` of agent `i` -/
def RowEnd {N : ℕ} (R : Fin N → List (Row α)) (i : Fin N) (k : ℕ) (e : End α) : Prop := ∃ r, (R i)[k]? = some r ∧ ∃ v ∈ r, IsEnd e v

/-- `e` lies at a cut of a row that starts at tick `t` -/
def At {N : ℕ} (R : Fin N → List (Row α)) (s : Fin N → ℕ) (t : ℕ) (e : End α) : Prop := ∃ i k, RowEnd R i k e ∧ s i + k = t

section
variable {N B : ℕ} {G : Links α} {R : Fin N → List (Row α)} {bef : Fin N → Fin N → Prop}

theorem Run.rowEnd (O : Run G R B bef) {i j : Fin N} {k k' : ℕ} {e : End α} (h : RowEnd R i k e) (h' : RowEnd R j k' e) : i = j ∧ k = k' := by
  obtain ⟨r, hr, v, hv, he⟩ := h
  obtain ⟨r', hr', v', hv', he'⟩ := h'
  exact O.uniq hr hr' hv hv' (cut_eq_of_end (.of_real O.real) (O.sub i r (List.mem_of_getElem? hr) v hv)
    (O.sub j r' (List.mem_of_getElem? hr') v' hv') he he')

theorem Run.rowEnd_lt (O : Run G R B bef) {i : Fin N} {k : ℕ} {e : End α} (h : RowEnd R i k e) : k < B := by
  obtain ⟨r, hr, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hr).1.trans_le (O.len i)

/-- an end lies at one row at most -/
theorem Run.sum_row (O : Run G R B bef) (e : End α) (p : Fin N → ℕ → Prop) :
    ∑ i, ∑ k : Fin B, ind (RowEnd R i k e) * ind (p i k) = ind (∃ i k, RowEnd R i k e ∧ p i k) := by
  by_cases h : ∃ i k, RowEnd R i k e
  · obtain ⟨i, k, h⟩ := h
    have hk := O.rowEnd_lt h
    rw [sum_eq_single_of_mem i (mem_univ _), sum_eq_single_of_mem (⟨k, hk⟩ : Fin B) (mem_univ _)]
    · rw [ind_pos h, one_mul]
      refine le_antisymm (ind_mono fun h1 => ⟨i, k, h, h1⟩) (ind_mono ?_)
      rintro ⟨i', k', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := O.rowEnd h h1
      exact h2
    · intro k' _ hk'
      rw [ind_neg fun h1 => hk' (Fin.ext (O.rowEnd h h1).2.symm), zero_mul]
    · intro i' _ hi'
      exact sum_eq_zero fun k' _ => by rw [ind_neg fun h1 => hi' (O.rowEnd h h1).1.symm, zero_mul]
  · rw [ind_neg fun ⟨i, k, h1, _⟩ => h ⟨i, k, h1⟩]
    exact sum_eq_zero fun i _ => sum_eq_zero fun k _ => by rw [ind_neg fun h1 => h ⟨i, k, h1⟩, zero_mul]

theorem Run.sum_agent (O : Run G R B bef) (e : End α) (i : Fin N) :
    ∑ k : Fin B, ind (RowEnd R i k e) = ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd e v) := by
  by_cases h : ∃ k, RowEnd R i k e
  · obtain ⟨k, h⟩ := h
    rw [sum_eq_single_of_mem (⟨k, O.rowEnd_lt h⟩ : Fin B) (mem_univ _), ind_pos h, ind_pos]
    · obtain ⟨r, hr, h⟩ := h; exact ⟨r, List.mem_of_getElem? hr, h⟩
    · intro k' _ hk'
      exact ind_neg fun h1 => hk' (Fin.ext (O.rowEnd h h1).2.symm)
  · rw [ind_neg]
    · exact sum_eq_zero fun k _ => ind_neg fun h1 => h ⟨k, h1⟩
    · rintro ⟨r, hr, h1⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      exact h ⟨k, _, List.getElem?_eq_getElem hk, h1⟩

theorem sum_blocks (F : ℕ → ℚ) (T : ℕ) : ∀ M : ℕ, ∑ t ∈ range (M * T), F t = ∑ j ∈ range M, ∑ u ∈ range T, F (j * T + u)
  | 0 => by simp
  | M + 1 => by rw [Nat.succ_mul, sum_range_add, sum_blocks F T M, sum_range_succ]

theorem block_iff {T a b u v : ℕ} (hu : u < T) (hv : v < T) : a * T + u = b * T + v ↔ a = b ∧ u = v := by
  constructor
  · intro h
    rcases lt_trichotomy a b with h1 | rfl | h1
    · have := Nat.mul_le_mul_right T h1; rw [Nat.succ_mul] at this; omega
    · exact ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_right T h1; rw [Nat.succ_mul] at this; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Good offsets for the pairs `UV`.** -/
theorem Run.shift (O : Run G R B bef) (UV : Finset (End α × End α)) {M T b : ℕ} (hT : 0 < T) (g : Fin N → Fin M)
    (hb : ∀ i, (∑ y ∈ UV, ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd y.2 v) ≤ b) ∧ ∑ y ∈ UV, ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd y.1 v) ≤ b) :
    ∃ o : Fin N → Fin T, ∑ t ∈ range (M * (T + B)), |∑ y ∈ UV, (ind (At R (fun i => (g i).val * (T + B) + (o i).val) t y.2) -
        ind (At R (fun i => (g i).val * (T + B) + (o i).val) t y.1))| ≤
      ∑ j : Fin M, |∑ i, (∑ y ∈ UV, (ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd y.2 v) - ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd y.1 v))) * ind (g i = j)| +
        2 * B * (N * (B * b)) / T + M * ((T + B) * (B * ((2 * b + 1) ^ B * b : ℕ))) := by
  classical
  let w : Fin N → Fin B → ℤ := fun i k => ((UV.filter fun y => RowEnd R i k y.2).card : ℤ) - (UV.filter fun y => RowEnd R i k y.1).card
  have hw : ∀ i k, (w i k : ℚ) = ∑ y ∈ UV, (ind (RowEnd R i k y.2) - ind (RowEnd R i k y.1)) := by
    intro i k; simp only [w]; rw [sum_sub_distrib, sum_ind, sum_ind]; push_cast; rfl
  have up : ∀ {i k e}, RowEnd R i k e → ∃ r ∈ R i, ∃ v ∈ r, IsEnd e v := by
    rintro i k e ⟨r, hr, h⟩; exact ⟨r, List.mem_of_getElem? hr, h⟩
  have hwb : ∀ i k, |w i k| ≤ b := by
    intro i k
    have h1 : ((UV.filter fun y => RowEnd R i k y.2).card : ℚ) ≤ b := by
      rw [← sum_ind]; exact (sum_le_sum fun y _ => ind_mono up).trans (hb i).1
    have h2 : ((UV.filter fun y => RowEnd R i k y.1).card : ℚ) ≤ b := by
      rw [← sum_ind]; exact (sum_le_sum fun y _ => ind_mono up).trans (hb i).2
    have h1 : (UV.filter fun y => RowEnd R i k y.2).card ≤ b := by exact_mod_cast h1
    have h2 : (UV.filter fun y => RowEnd R i k y.1).card ≤ b := by exact_mod_cast h2
    simp only [w]; rw [abs_le]; constructor <;> omega
  obtain ⟨o, ho⟩ := offsets hT g w hwb
  refine ⟨o, ?_⟩
  have e1 : ∀ i, ∑ k : Fin B, (w i k : ℚ) = ∑ y ∈ UV, (ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd y.2 v) - ind (∃ r ∈ R i, ∃ v ∈ r, IsEnd y.1 v)) := by
    intro i
    rw [sum_congr rfl fun k _ => hw i k, sum_comm]
    exact sum_congr rfl fun y _ => by rw [sum_sub_distrib, O.sum_agent, O.sum_agent]
  simp only [e1, Fintype.card_fin] at ho
  refine le_trans (le_of_eq ?_) ho
  rw [sum_blocks, ← Fin.sum_univ_eq_sum_range (fun j => ∑ u ∈ range (T + B), |∑ y ∈ UV,
    (ind (At R (fun i => (g i).val * (T + B) + (o i).val) (j * (T + B) + u) y.2) -
        ind (At R (fun i => (g i).val * (T + B) + (o i).val) (j * (T + B) + u) y.1))|) M]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  have e2 : ∀ e, ind (At R (fun i => (g i).val * (T + B) + (o i).val) (j.val * (T + B) + u) e) =
      ∑ i, ∑ k : Fin B, ind (RowEnd R i k e) * ind (g i = j ∧ (o i).val + k = u) := by
    intro e
    rw [O.sum_row e fun i k => g i = j ∧ (o i).val + k = u]
    have : At R (fun i => (g i).val * (T + B) + (o i).val) (j.val * (T + B) + u) e ↔
        ∃ i k, RowEnd R i k e ∧ g i = j ∧ (o i).val + k = u := by
      refine exists_congr fun i => exists_congr fun k => and_congr_right fun h1 => ?_
      have h2 := O.rowEnd_lt h1
      have h3 := (o i).2
      rw [add_assoc, block_iff (by omega) hu, Fin.ext_iff]
    rw [propext this]
  congr 1
  rw [sum_congr rfl fun y _ => by rw [e2, e2, ← sum_sub_distrib, sum_congr rfl fun i _ => (sum_sub_distrib ..).symm]]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [hw, sum_mul]
  exact sum_congr rfl fun y _ => by ring
end
end Pancake.FT.Att
