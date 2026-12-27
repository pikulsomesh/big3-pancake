import PancakeBounds.RestartGlue
import PancakeBounds.RestartRandom

/-!
# Scheduling sites that work in every order

`ops` are operations of bounded size that work in every order. There is no bound on the number of operations that use a
common piece. `schedule`: all but a few of them can be carried out in a bounded number of classes. Every operation gets a random
class, a few random links are cut, and an operation that meets another one of its class is given up.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Restart
open Pancake.Rows Pancake.FT.Game Finset

variable {α : Type}

/-! ### Blocks of a stack that do not cut a contact -/

/-- the pancakes at the places `p` and `p + 1` are joined by a link of `E` -/
def Lk (T : Stack α) (E : Links α) (p : ℕ) : Prop := ∃ x y, T[p]? = some x ∧ T[p + 1]? = some y ∧ s(lower x, y) ∈ E

open Classical in
/-- the place where the run of contacts through `p` begins -/
noncomputable def rs (T : Stack α) (E : Links α) : ℕ → ℕ
  | 0 => 0
  | p + 1 => if Lk T E p then rs T E p else p + 1

theorem rs_le (T : Stack α) (E : Links α) : ∀ p, rs T E p ≤ p
  | 0 => le_rfl
  | p + 1 => by unfold rs; split_ifs; exacts [(rs_le T E p).trans (Nat.le_succ p), le_rfl]

theorem rs_run (T : Stack α) (E : Links α) : ∀ p q, rs T E p ≤ q → q < p → Lk T E q
  | 0, q, _, h => absurd h (Nat.not_lt_zero _)
  | p + 1, q, h1, h2 => by
    unfold rs at h1
    split_ifs at h1 with h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
      · exact rs_run T E p q h1 h3
      · exact h
    · omega

theorem rs_ge {T : Stack α} {E : Links α} {p : ℕ} (h : rs T E p = p) : ∀ q, p ≤ q → p ≤ rs T E q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact h.ge
  | succ q hq ih => unfold rs; split_ifs <;> omega

theorem idx_of {T : Stack α} [DecidableEq α] (hT : Full T) {A B : Stack α} {x : End α} (h : T = A ++ x :: B) :
    (T.map Prod.fst).idxOf x.1 = A.length := by
  subst h
  have hn := hT.1
  rw [List.map_append, List.nodup_append] at hn
  have : x.1 ∉ A.map Prod.fst := fun h => hn.2.2 _ h _ (by simp) rfl
  rw [List.map_append, List.map_cons, List.idxOf_append_of_notMem this]; simp

theorem at_idx {T : Stack α} [DecidableEq α] (hT : Full T) (a : α) :
    ∃ x, T[(T.map Prod.fst).idxOf a]? = some x ∧ x.1 = a := by
  have h := List.idxOf_lt_length_iff.2 (hT.2 a)
  have h1 := List.getElem_idxOf h
  rw [List.getElem_map] at h1
  rw [List.length_map] at h
  exact ⟨_, List.getElem?_eq_getElem h, h1⟩

theorem run_blocks [Fintype α] [DecidableEq α] {T : Stack α} (hT : Full T) {E : Links α} (hE : E ⊆ links T)
    (blk : α → ℕ) (hb : ∀ e f : End α, s(e, f) ∈ E → blk e.1 = blk f.1) {K K' : ℕ} (hK : ∀ c, {a | blk a = c}.ncard ≤ K)
    (hK' : 0 < K') : ∃ blk' : α → ℕ, (∀ e f : End α, s(e, f) ∈ E → blk' e.1 = blk' f.1) ∧
      (∀ c, {a | blk' a = c}.ncard ≤ K' + K) ∧
      {l | l ∈ links T ∧ ¬ ∀ e f : End α, l = s(e, f) → blk' e.1 = blk' f.1}.ncard ≤ Fintype.card α / K' + 1 := by
  classical
  let pos : α → ℕ := fun a => (T.map Prod.fst).idxOf a
  have hinj : Function.Injective pos := fun a b h => (List.idxOf_inj (hT.2 a)).1 h
  have hlen : T.length = Fintype.card α := by
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hT.1, ← card_univ]
    congr 1; ext a; simp [show a ∈ T.map Prod.fst from hT.2 a, -List.mem_map]
  have pw : ∀ {A x y B}, T = A ++ x :: y :: B → pos x.1 = A.length ∧ pos y.1 = A.length + 1 := by
    intro A x y B h
    refine ⟨idx_of hT h, ?_⟩
    have := idx_of hT (A := A ++ [x]) (B := B) (x := y) (by simp [h])
    simpa using this
  have lk : ∀ {A x y B}, T = A ++ x :: y :: B → (Lk T E A.length ↔ s(lower x, y) ∈ E) := by
    intro A x y B h
    have h1 : T[A.length]? = some x := by simp [h]
    have h2 : T[A.length + 1]? = some y := by simp [h]
    constructor
    · rintro ⟨x', y', h3, h4, h5⟩
      rw [h1] at h3; rw [h2] at h4
      cases h3; cases h4; exact h5
    · exact fun h5 => ⟨x, y, h1, h2, h5⟩
  -- a run lies in one block of `blk`
  have short : ∀ p, p < T.length → p < rs T E p + K := by
    intro p hp
    have same : ∀ d, rs T E p + d ≤ p → ∀ x y, T[rs T E p]? = some x → T[rs T E p + d]? = some y → blk x.1 = blk y.1 := by
      intro d
      induction d with
      | zero => intro _ x y h1 h2; rw [Nat.add_zero, h1] at h2; cases h2; rfl
      | succ d ih =>
        intro hd x y h1 h2
        obtain ⟨x', y', h3, h4, h5⟩ := rs_run T E p (rs T E p + d) (by omega) (by omega)
        rw [show rs T E p + (d + 1) = rs T E p + d + 1 by omega, h4] at h2
        cases h2
        rw [ih (by omega) x x' h1 h3]
        have := hb _ _ h5
        exact this
    obtain ⟨x, hx⟩ : ∃ x, T[rs T E p]? = some x := ⟨_, List.getElem?_eq_getElem ((rs_le T E p).trans_lt hp)⟩
    have h1 := card_rel (A := (Finset.Icc (rs T E p) p : Set ℕ)) (B := {a | blk a = blk x.1}) (Set.toFinite _)
      (fun q a => pos a = q) (by
        intro q hq
        rw [coe_Icc, Set.mem_Icc] at hq
        have hq' : q < T.length := by omega
        refine ⟨T[q].1, ?_, ?_⟩
        · exact (same (q - rs T E p) (by omega) x T[q] hx (by
            rw [show rs T E p + (q - rs T E p) = q by omega]; exact List.getElem?_eq_getElem hq')).symm
        · have := idx_of hT (A := T.take q) (B := T.drop (q + 1)) (x := T[q]) (by simp)
          simpa [pos, hq'.le] using this)
      fun q q' a _ _ h h' => h.symm.trans h'
    rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
    have := h1.trans (hK _)
    have := rs_le T E p
    omega
  have hposlt : ∀ a, pos a < T.length := fun a => by
    have := List.idxOf_lt_length_iff.2 (hT.2 a)
    rwa [List.length_map] at this
  refine ⟨fun a => rs T E (pos a) / K', fun e f h => ?_, fun c => ?_, ?_⟩
  · obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 (hE h)
    obtain ⟨p1, p2⟩ := pw h1
    have h3 := (lk h1).2 (h2 ▸ h)
    have h4 : rs T E (A.length + 1) = rs T E A.length := by
      conv_lhs => unfold rs
      exact ite_eq_left h3
    have h5 : rs T E (pos x.1) / K' = rs T E (pos y.1) / K' := by rw [p1, p2, h4]
    rcases Sym2.eq_iff.1 h2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rw [h6, h7]; exact h5
    · rw [h6, h7]; exact h5.symm
  · have := card_rel (A := {a | rs T E (pos a) / K' = c}) (B := (Finset.Ico (c * K') (c * K' + (K' + K)) : Set ℕ))
      (Finset.finite_toSet _) (fun a m => pos a = m) (fun a ha => ⟨_, ?_, rfl⟩)
      fun a b m _ _ h h' => hinj (h.trans h'.symm)
    · rwa [Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left] at this
    · have ha : rs T E (pos a) / K' = c := ha
      have h1 := Nat.div_add_mod (rs T E (pos a)) K'
      have h2 := Nat.mod_lt (rs T E (pos a)) hK'
      rw [ha, mul_comm] at h1
      have h3 := short _ (hposlt a)
      have h4 := rs_le T E (pos a)
      rw [Finset.coe_Ico, Set.mem_Ico]; omega
  · have := card_rel (A := {l | l ∈ links T ∧ ¬ ∀ e f : End α, l = s(e, f) → rs T E (pos e.1) / K' = rs T E (pos f.1) / K'})
      (B := (Finset.range (Fintype.card α / K' + 1) : Set ℕ)) (Finset.finite_toSet _)
      (fun l d => ∃ A x y B, T = A ++ x :: y :: B ∧ l = s(lower x, y) ∧ d = (A.length + 1) / K' ∧
        rs T E (A.length + 1) = A.length + 1 ∧ rs T E A.length / K' ≠ (A.length + 1) / K') ?_ ?_
    · rwa [Set.ncard_coe_finset, card_range] at this
    · rintro l ⟨h1, h2⟩
      obtain ⟨A, x, y, B, h3, rfl⟩ := links_iff.1 h1
      obtain ⟨p1, p2⟩ := pw h3
      have hne : rs T E A.length / K' ≠ rs T E (A.length + 1) / K' := by
        intro h4
        refine h2 fun e f hef => ?_
        rcases Sym2.eq_iff.1 hef with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [← h5, ← h6, show (lower x).1 = x.1 from rfl, p1, p2, h4]
        · rw [← h5, ← h6, show (lower x).1 = x.1 from rfl, p1, p2, h4]
      have hr : rs T E (A.length + 1) = A.length + 1 := by
        by_cases h5 : Lk T E A.length
        · exact absurd (by conv_rhs => unfold rs
                           rw [ite_eq_left h5]) hne
        · conv_lhs => unfold rs
          exact ite_eq_right h5
      refine ⟨(A.length + 1) / K', ?_, A, x, y, B, h3, rfl, rfl, hr, by rwa [hr] at hne⟩
      rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
      refine Nat.div_le_div_right ?_
      rw [← hlen, h3]; simp
    · have key : ∀ {A x y B A' x' y' B' : _}, T = A ++ x :: y :: B → T = A' ++ x' :: y' :: B' →
          (A.length + 1) / K' = (A'.length + 1) / K' → rs T E (A.length + 1) = A.length + 1 →
          rs T E A'.length / K' ≠ (A'.length + 1) / K' → ¬ A.length < A'.length := by
        intro A x y B A' x' y' B' _ _ h3 h4 h5 h6
        have h7 := rs_ge h4 A'.length (by omega)
        have h8 := Nat.div_le_div_right (c := K') h7
        have h9 := Nat.div_le_div_right (c := K') ((rs_le T E A'.length).trans (Nat.le_succ _))
        exact h5 (le_antisymm h9 (h3 ▸ h8))
      rintro l l' d - - ⟨A, x, y, B, h1, rfl, h2, h3, h4⟩ ⟨A', x', y', B', h1', rfl, h2', h3', h4'⟩
      have e1 := key h1 h1' (h2.symm.trans h2') h3 h4'
      have e2 := key h1' h1 (h2'.symm.trans h2) h3' h4
      obtain ⟨-, h5⟩ := List.append_inj (h1.symm.trans h1') (by omega)
      simp only [List.cons.injEq] at h5
      rw [h5.1, h5.2.1]

/-! ### The mean number of pancakes on a piece -/

theorem reach_mean [Fintype α] [DecidableEq α] {T : Stack α} (hT : Full T) {H : Links α} (hH : H ⊆ links T) {K : ℕ}
    (hK : 0 < K) (a : α) : ∑ g : Sym2 (End α) → Fin K, ∑ b, ind (SamePiece (H \ {l | (g l).val = 0}) a b) ≤
      2 * K * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  let pos : α → ℕ := fun a => (T.map Prod.fst).idxOf a
  have hinj : Function.Injective pos := fun a b h => (List.idxOf_inj (hT.2 a)).1 h
  set N := T.length with hN
  have hposlt : ∀ a, pos a < N := fun a => by
    have := List.idxOf_lt_length_iff.2 (hT.2 a)
    rwa [List.length_map] at this
  let μ : ℕ → Sym2 (End α) := fun q => if h : q + 1 < N then s(lower T[q], T[q + 1]) else s((a, true), (a, true))
  have hn := hT.1
  have fst_inj : ∀ {q q' : ℕ} (h : q < N) (h' : q' < N), T[q].1 = T[q'].1 → q = q' := by
    intro q q' h h' e
    have := (List.nodup_iff_injective_getElem.1 hn) (a₁ := ⟨q, by rw [List.length_map]; exact h⟩)
      (a₂ := ⟨q', by rw [List.length_map]; exact h'⟩) (by simpa using e)
    simpa using this
  have μinj : ∀ q q', q + 1 < N → q' + 1 < N → μ q = μ q' → q = q' := by
    intro q q' h h' e
    simp only [μ, h, h', dite_true] at e
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have e0 := congrArg Prod.fst h1
      have e1 : T[q].1 = T[q'].1 := e0
      exact fst_inj (by omega) (by omega) e1
    · have e0 := congrArg Prod.fst h1
      have e0 : T[q].1 = T[q' + 1].1 := e0
      have e3 := congrArg Prod.fst h2
      have e3 : T[q + 1].1 = T[q'].1 := e3
      have e1 := fst_inj (by omega) (by omega) e0
      have e2 := fst_inj (by omega) (by omega) e3
      omega
  have μpos : ∀ {A x y B}, T = A ++ x :: y :: B → μ A.length = s(lower x, y) := by
    intro A x y B h
    have h0 : A.length + 1 < N := by rw [hN, h]; simp
    have h1 : T[A.length]? = some x := by simp [h]
    have h2 : T[A.length + 1]? = some y := by simp [h]
    rw [List.getElem?_eq_getElem (by omega), Option.some_inj] at h1
    rw [List.getElem?_eq_getElem h0, Option.some_inj] at h2
    simp only [μ, h0, dite_true, h1, h2]
  -- on one piece no link between the two places is cut
  have conn : ∀ (g : Sym2 (End α) → Fin K) {x y : α}, SamePiece (H \ {l | (g l).val = 0}) x y →
      ∀ q, min (pos x) (pos y) ≤ q → q < max (pos x) (pos y) → (g (μ q)).val ≠ 0 := by
    intro g x y h
    induction h with
    | rel x y h =>
      obtain ⟨s', t, h1, h2⟩ := h
      obtain ⟨A, u, w, B, h3, h4⟩ := links_iff.1 (hH h1)
      have p1 : pos u.1 = A.length := idx_of hT h3
      have p2 : pos w.1 = A.length + 1 := by
        have := idx_of hT (A := A ++ [u]) (B := B) (x := w) (by simp [h3])
        simpa using this
      have hq : ∀ q, A.length ≤ q → q < A.length + 1 → (g (μ q)).val ≠ 0 := by
        intro q h5 h6
        have : q = A.length := by omega
        rw [this, μpos h3, ← h4]; exact h2
      rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · have e1 : x = u.1 := congrArg Prod.fst h5
        have e2 : y = w.1 := congrArg Prod.fst h6
        intro q a1 a2; rw [e1, e2, p1, p2] at a1 a2; exact hq q (by omega) (by omega)
      · have e1 : x = w.1 := congrArg Prod.fst h5
        have e2 : y = u.1 := congrArg Prod.fst h6
        intro q a1 a2; rw [e1, e2, p1, p2] at a1 a2; exact hq q (by omega) (by omega)
    | refl x => intro q a1 a2; omega
    | symm x y _ ih => intro q a1 a2; exact ih q (by omega) (by omega)
    | trans x y z _ _ ih ih' =>
      intro q a1 a2
      by_cases h : min (pos x) (pos y) ≤ q ∧ q < max (pos x) (pos y)
      · exact ih q h.1 h.2
      · exact ih' q (by omega) (by omega)
  let ψ : (Sym2 (End α) → Fin K) → ℕ → ℚ := fun g p => ind (∀ q, min (pos a) p ≤ q → q < max (pos a) p → (g (μ q)).val ≠ 0)
  have h1 : ∀ g : Sym2 (End α) → Fin K, ∑ b, ind (SamePiece (H \ {l | (g l).val = 0}) a b) ≤
      ∑ d ∈ range (N - 1 - pos a + 1), ind (∀ q < d, (g (μ (pos a + q))).val ≠ 0) +
      ∑ d ∈ range (pos a + 1), ind (∀ q < d, (g (μ (pos a - 1 - q))).val ≠ 0) := by
    intro g
    have ha := hposlt a
    calc _ ≤ ∑ b, ψ g (pos b) := sum_le_sum fun b _ => ind_mono fun h => conn g h
      _ = ∑ p ∈ univ.image pos, ψ g p := (sum_image fun x _ y _ h => hinj h).symm
      _ ≤ ∑ p ∈ range (pos a + (N - 1 - pos a + 1)), ψ g p := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ind_nonneg _
          intro p hp
          obtain ⟨b, -, rfl⟩ := mem_image.1 hp
          have := hposlt b
          rw [mem_range]; omega
      _ = ∑ p ∈ range (pos a), ψ g p + ∑ d ∈ range (N - 1 - pos a + 1), ψ g (pos a + d) := sum_range_add _ _ _
      _ ≤ ∑ d ∈ range (pos a + 1), ind (∀ q < d, (g (μ (pos a - 1 - q))).val ≠ 0) +
          ∑ d ∈ range (N - 1 - pos a + 1), ind (∀ q < d, (g (μ (pos a + q))).val ≠ 0) := by
          refine add_le_add ?_ (sum_le_sum fun d _ => ind_mono fun h q hq => h _ (by omega) (by omega))
          rw [← sum_range_reflect, sum_range_succ']
          refine le_add_of_le_of_nonneg (sum_le_sum fun d hd => ind_mono fun h q hq => ?_) (ind_nonneg _)
          rw [mem_range] at hd
          exact h _ (by omega) (by omega)
      _ = _ := add_comm _ _
  refine (sum_le_sum fun g _ => h1 g).trans ?_
  rw [sum_add_distrib]
  have ha := hposlt a
  have b1 := run_mean hK (fun q => μ (pos a + q)) (N - 1 - pos a) fun q hq q' hq' h => by
    have := μinj _ _ (by omega) (by omega) h; omega
  have b2 := run_mean hK (fun q => μ (pos a - 1 - q)) (pos a) fun q hq q' hq' h => by
    have := μinj _ _ (by omega) (by omega) h; omega
  linarith

/-! ### Operations that work in every order -/

theorem workAll_append : ∀ {rs rs' : List (Row α)} {G : Links α}, WorkAll G (rs ++ rs') → WorkAll G rs
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, workAll_append h.2⟩

theorem workAll_real : ∀ {rs : List (Row α)} {G : Links α}, WorkAll G rs → (∀ r ∈ rs, (r.map cut).Nodup) →
    (∃ T, Full T ∧ Realizes T G) → ∃ T, Full T ∧ Realizes T (performAll G rs)
  | [], _, _, _, h => h
  | r :: rs, G, h, hn, _ => by
    obtain ⟨hc, T, T', hT, hG, hr⟩ := h.1
    have := workAll_real (rs := rs) (G := perform G r) h.2 (fun r h => hn r (List.mem_cons_of_mem _ h))
      ⟨T', hr.full hT, run_realizes hr hT.1 (hn r List.mem_cons_self) hc hG⟩
    exact this

/-- the operations, on the links `G` -/
structure Ops (G : Links α) (ops : List (List (Row α))) (B : ℕ) : Prop where
  real : ∃ T, Full T ∧ Realizes T G
  once : (ops.flatten.flatten.map cut).Nodup
  sub : ∀ v ∈ ops.flatten.flatten, cut v ∈ G
  ne : ∀ r ∈ ops.flatten, r ≠ []
  size : ∀ o ∈ ops, o.flatten.length ≤ B
  order : ∀ ops' : List (List (Row α)), ops'.Perm ops → WorkAll G ops'.flatten

section Ops
variable {G : Links α} {ops : List (List (Row α))} {B : ℕ} (O : Ops G ops B)
include O

/-- the rows of the operations in `W` -/
def rowsOf (ops : List (List (Row α))) (W : Set (Fin ops.length)) : Set (Row α) := {r | ∃ i ∈ W, r ∈ ops[i]}

theorem Ops.row_mem {i : Fin ops.length} {r : Row α} (h : r ∈ ops[i]) : r ∈ ops.flatten :=
  List.mem_flatten.2 ⟨_, List.getElem_mem i.2, h⟩

theorem Ops.cut_in {i : Fin ops.length} {r : Row α} (h : r ∈ ops[i]) {v : Visit α} (hv : v ∈ r) : cut v ∈ G :=
  O.sub v (List.mem_flatten.2 ⟨r, O.row_mem h, hv⟩)

theorem Ops.nd {i : Fin ops.length} {r : Row α} (h : r ∈ ops[i]) : (r.map cut).Nodup :=
  List.Nodup.sublist ((List.sublist_flatten_of_mem (O.row_mem h)).map _) O.once

theorem Ops.len (i : Fin ops.length) : ops[i].length ≤ B :=
  (length_le_flatten fun r hr => O.ne r (O.row_mem hr)).trans (O.size _ (List.getElem_mem i.2))

theorem Ops.end_uniq {i j : Fin ops.length} {k m : ℕ} {r r' : Row α} (h : RowAt ops i k r) (h' : RowAt ops j m r')
    {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r') {e : End α} (he : IsEnd e v) (he' : IsEnd e v') : i = j ∧ k = m :=
  rowAt_unique O.once h h' hv hv' (cut_eq_of_end (.of_real O.real) (O.cut_in h.mem hv) (O.cut_in h'.mem hv') he he')

theorem Ops.end_op {i j : Fin ops.length} {v v' : Visit α} (hv : v ∈ ops[i].flatten) (hv' : v' ∈ ops[j].flatten)
    {e : End α} (he : IsEnd e v) (he' : IsEnd e v') : i = j := by
  obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
  obtain ⟨r', hr', hv'⟩ := List.mem_flatten.1 hv'
  obtain ⟨k, hk⟩ := exists_rowAt hr
  obtain ⟨m, hm⟩ := exists_rowAt hr'
  exact (O.end_uniq hk hm hv hv' he he').1

theorem Ops.st_perform (rs : List (Row α)) (h : ∀ r ∈ rs, r ∈ ops.flatten) : performAll G rs = st G {r | r ∈ rs} := by
  refine performAll_eq (.of_real O.real) rs (fun r hr => ?_) fun r hr => ?_
  · rintro _ ⟨v, hv, rfl⟩; exact O.sub v (List.mem_flatten.2 ⟨r, h r hr, hv⟩)
  · exact List.Nodup.sublist ((List.sublist_flatten_of_mem (h r hr)).map _) O.once

/-- the state after some operations, and the next rows -/
theorem Ops.state (W : Set (Fin ops.length)) : (∃ T, Full T ∧ Realizes T (st G (rowsOf ops W))) ∧
    ∀ i ∉ W, ∀ k r, RowAt ops i k r → Works (st G (rowsOf ops W ∪ {r | ∃ k' < k, RowAt ops i k' r})) r := by
  classical
  let S : List (Fin ops.length) := (List.finRange ops.length).filter fun j => decide (j ∈ W)
  have hS : ∀ j, j ∈ S ↔ j ∈ W := by intro j; simp [S]
  have hSn : S.Nodup := (List.nodup_finRange _).filter _
  have hr : ∀ r, r ∈ (S.map (ops[·])).flatten ↔ r ∈ rowsOf ops W := by
    intro r
    simp only [List.mem_flatten, List.mem_map, rowsOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, (hS j).1 hj, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, (hS j).2 hj, rfl⟩, h⟩
  have hin : ∀ r ∈ (S.map (ops[·])).flatten, r ∈ ops.flatten := fun r h => by
    obtain ⟨i, -, h⟩ := (hr r).1 h; exact O.row_mem h
  constructor
  · have h1 : ∃ R, (S.map (ops[·]) ++ R).Perm ops := by
      obtain ⟨S', hS', hsub⟩ := List.subperm_of_subset hSn (fun x _ => List.mem_finRange x)
      obtain ⟨R, hR⟩ := hsub.exists_perm_append
      replace hR := hR.trans (hS'.append_right R)
      refine ⟨R.map (ops[·]), ?_⟩
      have h2 := (hR.map (ops[·])).symm
      have h3 : (List.finRange ops.length).map (ops[·]) = ops := by apply List.ext_getElem <;> simp
      rw [h3] at h2
      simpa using h2
    obtain ⟨R, hR⟩ := h1
    have h2 := O.order _ hR
    rw [List.flatten_append] at h2
    have h3 := workAll_real (workAll_append h2) (fun r h => by
      obtain ⟨i, -, h⟩ := (hr r).1 h; exact O.nd h) O.real
    rw [O.st_perform _ hin, show {r | r ∈ (S.map (ops[·])).flatten} = rowsOf ops W from Set.ext hr] at h3
    exact h3
  · intro i hi k r hk
    obtain ⟨R, hR⟩ := perm_front ops S i hSn (fun h => hi ((hS i).1 h))
    have h2 := O.order _ hR
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hk
    have e1 : ops[i] = ops[i].take k ++ r :: ops[i].drop (k + 1) := by
      rw [← hget]; simp
    rw [List.flatten_append, List.flatten_cons, e1] at h2
    rw [show (S.map (ops[·])).flatten ++ (ops[i].take k ++ r :: ops[i].drop (k + 1) ++ R.flatten) =
      ((S.map (ops[·])).flatten ++ ops[i].take k) ++ r :: (ops[i].drop (k + 1) ++ R.flatten) by simp] at h2
    have h3 := workAll_mid _ h2
    have ht : ∀ r', r' ∈ ops[i].take k ↔ ∃ k' < k, RowAt ops i k' r' := by
      intro r'
      rw [List.mem_take_iff_getElem]
      constructor
      · rintro ⟨k', h4, rfl⟩; exact ⟨k', by omega, List.getElem?_eq_getElem (by omega)⟩
      · rintro ⟨k', h4, h5⟩
        obtain ⟨h6, h7⟩ := List.getElem?_eq_some_iff.1 h5
        exact ⟨k', by omega, h7⟩
    rw [O.st_perform _ (by
      intro r' h
      rcases List.mem_append.1 h with h | h
      · exact hin r' h
      · exact O.row_mem (List.mem_of_mem_take h))] at h3
    convert h3 using 2
    ext r'
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
    rw [hr, ht]

/-- two operations use a common piece when the operations in `W` are done and the links in `X` are cut -/
def Conn (G : Links α) (ops : List (List (Row α))) (X : Links α) (W : Set (Fin ops.length)) (i i' : Fin ops.length) :
    Prop := ∃ v ∈ ops[i].flatten, ∃ v' ∈ ops[i'].flatten, SamePiece (st G (rowsOf ops W) \ X) v.1.1 v'.1.1

/-- The operations in `good` can be scheduled: `f` are their classes. -/
structure Good (ops : List (List (Row α))) (G X : Links α) {m : ℕ} (f : Fin ops.length → Fin m)
    (good : Set (Fin ops.length)) : Prop where
  cut : ∀ i ∈ good, ∀ r ∈ ops[i], (∀ l ∈ cuts r, l ∉ X) ∧ ∀ l ∈ contacts r, l ∉ X
  apart : ∀ i ∈ good, ∀ i', i' ≠ i → f i' = f i → ¬ Conn G ops X {k | f k < f i} i i'

open Classical in
/-- the rows of tick `t` -/
noncomputable def tick (ops : List (List (Row α))) (B : ℕ) {m : ℕ} (f : Fin ops.length → Fin m)
    (good : Set (Fin ops.length)) (t : ℕ) : List (Row α) :=
  (List.finRange ops.length).filterMap fun i => if i ∈ good ∧ (f i).val = t / B then ops[i][t % B]? else none

omit O in
theorem mem_tick {m : ℕ} {f : Fin ops.length → Fin m} {good : Set (Fin ops.length)} {t : ℕ} {r : Row α} :
    r ∈ tick ops B f good t ↔ ∃ i ∈ good, (f i).val = t / B ∧ RowAt ops i (t % B) r := by
  simp only [tick, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, h⟩
    split_ifs at h with h1
    exact ⟨i, h1.1, h1.2, h⟩
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, by rw [ite_eq_left ⟨h1, h2⟩]; exact h3⟩

omit O in
theorem tick_place {B k m t : ℕ} (hk : k < B) (h : t = m * B + k) : m = t / B ∧ k = t % B := by
  subst h
  constructor
  · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

/-- the cuts of one tick are different -/
theorem Ops.tick_nodup {m : ℕ} {f : Fin ops.length → Fin m} {good : Set (Fin ops.length)} (t : ℕ) :
    ((tick ops B f good t).flatten.map cut).Nodup := by
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatten]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨i, -, -, b⟩ := mem_tick.1 hr
    have := O.nd b.mem
    rwa [List.Nodup, List.pairwise_map] at this
  · unfold tick
    rw [List.pairwise_filterMap]
    refine (List.nodup_finRange ops.length).imp ?_
    intro i j hij r hr r' hr' v hv v' hv' e
    split_ifs at hr with a1
    split_ifs at hr' with a2
    exact hij (rowAt_unique O.once (show RowAt ops i _ r from hr) (show RowAt ops j _ r' from hr') hv hv' e).1

/-- all classes -/
noncomputable def cls (ops : List (List (Row α))) (B : ℕ) {m : ℕ} (f : Fin ops.length → Fin m)
    (good : Set (Fin ops.length)) : List (List (Row α)) := (List.range' 0 (m * B)).map (tick ops B f good)

theorem Ops.mem_cls {m : ℕ} {f : Fin ops.length → Fin m} {good : Set (Fin ops.length)} {r : Row α} :
    r ∈ (cls ops B f good).flatten ↔ ∃ i ∈ good, r ∈ ops[i] := by
  simp only [cls, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, -, rfl⟩, h⟩
    obtain ⟨i, a, -, b⟩ := mem_tick.1 h
    exact ⟨i, a, b.mem⟩
  · rintro ⟨i, hi, h⟩
    obtain ⟨k, hk⟩ := exists_rowAt h
    have hkB : k < B := hk.lt.trans_le (O.len i)
    obtain ⟨c1, c2⟩ := tick_place (m := (f i).val) hkB rfl
    refine ⟨_, ⟨(f i).val * B + k, ?_, rfl⟩, mem_tick.2 ⟨i, hi, c1, c2 ▸ hk⟩⟩
    rw [List.mem_range'_1]
    have := Nat.mul_le_mul_right B (show (f i).val + 1 ≤ m from (f i).2)
    rw [Nat.add_mul] at this
    omega

theorem Ops.cls_once {m : ℕ} {f : Fin ops.length → Fin m} {good : Set (Fin ops.length)} :
    ((cls ops B f good).flatten.flatten.map cut).Nodup := by
  have e : (cls ops B f good).flatten.flatten = ((cls ops B f good).map List.flatten).flatten := by
    rw [List.flatten_flatten]
  rw [e, List.Nodup, List.pairwise_map, List.pairwise_flatten]
  constructor
  · intro L hL
    simp only [cls, List.mem_map] at hL
    obtain ⟨_, ⟨t, -, rfl⟩, rfl⟩ := hL
    have := O.tick_nodup (f := f) (good := good) t
    rwa [List.Nodup, List.pairwise_map] at this
  · unfold cls
    rw [List.pairwise_map, List.pairwise_map]
    refine (List.nodup_range' (n := m * B) (s := 0)).imp ?_
    intro t t' htt v hv v' hv' h
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨r', hr', hv'⟩ := List.mem_flatten.1 hv'
    obtain ⟨i, -, a1, a2⟩ := mem_tick.1 hr
    obtain ⟨j, -, b1, b2⟩ := mem_tick.1 hr'
    obtain ⟨rfl, h2⟩ := rowAt_unique O.once a2 b2 hv hv' h
    exact htt (by rw [← Nat.div_add_mod t B, ← Nat.div_add_mod t' B, ← a1, ← b1, h2])

/-- **The ticks are classes.** -/
theorem Ops.classes (hB : 0 < B) {X : Links α} {m : ℕ} {f : Fin ops.length → Fin m} {good : Set (Fin ops.length)}
    (hg : Good ops G X f good) {G' : Links α} (h1 : G' ⊆ G) (h2 : ∀ l ∈ G', l ∉ X)
    (h3 : ∀ i ∉ good, ∀ r ∈ ops[i], ∀ l ∈ cuts r, l ∉ G') (h4 : ∀ i ∈ good, ∀ r ∈ ops[i], cuts r ⊆ G') :
    Classes G' (cls ops B f good) := by
  unfold cls
  classical
  have hM : Matching G := .of_real O.real
  have hreal : ∃ T, Full T ∧ Realizes T G' := by
    obtain ⟨T, a, b⟩ := O.real; exact ⟨T, a, h1.trans b⟩
  have h0 : st G' {r | ∃ t' < 0, r ∈ tick ops B f good t'} = G' := by
    rw [show {r | ∃ t' < 0, r ∈ tick ops B f good t'} = ∅ by ext; simp]; exact st_empty G'
  have main := classes_build (hM.mono h1) (tick ops B f good) (fun t r hr => by
      obtain ⟨i, a, -, b⟩ := mem_tick.1 hr; exact h4 i a r b.mem) (fun t => ?_) hreal ?_ (m * B) 0 (by rwa [h0])
  · rwa [h0] at main
  · exact O.tick_nodup t
  · intro t ht
    set D := {r | ∃ t' < t, r ∈ tick ops B f good t'} with hD
    have hDm : ∀ r, r ∈ D ↔ ∃ i ∈ good, ∃ k, RowAt ops i k r ∧ (f i).val * B + k < t := by
      intro r
      constructor
      · rintro ⟨t', a1, a2⟩
        obtain ⟨i, b1, b2, b3⟩ := mem_tick.1 a2
        refine ⟨i, b1, _, b3, ?_⟩
        rw [b2, Nat.div_add_mod']; exact a1
      · rintro ⟨i, b1, k, b2, b3⟩
        have hk : k < B := b2.lt.trans_le (O.len i)
        obtain ⟨c1, c2⟩ := tick_place hk rfl
        exact ⟨_, b3, mem_tick.2 ⟨i, b1, c1, c2 ▸ b2⟩⟩
    have key : ∀ i ∈ good, ∀ r, RowAt ops i (t % B) r → (f i).val = t / B →
        ∀ e e' : End α, s(e, e') ∈ st G' D → (∃ v ∈ ops[i].flatten, SamePiece (st G (rowsOf ops {k | f k < f i}) \ X) v.1.1 e.1) →
          s(e, e') ∈ st G (rowsOf ops {k | f k < f i} ∪ {r | ∃ k' < t % B, RowAt ops i k' r}) ∧
          ∃ v ∈ ops[i].flatten, SamePiece (st G (rowsOf ops {k | f k < f i}) \ X) v.1.1 e'.1 := by
      intro i hi r hr hfi e e' hl ⟨v, hv, hs⟩
      have htt : t = (f i).val * B + t % B := by rw [hfi, Nat.div_add_mod']
      -- cuts of an operation of this class are still there
      have there : ∀ j ∈ good, f j = f i → ∀ u ∈ ops[j].flatten, cut u ∈ st G (rowsOf ops {k | f k < f i}) \ X := by
        intro j hj hfj u hu
        obtain ⟨r₁, a1, a2⟩ := List.mem_flatten.1 hu
        refine ⟨.inl ⟨O.cut_in a1 a2, ?_⟩, (hg.cut j hj r₁ a1).1 _ (cut_mem a2)⟩
        rintro r₂ ⟨j', a3, a4⟩ ⟨u', a5, a6⟩
        obtain ⟨k₁, b1⟩ := exists_rowAt a1
        obtain ⟨k₂, b2⟩ := exists_rowAt a4
        obtain rfl := (rowAt_unique O.once b1 b2 a2 a5 a6).1
        exact absurd hfj (ne_of_lt a3)
      rcases hl with ⟨a1, a2⟩ | ⟨r', a1, a2⟩
      · -- a link that is not cut yet
        have early : ∀ r' ∈ rowsOf ops {k | f k < f i}, s(e, e') ∉ cuts r' := by
          rintro r' ⟨j, b1, b2⟩ b3
          by_cases hj : j ∈ good
          · obtain ⟨k, hk⟩ := exists_rowAt b2
            refine a2 r' ((hDm r').2 ⟨j, hj, k, hk, ?_⟩) b3
            have c1 : k < B := hk.lt.trans_le (O.len j)
            have c2 : (f j).val + 1 ≤ (f i).val := b1
            have := Nat.mul_le_mul_right B c2
            rw [Nat.add_mul] at this
            omega
          · exact h3 j hj r' b2 _ b3 a1
        refine ⟨.inl ⟨h1 a1, ?_⟩, v, hv, hs.trans' (.link ⟨.inl ⟨h1 a1, early⟩, h2 _ a1⟩)⟩
        rintro r' (b1 | ⟨k', b1, b2⟩)
        · exact early r' b1
        · exact a2 r' ((hDm r').2 ⟨i, hi, k', b2, by omega⟩)
      · -- a contact
        obtain ⟨j, hj, k, hk, b1⟩ := (hDm r').1 a1
        have hkB : k < B := hk.lt.trans_le (O.len j)
        have hle : (f j).val ≤ (f i).val := by
          by_contra hcon
          have := Nat.mul_le_mul_right B (show (f i).val + 1 ≤ (f j).val by omega)
          rw [Nat.add_mul] at this
          have := Nat.mod_lt t hB
          omega
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · have b2 : r' ∈ rowsOf ops {k | f k < f i} := ⟨j, hlt, hk.mem⟩
          exact ⟨.inr ⟨r', .inl b2, a2⟩, v, hv,
            hs.trans' (.link ⟨.inr ⟨r', b2, a2⟩, (hg.cut j hj r' hk.mem).2 _ a2⟩)⟩
        · have hfj : f j = f i := Fin.ext heq
          obtain ⟨⟨u, c1, c2⟩, u', c3, c4⟩ := contact_ends a2
          have d1 : u ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', hk.mem, c1⟩
          have d2 : u' ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', hk.mem, c3⟩
          have pe : ∀ {u : Visit α} {x : End α}, u ∈ ops[j].flatten → (x = u.1 ∨ x = u.2) →
              SamePiece (st G (rowsOf ops {k | f k < f i}) \ X) u.1.1 x.1 := by
            rintro u x hu (rfl | rfl)
            · exact .refl' _
            · exact .link (there j hj hfj u hu)
          by_cases hij : j = i
          · subst hij
            rw [heq] at b1
            exact ⟨.inr ⟨r', .inr ⟨k, by omega, hk⟩, a2⟩, u', d2, pe d2 c4⟩
          · exact absurd ⟨v, hv, u, d1, hs.trans' (pe d1 c2).symm'⟩ (hg.apart i hi j hij hfj)
    constructor
    · intro r hr
      obtain ⟨i, hi, hfi, hk⟩ := mem_tick.1 hr
      have hcY : cuts r ⊆ st G' D := by
        rintro _ ⟨v, hv, rfl⟩
        refine .inl ⟨h4 i hi r hk.mem (cut_mem hv), ?_⟩
        rintro r' a1 ⟨v', a2, a3⟩
        obtain ⟨j, -, k, a4, a5⟩ := (hDm r').1 a1
        obtain ⟨rfl, rfl⟩ := rowAt_unique O.once hk a4 hv a2 a3
        rw [hfi, Nat.div_add_mod'] at a5
        exact lt_irrefl _ a5
      have hv0 : ∀ v ∈ r, v ∈ ops[i].flatten := fun v hv => List.mem_flatten.2 ⟨r, hk.mem, hv⟩
      refine works_local (fun a => ∃ v ∈ ops[i].flatten,
          SamePiece (st G (rowsOf ops {k | f k < f i}) \ X) v.1.1 a) (fun v hv => ?_) ht hcY
        (key i hi r hk hfi) ((O.state {k | f k < f i}).2 i (fun h => lt_irrefl (f i) h) _ r hk)
      have b1 : ∃ u ∈ ops[i].flatten, SamePiece (st G (rowsOf ops {k | f k < f i}) \ X) u.1.1 v.1.1 :=
        ⟨v, hv0 v hv, .refl' _⟩
      exact ⟨b1, (key i hi r hk hfi v.1 v.2 (hcY (cut_mem hv)) b1).2⟩
    · unfold tick
      rw [List.pairwise_filterMap]
      refine (List.nodup_finRange ops.length).imp ?_
      intro i j hij r hr r' hr'
      split_ifs at hr with a1
      split_ifs at hr' with a2
      rintro ⟨v, hv, v', hv', hs⟩
      have hr0 : RowAt ops i (t % B) r := hr
      have hr0' : RowAt ops j (t % B) r' := hr'
      have hv0 : v ∈ ops[i].flatten := List.mem_flatten.2 ⟨r, hr0.mem, hv⟩
      have hv0' : v' ∈ ops[j].flatten := List.mem_flatten.2 ⟨r', hr0'.mem, hv'⟩
      obtain ⟨u, b1, b2⟩ := (hs.closed (fun a => ∃ v ∈ ops[i].flatten,
        SamePiece (st G (rowsOf ops {k | f k < f i}) \ X) v.1.1 a)
          fun e e' h h' => (key i a1.1 r hr0 a1.2 e e' h h').2).1 ⟨v, hv0, .refl' _⟩
      exact hg.apart i a1.1 j (Ne.symm hij) (Fin.ext (a2.2.trans a1.2.symm)) ⟨u, b1, v', hv0', b2⟩

/-! ### Counting -/

/-- the operations in `good` make almost as many contacts as cuts -/
theorem Ops.contact_card [Fintype α] [DecidableEq α] (good : Set (Fin ops.length)) :
    {l | ∃ i ∈ good, ∃ r ∈ ops[i], l ∈ cuts r}.ncard ≤
      {l | ∃ i ∈ good, ∃ r ∈ ops[i], l ∈ contacts r}.ncard + ops.flatten.length := by
  classical
  have hM := Matching.of_real O.real
  set A1 : Links α := {l | ∃ i ∈ good, ∃ r ∈ ops[i], ∃ v r₁, r = v :: r₁ ∧ l = cut v}
  set A2 : Links α := {l | ∃ i ∈ good, ∃ r ∈ ops[i], ∃ U u v V, r = U ++ u :: v :: V ∧ l = cut v}
  have h1 : {l | ∃ i ∈ good, ∃ r ∈ ops[i], l ∈ cuts r} ⊆ A2 ∪ A1 := by
    rintro _ ⟨i, hi, r, hr, v, hv, rfl⟩
    obtain ⟨U, V, rfl⟩ := List.append_of_mem hv
    rcases List.eq_nil_or_concat U with rfl | ⟨U, u, rfl⟩
    · exact .inr ⟨i, hi, _, hr, v, V, rfl, rfl⟩
    · exact .inl ⟨i, hi, _, hr, U, u, v, V, by simp, rfl⟩
  have h2 : A1.ncard ≤ ops.flatten.length := by
    refine le_trans (card_rel (B := (ops.flatten.toFinset : Set (Row α))) (Finset.finite_toSet _)
      (fun l r => ∃ v r₁, r = v :: r₁ ∧ l = cut v) ?_ ?_) ?_
    · rintro l ⟨i, -, r, hr, h⟩
      exact ⟨r, by simpa using O.row_mem hr, h⟩
    · rintro l l' r - - ⟨v, r₁, rfl, rfl⟩ ⟨v', r₂, h, rfl⟩
      rw [(List.cons.inj h).1]
    · rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _
  have h3 : A2.ncard ≤ {l | ∃ i ∈ good, ∃ r ∈ ops[i], l ∈ contacts r}.ncard := by
    refine card_rel (Set.toFinite _) (fun l m => ∃ v ∈ ops.flatten.flatten, ∃ u ∈ ops.flatten.flatten,
      l = cut v ∧ m = s(u.2, v.1)) ?_ ?_
    · rintro _ ⟨i, hi, r, hr, U, u, v, V, rfl, rfl⟩
      refine ⟨s(u.2, v.1), ⟨i, hi, _, hr, ?_⟩, v, ?_, u, ?_, rfl, rfl⟩
      · induction U with
        | nil => exact List.mem_cons_self
        | cons w U ih =>
          have key : ∀ U : List (Visit α), s(u.2, v.1) ∈ contacts (U ++ u :: v :: V) := by
            intro U
            induction U with
            | nil => exact List.mem_cons_self
            | cons w U ih =>
              cases U with
              | nil => exact List.mem_cons_of_mem _ ih
              | cons w' U => exact List.mem_cons_of_mem _ ih
          exact key _
      · exact List.mem_flatten.2 ⟨_, O.row_mem hr, by simp⟩
      · exact List.mem_flatten.2 ⟨_, O.row_mem hr, by simp⟩
    · rintro l l' m - - ⟨v, hv, u, hu, rfl, rfl⟩ ⟨v', hv', u', hu', rfl, h⟩
      rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h4, h5⟩
      · exact cut_eq_of_end hM (O.sub v hv) (O.sub v' hv') (.inl rfl) (.inl h)
      · -- an input is no output
        exfalso
        have h6 : cut u = cut v' := cut_eq_of_end hM (O.sub u hu) (O.sub v' hv') (.inr rfl) (.inl h4)
        have h7 : u = v' := List.inj_on_of_nodup_map O.once hu hv' h6
        have h8 := cut_ne O.real (O.sub u hu)
        subst h7
        exact h8 (by rw [h4])
  calc _ ≤ (A2 ∪ A1).ncard := Set.ncard_le_ncard h1 (Set.toFinite _)
    _ ≤ A2.ncard + A1.ncard := Set.ncard_union_le _ _
    _ ≤ _ := add_le_add h3 h2

/-- links that belong to a few operations are few -/
theorem Ops.few [Fintype α] [DecidableEq α] (bad : Set (Fin ops.length)) (g : Row α → List (Sym2 (End α)))
    (hg : ∀ o : List (Row α), (o.flatMap g).length ≤ o.flatten.length) :
    {l | ∃ i ∈ bad, ∃ r ∈ ops[i], l ∈ g r}.ncard ≤ bad.ncard * B := by
  classical
  have h1 : {l | ∃ i ∈ bad, ∃ r ∈ ops[i], l ∈ g r} ⊆
      ((bad.toFinite.toFinset.biUnion fun i => (ops[i].flatMap g).toFinset : Finset _) : Set (Sym2 (End α))) := by
    rintro l ⟨i, hi, r, hr, hl⟩
    simp only [coe_biUnion, Set.mem_iUnion]
    exact ⟨i, by simpa using hi, by simpa using ⟨r, hr, hl⟩⟩
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card bad]
  exact card_biUnion_le_card_mul _ _ _ fun i _ =>
    (List.toFinset_card_le _).trans ((hg _).trans (O.size _ (List.getElem_mem i.2)))

theorem Ops.count [Fintype α] [DecidableEq α] {P : Stack α} (hP : Full P) (hG : G ⊆ links P) (h0 : ∀ o ∈ ops, o ≠ []) :
    ops.length ≤ Fintype.card α := by
  refine le_trans ?_ (links_card hP)
  have := card_rel (A := (Set.univ : Set (Fin ops.length))) (B := links P) (Set.toFinite _)
    (fun i l => ∃ v ∈ ops[i].flatten, l = cut v) (fun i _ => by
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (h0 _ (List.getElem_mem i.2))
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (O.ne r (O.row_mem hr))
      exact ⟨_, hG (O.cut_in hr hv), v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩) (by
      rintro i j l - - ⟨v, hv, rfl⟩ ⟨v', hv', h⟩
      refine O.end_op hv hv' (e := v.1) (.inl rfl) ?_
      have : v = v' := List.inj_on_of_nodup_map O.once (by
          obtain ⟨r, a, b⟩ := List.mem_flatten.1 hv; exact List.mem_flatten.2 ⟨r, O.row_mem a, b⟩) (by
          obtain ⟨r, a, b⟩ := List.mem_flatten.1 hv'; exact List.mem_flatten.2 ⟨r, O.row_mem a, b⟩) h
      exact .inl (by rw [this]))
  simpa [Set.ncard_univ] using this

/-- the mean number of operations that meet a given one -/
theorem Ops.conn_mean [Fintype α] [DecidableEq α] {K : ℕ} (hK : 0 < K) (W : Set (Fin ops.length)) (i : Fin ops.length) :
    ∑ g : Sym2 (End α) → Fin K, ∑ i', ind (i' ≠ i ∧ Conn G ops {l | (g l).val = 0} W i i') ≤
      (4 * B * K : ℚ) * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  obtain ⟨T, hT, hR⟩ := (O.state W).1
  set Y := st G (rowsOf ops W)
  have h1 : ∀ g : Sym2 (End α) → Fin K, ∑ i', ind (i' ≠ i ∧ Conn G ops {l | (g l).val = 0} W i i') ≤
      ∑ v ∈ ops[i].flatten.toFinset, 2 * ∑ b, ind (SamePiece (Y \ {l | (g l).val = 0}) v.1.1 b) := by
    intro g
    have a1 : ∀ i', ind (i' ≠ i ∧ Conn G ops {l | (g l).val = 0} W i i') ≤ ∑ v ∈ ops[i].flatten.toFinset,
        ∑ b, ∑ σ : Bool, ind (SamePiece (Y \ {l | (g l).val = 0}) v.1.1 b ∧ ∃ v' ∈ ops[i'].flatten, v'.1 = (b, σ)) := by
      intro i'
      refine le_trans (ind_mono ?_) ((ind_ex ops[i].flatten.toFinset fun v => ∃ b ∈ univ, ∃ σ ∈ (univ : Finset Bool),
        SamePiece (Y \ {l | (g l).val = 0}) v.1.1 b ∧ ∃ v' ∈ ops[i'].flatten, v'.1 = (b, σ)).trans
        (sum_le_sum fun v _ => (ind_ex univ _).trans (sum_le_sum fun b _ => ind_ex univ _)))
      rintro ⟨-, v, hv, v', hv', h⟩
      exact ⟨v, List.mem_toFinset.2 hv, v'.1.1, mem_univ _, v'.1.2, mem_univ _, h, v', hv', rfl⟩
    refine (sum_le_sum fun i' _ => a1 i').trans ?_
    rw [sum_comm]
    refine sum_le_sum fun v _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [sum_comm]
    have a2 : ∀ σ : Bool, ∑ i' : Fin ops.length, ind (SamePiece (Y \ {l | (g l).val = 0}) v.1.1 b ∧
        ∃ v' ∈ ops[i'].flatten, v'.1 = (b, σ)) ≤ ind (SamePiece (Y \ {l | (g l).val = 0}) v.1.1 b) := by
      intro σ
      by_cases h2 : ∃ i' : Fin ops.length, ∃ v' ∈ ops[i'].flatten, v'.1 = (b, σ)
      · obtain ⟨j, v', hv', e⟩ := h2
        rw [sum_eq_single_of_mem j (mem_univ _)]
        · exact ind_mono And.left
        · intro i' _ hne
          refine ind_neg ?_
          rintro ⟨-, v'', hv'', e'⟩
          exact hne (O.end_op hv'' hv' (e := (b, σ)) (.inl e'.symm) (.inl e.symm))
      · rw [sum_eq_zero fun i' _ => ind_neg fun h => h2 ⟨i', h.2⟩]; exact ind_nonneg _
    refine (sum_le_sum fun σ _ => a2 σ).trans ?_
    simp
  refine (sum_le_sum fun g _ => h1 g).trans ?_
  rw [sum_comm]
  have h2 : ∀ v ∈ ops[i].flatten.toFinset, ∑ g : Sym2 (End α) → Fin K,
      2 * ∑ b, ind (SamePiece (Y \ {l | (g l).val = 0}) v.1.1 b) ≤
      2 * (2 * K * Fintype.card (Sym2 (End α) → Fin K)) := by
    intro v _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (reach_mean hT hR hK v.1.1) (by norm_num)
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h3 : (ops[i].flatten.toFinset.card : ℚ) ≤ B := by
    exact_mod_cast (List.toFinset_card_le _).trans (O.size _ (List.getElem_mem i.2))
  have := mul_le_mul_of_nonneg_right h3 (show (0 : ℚ) ≤ 2 * (2 * K * Fintype.card (Sym2 (End α) → Fin K)) by positivity)
  refine this.trans (le_of_eq ?_)
  ring

end Ops

/-- **Most operations can be scheduled.** -/
theorem exists_good (B : ℕ) (ε : ℚ) (hε : 0 < ε) : ∃ m : ℕ, ∀ (α : Type) [Fintype α] [DecidableEq α] (P : Stack α)
    (G : Links α) (ops : List (List (Row α))), Full P → G ⊆ links P → Ops G ops B → (∀ o ∈ ops, o ≠ []) →
    ∃ (X : Links α) (f : Fin ops.length → Fin m) (good : Set (Fin ops.length)), Good ops G X f good ∧
      ((goodᶜ.ncard : ℚ) + (G ∩ X).ncard) ≤ ε * Fintype.card α := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * (2 * B + 1) / ε)
  have hK0 : (0 : ℚ) < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨q, hq⟩ := exists_nat_gt (3 / ε)
  have hq0 : (0 : ℚ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨m₁, hm⟩ := exists_nat_gt (3 * (q * (4 * B * K)) / ε)
  have hm0 : (0 : ℚ) < m₁ := lt_of_le_of_lt (by positivity) hm
  refine ⟨q * m₁ + m₁, fun α _ _ P G ops hP hG O h0 => ?_⟩
  set n := Fintype.card α
  obtain ⟨f, g, h⟩ := exists_colour (m₀ := q * m₁) (m₁ := m₁) (K := K) (by exact_mod_cast hK0) (by exact_mod_cast hm0)
    (2 * B) n (4 * B * K) (by positivity)
    (fun i : Fin ops.length => ((ops[i].flatten.map cut) ++ ops[i].flatMap contacts).toFinset) (fun i => by
      have h1 := O.size _ (List.getElem_mem i.2)
      have h2 := flatMap_contacts_length ops[i]
      have h3 := List.toFinset_card_le ((ops[i].flatten.map cut) ++ ops[i].flatMap contacts)
      rw [List.length_append, List.length_map] at h3
      have h4 : ops[i].flatten.length ≤ B := h1
      exact_mod_cast (by omega : _ ≤ 2 * B)) G.toFinite.toFinset (by
      rw [← Set.ncard_eq_toFinset_card]
      exact_mod_cast (Set.ncard_le_ncard hG (Set.toFinite _)).trans (links_card hP)) (by
      rw [Fintype.card_fin]; exact_mod_cast O.count hP hG h0) (by positivity)
    (fun W g i i' => Conn G ops {l | (g l).val = 0} W i i') (fun W i => O.conn_mean (by exact_mod_cast hK0) W i)
  set bd : Set (Fin ops.length) := {i | Bad (q * m₁)
    (fun i : Fin ops.length => ((ops[i].flatten.map cut) ++ ops[i].flatMap contacts).toFinset)
    (fun W g i i' => Conn G ops {l | (g l).val = 0} W i i') f g i} with hbd
  refine ⟨{l | (g l).val = 0}, f, bdᶜ, ⟨fun i hi r hr => ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ hl
    refine hi (.inr (.inl ⟨cut v, ?_, hl⟩))
    rw [List.mem_toFinset, List.mem_append]
    exact .inl (List.mem_map_of_mem (List.mem_flatten.2 ⟨r, hr, hv⟩))
  · intro l h1 hl
    refine hi (.inr (.inl ⟨l, ?_, hl⟩))
    rw [List.mem_toFinset, List.mem_append]
    exact .inr (List.mem_flatMap.2 ⟨r, hr, h1⟩)
  · exact fun i hi i' h1 h2 h3 => hi (.inr (.inr ⟨i', h1, h2, h3⟩))
  · have e2 : G ∩ {l | (g l).val = 0} = {l | l ∈ G.toFinite.toFinset ∧ (g l).val = 0} := by ext; simp
    rw [compl_compl, e2]
    refine h.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have t1 : (m₁ : ℚ) / ((q * m₁ : ℕ) + m₁) ≤ ε / 3 := by
      push_cast
      rw [show (q : ℚ) * m₁ + m₁ = (q + 1) * m₁ by ring, div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hq
      nlinarith
    have t2 : (2 * (B : ℚ) + 1) / K ≤ ε / 3 := by
      rw [div_le_iff₀ hK0]; rw [div_lt_iff₀ hε] at hK; linarith
    have t3 : ((q * m₁ : ℕ) : ℚ) * (4 * B * K) / m₁ ^ 2 ≤ ε / 3 := by
      push_cast
      rw [show (q : ℚ) * m₁ * (4 * B * K) / m₁ ^ 2 = q * (4 * B * K) / m₁ by field_simp, div_le_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm; linarith
    linarith

end Pancake.FT.Restart
