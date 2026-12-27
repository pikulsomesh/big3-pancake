import PancakeBounds.ScatterGlue
import PancakeBounds.ScatterFree
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The layout for glued pairs

`T` is a stack in which `r ∈ S` lies under `r - 1` or `r + 1`. The points of `S` are far apart. `glue_layout`: the value of the gaps of `S` is a gain.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT.Lay Finset Equiv

/-! ### The pattern in a gap -/

theorem count_two (m : ℕ) : ((range m).filter fun t => t % 3 = 2).card = m / 3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [range_add_one, filter_insert]; split_ifs with h <;> [rw [card_insert_of_notMem (by simp), ih]; rw [ih]] <;> omega
theorem count_zero (m : ℕ) : ((range m).filter fun t => t % 3 = 0).card = (m + 2) / 3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [range_add_one, filter_insert]; split_ifs with h <;> [rw [card_insert_of_notMem (by simp), ih]; rw [ih]] <;> omega

/-- the pancakes that stay single, and the first pancakes of the pairs, by their place in the gap -/
def xs (t u : ℕ) : Prop := u = 2 ∨ (t % 3 = 2 ∧ 4 ≤ u)
def es (t u : ℕ) : Prop := t % 3 = 0 ∧ 4 ≤ u
instance (t u : ℕ) : Decidable (xs t u) := by unfold xs; infer_instance
instance (t u : ℕ) : Decidable (es t u) := by unfold es; infer_instance

theorem count_xs {g : ℕ} (hg : 4 ≤ g) : ((range g).filter fun t => t ≠ 0 ∧ xs t (g - t)).card = g / 3 := by
  have h : (range g).filter (fun t => t ≠ 0 ∧ xs t (g - t)) = insert (g - 2) ((range (g - 3)).filter fun t => t % 3 = 2) := by
    ext t; simp only [mem_filter, mem_range, mem_insert]; unfold xs; constructor <;> intro h <;> omega
  rw [h, card_insert_of_notMem (by simp only [mem_filter, mem_range]; omega), count_two]; omega
theorem count_es {g : ℕ} (hg : 4 ≤ g) : ((range g).filter fun t => t ≠ 0 ∧ es t (g - t)).card + 1 = (g - 1) / 3 := by
  have h : insert 0 ((range g).filter fun t => t ≠ 0 ∧ es t (g - t)) = ((range (g - 3)).filter fun t => t % 3 = 0) := by
    ext t; simp only [mem_filter, mem_range, mem_insert]; unfold es; constructor <;> intro h <;> omega
  rw [← card_insert_of_notMem (a := 0) (by simp), h, count_zero]; omega

/-! ### Distances and steps -/
section
variable {α : Type} {q : Perm α} {S : Set α}

theorem up_step [Finite α] (h : Tr q) (hS : S.Nonempty) (a : α) [Decidable (q a ∈ S)] : up q S a = if q a ∈ S then 1 else up q S (q a) + 1 := by
  split_ifs with h1
  · exact up_eq le_rfl (by simpa using h1) fun v h2 h3 => by omega
  · have h2 := up_spec h hS (q a)
    refine up_eq (by omega) (by rw [pow_succ, Perm.mul_apply]; exact h2.2) fun v h3 h4 => ?_
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' h3
    rw [pow_succ, Perm.mul_apply]
    rcases Nat.eq_zero_or_pos v with rfl | h5
    · simpa using h1
    · exact up_min h5 (by omega)

/-- the distances inside a gap -/
theorem in_gap [Finite α] (h : Tr q) (hS : S.Nonempty) {r : α} (hr : r ∈ S) {t : ℕ} (ht : t < up q S r) (h0 : t ≠ 0) :
    (q ^ t) r ∉ S ∧ up q⁻¹ S ((q ^ t) r) = t ∧ up q S ((q ^ t) r) = up q S r - t := by
  have h1 : (q ^ t) r ∉ S := up_min (by omega) ht
  have e : ∀ v ≤ t, (q⁻¹ ^ v) ((q ^ t) r) = (q ^ (t - v)) r := by
    intro v hv
    rw [inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← pow_add]; congr 2; omega
  have h2 : up q⁻¹ S ((q ^ t) r) = t := up_eq (by omega) (by rw [e t le_rfl]; simpa using hr) fun v h3 h4 => by
    rw [e v h4.le]; exact up_min (by omega) (by omega)
  refine ⟨h1, h2, ?_⟩
  have h3 := up_pred h hS h1
  rw [h2, e t le_rfl] at h3
  simp at h3; omega
end

/-! ### The circle `Fin n` -/
section
variable {n : ℕ}

theorem rot_val {a : Fin n} (h : a.val + 1 < n) : (finRotate n a).val = a.val + 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact coe_finRotate_of_ne_last (by intro e; rw [e] at h; simp at h)

theorem rot_tr : Tr (finRotate n) := by
  intro a b
  have hn : 0 < n := a.pos
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 : ∀ k : ℕ, ∀ hk : k < n + 1, (finRotate (n + 1) ^ k) 0 = ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [pow_succ', Perm.mul_apply, ih (by omega)]; exact Fin.ext (rot_val (by simpa using hk))
  have h1 : (finRotate (n + 1)) (Fin.last n) = 0 := finRotate_last
  refine ⟨b.val + (n - a.val + 1), ?_⟩
  have h2 : (finRotate (n + 1) ^ (n - a.val + 1)) a = 0 := by
    have : (finRotate (n + 1) ^ (n - a.val)) a = Fin.last n := by
      have h3 := h0 a.val a.2
      rw [show a = (finRotate (n + 1) ^ a.val) 0 from h3.symm, ← Perm.mul_apply, ← pow_add]
      have := a.2
      have e : ((finRotate (n + 1) ^ a.val) 0 : Fin (n + 1)).val = a.val := by rw [h3]
      rw [e, show n - a.val + a.val = n by omega, h0 n (by omega)]; rfl
    rw [pow_succ', Perm.mul_apply, this, h1]
  rw [pow_add, Perm.mul_apply, h2, h0 _ b.2]

theorem below_sorted {a b : Fin n} : Below (sorted n) a b ↔ b.val = a.val + 1 := by
  have e : (sorted n).map Prod.fst = List.finRange n := by simp [sorted, Function.comp_def]
  constructor
  · rintro ⟨A, B, h⟩
    rw [e] at h
    have h1 : A.length + 1 < n := by have := congrArg List.length h; simp at this; omega
    have h2 : (List.finRange n)[A.length]? = some a := by rw [h]; simp
    have h3 : (List.finRange n)[A.length + 1]? = some b := by rw [h]; simp
    rw [List.getElem?_eq_getElem (by simp; omega)] at h2 h3
    simp at h2 h3; rw [← h2, ← h3]
  · intro h
    have h1 := b.2
    refine ⟨(List.finRange n).take a.val, (List.finRange n).drop (a.val + 2), ?_⟩
    rw [e]
    conv_lhs => rw [← List.take_append_drop a.val (List.finRange n)]
    rw [List.drop_eq_getElem_cons (by simp), List.drop_eq_getElem_cons (by simp; omega)]
    simp; exact Fin.ext h.symm
end

/-! ### The layout -/

/-- `r` lies under `r + 1` or under `r - 1` in `T` -/
structure Glue {n : ℕ} (T : Stack (Fin n)) (S : Finset (Fin n)) (σ : Fin n → Bool) : Prop where
  full : Full T
  pos : ∀ x ∈ T, x.2 = true
  low : ∀ r ∈ S, 3 ≤ r.val ∧ r.val + 3 < n
  gap : ∀ r ∈ S, 5 ≤ up (finRotate n) S r
  link : ∀ r ∈ S, Below T ((finRotate n ^ sg (σ r)) r) r

section
variable {n : ℕ} {T : Stack (Fin n)} {S : Finset (Fin n)} {σ : Fin n → Bool}

/-- the pancake above `r` -/
def wt (σ : Fin n → Bool) (r : Fin n) : Fin n := (finRotate n ^ sg (σ r)) r

theorem Glue.wt_val (H : Glue T S σ) {r : Fin n} (hr : r ∈ S) : (wt σ r).val + 1 = if σ r then r.val + 2 else r.val := by
  have h1 := H.low r hr
  unfold wt sg
  split_ifs with h
  · rw [zpow_one, rot_val (by omega)]
  · have h2 : (finRotate n) ⟨r.val - 1, by omega⟩ = r := Fin.ext (by rw [rot_val] <;> simp <;> omega)
    rw [zpow_neg, zpow_one, show (finRotate n)⁻¹ r = ⟨r.val - 1, by omega⟩ by rw [Perm.inv_eq_iff_eq, h2]]
    simp; omega

/-- neighbours: how the distances change -/
theorem Glue.fwd (H : Glue T S σ) (hS : S.Nonempty) {a b : Fin n} (h : b.val = a.val + 1) :
    up (finRotate n) S a = (if b ∈ S then 1 else up (finRotate n) S b + 1) ∧
    up (finRotate n)⁻¹ S b = (if a ∈ S then 1 else up (finRotate n)⁻¹ S a + 1) := by
  have e : finRotate n a = b := Fin.ext (by rw [rot_val (by omega), h])
  have e' : (finRotate n)⁻¹ b = a := by rw [Perm.inv_eq_iff_eq, e]
  have h1 := up_step (rot_tr (n := n)) (S := (S : Set (Fin n))) hS a
  have h2 := up_step (rot_tr (n := n)).inv (S := (S : Set (Fin n))) hS b
  simp only [e, mem_coe] at h1; simp only [e', mem_coe] at h2
  exact ⟨h1, h2⟩

noncomputable abbrev U (S : Finset (Fin n)) (a : Fin n) : ℕ := up (finRotate n) S a
noncomputable abbrev V (S : Finset (Fin n)) (a : Fin n) : ℕ := up (finRotate n)⁻¹ S a

theorem Glue.sum5 (H : Glue T S σ) (hS : S.Nonempty) {a : Fin n} (ha : a ∉ S) : 5 ≤ V S a + U S a ∧ 1 ≤ V S a ∧ 1 ≤ U S a := by
  have h1 := up_pred (rot_tr (n := n)) (S := (S : Set (Fin n))) hS (by simpa using ha)
  have h2 := up_spec (rot_tr (n := n)).inv (S := (S : Set (Fin n))) hS a
  have h3 := H.gap _ h2.2
  rw [h1] at h3
  exact ⟨h3, h2.1, (up_spec (rot_tr (n := n)) (S := (S : Set (Fin n))) hS a).1⟩

theorem Glue.uS (H : Glue T S σ) (hS : S.Nonempty) {a : Fin n} (ha : a ∈ S) : 5 ≤ V S a ∧ 5 ≤ U S a := by
  refine ⟨?_, H.gap a ha⟩
  have h2 := up_spec (rot_tr (n := n)).inv (S := (S : Set (Fin n))) hS a
  by_contra h
  have h3 := H.gap _ h2.2
  exact up_min (S := (S : Set (Fin n))) (q := finRotate n) h2.1 (lt_of_lt_of_le (not_le.1 h) h3) (by rw [pow_sub_apply le_rfl]; simpa using ha)

/-- the places of the pancakes that are glued to others -/
theorem Glue.mem_w (H : Glue T S σ) (hS : S.Nonempty) {a : Fin n} : a ∈ S.image (wt σ) ↔
    a ∉ S ∧ ((U S a = 1 ∧ ∃ r ∈ S, σ r = false ∧ r.val = a.val + 1) ∨ (V S a = 1 ∧ ∃ r ∈ S, σ r = true ∧ a.val = r.val + 1)) := by
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := mem_image.1 h
    have h1 := H.wt_val hr
    have h2 := H.uS hS hr
    cases h3 : σ r <;> simp only [h3] at h1
    · have h4 := H.fwd hS (a := wt σ r) (b := r) (by simp at h1; omega)
      rw [ite_eq_left hr] at h4
      refine ⟨fun h5 => ?_, .inl ⟨h4.1, r, hr, h3, by simp at h1; omega⟩⟩
      rw [ite_eq_left h5] at h4; have := h4.2; unfold V at h2; omega
    · have h4 := H.fwd hS (a := r) (b := wt σ r) (by simp at h1; omega)
      rw [ite_eq_left hr] at h4
      refine ⟨fun h5 => ?_, .inr ⟨h4.2, r, hr, h3, by simp at h1; omega⟩⟩
      rw [ite_eq_left h5] at h4; have := h4.1; unfold U at h2; omega
  · rintro ⟨-, ⟨-, r, hr, h1, h2⟩ | ⟨-, r, hr, h1, h2⟩⟩ <;> refine mem_image.2 ⟨r, hr, Fin.ext ?_⟩ <;>
      have h3 := H.wt_val hr <;> simp [h1] at h3 <;> omega

theorem Glue.wS (H : Glue T S σ) (hS : S.Nonempty) : ∀ r ∈ S, wt σ r ∉ S := fun r hr =>
  ((H.mem_w hS).1 (mem_image_of_mem _ hr)).1

theorem Glue.winj (H : Glue T S σ) (hS : S.Nonempty) : ∀ r ∈ S, ∀ r' ∈ S, wt σ r = wt σ r' → r = r' := by
  intro r hr r' hr' e
  have h1 := H.wt_val hr
  have h2 := H.wt_val hr'
  have h3 := H.wS hS r hr
  have h4 := H.sum5 hS h3
  rw [e] at h1
  -- otherwise the pancake lies between two points of `S`
  have key : ∀ r ∈ S, ∀ r' ∈ S, σ r = true → σ r' = false → wt σ r = wt σ r' → False := by
    intro r hr r' hr' a1 a2 e
    have h1 := H.wt_val hr
    have h2 := H.wt_val hr'
    simp [a1] at h1; simp [a2] at h2
    have h4 := H.sum5 hS (H.wS hS r hr)
    have h5 := (H.fwd hS (a := r) (b := wt σ r) (by omega)).2
    have h6 := (H.fwd hS (a := wt σ r) (b := r') (by rw [e]; omega)).1
    rw [ite_eq_left hr] at h5; rw [ite_eq_left hr'] at h6
    unfold U V at h4; omega
  cases a1 : σ r <;> cases a2 : σ r'
  · simp [a1] at h1; simp [a2] at h2; exact Fin.ext (by omega)
  · exact (key r' hr' r hr a2 a1 e.symm).elim
  · exact (key r hr r' hr' a1 a2 e).elim
  · simp [a1] at h1; simp [a2] at h2; exact Fin.ext (by omega)


/-! ### The glued stacks -/

theorem lay_T (H : Glue T S σ) (hS : S.Nonempty) : (flat (Yb S (wt σ)) (cs S (wt σ) (fun _ => true) (T.map Prod.fst))).map Prod.fst = T.map Prod.fst := by
  rw [flat_cs]
  refine contract _ (H.wS hS) (H.winj hS) _ _ le_rfl H.full.1 fun r hr _ => ?_
  obtain ⟨A, B, h⟩ := H.link r hr
  exact ⟨A, B, by rw [h]; simp [blk, hr, wt]⟩

theorem lay_T' (H : Glue T S σ) (hS : S.Nonempty) : flat (Yb S (wt σ)) (cs S (wt σ) (fun _ => true) (T.map Prod.fst)) = T := by
  have h1 : ∀ x ∈ flat (Yb S (wt σ)) (cs S (wt σ) (fun _ => true) (T.map Prod.fst)), x.2 = true := by
    intro x hx
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
    rw [(cs_mem.1 hy).2] at hx
    unfold sgn Yb at hx
    split_ifs at hx <;> (try simp at hx) <;> aesop
  have key : ∀ L : Stack (Fin n), (∀ x ∈ L, x.2 = true) → L = (L.map Prod.fst).map fun a => (a, true) := by
    intro L h
    rw [List.map_map]; conv_lhs => rw [← List.map_id L]
    exact List.map_congr_left fun x hx => Prod.ext rfl (h x hx)
  rw [key _ h1, lay_T H hS, ← key _ H.pos]

theorem lay_Q (H : Glue T S σ) (hS : S.Nonempty) : (flat (Yb S (wt σ)) (cs S (wt σ) (fun r => !σ r) (List.finRange n))).map Prod.fst =
    (sorted n).map Prod.fst := by
  have e : (sorted n).map Prod.fst = List.finRange n := by simp [sorted, Function.comp_def]
  rw [flat_cs, e]
  refine contract _ (H.wS hS) (H.winj hS) _ _ le_rfl (List.nodup_finRange n) fun r hr _ => ?_
  have h1 := H.wt_val hr
  cases h2 : σ r <;> simp [h2] at h1
  · obtain ⟨A, B, h⟩ := below_sorted.2 (show r.val = (wt σ r).val + 1 by omega)
    exact ⟨A, B, by rw [← e, h]; simp [blk, hr, h2]⟩
  · obtain ⟨A, B, h⟩ := below_sorted.2 (show (wt σ r).val = r.val + 1 by omega)
    exact ⟨A, B, by rw [← e, h]; simp [blk, hr, h2]⟩

noncomputable def LX (S : Finset (Fin n)) (σ : Fin n → Bool) : Finset (Bt S (wt σ)) := univ.filter fun a => a.1 ∉ S ∧ xs (V S a.1) (U S a.1)
/-- the pairs: at a block, or in a gap -/
def IsE (S : Finset (Fin n)) (σ : Fin n → Bool) (a b : Fin n) : Prop :=
  b.val = a.val + 1 ∧ ((a ∈ S ∧ σ a = false) ∨ (b ∈ S ∧ σ b = true) ∨ (a ∉ S ∧ es (V S a) (U S a)))
open Classical in
noncomputable def LE (S : Finset (Fin n)) (σ : Fin n → Bool) : Finset (Bt S (wt σ) × Bt S (wt σ)) := univ.filter fun e => IsE S σ e.1.1 e.2.1

/-- what is known at a pair -/
theorem Glue.pair (H : Glue T S σ) (hS : S.Nonempty) {a b : Fin n} (h : IsE S σ a b) :
    (a ∈ S ∧ σ a = false ∧ b ∉ S ∧ V S b = 1 ∧ 4 ≤ U S b) ∨ (a ∉ S ∧ U S a = 1 ∧ 4 ≤ V S a ∧ b ∈ S ∧ σ b = true) ∨
    (a ∉ S ∧ b ∉ S ∧ V S a % 3 = 0 ∧ 4 ≤ U S a ∧ V S b % 3 = 1 ∧ 4 ≤ V S b ∧ 3 ≤ U S b) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨f1, f2⟩ := H.fwd hS h1
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [ite_eq_left h2] at f2
    have h4 := H.uS hS h2
    have h5 : b ∉ S := fun h5 => by have := (H.uS hS h5).1; unfold V at this; omega
    have := H.sum5 hS h5
    exact .inl ⟨h2, h3, h5, f2, by unfold V at this; omega⟩
  · rw [ite_eq_left h2] at f1
    have h4 := H.uS hS h2
    have h5 : a ∉ S := fun h5 => by have := (H.uS hS h5).2; unfold U at this; omega
    have := H.sum5 hS h5
    exact .inr (.inl ⟨h5, f1, by unfold U at this; omega, h2, h3⟩)
  · have h5 : b ∉ S := fun h5 => by rw [ite_eq_left h5] at f1; have := h3.2; unfold U at this; omega
    rw [ite_eq_right h5] at f1; rw [ite_eq_right h2] at f2
    have := H.sum5 hS h2
    obtain ⟨h3, h4⟩ := h3
    unfold U V at *
    exact .inr (.inr ⟨h2, h5, h3, h4, by omega, by omega, by omega⟩)

theorem hd_free {s : Fin n → Bool} {w : Fin n → Fin n} {a : Fin n} (h : a ∉ S) : hd S w s a = a := by unfold hd; simp [h]
theorem lt_free {s : Fin n → Bool} {w : Fin n → Fin n} {a : Fin n} (h : a ∉ S) : lt S w s a = a := by unfold lt; simp [h]

theorem glue_lay (H : Glue T S σ) (hS : S.Nonempty) : Layout {b : Bt S (wt σ) | b.1 ∈ S} (cs S (wt σ) (fun _ => true) (T.map Prod.fst))
    (cs S (wt σ) (fun r => !σ r) (List.finRange n)) (LX S σ) (LE S σ) := by
  classical
  have hx : ∀ x ∈ LX S σ, x.1 ∉ S ∧ xs (V S x.1) (U S x.1) := fun x h => (mem_filter.1 h).2
  have he : ∀ e ∈ LE S σ, IsE S σ e.1.1 e.2.1 := fun x h => (mem_filter.1 h).2
  refine ⟨fun x h => (hx x h).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h y h' hb
    obtain ⟨h1, h2⟩ := hx x h
    obtain ⟨h3, h4⟩ := hx y h'
    have h5 := below_cs (lay_Q H hS) hb
    rw [lt_free h1, hd_free h3, below_sorted] at h5
    obtain ⟨f1, f2⟩ := H.fwd hS h5
    rw [ite_eq_right h3] at f1; rw [ite_eq_right h1] at f2
    unfold xs U V at *; omega
  · intro e h
    have h1 := he e h
    have h3 : lt S (wt σ) (fun r => !σ r) e.1.1 = e.1.1 ∧ hd S (wt σ) (fun r => !σ r) e.2.1 = e.2.1 := by
      rcases H.pair hS h1 with ⟨a1, a2, a3, -⟩ | ⟨a1, -, -, a2, a3⟩ | ⟨a1, a2, -⟩
      · exact ⟨by unfold lt; simp [a2], hd_free a3⟩
      · exact ⟨lt_free a1, by unfold hd; simp [a3]⟩
      · exact ⟨lt_free a1, hd_free a2⟩
    refine cs_below (lay_Q H hS) (sorted_full n) (fun a => List.mem_finRange a) (by rw [h3.1, h3.2]; exact below_sorted.2 h1.1) fun b' h4 => ?_
    rw [h3.2] at h4
    unfold hd at h4
    split_ifs at h4 with h5
    · exact absurd (h4 ▸ mem_image_of_mem _ h5.1) e.2.2
    · exact Subtype.ext h4
  · intro e h
    have h1 := H.pair hS (he e h)
    constructor <;> intro h2 <;> obtain ⟨h3, h4⟩ := hx _ h2
    · unfold xs at h4
      rcases h1 with h1 | h1 | h1
      · exact h3 h1.1
      · omega
      · omega
    · unfold xs at h4
      rcases h1 with h1 | h1 | h1
      · omega
      · exact h3 h1.2.2.2.1
      · omega
  · intro e h f h' h2
    have h1 := H.pair hS (he e h)
    have h3 := H.pair hS (he f h')
    rw [h2] at h1
    rcases h1 with ⟨-, -, a1, a2, a3⟩ | ⟨-, -, -, a1, a2⟩ | ⟨-, a1, -, -, a2, a3, a4⟩ <;>
      rcases h3 with ⟨b1, b2, -⟩ | ⟨b1, b2, b3, -⟩ | ⟨b1, -, b2, b3, -⟩ <;>
      first | exact b1 a1 | exact a1 b1 | omega | (rw [a2] at b2; exact absurd b2 (by decide))
  · intro e h h2
    rcases H.pair hS (he e h) with a | a | a
    · refine ⟨true, cs_mem.2 ⟨H.full.2 _, rfl⟩, cs_mem.2 ⟨List.mem_finRange _, ?_⟩⟩
      show true = !σ e.1.1; rw [a.2.1]; rfl
    · exact absurd h2 a.1
    · exact absurd h2 a.1
  · intro e h h2
    rcases H.pair hS (he e h) with a | a | a
    · exact absurd h2 a.2.2.1
    · refine ⟨true, cs_mem.2 ⟨H.full.2 _, rfl⟩, cs_mem.2 ⟨List.mem_finRange _, ?_⟩⟩
      show (!true) = !σ e.2.1; rw [a.2.2.2.2]
    · exact absurd h2 a.2.1

/-- the bad pairs -/
def BadAt (T : Stack (Fin n)) (r : Fin n) : Prop := ∃ a b : Fin n, a.val + 2 = r.val ∧ b.val = r.val + 1 ∧ Below T a b

theorem glue_bad (H : Glue T S σ) (hS : S.Nonempty) : (badQuartets {b : Bt S (wt σ) | b.1 ∈ S} (cs S (wt σ) (fun _ => true) (T.map Prod.fst))
    (cs S (wt σ) (fun r => !σ r) (List.finRange n)) (LX S σ) (LE S σ)).ncard ≤ {r | r ∈ S ∧ BadAt T r}.ncard := by
  classical
  have hx : ∀ x ∈ LX S σ, x.1 ∉ S ∧ xs (V S x.1) (U S x.1) := fun x h => (mem_filter.1 h).2
  have he : ∀ e ∈ LE S σ, IsE S σ e.1.1 e.2.1 := fun x h => (mem_filter.1 h).2
  refine Set.ncard_le_ncard_of_injOn (fun e => if e.1.1 ∈ S then e.1.1 else e.2.1) ?_ ?_ (Set.toFinite _)
  · rintro e ⟨h1, h2, x, h3, -, -, h4, -, h5, -⟩
    have h6 := below_cs (lay_Q H hS) h4
    have h7 := below_cs (lay_T H hS) h5
    have h8 := (hx x h3).1
    rw [lt_free h8] at h6 h7
    rw [below_sorted] at h6
    have h9 := (he e h1).1
    rcases H.pair hS (he e h1) with a | a | a
    · have h10 := H.wt_val a.1
      simp only [a.1, ite_true]
      refine ⟨a.1, x.1, e.2.1, ?_, h9, by rwa [hd_free a.2.2.1] at h7⟩
      unfold hd at h6; simp [a.1, a.2.1] at h6 h10; omega
    · have h10 := H.wt_val a.2.2.2.1
      simp only [a.1, ite_false]
      refine ⟨a.2.2.2.1, x.1, wt σ e.2.1, ?_, ?_, ?_⟩
      · rw [hd_free a.1] at h6; omega
      · simp [a.2.2.2.2] at h10; omega
      · unfold hd at h7; simpa [a.2.2.2.1] using h7
    · rcases h2 with h2 | h2
      · exact absurd h2 a.1
      · exact absurd h2 a.2.1
  · rintro e ⟨h1, h2, -⟩ f ⟨h3, h4, -⟩ h5
    have g1 := (he e h1).1
    have g2 := (he f h3).1
    have k1 := H.pair hS (he e h1)
    have k2 := H.pair hS (he f h3)
    simp only at h5
    have h2 : e.1.1 ∈ S ∨ e.2.1 ∈ S := h2
    have h4 : f.1.1 ∈ S ∨ f.2.1 ∈ S := h4
    rcases k1 with a | a | a
    · rcases k2 with b | b | b
      · simp only [a.1, b.1, ite_true] at h5
        exact Prod.ext (Subtype.ext h5) (Subtype.ext (Fin.ext (by rw [g1, g2, h5])))
      · simp only [a.1, b.1, ite_true, ite_false] at h5
        have := a.2.1; rw [h5, b.2.2.2.2] at this; cases this
      · exact absurd h4 (by tauto)
    · rcases k2 with b | b | b
      · simp only [a.1, b.1, ite_true, ite_false] at h5
        have := b.2.1; rw [← h5, a.2.2.2.2] at this; cases this
      · simp only [a.1, b.1, ite_false] at h5
        have h6 := congrArg Fin.val h5
        exact Prod.ext (Subtype.ext (Fin.ext (by omega))) (Subtype.ext h5)
      · exact absurd h4 (by tauto)
    · exact absurd h2 (by tauto)

/-- the sum over the gaps -/
theorem gap_count (hS : S.Nonempty) (π : ℕ → ℕ → Prop) [∀ t u, Decidable (π t u)] :
    (univ.filter fun a : Fin n => a ∉ S ∧ π (V S a) (U S a)).card = ∑ r ∈ S, ((range (U S r)).filter fun t => t ≠ 0 ∧ π t (U S r - t)).card := by
  have h := rot_tr (n := n)
  rw [card_filter, sum_gaps h hS]
  refine sum_congr rfl fun r hr => ?_
  rw [card_filter]
  refine sum_congr rfl fun t ht => ?_
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · simp [hr]
  · obtain ⟨h1, h2, h3⟩ := in_gap h (S := (S : Set (Fin n))) hS (mem_coe.2 hr) (mem_range.1 ht) (by omega)
    have h1 : (finRotate n ^ t) r ∉ S := h1
    simp only [U, V, h2, h3, h1, not_false_eq_true, true_and]
    simp [show t ≠ 0 by omega]

theorem glue_count (H : Glue T S σ) (hS : S.Nonempty) :
    ∑ r ∈ S, (U S r / 3 + (U S r - 1) / 3) ≤ (LX S σ).card + (LE S σ).card + 1 := by
  classical
  have h1 : (univ.filter fun a : Fin n => a ∉ S ∧ xs (V S a) (U S a)).card = ∑ r ∈ S, U S r / 3 := by
    rw [gap_count hS]; exact sum_congr rfl fun r hr => count_xs (by have := H.gap r hr; unfold U; omega)
  have h2 : (univ.filter fun a : Fin n => a ∉ S ∧ es (V S a) (U S a)).card + S.card = ∑ r ∈ S, (U S r - 1) / 3 := by
    rw [gap_count hS, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun r hr => count_es (by have := H.gap r hr; unfold U; omega)
  have h3 : (univ.filter fun a : Fin n => a ∉ S ∧ xs (V S a) (U S a)).card ≤ (LX S σ).card := by
    rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩]
    refine card_le_card fun a ha => ?_
    obtain ⟨h4, h5⟩ := (mem_filter.1 ha).2
    refine mem_map.2 ⟨⟨a, fun h6 => ?_⟩, mem_filter.2 ⟨mem_univ _, h4, h5⟩, rfl⟩
    have h7 := H.sum5 hS h4
    rcases ((H.mem_w hS).1 h6).2 with h8 | h8 <;> unfold xs at h5 <;> omega
  have h4 : (S ∪ univ.filter fun a : Fin n => a ∉ S ∧ es (V S a) (U S a)).card ≤ (LE S σ).card + 1 := by
    refine le_trans (card_le_card (t := (LE S σ).image (fun e => if e.2.1 ∈ S then e.2.1 else e.1.1) ∪
      univ.filter fun a : Fin n => a.val + 1 = n) ?_) ((card_union_le _ _).trans (add_le_add card_image_le ?_))
    · intro a ha
      by_cases hn : a.val + 1 = n
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hn⟩)
      refine mem_union_left _ (mem_image.2 ?_)
      have han : a.val + 1 < n := by have := a.2; omega
      -- the elements of a pair are pancakes of the glued stack
      have make : ∀ x y : Fin n, IsE S σ x y → ∃ e ∈ LE S σ, e.1.1 = x ∧ e.2.1 = y := by
        intro x y h
        have hp := H.pair hS h
        have nS : ∀ z ∈ S, z ∉ S.image (wt σ) := fun z hz hz' => ((H.mem_w hS).1 hz').1 hz
        refine ⟨(⟨x, ?_⟩, ⟨y, ?_⟩), mem_filter.2 ⟨mem_univ _, h⟩, rfl, rfl⟩
        · rcases hp with hp | hp | hp
          · exact nS _ hp.1
          · intro h6
            obtain ⟨-, ⟨-, r, hr, h7, h8⟩ | h8⟩ := (H.mem_w hS).1 h6
            · obtain rfl : r = y := Fin.ext (by rw [h8, h.1])
              rw [hp.2.2.2.2] at h7; cases h7
            · omega
          · intro h6
            rcases ((H.mem_w hS).1 h6).2 with h8 | h8 <;> omega
        · rcases hp with hp | hp | hp
          · intro h6
            obtain ⟨-, h8 | ⟨-, r, hr, h7, h8⟩⟩ := (H.mem_w hS).1 h6
            · omega
            · obtain rfl : r = x := Fin.ext (by have := h.1; omega)
              rw [hp.2.1] at h7; cases h7
          · exact nS _ hp.2.2.2.1
          · intro h6
            rcases ((H.mem_w hS).1 h6).2 with h8 | h8 <;> omega
      rcases mem_union.1 ha with ha | ha
      · cases h5 : σ a
        · have h6 : IsE S σ a ⟨a.val + 1, han⟩ := ⟨rfl, .inl ⟨ha, h5⟩⟩
          obtain ⟨e, h7, h8, h9⟩ := make _ _ h6
          refine ⟨e, h7, ?_⟩
          rcases H.pair hS h6 with h | h | h
          · rw [h9, h8, ite_eq_right h.2.2.1]
          · exact absurd ha h.1
          · exact absurd ha h.1
        · have h0 := H.low a ha
          have h6 : IsE S σ ⟨a.val - 1, by omega⟩ a := ⟨by simp; omega, .inr (.inl ⟨ha, h5⟩)⟩
          obtain ⟨e, h7, h8, h9⟩ := make _ _ h6
          exact ⟨e, h7, by rw [h9, ite_eq_left ha]⟩
      · obtain ⟨h3, h5⟩ := (mem_filter.1 ha).2
        have h6 : IsE S σ a ⟨a.val + 1, han⟩ := ⟨rfl, .inr (.inr ⟨h3, h5⟩)⟩
        obtain ⟨e, h7, h8, h9⟩ := make _ _ h6
        refine ⟨e, h7, ?_⟩
        rcases H.pair hS h6 with h | h | h
        · exact absurd h.1 h3
        · have := h5.2; omega
        · rw [h9, h8, ite_eq_right h.2.1]
    · refine card_le_one.2 fun a ha b hb => Fin.ext ?_
      have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega
  rw [card_union_of_disjoint (by
    rw [disjoint_left]; intro a ha hb; exact (mem_filter.1 hb).2.1 ha)] at h4
  rw [sum_add_distrib]
  omega

theorem third (g : ℕ) (hg : 1 ≤ g) : (3 : ℤ) * ((g / 3 + (g - 1) / 3 : ℕ) : ℤ) = 2 * g - 3 + ee g := by
  unfold ee; split_ifs <;> omega

end

/-- **The layout for glued pairs.** -/
theorem glue_layout (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, 0 ≤ C ∧ ∀ (n : ℕ) (T : Stack (Fin n)) (S : Finset (Fin n)) (σ : Fin n → Bool),
    Glue T S σ → S.Nonempty → ∃ (k : ℕ) (R : Stack (Fin n)), Turned ∅ (sorted n) R ∧ SReach k T R ∧
      (k : ℚ) ≤ 4 / 3 * n - S.card - val (finRotate n) S / 3 + {r | r ∈ S ∧ BadAt T r}.ncard + ε * n + C := by
  obtain ⟨C, hC, h⟩ := layout_bound ε hε
  refine ⟨C + 1, by linarith, fun n T S σ H hS => ?_⟩
  obtain ⟨k, R, h1, h2, h3⟩ := h (Bt S (wt σ)) {b | b.1 ∈ S} _ _ (cs_full H.full.1 H.full.2) (cs_full (List.nodup_finRange n) fun a => List.mem_finRange a)
    _ _ (glue_lay H hS)
  have h2 := Burnt.reach_flat (Yb S (wt σ)) h2
  rw [lay_T' H hS] at h2
  have b1 : Turned (∅ : Set (Fin n)) (flat (Yb S (wt σ)) (cs S (wt σ) (fun r => !σ r) (List.finRange n))) (flat (Yb S (wt σ)) R) :=
    turned_flat _ (fun i hi => ⟨i.1, by simp, by have hi : i.1 ∉ S := hi; unfold Yb; rw [ite_eq_right hi]⟩) h1
  refine ⟨k, _, turned_of (sorted_full n) (by rw [b1.map_fst, lay_Q H hS]) (fun x _ hx => absurd hx (Set.notMem_empty _)), h2, h3.trans ?_⟩
  have c1 : Fintype.card (Bt S (wt σ)) + S.card = n := by
    have h4 := Fintype.card_subtype_compl (fun a : Fin n => a ∈ S.image (wt σ))
    have h5 : (S.image (wt σ)).card = S.card := card_image_of_injOn fun r hr r' hr' e => H.winj hS r hr r' hr' e
    have h6 := card_le_univ (S.image (wt σ))
    rw [Fintype.card_coe, h5] at h4
    rw [h5] at h6
    rw [Fintype.card_fin] at h4 h6
    have : Fintype.card (Bt S (wt σ)) = n - S.card := by rw [← h4]
    omega
  have c2 := glue_count H hS
  have c3 := glue_bad H hS
  have c4 : ∑ r ∈ S, U S r = n := by have := sum_up (rot_tr (n := n)) hS; rwa [Fintype.card_fin] at this
  have c5 : (3 : ℤ) * ((∑ r ∈ S, (U S r / 3 + (U S r - 1) / 3) : ℕ) : ℤ) = 2 * n - 3 * S.card + val (finRotate n) S := by
    have e : ∀ r ∈ S, (3 : ℤ) * ((U S r / 3 + (U S r - 1) / 3 : ℕ) : ℤ) = 2 * (U S r : ℤ) - 3 + ee (U S r) := fun r hr =>
      third _ (by have := H.gap r hr; unfold U; omega)
    rw [Nat.cast_sum, mul_sum, sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, c4]
    simp [val]; ring
  have c1 := congrArg (Nat.cast (R := ℚ)) c1
  have c2 : ((∑ r ∈ S, (U S r / 3 + (U S r - 1) / 3) : ℕ) : ℚ) ≤ (LX S σ).card + (LE S σ).card + 1 := by exact_mod_cast c2
  have c3 := (Nat.cast_le (α := ℚ)).2 c3
  have c5 : (3 : ℚ) * ((∑ r ∈ S, (U S r / 3 + (U S r - 1) / 3) : ℕ) : ℚ) = 2 * n - 3 * S.card + val (finRotate n) S := by
    generalize (∑ r ∈ S, (U S r / 3 + (U S r - 1) / 3) : ℕ) = m at c5 ⊢
    have := congrArg (Int.cast (R := ℚ)) c5
    push_cast at this ⊢; linarith
  have c6 : ε * (Fintype.card (Bt S (wt σ)) : ℚ) ≤ ε * n := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    push_cast at c1; have : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _; linarith
  push_cast at c1
  linarith

end Pancake.FT.Scat
