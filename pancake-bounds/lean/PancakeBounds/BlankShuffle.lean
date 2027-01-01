import PancakeBounds.BlankLab

/-!
# Shuffling the pieces of a stack

Cut a signed order `W` into `Q` pieces of `b` letters each, by place, and put the pieces into the signed order `σ`. For a fixed `σ` this
is a one-to-one map of all signed orders, and it takes at most `3 Q` flips. If the letters of a small set `X` lie in different pieces, then
a random `σ` puts them into a random order (`card_shuf`). Two fixed letters lie in the same piece for at most one order in `Q`
(`card_same`), so the other case is rare (`card_bad`). This is used in `BlankMean.lean`.
-/

namespace Pancake.Blank.Shuf
open Pancake.Rows Pancake.FT Finset

variable {S : Type}

/-- piece `j` of `W`, when `W` is cut into pieces of `b` letters -/
def chunk (b : ℕ) (W : Stack S) (j : ℕ) : Stack S := (W.drop (j * b)).take b

/-- the pieces of `W` in the signed order `σ` -/
def shuf (b : ℕ) {Q : ℕ} (σ : Stack (Fin Q)) (W : Stack S) : Stack S := flat (fun j : Fin Q => chunk b W j) σ

theorem chunk_take (b : ℕ) (W : Stack S) (Q : ℕ) : (List.range Q).flatMap (chunk b W) = W.take (Q * b) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.take_add]; simp [chunk]

/-- the pieces in their old order -/
theorem shuf_id {b Q : ℕ} {W : Stack S} (h : W.length ≤ Q * b) : shuf b (ups (List.finRange Q)) W = W := by
  have h1 : shuf b (ups (List.finRange Q)) W = (List.range Q).flatMap (chunk b W) := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    simp only [shuf, flat, ups, sgn, List.flatMap_map, ite_true]
  rw [h1, chunk_take, List.take_of_length_le h]

/-! ### The shuffled stack -/

theorem ups_full (Q : ℕ) : Full (ups (List.finRange Q)) := by
  have h : (ups (List.finRange Q)).map Prod.fst = List.finRange Q := by simp [ups, Function.comp_def]
  refine ⟨by rw [h]; exact List.nodup_finRange Q, fun a => by rw [h]; exact List.mem_finRange a⟩

theorem full_perm {κ : Type} {σ τ : Stack κ} (h : Full σ) (h' : Full τ) : (σ.map Prod.fst).Perm (τ.map Prod.fst) := by
  classical
  exact (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun a => ⟨fun _ => h'.2 a, fun _ => h.2 a⟩

/-- shuffling the pieces takes few flips -/
theorem shuf_near {b Q : ℕ} {W : Stack S} (h : W.length ≤ Q * b) {σ : Stack (Fin Q)} (hσ : Full σ) :
    ∃ m ≤ 3 * Q, SReach m W (shuf b σ W) := by
  obtain ⟨m, hm, h1⟩ := ssort σ (ups (List.finRange Q)) (full_perm (ups_full Q) hσ)
  refine ⟨m, by rw [hσ.length, Fintype.card_fin] at hm; exact hm, ?_⟩
  have h2 := flat_sreach (fun j : Fin Q => chunk b W j) h1
  have h3 := shuf_id h
  rw [shuf] at h3
  rw [h3] at h2
  exact h2

theorem flat_fst {κ : Type} (Y : κ → Stack S) {σ τ : Stack κ} (h : (σ.map Prod.fst).Perm (τ.map Prod.fst)) :
    ((flat Y σ).map Prod.fst).Perm ((flat Y τ).map Prod.fst) := by
  have h1 : ∀ σ : Stack κ, ((flat Y σ).map Prod.fst).Perm ((σ.map Prod.fst).flatMap fun k => (Y k).map Prod.fst) := by
    intro σ
    induction σ with
    | nil => exact .refl _
    | cons x σ ih =>
      rw [flat_cons, List.map_append, List.map_cons, List.flatMap_cons]
      exact (sgn_fst _ _).append ih
  exact (h1 σ).trans ((h.flatMap_right _).trans (h1 τ).symm)

theorem shuf_full {b Q : ℕ} {W : Stack S} (h : W.length ≤ Q * b) {σ : Stack (Fin Q)} (hσ : Full σ) (hW : Full W) :
    Full (shuf b σ W) := by
  refine hW.of_perm ?_
  have h1 := flat_fst (fun j : Fin Q => chunk b W j) (full_perm hσ (ups_full Q))
  have h3 := shuf_id h
  rw [shuf] at h3
  rw [h3] at h1
  exact h1

/-! ### Injectivity for a fixed order of the pieces -/

theorem chunk_length (b : ℕ) (W : Stack S) (j : ℕ) : (chunk b W j).length = min b (W.length - j * b) := by simp [chunk]

theorem rv_inj {A B : Stack S} (h : rv A = rv B) : A = B := by rw [← rv_rv A, h, rv_rv]

theorem sgn_length (b : Bool) (A : Stack S) : (sgn b A).length = A.length := by cases b <;> simp [sgn, rv]

theorem sgn_inj {b : Bool} {A B : Stack S} (h : sgn b A = sgn b B) : A = B := by
  cases b
  · exact rv_inj (by simpa [sgn] using h)
  · simpa [sgn] using h

theorem flat_inj_len {κ : Type} {Y Y' : κ → Stack S} (hl : ∀ k, (Y k).length = (Y' k).length) :
    ∀ {σ : Stack κ}, flat Y σ = flat Y' σ → ∀ k ∈ σ.map Prod.fst, Y k = Y' k
  | [], _, k, hk => by simp at hk
  | x :: σ, h, k, hk => by
    rw [flat_cons, flat_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [sgn_length, sgn_length, hl])
    rw [List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact sgn_inj h1
    · exact flat_inj_len hl h2 k hk

/-- for a fixed order of the pieces, the shuffled stack determines the stack -/
theorem shuf_inj {b Q : ℕ} {W W' : Stack S} (h : W.length ≤ Q * b) (hl : W.length = W'.length) {σ : Stack (Fin Q)}
    (hσ : Full σ) (e : shuf b σ W = shuf b σ W') : W = W' := by
  have h1 : (fun j : Fin Q => chunk b W j) = fun j : Fin Q => chunk b W' j :=
    funext fun j => flat_inj_len (fun k => by rw [chunk_length, chunk_length, hl]) e j (hσ.2 j)
  rw [← shuf_id h, ← shuf_id (hl ▸ h : W'.length ≤ Q * b), shuf, shuf, h1]

/-! ### Renaming letters and looking at few letters -/

theorem relabel_rv (g : Equiv.Perm S × (S → Bool)) (A : Stack S) : relabel g (rv A) = rv (relabel g A) := by
  simp [relabel, rv, List.map_reverse, Function.comp_def]

theorem relabel_sgn (g : Equiv.Perm S × (S → Bool)) (b : Bool) (A : Stack S) : relabel g (sgn b A) = sgn b (relabel g A) := by
  cases b
  · exact relabel_rv g A
  · rfl

theorem relabel_flat {κ : Type} (g : Equiv.Perm S × (S → Bool)) (Y : κ → Stack S) :
    ∀ σ : Stack κ, relabel g (flat Y σ) = flat (fun k => relabel g (Y k)) σ
  | [] => rfl
  | x :: σ => by
    rw [flat_cons, flat_cons, ← relabel_flat g Y σ, ← relabel_sgn]; exact List.map_append

theorem shuf_relabel (b : ℕ) {Q : ℕ} (σ : Stack (Fin Q)) (g : Equiv.Perm S × (S → Bool)) (W : Stack S) :
    shuf b σ (relabel g W) = relabel g (shuf b σ W) := by
  rw [shuf, shuf, relabel_flat]
  congr 1
  funext j
  simp [chunk, relabel, List.map_take, List.map_drop]

theorem res_sgn (X : Finset S) (b : Bool) (A : Stack S) : res X (sgn b A) = sgn b (res X A) := by
  classical
  cases b
  · exact rv_filter (fun a => decide (a ∈ X)) A
  · rfl

theorem res_flat {κ : Type} (X : Finset S) (Y : κ → Stack S) : ∀ σ : Stack κ, res X (flat Y σ) = flat (fun k => res X (Y k)) σ
  | [] => rfl
  | x :: σ => by
    rw [flat_cons, flat_cons, ← res_flat X Y σ, ← res_sgn]; exact List.filter_append ..

/-! ### Which letters lie in which piece -/

theorem mem_res {X : Finset S} {A : Stack S} {p : End S} : p ∈ res X A ↔ p ∈ A ∧ p.1 ∈ X := by
  classical
  simp [res, List.mem_filter]

/-- a letter lies in one piece only -/
theorem chunk_unique {b : ℕ} {W : Stack S} (hW : (W.map Prod.fst).Nodup) {i j : ℕ} {x : S}
    (hi : x ∈ (chunk b W i).map Prod.fst) (hj : x ∈ (chunk b W j).map Prod.fst) : i = j := by
  have key : ∀ i, x ∈ (chunk b W i).map Prod.fst → ∃ k < b, (W.map Prod.fst)[i * b + k]? = some x := by
    intro i hi
    rw [chunk, List.map_take, List.map_drop] at hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
    rw [List.getElem?_take] at hk
    by_cases h : k < b
    · rw [ite_eq_left h, List.getElem?_drop] at hk; exact ⟨k, h, hk⟩
    · rw [ite_eq_right h] at hk; simp at hk
  obtain ⟨k, hk, h1⟩ := key i hi
  obtain ⟨l, hl, h2⟩ := key j hj
  have h3 : i * b + k < (W.map Prod.fst).length := (List.getElem?_eq_some_iff.1 h1).1
  have h4 : i * b + k = j * b + l := (List.Nodup.getElem?_inj h3 hW).1 (h1.trans h2.symm)
  have hb : 0 < b := by omega
  have h5 : (i * b + k) / b = i := by rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hk, add_zero]
  have h6 : (j * b + l) / b = j := by rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hl, add_zero]
  rw [← h5, h4, h6]

/-- every letter lies in a piece -/
theorem chunk_exists {b Q : ℕ} {W : Stack S} (h : W.length ≤ Q * b) {p : End S} (hp : p ∈ W) : ∃ j : Fin Q, p ∈ chunk b W j := by
  have h1 := chunk_take b W Q
  rw [List.take_of_length_le h] at h1
  rw [← h1, List.mem_flatMap] at hp
  obtain ⟨j, hj, h2⟩ := hp
  exact ⟨⟨j, List.mem_range.1 hj⟩, h2⟩

theorem eq_single {L : Stack S} {p : End S} (hn : (L.map Prod.fst).Nodup) (h : ∀ q ∈ L, q.1 = p.1) (hp : p ∈ L) : L = [p] := by
  cases L with
  | nil => simp at hp
  | cons q L =>
    have h1 : L = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro r hr
      rw [List.map_cons, List.nodup_cons] at hn
      exact hn.1 (List.mem_map.2 ⟨r, hr, (h r (List.mem_cons_of_mem _ hr)).trans (h q List.mem_cons_self).symm⟩)
    subst h1
    rw [List.mem_singleton] at hp
    rw [hp]

/-! ### Slots with at most one letter -/

section
variable {κ : Type} {Y : κ → Stack S} {J : S → κ} {s : S → Bool} {X : Finset S}

/-- empty slots can be left out -/
theorem flat_res (X' : Finset κ) (hY : ∀ k ∉ X', Y k = []) : ∀ σ : Stack κ, flat Y (res X' σ) = flat Y σ
  | [] => rfl
  | x :: σ => by
    classical
    rw [flat_cons, ← flat_res X' hY σ]
    by_cases h : x.1 ∈ X'
    · have : res X' (x :: σ) = x :: res X' σ := by simp [res, h]
      rw [this, flat_cons]
    · have : res X' (x :: σ) = res X' σ := by simp [res, h]
      rw [this, hY _ h]
      cases x.2 <;> simp [sgn, rv]

/-- the order of the letters gives the order of the slots -/
theorem flat_map_slot (hY : ∀ x ∈ X, Y (J x) = [(x, s x)]) : ∀ τ : Stack κ, (∀ p ∈ τ, ∃ x ∈ X, J x = p.1) →
    (flat Y τ).map (fun p => (J p.1, p.2 == s p.1)) = τ
  | [], _ => rfl
  | (k, t) :: τ, h => by
    obtain ⟨x, hx, hk⟩ := h (k, t) List.mem_cons_self
    subst hk
    rw [flat_cons, List.map_append, flat_map_slot hY τ fun p hp => h p (List.mem_cons_of_mem _ hp)]
    simp only [hY x hx]
    cases t <;> cases h : s x <;> simp [sgn, rv, h]

/-- the order of the slots gives the order of the letters -/
theorem flat_slot_map (hY : ∀ x ∈ X, Y (J x) = [(x, s x)]) : ∀ w : Stack S, (∀ p ∈ w, p.1 ∈ X) →
    flat Y (w.map fun p => (J p.1, p.2 == s p.1)) = w
  | [], _ => rfl
  | (x, t) :: w, h => by
    rw [List.map_cons, flat_cons, flat_slot_map hY w fun p hp => h p (List.mem_cons_of_mem _ hp)]
    simp only [hY x (h (x, t) List.mem_cons_self)]
    cases t <;> cases h : s x <;> simp [sgn, rv]

end

/-- **Letters in different pieces.** If no two letters of `X` lie in one piece of `W`, then every order `w` of `X` comes up
for the same share of the orders of the pieces. -/
theorem card_shuf [Fintype S] {b Q : ℕ} {W : Stack S} (h : W.length ≤ Q * b) (hW : Full W) {X : Finset S} {w : Stack S}
    (hw : OrderOf X w) (hs : ∀ j : Fin Q, ∀ x ∈ X, ∀ y ∈ X, x ∈ (chunk b W j).map Prod.fst → y ∈ (chunk b W j).map Prod.fst → x = y)
    [DecidablePred fun σ : Stack (Fin Q) => res X (shuf b σ W) = w] :
    ((allSt (Fin Q)).filter fun σ => res X (shuf b σ W) = w).card * wt X.card = (allSt (Fin Q)).card := by
  classical
  have h1 : ∀ x : S, ∃ (j : Fin Q) (t : Bool), (x, t) ∈ chunk b W j := by
    intro x
    obtain ⟨⟨y, t⟩, h2, rfl⟩ := List.mem_map.1 (hW.2 x)
    obtain ⟨j, hj⟩ := chunk_exists h h2
    exact ⟨j, t, hj⟩
  choose J s hJ using h1
  have hJ' : ∀ x, x ∈ (chunk b W (J x)).map Prod.fst := fun x => List.mem_map.2 ⟨_, hJ x, rfl⟩
  let Y : Fin Q → Stack S := fun k => res X (chunk b W k)
  have hn : ∀ k : Fin Q, ((Y k).map Prod.fst).Nodup := fun k => by
    refine hW.1.sublist (List.Sublist.map _ ?_)
    exact List.filter_sublist.trans ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hY : ∀ x ∈ X, Y (J x) = [(x, s x)] := fun x hx => by
    refine eq_single (hn _) (fun q hq => ?_) (mem_res.2 ⟨hJ x, hx⟩)
    obtain ⟨h2, h3⟩ := mem_res.1 hq
    exact hs (J x) _ h3 x hx (List.mem_map.2 ⟨q, h2, rfl⟩) (hJ' x)
  have hY' : ∀ k ∉ X.image J, Y k = [] := fun k hk => by
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    obtain ⟨h2, h3⟩ := mem_res.1 hq
    refine hk (mem_image.2 ⟨q.1, h3, Fin.ext ?_⟩)
    exact chunk_unique hW.1 (hJ' q.1) (List.mem_map.2 ⟨q, h2, rfl⟩)
  have hJi : Set.InjOn J X := fun x hx y hy e => hs (J x) x hx y hy (hJ' x) (e ▸ hJ' y)
  have hw' : OrderOf (X.image J) (w.map fun p => (J p.1, p.2 == s p.1)) := by
    have e : (w.map fun p => (J p.1, p.2 == s p.1)).map Prod.fst = (w.map Prod.fst).map J := by simp [Function.comp_def]
    refine ⟨?_, fun k => ?_⟩
    · rw [e]
      exact hw.1.map_on fun x hx y hy e => hJi ((hw.2 x).1 hx) ((hw.2 y).1 hy) e
    · rw [e, List.mem_map, mem_image]
      exact ⟨fun ⟨x, hx, h2⟩ => ⟨x, (hw.2 x).1 hx, h2⟩, fun ⟨x, hx, h2⟩ => ⟨x, (hw.2 x).2 hx, h2⟩⟩
  have h4 : ∀ σ : Stack (Fin Q), res X (shuf b σ W) = w ↔ res (X.image J) σ = w.map fun p => (J p.1, p.2 == s p.1) := by
    intro σ
    rw [shuf, res_flat, ← flat_res (X.image J) hY' σ]
    constructor
    · intro h3
      rw [← h3]
      refine (flat_map_slot hY _ fun p hp => ?_).symm
      exact mem_image.1 (mem_res.1 hp).2
    · intro h3
      rw [h3]
      exact flat_slot_map hY w fun p hp => (hw.2 _).1 (List.mem_map.2 ⟨p, hp, rfl⟩)
  have h2 := card_res hw'
  rw [card_image_of_injOn hJi] at h2
  rw [← h2]
  congr 2
  ext σ
  simp only [mem_filter, h4]

/-! ### Two letters seldom lie in the same piece -/

/-- two letters in the same piece -/
def Same (b Q : ℕ) (W : Stack S) (x y : S) : Prop :=
  ∃ j : Fin Q, x ∈ (chunk b W j).map Prod.fst ∧ y ∈ (chunk b W j).map Prod.fst

open Classical in
/-- by symmetry all pairs of letters are alike -/
theorem card_same_le [Fintype S] {b Q : ℕ} {x y z : S} (hy : x ≠ y) (hz : x ≠ z) :
    ((allSt S).filter fun W => Same b Q W x y).card ≤ ((allSt S).filter fun W => Same b Q W x z).card := by
  let g : Equiv.Perm S × (S → Bool) := (Equiv.swap y z, fun _ => false)
  have hm : ∀ (A : Stack S) (a : S), a ∈ A.map Prod.fst → g.1 a ∈ (relabel g A).map Prod.fst := by
    intro A a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩
  have hc : ∀ (W : Stack S) (j : ℕ), chunk b (relabel g W) j = relabel g (chunk b W j) := fun W j => by
    simp [chunk, relabel, List.map_take, List.map_drop]
  refine card_le_card_of_injOn (relabel g) (fun W hW => ?_) fun V _ W _ h => relabel_inj g h
  obtain ⟨h1, j, h2, h3⟩ := mem_filter.1 (mem_coe.1 hW)
  refine mem_coe.2 (mem_filter.2 ⟨mem_allSt.2 (relabel_full.2 (mem_allSt.1 h1)), j, ?_, ?_⟩)
  · have h4 := hm _ _ h2
    rwa [show g.1 x = x from Equiv.swap_apply_of_ne_of_ne hy hz, ← hc] at h4
  · have h4 := hm _ _ h3
    rwa [show g.1 y = z from Equiv.swap_apply_left y z, ← hc] at h4

open Classical in
/-- the piece of `x` has fewer than `b` other letters -/
theorem same_few [Fintype S] {b Q : ℕ} {W : Stack S} (hW : Full W) (x : S) :
    ((univ.erase x).filter fun y => Same b Q W x y).card ≤ b - 1 := by
  by_cases h : ∃ j : Fin Q, x ∈ (chunk b W j).map Prod.fst
  · obtain ⟨j, hj⟩ := h
    have h1 : ((univ.erase x).filter fun y => Same b Q W x y) ⊆ ((chunk b W j).map Prod.fst).toFinset.erase x := by
      intro y hy
      obtain ⟨h2, k, h3, h4⟩ := mem_filter.1 hy
      rw [chunk_unique hW.1 h3 hj] at h4
      exact mem_erase.2 ⟨(mem_erase.1 h2).1, List.mem_toFinset.2 h4⟩
    refine (card_le_card h1).trans ?_
    rw [card_erase_of_mem (List.mem_toFinset.2 hj)]
    refine Nat.sub_le_sub_right ((List.toFinset_card_le _).trans ?_) 1
    rw [List.length_map, chunk_length]
    exact min_le_left _ _
  · have h1 : ((univ.erase x).filter fun y => Same b Q W x y) = ∅ :=
      filter_eq_empty_iff.2 fun y _ ⟨j, h2, _⟩ => h ⟨j, h2⟩
    rw [h1]; simp

open Classical in
/-- two fixed letters lie in the same piece for at most one order in `Q` -/
theorem card_same [Fintype S] {b Q : ℕ} (hb : (b - 1) * Q ≤ Fintype.card S - 1) {x y : S} (hxy : x ≠ y) :
    Q * ((allSt S).filter fun W => Same b Q W x y).card ≤ (allSt S).card := by
  set f : S → ℕ := fun y => ((allSt S).filter fun W => Same b Q W x y).card with hf
  have h1 : (Fintype.card S - 1) * f y ≤ ∑ z ∈ univ.erase x, f z := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ x), ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun z hz => card_same_le hxy (mem_erase.1 hz).1.symm
  have h2 : ∑ z ∈ univ.erase x, f z = ∑ W ∈ allSt S, ((univ.erase x).filter fun y => Same b Q W x y).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (z : S) (W : Stack S) => Same b Q W x z)
  have h3 : ∑ W ∈ allSt S, ((univ.erase x).filter fun y => Same b Q W x y).card ≤ (allSt S).card * (b - 1) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun W hW => same_few (mem_allSt.1 hW) x
  have h4 : 0 < Fintype.card S - 1 := by
    have := Fintype.one_lt_card_iff.2 ⟨x, y, hxy⟩
    omega
  refine Nat.le_of_mul_le_mul_left ?_ h4
  calc (Fintype.card S - 1) * (Q * f y) = Q * ((Fintype.card S - 1) * f y) := by ring
    _ ≤ Q * ((allSt S).card * (b - 1)) := Nat.mul_le_mul_left _ (h1.trans (h2.trans_le h3))
    _ = (allSt S).card * ((b - 1) * Q) := by ring
    _ ≤ (allSt S).card * (Fintype.card S - 1) := Nat.mul_le_mul_left _ hb
    _ = (Fintype.card S - 1) * (allSt S).card := mul_comm _ _

open Classical in
/-- few orders have two letters of `X` in the same piece -/
theorem card_bad [Fintype S] {b Q : ℕ} (hb : (b - 1) * Q ≤ Fintype.card S - 1) (X : Finset S) :
    Q * ((allSt S).filter fun W => ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Same b Q W x y).card ≤ X.card ^ 2 * (allSt S).card := by
  have h1 : ((allSt S).filter fun W => ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Same b Q W x y) ⊆
      X.offDiag.biUnion fun p => (allSt S).filter fun W => Same b Q W p.1 p.2 := by
    intro W hW
    obtain ⟨h2, x, hx, y, hy, h3, h4⟩ := mem_filter.1 hW
    exact mem_biUnion.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, h3⟩, mem_filter.2 ⟨h2, h4⟩⟩
  calc _ ≤ Q * ∑ p ∈ X.offDiag, ((allSt S).filter fun W => Same b Q W p.1 p.2).card :=
        Nat.mul_le_mul_left _ ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ p ∈ X.offDiag, Q * ((allSt S).filter fun W => Same b Q W p.1 p.2).card := mul_sum _ _ _
    _ ≤ X.offDiag.card • (allSt S).card := sum_le_card_nsmul _ _ _ fun p hp => card_same hb (mem_offDiag.1 hp).2.2
    _ ≤ _ := by
      rw [smul_eq_mul, offDiag_card, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- the length of the pieces, when `m` letters are cut into `Q` pieces -/
theorem exists_length (m : ℕ) {Q : ℕ} (hQ : 0 < Q) : ∃ b : ℕ, m ≤ Q * b ∧ (b - 1) * Q ≤ m - 1 := by
  refine ⟨(m + Q - 1) / Q, ?_⟩
  have h1 := Nat.div_add_mod (m + Q - 1) Q
  have h2 := Nat.mod_lt (m + Q - 1) hQ
  rw [Nat.sub_mul, one_mul, mul_comm _ Q]
  omega

end Pancake.Blank.Shuf
