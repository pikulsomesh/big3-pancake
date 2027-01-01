import PancakeBounds.BlankBasic

/-!
# The flips of a track run on any order of the slots

A flip of a `Track` that cuts the slot `s` turns over everything above `s` in the order of the slots (`turnAt`); the other flips keep the order.
So the same flips can be done in any other order of the slots, if the slots that are cut lie as in the track (`flip_step`, `run_steps`). The
order at the end determines the order at the start, because each of these turns undoes itself (`go_inj`). `exec_run` puts this together.
-/

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset

namespace Sim

variable {α S S' : Type}

/-! ### Turning over everything above a slot -/

open Classical in
/-- turn over everything above the slot `s` -/
noncomputable def turnAt (s : S) (W : Stack S) : Stack S :=
  rv (W.takeWhile fun x => decide (x.1 ≠ s)) ++ W.dropWhile fun x => decide (x.1 ≠ s)

open Classical in
theorem turnAt_eq {s : S} {U : Stack S} (h : s ∉ U.map Prod.fst) (b : Bool) (V : Stack S) :
    turnAt s (U ++ (s, b) :: V) = rv U ++ (s, b) :: V := by
  have h1 : ∀ x ∈ U, decide (x.1 ≠ s) = true := fun x hx => by
    simpa using fun e : x.1 = s => h (e ▸ List.mem_map_of_mem hx)
  rw [turnAt, List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]
  simp

/-- the first place of a slot -/
theorem exists_split {s : S} {W : Stack S} (h : s ∈ W.map Prod.fst) :
    ∃ U b V, W = U ++ (s, b) :: V ∧ s ∉ U.map Prod.fst := by
  induction W with
  | nil => simp at h
  | cons x W ih =>
    by_cases hx : x.1 = s
    · exact ⟨[], x.2, W, by simp [← hx], by simp⟩
    · obtain ⟨U, b, V, rfl, h2⟩ := ih (by simpa [Ne.symm hx] using h)
      exact ⟨x :: U, b, V, rfl, by simpa [Ne.symm hx] using h2⟩

theorem turnAt_perm {s : S} {W : Stack S} (h : s ∈ W.map Prod.fst) : ((turnAt s W).map Prod.fst).Perm (W.map Prod.fst) := by
  obtain ⟨U, b, V, rfl, hU⟩ := exists_split h
  rw [turnAt_eq hU, List.map_append, List.map_append, rv_fst]
  exact (List.reverse_perm _).append_right _

theorem turnAt_full {s : S} {W : Stack S} (h : Full W) : Full (turnAt s W) := h.of_perm (turnAt_perm (h.2 s))

theorem turnAt_turnAt {s : S} {W : Stack S} (h : s ∈ W.map Prod.fst) : turnAt s (turnAt s W) = W := by
  obtain ⟨U, b, V, rfl, hU⟩ := exists_split h
  rw [turnAt_eq hU, turnAt_eq (by rwa [mem_rv_fst]), rv_rv]

theorem turnAt_inj {s : S} {W W' : Stack S} (h : Full W) (h' : Full W') (e : turnAt s W = turnAt s W') : W = W' := by
  rw [← turnAt_turnAt (h.2 s), e, turnAt_turnAt (h'.2 s)]

/-! ### The slots of `X`, and new names for slots -/

/-- new names for the slots -/
def ren (f : S → S') (W : Stack S) : Stack S' := W.map fun x => (f x.1, x.2)

theorem ren_fst (f : S → S') (W : Stack S) : (ren f W).map Prod.fst = (W.map Prod.fst).map f := by
  simp [ren, Function.comp_def]

theorem ren_rv (f : S → S') (W : Stack S) : ren f (rv W) = rv (ren f W) := by
  simp [ren, rv, List.map_reverse, Function.comp_def]

theorem mem_res {X : Finset S} {W : Stack S} {s : S} : s ∈ (res X W).map Prod.fst ↔ s ∈ W.map Prod.fst ∧ s ∈ X := by
  simp [res, List.mem_filter]

theorem res_turnAt {X : Finset S} {s : S} (hs : s ∈ X) {W : Stack S} (h : s ∈ W.map Prod.fst) :
    res X (turnAt s W) = turnAt s (res X W) := by
  classical
  obtain ⟨U, b, V, rfl, hU⟩ := exists_split h
  have e : ∀ U' : Stack S, res X (U' ++ (s, b) :: V) = res X U' ++ (s, b) :: res X V := fun U' => by
    simp [res, hs]
  rw [turnAt_eq hU, e, e, turnAt_eq (fun h1 => hU (mem_res.1 h1).1)]
  congr 1
  exact rv_filter (fun a => decide (a ∈ X)) U

theorem ren_turnAt {f : S → S'} {s : S} {W : Stack S} (h : s ∈ W.map Prod.fst)
    (hf : ∀ t ∈ W.map Prod.fst, f t = f s → t = s) : turnAt (f s) (ren f W) = ren f (turnAt s W) := by
  obtain ⟨U, b, V, rfl, hU⟩ := exists_split h
  have e : ∀ U' : Stack S, ren f (U' ++ (s, b) :: V) = ren f U' ++ (f s, b) :: ren f V := fun U' => by
    simp [ren]
  have h1 : f s ∉ (ren f U).map Prod.fst := by
    rw [ren_fst, List.mem_map]
    rintro ⟨t, ht, h2⟩
    have h3 : t ∈ (U ++ (s, b) :: V).map Prod.fst := by
      rw [List.map_append]; exact List.mem_append_left _ ht
    exact hU (hf t h3 h2 ▸ ht)
  rw [turnAt_eq hU, e, e, turnAt_eq h1, ren_rv]

/-! ### The order after some flips -/

/-- what one flip does to the order of the slots: it turns over everything above the slot that it cuts -/
noncomputable def turnOpt : Option S → Stack S → Stack S
  | none, W => W
  | some s, W => turnAt s W

/-- the order after the `n` flips that start at time `k` -/
noncomputable def go (c : ℕ → Option S) (k : ℕ) : ℕ → Stack S → Stack S
  | 0, W => W
  | n + 1, W => turnOpt (c (k + n)) (go c k n W)

theorem turnOpt_full (o : Option S) {W : Stack S} (h : Full W) : Full (turnOpt o W) := by
  cases o with
  | none => exact h
  | some s => exact turnAt_full h

theorem go_full (c : ℕ → Option S) (k n : ℕ) {W : Stack S} (h : Full W) : Full (go c k n W) := by
  induction n with
  | zero => exact h
  | succ n ih => exact turnOpt_full _ ih

theorem turnOpt_inj (o : Option S) {W W' : Stack S} (h : Full W) (h' : Full W') (e : turnOpt o W = turnOpt o W') : W = W' := by
  cases o with
  | none => exact e
  | some s => exact turnAt_inj h h' e

theorem go_inj (c : ℕ → Option S) (k n : ℕ) : Set.InjOn (go c k n) {W | Full W} := by
  intro W h W' h' e
  induction n with
  | zero => exact e
  | succ n ih => exact ih (turnOpt_inj _ (go_full c k n h) (go_full c k n h') e)

/-! ### One flip -/

/-- the contents of the slots in a stack matter only where they occur -/
theorem flat_congr {Z Z' : S → Stack α} {W : Stack S} (h : ∀ s ∈ W.map Prod.fst, Z' s = Z s) : flat Z' W = flat Z W := by
  unfold flat
  refine List.flatMap_congr fun w hw => ?_
  rw [h _ (List.mem_map_of_mem hw)]

theorem nodup_mid {s : S} {b : Bool} {U V : Stack S} (h : ((U ++ (s, b) :: V).map Prod.fst).Nodup) :
    s ∉ U.map Prod.fst ∧ s ∉ V.map Prod.fst := by
  rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at h
  exact h.1

/-- contents that are known on the slots of `X` and equal to `Z` elsewhere -/
theorem exists_contents {X : Finset S} {X' : Finset S'} {f : S → S'} (hf : Set.InjOn f X) (hX' : ∀ a, a ∈ X' ↔ ∃ s ∈ X, f s = a)
    (Z : S' → Stack α) (y : S → Stack α) : ∃ Z' : S' → Stack α, (∀ s ∈ X, Z' (f s) = y s) ∧ ∀ a ∉ X', Z' a = Z a := by
  classical
  refine ⟨fun a => if h : ∃ s ∈ X, f s = a then y h.choose else Z a, fun s hs => ?_, fun a ha => ?_⟩
  · have h : ∃ t ∈ X, f t = f s := ⟨s, hs, rfl⟩
    simp only [dite_eq_left h, hf h.choose_spec.1 hs h.choose_spec.2]
  · exact dite_eq_right fun h => ha ((hX' a).2 h)

section
variable [Fintype S] {H : Finset α} {F : ℕ} {T A B p : ℕ → Stack α} {Y : ℕ → S → Stack α} {W : ℕ → Stack S} {c : ℕ → Option S}

/-- the order of the slots after flip `i` -/
theorem track_order (tr : Track H F T A B p Y W c) {i : ℕ} (hi : i < F) : W (i + 1) = turnOpt (c i) (W i) := by
  cases hs : c i with
  | none => obtain ⟨_, _, _, _, _, h⟩ := tr.inner i hi hs; exact h
  | some s =>
    obtain ⟨U, V, b, q, r, h1, h2, _⟩ := tr.cut i hi s hs
    have h3 := (tr.full i hi.le).1
    rw [h1] at h3
    rw [h2, h1]
    exact (turnAt_eq (nodup_mid h3).1 b V).symm

/-- the slots of `X` keep the order that they have in the track -/
theorem res_step (tr : Track H F T A B p Y W c) {i : ℕ} (hi : i < F) {X : Finset S} (hc : ∀ s, c i = some s → s ∈ X)
    {X' : Finset S'} {f : S → S'} (hf : Set.InjOn f X) (hX' : ∀ a, a ∈ X' ↔ ∃ s ∈ X, f s = a) {V : Stack S'} (hV : Full V)
    (hr : res X' V = ren f (res X (W i))) : res X' (turnOpt ((c i).map f) V) = ren f (res X (W (i + 1))) := by
  rw [track_order tr hi]
  cases hs : c i with
  | none => exact hr
  | some s =>
    have hsX := hc s hs
    have hW := (tr.full i hi.le).2 s
    change res X' (turnAt (f s) V) = ren f (res X (turnAt s (W i)))
    rw [res_turnAt ((hX' _).2 ⟨s, hsX, rfl⟩) (hV.2 _), hr, res_turnAt hsX hW, ren_turnAt (mem_res.2 ⟨hW, hsX⟩)]
    exact fun t ht e => hf (mem_res.1 ht).2 hsX e

/-- **One flip of the track, in another order.** It cuts the slot `f s` instead of `s`; this slot has the same sign. -/
theorem flip_step (tr : Track H F T A B p Y W c) {i : ℕ} (hi : i < F) {X : Finset S} (hc : ∀ s, c i = some s → s ∈ X)
    {X' : Finset S'} {f : S → S'} (hX' : ∀ a, a ∈ X' ↔ ∃ s ∈ X, f s = a) {V : Stack S'} (hV : Full V)
    (hr : res X' V = ren f (res X (W i))) {Z Z' : S' → Stack α} (hZ : ∀ s ∈ X, Z (f s) = Y i s)
    (hZ' : ∀ s ∈ X, Z' (f s) = Y (i + 1) s) (hZZ : ∀ a ∉ X', Z' a = Z a) :
    SReach 1 (p i ++ flat Z V) (p (i + 1) ++ flat Z' (turnOpt ((c i).map f) V)) := by
  cases hs : c i with
  | none =>
    obtain ⟨q, r, h1, h2, h3, _⟩ := tr.inner i hi hs
    have e : flat Z' V = flat Z V := flat_congr fun a _ => by
      by_cases ha : a ∈ X'
      · obtain ⟨s, hs, rfl⟩ := (hX' a).1 ha
        rw [hZ s hs, hZ' s hs, h3]
      · exact hZZ a ha
    change SReach 1 _ (_ ++ flat Z' V)
    rw [h1, h2, e, List.append_assoc, List.append_assoc]
    exact SReach.one _ _
  | some s =>
    obtain ⟨U₀, V₀, b, q, r, h1, _, h3, h4, h5, h6, _⟩ := tr.cut i hi s hs
    have hsX := hc s hs
    have hm : (f s, b) ∈ V := by
      have h7 : (f s, b) ∈ res X' V := by
        rw [hr, h1]
        exact List.mem_map.2 ⟨(s, b), by simp [res, hsX], rfl⟩
      exact (List.mem_filter.1 h7).1
    obtain ⟨U, V, rfl⟩ := List.append_of_mem hm
    obtain ⟨hU, hV'⟩ := nodup_mid hV.1
    have e : ∀ a, a ≠ f s → Z' a = Z a := fun a ha => by
      by_cases ha' : a ∈ X'
      · obtain ⟨t, ht, rfl⟩ := (hX' a).1 ha'
        rw [hZ t ht, hZ' t ht, h5 t fun h => ha (h ▸ rfl)]
      · exact hZZ a ha'
    have eU : flat Z' U = flat Z U := flat_congr fun a ha => e a fun h => hU (h ▸ ha)
    have eV : flat Z' V = flat Z V := flat_congr fun a ha => e a fun h => hV' (h ▸ ha)
    change SReach 1 _ (_ ++ flat Z' (turnAt (f s) _))
    rw [turnAt_eq hU, flat_append, flat_append, flat_cons, flat_cons, flat_rv, eU, eV]
    change SReach 1 (_ ++ (_ ++ (sgn b (Z (f s)) ++ _))) (_ ++ (_ ++ (sgn b (Z' (f s)) ++ _)))
    rw [hZ s hsX, hZ' s hsX, h3, h4, h6]
    have h8 := SReach.one (p i ++ flat Z U ++ q) (r ++ flat Z V)
    simpa [rv_append] using h8

/-! ### All flips -/

/-- **The flips of the track, in another order.** After `n` flips the stretch on top is the same as in the track, and so are the contents
and the order of the slots of `X`. -/
theorem run_steps (tr : Track H F T A B p Y W c) {k n : ℕ} (hn : k + n ≤ F) {X : Finset S}
    (hc : ∀ i, k ≤ i → i < k + n → ∀ s, c i = some s → s ∈ X) {X' : Finset S'} {f : S → S'} (hf : Set.InjOn f X)
    (hX' : ∀ a, a ∈ X' ↔ ∃ s ∈ X, f s = a) {V : Stack S'} (hV : Full V) (hr : res X' V = ren f (res X (W k))) :
    res X' (go (fun i => (c i).map f) k n V) = ren f (res X (W (k + n))) ∧
      ∀ Z Z' : S' → Stack α, (∀ s ∈ X, Z (f s) = Y k s) → (∀ s ∈ X, Z' (f s) = Y (k + n) s) → (∀ a ∉ X', Z' a = Z a) →
        SReach n (p k ++ flat Z V) (p (k + n) ++ flat Z' (go (fun i => (c i).map f) k n V)) := by
  induction n with
  | zero =>
    refine ⟨hr, fun Z Z' h h' h'' => ?_⟩
    have e : flat Z' V = flat Z V := flat_congr fun a _ => by
      by_cases ha : a ∈ X'
      · obtain ⟨s, hs, rfl⟩ := (hX' a).1 ha
        rw [h s hs, h' s hs, Nat.add_zero]
      · exact h'' a ha
    change SReach 0 _ (_ ++ flat Z' V)
    rw [e]
    exact .refl _
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun i h1 h2 => hc i h1 (by omega)
    have hi : k + n < F := by omega
    have hc' := hc (k + n) (by omega) (by omega)
    have hF := go_full (fun i => (c i).map f) k n hV
    refine ⟨res_step tr hi hc' hf hX' hF i1, fun Z Z' h h' h'' => ?_⟩
    obtain ⟨Z₁, h1, h2⟩ := exists_contents hf hX' Z (Y (k + n))
    exact (i2 Z Z₁ h h1 h2).trans' (flip_step tr hi hc' hX' hF i1 h1 h' fun a ha => (h'' a ha).trans (h2 a ha).symm)

end

theorem orderOf_ren {X : Finset S} {X' : Finset S'} {f : S → S'} (hf : Set.InjOn f X) (hX' : ∀ a, a ∈ X' ↔ ∃ s ∈ X, f s = a)
    {W : Stack S} (hW : Full W) : OrderOf X' (ren f (res X W)) := by
  have h1 : ((res X W).map Prod.fst).Nodup := (List.filter_sublist.map Prod.fst).nodup hW.1
  refine ⟨?_, fun a => ?_⟩
  · rw [ren_fst]
    exact List.Nodup.map_on (fun x hx y hy e => hf (mem_res.1 hx).2 (mem_res.1 hy).2 e) h1
  · rw [ren_fst, List.mem_map, hX']
    exact exists_congr fun s => and_congr_left fun _ => mem_res.trans (and_iff_right (hW.2 s))

end Sim

open Sim

open Classical in
/-- **A run on any order of the slots.** Between two times `k`, `e` with a blank on top, the flips cut only slots of `X`. Put these slots, under new names
`f s`, among any other slots in any order that agrees with `W k` on `X`. Then the same `e - k` flips change the contents of `X` from `Y k` to `Y e`. -/
theorem exec_run {α S S' : Type} [Fintype S] [Fintype S'] {H : Finset α} {F : ℕ} {T A B p : ℕ → Stack α} {Y : ℕ → S → Stack α} {W : ℕ → Stack S}
    {c : ℕ → Option S} (tr : Track H F T A B p Y W c) {k e : ℕ} (hke : k ≤ e) (he : e ≤ F) (hk : p k = []) (hp : p e = []) (X : Finset S)
    (hX : ∀ i, k ≤ i → i < e → ∀ s, c i = some s → s ∈ X) (f : S → S') (hf : Set.InjOn f X) (Z Z' : S' → Stack α)
    (hZ : ∀ s ∈ X, Z (f s) = Y k s) (hZ' : ∀ s ∈ X, Z' (f s) = Y e s) : Exec (X.image f) Z Z' (e - k) := by
  have hX' : ∀ a, a ∈ X.image f ↔ ∃ s ∈ X, f s = a := fun a => Finset.mem_image
  have hm : ∀ s ∈ X, f s ∈ X.image f := fun s hs => (hX' _).2 ⟨s, hs, rfl⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hke
  rw [Nat.add_sub_cancel_left]
  refine ⟨ren f (res X (W k)), ren f (res X (W (k + n))), go (fun i => (c i).map f) k n, orderOf_ren hf hX' (tr.full k (hke.trans he)),
    orderOf_ren hf hX' (tr.full _ he), go_inj _ _ _, fun V hV hr => ?_⟩
  obtain ⟨h1, h2⟩ := run_steps tr he hX hf hX' hV hr
  refine ⟨go_full _ _ _ hV, h1, fun Z₁ Z₂ h3 h4 h5 => ?_⟩
  have h6 := h2 Z₁ Z₂ (fun s hs => (h3 _ (hm s hs)).trans (hZ s hs)) (fun s hs => (h4 _ (hm s hs)).trans (hZ' s hs)) h5
  rwa [hk, hp] at h6

end Pancake.Blank
