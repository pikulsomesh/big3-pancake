import PancakeBounds.Joining

/-!
# Rows chosen while the plan runs

In `batching_joiningS` the rows of both plans are fixed in advance, and the operations work in every order. Here the
rows of the first plan are made window by window: every operation gets a time window, operations that share a window with
a neighbour are left out, and the rows of an operation only have to work after all operations of earlier windows
(`Windowed`). `win_works` is the counterpart of `sched_works`.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

/-- The rows of the operations in `kept` are made for the windows `w`: each operation works after the kept operations of
all earlier windows, and then operations of the same window use different pieces. -/
structure Windowed (G : Links α) (ops : List (List (Row α))) (B : ℕ) (w : ℕ → ℕ) (kept : Set ℕ) : Prop where
  size : ∀ o ∈ ops, o.flatten.length ≤ B
  works : ∀ (S : List (Fin ops.length)) (i : Fin ops.length), S.Nodup → (i : ℕ) ∈ kept →
    (∀ j, j ∈ S ↔ (j : ℕ) ∈ kept ∧ w j < w i) → WorkAll (performAll G (S.map (ops[·])).flatten) ops[i]
  apart : ∀ (S : List (Fin ops.length)) (i j : Fin ops.length), S.Nodup → (i : ℕ) ∈ kept → (j : ℕ) ∈ kept → i ≠ j →
    w i = w j → (∀ l, l ∈ S ↔ (l : ℕ) ∈ kept ∧ w l < w i) →
    ¬ ∃ r ∈ ops[i], ∃ r' ∈ ops[j], Meet (performAll G (S.map (ops[·])).flatten) r r'

/-- **The rows of one tick.** Window `a` has the ticks from `a * M`, and every kept operation stays inside its window. -/
theorem win_works {G : Links α} {ops : List (List (Row α))} {B M : ℕ} (hG : ∃ T, Full T ∧ Realizes T G)
    (hn : (ops.flatten.flatten.map cut).Nodup) (hcG : ∀ v ∈ ops.flatten.flatten, cut v ∈ G)
    (hne : ∀ r ∈ ops.flatten, r ≠ []) {w : ℕ → ℕ} {kept : Set ℕ} (hw : Windowed G ops B w kept)
    (s : ℕ → ℕ) (hs : ∀ i ∈ kept, s i + B ≤ M)
    (c : ℕ) (W : Set (Row α))
    (hW : ∀ r ∈ W, ∃ i : Fin ops.length, (i : ℕ) ∈ kept ∧ ∃ k, RowAt ops i k r ∧ w i * M + s i + k ≤ c)
    (hW' : ∀ i : Fin ops.length, (i : ℕ) ∈ kept → ∀ k r, RowAt ops i k r → w i * M + s i + k < c → r ∈ W)
    {X : Links α} (hX : X ⊆ st G W) (hXr : ∃ T, Full T ∧ Realizes T X)
    {i : Fin ops.length} (hi : (i : ℕ) ∈ kept) {k : ℕ} {r : Row α} (hr : RowAt ops i k r) (hc : w i * M + s i + k = c)
    (hrW : r ∉ W) (hcut : cuts r ⊆ X) :
    Works X r ∧ ∀ j : Fin ops.length, (j : ℕ) ∈ kept → ∀ m r', RowAt ops j m r' → w j * M + s j + m = c → r' ∉ W →
      r' ≠ r → ¬ Meet X r r' := by
  classical
  have hM : Matching G := .of_real hG
  have rowcut : ∀ {i k r}, RowAt ops i k r → ∀ v ∈ r, cut v ∈ G := fun h v hv =>
    hcG v (List.mem_flatten.2 ⟨_, mem_ops.2 ⟨_, _, h⟩, hv⟩)
  have rownd : ∀ {i k r}, RowAt ops i k r → (r.map cut).Nodup := fun h =>
    List.Nodup.sublist ((List.sublist_flatten_of_mem (mem_ops.2 ⟨_, _, h⟩)).map _) hn
  have hlen : ∀ i : Fin ops.length, ops[i].length ≤ B := fun i =>
    (length_le_flatten fun r hr => hne r (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩)).trans
      (hw.size _ (List.getElem_mem i.2))
  -- a row lies inside the window of its operation
  have inwin : ∀ {j : Fin ops.length} {m r'}, (j : ℕ) ∈ kept → RowAt ops j m r' → s j + m < M := fun {j m r'} hj h => by
    have := h.lt; have := hlen j; have := hs j hj; omega
  -- the kept operations of earlier windows
  let S : List (Fin ops.length) := (List.finRange ops.length).filter fun j => decide ((j : ℕ) ∈ kept ∧ w j < w i)
  have hSmem : ∀ j, j ∈ S ↔ (j : ℕ) ∈ kept ∧ w j < w i := by intro j; simp [S]
  have hSn : S.Nodup := (List.nodup_finRange _).filter _
  have hSW : ∀ j ∈ S, ∀ r' ∈ ops[j], r' ∈ W := by
    intro j hj r' hr'
    obtain ⟨h1, h2⟩ := (hSmem j).1 hj
    obtain ⟨m, hm⟩ := exists_rowAt hr'
    refine hW' j h1 m r' hm ?_
    have h3 := inwin h1 hm
    have h4 : (w j + 1) * M ≤ w i * M := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h4
    omega
  have hiS : ∀ {j m r'}, RowAt ops j m r' → r' ∉ W → j ∉ S := fun h h' h'' => h' (hSW _ h'' _ h.mem)
  have hiS' : i ∉ S := hiS hr hrW
  -- operations that are under way at the same time
  have hact : ∀ j : Fin ops.length, (j : ℕ) ∈ kept → j ∉ S → j ≠ i →
      (∃ m r', RowAt ops j m r' ∧ w j * M + s j + m ≤ c) →
      ¬ ∃ r ∈ ops[i], ∃ r' ∈ ops[j], Meet (performAll G (S.map (ops[·])).flatten) r r' := by
    rintro j hj hjS hji ⟨m, r', hr', hm⟩
    refine hw.apart S i j hSn hi hj (Ne.symm hji) ?_ hSmem
    have h1 : w i ≤ w j := by
      by_contra hcon
      exact hjS ((hSmem j).2 ⟨hj, by omega⟩)
    refine le_antisymm h1 ?_
    by_contra hcon
    have h2 : (w i + 1) * M ≤ w j * M := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 := inwin hi hr
    omega
  set RS : List (Row α) := (S.map (ops[·])).flatten with hRS
  have hRSmem : ∀ r', r' ∈ RS ↔ ∃ j ∈ S, r' ∈ ops[j] := by
    intro r'; simp only [hRS, List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩
  have hRSat : ∀ r' ∈ RS, ∃ j ∈ S, ∃ m, RowAt ops j m r' := by
    intro r' h
    obtain ⟨j, hj, h⟩ := (hRSmem r').1 h
    obtain ⟨m, hm⟩ := exists_rowAt h
    exact ⟨j, hj, m, hm⟩
  have hGS : performAll G RS = st G {r | r ∈ RS} := by
    refine performAll_eq hM _ ?_ ?_
    · intro r' h
      obtain ⟨j, -, m, hm⟩ := hRSat r' h
      rintro _ ⟨v, hv, rfl⟩; exact rowcut hm v hv
    · intro r' h
      obtain ⟨j, -, m, hm⟩ := hRSat r' h
      exact rownd hm
  set GS := performAll G RS with hGSdef
  have hk := hr.lt
  have hrk : ops[i][k] = r := by
    have := List.getElem?_eq_some_iff.1 hr
    exact this.2
  have htake : ops[i] = ops[i].take k ++ r :: ops[i].drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k ops[i], List.drop_eq_getElem_cons hk, hrk]
  have htakeAt : ∀ r' ∈ ops[i].take k, ∃ m < k, RowAt ops i m r' := by
    intro r' h
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h
    have hm' : m < k := by
      have := List.length_take_le k ops[i]; omega
    refine ⟨m, hm', ?_⟩
    rw [List.getElem_take]
    exact List.getElem?_eq_getElem (by omega)
  -- the row works after the earlier windows and the earlier rows of its own operation
  have hY : Works (performAll G (RS ++ ops[i].take k)) r := by
    have h1 := hw.works S i hSn hi hSmem
    rw [htake] at h1
    have h2 := workAll_mid _ h1
    rwa [performAll, List.foldl_append]
  have hYe : performAll G (RS ++ ops[i].take k) = st G {r | r ∈ RS ++ ops[i].take k} := by
    refine performAll_eq hM _ ?_ ?_
    · intro r' h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j, -, m, hm⟩ := hRSat r' h
        rintro _ ⟨v, hv, rfl⟩; exact rowcut hm v hv
      · obtain ⟨m, -, hm⟩ := htakeAt r' h
        rintro _ ⟨v, hv, rfl⟩; exact rowcut hm v hv
    · intro r' h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j, -, m, hm⟩ := hRSat r' h
        exact rownd hm
      · obtain ⟨m, -, hm⟩ := htakeAt r' h
        exact rownd hm
  -- cuts of other operations are still there
  have hcutS : ∀ {j m r'}, RowAt ops j m r' → j ∉ S → cuts r' ⊆ GS := by
    rintro j m r' h hj _ ⟨v, hv, rfl⟩
    rw [hGS]
    refine Or.inl ⟨rowcut h v hv, ?_⟩
    rintro r'' hr'' ⟨u, hu, e⟩
    obtain ⟨j', hj', m', hm'⟩ := hRSat r'' hr''
    exact hj ((rowAt_unique hn h hm' hv hu e).1 ▸ hj')
  let V : α → Prop := fun a => ∃ r₁ ∈ ops[i], ∃ v ∈ r₁, SamePiece GS v.1.1 a
  have key : ∀ e f : End α, s(e, f) ∈ X → V e.1 → s(e, f) ∈ st G {r | r ∈ RS ++ ops[i].take k} ∧ V f.1 := by
    rintro e f hl ⟨r₁, h1, v₁, hv₁, h2⟩
    have viaGS : s(e, f) ∈ GS → V f.1 := fun h => ⟨r₁, h1, v₁, hv₁, h2.trans' (.link h)⟩
    rcases hX hl with ⟨h3, h4⟩ | ⟨r₂, h3, h4⟩
    · refine ⟨Or.inl ⟨h3, fun r' hr' => h4 r' ?_⟩, viaGS ?_⟩
      · rcases List.mem_append.1 hr' with h | h
        · obtain ⟨j, hj, h⟩ := (hRSmem r').1 h
          exact hSW j hj r' h
        · obtain ⟨m, hm, h⟩ := htakeAt r' h
          exact hW' i hi m r' h (by omega)
      · rw [hGS]
        refine Or.inl ⟨h3, fun r' hr' => h4 r' ?_⟩
        obtain ⟨j, hj, h⟩ := (hRSmem r').1 hr'
        exact hSW j hj r' h
    · obtain ⟨j, hj, m, hm, hmc⟩ := hW r₂ h3
      by_cases hjS : j ∈ S
      · have h5 : r₂ ∈ RS := (hRSmem r₂).2 ⟨j, hjS, hm.mem⟩
        refine ⟨Or.inr ⟨r₂, List.mem_append_left _ h5, h4⟩, viaGS ?_⟩
        rw [hGS]; exact Or.inr ⟨r₂, h5, h4⟩
      · obtain ⟨⟨u, hu, hu'⟩, ⟨u', hu1, hu2⟩⟩ := contact_ends h4
        by_cases hji : j = i
        · subst hji
          have hmk : m < k := by
            rcases Nat.lt_or_ge m k with h | h
            · exact h
            · have : m = k := by omega
              subst this
              have : r₂ = r := Option.some_inj.1 (hm.symm.trans hr)
              exact absurd (this ▸ h3) hrW
          refine ⟨Or.inr ⟨r₂, List.mem_append_right _ ?_, h4⟩, r₂, hm.mem, u', hu1,
            piece_end (hcutS hm hjS) hu1 hu2⟩
          have := List.getElem?_eq_some_iff.1 hm
          exact List.mem_iff_getElem?.2 ⟨m, by rw [List.getElem?_take_of_lt hmk]; exact hm⟩
        · refine absurd ?_ (hact j hj hjS hji ⟨m, r₂, hm, hmc⟩)
          refine ⟨r₁, h1, r₂, hm.mem, v₁, hv₁, u, hu, ?_⟩
          exact h2.trans' (piece_end (hcutS hm hjS) hu hu').symm'
  refine ⟨?_, ?_⟩
  · rw [hYe] at hY
    exact works_local V (fun v hv => ⟨⟨r, hr.mem, v, hv, .refl' _⟩,
      ⟨r, hr.mem, v, hv, piece_cut (hcutS hr hiS') hv⟩⟩) hXr hcut key hY
  · rintro j hj m r' hr' hm hr'W hrr ⟨v, hv, v', hv', h⟩
    have hji : j ≠ i := by
      rintro rfl
      have : m = k := by omega
      subst this
      exact hrr (Option.some_inj.1 (hr'.symm.trans hr))
    obtain ⟨r₁, h1, v₁, hv₁, h2⟩ := (h.closed V (fun e f h h' => (key e f h h').2)).1
      ⟨r, hr.mem, v, hv, .refl' _⟩
    exact hact j hj (hiS hr' hr'W) hji ⟨m, r', hr', by omega⟩ ⟨r₁, h1, r', hr'.mem, v₁, hv₁, v', hv', h2⟩

/-- **The first plan on the clock.** -/
theorem win_sched [Fintype α] {G F E : Links α} {ops : List (List (Row α))} {B M T N : ℕ} (hG : ∃ T, Full T ∧ Realizes T G)
    (h : IsPlan G F E ops) {w : ℕ → ℕ} {kept : Set ℕ} (hw : Windowed G ops B w kept) (hN : ops.length ≤ N)
    (s : ℕ → ℕ) (hs : ∀ i ∈ kept, s i + B ≤ M) (hT : ∀ i ∈ kept, w i < T)
    (lost : Finset ℕ) (hl : ∀ i < N, i ∉ kept → i ∈ lost) :
    ∃ (𝓡 : Finset (Row α)) (cl : Row α → ℕ), Sched G 𝓡 cl B (T * M) ∧ (∀ r ∈ 𝓡, r ∈ ops.flatten) ∧
      (∀ i : Fin ops.length, (i : ℕ) ∈ kept → ∀ k r, RowAt ops i k r → r ∈ 𝓡 ∧ cl r = w i * M + s i + k) ∧
      (G \ (F ∪ {l | ∃ r ∈ 𝓡, l ∈ cuts r})).ncard ≤ B * lost.card ∧
      (E \ {l | ∃ r ∈ 𝓡, l ∈ contacts r}).ncard ≤ B * lost.card := by
  classical
  have hS := plan_sep h
  have rowmem : ∀ {i k r}, RowAt ops i k r → r ∈ ops.flatten := fun h => mem_ops.2 ⟨_, _, h⟩
  have uniq : ∀ {i j k m r}, RowAt ops i k r → RowAt ops j m r → i = j ∧ k = m := by
    intro i j k m r h1 h2
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (h.nonempty r (rowmem h1))
    exact rowAt_unique h.once h1 h2 hv hv rfl
  let 𝓡 := ops.flatten.toFinset.filter fun r => ∃ i : Fin ops.length, (i : ℕ) ∈ kept ∧ r ∈ ops[i]
  let cl : Row α → ℕ := fun r => if h : ∃ (i : Fin ops.length) (k : ℕ), RowAt ops i k r then
    w h.choose * M + s h.choose + h.choose_spec.choose else 0
  have hcl : ∀ (i : Fin ops.length) k r, RowAt ops i k r → cl r = w i * M + s i + k := by
    intro i k r h1
    have hex : ∃ (i : Fin ops.length) (k : ℕ), RowAt ops i k r := ⟨i, k, h1⟩
    simp only [cl, dif_pos hex]
    obtain ⟨h2, h3⟩ := uniq hex.choose_spec.choose_spec h1
    rw [h3, h2]
  have h𝓡 : ∀ r, r ∈ 𝓡 ↔ ∃ i : Fin ops.length, (i : ℕ) ∈ kept ∧ r ∈ ops[i] := by
    intro r
    simp only [𝓡, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
    rintro ⟨i, -, hr⟩
    exact List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩
  have hat : ∀ r ∈ 𝓡, ∃ i : Fin ops.length, (i : ℕ) ∈ kept ∧ ∃ k, RowAt ops i k r := by
    intro r hr
    obtain ⟨i, hi, hr⟩ := (h𝓡 r).1 hr
    obtain ⟨k, hk⟩ := exists_rowAt hr
    exact ⟨i, hi, k, hk⟩
  have hfl : ∀ r ∈ 𝓡, r ∈ ops.flatten := fun r hr => by
    obtain ⟨i, -, k, hk⟩ := hat r hr; exact rowmem hk
  have hlen : ∀ i : Fin ops.length, ops[i].length ≤ B := fun i =>
    (length_le_flatten fun r hr => h.nonempty r (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩)).trans
      (hw.size _ (List.getElem_mem i.2))
  refine ⟨𝓡, cl, ⟨hG, fun r hr => h.nonempty r (hfl r hr), ?_, hS.mono fun r hr => hfl r hr, ?_, ?_⟩, hfl,
    fun i hi k r h1 => ⟨(h𝓡 r).2 ⟨i, hi, h1.mem⟩, hcl i k r h1⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, -, hr⟩ := (h𝓡 r).1 hr
    exact (List.sublist_flatten_of_mem hr).length_le.trans (hw.size _ (List.getElem_mem i.2))
  · intro r hr
    obtain ⟨i, hi, k, hk⟩ := hat r hr
    rw [hcl i k r hk]
    have h1 := hk.lt; have h2 := hlen i; have h3 := hs i hi
    have h4 : (w i + 1) * M ≤ T * M := Nat.mul_le_mul_right _ (hT i hi)
    rw [Nat.add_mul, Nat.one_mul] at h4
    omega
  · intro c W X hW hW' hX hXr r hr hrc hrW hcut
    obtain ⟨i, hi, k, hk⟩ := hat r hr
    obtain ⟨h1, h2⟩ := win_works hG h.once (fun v hv => ((h.all _).2 ⟨v, hv, rfl⟩).1) h.nonempty hw
      s hs c W (by
        intro r' hr'
        obtain ⟨h1, h2⟩ := hW r' hr'
        obtain ⟨j, hj, m, hm⟩ := hat r' h1
        exact ⟨j, hj, m, hm, by rw [← hcl j m r' hm]; exact h2⟩) (by
        intro j hj m r' hm hlt
        exact hW' r' ((h𝓡 r').2 ⟨j, hj, hm.mem⟩) (by rw [hcl j m r' hm]; exact hlt))
      hX hXr hi hk (by rw [← hcl i k r hk]; exact hrc) hrW hcut
    refine ⟨h1, fun r' hr' hrc' hrW' hne => ?_⟩
    obtain ⟨j, hj, m, hm⟩ := hat r' hr'
    exact h2 j hj m r' hm (by rw [← hcl j m r' hm]; exact hrc') hrW' hne
  all_goals
    have hrow𝓡 : ∀ r ∈ ops.flatten, r ∈ 𝓡 ∨ ∃ i ∈ lost, ∃ hi : i < ops.length, r ∈ ops[i] := by
      intro r hr
      obtain ⟨i, m, hm⟩ := mem_ops.1 hr
      by_cases hb : (i : ℕ) ∈ kept
      · exact Or.inl ((h𝓡 r).2 ⟨i, hb, hm.mem⟩)
      · exact Or.inr ⟨i, hl i (i.2.trans_le hN) hb, i.2, hm.mem⟩
    have hcount : ∀ (f : List (Row α) → List (Sym2 (End α))), (∀ o ∈ ops, (f o).length ≤ B) → ∀ A : Links α,
        (∀ l ∈ A, ∃ i ∈ lost, ∃ hi : i < ops.length, l ∈ f ops[i]) → A.ncard ≤ B * lost.card := by
      intro f hf A hA
      let g : ℕ → Finset (Sym2 (End α)) := fun i => if hi : i < ops.length then (f ops[i]).toFinset else ∅
      have h4 : A ⊆ ((lost.biUnion g : Finset (Sym2 (End α))) : Set _) := by
        intro l hl
        obtain ⟨i, hi, hi', h5⟩ := hA l hl
        refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, ?_⟩)
        simp only [g, dite_eq_left hi', List.mem_toFinset]; exact h5
      refine (Set.ncard_le_ncard h4 (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset, mul_comm]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun i _ => ?_
      simp only [g]
      split_ifs with hi
      · exact (List.toFinset_card_le _).trans (hf _ (List.getElem_mem hi))
      · simp
  · refine hcount (fun o => o.flatten.map cut) (fun o ho => by
      rw [List.length_map]; exact hw.size o ho) _ ?_
    rintro l ⟨hl, hl'⟩
    obtain ⟨v, hv, rfl⟩ := (h.all l).1 ⟨hl, fun h => hl' (Or.inl h)⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    rcases hrow𝓡 r hr with h4 | ⟨i, hi, hi', h4⟩
    · exact absurd (Or.inr ⟨r, h4, cut_mem hv⟩) hl'
    · exact ⟨i, hi, hi', List.mem_map.2 ⟨v, List.mem_flatten.2 ⟨r, h4, hv⟩, rfl⟩⟩
  · refine hcount (fun o => o.flatMap contacts)
      (fun o ho => (flatMap_contacts_length o).trans (hw.size o ho)) _ ?_
    rintro l ⟨hl, hl'⟩
    obtain ⟨r, hr, hv⟩ := (h.contacts l).1 hl
    rcases hrow𝓡 r hr with h4 | ⟨i, hi, hi', h4⟩
    · exact absurd ⟨r, h4, hv⟩ hl'
    · exact ⟨i, hi, hi', List.mem_flatMap.2 ⟨r, h4, hv⟩⟩

end Pancake.FT
