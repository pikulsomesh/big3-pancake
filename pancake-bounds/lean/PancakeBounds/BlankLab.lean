import PancakeBounds.BlankBasic

/-!
# Renaming a few letters

`Lab X` are the signed renamings of the letters of `X`. There are `wt X.card = 2 ^ |X| * |X| !` of them. For every signed order `W`
of all letters exactly one of them puts the letters of `X` into a given order `w` (`exists_unique_lab`), and this takes at most
`6 |X| + 3` flips (`relabel_near`). Counting the pairs of a renaming and an order in two ways gives:

* one order in `wt X.card` has `X` in order `w` (`card_res`), and disjoint sets are independent (`card_res₂`);
* fixing the order of `X` changes the mean of a quantity that one flip changes by at most one by at most `6 |X| + 3` (`mean_one`).
-/

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset

variable {S : Type}

/-- rename the letters: `x` becomes `g.1 x`, turned over if `g.2 x` -/
def relabel (g : Equiv.Perm S × (S → Bool)) (W : Stack S) : Stack S := W.map fun x => (g.1 x.1, xor x.2 (g.2 x.1))

open Classical in
/-- the signed renamings that only move letters of `X` -/
noncomputable def Lab [Fintype S] (X : Finset S) : Finset (Equiv.Perm S × (S → Bool)) :=
  univ.filter fun g => ∀ s ∉ X, g.1 s = s ∧ g.2 s = false

private theorem mem_Lab [Fintype S] {X : Finset S} {g : Equiv.Perm S × (S → Bool)} :
    g ∈ Lab X ↔ ∀ s ∉ X, g.1 s = s ∧ g.2 s = false := by simp [Lab]

/-- the number of signed renamings of `X` -/
theorem lab_card [Fintype S] (X : Finset S) : (Lab X).card = wt X.card := by
  classical
  have h1 : Lab X = ({σ : Equiv.Perm S | ∀ s, ¬ s ∈ X → σ s = s} : Finset _) ×ˢ
      Fintype.piFinset fun s => if s ∈ X then (univ : Finset Bool) else {false} := by
    ext ⟨σ, f⟩
    simp only [mem_Lab, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨fun s hs => (h s hs).1, fun s => ?_⟩
      by_cases hs : s ∈ X
      · simp [hs]
      · simp [hs, (h s hs).2]
    · rintro ⟨h, h'⟩ s hs
      have := h' s
      exact ⟨h s hs, by simpa [hs] using this⟩
  have h2 : ({σ : Equiv.Perm S | ∀ s, ¬ s ∈ X → σ s = s} : Finset _).card = X.card.factorial := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm fun s => s ∈ X), Fintype.card_perm,
      Fintype.card_coe]
  rw [h1, Finset.card_product, h2, Fintype.card_piFinset, wt, mul_comm]
  congr 1
  have h3 : ∀ s, (if s ∈ X then (univ : Finset Bool) else {false}).card = if s ∈ X then 2 else 1 := by
    intro s; split_ifs <;> simp
  simp only [h3]
  rw [Finset.prod_ite]
  simp

/-! ### Renaming a stack -/

private theorem relabel_fst (g : Equiv.Perm S × (S → Bool)) (W : Stack S) :
    (relabel g W).map Prod.fst = (W.map Prod.fst).map g.1 := by
  simp [relabel, Function.comp_def]

theorem relabel_full {g : Equiv.Perm S × (S → Bool)} {W : Stack S} : Full (relabel g W) ↔ Full W := by
  unfold Full
  rw [relabel_fst, List.nodup_map_iff g.1.injective]
  refine and_congr Iff.rfl ⟨fun h a => ?_, fun h a => ?_⟩
  · exact (List.mem_map_of_injective g.1.injective).1 (h (g.1 a))
  · exact List.mem_map.2 ⟨g.1.symm a, h _, by simp⟩

theorem relabel_inj (g : Equiv.Perm S × (S → Bool)) : Function.Injective (relabel g) := by
  refine List.map_injective_iff.2 ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have := g.1.injective h1
  subst this
  simpa using h2

/-- the renaming that undoes `g` -/
private theorem relabel_undo (g : Equiv.Perm S × (S → Bool)) (W : Stack S) :
    relabel g (relabel (g.1.symm, fun s => g.2 (g.1.symm s)) W) = W := by
  simp [relabel, Function.comp_def]

theorem relabel_surj (g : Equiv.Perm S × (S → Bool)) {W : Stack S} (h : Full W) : ∃ V, Full V ∧ relabel g V = W :=
  ⟨_, relabel_full.2 h, relabel_undo g W⟩

/-- a renaming of `X` maps `X` to itself -/
private theorem lab_mem [Fintype S] {X : Finset S} {g : Equiv.Perm S × (S → Bool)} (hg : g ∈ Lab X) (s : S) :
    g.1 s ∈ X ↔ s ∈ X := by
  have hg := mem_Lab.1 hg
  constructor
  · intro h
    by_contra hs
    rw [(hg s hs).1] at h
    exact hs h
  · intro h
    by_contra hs
    have := g.1.injective (hg _ hs).1
    rw [this] at hs
    exact hs h

/-- renaming letters outside `X'` does not change the order of `X'` -/
theorem res_relabel [Fintype S] {X X' : Finset S} (h : Disjoint X X') {g : Equiv.Perm S × (S → Bool)} (hg : g ∈ Lab X) (W : Stack S) :
    res X' (relabel g W) = res X' W := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    have e : relabel g (x :: W) = (g.1 x.1, xor x.2 (g.2 x.1)) :: relabel g W := rfl
    rw [e]
    unfold res at ih ⊢
    rw [List.filter_cons, List.filter_cons, ih]
    by_cases hx : x.1 ∈ X
    · have h1 : x.1 ∉ X' := Finset.disjoint_left.1 h hx
      have h2 : g.1 x.1 ∉ X' := Finset.disjoint_left.1 h ((lab_mem hg _).2 hx)
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := mem_Lab.1 hg _ hx
      rw [h1, h2, Bool.xor_false]

/-- a renaming of `X` only renames the part with letters in `X` -/
private theorem res_lab [Fintype S] {X : Finset S} {g : Equiv.Perm S × (S → Bool)} (hg : g ∈ Lab X) (W : Stack S) :
    res X (relabel g W) = relabel g (res X W) := by
  unfold res relabel
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp [lab_mem hg]

/-! ### One renaming for each order -/

private theorem res_order {X : Finset S} {W : Stack S} (hW : Full W) : OrderOf X (res X W) := by
  classical
  have e : (res X W).map Prod.fst = (W.map Prod.fst).filter fun a => decide (a ∈ X) := by
    unfold res
    rw [List.filter_map]
    rfl
  unfold OrderOf
  rw [e]
  exact ⟨hW.1.filter _, fun a => by simp [hW.2 a]⟩

private theorem order_length {X : Finset S} {w : Stack S} (h : OrderOf X w) : w.length = X.card := by
  classical
  have h1 : (w.map Prod.fst).toFinset = X := by ext a; simpa using h.2 a
  rw [← h1, List.toFinset_card_of_nodup h.1, List.length_map]

/-- some renaming of `X` leads from one order of `X` to another -/
private theorem exists_lab [Fintype S] {X : Finset S} {u w : Stack S} (hu : OrderOf X u) (hw : OrderOf X w) :
    ∃ g ∈ Lab X, relabel g u = w := by
  classical
  have hl : u.length = w.length := (order_length hu).trans (order_length hw).symm
  -- the entries of `u` and of `w` at the place where `u` has the letter `s`
  let i : S → ℕ := fun s => (u.map Prod.fst).idxOf s
  let p : S → End S := fun s => (u[i s]?).getD (s, false)
  let q : S → End S := fun s => (w[i s]?).getD (s, false)
  have h1 : ∀ s ∉ X, p s = (s, false) ∧ q s = (s, false) := by
    intro s hs
    have h0 : i s = u.length := by
      have := List.idxOf_eq_length fun h => hs ((hu.2 s).1 h)
      simpa [i] using this
    constructor
    · simp [p, h0]
    · simp [q, h0, hl]
  have h2 : ∀ k (hk : k < u.length), i u[k].1 = k := by
    intro k hk
    have := hu.1.idxOf_getElem k (by simpa using hk)
    simpa [i] using this
  have h3 : ∀ s ∈ X, ∃ k, ∃ hk : k < u.length, u[k].1 = s := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hu.2 s).2 hs)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact ⟨k, hk, rfl⟩
  have h4 : ∀ k (hk : k < u.length), p u[k].1 = u[k] ∧ q u[k].1 = w[k]'(hl ▸ hk) := by
    intro k hk
    have hk' : k < w.length := hl ▸ hk
    simp only [p, q, h2 k hk, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.getD_some, and_self]
  have h5 : ∀ s ∈ X, (q s).1 ∈ X := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := h3 s hs
    rw [(h4 k hk).2]
    exact (hw.2 _).1 (List.mem_map_of_mem (List.getElem_mem _))
  have h6 : Function.Injective fun s => (q s).1 := by
    intro s t h
    simp only at h
    by_cases hs : s ∈ X <;> by_cases ht : t ∈ X
    · obtain ⟨k, hk, rfl⟩ := h3 s hs
      obtain ⟨k', hk', rfl⟩ := h3 t ht
      rw [(h4 k hk).2, (h4 k' hk').2] at h
      have : k = k' := (hw.1.getElem_inj_iff (hi := by simpa using hl ▸ hk) (hj := by simpa using hl ▸ hk')).1 (by simpa using h)
      subst this
      rfl
    · have h7 := h5 s hs
      rw [h, (h1 t ht).2] at h7
      exact absurd h7 ht
    · have h7 := h5 t ht
      rw [← h, (h1 s hs).2] at h7
      exact absurd h7 hs
    · rwa [(h1 s hs).2, (h1 t ht).2] at h
  refine ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h6), fun s => xor (p s).2 (q s).2), ?_, ?_⟩
  · refine mem_Lab.2 fun s hs => ?_
    simp [h1 s hs]
  · refine List.ext_getElem (by simp [relabel, hl]) fun k hk hk' => ?_
    have hk2 : k < u.length := by simpa [relabel] using hk
    simp [relabel, h4 k hk2]

/-- exactly one renaming of the letters of `X` puts them into the order `w` -/
theorem exists_unique_lab [Fintype S] {X : Finset S} {w W : Stack S} (hw : OrderOf X w) (hW : Full W) :
    ∃ g ∈ Lab X, res X (relabel g W) = w ∧ ∀ g' ∈ Lab X, res X (relabel g' W) = w → g' = g := by
  have hu := res_order (X := X) hW
  obtain ⟨g, hg, h⟩ := exists_lab hu hw
  refine ⟨g, hg, by rw [res_lab hg, h], fun g' hg' h' => ?_⟩
  rw [res_lab hg', ← h] at h'
  have h1 := List.map_inj_left.1 h'
  have h2 : ∀ s, g'.1 s = g.1 s ∧ g'.2 s = g.2 s := by
    intro s
    by_cases hs : s ∈ X
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hu.2 s).2 hs)
      simpa using h1 x hx
    · obtain ⟨a, b⟩ := mem_Lab.1 hg s hs
      obtain ⟨a', b'⟩ := mem_Lab.1 hg' s hs
      exact ⟨a'.trans a.symm, b'.trans b.symm⟩
  exact Prod.ext (Equiv.ext fun s => (h2 s).1) (funext fun s => (h2 s).2)

/-! ### The cost of a renaming -/

/-- every end lies in at most one link -/
private theorem links_at {T : Stack S} (hT : (T.map Prod.fst).Nodup) {l l' : Sym2 (End S)} {e : End S} (h : l ∈ links T)
    (h' : l' ∈ links T) (he : e ∈ l) (he' : e ∈ l') : l = l' := by
  obtain ⟨f, rfl⟩ := Sym2.mem_iff_exists.1 he
  obtain ⟨f', rfl⟩ := Sym2.mem_iff_exists.1 he'
  rw [links_unique hT h h']

/-- a new link has an end at a letter of `X` -/
private theorem relabel_links [Fintype S] {X : Finset S} {g : Equiv.Perm S × (S → Bool)} (hg : g ∈ Lab X) {W : Stack S}
    {l : Sym2 (End S)} (h : l ∈ links (relabel g W)) (h' : l ∉ links W) : ∃ e ∈ l, e.1 ∈ X := by
  obtain ⟨A, x, y, B, h1, rfl⟩ := links_iff.1 h
  obtain ⟨A₀, R, rfl, rfl, hR⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨x₀, R', rfl, rfl, hR'⟩ := List.map_eq_cons_iff.1 hR
  obtain ⟨y₀, B₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hR'
  by_contra hn
  have hx : x₀.1 ∉ X := fun h => hn ⟨_, Sym2.mem_mk_left _ _, (lab_mem hg _).2 h⟩
  have hy : y₀.1 ∉ X := fun h => hn ⟨_, Sym2.mem_mk_right _ _, (lab_mem hg _).2 h⟩
  refine h' (links_iff.2 ⟨A₀, x₀, y₀, B₀, rfl, ?_⟩)
  simp [mem_Lab.1 hg _ hx, mem_Lab.1 hg _ hy]

/-- a renaming of few letters costs few flips -/
theorem relabel_near [Fintype S] {X : Finset S} {g : Equiv.Perm S × (S → Bool)} (hg : g ∈ Lab X) {W : Stack S} (hW : Full W) :
    ∃ m ≤ 6 * X.card + 3, SReach m W (relabel g W) := by
  classical
  have hF : Full (relabel g W) := relabel_full.2 hW
  obtain ⟨m, h1, h2⟩ := near_sort hW hF
  -- the link at a given end
  let f : End S → Sym2 (End S) := fun e => if h : ∃ l ∈ links (relabel g W), e ∈ l then h.choose else s(e, e)
  have h3 : links (relabel g W) \ links W ⊆ f '' ((X ×ˢ (univ : Finset Bool) : Finset (End S)) : Set (End S)) := by
    rintro l ⟨hl, hl'⟩
    obtain ⟨e, he, hX⟩ := relabel_links hg hl hl'
    refine ⟨e, by simpa using hX, ?_⟩
    have h : ∃ l ∈ links (relabel g W), e ∈ l := ⟨l, hl, he⟩
    simp only [f, dite_eq_left h]
    exact links_at hF.1 h.choose_spec.1 hl h.choose_spec.2 he
  have h4 : (links (relabel g W) \ links W).ncard ≤ X.card * 2 := by
    refine (Set.ncard_le_ncard h3 (Set.toFinite _)).trans ((Set.ncard_image_le (Set.toFinite _)).trans ?_)
    rw [Set.ncard_coe_finset, Finset.card_product]
    simp
  exact ⟨m, by omega, h1⟩

/-- `m` flips change such a quantity by at most `m` -/
theorem lip_reach {D : Stack S → ℚ} (hD : Lip D) {m : ℕ} {W W' : Stack S} (h : SReach m W W') : |D W - D W'| ≤ m := by
  induction h with
  | refl T => simp
  | @step m T' A B _ ih =>
    have h1 := hD A B
    have h2 := abs_sub_le (D (A ++ B)) (D (rv A ++ B)) (D T')
    push_cast
    linarith

/-! ### Counting in two ways -/

/-- renaming the letters permutes the signed orders -/
private theorem sum_relabel [Fintype S] (g : Equiv.Perm S × (S → Bool)) (F : Stack S → ℚ) :
    ∑ W ∈ allSt S, F (relabel g W) = ∑ W ∈ allSt S, F W := by
  refine Finset.sum_nbij (relabel g) (fun W hW => ?_) (fun V _ W _ h => relabel_inj g h) (fun W hW => ?_) fun _ _ => rfl
  · exact mem_allSt.2 (relabel_full.2 (mem_allSt.1 hW))
  · obtain ⟨V, hV, rfl⟩ := relabel_surj g (mem_allSt.1 (Finset.mem_coe.1 hW))
    exact ⟨V, Finset.mem_coe.2 (mem_allSt.2 hV), rfl⟩

open Classical in
/-- **Double count.** The sum over the orders with `X` in order `w` is, up to the factor `wt X.card`, a sum over all orders `W`:
each `W` is replaced by its renaming `relabel (γ W) W` that has `X` in order `w`. -/
private theorem sum_res [Fintype S] {X : Finset S} {w : Stack S} (hw : OrderOf X w) (F : Stack S → ℚ) :
    ∃ γ : Stack S → Equiv.Perm S × (S → Bool), (∀ W, Full W → γ W ∈ Lab X) ∧
      (∑ W ∈ (allSt S).filter (fun W => res X W = w), F W) * wt X.card = ∑ W ∈ allSt S, F (relabel (γ W) W) := by
  have h0 : ∀ W : Stack S, ∃ g, Full W → g ∈ Lab X ∧ res X (relabel g W) = w ∧
      ∀ g' ∈ Lab X, res X (relabel g' W) = w → g' = g := by
    intro W
    by_cases hW : Full W
    · obtain ⟨g, h⟩ := exists_unique_lab hw hW
      exact ⟨g, fun _ => h⟩
    · exact ⟨(1, fun _ => false), fun h => absurd h hW⟩
  choose γ hγ using h0
  refine ⟨γ, fun W hW => (hγ W hW).1, ?_⟩
  symm
  calc ∑ W ∈ allSt S, F (relabel (γ W) W)
      = ∑ W ∈ allSt S, ∑ g ∈ Lab X, if res X (relabel g W) = w then F (relabel g W) else 0 := by
        refine Finset.sum_congr rfl fun W hW => ?_
        obtain ⟨h1, h2, h3⟩ := hγ W (mem_allSt.1 hW)
        rw [Finset.sum_eq_single (γ W)]
        · rw [ite_eq_left h2]
        · intro g hg hne
          rw [ite_eq_right fun h => hne (h3 g hg h)]
        · exact fun h => absurd h1 h
    _ = ∑ g ∈ Lab X, ∑ W ∈ allSt S, if res X (relabel g W) = w then F (relabel g W) else 0 := Finset.sum_comm
    _ = ∑ g ∈ Lab X, ∑ W ∈ allSt S, if res X W = w then F W else 0 :=
        Finset.sum_congr rfl fun g _ => sum_relabel g fun W => if res X W = w then F W else 0
    _ = (∑ W ∈ (allSt S).filter (fun W => res X W = w), F W) * wt X.card := by
        rw [Finset.sum_const, lab_card, nsmul_eq_mul, Finset.sum_filter, mul_comm]

open Classical in
/-- the orders with `X` in order `w` are one part in `wt X.card` -/
theorem card_res [Fintype S] {X : Finset S} {w : Stack S} (h : OrderOf X w) :
    ((allSt S).filter fun W => res X W = w).card * wt X.card = (allSt S).card := by
  obtain ⟨γ, -, h1⟩ := sum_res h fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  exact_mod_cast h1

open Classical in
/-- orders of disjoint sets are independent -/
theorem card_res₂ [Fintype S] {X X' : Finset S} (hX : Disjoint X X') {w w' : Stack S} (h : OrderOf X w) (h' : OrderOf X' w') :
    ((allSt S).filter fun W => res X W = w ∧ res X' W = w').card * (wt X.card * wt X'.card) = (allSt S).card := by
  obtain ⟨γ, hγ, h1⟩ := sum_res h fun W => if res X' W = w' then 1 else 0
  -- a renaming of `X` does not change the order of `X'`
  have h2 : ∑ W ∈ allSt S, (if res X' (relabel (γ W) W) = w' then (1 : ℚ) else 0) =
      ∑ W ∈ allSt S, if res X' W = w' then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun W hW => by rw [res_relabel hX (hγ W (mem_allSt.1 hW))]
  rw [h2, Finset.sum_boole, Finset.sum_boole, Finset.filter_filter] at h1
  have h3 : ((allSt S).filter fun W => res X W = w ∧ res X' W = w').card * wt X.card =
      ((allSt S).filter fun W => res X' W = w').card := by exact_mod_cast h1
  rw [← mul_assoc, h3, card_res h']

theorem allSt_pos [Fintype S] : 0 < (allSt S).card := by
  refine Finset.card_pos.2 ⟨(univ : Finset S).toList.map fun a => (a, true), mem_allSt.2 ⟨?_, fun a => ?_⟩⟩
  · simpa [Function.comp_def] using Finset.nodup_toList _
  · simp

/-- fixing the order of a small set `X` changes the mean by a bounded amount -/
theorem mean_one [Fintype S] {X : Finset S} {w : Stack S} {D : Stack S → ℚ} (hw : OrderOf X w) (hD : Lip D) :
    |cmean X w D - mean D| ≤ 6 * X.card + 3 := by
  classical
  obtain ⟨γ, hγ, h1⟩ := sum_res hw D
  have h2 := card_res hw
  have h3 := allSt_pos (S := S)
  unfold cmean mean
  set n := ((allSt S).filter fun W => res X W = w).card with hn
  set N := (allSt S).card with hN
  have h4 : (n : ℚ) * wt X.card = N := by exact_mod_cast h2
  have h5 : (0 : ℚ) < N := by exact_mod_cast h3
  have h6 : (wt X.card : ℚ) ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact h5.ne h4
  -- both means are now sums over all orders
  rw [← mul_div_mul_right _ _ h6, h1, h4, ← sub_div, abs_div, abs_of_pos h5, div_le_iff₀ h5, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h8 : ∀ W ∈ allSt S, |D (relabel (γ W) W) - D W| ≤ 6 * X.card + 3 := by
    intro W hW
    have hW := mem_allSt.1 hW
    obtain ⟨m, hm, h⟩ := relabel_near (hγ W hW) hW
    have h9 : (m : ℚ) ≤ 6 * X.card + 3 := by exact_mod_cast hm
    rw [abs_sub_comm]
    exact (lip_reach hD h).trans h9
  refine (Finset.sum_le_sum h8).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← hN, mul_comm]

end Pancake.Blank
