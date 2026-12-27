import PancakeBounds.ScatterWalk

/-!
# Rows on free letters may be scheduled

`p` moves a pancake to the next one in `P`, `q` to the next one in `Q`. `Fr p q ℓ a`: different short words move `a` to different places.
A row starts with `z` and goes from `y` to `p (q y)` or `p (q⁻¹ y)`. `legal`: in the state before the row, on short pieces, its cuts are on different pieces.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT.Restart Finset Equiv

variable {α : Type} {p q : Perm α}

def Wd (p q : Perm α) : List ℤ → α → α
  | [], a => a
  | e :: u, a => Wd p q u (p ((q ^ e) a))

theorem Wd_append (u v : List ℤ) (a : α) : Wd p q (u ++ v) a = Wd p q v (Wd p q u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons e u ih => exact ih _

/-- different short words move `a` to different places -/
def Fr (p q : Perm α) (ℓ : ℕ) (a : α) : Prop := ∀ (d d' : ℤ) (u u' : List ℤ), |d| ≤ ℓ → |d'| ≤ ℓ → u.length ≤ ℓ → u'.length ≤ ℓ →
  (∀ e ∈ u, |e| ≤ ℓ) → (∀ e ∈ u', |e| ≤ ℓ) → (q ^ d) (Wd p q u a) = (q ^ d') (Wd p q u' a) → d = d' ∧ u = u'

theorem Fr.mono {ℓ ℓ' : ℕ} (h : ℓ' ≤ ℓ) {a : α} (H : Fr p q ℓ a) : Fr p q ℓ' a := by
  intro d d' u u' h1 h2 h3 h4 h5 h6 e
  have h : (ℓ' : ℤ) ≤ ℓ := by exact_mod_cast h
  exact H d d' u u' (h1.trans h) (h2.trans h) (by omega) (by omega) (fun e he => (h5 e he).trans h) (fun e he => (h6 e he).trans h) e

theorem Fr.step {ℓ : ℕ} {a : α} (H : Fr p q (ℓ + 1) a) {e : ℤ} (he : |e| ≤ ℓ + 1) : Fr p q ℓ (p ((q ^ e) a)) := by
  intro d d' u u' h1 h2 h3 h4 h5 h6 h
  have hc : ((ℓ + 1 : ℕ) : ℤ) = ℓ + 1 := by push_cast; rfl
  obtain ⟨h7, h8⟩ := H d d' (e :: u) (e :: u') (by rw [hc]; linarith) (by rw [hc]; linarith) (by simpa using h3) (by simpa using h4) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rwa [hc]
    · rw [hc]; linarith [h5 x hx]) (by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rwa [hc]
    · rw [hc]; linarith [h6 x hx]) h
  exact ⟨h7, (List.cons.inj h8).2⟩

def sg (b : Bool) : ℤ := if b then 1 else -1
theorem sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> rfl
theorem sg_ne (b : Bool) : sg b ≠ 0 := by cases b <;> decide

/-- the letters of a row -/
def run (p q : Perm α) : α → List Bool → List α
  | z, [] => [z]
  | z, b :: bs => z :: run p q (p ((q ^ sg b) z)) bs

theorem run_length (z : α) (bs : List Bool) : (run p q z bs).length = bs.length + 1 := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => simp [run, ih]

theorem run_get (z : α) (bs : List Bool) {t : ℕ} {y : α} (h : (run p q z bs)[t]? = some y) : t ≤ bs.length ∧ y = Wd p q ((bs.take t).map sg) z := by
  induction bs generalizing z t with
  | nil =>
    cases t with
    | zero => simpa [run, Wd, eq_comm] using h
    | succ t => simp [run] at h
  | cons b bs ih =>
    cases t with
    | zero => simpa [run, Wd, eq_comm] using h
    | succ t =>
      simp only [run, List.getElem?_cons_succ] at h
      obtain ⟨h1, h2⟩ := ih _ h
      exact ⟨by simpa using h1, by simpa [Wd] using h2⟩

theorem run_get' (z : α) (bs : List Bool) {t : ℕ} (h : t ≤ bs.length) : (run p q z bs)[t]? = some (Wd p q ((bs.take t).map sg) z) := by
  have h1 : t < (run p q z bs).length := by rw [run_length]; omega
  rw [List.getElem?_eq_getElem h1, (run_get z bs (List.getElem?_eq_getElem h1)).2]

/-- one letter of a row from an earlier one -/
theorem run_between (z : α) (bs : List Bool) {s t : ℕ} {y y' : α} (h : (run p q z bs)[s]? = some y) (h' : (run p q z bs)[t]? = some y')
    (hst : s < t) : ∃ cs : List Bool, cs ≠ [] ∧ cs.length ≤ bs.length ∧ y' = Wd p q (cs.map sg) y := by
  obtain ⟨h1, rfl⟩ := run_get z bs h
  obtain ⟨h2, rfl⟩ := run_get z bs h'
  refine ⟨(bs.take t).drop s, ?_, by simp, ?_⟩
  · intro h3
    have := congrArg List.length h3
    simp at this; omega
  · rw [← Wd_append, ← List.map_append]
    congr 2
    conv_lhs => rw [← List.take_append_drop s (bs.take t)]
    rw [List.take_take, min_eq_left hst.le]

/-- the cut above `z` -/
def vis (p : Perm α) (z : α) : Visit α := ((p⁻¹ z, false), (z, true))

theorem cut_vis (z : α) : cut (vis p z) = dl (p⁻¹ z) z := rfl

/-- the pairs that come together, `(w, z)` with `w` next to `z` in `Q` -/
def con (p q : Perm α) : α → List Bool → List (α × α)
  | _, [] => []
  | z, b :: bs => ((q ^ sg b) z, z) :: con p q (p ((q ^ sg b) z)) bs

theorem con_length (z : α) (bs : List Bool) : (con p q z bs).length = bs.length := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => simp [con, ih]

theorem con_run (z : α) (bs : List Bool) : (con p q z bs).map Prod.snd = (run p q z bs).take bs.length := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => simp [con, run, ih]

theorem con_get (z : α) (bs : List Bool) {x : α × α} (h : x ∈ con p q z bs) :
    ∃ t b, (run p q z bs)[t]? = some x.2 ∧ (run p q z bs)[t + 1]? = some (p x.1) ∧ x.1 = (q ^ sg b) x.2 := by
  induction bs generalizing z with
  | nil => simp [con] at h
  | cons b bs ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, b, rfl, by cases bs <;> rfl, rfl⟩
    · obtain ⟨t, b', h1, h2, h3⟩ := ih _ h
      exact ⟨t + 1, b', by simpa [run] using h1, by simpa [run] using h2, h3⟩

theorem contacts_run (z : α) (bs : List Bool) : contacts ((run p q z bs).map (vis p)) = (con p q z bs).map fun x => dl x.1 x.2 := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    have e : ∀ y, ∃ r, run p q y bs = y :: r := by intro y; cases bs <;> exact ⟨_, rfl⟩
    obtain ⟨r, hr⟩ := e (p ((q ^ sg b) z))
    have ih := ih (p ((q ^ sg b) z))
    rw [run, con, List.map_cons, List.map_cons, ← ih, hr, List.map_cons, contacts]
    congr 1
    simp only [vis, dl]
    rw [Sym2.eq_swap]; simp

/-- the rows of a family -/
structure Fam (p q : Perm α) {ι : Type} (z : ι → α) (bs : ι → List Bool) (B ℓ : ℕ) : Prop where
  size : ∀ i, (bs i).length ≤ B
  free : ∀ i, ∀ y ∈ run p q (z i) (bs i), Fr p q ℓ y
  sep : ∀ (i j : ι) (s t : ℕ) (y y' : α), (run p q (z i) (bs i))[s]? = some y → (run p q (z j) (bs j))[t]? = some y' → ∀ d : ℤ, |d| ≤ 12 →
    (q ^ d) y = y' → i = j ∧ s = t

variable {ι : Type} {z : ι → α} {bs : ι → List Bool} {B ℓ : ℕ}

abbrev rws (p q : Perm α) (z : ι → α) (bs : ι → List Bool) (i : ι) : Row α := (run p q (z i) (bs i)).map (vis p)

theorem Fam.step (H : Fam p q z bs B ℓ) {G X : Links α} (hG : ∀ l ∈ G, ∃ a, l = dl a (p a)) {W : Set ι} {a b : α}
    (h : Nx (Y G (rws p q z bs) W \ X) a b) : b = p a ∨ ∃ j ∈ W, ∃ t σ, (run p q (z j) (bs j))[t]? = some b ∧
      (run p q (z j) (bs j))[t + 1]? = some (p a) ∧ a = (q ^ sg σ) b := by
  rcases h.1 with ⟨h1, -⟩ | ⟨_, ⟨j, hj, rfl⟩, h1⟩
  · obtain ⟨a', h2⟩ := hG _ h1
    obtain ⟨rfl, rfl⟩ := dl_inj h2; exact .inl rfl
  · rw [rws, contacts_run, List.mem_map] at h1
    obtain ⟨x, h2, h3⟩ := h1
    obtain ⟨h4, h5⟩ := dl_inj h3
    obtain ⟨t, σ, h6, h7, h8⟩ := con_get _ _ h2
    rw [h4, h5] at *
    exact .inr ⟨j, hj, t, σ, h6, h7, h8⟩

open Relation in
/-- a walk of the length of the piece -/
theorem walk_len [Finite α] {Z : Links α} {a b : α} (h : ReflTransGen (Nx Z) a b) : ∃ (k : ℕ) (f : ℕ → α), f 0 = a ∧ f k = b ∧
    (∀ i < k, Nx Z (f i) (f (i + 1))) ∧ k < {b | SamePiece Z a b}.ncard := by
  classical
  have h1 : ∃ k, ∃ f : ℕ → α, f 0 = a ∧ f k = b ∧ ∀ i < k, Nx Z (f i) (f (i + 1)) := by
    induction h with
    | refl => exact ⟨0, fun _ => a, rfl, rfl, by simp⟩
    | tail _ h ih =>
      rename_i b c _
      obtain ⟨k, f, h1, h2, h3⟩ := ih
      refine ⟨k + 1, fun i => if i ≤ k then f i else c, by simp [h1], by simp, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h4 | rfl
      · simp only [h4.le, ite_true, Nat.succ_le_of_lt h4]; exact h3 i h4
      · simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, h2]; exact h
  obtain ⟨f, h2, h3, h4⟩ := Nat.find_spec h1
  set k := Nat.find h1
  refine ⟨k, f, h2, h3, h4, ?_⟩
  have inj : ∀ i j, i < j → j ≤ k → f i ≠ f j := by
    intro i j hij hj e
    refine Nat.find_min h1 (m := k - (j - i)) (by omega) ⟨fun x => if x ≤ i then f x else f (x + (j - i)), by simp [h2], ?_, ?_⟩
    · beta_reduce; split_ifs with h
      · have : j = k := by omega
        rw [show k - (j - i) = i by omega, e, this, h3]
      · rw [show k - (j - i) + (j - i) = k by omega, h3]
    · intro x hx
      beta_reduce
      split_ifs with h5 h6 h6
      · exact h4 x (by omega)
      · obtain rfl : x = i := by omega
        rw [e, show x + 1 + (j - x) = j + 1 by omega]; exact h4 j (by omega)
      · omega
      · rw [show x + 1 + (j - i) = x + (j - i) + 1 by omega]; exact h4 _ (by omega)
  have mem : ∀ i, i ≤ k → SamePiece Z a (f i) := by
    intro i
    induction i with
    | zero => intro _; rw [h2]; exact .refl _
    | succ i ih => intro hi; exact .trans _ _ _ (ih (by omega)) (.rel _ _ ⟨_, _, h4 i (by omega)⟩)
  have : (Set.image f (Set.Iic k)).ncard ≤ {b | SamePiece Z a b}.ncard :=
    Set.ncard_le_ncard (by rintro _ ⟨i, hi, rfl⟩; exact mem i hi) (Set.toFinite _)
  have io : Set.InjOn f (Set.Iic k) := by
    intro i hi j hj e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact inj i j h hj e
    · exact inj j i h hi e.symm
  rw [io.ncard_image, show Set.Iic k = ((range (k + 1) : Finset ℕ) : Set ℕ) by ext; simp, Set.ncard_coe_finset,
    card_range] at this
  omega

/-- a walk from a cut of the row to another one -/
theorem Fam.no_walk (H : Fam p q z bs B ℓ) {G X : Links α} (hG : ∀ l ∈ G, ∃ a, l = dl a (p a)) {W : Set ι} {i : ι} (hi : i ∉ W)
    {k : ℕ} (hℓ : B + k + 1 ≤ ℓ) {s t : ℕ} (hst : s ≠ t) {y y' : α} (hy : (run p q (z i) (bs i))[s]? = some y)
    (hy' : (run p q (z i) (bs i))[t]? = some y') {f : ℕ → α} (h0 : f 0 = p⁻¹ y) (h1 : f k = p⁻¹ y')
    (h : ∀ i < k, Nx (Y G (rws p q z bs) W \ X) (f i) (f (i + 1))) : False := by
  have hne : y ≠ y' := fun e => hst (H.sep i i s t y y' hy hy' 0 (by simp) (by simpa using e)).2
  -- the first step
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (p⁻¹.injective (h0.symm.trans h1)) hne
    · exact h
  have f1 : f 1 = y := by
    rcases H.step hG (h 0 hk) with h2 | ⟨j, hj, t', σ, h2, h3, h4⟩
    · rw [h2, h0]; simp
    · rw [h0, show p (p⁻¹ y) = y by simp] at h3
      exact absurd ((H.sep j i _ _ _ _ h3 hy 0 (by simp) rfl).1 ▸ hj) hi
  have main : ∀ m, m + 1 ≤ k → ∃ (e : ℤ) (u : List ℤ), f (m + 1) = (q ^ e) (Wd p q u y) ∧ |e| ≤ 1 ∧ (∀ x ∈ u, |x| ≤ 1) ∧ u.length ≤ m ∧
      ((u = [] ∧ e = 0) ∨ ∃ u', u = 0 :: u') ∧ (e ≠ 0 → ∃ (j : ι) (t : ℕ), (run p q (z j) (bs j))[t]? = some (f (m + 1))) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, [], by simp [Wd, f1], by simp, by simp, by simp, .inl ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
    | succ m ih =>
      intro hm
      obtain ⟨e, u, a1, a2, a3, a4, a5, a6⟩ := ih (by omega)
      rcases H.step hG (h (m + 1) (by omega)) with h2 | ⟨j, hj, t', σ, h2, h3, h4⟩
      · refine ⟨0, u ++ [e], by rw [h2, Wd_append, a1]; simp [Wd], by simp, ?_, by simpa using a4, .inr ?_, fun h => absurd rfl h⟩
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact a3 x hx
          · rw [List.mem_singleton.1 hx]; exact a2
        · rcases a5 with ⟨rfl, rfl⟩ | ⟨u', rfl⟩
          · exact ⟨[], rfl⟩
          · exact ⟨u' ++ [e], rfl⟩
      · -- a contact
        have h5 : (q ^ (sg σ)) (f (m + 1 + 1)) = f (m + 1) := h4.symm
        have no : ∀ (j' : ι) (t'' : ℕ), (run p q (z j') (bs j'))[t'']? ≠ some (f (m + 1)) := by
          intro j' t'' h6
          obtain ⟨rfl, rfl⟩ := H.sep j j' _ _ _ _ h2 h6 (sg σ) (by rw [sg_abs]; norm_num) h5
          -- the letter is free, but the word moves it to itself
          rw [h2] at h6
          have h7 := Option.some.inj h6
          have h8 := H.free j _ (List.mem_of_getElem? h2) (sg σ) 0 [] [] (by rw [sg_abs]; exact_mod_cast (by omega : 1 ≤ ℓ)) (by simp) (by simp) (by simp)
            (by simp) (by simp) (by simp only [Wd, zpow_zero, Perm.one_apply]; rw [h5, h7])
          exact sg_ne σ h8.1
        have he : e = 0 := by
          by_contra he
          obtain ⟨j', t'', h6⟩ := a6 he
          exact no j' t'' h6
        subst he
        rcases a5 with ⟨rfl, -⟩ | h6
        · exact absurd (by rw [a1]; simpa [Wd] using hy) (no i s)
        · refine ⟨-sg σ, u, ?_, by rw [abs_neg, sg_abs], a3, by omega, .inr h6, fun _ => ⟨j, t', h2⟩⟩
          rw [zpow_neg, Perm.eq_inv_iff_eq, h5, a1]; simp
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e, u, a1, a2, a3, a4, a5, -⟩ := main m le_rfl
  have hy2 : y' = Wd p q (u ++ [e]) y := by
    rw [Wd_append, Wd, Wd, ← a1, h1]; simp
  have hhd : ∃ v, u ++ [e] = 0 :: v := by
    rcases a5 with ⟨rfl, rfl⟩ | ⟨u', rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨u' ++ [e], rfl⟩
  have b1 : ∀ x ∈ u ++ [e], |x| ≤ (ℓ : ℤ) := by
    intro x hx
    have h1' : (1 : ℤ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
    rcases List.mem_append.1 hx with hx | hx
    · exact (a3 x hx).trans h1'
    · rw [List.mem_singleton.1 hx]; exact a2.trans h1'
  have b2 : ∀ cs : List Bool, ∀ x ∈ cs.map sg, |x| ≤ (ℓ : ℤ) := by
    intro cs x hx
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    rw [sg_abs]; exact_mod_cast (by omega : 1 ≤ ℓ)
  have hB := H.size i
  rcases Nat.lt_or_gt_of_ne hst with hlt | hlt
  · obtain ⟨cs, c1, c2, c3⟩ := run_between _ _ hy hy' hlt
    have := (H.free i _ (List.mem_of_getElem? hy) 0 0 (u ++ [e]) (cs.map sg) (by simp) (by simp) (by simp; omega) (by simp; omega) b1 (b2 cs)
      (by rw [← hy2, ← c3])).2
    obtain ⟨v, hv⟩ := hhd
    rw [hv] at this
    cases cs with
    | nil => exact c1 rfl
    | cons c cs => exact sg_ne c (List.cons.inj this).1.symm
  · obtain ⟨cs, c1, c2, c3⟩ := run_between _ _ hy' hy hlt
    have := (H.free i _ (List.mem_of_getElem? hy') 0 0 [] (cs.map sg ++ (u ++ [e])) (by simp) (by simp) (by simp) (by simp; omega) (by simp) (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact b2 cs x hx
      · exact b1 x hx) (by rw [Wd_append, ← c3, ← hy2]; rfl)).2
    simp at this

theorem Fam.legal [Fintype α] [Fintype ι] (H : Fam p q z bs B ℓ) {G : Links α} (hG : ∀ l ∈ G, ∃ a, l = dl a (p a)) {B' : ℕ} (O : RS G (rws p q z bs) B')
    (hD : ∀ W, Dir (Y G (rws p q z bs) W)) {R : ℕ} (hℓ : B + R + 1 ≤ ℓ) (W : Set ι) (X : Links α) (i : ι) (hi : i ∉ W)
    (hL : ¬ Long (Y G (rws p q z bs) W \ X) (rws p q z bs i) R) :
    (rws p q z bs i).Pairwise fun v v' => ¬ SamePiece (Y G (rws p q z bs) W \ X) v.1.1 v'.1.1 := by
  have key : ∀ (s t : ℕ) (y y' : α), s ≠ t → (run p q (z i) (bs i))[s]? = some y → (run p q (z i) (bs i))[t]? = some y' →
      ¬ Relation.ReflTransGen (Nx (Y G (rws p q z bs) W \ X)) (p⁻¹ y) (p⁻¹ y') := by
    intro s t y y' hst hy hy' h
    obtain ⟨k, f, h1, h2, h3, h4⟩ := walk_len h
    have h5 : {b | SamePiece (Y G (rws p q z bs) W \ X) (p⁻¹ y) b}.ncard ≤ R := by
      by_contra h6
      exact hL ⟨vis p y, List.mem_map_of_mem (List.mem_of_getElem? hy), not_le.1 h6⟩
    exact H.no_walk hG hi (by omega) hst hy hy' h1 h2 h3
  rw [List.pairwise_iff_getElem]
  intro s t hs ht hst hm
  have hs' : s < (run p q (z i) (bs i)).length := by simpa using hs
  have ht' : t < (run p q (z i) (bs i)).length := by simpa using ht
  simp only [List.getElem_map, vis] at hm
  rcases same_walk ((O.matching W).mono Set.sdiff_subset) (fun l h => hD W l h.1) hm with h | h
  · exact key s t _ _ hst.ne (List.getElem?_eq_getElem hs') (List.getElem?_eq_getElem ht') h
  · exact key t s _ _ hst.ne' (List.getElem?_eq_getElem ht') (List.getElem?_eq_getElem hs') h

end Pancake.FT.Scat
