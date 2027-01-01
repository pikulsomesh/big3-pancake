import PancakeBounds.BlankClass
import PancakeBounds.BlankTrack
import PancakeBounds.BlankSim

/-!
# Free blanks: one row for each run

A *run* starts when the blank on top is replaced by a letter of `H`, and it ends when the next blank is on top. All its flips are priced.
Between the runs nothing happens to the letters of `H`. So the whole sequence of flips is a sequence of rows, one for each run, which
change the contents of slots. `schedule` carries them out in few classes.

Two runs that cut the same slot have to be in increasing levels. That can fail only if the slot was empty for a while: then the two runs
do not have to see a common letter of `H`. So a slot gets a new name each time it is empty while a blank is on top (`ep`, `nm`, `con`). Under
the new names two runs that cut the same slot are joined by a chain of flips, each of which sees a letter that the next one sees too (`chain`).
-/

namespace Pancake.Blank.Runs
open Pancake.Rows Pancake.FT Finset

variable {α S : Type}

/-! ### Distance and mean -/

theorem dist_le {m : ℕ} {T T' : Stack α} (h : SReach m T T') : dist T T' ≤ m := Nat.sInf_le h

theorem dist_self (T : Stack α) : dist T T = 0 := Nat.le_zero.1 (dist_le (.refl T))

theorem dist_flip (A B G : Stack α) : dist (rv A ++ B) G ≤ dist (A ++ B) G + 1 := by
  by_cases h : ∃ m, SReach m (A ++ B) G
  · have h1 : SReach (dist (A ++ B) G) (A ++ B) G := Nat.sInf_mem h
    exact dist_le (.step (rv A) B (by rwa [rv_rv]))
  · have h1 : {m | SReach m (rv A ++ B) G} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun m hm => h ⟨m + 1, .step A B hm⟩
    rw [dist, h1, Nat.sInf_empty]
    exact Nat.zero_le _

/-- one flip changes the distance to a fixed stack by at most one -/
theorem lip_dist (G : Stack α) : Lip fun T => (dist T G : ℚ) := by
  intro A B
  have h1 : (dist (rv A ++ B) G : ℚ) ≤ dist (A ++ B) G + 1 := by exact_mod_cast dist_flip A B G
  have h2 : (dist (A ++ B) G : ℚ) ≤ dist (rv A ++ B) G + 1 := by
    have := dist_flip (rv A) B G
    rw [rv_rv] at this
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

theorem mean_le [Fintype S] {D : Stack S → ℚ} {b : ℚ} (h : ∀ W, Full W → D W ≤ b) : mean D ≤ b := by
  have h0 : (0 : ℚ) < (allSt S).card := by exact_mod_cast allSt_pos
  rw [mean, div_le_iff₀ h0, mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun W hW => h W (mem_allSt.1 hW)

theorem le_mean [Fintype S] {D : Stack S → ℚ} {b : ℚ} (h : ∀ W, Full W → b ≤ D W) : b ≤ mean D := by
  have h0 : (0 : ℚ) < (allSt S).card := by exact_mod_cast allSt_pos
  rw [mean, le_div_iff₀ h0, mul_comm, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun W hW => h W (mem_allSt.1 hW)

/-! ### Signs -/

theorem sgn_inj {b : Bool} {T T' : Stack α} (h : sgn b T = sgn b T') : T = T' := by
  cases b
  · have := congrArg rv h
    simpa [sgn, rv_rv] using this
  · exact h

theorem sgn_nil (b : Bool) : sgn b ([] : Stack α) = [] := by cases b <;> rfl

theorem mem_sgn {b : Bool} {T : Stack α} {x : End α} (h : x ∈ T) : ∃ y ∈ sgn b T, y.1 = x.1 := by
  have h1 : x.1 ∈ (sgn b T).map Prod.fst := (sgn_fst b T).mem_iff.2 (List.mem_map_of_mem h)
  exact List.mem_map.1 h1

/-! ### Slots without contents -/

open Classical in
theorem flat_filter (Y : S → Stack α) (W : Stack S) : flat Y (W.filter fun x => decide (Y x.1 ≠ [])) = flat Y W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    by_cases h : Y w.1 = []
    · rw [List.filter_cons_of_neg (by simpa using h), ih, flat_cons, h, sgn_nil, List.nil_append]
    · rw [List.filter_cons_of_pos (by simpa using h), flat_cons, flat_cons, ih]

open Classical in
/-- **Ends.** The slot `s` gets many new names `(s, e)`, but it has contents only under the name `(s, g s)`. Then every order of the new
slots is close to every order of the old slots. -/
theorem ends {E : Type} (Y : S → Stack α) (g : S → E) {W : Stack S} (hW : Full W) {W' : Stack (S × E)} (hW' : Full W')
    (hf : {s | Y s ≠ []}.Finite) :
    ∃ m ≤ 3 * {s | Y s ≠ []}.ncard, SReach m (flat (fun x => if g x.1 = x.2 then Y x.1 else []) W') (flat Y W) := by
  set Y' : S × E → Stack α := fun x => if g x.1 = x.2 then Y x.1 else [] with hY'
  have h0 : ∀ x, Y' x ≠ [] → g x.1 = x.2 ∧ Y' x = Y x.1 := by
    intro x hx
    by_cases h : g x.1 = x.2
    · exact ⟨h, by simp [hY', h]⟩
    · exact absurd (by simp [hY', h]) hx
  let V := W.filter fun x => decide (Y x.1 ≠ [])
  let V' := (W'.filter fun x => decide (Y' x.1 ≠ [])).map fun x => (x.1.1, x.2)
  have h1 : flat Y V' = flat Y' W' := by
    rw [← flat_filter Y' W']
    simp only [V', flat, List.flatMap_map]
    refine List.flatMap_congr fun x hx => ?_
    rw [(h0 x.1 (of_decide_eq_true (List.mem_filter.1 hx).2)).2]
  have e : V'.map Prod.fst = ((W'.map Prod.fst).filter fun q => decide (Y' q ≠ [])).map Prod.fst := by
    simp [V', List.filter_map, Function.comp_def]
  have e' : V.map Prod.fst = (W.map Prod.fst).filter fun q => decide (Y q ≠ []) := by
    simp [V, List.filter_map, Function.comp_def]
  have hV : (V.map Prod.fst).Nodup := by rw [e']; exact hW.1.filter _
  have hm : ∀ s, s ∈ V.map Prod.fst ↔ Y s ≠ [] := fun s => by
    rw [e', List.mem_filter, decide_eq_true_iff]; exact and_iff_right (hW.2 s)
  have h2 : (V'.map Prod.fst).Perm (V.map Prod.fst) := by
    rw [List.perm_ext_iff_of_nodup ?_ hV]
    · intro s
      rw [hm, e, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h3 := of_decide_eq_true (List.mem_filter.1 hx).2
        rw [(h0 x h3).2] at h3; exact h3
      · intro h
        refine ⟨(s, g s), List.mem_filter.2 ⟨hW'.2 _, decide_eq_true ?_⟩, rfl⟩
        simpa [hY'] using h
    · rw [e]
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hW'.1.filter _)
      have h3 := (h0 x (of_decide_eq_true (List.mem_filter.1 hx).2)).1
      have h4 := (h0 y (of_decide_eq_true (List.mem_filter.1 hy).2)).1
      exact Prod.ext hxy (by rw [← h3, ← h4, hxy])
  obtain ⟨m, hm', h⟩ := ssort V V' h2
  refine ⟨m, hm'.trans (Nat.mul_le_mul_left _ ?_), ?_⟩
  · rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hV, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun s hs => ?_) hf
    exact (hm s).1 (by simpa using hs)
  · have := flat_sreach Y h
    rwa [h1, flat_filter] at this

/-! ### Times with a blank on top -/

/-- the first time from `k` on with a blank on top -/
noncomputable def nr (p : ℕ → Stack α) (k : ℕ) : ℕ := sInf {t | k ≤ t ∧ p t = []}

section
variable {p : ℕ → Stack α}

theorem nr_le {k t : ℕ} (h : k ≤ t) (ht : p t = []) : nr p k ≤ t := Nat.sInf_le ⟨h, ht⟩

theorem nr_mem {k t : ℕ} (h : k ≤ t) (ht : p t = []) : k ≤ nr p k ∧ p (nr p k) = [] :=
  Nat.sInf_mem (s := {t | k ≤ t ∧ p t = []}) ⟨t, h, ht⟩

theorem nr_self {k : ℕ} (h : p k = []) : nr p k = k := le_antisymm (nr_le le_rfl h) (nr_mem le_rfl h).1

theorem not_rest {k t : ℕ} (h : k ≤ t) (ht : t < nr p k) : p t ≠ [] := fun h' => Nat.notMem_of_lt_sInf ht ⟨h, h'⟩

theorem nr_succ {k : ℕ} (h : p k ≠ []) : nr p k = nr p (k + 1) := by
  have : {t | k ≤ t ∧ p t = []} = {t | k + 1 ≤ t ∧ p t = []} := by
    ext t
    exact ⟨fun h1 => ⟨lt_of_le_of_ne h1.1 fun e => h (e ▸ h1.2), h1.2⟩, fun h1 => ⟨by have := h1.1; omega, h1.2⟩⟩
  rw [nr, nr, this]
end

/-! ### A new name for a slot each time it is empty -/

section
variable (Z : ℕ → S → Stack α) (F : ℕ)

open Classical in
/-- the last time up to `k` at which the slot `s` was empty -/
noncomputable def ep (k : ℕ) (s : S) : ℕ := Nat.findGreatest (fun t => Z t s = []) k

/-- the name of `s` at time `k` -/
noncomputable def nm (k : ℕ) (s : S) : S × Fin (F + 1) := (s, Fin.ofNat (F + 1) (ep Z k s))

open Classical in
/-- the contents under the new names -/
noncomputable def con (k : ℕ) (x : S × Fin (F + 1)) : Stack α := if Fin.ofNat (F + 1) (ep Z k x.1) = x.2 then Z k x.1 else []

variable {Z F}

theorem ep_succ {k : ℕ} {s : S} (h : Z (k + 1) s ≠ []) : ep Z (k + 1) s = ep Z k s := Nat.findGreatest_of_not h

theorem con_eq {k : ℕ} {x : S × Fin (F + 1)} (h : Fin.ofNat (F + 1) (ep Z k x.1) = x.2) : con Z F k x = Z k x.1 :=
  ite_eq_left h

theorem con_ne {k : ℕ} {x : S × Fin (F + 1)} (h : Fin.ofNat (F + 1) (ep Z k x.1) ≠ x.2) : con Z F k x = [] :=
  ite_eq_right h

theorem con_nil {k : ℕ} {x : S × Fin (F + 1)} (h : Z k x.1 = []) : con Z F k x = [] := by rw [con, h, ite_self]

theorem con_next {k : ℕ} {x : S × Fin (F + 1)} (h : Z (k + 1) x.1 = Z k x.1) : con Z F (k + 1) x = con Z F k x := by
  by_cases h1 : Z (k + 1) x.1 = []
  · rw [con_nil h1, con_nil (by rw [← h, h1])]
  · rw [con, con, ep_succ h1, h]

/-- the old names of a slot stay without contents -/
theorem con_off {k : ℕ} {x : S × Fin (F + 1)} (h : x ≠ nm Z F k x.1) : con Z F (k + 1) x = con Z F k x := by
  have h0 : Fin.ofNat (F + 1) (ep Z k x.1) ≠ x.2 := fun e => h (Prod.ext rfl e.symm)
  by_cases h1 : Z (k + 1) x.1 = []
  · rw [con_nil h1, con_ne h0]
  · rw [con_ne (by rwa [ep_succ h1]), con_ne h0]

theorem con_nm (k : ℕ) (s : S) : con Z F k (nm Z F k s) = Z k s := con_eq rfl

theorem con_nm' (k : ℕ) (s : S) : con Z F (k + 1) (nm Z F k s) = Z (k + 1) s := by
  by_cases h1 : Z (k + 1) s = []
  · exact (con_nil h1).trans h1.symm
  · exact con_eq (congrArg (Fin.ofNat (F + 1)) (ep_succ h1))

/-- between two times with the same name the slot is never empty -/
theorem nm_eq {k l : ℕ} {s : S} (hl : l ≤ F) (h : nm Z F k s = nm Z F l s) {t : ℕ} (ht : k < t) (ht' : t ≤ l) : Z t s ≠ [] := by
  intro h0
  have h1 : ep Z k s ≤ k := Nat.findGreatest_le k
  have h2 : ep Z l s ≤ l := Nat.findGreatest_le l
  have h3 : t ≤ ep Z l s := Nat.le_findGreatest ht' h0
  have h4 := congrArg Fin.val (Prod.ext_iff.1 h).2
  simp only [nm, Fin.val_ofNat] at h4
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
  omega
end

/-! ### Levels -/

/-- two numbers lie in one interval of length `R a`, or in different intervals of length `R a b` -/
def Lev (R a b n n' : ℕ) : Prop := n / (R * a) = n' / (R * a) ∨ n / (R * a * b) < n' / (R * a * b)

section
variable {R a b n n' n'' : ℕ}

theorem Lev.trans (h : Lev R a b n n') (h' : Lev R a b n' n'') : Lev R a b n n'' := by
  simp only [Lev, ← Nat.div_div_eq_div_mul] at h h' ⊢
  rcases h with h | h
  · rw [h]; exact h'
  · rcases h' with h' | h'
    · rw [← h']; exact Or.inr h
    · exact Or.inr (h.trans h')

theorem lev_of_eq (h : n / R = n' / R) : Lev R a b n n' :=
  Or.inl (by rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h])

/-- the level of a run with the number `n` is `n / (R * a * b) * (R * a) + n % (R * a)` -/
theorem Lev.lt (ha : 0 < R * a) (h : Lev R a b n n') (h' : n < n') :
    n / (R * a * b) * (R * a) + n % (R * a) < n' / (R * a * b) * (R * a) + n' % (R * a) := by
  rcases h with h | h
  · rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul n', h]
    have h1 := Nat.div_add_mod n (R * a)
    have h2 := Nat.div_add_mod n' (R * a)
    rw [h] at h1
    omega
  · have h1 := Nat.mod_lt n ha
    have h2 := Nat.mul_le_mul_right (R * a) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h2
    omega

theorem lev_lt (ha : 0 < R * a) {J : ℕ} (h : n < J) :
    n / (R * a * b) * (R * a) + n % (R * a) < (J / (R * a * b) + 1) * (R * a) := by
  have h1 := Nat.mod_lt n ha
  have h2 := Nat.mul_le_mul_right (R * a) (Nat.div_le_div_right (c := R * a * b) h.le)
  rw [Nat.succ_mul]
  omega
end

/-! ### When the contents change -/

section
variable [Fintype S] {H : Finset α} {F : ℕ} {T A B p : ℕ → Stack α} {Y : ℕ → S → Stack α} {W : ℕ → Stack S} {c : ℕ → Option S}
  {j : ℕ → ℕ} {R a b : ℕ}

theorem priced_iff (tr : Track H F T A B p Y W c) {i : ℕ} (hi : i < F) : Priced H T i ↔ p i ≠ [] ∨ p (i + 1) ≠ [] := by
  rw [Priced, ne_eq, ne_eq, tr.rest i hi.le, tr.rest (i + 1) hi]
  push Not
  rfl

theorem keep (tr : Track H F T A B p Y W c) {i : ℕ} (hi : i < F) {s : S} (h : c i ≠ some s) : Y (i + 1) s = Y i s := by
  cases hc : c i with
  | none =>
    obtain ⟨q, r, h1, h2, h3, h4⟩ := tr.inner i hi hc
    rw [h3]
  | some s' =>
    obtain ⟨U, V, b, q, r, h1, h2, h3, h4, h5, -⟩ := tr.cut i hi s' hc
    exact h5 s fun e => h (by rw [hc, e])

/-- a flip from blank to blank changes no contents -/
theorem still (tr : Track H F T A B p Y W c) {i : ℕ} (hi : i < F) (h : p i = []) (h' : p (i + 1) = []) (s : S) :
    Y (i + 1) s = Y i s := by
  by_cases hc : c i = some s
  · obtain ⟨U, V, b, q, r, h1, h2, h3, h4, h5, h6, -⟩ := tr.cut i hi s hc
    have hq : q = [] := by rw [h6] at h'; simpa [rv] using h'
    rw [hq] at h3
    rw [h] at h4
    exact sgn_inj (h4.trans h3.symm)
  · exact keep tr hi hc

theorem keeps (tr : Track H F T A B p Y W c) {s : S} {i i' : ℕ} (hi : i ≤ i') :
    i' ≤ F → (∀ t, i ≤ t → t < i' → Priced H T t → c t ≠ some s) → Y i' s = Y i s := by
  induction i', hi using Nat.le_induction with
  | base => intros; rfl
  | succ n hn ih =>
    intro h1 h2
    rw [← ih (by omega) fun t h3 h4 => h2 t h3 (by omega)]
    by_cases h3 : Priced H T n
    · exact keep tr h1 (h2 n hn (by omega) h3)
    · rw [priced_iff tr h1, not_or, not_not, not_not] at h3
      exact still tr h1 h3.1 h3.2 s

/-- From `k` to `k + 1` the contents at the next time with a blank on top change only if a run starts at `k` and cuts the slot. -/
theorem next (tr : Track H F T A B p Y W c) (h0 : p F = []) {k : ℕ} (hk : k < F) {s : S}
    (h : p k = [] → p (k + 1) ≠ [] → ∀ i, k ≤ i → i < nr p (k + 1) → c i ≠ some s) : Y (nr p (k + 1)) s = Y (nr p k) s := by
  by_cases h1 : p k = []
  · rw [nr_self h1]
    by_cases h2 : p (k + 1) = []
    · rw [nr_self h2]; exact still tr hk h1 h2 s
    · have h3 := nr_mem (k := k + 1) hk h0
      exact keeps tr (by omega) (nr_le hk h0) fun t h4 h5 _ => h h1 h2 t h4 h5
  · rw [nr_succ h1]

/-- as long as there is no blank on top, the numbers stay in one window -/
theorem window (tr : Track H F T A B p Y W c)
    (hw : ∀ i, i + 1 < F → (∃ x ∈ H, top (T (i + 1)) = some x) → j i / R = j (i + 1) / R) {i i' : ℕ} (hi : i ≤ i') :
    i' < F → (∀ t, i < t → t ≤ i' → p t ≠ []) → j i / R = j i' / R := by
  induction i', hi using Nat.le_induction with
  | base => intros; rfl
  | succ n hn ih =>
    intro h1 h2
    rw [ih (by omega) fun t h3 h4 => h2 t h3 (by omega)]
    refine hw n h1 ?_
    have h3 := h2 (n + 1) (by omega) le_rfl
    rw [ne_eq, tr.rest (n + 1) h1.le] at h3
    push Not at h3
    exact h3

/-- **Flips that cut the same slot.** If the slot is not empty whenever a blank is on top, then the numbers of these flips lie in one
interval of length `R a`, or in different intervals of length `R a b`. -/
theorem chain (tr : Track H F T A B p Y W c)
    (hw : ∀ i, i + 1 < F → (∃ x ∈ H, top (T (i + 1)) = some x) → j i / R = j (i + 1) / R)
    (hl : ∀ i < F, ∀ i' < F, i < i' → Priced H T i → Priced H T i' → ∀ x ∈ near H (A i) (B i), x ∈ near H (A i') (B i') →
      Lev R a b (j i) (j i')) {s : S} {k l : ℕ} (h : ∀ t, k < t → t ≤ l → Y (nr p t) s ≠ []) :
    ∀ n i i', i' - i ≤ n → k ≤ i → i < i' → i' < nr p (l + 1) → i' < F → Priced H T i → Priced H T i' →
      c i = some s → c i' = some s → Lev R a b (j i) (j i') := by
  intro n
  induction n with
  | zero => intro i i' h1 _ h2; omega
  | succ n ih =>
    intro i i' h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_cases h10 : ∃ t, i < t ∧ t < i' ∧ Priced H T t ∧ c t = some s
    · obtain ⟨t, h11, h12, h13, h14⟩ := h10
      exact (ih i t (by omega) h2 h11 (by omega) (by omega) h6 h13 h8 h14).trans
        (ih t i' (by omega) (by omega) h12 h4 h5 h13 h7 h14 h9)
    · push Not at h10
      -- the contents of the slot do not change between the two flips
      have h11 : ∀ t, i + 1 ≤ t → t ≤ i' → Y t s = Y (i + 1) s := fun t h12 h13 =>
        keeps tr h12 (by omega) fun u h14 h15 h16 => h10 u (by omega) (by omega) h16
      by_cases h12 : Y (i + 1) s = []
      · -- the slot is empty, so there is no blank on top between them
        refine lev_of_eq (window tr hw h3.le h5 fun t h13 h14 h15 => ?_)
        have h16 : t ≤ l := by
          by_contra h17
          have := nr_le (p := p) (k := l + 1) (t := t) (by omega) h15
          omega
        refine h t (by omega) h16 ?_
        rw [nr_self h15, h11 t h13 h14, h12]
      · -- both flips see a letter in the slot
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h12
        refine hl i (by omega) i' h5 h3 h6 h7 x.1 ?_ ?_
        · obtain ⟨U, V, b, q, r, -, -, -, e, -, -, -, e'⟩ := tr.cut i (by omega) s h8
          obtain ⟨y, hy, hxy⟩ := mem_sgn (b := b) hx
          rw [← hxy]
          exact e' y (by rwa [e] at hy)
        · obtain ⟨U, V, b, q, r, -, -, e, -, -, -, e', -⟩ := tr.cut i' h5 s h9
          rw [← h11 i' h3 le_rfl] at hx
          obtain ⟨y, hy, hxy⟩ := mem_sgn (b := b) hx
          rw [← hxy]
          exact e' y (by rwa [e] at hy)

/-! ### Runs -/

/-- A run starts at `k`. Its flips are `k, …, nr p (k + 1) - 1`. -/
def Start (F : ℕ) (p : ℕ → Stack α) (k : ℕ) : Prop := k < F ∧ p k = [] ∧ p (k + 1) ≠ []

theorem run_priced (tr : Track H F T A B p Y W c) (h0 : p F = []) {k : ℕ} (hk : Start F p k) :
    k < nr p (k + 1) ∧ nr p (k + 1) ≤ F ∧ ∀ i, k ≤ i → i < nr p (k + 1) → Priced H T i := by
  obtain ⟨hk, h1, h2⟩ := hk
  have h3 := (nr_mem (k := k + 1) hk h0).1
  have h4 := nr_le (k := k + 1) hk h0
  refine ⟨h3, h4, fun i h5 h6 => (priced_iff tr (by omega)).2 ?_⟩
  rcases h5.eq_or_lt with rfl | h5
  · exact Or.inr h2
  · exact Or.inl (not_rest h5 h6)

theorem run_window (tr : Track H F T A B p Y W c) (h0 : p F = [])
    (hw : ∀ i, i + 1 < F → (∃ x ∈ H, top (T (i + 1)) = some x) → j i / R = j (i + 1) / R) {k : ℕ} (hk : Start F p k)
    {i : ℕ} (hi : k ≤ i) (hi' : i < nr p (k + 1)) : j k / R = j i / R :=
  window tr hw hi (by have := nr_le (k := k + 1) hk.1 h0; omega) fun _ h1 h2 => not_rest (k := k + 1) h1 (by omega)

/-- a run has at most `R` flips -/
theorem run_length (tr : Track H F T A B p Y W c) (h0 : p F = []) (hR : 0 < R)
    (hj : ∀ i < F, ∀ i' < F, i < i' → Priced H T i → Priced H T i' → j i < j i')
    (hw : ∀ i, i + 1 < F → (∃ x ∈ H, top (T (i + 1)) = some x) → j i / R = j (i + 1) / R) {k : ℕ} (hk : Start F p k) :
    nr p (k + 1) - k ≤ R := by
  obtain ⟨h1, h2, h3⟩ := run_priced tr h0 hk
  rw [← Nat.card_Ico]
  refine (card_le_card_of_injOn j (t := Ico (j k / R * R) (j k / R * R + R)) (fun i hi => ?_) fun i hi i' hi' e => ?_).trans
    (by rw [Nat.card_Ico]; omega)
  · obtain ⟨h4, h5⟩ := mem_Ico.1 (mem_coe.1 hi)
    have h6 := run_window tr h0 hw hk h4 h5
    have h7 := Nat.div_add_mod (j i) R
    have h8 := Nat.mod_lt (j i) hR
    rw [mem_coe, mem_Ico, h6, mul_comm]
    omega
  · obtain ⟨h4, h5⟩ := mem_Ico.1 (mem_coe.1 hi)
    obtain ⟨h6, h7⟩ := mem_Ico.1 (mem_coe.1 hi')
    rcases lt_trichotomy i i' with h8 | h8 | h8
    · have := hj i (by omega) i' (by omega) h8 (h3 i h4 h5) (h3 i' h6 h7); omega
    · exact h8
    · have := hj i' (by omega) i (by omega) h8 (h3 i' h6 h7) (h3 i h4 h5); omega

open Classical in
/-- the runs do not overlap, and all their flips are priced -/
theorem run_sum (tr : Track H F T A B p Y W c) (h0 : p F = []) :
    ∑ k ∈ (range F).filter (Start F p), (nr p (k + 1) - k) ≤ price H T F := by
  have h1 : ∀ k l, k < l → Start F p l → Disjoint (Ico k (nr p (k + 1))) (Ico l (nr p (l + 1))) := fun k l h2 h3 => by
    have h4 : nr p (k + 1) ≤ l := nr_le h2 h3.2.1
    rw [disjoint_left]
    intro i h5 h6
    have h5 := (mem_Ico.1 h5).2
    have h6 := (mem_Ico.1 h6).1
    omega
  calc ∑ k ∈ (range F).filter (Start F p), (nr p (k + 1) - k)
      = ∑ k ∈ (range F).filter (Start F p), (Ico k (nr p (k + 1))).card := by simp
    _ = (((range F).filter (Start F p)).biUnion fun k => Ico k (nr p (k + 1))).card := by
        refine (card_biUnion fun k hk l hl hkl => ?_).symm
        rcases lt_or_gt_of_ne hkl with h2 | h2
        · exact h1 k l h2 (mem_filter.1 hl).2
        · exact (h1 l k h2 (mem_filter.1 hk).2).symm
    _ ≤ price H T F := by
        refine card_le_card fun i hi => ?_
        obtain ⟨k, hk, hi⟩ := mem_biUnion.1 hi
        obtain ⟨h2, h3, h4⟩ := run_priced tr h0 (mem_filter.1 hk).2
        obtain ⟨h5, h6⟩ := mem_Ico.1 hi
        exact mem_filter.2 ⟨mem_range.2 (by omega), h4 i h5 h6⟩

open Classical in
/-- the slots that the flips from `k` up to `e` cut -/
noncomputable def hit (c : ℕ → Option S) (k e : ℕ) : Finset S := univ.filter fun s => ∃ i, k ≤ i ∧ i < e ∧ c i = some s

theorem mem_hit {k e : ℕ} {s : S} : s ∈ hit c k e ↔ ∃ i, k ≤ i ∧ i < e ∧ c i = some s := by simp [hit]

theorem hit_card (c : ℕ → Option S) (k e : ℕ) : (hit c k e).card ≤ e - k := by
  classical
  rw [← Nat.card_Ico, ← card_map ⟨some, Option.some_injective _⟩]
  refine (card_le_card fun x hx => ?_).trans (card_image_le (f := c))
  obtain ⟨s, h1, rfl⟩ := mem_map.1 hx
  obtain ⟨i, h2, h3, h4⟩ := mem_hit.1 h1
  exact mem_image.2 ⟨i, mem_Ico.2 ⟨h2, h3⟩, h4⟩

/-- at a time with a blank on top, every order of the new slots is close to the letters of `H` as they lie in the stack -/
theorem near_end (tr : Track H F T A B p Y W c) {k : ℕ} (hk : k ≤ F) (h : p k = []) (G : Stack α) {W' : Stack (S × Fin (F + 1))}
    (hW' : Full W') :
    |(dist (flat (con (fun k s => Y (nr p k) s) F k) W') G : ℚ) - dist (res H (T k)) G| ≤ 3 * blocks H (T k) := by
  classical
  obtain ⟨m, hm, h1⟩ := ends (Y k) (fun s => Fin.ofNat (F + 1) (ep (fun k s => Y (nr p k) s) k s)) (tr.full k hk) hW' (Set.toFinite _)
  have e1 : res H (T k) = flat (Y k) (W k) := by rw [tr.eq k hk, h, List.nil_append]
  have e2 : con (fun k s => Y (nr p k) s) F k =
      fun x => if Fin.ofNat (F + 1) (ep (fun k s => Y (nr p k) s) k x.1) = x.2 then Y k x.1 else [] := by
    funext x
    rw [con, nr_self h]
  rw [e1, e2]
  have h2 : (m : ℚ) ≤ 3 * blocks H (T k) := by exact_mod_cast hm.trans (Nat.mul_le_mul_left 3 (tr.few k hk))
  refine (lip_reach (lip_dist G) ?_).trans h2
  convert h1

end
end Pancake.Blank.Runs

namespace Pancake.Blank
open Pancake.Rows Pancake.FT Finset Runs

/-- **The main step**, for a set `H` of letters that is already prepared. `j i` numbers the priced flips. (`win`) between two blanks on top
there are at most `R` flips, in one window of length `R`. (`lev`) two priced flips that see the same letter of `H` lie in one interval of
length `R a`, or in different intervals of length `R a b`. -/
theorem run_bound {R : ℕ} (hR : 0 < R) {ε : ℚ} (hε : 0 < ε) : ∃ C : ℚ, ∀ (α : Type) (H : Finset α) (F : ℕ) (T A B : ℕ → Stack α),
    ((T 0).map Prod.fst).Nodup → (∀ i < F, T i = A i ++ B i ∧ T (i + 1) = rv (A i) ++ B i) →
    (∀ x ∈ H, top (T 0) ≠ some x) → (∀ x ∈ H, top (T F) ≠ some x) →
    ∀ (j : ℕ → ℕ) (J a b : ℕ), 0 < a → 0 < b → (∀ i < F, Priced H T i → j i < J) →
    (∀ i < F, ∀ i' < F, i < i' → Priced H T i → Priced H T i' → j i < j i') →
    (∀ i, i + 1 < F → (∃ x ∈ H, top (T (i + 1)) = some x) → j i / R = j (i + 1) / R) →
    (∀ i < F, ∀ i' < F, i < i' → Priced H T i → Priced H T i' → ∀ x ∈ near H (A i) (B i), x ∈ near H (A i') (B i') →
      j i / (R * a) = j i' / (R * a) ∨ j i / (R * a * b) < j i' / (R * a * b)) →
    (dist (res H (T 0)) (res H (T F)) : ℚ) ≤ (1 + ε) * price H T F + C * ((J / (R * a * b) + 1) * (R * a) : ℕ) +
      3 * blocks H (T 0) + 3 * blocks H (T F) := by
  classical
  obtain ⟨C, hC⟩ := schedule R hε
  refine ⟨C, fun α H F T A B hT hf hT0 hTF j J a b ha hb hJ hj hw hl => ?_⟩
  obtain ⟨m, p, Y, W, c, tr⟩ := exists_track H F T A B hT hf
  have h0 : p 0 = [] := (tr.rest 0 (Nat.zero_le _)).2 hT0
  have hF : p F = [] := (tr.rest F le_rfl).2 hTF
  have hRa : 0 < R * a := Nat.mul_pos hR ha
  -- the contents at the next time with a blank on top, and the slots that the run from `k` cuts, under their names at time `k`
  let Z : ℕ → Fin m → Stack α := fun k s => Y (nr p k) s
  let X : ℕ → Finset (Fin m × Fin (F + 1)) := fun k =>
    if Start F p k then (hit c k (nr p (k + 1))).image (nm Z F k) else ∅
  have hX : ∀ k, (X k).Nonempty → Start F p k := fun k hk => by
    by_contra h
    simp [X, h] at hk
  have hX' : ∀ k, Start F p k → X k = (hit c k (nr p (k + 1))).image (nm Z F k) := fun k hk => ite_eq_left hk
  have hp : ∀ k, (X k).Nonempty → Priced H T k := fun k hk =>
    have h1 := run_priced tr hF (hX k hk)
    h1.2.2 k le_rfl h1.1
  have key := hC α (Fin m × Fin (F + 1)) F X (con Z F) (fun k => nr p (k + 1) - k)
    (fun k => j k / (R * a * b) * (R * a) + j k % (R * a)) ((J / (R * a * b) + 1) * (R * a))
    (fun U => (dist U (res H (T F)) : ℚ)) (lip_dist _) ?_ ?_ ?_ ?_ ?_
  · -- the two ends, and the number of flips in the rows
    have h1 := le_mean (D := fun W' => (dist (flat (con Z F 0) W') (res H (T F)) : ℚ))
      (b := dist (res H (T 0)) (res H (T F)) - 3 * blocks H (T 0)) fun W' hW' => by
        have := (abs_le.1 (near_end tr (Nat.zero_le F) h0 (res H (T F)) hW')).1
        linarith
    have h2 := mean_le (D := fun W' => (dist (flat (con Z F F) W') (res H (T F)) : ℚ)) (b := 3 * blocks H (T F)) fun W' hW' => by
      have := (abs_le.1 (near_end tr le_rfl hF (res H (T F)) hW')).2
      rw [dist_self, Nat.cast_zero, sub_zero] at this
      exact this
    have h3 : ∑ k ∈ (range F).filter (fun k => (X k).Nonempty), (((nr p (k + 1) - k : ℕ) : ℚ) + ε) ≤ (1 + ε) * price H T F := by
      calc _ ≤ ∑ k ∈ (range F).filter (Start F p), (((nr p (k + 1) - k : ℕ) : ℚ) + ε) :=
            sum_le_sum_of_subset_of_nonneg (fun k hk => mem_filter.2 ⟨(mem_filter.1 hk).1, hX k (mem_filter.1 hk).2⟩)
              fun k _ _ => by positivity
        _ ≤ ∑ k ∈ (range F).filter (Start F p), (1 + ε) * ((nr p (k + 1) - k : ℕ) : ℚ) := sum_le_sum fun k hk => by
            have h4 := (run_priced tr hF (mem_filter.1 hk).2).1
            have h5 : (1 : ℚ) ≤ ((nr p (k + 1) - k : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt h4
            nlinarith
        _ = (1 + ε) * ((∑ k ∈ (range F).filter (Start F p), (nr p (k + 1) - k) : ℕ) : ℚ) := by rw [Nat.cast_sum, mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast run_sum tr hF) (by positivity)
    linarith
  · -- the size of a row
    intro k _
    by_cases hs : Start F p k
    · rw [hX' k hs]
      exact card_image_le.trans ((hit_card c _ _).trans (run_length tr hF hR hj hw hs))
    · simp [X, hs]
  · -- nothing else changes
    intro k hk x hx
    by_cases hs : Start F p k
    · rw [hX' k hs] at hx
      by_cases hxs : x.1 ∈ hit c k (nr p (k + 1))
      · exact con_off fun e => hx (mem_image.2 ⟨x.1, hxs, e.symm⟩)
      · exact con_next (next tr hF hk fun _ _ i h1 h2 h3 => hxs (mem_hit.2 ⟨i, h1, h2, h3⟩))
    · exact con_next (next tr hF hk fun h1 h2 => absurd ⟨hk, h1, h2⟩ hs)
  · -- the runs are rows
    intro k hk hne
    have hs := hX k hne
    obtain ⟨h1, h2, -⟩ := run_priced tr hF hs
    rw [hX' k hs]
    have h3 := exec_run tr h1.le h2 hs.2.1 (nr_mem (k := k + 1) hk hF).2 (hit c k (nr p (k + 1)))
      (fun i h4 h5 s h6 => mem_hit.2 ⟨i, h4, h5, h6⟩) (nm Z F k) (fun s _ s' _ e => (Prod.ext_iff.1 e).1)
      (con Z F k) (con Z F (k + 1)) (fun s _ => ?_) fun s _ => ?_
    · convert h3
    · rw [con_nm]
      simp only [Z]
      rw [nr_self hs.2.1]
    · rw [con_nm']
  · -- the levels
    intro k hk l hl' hkl x h1 h2
    have hs := hX k ⟨x, h1⟩
    have hs' := hX l ⟨x, h2⟩
    have hpk := hp k ⟨x, h1⟩
    have hpl := hp l ⟨x, h2⟩
    rw [hX' k hs] at h1
    rw [hX' l hs'] at h2
    obtain ⟨s, h3, rfl⟩ := mem_image.1 h1
    obtain ⟨s', h4, h5⟩ := mem_image.1 h2
    obtain rfl : s' = s := congrArg Prod.fst h5
    obtain ⟨i, h6, h7, h8⟩ := mem_hit.1 h3
    obtain ⟨i', h9, h10, h11⟩ := mem_hit.1 h4
    have h12 : nr p (k + 1) ≤ l := nr_le hkl hs'.2.1
    obtain ⟨-, h13, h14⟩ := run_priced tr hF hs
    obtain ⟨-, h15, h16⟩ := run_priced tr hF hs'
    have h17 : Lev R a b (j i) (j i') := chain tr hw hl (fun t h18 h19 => nm_eq hl'.le h5.symm h18 h19) _ i i' le_rfl h6
      (by omega) h10 (by omega) (h14 i h6 h7) (h16 i' h9 h10) h8 h11
    exact (((lev_of_eq (run_window tr hF hw hs h6 h7)).trans h17).trans
      (lev_of_eq (run_window tr hF hw hs' h9 h10).symm)).lt hRa (hj k hk l hl' hkl hpk hpl)
  · exact fun k hk hne => lev_lt hRa (hJ k hk (hp k hne))

end Pancake.Blank
