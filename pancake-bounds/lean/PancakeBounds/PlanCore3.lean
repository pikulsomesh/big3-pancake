import PancakeBounds.PlanCore2

/-! # Lists of rows, and one cycle that has a start (towards `core_rows`) -/

namespace Pancake.FT
open Pancake.Rows

namespace TargetData
variable {t K : ℕ} {d : TargetData t K} {ch : Fin t → Bool} {T : Set (Fin t)} {R : Set (Ct t)} {N : Set (Fin t)}

theorem cutL_inj {c c' : Ct t} (h : cutL c = cutL c') : c = c' := by
  rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
  · exact Prod.ext (congrArg (fun e => e.1.1) h) (congrArg (fun e => e.2) h)
  · exact absurd (congrArg (fun e => e.1.2) h) (sw_ne c)
theorem sw_inj {c c' : Ct t} (h0 : 0 < (c.1 : ℕ)) (h0' : 0 < (c'.1 : ℕ)) (h : sw c = sw c') : c = c' := by
  obtain ⟨i, b⟩ := c; obtain ⟨j, b'⟩ := c'
  dsimp only at h0 h0'
  cases b <;> cases b' <;> simp [sw, Fin.ext_iff] at h ⊢ <;> omega

/-- a contact is no link of the start -/
theorem arrow_not_mem {k : Fin t} {τ : Tg t} (h0 : inc ch τ ∈ d.cutsIn) (h : inc ch τ ≠ (k, ch k)) :
    arrow ch k τ ∉ d.G := by
  rintro (⟨c, hc, h1⟩ | ⟨i, -, h1⟩)
  · rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact sw_ne c (by rw [← h2]; rfl)
    · have : (k, ch k) = c := Prod.ext (congrArg (fun e => e.1.1) h2) (congrArg (fun e => e.2) h2)
      cases τ with
      | x j => exact sw_ne c (by rw [← h3]; rfl)
      | w c' => exact h ((sw_inj (d.pos_of (Or.inl h0)) (d.pos_of hc) h3).trans this.symm)
  · rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      have := congrArg (fun e => e.1.2) h2 <;> simp [sx] at this

/-- the rows `rs` make the cuts `R` and the arrows of `N`, and all are good -/
structure Inv (d : TargetData t K) (ch : Fin t → Bool) (T : Set (Fin t)) (R : Set (Ct t)) (N : Set (Fin t))
    (rs : List (Row (Lt t))) : Prop where
  sub : R ⊆ d.cutsIn
  proper : Proper d.G rs
  good : ∀ rs₁ r rs₂, rs = rs₁ ++ r :: rs₂ →
    RowGood (afterRows d.G rs₁) (pairsOf T) r ∧ ∃ s t, OneLinkAll (afterRows d.G rs₁ \ cuts r) r s t
  cutsEq : allCuts rs = {l | ∃ c ∈ R, l = cutL c}
  consEq : allContacts rs = {l | ∃ k ∈ N, ∃ τ, d.tg k = some τ ∧ l = arrow ch k τ}

theorem Inv.congr {rs : List (Row (Lt t))} (h : Inv d ch T R N rs) {ch' : Fin t → Bool}
    (hc : ∀ k ∈ N, ∀ τ, d.tg k = some τ → ch' k = ch k ∧ ch' τ.owner = ch τ.owner) : Inv d ch' T R N rs := by
  refine ⟨h.sub, h.proper, h.good, h.cutsEq, h.consEq.trans ?_⟩
  have key : ∀ k ∈ N, ∀ τ, d.tg k = some τ → arrow ch k τ = arrow ch' k τ := by
    intro k hk τ hτ
    obtain ⟨h1, h2⟩ := hc k hk τ hτ
    cases τ with
    | w c => simp [arrow, tslot, h1]
    | x j => simp only [Tg.owner] at h2; simp [arrow, tslot, h1, h2]
  ext l
  constructor
  · rintro ⟨k, hk, τ, hτ, rfl⟩; exact ⟨k, hk, τ, hτ, key k hk τ hτ⟩
  · rintro ⟨k, hk, τ, hτ, rfl⟩; exact ⟨k, hk, τ, hτ, (key k hk τ hτ).symm⟩

theorem allCuts_append {α : Type} (rs : List (Row α)) (r : Row α) : allCuts (rs ++ [r]) = allCuts rs ∪ cuts r := by
  ext l; simp [allCuts, or_and_right, exists_or]
theorem allContacts_append {α : Type} (rs : List (Row α)) (r : Row α) :
    allContacts (rs ++ [r]) = allContacts rs ∪ {l | l ∈ contacts r} := by
  ext l; simp [allContacts, or_and_right, exists_or]

/-- **One more row.** -/
theorem Inv.snoc {rs : List (Row (Lt t))} (h : Inv d ch T R N rs) {r : Row (Lt t)} (A : List (Ct t))
    (hA : r.map cut = A.map cutL) (hn : A.Nodup) (hAc : ∀ c ∈ A, c ∈ d.cutsIn ∧ c ∉ R) (hr : r ≠ [])
    {M : Set (Fin t)} (hcon : ∀ l, l ∈ contacts r ↔ ∃ k ∈ M, ∃ τ, d.tg k = some τ ∧ l = arrow ch k τ)
    (hM : ∀ k ∈ M, ∀ τ, d.tg k = some τ → inc ch τ ∈ d.cutsIn ∧ inc ch τ ≠ (k, ch k))
    {R' : Set (Ct t)} (hR' : ∀ c, c ∈ R' ↔ c ∈ R ∨ c ∈ A) (hg : Gd d ch T R' N r) :
    Inv d ch T R' (N ∪ M) (rs ++ [r]) := by
  have hcuts : cuts r = {l | ∃ c ∈ A, l = cutL c} := by
    ext l
    have h1 : l ∈ r.map cut ↔ l ∈ A.map cutL := by rw [hA]
    simp only [List.mem_map] at h1
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨c, h2, h3⟩ := h1.1 ⟨v, hv, rfl⟩
      exact ⟨c, h2, h3.symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨c, h2, h3⟩ := h1.2 ⟨c, hc, rfl⟩
      exact ⟨c, h2, h3.symm⟩
  have hin : ∀ c ∈ d.cutsIn, cutL c ∈ d.G := fun c hc => Or.inl ⟨c, Or.inl hc, rfl⟩
  have hst : ∀ l ∈ afterRows d.G rs, l ∉ cuts r → ∀ R'' : Set (Ct t), (∀ c ∈ R'', c ∈ R' ∨ l ≠ cutL c) →
      l ∈ d.St ch R'' N := by
    rintro l (⟨h1, h2⟩ | h1) h3 R'' hR''
    · rcases h1 with ⟨c, hc, rfl⟩ | h1
      · refine Or.inl ⟨c, hc, fun h4 => ?_, rfl⟩
        rcases (hR'' c h4) with h5 | h5
        · rcases (hR' c).1 h5 with h5 | h5
          · have : cutL c ∈ allCuts rs := by rw [h.cutsEq]; exact ⟨c, h5, rfl⟩
            exact h2 this
          · exact h3 (by rw [hcuts]; exact ⟨c, h5, rfl⟩)
        · exact h5 rfl
      · exact Or.inr (Or.inl h1)
    · have : l ∈ allContacts rs := h1
      rw [h.consEq] at this
      exact Or.inr (Or.inr this)
  have hst1 : afterRows d.G rs \ cuts r ⊆ d.St ch R' N := fun l hl => hst l hl.1 hl.2 R' fun _ h => Or.inl h
  have hst2 : ∀ v b, (afterRows d.G rs \ {cutL (v, b)}) \ cuts r ⊆ d.St ch (insert (v, b) R') N := by
    intro v b l hl
    refine hst l hl.1.1 hl.2 _ fun c hc => ?_
    rcases hc with rfl | hc
    · exact Or.inr hl.1.2
    · exact Or.inl hc
  have tr : ∀ {a b : Lt t}, (¬ SamePiece (d.St ch R' N) a b ∨
      ∃ v ∈ T, ∀ b', ¬ SamePiece (d.St ch (insert (v, b') R') N) a b) →
      ¬ SamePiece (afterRows d.G rs \ cuts r) a b ∨ ∃ p ∈ pairsOf T,
        ¬ SamePiece ((afterRows d.G rs \ {p.1}) \ cuts r) a b ∧
        ¬ SamePiece ((afterRows d.G rs \ {p.2}) \ cuts r) a b := by
    intro a b hab
    rcases hab with h | ⟨v, hv, h⟩
    · exact Or.inl fun h' => h (h'.mono_links hst1)
    · exact Or.inr ⟨_, ⟨v, hv, rfl⟩, fun h' => h false (h'.mono_links (hst2 v false)),
        fun h' => h true (h'.mono_links (hst2 v true))⟩
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro c hc
    rcases (hR' c).1 hc with h1 | h1
    · exact h.sub h1
    · exact (hAc c h1).1
  · simp only [List.flatten_append, List.flatten_singleton, List.map_append]
    rw [List.nodup_append]
    refine ⟨h.proper.nodup, ?_, ?_⟩
    · rw [hA]; exact hn.map fun _ _ h => cutL_inj h
    · intro l hl l' hl' e
      subst e
      rw [hA] at hl'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl'
      obtain ⟨v, hv, h1⟩ := List.mem_map.1 hl
      obtain ⟨r', h2, h3⟩ := List.mem_flatten.1 hv
      have : cutL c ∈ allCuts rs := ⟨r', h2, v, h3, h1.symm⟩
      rw [h.cutsEq] at this
      obtain ⟨c', h4, h5⟩ := this
      exact (hAc c hc).2 (by rwa [cutL_inj h5])
  · intro r' hr'
    rcases List.mem_append.1 hr' with h1 | h1
    · exact h.proper.sub r' h1
    · rw [List.mem_singleton.1 h1, hcuts]
      rintro l ⟨c, hc, rfl⟩
      exact hin c (hAc c hc).1
  · intro r' hr'
    rcases List.mem_append.1 hr' with h1 | h1
    · exact h.proper.new r' h1
    · rw [List.mem_singleton.1 h1]
      intro l hl
      obtain ⟨k, hk, τ, hτ, rfl⟩ := (hcon l).1 hl
      exact arrow_not_mem (hM k hk τ hτ).1 (hM k hk τ hτ).2
  · intro r' hr'
    rcases List.mem_append.1 hr' with h1 | h1
    · exact h.proper.nonempty r' h1
    · rwa [List.mem_singleton.1 h1]
  · intro rs₁ r' rs₂ e
    rcases List.eq_nil_or_concat rs₂ with rfl | ⟨rs₃, r'', rfl⟩
    · obtain ⟨rfl, h2⟩ := List.append_inj' e rfl
      obtain rfl : r = r' := by simpa using h2
      obtain ⟨s, t', h3⟩ := hg.one
      obtain ⟨s₁, t₁, h4⟩ := hg.tight
      exact ⟨⟨⟨s, t', h3.mono hst1⟩, fun a b hab => tr (hg.con a b hab)⟩, s₁, t₁,
        fun u w hu hw hne hp => h4 u w hu hw hne (hp.mono_links hst1)⟩
    · have e' : rs ++ [r] = (rs₁ ++ r' :: rs₃) ++ [r''] := by simpa using e
      obtain ⟨h1, -⟩ := List.append_inj' e' rfl
      exact h.good rs₁ r' rs₃ h1
  · rw [allCuts_append, h.cutsEq, hcuts]
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq, hR', or_and_right, exists_or]
  · rw [allContacts_append, h.consEq]
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq, hcon, or_and_right, exists_or]

/-- the first rows cut single links -/
theorem exists_base (ch : Fin t → Bool) (T : Set (Fin t)) (A : Finset (Ct t)) (hA : ∀ c ∈ A, c ∈ d.cutsIn) :
    ∃ rs, Inv d ch T (↑A) ∅ rs := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, ⟨by simp, by simp, by simp, by simp⟩, fun rs₁ r rs₂ h => by simp at h, ?_, ?_⟩ <;>
      simp [allCuts, allContacts]
  | insert a A ha ih =>
    obtain ⟨rs, h⟩ := ih fun c hc => hA c (by simp [hc])
    refine ⟨rs ++ [[(sw a, sx a)]], ?_⟩
    have := h.snoc (r := [(sw a, sx a)]) (M := ∅) (R' := ↑A ∪ {a}) [a] rfl (by simp)
      (by simpa using ⟨hA a (by simp), ha⟩) (by simp) (by simp [contacts]) (by simp)
      (fun c => by simp only [Set.mem_union, Set.mem_singleton_iff, List.mem_singleton])
      (gd_one (by simp) (hA a (by simp)) (by simpa using ha))
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
    simpa only [Set.union_empty] using this

theorem Inv.one {rs : List (Row (Lt t))} (h : Inv d ch T R N rs) (hN : ∀ k ∈ N, ∀ b, (k, b) ∈ R) {a : Ct t}
    (ha : a ∈ d.cutsIn) (haR : a ∉ R) : Inv d ch T (R ∪ {a}) N (rs ++ [[(sw a, sx a)]]) := by
  have := h.snoc (r := [(sw a, sx a)]) (M := ∅) (R' := R ∪ {a}) [a] rfl (by simp)
    (by simpa using ⟨ha, haR⟩) (by simp) (by simp [contacts]) (by simp)
    (fun c => by simp only [Set.mem_union, Set.mem_singleton_iff, List.mem_singleton]) (gd_one hN ha haR)
  simpa using this

theorem Inv.arrow {rs : List (Row (Lt t))} (h : Inv d ch T R N rs) {w : Fin t} {τ : Tg t} (hτ : d.tg w = some τ)
    (ha : (w, ch w) ∈ d.cutsIn) (ha' : inc ch τ ∈ d.cutsIn) (haR : (w, ch w) ∉ R) (ha'R : inc ch τ ∉ R)
    (hne : inc ch τ ≠ (w, ch w)) (hg : Gd d ch T (R ∪ {(w, ch w), inc ch τ}) N (rowA ch w τ)) :
    Inv d ch T (R ∪ {(w, ch w), inc ch τ}) (N ∪ {w}) (rs ++ [rowA ch w τ]) := by
  refine h.snoc [(w, ch w), inc ch τ] ?_ (by simpa using hne.symm) ?_ (by simp [rowA]) ?_ ?_
    (fun c => by simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil,
      or_false]) hg
  · rw [rowA, List.map_cons, List.map_cons, (at_inc ch τ).cut]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨ha, haR⟩, ha', ha'R⟩
  · intro l
    simp [rowA, contacts, hτ, Pancake.FT.arrow]
  · intro k hk τ' hτ'
    rw [Set.mem_singleton_iff.1 hk] at hτ' ⊢
    rw [hτ] at hτ'
    rw [← Option.some.inj hτ']
    exact ⟨ha', hne⟩

/-! ### Cycles -/

/-- the owner of the target of the arrow -/
def nx (d : TargetData t K) (i : Fin t) : Fin t := match d.tg i with
  | some τ => τ.owner
  | none => i
theorem nx_eq {i : Fin t} {τ : Tg t} (h : d.tg i = some τ) : d.nx i = τ.owner := by simp [nx, h]

/-- `v` lies on a cycle of length `m` -/
structure IsCyc (d : TargetData t K) (v : Fin t) (m : ℕ) : Prop where
  per : Function.minimalPeriod d.nx v = m
  pos : 0 < m
  tg : ∀ j, d.tg (d.nx^[j] v) ≠ none
def orb (d : TargetData t K) (v : Fin t) : Set (Fin t) := {x | ∃ j, x = d.nx^[j] v}

namespace IsCyc
variable {v : Fin t} {m : ℕ}
theorem back (h : d.IsCyc v m) : d.nx^[m] v = v := by
  rw [← h.per]; exact Function.iterate_minimalPeriod
theorem inj (h : d.IsCyc v m) {i j : ℕ} (hi : i < m) (hj : j < m) (e : d.nx^[i] v = d.nx^[j] v) : i = j := by
  rw [← h.per] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj e
theorem shift (h : d.IsCyc v m) (k : ℕ) : d.IsCyc (d.nx^[k] v) m := by
  refine ⟨?_, h.pos, fun j => ?_⟩
  · rw [← h.per]
    exact Function.minimalPeriod_apply_iterate
      (Function.mem_periodicPts.2 ⟨m, h.pos, h.back⟩) k
  · rw [← Function.iterate_add_apply]; exact h.tg _
theorem mod (h : d.IsCyc v m) (j : ℕ) : d.nx^[j % m] v = d.nx^[j] v :=
  (show Function.IsPeriodicPt d.nx m v from h.back).iterate_mod_apply j
theorem orb_lt (h : d.IsCyc v m) {x : Fin t} (hx : x ∈ d.orb v) : ∃ j < m, x = d.nx^[j] v := by
  obtain ⟨j, rfl⟩ := hx
  exact ⟨j % m, Nat.mod_lt _ h.pos, (h.mod j).symm⟩
theorem orb_shift (h : d.IsCyc v m) (k : ℕ) : d.orb (d.nx^[k] v) = d.orb v := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j + k, (Function.iterate_add_apply _ _ _ _).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j + (m * k - k), ?_⟩
    have h1 : k ≤ m * k := Nat.le_mul_of_pos_left k h.pos
    rw [← Function.iterate_add_apply, show j + (m * k - k) + k = j + m * k by omega, ← h.mod (j + m * k),
      Nat.add_mul_mod_self_left, h.mod]
end IsCyc

/-- the cuts made before the row of the `k`-th vertex of the cycle of `v` -/
def RR (d : TargetData t K) (ch : Fin t → Bool) (v : Fin t) (R₀ : Set (Ct t)) (k : ℕ) : Set (Ct t) :=
  {c | c ∈ R₀ ∨ (∃ j, 1 ≤ j ∧ j < k ∧ c.1 = d.nx^[j] v) ∨ c = (v, ch v) ∨ c = (d.nx^[k] v, !ch (d.nx^[k] v))}
def NN (d : TargetData t K) (v : Fin t) (S : Set (Fin t)) (k : ℕ) : Set (Fin t) :=
  {x | x ∈ S ∨ ∃ j < k, x = d.nx^[j] v}

/-- the condition of `gd_tail` on the first contact -/
def TailOK (d : TargetData t K) (ch : Fin t → Bool) (R : Set (Ct t)) (o : Fin t) (c₀ : Ct t)
    (w : Fin t) : Prop :=
  d.SepBy R (3 * o) (pos (sw c₀).1) ∨
    (ch w = true ∧ (o : ℕ) < w ∧ (c₀.1 : ℕ) ≤ w ∧ c₀.2 = false ∧ ((d.nx w : Fin t) : ℕ) < w)

theorem inc_eq {w : Fin t} {τ : Tg t} (hτ : d.tg w = some τ) (h : ∀ c, d.tg w = some (.w c) → ch c.1 = !c.2) :
    inc ch τ = (d.nx w, !ch (d.nx w)) := by
  rw [nx_eq hτ]
  cases τ with
  | w c => simp [inc, Tg.owner, h c hτ]
  | x j => rfl

theorem mem_both {v : Fin t} {m : ℕ} (h : d.IsCyc v m) (j : ℕ) (b : Bool) : (d.nx^[j] v, b) ∈ d.cutsIn :=
  d.both _ (h.tg j) b

/-- the later rows of a cycle -/
theorem tail_rows {v : Fin t} {m : ℕ} (h : d.IsCyc v m) {S : Set (Fin t)} {R₀ : Set (Ct t)}
    (hS : ∀ k ∈ S, ∀ b, (k, b) ∈ R₀) (hR₀ : ∀ j b, (d.nx^[j] v, b) ∉ R₀) {c₀ : Ct t}
    (hv : d.tg v = some (.w c₀)) {k₀ : ℕ} (h1 : 1 ≤ k₀)
    (hin : ∀ j, k₀ ≤ j → j < m → ∀ c, d.tg (d.nx^[j] v) = some (.w c) → ch c.1 = !c.2)
    (hC : ∀ k, k₀ ≤ k → k < m → TailOK d ch (RR d ch v R₀ k) v c₀ (d.nx^[k] v))
    {rs : List (Row (Lt t))} (hI : Inv d ch T (RR d ch v R₀ k₀) (NN d v S k₀) rs) :
    ∀ k, k₀ ≤ k → k ≤ m → ∃ rs', Inv d ch T (RR d ch v R₀ k) (NN d v S k) rs' := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => ⟨rs, hI⟩
  | succ k hk ih =>
    intro hkm
    obtain ⟨rs', h2⟩ := ih (by omega)
    obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 (h.tg k)
    have hkm' : k < m := by omega
    have hinc : inc ch τ = (d.nx^[k + 1] v, !ch (d.nx^[k + 1] v)) := by
      rw [inc_eq hτ (hin k hk hkm'), Function.iterate_succ_apply']
    have hne : ∀ j, j < k → d.nx^[j] v ≠ d.nx^[k] v := fun j hj e => by
      have := h.inj (by omega) hkm' e; omega
    have h0k : v ≠ d.nx^[k] v := hne 0 (by omega)
    -- the next vertex is new or the first one
    have hnew : ∀ j, 1 ≤ j → j ≤ k → d.nx^[j] v ≠ d.nx^[k + 1] v := fun j hj hj' e => by
      rcases Nat.lt_or_ge (k + 1) m with h3 | h3
      · have := h.inj (by omega) h3 e; omega
      · rw [show k + 1 = m by omega, h.back] at e
        have := h.inj (j := 0) (by omega) h.pos e; omega
    have haR : (d.nx^[k] v, ch (d.nx^[k] v)) ∉ RR d ch v R₀ k := by
      rintro (h3 | ⟨j, h3, h4, h5⟩ | h3 | h3)
      · exact hR₀ _ _ h3
      · exact hne j h4 h5.symm
      · exact h0k (congrArg Prod.fst h3).symm
      · have := congrArg Prod.snd h3; simp at this
    have ha'R : inc ch τ ∉ RR d ch v R₀ k := by
      rw [hinc]
      rintro (h3 | ⟨j, h3, h4, h5⟩ | h3 | h3)
      · exact hR₀ _ _ h3
      · exact hnew j h3 h4.le h5.symm
      · have h4 := congrArg Prod.fst h3
        have h5 := congrArg Prod.snd h3
        simp only at h4 h5; rw [h4] at h5; simp at h5
      · exact hnew k (by omega) le_rfl (congrArg Prod.fst h3).symm
    have hne2 : (inc ch τ).1 ≠ d.nx^[k] v := by
      rw [hinc]; exact (hnew k (by omega) le_rfl).symm
    have ha' : inc ch τ ∈ d.cutsIn := by rw [hinc]; exact mem_both h _ _
    refine ⟨rs' ++ [rowA ch (d.nx^[k] v) τ], ?_⟩
    have := h2.arrow hτ (mem_both h _ _) ha' haR ha'R (fun h => hne2 (congrArg Prod.fst h))
      (gd_tail (o := v) (c₀ := c₀) ?_ hv ?_ h0k ha' (Or.inr (Or.inr (Or.inr rfl))) ha'R hne2 ?_)
    · convert this using 1
      · ext ⟨i, b⟩
        simp only [RR, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, hinc]
        constructor
        · rintro (h3 | ⟨j, h3, h4, h5⟩ | h3 | h3)
          · exact Or.inl (Or.inl h3)
          · rcases Nat.lt_or_ge j k with h6 | h6
            · exact Or.inl (Or.inr (Or.inl ⟨j, h3, h6, h5⟩))
            · obtain rfl : j = k := by omega
              subst h5
              by_cases h7 : b = ch (d.nx^[j] v)
              · rw [h7]; simp
              · obtain rfl : b = !ch (d.nx^[j] v) := by
                  cases b <;> cases h' : ch (d.nx^[j] v) <;> simp_all
                simp
          · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr h3)
        · rintro ((h3 | ⟨j, h3, h4, h5⟩ | h3 | h3) | h3 | h3)
          · exact Or.inl h3
          · exact Or.inr (Or.inl ⟨j, h3, by omega, h5⟩)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inl ⟨k, by omega, by omega, congrArg Prod.fst h3⟩)
          · exact Or.inr (Or.inl ⟨k, by omega, by omega, congrArg Prod.fst h3⟩)
          · exact Or.inr (Or.inr (Or.inr h3))
      · ext x
        simp only [NN, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro (h3 | ⟨j, h3, h4⟩)
          · exact Or.inl (Or.inl h3)
          · rcases Nat.lt_or_ge j k with h6 | h6
            · exact Or.inl (Or.inr ⟨j, h6, h4⟩)
            · obtain rfl : j = k := by omega
              exact Or.inr h4
        · rintro ((h3 | ⟨j, h3, h4⟩) | h3)
          · exact Or.inl h3
          · exact Or.inr ⟨j, by omega, h4⟩
          · exact Or.inr ⟨k, by omega, h3⟩
    · rintro x (h3 | ⟨j, h3, h4⟩) hx b
      · exact Or.inl (hS x h3 b)
      · refine Or.inr (Or.inl ⟨j, Nat.pos_of_ne_zero ?_, h3, h4⟩)
        rintro rfl; exact hx h4
    · rintro (h3 | ⟨j, h3, h4⟩)
      · exact hR₀ k true (hS _ h3 _)
      · exact hne j h3 h4.symm
    · have := hC k hk hkm'
      rw [inc_fst, ← nx_eq hτ]
      exact this

/-- the state after a whole cycle -/
theorem RR_end {v : Fin t} {m : ℕ} (h : d.IsCyc v m) (R₀ : Set (Ct t)) :
    RR d ch v R₀ m = R₀ ∪ {c | c.1 ∈ d.orb v} := by
  ext ⟨i, b⟩
  simp only [RR, h.back, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro (h3 | ⟨j, h3, h4, h5⟩ | h3 | h3)
    · exact Or.inl h3
    · exact Or.inr ⟨j, h5⟩
    · exact Or.inr ⟨0, congrArg Prod.fst h3⟩
    · exact Or.inr ⟨0, congrArg Prod.fst h3⟩
  · rintro (h3 | h3)
    · exact Or.inl h3
    · obtain ⟨j, h4, h5⟩ := h.orb_lt h3
      rcases Nat.eq_zero_or_pos j with rfl | h6
      · rw [Function.iterate_zero_apply] at h5; subst h5
        by_cases h7 : b = ch i
        · rw [h7]; simp
        · obtain rfl : b = !ch i := by cases b <;> cases h' : ch i <;> simp_all
          simp
      · exact Or.inr (Or.inl ⟨j, h6, h4, h5⟩)
theorem NN_end {v : Fin t} {m : ℕ} (h : d.IsCyc v m) (S : Set (Fin t)) : NN d v S m = S ∪ d.orb v := by
  ext x
  constructor
  · rintro (h3 | ⟨j, -, h3⟩)
    · exact Or.inl h3
    · exact Or.inr ⟨j, h3⟩
  · rintro (h3 | h3)
    · exact Or.inl h3
    · exact Or.inr (h.orb_lt h3)

/-- **A cycle with a start.** -/
theorem cycle_start {v : Fin t} {m : ℕ} (h : d.IsCyc v m) {S : Set (Fin t)} {R₀ : Set (Ct t)}
    (hS : ∀ k ∈ S, ∀ b, (k, b) ∈ R₀) (hR₀ : ∀ j b, (d.nx^[j] v, b) ∉ R₀) {c₀ : Ct t}
    (hv : d.tg v = some (.w c₀))
    (hin : ∀ j, j < m → ∀ c, d.tg (d.nx^[j] v) = some (.w c) → ch c.1 = !c.2)
    (hC : d.SepBy {(v, ch v), c₀} (3 * v) (pos (sw c₀).1) ∨
      ((∃ v' ∈ T, ∀ b, d.SepBy {(v', b)} (3 * v) (pos (sw c₀).1)) ∧ m = 2 ∧ (v : ℕ) < d.nx v ∧
        ch (d.nx v) = true))
    {rs : List (Row (Lt t))} (hI : Inv d ch T R₀ S rs) :
    ∃ rs', Inv d ch T (R₀ ∪ {c | c.1 ∈ d.orb v}) (S ∪ d.orb v) rs' := by
  have hinc : c₀ = (d.nx v, !ch (d.nx v)) := inc_eq (ch := ch) hv (hin 0 h.pos)
  have e0 := hR₀ 0
  have e1 := hR₀ 1
  have m1 := mem_both h 0 (ch v)
  have m2 := mem_both h 1 (!ch (d.nx v))
  simp only [Function.iterate_zero_apply, Function.iterate_one, ← hinc] at e0 e1 m1 m2
  have hc0R : c₀ ∉ R₀ := by rw [hinc]; exact e1 _
  have hne : c₀ ≠ (v, ch v) := by
    rw [hinc]; intro h3
    have h4 := congrArg Prod.fst h3
    have h5 := congrArg Prod.snd h3
    dsimp only at h4 h5; rw [h4] at h5; simp at h5
  have hfirst := hI.arrow hv m1 m2 (e0 _) hc0R hne (gd_first (τ := .w c₀) hS m1 m2 (e0 _) hc0R hne ?_)
  · have eR : R₀ ∪ {(v, ch v), inc ch (.w c₀)} = RR d ch v R₀ 1 := by
      ext c
      simp only [RR, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, inc,
        Function.iterate_one, ← hinc]
      constructor
      · rintro (h3 | h3 | h3) <;> simp [h3]
      · rintro (h3 | ⟨j, h3, h4, -⟩ | h3 | h3)
        · simp [h3]
        · omega
        · simp [h3]
        · simp [h3]
    have eN : S ∪ {v} = NN d v S 1 := by
      ext x
      simp only [NN, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.lt_one_iff, exists_eq_left,
        Function.iterate_zero_apply]
    rw [eR, eN] at hfirst
    have := tail_rows h hS hR₀ hv le_rfl (fun j _ hj => hin j hj) ?_ hfirst m h.pos le_rfl
    · rwa [RR_end h, NN_end h] at this
    intro k hk hkm
    rcases hC with h3 | ⟨-, rfl, h5, h6⟩
    · refine Or.inl (h3.mono ?_)
      rintro c (rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases Nat.lt_or_ge 1 k with h4 | h4
        · exact Or.inr (Or.inl ⟨1, le_rfl, h4, by rw [hinc]; rfl⟩)
        · obtain rfl : k = 1 := by omega
          exact Or.inr (Or.inr (Or.inr hinc))
    · obtain rfl : k = 1 := by omega
      have h7 : d.nx (d.nx v) = v := h.back
      refine Or.inr ⟨h6, h5, ?_, ?_, ?_⟩
      · rw [hinc]; exact le_rfl
      · rw [hinc]; simp [h6]
      · rw [Function.iterate_one, h7]; exact h5
  · rcases hC with h3 | ⟨⟨v', hv', h3⟩, -⟩
    · exact Or.inl (h3.mono Set.subset_union_right)
    · exact Or.inr ⟨v', hv', fun b => (h3 b).mono (by simp)⟩

end TargetData
end Pancake.FT
