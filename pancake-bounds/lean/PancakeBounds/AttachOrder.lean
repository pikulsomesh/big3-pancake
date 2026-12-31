import PancakeBounds.AttachDef
import PancakeBounds.AttachCount
import PancakeBounds.AttachRun

/-!
# The order from random slots, and the state of the game

`ord f π`: the agents ordered by their slot `f`, and by `π` inside a slot. For random `f` and `π` this is a uniformly random order (`ord_mean`).
`Policy.real`: at every moment of the game the links are links of a stack. `Policy.meet_mean`: with broken links an agent shares a piece with
few others in the mean. `Policy.late`: the state at the start of a slot does not change when an agent moves to another late slot.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart Finset

section Order
variable {N m : ℕ}

/-- `j` comes before `i`: slot, then `π` -/
def Bfr (f : Fin N → Fin m) (π : Equiv.Perm (Fin N)) (j i : Fin N) : Prop := f j < f i ∨ (f j = f i ∧ π j < π i)

theorem Bfr.trans' {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {i j k : Fin N} (h : Bfr f π i j) (h' : Bfr f π j k) : Bfr f π i k := by
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h3, h4⟩
  · exact .inl (h.trans h')
  · exact .inl (h3 ▸ h)
  · exact .inl (h1 ▸ h')
  · exact .inr ⟨h1.trans h3, h2.trans h4⟩

theorem Bfr.irr {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} (i : Fin N) : ¬ Bfr f π i i := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem Bfr.tot {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {i j : Fin N} (h : i ≠ j) : Bfr f π i j ∨ Bfr f π j i := by
  rcases lt_trichotomy (f i) (f j) with h1 | h1 | h1
  · exact .inl (.inl h1)
  · rcases lt_or_gt_of_ne (fun h2 => h (π.injective h2) : π i ≠ π j) with h2 | h2
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1.symm, h2⟩)
  · exact .inr (.inl h1)

open Classical in
/-- the number of agents before `i` -/
noncomputable def rank (f : Fin N → Fin m) (π : Equiv.Perm (Fin N)) (i : Fin N) : ℕ := (univ.filter fun j => Bfr f π j i).card

theorem rank_lt {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {i j : Fin N} (h : Bfr f π j i) : rank f π j < rank f π i := by
  classical
  refine card_lt_card ⟨fun k hk => ?_, fun h1 => ?_⟩
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2.trans' h⟩
  · exact Bfr.irr j (mem_filter.1 (h1 (mem_filter.2 ⟨mem_univ j, h⟩))).2

theorem rank_iff {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {i j : Fin N} : rank f π j < rank f π i ↔ Bfr f π j i := by
  refine ⟨fun h => ?_, rank_lt⟩
  by_cases h1 : j = i
  · subst h1; exact absurd h (lt_irrefl _)
  · exact (Bfr.tot h1).resolve_right fun h2 => absurd (rank_lt h2) h.asymm

theorem rank_bound (f : Fin N → Fin m) (π : Equiv.Perm (Fin N)) (i : Fin N) : rank f π i < N := by
  classical
  have : rank f π i < (univ : Finset (Fin N)).card :=
    card_lt_card ⟨subset_univ _, fun h => Bfr.irr i (mem_filter.1 (h (mem_univ i))).2⟩
  simpa using this

/-- the order -/
noncomputable def ord (f : Fin N → Fin m) (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => ⟨rank f π i, rank_bound f π i⟩) (Finite.injective_iff_bijective.1 fun i j h => by
    by_contra h1
    have h2 : rank f π i = rank f π j := congrArg Fin.val h
    rcases Bfr.tot (f := f) (π := π) h1 with h3 | h3 <;> have := rank_lt h3 <;> omega)

theorem ord_iff {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {i j : Fin N} : ord f π j < ord f π i ↔ Bfr f π j i := by
  rw [← rank_iff]; exact Iff.rfl

theorem ord_comp (f : Fin N → Fin m) (π τ : Equiv.Perm (Fin N)) : ord (f ∘ τ) (τ.trans π) = τ.trans (ord f π) := by
  classical
  ext i
  change rank (f ∘ τ) (τ.trans π) i = rank f π (τ i)
  refine card_bij' (fun j _ => τ j) (fun j _ => τ.symm j) ?_ ?_ ?_ ?_
  · intro j hj; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
  · intro j hj
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have := (mem_filter.1 hj).2
    simpa [Bfr] using this
  · intro j _; simp
  · intro j _; simp

/-- **The order is uniformly random.** -/
theorem ord_mean (F : Equiv.Perm (Fin N) → ℚ) : ∑ f : Fin N → Fin m, ∑ π, F (ord f π) = Fintype.card (Fin N → Fin m) * ∑ σ, F σ := by
  have h1 : ∀ τ : Equiv.Perm (Fin N), ∑ f : Fin N → Fin m, ∑ π, F (ord f π) = ∑ f : Fin N → Fin m, ∑ π, F (τ.trans (ord f π)) := by
    intro τ
    rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin m)))]
    refine sum_congr rfl fun f _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine sum_congr rfl fun π _ => ?_
    rw [← ord_comp]; congr 1
  have h2 : ∑ τ : Equiv.Perm (Fin N), ∑ f : Fin N → Fin m, ∑ π, F (ord f π) =
      ∑ _f : Fin N → Fin m, ∑ _π : Equiv.Perm (Fin N), ∑ σ, F σ := by
    rw [sum_congr rfl fun τ _ => h1 τ, sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    exact Equiv.sum_comp (Equiv.mulLeft (ord f π)) F
  simp only [sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : ((Fintype.card (Equiv.Perm (Fin N)) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  apply mul_left_cancel₀ h3
  rw [h2]; ring
end Order

section State
variable {α : Type} {GQ E A : Links α} {B N H : ℕ} {h : Fin N → Fin H} {R : Equiv.Perm (Fin N) → Fin N → List (Row α)}

theorem Bef.trans' {σ : Equiv.Perm (Fin N)} {i j k : Fin N} (h1 : Bef h σ i j) (h2 : Bef h σ j k) : Bef h σ i k := by
  rcases h1 with h1 | ⟨h1, h3⟩ <;> rcases h2 with h2 | ⟨h2, h4⟩
  · exact .inl (h1.trans h2)
  · exact .inl (h2 ▸ h1)
  · exact .inl (h1 ▸ h2)
  · exact .inr ⟨h1.trans h2, h3.trans h4⟩

theorem Bef.irr {σ : Equiv.Perm (Fin N)} (i : Fin N) : ¬ Bef h σ i i := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

theorem Bef.tot {σ : Equiv.Perm (Fin N)} {i j : Fin N} (hij : i ≠ j) : Bef h σ i j ∨ Bef h σ j i := by
  rcases lt_trichotomy (h i) (h j) with h1 | h1 | h1
  · exact .inl (.inl h1)
  · rcases lt_or_gt_of_ne (fun h2 => hij (σ.injective h2) : σ i ≠ σ j) with h2 | h2
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1.symm, h2⟩)
  · exact .inr (.inl h1)

theorem workAll_app : ∀ {rs rs' : List (Row α)} {G : Links α}, WorkAll G rs → WorkAll (performAll G rs) rs' → WorkAll G (rs ++ rs')
  | [], _, _, _, h => h
  | _ :: _, _, _, h, h' => ⟨h.1, workAll_app h.2 h'⟩

/-- the rows of the agents in `W` -/
def rowsIn (R : Fin N → List (Row α)) (W : Set (Fin N)) : Set (Row α) := {r | ∃ j ∈ W, r ∈ R j}

namespace Policy
variable (O : Policy GQ E A B h R)
include O

theorem cut_in {σ i r v} (hr : r ∈ R σ i) (hv : v ∈ r) : cut v ∈ GQ := ((O.all σ _).2 ⟨i, r, hr, cut_mem hv⟩).1

theorem nd {σ i r} (hr : r ∈ R σ i) : (r.map cut).Nodup :=
  List.Nodup.sublist ((List.sublist_flatten_of_mem (List.mem_flatten.2 ⟨_, by simp [List.mem_ofFn], hr⟩)).map _) (O.once σ)

theorem perf {σ} (hG : Matching GQ) (rs : List (Row α)) (hrs : ∀ r ∈ rs, ∃ i, r ∈ R σ i) : performAll GQ rs = st GQ {r | r ∈ rs} := by
  refine performAll_eq hG rs (fun r hr => ?_) fun r hr => ?_
  · rintro _ ⟨v, hv, rfl⟩; obtain ⟨i, hi⟩ := hrs r hr; exact O.cut_in hi hv
  · obtain ⟨i, hi⟩ := hrs r hr; exact O.nd hi

/-- the game up to a set of agents that is closed downwards -/
theorem list_of (hG : Matching GQ) (σ) : ∀ (n : ℕ) (W : Finset (Fin N)), W.card = n → (∀ i ∈ W, ∀ j, Bef h σ j i → j ∈ W) →
    ∃ rs, (∀ r, r ∈ rs ↔ ∃ i ∈ W, r ∈ R σ i) ∧ WorkAll GQ rs := by
  classical
  intro n
  induction n with
  | zero => intro W hW _; rw [card_eq_zero] at hW; subst hW; exact ⟨[], by simp, trivial⟩
  | succ n ih =>
    intro W hW hd
    -- the last agent
    obtain ⟨i, hi, hmax⟩ : ∃ i ∈ W, ∀ j ∈ W, ¬ Bef h σ i j := by
      have hne : W.Nonempty := card_pos.1 (by omega)
      obtain ⟨i, hi, h1⟩ := exists_max_image W (fun i => toLex (h i, σ i)) hne
      refine ⟨i, hi, fun j hj h2 => ?_⟩
      have h3 := h1 j hj
      rw [Prod.Lex.toLex_le_toLex] at h3
      rcases h2 with h2 | ⟨h2, h4⟩ <;> rcases h3 with h3 | ⟨h3, h5⟩
      · exact absurd h3 h2.asymm
      · exact absurd h3 h2.ne'
      · exact absurd h2 h3.ne'
      · exact absurd h4 h5.not_gt
    have hW' : ∀ j, j ∈ W.erase i ↔ Bef h σ j i := by
      intro j
      rw [mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact (Bef.tot h1).resolve_right (hmax j h2)
      · intro h1; exact ⟨fun h2 => Bef.irr i (h2 ▸ h1), hd i hi j h1⟩
    obtain ⟨rs, h1, h2⟩ := ih (W.erase i) (by rw [card_erase_of_mem hi]; omega)
      (fun k hk j hj => (hW' j).2 (hj.trans' ((hW' k).1 hk)))
    have step : ∀ k ≤ (R σ i).length, WorkAll GQ (rs ++ (R σ i).take k) := by
      intro k
      induction k with
      | zero => intro _; simpa using h2
      | succ k ih' =>
        intro hk
        have h3 := ih' (by omega)
        have hk' : k < (R σ i).length := by omega
        rw [List.take_succ_eq_append_getElem hk', ← List.append_assoc]
        refine workAll_app h3 ⟨?_, trivial⟩
        have h4 := O.works σ i k _ (List.getElem?_eq_getElem hk')
        rw [O.perf (σ := σ) hG]
        · convert h4 using 2
          unfold now; congr 1; ext r
          simp only [List.mem_append, h1, hW', Set.mem_ofPred_eq, Set.mem_union]
          refine or_congr Iff.rfl ?_
          rw [List.mem_take_iff_getElem]
          constructor
          · rintro ⟨k', h5, rfl⟩; exact ⟨k', by omega, List.getElem?_eq_getElem (by omega)⟩
          · rintro ⟨k', h5, h6⟩
            obtain ⟨h7, h8⟩ := List.getElem?_eq_some_iff.1 h6
            exact ⟨k', by omega, h8⟩
        · intro r hr
          rcases List.mem_append.1 hr with hr | hr
          · obtain ⟨j, -, hj⟩ := (h1 r).1 hr; exact ⟨j, hj⟩
          · exact ⟨i, List.mem_of_mem_take hr⟩
    refine ⟨rs ++ R σ i, fun r => ?_, by simpa using step _ le_rfl⟩
    rw [List.mem_append, h1]
    constructor
    · rintro (⟨j, hj, h3⟩ | h3)
      · exact ⟨j, mem_of_mem_erase hj, h3⟩
      · exact ⟨i, hi, h3⟩
    · rintro ⟨j, hj, h3⟩
      by_cases hji : j = i
      · exact .inr (hji ▸ h3)
      · exact .inl ⟨j, mem_erase.2 ⟨hji, hj⟩, h3⟩

/-- **At every moment the links are links of a stack.** -/
theorem real (hG : ∃ T, Full T ∧ Realizes T GQ) (σ) (W : Set (Fin N)) (hd : ∀ i ∈ W, ∀ j, Bef h σ j i → j ∈ W) :
    ∃ T, Full T ∧ Realizes T (st GQ (rowsIn (R σ) W)) := by
  classical
  obtain ⟨rs, h1, h2⟩ := O.list_of (.of_real hG) σ _ W.toFinset rfl (by simpa using hd)
  have h3 : ∀ r ∈ rs, ∃ i, r ∈ R σ i := fun r hr => by obtain ⟨i, -, hi⟩ := (h1 r).1 hr; exact ⟨i, hi⟩
  have h4 := workAll_real h2 (fun r hr => by obtain ⟨i, hi⟩ := h3 r hr; exact O.nd hi) hG
  rw [O.perf (.of_real hG) rs h3] at h4
  convert h4 using 5
  ext r; simp [rowsIn, h1]
end Policy

/-- the agents before slot `j` of phase `p` -/
def Early {m : ℕ} (h : Fin N → Fin H) (f : Fin N → Fin m) (p : Fin H) (j : Fin m) : Set (Fin N) := {k | h k < p ∨ (h k = p ∧ f k < j)}

theorem bef_ord {m : ℕ} {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {i j : Fin N} :
    Bef h (ord f π) j i ↔ h j < h i ∨ (h j = h i ∧ Bfr f π j i) := by unfold Bef; rw [ord_iff]

theorem early_down {m : ℕ} {f : Fin N → Fin m} {π : Equiv.Perm (Fin N)} {p : Fin H} {j : Fin m} :
    ∀ i ∈ Early h f p j, ∀ k, Bef h (ord f π) k i → k ∈ Early h f p j := by
  rintro i hi k hk
  rw [bef_ord] at hk
  rcases hi with h1 | ⟨h1, h2⟩ <;> rcases hk with h3 | ⟨h3, h4⟩
  · exact .inl (h3.trans h1)
  · exact .inl (h3 ▸ h1)
  · exact .inl (h1 ▸ h3)
  · refine .inr ⟨h3.trans h1, ?_⟩
    rcases h4 with h4 | ⟨h4, -⟩
    · exact h4.trans h2
    · exact h4 ▸ h2

/-- the ends at the cuts of agent `i` -/
def EndOf (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) (i : Fin N) (e : End α) : Prop := ∃ r ∈ R 1 i, ∃ v ∈ r, IsEnd e v

/-- two agents have cuts on one piece at the start of slot `j`, after the links `X` have been broken -/
def Share {m : ℕ} (GQ : Links α) (h : Fin N → Fin H) (R : Equiv.Perm (Fin N) → Fin N → List (Row α)) (π : Equiv.Perm (Fin N)) (X : Links α)
    (j : Fin m) (f : Fin N → Fin m) (i i' : Fin N) : Prop :=
  ∃ e e' : End α, EndOf R i e ∧ EndOf R i' e' ∧ SamePiece (st GQ (rowsIn (R (ord f π)) (Early h f (h i) j)) \ X) e.1 e'.1

namespace Policy
variable (O : Policy GQ E A B h R)
include O

theorem endOf {σ i e} : EndOf R i e ↔ ∃ r ∈ R σ i, ∃ v ∈ r, IsEnd e v := by
  have key : ∀ σ σ', (∃ r ∈ R σ i, ∃ v ∈ r, IsEnd e v) → ∃ r ∈ R σ' i, ∃ v ∈ r, IsEnd e v := by
    rintro σ σ' ⟨r, hr, v, hv, he⟩
    obtain ⟨f, h1, -⟩ := isEnd_link he
    obtain ⟨r', hr', v', hv', h2⟩ := O.own σ σ' i (cut v) ⟨r, hr, cut_mem hv⟩
    refine ⟨r', hr', v', hv', ?_⟩
    have h3 : s(e, f) = s(v'.1, v'.2) := h1.symm.trans h2
    rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩
    exacts [.inl h4, .inr h4]
  exact ⟨key _ _, key _ _⟩

/-- **The state at the start of a slot does not depend on the late agents.** -/
theorem late {m : ℕ} (π : Equiv.Perm (Fin N)) (X : Links α) (j : Fin m) {i i' : Fin N} (_ : i' ≠ i) (hh : h i' = h i) (f f' : Fin N → Fin m)
    (hf : ∀ k, k ≠ i → k ≠ i' → f k = f' k) (h1 : j ≤ f i) (h2 : j ≤ f i') (h3 : j ≤ f' i) (h4 : j ≤ f' i')
    (hs : Share GQ h R π X j f i i') : Share GQ h R π X j f' i i' := by
  have ni : i ∉ Early h f (h i) j := by rintro (h5 | ⟨-, h5⟩); exacts [lt_irrefl _ h5, absurd h5 h1.not_gt]
  have ni' : i' ∉ Early h f (h i) j := by rintro (h5 | ⟨-, h5⟩); exacts [absurd hh h5.ne, absurd h5 h2.not_gt]
  have hE : Early h f' (h i) j = Early h f (h i) j := by
    ext k
    by_cases a1 : k = i
    · subst a1; exact ⟨by rintro (h5 | ⟨-, h5⟩); exacts [absurd h5 (lt_irrefl _), absurd h5 h3.not_gt], fun h5 => absurd h5 ni⟩
    by_cases a2 : k = i'
    · subst a2; exact ⟨by rintro (h5 | ⟨-, h5⟩); exacts [absurd hh h5.ne, absurd h5 h4.not_gt], fun h5 => absurd h5 ni'⟩
    simp only [Early, Set.mem_ofPred_eq, hf k a1 a2]
  have hR : rowsIn (R (ord f' π)) (Early h f' (h i) j) = rowsIn (R (ord f π)) (Early h f (h i) j) := by
    rw [hE]
    have eqf : ∀ k ∈ Early h f (h i) j, f k = f' k := fun k hk =>
      hf k (fun a => ni (a ▸ hk)) (fun a => ni' (a ▸ hk))
    have bb : ∀ k ∈ Early h f (h i) j, ∀ k' ∈ Early h f (h i) j, (Bef h (ord f' π) k' k ↔ Bef h (ord f π) k' k) := by
      intro k hk k' hk'
      rw [bef_ord, bef_ord]; unfold Bfr; rw [eqf k hk, eqf k' hk']
    have same : ∀ k ∈ Early h f (h i) j, R (ord f' π) k = R (ord f π) k := by
      intro k hk
      have d1 : ∀ k', Bef h (ord f π) k' k → k' ∈ Early h f (h i) j := early_down k hk
      have d2 : ∀ k', Bef h (ord f' π) k' k → k' ∈ Early h f (h i) j := by
        have := early_down (h := h) (f := f') (π := π) (p := h i) (j := j) k (hE ▸ hk)
        rwa [hE] at this
      refine O.causal _ _ k (fun k' => ⟨fun a => (bb k hk k' (d2 k' a)).1 a, fun a => (bb k hk k' (d1 k' a)).2 a⟩) ?_
      intro k' k'' a a'
      exact bb k'' (d2 k'' a') k' (d2 k' a)
    ext r
    constructor <;> rintro ⟨k, hk, a⟩
    · exact ⟨k, hk, same k hk ▸ a⟩
    · exact ⟨k, hk, (same k hk).symm ▸ a⟩
  obtain ⟨e, e', b1, b2, b3⟩ := hs
  exact ⟨e, e', b1, b2, by rwa [hR]⟩

theorem row_index {σ : Equiv.Perm (Fin N)} {i j : Fin N} {r r' : Row α} (hr : r ∈ R σ i) (hr' : r' ∈ R σ j) {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r')
    (e : cut v = cut v') : i = j := by
  have h1 := O.once σ
  by_contra hij
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatten, List.pairwise_flatten] at h1
  have h2 := h1.2.2
  rw [List.pairwise_iff_getElem] at h2
  have key : ∀ i j : Fin N, i < j → ∀ r ∈ R σ i, ∀ r' ∈ R σ j, ∀ v ∈ r, ∀ v' ∈ r', cut v ≠ cut v' := by
    intro i j hij r hr r' hr' v hv v' hv'
    have := h2 i j (by simp) (by simp) hij r (by simpa using hr) r' (by simpa using hr') v hv v' hv'
    exact this
  rcases lt_or_gt_of_ne hij with h3 | h3
  · exact key i j h3 r hr r' hr' v hv v' hv' e
  · exact key j i h3 r' hr' r hr v' hv' v hv e.symm

theorem endOf_uniq (hG : Matching GQ) {i j : Fin N} {e : End α} (h1 : EndOf R i e) (h2 : EndOf R j e) : i = j := by
  obtain ⟨r, hr, v, hv, he⟩ := h1
  obtain ⟨r', hr', v', hv', he'⟩ := h2
  exact O.row_index hr hr' hv hv' (cut_eq_of_end hG (O.cut_in hr hv) (O.cut_in hr' hv') he he')

theorem endOf_card [Fintype α] (i : Fin N) : by classical exact (univ.filter fun e : End α => EndOf R i e).card ≤ 2 * B := by
  classical
  have : (univ.filter fun e : End α => EndOf R i e) ⊆ (R 1 i).flatten.toFinset.biUnion fun v => {v.1, v.2} := by
    intro e he
    obtain ⟨r, hr, v, hv, h1⟩ := (mem_filter.1 he).2
    refine mem_biUnion.2 ⟨v, by rw [List.mem_toFinset]; exact List.mem_flatten.2 ⟨r, hr, hv⟩, ?_⟩
    simpa [IsEnd] using h1
  refine (card_le_card this).trans ((card_biUnion_le_card_mul _ _ 2 fun v _ => card_le_two).trans ?_)
  have := (List.toFinset_card_le (R 1 i).flatten).trans (O.size 1 i)
  omega

/-- **An agent meets few others.** -/
theorem meet_mean [Fintype α] [DecidableEq α] (hG : ∃ T, Full T ∧ Realizes T GQ) {m K : ℕ} (hK : 0 < K) (π : Equiv.Perm (Fin N)) (j : Fin m)
    (f : Fin N → Fin m) (i : Fin N) :
    ∑ x : Sym2 (End α) → Fin K, ∑ i', ind (i' ≠ i ∧ Share GQ h R π {l | (x l).val = 0} j f i i') ≤
      (8 * B * K) * Fintype.card (Sym2 (End α) → Fin K) := by
  classical
  obtain ⟨T, hT, hr⟩ := O.real hG (ord f π) (Early h f (h i) j) early_down
  set S := st GQ (rowsIn (R (ord f π)) (Early h f (h i) j))
  set Z := univ.filter fun e : End α => EndOf R i e with hZ
  have one : ∀ x : Sym2 (End α) → Fin K, ∑ i', ind (i' ≠ i ∧ Share GQ h R π {l | (x l).val = 0} j f i i') ≤
      ∑ e ∈ Z, 2 * ∑ b, ind (SamePiece (S \ {l | (x l).val = 0}) e.1 b) := by
    intro x
    calc _ ≤ ∑ i', ∑ e ∈ Z, ∑ e' : End α, ind (EndOf R i' e' ∧ SamePiece (S \ {l | (x l).val = 0}) e.1 e'.1) := by
          refine sum_le_sum fun i' _ => ?_
          refine le_trans (ind_mono ?_) ((ind_ex Z fun e => ∃ e' ∈ (univ : Finset (End α)), EndOf R i' e' ∧
            SamePiece (S \ {l | (x l).val = 0}) e.1 e'.1).trans (sum_le_sum fun e _ => ind_ex _ _))
          rintro ⟨-, e, e', h1, h2, h3⟩
          exact ⟨e, mem_filter.2 ⟨mem_univ _, h1⟩, e', mem_univ _, h2, h3⟩
      _ = ∑ e ∈ Z, ∑ e' : End α, ∑ i', ind (EndOf R i' e' ∧ SamePiece (S \ {l | (x l).val = 0}) e.1 e'.1) := by
          rw [sum_comm]; exact sum_congr rfl fun e _ => sum_comm
      _ ≤ ∑ e ∈ Z, ∑ e' : End α, ind (SamePiece (S \ {l | (x l).val = 0}) e.1 e'.1) := by
          refine sum_le_sum fun e _ => sum_le_sum fun e' _ => ?_
          by_cases h1 : ∃ i', EndOf R i' e'
          · obtain ⟨i', h1⟩ := h1
            rw [sum_eq_single_of_mem i' (mem_univ _) fun k _ hk => ind_neg fun h2 => hk (O.endOf_uniq (.of_real hG) h2.1 h1)]
            exact ind_mono fun h => h.2
          · rw [sum_eq_zero fun i' _ => ind_neg fun h2 => h1 ⟨i', h2.1⟩]; exact ind_nonneg _
      _ = _ := by
          refine sum_congr rfl fun e _ => ?_
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_bool]; ring
  refine (sum_le_sum fun x _ => one x).trans ?_
  rw [sum_comm]
  have two : ∀ e ∈ Z, ∑ x : Sym2 (End α) → Fin K, 2 * ∑ b, ind (SamePiece (S \ {l | (x l).val = 0}) e.1 b) ≤
      4 * K * Fintype.card (Sym2 (End α) → Fin K) := by
    intro e _
    rw [← mul_sum]
    have := reach_mean hT hr hK e.1
    linarith
  refine (sum_le_sum two).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h1 : (Z.card : ℚ) ≤ 2 * B := by
    have : Z.card ≤ 2 * B := by rw [hZ]; convert O.endOf_card i
    exact_mod_cast this
  calc _ ≤ (2 * B : ℚ) * (4 * K * Fintype.card (Sym2 (End α) → Fin K)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring
end Policy
end State
end Pancake.FT.Att
