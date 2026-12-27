import PancakeBounds.Burnt

/-!
# Joining a plan in phases to a plan of single cuts

`JoiningS` needs operations that work in any order. Here the plan of the first stack is a bounded number of classes
that are carried out one after the other (`Classes`), and the second plan consists of single cuts. The single cuts can
be turned over, and this is used to balance the signs of the free ends in every class of the first plan.
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

/-- `plan_ends`, and every row has its two free ends -/
theorem plan_ends_rows {G F E : Links α} {ops : List (List (Row α))} (hG : ∃ T, Full T ∧ Realizes T G)
    (h : IsPlan G F E ops) : ∃ Ain Aout op k, Ends G F E ops Ain Aout op k ∧
      ∀ r ∈ ops.flatten, ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ v.1 ∈ Ain ∧ w.2 ∈ Aout := by
  classical
  have hM := Matching.of_real hG
  have hS := plan_sep h
  let 𝓡 := ops.flatten.toFinset
  have h𝓡 : ∀ r, r ∈ 𝓡 ↔ r ∈ ops.flatten := by intro r; simp [𝓡]
  have hhead : ∀ r ∈ ops.flatten, ∃ v, r.head? = some v ∧ v ∈ r := by
    intro r hr
    obtain ⟨v, r', rfl⟩ := List.exists_cons_of_ne_nil (h.nonempty r hr)
    exact ⟨v, rfl, by simp⟩
  have hlast : ∀ r ∈ ops.flatten, ∃ v, r.getLast? = some v ∧ v ∈ r := by
    intro r hr
    have := List.getLast?_eq_some_getLast (h.nonempty r hr)
    exact ⟨_, this, List.getLast_mem _⟩
  rcases isEmpty_or_nonempty (Visit α) with hemp | hnon
  · exact ⟨∅, ∅, fun _ => 0, fun _ => 0, ⟨by simp, rfl, fun e => (hemp.false (e, e)).elim,
      fun e => (hemp.false (e, e)).elim, fun e => (hemp.false (e, e)).elim⟩, fun r hr => by
      obtain ⟨v, -⟩ := hhead r hr; exact (hemp.false v).elim⟩
  choose! hd hd1 hd2 using hhead
  choose! la la1 la2 using hlast
  have hne : ∀ r ∈ ops.flatten, ∀ v ∈ r, v.1 ≠ v.2 := fun r hr v hv =>
    cut_ne hG (hS.sub r hr (cut_mem hv))
  let Ain := 𝓡.image fun r => (hd r).1
  let Aout := 𝓡.image fun r => (la r).2
  have mIn : ∀ {e}, e ∈ Ain → ∃ r ∈ ops.flatten, (hd r).1 = e := by
    intro e he; obtain ⟨r, hr, h1⟩ := mem_image.1 he; exact ⟨r, (h𝓡 r).1 hr, h1⟩
  have mOut : ∀ {e}, e ∈ Aout → ∃ r ∈ ops.flatten, (la r).2 = e := by
    intro e he; obtain ⟨r, hr, h1⟩ := mem_image.1 he; exact ⟨r, (h𝓡 r).1 hr, h1⟩
  have hdis : ∀ e, e ∈ Ain → e ∈ Aout → False := by
    intro e h1 h2
    obtain ⟨r, hr, rfl⟩ := mIn h1
    obtain ⟨r', hr', h3⟩ := mOut h2
    obtain ⟨rfl, h4⟩ := hS.ends hM hr hr' (hd2 r hr) (la2 r' hr') (Or.inl rfl) (Or.inr h3.symm)
    rw [← h4] at h3
    exact hne r hr _ (hd2 r hr) h3.symm
  have hex : ∀ e, e ∈ Ain ∨ e ∈ Aout → ∃ (i k : ℕ) (hi : i < ops.length) (r : Row α),
      RowAt ops ⟨i, hi⟩ k r ∧ (e ∈ Ain → ∃ v, r.head? = some v ∧ e = v.1) ∧
      (e ∈ Aout → ∃ v, r.getLast? = some v ∧ e = v.2) := by
    rintro e (he | he)
    · obtain ⟨r, hr, h1⟩ := mIn he
      obtain ⟨i, k, h2⟩ := mem_ops.1 hr
      exact ⟨i, k, i.2, r, h2, fun _ => ⟨_, hd1 r hr, h1.symm⟩, fun h3 => (hdis e he h3).elim⟩
    · obtain ⟨r, hr, h1⟩ := mOut he
      obtain ⟨i, k, h2⟩ := mem_ops.1 hr
      exact ⟨i, k, i.2, r, h2, fun h3 => (hdis e h3 he).elim, fun _ => ⟨_, la1 r hr, h1.symm⟩⟩
  choose! op k hop using hex
  refine ⟨Ain, Aout, op, k, ⟨?_, ?_, ?_, ?_, ?_⟩, fun r hr => ⟨_, _, hd1 r hr, la1 r hr,
    mem_image.2 ⟨r, (h𝓡 r).2 hr, rfl⟩, mem_image.2 ⟨r, (h𝓡 r).2 hr, rfl⟩⟩⟩
  · rw [Finset.disjoint_left]; exact fun e h1 h2 => hdis e h1 h2
  · rw [card_image_of_injOn, card_image_of_injOn]
    · intro r hr r' hr' h1
      have hr := (h𝓡 r).1 hr
      have hr' := (h𝓡 r').1 hr'
      exact (hS.ends hM hr hr' (la2 r hr) (la2 r' hr') (e := (la r).2) (Or.inr rfl) (Or.inr h1)).1
    · intro r hr r' hr' h1
      have hr := (h𝓡 r).1 hr
      have hr' := (h𝓡 r').1 hr'
      exact (hS.ends hM hr hr' (hd2 r hr) (hd2 r' hr') (e := (hd r).1) (Or.inl rfl) (Or.inl h1)).1
  · intro e he
    obtain ⟨hi, r, h1, h2, h3⟩ := hop e he
    exact ⟨⟨op e, hi⟩, r, h1, rfl, h2, h3⟩
  · intro e h1 h2
    by_contra hcon
    push Not at hcon
    obtain ⟨hno, f, hf⟩ := hcon
    have hfF : s(e, f) ∉ F := fun h => hno f (Or.inr h)
    obtain ⟨v, hv, h3⟩ := (h.all _).1 ⟨hf, hfF⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    have he : e = v.1 ∨ e = v.2 := by
      have h3 : s(e, f) = s(v.1, v.2) := h3
      rcases Sym2.eq_iff.1 h3 with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨A, C, hAC⟩ := List.append_of_mem hv
    have hcon : ∀ l ∈ contacts r, l ∈ E := fun l hl => (h.contacts l).2 ⟨r, hr, hl⟩
    rcases he with rfl | rfl
    · rcases List.eq_nil_or_concat A with rfl | ⟨A', u, hu⟩
      · apply h1
        refine mem_image.2 ⟨r, (h𝓡 r).2 hr, ?_⟩
        have := hd1 r hr
        rw [hAC] at this
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
        simp only [List.nil_append] at hAC
        rw [hAC, ← this]
      · have hu : A = A' ++ [u] := by simpa using hu
        have : s(u.2, v.1) ∈ contacts r := contacts_iff.2 ⟨A', u, v, C, by rw [hAC, hu]; simp, rfl⟩
        exact hno u.2 (Or.inl (by rw [Sym2.eq_swap]; exact hcon _ this))
    · cases C with
      | nil =>
        apply h2
        refine mem_image.2 ⟨r, (h𝓡 r).2 hr, ?_⟩
        have := la1 r hr
        have h5 : r.getLast? = some v := by rw [hAC]; simp
        rw [h5] at this
        rw [← Option.some_inj.1 this]
      | cons u C =>
        have : s(v.2, u.1) ∈ contacts r := contacts_iff.2 ⟨A, v, u, C, hAC, rfl⟩
        exact hno u.1 (Or.inl (hcon _ this))
  · rintro e he ⟨f, hf⟩
    -- the visit of a free end
    obtain ⟨r, hr, v, hv, hev, hside⟩ : ∃ r ∈ ops.flatten, ∃ v ∈ r, IsEnd e v ∧
        ((e = v.1 ∧ r.head? = some v) ∨ (e = v.2 ∧ r.getLast? = some v)) := by
      rcases he with he | he
      · obtain ⟨r, hr, rfl⟩ := mIn he
        exact ⟨r, hr, _, hd2 r hr, Or.inl rfl, Or.inl ⟨rfl, hd1 r hr⟩⟩
      · obtain ⟨r, hr, rfl⟩ := mOut he
        exact ⟨r, hr, _, la2 r hr, Or.inr rfl, Or.inr ⟨rfl, la1 r hr⟩⟩
    rcases hf with hf | hf
    · obtain ⟨r', hr', h1⟩ := (h.contacts _).1 hf
      obtain ⟨A, u, u', C, h2, h3⟩ := contacts_iff.1 h1
      have hn : r'.Nodup := List.Nodup.of_map _ (hS.nd r' hr')
      have mu : u ∈ r' := by rw [h2]; simp
      have mu' : u' ∈ r' := by rw [h2]; simp
      rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩
      · obtain ⟨rfl, rfl⟩ := hS.ends hM hr hr' hv mu hev (Or.inr h4)
        rcases hside with ⟨h5, -⟩ | ⟨-, h5⟩
        · exact hne r hr v hv (h5.symm.trans h4)
        · obtain ⟨V, hV⟩ : ∃ V, r = V ++ [v] := by
            rcases List.eq_nil_or_concat r with rfl | ⟨r₁, w, h⟩
            · simp at h5
            · rw [h] at h5; simp at h5; exact ⟨r₁, by rw [h, h5]; simp⟩
          have := (nodup_split (h2 ▸ hn) (h2.symm.trans hV)).2
          simp at this
      · obtain ⟨rfl, rfl⟩ := hS.ends hM hr hr' hv mu' hev (Or.inl h4)
        rcases hside with ⟨-, h5⟩ | ⟨h5, -⟩
        · obtain ⟨V, hV⟩ : ∃ V, r = v :: V := by
            cases r with
            | nil => simp at h5
            | cons w V => simp at h5; exact ⟨V, by rw [h5]⟩
          have h6 : (A ++ [u]) ++ v :: C = [] ++ v :: V := by
            rw [List.nil_append, ← hV, h2]; simp
          have := (nodup_split (by rw [h2] at hn; simpa using hn) h6).1
          simp at this
        · exact hne r hr v hv (h4.symm.trans h5)
    · obtain ⟨f', h1, -⟩ := isEnd_link hev
      have h2 := (h.all (cut v)).2 ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩
      rw [h1] at h2
      rw [← hM e f f' (h.keep hf) h2.1] at h2
      exact h2.2 hf


/-- the links after the first classes -/
theorem classes_take : ∀ {C : List (List (Row α))} {G : Links α}, Classes G C → ∀ {c : ℕ} (hc : c < C.length),
    IsClass (performAll G (C.take c).flatten) C[c] := by
  intro C
  induction C with
  | nil => intro G _ c hc; simp at hc
  | cons a C ih =>
    rintro G ⟨h1, h2⟩ c hc
    cases c with
    | zero => simpa [performAll] using h1
    | succ c =>
      have := ih h2 (c := c) (by simpa using hc)
      simpa [performAll, List.foldl_append] using this

/-- **Classes are a schedule.** -/
theorem sched_of_classes {G F E : Links α} (hG : ∃ T, Full T ∧ Realizes T G) [DecidableEq (Row α)]
    {C : List (List (Row α))} {B : ℕ} (h : IsPlan G F E C) (hr : ∀ c ∈ C, ∀ r ∈ c, r.length ≤ B) (hC : Classes G C) :
    ∃ cl : Row α → ℕ, Sched G C.flatten.toFinset cl B C.length ∧ ∀ i k r, RowAt C i k r → cl r = i := by
  classical
  have hM := Matching.of_real hG
  have hS := plan_sep h
  let cl : Row α → ℕ := fun r => if h : ∃ i k, RowAt C i k r then h.choose else 0
  have hcl : ∀ i k r, RowAt C i k r → cl r = i := by
    intro i k r h1
    have hex : ∃ i k, RowAt C i k r := ⟨i, k, h1⟩
    simp only [cl, dite_eq_left hex]
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (h.nonempty r (mem_ops.2 ⟨_, _, h1⟩))
    exact congrArg Fin.val (rowAt_unique h.once hex.choose_spec.choose_spec h1 hv hv rfl).1
  have hat : ∀ r ∈ C.flatten.toFinset, ∃ i k, RowAt C i k r := fun r hr => mem_ops.1 (by simpa using hr)
  refine ⟨cl, ⟨hG, fun r hr => h.nonempty r (by simpa using hr), ?_, hS.mono fun r hr => by simpa using hr, ?_, ?_⟩, hcl⟩
  · intro r h1
    obtain ⟨c, h1, h2⟩ := List.mem_flatten.1 (List.mem_toFinset.1 h1)
    exact hr c h1 r h2
  · intro r hr
    obtain ⟨i, k, hk⟩ := hat r hr
    rw [hcl i k r hk]; exact i.2
  · intro c W X hW hW' hX hXr r hr hrc hrW hcut
    obtain ⟨i, k, hk⟩ := hat r hr
    have hic : (i : ℕ) = c := (hcl i k r hk).symm.trans hrc
    have hcC : c < C.length := hic ▸ i.2
    have key := classes_take hC hcC
    set H := performAll G (C.take c).flatten with hH
    have before : ∀ r' ∈ (C.take c).flatten, r' ∈ C.flatten.toFinset ∧ cl r' < c := by
      intro r' h1
      obtain ⟨a, h1, h2⟩ := List.mem_flatten.1 h1
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem h1
      rw [List.length_take] at hm
      rw [List.getElem_take] at h2
      obtain ⟨k', hk'⟩ := exists_rowAt (i := ⟨m, by omega⟩) h2
      exact ⟨by simpa using mem_ops.2 ⟨_, _, hk'⟩, by rw [hcl _ _ _ hk']; simp; omega⟩
    have hHe : H = st G {r | r ∈ (C.take c).flatten} :=
      performAll_eq hM _ (fun r' h1 => hS.sub r' (by simpa using (before r' h1).1))
        fun r' h1 => hS.nd r' (by simpa using (before r' h1).1)
    have inC : ∀ {r'}, r' ∈ C.flatten.toFinset → cl r' = c → r' ∈ C[c] := by
      intro r' h1 h2
      obtain ⟨i', k', hk'⟩ := hat r' h1
      have : (i' : ℕ) = c := (hcl _ _ _ hk').symm.trans h2
      have h3 := hk'.mem
      simpa [this] using h3
    have pw : ∀ {r₁ r₂}, r₁ ∈ C[c] → r₂ ∈ C[c] → r₁ ≠ r₂ → ¬ Meet H r₁ r₂ := by
      intro r₁ r₂ h1 h2 h3
      have : Std.Symm fun a b => a ≠ b → ¬ Meet H a b := ⟨fun a b h e m => h e.symm m.symm'⟩
      have p : C[c].Pairwise fun a b => a ≠ b → ¬ Meet H a b := by
        refine key.2.imp ?_
        intro a b h _; exact h
      exact p.forall_of_forall (fun a _ e => absurd rfl e) h1 h2 h3
    have hrc' := inC hr hrc
    have hw := key.1 r hrc'
    let V : α → Prop := fun a => ∃ v ∈ r, SamePiece H v.1.1 a
    have step : ∀ e f : End α, s(e, f) ∈ X → V e.1 → s(e, f) ∈ H ∧ V f.1 := by
      rintro e f hl ⟨v, hv, h1⟩
      have : s(e, f) ∈ H := by
        rcases hX hl with ⟨h2, h3⟩ | ⟨r', h2, h3⟩
        · rw [hHe]
          exact Or.inl ⟨h2, fun r' h4 => h3 r' (hW' r' (before r' h4).1 (before r' h4).2)⟩
        · obtain ⟨h4, h5⟩ := hW r' h2
          rcases Nat.lt_or_ge (cl r') c with h6 | h6
          · obtain ⟨i', k', hk'⟩ := hat r' h4
            rw [hHe]
            refine Or.inr ⟨r', List.mem_flatten.2 ⟨C[i'], ?_, hk'.mem⟩, h3⟩
            have h7 : (i' : ℕ) < c := (hcl _ _ _ hk') ▸ h6
            exact List.mem_iff_getElem.2 ⟨i', by rw [List.length_take]; omega, by rw [List.getElem_take]; rfl⟩
          · have h7 := inC h4 (by omega)
            have hw' := key.1 r' h7
            obtain ⟨⟨u, hu, hu'⟩, -⟩ := contact_ends h3
            exact absurd ⟨v, hv, u, hu, h1.trans' (piece_end hw'.1 hu hu').symm'⟩
              (pw hrc' h7 (fun e => hrW (e ▸ h2)))
      exact ⟨this, v, hv, h1.trans' (.link this)⟩
    refine ⟨works_local V (fun v hv => ⟨⟨v, hv, .refl' _⟩, ⟨v, hv, piece_cut hw.1 hv⟩⟩) hXr hcut step hw, ?_⟩
    rintro r' h1 h2 - h4 ⟨v, hv, v', hv', h5⟩
    obtain ⟨u, hu, h6⟩ := (h5.closed V fun e f h h' => (step e f h h').2).1 ⟨v, hv, .refl' _⟩
    exact pw hrc' (inC h1 h2) h4.symm ⟨u, hu, v', hv', h6⟩

/-! ### The single cuts of the second plan -/

/-- the two directions of a single cut -/
noncomputable def dir (H : Finset (Sym2 (End α))) (l : Sym2 (End α)) : Visit α :=
  by classical exact if l ∈ H then (l.out.2, l.out.1) else l.out

theorem cut_dir (H : Finset (Sym2 (End α))) (l : Sym2 (End α)) : cut (dir H l) = l := by
  unfold dir
  split_ifs
  · exact Sym2.eq_swap.trans (Burnt.cut_out l)
  · exact Burnt.cut_out l

/-- **Balance.** The single cuts can be turned so that in every class nearly as many outputs as inputs lie. -/
theorem exists_dir {m : ℕ} (S : Finset (Sym2 (End α))) (φ : End α → Fin m) : ∃ H : Finset (Sym2 (End α)), ∀ i,
    |∑ l ∈ S, ((if φ (dir H l).2 = i then (1 : ℚ) else 0) - if φ (dir H l).1 = i then 1 else 0)| ≤ m * m := by
  classical
  let ty : Sym2 (End α) → Fin m × Fin m := fun l => (φ l.out.1, φ l.out.2)
  have : ∀ t, ∃ H ⊆ S.filter fun l => ty l = t, H.card = (S.filter fun l => ty l = t).card / 2 := fun t =>
    exists_subset_card_eq (Nat.div_le_self _ _)
  choose Ht h1 h2 using this
  let H := univ.biUnion Ht
  have hH : ∀ t, ∀ l ∈ S.filter (fun l => ty l = t), l ∈ H ↔ l ∈ Ht t := by
    intro t l hl
    refine ⟨fun h => ?_, fun h => mem_biUnion.2 ⟨t, mem_univ _, h⟩⟩
    obtain ⟨t', -, h⟩ := mem_biUnion.1 h
    have := (mem_filter.1 (h1 t' h)).2
    rwa [← (mem_filter.1 hl).2, this]
  refine ⟨H, fun i => ?_⟩
  rw [← sum_fiberwise S ty]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul univ _ 1 fun t _ => ?_).trans (by simp)
  set A := S.filter fun l => ty l = t
  set d : ℚ := (if t.2 = i then (1 : ℚ) else 0) - if t.1 = i then 1 else 0 with hd
  have hd1 : |d| ≤ 1 := by rw [hd]; split_ifs <;> simp
  have e1 : ∑ l ∈ A, ((if φ (dir H l).2 = i then (1 : ℚ) else 0) - if φ (dir H l).1 = i then 1 else 0) =
      ∑ l ∈ A, if l ∈ Ht t then -d else d := by
    refine sum_congr rfl fun l hl => ?_
    have h3 : (φ l.out.1, φ l.out.2) = t := (mem_filter.1 hl).2
    have h4 := hH t l hl
    unfold dir
    by_cases h5 : l ∈ Ht t
    · rw [ite_eq_left (h4.2 h5), ite_eq_left h5, hd, ← h3]; ring
    · rw [ite_eq_right (fun h => h5 (h4.1 h)), ite_eq_right h5, hd, ← h3]
  rw [e1, ← sum_filter_add_sum_filter_not A (fun l => l ∈ Ht t)]
  rw [sum_congr rfl (g := fun _ => -d) fun l hl => ite_eq_left (mem_filter.1 hl).2]
  rw [sum_congr (s₁ := A.filter fun l => l ∉ Ht t) rfl (g := fun _ => d) fun l hl => ite_eq_right (mem_filter.1 hl).2]
  have e2 : A.filter (fun l => l ∈ Ht t) = Ht t := by
    ext l; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h1 t h, h⟩⟩
  have e3 : (A.filter fun l => l ∉ Ht t).card + (Ht t).card = A.card := by
    have := card_filter_add_card_filter_not (s := A) (fun l => l ∈ Ht t)
    rw [e2] at this; omega
  have e4 : (Ht t).card = A.card / 2 := h2 t
  rw [e2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have e5 : (Ht t).card * -d + ((A.filter fun l => l ∉ Ht t).card : ℚ) * d =
      (((A.filter fun l => l ∉ Ht t).card : ℚ) - (Ht t).card) * d := by ring
  rw [e5, abs_mul]
  refine (mul_le_mul ?_ hd1 (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  have e6 : (A.filter fun l => l ∉ Ht t).card = (Ht t).card ∨ (A.filter fun l => l ∉ Ht t).card = (Ht t).card + 1 := by
    omega
  rcases e6 with e6 | e6 <;> rw [e6] <;> simp

/-- **Single cuts** make a flexible plan. -/
theorem singles_plan [Fintype α] [DecidableEq α] {G E : Links α} {T : Stack α} (hT : Full T) (hG : G ⊆ links T)
    (hE : E ⊆ G) {blk : α → ℕ} (hb : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) {K : ℕ}
    (hK : ∀ c, {a | blk a = c}.ncard ≤ K) (H : Finset (Sym2 (End α))) (S : Finset (Sym2 (End α)))
    (hS : ∀ l, l ∈ S ↔ l ∈ G \ E) :
    IsPlan G E ∅ (S.toList.map fun l => [[dir H l]]) ∧ Flexible G (S.toList.map fun l => [[dir H l]]) 1 (2 * K) := by
  classical
  have fl : ∀ J : List (Sym2 (End α)), (J.map fun l => [[dir H l]]).flatten = J.map fun l => [dir H l] := by
    intro J; induction J with
    | nil => rfl
    | cons l J ih => simp [ih]
  have ff : ∀ J : List (Sym2 (End α)), (J.map fun l => [[dir H l]]).flatten.flatten = J.map (dir H) := by
    intro J; rw [fl]; induction J with
    | nil => rfl
    | cons l J ih => simp [ih]
  have fc : ∀ J : List (Sym2 (End α)), (J.map (dir H)).map cut = J := by
    intro J; rw [List.map_map]; exact (List.map_congr_left fun l _ => cut_dir H l).trans (List.map_id J)
  have ncon : ∀ v : Visit α, contacts [v] = [] := fun _ => rfl
  refine ⟨⟨hE, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [ff, fc]; exact S.nodup_toList
  · intro l
    rw [ff, ← hS]
    constructor
    · intro h; exact ⟨_, List.mem_map_of_mem (mem_toList.2 h), (cut_dir H l).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
      rw [cut_dir]; exact mem_toList.1 hl
  · intro l
    rw [fl]
    simp [ncon]
  · rw [fl]; simp
  · simp
  · intro ops' hp
    have hrow : ∀ r ∈ ops'.flatten, ∃ l ∈ S, r = [dir H l] := by
      intro r hr
      obtain ⟨o, ho, hr⟩ := List.mem_flatten.1 hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (hp.mem_iff.1 ho)
      exact ⟨l, mem_toList.1 hl, List.mem_singleton.1 hr⟩
    have pr : Proper G ops'.flatten := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ((hp.flatten.flatten.map cut).nodup_iff).2 ?_
        rw [ff, fc]; exact S.nodup_toList
      · intro r hr _ hl
        obtain ⟨l, h1, rfl⟩ := hrow r hr
        obtain ⟨v, hv, rfl⟩ := hl
        rw [List.mem_singleton.1 hv, cut_dir]; exact ((hS l).1 h1).1
      · intro r hr l hl
        obtain ⟨l, h1, rfl⟩ := hrow r hr
        simp [ncon] at hl
      · intro r hr
        obtain ⟨l, h1, rfl⟩ := hrow r hr
        simp
    refine workAll_of pr hT hG ?_
    intro rs₁ r rs₂ e T' h1 h2
    obtain ⟨l, h3, rfl⟩ := hrow r (by rw [e]; simp)
    refine works_one h1 h2 _ (Or.inl ⟨by rw [cut_dir]; exact ((hS l).1 h3).1, ?_⟩)
    rintro ⟨r', h4, h5⟩
    have h6 := pr.nodup
    rw [e, List.flatten_append, List.map_append, List.nodup_append] at h6
    obtain ⟨v, hv, h5⟩ := h5
    exact h6.2.2 _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨r', h4, hv⟩)) (cut (dir H l)) (by simp) h5.symm
  · set ops := S.toList.map fun l => [[dir H l]] with hops
    have hlen : ops.length = S.toList.length := by simp [hops]
    let g : Fin ops.length → Sym2 (End α) := fun i => S.toList[i]
    have hg : ∀ i : Fin ops.length, ops[i] = [[dir H (g i)]] := fun i => by simp [hops, g]
    have gS : ∀ i, g i ∈ G := fun i => ((hS _).1 (mem_toList.1 (List.getElem_mem _))).1
    have ginj : ∀ i j, g i = g j → i = j := fun i j h => Fin.ext ((S.nodup_toList.getElem_inj_iff).1 h)
    have hM := matching_of_realizes hT hG
    refine ⟨fun i j => blk (dir H (g j)).1.1 = blk (dir H (g i)).1.1, fun i => ?_, ?_⟩
    · have h1 : {j | blk (dir H (g j)).1.1 = blk (dir H (g i)).1.1}.ncard ≤
          (({a | blk a = blk (dir H (g i)).1.1} ×ˢ (Set.univ : Set Bool)) : Set (End α)).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun j => (dir H (g j)).1) (fun j hj => ⟨hj, Set.mem_univ _⟩) ?_
          (Set.toFinite _)
        intro j _ k _ h
        refine ginj _ _ ?_
        have h2 := gS j
        have h3 := gS k
        rw [← cut_dir H (g j)] at h2 ⊢
        rw [← cut_dir H (g k)] at h3 ⊢
        simp only at h
        unfold cut at h2 h3 ⊢
        rw [h] at h2 ⊢
        rw [hM.1 _ _ _ h2 h3]
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool] at h1
      have := hK (blk (dir H (g i)).1.1)
      exact h1.trans (by omega)
    · rintro L i j - - - - ⟨r, hr, r', hr', v, hv, v', hv', h⟩
      have hr : r ∈ [[dir H (g i)]] := by rw [← hg]; exact hr
      have hr' : r' ∈ [[dir H (g j)]] := by rw [← hg]; exact hr'
      rw [List.mem_singleton.1 hr] at hv
      rw [List.mem_singleton.1 hr'] at hv'
      rw [List.mem_singleton.1 hv, List.mem_singleton.1 hv'] at h
      have sub : ∀ (rs : List (Row α)) (G' : Links α), (∀ r ∈ rs, contacts r = []) → performAll G' rs ⊆ G' := by
        intro rs
        induction rs with
        | nil => intro G' _; exact subset_refl _
        | cons r rs ih =>
          intro G' h1
          refine (ih (perform G' r) fun r' h => h1 r' (List.mem_cons_of_mem _ h)).trans ?_
          unfold perform
          rw [h1 r List.mem_cons_self]
          rintro l (h | h)
          · exact h.1
          · simp at h
      refine (SamePiece.const blk (fun e f hef => hb e f (sub _ _ ?_ hef)) h).symm
      intro r hr
      obtain ⟨o, ho, hr⟩ := List.mem_flatten.1 hr
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ho
      have hr : r ∈ [[dir H (g k)]] := by rw [← hg]; exact hr
      rw [List.mem_singleton.1 hr]; rfl

/-! ### The clock of the second plan -/

theorem phase_clock (B D m : ℕ) (θ : ℚ) (hθ : 0 < θ) : ∃ j n₀ : ℕ, ∀ (N : ℕ), n₀ ≤ N → ∀ {Z : Type}
    [DecidableEq Z] (E : Finset Z) (φ : Z → Fin m) (opQ kQ : Z → ℕ) (KQ : ℕ → ℕ → Prop)
    (IQ : Finset ℕ) (sP sQ : Z → Bool), (∀ i j, KQ i j → KQ j i) →
    (∀ i, by classical exact (IQ.filter (KQ i)).card ≤ D) → IQ.card ≤ N → (∀ z ∈ E, opQ z ∈ IQ) →
    (∀ i, (E.filter fun z => opQ z = i).card ≤ 2 * B) →
    ∃ tQ : ℕ → ZMod (j + 1), (B * (badOps B KQ IQ tQ).card : ℚ) ≤ θ * N ∧
      ∑ c : Fin m × ZMod (j + 1) × Bool, |∑ z ∈ E.filter (fun z =>
        (φ z, tQ (opQ z) + kQ z, sP z == sQ z) = c), sig (sP z)| ≤ θ * N +
        ∑ i, (|∑ z ∈ E.filter (fun z => φ z = i), sig (sP z)| + |∑ z ∈ E.filter (fun z => φ z = i), sig (sQ z)|) := by
  classical
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * B * (2 * B + 4 * B * D + 1) / θ : ℚ)
  set J := j + 1 with hJdef
  have hJ0 : (0 : ℚ) < J := by positivity
  set A : ℚ := m * 2 * J with hA
  have hA0 : 0 ≤ A := by positivity
  set θ' : ℚ := θ / (A + 1) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  set C : ℚ := A * (2 * B : ℕ) ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * C / θ' ^ 2)
  refine ⟨j, n₀, ?_⟩
  intro N hN Z _ E φ opQ kQ KQ IQ sP sQ hKQ hDQ hIQ hoQ hfQ
  have hNn : (n₀ : ℚ) ≤ N := by exact_mod_cast hN
  have hI : (IQ.card : ℚ) ≤ N := by exact_mod_cast hIQ
  let w : Fin m × Bool → Z → ℚ := fun t z => if φ z = t.1 ∧ (sP z == sQ z) = t.2 then sig (sP z) else 0
  have hw1 : ∀ t z, |w t z| ≤ 1 := by
    intro b z; simp only [w]; split_ifs
    · rw [abs_sig]
    · simp
  obtain ⟨tQ, h1, h2⟩ := clock (T := Fin m × Bool) J B D (2 * B) KQ hKQ IQ (fun i => by convert hDQ i) E opQ
    (fun z => (kQ z : ZMod J)) w hw1 (fun i => by convert hfQ i) hoQ
  refine ⟨tQ, ?_, ?_⟩
  · rw [div_lt_iff₀ hθ] at hj
    have hjJ : (j : ℚ) ≤ J := by rw [hJdef]; push_cast; linarith
    have h3 : (B : ℚ) * (badOps B KQ IQ tQ).card * J ≤ θ * N * J := by
      calc (B : ℚ) * (badOps B KQ IQ tQ).card * J = B * ((badOps B KQ IQ tQ).card * J) := by ring
        _ ≤ B * (2 * IQ.card * (2 * B + 4 * B * D + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * B * (2 * B + 4 * B * D + 1)) * IQ.card := by ring
        _ ≤ (2 * B * (2 * B + 4 * B * D + 1)) * N := mul_le_mul_of_nonneg_left hI (by positivity)
        _ ≤ (J * θ) * N := by
          refine mul_le_mul_of_nonneg_right (hj.le.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hjJ hθ.le
        _ = θ * N * J := by ring
    exact le_of_mul_le_mul_right h3 hJ0
  · have key : ∀ (t : Fin m × Bool) (c : ZMod J), |∑ z ∈ E.filter (fun z => tQ (opQ z) + kQ z = c), w t z| ≤
        θ' * N + |∑ z ∈ E, w t z| / J := by
      intro t c
      have h3 := h1 t c
      set x := ∑ z ∈ E.filter (fun z => tQ (opQ z) + kQ z = c), w t z
      set y := ∑ z ∈ E, w t z
      have h4 : |x - y / J| ≤ θ' * N := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        refine h3.trans ?_
        have h5 : 2 * C < N * θ' ^ 2 := by
          have := hn₀.trans_le hNn
          rwa [div_lt_iff₀ (by positivity)] at this
        have h6 : (Fintype.card (Fin m × Bool) * J * (2 * B : ℕ) ^ 2 + 1 : ℚ) = C := by
          rw [hC, hA, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
        rw [h6]
        have : (IQ.card : ℚ) * C ≤ N * C := mul_le_mul_of_nonneg_right hI hC0.le
        nlinarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
      have h5 := abs_add_le (x - y / J) (y / J)
      rw [sub_add_cancel, abs_div y, abs_of_pos hJ0] at h5
      linarith
    have cell : ∀ c : Fin m × ZMod J × Bool, |∑ z ∈ E.filter (fun z =>
        (φ z, tQ (opQ z) + kQ z, sP z == sQ z) = c), sig (sP z)| ≤ θ' * N + |∑ z ∈ E, w (c.1, c.2.2) z| / J := by
      rintro ⟨i, c, b⟩
      convert key (i, b) c using 2
      rw [sum_filter, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      simp only [Prod.mk.injEq, w]
      by_cases h1 : φ z = i <;> by_cases h2 : tQ (opQ z) + kQ z = c <;>
        by_cases h3 : (sP z == sQ z) = b <;> simp [h1, h2, h3]
    refine (sum_le_sum fun c _ => cell c).trans ?_
    rw [sum_add_distrib, Fintype.sum_prod_type (f := fun c : Fin m × ZMod J × Bool => |∑ z ∈ E, w (c.1, c.2.2) z| / J)]
    refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      have : (m * (J * 2) : ℚ) * (θ' * N) = A / (A + 1) * (θ * N) := by rw [hθ', hA]; ring
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    · rw [Fintype.sum_prod_type]
      simp only
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Fintype.sum_bool, ← add_div, mul_div_cancel₀ _ hJ0.ne']
      have e : ∀ b, ∑ z ∈ E, w (i, b) z = (∑ z ∈ E.filter (fun z => φ z = i), sig (sP z) +
          (if b then 1 else -1) * ∑ z ∈ E.filter (fun z => φ z = i), sig (sQ z)) / 2 := by
        intro b
        rw [mul_sum, ← sum_add_distrib, sum_div, sum_filter]
        refine sum_congr rfl fun z _ => ?_
        simp only [w]
        by_cases h1 : φ z = i <;> cases b <;> cases sP z <;> cases sQ z <;> norm_num [sig, h1]
      rw [e, e]
      set x := ∑ z ∈ E.filter (fun z => φ z = i), sig (sP z)
      set y := ∑ z ∈ E.filter (fun z => φ z = i), sig (sQ z)
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, abs_div, abs_two]
      have h1 := abs_add_le x y
      have h2 := abs_add_le x (-1 * y)
      rw [abs_mul, abs_neg, abs_one, one_mul] at h2
      linarith

set_option maxHeartbeats 4000000 in
/-- **Joining a plan in phases to a plan of single cuts.** The first plan consists of at most `m` classes, which are
carried out one after the other. It makes the links `E` of the second stack, and all other links of the second stack
are made one by one. -/
theorem joining_phases (hBat : Batching) : ∃ c : ℚ, ∀ (B₀ K m : ℕ) (ε : ℚ), 0 < ε → ∃ n₀ : ℕ,
    ∀ (α : Type) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
    ∀ (P Q : Stack α) (GP GQ E : Links α) (C : List (List (Row α))) (blk : α → ℕ) (L : ℕ), Full P → Full Q →
      GP ⊆ links P → GQ ⊆ links Q → (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L →
      IsPlan GP ∅ E C → Classes GP C → C.length ≤ m → (∀ c ∈ C, ∀ r ∈ c, r.length ≤ B₀) → E ⊆ GQ →
      (∀ e f : End α, s(e, f) ∈ GQ → blk e.1 = blk f.1) → (∀ c, {a | blk a = c}.ncard ≤ K) →
      ∃ k : ℕ, SReach k P Q ∧ (k : ℚ) ≤ 2 * Fintype.card α - E.ncard + c * (L + 1) + ε * Fintype.card α := by
  classical
  refine ⟨40, ?_⟩
  intro B₀ K m ε hε
  set B := B₀ + 1 with hB
  set D := 2 * K with hD
  set ε₁ : ℚ := ε / 50 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨g, hg0, hside⟩ := side_eps hBat B (by omega) ε₁ hε₁0
  obtain ⟨j, n₁, hclk⟩ := phase_clock B D (m + 1) ε₁ hε₁0
  obtain ⟨n₂, hn₂⟩ := hside (j + 1)
  obtain ⟨n₂', hn₂'⟩ := hside m
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (((m + 1) * ((j + 1) * 2) * (4 * 7 ^ g) : ℚ) / ε₁)
  obtain ⟨n₄, hn₄⟩ := exists_nat_gt ((((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) * (m + 1 : ℕ))) / ε₁)
  refine ⟨max n₁ (max n₂ (max n₃ (max n₂' n₄))), ?_⟩
  intro α _ _ hα P Q GP GQ E C blk L hP hQ hGP hGQ hLP hLQ hpP hC hCm hCB hEQ₀ hblk hblkK
  simp only [max_le_iff] at hα
  obtain ⟨hα1, hα2, hα3, hα5, hα4⟩ := hα
  have hα3 : (n₃ : ℚ) ≤ Fintype.card α := by exact_mod_cast hα3
  have hα4 : (n₄ : ℚ) ≤ Fintype.card α := by exact_mod_cast hα4
  set F : Links α := ∅ with hF₀
  have hEF : Disjoint E F := Set.disjoint_empty _
  have mP := Matching.of_real ⟨P, hP, hGP⟩
  have mQ := Matching.of_real ⟨Q, hQ, hGQ⟩
  -- the first plan
  obtain ⟨Pin, Pout, pop, pk, hEP, hrows⟩ := plan_ends_rows ⟨P, hP, hGP⟩ hpP
  obtain ⟨clP, sP', hcl⟩ := sched_of_classes (B := B) ⟨P, hP, hGP⟩ hpP (fun c hc r hr => (hCB c hc r hr).trans (by omega)) hC
  set RP := C.flatten.toFinset with hRP
  have sP : Sched GP RP clP B m :=
    ⟨sP'.real, sP'.ne, sP'.len, sP'.sep, fun r hr => (sP'.lt r hr).trans_le hCm, sP'.works⟩
  have rP : ∀ r ∈ RP, r ∈ C.flatten := fun r hr => by simpa [hRP] using hr
  have poplt : ∀ e, e ∈ Pin ∨ e ∈ Pout → pop e < m := fun e he => by
    obtain ⟨i, r, -, h2, -⟩ := hEP.row e he
    rw [h2]; exact i.2.trans_le hCm
  let φ : End α → Fin (m + 1) := fun e => if h : e ∈ Pin ∨ e ∈ Pout then ⟨pop e, (poplt e h).trans (Nat.lt_succ_self m)⟩
    else Fin.last m
  have φeq : ∀ e, e ∈ Pin ∨ e ∈ Pout → (φ e : ℕ) = pop e := fun e he => congrArg Fin.val (dite_eq_left he)
  have φlt : ∀ e, e ∈ Pin ∪ Pout → (φ e : ℕ) < m := fun e he => by
    rw [φeq e (mem_union.1 he)]; exact poplt e (mem_union.1 he)
  have φlast : ∀ e, e ∉ Pin ∪ Pout → (φ e : ℕ) = m := fun e he => by
    rw [mem_union] at he; exact congrArg Fin.val (dite_eq_right he)
  have eP : ∀ e, e ∈ Pin ∨ e ∈ Pout → ∃ r ∈ RP, clP r = φ e ∧
      (e ∈ Pin → ∃ v, r.head? = some v ∧ e = v.1) ∧ (e ∈ Pout → ∃ v, r.getLast? = some v ∧ e = v.2) := by
    intro e he
    obtain ⟨i, r, h1, h2, h3, h4⟩ := hEP.row e he
    exact ⟨r, by simpa [hRP] using mem_ops.2 ⟨_, _, h1⟩, by rw [hcl _ _ _ h1, φeq e he, h2], h3, h4⟩
  have headm : ∀ {r : Row α} {v}, r.head? = some v → v ∈ r := fun h => List.mem_of_head? h
  have lastm : ∀ {r : Row α} {v}, r.getLast? = some v → v ∈ r := fun h => List.mem_of_getLast? h
  have classP : ∀ i, (Pin.filter fun e => φ e = i).card = (Pout.filter fun e => φ e = i).card := by
    -- a free end leads to its row, and the row to its other free end
    have rowφ : ∀ {r e e'}, e ∈ Pin ∨ e ∈ Pout → e' ∈ Pin ∨ e' ∈ Pout → r ∈ RP → ∀ {v v'}, v ∈ r → v' ∈ r →
        IsEnd e v → IsEnd e' v' → φ e = φ e' := by
      intro r e e' he he' hr v v' hv hv' h1 h2
      have key : ∀ {e v}, e ∈ Pin ∨ e ∈ Pout → v ∈ r → IsEnd e v → clP r = φ e := by
        intro e v he hv h1
        obtain ⟨r₁, h3, h4, h5, h6⟩ := eP e he
        have : ∃ u ∈ r₁, IsEnd e u := by
          rcases he with h | h
          · obtain ⟨u, hu, h7⟩ := h5 h; exact ⟨u, headm hu, .inl h7⟩
          · obtain ⟨u, hu, h7⟩ := h6 h; exact ⟨u, lastm hu, .inr h7⟩
        obtain ⟨u, hu, h7⟩ := this
        rw [(sP.sep.ends mP hr h3 hv hu h1 h7).1, h4]
      exact Fin.ext ((key he hv h1).symm.trans (key he' hv' h2))
    intro i
    refine le_antisymm ?_ ?_
    · refine Finset.card_le_card_of_forall_subsingleton (fun e e' => ∃ r ∈ RP, ∃ v w, r.head? = some v ∧
        r.getLast? = some w ∧ e = v.1 ∧ e' = w.2) ?_ ?_
      · intro e he
        obtain ⟨he, hi⟩ := mem_filter.1 he
        obtain ⟨r, h1, h2, h3, -⟩ := eP e (.inl he)
        obtain ⟨v, w, h4, h5, h6, h7⟩ := hrows r (rP r h1)
        obtain ⟨v', h8, h9⟩ := h3 he
        rw [h4, Option.some_inj] at h8; subst h8
        refine ⟨w.2, mem_filter.2 ⟨h7, ?_⟩, r, h1, v, w, h4, h5, h9, rfl⟩
        rw [← hi]; exact rowφ (.inr h7) (.inl he) h1 (lastm h5) (headm h4) (.inr rfl) (.inl h9)
      · rintro e' - e ⟨-, r, h1, v, w, h2, h3, rfl, h4⟩ e₁ ⟨-, r', h1', v', w', h2', h3', rfl, h4'⟩
        obtain ⟨rfl, -⟩ := sP.sep.ends mP h1 h1' (lastm h3) (lastm h3') (.inr h4) (.inr h4')
        rw [h2, Option.some_inj] at h2'; rw [h2']
    · refine Finset.card_le_card_of_forall_subsingleton (fun e e' => ∃ r ∈ RP, ∃ v w, r.head? = some v ∧
        r.getLast? = some w ∧ e' = v.1 ∧ e = w.2) ?_ ?_
      · intro e he
        obtain ⟨he, hi⟩ := mem_filter.1 he
        obtain ⟨r, h1, h2, -, h3⟩ := eP e (.inr he)
        obtain ⟨v, w, h4, h5, h6, h7⟩ := hrows r (rP r h1)
        obtain ⟨v', h8, h9⟩ := h3 he
        rw [h5, Option.some_inj] at h8; subst h8
        refine ⟨v.1, mem_filter.2 ⟨h6, ?_⟩, r, h1, v, w, h4, h5, rfl, h9⟩
        rw [← hi]; exact rowφ (.inl h6) (.inr he) h1 (headm h4) (lastm h5) (.inl rfl) (.inr h9)
      · rintro e' - e ⟨-, r, h1, v, w, h2, h3, h4, rfl⟩ e₁ ⟨-, r', h1', v', w', h2', h3', h4', rfl⟩
        obtain ⟨rfl, -⟩ := sP.sep.ends mP h1 h1' (headm h2) (headm h2') (.inl h4) (.inl h4')
        rw [h3, Option.some_inj] at h3'; rw [h3']
  -- the second plan
  let S : Finset (Sym2 (End α)) := (Set.toFinite (GQ \ E)).toFinset
  have hS : ∀ l, l ∈ S ↔ l ∈ GQ \ E := fun l => by simp [S]
  obtain ⟨H, hH⟩ := exists_dir S φ
  obtain ⟨hpQ, hfQ⟩ := singles_plan hQ hGQ hEQ₀ hblk hblkK H S hS
  set opsQ := S.toList.map fun l => [[dir H l]] with hopsQ
  have up : ∀ {G : Links α} {ops}, Flexible G ops 1 D → Flexible G ops B D := fun h =>
    ⟨fun o ho => (h.size o ho).trans (by omega), h.order, h.conflict⟩
  obtain ⟨Qin, Qout, qop, qk, KQ, IQ, hEQ, hKQ, hDQ, hIQ, hopQ, hSQ⟩ := side_data hQ hGQ hpQ (up hfQ)
  have rowQ : ∀ e, e ∈ Qin ∨ e ∈ Qout → ∃ l ∈ S, (e ∈ Qin → e = (dir H l).1) ∧ (e ∈ Qout → e = (dir H l).2) := by
    intro e he
    obtain ⟨i, r, h1, -, h3, h4⟩ := hEQ.row e he
    obtain ⟨l, hl, h5⟩ := List.mem_map.1 (List.getElem_mem i.2)
    have h6 : r ∈ [[dir H l]] := by
      have := h1.mem
      change r ∈ opsQ[(i : ℕ)] at this
      rwa [← h5] at this
    have h6 := List.mem_singleton.1 h6
    subst h6
    refine ⟨l, mem_toList.1 hl, fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, h7, h8⟩ := h3 h
      simp only [List.head?_cons, Option.some_inj] at h7
      rw [h8, h7]
    · obtain ⟨v, h7, h8⟩ := h4 h
      simp only [List.getLast?_singleton, Option.some_inj] at h7
      rw [h8, h7]
  have dirG : ∀ l ∈ S, s((dir H l).1, (dir H l).2) ∈ GQ := fun l hl => by
    have := ((hS l).1 hl).1
    rwa [← cut_dir H l] at this
  have dirne : ∀ l ∈ S, (dir H l).1 ≠ (dir H l).2 := fun l hl => cut_ne ⟨Q, hQ, hGQ⟩ (v := dir H l) (dirG l hl)
  have dirE : ∀ l ∈ S, ∀ e f, IsEnd e (dir H l) → s(e, f) ∉ E := by
    intro l hl e f he h
    refine ((hS l).1 hl).2 ?_
    have := cut_eq_of_end mQ (v := dir H l) (v' := (e, f)) (dirG l hl) (hEQ₀ h) he (.inl rfl)
    rw [cut_dir] at this
    rw [this]; exact h
  have dirinj : ∀ l ∈ S, ∀ l' ∈ S, ∀ e, IsEnd e (dir H l) → IsEnd e (dir H l') → l = l' := by
    intro l hl l' hl' e h h'
    have := cut_eq_of_end mQ (v := dir H l) (v' := dir H l') (dirG l hl) (dirG l' hl') h h'
    rwa [cut_dir, cut_dir] at this
  have endQ : ∀ l ∈ S, (dir H l).1 ∈ Qin ∧ (dir H l).2 ∈ Qout := by
    intro l hl
    have key : ∀ e, IsEnd e (dir H l) → e ∈ Qin ∨ e ∈ Qout := by
      intro e he
      by_contra hcon
      rw [not_or] at hcon
      rcases hEQ.other e hcon.1 hcon.2 with ⟨f, h | h⟩ | h
      · exact h
      · exact dirE l hl e f he h
      · refine h ?_
        rcases he with rfl | rfl
        · exact ⟨_, dirG l hl⟩
        · exact ⟨_, by rw [Sym2.eq_swap]; exact dirG l hl⟩
    constructor
    · refine (key _ (.inl rfl)).resolve_right fun h => ?_
      obtain ⟨l', hl', -, h2⟩ := rowQ _ (.inr h)
      have := dirinj l hl l' hl' _ (.inl rfl) (.inr (h2 h))
      subst this
      exact dirne l hl (h2 h)
    · refine (key _ (.inr rfl)).resolve_left fun h => ?_
      obtain ⟨l', hl', h2, -⟩ := rowQ _ (.inl h)
      have := dirinj l hl l' hl' _ (.inr rfl) (.inl (h2 h))
      subst this
      exact dirne l hl (h2 h).symm
  have classQ : ∀ i, (Qin.filter fun e => φ e = i).card = (S.filter fun l => φ (dir H l).1 = i).card ∧
      (Qout.filter fun e => φ e = i).card = (S.filter fun l => φ (dir H l).2 = i).card := by
    intro i
    constructor
    · rw [← card_image_of_injOn (s := S.filter fun l => φ (dir H l).1 = i) (f := fun l => (dir H l).1)]
      · congr 1; ext e
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨l, hl, h3, -⟩ := rowQ e (.inl h1)
          exact ⟨l, ⟨hl, by rw [← h3 h1]; exact h2⟩, (h3 h1).symm⟩
        · rintro ⟨l, ⟨hl, h1⟩, rfl⟩; exact ⟨(endQ l hl).1, h1⟩
      · intro l hl l' hl' h
        exact dirinj l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 _ (.inl rfl) (.inl h)
    · rw [← card_image_of_injOn (s := S.filter fun l => φ (dir H l).2 = i) (f := fun l => (dir H l).2)]
      · congr 1; ext e
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨l, hl, -, h3⟩ := rowQ e (.inr h1)
          exact ⟨l, ⟨hl, by rw [← h3 h1]; exact h2⟩, (h3 h1).symm⟩
        · rintro ⟨l, ⟨hl, h1⟩, rfl⟩; exact ⟨(endQ l hl).2, h1⟩
      · intro l hl l' hl' h
        exact dirinj l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 _ (.inr rfl) (.inr h)
  have lP1 : (GP \ (F ∪ {l | ∃ r ∈ RP, l ∈ cuts r})).ncard ≤ 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _) |>.2]
    rw [Set.sdiff_eq_empty]
    intro l hl
    obtain ⟨v, hv, rfl⟩ := (hpP.all l).1 ⟨hl, fun h => h⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    exact Or.inr ⟨r, by simpa [hRP] using hr, cut_mem hv⟩
  have lP2 : (E \ {l | ∃ r ∈ RP, l ∈ contacts r}).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _), Set.sdiff_eq_empty]
    intro l hl
    obtain ⟨r, hr, h⟩ := (hpP.contacts l).1 hl
    exact ⟨r, by simpa [hRP] using hr, h⟩
  -- ends that are free in both plans
  set E₀ : Finset (End α) := (Pin ∪ Pout) ∩ (Qin ∪ Qout) with hE₀
  have hE₀P : ∀ e ∈ E₀, e ∈ Pin ∨ e ∈ Pout := fun e he => mem_union.1 (mem_inter.1 he).1
  have hE₀Q : ∀ e ∈ E₀, e ∈ Qin ∨ e ∈ Qout := fun e he => mem_union.1 (mem_inter.1 he).2
  have uP : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP).card ≤ 2 * L + 2 := by
    convert unlinked_card hP hLP
  have uQ : (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ).card ≤ 2 * L + 2 := by
    convert unlinked_card hQ hLQ
  have wP : ((Pin ∪ Pout) \ E₀).card ≤ 2 * L + 2 := by
    refine (card_le_card fun e he => ?_).trans uQ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    have h3 : e ∉ Qin ∪ Qout := fun h => h2 (mem_inter.2 ⟨h1, h⟩)
    rw [mem_union, not_or] at h3
    refine mem_filter.2 ⟨mem_univ _, (hEQ.other e h3.1 h3.2).resolve_left ?_⟩
    rintro ⟨f, hf⟩
    exact hEP.free e (mem_union.1 h1) ⟨f, hf.symm⟩
  have wQ : ((Qin ∪ Qout) \ E₀).card ≤ 2 * L + 2 := by
    refine (card_le_card fun e he => ?_).trans uP
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    have h3 : e ∉ Pin ∪ Pout := fun h => h2 (mem_inter.2 ⟨h, h1⟩)
    rw [mem_union, not_or] at h3
    refine mem_filter.2 ⟨mem_univ _, (hEP.other e h3.1 h3.2).resolve_left ?_⟩
    rintro ⟨f, hf⟩
    exact hEQ.free e (mem_union.1 h1) ⟨f, hf.symm⟩
  -- the signs in one class
  have SP : ∀ i, |∑ e ∈ E₀.filter (fun e => φ e = i), sig (decide (e ∈ Pout))| ≤
      (((Pin ∪ Pout) \ E₀).filter fun e => φ e = i).card := by
    intro i
    have h1 : ∑ e ∈ (Pin ∪ Pout).filter (fun e => φ e = i), sig (decide (e ∈ Pout)) = 0 := by
      rw [filter_union, sum_union (disjoint_filter_filter hEP.disj)]
      rw [sum_congr rfl (g := fun _ => (-1 : ℚ)) fun e he => by
        simp [sig, Finset.disjoint_left.1 hEP.disj (mem_filter.1 he).1]]
      rw [sum_congr (s₁ := Pout.filter fun e => φ e = i) rfl (g := fun _ => (1 : ℚ)) fun e he => by
        simp [sig, (mem_filter.1 he).1]]
      rw [sum_const, sum_const, classP i]; simp
    have h2 : E₀.filter (fun e => φ e = i) ⊆ (Pin ∪ Pout).filter fun e => φ e = i :=
      filter_subset_filter _ inter_subset_left
    have h3 : (Pin ∪ Pout).filter (fun e => φ e = i) \ E₀.filter (fun e => φ e = i) =
        ((Pin ∪ Pout) \ E₀).filter fun e => φ e = i := by
      ext e; simp only [mem_sdiff, mem_filter]; tauto
    rw [← sum_sdiff h2, h3] at h1
    rw [show ∑ e ∈ E₀.filter (fun e => φ e = i), sig (decide (e ∈ Pout)) =
      -∑ e ∈ ((Pin ∪ Pout) \ E₀).filter (fun e => φ e = i), sig (decide (e ∈ Pout)) by linarith, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_sig]
  have SPt : ∑ i, |∑ e ∈ E₀.filter (fun e => φ e = i), sig (decide (e ∈ Pout))| ≤ ((2 * L + 2 : ℕ) : ℚ) := by
    refine (sum_le_sum fun i _ => SP i).trans ?_
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
    exact_mod_cast wP
  have SQ : ∀ i, |∑ e ∈ E₀.filter (fun e => φ e = i), sig (decide (e ∈ Qout))| ≤ ((m + 1 : ℕ) : ℚ) * (m + 1 : ℕ) := by
    intro i
    by_cases hi : (i : ℕ) = m
    · rw [filter_eq_empty_iff.2, sum_empty, abs_zero]
      · positivity
      · intro e he h
        exact absurd ((φlt e (mem_inter.1 he).1).trans_eq hi.symm) (by rw [h]; exact lt_irrefl _)
    · have h1 : E₀.filter (fun e => φ e = i) = (Qin ∪ Qout).filter fun e => φ e = i := by
        ext e
        simp only [hE₀, mem_filter, mem_inter]
        refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
        by_contra h2
        exact hi (by rw [← h.2, φlast e h2])
      rw [h1, filter_union, sum_union (disjoint_filter_filter hEQ.disj)]
      rw [sum_congr rfl (g := fun _ => (-1 : ℚ)) fun e he => by
        simp [sig, Finset.disjoint_left.1 hEQ.disj (mem_filter.1 he).1]]
      rw [sum_congr (s₁ := Qout.filter fun e => φ e = i) rfl (g := fun _ => (1 : ℚ)) fun e he => by
        simp [sig, (mem_filter.1 he).1]]
      rw [sum_const, sum_const, (classQ i).1, (classQ i).2]
      have h2 := hH i
      rw [sum_sub_distrib, sum_boole, sum_boole] at h2
      convert h2 using 2
      simp only [nsmul_eq_mul, mul_neg, mul_one]; ring
  have hbig : ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) * (m + 1 : ℕ)) ≤ ε₁ * Fintype.card α := by
    have := hn₄.le.trans hα4
    rwa [div_le_iff₀ hε₁0, mul_comm (Fintype.card α : ℚ)] at this
  obtain ⟨tQ, c2, c3⟩ := hclk (Fintype.card α) hα1 E₀ φ qop qk KQ IQ
    (fun e => decide (e ∈ Pout)) (fun e => decide (e ∈ Qout)) hKQ
    (fun i => hDQ i _ (filter_subset _ _) fun j hj => (mem_filter' hj).2) hIQ
    (fun e he => hopQ e (hE₀Q e he)) (hEQ.fiber (up hfQ).size E₀ hE₀Q)
  obtain ⟨RQ, clQ, sQ, rQ, eQ, lQ1, lQ2⟩ := hSQ j tQ
  have lQ2 : (F \ {l | ∃ r ∈ RQ, l ∈ contacts r}).ncard ≤ B * (badOps B KQ IQ tQ).card := lQ2
  have hF0 : F.ncard = 0 := Set.ncard_empty _
  set bQ := badOps B KQ IQ tQ
  -- the joins
  set Z : Finset (End α) := E₀.filter fun e => qop e ∉ bQ with hZ
  let cell : End α → Fin (m + 1) × ZMod (j + 1) × Bool := fun e =>
    (φ e, tQ (qop e) + qk e, decide (e ∈ Pout) == decide (e ∈ Qout))
  let sg : End α → Bool := fun e => decide (e ∈ Pout)
  set Λ : Links α := links P ∪ links Q with hΛ
  have hdegΛ : ∀ a, {b | Adj Λ a b}.ncard ≤ 4 :=
    adj_union_card (d := 2) (d' := 2) (adj_card hP.matching) (adj_card hQ.matching)
  obtain ⟨J, j1, j2, j3, j4⟩ := exists_joins Λ 4 g hdegΛ Z cell sg
    (fun c => (((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card).natAbs) (fun c => by rw [Int.natCast_natAbs])
  have hdeg : ∀ a, {x | Adj (Λ ∪ J) a x}.ncard ≤ 6 := adj_union_card hdegΛ (adj_card j2)
  have hEΛ : ∀ l ∈ E, l ∈ Λ := fun l hl => Or.inr (hGQ (hpQ.keep hl))
  have hFΛ : ∀ l ∈ F, l ∈ Λ := fun l hl => Or.inl (hGP (hpP.keep hl))
  have mZ : ∀ {e}, e ∈ Z → e ∈ E₀ ∧ qop e ∉ bQ := fun h => mem_filter.1 h
  have nout : ∀ {Ai Ao : Finset (End α)} {e}, (e ∈ Ai ∨ e ∈ Ao) → e ∉ Ao → e ∈ Ai := fun h h' =>
    h.resolve_right h'
  have hJP : ∀ l ∈ J, ∃ r r', Follow RP clP J r r' ∧ OutIn r r' l := by
    intro l hl
    obtain ⟨e, f, rfl, he, hf, hc, hse, hsf⟩ := j1 l hl
    obtain ⟨e0, -⟩ := mZ he
    obtain ⟨f0, -⟩ := mZ hf
    obtain ⟨r, hr, a1, -, a2⟩ := eP e (hE₀P e e0)
    obtain ⟨r', hr', b1, b2, -⟩ := eP f (hE₀P f f0)
    obtain ⟨v, hv, rfl⟩ := a2 (by simpa [sg] using hse)
    obtain ⟨v', hv', rfl⟩ := b2 (nout (hE₀P _ f0) (by simpa [sg] using hsf))
    have ho : OutIn r r' s(v.2, v'.1) := ⟨v, v', hv, hv', rfl⟩
    refine ⟨r, r', ⟨hr, hr', ?_, _, hl, ho⟩, ho⟩
    rw [a1, b1]; exact congrArg Fin.val (congrArg Prod.fst hc)
  have hJQ : ∀ l ∈ J, ∃ r r', Follow RQ clQ J r r' ∧ OutIn r r' l := by
    intro l hl
    obtain ⟨e, f, rfl, he, hf, hc, hse, hsf⟩ := j1 l hl
    -- one of the two is an output of the second plan
    have hopp : (e ∈ Qout ∧ f ∉ Qout) ∨ (f ∈ Qout ∧ e ∉ Qout) := by
      have h1 := congrArg (fun x => x.2.2) hc
      simp only [cell] at h1
      simp only [sg] at hse hsf
      rw [hse, hsf] at h1
      by_cases h2 : e ∈ Qout <;> by_cases h3 : f ∈ Qout
      · simp [h2, h3] at h1
      · exact Or.inl ⟨h2, h3⟩
      · exact Or.inr ⟨h3, h2⟩
      · simp [h2, h3] at h1
    have key : ∀ e f : End α, e ∈ Z → f ∈ Z → s(e, f) ∈ J → cell e = cell f → e ∈ Qout → f ∉ Qout →
        ∃ r r', Follow RQ clQ J r r' ∧ OutIn r r' s(e, f) := by
      intro e f he hf hl hc h1 h2
      obtain ⟨e0, eb⟩ := mZ he
      obtain ⟨f0, fb⟩ := mZ hf
      obtain ⟨r, hr, a1, -, a2⟩ := eQ e (hE₀Q e e0) eb
      obtain ⟨r', hr', b1, b2, -⟩ := eQ f (hE₀Q f f0) fb
      obtain ⟨v, hv, rfl⟩ := a2 h1
      obtain ⟨v', hv', rfl⟩ := b2 (nout (hE₀Q _ f0) h2)
      have ho : OutIn r r' s(v.2, v'.1) := ⟨v, v', hv, hv', rfl⟩
      refine ⟨r, r', ⟨hr, hr', ?_, _, hl, ho⟩, ho⟩
      rw [a1, b1]; exact congrArg ZMod.val (congrArg (fun x => x.2.1) hc)
    rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key e f he hf hl hc h1 h2
    · rw [Sym2.eq_swap] at hl ⊢
      exact key f e hf he hl hc.symm h1 h2
  -- the two sides
  have hFP : ∀ r ∈ RP, ∀ l ∈ F, l ∉ cuts r := by
    rintro r hr l hl ⟨v, hv, rfl⟩
    exact ((hpP.all _).2 ⟨v, List.mem_flatten.2 ⟨r, rP r hr, hv⟩, rfl⟩).2 hl
  have hEQ' : ∀ r ∈ RQ, ∀ l ∈ E, l ∉ cuts r := by
    rintro r hr l hl ⟨v, hv, rfl⟩
    exact ((hpQ.all _).2 ⟨v, List.mem_flatten.2 ⟨r, rQ r hr, hv⟩, rfl⟩).2 hl
  have sumP := sum_length sP.sep hpP.keep hFP
  have sumQ := sum_length sQ.sep hpQ.keep hEQ'
  have gP := (Set.ncard_le_ncard hGP (Set.toFinite _)).trans (links_card hP)
  have gQ := (Set.ncard_le_ncard hGQ (Set.toFinite _)).trans (links_card hQ)
  have cP := card_le_sum_length sP.ne
  have cQ := card_le_sum_length sQ.ne
  obtain ⟨T₀, T₁, mP, p1, p2, p3, p4, p5, p6⟩ := hn₂' α hα5 GP F Λ J RP clP sP hpP.keep hFP
    (fun l hl => Or.inl (hGP hl)) (fun r hr l hl => hEΛ l ((hpP.contacts l).2 ⟨r, rP r hr, hl⟩)) j2 j3 hdeg hJP
    (by omega)
  obtain ⟨S₀, S₁, mQ, q1, q2, q3, q4, q5, q6⟩ := hn₂ α hα2 GQ E Λ J RQ clQ sQ hpQ.keep hEQ'
    (fun l hl => Or.inr (hGQ hl)) (fun r hr l hl => hFΛ l ((hpQ.contacts l).2 ⟨r, rQ r hr, hl⟩)) j2 j3 hdeg hJQ
    (by omega)
  obtain ⟨m₁, d1, d2⟩ := near_sort p1 hP
  obtain ⟨m₂, d3, d4⟩ := near_sort p2 q2
  obtain ⟨m₃, d5, d6⟩ := near_sort q1 hQ
  have total := (((d1.symm'.trans' p3).trans' d3).trans' q3.symm').trans' d5
  refine ⟨_, total, ?_⟩
  set N := Fintype.card α with hN
  have fin : ∀ A : Links α, A.Finite := fun A => Set.toFinite A
  have ncu : ∀ A A' : Links α, (A ∪ A').ncard ≤ A.ncard + A'.ncard := Set.ncard_union_le
  -- the start stacks
  have start : ∀ (T T₀ : Stack α) (G F' : Links α) (R : Finset (Row α)) (b : ℕ), (links T \ G).ncard ≤ L →
      (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})).ncard ≤ b →
      (links T \ links T₀).ncard ≤ L + b + ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀).ncard := by
    intro T T₀ G F' R b h1 h2
    have h3 : links T \ links T₀ ⊆ (links T \ G) ∪ (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})) ∪
        ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀) := by
      intro l ⟨a1, a2⟩
      by_cases a3 : l ∈ G
      · by_cases a4 : l ∈ F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}
        · exact Or.inr ⟨a4, a2⟩
        · exact Or.inl (Or.inr ⟨a3, a4⟩)
      · exact Or.inl (Or.inl ⟨a1, a3⟩)
    have h4 := Set.ncard_le_ncard h3 (fin _)
    have h5 := ncu ((links T \ G) ∪ (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r})))
      ((F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}) \ links T₀)
    have h6 := ncu (links T \ G) (G \ (F' ∪ {l | ∃ r ∈ R, l ∈ cuts r}))
    omega
  have x1 := start P T₀ GP F RP 0 hLP lP1
  have x2 := start Q S₀ GQ E RQ _ hLQ lQ1
  -- the two results share nearly all of `E ∪ F ∪ J`
  set A : Links α := E ∪ F ∪ J with hA
  have hAc : A.ncard = E.ncard + F.ncard + J.ncard := by
    rw [hA, Set.ncard_union_eq _ (fin _) (fin _), Set.ncard_union_eq hEF (fin _) (fin _)]
    rw [Set.disjoint_left]
    intro l hl hlJ
    have hlΛ : l ∈ Λ := hl.elim (hEΛ l) (hFΛ l)
    -- a join is not a link of either stack
    induction l with
    | h e f => exact j3 e f hlJ (((Near.refl 0 _).step (Adj.of_mem (Or.inl hlΛ))).le hg0)
  have y1 : (A \ links T₁).ncard ≤ ((F ∪ {l | ∃ r ∈ RP, l ∈ contacts r} ∪ J) \ links T₁).ncard +
      0 := by
    have h3 : A \ links T₁ ⊆ ((F ∪ {l | ∃ r ∈ RP, l ∈ contacts r} ∪ J) \ links T₁) ∪
        (E \ {l | ∃ r ∈ RP, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RP, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨a1, a3⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · exact Or.inl ⟨Or.inr a1, a2⟩
    have := (Set.ncard_le_ncard h3 (fin _)).trans (ncu _ _)
    rw [lP2] at this
    omega
  have y2 : (A \ links S₁).ncard ≤ ((E ∪ {l | ∃ r ∈ RQ, l ∈ contacts r} ∪ J) \ links S₁).ncard +
      B * bQ.card := by
    have h3 : A \ links S₁ ⊆ ((E ∪ {l | ∃ r ∈ RQ, l ∈ contacts r} ∪ J) \ links S₁) ∪
        (F \ {l | ∃ r ∈ RQ, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RQ, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨a1, a3⟩
      · exact Or.inl ⟨Or.inr a1, a2⟩
    have := (Set.ncard_le_ncard h3 (fin _)).trans (ncu _ _)
    omega
  have y3 : (links S₁ \ links T₁).ncard + A.ncard ≤ N + (A \ links T₁).ncard + (A \ links S₁).ncard := by
    have h1 : A ⊆ (links S₁ ∩ links T₁) ∪ ((A \ links T₁) ∪ (A \ links S₁)) := by
      intro l hl
      by_cases a1 : l ∈ links T₁ <;> by_cases a2 : l ∈ links S₁
      · exact Or.inl ⟨a2, a1⟩
      · exact Or.inr (Or.inr ⟨hl, a2⟩)
      · exact Or.inr (Or.inl ⟨hl, a1⟩)
      · exact Or.inr (Or.inr ⟨hl, a2⟩)
    have h2 := (Set.ncard_le_ncard h1 (fin _)).trans (ncu _ _)
    have h3 := ncu (A \ links T₁) (A \ links S₁)
    have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (links S₁) (links T₁) (fin _)
    have h5 := links_card q2
    omega
  -- how many joins there are
  have z1 : 2 * N ≤ 2 * E.ncard + 2 * F.ncard + (4 * L + 4) + E₀.card := by
    have h1 : (univ : Finset (End α)) ⊆ (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ) ∪ E₀ := by
      intro e _
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases a1 : e ∈ Pin ∪ Pout
      · by_cases a2 : e ∈ Qin ∪ Qout
        · exact Or.inr (mem_inter.2 ⟨a1, a2⟩)
        · rw [mem_union, not_or] at a2
          rcases hEQ.other e a2.1 a2.2 with ⟨f, h | h⟩ | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, h⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨f, h⟩)))
          · exact Or.inl (Or.inr h)
      · rw [mem_union, not_or] at a1
        rcases hEP.other e a1.1 a1.2 with ⟨f, h | h⟩ | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨f, h⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, h⟩)))
        · exact Or.inl (Or.inl (Or.inr h))
    have h2 := card_le_card h1
    rw [card_univ, Fintype.card_prod, Fintype.card_bool] at h2
    have h3 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E).card ≤ 2 * E.ncard := by
      convert touched_card E
    have h4 : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F).card ≤ 2 * F.ncard := by
      convert touched_card F
    have h5 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ)) E₀
    have h6 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP))
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ)
    have h7 := card_union_le ((univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F))
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP)
    have h8 := card_union_le (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E)
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F)
    omega
  have z2 : (E₀ \ Z).card ≤ 2 * (B * bQ.card) := by
    have h1 : E₀ \ Z ⊆ bQ.biUnion fun i => E₀.filter fun e => qop e = i := by
      intro e he
      obtain ⟨a1, a2⟩ := mem_sdiff.1 he
      by_cases a4 : qop e ∈ bQ
      · exact mem_biUnion.2 ⟨_, a4, mem_filter.2 ⟨a1, rfl⟩⟩
      · exact absurd (mem_filter.2 ⟨a1, a4⟩) a2
    have h2 := card_le_card h1
    have h4 := card_biUnion_le_card_mul bQ (fun i => E₀.filter fun e => qop e = i) (2 * B)
      fun i _ => hEQ.fiber (up hfQ).size E₀ hE₀Q i
    have e2 : bQ.card * (2 * B) = 2 * (B * bQ.card) := by ring
    omega
  have hZE : Z ⊆ E₀ := filter_subset _ _
  have z3 : Z.card + (E₀ \ Z).card = E₀.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hZE
  have z4 := cell_sums E₀ Z hZE cell sg
  have z5 : ∑ c, |∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e)| ≤ 2 * (ε₁ * N) + 2 * ((2 * L + 2 : ℕ) : ℚ) := by
    refine c3.trans ?_
    rw [sum_add_distrib]
    have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (m + 1)))) => SQ i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (0 : ℚ) ≤ ((2 * L + 2 : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  have z6 : (((m + 1) * ((j + 1) * 2) * (4 * 7 ^ g) : ℕ) : ℚ) ≤ ε₁ * N := by
    have := hn₃.le.trans hα3
    rw [div_le_iff₀ hε₁0] at this
    push_cast; linarith
  have hκ : Fintype.card (Fin (m + 1) × ZMod (j + 1) × Bool) * (4 * (4 + 3) ^ g) =
      (m + 1) * ((j + 1) * 2) * (4 * 7 ^ g) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin]
  rw [hκ] at j4
  -- everything together
  set errs := ∑ c, (((Z.filter fun e => cell e = c ∧ sg e = true).card : ℤ) -
      (Z.filter fun e => cell e = c ∧ sg e = false).card).natAbs
  have hεN : ε₁ * N * 50 = ε * N := by rw [hε₁]; ring
  qify at hF0 x1 x2 y1 y2 y3 hAc z1 z2 z3 j4 sumP sumQ gP gQ d2 d4 d6
  push_cast at z4 z5 z6 ⊢
  linarith

end Pancake.FT
