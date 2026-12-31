import PancakeBounds.BurntPhase
import PancakeBounds.BatchingProof

/-!
# Joining a plan in classes to a flexible plan

The first plan is any list of a bounded number of classes, whatever its history. The second plan works in every order, but its rows have a fixed
direction. Adapted from `joining_phases`. The second plan may make a few links (`F' \ F`) that the first plan does not keep.
-/

namespace Pancake.FT
open Pancake.Rows Finset
variable {α : Type}

set_option maxHeartbeats 4000000 in
/-- **Joining a plan in classes to a flexible plan.** The first plan is any list of at most `m` classes. The second plan works in every order, but
its rows have a fixed direction. `φ` gives the class in which a free end of the first plan lies; `Δ` bounds the sign defect of the second plan in these classes. -/
theorem joining_half (hBat : Batching) : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B₀ D m : ℕ) (ε : ℚ), 0 < ε → ∃ n₀ : ℕ,
    ∀ (α : Type) [Fintype α] [DecidableEq α], n₀ ≤ Fintype.card α →
    ∀ (P Q : Stack α) (GP GQ E F F' : Links α) (C opsQ : List (List (Row α))) (φ : End α → Fin (m + 1)) (L : ℕ) (Δ : ℚ),
      Full P → Full Q → GP ⊆ links P → GQ ⊆ links Q → (links P \ GP).ncard ≤ L → (links Q \ GQ).ncard ≤ L → Disjoint E F' →
      F ⊆ F' → F' ⊆ links P → (F' \ F).ncard ≤ L →
      IsPlan GP F E C → Classes GP C → C.length ≤ m → (∀ c ∈ C, ∀ r ∈ c, r.length ≤ B₀) →
      IsPlan GQ E F' opsQ → Flexible GQ opsQ B₀ D →
      (∀ i k r, RowAt C i k r → (∀ v, r.head? = some v → (φ v.1 : ℕ) = i) ∧ ∀ v, r.getLast? = some v → (φ v.2 : ℕ) = i) →
      (∀ e, (∀ r ∈ C.flatten, (∀ v, r.head? = some v → e ≠ v.1) ∧ ∀ v, r.getLast? = some v → e ≠ v.2) → φ e = Fin.last m) →
      ∑ i : Fin m, |(({e | φ e = i.castSucc ∧ ∃ r ∈ opsQ.flatten, ∃ v, r.getLast? = some v ∧ e = v.2}.ncard : ℚ) -
        {e | φ e = i.castSucc ∧ ∃ r ∈ opsQ.flatten, ∃ v, r.head? = some v ∧ e = v.1}.ncard)| ≤ Δ →
      ∃ k : ℕ, SReach k P Q ∧
        (k : ℚ) ≤ 2 * Fintype.card α - E.ncard - F.ncard + c * (L + 1) + c * Δ + ε * Fintype.card α := by
  classical
  refine ⟨80, by norm_num, ?_⟩
  intro B₀ D m ε hε
  set B := B₀ + 1 with hB
  set ε₁ : ℚ := ε / 50 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  obtain ⟨g, hg0, hside⟩ := side_eps hBat B (by omega) ε₁ hε₁0
  obtain ⟨j, n₁, hclk⟩ := phase_clock B D (m + 1) ε₁ hε₁0
  obtain ⟨n₂, hn₂⟩ := hside (j + 1)
  obtain ⟨n₂', hn₂'⟩ := hside m
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (((m + 1) * ((j + 1) * 2) * (4 * 7 ^ g) : ℚ) / ε₁)
  refine ⟨max n₁ (max n₂ (max n₃ n₂')), ?_⟩
  intro α _ _ hα P Q GP GQ E F F₁ C opsQ φ₀ L Δ hP hQ hGP hGQ hLP hLQ hEF₁ hFF hF₁P hF₁L hpP hC hCm hCB hpQ hfQ hφ₁ hφ₂ hΔ
  simp only [max_le_iff] at hα
  obtain ⟨hα1, hα2, hα3, hα5⟩ := hα
  have hα3 : (n₃ : ℚ) ≤ Fintype.card α := by exact_mod_cast hα3
  have hEF : Disjoint E F := hEF₁.mono_right hFF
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
  have φ₀eq : φ₀ = φ := by
    funext e
    by_cases he : e ∈ Pin ∨ e ∈ Pout
    · obtain ⟨i, r, h1, h2, h3, h4⟩ := hEP.row e he
      refine Fin.ext ?_
      rw [φeq e he, h2]
      rcases he with h | h
      · obtain ⟨v, h5, rfl⟩ := h3 h; exact (hφ₁ i _ r h1).1 v h5
      · obtain ⟨v, h5, rfl⟩ := h4 h; exact (hφ₁ i _ r h1).2 v h5
    · rw [show φ e = Fin.last m from dite_eq_right he]
      refine hφ₂ e fun r hr => ?_
      obtain ⟨v, w, h1, h2, h3, h4⟩ := hrows r hr
      constructor
      · rintro v' h5 rfl
        rw [h1, Option.some_inj] at h5; exact he (.inl (h5 ▸ h3))
      · rintro v' h5 rfl
        rw [h2, Option.some_inj] at h5; exact he (.inr (h5 ▸ h4))
  -- the second plan
  have up : ∀ {G : Links α} {ops}, Flexible G ops B₀ D → Flexible G ops B D := fun h =>
    ⟨fun o ho => (h.size o ho).trans (by omega), h.order, h.conflict⟩
  obtain ⟨Qin, Qout, qop, qk, KQ, IQ, hEQ, hKQ, hDQ, hIQ, hopQ, hSQ⟩ := side_data hQ hGQ hpQ (up hfQ)
  obtain ⟨Ain, Aout, aop, ak, hEA, hrowsQ⟩ := plan_ends_rows ⟨Q, hQ, hGQ⟩ hpQ
  have hsep := plan_sep hpQ
  have rowmem : ∀ e, e ∈ Qin ∨ e ∈ Qout → ∃ r ∈ opsQ.flatten, (e ∈ Qin → ∃ v, r.head? = some v ∧ e = v.1) ∧
      (e ∈ Qout → ∃ v, r.getLast? = some v ∧ e = v.2) := fun e he => by
    obtain ⟨i, r, h1, -, h3, h4⟩ := hEQ.row e he
    exact ⟨r, mem_ops.2 ⟨_, _, h1⟩, h3, h4⟩
  have cutG : ∀ r ∈ opsQ.flatten, ∀ v ∈ r, cut v ∈ GQ := fun r hr v hv => hsep.sub r hr (cut_mem hv)
  -- an end cannot be a first input and a last output
  have both : ∀ r ∈ opsQ.flatten, ∀ r' ∈ opsQ.flatten, ∀ v v', r.head? = some v → r'.getLast? = some v' → v.1 ≠ v'.2 := by
    intro r hr r' hr' v v' h1 h2 e
    have h3 := cut_eq_of_end mQ (cutG r hr v (headm h1)) (cutG r' hr' v' (lastm h2)) (e := v.1) (.inl rfl) (.inr e)
    have h4 := cut_ne ⟨Q, hQ, hGQ⟩ (cutG r' hr' v' (lastm h2))
    rcases Sym2.eq_iff.1 h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact h4 (h5.symm.trans e)
    · -- the same link, visited in both directions: only one visit has it
      obtain ⟨i, k, a1⟩ := mem_ops.1 hr
      obtain ⟨j, k', a2⟩ := mem_ops.1 hr'
      have a3 := rowAt_unique hpQ.once a1 a2 (headm h1) (lastm h2) h3
      obtain ⟨rfl, rfl⟩ := a3
      have a4 : r = r' := Option.some_inj.1 (a1.symm.trans a2)
      subst a4
      have a5 := List.inj_on_of_nodup_map (hsep.nd r hr) (headm h1) (lastm h2) h3
      subst a5
      exact h4 e
  have inIff : ∀ e, e ∈ Qin ↔ ∃ r ∈ opsQ.flatten, ∃ v, r.head? = some v ∧ e = v.1 := by
    intro e
    constructor
    · intro h; obtain ⟨r, h1, h2, -⟩ := rowmem e (.inl h); obtain ⟨v, h3, h4⟩ := h2 h; exact ⟨r, h1, v, h3, h4⟩
    · rintro ⟨r, hr, v, h1, rfl⟩
      obtain ⟨v₁, w, a1, a2, a3, a4⟩ := hrowsQ r hr
      rw [h1, Option.some_inj] at a1; subst a1
      by_contra h
      by_cases h' : v.1 ∈ Qout
      · obtain ⟨r', h5, -, h6⟩ := rowmem _ (.inr h')
        obtain ⟨v', h7, h8⟩ := h6 h'
        exact both r hr r' h5 v v' h1 h7 h8
      · rcases hEQ.other _ h h' with h5 | h5
        · exact hEA.free _ (.inl a3) h5
        · exact h5 ⟨v.2, cutG r hr v (headm h1)⟩
  have outIff : ∀ e, e ∈ Qout ↔ ∃ r ∈ opsQ.flatten, ∃ v, r.getLast? = some v ∧ e = v.2 := by
    intro e
    constructor
    · intro h; obtain ⟨r, h1, -, h2⟩ := rowmem e (.inr h); obtain ⟨v, h3, h4⟩ := h2 h; exact ⟨r, h1, v, h3, h4⟩
    · rintro ⟨r, hr, v, h1, rfl⟩
      obtain ⟨v₁, w, a1, a2, a3, a4⟩ := hrowsQ r hr
      rw [h1, Option.some_inj] at a2; subst a2
      by_contra h
      by_cases h' : v.2 ∈ Qin
      · obtain ⟨r', h5, h6, -⟩ := rowmem _ (.inl h')
        obtain ⟨v', h7, h8⟩ := h6 h'
        exact both r' h5 r hr v' v h7 h1 h8.symm
      · rcases hEQ.other _ h' h with h5 | h5
        · exact hEA.free _ (.inr a4) h5
        · exact h5 ⟨v.1, by rw [Sym2.eq_swap]; exact cutG r hr v (lastm h1)⟩
  have lP1 : (GP \ (F ∪ {l | ∃ r ∈ RP, l ∈ cuts r})).ncard ≤ 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _) |>.2]
    rw [Set.sdiff_eq_empty]
    intro l hl0
    by_cases hlF : l ∈ F
    · exact Or.inl hlF
    have hl : l ∈ GP \ F := ⟨hl0, hlF⟩
    obtain ⟨v, hv, rfl⟩ := (hpP.all l).1 ⟨hl.1, hl.2⟩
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
  have uF : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F₁ \ F).card ≤ 2 * L := by
    have : (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F₁ \ F).card ≤ 2 * (F₁ \ F).ncard := by
      convert touched_card (F₁ \ F)
    omega
  have wP : ((Pin ∪ Pout) \ E₀).card ≤ 4 * L + 2 := by
    refine ((card_le_card (t := (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ) ∪
      univ.filter fun e : End α => ∃ f, s(e, f) ∈ F₁ \ F) fun e he => ?_).trans (card_union_le _ _)).trans (by omega)
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    have h3 : e ∉ Qin ∪ Qout := fun h => h2 (mem_inter.2 ⟨h1, h⟩)
    rw [mem_union, not_or] at h3
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases hEQ.other e h3.1 h3.2 with ⟨f, hf | hf⟩ | h
    · by_cases hf' : s(e, f) ∈ F
      · exact absurd ⟨f, .inr hf'⟩ (hEP.free e (mem_union.1 h1))
      · exact .inr ⟨f, hf, hf'⟩
    · exact absurd ⟨f, .inl hf⟩ (hEP.free e (mem_union.1 h1))
    · exact .inl h
  have wQ : ((Qin ∪ Qout) \ E₀).card ≤ 2 * L + 2 := by
    refine (card_le_card fun e he => ?_).trans uP
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    have h3 : e ∉ Pin ∪ Pout := fun h => h2 (mem_inter.2 ⟨h, h1⟩)
    rw [mem_union, not_or] at h3
    refine mem_filter.2 ⟨mem_univ _, (hEP.other e h3.1 h3.2).resolve_left ?_⟩
    rintro ⟨f, hf⟩
    exact hEQ.free e (mem_union.1 h1) ⟨f, hf.symm.imp_left (hFF ·)⟩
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
  have SPt : ∑ i, |∑ e ∈ E₀.filter (fun e => φ e = i), sig (decide (e ∈ Pout))| ≤ ((4 * L + 2 : ℕ) : ℚ) := by
    refine (sum_le_sum fun i _ => SP i).trans ?_
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)]
    exact_mod_cast wP
  have SQ0 : ∑ e ∈ E₀.filter (fun e => φ e = Fin.last m), sig (decide (e ∈ Qout)) = 0 := by
    rw [filter_eq_empty_iff.2, sum_empty]
    intro e he h
    exact absurd (φlt e (mem_inter.1 he).1) (by rw [h]; simp)
  have SQ1 : ∀ i : Fin m, ∑ e ∈ E₀.filter (fun e => φ e = i.castSucc), sig (decide (e ∈ Qout)) =
      ({e | φ₀ e = i.castSucc ∧ ∃ r ∈ opsQ.flatten, ∃ v, r.getLast? = some v ∧ e = v.2}.ncard : ℚ) -
        {e | φ₀ e = i.castSucc ∧ ∃ r ∈ opsQ.flatten, ∃ v, r.head? = some v ∧ e = v.1}.ncard := by
    intro i
    have h1 : E₀.filter (fun e => φ e = i.castSucc) = (Qin ∪ Qout).filter fun e => φ e = i.castSucc := by
      ext e
      simp only [hE₀, mem_filter, mem_inter]
      refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
      by_contra h2
      have := φlast e h2
      rw [h.2] at this; have h3 := i.2; simp at this; omega
    rw [h1, filter_union, sum_union (disjoint_filter_filter hEQ.disj)]
    rw [sum_congr rfl (g := fun _ => (-1 : ℚ)) fun e he => by
      simp [sig, Finset.disjoint_left.1 hEQ.disj (mem_filter.1 he).1]]
    rw [sum_congr (s₁ := Qout.filter fun e => φ e = i.castSucc) rfl (g := fun _ => (1 : ℚ)) fun e he => by
      simp [sig, (mem_filter.1 he).1]]
    have e1 : {e | φ₀ e = i.castSucc ∧ ∃ r ∈ opsQ.flatten, ∃ v, r.getLast? = some v ∧ e = v.2} =
        ((Qout.filter fun e => φ e = i.castSucc : Finset (End α)) : Set (End α)) := by
      ext e; rw [φ₀eq]; simp only [Set.mem_ofPred_eq, coe_filter, outIff e]; tauto
    have e2 : {e | φ₀ e = i.castSucc ∧ ∃ r ∈ opsQ.flatten, ∃ v, r.head? = some v ∧ e = v.1} =
        ((Qin.filter fun e => φ e = i.castSucc : Finset (End α)) : Set (End α)) := by
      ext e; rw [φ₀eq]; simp only [Set.mem_ofPred_eq, coe_filter, inIff e]; tauto
    rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, sum_const, sum_const]
    simp only [nsmul_eq_mul, mul_neg, mul_one]; ring
  have SQt : ∑ i, |∑ e ∈ E₀.filter (fun e => φ e = i), sig (decide (e ∈ Qout))| ≤ Δ := by
    rw [Fin.sum_univ_castSucc, SQ0, abs_zero, add_zero]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => by rw [SQ1 i])) hΔ
  obtain ⟨tQ, c2, c3⟩ := hclk (Fintype.card α) hα1 E₀ φ qop qk KQ IQ
    (fun e => decide (e ∈ Pout)) (fun e => decide (e ∈ Qout)) hKQ
    (fun i => hDQ i _ (filter_subset _ _) fun j hj => (mem_filter' hj).2) hIQ
    (fun e he => hopQ e (hE₀Q e he)) (hEQ.fiber (up hfQ).size E₀ hE₀Q)
  obtain ⟨RQ, clQ, sQ, rQ, eQ, lQ1, lQ2⟩ := hSQ j tQ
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
  have hFΛ : ∀ l ∈ F₁, l ∈ Λ := fun l hl => Or.inl (hF₁P hl)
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
    have hlΛ : l ∈ Λ := hl.elim (hEΛ l) (fun h => hFΛ l (hFF h))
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
        (F₁ \ {l | ∃ r ∈ RQ, l ∈ contacts r}) := by
      rintro l ⟨(a1 | a1) | a1, a2⟩
      · exact Or.inl ⟨Or.inl (Or.inl a1), a2⟩
      · by_cases a3 : l ∈ {l | ∃ r ∈ RQ, l ∈ contacts r}
        · exact Or.inl ⟨Or.inl (Or.inr a3), a2⟩
        · exact Or.inr ⟨hFF a1, a3⟩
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
  have z1 : 2 * N ≤ 2 * E.ncard + 2 * F.ncard + (6 * L + 4) + E₀.card := by
    have h1 : (univ : Finset (End α)) ⊆ (univ.filter fun e : End α => ∃ f, s(e, f) ∈ E) ∪
        (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GP) ∪
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ) ∪ (E₀ ∪ univ.filter fun e : End α => ∃ f, s(e, f) ∈ F₁ \ F) := by
      intro e _
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases a1 : e ∈ Pin ∪ Pout
      · by_cases a2 : e ∈ Qin ∪ Qout
        · exact Or.inr (Or.inl (mem_inter.2 ⟨a1, a2⟩))
        · rw [mem_union, not_or] at a2
          rcases hEQ.other e a2.1 a2.2 with ⟨f, h | h⟩ | h
          · by_cases h' : s(e, f) ∈ F
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, h'⟩)))
            · exact Or.inr (Or.inr ⟨f, h, h'⟩)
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
        (univ.filter fun e : End α => ¬ ∃ f, s(e, f) ∈ GQ))
        (E₀ ∪ univ.filter fun e : End α => ∃ f, s(e, f) ∈ F₁ \ F)
    have h9 := card_union_le E₀ (univ.filter fun e : End α => ∃ f, s(e, f) ∈ F₁ \ F)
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
  have z5 : ∑ c, |∑ e ∈ E₀.filter (fun e => cell e = c), sig (sg e)| ≤ ε₁ * N + ((4 * L + 2 : ℕ) : ℚ) + Δ := by
    refine c3.trans ?_
    rw [sum_add_distrib]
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
  have hΔ0 : 0 ≤ Δ := (sum_nonneg fun _ _ => abs_nonneg _).trans hΔ
  qify at x1 x2 y1 y2 y3 hAc z1 z2 z3 j4 sumP sumQ gP gQ d2 d4 d6
  push_cast at z4 z5 z6 ⊢
  linarith

end Pancake.FT
