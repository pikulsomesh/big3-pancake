import PancakeBounds.Pattern
import PancakeBounds.PlanWorks
import PancakeBounds.JoinPlan
import PancakeBounds.JoinStacks

/-!
# A plan for a contracted line gives a plan for the line itself

`arrangement`: the converse of `works_of_arrangement`. So whether a row works depends only on which ends at its cuts lie
on one piece. `Contract.plan`: if blocks of pancakes are contracted to shorter ones, a plan that only cuts beside the
blocks gives a plan for the long blocks.
-/

namespace Pancake.FT
open Pancake.Rows
variable {α : Type}

/-- **A row that works has a good order of its cuts.** -/
theorem arrangement [DecidableEq α] {G : Links α} {r : Row α} (hn : (r.map cut).Nodup) (h : Works G r) :
    ∃ L, Run (List.finRange r.length) L ∧ ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 →
      SamePiece (G \ cuts r) (slot r x).1 (slot r y).1 → Rows.Facing L x y := by
  classical
  obtain ⟨hc, T, T', hT, hG, hrun⟩ := h
  let vis : Fin r.length → Visit α := fun i => r[i]
  let vs := List.finRange r.length
  have hRv : r = vs.map vis := (List.ext_getElem (by simp [vs]) (by simp [vs, vis]))
  have hvG : ∀ v, cut (vis v) ∈ G := fun v => hc ⟨_, List.getElem_mem v.2, rfl⟩
  have hn' : (vs.map fun v => cut (vis v)).Nodup := by
    have : (vs.map fun v => cut (vis v)) = r.map cut := by
      have := congrArg (List.map cut) hRv
      rw [List.map_map] at this; exact this.symm
    rw [this]; exact hn
  have hL : Run vs (cl vis vs T) := run_cl (by rw [← hRv]; exact hrun) hT.1 hn' fun v _ => hG (hvG v)
  refine ⟨cl vis vs T, hL, ?_⟩
  -- the number of cuts above a pancake
  let c : α → ℕ := fun a => (cl vis vs (T.take ((T.map Prod.fst).idxOf a + 1))).length
  have hcA : ∀ (A : Stack α) (u : End α) (B : Stack α), T = A ++ u :: B → c u.1 = (cl vis vs (A ++ [u])).length := by
    intro A u B h
    have h1 : u.1 ∉ A.map Prod.fst := by
      have := hT.1
      rw [h, List.map_append, List.map_cons, List.nodup_append'] at this
      exact fun h2 => this.2.2 h2 (by simp)
    have h2 : (T.map Prod.fst).idxOf u.1 = A.length := by
      rw [h, List.map_append, List.idxOf_append_of_notMem h1]; simp
    have h3 : T.take (A.length + 1) = A ++ [u] := by
      rw [h, show A ++ u :: B = (A ++ [u]) ++ B by simp]
      exact List.take_left' (by simp)
    simp only [c]
    rw [h2, h3]
  have hcc : ∀ {a b : α}, SamePiece (G \ cuts r) a b → c a = c b := by
    refine fun h => h.const c fun e f h => ?_
    obtain ⟨A, x, y, B, h1, h2⟩ := facing_of_link (hG h.1)
    have h3 : s(lower x, y) = s(e, f) := by
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have h4 : bdl vis vs x y = [] := bdl_nil fun v _ h5 =>
      h.2 ⟨vis v, List.getElem_mem v.2, by rw [h5, h3]⟩
    have h5 : c x.1 = c y.1 := by
      rw [hcA A x (y :: B) h1, hcA (A ++ [x]) y B (by rw [h1]; simp),
        show A ++ [x] ++ [y] = A ++ x :: y :: [] by simp, cl_append, h4]
      simp [cl]
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h5
    · exact h5.symm
  -- the place of every cut
  have hpl : ∀ i : Fin r.length, ∃ L1 b L2, cl vis vs T = L1 ++ (i, b) :: L2 ∧
      c (slot r (i, b)).1 = L1.length ∧ c (slot r (i, !b)).1 = L1.length + 1 := by
    intro i
    obtain ⟨A, x, y, B, h1, h2⟩ := facing_of_link (e := (vis i).1) (f := (vis i).2) (hG (hvG i))
    have hcx := hcA A x (y :: B) h1
    have hcy := hcA (A ++ [x]) y B (by rw [h1]; simp)
    rw [show A ++ [x] ++ [y] = A ++ x :: y :: [] by simp, cl_append] at hcy
    have hxy : lower x ≠ y := by
      intro e
      have : x.1 = y.1 := congrArg (·.1) e
      have h3 := hT.1
      rw [h1] at h3
      simp [this, List.nodup_append'] at h3
    have huniq : ∀ w ∈ vs, cut (vis w) = cut (vis i) → w = i := fun w hw h2 =>
      List.inj_on_of_nodup_map hn' hw (List.mem_finRange i) h2
    have hfil : ∀ u : Visit α, vis i = u → vs.filter (fun w => vis w = u) = [i] := by
      intro u e
      have h2 : i ∈ vs.filter (fun w => vis w = u) := List.mem_filter.2 ⟨List.mem_finRange i, by simpa using e⟩
      have h3 : (vs.filter fun w => vis w = u).Nodup := (List.nodup_finRange _).filter _
      have h4 : ∀ w ∈ vs.filter (fun w => vis w = u), w = i := fun w hw => by
        have hw := List.mem_filter.1 hw
        exact huniq w hw.1 (by rw [show vis w = u by simpa using hw.2, e])
      generalize vs.filter (fun w => vis w = u) = L at h2 h3 h4
      match L with
      | [] => simp at h2
      | [a] => rw [h4 a (by simp)]
      | a :: b :: L =>
        exact absurd ((h4 a (by simp)).trans (h4 b (by simp)).symm) fun e => by simp [e] at h3
    have hnil : ∀ u : Visit α, vis i ≠ u → cut u = cut (vis i) → vs.filter (fun w => vis w = u) = [] := by
      intro u hu hcu
      rw [List.filter_eq_nil_iff]
      intro w hw h2
      have h2 : vis w = u := by simpa using h2
      exact hu (by rw [← huniq w hw (by rw [h2]; exact hcu)]; exact h2)
    have hT1 : cl vis vs T = cl vis vs (A ++ [x]) ++ (bdl vis vs x y ++ cl vis vs (y :: B)) := by
      rw [h1, cl_append]
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · -- the input lies above
      have h5 : vis i = (lower x, y) := Prod.ext h3.symm h4.symm
      have h6 : bdl vis vs x y = [(i, false)] := by
        rw [bdl, hfil _ h5, hnil (y, lower x) (by rw [h5]; intro e; exact hxy (congrArg Prod.fst e))
          (by rw [h5]; exact Sym2.eq_swap)]; rfl
      rw [h6] at hT1 hcy
      refine ⟨cl vis vs (A ++ [x]), false, cl vis vs (y :: B), by rw [hT1]; rfl, ?_, ?_⟩
      · rw [← hcx]
        show c (vis i).1.1 = _
        rw [h5]; rfl
      · rw [show (!false) = true from rfl]
        have : c y.1 = (cl vis vs (A ++ [x])).length + 1 := by rw [hcy]; simp [cl]
        rw [← this]
        show c (vis i).2.1 = _
        rw [h5]
    · have h5 : vis i = (y, lower x) := Prod.ext h4.symm h3.symm
      have h6 : bdl vis vs x y = [(i, true)] := by
        rw [bdl, hfil _ h5, hnil (lower x, y) (by rw [h5]; intro e; exact hxy (congrArg Prod.fst e).symm)
          (by rw [h5]; exact Sym2.eq_swap)]; rfl
      rw [h6] at hT1 hcy
      refine ⟨cl vis vs (A ++ [x]), true, cl vis vs (y :: B), by rw [hT1]; rfl, ?_, ?_⟩
      · rw [← hcx]
        show c (vis i).2.1 = _
        rw [h5]; rfl
      · rw [show (!true) = false from rfl]
        have : c y.1 = (cl vis vs (A ++ [x])).length + 1 := by rw [hcy]; simp [cl]
        rw [← this]
        show c (vis i).1.1 = _
        rw [h5]
  rintro ⟨i, bi⟩ ⟨j, bj⟩ hij h
  have hij : i ≠ j := hij
  have hc1 := hcc h
  obtain ⟨L1, b, L2, e1, e2, e3⟩ := hpl i
  obtain ⟨M1, b', M2, f1, f2, f3⟩ := hpl j
  have h1 : L1.length ≠ M1.length := by
    intro h2
    have := (List.append_inj (e1.symm.trans f1) h2).2
    simp only [List.cons.injEq, Prod.mk.injEq] at this
    exact hij this.1.1
  have hfc : ∀ (L1 L2 M1 M2 : List (Cut (Fin r.length))) (ci cj : Cut (Fin r.length)),
      cl vis vs T = L1 ++ ci :: L2 → cl vis vs T = M1 ++ cj :: M2 → L1.length + 1 = M1.length →
        Rows.Facing (cl vis vs T) (Rows.lower ci) (Rows.upper cj) := by
    intro L1 L2 M1 M2 ci cj e f h2
    have h3 : (L1 ++ [ci]) ++ L2 = M1 ++ cj :: M2 := by rw [← f, e]; simp
    obtain ⟨h4, h5⟩ := List.append_inj h3 (by simpa using h2)
    exact ⟨L1, ci, cj, M2, by rw [e, h5], Or.inl ⟨rfl, rfl⟩⟩
  by_cases hi : bi = b
  · subst hi
    by_cases hj : bj = b'
    · subst hj; exact absurd (by omega) h1
    · obtain rfl : bj = !b' := by cases bj <;> cases b' <;> simp_all
      have := hfc M1 M2 L1 L2 (j, b') (i, bi) f1 e1 (by omega)
      exact this.symm
  · obtain rfl : bi = !b := by cases bi <;> cases b <;> simp_all
    by_cases hj : bj = b'
    · subst hj
      exact hfc L1 L2 M1 M2 (i, b) (j, bj) e1 f1 (by omega)
    · obtain rfl : bj = !b' := by cases bj <;> cases b' <;> simp_all
      exact absurd (by omega) h1

/-! ### Contracting blocks -/

variable {κ : Type}

theorem cut_mem_cuts' (r : Row α) (i : Fin r.length) : cut r[i] ∈ cuts r := ⟨_, List.getElem_mem _, rfl⟩

/-- rename the ends in a row -/
def up (ψ : End κ → End α) (r : Row κ) : Row α := r.map (Prod.map ψ ψ)

theorem up_cuts (ψ : End κ → End α) (r : Row κ) : cuts (up ψ r) = Sym2.map ψ '' cuts r := by
  ext l; constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact ⟨cut u, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem hu, rfl⟩

theorem up_contacts (ψ : End κ → End α) : ∀ r : Row κ, contacts (up ψ r) = (contacts r).map (Sym2.map ψ)
  | [] => rfl
  | [_] => rfl
  | v :: w :: r => by
    have := up_contacts ψ (w :: r)
    simp only [up, List.map_cons, contacts] at this ⊢
    rw [this]; rfl

theorem up_map_cut (ψ : End κ → End α) (r : Row κ) : (up ψ r).map cut = (r.map cut).map (Sym2.map ψ) := by
  simp only [up, List.map_map]; rfl

theorem SamePiece.map' {G : Links α} {H : Links κ} (φ : α → κ)
    (h : ∀ e f : End α, s(e, f) ∈ G → SamePiece H (φ e.1) (φ f.1)) {a b : α} (g : SamePiece G a b) :
    SamePiece H (φ a) (φ b) := by
  induction g with
  | rel a b h1 => obtain ⟨s, t, h1⟩ := h1; exact h _ _ h1
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ h1 h2 => exact .trans _ _ _ h1 h2

/-- The links `G'` between contracted pancakes, of which the links `F'` are never cut, and the links `G` between the
pancakes, of which the links `J` are never cut. The ends in `U`, which lie at the cuts, have the names `ψ` in `G`, and
`π a` lies in the block to which `a` is contracted. -/
structure Contract (G' F' : Links κ) (G J : Links α) (U : Set (End κ)) (ψ : End κ → End α) (π : α → κ) : Prop where
  real : ∃ T, Full T ∧ Realizes T G
  sub : F' ⊆ G'
  inj : ∀ e ∈ U, ∀ f ∈ U, ψ e = ψ f → e = f
  used : ∀ l ∈ G' \ F', ∀ e ∈ l, e ∈ U
  eq : G = J ∪ Sym2.map ψ '' (G' \ F')
  free : ∀ l ∈ J, ∀ e ∈ U, ψ e ∉ l
  piJ : ∀ e f, s(e, f) ∈ J → SamePiece F' (π e.1) (π f.1)
  piU : ∀ e ∈ U, SamePiece F' (π (ψ e).1) e.1

namespace Contract
variable {G' F' : Links κ} {G J : Links α} {U : Set (End κ)} {ψ : End κ → End α} {π : α → κ}

/-- the same for a later state -/
theorem inj2 (h : Contract G' F' G J U ψ π) {l l' : Sym2 (End κ)} (hl : ∀ e ∈ l, e ∈ U) (hl' : ∀ e ∈ l', e ∈ U)
    (e : Sym2.map ψ l = Sym2.map ψ l') : l = l' := by
  induction l using Sym2.ind with | _ a b
  induction l' using Sym2.ind with | _ c d
  rw [Sym2.map_mk, Sym2.map_mk] at e
  have ha := hl a (by simp)
  have hb := hl b (by simp)
  have hc := hl' c (by simp)
  have hd := hl' d (by simp)
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [h.inj _ ha _ hc e1, h.inj _ hb _ hd e2]
  · rw [h.inj _ ha _ hd e1, h.inj _ hb _ hc e2]; exact Sym2.eq_swap

theorem not_J (h : Contract G' F' G J U ψ π) {l : Sym2 (End κ)} (hl : ∀ e ∈ l, e ∈ U) : Sym2.map ψ l ∉ J := by
  induction l using Sym2.ind with | _ a b
  exact fun h1 => h.free _ h1 a (hl a (by simp)) (by simp)

/-- **One row.** -/
theorem step [DecidableEq κ] [DecidableEq α] (h : Contract G' F' G J U ψ π) {r : Row κ} (hw : Works G' r) (hn : (r.map cut).Nodup)
    (hF : ∀ l ∈ cuts r, l ∉ F') : Works G (up ψ r) ∧ Contract (perform G' r) F' (perform G (up ψ r)) J U ψ π := by
  have hM : IsMatching G' := by
    obtain ⟨_, T, _, hT, hG, _⟩ := hw
    exact matching_of_realizes hT hG
  have hcU : ∀ l ∈ cuts r, ∀ e ∈ l, e ∈ U := fun l hl => h.used l ⟨hw.1 hl, hF l hl⟩
  have hcon : ∀ l ∈ contacts r, (∀ e ∈ l, e ∈ U) ∧ l ∉ F' := by
    intro l hl
    obtain ⟨A, u, v, B, e1, rfl⟩ := mem_contacts_iff.1 hl
    have hu : cut u ∈ cuts r := ⟨u, by rw [e1]; simp, rfl⟩
    have hv : cut v ∈ cuts r := ⟨v, by rw [e1]; simp, rfl⟩
    refine ⟨fun e he => ?_, fun h1 => ?_⟩
    · rcases Sym2.mem_iff.1 he with rfl | rfl
      · exact hcU _ hu _ (by simp [cut])
      · exact hcU _ hv _ (by simp [cut])
    · have h2 : s(u.2, u.1) ∈ G' := by rw [Sym2.eq_swap]; exact hw.1 hu
      have h3 := hM.1 _ _ _ (h.sub h1) h2
      rw [h3, Sym2.eq_swap] at h1
      exact hF _ hu h1
  obtain ⟨L, hL, hf⟩ := arrangement hn hw
  obtain ⟨T, hT, hG⟩ := h.real
  have hrow : row (fun x => ψ (slot r x)) (List.finRange r.length) = up ψ r := by
    conv_rhs => rw [← row_slot r]
    simp only [up, row, List.map_map]; rfl
  have hcs : cuts (up ψ r) ⊆ G := by
    rw [up_cuts, h.eq]
    rintro _ ⟨l, hl, rfl⟩
    exact Or.inr ⟨l, ⟨hw.1 hl, hF l hl⟩, rfl⟩
  have hn' : ((up ψ r).map cut).Nodup := by
    rw [up_map_cut]
    refine List.Nodup.map_on (fun l hl l' hl' e => ?_) hn
    have hl : l ∈ cuts r := by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl; exact ⟨v, hv, rfl⟩
    have hl' : l' ∈ cuts r := by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl'; exact ⟨v, hv, rfl⟩
    exact h.inj2 (hcU l hl) (hcU l' hl') e
  have hsU : ∀ x, slot r x ∈ U := fun x =>
    hcU _ (cut_mem_cuts' r x.1) _ (by rcases x with ⟨i, b⟩; cases b <;> simp [slot, cut])
  have hF' : F' ⊆ G' \ cuts r := fun l hl => ⟨h.sub hl, fun h1 => hF l h1 hl⟩
  have hwk : Works G (up ψ r) := by
    have := works_named hT hG (fun x => ψ (slot r x)) (vs := List.finRange r.length) (fun i => List.mem_finRange i)
    rw [hrow] at this
    refine this hcs hn' L hL fun x y hxy hp => hf x y hxy ?_
    have h1 : SamePiece (G' \ cuts r) (π (ψ (slot r x)).1) (π (ψ (slot r y)).1) := by
      refine hp.map' π fun e f hef => ?_
      have h2 := hef.1
      rw [h.eq] at h2
      rcases h2 with h2 | ⟨l, hl, h2⟩
      · exact (h.piJ e f h2).mono_links hF'
      · have h3 : l ∉ cuts r := fun h3 => hef.2 (by rw [up_cuts, ← h2]; exact ⟨l, h3, rfl⟩)
        have h4 := h.used l hl
        induction l using Sym2.ind with | _ a b
        have h5 : SamePiece (G' \ cuts r) (π (ψ a).1) (π (ψ b).1) :=
          (((h.piU a (h4 a (by simp))).mono_links hF').trans _ _ _ (.rel _ _ ⟨a.2, b.2, hl.1, h3⟩)).trans _ _ _
            (((h.piU b (h4 b (by simp))).mono_links hF').symm)
        rw [Sym2.map_mk] at h2
        rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h5
        · exact h5.symm
    exact ((((h.piU _ (hsU x)).mono_links hF').symm).trans _ _ _ h1).trans _ _ _ ((h.piU _ (hsU y)).mono_links hF')
  refine ⟨hwk, ?_, fun l hl => Or.inl (hF' hl), h.inj, ?_, ?_, h.free, h.piJ, h.piU⟩
  · obtain ⟨hc, S, S', h3, h4, h5⟩ := hwk
    exact ⟨S', run_full h5 h3, run_realizes h5 h3.1 hn' hc h4⟩
  · rintro l ⟨h1 | h1, h2⟩
    · exact h.used l ⟨h1.1, h2⟩
    · exact (hcon l h1).1
  · ext l
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · rw [h.eq] at h1
        rcases h1 with h1 | ⟨l', hl', rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨l', ⟨Or.inl ⟨hl'.1, fun h3 => h2 (by rw [up_cuts]; exact ⟨l', h3, rfl⟩)⟩, hl'.2⟩, rfl⟩
      · rw [Set.mem_ofPred_eq, up_contacts] at h1
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h1
        exact Or.inr ⟨l', ⟨Or.inr hl', (hcon l' hl').2⟩, rfl⟩
    · rintro (h1 | ⟨l', ⟨h1 | h1, h2⟩, rfl⟩)
      · refine Or.inl ⟨by rw [h.eq]; exact Or.inl h1, fun h2 => ?_⟩
        rw [up_cuts] at h2
        obtain ⟨l', hl', rfl⟩ := h2
        exact h.not_J (hcU l' hl') h1
      · refine Or.inl ⟨by rw [h.eq]; exact Or.inr ⟨l', ⟨h1.1, h2⟩, rfl⟩, fun h3 => ?_⟩
        rw [up_cuts] at h3
        obtain ⟨l₁, h4, h5⟩ := h3
        exact h1.2 (by rw [← h.inj2 (hcU l₁ h4) (h.used l' ⟨h1.1, h2⟩) h5]; exact h4)
      · refine Or.inr ?_
        rw [Set.mem_ofPred_eq, up_contacts]
        exact List.mem_map_of_mem h1

/-- **Many rows.** -/
theorem all [DecidableEq κ] [DecidableEq α] : ∀ (rs : List (Row κ)) {G' : Links κ} {G : Links α}, Contract G' F' G J U ψ π →
    WorkAll G' rs → (∀ r ∈ rs, (r.map cut).Nodup) → (∀ r ∈ rs, ∀ l ∈ cuts r, l ∉ F') →
      WorkAll G (rs.map (up ψ)) ∧ Contract (performAll G' rs) F' (performAll G (rs.map (up ψ))) J U ψ π
  | [], _, _, h, _, _, _ => ⟨trivial, h⟩
  | r :: rs, G', G, h, hw, hn, hF => by
    obtain ⟨h1, h2⟩ := h.step hw.1 (hn r (by simp)) (hF r (by simp))
    obtain ⟨h3, h4⟩ := all rs h2 hw.2 (fun r' hr' => hn r' (by simp [hr'])) (fun r' hr' => hF r' (by simp [hr']))
    exact ⟨⟨h1, h3⟩, h4⟩

end Contract

end Pancake.FT
