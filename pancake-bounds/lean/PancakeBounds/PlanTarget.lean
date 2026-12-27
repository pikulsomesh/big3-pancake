import PancakeBounds.PlanInsert
import PancakeBounds.PlanCore

/-!
# The target plan

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200), Section 4. `closed_rows` adds the tree vertices to the
rows of `core_rows` one at a time; `Dir` gives every row its direction; `target_plan` puts the operations together. The
map `run` follows the arrows of finished operations: it shows that they do not matter for the others.
-/

namespace Pancake.FT
open Pancake.Rows

/-! ### One operation -/

section one
variable {t K : ℕ}

theorem sw_ne (c : Ct t) : (sw c).1.2 ≠ 0 := by
  obtain ⟨i, _ | _⟩ := c <;> simp [sw]
theorem sw_ne_sx (c c' : Ct t) : sw c ≠ sx c' := fun h => sw_ne c (by rw [h]; rfl)
theorem sx_inj {c c' : Ct t} (h : sx c = sx c') : c = c' := by
  simp only [sx, Prod.mk.injEq, and_true] at h; exact Prod.ext h.1 h.2
theorem sw_inj {c c' : Ct t} (hc : (c.1 : ℕ) ≠ 0) (hc' : (c'.1 : ℕ) ≠ 0) (h : sw c = sw c') : c = c' := by
  obtain ⟨i, b⟩ := c; obtain ⟨j, b'⟩ := c'
  cases b <;> cases b' <;> simp [sw, Fin.ext_iff] at h hc hc' ⊢ <;> omega
theorem cutL_inj {c c' : Ct t} (h : cutL c = cutL c') : c = c' := by
  rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
  · exact sx_inj h
  · exact absurd h (sw_ne_sx _ _)

theorem Good.mono {α : Type} {G : Links α} {p p' : Set (Sym2 (End α) × Sym2 (End α))} (h : p ⊆ p')
    {rs : List (Row α)} (hg : Good G p rs) : Good G p' rs := by
  intro rs₁ r rs₂ e
  obtain ⟨h1, h2⟩ := hg rs₁ r rs₂ e
  exact ⟨h1, fun a b hab => (h2 a b hab).imp id fun ⟨q, hq, h3⟩ => ⟨q, h hq, h3⟩⟩

namespace TargetData
variable (d : TargetData t K)

theorem pos_of {c : Ct t} (h : c ∈ d.cutsIn ∨ c ∈ d.glue) : (c.1 : ℕ) ≠ 0 := fun e =>
  d.inside c h (by rw [e, Nat.zero_mod])
theorem cut_mem_G {c : Ct t} (h : c ∈ d.cutsIn) : cutL c ∈ d.G := .inl ⟨c, .inl h, rfl⟩

/-- the places on the line -/
def linePos (t : ℕ) : Lt t ≃ Fin (t * 3) := finProdFinEquiv

theorem G_line : Realizes (lineStack (linePos t) fun _ => false) d.G := by
  rintro l (⟨⟨i, _ | _⟩, hc, rfl⟩ | ⟨i, -, rfl⟩) <;> rw [mem_links_lineStack]
  · have := d.pos_of hc
    refine ⟨_, (i, 0), ?_, rfl⟩
    simp [linePos] at this ⊢; omega
  · exact ⟨(i, 0), (i, 1), by simp [linePos]; omega, Sym2.eq_swap⟩
  · exact ⟨(i, 1), (i, 2), by simp [linePos]; omega, rfl⟩
theorem G_matching : Matching d.G := matching_of_realizes (lineStack_full _ _) d.G_line

/-- in a finite set without cycles some arrow leads out of the set -/
theorem exists_leaf (S : Finset (Fin t)) (hS : S.Nonempty) (h : ∀ v ∈ S, d.Tree v) :
    ∃ v ∈ S, ∀ j, d.Nxt v j → j ∉ S := by
  by_contra! hno
  let r : S → S → Prop := fun a b => Relation.TransGen d.Nxt b.1 a.1
  have : IsTrans S r := ⟨fun a b c h1 h2 => h2.trans h1⟩
  have : Std.Irrefl r := ⟨fun a h1 => (h _ a.2).2 h1⟩
  obtain ⟨v, hv⟩ := hS
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ ⟨⟨v, hv⟩, trivial⟩
  obtain ⟨j, hj, hjS⟩ := hno m m.2
  exact hm ⟨j, hjS⟩ trivial (.single hj)

/-- everything in `U` is done, except for the tree vertices `S` -/
structure Handled (U S : Set (Fin t)) (ch : Fin t → Bool) (rs : List (Row (Lt t))) : Prop where
  ch_eq : ∀ i, d.tg i = none → ch i = d.ch₀ i
  proper : Proper d.G rs
  good : Good d.G (pairsOf S) rs
  tight : Tight d.G rs
  cuts : allCuts rs = {l | ∃ c ∈ d.cutsIn, c.1 ∈ U ∧ c.1 ∉ S ∧ l = cutL c}
  contacts : allContacts rs = {l | ∃ k τ, k ∈ U ∧ k ∉ S ∧ d.tg k = some τ ∧ l = arrow ch k τ}

variable {d}

theorem arrow_congr {ch ch' : Fin t → Bool} {k : Fin t} {τ : Tg t} (h : ch k = ch' k)
    (h' : ch τ.owner = ch' τ.owner) : arrow ch k τ = arrow ch' k τ := by
  cases τ <;> simp_all [arrow, tslot, Tg.owner]

/-- one tree vertex `v` more, whose arrow leads to a vertex that is done -/
theorem Handled.step {U S : Set (Fin t)} (hU : d.Closed U) {ch rs} (h : d.Handled U S ch rs)
    (hcl : ∀ k ∈ U, k ∉ S → ∀ j, d.Nxt k j → j ∉ S) {v : Fin t} (hv : v ∈ S) (hvU : v ∈ U) (hT : d.Tree v)
    (hvS : ∀ j, d.Nxt v j → j ∉ S) : ∃ ch' rs', d.Handled U (S \ {v}) ch' rs' := by
  classical
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 hT.1
  have ho : τ.owner ∉ S := hvS _ ⟨τ, hτ, rfl⟩
  have hoU : τ.owner ∈ U := (hU.arrow v τ hτ).1 hvU
  have hov : τ.owner ≠ v := fun e => ho (e ▸ hv)
  have hne : ∀ k τ', k ∈ U → k ∉ S → d.tg k = some τ' → k ≠ v ∧ τ'.owner ≠ v := fun k τ' h1 h2 h3 =>
    ⟨fun e => h2 (e ▸ hv), fun e => hcl k h1 h2 _ ⟨τ', h3, rfl⟩ (e ▸ hv)⟩
  have hnot : ∀ b, cutL (v, b) ∉ allCuts rs := by
    intro b hb
    rw [h.cuts] at hb
    obtain ⟨c, -, -, h2, e⟩ := hb
    exact h2 (cutL_inj e ▸ hv)
  have hcutx : ∀ j, τ = .x j → (j, !ch j) ∈ d.cutsIn := by
    rintro j rfl
    by_cases hj : d.tg j = none
    · rw [h.ch_eq j hj]; exact d.tg_x _ _ hτ hj
    · exact d.both j hj _
  obtain ⟨b, rs', h1, h2, h2', h3, h4⟩ := insert_leaf (G := d.G) (X := (v, 0)) (l := sw (v, false))
    (r₀ := sw (v, true)) (e := tslot ch τ) d.G_matching h.proper h.good h.tight
    (fun e => sw_ne (v, false) (by rw [e])) (fun e => sw_ne (v, true) (by rw [e]))
    (d.cut_mem_G (d.both v hT.1 false)) (d.cut_mem_G (d.both v hT.1 true)) (hnot false) (hnot true)
    (by
      intro b f hf
      rw [h.contacts] at hf
      obtain ⟨k, τ', h1, h2, h3, e⟩ := hf
      obtain ⟨h4, h5⟩ := hne k τ' h1 h2 h3
      rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩
      · exact h4 (congrArg (fun z => z.1.1) e).symm
      · cases τ' with
        | w c => exact sw_ne c (by rw [show sw c = _ from e.symm])
        | x j => exact h5 (congrArg (fun z => z.1.1) e).symm)
    (by
      rw [h.cuts]
      cases τ with
      | w c => exact ⟨sx c, c, d.tg_w _ _ hτ, hoU, ho, rfl⟩
      | x j => exact ⟨sw (j, !ch j), _, hcutx j rfl, hoU, ho, Sym2.eq_swap⟩)
    (by
      intro f hf
      rw [h.contacts] at hf
      obtain ⟨k, τ', h1, h2, h3, e⟩ := hf
      have h4 := (hne k τ' h1 h2 h3).1
      suffices τ = τ' from h4 (d.inj _ _ _ h3 (this ▸ hτ))
      rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩
      · cases τ with
        | w c => exact absurd e (sw_ne_sx _ _)
        | x j =>
          have := sx_inj e
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, h5⟩ := this
          simp at h5
      · cases τ with
        | w c => cases τ' with
          | w c' => rw [sw_inj (d.pos_of (.inl (d.tg_w _ _ hτ))) (d.pos_of (.inl (d.tg_w _ _ h3))) e]
          | x j => exact absurd e (sw_ne_sx _ _)
        | x j => cases τ' with
          | w c' => exact absurd e.symm (sw_ne_sx _ _)
          | x j' => rw [(Prod.mk.inj (sx_inj e)).1])
    (by
      rintro b (⟨c, hc, e⟩ | ⟨i, -, e⟩)
      · rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e1, e'⟩
        · exact sw_ne c (by rw [← e])
        · cases τ with
          | w c' =>
            have := sw_inj (d.pos_of (.inl (d.tg_w _ _ hτ))) (d.pos_of hc) e'
            subst this
            have h5 := congrArg (fun z : End (Lt t) => z.1.1) e1
            exact hov h5.symm
          | x j => exact sw_ne c (by rw [← e']; rfl)
      · rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩ <;> simp at e)
  refine ⟨Function.update ch v b, rs', ⟨fun i hi => ?_, h1, h2.mono ?_, h2', ?_, ?_⟩⟩
  · rw [Function.update_of_ne (fun e : i = v => hT.1 (e ▸ hi)), h.ch_eq i hi]
  · rintro _ ⟨⟨u, hu, rfl⟩, h5⟩
    exact ⟨u, ⟨hu, fun e => h5 (by rw [show u = v from e]; rfl)⟩, rfl⟩
  · rw [h3, h.cuts]
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨c, g1, g2, g3, rfl⟩ | rfl | rfl)
      · exact ⟨c, g1, g2, fun g => g3 g.1, rfl⟩
      · exact ⟨(v, false), d.both v hT.1 _, hvU, fun g => g.2 rfl, rfl⟩
      · exact ⟨(v, true), d.both v hT.1 _, hvU, fun g => g.2 rfl, rfl⟩
    · rintro ⟨⟨i, x⟩, g1, g2, g3, rfl⟩
      by_cases hi : i = v
      · subst hi; right; cases x
        · exact .inl rfl
        · exact .inr rfl
      · exact .inl ⟨_, g1, g2, fun g => g3 ⟨g, hi⟩, rfl⟩
  · have hva : s((((v, 0) : Lt t), b), tslot ch τ) = arrow (Function.update ch v b) v τ := by
      rw [arrow, Function.update_self]
      cases τ with
      | w c => rfl
      | x j => simp only [tslot]; rw [Function.update_of_ne (show j ≠ v from hov)]; rfl
    have hka : ∀ k τ', k ∈ U → k ∉ S → d.tg k = some τ' →
        arrow ch k τ' = arrow (Function.update ch v b) k τ' := fun k τ' g1 g2 g3 => by
      obtain ⟨g4, g5⟩ := hne k τ' g1 g2 g3
      exact arrow_congr (Function.update_of_ne g4 _ _).symm (Function.update_of_ne g5 _ _).symm
    rw [h4, h.contacts, hva]
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (⟨k, τ', g1, g2, g3, rfl⟩ | rfl)
      · exact ⟨k, τ', g1, fun g => g2 g.1, g3, hka k τ' g1 g2 g3⟩
      · exact ⟨v, τ, hvU, fun g => g.2 rfl, hτ, rfl⟩
    · rintro ⟨k, τ', g1, g2, g3, rfl⟩
      by_cases hk : k = v
      · subst hk
        rw [hτ] at g3; cases g3
        exact .inr rfl
      · have g2' : k ∉ S := fun g => g2 ⟨g, hk⟩
        exact .inl ⟨k, τ', g1, g2', g3, (hka k τ' g1 g2' g3).symm⟩

/-- all tree vertices, one after another -/
theorem Handled.all {U : Set (Fin t)} (hU : d.Closed U) (S : Finset (Fin t)) :
    ∀ ch rs, d.Handled U S ch rs → (∀ v ∈ S, v ∈ U ∧ d.Tree v) →
      (∀ k ∈ U, k ∉ S → ∀ j, d.Nxt k j → j ∉ S) → ∃ ch' rs', d.Handled U ∅ ch' rs' := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro ch rs h hS hcl
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨ch, rs, by simpa using h⟩
    · obtain ⟨v, hv, hvS⟩ := d.exists_leaf S hne fun v hv => (hS v hv).2
      obtain ⟨ch', rs', h'⟩ := h.step hU hcl hv (hS v hv).1 (hS v hv).2 hvS
      refine ih (S.erase v) (Finset.erase_ssubset hv) ch' rs' (by simpa using h')
        (fun u hu => hS u (Finset.mem_of_mem_erase hu)) fun k hk hkS j hj hjS => ?_
      by_cases e : k = v
      · subst e; exact hvS j hj (Finset.mem_of_mem_erase hjS)
      · exact hcl k hk (fun g => hkS (Finset.mem_erase.2 ⟨e, g⟩)) j hj (Finset.mem_of_mem_erase hjS)

/-- **The rows of one operation** -/
theorem closed_rows {U : Set (Fin t)} (hU : d.Closed U) : ∃ ch rs, d.Handled U ∅ ch rs := by
  classical
  obtain ⟨ch, rs, h1, h2, h3, h3', h4, h5⟩ := core_rows d U hU
  have hset : ((Finset.univ.filter fun v => v ∈ U ∧ d.Tree v : Finset (Fin t)) : Set (Fin t)) =
      {v | v ∈ U ∧ d.Tree v} := by ext; simp
  have hcyc : ∀ k τ, d.tg k = some τ → (¬ d.Tree k ↔ d.Cyc k) := fun k τ h => by simp [Tree, h]
  refine Handled.all hU (Finset.univ.filter fun v => v ∈ U ∧ d.Tree v) ch rs ?_ (by simp) ?_
  · rw [hset]
    refine ⟨h1, h2, h3, h3', ?_, ?_⟩
    · rw [h4]; ext l; constructor
      · rintro ⟨c, g1, g2, g3, g4⟩; exact ⟨c, g1, g2, fun g => g3 g.2, g4⟩
      · rintro ⟨c, g1, g2, g3, g4⟩; exact ⟨c, g1, g2, fun g => g3 ⟨g2, g⟩, g4⟩
    · rw [h5]; ext l; constructor
      · rintro ⟨k, τ, g1, g2, g3, g4⟩; exact ⟨k, τ, g1, fun g => g.2.2 g2, g3, g4⟩
      · rintro ⟨k, τ, g1, g2, g3, g4⟩
        exact ⟨k, τ, g1, (hcyc k τ g3).1 fun g => g2 ⟨g1, g⟩, g3, g4⟩
  · intro k hk hkS j hj hjS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hkS hjS
    obtain ⟨τ, hτ, e⟩ := hj
    refine hjS.2.2 ?_
    have hc := (hcyc k τ hτ).1 (hkS hk)
    have hn : d.Nxt k j := ⟨τ, hτ, e⟩
    -- the successor of a cycle vertex lies on the cycle
    rcases Relation.TransGen.head'_iff.1 hc with ⟨m, ⟨τ', hτ', e'⟩, hm⟩
    rw [hτ] at hτ'; cases hτ'
    rw [← e, e'] ; exact .trans_right hm (.single (by rw [← e', e]; exact hn))
end TargetData
end one

/-! ### Directions -/

section dir
variable {α : Type}

theorem back_perm (r : Row α) : ((back r).map cut).Perm (r.map cut) := by
  have : (back r).map cut = (r.map cut).reverse := by
    simp only [back, List.map_reverse, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => Sym2.eq_swap
  rw [this]; exact List.reverse_perm _

/-- the row works in every state in which the ends of its cuts are not linked more than in `H` -/
def Dir (H : Links α) (r : Row α) : Prop :=
  ∀ (H' : Links α) (T : Stack α), Full T → Realizes T H' → cuts r ⊆ H' → (r.map cut).Nodup →
    (∀ u w : End α, (∃ f, s(u, f) ∈ cuts r) → (∃ f, s(w, f) ∈ cuts r) →
      SamePiece (H' \ cuts r) u.1 w.1 → SamePiece (H \ cuts r) u.1 w.1) → Works H' r

theorem dir_of_good {H : Links α} {r : Row α} (hr : r ≠ []) (h : RowGood H ∅ r) :
    ∃ r', (r' = r ∨ r' = back r) ∧ Dir H r' := by
  classical
  obtain ⟨⟨s, t, h1⟩, h2⟩ := h
  have h2 : ∀ a b, s(a, b) ∈ contacts r → ¬ SamePiece (H \ cuts r) a.1 b.1 := fun a b hab =>
    (h2 a b hab).resolve_right (by simp)
  obtain ⟨s', t', hc, ho⟩ : ∃ s' t', s(s', t') ∉ contacts r ∧ OneLink (H \ cuts r) r s' t' := by
    by_cases hc : s(s, t) ∈ contacts r
    · refine ⟨s, s, fun h => h2 _ _ h (.refl _), fun v hv v' hv' hne u w hu hw hp => ?_⟩
      exact absurd hp (h2 _ _ (h1 v hv v' hv' hne u w hu hw hp ▸ hc))
    · exact ⟨s, t, hc, h1⟩
  obtain ⟨r', hr', hw⟩ := works_direction r hr s' t' hc
  refine ⟨r', hr', fun H' T hT hG hcu hn ht => ?_⟩
  have e : cuts r' = cuts r := by rcases hr' with rfl | rfl; exacts [rfl, cuts_back r]
  have hn' : (r.map cut).Nodup := by
    rcases hr' with rfl | rfl; exacts [hn, (back_perm r).nodup_iff.1 hn]
  rw [e] at hcu ht
  have hend : ∀ v ∈ r, ∀ u : End α, (u = v.1 ∨ u = v.2) → ∃ f, s(u, f) ∈ cuts r := by
    rintro v hv _ (rfl | rfl)
    exacts [⟨v.2, v, hv, rfl⟩, ⟨v.1, v, hv, Sym2.eq_swap⟩]
  exact hw H' T hT hG hcu hn' fun v hv v' hv' hne u w hu hw' hp =>
    ho v hv v' hv' hne u w hu hw' (ht u w (hend v hv u hu) (hend v' hv' w hw') hp)

theorem mem_allCuts {rs : List (Row α)} {l} : l ∈ allCuts rs ↔ l ∈ rs.flatten.map cut := by
  simp only [allCuts, cuts, Set.mem_ofPred_eq, List.mem_map, List.mem_flatten]
  exact ⟨fun ⟨r, hr, v, hv, e⟩ => ⟨v, ⟨r, hr, hv⟩, e.symm⟩, fun ⟨v, ⟨r, hr, hv⟩, e⟩ => ⟨r, hr, v, hv, e.symm⟩⟩

theorem after_congr {G : Links α} {rs rs' : List (Row α)} (h : allCuts rs = allCuts rs')
    (h' : allContacts rs = allContacts rs') : after G rs = after G rs' :=
  congrArg₂ (fun A B => (G \ A) ∪ B) h h'

/-- every row gets a direction -/
theorem directed {G : Links α} (rs : List (Row α)) (hg : Good G ∅ rs) (hne : ∀ r ∈ rs, r ≠ []) :
    ∃ rs' : List (Row α), (rs'.flatten.map cut).Perm (rs.flatten.map cut) ∧
      allContacts rs' = allContacts rs ∧ (∀ r ∈ rs', r ≠ []) ∧
      ∀ p r q, rs' = p ++ r :: q → Dir (after G p) r := by
  induction rs using List.reverseRecOn with
  | nil => exact ⟨[], .refl _, rfl, by simp, by simp⟩
  | append_singleton rs r ih =>
    obtain ⟨rs', h1, h2, h3, h4⟩ := ih
      (fun p q s e => hg p q (s ++ [r]) (by rw [e]; simp)) fun q hq => hne q (by simp [hq])
    obtain ⟨r', hr', hd⟩ := dir_of_good (hne r (by simp)) (hg rs r [] rfl)
    have e : after G rs' = after G rs :=
      after_congr (by ext l; rw [mem_allCuts, mem_allCuts]; exact h1.mem_iff) h2
    have hne' : r' ≠ [] := by
      rcases hr' with rfl | rfl
      · exact hne _ (by simp)
      · simpa [back] using hne r (by simp)
    refine ⟨rs' ++ [r'], ?_, ?_, ?_, ?_⟩
    · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append]
      refine h1.append ?_
      rcases hr' with rfl | rfl; exacts [.refl _, back_perm r]
    · have h5 : ∀ l, l ∈ contacts r' ↔ l ∈ contacts r := by
        rcases hr' with rfl | rfl; exacts [fun _ => .rfl, mem_contacts_back r]
      have h6 : ∀ l, l ∈ allContacts rs' ↔ l ∈ allContacts rs := fun l => by rw [h2]
      ext l
      simp only [allContacts, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, or_and_right, exists_or,
        exists_eq_left, h5] at h6 ⊢
      rw [h6]
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact h3 q hq
      · rw [List.mem_singleton.1 hq]; exact hne'
    · intro p q s hs
      rcases List.eq_nil_or_concat s with rfl | ⟨s, x, rfl⟩
      · obtain ⟨rfl, h5⟩ := List.append_inj' hs rfl
        cases h5
        rw [e]; exact hd
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hs
        exact h4 p q s (List.append_inj' hs rfl).1

theorem Proper.of_perm {G : Links α} {rs rs' : List (Row α)} (h : Proper G rs)
    (h1 : (rs'.flatten.map cut).Perm (rs.flatten.map cut)) (h2 : allContacts rs' = allContacts rs)
    (h3 : ∀ r ∈ rs', r ≠ []) : Proper G rs' where
  nodup := h1.nodup_iff.2 h.nodup
  sub r hr l hl := by
    obtain ⟨r', hr', hl'⟩ := mem_allCuts.2 (h1.mem_iff.1 (mem_allCuts.1 ⟨r, hr, hl⟩))
    exact h.sub r' hr' hl'
  new r hr l hl := by
    have : l ∈ allContacts rs := h2 ▸ ⟨r, hr, hl⟩
    obtain ⟨r', hr', hl'⟩ := this
    exact h.new r' hr' l hl'
  nonempty := h3

/-- the cuts of a row are still there before it -/
theorem Proper.cuts_after {G : Links α} {rs₁ rs₂ : List (Row α)} {r : Row α}
    (h : Proper G (rs₁ ++ r :: rs₂)) : cuts r ⊆ after G rs₁ ∧ (r.map cut).Nodup := by
  have hn := h.nodup
  simp only [List.flatten_append, List.flatten_cons, List.map_append, List.nodup_append] at hn
  refine ⟨fun l hl => .inl ⟨h.sub r (by simp) hl, fun hl' => ?_⟩, hn.2.1.1⟩
  obtain ⟨v, hv, rfl⟩ := hl
  exact hn.2.2 _ (mem_allCuts.1 hl') _ (List.mem_append_left _ (List.mem_map_of_mem hv)) rfl

/-- a row of a list of operations -/
theorem split_ops {ι β : Type} (R : ι → List β) : ∀ (J : List ι) (p : List β) (r : β) (q : List β),
    (J.map R).flatten = p ++ r :: q → ∃ J₁ a J₂ p' q', J = J₁ ++ a :: J₂ ∧ R a = p' ++ r :: q' ∧
      p = (J₁.map R).flatten ++ p'
  | [], p, r, q, h => by simp at h
  | a :: J, p, r, q, h => by
    rw [List.map_cons, List.flatten_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨M, rfl, h2⟩ | ⟨M, h1, h2⟩
    · obtain ⟨J₁, b, J₂, p', q', rfl, h3, rfl⟩ := split_ops R J M r q h2
      exact ⟨a :: J₁, b, J₂, p', q', rfl, h3, by simp⟩
    · cases M with
      | nil =>
        obtain ⟨J₁, b, J₂, p', q', rfl, h3, h4⟩ := split_ops R J [] r q h2.symm
        refine ⟨a :: J₁, b, J₂, p', q', rfl, h3, ?_⟩
        rw [List.append_nil] at h1
        rw [← h1, List.map_cons, List.flatten_cons, List.append_assoc, ← h4, List.append_nil]
      | cons m M =>
        cases h2
        exact ⟨[], a, J, p, M, rfl, h1, rfl⟩
end dir

/-! ### Following the arrows of finished operations -/

namespace TargetData
variable {t K : ℕ} (d : TargetData t K)

/-- `x_k`, where `k` in `O` sends an arrow -/
def Sp (O : Set (Fin t)) (p : Lt t) : Prop := p.2 = 0 ∧ p.1 ∈ O ∧ d.tg p.1 ≠ none
/-- the pancake at which an arrow arrives -/
def tgt : Tg t → Lt t
  | .w c => (sw c).1
  | .x j => (j, 0)
open Classical in
/-- one arrow further -/
noncomputable def stp (O : Set (Fin t)) (p : Lt t) : Lt t :=
  if p.2 = 0 ∧ p.1 ∈ O then (d.tg p.1).elim p tgt else p

variable {d}

theorem tslot_fst (ch : Fin t → Bool) (τ : Tg t) : (tslot ch τ).1 = tgt τ := by cases τ <;> rfl
theorem stp_some {O : Set (Fin t)} {k : Fin t} {τ : Tg t} (hk : k ∈ O) (h : d.tg k = some τ) :
    d.stp O (k, 0) = tgt τ := by simp [stp, hk, h]
theorem stp_not {O : Set (Fin t)} {p : Lt t} (h : ¬ d.Sp O p) : d.stp O p = p := by
  rw [stp]; split
  · next h1 =>
    have : d.tg p.1 = none := by by_contra h2; exact h ⟨h1.1, h1.2, h2⟩
    rw [this]; rfl
  · rfl

/-- the arrows of finished operations end somewhere -/
theorem stp_iter {O : Set (Fin t)} {M : ℕ} (hM : ∀ k, d.rank k < M) : ∀ n p,
    (d.Sp O p → M ≤ n + d.rank p.1) → d.stp O ((d.stp O)^[n] p) = (d.stp O)^[n] p
  | 0, p, h => stp_not fun hp => by have := h hp; have := hM p.1; omega
  | n + 1, p, h => by
    rw [Function.iterate_succ_apply]
    refine stp_iter hM n _ fun hs => ?_
    by_cases hp : d.Sp O p
    · obtain ⟨k, i⟩ := p
      obtain ⟨rfl, hk, h3⟩ := id hp
      obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 h3
      have h4 := h hp
      rw [stp_some hk hτ] at hs ⊢
      cases τ with
      | w c => exact absurd hs.1 (sw_ne c)
      | x j => have h5 : d.rank k < d.rank j := d.rank_lt _ _ hτ; simp only [tgt] at h4 ⊢; omega
    · rw [stp_not hp] at hs; exact absurd hs hp

/-- links that are arrows of finished operations do not matter for the other pancakes -/
theorem piece_run {O : Set (Fin t)} {H T : Links (Lt t)} {ch : Fin t → Bool}
    (h : ∀ e f, s(e, f) ∈ H → (s(e, f) ∈ T ∧ ¬ d.Sp O e.1 ∧ ¬ d.Sp O f.1) ∨
      ∃ k τ, d.tg k = some τ ∧ k ∈ O ∧ s(e, f) = arrow ch k τ) {a b : Lt t} (ha : ¬ d.Sp O a)
    (hb : ¬ d.Sp O b) (hp : SamePiece H a b) : SamePiece T a b := by
  have hM : ∀ k, d.rank k < Finset.univ.sup d.rank + 1 := fun k =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))
  generalize Finset.univ.sup d.rank + 1 = M at hM
  have fix : ∀ p, ¬ d.Sp O p → (d.stp O)^[M] p = p := fun p hp => Function.iterate_fixed (stp_not hp) M
  have go : ∀ k τ, d.tg k = some τ → k ∈ O → (d.stp O)^[M] (k, 0) = (d.stp O)^[M] (tgt τ) := by
    intro k τ hk hO
    rw [← stp_some hO hk, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact (stp_iter hM M _ fun _ => Nat.le_add_right _ _).symm
  have := hp.map (H := T) (d.stp O)^[M] fun e f hef => by
    rcases h e f hef with ⟨h1, h2, h3⟩ | ⟨k, τ, h1, h2, h3⟩
    · rw [fix _ h2, fix _ h3]; exact .rel _ _ ⟨_, _, h1⟩
    · have h4 := go k τ h1 h2
      rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [tslot_fst]
      · exact h4 ▸ .refl _
      · exact h4 ▸ .refl _
  rwa [fix a ha, fix b hb] at this

/-! ### All operations -/

variable (d) in
/-- `R a` are the rows of the operation `a` -/
structure Ops (lab : Fin t → Fin t) (ch : Fin t → Bool) (R : Fin t → List (Row (Lt t))) : Prop where
  proper : ∀ a, Proper d.G (R a)
  dir : ∀ a p r q, R a = p ++ r :: q → Dir (after d.G p) r
  cuts : ∀ a l, l ∈ allCuts (R a) ↔ ∃ c ∈ d.cutsIn, lab c.1 = a ∧ l = cutL c
  contacts : ∀ a l, l ∈ allContacts (R a) ↔ ∃ k τ, lab k = a ∧ d.tg k = some τ ∧ l = arrow ch k τ

theorem exists_ops {lab : Fin t → Fin t} (h1 : ∀ i τ, d.tg i = some τ → lab τ.owner = lab i)
    (h2 : ∀ i j v : Fin t, d.Facing i j → (v : ℕ) = i + 1 → lab v = lab i) :
    ∃ ch R, (∀ i, d.tg i = none → ch i = d.ch₀ i) ∧ d.Ops lab ch R := by
  have hU : ∀ a, d.Closed {i | lab i = a} := fun a =>
    ⟨fun i τ h => by simp [h1 i τ h], fun i j v h h' hi => (h2 i j v h h').trans hi⟩
  choose c rs hr using fun a => closed_rows (hU a)
  choose R hR using fun a => directed (rs a) (by simpa [pairsOf] using (hr a).good) (hr a).proper.nonempty
  refine ⟨fun i => c (lab i) i, R, fun i hi => (hr _).ch_eq i hi, ⟨fun a => ?_, fun a => (hR a).2.2.2, ?_, ?_⟩⟩
  · exact (hr a).proper.of_perm (hR a).1 (hR a).2.1 (hR a).2.2.1
  · intro a l
    rw [mem_allCuts, (hR a).1.mem_iff, ← mem_allCuts, (hr a).cuts]
    simp
  · intro a l
    rw [(hR a).2.1, (hr a).contacts]
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, not_false_eq_true, true_and]
    refine exists_congr fun k => exists_congr fun τ => and_congr_right fun hk => and_congr_right fun hτ => ?_
    rw [arrow_congr (ch := c a) (ch' := fun i => c (lab i) i) (by simp only [hk]) (by simp only [h1 k τ hτ, hk])]

section ops
variable {lab : Fin t → Fin t} {ch : Fin t → Bool} {R : Fin t → List (Row (Lt t))} (hR : d.Ops lab ch R)
include hR

theorem Ops.cuts_all {J : List (Fin t)} {l} : l ∈ allCuts (J.map R).flatten ↔
    ∃ c ∈ d.cutsIn, lab c.1 ∈ J ∧ l = cutL c := by
  constructor
  · rintro ⟨r, hr, hl⟩
    simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hr
    obtain ⟨a, ha, hr⟩ := hr
    obtain ⟨c, h1, h2, h3⟩ := (hR.cuts a l).1 ⟨r, hr, hl⟩
    exact ⟨c, h1, h2 ▸ ha, h3⟩
  · rintro ⟨c, h1, h2, h3⟩
    obtain ⟨r, hr, hl⟩ := (hR.cuts _ l).2 ⟨c, h1, rfl, h3⟩
    exact ⟨r, List.mem_flatten.2 ⟨_, List.mem_map_of_mem h2, hr⟩, hl⟩

theorem Ops.contacts_all {J : List (Fin t)} {l} : l ∈ allContacts (J.map R).flatten ↔
    ∃ k τ, lab k ∈ J ∧ d.tg k = some τ ∧ l = arrow ch k τ := by
  constructor
  · rintro ⟨r, hr, hl⟩
    simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hr
    obtain ⟨a, ha, hr⟩ := hr
    obtain ⟨k, τ, h1, h2⟩ := (hR.contacts a l).1 ⟨r, hr, hl⟩
    exact ⟨k, τ, h1 ▸ ha, h2⟩
  · rintro ⟨k, τ, h1, h2⟩
    obtain ⟨r, hr, hl⟩ := (hR.contacts _ l).2 ⟨k, τ, rfl, h2⟩
    exact ⟨r, List.mem_flatten.2 ⟨_, List.mem_map_of_mem h1, hr⟩, hl⟩

theorem Ops.proper_all {J : List (Fin t)} (hJ : J.Nodup) : Proper d.G (J.map R).flatten := by
  have hm : ∀ r ∈ (J.map R).flatten, ∃ a, r ∈ R a := fun r hr => by
    simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and] at hr
    exact ⟨_, hr.choose_spec.2⟩
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · clear hm
    induction J with
    | nil => simp
    | cons a J ih =>
      rw [List.nodup_cons] at hJ
      rw [List.map_cons, List.flatten_cons, List.flatten_append, List.map_append, List.nodup_append]
      refine ⟨(hR.proper a).nodup, ih hJ.2, fun l hl l' hl' e => ?_⟩
      subst e
      obtain ⟨c, -, h1, rfl⟩ := (hR.cuts a l).1 (mem_allCuts.2 hl)
      obtain ⟨c', -, h2, e⟩ := hR.cuts_all.1 (mem_allCuts.2 hl')
      exact hJ.1 (by rwa [← h1, cutL_inj e])
  · obtain ⟨a, ha⟩ := hm r hr; exact (hR.proper a).sub r ha
  · obtain ⟨a, ha⟩ := hm r hr; exact (hR.proper a).new r ha
  · obtain ⟨a, ha⟩ := hm r hr; exact (hR.proper a).nonempty r ha

omit hR in
/-- the ends of a cut of an unfinished operation -/
theorem not_sp {J : List (Fin t)} {c : Ct t} (hc : lab c.1 ∉ J) {u f : End (Lt t)} (h : s(u, f) = cutL c) :
    ¬ d.Sp {k | lab k ∈ J} u.1 := by
  rintro ⟨h1, h2, -⟩
  rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact sw_ne c h1
  · exact hc h2

/-- the links after the operations `J` and a part `p` of the operation `a` -/
theorem Ops.state (h1 : ∀ i τ, d.tg i = some τ → lab τ.owner = lab i) {J : List (Fin t)} {a : Fin t}
    (ha : a ∉ J) {p : List (Row (Lt t))} (hp : ∀ r ∈ p, r ∈ R a) (X : Links (Lt t)) (e f : End (Lt t))
    (h : s(e, f) ∈ after d.G ((J.map R).flatten ++ p) \ X) :
    (s(e, f) ∈ after d.G p \ X ∧ ¬ d.Sp {k | lab k ∈ J} e.1 ∧ ¬ d.Sp {k | lab k ∈ J} f.1) ∨
      ∃ k τ, d.tg k = some τ ∧ k ∈ {k | lab k ∈ J} ∧ s(e, f) = arrow ch k τ := by
  obtain ⟨⟨hG, hno⟩ | ⟨r, hr, hl⟩, hX⟩ := h
  · refine .inl ⟨⟨.inl ⟨hG, fun ⟨r, hr, hl⟩ => hno ⟨r, by simp [hr], hl⟩⟩, hX⟩, ?_⟩
    have hno' : ∀ c ∈ d.cutsIn, lab c.1 ∈ J → s(e, f) ≠ cutL c := fun c hc hcJ e => by
      obtain ⟨r, hr, hl⟩ := hR.cuts_all.2 ⟨c, hc, hcJ, e⟩
      exact hno ⟨r, by simp only [List.mem_append]; exact .inl hr, hl⟩
    have key : ∀ e f, s(e, f) ∈ d.G → (∀ c ∈ d.cutsIn, lab c.1 ∈ J → s(e, f) ≠ cutL c) →
        ¬ d.Sp {k | lab k ∈ J} e.1 := by
      rintro e f (⟨c, hc, h⟩ | ⟨i, -, h⟩) hno ⟨h2, h3, h4⟩
      · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact sw_ne c h2
        · exact hno c (d.both _ h4 _) h3 h
      · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at h2
    exact ⟨key e f hG hno', key f e (Sym2.eq_swap ▸ hG) (Sym2.eq_swap (a := e) ▸ hno')⟩
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨k, τ, h2, h3, h4⟩ := hR.contacts_all.1 ⟨r, hr, hl⟩
      exact .inr ⟨k, τ, h3, h2, h4⟩
    · refine .inl ⟨⟨.inr ⟨r, hr, hl⟩, hX⟩, ?_⟩
      obtain ⟨k, τ, h2, h3, h4⟩ := (hR.contacts a _).1 ⟨r, hp r hr, hl⟩
      have g1 : ¬ d.Sp {k | lab k ∈ J} (sx (k, ch k)).1 := fun h => ha (h2 ▸ h.2.1)
      have g2 : ¬ d.Sp {k | lab k ∈ J} (tslot ch τ).1 := by
        rw [tslot_fst]
        rintro ⟨h5, h6, -⟩
        cases τ with
        | w c => exact sw_ne c h5
        | x j => exact ha (h2 ▸ h1 _ _ h3 ▸ h6)
      rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨g1, g2⟩, ⟨g2, g1⟩]

/-- **The operations work in any order.** -/
theorem Ops.workAll (h1 : ∀ i τ, d.tg i = some τ → lab τ.owner = lab i) {J : List (Fin t)} (hJ : J.Nodup) :
    WorkAll d.G (J.map R).flatten := by
  have hP := hR.proper_all hJ
  refine workAll_of hP (lineStack_full _ _) d.G_line fun rs₁ r rs₂ e T hT hG => ?_
  rw [e] at hP
  obtain ⟨J₁, a, J₂, p, q, rfl, ha, rfl⟩ := split_ops R J rs₁ r rs₂ e
  have haJ : a ∉ J₁ := fun h => (List.nodup_append.1 hJ).2.2 _ h _ List.mem_cons_self rfl
  refine hR.dir a p r q ha _ T hT hG hP.cuts_after.1 hP.cuts_after.2 fun u w hu hw hp => ?_
  have hend : ∀ u : End (Lt t), (∃ f, s(u, f) ∈ Pancake.FT.cuts r) → ¬ d.Sp {k | lab k ∈ J₁} u.1 := by
    rintro u ⟨f, hf⟩
    obtain ⟨c, -, h2, h3⟩ := (hR.cuts a _).1 ⟨r, by simp [ha], hf⟩
    exact not_sp (h2 ▸ haJ) h3
  exact piece_run (hR.state h1 haJ (fun r' hr' => by simp [ha, hr']) _) (hend u hu) (hend w hw) hp

theorem Ops.length_le {B : ℕ} (hB : ∀ a, (Finset.univ.filter fun i => lab i = a).card ≤ B) (a : Fin t) :
    (R a).flatten.length ≤ 2 * B := by
  classical
  rw [← List.length_map (f := cut), ← List.toFinset_card_of_nodup (hR.proper a).nodup]
  have : ((R a).flatten.map cut).toFinset ⊆
      ((Finset.univ.filter fun i => lab i = a) ×ˢ (Finset.univ : Finset Bool)).image cutL := by
    intro l hl
    obtain ⟨c, -, h1, rfl⟩ := (hR.cuts a l).1 (mem_allCuts.2 (List.mem_toFinset.1 hl))
    exact Finset.mem_image_of_mem _ (by simp [h1])
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (hB a)

omit hR in
theorem int_sw {c : Ct t} (h : c ∈ d.cutsIn ∨ c ∈ d.glue) : ((sw c).1.1 : ℕ) / K = c.1 / K := by
  have h1 := d.inside c h
  obtain ⟨i, _ | _⟩ := c
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · have h2 := Nat.div_add_mod' i K
      have h3 := Nat.mod_lt i hK
      simp only at h1
      refine Nat.div_eq_of_lt_le ?_ ?_ <;> simp only [sw, Nat.add_mul] <;> simp <;> omega
  · rfl

omit hR in
theorem int_G {a b : Lt t} (h : SamePiece d.G a b) : (a.1 : ℕ) / K = b.1 / K := by
  refine SamePiece.const (fun a : Lt t => (a.1 : ℕ) / K) ?_ h
  rintro e f (⟨c, hc, h⟩ | ⟨i, -, h⟩) <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact int_sw hc
  · exact (int_sw hc).symm
  · rfl
  · rfl

/-- unfinished operations with cuts on one piece have cuts in one interval -/
theorem Ops.meet (h1 : ∀ i τ, d.tg i = some τ → lab τ.owner = lab i) {J : List (Fin t)} (hJ : J.Nodup)
    {a b : Fin t} (ha : a ∉ J) (hb : b ∉ J) {r r' : Row (Lt t)} (hr : r ∈ R a) (hr' : r' ∈ R b)
    (h : Meet (performAll d.G (J.map R).flatten) r r') :
    ∃ i j, lab i = a ∧ lab j = b ∧ (i : ℕ) / K = j / K := by
  rw [performAll_eq (hR.proper_all hJ)] at h
  obtain ⟨v, hv, v', hv', h⟩ := h
  have hend : ∀ {a r v}, a ∉ J → r ∈ R a → v ∈ r → ¬ d.Sp {k | lab k ∈ J} v.1.1 ∧
      ∃ i, lab i = a ∧ (v.1.1.1 : ℕ) / K = i / K := by
    intro a r v ha hr hv
    obtain ⟨c, h2, h3, h4⟩ := (hR.cuts a _).1 ⟨r, hr, v, hv, rfl⟩
    refine ⟨not_sp (h3 ▸ ha) h4, c.1, h3, ?_⟩
    rcases Sym2.eq_iff.1 h4 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact int_sw (.inl h2)
    · rfl
  obtain ⟨g1, i, g2, g3⟩ := hend ha hr hv
  obtain ⟨g4, j, g5, g6⟩ := hend hb hr' hv'
  have := piece_run (T := d.G) (ch := ch) (fun e f hef => by
    have := hR.state h1 ha (p := []) (by simp) ∅ e f (by simpa using hef)
    simpa [after_nil] using this) g1 g4 h
  exact ⟨i, j, g2, g5, by rw [← g3, ← g6, int_G this]⟩
end ops

/-- the graph of the conflicts has bounded degree -/
theorem degree {lab : Fin t → Fin t} {B : ℕ} (hK : 0 < K)
    (hB : ∀ a, (Finset.univ.filter fun i => lab i = a).card ≤ B) (a : Fin t) :
    {b | ∃ i j : Fin t, lab i = a ∧ lab j = b ∧ (i : ℕ) / K = j / K}.ncard ≤ B * K := by
  classical
  have hcell : ∀ i : Fin t, (Finset.univ.filter fun j : Fin t => (j : ℕ) / K = i / K).card ≤ K := by
    intro i
    have : (Finset.Ico ((i : ℕ) / K * K) (i / K * K + K)).card = K := by simp
    refine (Finset.card_le_card_of_injOn (fun b : Fin t => (b : ℕ)) ?_ ?_).trans this.le
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
      have h1 := Nat.div_add_mod b K
      have h2 := Nat.mod_lt b hK
      rw [hb, Nat.mul_comm] at h1
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · exact fun b _ c _ h => Fin.ext h
  let A := (Finset.univ.filter fun i => lab i = a).biUnion fun i =>
    Finset.univ.filter fun j : Fin t => (j : ℕ) / K = i / K
  have cA : A.card ≤ B * K := (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hcell i).trans
    (Nat.mul_le_mul_right _ (hB a))
  refine le_trans ?_ (Finset.card_image_le.trans cA : (A.image lab).card ≤ _)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro b ⟨i, j, h1, h2, h3⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨j, by simpa [A] using ⟨i, h1, h3.symm⟩, h2⟩
end TargetData

/-- **The target plan (Lemmas 5 to 8 of the paper).** `lab` divides the triples into the operations. -/
theorem target_plan (K B : ℕ) (hK : 0 < K) : ∃ D : ℕ, ∀ (t : ℕ) (d : TargetData t K) (lab : Fin t → Fin t),
    (∀ i τ, d.tg i = some τ → lab τ.owner = lab i) →
    (∀ i j v : Fin t, d.Facing i j → (v : ℕ) = i + 1 → lab v = lab i) →
    (∀ a, (Finset.univ.filter fun i => lab i = a).card ≤ B) →
    ∃ (ch : Fin t → Bool) (ops : List (List (Row (Lt t)))), (∀ i, d.tg i = none → ch i = d.ch₀ i) ∧
      IsPlan d.G d.E (d.F ch) ops ∧ Flexible d.G ops (2 * B) D := by
  refine ⟨B * K, fun t d lab h1 h2 hB => ?_⟩
  obtain ⟨ch, R, hch, hR⟩ := TargetData.exists_ops h1 h2
  have hI := List.nodup_finRange t
  have hP := hR.proper_all hI
  refine ⟨ch, (List.finRange t).map R, hch, ⟨?_, hP.nodup, fun l => ?_, fun l => ?_, hP.nonempty⟩,
    ⟨?_, fun ops' hp => ?_, ?_⟩⟩
  · rintro l (⟨c, hc, rfl⟩ | h)
    exacts [.inl ⟨c, .inr hc, rfl⟩, .inr h]
  · have := hR.cuts_all (J := List.finRange t) (l := l)
    rw [mem_allCuts, List.mem_map] at this
    simp only [eq_comm (b := l), List.mem_finRange, true_and] at this
    rw [this]
    constructor
    · rintro ⟨⟨c, hc | hc, rfl⟩ | h, hE⟩
      · exact ⟨c, hc, rfl⟩
      · exact absurd (.inl ⟨c, hc, rfl⟩) hE
      · exact absurd (.inr h) hE
    · rintro ⟨c, hc, rfl⟩
      refine ⟨d.cut_mem_G hc, ?_⟩
      rintro (⟨c', hc', e⟩ | ⟨i, -, e⟩)
      · exact d.apart c hc (cutL_inj e ▸ hc')
      · rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [sx] at e
  · have := hR.contacts_all (J := List.finRange t) (l := l)
    simp only [List.mem_finRange, true_and] at this
    exact this.symm
  · simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩
    exact hR.length_le hB a
  · obtain ⟨J, hJ, rfl⟩ : ∃ J : List (Fin t), J.Perm (List.finRange t) ∧ ops' = J.map R := by
      obtain ⟨J, g1, g2⟩ := (congrFun₂ (List.eq_map_comp_perm R) ops' (List.finRange t)).mpr hp
      exact ⟨J, g2, g1⟩
    exact hR.workAll h1 (hJ.nodup_iff.2 hI)
  · have hlen : ((List.finRange t).map R).length = t := by simp
    let g : Fin ((List.finRange t).map R).length → Fin t := Fin.cast hlen
    have hg : ∀ k, ((List.finRange t).map R)[k] = R (g k) := fun k => by simp [g]; rfl
    have hgi : Function.Injective g := Fin.cast_injective hlen
    refine ⟨fun a b => ∃ i j : Fin t, lab i = g a ∧ lab j = g b ∧ (i : ℕ) / K = j / K, fun a => ?_, ?_⟩
    · refine le_trans ?_ (TargetData.degree hK hB (g a))
      exact Set.ncard_le_ncard_of_injOn g (fun b hb => hb) hgi.injOn (Set.toFinite _)
    · rintro S a b hS ha hb - ⟨r, hr, r', hr', h⟩
      have e : S.map (((List.finRange t).map R)[·]) = (S.map g).map R := by
        rw [List.map_map]; exact List.map_congr_left fun k _ => hg k
      rw [e] at h
      rw [hg] at hr hr'
      exact hR.meet h1 (hS.map hgi) (by rwa [List.mem_map_of_injective hgi])
        (by rwa [List.mem_map_of_injective hgi]) hr hr' h
end Pancake.FT
