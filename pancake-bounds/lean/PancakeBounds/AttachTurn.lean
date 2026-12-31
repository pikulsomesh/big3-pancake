import PancakeBounds.BurntPhase
import PancakeBounds.LayoutGlue
import PancakeBounds.ScatterSched

/-!
# Turning the rows of one cut

A row of one cut works in both directions. `turn H` gives every such row the direction `dir H`; the plan stays a plan and stays flexible.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart

variable {α : Type}

/-- rows of one cut get the direction `dir H` -/
noncomputable def turn (H : Finset (Sym2 (End α))) : Row α → Row α
  | [v] => [dir H (cut v)]
  | r => r

variable {H : Finset (Sym2 (End α))}

theorem turn_cut (r : Row α) : (turn H r).map cut = r.map cut := by
  match r with
  | [] => rfl
  | [v] => simp [turn, cut_dir]
  | _ :: _ :: _ => rfl

theorem turn_len (r : Row α) : (turn H r).length = r.length := by simpa using congrArg List.length (turn_cut (H := H) r)

theorem turn_cuts (r : Row α) : cuts (turn H r) = cuts r := by
  have h : ∀ r : Row α, cuts r = {l | l ∈ r.map cut} := fun r => by ext l; simp [cuts, eq_comm]
  rw [h, h, turn_cut]

theorem turn_contacts (r : Row α) : contacts (turn H r) = contacts r := by
  match r with
  | [] => rfl
  | [v] => rfl
  | _ :: _ :: _ => rfl

theorem turn_perform (G : Links α) (r : Row α) : perform G (turn H r) = perform G r := by
  unfold perform; rw [turn_cuts, turn_contacts]

theorem turn_performAll (rs : List (Row α)) : ∀ G : Links α, performAll G (rs.map (turn H)) = performAll G rs := by
  induction rs with
  | nil => intro G; rfl
  | cons r rs ih =>
    intro G
    have := ih (perform G r)
    simpa [performAll, turn_perform] using this

theorem turn_works {G : Links α} {r : Row α} (hG : ∃ T, Full T ∧ Realizes T G) (h : Works G r) : Works G (turn H r) := by
  match r with
  | [] => exact h
  | [v] => exact Scat.works_single hG (by rw [cut_dir]; exact h.1 ⟨v, by simp, rfl⟩)
  | _ :: _ :: _ => exact h

theorem turn_workAll : ∀ {rs : List (Row α)} {G : Links α}, WorkAll G rs → (∀ r ∈ rs, (r.map cut).Nodup) →
    (∃ T, Full T ∧ Realizes T G) → WorkAll G (rs.map (turn H))
  | [], _, _, _, _ => trivial
  | r :: rs, G, h, hn, hG => by
    refine ⟨turn_works hG h.1, ?_⟩
    rw [turn_perform]
    refine turn_workAll h.2 (fun r h => hn r (List.mem_cons_of_mem _ h)) ?_
    exact workAll_real (rs := [r]) ⟨h.1, trivial⟩ (fun r' h' => hn r' (by simp at h'; simp [h'])) hG

theorem flat_map (ops : List (List (Row α))) : (ops.map (List.map (turn H))).flatten = ops.flatten.map (turn H) := by
  rw [← List.map_flatten]

theorem flat_cut (rs : List (Row α)) : (rs.map (turn H)).flatten.map cut = rs.flatten.map cut := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih, turn_cut]

theorem turn_plan {G F E : Links α} {ops : List (List (Row α))} (h : IsPlan G F E ops) : IsPlan G F E (ops.map (List.map (turn H))) := by
  have e : (ops.map (List.map (turn H))).flatten.flatten.map cut = ops.flatten.flatten.map cut := by rw [flat_map, flat_cut]
  refine ⟨h.keep, by rw [e]; exact h.once, fun l => (h.all l).trans ?_, fun l => (h.contacts l).trans ?_, ?_⟩
  · have := congrArg (l ∈ ·) e
    simp only [List.mem_map, eq_iff_iff] at this
    constructor
    · rintro ⟨v, hv, rfl⟩; obtain ⟨u, a, b⟩ := this.2 ⟨v, hv, rfl⟩; exact ⟨u, a, b.symm⟩
    · rintro ⟨v, hv, rfl⟩; obtain ⟨u, a, b⟩ := this.1 ⟨v, hv, rfl⟩; exact ⟨u, a, b.symm⟩
  · rw [flat_map]
    constructor
    · rintro ⟨r, hr, a⟩; exact ⟨_, List.mem_map_of_mem hr, by rwa [turn_contacts]⟩
    · rintro ⟨r, hr, a⟩
      obtain ⟨r, hr₁, rfl⟩ := List.mem_map.1 hr
      exact ⟨r, hr₁, by rwa [turn_contacts] at a⟩
  · intro r hr
    rw [flat_map] at hr
    obtain ⟨r, hr₁, rfl⟩ := List.mem_map.1 hr
    intro h1
    have := turn_len (H := H) r
    rw [h1] at this
    exact h.nonempty r hr₁ (List.length_eq_zero_iff.1 this.symm)

theorem turn_flex {G : Links α} {ops : List (List (Row α))} {B D : ℕ} (h : Flexible G ops B D) (hn : (ops.flatten.flatten.map cut).Nodup)
    (hsub : ∀ v ∈ ops.flatten.flatten, cut v ∈ G) (hG : ∃ T, Full T ∧ Realizes T G) : Flexible G (ops.map (List.map (turn H))) B D := by
  have nd : ∀ ops' : List (List (Row α)), ops'.Perm ops → ∀ r ∈ ops'.flatten, (r.map cut).Nodup := by
    intro ops' hp r hr
    exact List.Nodup.sublist ((List.sublist_flatten_of_mem (hp.flatten.mem_iff.1 hr)).map _) hn
  refine ⟨?_, ?_, ?_⟩
  · rintro o' ho'
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ho'
    have := congrArg List.length (flat_cut (H := H) o)
    rw [List.length_map, List.length_map] at this
    rw [this]; exact h.size o ho
  · intro ops' hp
    obtain ⟨J, rfl, h1⟩ := (congrFun₂ (List.eq_map_comp_perm (List.map (turn H))) ops' ops).mpr hp
    rw [flat_map]
    exact turn_workAll (h.order J h1) (nd J h1) hG
  · obtain ⟨K, h1, h2⟩ := h.conflict
    have hlen : (ops.map (List.map (turn H))).length = ops.length := List.length_map _
    have hg : ∀ k, (ops.map (List.map (turn H)))[k] = ops[Fin.cast hlen k].map (turn H) := fun k => by simp
    refine ⟨fun i j => K (Fin.cast hlen i) (Fin.cast hlen j), fun i => ?_, ?_⟩
    · refine le_trans ?_ (h1 (Fin.cast hlen i))
      exact Set.ncard_le_ncard_of_injOn (Fin.cast hlen) (fun b hb => hb) (Fin.cast_injective hlen).injOn (Set.toFinite _)
    · rintro S i j hS hi hj hij ⟨r₀, h₀, r₁, h₁, hm⟩
      rw [hg] at h₀ h₁
      obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 h₀
      obtain ⟨r', hr2, rfl⟩ := List.mem_map.1 h₁
      set S' := S.map (Fin.cast hlen) with hS'
      have inj := Fin.cast_injective hlen
      have hS1 : S'.Nodup := hS.map inj
      have e1 : S.map ((ops.map (List.map (turn H)))[·]) = (S'.map (ops[·])).map (List.map (turn H)) := by
        rw [hS', List.map_map, List.map_map]; exact List.map_congr_left fun k _ => hg k
      rw [e1, flat_map, turn_performAll] at hm
      have hi' : Fin.cast hlen i ∉ S' := by rwa [hS', List.mem_map_of_injective inj]
      have hj' : Fin.cast hlen j ∉ S' := by rwa [hS', List.mem_map_of_injective inj]
      refine h2 S' _ _ hS1 hi' hj' (fun h => hij (inj h)) ⟨r, hr1, r', hr2, ?_⟩
      -- the cuts of the two rows are still there
      have there : ∀ i : Fin ops.length, i ∉ S' → ∀ r ∈ ops[i], ∀ v ∈ r, cut v ∈ performAll G (S'.map (ops[·])).flatten := by
        intro i hi r hr v hv
        obtain ⟨X, hX⟩ := perm_front ops S' i hS1 hi
        have a2 : ((S'.map (ops[·])).flatten ++ (ops[i] ++ X.flatten)).flatten.map cut = (S'.map (ops[·]) ++ ops[i] :: X).flatten.flatten.map cut := by simp
        have a3 := ((hX.flatten.flatten).map cut).nodup_iff.2 hn
        rw [← a2, List.flatten_append, List.map_append, List.nodup_append] at a3
        -- a cut link is a link of `G` that no earlier row cut
        have key : ∀ (rs : List (Row α)) (G : Links α), cut v ∈ G → (∀ r' ∈ rs, cut v ∉ cuts r') → cut v ∈ performAll G rs := by
          intro rs
          induction rs with
          | nil => intro G h _; exact h
          | cons q rs ih =>
            intro G h h'
            exact ih (perform G q) (.inl ⟨h, h' q List.mem_cons_self⟩) fun r' hr' => h' r' (List.mem_cons_of_mem _ hr')
        refine key _ _ (hsub v (List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩, hv⟩)) ?_
        · rintro r' hr' ⟨u, hu, e⟩
          exact a3.2.2 _ (List.mem_map_of_mem (List.mem_flatten.2 ⟨r', hr', hu⟩)) _
            (List.mem_map_of_mem (List.mem_flatten.2 ⟨r, List.mem_append_left _ hr, hv⟩)) e.symm
      have side : ∀ {G : Links α} {r : Row α}, (∀ v ∈ r, cut v ∈ G) → ∀ v ∈ turn H r, ∃ u ∈ r, SamePiece G v.1.1 u.1.1 := by
        intro G r hr v hv
        have h3 : cut v ∈ (turn H r).map cut := List.mem_map_of_mem hv
        rw [turn_cut] at h3
        obtain ⟨u, hu, e⟩ := List.mem_map.1 h3
        refine ⟨u, hu, ?_⟩
        have h4 : s(u.1, u.2) = s(v.1, v.2) := e
        rcases Sym2.eq_iff.1 h4 with ⟨h5, -⟩ | ⟨-, h6⟩
        · rw [h5]; exact .refl _
        · rw [← h6]
          exact .symm _ _ (.rel _ _ ⟨u.1.2, u.2.2, hr u hu⟩)
      obtain ⟨v, hv, v', hv', hsm⟩ := hm
      obtain ⟨u, hu, a1⟩ := side (there _ hi' r hr1) v hv
      obtain ⟨u', hu', a2⟩ := side (there _ hj' r' hr2) v' hv'
      exact ⟨u, hu, u', hu', .trans _ _ _ (.symm _ _ a1) (.trans _ _ _ hsm a2)⟩

end Pancake.FT.Att
