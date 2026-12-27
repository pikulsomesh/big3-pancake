import PancakeBounds.PlanBasic
/-!
# Stacks from places, and renaming the ends

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200). `lineStack` is the stack with given places and given upper ends.
`IsPlan.tw` and `Flexible.tw`: a plan stays a plan when the two ends of some pancakes are exchanged in the notation.
-/

namespace Pancake.FT
open Pancake.Rows
variable {α : Type}

/-- the pancakes at the places `pos`, `a` lying with its end `σ a` on top -/
def lineStack {n : ℕ} (pos : α ≃ Fin n) (σ : α → Bool) : Stack α :=
  List.ofFn fun k => (pos.symm k, σ (pos.symm k))

theorem map_fst_lineStack {n : ℕ} (pos : α ≃ Fin n) (σ : α → Bool) :
    (lineStack pos σ).map Prod.fst = List.ofFn pos.symm := by
  simp only [lineStack, List.map_ofFn]; rfl

theorem lineStack_full {n : ℕ} (pos : α ≃ Fin n) (σ : α → Bool) : Full (lineStack pos σ) := by
  rw [Full, map_fst_lineStack]
  exact ⟨List.nodup_ofFn.2 pos.symm.injective, fun a => (List.mem_ofFn' _ _).2 ⟨pos a, by simp⟩⟩

theorem mem_links_lineStack {n : ℕ} (pos : α ≃ Fin n) (σ : α → Bool) (l : Sym2 (End α)) :
    l ∈ links (lineStack pos σ) ↔
      ∃ a b, (pos b : ℕ) = pos a + 1 ∧ l = s((a, !σ a), (b, σ b)) := by
  constructor
  · rintro ⟨e, f, rfl, A, x, y, B, h, h2⟩
    have key : ∀ (i : ℕ) (z : End α), (lineStack pos σ)[i]? = some z →
        (pos z.1 : ℕ) = i ∧ z.2 = σ z.1 := by
      intro i z hz
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hz
      simp [lineStack]
    obtain ⟨x1, x2⟩ := key A.length x (by simp [h])
    obtain ⟨y1, y2⟩ := key (A.length + 1) y (by simp [h])
    refine ⟨x.1, y.1, by omega, ?_⟩
    rw [← x2, ← y2]
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rintro ⟨a, b, h, rfl⟩
    refine ⟨_, _, rfl, (lineStack pos σ).take (pos a), (a, σ a), (b, σ b),
      (lineStack pos σ).drop (pos a + 2), ?_, Or.inl ⟨rfl, rfl⟩⟩
    have hl : (lineStack pos σ).length = n := by simp [lineStack]
    have ha : (pos a : ℕ) < (lineStack pos σ).length := by rw [hl]; exact (pos a).2
    have hb : (pos a : ℕ) + 1 < (lineStack pos σ).length := by rw [hl, ← h]; exact (pos b).2
    have ea : (lineStack pos σ)[(pos a : ℕ)] = (a, σ a) := by simp [lineStack]
    have eb : (lineStack pos σ)[(pos a : ℕ) + 1] = (b, σ b) := by
      have : (⟨(pos a : ℕ) + 1, by rw [← h]; exact (pos b).2⟩ : Fin n) = pos b := Fin.ext h.symm
      simp [lineStack, this]
    rw [← ea, ← eb, ← List.drop_eq_getElem_cons hb, ← List.drop_eq_getElem_cons ha,
      List.take_append_drop]

/-- rename the ends: the two ends of `a` are exchanged if `σ a` -/
def tw (σ : α → Bool) (e : End α) : End α := (e.1, xor e.2 (σ e.1))
def twL (σ : α → Bool) (G : Links α) : Links α := Sym2.map (tw σ) '' G
def twR (σ : α → Bool) (r : Row α) : Row α := r.map (Prod.map (tw σ) (tw σ))

theorem tw_tw (σ : α → Bool) (e : End α) : tw σ (tw σ e) = e := by simp [tw]
theorem tw_inj (σ : α → Bool) : (tw σ).Injective := Function.LeftInverse.injective (tw_tw σ)
theorem tw_lower (σ : α → Bool) (e : End α) : lower (tw σ e) = tw σ (lower e) := by simp [tw, lower]
theorem tw_upper (σ : α → Bool) (e : End α) : upper (tw σ e) = tw σ (upper e) := rfl

theorem mapTw_inj (σ : α → Bool) : (Sym2.map (tw σ)).Injective := Sym2.map.injective (tw_inj σ)
theorem mapTw_mapTw (σ : α → Bool) (l : Sym2 (End α)) : Sym2.map (tw σ) (Sym2.map (tw σ) l) = l := by
  rw [Sym2.map_map, show tw σ ∘ tw σ = id from funext (tw_tw σ), Sym2.map_id]; rfl

theorem mem_twL {σ : α → Bool} {G : Links α} {l : Sym2 (End α)} :
    l ∈ twL σ G ↔ Sym2.map (tw σ) l ∈ G :=
  ⟨by rintro ⟨k, hk, rfl⟩; rwa [mapTw_mapTw], fun h => ⟨_, h, mapTw_mapTw σ l⟩⟩

theorem twL_twL (σ : α → Bool) (G : Links α) : twL σ (twL σ G) = G := by
  ext l; rw [mem_twL, mem_twL, mapTw_mapTw]

theorem twR_twR (σ : α → Bool) (r : Row α) : twR σ (twR σ r) = r := by
  rw [twR, twR, List.map_map]
  exact (List.map_congr_left fun v _ => Prod.ext (tw_tw σ v.1) (tw_tw σ v.2)).trans (List.map_id r)

theorem cut_tw (σ : α → Bool) (v : Visit α) :
    cut (Prod.map (tw σ) (tw σ) v) = Sym2.map (tw σ) (cut v) := rfl

theorem cuts_twR (σ : α → Bool) (r : Row α) : cuts (twR σ r) = twL σ (cuts r) := by
  ext l; constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem hv, rfl⟩

theorem contacts_twR (σ : α → Bool) :
    ∀ r : Row α, contacts (twR σ r) = (contacts r).map (Sym2.map (tw σ))
  | [] => rfl
  | [_] => rfl
  | v :: v' :: r => congrArg (s(tw σ v.2, tw σ v'.1) :: ·) (contacts_twR σ (v' :: r))

theorem perform_twR (σ : α → Bool) (G : Links α) (r : Row α) :
    perform (twL σ G) (twR σ r) = twL σ (perform G r) := by
  ext l
  simp only [perform, cuts_twR, contacts_twR, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, mem_twL]
  refine or_congr_right (List.mem_map.trans ⟨?_, fun h => ⟨_, h, mapTw_mapTw σ l⟩⟩)
  rintro ⟨k, hk, rfl⟩; rwa [mapTw_mapTw]

theorem performAll_twR (σ : α → Bool) (rs : List (Row α)) : ∀ G : Links α,
    performAll (twL σ G) (rs.map (twR σ)) = twL σ (performAll G rs) := by
  induction rs with
  | nil => exact fun _ => rfl
  | cons r rs ih =>
    intro G
    simp only [performAll, List.map_cons, List.foldl_cons, perform_twR] at ih ⊢
    exact ih _

theorem rv_tw (σ : α → Bool) (A : Stack α) : rv (A.map (tw σ)) = (rv A).map (tw σ) := by
  simp [rv, List.map_reverse, Function.comp_def, tw]

theorem RunS.twist (σ : α → Bool) {r : Row α} {T T' : Stack α} (h : RunS r T T') :
    RunS (twR σ r) (T.map (tw σ)) (T'.map (tw σ)) := by
  induction h with
  | nil T => exact .nil _
  | @cons r T' A B x y _ ih =>
    rw [List.map_append, ← rv_tw, List.map_append] at ih
    have := RunS.cons (A.map (tw σ)) (B.map (tw σ)) (tw σ x) (tw σ y) ih
    rw [tw_lower] at this
    simpa [twR] using this

theorem Works.twist (σ : α → Bool) {G : Links α} {r : Row α} (h : Works G r) :
    Works (twL σ G) (twR σ r) := by
  obtain ⟨h1, T, T', h2, h3, h4⟩ := h
  refine ⟨by rw [cuts_twR]; exact Set.image_mono h1, _, _, ?_, ?_, h4.twist σ⟩
  · rw [Full, List.map_map]; exact h2
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨e, f, rfl, A, x, y, B, rfl, h5⟩ := h3 hl
    refine ⟨tw σ e, tw σ f, rfl, A.map (tw σ), tw σ x, tw σ y, B.map (tw σ), by simp, ?_⟩
    rw [tw_lower, tw_upper]
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

theorem WorkAll.twist (σ : α → Bool) (rs : List (Row α)) : ∀ {G : Links α}, WorkAll G rs →
    WorkAll (twL σ G) (rs.map (twR σ)) := by
  induction rs with
  | nil => exact fun _ => trivial
  | cons r rs ih => exact fun h => ⟨h.1.twist σ, by rw [perform_twR]; exact ih h.2⟩

theorem SamePiece.twist (σ : α → Bool) {G : Links α} {a b : α} (h : SamePiece G a b) :
    SamePiece (twL σ G) a b :=
  h.map id fun e f h => Relation.EqvGen.rel e.1 f.1
    ⟨(tw σ e).2, (tw σ f).2, Set.mem_image_of_mem (Sym2.map (tw σ)) h⟩

theorem Meet.untwist {σ : α → Bool} {G : Links α} {r r' : Row α}
    (h : Meet (twL σ G) (twR σ r) (twR σ r')) : Meet G r r' := by
  obtain ⟨v, hv, v', hv', h⟩ := h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hv'
  have := h.twist σ
  rw [twL_twL] at this
  exact ⟨w, hw, w', hw', this⟩

theorem flatten_twOps (σ : α → Bool) (ops : List (List (Row α))) :
    (ops.map (List.map (twR σ))).flatten = ops.flatten.map (twR σ) := List.map_flatten.symm

theorem flatten_twRs (σ : α → Bool) (rs : List (Row α)) :
    (rs.map (twR σ)).flatten = rs.flatten.map (Prod.map (tw σ) (tw σ)) := List.map_flatten.symm

theorem IsPlan.tw (σ : α → Bool) {G F E : Links α} {ops : List (List (Row α))}
    (h : IsPlan G F E ops) :
    IsPlan (twL σ G) (twL σ F) (twL σ E) (ops.map (List.map (twR σ))) where
  keep := Set.image_mono h.keep
  once := by
    rw [flatten_twOps, flatten_twRs, List.map_map]
    have := h.once.map (mapTw_inj σ)
    rwa [List.map_map] at this
  all l := by
    rw [flatten_twOps, flatten_twRs, Set.mem_sdiff, mem_twL, mem_twL, ← Set.mem_sdiff, h.all]
    constructor
    · rintro ⟨v, hv, e⟩
      exact ⟨_, List.mem_map_of_mem hv, by rw [cut_tw, ← e, mapTw_mapTw]⟩
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact ⟨w, hw, by rw [cut_tw, mapTw_mapTw]⟩
  contacts l := by
    rw [flatten_twOps, mem_twL, h.contacts]
    constructor
    · rintro ⟨r, hr, e⟩
      exact ⟨_, List.mem_map_of_mem hr, by
        rw [contacts_twR]; exact List.mem_map.2 ⟨_, e, mapTw_mapTw σ l⟩⟩
    · rintro ⟨_, hr, e⟩
      obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 hr
      rw [contacts_twR] at e
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 e
      exact ⟨r, hr1, by rwa [mapTw_mapTw]⟩
  nonempty r hr := by
    rw [flatten_twOps] at hr
    obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 hr
    simpa [twR] using h.nonempty r hr1

theorem Flexible.tw (σ : α → Bool) {G : Links α} {ops : List (List (Row α))} {B D : ℕ}
    (h : Flexible G ops B D) : Flexible (twL σ G) (ops.map (List.map (twR σ))) B D where
  size o ho := by
    obtain ⟨o, ho1, rfl⟩ := List.mem_map.1 ho
    rw [flatten_twRs, List.length_map]; exact h.size o ho1
  order ops' hp := by
    have hh : ∀ os : List (List (Row α)), (os.map (List.map (twR σ))).map (List.map (twR σ)) = os := by
      intro os; simp [Function.comp_def, twR_twR]
    have := h.order _ ((hp.map (List.map (twR σ))).trans (by rw [hh]))
    have := WorkAll.twist σ _ this
    rwa [← flatten_twOps, hh] at this
  conflict := by
    obtain ⟨K, h1, h2⟩ := h.conflict
    have hl : (ops.map (List.map (twR σ))).length = ops.length := List.length_map _
    refine ⟨fun i j => K (i.cast hl) (j.cast hl), fun i => ?_, fun S i j hS hi hj hne hM => ?_⟩
    · refine le_trans ?_ (h1 (i.cast hl))
      exact Set.ncard_le_ncard_of_injOn (Fin.cast hl) (fun _ h => h)
        (fun _ _ _ _ h => Fin.cast_injective hl h) (Set.toFinite _)
    · refine h2 (S.map (Fin.cast hl)) _ _ (hS.map (Fin.cast_injective hl)) ?_ ?_
        (fun e => hne (Fin.cast_injective hl e)) ?_
      · rwa [List.mem_map_of_injective (Fin.cast_injective hl)]
      · rwa [List.mem_map_of_injective (Fin.cast_injective hl)]
      · obtain ⟨r, hr, r', hr', hM⟩ := hM
        simp only [Fin.getElem_fin, List.getElem_map] at hr hr'
        obtain ⟨r, hr1, rfl⟩ := List.mem_map.1 hr
        obtain ⟨r', hr1', rfl⟩ := List.mem_map.1 hr'
        refine ⟨r, hr1, r', hr1', Meet.untwist (σ := σ) ?_⟩
        rw [← performAll_twR, ← flatten_twOps, List.map_map, List.map_map]
        convert hM using 5
        simp
end Pancake.FT
