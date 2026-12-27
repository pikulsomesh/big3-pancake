import PancakeBounds.BurntPieces

/-!
# A round of the plan in phases

A round consists of two classes. The first one has single cuts only, the second one has the contacts. The rows are
found one after another; every new row takes pieces that the round has not used.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

def cs (c : List (Row α)) : Links α := {l | ∃ r ∈ c, l ∈ cuts r}
def ct (c : List (Row α)) : Links α := {l | ∃ r ∈ c, l ∈ contacts r}
/-- the pancakes of the pieces `L` -/
def nm (L : List (Stack α)) : List α := L.flatten.map Prod.fst
/-- the links of the pieces `L` -/
def lkS (L : List (Stack α)) : Links α := {l | ∃ p ∈ L, l ∈ links p}

theorem nm_append (A B : List (Stack α)) : nm (A ++ B) = nm A ++ nm B := by simp [nm]
theorem lkS_append (A B : List (Stack α)) : lkS (A ++ B) = lkS A ∪ lkS B := by
  ext l; simp only [lkS, Set.mem_ofPred_eq, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    exacts [.inl ⟨p, hp, h⟩, .inr ⟨p, hp, h⟩]
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    exacts [⟨p, .inl hp, h⟩, ⟨p, .inr hp, h⟩]
theorem lkS_perm {A B : List (Stack α)} (h : A.Perm B) : lkS A = lkS B := by
  ext l; simp only [lkS, Set.mem_ofPred_eq, h.mem_iff]
theorem nm_perm {A B : List (Stack α)} (h : A.Perm B) : (nm A).Perm (nm B) := (h.flatten).map _
theorem cs_cons (r : Row α) (c) : cs (r :: c) = cuts r ∪ cs c := by ext l; simp [cs]
theorem ct_cons (r : Row α) (c) : ct (r :: c) = {l | l ∈ contacts r} ∪ ct c := by ext l; simp [ct]
theorem nm_mem {L : List (Stack α)} {a : α} : a ∈ nm L ↔ ∃ p ∈ L, a ∈ p.map Prod.fst := by
  simp only [nm, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨x, ⟨p, hp, hx⟩, rfl⟩; exact ⟨p, hp, x, hx, rfl⟩
  · rintro ⟨p, hp, x, hx, rfl⟩; exact ⟨x, ⟨p, hp, hx⟩, rfl⟩
theorem lkS_mem {L : List (Stack α)} {e f : End α} (h : s(e, f) ∈ lkS L) : e.1 ∈ nm L ∧ f.1 ∈ nm L := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨nm_mem.2 ⟨p, hp, (links_mem h).1⟩, nm_mem.2 ⟨p, hp, (links_mem h).2⟩⟩

/-- a list of pieces with all pancakes -/
def FullS (L : List (Stack α)) : Prop := (nm L).Nodup ∧ ∀ a, a ∈ nm L

theorem FullS.of_perm {L L' : List (Stack α)} (h : FullS L) (p : (nm L').Perm (nm L)) : FullS L' :=
  ⟨p.nodup_iff.2 h.1, fun a => p.mem_iff.2 (h.2 a)⟩

theorem FullS.disj {A B : List (Stack α)} (h : FullS (A ++ B)) {a : α} (ha : a ∈ nm A) (hb : a ∈ nm B) : False := by
  have := h.1; rw [nm_append, List.nodup_append] at this
  exact this.2.2 _ ha _ hb rfl

theorem lkS_real {L : List (Stack α)} : lkS L ⊆ links L.flatten := fun _ ⟨_, hp, h⟩ => links_flatten hp h

/-- rows on different pieces do not meet -/
theorem no_meet {A B : List (Stack α)} (h : FullS (A ++ B)) {Y : Links α} (hY : Y ⊆ lkS (A ++ B)) {r r' : Row α}
    (hr : ∀ v ∈ r, v.1.1 ∈ nm A) (hr' : ∀ v ∈ r', v.1.1 ∈ nm B) : ¬ Meet Y r r' := by
  rintro ⟨v, hv, v', hv', h1⟩
  have := (h1.closed (fun a => a ∈ nm A) fun e f hef he => ?_).1 (hr v hv)
  · exact h.disj this (hr' v' hv')
  · have h2 := hY hef
    rw [lkS_append] at h2
    rcases h2 with h2 | h2
    · exact (lkS_mem h2).2
    · exact (h.disj he (lkS_mem h2).1).elim

/-- `U` are the pieces not used by the round, `F` the pieces ready for the second class, `T` the used pieces before the
round, `W` between the classes, `D` after it. -/
structure Rnd (H X₀ E₀ : Links α) (U F T W D : List (Stack α)) (c₁ c₂ : List (Row α))
    (X E : Links α) : Prop where
  full₀ : FullS (U ++ T)
  link₀ : X₀ ∪ E₀ ⊆ lkS (U ++ T)
  full₁ : FullS ((U ++ F) ++ W)
  link₁ : (X₀ \ cs c₁) ∪ E₀ ⊆ lkS ((U ++ F) ++ W)
  full₂ : FullS ((U ++ F) ++ D)
  link₂ : lkS ((U ++ F) ++ D) = X ∪ E
  hX : X = (X₀ \ cs c₁) \ cs c₂
  hE : E = E₀ ∪ ct c₂
  cl₁ : IsClass (X₀ ∪ E₀) c₁
  cl₂ : IsClass ((X₀ \ cs c₁) ∪ E₀) c₂
  s₁ : cs c₁ ⊆ X₀
  s₂ : cs c₂ ⊆ X₀ \ cs c₁
  n₁ : (c₁.flatten.map cut).Nodup
  n₂ : (c₂.flatten.map cut).Nodup
  l₁ : ∀ r ∈ c₁, r.length = 1
  l₂ : ∀ r ∈ c₂, r ≠ [] ∧ r.length ≤ 2
  h₂ : ct c₂ ⊆ H
  t₁ : ∀ r ∈ c₁, ∀ v ∈ r, v.1.1 ∈ nm T
  t₂ : ∀ r ∈ c₂, ∀ v ∈ r, v.1.1 ∈ nm W

variable {H X₀ E₀ X E : Links α} {Ps U F T W D : List (Stack α)} {c₁ c₂ : List (Row α)}

theorem Rnd.start (h : Pcs Ps (X₀ ∪ E₀)) : Rnd H X₀ E₀ Ps [] [] [] [] [] [] X₀ E₀ := by
  have h1 : lkS Ps = X₀ ∪ E₀ := Set.Subset.antisymm (fun l ⟨p, hp, hl⟩ => h.sub p hp hl) h.mem
  have h2 : FullS Ps := h.full
  constructor <;> simp [cs, ct, IsClass, h1, h2]

/-- **Two classes.** -/
theorem Rnd.pl {G : Links α} (hM : Matching G) {C : List (List (Row α))} (h : Pl G H C X₀ E₀)
    (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) : Pl G H (C ++ [c₁] ++ [c₂]) X E := by
  have e0 : ∀ r ∈ c₁, contacts r = [] := by
    intro r hr
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 (R.l₁ r hr)
    rfl
  have a := h.add hM R.cl₁ (fun r hr l hl => R.s₁ ⟨r, hr, hl⟩) R.n₁ (fun r hr l hl => by simp [e0 r hr] at hl)
    fun r hr => by
      have := R.l₁ r hr
      exact ⟨by rintro rfl; simp at this, by omega⟩
  have e1 : E₀ ∪ {l | ∃ r ∈ c₁, l ∈ contacts r} = E₀ := by
    refine Set.union_eq_left.2 ?_
    rintro l ⟨r, hr, hl⟩; simp [e0 r hr] at hl
  rw [e1] at a
  have b := a.add hM R.cl₂ (fun r hr l hl => R.s₂ ⟨r, hr, hl⟩) R.n₂ (fun r hr l hl => R.h₂ ⟨r, hr, hl⟩) R.l₂
  have e2 := R.hX
  have e3 := R.hE
  subst e2 e3
  exact b

theorem Rnd.pcs (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) : Pcs (U ++ F ++ D) (X ∪ E) :=
  ⟨⟨R.full₂, fun l hl => by rw [← R.link₂] at hl; exact hl⟩, fun p hp l hl => by
    rw [← R.link₂]; exact ⟨p, hp, hl⟩⟩

/-- replace the lists by lists with the same pieces -/
theorem Rnd.congr {U' F' : List (Stack α)} (R : Rnd H X₀ E₀ U F T W D c₁ c₂ X E) (hU : U.Perm U') (hF : F.Perm F') :
    Rnd H X₀ E₀ U' F' T W D c₁ c₂ X E := by
  have a := (hU.append_right T).symm
  have b := ((hU.append hF).append_right W).symm
  have c := ((hU.append hF).append_right D).symm
  exact { R with
    full₀ := R.full₀.of_perm (nm_perm a)
    link₀ := by rw [lkS_perm a]; exact R.link₀
    full₁ := R.full₁.of_perm (nm_perm b)
    link₁ := by rw [lkS_perm b]; exact R.link₁
    full₂ := R.full₂.of_perm (nm_perm c)
    link₂ := by rw [lkS_perm c]; exact R.link₂ }

/-- a piece is used without a cut in the first class -/
theorem Rnd.mark {p : Stack α} (R : Rnd H X₀ E₀ (p :: U) F T W D c₁ c₂ X E) :
    Rnd H X₀ E₀ U (p :: F) (p :: T) W D c₁ c₂ X E := by
  have a : (U ++ p :: T).Perm (p :: U ++ T) := List.perm_middle
  have b : ∀ Z, (U ++ p :: F ++ Z).Perm (p :: U ++ F ++ Z) := fun Z => List.perm_middle.append_right Z
  exact { R with
    full₀ := R.full₀.of_perm (nm_perm a)
    link₀ := by rw [lkS_perm a]; exact R.link₀
    full₁ := R.full₁.of_perm (nm_perm (b W))
    link₁ := by rw [lkS_perm (b W)]; exact R.link₁
    full₂ := R.full₂.of_perm (nm_perm (b D))
    link₂ := by rw [lkS_perm (b D)]; exact R.link₂
    t₁ := fun r hr v hv => by
      have := R.t₁ r hr v hv
      rw [nm_mem] at this ⊢
      obtain ⟨p, hp, h⟩ := this
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩ }

theorem links_rv_eq (p : Stack α) : links (rv p) = links p :=
  Set.Subset.antisymm (fun l h => by have := links_rv_sub h; rwa [rv_rv] at this) fun _ h => links_rv_sub h

theorem flip_perm (p : Stack α) (L : List (Stack α)) : (nm (rv p :: L)).Perm (nm (p :: L)) := by
  simp only [nm, List.flatten_cons, List.map_append, rv_map_fst]
  exact (List.reverse_perm _).append_right _
theorem flip_lk (p : Stack α) (L : List (Stack α)) : lkS (rv p :: L) = lkS (p :: L) := by
  ext l; simp only [lkS, List.mem_cons, exists_eq_or_imp, Set.mem_ofPred_eq, links_rv_eq]

/-- turn a ready piece over -/
theorem Rnd.flip {p : Stack α} (R : Rnd H X₀ E₀ U (p :: F) T W D c₁ c₂ X E) :
    Rnd H X₀ E₀ U (rv p :: F) T W D c₁ c₂ X E := by
  have b : ∀ (q : Stack α) Z, (U ++ q :: F ++ Z).Perm (q :: (U ++ F ++ Z)) := fun q Z => by
    simp
  have c : ∀ Z, (nm (U ++ rv p :: F ++ Z)).Perm (nm (U ++ p :: F ++ Z)) := fun Z =>
    (nm_perm (b _ Z)).trans ((flip_perm p _).trans (nm_perm (b _ Z)).symm)
  have d : ∀ Z, lkS (U ++ rv p :: F ++ Z) = lkS (U ++ p :: F ++ Z) := fun Z => by
    rw [lkS_perm (b _ Z), lkS_perm (b _ Z), flip_lk]
  exact { R with
    full₁ := R.full₁.of_perm (c W)
    link₁ := by rw [d]; exact R.link₁
    full₂ := R.full₂.of_perm (c D)
    link₂ := by rw [d]; exact R.link₂ }

/-- turn an unused piece over -/
theorem Rnd.flipU {p : Stack α} (R : Rnd H X₀ E₀ (p :: U) F T W D c₁ c₂ X E) :
    Rnd H X₀ E₀ (rv p :: U) F T W D c₁ c₂ X E := by
  have c : ∀ Z, (nm (rv p :: U ++ F ++ Z)).Perm (nm (p :: U ++ F ++ Z)) := fun Z => flip_perm p _
  have d : ∀ Z, lkS (rv p :: U ++ F ++ Z) = lkS (p :: U ++ F ++ Z) := fun Z => flip_lk p _
  have c' : (nm (rv p :: U ++ T)).Perm (nm (p :: U ++ T)) := flip_perm p _
  have d' : lkS (rv p :: U ++ T) = lkS (p :: U ++ T) := flip_lk p _
  exact { R with
    full₀ := R.full₀.of_perm c'
    link₀ := by rw [d']; exact R.link₀
    full₁ := R.full₁.of_perm (c W)
    link₁ := by rw [d]; exact R.link₁
    full₂ := R.full₂.of_perm (c D)
    link₂ := by rw [d]; exact R.link₂ }

/-- the links of the two parts of a piece -/
theorem lk_split {A B : Stack α} {x y : End α} (hn : ((A ++ [x] ++ y :: B).map Prod.fst).Nodup) :
    links (A ++ [x]) ∪ links (y :: B) = links (A ++ [x] ++ y :: B) \ {s(lower x, y)} := by
  have hx : x.1 ∉ (y :: B).map Prod.fst := by
    intro h
    rw [List.map_append, List.nodup_append] at hn
    exact hn.2.2 x.1 (by simp) _ h rfl
  have hy : y.1 ∉ (A ++ [x]).map Prod.fst := by
    intro h
    rw [List.map_append, List.nodup_append] at hn
    exact hn.2.2 _ h y.1 (by simp) rfl
  ext l
  constructor
  · rintro (h | h)
    · refine ⟨links_append_left _ h, ?_⟩
      rintro rfl; exact hy (links_mem h).2
    · refine ⟨links_append_right _ h, ?_⟩
      rintro rfl; exact hx (links_mem h).1
  · rintro ⟨h, h1⟩
    rcases links_append h with h | h | ⟨A', x', y', B', h2, h3, h4⟩
    · exact .inl h
    · exact .inr h
    · obtain ⟨-, h2⟩ := List.append_inj' h2 rfl
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      obtain ⟨rfl, -⟩ := List.cons.inj h3
      exact absurd h4 h1

theorem link_mid (A B : Stack α) (x y : End α) : s(lower x, y) ∈ links (A ++ [x] ++ y :: B) :=
  links_iff.2 ⟨A, x, y, B, by simp, rfl⟩

theorem cuts_single (v : Visit α) : cuts [v] = {cut v} := by ext l; simp [cuts]

/-- **A cut in the first class.** -/
theorem Rnd.sac [DecidableEq α] {A B : Stack α} {x y : End α}
    (R : Rnd H X₀ E₀ ((A ++ [x] ++ y :: B) :: U) F T W D c₁ c₂ X E) (hl : s(lower x, y) ∈ X) (hd : Disjoint X E) :
    Rnd H X₀ E₀ U ((A ++ [x]) :: (y :: B) :: F) ((A ++ [x] ++ y :: B) :: T) W D ([(lower x, y)] :: c₁) c₂
      (X \ {s(lower x, y)}) E := by
  set p := A ++ [x] ++ y :: B with hp
  have xp : x.1 ∈ p.map Prod.fst := by simp [hp]
  have hlX : s(lower x, y) ∈ X₀ := by have := R.hX ▸ hl; exact this.1.1
  have hlE : s(lower x, y) ∉ E := fun h => Set.disjoint_left.1 hd hl h
  have hlE0 : s(lower x, y) ∉ E₀ := fun h => hlE (by rw [R.hE]; exact .inl h)
  have hp0 : p.map Prod.fst |>.Nodup := by
    have := R.full₀.1
    rw [List.cons_append, ← List.singleton_append, nm_append, List.nodup_append] at this
    simpa [nm] using this.1
  have m : (U ++ p :: T).Perm (p :: U ++ T) := List.perm_middle
  have b : ∀ Z, (U ++ (A ++ [x]) :: (y :: B) :: F ++ Z).Perm ((A ++ [x]) :: (y :: B) :: (U ++ F ++ Z)) := fun Z => by
    have := (List.perm_middle (a := A ++ [x]) (l₁ := U) (l₂ := (y :: B) :: (F ++ Z))).trans
      (List.Perm.cons _ (List.perm_middle (a := y :: B) (l₁ := U) (l₂ := F ++ Z)))
    simpa using this
  have c : ∀ Z, (nm (U ++ (A ++ [x]) :: (y :: B) :: F ++ Z)).Perm (nm (p :: U ++ F ++ Z)) := fun Z => by
    refine (nm_perm (b Z)).trans (.of_eq ?_)
    simp [nm, hp]
  have d : ∀ Z, FullS (p :: U ++ F ++ Z) →
      lkS (U ++ (A ++ [x]) :: (y :: B) :: F ++ Z) = lkS (p :: U ++ F ++ Z) \ {s(lower x, y)} := by
    intro Z hZ
    rw [lkS_perm (b Z)]
    have e1 : lkS ((A ++ [x]) :: (y :: B) :: (U ++ F ++ Z)) = (links (A ++ [x]) ∪ links (y :: B)) ∪ lkS (U ++ F ++ Z) := by
      ext l; simp [lkS, or_assoc]
    have e2 : lkS (p :: U ++ F ++ Z) = links p ∪ lkS (U ++ F ++ Z) := by
      ext l; simp [lkS]
    have e3 : s(lower x, y) ∉ lkS (U ++ F ++ Z) := by
      intro h
      refine FullS.disj (A := [p]) (B := U ++ F ++ Z) (a := x.1) (by simpa using hZ) ?_ (lkS_mem h).1
      simpa [nm] using xp
    rw [e1, e2, lk_split hp0, Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self e3]
  have hcs : cs ([(lower x, y)] :: c₁) = {s(lower x, y)} ∪ cs c₁ := by rw [cs_cons, cuts_single]; rfl
  have nT : x.1 ∉ nm T := fun h => R.full₀.disj (a := x.1) (nm_mem.2 ⟨p, by simp, xp⟩) h
  have nW : x.1 ∉ nm W := fun h => R.full₁.disj (a := x.1) (nm_mem.2 ⟨p, by simp, xp⟩) h
  have c1T : ∀ e f : End α, s(e, f) ∈ cs c₁ → e.1 ∈ nm T := by
    rintro e f ⟨r, hr, v, hv, h⟩
    have h3 := (R.cl₁.1 r hr).1 ⟨v, hv, rfl⟩
    by_contra h4
    have h5 := R.link₀ h3
    rw [lkS_append] at h5
    have h6 := R.t₁ r hr v hv
    have h7 : s(v.1, v.2) ∈ lkS T := by
      rcases h5 with h5 | h5
      · exact (R.full₀.disj (lkS_mem h5).1 h6).elim
      · exact h5
    have h8 : s(e, f) ∈ lkS T := h ▸ h7
    exact h4 (lkS_mem h8).1
  have c2W : ∀ e f : End α, s(e, f) ∈ cs c₂ → e.1 ∈ nm W := by
    rintro e f ⟨r, hr, v, hv, h⟩
    have h3 := (R.cl₂.1 r hr).1 ⟨v, hv, rfl⟩
    by_contra h4
    have h5 := R.link₁ h3
    rw [lkS_append] at h5
    have h6 := R.t₂ r hr v hv
    have h7 : s(v.1, v.2) ∈ lkS W := by
      rcases h5 with h5 | h5
      · exact (R.full₁.disj (lkS_mem h5).1 h6).elim
      · exact h5
    have h8 : s(e, f) ∈ lkS W := h ▸ h7
    exact h4 (lkS_mem h8).1
  have no1 : s(lower x, y) ∉ cs c₁ := fun h => nT (c1T (lower x) y h)
  have no2 : s(lower x, y) ∉ cs c₂ := fun h => nW (c2W (lower x) y h)
  have sub1 : X₀ \ cs ([(lower x, y)] :: c₁) ∪ E₀ ⊆ X₀ \ cs c₁ ∪ E₀ :=
    Set.union_subset_union_left _ (Set.sdiff_subset_sdiff_right (by rw [hcs]; exact Set.subset_union_right))
  exact {
    full₀ := R.full₀.of_perm (nm_perm m)
    link₀ := by rw [lkS_perm m]; exact R.link₀
    full₁ := R.full₁.of_perm (c W)
    link₁ := by
      rw [d W R.full₁]
      intro l hl
      refine ⟨R.link₁ (sub1 hl), ?_⟩
      rintro rfl
      rcases hl with hl | hl
      · exact hl.2 (by rw [hcs]; exact .inl rfl)
      · exact hlE0 hl
    full₂ := R.full₂.of_perm (c D)
    link₂ := by
      rw [d D R.full₂, R.link₂, Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self hlE]
    hX := by
      rw [R.hX, hcs]; ext l
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]; tauto
    hE := R.hE
    cl₁ := by
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · have : Full (p :: U ++ T).flatten := R.full₀
          exact works_one this (R.link₀.trans lkS_real) _ (.inl hlX)
        · exact R.cl₁.1 r hr
      · rw [List.pairwise_cons]
        refine ⟨fun r hr => ?_, R.cl₁.2⟩
        refine no_meet R.full₀ R.link₀ ?_ (R.t₁ r hr)
        intro v hv
        rw [List.mem_singleton.1 hv]
        exact nm_mem.2 ⟨p, by simp, xp⟩
    cl₂ := by
      refine ⟨fun r hr => works_mono sub1 ?_ (R.cl₂.1 r hr), R.cl₂.2.imp fun h h' => h ?_⟩
      · intro l hl
        have h1 := R.s₂ ⟨r, hr, hl⟩
        refine .inl ⟨h1.1, ?_⟩
        rw [hcs]
        rintro (rfl | h2)
        · exact no2 ⟨r, hr, hl⟩
        · exact h1.2 h2
      · obtain ⟨v, hv, v', hv', h2⟩ := h'
        exact ⟨v, hv, v', hv', h2.mono sub1⟩
    s₁ := by
      rw [hcs]; rintro l (rfl | hl)
      · exact hlX
      · exact R.s₁ hl
    s₂ := fun l hl => ⟨(R.s₂ hl).1, by
      rw [hcs]; rintro (rfl | h2)
      · exact no2 hl
      · exact (R.s₂ hl).2 h2⟩
    n₁ := by
      simp only [List.flatten_cons, List.singleton_append, List.map_cons, List.nodup_cons]
      refine ⟨fun h => no1 ?_, R.n₁⟩
      obtain ⟨v, hv, h⟩ := List.mem_map.1 h
      obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      exact ⟨r, hr, v, hv, h.symm⟩
    n₂ := R.n₂
    l₁ := fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact R.l₁ r hr
    l₂ := R.l₂
    h₂ := R.h₂
    t₁ := fun r hr v hv => by
      rcases List.mem_cons.1 hr with rfl | hr
      · rw [List.mem_singleton.1 hv]
        exact nm_mem.2 ⟨p, by simp, xp⟩
      · obtain ⟨q, hq, h⟩ := nm_mem.1 (R.t₁ r hr v hv)
        exact nm_mem.2 ⟨q, List.mem_cons_of_mem _ hq, h⟩
    t₂ := R.t₂ }

/-- **A row in the second class.** It runs from the stack `S` of the pieces `L`, and leaves the pieces `L'`. -/
theorem Rnd.row {L L' : List (Stack α)} (R : Rnd H X₀ E₀ U (L ++ F) T W D c₁ c₂ X E) {r : Row α} {S S' : Stack α}
    (hS : (S.map Prod.fst).Perm (nm L)) (hS2 : lkS L ⊆ links S) (hr : RunS r S S')
    (hc : cuts r ⊆ X) (hcL : cuts r ⊆ lkS L) (hn : (r.map cut).Nodup) (hr0 : r ≠ [] ∧ r.length ≤ 2)
    (hH : ∀ l ∈ contacts r, l ∈ H) (hd : Disjoint X E) (hL : (nm L').Perm (nm L))
    (hL2 : lkS L' = (lkS L \ cuts r) ∪ {l | l ∈ contacts r}) :
    Rnd H X₀ E₀ U F T (L ++ W) (L' ++ D) c₁ (r :: c₂) (X \ cuts r) (E ∪ {l | l ∈ contacts r}) := by
  have b : ∀ Q Z, (U ++ F ++ (Q ++ Z)).Perm (U ++ (Q ++ F) ++ Z) := fun Q Z => by
    have : (F ++ (Q ++ Z)).Perm (Q ++ (F ++ Z)) := by
      rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _
    simpa using this.append_left U
  have b' : ∀ Q Z, (U ++ (Q ++ F) ++ Z).Perm (Q ++ (U ++ F ++ Z)) := fun Q Z => by
    refine (b Q Z).symm.trans ?_
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right _
  have c : ∀ Z, (nm (U ++ F ++ (L' ++ Z))).Perm (nm (U ++ (L ++ F) ++ Z)) := fun Z => by
    refine (nm_perm ((b L' Z).trans (b' L' Z))).trans (.trans ?_ (nm_perm (b' L Z)).symm)
    rw [nm_append L', nm_append L]; exact hL.append_right _
  have fL : ∀ v ∈ r, v.1.1 ∈ nm L := fun v hv => (lkS_mem (hcL (cut_mem hv) : s(v.1, v.2) ∈ lkS L)).1
  have hX1 : X ⊆ X₀ \ cs c₁ := by rw [R.hX]; exact Set.sdiff_subset
  have LnW : ∀ a, a ∈ nm L → a ∉ nm W := fun a h h' => R.full₁.disj (a := a) (by
    rw [nm_append, nm_append]; simp [h]) h'
  have full1 : FullS (L ++ (U ++ F ++ W)) := R.full₁.of_perm (nm_perm (b' L W)).symm
  have Wr : Works (X₀ \ cs c₁ ∪ E₀) r := by
    refine ⟨fun l hl => .inl (hX1 (hc hl)), S ++ (U ++ F ++ W).flatten, S' ++ (U ++ F ++ W).flatten, ?_, ?_,
      run_below hr _⟩
    · have : ((S ++ (U ++ F ++ W).flatten).map Prod.fst).Perm (nm (L ++ (U ++ F ++ W))) := by
        rw [List.map_append, nm_append]; exact hS.append_right _
      exact ⟨this.nodup_iff.2 full1.1, fun a => this.mem_iff.2 (full1.2 a)⟩
    · intro l hl
      have := R.link₁ hl
      rw [lkS_perm (b' L W), lkS_append] at this
      rcases this with h | h
      · exact links_append_left _ (hS2 h)
      · exact links_append_right _ (lkS_real h)
  have hcs : cs (r :: c₂) = cuts r ∪ cs c₂ := cs_cons _ _
  have hct : ct (r :: c₂) = {l | l ∈ contacts r} ∪ ct c₂ := ct_cons _ _
  have hcE : Disjoint (cuts r) E := hd.mono_left hc
  exact {
    full₀ := R.full₀
    link₀ := R.link₀
    full₁ := R.full₁.of_perm (nm_perm (b L W))
    link₁ := by rw [lkS_perm (b L W)]; exact R.link₁
    full₂ := R.full₂.of_perm (c D)
    link₂ := by
      have e1 := R.link₂
      rw [lkS_perm (b' L D), lkS_append] at e1
      rw [lkS_perm ((b L' D).trans (b' L' D)), lkS_append, hL2]
      have full2 : FullS (L ++ (U ++ F ++ D)) := R.full₂.of_perm (nm_perm (b' L D)).symm
      have e2 : Disjoint (lkS (U ++ F ++ D)) (cuts r) := by
        rw [Set.disjoint_left]
        intro l h1 h2
        have h3 := hcL h2
        induction l with
        | h e f => exact full2.disj (lkS_mem h3).1 (lkS_mem h1).1
      ext l
      have e3 := Set.ext_iff.1 e1 l
      have e4 : l ∈ lkS (U ++ F ++ D) → l ∉ cuts r := fun h1 h2 => Set.disjoint_left.1 e2 h1 h2
      have e5 : l ∈ cuts r → l ∉ E := fun h1 h2 => Set.disjoint_left.1 hcE h1 h2
      simp only [Set.mem_union, Set.mem_sdiff] at e3 ⊢
      tauto
    hX := by
      rw [R.hX, hcs]; ext l
      simp only [Set.mem_sdiff, Set.mem_union]; tauto
    hE := by
      rw [R.hE, hct]; ext l
      simp only [Set.mem_union]; tauto
    cl₁ := R.cl₁
    cl₂ := by
      refine ⟨?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact Wr
        · exact R.cl₂.1 r' hr'
      · rw [List.pairwise_cons]
        refine ⟨fun r' hr' => ?_, R.cl₂.2⟩
        refine no_meet R.full₁ R.link₁ (fun v hv => ?_) (R.t₂ r' hr')
        rw [nm_append, nm_append]; simp [fL v hv]
    s₁ := R.s₁
    s₂ := by
      rw [hcs]; exact Set.union_subset (hc.trans hX1) R.s₂
    n₁ := R.n₁
    n₂ := by
      rw [List.flatten_cons, List.map_append, List.nodup_append]
      refine ⟨hn, R.n₂, ?_⟩
      rintro _ ha _ hb rfl
      obtain ⟨v, hv, h⟩ := List.mem_map.1 ha
      obtain ⟨w, hw, h'⟩ := List.mem_map.1 hb
      obtain ⟨r', hr', hw⟩ := List.mem_flatten.1 hw
      have h1 : cut v ∈ X := hc (cut_mem hv)
      rw [R.hX] at h1
      exact h1.2 ⟨r', hr', w, hw, by rw [h, h']⟩
    l₁ := R.l₁
    l₂ := fun r' hr' => by
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact hr0
      · exact R.l₂ r' hr'
    h₂ := by
      rw [hct]; exact Set.union_subset hH R.h₂
    t₁ := R.t₁
    t₂ := fun r' hr' v hv => by
      rw [nm_append]
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact List.mem_append_left _ (fL v hv)
      · exact List.mem_append_right _ (R.t₂ r' hr' v hv) }

end Pancake.FT
