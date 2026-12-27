import PancakeBounds.BurntCount
import PancakeBounds.PlanMain

/-!
# A plan for burnt pancakes with bounded trees of rows

The links `F` are kept. An item is a chosen end `x`, with the row `[(p (q x), q x), (x, p x)]`, or a single link. The
pancake of `x` and the one that is linked to it by `F`, if any, form a kept block, with the ends `x` and `far x`. The
row of `x` works as soon as the link at `far x` is cut: then the kept block is a piece of its own. The item that cuts
this link is the parent of `x`. If no `far x` carries a chosen contact, every item has at most four children, and a
rank that is bounded by the size of a block of the stack makes the trees small. A tree is one operation.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

namespace Burnt

/-- the row of an item -/
noncomputable def gr (p q : End α → End α) : End α ⊕ Sym2 (End α) → Row α
  | .inl x => [(p (q x), q x), (x, p x)]
  | .inr l => [l.out]

/-- the links that an item cuts -/
def gl (p q : End α → End α) : End α ⊕ Sym2 (End α) → List (Sym2 (End α))
  | .inl x => [s(p (q x), q x), s(x, p x)]
  | .inr l => [l]

variable {p q : End α → End α}

theorem gr_gl (i) : (gr p q i).map cut = gl p q i := by
  cases i with
  | inl x => rfl
  | inr l => simp [gr, gl, cut_out]

theorem gr_flat (J : List (End α ⊕ Sym2 (End α))) :
    (J.map (gr p q)).flatten.map cut = J.flatMap (gl p q) := by
  induction J with
  | nil => rfl
  | cons i J ih => rw [List.map_cons, List.flatten_cons, List.map_append, ih, gr_gl, List.flatMap_cons]

theorem mem_cuts_gr {i} {l : Sym2 (End α)} : l ∈ cuts (gr p q i) ↔ l ∈ gl p q i := by
  rw [← gr_gl, List.mem_map]
  exact ⟨fun ⟨v, h, e⟩ => ⟨v, h, e.symm⟩, fun ⟨v, h, e⟩ => ⟨v, h, e.symm⟩⟩

theorem contact_gr {i} {l : Sym2 (End α)} (hl : l ∈ contacts (gr p q i)) : ∃ x, i = .inl x ∧ l = s(q x, x) := by
  cases i with
  | inl x => exact ⟨x, rfl, by simpa [gr, contacts] using hl⟩
  | inr l' => simp [gr, contacts] at hl

theorem gr_length (i) : (gr p q i).length ≤ 2 := by
  cases i <;> simp [gr]

/-- what a list of items needs -/
structure Gok (G F : Links α) (far p q : End α → End α) (J : List (End α ⊕ Sym2 (End α))) : Prop where
  keep : F ⊆ G
  nodup : J.Nodup
  sub : ∀ i ∈ J, ∀ l ∈ gl p q i, l ∈ G \ F
  own : ∀ i ∈ J, (gl p q i).Nodup
  disj : ∀ i ∈ J, ∀ j ∈ J, ∀ l, l ∈ gl p q i → l ∈ gl p q j → i = j
  new : ∀ x, .inl x ∈ J → s(q x, x) ∉ G
  ne : ∀ x, .inl x ∈ J → (q x).1 ≠ x.1
  low : ∀ x y, .inl x ∈ J → .inl y ∈ J → far x ≠ y ∧ far x ≠ q y
  free : ∀ x, .inl x ∈ J → ∀ f, s(far x, f) ∉ F
  far_eq : ∀ x, .inl x ∈ J → far x = lower x ∨ ∃ u, s(lower x, u) ∈ F ∧ far x = lower u

/-- the link at the other end of the kept block of a chosen end is cut before -/
def Guarded (G : Links α) (far p q : End α → End α) (J : List (End α ⊕ Sym2 (End α))) : Prop :=
  ∀ x f, .inl x ∈ J → s(far x, f) ∈ G → ∃ i, [i, .inl x].Sublist J ∧ s(far x, f) ∈ gl p q i

/-- the pancake `a` lies in the kept block of `x` -/
def InB (far : End α → End α) (x : End α) (a : α) : Prop := a = x.1 ∨ a = (far x).1

variable {G F : Links α} {far : End α → End α} {J : List (End α ⊕ Sym2 (End α))}

theorem Gok.mono (h : Gok G F far p q J) {J' : List (End α ⊕ Sym2 (End α))} (h1 : J'.Nodup)
    (h2 : ∀ i ∈ J', i ∈ J) : Gok G F far p q J' :=
  ⟨h.keep, h1, fun i hi => h.sub i (h2 i hi), fun i hi => h.own i (h2 i hi),
    fun i hi j hj => h.disj i (h2 i hi) j (h2 j hj), fun x hx => h.new x (h2 _ hx), fun x hx => h.ne x (h2 _ hx),
    fun x y hx hy => h.low x y (h2 _ hx) (h2 _ hy), fun x hx => h.free x (h2 _ hx),
    fun x hx => h.far_eq x (h2 _ hx)⟩

theorem Gok.proper (h : Gok G F far p q J) : Proper G (J.map (gr p q)) where
  nodup := by
    rw [gr_flat, List.nodup_flatMap]
    refine ⟨h.own, h.nodup.imp_of_mem fun {i j} hi hj hij => ?_⟩
    exact List.disjoint_left.2 fun l h1 h2 => hij (h.disj i hi j hj l h1 h2)
  sub r hr l hl := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact (h.sub i hi l (mem_cuts_gr.1 hl)).1
  new r hr l hl := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    obtain ⟨x, rfl, rfl⟩ := contact_gr hl
    exact h.new x hi
  nonempty r hr := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    cases i <;> simp [gr]

/-- a link at a kept block is at one of its two ends or inside -/
theorem Gok.touch (h : Gok G F far p q J) (hM : IsMatching G) {x e f : End α} (hx : .inl x ∈ J)
    (hef : s(e, f) ∈ G) (he : InB far x e.1) : e = x ∨ e = far x ∨ (s(e, f) ∈ F ∧ InB far x f.1) := by
  rcases h.far_eq x hx with h1 | ⟨u, h1, h2⟩
  · have : e.1 = x.1 := he.elim id fun h' => by rw [h', h1]; rfl
    rcases eq_or_lower_end this with h3 | h3
    · exact .inl h3
    · exact .inr (.inl (h3.trans h1.symm))
  · rcases he with he | he
    · rcases eq_or_lower_end he with h3 | h3
      · exact .inl h3
      · subst h3
        have := hM.1 _ _ _ hef (h.keep h1)
        subst this
        exact .inr (.inr ⟨h1, .inr (by rw [h2]; rfl)⟩)
    · rcases eq_or_lower_end he with h3 | h3
      · exact .inr (.inl h3)
      · rw [h2, lower_lower_end] at h3
        subst h3
        have h1' : s(e, lower x) ∈ F := by rwa [Sym2.eq_swap]
        have := hM.1 _ _ _ hef (h.keep h1')
        subst this
        exact .inr (.inr ⟨h1', .inl rfl⟩)

/-- an end of a cut link lies at a kept block only as one of its two ends -/
theorem Gok.touch' (h : Gok G F far p q J) (hM : IsMatching G) {x e f : End α} (hx : .inl x ∈ J)
    (hef : s(e, f) ∈ G \ F) (he : InB far x e.1) : e = x ∨ e = far x := by
  rcases h.touch hM hx hef.1 he with h1 | h1 | h1
  · exact .inl h1
  · exact .inr h1
  · exact absurd h1.1 hef.2

theorem Gok.sub1 (h : Gok G F far p q J) {x} (hx : .inl x ∈ J) : s(x, p x) ∈ G \ F := h.sub _ hx _ (by simp [gl])
theorem Gok.sub2 (h : Gok G F far p q J) {x} (hx : .inl x ∈ J) : s(q x, p (q x)) ∈ G \ F := by
  rw [Sym2.eq_swap]; exact h.sub _ hx _ (by simp [gl])

/-- the contact of `y` is not at the kept block of another chosen end -/
theorem Gok.contact_off (h : Gok G F far p q J) (hM : IsMatching G) {x y : End α} (hx : .inl x ∈ J)
    (hy : .inl y ∈ J) (hne : x ≠ y) : ¬ InB far x y.1 ∧ ¬ InB far x (q y).1 := by
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rcases h.touch' hM hx (h.sub1 hy) h1 with h2 | h2
    · exact hne h2.symm
    · exact (h.low x y hx hy).1 h2.symm
  · rcases h.touch' hM hx (h.sub2 hy) h1 with h2 | h2
    · exact hne (Sum.inl_injective (h.disj _ hx _ hy s(x, p x) (by simp [gl]) (by simp [gl, h2, Sym2.eq_swap])))
    · exact (h.low x y hx hy).2 h2.symm

theorem Gok.uniq (h : Gok G F far p q J) (hM : IsMatching G) {x y : End α} (hx : .inl x ∈ J)
    (hy : .inl y ∈ J) {a : α} (h1 : InB far x a) (h2 : InB far y a) : x = y := by
  by_contra hne
  rcases h1 with rfl | h1
  · exact (h.contact_off hM hy hx (Ne.symm hne)).1 h2
  rcases h2 with rfl | h2
  · exact (h.contact_off hM hx hy hne).1 (.inr h1)
  rcases h.far_eq x hx with e | ⟨u, e, e'⟩
  · refine (h.contact_off hM hy hx (Ne.symm hne)).1 (.inr ?_)
    rw [← h2, h1, e]; rfl
  rcases h.far_eq y hy with g | ⟨w, g, g'⟩
  · refine (h.contact_off hM hx hy hne).1 (.inr ?_)
    rw [← h1, h2, g]; rfl
  rcases eq_or_lower_end (h1.symm.trans h2) with k | k
  · rw [e', g'] at k
    have k : u = w := by rw [← lower_lower_end u, k, lower_lower_end]
    subst k
    have := hM.1 u (lower x) (lower y) (by rw [Sym2.eq_swap]; exact h.keep e) (by rw [Sym2.eq_swap]; exact h.keep g)
    exact hne (by rw [← lower_lower_end x, this, lower_lower_end])
  · rw [g', lower_lower_end] at k
    exact h.free x hx (lower y) (by rw [k, Sym2.eq_swap]; exact g)

theorem before_of_sublist {β : Type*} {i x : β} {J₁ J₂ : List β} (hn : (J₁ ++ x :: J₂).Nodup)
    (h : [i, x].Sublist (J₁ ++ x :: J₂)) : i ∈ J₁ := by
  have h1 := (List.nodup_append.1 hn)
  have h2 : x ∉ J₂ := (List.nodup_cons.1 h1.2.1).1
  have h3 : x ∉ J₁ := fun h => h1.2.2 _ h _ List.mem_cons_self rfl
  obtain ⟨l₁, l₂, e, a, b⟩ := List.sublist_append_iff.1 h
  rcases l₁ with _ | ⟨u, _ | ⟨w, l₁⟩⟩
  · simp only [List.nil_append] at e
    subst e
    rcases b with _ | b | b
    · exact absurd (List.Sublist.subset ‹_› (by simp)) h2
    · exact absurd (List.Sublist.subset ‹_› (by simp)) h2
  · simp only [List.cons_append, List.cons.injEq] at e
    rw [e.1]; exact a.subset (by simp)
  · simp only [List.cons_append, List.cons.injEq] at e
    exact absurd (a.subset (by simp [e.2.1])) h3

/-- **The rows work** if the list is guarded. -/
theorem Gok.workAll [DecidableEq α] (h : Gok G F far p q J) (hg : Guarded G far p q J) {T : Stack α} (hT : Full T)
    (hG : Realizes T G) : WorkAll G (J.map (gr p q)) := by
  refine workAll_of h.proper hT hG ?_
  intro rs₁ r rs₂ hsp T' hT' hG'
  have hMG := matching_of_realizes hT hG
  have hM := matching_of_realizes hT' hG'
  obtain ⟨J₁, J₃, rfl, rfl, h3⟩ := List.map_eq_append_iff.1 hsp
  obtain ⟨i, J₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h3
  have hi : i ∈ J₁ ++ i :: J₂ := by simp
  have nJ : i ∉ J₁ := fun h' => (List.nodup_append.1 h.nodup).2.2 _ h' _ List.mem_cons_self rfl
  have hsub : cuts (gr p q i) ⊆ afterRows G (J₁.map (gr p q)) := by
    intro l hl
    have hl := mem_cuts_gr.1 hl
    refine Or.inl ⟨(h.sub i hi l hl).1, ?_⟩
    rintro ⟨r', hr', hl'⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr'
    exact nJ (h.disj i hi j (by simp [hj]) l hl (mem_cuts_gr.1 hl') ▸ hj)
  cases i with
  | inr l => exact works_one hT' hG' _ (hsub ⟨_, by simp [gr], rfl⟩)
  | inl x =>
    set H := afterRows G (J₁.map (gr p q)) with hH
    have own := h.own _ hi
    simp only [gl, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_true] at own
    have c2 : s(p (q x), q x) ∈ G := (h.sub _ hi _ (by simp [gl])).1
    have c3 : s(x, p x) ∈ G := (h.sub1 hi).1
    have guard : ∀ f, s(far x, f) ∈ G → s(far x, f) ∉ gl p q (.inl x) ∧ ∃ j ∈ J₁, s(far x, f) ∈ gl p q j := by
      intro f hf
      obtain ⟨j, hj, hl⟩ := hg x f hi hf
      have hj := before_of_sublist h.nodup hj
      exact ⟨fun h' => nJ (h.disj j (by simp [hj]) _ hi _ hl h' ▸ hj), j, hj, hl⟩
    -- no link leads out of the kept block
    have alone : ∀ e f : End α, s(e, f) ∈ H \ cuts [(p (q x), q x), (x, p x)] → InB far x e.1 → InB far x f.1 := by
      rintro e f ⟨h1, h2⟩ he
      rcases h1 with ⟨h1, h3⟩ | ⟨r, hr, h1⟩
      · rcases h.touch hMG hi h1 he with rfl | rfl | h4
        · refine absurd ⟨(e, p e), by simp, ?_⟩ h2
          rw [hMG.1 _ _ _ h1 c3]; rfl
        · obtain ⟨-, j, hj, hl⟩ := guard f h1
          exact absurd ⟨_, List.mem_map_of_mem hj, mem_cuts_gr.2 hl⟩ h3
        · exact h4.2
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
        obtain ⟨y, rfl, h4⟩ := contact_gr h1
        have := h.contact_off hMG hi (y := y) (by simp [hj]) (by rintro rfl; exact nJ hj)
        rcases Sym2.eq_iff.1 h4 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd he this.2
        · exact absurd he this.1
    have iso : ∀ a, SamePiece (H \ cuts [(p (q x), q x), (x, p x)]) x.1 a → InB far x a := by
      intro a ha
      have := SamePiece.const (fun a => InB far x a) (fun e f hef => propext
        ⟨fun h => alone e f hef h, fun h => alone f e (by rwa [Sym2.eq_swap]) h⟩) ha
      exact this.mp (.inl rfl)
    refine works_two hT' hG' _ _ _ _ hsub (by simpa [cut] using own) ?_
    rintro ⟨k, b⟩ hk hp
    have hp := iso _ hp
    fin_cases k <;> cases b
    · have hp : InB far x (p (q x)).1 := hp
      rcases h.touch' hMG hi (h.sub _ hi s(p (q x), q x) (by simp [gl])) hp with h5 | h5
      · rw [h5] at c2 own
        rw [hMG.1 _ _ _ c3 c2] at own
        exact own rfl
      · exact (guard (q x) (h5 ▸ c2)).1 (by simp [gl, h5])
    · have hp : InB far x (q x).1 := hp
      rcases h.touch' hMG hi (h.sub2 hi) hp with h5 | h5
      · exact h.ne x hi (congrArg Prod.fst h5)
      · exact (h.low x x hi hi).2 h5.symm
    · exact hk rfl
    · have hp : InB far x (p x).1 := hp
      rcases h.touch' hMG hi (f := x) (by rw [Sym2.eq_swap]; exact h.sub1 hi) hp with h5 | h5
      · exact link_ne hT (hG c3) (congrArg Prod.fst h5).symm
      · rw [Sym2.eq_swap, h5] at c3
        exact (guard x c3).1 (by simp [gl, ← h5, Sym2.eq_swap])

/-- **Conflicts stay in one block.** -/
theorem Gok.conf_of_meet (h : Gok G F far p q J) (hMG : IsMatching G) {blk : α → ℕ}
    (hb : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1) {A : List (End α ⊕ Sym2 (End α))} (hA : A.Nodup)
    (hAJ : ∀ i ∈ A, i ∈ J) (hgA : Guarded G far p q A) {i j} (hi : i ∈ J) (hj : j ∈ J) (hiA : i ∉ A) (hjA : j ∉ A)
    (hm : Meet (performAll G (A.map (gr p q))) (gr p q i) (gr p q j)) :
    ∃ v ∈ gr p q i, ∃ v' ∈ gr p q j, blk v.1.1 = blk v'.1.1 := by
  classical
  have hs := h.mono hA hAJ
  rw [performAll_eq_afterRows hs.proper] at hm
  obtain ⟨v, hv, v', hv', hm⟩ := hm
  let φ : α → ℕ := fun a => if h : ∃ x : End α, .inl x ∈ A ∧ InB far x a then blk (q h.choose).1 else blk a
  have φ1 : ∀ x : End α, .inl x ∈ A → ∀ a, InB far x a → φ a = blk (q x).1 := by
    intro x hx a ha
    have hh : ∃ y : End α, .inl y ∈ A ∧ InB far y a := ⟨x, hx, ha⟩
    have : φ a = blk (q hh.choose).1 := dite_eq_left hh
    rw [this, hs.uniq hMG hh.choose_spec.1 hx hh.choose_spec.2 ha]
  have φ2 : ∀ a, (∀ x : End α, .inl x ∈ A → ¬ InB far x a) → φ a = blk a := by
    intro a ha
    exact dite_eq_right fun ⟨x, h1, h2⟩ => ha x h1 h2
  have at' : ∀ e f : End α, s(e, f) ∈ G → (∀ i ∈ A, s(e, f) ∉ gl p q i) → ∀ x, .inl x ∈ A → InB far x e.1 →
      s(e, f) ∈ F ∧ InB far x f.1 := by
    intro e f hef hn x hx he
    rcases hs.touch hMG hx hef he with rfl | rfl | h4
    · refine absurd ?_ (hn _ hx)
      rw [hMG.1 _ _ _ hef (hs.sub1 hx).1]; simp [gl]
    · obtain ⟨k, hk, hl⟩ := hgA x f hx hef
      exact absurd hl (hn k (hk.subset (by simp)))
    · exact h4
  have uncut : ∀ e f : End α, s(e, f) ∈ G \ F → (∀ i ∈ A, s(e, f) ∉ gl p q i) → φ e.1 = blk e.1 :=
    fun e f hef hn => φ2 _ fun x hx he => hef.2 (at' e f hef.1 hn x hx he).1
  have key := SamePiece.const φ (fun e f hef => ?_) hm
  · refine ⟨v, hv, v', hv', ?_⟩
    have c1 : s(v.1, v.2) ∈ gl p q i := mem_cuts_gr.1 ⟨v, hv, rfl⟩
    have c2 : s(v'.1, v'.2) ∈ gl p q j := mem_cuts_gr.1 ⟨v', hv', rfl⟩
    rwa [uncut _ _ (h.sub i hi _ c1) fun k hk hc => hiA (h.disj _ hi _ (hAJ _ hk) _ c1 hc ▸ hk),
      uncut _ _ (h.sub j hj _ c2) fun k hk hc => hjA (h.disj _ hj _ (hAJ _ hk) _ c2 hc ▸ hk)] at key
  · rcases hef with ⟨h1, h2⟩ | ⟨r₀, hr₀, h1⟩
    · have h3 : ∀ i ∈ A, s(e, f) ∉ gl p q i := fun i hi hc =>
        h2 ⟨_, List.mem_map_of_mem hi, mem_cuts_gr.2 hc⟩
      have h1' : s(f, e) ∈ G := by rwa [Sym2.eq_swap]
      have h3' : ∀ i ∈ A, s(f, e) ∉ gl p q i := by rwa [Sym2.eq_swap]
      by_cases hx : ∃ x, .inl x ∈ A ∧ InB far x e.1
      · obtain ⟨x, hx, he⟩ := hx
        rw [φ1 x hx _ he, φ1 x hx _ (at' e f h1 h3 x hx he).2]
      by_cases hy : ∃ x, .inl x ∈ A ∧ InB far x f.1
      · obtain ⟨x, hy, he⟩ := hy
        exact absurd ⟨x, hy, (at' f e h1' h3' x hy he).2⟩ hx
      push Not at hx hy
      rw [φ2 _ hx, φ2 _ hy, hb e f h1]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr₀
      obtain ⟨x, rfl, h4⟩ := contact_gr h1
      have h5 : φ (q x).1 = blk (q x).1 := by
        refine φ2 _ fun y hy hyx => ?_
        by_cases hxy : y = x
        · subst hxy
          rcases hs.touch' hMG hk (hs.sub2 hk) hyx with h6 | h6
          · exact hs.ne y hk (congrArg Prod.fst h6)
          · exact (hs.low y y hk hk).2 h6.symm
        · exact (hs.contact_off hMG hy hk hxy).2 hyx
      rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h5, φ1 _ hk _ (.inl rfl)]
      · rw [h5, φ1 _ hk _ (.inl rfl)]

/-! ### Bounded trees -/

/-- A parent map on a finite set, with a rank that goes down and at most `c` items over each item, splits the set into
lists of bounded length in which every item comes after its parent. -/
theorem exists_trees {I : Type} [DecidableEq I] (S : Finset I) (par : I → I) (rk : I → ℕ) {N c : ℕ}
    (h1 : ∀ i ∈ S, par i ∈ S) (h2 : ∀ i ∈ S, par i ≠ i → rk (par i) < rk i) (h3 : ∀ i ∈ S, rk i < N)
    (h4 : ∀ j ∈ S, (S.filter fun i => par i = j).card ≤ c) :
    ∃ (R : Finset I) (F : I → List I), (∀ i, i ∈ S ↔ ∃ r ∈ R, i ∈ F r) ∧ (∀ r ∈ R, (F r).Nodup) ∧
      (∀ r ∈ R, ∀ r' ∈ R, ∀ i, i ∈ F r → i ∈ F r' → r = r') ∧ (∀ r ∈ R, (F r).length ≤ c ^ N) ∧
      ∀ r ∈ R, ∀ i ∈ F r, par i ≠ i → [par i, i].Sublist (F r) := by
  have mem : ∀ k, ∀ i ∈ S, par^[k] i ∈ S := by
    intro k
    induction k with
    | zero => intro i hi; exact hi
    | succ k ih => intro i hi; rw [Function.iterate_succ_apply]; exact ih _ (h1 i hi)
  have down : ∀ k, ∀ i ∈ S, par (par^[k] i) = par^[k] i ∨ rk (par^[k] i) + k ≤ rk i := by
    intro k
    induction k with
    | zero => intro i _; exact .inr le_rfl
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      by_cases h : par (par^[k] i) = par^[k] i
      · left; rw [h, h]
      · have := h2 _ (mem k i hi) h
        rcases ih i hi with h' | h'
        · exact absurd h' h
        · right; omega
  have fix : ∀ i ∈ S, par (par^[N] i) = par^[N] i := fun i hi =>
    (down N i hi).resolve_right fun h => by have := h3 i hi; omega
  have size : ∀ k r, r ∈ S → (S.filter fun i => par^[k] i = r).card ≤ c ^ k := by
    intro k
    induction k with
    | zero =>
      intro r _
      refine (Finset.card_le_card (t := {r}) fun i hi => ?_).trans (by simp)
      exact Finset.mem_singleton.2 (Finset.mem_filter.1 hi).2
    | succ k ih =>
      intro r hr
      rw [pow_succ]
      refine le_trans (Finset.card_le_card (t := (S.filter fun i => par^[k] i = r).biUnion fun j =>
        S.filter fun i => par i = j) fun i hi => ?_) ((Finset.card_biUnion_le_card_mul _ _ c fun j hj =>
          h4 j (Finset.mem_filter.1 hj).1).trans (Nat.mul_le_mul_right _ (ih r hr)))
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hi
      rw [Function.iterate_succ_apply] at b
      exact Finset.mem_biUnion.2 ⟨par i, Finset.mem_filter.2 ⟨h1 i a, b⟩, Finset.mem_filter.2 ⟨a, rfl⟩⟩
  let F : I → List I := fun r => (S.filter fun i => par^[N] i = r).toList.insertionSort fun i j => rk i ≤ rk j
  have hF : ∀ r i, i ∈ F r ↔ i ∈ S ∧ par^[N] i = r := fun r i => by simp [F]
  have : Std.Total fun i j : I => rk i ≤ rk j := ⟨fun i j => le_total _ _⟩
  have : IsTrans I fun i j : I => rk i ≤ rk j := ⟨fun i j k => le_trans⟩
  have hS : ∀ r, (F r).Pairwise fun i j => rk i ≤ rk j := fun r => List.pairwise_insertionSort _ _
  refine ⟨S.filter fun i => par i = i, F, fun i => ⟨fun hi => ?_, ?_⟩, fun r _ => ?_, ?_, fun r hr => ?_, ?_⟩
  · exact ⟨_, Finset.mem_filter.2 ⟨mem N i hi, fix i hi⟩, (hF _ _).2 ⟨hi, rfl⟩⟩
  · rintro ⟨r, -, hi⟩; exact ((hF _ _).1 hi).1
  · exact (List.perm_insertionSort _ _).nodup_iff.2 (Finset.nodup_toList _)
  · intro r _ r' _ i hi hi'
    exact ((hF _ _).1 hi).2.symm.trans ((hF _ _).1 hi').2
  · rw [(List.perm_insertionSort _ _).length_eq, Finset.length_toList]
    exact size N r (Finset.mem_filter.1 hr).1
  · intro r _ i hi hne
    obtain ⟨a, b⟩ := (hF _ _).1 hi
    have hp : par i ∈ F r := (hF _ _).2 ⟨h1 i a, by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', fix i a, b]⟩
    have hlt := h2 i a hne
    have hs := hS r
    obtain ⟨l₁, l₂, e⟩ := List.mem_iff_append.1 hi
    rw [e] at hp hs ⊢
    rcases List.mem_append.1 hp with h | h
    · exact (List.singleton_sublist.2 h).append (List.singleton_sublist.2 (by simp))
    · rcases List.mem_cons.1 h with h | h
      · exact absurd h hne
      · have := List.rel_of_pairwise_cons (List.pairwise_append.1 hs).2.1 h
        omega

/-! ### The plan -/

/-- **The plan.** It keeps `F` and makes the links `s(q x, x)` for the chosen ends `x ∈ X`. The number `room` goes down
along a block. -/
theorem guard_plan [Fintype α] [DecidableEq α] {G F : Links α} {T : Stack α} (hT : Full T) (hG : G ⊆ links T)
    (hF : F ⊆ G) (far p q : End α → End α) (X : Finset (End α))
    (own : ∀ x ∈ X, (gl p q (.inl x)).Nodup) (sub : ∀ x ∈ X, ∀ l ∈ gl p q (.inl x), l ∈ G \ F)
    (new : ∀ x ∈ X, s(q x, x) ∉ G) (ne : ∀ x ∈ X, (q x).1 ≠ x.1)
    (disj : ∀ x ∈ X, ∀ y ∈ X, ∀ l, l ∈ gl p q (.inl x) → l ∈ gl p q (.inl y) → x = y)
    (low : ∀ x ∈ X, ∀ y ∈ X, far x ≠ y ∧ far x ≠ q y) (free : ∀ x ∈ X, ∀ f, s(far x, f) ∉ F)
    (far_eq : ∀ x ∈ X, far x = lower x ∨ ∃ u, s(lower x, u) ∈ F ∧ far x = lower u) {K : ℕ}
    (room : End α → ℕ) (hr : ∀ e f : End α, s(lower e, f) ∈ G → room f < room e) (hrK : ∀ e, room e ≤ K)
    (hX : ∀ x ∈ X, room x ≤ room (q x))
    (blk : α → ℕ) (hb : ∀ e f : End α, s(e, f) ∈ G → blk e.1 = blk f.1)
    (hK : ∀ c, {a | blk a = c}.ncard ≤ K) :
    ∃ ops, IsPlan G F {l | ∃ x ∈ X, l = s(q x, x)} ops ∧
      Flexible G ops (5 ^ (K + 2) * 2) (5 ^ (K + 2) * 2 * (2 * K)) := by
  classical
  have hMG := matching_of_realizes hT hG
  let R : Finset (Sym2 (End α)) := (Set.toFinite {l | l ∈ G \ F ∧ ∀ x ∈ X, l ∉ gl p q (.inl x)}).toFinset
  have hR : ∀ l, l ∈ R ↔ l ∈ G \ F ∧ ∀ x ∈ X, l ∉ gl p q (.inl x) := fun l => by simp [R]
  let S : Finset (End α ⊕ Sym2 (End α)) := X.disjSum R
  have S1 : ∀ x, .inl x ∈ S ↔ x ∈ X := fun x => by simp [S]
  have S2 : ∀ l, .inr l ∈ S ↔ l ∈ R := fun x => by simp [S]
  have ok : Gok G F far p q S.toList := by
    refine ⟨hF, S.nodup_toList, ?_, ?_, ?_, fun x hx => new x ((S1 x).1 (Finset.mem_toList.1 hx)),
      fun x hx => ne x ((S1 x).1 (Finset.mem_toList.1 hx)),
      fun x y hx hy => low x ((S1 x).1 (Finset.mem_toList.1 hx)) y ((S1 y).1 (Finset.mem_toList.1 hy)),
      fun x hx => free x ((S1 x).1 (Finset.mem_toList.1 hx)),
      fun x hx => far_eq x ((S1 x).1 (Finset.mem_toList.1 hx))⟩
    all_goals simp only [Finset.mem_toList]
    · rintro (x | l') hi l hl
      · exact sub x ((S1 x).1 hi) l hl
      · rw [List.mem_singleton.1 hl]; exact ((hR _).1 ((S2 _).1 hi)).1
    · rintro (x | l) hi
      · exact own x ((S1 x).1 hi)
      · simp [gl]
    · rintro (x | l₁) hi (y | l₂) hj l hl hl'
      · rw [disj x ((S1 x).1 hi) y ((S1 y).1 hj) l hl hl']
      · rw [List.mem_singleton.1 hl'] at hl
        exact absurd hl (((hR _).1 ((S2 _).1 hj)).2 x ((S1 x).1 hi))
      · rw [List.mem_singleton.1 hl] at hl'
        exact absurd hl' (((hR _).1 ((S2 _).1 hi)).2 y ((S1 y).1 hj))
      · rw [← List.mem_singleton.1 hl, ← List.mem_singleton.1 hl']
  have cover : ∀ l ∈ G \ F, ∃ i ∈ S, l ∈ gl p q i := by
    intro l hl
    by_cases h : ∃ x ∈ X, l ∈ gl p q (.inl x)
    · obtain ⟨x, hx, h⟩ := h
      exact ⟨.inl x, (S1 x).2 hx, h⟩
    · push Not at h
      exact ⟨.inr l, (S2 l).2 ((hR l).2 ⟨hl, h⟩), by simp [gl]⟩
  -- ranks and parents
  let rk : End α ⊕ Sym2 (End α) → ℕ := fun i => i.elim (fun x => room x + 1) fun _ => 0
  have parent : ∀ i ∈ S, ∃ j ∈ S, (j ≠ i → rk j < rk i) ∧
      (j = i ∨ ∃ x f, i = .inl x ∧ s(far x, f) ∈ gl p q j) ∧
      ∀ x f, i = .inl x → s(far x, f) ∈ G → j ≠ i ∧ s(far x, f) ∈ gl p q j := by
    rintro (x | l) hi
    · by_cases h : ∃ f, s(far x, f) ∈ G
      · obtain ⟨f, hf⟩ := h
        obtain ⟨j, hj, hl⟩ := cover _ ⟨hf, free x ((S1 x).1 hi) f⟩
        have hlt : rk j < rk (.inl x) := by
          cases j with
          | inr l => simp [rk]
          | inl y =>
            have hx := (S1 x).1 hi
            have hy := (S1 y).1 hj
            have h1 : room f < room x := by
              rcases far_eq x hx with e | ⟨u, e, e'⟩
              · exact hr _ _ (e ▸ hf)
              · exact (hr _ _ (e' ▸ hf)).trans (hr _ _ (hF e))
            have h2 : f = y ∨ f = q y := by
              simp only [gl, List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with hl | hl <;> rcases Sym2.eq_iff.1 hl with ⟨a, b⟩ | ⟨a, b⟩
              · exact .inr b
              · exact absurd a (low x hx y hy).2
              · exact absurd a (low x hx y hy).1
              · exact .inl b
            have h3 : room y ≤ room f := by
              rcases h2 with rfl | rfl
              · exact le_rfl
              · exact hX y hy
            simp only [rk, Sum.elim_inl]; omega
        refine ⟨j, hj, fun _ => hlt, .inr ⟨x, f, rfl, hl⟩, ?_⟩
        rintro x' f' ⟨⟩ hf'
        refine ⟨fun e => by rw [e] at hlt; omega, ?_⟩
        rwa [hMG.1 _ _ _ hf' hf]
      · exact ⟨_, hi, fun h => absurd rfl h, .inl rfl, fun x' f e hf => by cases e; exact absurd ⟨f, hf⟩ h⟩
    · exact ⟨_, hi, fun h => absurd rfl h, .inl rfl, fun x f e => by cases e⟩
  choose! par a1 a2 a3 a4 using parent
  obtain ⟨Rt, W, b1, b2, b3, b4, b5⟩ := exists_trees S par rk (N := K + 2) (c := 5) a1 a2
    (by
      rintro (x | l) -
      · have := hrK x; simp only [rk, Sum.elim_inl]; omega
      · simp [rk])
    (by
      intro j _
      let en : List (End α) := (gr p q j).flatMap fun v => [v.1, v.2]
      have hen : en.length ≤ 4 := by cases j <;> simp [en, gr]
      refine (Finset.card_le_card (t := insert j ((X.filter fun x => far x ∈ en.toFinset).image .inl)) fun i hi => ?_).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans
          ((Finset.card_le_card_of_injOn far (fun x hx => (Finset.mem_filter.1 hx).2) fun x hx y hy e =>
            ok.uniq hMG (Finset.mem_toList.2 ((S1 x).2 (Finset.mem_filter.1 hx).1))
              (Finset.mem_toList.2 ((S1 y).2 (Finset.mem_filter.1 hy).1)) (.inr rfl)
              (.inr (congrArg Prod.fst e))).trans ((List.toFinset_card_le _).trans hen)))))
      obtain ⟨hi, e⟩ := Finset.mem_filter.1 hi
      rcases a3 i hi with h | ⟨x, f, h, hl⟩
      · exact Finset.mem_insert.2 (.inl (h.symm.trans e))
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x, Finset.mem_filter.2
          ⟨(S1 x).1 (h ▸ hi), List.mem_toFinset.2 ?_⟩, h.symm⟩)
        rw [e] at hl
        obtain ⟨v, hv, e⟩ := mem_cuts_gr.2 hl
        refine List.mem_flatMap.2 ⟨v, hv, ?_⟩
        rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e])
  -- a list of whole trees
  have nod : ∀ A : List (End α ⊕ Sym2 (End α)), A.Nodup → (∀ r ∈ A, r ∈ Rt) → (A.map W).flatten.Nodup := by
    intro A hA hAR
    rw [← List.flatMap_def, List.nodup_flatMap]
    refine ⟨fun r hr => b2 r (hAR r hr), hA.imp_of_mem fun {r r'} hr hr' hne => ?_⟩
    exact List.disjoint_left.2 fun i h h' => hne (b3 r (hAR r hr) r' (hAR r' hr') i h h')
  have mem : ∀ A : List (End α ⊕ Sym2 (End α)), (∀ r ∈ A, r ∈ Rt) → ∀ i ∈ (A.map W).flatten, i ∈ S.toList := by
    intro A hAR i hi
    obtain ⟨l, hl, hi⟩ := List.mem_flatten.1 hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    exact Finset.mem_toList.2 ((b1 i).2 ⟨r, hAR r hr, hi⟩)
  have gd : ∀ A : List (End α ⊕ Sym2 (End α)), (∀ r ∈ A, r ∈ Rt) → Guarded G far p q (A.map W).flatten := by
    intro A hAR x f hx hf
    obtain ⟨l, hl, hi⟩ := List.mem_flatten.1 hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    have hxS := (b1 _).2 ⟨r, hAR r hr, hi⟩
    obtain ⟨c1, c2⟩ := a4 _ hxS x f rfl hf
    exact ⟨_, (b5 r (hAR r hr) _ hi c1).trans (List.sublist_flatten_of_mem hl), c2⟩
  let O : End α ⊕ Sym2 (End α) → List (Row α) := fun r => (W r).map (gr p q)
  have flatO : ∀ A : List (End α ⊕ Sym2 (End α)), (A.map O).flatten = (A.map W).flatten.map (gr p q) := by
    intro A
    rw [List.map_flatten, List.map_map]; rfl
  have memT : ∀ i, i ∈ (Rt.toList.map W).flatten ↔ i ∈ S := by
    intro i
    rw [b1, ← List.flatMap_def, List.mem_flatMap]; simp
  have okA : ∀ A : List (End α ⊕ Sym2 (End α)), A.Nodup → (∀ r ∈ A, r ∈ Rt) → Gok G F far p q (A.map W).flatten :=
    fun A h h' => ok.mono (nod A h h') (mem A h')
  have okT := okA Rt.toList Rt.nodup_toList fun r hr => Finset.mem_toList.1 hr
  have sizeO : ∀ r ∈ Rt, (O r).flatten.length ≤ 5 ^ (K + 2) * 2 := by
    intro r hr
    have : ∀ l : List (End α ⊕ Sym2 (End α)), (l.map (gr p q)).flatten.length ≤ l.length * 2 := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        have := gr_length (p := p) (q := q) i
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega
    exact (this _).trans (Nat.mul_le_mul_right _ (b4 r hr))
  refine ⟨Rt.toList.map O, ⟨hF, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [flatO]; exact okT.proper.nodup
  · intro l
    have e : (∃ v ∈ (Rt.toList.map O).flatten.flatten, l = cut v) ↔ ∃ i ∈ S, l ∈ gl p q i := by
      simp only [← memT]
      rw [flatO, ← List.mem_flatMap, ← gr_flat, List.mem_map]
      simp only [eq_comm]
    rw [e]
    exact ⟨cover l, fun ⟨i, hi, hl⟩ => ok.sub i (Finset.mem_toList.2 hi) l hl⟩
  · intro l
    rw [flatO]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, List.mem_map_of_mem ((memT _).2 ((S1 x).2 hx)), by simp [gr, contacts]⟩
    · rintro ⟨r, hr, hl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      obtain ⟨x, rfl, rfl⟩ := contact_gr hl
      exact ⟨x, (S1 x).1 ((memT _).1 hi), rfl⟩
  · rw [flatO]; exact okT.proper.nonempty
  · intro o ho
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ho
    exact sizeO r (Finset.mem_toList.1 hr)
  · intro ops' hperm
    obtain ⟨A, hA, rfl⟩ : ∃ A : List (End α ⊕ Sym2 (End α)), A.Perm Rt.toList ∧ ops' = A.map O := by
      obtain ⟨A, h1, h2⟩ := (congrFun₂ (List.eq_map_comp_perm O) ops' Rt.toList).mpr hperm
      exact ⟨A, h2, h1⟩
    have hAR : ∀ r ∈ A, r ∈ Rt := fun r hr => Finset.mem_toList.1 (hA.mem_iff.1 hr)
    rw [flatO]
    exact (okA A (hA.nodup_iff.2 Rt.nodup_toList) hAR).workAll (gd A hAR) hT hG
  · have hlen : (Rt.toList.map O).length = Rt.toList.length := List.length_map _
    let g : Fin (Rt.toList.map O).length → End α ⊕ Sym2 (End α) := fun k => Rt.toList[k.1]'(hlen ▸ k.2)
    have hg : ∀ k, (Rt.toList.map O)[k] = O (g k) := fun k => by simp [g]
    have hgi : Function.Injective g := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff Rt.nodup_toList).1 h)
    have hgJ : ∀ k, g k ∈ Rt := fun k => Finset.mem_toList.1 (List.getElem_mem _)
    refine ⟨fun a b => ∃ v ∈ (O (g a)).flatten, ∃ v' ∈ (O (g b)).flatten, blk v.1.1 = blk v'.1.1, fun a => ?_, ?_⟩
    · let B : Finset (End α) := (O (g a)).flatten.toFinset.biUnion fun v =>
        Finset.univ.filter fun e : End α => blk v.1.1 = blk e.1
      have hB : B.card ≤ 5 ^ (K + 2) * 2 * (2 * K) := by
        refine (Finset.card_biUnion_le_card_mul _ _ (2 * K) fun v _ => ?_).trans
          (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (sizeO _ (hgJ a))))
        have h1 : (Finset.univ.filter fun e : End α => blk v.1.1 = blk e.1) =
            (Finset.univ.filter fun a : α => blk a = blk v.1.1) ×ˢ (Finset.univ : Finset Bool) := by
          ext ⟨a, b⟩; simp [eq_comm]
        have h2 := hK (blk v.1.1)
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h2
        rw [h1, Finset.card_product]
        simp only [Finset.card_univ, Fintype.card_bool]
        omega
      rw [← Set.ncard_coe_finset] at hB
      refine le_trans ?_ hB
      refine card_rel (Finset.finite_toSet _) (fun k e => ∃ v ∈ (O (g k)).flatten, v.1 = e) ?_ ?_
      · rintro k ⟨v, hv, v', hv', e⟩
        refine ⟨v'.1, ?_, v', hv', rfl⟩
        simp only [B, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
        exact ⟨v, hv, Finset.mem_univ _, e⟩
      · rintro k k' e - - ⟨v, hv, h1⟩ ⟨v', hv', h2⟩
        have own' : ∀ k, ∀ v ∈ (O (g k)).flatten, ∃ i ∈ S, i ∈ W (g k) ∧ s(v.1, v.2) ∈ gl p q i := by
          intro k v hv
          obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
          exact ⟨i, (b1 i).2 ⟨_, hgJ k, hi⟩, hi, mem_cuts_gr.1 ⟨v, hv, rfl⟩⟩
        obtain ⟨i, d1, d2, d3⟩ := own' k v hv
        obtain ⟨i', d1', d2', d3'⟩ := own' k' v' hv'
        have d1 := Finset.mem_toList.2 d1
        have d1' := Finset.mem_toList.2 d1'
        rw [h1] at d3
        rw [h2] at d3'
        have := hMG.1 _ _ _ (ok.sub _ d1 _ d3).1 (ok.sub _ d1' _ d3').1
        rw [← this] at d3'
        have := ok.disj _ d1 _ d1' _ d3 d3'
        rw [← this] at d2'
        exact hgi (b3 _ (hgJ k) _ (hgJ k') _ d2 d2')
    · rintro A a b hA haA hbA - ⟨r, hr, r', hr', h⟩
      have e : (A.map ((Rt.toList.map O)[·])) = (A.map g).map O := by
        rw [List.map_map]
        exact List.map_congr_left fun k _ => hg k
      rw [e, flatO] at h
      rw [hg] at hr hr'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr'
      have hAR : ∀ r ∈ A.map g, r ∈ Rt := fun r hr => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
        exact hgJ k
      have nm : ∀ c, c ∉ A → ∀ i ∈ W (g c), i ∉ ((A.map g).map W).flatten := by
        intro c hc i hi h'
        obtain ⟨l, hl, h'⟩ := List.mem_flatten.1 h'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hr
        exact hc (hgi (b3 _ (hgJ c) _ (hgJ d) _ hi h') ▸ hd)
      obtain ⟨v, hv, v', hv', hvv⟩ := ok.conf_of_meet hMG hb (nod _ (hA.map hgi) hAR) (mem _ hAR) (gd _ hAR)
        (Finset.mem_toList.2 ((b1 i).2 ⟨_, hgJ a, hi⟩)) (Finset.mem_toList.2 ((b1 j).2 ⟨_, hgJ b, hj⟩))
        (nm a haA i hi) (nm b hbA j hj) h
      exact ⟨v, List.mem_flatten.2 ⟨_, hr, hv⟩, v', List.mem_flatten.2 ⟨_, hr', hv'⟩, hvv⟩

end Burnt
end Pancake.FT
