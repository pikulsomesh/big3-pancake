import PancakeBounds.BurntPlan

/-!
# Many roles with disjoint cuts

For two stacks without a common link, one of the two ends of a wanted link is always a role
(`role_or_role`), and a maximal set of roles with disjoint cuts is large (`pack_main`).
-/

namespace Pancake.FT
open Pancake.Rows Finset

variable {α : Type}

namespace Burnt

/-! ### The partner of an end -/

open Classical in
noncomputable def mate (G : Links α) (e : End α) : End α := if h : ∃ f, s(e, f) ∈ G then h.choose else e

variable {G H : Links α}

theorem mate_mem {e : End α} (h : ∃ f, s(e, f) ∈ G) : s(e, mate G e) ∈ G := by
  have : mate G e = h.choose := dite_eq_left h
  rw [this]; exact h.choose_spec

theorem mate_eq (hG : IsMatching G) {e f : End α} (h : s(e, f) ∈ G) : mate G e = f :=
  hG.1 _ _ _ (mate_mem ⟨f, h⟩) h

theorem mate_mate (hG : IsMatching G) (e : End α) : mate G (mate G e) = e := by
  by_cases h : ∃ f, s(e, f) ∈ G
  · exact mate_eq hG (by rw [Sym2.eq_swap]; exact mate_mem h)
  · have h1 : mate G e = e := dite_eq_right h
    rw [h1, h1]

/-- a stack does not link the same two pancakes twice -/
theorem no_double {P : Stack α} (hP : Full P) {a b : End α} (h : s(a, b) ∈ links P)
    (h' : s(lower a, lower b) ∈ links P) : False := by
  have hT := hP.1
  rw [List.nodup_iff_injective_getElem] at hT
  have key : ∀ (i j : ℕ) (a b : End α), P[i]? = some a → P[j]? = some b → a.1 = b.1 → i = j := by
    intro i j a b hi hj hab
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    have := hT (a₁ := ⟨i, by rw [List.length_map]; exact li⟩) (a₂ := ⟨j, by rw [List.length_map]; exact lj⟩) (by simpa using hab)
    simpa using this
  obtain ⟨A, x, y, B, h1, h2⟩ := links_iff.1 h
  obtain ⟨A', x', y', B', h1', h2'⟩ := links_iff.1 h'
  have a1 : P[A.length]? = some x := by simp [h1]
  have a2 : P[A.length + 1]? = some y := by simp [h1]
  have b1 : P[A'.length]? = some x' := by simp [h1']
  have b2 : P[A'.length + 1]? = some y' := by simp [h1']
  have same : x.1 = x'.1 → lower x = lower (lower x') → False := by
    intro e e'
    have := key _ _ _ _ a1 b1 e
    rw [this, b1, Option.some_inj] at a1
    rw [a1] at e'
    exact lower_ne _ e'.symm
  have cross : x.1 = y'.1 → y.1 = x'.1 → False := by
    intro e e'
    have := key _ _ _ _ a1 b2 e
    have := key _ _ _ _ a2 b1 e'
    omega
  rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 h2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact same (congrArg Prod.fst h3 :) (by rw [← h3, lower_lower_end])
  · exact cross (congrArg Prod.fst h3 :) (congrArg Prod.fst h4 :)
  · exact cross (congrArg Prod.fst h4 :) (congrArg Prod.fst h3 :)
  · exact same (congrArg Prod.fst h4 :) (by rw [← h4, lower_lower_end])

/-! ### Roles -/

/-- the three cuts exist and are different, and the wanted link exists -/
structure Role (G H : Links α) (x : End α) : Prop where
  nodup : (tri (mate G) (mate H) x).Nodup
  sub : ∀ l ∈ tri (mate G) (mate H) x, l ∈ G
  link : s(x, mate H x) ∈ H

theorem cut_eq {e f : End α} (hf : ∃ g, s(f, g) ∈ G)
    (h : s(e, mate G e) = s(f, mate G f)) : e = f ∨ s(e, f) ∈ G := by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact .inl h1
  · right; rw [h1, Sym2.eq_swap]; exact mate_mem hf

theorem role_or_role {P : Stack α} (hP : Full P) (hG : G ⊆ links P) (hMH : IsMatching H)
    (hne : ∀ e f : End α, s(e, f) ∈ H → e.1 ≠ f.1)
    (hGH : Disjoint G H) {e f : End α} (h : s(e, f) ∈ H) (h1 : ∃ g, s(e, g) ∈ G) (h2 : ∃ g, s(lower e, g) ∈ G)
    (h3 : ∃ g, s(f, g) ∈ G) (h4 : ∃ g, s(lower f, g) ∈ G) : Role G H e ∨ Role G H f := by
  have key : ∀ e f : End α, s(e, f) ∈ H → (∃ g, s(e, g) ∈ G) → (∃ g, s(lower e, g) ∈ G) →
      (∃ g, s(f, g) ∈ G) → s(lower e, f) ∉ G → Role G H e := by
    intro e f h h1 h2 h3 h5
    have hq : mate H e = f := mate_eq hMH h
    refine ⟨?_, ?_, by rwa [hq]⟩
    · simp only [tri, hq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, not_false_eq_true]
      refine ⟨⟨fun h6 => ?_, fun h6 => ?_⟩, fun h6 => ?_⟩
      · rcases cut_eq (e := lower e) h3 (by rw [Sym2.eq_swap, h6, Sym2.eq_swap]) with h7 | h7
        · exact hne _ _ h (by rw [← h7]; rfl)
        · exact h5 h7
      · rcases cut_eq (e := lower e) h1 (by rw [Sym2.eq_swap, h6]) with h7 | h7
        · exact lower_ne _ h7
        · exact link_ne hP (hG h7) rfl
      · rcases cut_eq (e := f) h1 (by rw [Sym2.eq_swap, h6]) with h7 | h7
        · exact hne _ _ h (by rw [h7])
        · exact Set.disjoint_left.1 hGH h7 (by rwa [Sym2.eq_swap])
    · intro l hl
      simp only [tri, hq, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · rw [Sym2.eq_swap]; exact mate_mem h2
      · rw [Sym2.eq_swap]; exact mate_mem h3
      · exact mate_mem h1
  by_cases h5 : s(lower e, f) ∈ G
  · right
    refine key f e (by rwa [Sym2.eq_swap]) h3 h4 h1 fun h6 => ?_
    refine no_double hP (a := lower e) (b := f) (hG h5) (hG ?_)
    rwa [lower_lower_end, Sym2.eq_swap]
  · exact .inl (key e f h h1 h2 h3 h5)

/-! ### Packing -/

/-- the lists of the members of `S` are disjoint -/
def Apart {X Y : Type} (t : X → List Y) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ l, l ∈ t x → l ∈ t y → x = y

/-- a maximal family with disjoint lists -/
theorem exists_pack {X Y : Type} (t : X → List Y) (R : Finset X) (ht : ∀ r ∈ R, t r ≠ []) :
    ∃ S ⊆ R, Apart t S ∧
      ∀ r ∈ R, ∃ x ∈ S, ∃ l, l ∈ t r ∧ l ∈ t x := by
  classical
  obtain ⟨S, hS, hm⟩ := exists_max_image
    (R.powerset.filter fun S => Apart t S) card
    ⟨∅, mem_filter.2 ⟨by simp, by simp [Apart]⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 hS
  rw [mem_powerset] at h1
  refine ⟨S, h1, h2, fun r hr => ?_⟩
  by_cases hrS : r ∈ S
  · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (ht r hr)
    exact ⟨r, hrS, l, hl, hl⟩
  by_contra hc
  push Not at hc
  have := hm (insert r S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hr h1), ?_⟩)
  · rw [card_insert_of_notMem hrS] at this; omega
  · intro x hx y hy l hl hl'
    rcases mem_insert.1 hx with h3 | h3 <;> rcases mem_insert.1 hy with h4 | h4
    · rw [h3, h4]
    · exact absurd hl' (hc y h4 l (h3 ▸ hl))
    · exact absurd hl (hc x h3 l (h4 ▸ hl'))
    · exact h2 x h3 y h4 l hl hl'

/-- the ends that `x` blocks -/
def near (p q : End α → End α) (x : End α) : List (End α) :=
  [x, lower x, p x, lower (p x), p (lower x), lower (p (lower x)), q x, lower (q x), p (q x), lower (p (q x)),
    q (lower x), q (p x), q (lower (p x)), q (p (lower x)), q (lower (p (lower x))), q (lower (q x)),
    q (p (q x)), q (lower (p (q x)))]

theorem mem_near {p q : End α → End α} (hq : ∀ e, q (q e) = e) {r x : End α}
    {l : Sym2 (End α)} (h : l ∈ tri p q r) (h' : l ∈ tri p q x) : r ∈ near p q x ∧ q r ∈ near p q x := by
  have h1 : ∃ a, (r = a ∨ r = lower a ∨ r = q a) ∧ l = s(a, p a) := by
    simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨lower r, .inr (.inl (lower_lower_end _).symm), Sym2.eq_swap⟩
    · exact ⟨q r, .inr (.inr (hq r).symm), Sym2.eq_swap⟩
    · exact ⟨r, .inl rfl, rfl⟩
  have h2 : ∃ b, (b = x ∨ b = lower x ∨ b = q x) ∧ l = s(b, p b) := by
    simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with rfl | rfl | rfl
    · exact ⟨lower x, .inr (.inl rfl), Sym2.eq_swap⟩
    · exact ⟨q x, .inr (.inr rfl), Sym2.eq_swap⟩
    · exact ⟨x, .inl rfl, rfl⟩
  obtain ⟨a, ha, rfl⟩ := h1
  obtain ⟨b, hb, e⟩ := h2
  have h3 : a = b ∨ a = p b := (Sym2.eq_iff.1 e).imp And.left And.left
  rcases h3 with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;>
    simp [near, hq, lower_lower_end]

variable [Fintype α]

open Classical in
/-- the ends without a link -/
noncomputable def loose (G : Links α) : Finset (End α) := univ.filter fun e => ¬ ∃ f, s(e, f) ∈ G

/-- **Many roles.** `Bd` are roles that must not be used; they and their partners lie in `S`. -/
theorem pack_main {P : Stack α} (hP : Full P) (hG : G ⊆ links P) (hMH : IsMatching H)
    (hne : ∀ e f : End α, s(e, f) ∈ H → e.1 ≠ f.1) (hGH : Disjoint G H) (Bd : End α → Prop) (S : Finset (End α))
    (hS : ∀ y, Bd y → y ∈ S ∧ mate H y ∈ S) {z : ℕ} (h1 : (loose G).card ≤ z) (h2 : (loose H).card ≤ z) :
    ∃ X : Finset (End α), (∀ x ∈ X, Role G H x ∧ ¬ Bd x) ∧
      Apart (tri (mate G) (mate H)) X ∧
      2 * Fintype.card α ≤ 18 * X.card + S.card + 5 * z := by
  classical
  set p := mate G
  set q := mate H
  have hq : ∀ e, q (q e) = e := mate_mate hMH
  obtain ⟨X, hX, hd, hm⟩ := exists_pack (tri p q) (univ.filter fun x => Role G H x ∧ ¬ Bd x) (by simp [tri])
  refine ⟨X, fun x hx => (mem_filter.1 (hX hx)).2, hd, ?_⟩
  have cov : (univ : Finset (End α)) ⊆ X.biUnion (fun x => (near p q x).toFinset) ∪ S ∪ (loose H ∪ loose G ∪
      (loose G).image lower ∪ (loose G).image q ∪ (loose G).image fun e => q (lower e)) := by
    intro e _
    by_contra hc
    simp only [mem_union, not_or, mem_image, not_exists, not_and, mem_biUnion, List.mem_toFinset] at hc
    obtain ⟨⟨c1, c2⟩, ⟨⟨⟨c3, c4⟩, c5⟩, c6⟩, c7⟩ := hc
    have lk : ∀ {A : Links α} {e : End α}, e ∉ loose A → ∃ f, s(e, f) ∈ A := fun {A e} h => by
      by_contra h'; exact h (mem_filter.2 ⟨mem_univ _, h'⟩)
    have k3 : s(e, q e) ∈ H := mate_mem (lk c3)
    have good : ∀ r, Role G H r → r ∉ S ∨ q r ∉ S → ∃ x ∈ X, r ∈ near p q x ∧ q r ∈ near p q x := by
      intro r hr hrS
      have : ¬ Bd r := fun h => hrS.elim (fun h' => h' (hS r h).1) fun h' => h' (hS r h).2
      obtain ⟨x, hx, l, h3, h4⟩ := hm r (mem_filter.2 ⟨mem_univ _, hr, this⟩)
      exact ⟨x, hx, mem_near hq h3 h4⟩
    rcases role_or_role hP hG hMH hne hGH k3 (lk c4) (lk fun h => c5 _ h (lower_lower_end e))
      (lk fun h => c6 _ h (hq e)) (lk fun h => c7 _ h (by rw [lower_lower_end, hq])) with h | h
    · obtain ⟨x, hx, h3, -⟩ := good e h (.inl c2)
      exact c1 x hx h3
    · obtain ⟨x, hx, -, h3⟩ := good (q e) h (.inr (by rwa [hq]))
      rw [hq] at h3
      exact c1 x hx h3
  have b1 : (X.biUnion fun x => (near p q x).toFinset).card ≤ X.card * 18 :=
    card_biUnion_le_card_mul _ _ _ fun x _ => (List.toFinset_card_le _).trans (by simp [near])
  have b2 := card_le_card cov
  have b3 : (univ : Finset (End α)).card = 2 * Fintype.card α := by
    rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have i1 := card_image_le (s := loose G) (f := lower)
  have i2 := card_image_le (s := loose G) (f := q)
  have i3 : ((loose G).image fun e => q (lower e)).card ≤ (loose G).card := card_image_le
  have u1 := card_union_le (X.biUnion (fun x => (near p q x).toFinset) ∪ S) (loose H ∪ loose G ∪
      (loose G).image lower ∪ (loose G).image q ∪ (loose G).image fun e => q (lower e))
  have u2 := card_union_le (X.biUnion (fun x => (near p q x).toFinset)) S
  have u3 := card_union_le (loose H ∪ loose G ∪ (loose G).image lower ∪ (loose G).image q)
    ((loose G).image fun e => q (lower e))
  have u4 := card_union_le (loose H ∪ loose G ∪ (loose G).image lower) ((loose G).image q)
  have u5 := card_union_le (loose H ∪ loose G) ((loose G).image lower)
  have u6 := card_union_le (loose H) (loose G)
  omega

end Burnt
end Pancake.FT
