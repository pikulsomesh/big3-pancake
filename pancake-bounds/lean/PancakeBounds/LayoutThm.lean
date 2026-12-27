import PancakeBounds.LayoutUnits

/-!
# The layout theorem

A *layout* of `Q` for `P` and a set `S` of pancakes with a fixed sign: a set `X` of pancakes without a sign, no two of them neighbours in `Q`,
and a set `E` of disjoint pairs of neighbours of `Q` outside `X`. In a pair `(a, b)`, `a` above `b`, a pancake of `S` must lie the same way up in `P` and
`Q` if it is `a`, and the other way up if it is `b`.

`layout_bound`: at most `2 n - |X| - |E| + (bad quartets) + ε n + C` flips. A *bad quartet* is `x a b y` in a row in `Q` with `x, y` in `X`, `(a, b)` in `E`,
`a` or `b` in `S`, `b` directly below `x` in `P`, and `a` directly below `y` in `P`.
-/

namespace Pancake.FT.Lay
open Pancake.Rows Pancake.FT.Game Finset
variable {α : Type}

structure Layout (S : Set α) (P Q : Stack α) (X : Finset α) (E : Finset (α × α)) : Prop where
  free : ∀ x ∈ X, x ∉ S
  apart : ∀ x ∈ X, ∀ y ∈ X, ¬ Below Q x y
  next : ∀ e ∈ E, Below Q e.1 e.2
  out : ∀ e ∈ E, e.1 ∉ X ∧ e.2 ∉ X
  single : ∀ e ∈ E, ∀ f ∈ E, e.2 ≠ f.1
  fst : ∀ e ∈ E, e.1 ∈ S → Same P Q e.1
  snd : ∀ e ∈ E, e.2 ∈ S → Opp P Q e.2

/-- the bad quartets, each given by its pair -/
def badQuartets (S : Set α) (P Q : Stack α) (X : Finset α) (E : Finset (α × α)) : Set (α × α) :=
  {e | e ∈ E ∧ (e.1 ∈ S ∨ e.2 ∈ S) ∧ ∃ x ∈ X, ∃ y ∈ X, Below Q x e.1 ∧ Below Q e.2 y ∧ Below P x e.2 ∧ Below P y e.1}

variable {S : Set α} {P Q : Stack α} {X : Finset α} {E : Finset (α × α)}

theorem same_or_opp (hP : Full P) (hQ : Full Q) (a : α) : Same P Q a ∨ Opp P Q a := by
  obtain ⟨⟨b, s⟩, h1, h⟩ := exists_entry hP a
  obtain rfl : b = a := h
  obtain ⟨⟨c, s'⟩, h2, h⟩ := exists_entry hQ b
  obtain rfl : c = b := h
  by_cases e : s' = s
  · exact .inl ⟨s, h1, e ▸ h2⟩
  · exact .inr ⟨s, h1, by rwa [show (!s) = s' by cases s <;> cases s' <;> simp_all]⟩

/-- the blocks that the layout allows -/
def BOk (S : Set α) (P Q : Stack α) (E : Finset (α × α)) (w : Blk α) : Prop :=
  UOk S P Q (none, w) ∧ ∀ a b, w = .p a b → (a, b) ∈ E

section
variable [DecidableEq α]

/-- the first block of a list whose first pancake is not in `X` -/
theorem Layout.block (h : Layout S P Q X E) (hP : Full P) (hQ : Full Q) {A : List α} {a : α} {r : List α}
    (e : Q.map Prod.fst = A ++ a :: r) (ha : a ∉ X) (h0 : ∀ f ∈ E, f.2 ≠ a) :
    ∃ w l', a :: r = w.list ++ l' ∧ BOk S P Q E w ∧ (∀ c r', l' = c :: r' → ∀ f ∈ E, f.2 ≠ c) ∧
      (∀ x ∈ X, x ∈ a :: r → x ∈ l') ∧
      (E.filter (·.1 ∈ a :: r)).card ≤ (if w.isPair then 1 else 0) + (E.filter (·.1 ∈ l')).card := by
  by_cases hb : ∃ b, (a, b) ∈ E
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨A', B, h1⟩ := h.next _ hb
    obtain ⟨-, rfl⟩ := Pancake.FT.Game.split_unique hQ.1 e h1
    refine ⟨.p a b, B, rfl, ⟨⟨by simp, h.fst _ hb, h.snd _ hb⟩, fun a' b' e => by cases e; exact hb⟩, ?_, ?_, ?_⟩
    · rintro c r' rfl f hf rfl
      have h2 : Below Q b f.2 := ⟨A ++ [a], r', by rw [e]; simp⟩
      exact h.single _ hb _ hf (Below.left hQ h2 (h.next _ hf))
    · intro x hx h2
      have := h.out _ hb
      simp only [List.mem_cons] at h2
      rcases h2 with rfl | rfl | h2
      · exact absurd hx this.1
      · exact absurd hx this.2
      · exact h2
    · have : E.filter (·.1 ∈ a :: b :: B) ⊆ {(a, b)} ∪ E.filter (·.1 ∈ B) := by
        intro f hf
        obtain ⟨hf, h2⟩ := mem_filter.1 hf
        simp only [List.mem_cons] at h2
        rcases h2 with h2 | h2 | h2
        · refine mem_union_left _ (mem_singleton.2 (Prod.ext h2 ?_))
          have h3 := h.next _ hf
          rw [h2] at h3
          exact (Below.right hQ h3 (h.next _ hb))
        · exact absurd h2.symm (h.single _ hb _ hf)
        · exact mem_union_right _ (mem_filter.2 ⟨hf, h2⟩)
      exact (card_le_card this).trans ((card_union_le _ _).trans (by simp [Blk.isPair]))
  · obtain ⟨w, w1, w2, w3⟩ : ∃ w : Blk α, w.list = [a] ∧ w.isPair = false ∧ UOk S P Q (none, w) := by
      rcases same_or_opp hP hQ a with h | h
      · exact ⟨.op a, rfl, rfl, by simp, fun _ => h⟩
      · exact ⟨.om a, rfl, rfl, by simp, fun _ => h⟩
    refine ⟨w, r, by rw [w1]; rfl, ⟨w3, by rintro a' b' rfl; simp [Blk.isPair] at w2⟩, ?_, ?_, ?_⟩
    · rintro c r' rfl f hf rfl
      have h2 : Below Q a f.2 := ⟨A, r', e⟩
      have := Below.left hQ h2 (h.next _ hf)
      exact hb ⟨f.2, by rw [this]; exact hf⟩
    · intro x hx h2
      rcases List.mem_cons.1 h2 with rfl | h2
      · exact absurd hx ha
      · exact h2
    · refine (card_le_card fun f hf => ?_).trans (Nat.le_add_left _ _)
      obtain ⟨hf, h2⟩ := mem_filter.1 hf
      rcases List.mem_cons.1 h2 with h2 | h2
      · exact absurd ⟨f.2, by rw [← h2]; exact hf⟩ hb
      · exact mem_filter.2 ⟨hf, h2⟩

omit [DecidableEq α] in
theorem Blk.list_pos (w : Blk α) : 0 < w.list.length := by cases w <;> simp [Blk.list]

/-- the units of a layout -/
theorem Layout.units (h : Layout S P Q X E) (hP : Full P) (hQ : Full Q) : ∀ (n : ℕ) (l A : List α), l.length ≤ n →
    Q.map Prod.fst = A ++ l → (∀ c r, l = c :: r → ∀ f ∈ E, f.2 ≠ c) →
    ∃ us : List (Unt α), us.flatMap Unt.list = l ∧ (∀ u ∈ us, (∀ x, u.1 = some x → x ∈ X) ∧ BOk S P Q E u.2) ∧
      (X.filter (· ∈ l)).card ≤ us.countP (fun u => u.1.isSome) + 1 ∧
      (E.filter (·.1 ∈ l)).card ≤ us.countP (fun u => u.2.isPair) := by
  intro n
  induction n with
  | zero =>
    intro l A hl _ _
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    rintro (_ | ⟨a, r⟩) A hl e h0
    · exact ⟨[], rfl, by simp, by simp, by simp⟩
    by_cases ha : a ∈ X
    · have hEa : ∀ f ∈ E, f.1 ≠ a := fun f hf e => (h.out f hf).1 (e ▸ ha)
      rcases r with _ | ⟨b, r⟩
      · obtain ⟨w, w1, w2, w3⟩ : ∃ w : Blk α, w.list = [a] ∧ w.isPair = false ∧ UOk S P Q (none, w) :=
          ⟨.op a, rfl, rfl, by simp, fun hs => absurd hs (h.free a ha)⟩
        refine ⟨[(none, w)], by simp [Unt.list, w1], ?_, ?_, ?_⟩
        · intro u hu
          obtain rfl := List.mem_singleton.1 hu
          exact ⟨by simp, w3, by rintro a' b' rfl; simp [Blk.isPair] at w2⟩
        · refine (card_le_card (t := {a}) fun x hx => ?_).trans (by simp)
          simpa using (mem_filter.1 hx).2
        · rw [filter_eq_empty_iff.2 fun f hf => by simpa using hEa f hf]; simp
      · have hb : b ∉ X := fun hb => h.apart a ha b hb ⟨A, r, e⟩
        have e1 : Q.map Prod.fst = (A ++ [a]) ++ b :: r := by rw [e]; simp
        obtain ⟨w, l', w1, w2, w3, w4, w5⟩ := h.block hP hQ e1 hb fun f hf hh =>
          hEa f hf (Below.left hQ (h.next f hf) (by rw [hh]; exact ⟨A, r, e⟩))
        have hlen := congrArg List.length w1
        have := Blk.list_pos w
        simp only [List.length_cons, List.length_append] at hlen hl
        obtain ⟨us, u1, u2, u3, u4⟩ := ih l' (A ++ [a] ++ w.list) (by omega) (by rw [e1, w1]; simp) w3
        refine ⟨(some a, w) :: us, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_cons, u1, w1]; rfl
        · intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨fun x hx => by simp at hx; exact hx ▸ ha, w2⟩
          · exact u2 u hu
        · have : X.filter (· ∈ a :: b :: r) ⊆ {a} ∪ X.filter (· ∈ l') := by
            intro x hx
            obtain ⟨hx, h2⟩ := mem_filter.1 hx
            rcases List.mem_cons.1 h2 with rfl | h2
            · exact mem_union_left _ (mem_singleton_self _)
            · exact mem_union_right _ (mem_filter.2 ⟨hx, w4 x hx h2⟩)
          have := (card_le_card this).trans (card_union_le _ _)
          simp only [List.countP_cons, Option.isSome_some, ite_true, card_singleton] at this ⊢
          omega
        · have : E.filter (·.1 ∈ a :: b :: r) = E.filter (·.1 ∈ b :: r) := by
            refine filter_congr fun f hf => ?_
            rw [List.mem_cons, or_iff_right (hEa f hf)]
          rw [this, List.countP_cons]
          simp only at w5 ⊢; omega
    · obtain ⟨w, l', w1, w2, w3, w4, w5⟩ := h.block hP hQ e ha (h0 a r rfl)
      have hlen := congrArg List.length w1
      have := Blk.list_pos w
      simp only [List.length_cons, List.length_append] at hlen hl
      obtain ⟨us, u1, u2, u3, u4⟩ := ih l' (A ++ w.list) (by omega) (by rw [e, w1]; simp) w3
      refine ⟨(none, w) :: us, ?_, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, u1, w1]; rfl
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨by simp, w2⟩
        · exact u2 u hu
      · have : X.filter (· ∈ a :: r) ⊆ X.filter (· ∈ l') := fun x hx =>
          mem_filter.2 ⟨(mem_filter.1 hx).1, w4 x (mem_filter.1 hx).1 (mem_filter.1 hx).2⟩
        have := card_le_card this
        simp only [List.countP_cons, Option.isSome_none] at this ⊢
        omega
      · rw [List.countP_cons]; simp only at w5 ⊢; omega

end

/-- each unit that loses a link is a bad quartet -/
theorem ubad_le [Finite α] (hQ : Full Q) : ∀ (us : List (Unt α)) (A : List α), Q.map Prod.fst = A ++ us.flatMap Unt.list →
    (∀ u ∈ us, (∀ x, u.1 = some x → x ∈ X) ∧ BOk S P Q E u.2) →
    ubad S P us ≤ {e | e ∈ badQuartets S P Q X E ∧ e.1 ∈ us.flatMap Unt.list}.ncard
  | [], _, _, _ => by simp [ubad]
  | [_], _, _, _ => by simp [ubad]
  | u :: v :: r, A, e, h => by
    have ih := ubad_le hQ (v :: r) (A ++ u.list) (by rw [e, List.flatMap_cons]; simp) fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [ubad]
    have sub : {e | e ∈ badQuartets S P Q X E ∧ e.1 ∈ (v :: r).flatMap Unt.list} ⊆
        {e | e ∈ badQuartets S P Q X E ∧ e.1 ∈ (u :: v :: r).flatMap Unt.list} := fun f hf =>
      ⟨hf.1, by rw [List.flatMap_cons]; exact List.mem_append_right _ hf.2⟩
    split_ifs with hb
    · obtain ⟨x, a, b, y, rfl, h2, h3, h4, h5⟩ := hb
      obtain ⟨ov, w⟩ := v
      obtain rfl : ov = some y := h2
      have hx := (h _ List.mem_cons_self).1 x rfl
      have hab := (h _ List.mem_cons_self).2.2 a b rfl
      have hy := (h (some y, w) (by simp)).1 y rfl
      have e2 : Q.map Prod.fst = A ++ x :: a :: b :: y :: (w.list ++ r.flatMap Unt.list) := by
        rw [e]; simp [List.flatMap_cons, Unt.list, Blk.list]
      have hn : a ∉ ((some y, w) :: r).flatMap Unt.list := by
        have := hQ.1
        rw [e, List.flatMap_cons, List.nodup_append] at this
        have := this.2.1
        rw [List.nodup_append] at this
        exact fun h => this.2.2 a (by simp [Unt.list, Blk.list]) a h rfl
      have := Set.ncard_lt_ncard (s := {e | e ∈ badQuartets S P Q X E ∧ e.1 ∈ ((some y, w) :: r).flatMap Unt.list})
        (t := {e | e ∈ badQuartets S P Q X E ∧ e.1 ∈ ((some x, .p a b) :: (some y, w) :: r).flatMap Unt.list})
        ⟨sub, fun hh => hn (hh (a := (a, b)) ⟨⟨hab, h3, x, hx, y, hy, ⟨A, _, by rw [e2]⟩,
          ⟨A ++ [x, a], _, by rw [e2]; simp; rfl⟩, h4, h5⟩, by simp [Unt.list, Blk.list]⟩).2⟩ (Set.toFinite _)
      omega
    · have := Set.ncard_le_ncard sub (Set.toFinite _)
      omega

/-- **The layout theorem.** -/
theorem layout_bound (ε : ℚ) (hε : 0 < ε) : ∃ C : ℚ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Set α) (P Q : Stack α),
    Full P → Full Q → ∀ (X : Finset α) (E : Finset (α × α)), Layout S P Q X E →
    ∃ (k : ℕ) (Q' : Stack α), Turned S Q Q' ∧ SReach k P Q' ∧
      (k : ℚ) ≤ 2 * Fintype.card α - X.card - E.card + (badQuartets S P Q X E).ncard + ε * Fintype.card α + C := by
  obtain ⟨C, hC, h⟩ := units_bound ε hε
  refine ⟨C + 1, by linarith, fun α _ _ S P Q hP hQ X E hl => ?_⟩
  obtain ⟨us, u1, u2, u3, u4⟩ := hl.units hP hQ _ (Q.map Prod.fst) [] le_rfl rfl (by
    intro c r e f hf hc
    obtain ⟨A, B, h2⟩ := hl.next f hf
    have h3 := hQ.1
    rw [h2] at e h3
    rcases A with _ | ⟨d, A⟩
    · simp at e h3; exact h3.1.1 (e.1.trans hc.symm)
    · simp at e h3; exact h3.1.2.2.1 (e.1.trans hc.symm))
  obtain ⟨k, Q', h1, h2, h3⟩ := h α S P Q hP hQ us u1 fun u hu =>
    ⟨fun x hx => hl.free x ((u2 u hu).1 x hx), (u2 u hu).2.1.2⟩
  refine ⟨k, Q', h1, h2, h3.trans ?_⟩
  have h4 := ubad_le (X := X) (E := E) hQ us [] (by rw [u1]; rfl) u2
  have h5 := h4.trans (Set.ncard_le_ncard (fun e he => he.1) (Set.toFinite _))
  rw [filter_true_of_mem fun x _ => hQ.2 x] at u3
  rw [filter_true_of_mem fun e _ => hQ.2 e.1] at u4
  have h5 : (ubad S P us : ℚ) ≤ (badQuartets S P Q X E).ncard := by exact_mod_cast h5
  have u3 : (X.card : ℚ) ≤ us.countP (fun u => u.1.isSome) + 1 := by exact_mod_cast u3
  have u4 : (E.card : ℚ) ≤ us.countP (fun u => u.2.isPair) := by exact_mod_cast u4
  linarith

end Pancake.FT.Lay
