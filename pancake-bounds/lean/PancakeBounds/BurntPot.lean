import PancakeBounds.BurntMoves

/-!
# The potential of the plan in phases

`A` is the set of the ends that are alive: they and their partners in the second stack are still linked in the first
one. The number of these ends in a piece bounds its size. A piece is `Mono` if all its ends that are alive face the
same way.
-/

namespace Pancake.FT
open Pancake.Rows
open scoped Classical

variable {α : Type}

noncomputable def ew (A : Set (End α)) (a : α) : ℕ := (if (a, true) ∈ A then 1 else 0) + if (a, false) ∈ A then 1 else 0
noncomputable def al (A : Set (End α)) (p : Stack α) : ℕ := (p.map fun z => ew A z.1).sum
def Mono (A : Set (End α)) (p : Stack α) : Prop := (∀ z ∈ p, z ∉ A) ∨ ∀ z ∈ p, lower z ∉ A
noncomputable def mo (A : Set (End α)) (p : Stack α) : ℕ := if Mono A p then al A p else 0
noncomputable def mu (A A' : Set (End α)) (p : Stack α) : ℕ := if Mono A p then al A' p else 0
noncomputable def big (c : ℕ) (A : Set (End α)) (p : Stack α) : ℕ := al A p - c
def Sm (f : Stack α → ℕ) (L : List (Stack α)) : ℕ := (L.map f).sum

variable {A A' : Set (End α)}

theorem Sm_append (f : Stack α → ℕ) (L L') : Sm f (L ++ L') = Sm f L + Sm f L' := by simp [Sm]
theorem Sm_cons (f : Stack α → ℕ) (p L) : Sm f (p :: L) = f p + Sm f L := by simp [Sm]
theorem Sm_nil (f : Stack α → ℕ) : Sm f [] = 0 := rfl
theorem Sm_perm (f : Stack α → ℕ) {L L'} (h : L.Perm L') : Sm f L = Sm f L' := (h.map f).sum_eq
theorem Sm_le {f g : Stack α → ℕ} {L : List (Stack α)} (h : ∀ p ∈ L, f p ≤ g p) : Sm f L ≤ Sm g L :=
  List.sum_le_sum h
theorem Sm_add (f g : Stack α → ℕ) (L) : Sm (fun p => f p + g p) L = Sm f L + Sm g L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [Sm_cons, ih]; omega

theorem al_append (A : Set (End α)) (p q : Stack α) : al A (p ++ q) = al A p + al A q := by simp [al]
theorem al_cons (A : Set (End α)) (z : End α) (q : Stack α) : al A (z :: q) = ew A z.1 + al A q := by simp [al]
theorem al_nil (A : Set (End α)) : al A [] = 0 := rfl
theorem al_eq (A : Set (End α)) (p : Stack α) : al A p = ((p.map Prod.fst).map (ew A)).sum := by
  simp [al, Function.comp_def]
theorem Sm_al (A : Set (End α)) (L : List (Stack α)) : Sm (al A) L = ((nm L).map (ew A)).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [Sm_cons, ih, al_eq]; simp [nm]
theorem al_rv (A : Set (End α)) (p : Stack α) : al A (rv p) = al A p := by
  rw [al_eq, al_eq, rv_map_fst, List.map_reverse, List.sum_reverse]
theorem ew_le_two (a : α) : ew A a ≤ 2 := by unfold ew; split_ifs <;> omega
theorem al_le_len (A : Set (End α)) (p : Stack α) : al A p ≤ 2 * p.length := by
  induction p with
  | nil => simp [al]
  | cons z p ih => rw [al_cons, List.length_cons]; have := ew_le_two (A := A) z.1; omega
theorem ew_mono (h : A' ⊆ A) (a : α) : ew A' a ≤ ew A a := by
  unfold ew
  have h1 := @h (a, true); have h2 := @h (a, false)
  split_ifs <;> simp_all
theorem al_mono (h : A' ⊆ A) (p : Stack α) : al A' p ≤ al A p := List.sum_le_sum fun z _ => ew_mono h z.1
/-- the weight of a pancake, by its position -/
theorem ew_pos (z : End α) : ew A z.1 = (if z ∈ A then 1 else 0) + if lower z ∈ A then 1 else 0 := by
  obtain ⟨a, b⟩ := z
  cases b
  · simp only [ew, lower, Bool.not_false]; omega
  · simp only [ew, lower, Bool.not_true]
theorem al_zero {p : Stack α} (h : ∀ z ∈ p, z ∉ A) (h' : ∀ z ∈ p, lower z ∉ A) : al A p = 0 := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rw [al_cons, ew_pos, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun x hx => h' x (List.mem_cons_of_mem _ hx)]
    simp [h z, h' z]
theorem al_pos {p : Stack α} (h : 0 < al A p) : (∃ z ∈ p, z ∈ A) ∨ ∃ z ∈ p, lower z ∈ A := by
  by_contra h1
  push Not at h1
  rw [al_zero h1.1 h1.2] at h; omega

theorem Mono.anti (h : A' ⊆ A) {p : Stack α} (hp : Mono A p) : Mono A' p :=
  hp.imp (fun h1 z hz h2 => h1 z hz (h h2)) fun h1 z hz h2 => h1 z hz (h h2)
theorem Mono.sub {p q : Stack α} (h : ∀ z ∈ q, z ∈ p) (hp : Mono A p) : Mono A q :=
  hp.imp (fun h1 z hz => h1 z (h z hz)) fun h1 z hz => h1 z (h z hz)
theorem mo_eq {p : Stack α} (h : Mono A p) : mo A p = al A p := ite_eq_left h
theorem mo_le (p : Stack α) : mo A p ≤ al A p := by unfold mo; split_ifs <;> omega
theorem mu_eq {p : Stack α} (h : Mono A p) : mu A A' p = al A' p := ite_eq_left h
theorem mu_zero {p : Stack α} (h : ¬ Mono A p) : mu A A' p = 0 := ite_eq_right h
theorem mu_rv (p : Stack α) : mu A A' (rv p) = mu A A' p := by
  have : Mono A (rv p) ↔ Mono A p := by
    have key : ∀ q : Stack α, Mono A q → Mono A (rv q) := by
      intro q h
      have hm : ∀ z ∈ rv q, lower z ∈ q := by
        intro z hz
        simp only [rv, List.mem_reverse, List.mem_map] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        simpa [lower] using hx
      rcases h with h | h
      · exact .inr fun z hz => h _ (hm z hz)
      · refine .inl fun z hz h2 => h _ (hm z hz) (by rwa [lower_lower_end])
    exact ⟨fun h => by have := key _ h; rwa [rv_rv] at this, key p⟩
  unfold mu; rw [al_rv]; simp only [this]
theorem big_rv (c : ℕ) (p : Stack α) : big c A (rv p) = big c A p := by unfold big; rw [al_rv]

/-- the number of ends of `A` in the pieces `L` -/
theorem Sm_card [Fintype α] {L : List (Stack α)} (h : (nm L).Nodup) :
    Sm (al A) L = (Finset.univ.filter fun e : End α => e ∈ A ∧ e.1 ∈ nm L).card := by
  rw [Sm_al, ← List.sum_toFinset _ h, Finset.card_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ nm L)
    (fun a => ∑ b, if (a, b) ∈ A ∧ a ∈ nm L then 1 else 0)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun a => ¬ a ∈ nm L), add_zero]
  · refine Finset.sum_congr (by ext; simp) fun a ha => ?_
    have := (Finset.mem_filter.1 ha).2
    simp only [ew, this, and_true, Fintype.sum_bool]
  · intro a ha
    have := (Finset.mem_filter.1 ha).2
    simp [this]

theorem FullS.card [Fintype α] {L : List (Stack α)} (h : FullS L) :
    Sm (al A) L = (Finset.univ.filter fun e : End α => e ∈ A).card := by
  rw [Sm_card h.1]; congr 1; ext e; simp [h.2 e.1]

/-- few ends die -/
theorem drop [Fintype α] {L : List (Stack α)} (h : (nm L).Nodup) (S : Finset (End α)) (hS : ∀ e ∈ A, e ∉ A' → e ∈ S) :
    Sm (al A) L ≤ Sm (al A') L + S.card := by
  rw [Sm_card h, Sm_card h, ← Finset.card_union_add_card_inter]
  refine le_trans (Finset.card_le_card ?_) (Nat.le_add_right _ _)
  intro e he
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he
  by_cases h3 : e ∈ A'
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h2⟩)
  · exact Finset.mem_union_right _ (hS e h1 h3)

/-- the potential -/
noncomputable def pot (a b c d : ℕ) (L : List (Stack α)) (A : Set (End α)) (E : Links α) : ℤ :=
  a * (Sm (al A) L : ℤ) + d * (E.ncard : ℤ) + b * (Sm (mo A) L : ℤ) - Sm (big c A) L

/-- **One move.** The pieces `I` are replaced by `O`, at most `k` ends die. -/
theorem pot_step [Fintype α] {a b c d k g : ℕ} {t : ℤ} {L L' I O R : List (Stack α)} {E E' : Links α} (hL : FullS L)
    (h1 : L.Perm (I ++ R)) (h2 : L'.Perm (O ++ R)) (hn : (nm O).Perm (nm I)) (hA : A' ⊆ A) (S : Finset (End α))
    (hS : ∀ e ∈ A, e ∉ A' → e ∈ S) (hk : S.card ≤ k) (hg : Sm (mu A A') I + g ≤ Sm (mo A') O)
    (ht : (Sm (big c A') O : ℤ) ≤ Sm (big c A) I + t) :
    pot a b c d L A E - (a + b) * k + b * g - t + d * ((E'.ncard : ℤ) - E.ncard) ≤ pot a b c d L' A' E' := by
  have e1 : Sm (al A') L' = Sm (al A') L := by
    rw [Sm_al, Sm_al]
    refine (List.Perm.map _ ?_).sum_eq
    refine (nm_perm h2).trans (.trans ?_ (nm_perm h1).symm)
    rw [nm_append, nm_append]; exact hn.append_right _
  have e2 := (drop hL.1 S hS).trans (Nat.add_le_add_left hk _)
  have e3 : Sm (mo A) L ≤ Sm (mu A A') L + k := by
    have : Sm (fun p => mo A p + al A' p) L ≤ Sm (fun p => mu A A' p + al A p) L := by
      refine Sm_le fun p _ => ?_
      by_cases hp : Mono A p
      · rw [mo_eq hp, mu_eq hp]; omega
      · have := al_mono hA p
        simp only [mo, mu, hp, ite_false]; omega
    rw [Sm_add, Sm_add] at this
    omega
  have e4 : Sm (mu A A') R ≤ Sm (mo A') R := Sm_le fun p _ => by
    by_cases hp : Mono A p
    · rw [mo_eq (hp.anti hA), mu_eq hp]
    · simp [mu, hp]
  have e5 : Sm (big c A') R ≤ Sm (big c A) R := Sm_le fun p _ => Nat.sub_le_sub_right (al_mono hA p) _
  have f1 := Sm_perm (mu A A') h1
  have f2 := Sm_perm (mo A') h2
  have f3 := Sm_perm (big c A) h1
  have f4 := Sm_perm (big c A') h2
  rw [Sm_append] at f1 f2 f3 f4
  have g1 : (a : ℤ) * Sm (al A) L ≤ a * (Sm (al A') L' + k) :=
    mul_le_mul_of_nonneg_left (by rw [e1]; exact_mod_cast e2) (by positivity)
  have g2 : (b : ℤ) * (Sm (mo A) L + g) ≤ b * (Sm (mo A') L' + k) :=
    mul_le_mul_of_nonneg_left (by norm_cast; omega) (by positivity)
  have g3 : (Sm (big c A') L' : ℤ) ≤ Sm (big c A) L + t := by
    rw [f3, f4]; push_cast
    have : (Sm (big c A') R : ℤ) ≤ Sm (big c A) R := by exact_mod_cast e5
    linarith
  unfold pot
  linarith

/-! ### Ends that are alive -/

def Al (H X : Links α) : Set (End α) := {e | (∃ f, s(e, f) ∈ X) ∧ ∃ g, s(e, g) ∈ H ∧ ∃ f, s(g, f) ∈ X}

theorem Al.anti {H X X' : Links α} (h : X' ⊆ X) : Al H X' ⊆ Al H X := by
  rintro e ⟨⟨f, h1⟩, g, h2, f', h3⟩
  exact ⟨⟨f, h h1⟩, g, h2, f', h h3⟩

theorem Al.mate {H X : Links α} {e g : End α} (h : s(e, g) ∈ H) (hH : Matching H) (he : e ∈ Al H X) : g ∈ Al H X := by
  obtain ⟨⟨f, h1⟩, g', h2, h3⟩ := he
  obtain rfl := hH _ _ _ h h2
  exact ⟨h3, e, by rwa [Sym2.eq_swap], f, h1⟩

/-- an end dies only if its link or the link of its partner is cut -/
theorem Al.dead {H X Z : Links α} {e : End α} (h : e ∈ Al H X) (h' : e ∉ Al H (X \ Z)) :
    (∃ l ∈ Z, e ∈ l) ∨ ∃ g, s(e, g) ∈ H ∧ ∃ l ∈ Z, g ∈ l := by
  obtain ⟨⟨f, h1⟩, g, h2, f', h3⟩ := h
  by_contra h4
  push Not at h4
  exact h' ⟨⟨f, h1, fun h5 => h4.1 _ h5 (Sym2.mem_mk_left _ _)⟩, g, h2, f', h3, fun h5 =>
    h4.2 g h2 _ h5 (Sym2.mem_mk_left _ _)⟩

/-- the partner of an end, or the end itself -/
noncomputable def mt (H : Links α) (e : End α) : End α := if h : ∃ f, s(e, f) ∈ H then h.choose else e

theorem mt_eq {H : Links α} (hH : Matching H) {e f : End α} (h : s(e, f) ∈ H) : mt H e = f := by
  have h1 : ∃ f, s(e, f) ∈ H := ⟨f, h⟩
  have : mt H e = h1.choose := dite_eq_left h1
  rw [this]; exact hH _ _ _ h1.choose_spec h

/-- one cut kills at most four ends -/
theorem Al.kill_one {H X : Links α} (hH : Matching H) {x y : End α} :
    ∀ e ∈ Al H X, e ∉ Al H (X \ {s(x, y)}) → e ∈ ({x, mt H x, y, mt H y} : Finset (End α)) := by
  intro e h1 h2
  rcases Al.dead h1 h2 with ⟨l, rfl, h3⟩ | ⟨g, h4, l, rfl, h3⟩
  · rcases Sym2.mem_iff.1 h3 with rfl | rfl <;> simp
  · rw [Sym2.eq_swap] at h4
    rcases Sym2.mem_iff.1 h3 with rfl | rfl <;> simp [mt_eq hH h4]

/-- a contact kills at most six ends -/
theorem Al.kill_two {H X : Links α} (hH : Matching H) {x y z w : End α} (h : s(y, z) ∈ H) :
    ∀ e ∈ Al H X, e ∉ Al H (X \ {s(x, y), s(z, w)}) → e ∈ ({x, mt H x, y, z, w, mt H w} : Finset (End α)) := by
  have h' : s(z, y) ∈ H := by rwa [Sym2.eq_swap]
  have m1 := mt_eq hH h
  have m2 := mt_eq hH h'
  intro e h1 h2
  rcases Al.dead h1 h2 with ⟨l, rfl | rfl, h3⟩ | ⟨g, h4, l, rfl | rfl, h3⟩
  · rcases Sym2.mem_iff.1 h3 with rfl | rfl <;> simp
  · rcases Sym2.mem_iff.1 h3 with rfl | rfl <;> simp
  all_goals
    rw [Sym2.eq_swap] at h4
    rcases Sym2.mem_iff.1 h3 with rfl | rfl <;> have := mt_eq hH h4 <;> simp_all

/-- the same with a further cut, where two of the ends are dead already -/
theorem Al.kill_three {H X : Links α} (hH : Matching H) {x y z w u v : End α} (h : s(y, z) ∈ H) (hw : w ∉ Al H X)
    (hv : v ∉ Al H X) :
    ∀ e ∈ Al H X, e ∉ Al H ((X \ {s(u, v)}) \ {s(x, y), s(z, w)}) →
      e ∈ ({x, mt H x, y, z, u, mt H u} : Finset (End α)) := by
  have h' : s(z, y) ∈ H := by rwa [Sym2.eq_swap]
  have m1 := mt_eq hH h
  have m2 := mt_eq hH h'
  intro e h1 h2
  rw [Set.sdiff_sdiff] at h2
  rcases Al.dead h1 h2 with ⟨l, rfl | rfl | rfl, h3⟩ | ⟨g, h4, l, hl, h3⟩
  · rcases Sym2.mem_iff.1 h3 with rfl | rfl
    · simp
    · exact absurd h1 hv
  · rcases Sym2.mem_iff.1 h3 with rfl | rfl <;> simp
  · rcases Sym2.mem_iff.1 h3 with rfl | rfl
    · simp
    · exact absurd h1 hw
  · have h5 := Al.mate h4 hH h1
    rw [Sym2.eq_swap] at h4
    have h6 := mt_eq hH h4
    rcases hl with rfl | rfl | rfl
    · rcases Sym2.mem_iff.1 h3 with rfl | rfl
      · simp [h6]
      · exact absurd h5 hv
    · rcases Sym2.mem_iff.1 h3 with rfl | rfl
      · simp [h6]
      · have : z = e := m1.symm.trans h6
        simp [this]
    · rcases Sym2.mem_iff.1 h3 with rfl | rfl
      · have : y = e := m2.symm.trans h6
        simp [this]
      · exact absurd h5 hw

theorem card_six (a b c d e f : End α) : ({a, b, c, d, e, f} : Finset (End α)).card ≤ 6 := Finset.card_le_six
theorem card_four (a b c d : End α) : ({a, b, c, d} : Finset (End α)).card ≤ 4 := Finset.card_le_four

end Pancake.FT
