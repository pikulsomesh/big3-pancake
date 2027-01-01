import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-! Certificates for coset enumeration. A certificate lists some points `wD` and a chain of facts
`g • p = q`, each of which follows from earlier ones and one relation. If some of the points are closed
under `a, b, c`, there are no other points. -/

namespace EvenEight

/-- `(i, g, j, _)`: the letter `g` maps the point `i` to the point `j`. Letters are `a, b, c, 1` for
`0, 1, 2, 3`. `none` is a fact by definition; `some l` is a path of earlier facts from `j` to `i`, where
`0` stands for the fact before. -/
abbrev Fact := ℕ × ℕ × ℕ × Option (List ℕ)

/-- a certificate -/
structure Cert where
  /-- the relations, as words -/
  rels : List (List ℕ)
  /-- the points, as words -/
  words : List (List ℕ)
  /-- the facts -/
  facts : List Fact
  /-- the points that are left -/
  live : List ℕ

namespace Cert

/-- follow a path of facts -/
def walk (acc : List Fact) : List ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], i, w => some (i, w)
  | d :: ds, i, w => match acc[d]? with
    | none => none
    | some f => if f.1 = i then walk acc ds f.2.2.1 (f.2.1 :: w)
      else if f.2.2.1 = i then walk acc ds f.1 (f.2.1 :: w) else none

/-- `w` is empty, a square of a letter, or a rotation of a relation or of its reverse -/
def isRel (rels : List (List ℕ)) (w : List ℕ) : Bool :=
  w == [] || w == [0, 0] || w == [1, 1] || w == [2, 2] ||
    rels.any fun r => (List.range r.length).any fun k => r.rotate k == w || r.reverse.rotate k == w

/-- one fact -/
def okFact (C : Cert) (acc : List Fact) (f : Fact) : Bool :=
  match f.2.2.2 with
  | none => (f.1 == 0 && f.2.2.1 == 0 && (f.2.1 == 1 || f.2.1 == 2) && C.words.getD 0 [] == []) ||
      C.words.getD f.2.2.1 [] == f.2.1 :: C.words.getD f.1 []
  | some l => match walk acc l f.2.2.1 [] with
    | none => false
    | some (i, w) => i == f.1 && isRel C.rels ((f.2.1 :: w).filter fun x => x != 3)

/-- all facts -/
def okFacts (C : Cert) : List Fact → List Fact → Bool
  | _, [] => true
  | acc, f :: fs => okFact C acc f && okFacts C (f :: acc) fs

/-- the certificate is valid -/
def ok (C : Cert) : Bool :=
  okFacts C [] C.facts && C.words.getD 0 [] == [] && C.live.contains 0 &&
    C.live.all fun x => [0, 1, 2].all fun g => C.facts.any fun f =>
      f.2.1 == g && (f.1 == x && C.live.contains f.2.2.1 || f.2.2.1 == x && C.live.contains f.1)

variable {G : Type*} [Group G]

/-- the letters -/
def lt (a b c : G) : ℕ → G
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => 1

/-- the value of a word -/
def ev (a b c : G) (w : List ℕ) : G := (w.map (lt a b c)).prod

variable {a b c : G} {D : Subgroup G}

@[simp] lemma ev_nil : ev a b c [] = 1 := rfl
lemma ev_cons (g : ℕ) (w : List ℕ) : ev a b c (g :: w) = lt a b c g * ev a b c w := by simp [ev]
lemma ev_append (v w : List ℕ) : ev a b c (v ++ w) = ev a b c v * ev a b c w := by simp [ev]

lemma ev_filter (w : List ℕ) : ev a b c (w.filter fun x => x != 3) = ev a b c w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    by_cases h : g = 3
    · subst h; rw [ev_cons, ← ih]; simp [lt]
    · rw [List.filter_cons_of_pos (by simpa using h), ev_cons, ev_cons, ih]

lemma ev_rotate {w : List ℕ} (h : ev a b c w = 1) (k : ℕ) : ev a b c (w.rotate k) = 1 := by
  rw [← List.rotate_mod]
  rcases w.eq_nil_or_concat with rfl | ⟨_, _, hw⟩
  · simp
  have hk : k % w.length ≤ w.length := (Nat.mod_lt _ (by rw [hw]; simp)).le
  rw [List.rotate_eq_drop_append_take hk, ev_append]
  rw [← List.take_append_drop (k % w.length) w, ev_append] at h
  exact mul_eq_one_comm.1 h

variable (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
include ha hb hc

lemma lt_sq (g : ℕ) : lt a b c g * lt a b c g = 1 := by
  rcases g with _ | _ | _ | g <;> simp [lt, ha, hb, hc]

lemma ev_reverse (w : List ℕ) : ev a b c w.reverse = (ev a b c w)⁻¹ := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [List.reverse_cons, ev_append, ih, ev_cons, ev_cons, ev_nil, mul_one, mul_inv_rev,
      inv_eq_of_mul_eq_one_left (lt_sq ha hb hc g)]

lemma isRel_sound {rels : List (List ℕ)} (hr : ∀ r ∈ rels, ev a b c r = 1) {w : List ℕ}
    (h : isRel rels w = true) : ev a b c w = 1 := by
  simp only [isRel, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | ⟨r, h1, k, -, h2 | h2⟩
  · rfl
  · simpa [ev, lt] using ha
  · simpa [ev, lt] using hb
  · simpa [ev, lt] using hc
  · rw [← h2]; exact ev_rotate (hr r h1) k
  · rw [← h2]; exact ev_rotate (by rw [ev_reverse ha hb hc, hr r h1, inv_one]) k

variable (C : Cert)

/-- the points of the certificate -/
def pt (a b c : G) (D : Subgroup G) (i : ℕ) : G ⧸ D := ((ev a b c (C.words.getD i []) : G) : G ⧸ D)

omit ha hb hc in
lemma walk_sound (hl : ∀ g, lt a b c g * lt a b c g = 1) {acc : List Fact}
    (h : ∀ f ∈ acc, lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1) (x : G ⧸ D) :
    ∀ (l : List ℕ) (i : ℕ) (w : List ℕ) (j : ℕ) (v : List ℕ), walk acc l i w = some (j, v) →
      ev a b c w • x = C.pt a b c D i → ev a b c v • x = C.pt a b c D j := by
  intro l
  induction l with
  | nil => intro i w j v h1 h2; simp only [walk, Option.some.injEq, Prod.mk.injEq] at h1
           rw [← h1.1, ← h1.2]; exact h2
  | cons d ds ih =>
    intro i w j v h1 h2
    rw [walk] at h1
    split at h1
    · exact absurd h1 (by simp)
    · rename_i f hf
      have h3 := h f (List.mem_of_getElem? hf)
      split_ifs at h1 with h4 h5
      · refine ih _ _ _ _ h1 ?_
        rw [ev_cons, mul_smul, h2, ← h4, h3]
      · refine ih _ _ _ _ h1 ?_
        rw [ev_cons, mul_smul, h2, ← h5, ← h3, smul_smul, hl, one_smul]

lemma okFacts_sound (hbD : b ∈ D) (hcD : c ∈ D) (hr : ∀ r ∈ C.rels, ev a b c r = 1) :
    ∀ (fs acc : List Fact), okFacts C acc fs = true →
    (∀ f ∈ acc, lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1) →
    ∀ f ∈ fs, lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1 := by
  intro fs
  induction fs with
  | nil => intro _ _ _ f hf; exact absurd hf (by simp)
  | cons f fs ih =>
    intro acc h1 h2
    rw [okFacts, Bool.and_eq_true] at h1
    have h3 : lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1 := by
      have h4 := h1.1
      unfold okFact at h4
      split at h4
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
        rcases h4 with ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ | h5
        · rw [h5, h6, pt, h8]
          change ((_ * _ : G) : G ⧸ D) = _
          refine (QuotientGroup.eq.2 ?_).symm
          rcases h7 with h7 | h7 <;> rw [h7] <;> simpa [lt]
        · rw [pt, pt, h5, ev_cons]; rfl
      · split at h4
        · exact absurd h4 (by simp)
        · rename_i i w hw
          rw [Bool.and_eq_true, beq_iff_eq] at h4
          have h5 := walk_sound C (lt_sq ha hb hc) h2 (C.pt a b c D f.2.2.1) _ _ _ _ _ hw (by simp)
          have h6 := isRel_sound ha hb hc hr h4.2
          rw [ev_filter, ev_cons] at h6
          rw [← h4.1, ← h5, smul_smul, h6, one_smul]
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · exact h3
    · exact ih (f :: acc) h1.2 (fun f'' hf'' => by
        rcases List.mem_cons.1 hf'' with rfl | hf''
        exacts [h3, h2 _ hf'']) f' hf'

/-- **A valid certificate bounds the number of points.** -/
theorem sound (hbD : b ∈ D) (hcD : c ∈ D) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hr : ∀ r ∈ C.rels, ev a b c r = 1) (h : C.ok = true) : Nat.card (G ⧸ D) ≤ C.live.length := by
  classical
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hf := okFacts_sound ha hb hc C hbD hcD hr C.facts [] h1 (by simp)
  have hs : ∀ g ∈ [0, 1, 2], ∀ i ∈ C.live, ∃ j ∈ C.live, lt a b c g • C.pt a b c D i = C.pt a b c D j := by
    intro g hg i hi
    obtain ⟨f, h5, h6, ⟨h7, h8⟩ | ⟨h7, h8⟩⟩ := h4 i hi g hg
    · exact ⟨_, h8, by rw [← h6, ← h7]; exact hf f h5⟩
    · refine ⟨_, h8, ?_⟩
      rw [← h6, ← h7, ← hf f h5, smul_smul, lt_sq ha hb hc, one_smul]
  have key : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G), ∀ i ∈ C.live, ∃ j ∈ C.live,
      x • C.pt a b c D i = C.pt a b c D j := by
    intro x hx
    have hs' : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ ∀ i ∈ C.live, ∃ j ∈ C.live,
        y • C.pt a b c D i = C.pt a b c D j := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨inv_eq_of_mul_eq_one_left ha, hs 0 (by simp)⟩
      · exact ⟨inv_eq_of_mul_eq_one_left hb, hs 1 (by simp)⟩
      · exact ⟨inv_eq_of_mul_eq_one_left hc, hs 2 (by simp)⟩
    induction hx using Subgroup.closure_induction with
    | mem y hy => exact (hs' y hy).2
    | one => exact fun i hi => ⟨i, hi, one_smul _ _⟩
    | mul x y _ _ h5 h6 =>
      intro i hi
      obtain ⟨j, hj, e⟩ := h6 i hi
      obtain ⟨k, hk, e'⟩ := h5 j hj
      exact ⟨k, hk, by rw [mul_smul, e, e']⟩
    | inv x hx h5 =>
      intro i hi
      -- a permutation of a finite set
      have hfin : (C.pt a b c D '' {i | i ∈ C.live}).Finite := (List.finite_toSet C.live).image _
      have hmaps : Set.MapsTo (fun p : G ⧸ D => x • p) (C.pt a b c D '' {i | i ∈ C.live})
          (C.pt a b c D '' {i | i ∈ C.live}) := by
        rintro _ ⟨i, hi, rfl⟩
        obtain ⟨j, hj, e⟩ := h5 i hi
        exact ⟨j, hj, e.symm⟩
      have hsurj := (hfin.surjOn_iff_bijOn_of_mapsTo hmaps).2
        ((Set.Finite.injOn_iff_bijOn_of_mapsTo hfin hmaps).1 (MulAction.injective x).injOn)
      obtain ⟨_, ⟨j, hj, rfl⟩, e⟩ := hsurj ⟨i, hi, rfl⟩
      exact ⟨j, hj, by rw [← e]; simp⟩
  let f : Fin C.live.length → G ⧸ D := fun i => C.pt a b c D (C.live.get i)
  have hsurj : Function.Surjective f := by
    intro p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨j, hj, e⟩ := key g (by rw [hgen]; trivial) 0 h3
    obtain ⟨k, hk⟩ := List.get_of_mem hj
    refine ⟨k, ?_⟩
    change C.pt a b c D _ = _
    rw [hk, ← e, pt, h2]
    change ((g * 1 : G) : G ⧸ D) = _
    rw [mul_one]
  have := Nat.card_le_card_of_surjective f hsurj
  rwa [Nat.card_fin] at this

end Cert

end EvenEight
