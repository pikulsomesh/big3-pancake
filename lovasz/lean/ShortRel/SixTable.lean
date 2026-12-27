import ShortRel.SixForest

/-! Few neighbours: a table of the points, found by coset enumeration and checked here. A *step* deduces
one more entry from a relation, all other entries on the way round being known
(`lovasz/SIX_POINTS.md`, section 4). -/

namespace ShortRel.Table

open HardCase
open TheoremD hiding Good Good.const Good.connected

universe u

/-- The letter `a`, `b` or `c`. -/
def ltr {G : Type u} (a b c : G) : ℕ → G
  | 0 => a
  | 1 => b
  | _ => c

/-- The value of a word in the letters `0, 1, 2`. -/
def ev {G : Type u} [Group G] (a b c : G) : List ℕ → G
  | [] => 1
  | g :: w => ltr a b c g * ev a b c w

/-- `(bc)ᵏ`. -/
def rot : ℕ → List ℕ
  | 0 => []
  | k + 1 => 1 :: 2 :: rot k

/-- The relations. The last one holds on the points only. -/
def rel (d : ℕ) : ℕ → List ℕ
  | 0 => [0, 1, 0, 1, 0, 1]
  | 1 => [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0]
  | 2 => [2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1]
  | 3 => [1, 2, 1, 2, 1, 0, 1, 2, 1, 2, 1, 0]
  | _ => rot d

/-- A known entry: the letter `g` sends the point `i` to the point `j`. -/
abbrev Entry := ℕ × ℕ × ℕ

def look : List Entry → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | e :: K, g, i => if e.1 = g ∧ e.2.1 = i then some e.2.2 else look K g i

def trace (K : List Entry) : List ℕ → ℕ → Option ℕ
  | [], v => some v
  | g :: w, v => (trace K w v).bind (look K g)

/-- Use a rotated relation at the point `v`. -/
def step (d : ℕ) (K : List Entry) (s : Entry) : List Entry :=
  match (rel d s.1).drop s.2.1 ++ (rel d s.1).take s.2.1 with
  | [] => K
  | g :: w => match trace K w s.2.2 with
    | none => K
    | some u => (g, u, s.2.2) :: (g, s.2.2, u) :: K

/-- The entries that hold by the choice of the words. -/
def tree : List Entry → List Entry
  | [] => [(1, 0, 0), (2, 0, 0)]
  | e :: K => e :: (e.1, e.2.2, e.2.1) :: tree K

/-- The data: `n` points, a word for each point, the table, the neighbours of each point. -/
structure Data where
  d : ℕ
  n : ℕ
  W : List (List ℕ)
  A : List (List ℕ)
  nb : List (List ℕ)
  tr : List Entry
  st : List Entry

variable (T : Data)

def Data.w (i : ℕ) : List ℕ := T.W.getD i []

/-- The action of words on the numbers of the points. -/
def Data.act : List ℕ → ℕ → ℕ
  | [], i => i
  | g :: w, i => (T.A.getD g []).getD (Data.act w i) 0

/-- A word that is trivial moves a point to a neighbour. -/
def Data.bad (w : List ℕ) : Prop :=
  ∃ i < T.n, T.act w i ∈ T.nb.getD i [] ∨
    ∃ m < T.n, T.act (w ++ (T.w m ++ (w ++ (T.w m).reverse))) i ∈ T.nb.getD i []

instance (w : List ℕ) : Decidable (T.bad w) := by unfold Data.bad; infer_instance

/-- What is checked by computation. -/
structure Data.Ok : Prop where
  pos : 0 < T.n
  w0 : T.w 0 = []
  tr : ∀ e ∈ T.tr, T.w e.2.2 = e.1 :: T.w e.2.1
  look : ∀ g < 3, ∀ i < T.n, look (T.st.foldl (step T.d) (tree T.tr)) g i =
    some ((T.A.getD g []).getD i 0) ∧ (T.A.getD g []).getD i 0 < T.n
  letters : ∀ i < T.n, ∀ g ∈ T.w i, g < 3
  nb : ∀ i < T.n, ∀ j ∈ T.nb.getD i [], ∃ e < T.d, T.act (T.w i ++ (rot e ++ [0])) 0 = j
  back : ∀ i < T.n, ∀ j < T.n, T.act (T.w i).reverse j = 0 → j = i
  inj : ∀ k < T.n, 0 < k → ∀ e < T.d, ∀ f ∈ [[], [2]],
    ((T.w k).length + (rot e ++ f).length) % 2 = 1 ∨ T.bad ((T.w k).reverse ++ (rot e ++ f))

section
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

lemma ev_append (v w : List ℕ) : ev a b c (v ++ w) = ev a b c v * ev a b c w := by
  induction v with
  | nil => simp [ev]
  | cons g v ih => rw [List.cons_append, ev, ev, ih, mul_assoc]

lemma ev_rot (k : ℕ) : ev a b c (rot k) = (b * c) ^ k := by
  induction k with
  | zero => simp [rot, ev]
  | succ k ih => rw [rot, ev, ev, ih, pow_succ', mul_assoc]; rfl

section
variable (P : Par a b c χ)
include P

lemma let_sq (g : ℕ) : ltr a b c g * ltr a b c g = 1 := by
  match g with
  | 0 => exact P.I.a2
  | 1 => exact P.I.b2
  | _ + 2 => exact P.I.c2

lemma ev_reverse (w : List ℕ) : ev a b c w.reverse = (ev a b c w)⁻¹ := by
  induction w with
  | nil => simp [ev]
  | cons g w ih =>
    rw [List.reverse_cons, ev_append, ih, ev, ev, ev, mul_one, mul_inv_rev,
      inv_eq_of_mul_eq_one_left (let_sq P g)]

lemma ev_sign (w : List ℕ) : χ (ev a b c w) = (-1) ^ w.length := by
  induction w with
  | nil => simp [ev]
  | cons g w ih =>
    have : χ (ltr a b c g) = -1 := by
      match g with
      | 0 => exact P.xa
      | 1 => exact P.xb
      | _ + 2 => exact P.xc
    rw [ev, map_mul, ih, this, List.length_cons, pow_succ']

end

/-- The point of the word number `i`. -/
def pt (T : Data) (a b c : G) (i : ℕ) : G ⧸ Subgroup.closure {b, c} := (ev a b c (T.w i) : G)

def Valid (T : Data) (a b c : G) (K : List Entry) : Prop :=
  ∀ e ∈ K, ltr a b c e.1 • pt T a b c e.2.1 = pt T a b c e.2.2

variable {T}

lemma Valid.look {K : List Entry} (h : Valid T a b c K) {g i j : ℕ} (hl : look K g i = some j) :
    ltr a b c g • pt T a b c i = pt T a b c j := by
  induction K with
  | nil => simp [Table.look] at hl
  | cons e K ih =>
    rw [Table.look] at hl
    split_ifs at hl with h1
    · obtain ⟨rfl, rfl⟩ := h1
      have := h e (by simp)
      rwa [Option.some.inj hl] at this
    · exact ih (fun e he => h e (by simp [he])) hl

lemma Valid.trace {K : List Entry} (h : Valid T a b c K) {w : List ℕ} {v u : ℕ}
    (hl : trace K w v = some u) : ev a b c w • pt T a b c v = pt T a b c u := by
  induction w generalizing u with
  | nil => rw [Table.trace] at hl; rw [ev, one_smul, Option.some.inj hl]
  | cons g w ih =>
    rw [Table.trace, Option.bind_eq_some_iff] at hl
    obtain ⟨x, h1, h2⟩ := hl
    rw [ev, mul_smul, ih h1, h.look h2]

variable (P : Par a b c χ) (R : Rel a b c)
include P

/-- All words with a trivial action on the points. -/
lemma triv_rotate {w : List ℕ} (h : ∀ p : G ⧸ Subgroup.closure {b, c}, ev a b c w • p = p) (k : ℕ)
    (p : G ⧸ Subgroup.closure {b, c}) : ev a b c (w.drop k ++ w.take k) • p = p := by
  have h1 := h ((ev a b c (w.drop k))⁻¹ • p)
  rw [← List.take_append_drop k w, ev_append] at h1
  simp only [List.take_append_drop] at h1
  rw [mul_smul, smul_inv_smul] at h1
  rw [ev_append, mul_smul, h1, smul_inv_smul]

include R

lemma rots_triv {n : G} (hn : n ∈ rots a b c χ) (p : G ⧸ Subgroup.closure {b, c}) : n • p = p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have := (rots_normal P).conj_mem _ (Subgroup.inv_mem _ hn) g⁻¹
  refine QuotientGroup.eq.2 ?_
  have h2 := this.1
  rw [inv_inv] at h2
  change (n * g)⁻¹ * g ∈ _
  rwa [mul_inv_rev]

variable [Finite G]

lemma rel_triv (hd : (nbrs a (Subgroup.closure {b, c})).ncard = T.d) (r : ℕ)
    (p : G ⧸ Subgroup.closure {b, c}) : ev a b c (rel T.d r) • p = p := by
  have sq : ∀ x y : G, x * x = 1 → y * y = 1 → x * y = y * x → x * y * (x * y) = 1 := by
    intro x y hx hy h
    calc x * y * (x * y) = x * (y * x) * y := by simp only [mul_assoc]
      _ = (x * x) * (y * y) := by rw [← h]; simp only [mul_assoc]
      _ = 1 := by rw [hx, hy, mul_one]
  have ss : c * (a * b * a) * c * (c * (a * b * a) * c) = 1 := by
    simp only [mul_assoc, P.cc, P.aa, P.bb, P.I.c2]
  have rr : b * c * b * c * b * (b * c * b * c * b) = 1 := by
    simp only [mul_assoc, P.cc, P.bb, P.I.b2]
  match r with
  | 0 =>
    have : ev a b c (rel T.d 0) = 1 := by
      calc _ = a * b * a * (b * a * b) := by simp [rel, ev, ltr, mul_assoc]
        _ = 1 := by rw [← P.braid, P.s2]
    rw [this, one_smul]
  | 1 =>
    have : ev a b c (rel T.d 1) = 1 := by
      rw [← sq _ _ ss P.I.a2 R.sa]; simp [rel, ev, ltr, mul_assoc]
    rw [this, one_smul]
  | 2 =>
    have : ev a b c (rel T.d 2) = 1 := by
      rw [← sq _ _ ss P.I.b2 R.sb]; simp [rel, ev, ltr, mul_assoc]
    rw [this, one_smul]
  | 3 =>
    have : ev a b c (rel T.d 3) = 1 := by
      rw [← sq _ _ rr P.I.a2 (comm_r P.I R.braid R.sb)]; simp [rel, ev, ltr, mul_assoc]
    rw [this, one_smul]
  | _ + 4 =>
    change ev a b c (rot T.d) • p = p
    rw [ev_rot, ← hd]
    exact rots_triv P R (pow_nbrs P R) p

lemma Valid.step (hd : (nbrs a (Subgroup.closure {b, c})).ncard = T.d) {K : List Entry}
    (h : Valid T a b c K) (s : Entry) : Valid T a b c (step T.d K s) := by
  have h1 := fun p => triv_rotate P (rel_triv (T := T) P R hd s.1) s.2.1 p
  unfold Table.step
  generalize (rel T.d s.1).drop s.2.1 ++ (rel T.d s.1).take s.2.1 = w at h1
  match w with
  | [] => exact h
  | g :: w =>
    dsimp only
    cases ht : Table.trace K w s.2.2 with
    | none => exact h
    | some u =>
      have h2 := h.trace ht
      have h3 := h1 (pt T a b c s.2.2)
      rw [ev, mul_smul, h2] at h3
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact h3
      rcases List.mem_cons.1 he with rfl | he
      · change ltr a b c g • pt T a b c s.2.2 = pt T a b c u
        rw [← h3, smul_smul, let_sq P, one_smul]
      · exact h e he

variable (O : T.Ok) (hd : (nbrs a (Subgroup.closure {b, c})).ncard = T.d)
include O hd

lemma valid_all : Valid T a b c (T.st.foldl (Table.step T.d) (tree T.tr)) := by
  have h0 : ∀ L : List Entry, (∀ e ∈ L, T.w e.2.2 = e.1 :: T.w e.2.1) → Valid T a b c (tree L) := by
    intro L
    induction L with
    | nil =>
      intro _ e he
      have e0 : pt T a b c 0 = ((1 : G) : G ⧸ Subgroup.closure {b, c}) := by rw [pt, O.w0]; rfl
      rw [tree] at he
      rcases List.mem_cons.1 he with rfl | he
      · change b • pt T a b c 0 = _
        rw [e0]
        exact QuotientGroup.eq.2 (by
          simpa using Subgroup.subset_closure (show b ∈ ({b, c} : Set G) by simp))
      rcases List.mem_cons.1 he with rfl | he
      · change c • pt T a b c 0 = _
        rw [e0]
        exact QuotientGroup.eq.2 (by
          simpa using Subgroup.subset_closure (show c ∈ ({b, c} : Set G) by simp))
      · simp at he
    | cons f L ih =>
      intro hL e he
      have h1 : ltr a b c f.1 • pt T a b c f.2.1 = pt T a b c f.2.2 := by
        rw [pt, pt, hL f (by simp)]; rfl
      rw [tree] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact h1
      rcases List.mem_cons.1 he with rfl | he
      · change ltr a b c f.1 • pt T a b c f.2.2 = pt T a b c f.2.1
        rw [← h1, smul_smul, let_sq P, one_smul]
      · exact ih (fun e he => hL e (by simp [he])) e he
  have h1 : ∀ (S K : List Entry), Valid T a b c K → Valid T a b c (S.foldl (Table.step T.d) K) := by
    intro S
    induction S with
    | nil => exact fun K h => h
    | cons s S ih => exact fun K h => ih _ (h.step P R hd s)
  exact h1 _ _ (h0 _ O.tr)

lemma act_lt {g i : ℕ} (hg : g < 3) (hi : i < T.n) :
    ltr a b c g • pt T a b c i = pt T a b c (T.act [g] i) ∧ T.act [g] i < T.n :=
  ⟨(valid_all P R O hd).look (O.look g hg i hi).1, (O.look g hg i hi).2⟩

lemma act_word {w : List ℕ} (hw : ∀ g ∈ w, g < 3) {i : ℕ} (hi : i < T.n) :
    ev a b c w • pt T a b c i = pt T a b c (T.act w i) ∧ T.act w i < T.n := by
  induction w with
  | nil => exact ⟨by rw [ev, one_smul]; rfl, hi⟩
  | cons g w ih =>
    obtain ⟨h1, h2⟩ := ih fun g hg => hw g (by simp [hg])
    have h3 := act_lt P R O hd (hw g (by simp)) h2
    exact ⟨by rw [ev, mul_smul, h1, h3.1]; rfl, h3.2⟩

lemma surj (x : G ⧸ Subgroup.closure {b, c}) : ∃ i < T.n, pt T a b c i = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have key : ∀ l < 3, ∀ g : G, (∃ i < T.n, pt T a b c i = (g : G ⧸ Subgroup.closure {b, c})) →
      ∃ i < T.n, pt T a b c i = ((ltr a b c l * g : G) : G ⧸ Subgroup.closure {b, c}) := by
    rintro l hl g ⟨i, hi, h⟩
    obtain ⟨h1, h2⟩ := act_lt P R O hd hl hi
    exact ⟨_, h2, by rw [← h1, h]; rfl⟩
  refine P.left_ind (fun g => ∃ i < T.n, pt T a b c i = (g : G ⧸ Subgroup.closure {b, c})) ?_
    (key 0 (by omega)) (key 1 (by omega)) (key 2 (by omega)) g
  exact ⟨0, O.pos, by rw [pt, O.w0]; rfl⟩

omit [Finite G] R hd P O in
lemma rot_lt (k : ℕ) : ∀ g ∈ rot k, g < 3 := by
  induction k with
  | zero => simp [rot]
  | succ k ih =>
    intro g hg
    rw [rot, List.mem_cons, List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    exacts [by omega, by omega, ih g hg]

/-- Neighbours are different points. -/
lemma nb_ne (haD : a ∉ Subgroup.closure {b, c}) {i j : ℕ} (hi : i < T.n) (hj : j ∈ T.nb.getD i []) :
    pt T a b c i ≠ pt T a b c j := by
  obtain ⟨e, -, rfl⟩ := O.nb i hi j hj
  have h0 : pt T a b c 0 = ((1 : G) : G ⧸ Subgroup.closure {b, c}) := by rw [pt, O.w0]; rfl
  have hw : ∀ g ∈ T.w i ++ (rot e ++ [0]), g < 3 := by
    intro g hg
    rw [List.mem_append, List.mem_append] at hg
    rcases hg with hg | hg | hg
    · exact O.letters i hi g hg
    · exact rot_lt e g hg
    · simp at hg; omega
  rw [← (act_word P R O hd hw O.pos).1, h0, pt]
  intro h
  have h1 := QuotientGroup.eq.1 h
  change (ev a b c (T.w i))⁻¹ * (ev a b c (T.w i ++ (rot e ++ [0])) * 1) ∈ _ at h1
  rw [ev_append, ev_append, ev_rot, mul_one, inv_mul_cancel_left] at h1
  have h2 : ev a b c [0] = a := by simp [ev, ltr]
  rw [h2] at h1
  exact haD ((Subgroup.mul_mem_cancel_left _ (Subgroup.pow_mem _ (Subgroup.mul_mem _
    (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))) e)).1 h1)

lemma not_bad (haD : a ∉ Subgroup.closure {b, c}) {w : List ℕ} (hw : ∀ g ∈ w, g < 3)
    (h : ∀ p : G ⧸ Subgroup.closure {b, c}, ev a b c w • p = p) : ¬ T.bad w := by
  rintro ⟨i, hi, h1 | ⟨m, hm, h1⟩⟩
  · refine nb_ne P R O hd haD hi h1 ?_
    rw [← (act_word P R O hd hw hi).1, h]
  · refine nb_ne P R O hd haD hi h1 ?_
    have hm' := O.letters m hm
    rw [← (act_word P R O hd (w := w ++ (T.w m ++ (w ++ (T.w m).reverse))) ?_ hi).1]
    · rw [ev_append, ev_append, ev_append, ev_reverse P, mul_smul, mul_smul, mul_smul, h, h,
        smul_inv_smul]
    · intro g hg
      simp only [List.mem_append, List.mem_reverse] at hg
      rcases hg with hg | hg | hg | hg
      exacts [hw g hg, hm' g hg, hw g hg, hm' g hg]

/-- The points of the table are different. -/
lemma pt_inj (hd0 : 0 < T.d) (haD : a ∉ Subgroup.closure {b, c}) {i j : ℕ} (hi : i < T.n)
    (hj : j < T.n) (h : pt T a b c i = pt T a b c j) : i = j := by
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have h0 : pt T a b c 0 = ((1 : G) : G ⧸ Subgroup.closure {b, c}) := by rw [pt, O.w0]; rfl
  obtain ⟨h1, h2⟩ := act_word P R O hd (w := (T.w i).reverse)
    (fun g hg => O.letters i hi g (List.mem_reverse.1 hg)) hj
  by_cases hk : T.act (T.w i).reverse j = 0
  · exact (O.back i hi j hj hk).symm
  exfalso
  set k := T.act (T.w i).reverse j with hkd
  have h3 : ev a b c (T.w k) ∈ Subgroup.closure {b, c} := by
    have h4 : pt T a b c 0 = pt T a b c k := by
      rw [← h1, ← h, ev_reverse P, h0]
      exact QuotientGroup.eq.2 (by
        change (1 : G)⁻¹ * ((ev a b c (T.w i))⁻¹ * ev a b c (T.w i)) ∈ _
        rw [inv_mul_cancel]; simpa using Subgroup.one_mem _)
    rw [h0] at h4
    simpa using QuotientGroup.eq.1 h4
  obtain ⟨m, hm⟩ := (mem_dihedral P.I.b2 P.I.c2).1 h3
  have hT := pow_nbrs P R
  rw [hd] at hT
  have hd0' : (0 : ℤ) < T.d := by exact_mod_cast hd0
  set e := (m % T.d).toNat with he
  have he2 : (e : ℤ) = m % T.d := Int.toNat_of_nonneg (Int.emod_nonneg _ hd0'.ne')
  have he1 : e < T.d := by have := Int.emod_lt_of_pos m hd0'; omega
  have hme : (b * c) ^ m = ((b * c) ^ T.d) ^ (m / T.d) * (b * c) ^ e := by
    rw [← zpow_natCast (b * c) e, he2, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]
  obtain ⟨f, hf, hfe⟩ : ∃ f ∈ [[], [2]], ev a b c (T.w k) =
      ((b * c) ^ T.d) ^ (m / T.d) * ev a b c (rot e ++ f) := by
    rcases hm with hm | hm
    · exact ⟨[], by simp, by rw [hm, hme, List.append_nil, ev_rot]⟩
    · refine ⟨[2], by simp, ?_⟩
      rw [hm, hme, ev_append, ev_rot, mul_assoc]
      simp [ev, ltr]
  have hT' := (rots a b c χ).zpow_mem hT (m / T.d)
  have hf3 : ∀ g ∈ f, g < 3 := by
    intro g hg
    rcases List.mem_cons.1 hf with rfl | hf
    · simp at hg
    · rw [List.mem_singleton.1 hf] at hg; simp at hg; omega
  rcases O.inj k h2 (Nat.pos_of_ne_zero hk) e he1 f hf with h5 | h5
  · have h6 := congrArg χ hfe
    rw [map_mul, hT'.2.2, one_mul, ev_sign P, ev_sign P] at h6
    have h7 : ((-1 : ℤˣ)) ^ ((T.w k).length + (rot e ++ f).length) = 1 := by
      rw [pow_add, h6, ← pow_add, ← two_mul, pow_mul]; simp
    rw [(Nat.odd_iff.2 h5).neg_one_pow] at h7
    exact absurd h7 (by decide)
  · refine not_bad P R O hd haD ?_ ?_ h5
    · intro g hg
      rw [List.mem_append, List.mem_append, List.mem_reverse] at hg
      rcases hg with hg | hg | hg
      exacts [O.letters k h2 g hg, rot_lt e g hg, hf3 g hg]
    · intro p
      rw [ev_append, ev_reverse P, mul_smul, inv_smul_eq_iff, hfe, mul_smul, rots_triv P R hT']

lemma card_eq (hd0 : 0 < T.d) (haD : a ∉ Subgroup.closure {b, c}) :
    Nat.card (G ⧸ Subgroup.closure {b, c}) = T.n := by
  have : Function.Bijective fun i : Fin T.n => pt T a b c i :=
    ⟨fun i j h => Fin.ext (pt_inj P R O hd hd0 haD i.2 j.2 h), fun x => by
      obtain ⟨i, hi, h⟩ := surj P R O hd x; exact ⟨⟨i, hi⟩, h⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_eq_fintype_card, Fintype.card_fin]

end

/-! ### The forest -/

/-- The first letters of the walk. -/
def walk : ℕ → List ℕ
  | 0 => []
  | k + 1 => walk k ++ [if k = 1 ∨ k = 4 then 1 else 2, 0]

/-- Add the points of the triples that already have a known point. -/
def grow (T : Data) : List (List ℕ) → List ℕ → List ℕ
  | [], C => C
  | g :: S, C =>
    let x := T.act g 0; let y := T.act (g ++ [0]) 0; let z := T.act (g ++ [1, 0]) 0
    grow T S (if x ∈ C ∨ y ∈ C ∨ z ∈ C then x :: y :: z :: C else C)

/-- What is checked about the forest `S`. -/
structure Forest (T : Data) (S : List (List ℕ)) : Prop where
  letters : ∀ w ∈ S, ∀ g ∈ w, g < 3
  nodup : (S.map fun w => T.act w 0).Nodup
  card : 2 * S.length + 6 = T.n
  all : ∀ i < T.n, i ∈ grow T S ((List.range 6).map fun k => T.act (walk k) 0)

variable {T}

theorem hasForest {G : Type u} [Group G] [Finite G] {a b c : G} {χ : G →* ℤˣ} (P : Par a b c χ)
    (R : Rel a b c) (O : T.Ok) (hd : (nbrs a (Subgroup.closure {b, c})).ncard = T.d) (hd0 : 0 < T.d)
    (haD : a ∉ Subgroup.closure {b, c}) {S : List (List ℕ)} (F : Forest T S) : HasForest a b c := by
  classical
  have h0 : pt T a b c 0 = ((1 : G) : G ⧸ Subgroup.closure {b, c}) := by rw [pt, O.w0]; rfl
  have hpt : ∀ w : List ℕ, (∀ g ∈ w, g < 3) →
      ((ev a b c w : G) : G ⧸ Subgroup.closure {b, c}) = pt T a b c (T.act w 0) := by
    intro w hw
    rw [← (act_word P R O hd hw O.pos).1, h0]
    change _ = ((ev a b c w * 1 : G) : G ⧸ Subgroup.closure {b, c})
    rw [mul_one]
  have h3 : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → ∀ v : List ℕ, (∀ g ∈ v, g < 3) → ∀ g ∈ w ++ v, g < 3 := by
    intro w hw v hv g hg
    rcases List.mem_append.1 hg with hg | hg
    exacts [hw g hg, hv g hg]
  have hwalk : ∀ k, (∀ g ∈ walk k, g < 3) ∧ ev a b c (walk k) = start a (six b c) k := by
    intro k
    induction k with
    | zero => exact ⟨by simp [walk], rfl⟩
    | succ k ih =>
      constructor
      · rw [walk]
        refine h3 _ ih.1 _ fun g hg => ?_
        split_ifs at hg <;> simp at hg <;> omega
      · rw [walk, ev_append, ih.2, start, six]
        split_ifs <;> simp [ev, ltr, mul_assoc]
  refine ⟨(S.map (ev a b c)).toFinset, ?_, ?_⟩
  · intro E hE
    -- everything in the grown list is related to the first point
    have key : ∀ (L : List (List ℕ)) (C : List ℕ), (∀ w ∈ L, w ∈ S) →
        (∀ i ∈ C, E (pt T a b c i) (pt T a b c 0)) → ∀ i ∈ grow T L C, E (pt T a b c i) (pt T a b c 0) := by
      intro L
      induction L with
      | nil => exact fun C _ h => h
      | cons w L ih =>
        intro C hL hC
        refine ih _ (fun w hw => hL w (by simp [hw])) ?_
        split_ifs with hx
        swap
        · exact hC
        have hw := F.letters w (hL w (by simp))
        have hg := hE.2 (ev a b c w) (List.mem_toFinset.2 (List.mem_map_of_mem (hL w (by simp))))
        have e1 : ev a b c w * a = ev a b c (w ++ [0]) := by rw [ev_append]; simp [ev, ltr]
        have e2 : ev a b c w * b * a = ev a b c (w ++ [1, 0]) := by
          rw [ev_append]; simp [ev, ltr, mul_assoc]
        rw [e1, e2, hpt _ hw, hpt _ (h3 w hw [0] (by simp)), hpt _ (h3 w hw [1, 0] (by simp))] at hg
        have hx' : E (pt T a b c (T.act w 0)) (pt T a b c 0) := by
          rcases hx with hx | hx | hx
          · exact hC _ hx
          · exact E.trans' hg.1 (hC _ hx)
          · exact E.trans' hg.2 (hC _ hx)
        intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | rfl | rfl | hi
        · exact hx'
        · exact E.trans' (E.symm' hg.1) hx'
        · exact E.trans' (E.symm' hg.2) hx'
        · exact hC i hi
    have h1 : ∀ i < T.n, E (pt T a b c i) (pt T a b c 0) := by
      intro i hi
      refine key S _ (fun w hw => hw) ?_ i (F.all i hi)
      intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hj
      rw [List.mem_range] at hk
      rw [← hpt _ (hwalk k).1, (hwalk k).2, h0]
      exact hE.1 _ ⟨k, hk, rfl⟩ _ ⟨0, by omega, rfl⟩
    intro x y
    obtain ⟨i, hi, rfl⟩ := surj P R O hd x
    obtain ⟨j, hj, rfl⟩ := surj P R O hd y
    exact E.trans' (h1 i hi) (E.symm' (h1 j hj))
  · rw [card_eq P R O hd hd0 haD, List.toFinset_card_of_nodup, List.length_map, F.card]
    have h1 : ((S.map (ev a b c)).map (fun g : G => (g : G ⧸ Subgroup.closure {b, c}))).Nodup := by
      have e : (S.map (ev a b c)).map (fun g : G => (g : G ⧸ Subgroup.closure {b, c})) =
          (S.map fun w => T.act w 0).map (pt T a b c) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun w hw => hpt w (F.letters w hw)
      rw [e]
      refine List.Nodup.map_on ?_ F.nodup
      intro i hi j hj h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hj
      exact pt_inj P R O hd hd0 haD (act_word P R O hd (F.letters v hv) O.pos).2
        (act_word P R O hd (F.letters w hw) O.pos).2 h
    exact List.Nodup.of_map _ h1

end ShortRel.Table
