import PancakeBounds.ShapeReal

/-!
# Checking the lists by the kernel, part 4: a whole shape

`good_of_cert`: if the kernel accepts a certificate for the shape `S`, then `S.Good`.
-/

namespace Pancake.FT.SC
open Pancake.Rows
variable {α : Type}

/-- pairs of neighbours in a list -/
def nxt : List ℕ → List (ℕ × ℕ)
  | x :: y :: l => (x, y) :: nxt (y :: l)
  | _ => []

theorem mem_nxt {l : List ℕ} {i j : ℕ} : (i, j) ∈ nxt l ↔ [i, j] <:+: l := by
  induction l with
  | nil => simp [nxt]
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [nxt, List.not_mem_nil, false_iff]
      intro h; have := h.length_le; simp at this
    | cons y l =>
      rw [nxt, List.mem_cons, ih, List.infix_cons_iff (l₂ := y :: l)]
      refine or_congr ?_ Iff.rfl
      simp [List.cons_prefix_cons]

/-- contacts of the row with the output tokens `r` -/
def ctT (r : List ℕ) : List (ℕ × ℕ) := (nxt r).map fun q => (q.1, co q.2)

/-- a plan: the letters `i` with `u i = a i`, the rows, and for every row the number of its table -/
structure Plan where
  f : List ℕ
  rows : List (List ℕ)
  tb : List ℕ

/-- joined places when the rows `d` are done and the rows `t` are still to come -/
def xl (d t : List (List ℕ)) : List (ℕ × ℕ) := both (d.flatMap ctT ++ t.flatten.map fun o => (o, co o))

def rowsOk (Ts : List Tab) (K : List (ℕ × ℕ)) : List (List ℕ) → List (List ℕ) → List ℕ → Bool
  | _, [], _ => true
  | d, r :: t, n :: ns => (match Ts[n]? with | some T => rowOk T r (xl d t) K | none => false) && rowsOk Ts K (d ++ [r]) t ns
  | _, _ :: _, [] => false

/-- the joined places are a matching and do not touch the row -/
def splitOk (k : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | _, [] => true
  | d, r :: t => ((xl d t).all fun q => decide (look (xl d t) q.1 = q.2 ∧ look (xl d t) q.2 = q.1 ∧ q.1 < 2 * k ∧ q.2 < 2 * k)) &&
      (r.all fun o => decide (look (xl d t) o = 77 ∧ look (xl d t) (co o) = 77 ∧ r ≠ [])) && !r.isEmpty && splitOk k (d ++ [r]) t

/-- the letters where the block is entered at the token above the cut -/
def fl (P : Plan) (i : ℕ) : Bool := P.f.any fun j => Nat.beq j i
def ent (S : Shape) (P : Plan) (i : ℕ) : ℕ := bif fl P i then 2 * i + 1 else 2 * look S.up i
def ext (S : Shape) (P : Plan) (i : ℕ) : ℕ := bif fl P i then 2 * look S.up i else 2 * i + 1

def blkC (S : Shape) (P : Plan) : List (ℕ × ℕ) := (S.blk.flatMap nxt).map fun q => (ext S P q.1, ent S P q.2)

def planOk (S : Shape) (P : Plan) : Bool :=
  decide (P.rows.flatten.length = S.k ∧ (∀ o ∈ P.rows.flatten, o < 2 * S.k) ∧ (∀ i < S.k, i ∈ P.rows.flatten.map (· / 2)) ∧
    (∀ q ∈ P.rows.flatMap ctT, q ∈ blkC S P ∨ q.swap ∈ blkC S P) ∧ (∀ q ∈ blkC S P, q ∈ P.rows.flatMap ctT ∨ q.swap ∈ P.rows.flatMap ctT) ∧
    (∀ q ∈ blkC S P, q.1 < 2 * S.k ∧ q.2 < 2 * S.k)) &&
  (S.blk.all fun B => (B.head?.all fun i => !fl P i) && (B.getLast?.all fun i => fl P i)) && splitOk S.k [] P.rows

def leafS (S : Shape) (Ts : List Tab) (Ps : List Plan) (K : List (ℕ × ℕ)) (i : ℕ) (_ : List ℕ) : Bool :=
  bif Nat.beq (i % 2) 0 then
    match S.stuck[i / 2]? with
    | some p => p.all fun q => Nat.beq (look K (2 * q.1)) (bif q.2.2 then 2 * q.2.1 + 1 else 2 * q.2.1) && Nat.ble (q.2.1 + 1) S.k
    | none => false
  else
    match Ps[i / 2]? with
    | some P => rowsOk Ts K [] P.rows P.tb
    | none => false

def shapeOk (S : Shape) (Ts : List Tab) (Ps : List Plan) (c : Tree) : Bool :=
  Nat.ble (S.k + 1) 39 && Ps.all (planOk S) && (S.up.all fun q => Nat.ble (q.1 + 1) S.k && Nat.ble (q.2 + 1) S.k) &&
    chk (2 * S.k) (fun s t => Nat.beq (s % 2) 1 && Nat.beq (t % 2) 1) (leafS S Ts Ps) c none (both' (S.up.map fun q => (2 * q.2, 2 * q.1 + 1)))

/-! ### Rows one after another -/

section rows
variable (e : ℕ → End α) (G : Links α)

def ctS (L : List (ℕ × ℕ)) : Links α := {l | ∃ q ∈ L, l = s(e q.1, e q.2)}
def cuS (L : List ℕ) : Links α := {l | ∃ o ∈ L, l = s(e o, e (co o))}

/-- the state after the rows `d` -/
def St (d : List (List ℕ)) : Links α := (G \ cuS e d.flatten) ∪ ctS e (d.flatMap ctT)

theorem cuts_rowE (r : List ℕ) : cuts (rowE e r) = cuS e r := by
  ext l
  simp only [cuts, rowE, List.mem_map, cuS, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩; exact ⟨o, ho, Sym2.eq_swap⟩
  · rintro ⟨o, ho, rfl⟩; exact ⟨_, ⟨o, ho, rfl⟩, Sym2.eq_swap⟩

theorem contacts_rowE (r : List ℕ) : contacts (rowE e r) = (ctT r).map fun q => s(e q.1, e q.2) := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    cases r with
    | nil => rfl
    | cons o' r =>
      have : contacts (rowE e (o :: o' :: r)) = s(e o, e (co o')) :: contacts (rowE e (o' :: r)) := rfl
      rw [this, ih]; rfl

theorem nxt_append (l : List ℕ) (x y : ℕ) : nxt (l ++ [x, y]) = nxt (l ++ [x]) ++ [(x, y)] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => simp only [List.cons_append, nxt] at ih ⊢; rw [ih]

/-- the row in the other direction -/
def bk (r : List ℕ) : List ℕ := (r.map co).reverse

theorem nxt_bk (r : List ℕ) : ∀ q, q ∈ ctT (bk r) ↔ q.swap ∈ ctT r := by
  induction r with
  | nil => intro q; simp [bk, ctT, nxt]
  | cons o r ih =>
    cases r with
    | nil => intro q; simp [bk, ctT, nxt]
    | cons o' r =>
      rintro ⟨x, y⟩
      have h1 : bk (o :: o' :: r) = (r.map co).reverse ++ [co o', co o] := by simp [bk]
      have h2 : bk (o' :: r) = (r.map co).reverse ++ [co o'] := by simp [bk]
      have h3 := ih (x, y)
      rw [ctT, h1, nxt_append, ← h2, List.map_append, List.mem_append, ← ctT, h3]
      simp only [ctT, nxt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, co_co, Prod.swap_prod_mk, Prod.mk.injEq]
      tauto

theorem outs_row (r : List ℕ) (rev : Bool) : rowE (fun a => e (tk r a)) (outs r.length rev) = rowE e (bif rev then bk r else r) := by
  have h1 : ∀ i, tk r (2 * i + 1) = r.getD i 0 := by
    intro i; simp only [tk, nbeq, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]; simp
  have h2 : ∀ i, tk r (2 * i) = co (r.getD i 0) := by
    intro i; simp only [tk, nbeq, show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega]; simp
  have h3 : ∀ i, co (2 * i + 1) = 2 * i := by intro i; unfold co; omega
  have h4 : ∀ i, co (2 * i) = 2 * i + 1 := by intro i; unfold co; omega
  have h5 : r = (List.range r.length).map fun i => r.getD i 0 := by
    apply List.ext_getElem <;> simp
    intro i hi; simp [List.getElem?_eq_getElem hi]
  cases rev
  · simp only [Bool.cond_false, outs, rowE, List.map_map]
    conv_rhs => rw [h5, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, h1, h2, h3]
  · simp only [Bool.cond_true, outs, rowE, bk, List.map_map, List.map_reverse]
    conv_rhs => rw [h5, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, h1, h2, h4, co_co]

def Same (r : List ℕ) (r' : Row α) : Prop := r' = rowE e r ∨ r' = rowE e (bk r)

theorem Same.cuts {r : List ℕ} {r' : Row α} (h : Same e r r') : cuts r' = cuS e r := by
  rcases h with rfl | rfl
  · exact cuts_rowE e r
  · rw [cuts_rowE]
    ext l
    simp only [cuS, bk, List.mem_reverse, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨o, ho, rfl⟩, rfl⟩; exact ⟨o, ho, by rw [co_co, Sym2.eq_swap]⟩
    · rintro ⟨o, ho, rfl⟩; exact ⟨_, ⟨o, ho, rfl⟩, by rw [co_co, Sym2.eq_swap]⟩

theorem Same.contacts {r : List ℕ} {r' : Row α} (h : Same e r r') (l) : l ∈ contacts r' ↔ l ∈ ctS e (ctT r) := by
  rcases h with rfl | rfl
  · rw [contacts_rowE, List.mem_map]; exact ⟨fun ⟨q, h, h'⟩ => ⟨q, h, h'.symm⟩, fun ⟨q, h, h'⟩ => ⟨q, h, h'.symm⟩⟩
  · rw [contacts_rowE, List.mem_map]
    constructor
    · rintro ⟨q, h, rfl⟩; exact ⟨q.swap, (nxt_bk r q).1 h, Sym2.eq_swap⟩
    · rintro ⟨q, h, rfl⟩; exact ⟨q.swap, (nxt_bk r _).2 (by simpa using h), Sym2.eq_swap⟩

theorem Same.perm {r : List ℕ} {r' : Row α} (h : Same e r r') : (r'.map cut).Perm (r.map fun o => s(e o, e (co o))) := by
  rcases h with rfl | rfl
  · rw [rowE, List.map_map]
    refine .of_eq (List.map_congr_left fun o _ => ?_)
    exact Sym2.eq_swap
  · rw [rowE, bk, List.map_map, List.map_reverse, List.map_map]
    refine (List.reverse_perm _).trans (.of_eq (List.map_congr_left fun o _ => ?_))
    simp [cut, co_co]

end rows

/-- what the checks say about the tokens -/
structure Base (e : ℕ → End α) (G : Links α) (k : ℕ) (rows : List (List ℕ)) : Prop where
  inj : ∀ s < 2 * k, ∀ t < 2 * k, e s = e t → s = t
  cut : CL e k ⊆ G
  lt : ∀ o ∈ rows.flatten, o < 2 * k
  all : ∀ i < k, i ∈ rows.flatten.map (· / 2)
  nodup : (rows.flatten.map (· / 2)).Nodup

theorem Base.cut_eq {e : ℕ → End α} {G : Links α} {k : ℕ} {rows : List (List ℕ)} (hB : Base e G k rows) {p q o : ℕ} (hp : p < 2 * k)
    (ho : o < 2 * k) (h : s(e p, e q) = s(e o, e (co o))) : p = o ∨ p = co o := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (hB.inj _ hp _ ho h)
  · exact Or.inr (hB.inj _ hp _ (co_lt ho) h)

theorem one_row {e : ℕ → End α} {G : Links α} {k : ℕ} {rows : List (List ℕ)} (hB : Base e G k rows) (hk : 2 * k ≤ 77)
    (hG : ∃ T, Full T ∧ Realizes T G)
    (hA : ∀ a b, a % 2 = 1 → b % 2 = 1 → ¬ JR e k (G \ CL e k) a b) {K : List (ℕ × ℕ)} (hK : Hold (JR e k (G \ CL e k)) K)
    {d t : List (List ℕ)} {r : List ℕ} (hr : rows = d ++ r :: t)
    (hs1 : ∀ q ∈ xl d t, look (xl d t) q.1 = q.2 ∧ look (xl d t) q.2 = q.1 ∧ q.1 < 2 * k ∧ q.2 < 2 * k)
    (hs2 : ∀ o ∈ r, look (xl d t) o = 77 ∧ look (xl d t) (co o) = 77)
    {T : Tab} (hT : T.Sound) (hok : rowOk T r (xl d t) K = true) {S : Stack α} (hS : Full S) (hSG : Realizes S (St e G d)) :
    ∃ r', Same e r r' ∧ Works (St e G d) r' := by
  have hfl : rows.flatten = d.flatten ++ (r ++ t.flatten) := by rw [hr]; simp
  have hnd := hB.nodup
  rw [hfl, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨-, ⟨hnr, -, hnrt⟩, hnd⟩ := hnd
  have hrl : ∀ o ∈ r, o < 2 * k := fun o ho => hB.lt o (by rw [hfl]; simp [ho])
  have hdl : ∀ o ∈ d.flatten, o < 2 * k := fun o ho => hB.lt o (by rw [hfl]; exact List.mem_append_left _ ho)
  have htl : ∀ o ∈ t.flatten, o < 2 * k := fun o ho => hB.lt o (by rw [hfl]; exact List.mem_append_right _ (List.mem_append_right _ ho))
  -- the tokens of the row
  have htk : ∀ a < 2 * r.length, ∃ o ∈ r, r[a / 2]? = some o ∧ (tk r a = o ∨ tk r a = co o) ∧ (a % 2 = 1 → tk r a = o) ∧ (a % 2 = 0 → tk r a = co o) := by
    intro a ha
    have h1 : a / 2 < r.length := by omega
    refine ⟨r[a / 2], List.getElem_mem _, List.getElem?_eq_getElem h1, ?_⟩
    have h2 : r.getD (a / 2) 0 = r[a / 2] := by simp [List.getElem?_eq_getElem h1]
    rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;> simp [tk, h3, h1]
  have htkl : ∀ a < 2 * r.length, tk r a < 2 * k := by
    intro a ha
    obtain ⟨o, ho, -, h | h, -⟩ := htk a ha
    · rw [h]; exact hrl o ho
    · rw [h]; exact co_lt (hrl o ho)
  have htkc : ∀ a < 2 * r.length, tk r (co a) = co (tk r a) := by
    intro a ha
    obtain ⟨o, -, h1, -, h2, h3⟩ := htk a ha
    obtain ⟨o', -, h1', -, h2', h3'⟩ := htk (co a) (co_lt ha)
    rw [co_div, h1] at h1'
    obtain rfl := Option.some.inj h1'
    rcases Nat.mod_two_eq_zero_or_one a with h4 | h4
    · rw [h3 h4, h2' (by unfold co; omega), co_co]
    · rw [h2 h4, h3' (by unfold co; omega)]
  have htki : ∀ a < 2 * r.length, ∀ b < 2 * r.length, tk r a = tk r b → a = b := by
    intro a ha b hb h
    obtain ⟨o, ho, h1, h2, h3, h4⟩ := htk a ha
    obtain ⟨o', ho', h1', h2', h3', h4'⟩ := htk b hb
    have h5 : o / 2 = o' / 2 := by
      have g1 : tk r a / 2 = o / 2 := by rcases h2 with h2 | h2 <;> rw [h2]; exact co_div o
      have g2 : tk r b / 2 = o' / 2 := by rcases h2' with h2 | h2 <;> rw [h2]; exact co_div o'
      rw [← g1, ← g2, h]
    have h6 : a / 2 = b / 2 := by
      obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 h1'
      refine (hnr.getElem_inj_iff (hi := by simpa using p1) (hj := by simpa using p2)).1 ?_
      simp only [List.getElem_map, q1, q2, h5]
    have h7 : o = o' := by rw [h6, h1'] at h1; exact (Option.some.inj h1).symm
    subst h7
    rcases Nat.mod_two_eq_zero_or_one a with g | g <;> rcases Nat.mod_two_eq_zero_or_one b with g' | g'
    · omega
    · rw [h4 g, h3' g'] at h; exact absurd h (co_ne o)
    · rw [h3 g, h4' g'] at h; exact absurd h.symm (co_ne o)
    · omega
  -- the cuts of the row
  have hCr : CL (fun a => e (tk r a)) r.length = cuS e r := by
    ext l
    simp only [CL, cuS, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨o, ho, -, h | h, -⟩ := htk a ha
      · exact ⟨o, ho, by rw [htkc a ha, h]⟩
      · exact ⟨o, ho, by rw [htkc a ha, h, co_co, Sym2.eq_swap]⟩
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      obtain ⟨o', -, h1, -, h2, -⟩ := htk (2 * i + 1) (by omega)
      rw [show (2 * i + 1) / 2 = i by omega, List.getElem?_eq_getElem hi] at h1
      refine ⟨2 * i + 1, by omega, ?_⟩
      rw [htkc _ (by omega), h2 (by omega), Option.some.inj h1]
  have hcG : ∀ o < 2 * k, s(e o, e (co o)) ∈ G := fun o ho => hB.cut ⟨o, ho, rfl⟩
  have hCrG : cuS e r ⊆ St e G d := by
    rintro _ ⟨o, ho, rfl⟩
    refine Or.inl ⟨hcG o (hrl o ho), ?_⟩
    rintro ⟨o', ho', h⟩
    have h1 : o / 2 = o' / 2 := by
      rcases hB.cut_eq (hrl o ho) (hdl o' ho') h with h | h <;> rw [h]; exact co_div o'
    exact hnd _ (List.mem_map_of_mem ho') _ (List.mem_append_left _ (List.mem_map_of_mem ho)) h1.symm
  obtain ⟨T0, hT0, hTG⟩ := hG
  have hR := jn_real hT0 hTG e k hB.cut hB.inj
  have hi' : ∀ s < 2 * r.length, ∀ t < 2 * r.length, e (tk r s) = e (tk r t) → s = t :=
    fun s hs t ht h => htki s hs t ht (hB.inj _ (htkl s hs) _ (htkl t ht) h)
  have hR' := jn_real hS hSG (fun a => e (tk r a)) r.length (by rw [hCr]; exact hCrG) hi'
  -- the joined places
  have hXs : ∀ p, look (xl d t) p ≠ 77 → look (xl d t) (look (xl d t) p) = p ∧ p ≠ 77 := by
    intro p hp
    have := hs1 _ (look_mem hp)
    exact ⟨this.2.1, by omega⟩
  have hXt : ∀ a < 2 * r.length, look (xl d t) (tk r a) = 77 ∧ tk r a < 77 := by
    intro a ha
    refine ⟨?_, lt_of_lt_of_le (htkl a ha) hk⟩
    obtain ⟨o, ho, -, h | h, -⟩ := htk a ha
    · rw [h]; exact (hs2 o ho).1
    · rw [h]; exact (hs2 o ho).2
  have hH : ∀ l ∈ St e G d \ cuS e r, l ∈ G \ CL e k ∨ ∃ p, look (xl d t) p ≠ 77 ∧ l = s(e p, e (look (xl d t) p)) := by
    have use : ∀ p q, (p, q) ∈ xl d t → look (xl d t) p ≠ 77 ∧ look (xl d t) p = q := by
      intro p q h
      have := hs1 _ h
      simp only at this
      exact ⟨by omega, this.1⟩
    rintro l ⟨⟨h1, h2⟩ | ⟨q, h1, rfl⟩, h3⟩
    · by_cases h4 : l ∈ CL e k
      · right
        obtain ⟨p, hp, rfl⟩ := h4
        obtain ⟨o, ho, h5⟩ := List.mem_map.1 (hB.all (p / 2) (by omega))
        have h6 : s(e p, e (co p)) = s(e o, e (co o)) := by
          rcases eq_or_co h5 with h | h <;> rw [h]; rw [co_co, Sym2.eq_swap]
        rw [hfl, List.mem_append, List.mem_append] at ho
        rcases ho with ho | ho | ho
        · exact absurd ⟨o, ho, h6⟩ h2
        · exact absurd ⟨o, ho, h6⟩ h3
        · obtain ⟨g1, g2⟩ := use o (co o) (by
            refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨o, ho, rfl⟩)))
          exact ⟨o, g1, by rw [g2, h6]⟩
      · exact Or.inl ⟨h1, h4⟩
    · right
      obtain ⟨g1, g2⟩ := use q.1 q.2 (List.mem_append_left _ (List.mem_append_left _ h1))
      exact ⟨q.1, g1, by rw [g2]⟩
  have hsub : ∀ L : List ℕ, (∀ o ∈ L, o < 2 * k) → cuS e L ⊆ CL e k := by
    rintro L hL _ ⟨o, ho, rfl⟩; exact ⟨o, hL o ho, rfl⟩
  have hH2 : G \ CL e k ⊆ St e G d \ cuS e r := fun l hl =>
    ⟨Or.inl ⟨hl.1, fun h => hl.2 (hsub _ hdl h)⟩, fun h => hl.2 (hsub _ hrl h)⟩
  have hH3 : ∀ p, look (xl d t) p ≠ 77 → s(e p, e (look (xl d t) p)) ∈ St e G d \ cuS e r := by
    intro p hp
    have h1 := look_mem hp
    have h2 := hs1 _ h1
    simp only at h2
    constructor
    · rcases mem_both h1 with h3 | h3
      · rcases List.mem_append.1 h3 with h3 | h3
        · exact Or.inr ⟨_, h3, rfl⟩
        · obtain ⟨o, ho, h4⟩ := List.mem_map.1 h3
          obtain ⟨rfl, h5⟩ := Prod.mk.inj h4
          rw [← h5]
          refine Or.inl ⟨hcG o (htl o ho), ?_⟩
          rintro ⟨o', ho', h⟩
          have h1 : o / 2 = o' / 2 := by
            rcases hB.cut_eq (htl o ho) (hdl o' ho') h with h | h <;> rw [h]; exact co_div o'
          exact hnd _ (List.mem_map_of_mem ho') _ (List.mem_append_right _ (List.mem_map_of_mem ho)) h1.symm
      · rcases List.mem_append.1 h3 with h3 | h3
        · exact Or.inr ⟨_, h3, Sym2.eq_swap⟩
        · obtain ⟨o, ho, h4⟩ := List.mem_map.1 h3
          obtain ⟨h4, h5⟩ := Prod.mk.inj h4
          rw [← h4, ← h5, Sym2.eq_swap]
          refine Or.inl ⟨hcG o (htl o ho), ?_⟩
          rintro ⟨o', ho', h⟩
          have h1 : o / 2 = o' / 2 := by
            rcases hB.cut_eq (htl o ho) (hdl o' ho') h with h | h <;> rw [h]; exact co_div o'
          exact hnd _ (List.mem_map_of_mem ho') _ (List.mem_append_right _ (List.mem_map_of_mem ho)) h1.symm
    · rintro ⟨o, ho, h⟩
      rcases hB.cut_eq h2.2.2.1 (hrl o ho) h with h | h
      · rw [h] at hp; exact hp (hs2 o ho).1
      · rw [h] at hp; exact hp (hs2 o ho).2
  have hpath := fun a b (ha : a < 2 * r.length) (hb : b < 2 * r.length) (hab : a ≠ b) =>
    path_iff hR hXs (fun p hp => (hs1 _ (look_mem hp)).2.2.1) hH hH2 hH3 (htkl a ha) (htkl b hb) (fun h => hab (htki a ha b hb h))
      (hXt a ha).1 (hXt b hb).1
  rw [hCr] at hR'
  have hArr := rowOk_sound hk hR hK hA hT hok hXt hR' (fun a b h => (hpath a b h.1 h.2.1 h.2.2.1).1 h.2.2.2) (fun a ha b hb hab n h =>
    ⟨ha, hb, hab, (hpath a b ha hb hab).2 ⟨n, h⟩⟩)
  rw [← hCr] at hArr
  obtain ⟨rev, hw⟩ := works_arr hS hSG (fun a => e (tk r a)) r.length (by rw [hCr]; exact hCrG) hi' hArr
  rw [outs_row] at hw
  cases rev
  · exact ⟨_, Or.inl rfl, hw⟩
  · exact ⟨_, Or.inr rfl, hw⟩

/-- all rows, one after another -/
theorem all_rows {e : ℕ → End α} {G : Links α} {k : ℕ} {rows : List (List ℕ)} (hB : Base e G k rows) (hk : 2 * k ≤ 77)
    (hG : ∃ T, Full T ∧ Realizes T G)
    (hA : ∀ a b, a % 2 = 1 → b % 2 = 1 → ¬ JR e k (G \ CL e k) a b) {K : List (ℕ × ℕ)} (hK : Hold (JR e k (G \ CL e k)) K)
    {Ts : List Tab} (hTs : ∀ T ∈ Ts, T.Sound) : ∀ (t d : List (List ℕ)) (ns : List ℕ), rows = d ++ t → splitOk k d t = true →
      rowsOk Ts K d t ns = true → (∃ S, Full S ∧ Realizes S (St e G d)) → ∃ rs, WorkAll (St e G d) rs ∧ List.Forall₂ (Same e) t rs := by
  intro t
  induction t with
  | nil => intro d ns _ _ _ _; exact ⟨[], trivial, .nil⟩
  | cons r t ih =>
    rintro d ns hr hs hok ⟨S, hS, hSG⟩
    cases ns with
    | nil => simp [rowsOk] at hok
    | cons n ns =>
      simp only [rowsOk, Bool.and_eq_true] at hok
      obtain ⟨h1, h2⟩ := hok
      simp only [splitOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨h3, h4⟩, -⟩, h5⟩ := hs
      split at h1
      · rename_i T hT
        obtain ⟨r', hr', hw⟩ := one_row hB hk hG hA hK hr h3 (fun o ho => ⟨(h4 o ho).1, (h4 o ho).2.1⟩) (hTs T (List.mem_of_getElem? hT)) h1 hS hSG
        have hnd := hB.nodup
        have hfl : rows.flatten = d.flatten ++ (r ++ t.flatten) := by rw [hr]; simp
        have hrl : ∀ o ∈ r, o < 2 * k := fun o ho => hB.lt o (by rw [hfl]; simp [ho])
        rw [hfl, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hnd
        have hst : perform (St e G d) r' = St e G (d ++ [r]) := by
          ext l
          have h6 : l ∈ ctS e (d.flatMap ctT) → l ∉ cuS e r := by
            rintro ⟨q, hq, rfl⟩ ⟨o, ho, h⟩
            have h7 := h3 (q.1, q.2) (List.mem_append_left _ (List.mem_append_left _ hq))
            simp only at h7
            have h8 := h4 o ho
            rcases hB.cut_eq h7.2.2.1 (hrl o ho) h with h | h
            · rw [h, h8.1] at h7; omega
            · rw [h, h8.2.1] at h7; omega
          have e1 : l ∈ cuS e (d ++ [r]).flatten ↔ l ∈ cuS e d.flatten ∨ l ∈ cuS e r := by
            simp only [cuS, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, Set.mem_ofPred_eq, or_and_right,
              exists_or]
          have e2 : l ∈ ctS e ((d ++ [r]).flatMap ctT) ↔ l ∈ ctS e (d.flatMap ctT) ∨ l ∈ ctS e (ctT r) := by
            simp only [ctS, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, Set.mem_ofPred_eq, or_and_right,
              exists_or]
          simp only [perform, St, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, hr'.cuts, hr'.contacts, e1, e2]
          tauto
        have hS' : ∃ S, Full S ∧ Realizes S (St e G (d ++ [r])) := by
          obtain ⟨hc, U, U', g1, g2, g3⟩ := hw
          refine ⟨U', run_full g3 g1, hst ▸ run_realizes g3 g1.1 ?_ hc g2⟩
          refine hr'.perm.nodup_iff.2 (hnd.2.1.1.of_map _ |>.map_on fun o ho o' ho' h => ?_)
          rcases hB.cut_eq (hrl o ho) (hrl o' ho') h with h | h
          · exact h
          · exact List.inj_on_of_nodup_map hnd.2.1.1 ho ho' (by rw [h, co_div])
        obtain ⟨rs, h6, h7⟩ := ih (d ++ [r]) ns (by rw [hr]; simp) h5 h2 hS'
        exact ⟨r' :: rs, ⟨hw, hst ▸ h6⟩, .cons hr' h7⟩
      · exact absurd h1 (by simp)

theorem same_perm {e : ℕ → End α} {t : List (List ℕ)} {rs : List (Row α)} (h : List.Forall₂ (Same e) t rs) :
    (rs.flatten.map cut).Perm (t.flatten.map fun o => s(e o, e (co o))) := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih => simp only [List.flatten_cons, List.map_append]; exact h.perm.append ih

theorem same_contacts {e : ℕ → End α} {t : List (List ℕ)} {rs : List (Row α)} (h : List.Forall₂ (Same e) t rs) (l) :
    (∃ r ∈ rs, l ∈ contacts r) ↔ l ∈ ctS e (t.flatMap ctT) := by
  induction h with
  | nil => simp [ctS]
  | @cons r r' t rs h _ ih =>
    have e1 : l ∈ ctS e ((r :: t).flatMap ctT) ↔ l ∈ ctS e (ctT r) ∨ l ∈ ctS e (t.flatMap ctT) := by
      simp only [ctS, List.flatMap_cons, List.mem_append, Set.mem_ofPred_eq, or_and_right, exists_or]
    rw [e1, ← ih, ← h.contacts]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- a token of the shape as an end -/
def eT (a b : ℕ → End α) (t : ℕ) : End α := if t % 2 = 1 then a (t / 2) else b (t / 2)

theorem eT_odd (a b : ℕ → End α) (i : ℕ) : eT a b (2 * i + 1) = a i := by
  rw [eT, ite_eq_left (by omega), show (2 * i + 1) / 2 = i by omega]
theorem eT_even (a b : ℕ → End α) (i : ℕ) : eT a b (2 * i) = b i := by
  rw [eT, ite_eq_right (by omega), show (2 * i) / 2 = i by omega]

/-- **A shape with an accepted certificate is good.** -/
theorem good_of_cert {S : Shape} {Ts : List Tab} {Ps : List Plan} {c : Tree} (hTs : ∀ T ∈ Ts, T.Sound) (h : shapeOk S Ts Ps c = true) :
    S.Good := by
  intro α _ G a b hI
  simp only [shapeOk, Bool.and_eq_true, nble, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hk, hPs⟩, hup⟩, hc⟩ := h
  obtain ⟨T, hT, hTG⟩ := hI.full
  have hM := matching_of_realizes hT hTG
  let e := eT a b
  have hodd : ∀ i, e (2 * i + 1) = a i := eT_odd a b
  have heven : ∀ i, e (2 * i) = b i := eT_even a b
  have hcs : ∀ t, s(e t, e (co t)) = s(a (t / 2), b (t / 2)) := by
    intro t
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · obtain ⟨i, rfl⟩ : ∃ i, t = 2 * i := ⟨t / 2, by omega⟩
      rw [show co (2 * i) = 2 * i + 1 by unfold co; omega, hodd, heven, show (2 * i) / 2 = i by omega, Sym2.eq_swap]
    · obtain ⟨i, rfl⟩ : ∃ i, t = 2 * i + 1 := ⟨t / 2, by omega⟩
      rw [show co (2 * i + 1) = 2 * i by unfold co; omega, hodd, heven, show (2 * i + 1) / 2 = i by omega]
  have hCL : CL e S.k = S.cutSet a b := by
    ext l
    simp only [CL, Shape.cutSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t / 2, by omega, hcs t⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨2 * i, by omega, by rw [hcs, show (2 * i) / 2 = i by omega]⟩
  have hcut : CL e S.k ⊆ G := by rw [hCL]; rintro _ ⟨i, hi, rfl⟩; exact hI.cut i hi
  have hinj : ∀ s < 2 * S.k, ∀ t < 2 * S.k, e s = e t → s = t := by
    intro s hs t ht h
    have hbi : ∀ i < S.k, ∀ j < S.k, b i = b j → i = j := by
      intro i hi j hj h
      have h1 := hI.cut i hi
      have h2 := hI.cut j hj
      rw [Sym2.eq_swap] at h1 h2
      rw [← h] at h2
      exact hI.inj i hi j hj (congrArg Prod.fst (hM.1 _ _ _ h1 h2))
    rcases Nat.mod_two_eq_zero_or_one s with g | g <;> rcases Nat.mod_two_eq_zero_or_one t with g' | g' <;>
      simp only [e, eT, g, g', ite_true] at h
    · have := hbi (s / 2) (by omega) (t / 2) (by omega) (by simpa using h); omega
    · exact absurd (by simpa using h.symm) (hI.apart (t / 2) (by omega) (s / 2) (by omega))
    · exact absurd (by simpa using h) (hI.apart (s / 2) (by omega) (t / 2) (by omega))
    · have := hI.inj _ (by omega) _ (by omega) (congrArg Prod.fst h); omega
  have hR := jn_real hT hTG e S.k hcut hinj
  have hA : ∀ s t, s % 2 = 1 → t % 2 = 1 → ¬ JR e S.k (G \ CL e S.k) s t := by
    rintro s t h1 h2 ⟨h3, h4, h5, h6⟩
    rw [hCL] at h6
    refine hI.turn (s / 2) (by omega) (t / 2) (by omega) (by omega) ?_
    simpa [e, eT, h1, h2] using h6
  refine (chk_sound (by omega) hR (ban := fun s t => Nat.beq (s % 2) 1 && Nat.beq (t % 2) 1) (fun s t h => ?_)
    (ok := leafS S Ts Ps) (P := ∃ u rows, S.Made G a b u rows) (fun K i d hK hl => ?_) c).1 _ (hold_both hR _ [] hold_nil ?_ ?_) hc
  · simp only [Bool.and_eq_true, nbeq, decide_eq_true_eq] at h
    exact hA s t h.1 h.2
  · unfold leafS at hl
    by_cases hi : i % 2 = 0
    · -- a stuck pattern
      rw [nbeq, decide_eq_true hi, Bool.cond_true] at hl
      split at hl
      · rename_i p hp
        obtain ⟨r, hr, hn⟩ := hI.free p (List.mem_of_getElem? hp)
        refine absurd ?_ hn
        have h1 := List.all_eq_true.1 hl r hr
        simp only [Bool.and_eq_true, nbeq, nble, decide_eq_true_eq] at h1
        obtain ⟨h1, h2⟩ := h1
        obtain ⟨x, y, z⟩ := r
        simp only at h1 h2
        have h3 := hK.some (a := 2 * x) (by rw [h1]; cases z <;> simp <;> omega) (by rw [h1]; cases z <;> simp <;> omega)
        rw [h1] at h3
        have h4 := h3.2.2.2
        rw [hCL, heven] at h4
        cases z
        · simpa [Shape.Rel, heven] using h4
        · simpa [Shape.Rel, hodd] using h4
      · exact absurd hl (by simp)
    · -- a plan
      rw [nbeq, decide_eq_false hi, Bool.cond_false] at hl
      split at hl
      · rename_i P hP
        have h1 := hPs P (List.mem_of_getElem? hP)
        simp only [planOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
        obtain ⟨⟨⟨g1, g2, g3, g4, g5, g6⟩, g7⟩, g8⟩ := h1
        have hnd : (P.rows.flatten.map (· / 2)).Nodup := by
          have h2 : List.range S.k ⊆ P.rows.flatten.map (· / 2) := fun i hi => g3 i (List.mem_range.1 hi)
          have h3 := (List.nodup_range (n := S.k)).subperm h2
          have h4 := h3.perm_of_length_le (by rw [List.length_map, List.length_range, g1])
          exact h4.nodup_iff.1 List.nodup_range
        have hB : Base e G S.k P.rows := ⟨hinj, hcut, g2, g3, hnd⟩
        have hS0 : St e G [] = G := by simp [St, cuS, ctS]
        obtain ⟨rs, h2, h3⟩ := all_rows hB (by omega) ⟨T, hT, hTG⟩ hA hK hTs P.rows [] P.tb rfl g8 hl ⟨T, hT, by rw [hS0]; exact hTG⟩
        rw [hS0] at h2
        -- the entry ends
        let u : ℕ → End α := fun i => if fl P i then a i else lower (a i)
        have hlk : ∀ w, look S.up w ≠ 77 → e (2 * look S.up w) = lower (a w) := by
          intro w hw
          rw [heven]
          exact hI.up _ (look_mem hw)
        have hbl : ∀ q ∈ S.blk.flatMap nxt, e (ext S P q.1) = lower (u q.1) ∧ e (ent S P q.2) = u q.2 := by
          intro q hq
          have h4 := g6 _ (List.mem_map_of_mem hq)
          simp only [ext, ent] at h4 ⊢
          constructor
          · cases h5 : fl P q.1
            · simp only [u, h5, Bool.cond_false, hodd, Bool.false_eq_true, ite_false, lower_lower_end]
            · simp only [h5, Bool.cond_true] at h4
              simp only [u, h5, Bool.cond_true, ite_true]
              exact hlk _ (by omega)
          · cases h5 : fl P q.2
            · simp only [h5, Bool.cond_false] at h4
              simp only [u, h5, Bool.cond_false, Bool.false_eq_true, ite_false]
              exact hlk _ (by omega)
            · simp only [u, h5, Bool.cond_true, hodd, ite_true]
        have hpm := same_perm h3
        refine ⟨u, rs, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine hpm.nodup_iff.2 ((hnd.of_map _).map_on fun o ho o' ho' h => ?_)
          rcases hB.cut_eq (g2 o ho) (g2 o' ho') h with h | h
          · exact h
          · exact List.inj_on_of_nodup_map hnd ho ho' (by simp only [h, co_div])
        · intro l
          have h4 : (∃ v ∈ rs.flatten, l = cut v) ↔ l ∈ rs.flatten.map cut :=
            ⟨fun ⟨v, h, h'⟩ => List.mem_map.2 ⟨v, h, h'.symm⟩, fun h => by obtain ⟨v, h, h'⟩ := List.mem_map.1 h; exact ⟨v, h, h'.symm⟩⟩
          rw [h4, hpm.mem_iff, List.mem_map]
          constructor
          · rintro ⟨o, ho, rfl⟩; exact ⟨o / 2, by have := g2 o ho; omega, hcs o⟩
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨o, ho, h5⟩ := List.mem_map.1 (g3 i hi)
            exact ⟨o, ho, by rw [hcs, show o / 2 = i from h5]⟩
        · have key : ∀ (t d : List (List ℕ)) (rs : List (Row α)), splitOk S.k d t = true → List.Forall₂ (Same e) t rs → ∀ r ∈ rs, r ≠ [] := by
            intro t
            induction t with
            | nil => intro d rs _ h; cases h; simp
            | cons r t ih =>
              intro d rs h h'
              cases h' with
              | cons h6 h7 =>
                simp only [splitOk, Bool.and_eq_true] at h
                intro r' hr'
                rcases List.mem_cons.1 hr' with rfl | hr'
                · have h8 : r ≠ [] := by rintro rfl; simp at h
                  rcases h6 with rfl | rfl <;> simpa [rowE, bk] using h8
                · exact ih _ _ h.2 h7 r' hr'
          exact key _ _ _ g8 h3
        · intro i _; simp only [u]; split <;> simp
        · intro B hB' i hi
          have := (g7 B hB').1
          rw [hi] at this
          simp at this
          simp [u, this]
        · intro B hB' i hi
          have := (g7 B hB').2
          rw [hi] at this
          simp at this
          simp [u, this]
        · intro l
          rw [same_contacts h3]
          have h4 : ∀ q ∈ blkC S P, ∃ B ∈ S.blk, ∃ i j, [i, j] <:+: B ∧ s(e q.1, e q.2) = s(lower (u i), u j) := by
            intro q hq
            obtain ⟨⟨i, j⟩, h5, rfl⟩ := List.mem_map.1 hq
            obtain ⟨B, h6, h7⟩ := List.mem_flatMap.1 h5
            obtain ⟨h8, h9⟩ := hbl _ h5
            exact ⟨B, h6, i, j, mem_nxt.1 h7, by simp only at h8 h9 ⊢; rw [h8, h9]⟩
          constructor
          · rintro ⟨q, hq, rfl⟩
            rcases g4 q hq with h5 | h5
            · exact h4 _ h5
            · have := h4 _ h5; rwa [Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap] at this
          · rintro ⟨B, hB', i, j, h5, rfl⟩
            have h6 : (i, j) ∈ S.blk.flatMap nxt := List.mem_flatMap.2 ⟨B, hB', mem_nxt.2 h5⟩
            obtain ⟨h8, h9⟩ := hbl _ h6
            rw [← h8, ← h9]
            rcases g5 _ (List.mem_map_of_mem h6) with h7 | h7
            · exact ⟨_, h7, rfl⟩
            · exact ⟨_, h7, Sym2.eq_swap⟩
      · exact absurd hl (by simp)
  · intro q hq
    obtain ⟨⟨w, x⟩, h1, rfl⟩ := List.mem_map.1 hq
    have h2 := hup _ h1
    have h3 := hI.up _ h1
    simp only at h2 h3 ⊢
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [heven, hodd, h3]; exact .refl _
  · intro q hq
    obtain ⟨⟨w, x⟩, h1, rfl⟩ := List.mem_map.1 hq
    have h2 := hup _ h1
    simp only at h2 ⊢
    omega

end Pancake.FT.SC
