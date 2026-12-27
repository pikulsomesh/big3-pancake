import PancakeBounds.JoinPairs

/-!
# Blocks of joined rows, and walks along a state

Towards `Batching → Joining` (Section 5 of Qin, Sun and Wang, arXiv 2612.29200). The joins string the
rows of a class together. The strings are cut into blocks of at most `b` rows (`exists_blocks`), and each block is
run as one row. `short_walk` controls how far a piece reaches from a block that was not discarded.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

/-! ### Contacts of rows put together -/

theorem contacts_iff {r : Row α} {l : Sym2 (End α)} :
    l ∈ contacts r ↔ ∃ A v v' B, r = A ++ v :: v' :: B ∧ l = s(v.2, v'.1) := by
  refine ⟨contacts_mem, ?_⟩
  rintro ⟨A, v, v', B, rfl, rfl⟩
  induction A with
  | nil => exact List.mem_cons_self
  | cons a A ih =>
    cases A with
    | nil => exact List.mem_cons_of_mem _ ih
    | cons a' A => exact List.mem_cons_of_mem _ ih

theorem contacts_append_left {r r' : Row α} {l} (h : l ∈ contacts r) : l ∈ contacts (r ++ r') := by
  obtain ⟨A, v, v', B, rfl, rfl⟩ := contacts_iff.1 h
  exact contacts_iff.2 ⟨A, v, v', B ++ r', by simp, rfl⟩

theorem contacts_append_right {r r' : Row α} {l} (h : l ∈ contacts r') : l ∈ contacts (r ++ r') := by
  obtain ⟨A, v, v', B, rfl, rfl⟩ := contacts_iff.1 h
  exact contacts_iff.2 ⟨r ++ A, v, v', B, by simp, rfl⟩

theorem contacts_append {r r' : Row α} {l} (h : l ∈ contacts (r ++ r')) :
    l ∈ contacts r ∨ l ∈ contacts r' ∨
      ∃ v v', r.getLast? = some v ∧ r'.head? = some v' ∧ l = s(v.2, v'.1) := by
  obtain ⟨A, v, v', B, h1, rfl⟩ := contacts_iff.1 h
  have h1 : r ++ r' = (A ++ [v]) ++ (v' :: B) := by simpa using h1
  rcases List.append_eq_append_iff.1 h1 with ⟨M, h4, h5⟩ | ⟨M, h4, h5⟩
  · rcases List.eq_nil_or_concat M with rfl | ⟨M', z, rfl⟩
    · right; right
      exact ⟨v, v', by rw [← (by simpa using h4 : A ++ [v] = r)]; simp, by
        rw [(by simpa using h5 : r' = v' :: B)]; rfl, rfl⟩
    · right; left
      have h6 : A ++ [v] = (r ++ M') ++ [z] := by simpa using h4
      have : v = z := by simpa using (List.append_inj' h6 rfl).2
      subst this
      exact contacts_iff.2 ⟨M', v, v', B, by simp [h5], rfl⟩
  · cases M with
    | nil =>
      right; right
      exact ⟨v, v', by rw [(by simpa using h4 : r = A ++ [v])]; simp, by
        rw [← (by simpa using h5 : v' :: B = r')]; rfl, rfl⟩
    | cons m M =>
      simp only [List.cons_append, List.cons.injEq] at h5
      obtain ⟨rfl, h5⟩ := h5
      left
      exact contacts_iff.2 ⟨A, v, v', M, by simp [h4], rfl⟩

theorem contacts_length (r : Row α) : (contacts r).length ≤ r.length := by
  induction r with
  | nil => simp [contacts]
  | cons v r ih =>
    cases r with
    | nil => simp [contacts]
    | cons v' r => simpa [contacts] using ih

/-- the last output of `r` and the first input of `r'` form the link `l` -/
def OutIn (r r' : Row α) (l : Sym2 (End α)) : Prop :=
  ∃ v v', r.getLast? = some v ∧ r'.head? = some v' ∧ l = s(v.2, v'.1)

theorem contacts_flatten_mem {C : List (Row α)} {r : Row α} (hr : r ∈ C) {l} (h : l ∈ contacts r) :
    l ∈ contacts C.flatten := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hr
  rw [List.flatten_append, List.flatten_cons]
  exact contacts_append_right (contacts_append_left h)

theorem contacts_flatten_join {A B : List (Row α)} {r r' : Row α} {l} (h : OutIn r r' l) :
    l ∈ contacts (A ++ r :: r' :: B).flatten := by
  obtain ⟨v, v', h1, h2, rfl⟩ := h
  obtain ⟨r₁, rfl⟩ : ∃ r₁, r = r₁ ++ [v] := by
    rcases List.eq_nil_or_concat r with rfl | ⟨r₁, w, h⟩
    · simp at h1
    · rw [h] at h1; simp at h1; exact ⟨r₁, by rw [h, h1]; simp⟩
  obtain ⟨r₂, rfl⟩ : ∃ r₂, r' = v' :: r₂ := by
    cases r' with
    | nil => simp at h2
    | cons w r₂ => simp at h2; exact ⟨r₂, by rw [h2]⟩
  exact contacts_iff.2 ⟨A.flatten ++ r₁, v, v', r₂ ++ B.flatten, by simp, rfl⟩

theorem contacts_flatten {C : List (Row α)} (hne : ∀ r ∈ C, r ≠ []) {l} (h : l ∈ contacts C.flatten) :
    (∃ r ∈ C, l ∈ contacts r) ∨ ∃ A r r' B, C = A ++ r :: r' :: B ∧ OutIn r r' l := by
  induction C with
  | nil => simp [contacts] at h
  | cons r C ih =>
    rw [List.flatten_cons] at h
    rcases contacts_append h with h | h | ⟨v, v', h1, h2, h3⟩
    · exact Or.inl ⟨r, List.mem_cons_self, h⟩
    · rcases ih (fun r h => hne r (List.mem_cons_of_mem _ h)) h with ⟨r', h1, h2⟩ | ⟨A, r', r'', B, h1, h2⟩
      · exact Or.inl ⟨r', List.mem_cons_of_mem _ h1, h2⟩
      · exact Or.inr ⟨r :: A, r', r'', B, by rw [h1]; rfl, h2⟩
    · cases C with
      | nil => simp at h2
      | cons r' C =>
        refine Or.inr ⟨[], r, r', C, rfl, v, v', h1, ?_, h3⟩
        obtain ⟨w, r₂, h4⟩ := List.exists_cons_of_ne_nil (hne r' (by simp))
        rw [h4] at h2 ⊢; simpa using h2

/-! ### Rows whose cuts are links of a stack -/

/-- the rows (or blocks) in `W` have different cuts, all in `G` -/
structure Sep (G : Links α) (W : Set (Row α)) : Prop where
  sub : ∀ r ∈ W, cuts r ⊆ G
  nd : ∀ r ∈ W, (r.map cut).Nodup
  uniq : ∀ r ∈ W, ∀ r' ∈ W, ∀ v ∈ r, ∀ v' ∈ r', cut v = cut v' → r = r'

theorem Sep.mono {G : Links α} {W W' : Set (Row α)} (h : Sep G W) (h' : W' ⊆ W) : Sep G W' :=
  ⟨fun r hr => h.sub r (h' hr), fun r hr => h.nd r (h' hr),
    fun r hr r' hr' => h.uniq r (h' hr) r' (h' hr')⟩

theorem visit_eq {r : Row α} (h : (r.map cut).Nodup) {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r)
    (e : cut v = cut v') : v = v' := List.inj_on_of_nodup_map h hv hv' e

theorem Sep.ends {G : Links α} {W : Set (Row α)} (h : Sep G W) (hG : Matching G) {r r' : Row α}
    (hr : r ∈ W) (hr' : r' ∈ W) {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r') {e : End α}
    (he : IsEnd e v) (he' : IsEnd e v') : r = r' ∧ v = v' := by
  have h1 := cut_eq_of_end hG (h.sub r hr (cut_mem hv)) (h.sub r' hr' (cut_mem hv')) he he'
  have h2 := h.uniq r hr r' hr' v hv v' hv' h1
  subst h2
  exact ⟨rfl, visit_eq (h.nd r hr) hv hv' h1⟩

theorem cut_ne {G : Links α} (hG : ∃ T, Full T ∧ Realizes T G) {v : Visit α} (h : cut v ∈ G) :
    v.1 ≠ v.2 := by
  obtain ⟨T, h1, h2⟩ := hG
  exact fun e => link_ne h1 (h2 h) (congrArg Prod.fst e)

theorem nodup_split {β : Type*} {A A' B B' : List β} {x : β} (hn : (A ++ x :: B).Nodup)
    (h : A ++ x :: B = A' ++ x :: B') : A = A' ∧ B = B' := by
  have key : A.length = A'.length := by
    rw [List.nodup_iff_injective_getElem] at hn
    have h1 : (A ++ x :: B)[A.length]? = some x := by simp
    have h2 : (A ++ x :: B)[A'.length]? = some x := by rw [h]; simp
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h2
    have := hn (a₁ := ⟨_, l1⟩) (a₂ := ⟨_, l2⟩) (e1.trans e2.symm)
    simpa using this
  obtain ⟨h1, h2⟩ := List.append_inj h key
  exact ⟨h1, by simpa using h2⟩

theorem Sep.contact_unique {G : Links α} (hG : ∃ T, Full T ∧ Realizes T G) {W : Set (Row α)}
    (h : Sep G W) {r r' : Row α} (hr : r ∈ W) (hr' : r' ∈ W) {e f g : End α}
    (h1 : s(e, f) ∈ contacts r) (h2 : s(e, g) ∈ contacts r') : r = r' ∧ f = g := by
  have hM := Matching.of_real hG
  have e1 := (contact_ends h1).1
  have e2 := (contact_ends h2).1
  obtain ⟨a, ha, ha'⟩ := e1
  obtain ⟨b, hb, hb'⟩ := e2
  obtain ⟨rfl, -⟩ := h.ends hM hr hr' ha hb ha' hb'
  refine ⟨rfl, ?_⟩
  obtain ⟨A, v, v', B, h3, h4⟩ := contacts_iff.1 h1
  obtain ⟨A', u, u', B', h5, h6⟩ := contacts_iff.1 h2
  have hn : r.Nodup := List.Nodup.of_map _ (h.nd r hr)
  have mv : v ∈ r := by rw [h3]; simp
  have mv' : v' ∈ r := by rw [h3]; simp
  have mu : u ∈ r := by rw [h5]; simp
  have mu' : u' ∈ r := by rw [h5]; simp
  have ne : ∀ w ∈ r, w.1 ≠ w.2 := fun w hw => cut_ne hG (h.sub r hr (cut_mem hw))
  rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases Sym2.eq_iff.1 h6 with ⟨h7, rfl⟩ | ⟨h7, rfl⟩
  · obtain ⟨-, rfl⟩ := h.ends hM hr hr mv mu (e := v.2) (Or.inr rfl) (Or.inr h7)
    have := (nodup_split (h3 ▸ hn) (h3.symm.trans h5)).2
    simp only [List.cons.injEq] at this
    rw [this.1]
  · obtain ⟨-, rfl⟩ := h.ends hM hr hr mv mu' (e := v.2) (Or.inr rfl) (Or.inl h7)
    exact absurd h7.symm (ne v mv)
  · obtain ⟨-, rfl⟩ := h.ends hM hr hr mv' mu (e := v'.1) (Or.inl rfl) (Or.inr h7)
    exact absurd h7 (ne v' mv')
  · obtain ⟨-, rfl⟩ := h.ends hM hr hr mv' mu' (e := v'.1) (Or.inl rfl) (Or.inl h7)
    have e1 : (A ++ [v]) ++ v' :: B = (A' ++ [u]) ++ v' :: B' := by simpa using h3.symm.trans h5
    have := (nodup_split (by rw [h3] at hn; simpa using hn) e1).1
    have := (List.append_inj' this rfl).2
    simp only [List.cons.injEq, and_true] at this
    rw [this]

/-- a state is a matching -/
theorem Sep.st_matching {G : Links α} (hG : ∃ T, Full T ∧ Realizes T G) {W : Set (Row α)}
    (h : Sep G W) : Matching (st G W) := by
  have hM := Matching.of_real hG
  have key : ∀ e f g : End α, s(e, f) ∈ G → (∀ r ∈ W, s(e, f) ∉ cuts r) → ∀ r ∈ W, s(e, g) ∉ contacts r := by
    intro e f g h1 h2 r hr h3
    obtain ⟨v, hv, hv'⟩ := (contact_ends h3).1
    obtain ⟨f', h4, -⟩ := isEnd_link hv'
    have h5 : s(e, f') ∈ G := h4 ▸ h.sub r hr (cut_mem hv)
    rw [← hM e f f' h1 h5] at h4
    exact h2 r hr ⟨v, hv, h4.symm⟩
  rintro e f g (⟨h1, h2⟩ | ⟨r, hr, h1⟩) (⟨h3, h4⟩ | ⟨r', hr', h3⟩)
  · exact hM e f g h1 h3
  · exact absurd h3 (key e f g h1 h2 r' hr')
  · exact absurd h1 (key e g f h3 h4 r hr)
  · exact (h.contact_unique hG hr hr' h1 h3).2

/-- the ends of a row are not joined by the row itself -/
theorem row_open {G : Links α} (hG : ∃ T, Full T ∧ Realizes T G) {r : Row α} (hc : cuts r ⊆ G)
    (hn : (r.map cut).Nodup) {v v' : Visit α} (hl : r.getLast? = some v) (hh : r.head? = some v') :
    s(v.2, v'.1) ∉ contacts r := by
  have hM := Matching.of_real hG
  intro h
  have hS : Sep G {r} := ⟨by simpa using hc, by simpa using hn, by simp⟩
  obtain ⟨A, u, u', B, h1, h2⟩ := contacts_iff.1 h
  have hn' : r.Nodup := List.Nodup.of_map _ hn
  have mv : v ∈ r := List.mem_of_getLast? hl
  have mv' : v' ∈ r := List.mem_of_head? hh
  have mu : u ∈ r := by rw [h1]; simp
  rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨-, h3⟩
  · obtain ⟨-, rfl⟩ := hS.ends hM (r := r) (r' := r) rfl rfl mv mu (e := v.2) (Or.inr rfl) (Or.inr h3)
    obtain ⟨V, hV⟩ : ∃ V, r = V ++ [v] := by
      rcases List.eq_nil_or_concat r with rfl | ⟨r₁, w, h⟩
      · simp at hl
      · rw [h] at hl; simp at hl; exact ⟨r₁, by rw [h, hl]; simp⟩
    have := (nodup_split (h1 ▸ hn') (h1.symm.trans hV)).2
    simp at this
  · obtain ⟨-, rfl⟩ := hS.ends hM (r := r) (r' := r) rfl rfl mv' mu (e := v'.1) (Or.inl rfl) (Or.inr h3)
    exact cut_ne hG (hc (cut_mem mv')) h3

/-- along the cuts and contacts of a row -/
theorem near_row {L : Links α} : ∀ (r : Row α) (v : Visit α), cuts (v :: r) ⊆ L →
    (∀ l ∈ contacts (v :: r), l ∈ L) → ∀ v' ∈ v :: r,
    Near (Adj L) (2 * (v :: r).length) v.1.1 v'.1.1 ∧ Near (Adj L) (2 * (v :: r).length) v.1.1 v'.2.1 := by
  intro r
  induction r with
  | nil =>
    intro v hc _ v' hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    subst hv'
    exact ⟨.refl _ _, (Near.refl 1 _).step (.of_mem (hc (cut_mem (by simp))))⟩
  | cons w r ih =>
    intro v hc hl v' hv'
    have h1 : Adj L v.1.1 v.2.1 := .of_mem (hc (cut_mem (by simp)))
    have h2 : Adj L v.2.1 w.1.1 := .of_mem (hl _ (by simp [contacts]))
    rcases List.mem_cons.1 hv' with rfl | hv'
    · exact ⟨.refl _ _, ((Near.refl 0 _).step h1).le (by simp; omega)⟩
    · have h3 := ih w (by rintro _ ⟨u, hu, rfl⟩; exact hc (cut_mem (List.mem_cons_of_mem _ hu)))
        (fun l h => hl l (by simp [contacts, h])) v' hv'
      have h4 := ((Near.refl 0 _).step h1).step h2
      exact ⟨(h4.trans h3.1).le (by simp; omega), (h4.trans h3.2).le (by simp; omega)⟩

theorem near_row' {L : Links α} {r : Row α} (hc : cuts r ⊆ L) (hl : ∀ l ∈ contacts r, l ∈ L)
    {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r) : Near (Adj L) (4 * r.length) v.1.1 v'.1.1 := by
  cases r with
  | nil => simp at hv
  | cons w r =>
    have h1 := (near_row r w hc hl v hv).1.symm (fun _ _ h => h.symm)
    exact (h1.trans (near_row r w hc hl v' hv').1).le (by omega)

/-! ### Rows in classes -/

/-- rows with ticks, as given by `sched_works` -/
structure Sched (G : Links α) (𝓡 : Finset (Row α)) (cl : Row α → ℕ) (B M : ℕ) : Prop where
  real : ∃ T, Full T ∧ Realizes T G
  ne : ∀ r ∈ 𝓡, r ≠ []
  len : ∀ r ∈ 𝓡, r.length ≤ B
  sep : Sep G {r | r ∈ 𝓡}
  lt : ∀ r ∈ 𝓡, cl r < M
  works : ∀ (c : ℕ) (W : Set (Row α)) (X : Links α), (∀ r ∈ W, r ∈ 𝓡 ∧ cl r ≤ c) →
    (∀ r ∈ 𝓡, cl r < c → r ∈ W) → X ⊆ st G W → (∃ T, Full T ∧ Realizes T X) →
    ∀ r ∈ 𝓡, cl r = c → r ∉ W → cuts r ⊆ X →
      Works X r ∧ ∀ r' ∈ 𝓡, cl r' = c → r' ∉ W → r' ≠ r → ¬ Meet X r r'

/-- the row `r'` may follow `r` -/
def Follow (𝓡 : Finset (Row α)) (cl : Row α → ℕ) (J : Links α) (r r' : Row α) : Prop :=
  r ∈ 𝓡 ∧ r' ∈ 𝓡 ∧ cl r = cl r' ∧ ∃ l ∈ J, OutIn r r' l

theorem flat_sep {G : Links α} {W : Set (Row α)} (h : Sep G W) {C : List (Row α)} (hn : C.Nodup)
    (hC : ∀ r ∈ C, r ∈ W) : (C.flatten.map cut).Nodup := by
  rw [List.Nodup, List.pairwise_map, List.pairwise_flatten]
  refine ⟨fun r hr => ?_, ?_⟩
  · have := h.nd r (hC r hr)
    rwa [List.Nodup, List.pairwise_map] at this
  · refine List.Pairwise.imp_of_mem ?_ hn
    intro r r' hr hr' hne v hv v' hv' e
    exact hne (h.uniq r (hC r hr) r' (hC r' hr') v hv v' hv' e)

/-- the blocks -/
structure Blocks (𝓡 : Finset (Row α)) (cl : Row α → ℕ) (J : Links α) (b : ℕ) (𝓑 Br : Finset (Row α))
    (κ : Row α → ℕ) : Prop where
  mem : ∀ β ∈ 𝓑, ∃ C : List (Row α), C ≠ [] ∧ C.length ≤ b ∧ C.Nodup ∧ (∀ r ∈ C, r ∈ 𝓡 ∧ cl r = κ β) ∧
    C.IsChain (Follow 𝓡 cl J) ∧ β = C.flatten
  cover : ∀ r ∈ 𝓡, ∃ β ∈ 𝓑, (∀ v ∈ r, v ∈ β) ∧ (∀ l ∈ contacts r, l ∈ contacts β) ∧ κ β = cl r
  uniq : ∀ β ∈ 𝓑, ∀ β' ∈ 𝓑, ∀ v ∈ β, ∀ v' ∈ β', cut v = cut v' → β = β'
  joins : ∀ r r' l, Follow 𝓡 cl J r r' → l ∈ J → OutIn r r' l → r ∉ Br → ∃ β ∈ 𝓑, l ∈ contacts β
  few : b * Br.card ≤ 2 * 𝓡.card

theorem exists_blocks {G : Links α} {𝓡 : Finset (Row α)} {cl : Row α → ℕ} {B M : ℕ}
    (hS : Sched G 𝓡 cl B M) {Λ J : Links α} (hGΛ : G ⊆ Λ) (hcΛ : ∀ r ∈ 𝓡, ∀ l ∈ contacts r, l ∈ Λ)
    (hJ : Matching J) {g : ℕ} (hfar : Far Λ J g) {b : ℕ} (hb : 0 < b) (hg : 2 * (b * B) ≤ g) :
    ∃ 𝓑 Br κ, Blocks 𝓡 cl J b 𝓑 Br κ := by
  classical
  have hM := Matching.of_real hS.real
  have last_mem : ∀ {r : Row α} {v}, r.getLast? = some v → v ∈ r := fun h => List.mem_of_getLast? h
  have head_mem : ∀ {r : Row α} {v}, r.head? = some v → v ∈ r := fun h => List.mem_of_head? h
  have flen : ∀ C : List (Row α), (∀ r ∈ C, r ∈ 𝓡) → C.flatten.length ≤ C.length * B := by
    intro C hC
    induction C with
    | nil => simp
    | cons r C ih =>
      have h1 := hS.len r (hC r (by simp))
      have h2 := ih fun r h => hC r (by simp [h])
      simp only [List.flatten_cons, List.length_append, List.length_cons, add_mul, one_mul]; omega
  have chain_mem : ∀ C : List (Row α), C.length ≠ 1 → C.IsChain (Follow 𝓡 cl J) → ∀ r ∈ C, r ∈ 𝓡 := by
    intro C hC1 hC r hr
    obtain ⟨A, D, rfl⟩ := List.append_of_mem hr
    rcases D with _ | ⟨d, D⟩
    · rcases List.eq_nil_or_concat A with rfl | ⟨A', z, hz⟩
      · simp at hC1
      · have hz : A = A' ++ [z] := by simpa using hz
        subst hz
        have : (A' ++ z :: r :: []).IsChain (Follow 𝓡 cl J) := by simpa using hC
        exact (List.isChain_cons_cons.1 (List.isChain_append.1 this).2.1).1.2.1
    · exact (List.isChain_cons_cons.1 (List.isChain_append.1 hC).2.1).1.1
  obtain ⟨𝓛, h1, h2, h3, Br, h4, h5⟩ := chains (Follow 𝓡 cl J) (by
      rintro r r₁ r₂ ⟨-, a1, -, l, hl, v, v', a2, a3, rfl⟩ ⟨-, b1, -, l', hl', u, u', b2, b3, rfl⟩
      rw [a2] at b2
      obtain rfl := Option.some_inj.1 b2
      have := hJ _ _ _ hl hl'
      exact (hS.sep.ends hM a1 b1 (head_mem a3) (head_mem b3) (Or.inl rfl) (Or.inl this)).1) (by
      rintro r₁ r₂ r ⟨a1, -, -, l, hl, v, v', a2, a3, rfl⟩ ⟨b1, -, -, l', hl', u, u', b2, b3, rfl⟩
      rw [a3] at b3
      obtain rfl := Option.some_inj.1 b3
      have := hJ v'.1 v.2 u.2 (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      exact (hS.sep.ends hM a1 b1 (last_mem a2) (last_mem b2) (Or.inr rfl) (Or.inr this)).1) b hb (by
      -- a short cycle of rows would contain a join
      rintro x y C c1 c2 c3 c4 c5 ⟨hy, hx, -, l, hl, v, v', a2, a3, rfl⟩
      have hC : ∀ r ∈ C, r ∈ 𝓡 := by
        by_cases hC1 : C.length = 1
        · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 hC1
          simp at c4; intro r hr; simp at hr; rw [hr, c4]; exact hx
        · exact chain_mem C hC1 c2
      have hsub : cuts C.flatten ⊆ G := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨r, hr, hw⟩ := List.mem_flatten.1 hw
        exact hS.sep.sub r (hC r hr) (cut_mem hw)
      have hnd := flat_sep hS.sep c1 hC
      have hhead : C.flatten.head? = some v' := by
        obtain ⟨c, C', rfl⟩ : ∃ c C', C = c :: C' := by
          cases C with
          | nil => simp at c4
          | cons c C' => exact ⟨c, C', rfl⟩
        simp at c4; subst c4
        rw [List.flatten_cons, List.head?_append, a3]; rfl
      have hlast : C.flatten.getLast? = some v := by
        obtain ⟨C', c, rfl⟩ : ∃ C' c, C = C' ++ [c] := by
          rcases List.eq_nil_or_concat C with rfl | ⟨C', c, h⟩
          · simp at c5
          · exact ⟨C', c, by simpa using h⟩
        simp at c5; subst c5
        rw [List.flatten_append, List.getLast?_append]; simp [a2]
      have hopen := row_open hS.real hsub hnd hlast hhead
      have hnot : s(v.2, v'.1) ∉ Λ := fun h => hfar _ _ hl
        (((Near.refl 0 _).step (Adj.of_mem (Or.inl h))).le (by
          have h1 : 0 < B := by
            have := hS.len x hx
            have := List.length_pos_iff.2 (hS.ne x hx)
            omega
          have := Nat.mul_pos hb h1
          omega))
      obtain ⟨w, D, hD⟩ : ∃ w D, C.flatten = w :: D := by
        cases h : C.flatten with
        | nil => rw [h] at hhead; simp at hhead
        | cons w D => exact ⟨w, D, rfl⟩
      have hw : w = v' := by rw [hD] at hhead; simpa using hhead
      subst hw
      have h6 := (near_row (L := Λ ∪ J \ {s(v.2, w.1)}) D w (by rw [← hD]; exact fun l h => Or.inl (hGΛ (hsub h)))
        (by
          rw [← hD]
          intro l h
          have hne : l ≠ s(v.2, w.1) := fun e => hopen (e ▸ h)
          rcases contacts_flatten (fun r hr => hS.ne r (hC r hr)) h with ⟨r, hr, h⟩ | ⟨A, r, r', E, h7, h8⟩
          · exact Or.inl (hcΛ r (hC r hr) l h)
          · refine Or.inr ⟨?_, hne⟩
            rw [h7] at c2
            obtain ⟨-, -, -, l', hl', h9⟩ := (List.isChain_cons_cons.1 (List.isChain_append.1 c2).2.1).1
            obtain ⟨p, p', q1, q2, rfl⟩ := h8
            obtain ⟨p2, p2', q1', q2', rfl⟩ := h9
            rw [q1] at q1'; rw [q2] at q2'
            obtain rfl := Option.some_inj.1 q1'
            obtain rfl := Option.some_inj.1 q2'
            exact hl') v (by rw [← hD]; exact last_mem hlast)).2
      refine hfar _ _ hl ((h6.symm (fun _ _ h => h.symm)).le ?_)
      rw [← hD]
      have h7 := flen C hC
      have h8 : C.length * B ≤ b * B := Nat.mul_le_mul_right _ c3.le
      omega) 𝓡
  -- the lists are determined by their rows
  have hmemR : ∀ C ∈ 𝓛, ∀ r ∈ C, r ∈ 𝓡 := fun C hC r hr => (h2 r).1 (List.mem_flatten.2 ⟨C, hC, hr⟩)
  have hnd : ∀ C ∈ 𝓛, C.Nodup := fun C hC => (List.nodup_flatten.1 h1).1 C hC
  have hsame : ∀ C ∈ 𝓛, ∀ C' ∈ 𝓛, ∀ r, r ∈ C → r ∈ C' → C = C' := by
    intro C hC C' hC' r hr hr'
    by_contra hne
    have := (List.nodup_flatten.1 h1).2
    rw [List.pairwise_iff_getElem] at this
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC'
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact this i j hi hj hij hr hr'
    · exact hne rfl
    · exact this j i hj hi hij hr' hr
  have hcl : ∀ C ∈ 𝓛, ∀ r ∈ C, ∀ r' ∈ C, cl r = cl r' := by
    intro C hC
    have hch := (h3 C hC).2.2
    have : ∀ D : List (Row α), D.IsChain (Follow 𝓡 cl J) → ∀ d ∈ D.head?, ∀ r ∈ D, cl r = cl d := by
      intro D
      induction D with
      | nil => simp
      | cons d D ih =>
        intro h e he r hr
        simp at he; subst he
        rcases List.mem_cons.1 hr with rfl | hr
        · rfl
        · cases D with
          | nil => simp at hr
          | cons d' D =>
            rw [List.isChain_cons_cons] at h
            rw [ih h.2 d' (by simp) r hr]; exact h.1.2.2.1.symm
    intro r hr r' hr'
    obtain ⟨d, D, hD⟩ := List.exists_cons_of_ne_nil (h3 C hC).1
    rw [this C hch d (by rw [hD]; simp) r hr, this C hch d (by rw [hD]; simp) r' hr']
  let κ : Row α → ℕ := fun β => if h : ∃ r ∈ 𝓡, ∃ v ∈ r, v ∈ β then cl h.choose else 0
  have hκ : ∀ C ∈ 𝓛, ∀ r ∈ C, cl r = κ C.flatten := by
    intro C hC r hr
    have hrR := hmemR C hC r hr
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hS.ne r hrR)
    have hex : ∃ r ∈ 𝓡, ∃ v ∈ r, v ∈ C.flatten := ⟨r, hrR, v, hv, List.mem_flatten.2 ⟨r, hr, hv⟩⟩
    simp only [κ, dif_pos hex]
    obtain ⟨g1, u, g2, g3⟩ := hex.choose_spec
    obtain ⟨r', hr', hu⟩ := List.mem_flatten.1 g3
    rw [hS.sep.uniq _ g1 r' (hmemR C hC r' hr') u g2 u hu rfl]
    exact hcl C hC r hr r' hr'
  have hcov : ∀ r ∈ 𝓡, ∃ C ∈ 𝓛, r ∈ C := fun r hr => List.mem_flatten.1 ((h2 r).2 hr)
  refine ⟨(𝓛.map List.flatten).toFinset, Br, κ, ?_, ?_, ?_, ?_, h4⟩
  · intro β hβ
    simp only [List.mem_toFinset, List.mem_map] at hβ
    obtain ⟨C, hC, rfl⟩ := hβ
    exact ⟨C, (h3 C hC).1, (h3 C hC).2.1, hnd C hC, fun r hr => ⟨hmemR C hC r hr, hκ C hC r hr⟩,
      (h3 C hC).2.2, rfl⟩
  · intro r hr
    obtain ⟨C, hC, hrC⟩ := hcov r hr
    exact ⟨C.flatten, by simp only [List.mem_toFinset, List.mem_map]; exact ⟨C, hC, rfl⟩,
      fun v hv => List.mem_flatten.2 ⟨r, hrC, hv⟩, fun l hl => contacts_flatten_mem hrC hl,
      (hκ C hC r hrC).symm⟩
  · intro β hβ β' hβ' v hv v' hv' e
    simp only [List.mem_toFinset, List.mem_map] at hβ hβ'
    obtain ⟨C, hC, rfl⟩ := hβ
    obtain ⟨C', hC', rfl⟩ := hβ'
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨r', hr', hv'⟩ := List.mem_flatten.1 hv'
    have := hS.sep.uniq r (hmemR C hC r hr) r' (hmemR C' hC' r' hr') v hv v' hv' e
    subst this
    rw [hsame C hC C' hC' r hr hr']
  · intro r r' l hF hl hO hB
    obtain ⟨C, hC, A, D, rfl⟩ := h5 r hF.1 r' hF.2.1 hF hB
    exact ⟨_, by simp only [List.mem_toFinset, List.mem_map]; exact ⟨_, hC, rfl⟩,
      contacts_flatten_join hO⟩

/-! ### Walks along a state -/

theorem eq_or_lower {z e : End α} (h : z.1 = e.1) : z = e ∨ z = lower e := by
  obtain ⟨a, s⟩ := z
  obtain ⟨b, t⟩ := e
  obtain rfl : a = b := h
  cases s <;> cases t <;> simp [lower]

open Classical in
/-- leave a pancake at the end `e`, cross the link there, and go to the far end of the next pancake -/
noncomputable def nx (H : Links α) (e : End α) : End α :=
  if h : ∃ f, s(e, f) ∈ H then lower h.choose else e

theorem nx_eq {H : Links α} (hH : Matching H) {e f : End α} (h : s(e, f) ∈ H) : nx H e = lower f := by
  have hex : ∃ f, s(e, f) ∈ H := ⟨f, h⟩
  rw [nx, dif_pos hex, hH _ _ _ hex.choose_spec h]

theorem nx_stay {H : Links α} {e : End α} (h : ¬ ∃ f, s(e, f) ∈ H) : nx H e = e := by rw [nx, dif_neg h]

theorem near_walk {H : Links α} (e : End α) (i : ℕ) : Near (Adj H) i e.1 ((nx H)^[i] e).1 := by
  induction i with
  | zero => exact .refl 0 _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : ∃ f, s((nx H)^[i] e, f) ∈ H
    · rw [nx, dif_pos h]
      have := ih.step (Adj.of_mem h.choose_spec)
      exact this
    · rw [nx_stay h]; exact ih.le (by omega)

theorem walk_reach {H : Links α} (hH : Matching H) {u a : α} (h : SamePiece H u a) :
    ∃ s i, ((nx H)^[i] (u, s)).1 = a := by
  refine (h.closed (fun a => ∃ s i, ((nx H)^[i] (u, s)).1 = a) ?_).1 ⟨true, 0, rfl⟩
  rintro e f hef ⟨s, i, hi⟩
  -- the entered end leads back
  have back : ∀ i s, (nx H)^[i] (u, s) = lower e → ∃ s i, ((nx H)^[i] (u, s)).1 = f.1 := by
    intro i
    induction i with
    | zero =>
      intro s h
      have h : (u, s) = lower e := h
      refine ⟨!s, 1, ?_⟩
      have : (u, !s) = e := by
        have h' : lower (u, s) = e := by rw [h, lower_lower]
        exact h'
      rw [Function.iterate_one, this, nx_eq hH hef]; rfl
    | succ i ih =>
      intro s h
      rw [Function.iterate_succ_apply'] at h
      by_cases h1 : ∃ f, s((nx H)^[i] (u, s), f) ∈ H
      · obtain ⟨f', h1⟩ := h1
        rw [nx_eq hH h1] at h
        have h2 : f' = e := by rw [← lower_lower f', h, lower_lower]
        rw [h2] at h1
        have h5 := hH e ((nx H)^[i] (u, s)) f (by rwa [Sym2.eq_swap]) hef
        exact ⟨s, i, by rw [h5]⟩
      · rw [nx_stay h1] at h; exact ih s h
  by_cases h : (nx H)^[i] (u, s) = e
  · refine ⟨s, i + 1, ?_⟩
    rw [Function.iterate_succ_apply', h, nx_eq hH hef]; rfl
  · exact back i s ((eq_or_lower hi).resolve_left h)

/-- a walk on a real stack goes on in one direction, so it does not come back -/
theorem walk_inj {H : Links α} {T : Stack α} (hT : Full T) (hH : H ⊆ links T) (e : End α) (n : ℕ)
    (hn : ∀ k < n, ∃ f, s((nx H)^[k] e, f) ∈ H) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    (nx H)^[i] e ≠ (nx H)^[j] e := by
  have hM : Matching H := hT.matching.mono hH
  have hnd := hT.1
  rw [List.nodup_iff_injective_getElem] at hnd
  have key : ∀ (i j : ℕ) (a b : End α), T[i]? = some a → T[j]? = some b → a.1 = b.1 → i = j := by
    intro i j a b hi hj hab
    obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    have := hnd (a₁ := ⟨i, by rw [List.length_map]; exact li⟩) (a₂ := ⟨j, by rw [List.length_map]; exact lj⟩)
      (by simpa using hab)
    simpa using this
  have ne_lower : ∀ x : End α, x ≠ lower x := by
    intro x h
    have := congrArg Prod.snd h
    simp [lower] at this
  -- one step
  have step : ∀ (x f : End α) (p : ℕ), s(x, f) ∈ H →
      (T[p]? = some (lower x) → T[p + 1]? = some (lower (lower f))) ∧
      (T[p]? = some x → 1 ≤ p ∧ T[p - 1]? = some (lower f)) := by
    intro x f p h
    obtain ⟨A, a, b, B, h1, h2⟩ := links_iff.1 (hH h)
    have t1 : T[A.length]? = some a := by simp [h1]
    have t2 : T[A.length + 1]? = some b := by simp [h1]
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lower_lower, lower_lower]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [key _ _ _ _ h t1 rfl]; exact t2
      · have := key _ _ _ _ h t1 rfl
        rw [this, t1] at h
        exact absurd (Option.some_inj.1 h) (ne_lower a)
    · rw [lower_lower]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := key _ _ _ _ h t2 rfl
        rw [this, t2] at h
        exact absurd (Option.some_inj.1 h) (ne_lower _)
      · have := key _ _ _ _ h t2 rfl
        rw [this, lower_lower]; exact ⟨by omega, by simpa using t1⟩
  obtain ⟨z, hz, hz1⟩ := List.mem_map.1 (hT.2 e.1)
  obtain ⟨p, hp, hp2⟩ := List.getElem_of_mem hz
  have hp3 : T[p]? = some z := by rw [List.getElem?_eq_getElem hp, hp2]
  by_cases hze : z = e
  · subst hze
    have : ∀ k ≤ n, k ≤ p ∧ T[p - k]? = some ((nx H)^[k] z) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨by omega, by simpa using hp3⟩
      | succ k ih =>
        intro hk
        obtain ⟨a1, a2⟩ := ih (by omega)
        obtain ⟨f, hf⟩ := hn k (by omega)
        obtain ⟨a3, a4⟩ := (step _ f _ hf).2 a2
        rw [Function.iterate_succ_apply', nx_eq hM hf]
        exact ⟨by omega, by rw [← a4]; congr 1⟩
    intro h
    obtain ⟨a1, a2⟩ := this i (by omega)
    obtain ⟨b1, b2⟩ := this j hj
    have := key _ _ _ _ a2 b2 (by rw [h])
    omega
  · have hze : z = lower e := (eq_or_lower hz1).resolve_left hze
    have : ∀ k ≤ n, T[p + k]? = some (lower ((nx H)^[k] e)) := by
      intro k
      induction k with
      | zero => intro _; rw [hze] at hp3; exact hp3
      | succ k ih =>
        intro hk
        obtain ⟨f, hf⟩ := hn k (by omega)
        have := (step _ f _ hf).1 (ih (by omega))
        rw [Function.iterate_succ_apply', nx_eq hM hf]
        exact this
    intro h
    have := key _ _ _ _ (this i (by omega)) (this j hj) (by rw [h])
    omega

open Classical in
/-- the owners of the first `n` ends of a walk -/
noncomputable def owners {O : Type} (own : End α → O) (H : Links α) (n : ℕ) (e : End α) : Finset O :=
  (Finset.range n).image fun k => own ((nx H)^[k] e)

theorem owners_mem {O : Type} {own : End α → O} {H : Links α} {n : ℕ} {e : End α} {o : O} :
    o ∈ owners own H n e ↔ ∃ k < n, own ((nx H)^[k] e) = o := by simp [owners]

open Classical in
/-- **Short walks.** In a state `X` that avoids the discarded owners `D`, a piece reaches at most `n` links
from `u`, if every long walk from `u` in the state `H` without discarding meets `D`. -/
theorem short_walk {O : Type} [Fintype α] {H X : Links α} (hH : Matching H) (hXH : X ⊆ H)
    {T : Stack α} (hT : Full T) (hX : X ⊆ links T) (own : End α → O) (D : Finset O) (m R : ℕ)
    (hown : ∀ o, (Finset.univ.filter fun e => own e = o).card ≤ R) (hR : 0 < R)
    (hD : ∀ e f, s(e, f) ∈ X → own e ∉ D) {u a : α}
    (hu : ∀ s, m ≤ (owners own H (R * m) (u, s)).card → ¬ Disjoint (owners own H (R * m) (u, s)) D)
    (h : SamePiece X u a) : Near (Adj X) (R * m) u a := by
  have hM : Matching X := hH.mono hXH
  obtain ⟨s, i₀, hi₀⟩ := walk_reach hM h
  have hex : ∃ i, ((nx X)^[i] (u, s)).1 = a := ⟨i₀, hi₀⟩
  set i := Nat.find hex with hidef
  have hi := Nat.find_spec hex
  rw [← hidef] at hi
  by_cases hle : i ≤ R * m
  · have := near_walk (H := X) (u, s) i
    rw [hi] at this
    exact this.le hle
  · exfalso
    push Not at hle
    -- every step before the first arrival is real
    have hreal : ∀ k < i, ∃ f, s((nx X)^[k] (u, s), f) ∈ X := by
      intro k hk
      by_contra hno
      have hstay : ∀ j, (nx X)^[k + j] (u, s) = (nx X)^[k] (u, s) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [← add_assoc, Function.iterate_succ_apply', ih, nx_stay hno]
      have h1 := hstay (i - k)
      rw [show k + (i - k) = i by omega] at h1
      exact Nat.find_min hex hk (by rw [← h1]; exact hi)
    have hsame : ∀ k ≤ i, (nx H)^[k] (u, s) = (nx X)^[k] (u, s) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        obtain ⟨f, hf⟩ := hreal k (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), nx_eq hM hf,
          nx_eq hH (hXH hf)]
    have hinj : Set.InjOn (fun k => (nx X)^[k] (u, s)) (↑(Finset.range (R * m)) : Set ℕ) := by
      intro k hk j hj hkj
      simp only [Finset.coe_range, Set.mem_Iio] at hk hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact walk_inj hT hX (u, s) i hreal hlt (by omega) hkj
      · exact walk_inj hT hX (u, s) i hreal hlt (by omega) hkj.symm
    have hO : owners own H (R * m) (u, s) =
        ((Finset.range (R * m)).image fun k => (nx X)^[k] (u, s)).image own := by
      rw [owners, Finset.image_image]
      refine Finset.image_congr fun k hk => ?_
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      simp only [Function.comp]
      rw [hsame k (by omega)]
    have hcard : m ≤ (owners own H (R * m) (u, s)).card := by
      have h1 := Finset.card_image_of_injOn hinj
      rw [Finset.card_range] at h1
      have h2 := Finset.card_le_mul_card_image (f := own)
        ((Finset.range (R * m)).image fun k => (nx X)^[k] (u, s)) R (fun o _ =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hown o))
      rw [← hO, h1] at h2
      exact Nat.le_of_mul_le_mul_left h2 hR
    refine hu s hcard ?_
    rw [Finset.disjoint_left]
    intro o ho hoD
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ho
    rw [Finset.mem_range] at hk
    obtain ⟨f, hf⟩ := hreal k (by omega)
    rw [hsame k (by omega)] at hoD
    exact hD _ f hf hoD

end Pancake.FT
