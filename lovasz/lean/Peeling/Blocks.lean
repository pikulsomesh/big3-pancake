import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-!
# Joining Hamilton paths of blocks

The vertices of a graph `R` are divided into blocks by a map `π`. `OK u v` says which pairs of
ends are allowed: `u ≠ v` for Hamilton-connected blocks, "opposite colours" for laceable ones.
-/

namespace Peeling

variable {V Q : Type*}

/-- `A` is covered by a path of `R` from `u` to `v` that visits every vertex of `A` once. -/
def HamPath (R : V → V → Prop) (A : Set V) (u v : V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some v ∧ ∀ x, x ∈ l ↔ x ∈ A

/-- However a path in block `q` starts at `u`, and wherever the rest must end, block `q` can be
left towards block `q'` with allowed ends on both sides. -/
def Link (R : V → V → Prop) (π : V → Q) (OK : V → V → Prop) (q q' : Q) : Prop :=
  ∀ u v, π u = q → OK u v → ∃ y y', π y = q ∧ π y' = q' ∧ R y y' ∧ OK u y ∧ OK y' v

/-- All allowed pairs of block `q` are joined by paths covering the block. -/
def Good (R : V → V → Prop) (π : V → Q) (OK : V → V → Prop) (q : Q) : Prop :=
  ∀ u v, π u = q → π v = q → OK u v → HamPath R {x | π x = q} u v

variable {R : V → V → Prop} {π : V → Q} {OK : V → V → Prop}

lemma HamPath.append {A B : Set V} {u y y' v : V} (h1 : HamPath R A u y) (h2 : HamPath R B y' v)
    (hr : R y y') (hd : ∀ x, x ∈ A → x ∈ B → False) : HamPath R (A ∪ B) u v := by
  obtain ⟨l, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨m, b1, b2, b3, b4, b5⟩ := h2
  refine ⟨l ++ m, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨a1, b1, ?_⟩
    rintro x hx z hz rfl
    exact hd x ((a5 x).1 hx) ((b5 x).1 hz)
  · refine List.isChain_append.2 ⟨a2, b2, ?_⟩
    intro x hx z hz
    rw [a4] at hx; rw [b3] at hz
    simp only [Option.mem_def, Option.some.injEq] at hx hz
    subst hx; subst hz; exact hr
  · rw [List.head?_append, a3]; rfl
  · rw [List.getLast?_append, b4]; rfl
  · intro x; rw [List.mem_append, a5, b5]; rfl

/-- Blocks in a row can be covered by one path with any allowed ends. -/
theorem concat (qs : List Q) : ∀ q : Q, (q :: qs).Nodup → (q :: qs).IsChain (Link R π OK) →
    (∀ r ∈ q :: qs, Good R π OK r) → ∀ u v, π u = q → (q :: qs).getLast? = some (π v) → OK u v →
    HamPath R {x | π x ∈ q :: qs} u v := by
  induction qs with
  | nil =>
    intro q _ _ hg u v hu hv ho
    have hv' : π v = q := by simpa using hv.symm
    simpa using hg q (by simp) u v hu hv' ho
  | cons q' qs ih =>
    intro q hn hc hg u v hu hv ho
    rw [List.isChain_cons_cons] at hc
    obtain ⟨y, y', h1, h2, h3, h4, h5⟩ := hc.1 u v hu ho
    have hn' := List.nodup_cons.1 hn
    have p1 := hg q (by simp) u y hu h1 h4
    have p2 := ih q' hn'.2 hc.2 (fun r hr => hg r (List.mem_cons_of_mem _ hr)) y' v h2
      (by simpa using hv) h5
    have := p1.append p2 h3 (by
      intro x hx hx'
      simp only [Set.mem_ofPred_eq] at hx hx'
      exact hn'.1 (hx ▸ hx'))
    convert this using 1
    ext x; simp

/-- A path that covers block `q` can be opened at some edge, leaving towards the other blocks. -/
def Openable (R : V → V → Prop) (π : V → Q) (OK : V → V → Prop) (bs : List Q) (q : Q) : Prop :=
  ∀ l : List V, l.Nodup → l.IsChain R → (∀ x, x ∈ l ↔ π x = q) → 2 ≤ l.length →
    ∃ l₁ x y l₂, l = l₁ ++ x :: y :: l₂ ∧ ∃ x' y', R x x' ∧ R y' y ∧ OK x' y' ∧
      π x' ∈ bs ∧ π y' ∈ bs ∧ π x' ≠ q ∧ π y' ≠ q ∧
      (π x' ≠ π y' ∨ ∀ r ∈ bs, r ≠ q → r = π x')

/-- An order of the blocks in `bs` with given ends. -/
lemma exists_order [DecidableEq Q] {bs : List Q} (hb : bs.Nodup) {a b : Q} (ha : a ∈ bs)
    (hB : b ∈ bs) (hab : a ≠ b) :
    ∃ qs : List Q, (a :: qs).Nodup ∧ (a :: qs).getLast? = some b ∧ ∀ r, r ∈ a :: qs ↔ r ∈ bs := by
  refine ⟨((bs.erase a).erase b) ++ [b], ?_, ?_, ?_⟩
  · have h1 := hb.erase a
    have h2 := h1.erase b
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun h => ?_, hab⟩
      exact (hb.mem_erase_iff.1 (List.mem_of_mem_erase h)).1 rfl
    · refine List.nodup_append.2 ⟨h2, by simp, ?_⟩
      rintro x hx z hz rfl
      rw [List.mem_singleton] at hz; subst hz
      exact (h1.mem_erase_iff.1 hx).1 rfl
  · rw [← List.cons_append, List.getLast?_append]; rfl
  · intro r
    have h1 := hb.erase a
    simp only [List.mem_cons, List.mem_append, h1.mem_erase_iff, hb.mem_erase_iff,
      List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | h | rfl)
      · exact ha
      · exact h.2.2
      · exact hB
    · intro hr
      by_cases h : r = a
      · exact Or.inl h
      · by_cases h' : r = b
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl ⟨h', h, hr⟩)

lemma isChain_of_pairs {S : Q → Q → Prop} {bs : List Q} (hb : bs.Nodup)
    (h : ∀ a ∈ bs, ∀ b ∈ bs, a ≠ b → S a b) : bs.IsChain S := by
  apply List.Pairwise.isChain
  induction bs with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.nodup_cons] at hb
    refine List.Pairwise.cons ?_ (ih hb.2 fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    intro b hB
    exact h a (by simp) b (by simp [hB]) (fun e => hb.1 (e ▸ hB))

/-- **Joining theorem.** If every two blocks are linked, all blocks are good, and every block can be
opened, then all allowed pairs of the whole graph are joined by a Hamilton path. -/
theorem join [DecidableEq Q] {bs : List Q} (hb : bs.Nodup)
    (hg : ∀ q ∈ bs, Good R π OK q)
    (hl : ∀ q ∈ bs, ∀ q' ∈ bs, q ≠ q' → Link R π OK q q')
    (ho : ∀ q ∈ bs, (∃ r ∈ bs, r ≠ q) → Openable R π OK bs q)
    (hne : ∀ u v, OK u v → u ≠ v)
    {u v : V} (hu : π u ∈ bs) (hv : π v ∈ bs) (huv : OK u v) :
    HamPath R {x | π x ∈ bs} u v := by
  -- a path through the blocks in `cs` with prescribed ends in different blocks
  have key : ∀ cs : List Q, cs.Nodup → (∀ r ∈ cs, r ∈ bs) → ∀ x y, π x ∈ cs → π y ∈ cs → OK x y →
      (π x ≠ π y ∨ ∀ r ∈ cs, r = π x) → HamPath R {z | π z ∈ cs} x y := by
    intro cs hcs hsub x y hx hy hxy hd
    by_cases he : π x = π y
    · have hall := hd.resolve_left (fun h => h he)
      have := hg (π x) (hsub _ hx) x y rfl he.symm hxy
      convert this using 1
      ext z
      constructor
      · intro hz; exact hall _ hz
      · intro hz
        change π z = π x at hz
        change π z ∈ cs
        rw [hz]; exact hx
    · obtain ⟨qs, h1, h2, h3⟩ := exists_order hcs hx hy he
      have := concat (R := R) (OK := OK) (π := π) qs (π x) h1
        (isChain_of_pairs h1 fun a ha b hB hab =>
          hl a (hsub _ ((h3 a).1 ha)) b (hsub _ ((h3 b).1 hB)) hab)
        (fun r hr => hg r (hsub _ ((h3 r).1 hr))) x y rfl h2 hxy
      convert this using 1
      ext z; exact (h3 _).symm
  by_cases he : π u = π v
  · by_cases hone : ∃ r ∈ bs, r ≠ π u
    · obtain ⟨l, a1, a2, a3, a4, a5⟩ := hg (π u) hu u v rfl he.symm huv
      have hlen : 2 ≤ l.length := by
        rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at a3
        · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at a3 a4
          exact absurd (a3.symm.trans a4) (hne u v huv)
        · simp
      obtain ⟨l₁, x, y, l₂, rfl, x', y', r1, r2, o, b1, b2, c1, c2, hd⟩ :=
        ho (π u) hu hone l a1 a2 a5 hlen
      have hmem : ∀ r, r ∈ bs.erase (π u) ↔ r ≠ π u ∧ r ∈ bs := fun r => hb.mem_erase_iff
      obtain ⟨m, m1, m2, m3, m4, m5⟩ := key (bs.erase (π u)) (hb.erase _)
        (fun r hr => ((hmem r).1 hr).2) x' y' ((hmem _).2 ⟨c1, b1⟩) ((hmem _).2 ⟨c2, b2⟩) o
        (hd.imp id fun h r hr => h r ((hmem r).1 hr).2 ((hmem r).1 hr).1)
      have hsplit : l₁ ++ x :: y :: l₂ = (l₁ ++ [x]) ++ (y :: l₂) := by simp
      rw [hsplit] at a1 a2 a3 a4 a5
      rw [List.nodup_append] at a1
      rw [List.isChain_append] at a2
      have hdis : ∀ z, z ∈ (l₁ ++ [x]) ++ (y :: l₂) → z ∈ m → False := by
        intro z hz hz'
        exact ((hmem _).1 ((m5 z).1 hz')).1 ((a5 z).1 hz)
      have hmne : m ≠ [] := by rintro rfl; simp at m3
      refine ⟨(l₁ ++ [x]) ++ (m ++ (y :: l₂)), ?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.2 ⟨a1.1, List.nodup_append.2 ⟨m1, a1.2.1, ?_⟩, ?_⟩
        · rintro z hz w hw rfl
          exact hdis z (List.mem_append_right _ hw) hz
        · intro z hz w hw hzw
          rcases List.mem_append.1 hw with hw | hw
          · subst hzw; exact hdis z (List.mem_append_left _ hz) hw
          · exact a1.2.2 z hz w hw hzw
      · refine List.isChain_append.2 ⟨a2.1, List.isChain_append.2 ⟨m2, a2.2.1, ?_⟩, ?_⟩
        · intro z hz w hw
          rw [m4] at hz
          simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hz hw
          subst hz; subst hw; exact r2
        · intro z hz w hw
          rw [List.head?_append, m3] at hw
          simp only [Option.mem_def, Option.some.injEq, List.getLast?_append,
            List.getLast?_singleton, Option.some_or] at hz hw
          subst hz; subst hw; exact r1
      · rw [List.head?_append] at a3 ⊢
        have : (l₁ ++ [x]).head?.isSome := by cases l₁ <;> simp
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 this
        rw [hw] at a3 ⊢; exact a3
      · rw [List.getLast?_append] at a4
        rw [List.getLast?_append, List.getLast?_append]
        have : (y :: l₂).getLast?.isSome := by simp
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 this
        rw [hw] at a4 ⊢; simpa using a4
      · intro z
        have e : z ∈ l₁ ++ [x] ++ (m ++ y :: l₂) ↔ z ∈ (l₁ ++ [x]) ++ (y :: l₂) ∨ z ∈ m := by
          simp only [List.mem_append]; tauto
        rw [e, a5, m5]
        change π z = π u ∨ π z ∈ bs.erase (π u) ↔ π z ∈ bs
        rw [hmem]
        constructor
        · rintro (h | h)
          · rw [h]; exact hu
          · exact h.2
        · intro h
          by_cases h' : π z = π u
          · exact Or.inl h'
          · exact Or.inr ⟨h', h⟩
    · push Not at hone
      exact key bs hb (fun _ h => h) u v hu hv huv (Or.inr hone)
  · exact key bs hb (fun _ h => h) u v hu hv huv (Or.inl he)

/-- Some two neighbours in a list have choices with different images, unless the images are all
the same. -/
lemma exists_open {N : V → Q → Prop} : ∀ l : List V, 2 ≤ l.length → (∀ x ∈ l, ∃ a, N x a) →
    (∃ l₁ x y l₂ a b, l = l₁ ++ x :: y :: l₂ ∧ N x a ∧ N y b ∧ a ≠ b) ∨
      ∃ a, ∀ x ∈ l, ∀ b, N x b ↔ b = a
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | [x, y], _, hN => by
    obtain ⟨a, ha⟩ := hN x (by simp)
    obtain ⟨b, hB⟩ := hN y (by simp)
    by_cases h : ∃ a b, N x a ∧ N y b ∧ a ≠ b
    · obtain ⟨a, b, h1, h2, h3⟩ := h
      exact Or.inl ⟨[], x, y, [], a, b, rfl, h1, h2, h3⟩
    · push Not at h
      right
      refine ⟨a, ?_⟩
      intro z hz c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      have hab := h a b ha hB
      rcases hz with rfl | rfl
      · exact ⟨fun hc => (h c b hc hB).trans hab.symm, fun e => e ▸ ha⟩
      · exact ⟨fun hc => (h a c ha hc).symm, fun e => e ▸ hab ▸ hB⟩
  | x :: y :: z :: t, _, hN => by
    rcases exists_open (y :: z :: t) (by simp) (fun w hw => hN w (List.mem_cons_of_mem _ hw)) with
      ⟨l₁, p, q, l₂, a, b, e, h1, h2, h3⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨x :: l₁, p, q, l₂, a, b, by rw [e]; rfl, h1, h2, h3⟩
    · by_cases h : ∃ c, N x c ∧ c ≠ a
      · obtain ⟨c, h1, h2⟩ := h
        exact Or.inl ⟨[], x, y, z :: t, c, a, rfl, h1, (ha y (by simp) a).2 rfl, h2⟩
      · push Not at h
        right
        refine ⟨a, ?_⟩
        intro w hw b
        rcases List.mem_cons.1 hw with rfl | hw
        · obtain ⟨c, hc⟩ := hN w (by simp)
          exact ⟨h b, fun e => by rw [e, ← h c hc]; exact hc⟩
        · exact ha w hw b

end Peeling
