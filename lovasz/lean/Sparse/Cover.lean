import Sparse.Spread
import NoChainLarge.Geo

/-! The shortest closed walk in the incidence graph of points and hexagons that does not lift to a closed
walk in the tiling (`SPARSE.md`, section 3). Every path between two of its nodes is at least as long as the
shorter way on the curve. -/

namespace Sparse

open HardCase OddOrders NoChainLarge

universe u

/-- The incidence graph. -/
def HG {G : Type u} [Group G] (a b : G) (D : Subgroup G) : SimpleGraph (Nd a b D) where
  Adj := Ed
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases u with u | u <;> exact h⟩

/-- `w` can be reached from `u` in exactly `n` steps. -/
def Rn {G : Type u} [Group G] {a b : G} {D : Subgroup G} (n : ℕ) (u w : Nd a b D) : Prop :=
  ∃ W : (HG a b D).Walk u w, W.length = n

lemma Rn.trans {G : Type u} [Group G] {a b : G} {D : Subgroup G} {n k : ℕ} {u v w : Nd a b D}
    (h : Rn n u v) (h' : Rn k v w) : Rn (n + k) u w := by
  obtain ⟨W, rfl⟩ := h; obtain ⟨W', rfl⟩ := h'; exact ⟨W.append W', by simp⟩

lemma rn_one {G : Type u} [Group G] {a b : G} {D : Subgroup G} {u v : Nd a b D} (h : Ed u v) : Rn 1 u v :=
  ⟨SimpleGraph.Walk.cons (show (HG a b D).Adj u v from h) SimpleGraph.Walk.nil, rfl⟩

lemma Rn.symm {G : Type u} [Group G] {a b : G} {D : Subgroup G} {n : ℕ} {u v : Nd a b D}
    (h : Rn n u v) : Rn n v u := by
  obtain ⟨W, rfl⟩ := h; exact ⟨W.reverse, by simp⟩

section
variable {G : Type u} [Group G] {a b : G} {D : Subgroup G}

lemma inc_mk (x : G) : Inc (a := a) (b := b) (x : G ⧸ D) (hx a b x) := ⟨x, rfl, rfl⟩

lemma rn_of_seg {X : List (Nd a b D)} : ∀ {u w : Nd a b D}, Seg Ed u X w → Rn (X.length + 1) u w := by
  induction X with
  | nil => intro u w h; exact rn_one (seg_nil.1 h)
  | cons v X ih =>
    intro u w h
    obtain ⟨h1, h2⟩ := seg_cons.1 h
    rw [List.length_cons, add_comm]
    exact (rn_one h1).trans (ih h2)

/-- Every second node is a point. -/
lemma walk_side {u w : Nd a b D} (W : (HG a b D).Walk u w) :
    (W.length % 2 = 0 ↔ u.isLeft = w.isLeft) := by
  induction W with
  | nil => simp
  | @cons u v w h W ih =>
    have h : Ed u v := h
    rw [SimpleGraph.Walk.length_cons]
    rcases u with u | u <;> rcases v with v | v <;> first | exact h.elim | skip
    all_goals rcases w with w | w <;> simp at ih ⊢ <;> omega

end

/-- `E` covers `G`. -/
structure Cov {E G : Type u} [Group E] [Group G] (π : E →* G) (A B C : E) (a b c : G) (D : Subgroup G) :
    Prop where
  hA : π A = a
  hB : π B = b
  hC : π C = c
  hD : D = Subgroup.closure {b, c}
  iD : ∀ x ∈ Subgroup.closure {B, C}, π x = 1 → x = 1
  iT : ∀ x ∈ Subgroup.closure {A, B}, π x = 1 → x = 1
  gen : Subgroup.closure {A, B, C} = ⊤
  ex : ∃ ν, ν ≠ 1 ∧ π ν = 1
  iR : ∀ n : ℕ, (a * c) ^ n = 1 → (A * C) ^ n = 1

section
variable {E G : Type u} [Group E] [Group G] {π : E →* G} {A B C : E} {a b c : G} {D : Subgroup G}

/-- The points of the cover. -/
abbrev Dt (B C : E) : Subgroup E := Subgroup.closure {B, C}

/-- The action on the nodes. -/
def mv (ν : E) : Nd A B (Dt B C) → Nd A B (Dt B C) := Sum.map (fun p => ν • p) (fun h => ν • h)

lemma mv_pt (ν x : E) : mv ν (Sum.inl (x : E ⧸ Dt B C) : Nd A B (Dt B C)) = Sum.inl ((ν * x : E) : E ⧸ Dt B C) := rfl
lemma mv_hx (ν x : E) : mv ν (Sum.inr (hx A B x) : Nd A B (Dt B C)) = Sum.inr (hx A B (ν * x)) := rfl

/-- the kinds of nodes -/
lemma nd_cases {G : Type u} [Group G] {a b : G} {D : Subgroup G} (u : Nd a b D) :
    (∃ x : G, u = Sum.inl (x : G ⧸ D)) ∨ ∃ x : G, u = Sum.inr (hx a b x) := by
  rcases u with p | h
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p; exact Or.inl ⟨x, rfl⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective h; exact Or.inr ⟨x, rfl⟩

lemma mv_one (u : Nd A B (Dt B C)) : mv 1 u = u := by
  rcases nd_cases u with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [mv_pt, one_mul]
  · rw [mv_hx, one_mul]

lemma mv_mul (ν μ : E) (u : Nd A B (Dt B C)) : mv (ν * μ) u = mv ν (mv μ u) := by
  rcases nd_cases u with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [mv_pt, mv_pt, mv_pt, mul_assoc]
  · rw [mv_hx, mv_hx, mv_hx, mul_assoc]

lemma mv_ed (ν : E) {u w : Nd A B (Dt B C)} (h : Ed u w) : Ed (mv ν u) (mv ν w) := by
  rcases u with p | p <;> rcases w with q | q <;> first | exact h.elim | skip
  · obtain ⟨x, rfl, rfl⟩ := h; exact ⟨ν * x, rfl, rfl⟩
  · obtain ⟨x, rfl, rfl⟩ := h; exact ⟨ν * x, rfl, rfl⟩

/-- The action on walks. -/
lemma mv_walk (ν : E) {u w : Nd A B (Dt B C)} (W : (HG A B (Dt B C)).Walk u w) :
    ∃ W' : (HG A B (Dt B C)).Walk (mv ν u) (mv ν w), W'.length = W.length :=
  ⟨W.map ⟨mv ν, fun h => mv_ed ν h⟩, by simp⟩

lemma Rn.mv {n : ℕ} {u w : Nd A B (Dt B C)} (h : Rn n u w) (ν : E) : Rn n (mv ν u) (mv ν w) := by
  obtain ⟨W, rfl⟩ := h; exact mv_walk ν W

variable (V : Cov π A B C a b c D)
include V

lemma Cov.mapD {x : E} (h : x ∈ Dt B C) : π x ∈ D := by
  have : Dt B C ≤ D.comap π := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact show π _ ∈ D by rw [V.hB, V.hD]; exact Subgroup.subset_closure (by simp)
    · exact show π _ ∈ D by rw [V.hC, V.hD]; exact Subgroup.subset_closure (by simp)
  exact this h

lemma Cov.mapT {x : E} (h : x ∈ Subgroup.closure {A, B}) : π x ∈ Subgroup.closure {a, b} := by
  have : Subgroup.closure {A, B} ≤ (Subgroup.closure {a, b}).comap π := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact show π _ ∈ Subgroup.closure {a, b} by rw [V.hA]; exact Subgroup.subset_closure (by simp)
    · exact show π _ ∈ Subgroup.closure {a, b} by rw [V.hB]; exact Subgroup.subset_closure (by simp)
  exact this h

lemma Cov.liftD {d : G} (h : d ∈ D) : ∃ x ∈ Dt B C, π x = d := by
  have : D ≤ (Dt B C).map π := by
    rw [V.hD, Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact ⟨B, Subgroup.subset_closure (by simp), V.hB⟩
    · exact ⟨C, Subgroup.subset_closure (by simp), V.hC⟩
  exact this h

lemma Cov.liftT {d : G} (h : d ∈ Subgroup.closure {a, b}) : ∃ x ∈ Subgroup.closure {A, B}, π x = d := by
  have : Subgroup.closure {a, b} ≤ (Subgroup.closure {A, B}).map π := by
    rw [Subgroup.closure_le]
    rintro y (rfl | rfl)
    · exact ⟨A, Subgroup.subset_closure (by simp), V.hA⟩
    · exact ⟨B, Subgroup.subset_closure (by simp), V.hB⟩
  exact this h

/-- The node below a node. -/
def Cov.pn (V : Cov π A B C a b c D) : Nd A B (Dt B C) → Nd a b D :=
  Sum.map (Quotient.map' π fun x y h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]; exact V.mapD h)
    (Quotient.map' π fun x y h => by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]; exact V.mapT h)

lemma Cov.pn_pt (x : E) : V.pn (Sum.inl (x : E ⧸ Dt B C)) = Sum.inl ((π x : G) : G ⧸ D) := rfl
lemma Cov.pn_hx (x : E) : V.pn (Sum.inr (hx A B x)) = Sum.inr (hx a b (π x)) := rfl

lemma Cov.pn_mv {ν : E} (h : π ν = 1) (u : Nd A B (Dt B C)) : V.pn (mv ν u) = V.pn u := by
  rcases nd_cases u with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [mv_pt, V.pn_pt, V.pn_pt, map_mul, h, one_mul]
  · rw [mv_hx, V.pn_hx, V.pn_hx, map_mul, h, one_mul]

/-- Two nodes over one node differ by an element of the kernel. -/
lemma Cov.fib {u w : Nd A B (Dt B C)} (h : V.pn u = V.pn w) : ∃ ν, π ν = 1 ∧ w = mv ν u := by
  rcases nd_cases u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases nd_cases w with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    simp only [V.pn_pt, V.pn_hx, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · obtain ⟨d, hd, h1⟩ := V.liftD (QuotientGroup.eq.1 h)
    refine ⟨y * d⁻¹ * x⁻¹, by rw [map_mul, map_mul, map_inv, map_inv, h1]; group, ?_⟩
    rw [mv_pt, show y * d⁻¹ * x⁻¹ * x = y * d⁻¹ by group,
      QuotientGroup.mk_mul_of_mem _ (Subgroup.inv_mem _ hd)]
  · obtain ⟨d, hd, h1⟩ := V.liftT (QuotientGroup.eq.1 h)
    refine ⟨y * d⁻¹ * x⁻¹, by rw [map_mul, map_mul, map_inv, map_inv, h1]; group, ?_⟩
    rw [mv_hx, show y * d⁻¹ * x⁻¹ * x = y * d⁻¹ by group, hx, hx,
      QuotientGroup.mk_mul_of_mem _ (Subgroup.inv_mem _ hd)]

/-- The kernel moves every node. -/
lemma Cov.free {ν : E} (h : π ν = 1) {u : Nd A B (Dt B C)} (hu : mv ν u = u) : ν = 1 := by
  have key : ∀ x : E, x⁻¹ * (ν * x) = 1 → ν = 1 := fun x h => by
    have : ν = x * (x⁻¹ * (ν * x)) * x⁻¹ := by group
    rw [this, h]; group
  have h1 : ∀ x : E, π (x⁻¹ * (ν * x)) = 1 := fun x => by simp [h]
  rcases nd_cases u with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [mv_pt, Sum.inl.injEq] at hu
    exact key x (V.iD _ (QuotientGroup.eq.1 hu.symm) (h1 x))
  · rw [mv_hx, Sum.inr.injEq] at hu
    exact key x (V.iT _ (QuotientGroup.eq.1 hu.symm) (h1 x))

/-- Edges can be lifted. -/
lemma Cov.lift_ed (u : Nd A B (Dt B C)) {w : Nd a b D} (h : Ed (V.pn u) w) :
    ∃ w', Ed u w' ∧ V.pn w' = w := by
  rcases nd_cases u with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [V.pn_pt] at h
    rcases w with w | w
    · exact h.elim
    obtain ⟨z, h1, rfl⟩ := h
    obtain ⟨d, hd, h2⟩ := V.liftD (QuotientGroup.eq.1 h1.symm)
    refine ⟨Sum.inr (hx A B (x * d)), ⟨x * d, QuotientGroup.mk_mul_of_mem _ hd, rfl⟩, ?_⟩
    rw [V.pn_hx, map_mul, h2, mul_inv_cancel_left]
  · rw [V.pn_hx] at h
    rcases w with w | w
    swap
    · exact h.elim
    obtain ⟨z, rfl, h1⟩ := h
    obtain ⟨d, hd, h2⟩ := V.liftT (QuotientGroup.eq.1 h1.symm)
    refine ⟨Sum.inl ((x * d : E) : E ⧸ Dt B C), ⟨x * d, rfl, QuotientGroup.mk_mul_of_mem _ hd⟩, ?_⟩
    rw [V.pn_pt, map_mul, h2, mul_inv_cancel_left]

lemma Cov.pn_ed {u w : Nd A B (Dt B C)} (h : Ed u w) : Ed (V.pn u) (V.pn w) := by
  rcases u with p | p <;> rcases w with q | q <;> first | exact h.elim | skip
  · obtain ⟨x, rfl, rfl⟩ := h; exact ⟨π x, rfl, rfl⟩
  · obtain ⟨x, rfl, rfl⟩ := h; exact ⟨π x, rfl, rfl⟩

/-- Walks can be lifted. -/
lemma Cov.lift {n : ℕ} : ∀ {u : Nd A B (Dt B C)} {w : Nd a b D}, Rn n (V.pn u) w →
    ∃ w', Rn n u w' ∧ V.pn w' = w := by
  induction n with
  | zero =>
    rintro u w ⟨W, h⟩
    exact ⟨u, ⟨.nil, rfl⟩, SimpleGraph.Walk.eq_of_length_eq_zero h⟩
  | succ n ih =>
    rintro u w ⟨W, h⟩
    rcases W with _ | ⟨h1, W⟩
    · simp at h
    obtain ⟨v, h2, rfl⟩ := V.lift_ed u h1
    obtain ⟨w', h3, rfl⟩ := ih ⟨W, by simpa using h⟩
    exact ⟨w', by rw [add_comm]; exact (rn_one h2).trans h3, rfl⟩

/-- The cover is connected. -/
lemma Cov.conn (x : E) : ∃ n, Rn n (Sum.inl ((1 : E) : E ⧸ Dt B C) : Nd A B (Dt B C)) (Sum.inl (x : E ⧸ Dt B C)) := by
  have hs : ∀ x : E, ∀ s, s = A ∨ s = B ∨ s = C → ∃ n, Rn n (Sum.inl (x : E ⧸ Dt B C) : Nd A B (Dt B C))
      (Sum.inl ((x * s : E) : E ⧸ Dt B C)) := by
    rintro x s (rfl | rfl | rfl)
    · refine ⟨1 + 1, (rn_one (u := (Sum.inl (x : E ⧸ Dt B C) : Nd s B (Dt B C)))
        (v := Sum.inr (hx s B x)) (inc_mk (D := Dt B C) x)).trans (rn_one ?_)⟩
      exact ⟨x * s, rfl, QuotientGroup.mk_mul_of_mem x (Subgroup.subset_closure (by simp))⟩
    · rw [QuotientGroup.mk_mul_of_mem x (Subgroup.subset_closure (by simp))]; exact ⟨0, .nil, rfl⟩
    · rw [QuotientGroup.mk_mul_of_mem x (Subgroup.subset_closure (by simp))]; exact ⟨0, .nil, rfl⟩
  have hx : x ∈ Subgroup.closure {A, B, C} := by rw [V.gen]; trivial
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨0, .nil, rfl⟩
  | mul_right x _ s h ih =>
    obtain ⟨n, h1⟩ := ih
    obtain ⟨k, h2⟩ := hs x s (by simpa using h)
    exact ⟨_, h1.trans h2⟩
  | mul_inv_cancel x _ s h ih =>
    obtain ⟨n, h1⟩ := ih
    obtain ⟨k, h2⟩ := hs (x * s⁻¹) s (by simpa using h)
    rw [inv_mul_cancel_right] at h2
    exact ⟨_, h1.trans h2.symm⟩

/-- A closed walk with `n` steps that does not lift to a closed walk. -/
def Op (π : E →* G) (A B C : E) (n : ℕ) : Prop :=
  ∃ (ν : E) (u : Nd A B (Dt B C)), ν ≠ 1 ∧ π ν = 1 ∧ Rn n u (mv ν u)

lemma Cov.exists_op : ∃ n, Op π A B C n := by
  obtain ⟨ν, h1, h2⟩ := V.ex
  obtain ⟨n, h⟩ := V.conn ν
  exact ⟨n, ν, _, h1, h2, by rw [mv_pt, mul_one]; exact h⟩

omit V in
lemma op_pos (V : Cov π A B C a b c D) {n : ℕ} (h : Op π A B C n) : 0 < n := by
  obtain ⟨ν, u, h1, h2, W, h3⟩ := h
  by_contra h0
  exact h1 (V.free h2 (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : W.length = 0)).symm)

/-- **The curve is isometric.** `w 0, …, w n` is a shortest walk from a node to its image under an element
of the kernel. A walk below, from `w i` to `w j`, is at least as long as one of the two ways on the
curve. -/
lemma Cov.metric {n : ℕ} (hmin : ∀ k, Op π A B C k → n ≤ k) {ν : E} (hν : ν ≠ 1) (hν' : π ν = 1)
    {w₀ wi wj : Nd A B (Dt B C)} {i k l x : ℕ} (h1 : Rn i w₀ wi) (h2 : Rn k wi wj)
    (h3 : Rn l wj (mv ν w₀)) (hn : i + k + l = n) (hX : Rn x (V.pn wi) (V.pn wj)) :
    k ≤ x ∨ n ≤ k + x := by
  obtain ⟨z, h4, h5⟩ := V.lift hX
  obtain ⟨μ, h6, rfl⟩ := V.fib h5
  by_cases hμ : μ = 1
  · subst hμ
    rw [mv_one] at *
    left
    have h7 := (h4.trans h3).trans (h1.mv ν)
    have := hmin _ ⟨ν, wi, hν, hν', h7⟩
    omega
  · right
    have h7 := h2.symm.mv μ⁻¹
    rw [← mv_mul, inv_mul_cancel, mv_one] at h7
    replace h7 := h4.trans h7
    have := hmin _ ⟨μ⁻¹, wi, inv_ne_one.2 hμ, by rw [map_inv, h6, inv_one], h7⟩
    omega

/-- Neighbours of one node with the same image are equal. -/
lemma Cov.nb_uniq {n : ℕ} (hmin : ∀ k, Op π A B C k → n ≤ k) (hn : 2 < n) {u v w : Nd A B (Dt B C)}
    (h1 : Ed u v) (h2 : Ed u w) (h : V.pn v = V.pn w) : v = w := by
  obtain ⟨μ, h3, rfl⟩ := V.fib h
  by_cases hμ : μ = 1
  · rw [hμ, mv_one]
  · have := hmin _ ⟨μ, v, hμ, h3, (rn_one h1.symm).trans (rn_one h2)⟩
    omega

omit V in
lemma rn_seq {G : Type u} [Group G] {a b : G} {D : Subgroup G} {q : ℕ → Nd a b D} {n : ℕ}
    (hq : ∀ i < n, Ed (q i) (q (i + 1))) {i : ℕ} (k : ℕ) (h : i + k ≤ n) : Rn k (q i) (q (i + k)) := by
  induction k with
  | zero => exact ⟨.nil, rfl⟩
  | succ k ih => exact (ih (by omega)).trans (rn_one (hq _ (by omega)))

/-- The shortest walk, from a point. -/
lemma Cov.walk : ∃ (n : ℕ) (ν : E) (q : ℕ → Nd A B (Dt B C)), (∀ k, Op π A B C k → n ≤ k) ∧ 0 < n ∧
    ν ≠ 1 ∧ π ν = 1 ∧ (∀ i < n, Ed (q i) (q (i + 1))) ∧ q n = mv ν (q 0) ∧ (q 0).isLeft := by
  classical
  have hex := V.exists_op
  have hmin : ∀ k, Op π A B C k → Nat.find hex ≤ k := fun k hk => Nat.find_min' hex hk
  have hp := op_pos V (Nat.find_spec hex)
  obtain ⟨ν, u, h1, h2, h3⟩ := Nat.find_spec hex
  generalize Nat.find hex = n at *
  have key : ∃ u : Nd A B (Dt B C), u.isLeft ∧ Rn n u (mv ν u) := by
    rcases u with u | u
    · exact ⟨_, rfl, h3⟩
    · have he : ∀ v, Ed (Sum.inr u : Nd A B (Dt B C)) v → Ed (mv ν (Sum.inr u)) (mv ν v) := fun v h => mv_ed ν h
      generalize mv ν (Sum.inr u : Nd A B (Dt B C)) = w at h3 he
      obtain ⟨W, h3⟩ := h3
      rcases W with _ | @⟨_, v, _, h4, W⟩
      · simp at h3; omega
      · have h4 : Ed (Sum.inr u) v := h4
        refine ⟨v, ?_, ?_⟩
        · rcases v with v | v
          · rfl
          · exact h4.elim
        · rw [SimpleGraph.Walk.length_cons] at h3
          rw [← h3]
          exact Rn.trans ⟨W, rfl⟩ (rn_one (he v h4))
  obtain ⟨u, hu, W, hW⟩ := key
  refine ⟨n, ν, W.getVert, hmin, hp, h1, h2, fun i hi => W.adj_getVert_succ (by omega), ?_, ?_⟩
  · rw [← hW, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  · rw [SimpleGraph.Walk.getVert_zero]; exact hu

end

end Sparse
