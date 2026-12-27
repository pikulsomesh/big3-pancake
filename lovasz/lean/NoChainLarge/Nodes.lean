import OddOrders.Short
import OddOrders.Curve

/-! Cycles of the incidence graph of points and hexagons as lists of nodes, and the sum of their
turns (`NO_CHAIN_LARGE.md`). A chord splits a cycle into two cycles, and the sum of the turns is at
most the total of the two sums. -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The nodes: points and hexagons. -/
abbrev Nd (a b : G) (D : Subgroup G) : Type u := (G ⧸ D) ⊕ (G ⧸ Subgroup.closure {a, b})

/-- A point on a hexagon. -/
def Inc (p : G ⧸ D) (h : G ⧸ Subgroup.closure {a, b}) : Prop := ∃ x : G, (x : G ⧸ D) = p ∧ hx a b x = h

/-- The edges of the incidence graph. -/
def Ed : Nd a b D → Nd a b D → Prop
  | Sum.inl p, Sum.inr h => Inc p h
  | Sum.inr h, Sum.inl p => Inc p h
  | _, _ => False

lemma Ed.symm {u w : Nd a b D} (h : Ed u w) : Ed w u := by
  rcases u with u | u <;> rcases w with w | w <;> exact h

/-- `u` and `w` are hexagons at the point `p`, at most `j` steps apart. -/
def Tn (c : G) (p : G ⧸ D) (u w : Nd a b D) (j : ℕ) : Prop :=
  ∃ x y : G, (x : G ⧸ D) = p ∧ (y : G ⧸ D) = p ∧ Sum.inr (hx a b x) = u ∧ Sum.inr (hx a b y) = w ∧
    Near b c (j + 1) (x⁻¹ * y)

/-- The turn from `u` to `w` at `v`; it is 0 at a hexagon. -/
noncomputable def tu (c : G) (u : Nd a b D) : Nd a b D → Nd a b D → ℕ
  | Sum.inl p, w => sInf {j | Tn c p u w j}
  | Sum.inr _, _ => 0

/-- The sum of the turns at the inner nodes of a path. -/
noncomputable def ts (c : G) : List (Nd a b D) → ℕ
  | u :: v :: w :: l => tu c u v w + ts c (v :: w :: l)
  | _ => 0

/-- The sum of the turns of a closed path. -/
noncomputable def cs (c : G) : List (Nd a b D) → ℕ
  | [] => 0
  | u :: l => ts c (u :: (l ++ [u])) +
      tu c ((u :: l).getLast (by simp)) u ((l ++ [u]).head (by simp))

/-- `ts` at an inner node. -/
lemma ts_append (P Q : List (Nd a b D)) (v : Nd a b D) (hP : P ≠ []) (hQ : Q ≠ []) :
    ts c (P ++ v :: Q) = ts c (P ++ [v]) + tu c (P.getLast hP) v (Q.head hQ) + ts c (v :: Q) := by
  induction P with
  | nil => exact absurd rfl hP
  | cons u P ih =>
    obtain ⟨q, Q, rfl⟩ := List.exists_cons_of_ne_nil hQ
    rcases P with _ | ⟨u', P⟩
    · simp [ts]
    · have := ih (by simp)
      rcases P with _ | ⟨u'', P⟩
      · simp [ts] at this ⊢; omega
      · simp only [List.cons_append, ts] at this ⊢
        rw [this, List.getLast_cons (by simp : u' :: u'' :: P ≠ []), List.getLast_cons (by simp : u'' :: P ≠ [])]; omega

/-- `cs` at two nodes. -/
lemma cs_two (A B : List (Nd a b D)) (u w : Nd a b D) :
    cs c (u :: (A ++ w :: B)) = ts c (u :: (A ++ [w])) + ts c (w :: (B ++ [u])) +
      tu c ((u :: A).getLast (by simp)) w ((B ++ [u]).head (by simp)) +
      tu c ((w :: B).getLast (by simp)) u ((A ++ [w]).head (by simp)) := by
  have h := ts_append (c := c) (u :: A) (B ++ [u]) w (by simp) (by simp)
  have e1 : (u :: (A ++ w :: B)).getLast (by simp) = (w :: B).getLast (by simp) := by
    rw [List.getLast_cons (by simp), List.getLast_append_of_ne_nil _ (by simp)]
  have e2 : (A ++ w :: B ++ [u]).head (by simp) = (A ++ [w]).head (by simp) := by
    cases A <;> simp
  rw [cs, e1, e2]
  simp only [List.cons_append, List.append_assoc] at h ⊢
  rw [h]; omega

lemma cs_rot {l l' : List (Nd a b D)} (h : l ~r l') : cs c l = cs c l' := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l]
  rcases h1 : l.take (n % l.length) with _ | ⟨u, A⟩
  · simp
  rcases h2 : l.drop (n % l.length) with _ | ⟨w, B⟩
  · simp
  simp only [List.cons_append]
  rw [cs_two, cs_two]; omega

section
variable [Finite G] (H : Pts a b c D)
include H

lemma near_all {x y : G} (h : (x : G ⧸ D) = y) : ∃ j, Near b c (j + 1) (x⁻¹ * y) := by
  obtain ⟨j, -, h1 | h1⟩ := mem_coset H h.symm
  · exact ⟨j, (j : ℤ), by omega, Or.inl (by rw [h1, zpow_natCast]; group)⟩
  · refine ⟨j + 1, ((j + 1 : ℕ) : ℤ), by omega, Or.inr ?_⟩
    rw [h1, zpow_natCast, ← pow_b H]; group

lemma tu_spec {u w : Nd a b D} {p : G ⧸ D} (h1 : Ed u (Sum.inl p)) (h2 : Ed w (Sum.inl p)) :
    Tn c p u w (tu c u (Sum.inl p) w) := by
  rcases u with u | u
  · exact h1.elim
  rcases w with w | w
  · exact h2.elim
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨y, hy, rfl⟩ := h2
  obtain ⟨j, hj⟩ := near_all H (hx.trans hy.symm)
  exact Nat.sInf_mem (s := {j | Tn c p _ _ j}) ⟨j, x, y, hx, hy, rfl, rfl, hj⟩

/-- Other elements for the same two hexagons at a point. -/
lemma near_rep {x y x' y' : G} {T : ℕ} (h1 : (x : G ⧸ D) = x') (h1' : hx a b x = hx a b x')
    (h2 : (y : G ⧸ D) = y') (h2' : hx a b y = hx a b y')
    (h : Near b c T (x⁻¹ * y)) : Near b c T (x'⁻¹ * y') := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  rcases same H h1' h1 with rfl | rfl <;> rcases same H h2' h2 with rfl | rfl
  · exact h
  · rw [← mul_assoc]; exact (Near.mul_b H).2 h
  · rw [mul_inv_rev, ib, mul_assoc]; exact (Near.b_mul H).2 h
  · rw [mul_inv_rev, ib, mul_assoc, ← mul_assoc x⁻¹]
    exact (Near.b_mul H).2 ((Near.mul_b H).2 h)

/-- **Triangle inequality** for turns. -/
lemma tu_tri {u v w z : Nd a b D} (h1 : Ed u v) (h2 : Ed w v) (h3 : Ed z v) :
    tu c u v w ≤ tu c u v z + tu c z v w := by
  rcases v with p | v
  swap
  · simp [tu]
  obtain ⟨x, y, a1, a2, a3, a4, a5⟩ := tu_spec H h1 h3
  obtain ⟨x', y', b1, b2, b3, b4, b5⟩ := tu_spec H h3 h2
  refine Nat.sInf_le ⟨x, y', a1, b2, a3, b4, ?_⟩
  have h := near_rep H (b1.trans a2.symm) (Sum.inr.inj (b3.trans a4.symm)) rfl rfl b5
  obtain ⟨i, hi, hh⟩ := a5
  obtain ⟨j, hj, hh'⟩ := h
  have e : x⁻¹ * y * (y⁻¹ * y') = x⁻¹ * y' := by group
  rw [← e]
  rcases hh with hh | hh <;> rcases hh' with hh' | hh' <;> rw [hh, hh']
  · exact ⟨i + j, by omega, Or.inl (by rw [zpow_add])⟩
  · exact ⟨i + j, by omega, Or.inr (by rw [zpow_add, mul_assoc])⟩
  · exact ⟨i - j, by omega, Or.inr (zpow_b_zpow H i j)⟩
  · refine ⟨i - j, by omega, Or.inl ?_⟩
    rw [← mul_assoc, zpow_b_zpow H, H.bb]

/-- The turn between two steps. -/
lemma tu_le {x y : G} (h : Adj a D x y) (j : ℕ) :
    tu c (Sum.inr (hx a b x) : Nd a b D) (Sum.inl (y : G ⧸ D)) (Sum.inr (hx a b y)) ≤ j ↔
      Nar a b c (j + 1) x y := by
  constructor
  · intro hj
    obtain ⟨x', y', a1, a2, a3, a4, a5⟩ := tu_spec H (c := c) (p := (y : G ⧸ D))
      (u := Sum.inr (hx a b x)) (w := Sum.inr (hx a b y)) ⟨x * a, h, hx_a H x⟩ ⟨y, rfl, rfl⟩
    refine Near.mono (near_rep H (a1.trans (Eq.symm h)) ((Sum.inr.inj a3).trans (hx_a H x).symm) a2
      (Sum.inr.inj a4) a5) (by omega)
  · intro hj
    exact Nat.sInf_le ⟨x * a, y, h, rfl, by rw [hx_a H], rfl, hj⟩

/-! ### Splitting a cycle -/

/-- A cycle of the incidence graph. -/
structure NC (l : List (Nd a b D)) : Prop where
  nd : l.Nodup
  ch : Cycle.Chain Ed (l : Cycle (Nd a b D))
  len : 3 ≤ l.length

omit [Finite G] H in
lemma NC.rot {l l' : List (Nd a b D)} (h : NC l) (hr : l ~r l') : NC l' :=
  ⟨hr.nodup_iff.1 h.nd, by rw [← (Cycle.coe_eq_coe).2 hr]; exact h.ch, by
    rw [← hr.perm.length_eq]; exact h.len⟩

omit [Finite G] H in
lemma seg_rev {A : List (Nd a b D)} {u w : Nd a b D} (h : Seg Ed u A w) : Seg Ed w A.reverse u := by
  have h1 : List.IsChain (fun x y => Ed y x) (u :: (A ++ [w])) := h.imp fun _ _ h => h.symm
  have := List.isChain_reverse.2 h1
  simpa [Seg] using this

omit [Finite G] H in
lemma seg_head {A : List (Nd a b D)} {u w : Nd a b D} (h : Seg Ed u A w) :
    Ed u ((A ++ [w]).head (by simp)) := by
  cases A with
  | nil => simpa using h
  | cons v A => rw [seg_cons] at h; simpa using h.1

omit [Finite G] H in
lemma seg_last {A : List (Nd a b D)} {u w : Nd a b D} (h : Seg Ed u A w) :
    Ed ((u :: A).getLast (by simp)) w := by
  induction A generalizing u with
  | nil => simpa using h
  | cons v A ih => rw [seg_cons] at h; simpa using ih h.2

/-- **A chord** `X` of a cycle gives two cycles, and the sum of the turns does not get smaller. -/
lemma split {A B X : List (Nd a b D)} {u w : Nd a b D} (h : NC (u :: (A ++ w :: B)))
    (hX : Seg Ed u X w) (hn : X.Nodup) (hd : ∀ v ∈ X, v ∉ u :: (A ++ w :: B))
    (hA : 1 ≤ X.length + A.length) (hB : 1 ≤ X.length + B.length) :
    NC (u :: (A ++ w :: X.reverse)) ∧ NC (u :: (X ++ w :: B)) ∧
      cs c (u :: (A ++ w :: B)) ≤ cs c (u :: (A ++ w :: X.reverse)) + cs c (u :: (X ++ w :: B)) := by
  obtain ⟨h1, h2, -⟩ := h
  rw [chain_two] at h2
  refine ⟨⟨?_, ?_, by simp; omega⟩, ⟨?_, ?_, by simp; omega⟩, ?_⟩
  · simp [List.nodup_append] at h1 hd ⊢; grind
  · rw [chain_two]; exact ⟨h2.1, seg_rev hX⟩
  · simp [List.nodup_append] at h1 hd ⊢; grind
  · rw [chain_two]; exact ⟨hX, h2.2⟩
  · rw [cs_two, cs_two, cs_two]
    have e1 : (X.reverse ++ [u]).head (by simp) = (u :: X).getLast (by simp) := by
      have : X.reverse ++ [u] = (u :: X).reverse := by simp
      simp only [this, List.head_reverse]
    have e2 : (w :: X.reverse).getLast (by simp) = (X ++ [w]).head (by simp) := by
      have : w :: X.reverse = (X ++ [w]).reverse := by simp
      simp only [this, List.getLast_reverse]
    rw [e1, e2]
    have t1 := tu_tri H (c := c) (seg_last h2.1) (seg_head h2.2).symm (seg_last hX)
    have t2 := tu_tri H (c := c) (seg_last h2.2) (seg_head h2.1).symm (seg_head hX).symm
    omega

end

end NoChainLarge
