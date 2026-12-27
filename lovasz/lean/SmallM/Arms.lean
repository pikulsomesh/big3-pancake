import SmallM.Line
import Sparse.Bags
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! **Neighbours near the curve** (`SMALL_M.md`, section 3), for every length of the curve. An *arm* of a
point `p` off the curve is a short path from `p` to the curve. Two arms and the arc between them are not a
closed walk with less than 10 steps, and the arms do not close up around the curve (`Wind`). So the sum of
`5 - length` over the arms is at most 5 (`arms`). -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (hG : NoShort a b D)
include H hG

/-- There is no closed chain of at most 4 hexagons. -/
lemma no_cyc {u : Nd a b D} (W : (HG a b D).Walk u u) (hW : W.IsCycle) : 10 ≤ W.length := by
  by_contra hlt
  have h3 := hW.three_le_length
  have hev : W.length % 2 = 0 := (walk_side W).2 rfl
  have inj := hW.getVert_injOn
  have adj : ∀ i < W.length, Ed (W.getVert i) (W.getVert (i + 1)) := fun i hi => W.adj_getVert_succ hi
  have h0 : W.getVert 0 = W.getVert W.length := by simp
  have ne : ∀ i j, 1 ≤ i → i < j → j ≤ W.length → W.getVert i ≠ W.getVert j := fun i j h1 h2 h3 h => by
    have := inj (show i ∈ {i | 1 ≤ i ∧ i ≤ W.length} from ⟨h1, by omega⟩) (show j ∈ {i | 1 ≤ i ∧ i ≤ W.length} from ⟨by omega, h3⟩) h
    omega
  generalize W.length = n at *
  generalize W.getVert = q at *
  have a0 := adj 0 (by omega)
  rw [h0, zero_add] at a0
  rcases (by omega : n = 4 ∨ n = 6 ∨ n = 8) with rfl | rfl | rfl
  · have a1 := adj 1 (by omega); have a2 := adj 2 (by omega); have a3 := adj 3 (by omega)
    have n1 := ne 1 3 (by omega) (by omega) (by omega); have n2 := ne 2 4 (by omega) (by omega) (by omega)
    simp only [Nat.reduceAdd] at *
    generalize q 1 = q1 at *; generalize q 2 = q2 at *; generalize q 3 = q3 at *; generalize q 4 = q4 at *
    rcases q1 with p1 | p1 <;> rcases q2 with p2 | p2 <;> first | exact a1 | skip
    all_goals rcases q3 with p3 | p3 <;> first | exact a2 | skip
    all_goals rcases q4 with p4 | p4 <;> first | exact a3 | skip
    · exact n2 (congrArg _ (inc2 H hG (fun h => n1 (congrArg _ h)) a1 a2 a0 a3))
    · exact n1 (congrArg _ (inc2 H hG (fun h => n2 (congrArg _ h)) a1 a0 a2 a3))
  · have a1 := adj 1 (by omega); have a2 := adj 2 (by omega); have a3 := adj 3 (by omega)
    have a4 := adj 4 (by omega); have a5 := adj 5 (by omega)
    have n1 := ne 1 3 (by omega) (by omega) (by omega); have n2 := ne 3 5 (by omega) (by omega) (by omega)
    have n3 := ne 1 5 (by omega) (by omega) (by omega)
    have m1 := ne 2 4 (by omega) (by omega) (by omega); have m2 := ne 4 6 (by omega) (by omega) (by omega)
    have m3 := ne 2 6 (by omega) (by omega) (by omega)
    simp only [Nat.reduceAdd] at *
    generalize q 1 = q1 at *; generalize q 2 = q2 at *; generalize q 3 = q3 at *; generalize q 4 = q4 at *
    generalize q 5 = q5 at *; generalize q 6 = q6 at *
    rcases q1 with p1 | p1 <;> rcases q2 with p2 | p2 <;> first | exact a1 | skip
    all_goals rcases q3 with p3 | p3 <;> first | exact a2 | skip
    all_goals rcases q4 with p4 | p4 <;> first | exact a3 | skip
    all_goals rcases q5 with p5 | p5 <;> first | exact a4 | skip
    all_goals rcases q6 with p6 | p6 <;> first | exact a5 | skip
    · exact inc3 H hG (fun h => n1 (congrArg _ h)) (fun h => n2 (congrArg _ h)) (fun h => n3 (congrArg _ h.symm))
        a1 a2 a3 a4 a5 a0 (fun h => m1 (congrArg _ h)) (fun h => m2 (congrArg _ h)) (fun h => m3 (congrArg _ h.symm))
    · exact inc3 H hG (fun h => m1 (congrArg _ h)) (fun h => m2 (congrArg _ h)) (fun h => m3 (congrArg _ h.symm))
        a2 a3 a4 a5 a0 a1 (fun h => n2 (congrArg _ h)) (fun h => n3 (congrArg _ h.symm)) (fun h => n1 (congrArg _ h))
  · have a1 := adj 1 (by omega); have a2 := adj 2 (by omega); have a3 := adj 3 (by omega)
    have a4 := adj 4 (by omega); have a5 := adj 5 (by omega); have a6 := adj 6 (by omega); have a7 := adj 7 (by omega)
    have n1 := ne 1 3 (by omega) (by omega) (by omega); have n2 := ne 3 5 (by omega) (by omega) (by omega)
    have n3 := ne 5 7 (by omega) (by omega) (by omega); have n4 := ne 1 7 (by omega) (by omega) (by omega)
    have m1 := ne 2 4 (by omega) (by omega) (by omega); have m2 := ne 4 6 (by omega) (by omega) (by omega)
    have m3 := ne 6 8 (by omega) (by omega) (by omega); have m4 := ne 2 8 (by omega) (by omega) (by omega)
    simp only [Nat.reduceAdd] at *
    generalize q 1 = q1 at *; generalize q 2 = q2 at *; generalize q 3 = q3 at *; generalize q 4 = q4 at *
    generalize q 5 = q5 at *; generalize q 6 = q6 at *; generalize q 7 = q7 at *; generalize q 8 = q8 at *
    rcases q1 with p1 | p1 <;> rcases q2 with p2 | p2 <;> first | exact a1 | skip
    all_goals rcases q3 with p3 | p3 <;> first | exact a2 | skip
    all_goals rcases q4 with p4 | p4 <;> first | exact a3 | skip
    all_goals rcases q5 with p5 | p5 <;> first | exact a4 | skip
    all_goals rcases q6 with p6 | p6 <;> first | exact a5 | skip
    all_goals rcases q7 with p7 | p7 <;> first | exact a6 | skip
    all_goals rcases q8 with p8 | p8 <;> first | exact a7 | skip
    · exact inc4 H hG (fun h => n1 (congrArg _ h)) (fun h => n2 (congrArg _ h)) (fun h => n3 (congrArg _ h)) (fun h => n4 (congrArg _ h.symm))
        a1 a2 a3 a4 a5 a6 a7 a0 (fun h => m1 (congrArg _ h)) (fun h => m2 (congrArg _ h)) (fun h => m3 (congrArg _ h)) (fun h => m4 (congrArg _ h.symm))
    · exact inc4 H hG (fun h => m1 (congrArg _ h)) (fun h => m2 (congrArg _ h)) (fun h => m3 (congrArg _ h)) (fun h => m4 (congrArg _ h.symm))
        a2 a3 a4 a5 a6 a7 a0 a1 (fun h => n2 (congrArg _ h)) (fun h => n3 (congrArg _ h)) (fun h => n4 (congrArg _ h.symm)) (fun h => n1 (congrArg _ h))

/-- Two paths with the same ends and less than 10 steps together are equal. -/
lemma path_uniq {u v : Nd a b D} {P Q : (HG a b D).Walk u v} (hP : P.IsPath) (hQ : Q.IsPath)
    (h : P.length + Q.length < 10) : P = Q := by
  classical
  let S : Set (Sym2 (Nd a b D)) := {e | e ∈ P.edges ∨ e ∈ Q.edges}
  let Γ : SimpleGraph (Nd a b D) := SimpleGraph.fromEdgeSet S
  have hP' : ∀ e ∈ P.edges, e ∈ Γ.edgeSet := fun e he => by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inl he, (HG a b D).not_isDiag_of_mem_edgeSet (P.edges_subset_edgeSet he)⟩
  have hQ' : ∀ e ∈ Q.edges, e ∈ Γ.edgeSet := fun e he => by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Or.inr he, (HG a b D).not_isDiag_of_mem_edgeSet (Q.edges_subset_edgeSet he)⟩
  have hac : Γ.IsAcyclic := by
    intro w C hC
    have hC' : ∀ e ∈ C.edges, e ∈ S := fun e he => by
      have := C.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this; exact this.1
    have hC2 : ∀ e ∈ C.edges, e ∈ (HG a b D).edgeSet := fun e he =>
      (hC' e he).elim (fun h => P.edges_subset_edgeSet h) (fun h => Q.edges_subset_edgeSet h)
    have h1 := no_cyc H hG (C.transfer _ hC2) (hC.transfer hC2)
    rw [SimpleGraph.Walk.length_transfer, ← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hC.edges_nodup] at h1
    have h2 : C.edges.toFinset ⊆ P.edges.toFinset ∪ Q.edges.toFinset := fun e he => by
      rw [mem_union, List.mem_toFinset, List.mem_toFinset]; exact hC' e (List.mem_toFinset.1 he)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := List.toFinset_card_le P.edges
    have h5 := List.toFinset_card_le Q.edges
    rw [SimpleGraph.Walk.length_edges] at h4 h5
    omega
  have e := congrArg Subtype.val (hac.path_unique ⟨_, hP.transfer hP'⟩ ⟨_, hQ.transfer hQ'⟩)
  have e' : P.support = Q.support := by
    have := congrArg SimpleGraph.Walk.support e
    simpa only [SimpleGraph.Walk.support_transfer] using this
  exact SimpleGraph.Walk.ext_support e'

end

/-- A path from `p` that starts with the hexagon and the `a`-edge of `x`, and has only its last node, number
`t`, on the curve. -/
def Arm (a b : G) (D : Subgroup G) {L : ℕ} (y : ZMod L → G) (x : G) (t : ℤ) (n : ℕ) : Prop :=
  ∃ W : (HG a b D).Walk (Sum.inl (x : G ⧸ D)) (ndZ a b D y t), W.IsPath ∧ W.length = n ∧ 2 ≤ n ∧ n ≤ 4 ∧
    W.getVert 1 = Sum.inr (hx a b x) ∧ W.getVert 2 = Sum.inl ((x * a : G) : G ⧸ D) ∧
      ∀ s, ndZ a b D y s ∈ W.support → ndZ a b D y s = ndZ a b D y t

section
variable {L : ℕ} {y : ZMod L → G}

lemma ndZ_add (t : ℤ) : ndZ a b D y (t + 2 * L) = ndZ a b D y t := by
  unfold ndZ
  rw [show (t + 2 * (L : ℤ)) / 2 = t / 2 + L by omega, show (t + 2 * (L : ℤ)) % 2 = t % 2 by omega]
  push_cast; rw [ZMod.natCast_self, add_zero]

lemma ndZ_ed (H : Pts a b c D) (g : Geo a b D y) (t : ℤ) : Ed (ndZ a b D y t) (ndZ a b D y (t + 1)) := by
  unfold ndZ nod
  by_cases h : t % 2 = 1
  · have h' : ¬ (t + 1) % 2 = 1 := by omega
    simp only [h, h', decide_true, ite_true, decide_false, Bool.false_eq_true, ite_false]
    rw [show (t + 1) / 2 = t / 2 + 1 by omega, Int.cast_add, Int.cast_one, ← g.adj]
    exact inc_a H _
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [h, h', decide_true, ite_true, decide_false, Bool.false_eq_true, ite_false]
    rw [show (t + 1) / 2 = t / 2 by omega]
    exact inc_mk _

lemma ndZ_inj (g : Geo a b D y) {s t : ℤ} (h : ndZ a b D y s = ndZ a b D y t) (hst : s ≤ t) (hlt : t < s + 2 * L) : s = t := by
  have key : ∀ e : ℤ, ((s / 2 : ℤ) : ZMod L) = ((t / 2 : ℤ) : ZMod L) → t % 2 = s % 2 → s = t := fun _ h1 h2 => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    obtain ⟨k, hk⟩ := h1
    have h3 : t - s = 2 * (L * k) := by omega
    have h4 : (L : ℤ) * k < L := by omega
    have h5 : (0 : ℤ) ≤ L * k := by omega
    have : k = 0 := by
      rcases lt_trichotomy k 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [this] at h3; omega
  unfold ndZ nod at h
  by_cases h1 : s % 2 = 1 <;> by_cases h2 : t % 2 = 1 <;>
    simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
  · exact key 0 (g.hinj _ _ h) (by omega)
  · exact key 0 (g.pinj _ _ h) (by omega)

/-- An arc of the curve. -/
lemma arc (H : Pts a b c D) (g : Geo a b D y) (t : ℤ) (d : ℕ) (hd : d < 2 * L) :
    ∃ W : (HG a b D).Walk (ndZ a b D y t) (ndZ a b D y (t + d)), W.IsPath ∧ W.length = d ∧
      ∀ u ∈ W.support, ∃ s : ℤ, t ≤ s ∧ s ≤ t + d ∧ u = ndZ a b D y s := by
  induction d with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨.nil, .nil, rfl, fun u hu => ⟨t, le_rfl, by omega, by simpa using hu⟩⟩
  | succ d ih =>
    obtain ⟨W, h1, h2, h3⟩ := ih (by omega)
    have e : (HG a b D).Adj (ndZ a b D y (t + d)) (ndZ a b D y (t + ((d + 1 : ℕ) : ℤ))) := by
      have := ndZ_ed (a := a) (b := b) (D := D) H g (t + d)
      rwa [add_assoc, show ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) by push_cast; ring] at this
    refine ⟨W.concat e, ?_, by rw [SimpleGraph.Walk.length_concat, h2], ?_⟩
    · refine h1.concat (fun h => ?_) _
      obtain ⟨s, h4, h5, h6⟩ := h3 _ h
      have := ndZ_inj g h6.symm (by push_cast; omega) (by push_cast; omega)
      push_cast at this; omega
    · intro u hu
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · obtain ⟨s, h4, h5, h6⟩ := h3 _ hu
        exact ⟨s, h4, by push_cast; omega, h6⟩
      · exact ⟨_, by omega, le_rfl, rfl⟩

lemma Arm.rn {x : G} {t : ℤ} {n : ℕ} (h : Arm a b D y x t n) :
    Rn n (ndZ a b D y t) (Sum.inl (x : G ⧸ D)) := by
  obtain ⟨W, -, h, -⟩ := h
  exact Rn.symm ⟨W, h⟩

lemma Arm.add {x : G} {t : ℤ} {n : ℕ} (h : Arm a b D y x t n) : Arm a b D y x (t + 2 * L) n := by
  unfold Arm at *; rwa [ndZ_add]

/-- Two arms of one point and the arc between them. -/
lemma two_arms (H : Pts a b c D) (hG : NoShort a b D) (g : Geo a b D y) (hL : 5 ≤ L) {x x' : G} {s t : ℤ} {n n' : ℕ}
    (hxx : (x : G ⧸ D) = x') (hne : x ≠ x') (h : Arm a b D y x s n) (h' : Arm a b D y x' t n') (hst : s ≤ t) :
    10 ≤ n + n' + (t - s) := by
  by_contra hc
  obtain ⟨W, w1, w2, w3, w4, w5, w6, w7⟩ := h
  obtain ⟨W', w1', w2', w3', w4', w5', w6', w7'⟩ := h'
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hst)
  obtain rfl : t = s + d := by omega
  obtain ⟨A, a1, a2, a3⟩ := arc (a := a) (b := b) (D := D) H g s d (by omega)
  have p1 : (W.append A).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    refine List.nodup_append'.2 ⟨w1.support_nodup, a1.support_nodup.tail, ?_⟩
    intro u hu hu'
    obtain ⟨r, -, -, rfl⟩ := a3 _ (List.mem_of_mem_tail hu')
    have := w7 r hu
    rw [this] at hu'
    have h2 := a1.support_nodup
    rw [← SimpleGraph.Walk.cons_tail_support] at h2
    exact (List.nodup_cons.1 h2).1 hu'
  have key : ∀ {q : G ⧸ D} (W' : (HG a b D).Walk (Sum.inl q) (ndZ a b D y (s + d))), q = x → W'.IsPath → W'.length = n' →
      W'.getVert 1 = Sum.inr (hx a b x') → W'.getVert 2 = Sum.inl ((x' * a : G) : G ⧸ D) → False := by
    rintro q W' rfl w1' w2' w5' w6'
    have e := path_uniq H hG p1 w1' (by rw [SimpleGraph.Walk.length_append]; omega)
    have e1 := congrArg (fun w => w.getVert 1) e
    have e2 := congrArg (fun w => w.getVert 2) e
    beta_reduce at e1 e2
    rw [SimpleGraph.Walk.getVert_append, w5'] at e1
    rw [SimpleGraph.Walk.getVert_append, w6'] at e2
    rw [ite_eq_left (by omega), w5] at e1
    have e2 : W.getVert 2 = Sum.inl ((x' * a : G) : G ⧸ D) := by
      split_ifs at e2 with h
      · exact e2
      · have h2 : W.length = 2 := by omega
        rw [h2, Nat.sub_self, SimpleGraph.Walk.getVert_zero] at e2
        rw [← e2, ← h2, SimpleGraph.Walk.getVert_length]
    rw [w6] at e2
    rcases same H (Sum.inr.inj e1) hxx with h | h
    · exact hne h.symm
    · rw [h] at e2
      exact H.ne3 x (Sum.inl.inj e2)
  exact key W' hxx.symm w1' w2' w5' w6'

/-- **Few arms.** -/
theorem arms (H : Pts a b c D) (hG : NoShort a b D) (g : Geo a b D y) (hL : 5 ≤ L) (hw : Wind a b D y) {p : G ⧸ D}
    {S : Finset G} {n : G → ℕ} (hS : ∀ x ∈ S, (x : G ⧸ D) = p ∧ ∃ t, Arm a b D y x t (n x)) :
    ∑ x ∈ S, (5 - n x) ≤ 5 := by
  classical
  -- positions between 0 and 2 L
  have hS' : ∀ x, ∃ t : ℤ, x ∈ S → 0 ≤ t ∧ t < 2 * L ∧ Arm a b D y x t (n x) := fun x => by
    by_cases hx : x ∈ S
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    obtain ⟨t, ht⟩ := (hS x hx).2
    have h0 : (0 : ℤ) < 2 * L := by omega
    refine ⟨t % (2 * L), fun _ => ⟨Int.emod_nonneg _ h0.ne', Int.emod_lt_of_pos _ h0, ?_⟩⟩
    have key : ∀ (j : ℕ) (t : ℤ), ndZ a b D y (t + j * (2 * L)) = ndZ a b D y t := fun j t => by
      induction j with
      | zero => simp
      | succ j ih => rw [← ih, ← ndZ_add (t + j * (2 * L))]; congr 1; push_cast; ring
    have key' : ndZ a b D y (t % (2 * L)) = ndZ a b D y t := by
      have h3 := Int.mul_ediv_add_emod t (2 * L)
      rcases le_total 0 (t / (2 * L)) with h | h
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h
        rw [← key j, show t % (2 * L) + j * (2 * L) = t by rw [← hj]; linarith]
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
        rw [← key j t, show t + j * (2 * L) = t % (2 * L) by rw [← hj]; linarith]
    unfold Arm at ht ⊢; rwa [key']
  choose t ht using hS'
  have n4 : ∀ x ∈ S, 2 ≤ n x ∧ n x ≤ 4 := fun x hx => by
    obtain ⟨W, -, -, h1, h2, -⟩ := (ht x hx).2.2; exact ⟨h1, h2⟩
  have tinj : Set.InjOn t S := fun x hx x' hx' h => by
    by_contra hne
    have := two_arms H hG g hL ((hS x hx).1.trans (hS x' hx').1.symm) hne (ht x hx).2.2 (ht x' hx').2.2 h.le
    have := n4 x hx; have := n4 x' hx'; omega
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set k := S.card with hk
  have k0 : 0 < k := card_pos.2 hne
  have hcard : (S.image t).card = k := card_image_of_injOn tinj
  let e := (S.image t).orderEmbOfFin hcard
  have he : ∀ i, ∃ x ∈ S, t x = e i := fun i => mem_image.1 (orderEmbOfFin_mem _ hcard i)
  choose f hfS hft using he
  have finj : Function.Injective f := fun i j h => e.injective (by rw [← hft, ← hft, h])
  have fim : univ.image f = S := eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact hfS i) (by rw [card_image_of_injective _ finj, card_fin])
  -- the sequence
  let X : ℕ → G := fun i => f ⟨i % k, Nat.mod_lt _ k0⟩
  let τ : ℕ → ℤ := fun i => if i < k then t (X i) else t (X i) + 2 * L
  have XS : ∀ i, X i ∈ S := fun i => hfS _
  have τk : τ k = τ 0 + 2 * L := by
    simp only [τ, lt_irrefl, ite_false, k0, ite_true, X, Nat.mod_self, Nat.zero_mod]
  have Xk : X k = X 0 := by simp only [X, Nat.mod_self, Nat.zero_mod]
  have τA : ∀ i, Arm a b D y (X i) (τ i) (n (X i)) := fun i => by
    simp only [τ]; split_ifs
    · exact (ht _ (XS i)).2.2
    · exact (ht _ (XS i)).2.2.add
  have τm : ∀ i < k, τ i ≤ τ (i + 1) := fun i hi => by
    by_cases h : i + 1 < k
    · simp only [τ, hi, h, ite_true, X, hft]
      refine (e.monotone ?_)
      rw [Fin.mk_le_mk, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h]; omega
    · have h1 := (ht _ (XS i)).2.1
      have h2 := (ht _ (XS (i + 1))).1
      simp only [τ, hi, h, ite_true, ite_false]; omega
  have gap : ∀ i < k, 1 < k → 10 ≤ (n (X i) + n (X (i + 1)) : ℤ) + (τ (i + 1) - τ i) := fun i hi h1 => by
    refine two_arms H hG g hL ((hS _ (XS i)).1.trans (hS _ (XS _)).1.symm) (fun h => ?_) (τA i) (τA _) (τm i hi)
    have := Fin.mk.inj_iff.1 (finj h)
    rw [Nat.mod_eq_of_lt hi] at this
    by_cases h2 : i + 1 < k
    · rw [Nat.mod_eq_of_lt h2] at this; omega
    · rw [show i + 1 = k by omega, Nat.mod_self] at this; omega
  have tele : ∑ i ∈ range k, (τ (i + 1) - τ i) = 2 * L := by rw [sum_range_sub, τk]; ring
  -- one wide gap
  obtain ⟨j, hj, hjw⟩ : ∃ j < k, (2 * L : ℤ) ≤ n (X j) + n (X (j + 1)) + (τ (j + 1) - τ j) := by
    by_contra hc
    push Not at hc
    refine hw p k τ (fun i => n (X i)) (fun i _ => ?_) (fun i hi => ⟨τm i hi, hc i hi⟩) τk ?_
    · have := (τA i).rn; rwa [(hS _ (XS i)).1] at this
    · have := n4 _ (XS 0); beta_reduce; rw [Xk]; omega
  have s1 : ∑ i ∈ range k, (n (X i) : ℤ) = ∑ x ∈ S, (n x : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (n (X i) : ℤ)), ← fim, sum_image fun _ _ _ _ h => finj h]
    refine sum_congr rfl fun i _ => ?_
    simp only [X, Nat.mod_eq_of_lt i.2]
  have s2 : ∑ i ∈ range k, (n (X (i + 1)) : ℤ) = ∑ x ∈ S, (n x : ℤ) := by
    have := sum_range_succ (fun i => (n (X i) : ℤ)) k
    rw [sum_range_succ' (fun i => (n (X i) : ℤ)) k, Xk, s1] at this
    linarith
  have s3 : ∑ i ∈ (range k).erase j, (10 : ℤ) ≤ ∑ i ∈ (range k).erase j, ((n (X i) + n (X (i + 1)) : ℤ) + (τ (i + 1) - τ i)) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hi
    rw [mem_range] at h2
    exact gap i h2 (by omega)
  have s4 := add_sum_erase (range k) (fun i => ((n (X i) + n (X (i + 1)) : ℤ) + (τ (i + 1) - τ i))) (mem_range.2 hj)
  rw [sum_add_distrib (s := range k), sum_add_distrib (s := range k), s1, s2, tele] at s4
  rw [sum_const, card_erase_of_mem (mem_range.2 hj), card_range, nsmul_eq_mul, Nat.cast_sub (by omega)] at s3
  have s5 : ((∑ x ∈ S, (5 - n x) : ℕ) : ℤ) = 5 * k - ∑ x ∈ S, (n x : ℤ) := by
    rw [Nat.cast_sum, sum_congr rfl fun x hx => Nat.cast_sub (show n x ≤ 5 by have := n4 x hx; omega), sum_sub_distrib, sum_const,
      nsmul_eq_mul]; push_cast; ring
  push_cast at s3
  have : ((∑ x ∈ S, (5 - n x) : ℕ) : ℤ) ≤ 5 := by rw [s5]; linarith
  exact_mod_cast this

end

end SmallM
