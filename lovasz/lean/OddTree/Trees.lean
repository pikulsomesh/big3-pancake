import OddTree.Operator
namespace OddTree
open SimpleGraph Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V]

/-- `U` without the edges `ab` and `bc`. -/
def cut (U : SimpleGraph V) (a b c : V) : SimpleGraph V :=
  (U.deleteEdges {s(a, b)}).deleteEdges {s(b, c)}

lemma cut_comm (U : SimpleGraph V) (a b c : V) : cut U a b c = cut U c b a := by
  ext u v; simp only [cut, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_swap (a := a) (b := b),
    Sym2.eq_swap (a := b) (b := c)]; tauto

lemma cut_adj {U : SimpleGraph V} {a b c u v : V} (h : U.Adj u v) (hu : u ≠ b) (hv : v ≠ b) :
    (cut U a b c).Adj u v := by
  simp only [cut, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]; tauto

lemma L_cut {U : SimpleGraph V} {a b c : V} (hac : a ≠ c) (h1 : U.Adj a b) (h2 : U.Adj b c)
    (f : V → ZMod 2) (u : V) : L (cut U a b c) f u = L U f u + sw a b f u + sw b c f u := by
  rw [cut, L_del, L_del _ h1]
  simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨h2, ?_⟩
  rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact h2.ne h'.symm
  · exact hac h'.symm

lemma not_reach {G : SimpleGraph V} (hG : G.IsAcyclic) {b c : V} (h : G.Adj b c) :
    ¬ (G.deleteEdges {s(b, c)}).Reachable b c := by
  have := isAcyclic_iff_forall_adj_isBridge.1 hG h
  rw [isBridge_iff] at this
  exact this

/-- An edge whose removal gives a forest with a singular matrix. -/
def Bad (U : SimpleGraph V) (a b : V) : Prop :=
  U.Adj a b ∧ (U.deleteEdges {s(a, b)}).IsAcyclic ∧ ¬ NS (U.deleteEdges {s(a, b)})

lemma Bad.symm {U : SimpleGraph V} {a b : V} (h : Bad U a b) : Bad U b a := by
  unfold Bad at *; rw [Sym2.eq_swap]; exact ⟨h.1.symm, h.2⟩

lemma cut_not_reach {U : SimpleGraph V} {a b c : V} (hac : a ≠ c) (h1 : Bad U a b)
    (h2 : Bad U b c) : ¬ (cut U a b c).Reachable b c := by
  refine not_reach h1.2.1 ?_
  simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨h2.1, ?_⟩
  rintro (⟨h, h'⟩ | ⟨h, h'⟩)
  · exact h2.1.ne h'.symm
  · exact hac h'.symm

lemma cut_not_reach' {U : SimpleGraph V} {a b c : V} (hac : a ≠ c) (h1 : Bad U a b)
    (h2 : Bad U b c) : ¬ (cut U a b c).Reachable b a := by
  rw [cut_comm]; exact cut_not_reach hac.symm h2.symm h1.symm

/-- The columns of the inverse. -/
def IsInv (U : SimpleGraph V) (C : V → V → ZMod 2) : Prop :=
  ∀ p u, L U (C p) u = if u = p then 1 else 0

lemma exists_inv {U : SimpleGraph V} (h : NS U) : ∃ C, IsInv U C :=
  ⟨fun p => (exists_col h p).choose, fun p => (exists_col h p).choose_spec⟩

lemma Bad.eq {U : SimpleGraph V} (hU : NS U) {C : V → V → ZMod 2} (hC : IsInv U C) {a b : V}
    (h : Bad U a b) : 1 + C a b = C a a * C b b := by
  have := h.2.2
  unfold NS at this; push Not at this
  obtain ⟨f, hf, hf0⟩ := this
  exact bad_edge hU (hC a) (hC b) hf0 fun u => by rw [← L_del U h.1]; exact hf u

lemma cut_off {U : SimpleGraph V} {a b c : V} (hac : a ≠ c) (h1 : Bad U a b)
    (h2 : Bad U b c) (f : V → ZMod 2) (u : V) (hu : (cut U a b c).Reachable b u) (hb : u ≠ b) :
    L (cut U a b c) f u = L U f u := by
  have ha : u ≠ a := fun h => cut_not_reach' hac h1 h2 (h ▸ hu)
  have hc : u ≠ c := fun h => cut_not_reach hac h1 h2 (h ▸ hu)
  rw [L_cut hac h1.1 h2.1]; simp [sw, ha, hb, hc]

lemma cut_at {U : SimpleGraph V} {a b c : V} (hac : a ≠ c) (h1 : Bad U a b)
    (h2 : Bad U b c) (f : V → ZMod 2) :
    L (cut U a b c) f b = L U f b + f a + f c := by
  rw [L_cut hac h1.1 h2.1]; simp [sw, h1.1.ne.symm, h2.1.ne]

lemma diag_one {U : SimpleGraph V} (hU : NS U) {C : V → V → ZMod 2} (hC : IsInv U C) {a b c : V}
    (hac : a ≠ c) (h1 : Bad U a b) (h2 : Bad U b c) : C b b = 1 := by
  have e1 := h1.symm.eq hU hC
  have e2 := h2.eq hU hC
  have hs : C b a = C a b := col_symm (hC b) (hC a)
  have hi := isotropic (cut U a b c) b (C b) (C a)
    (fun u hu hb => by rw [cut_off hac h1 h2 _ u hu hb, hC, ite_eq_right hb])
    (fun u hu hb => by
      rw [cut_off hac h1 h2 _ u hu hb, hC, ite_eq_right]
      rintro rfl; exact cut_not_reach' hac h1 h2 hu)
  rw [cut_at hac h1 h2, hC, ite_eq_left rfl, ← hs] at hi
  generalize C b b = x at *; generalize C b a = y at *; generalize C b c = z at *
  generalize C a a = p at *; generalize C c c = q at *
  generalize L (cut U a b c) (C a) b = t at *
  clear hC hs
  revert x y z p q t; decide

/-- The branch at `b` is trivial: `b` sees only its two neighbours on the cycle. -/
lemma rel {U : SimpleGraph V} (hU : NS U) {C : V → V → ZMod 2} (hC : IsInv U C) {a b c : V}
    (hac : a ≠ c) (h1 : Bad U a b) (h2 : Bad U b c) (ha : C a a = 1) (hb : C b b = 1)
    (hc : C c c = 1) (f : V → ZMod 2)
    (hf : ∀ u, (cut U a b c).Reachable b u → u ≠ b → L U f u = 0) :
    L U f b = f b + f a + f c := by
  have e1 := h1.symm.eq hU hC
  have e2 := h2.eq hU hC
  have hi := isotropic (cut U a b c) b f (C b)
    (fun u hu hb => by rw [cut_off hac h1 h2 _ u hu hb, hf u hu hb])
    (fun u hu hb => by rw [cut_off hac h1 h2 _ u hu hb, hC, ite_eq_right hb])
  rw [cut_at hac h1 h2, cut_at hac h1 h2, hC, ite_eq_left rfl] at hi
  rw [ha, hb] at e1; rw [hb, hc] at e2; rw [hb] at hi
  generalize C b a = y at *; generalize C b c = z at *
  generalize L U f b = t at *; generalize f a = p at *; generalize f b = q at *
  generalize f c = r at *
  clear hf hC ha hb hc
  revert y z t p q r; decide

/-! ### Trees on a set of vertices -/

/-- `T` is a tree on the vertex set `R`, inside `Γ`; the other vertices are isolated. -/
structure Tr (Γ : SimpleGraph V) (r : V) (R : Set V) (T : SimpleGraph V) : Prop where
  le : T ≤ Γ
  ac : T.IsAcyclic
  conn : ∀ u ∈ R, T.Reachable r u
  supp : ∀ u v, T.Adj u v → u ∈ R

lemma Tr.isolated {Γ : SimpleGraph V} {r : V} {R : Set V} {T : SimpleGraph V} (h : Tr Γ r R T)
    {w : V} (hw : w ∉ R) (v : V) : ¬ T.Adj w v := fun a => hw (h.supp _ _ a)

lemma isolated_reach {T : SimpleGraph V} {w v : V} (hw : ∀ v, ¬ T.Adj w v)
    (h : T.Reachable w v) : v = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons a _ => exact absurd a (hw _)

lemma edge_le {Γ : SimpleGraph V} {a b : V} (h : Γ.Adj a b) : edge a b ≤ Γ := by
  intro u v; rw [edge_adj]; rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  exacts [h, h.symm]

lemma edge_self {a b : V} (h : a ≠ b) : (edge a b).Adj a b := by rw [edge_adj]; exact ⟨.inl ⟨rfl, rfl⟩, h⟩

lemma Tr.leaf {Γ : SimpleGraph V} {r : V} {R : Set V} {T : SimpleGraph V} (h : Tr Γ r R T)
    {w v : V} (hw : w ∉ R) (hv : v ∈ R) (a : Γ.Adj w v) : Tr Γ r (insert w R) (T ⊔ edge w v) where
  le := sup_le h.le (edge_le a)
  ac := h.ac.sup_edge_of_not_reachable fun k =>
    a.ne (isolated_reach (h.isolated hw) k).symm
  conn := by
    have : ∀ u ∈ R, (T ⊔ edge w v).Reachable r u := fun u hu => (h.conn u hu).mono le_sup_left
    rintro u (rfl | hu)
    · exact (this v hv).trans (Adj.reachable (Or.inr (edge_self a.ne))).symm
    · exact this u hu
  supp := by
    rintro x y (hxy | hxy)
    · exact .inr (h.supp _ _ hxy)
    · rw [edge_adj] at hxy
      obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := hxy
      exacts [.inl rfl, .inr hv]

/-- Exchange an edge. -/
lemma Tr.exch {Γ : SimpleGraph V} {r : V} {R : Set V} {T : SimpleGraph V} (h : Tr Γ r R T)
    {x y p q : V} (hxy : T.Adj x y) (hp : p ∈ R) (hq : q ∈ R) (a : Γ.Adj p q)
    (hy : (T.deleteEdges {s(x, y)}).Reachable p y) (hx : (T.deleteEdges {s(x, y)}).Reachable q x) :
    Tr Γ r R (T.deleteEdges {s(x, y)} ⊔ edge p q) where
  le := sup_le ((deleteEdges_le _).trans h.le) (edge_le a)
  ac := by
    refine (h.ac.anti (deleteEdges_le _)).sup_edge_of_not_reachable fun k => ?_
    exact not_reach h.ac hxy ((hx.symm.trans k.symm).trans hy)
  conn := by
    have hm : T.deleteEdges {s(x, y)} ≤ T.deleteEdges {s(x, y)} ⊔ edge p q := le_sup_left
    have k : (T.deleteEdges {s(x, y)} ⊔ edge p q).Reachable x y :=
      ((hx.mono hm).symm.trans (Adj.reachable (Or.inr (edge_self a.ne))).symm).trans (hy.mono hm)
    have adj : ∀ u v, T.Adj u v → (T.deleteEdges {s(x, y)} ⊔ edge p q).Reachable u v := by
      intro u v huv
      by_cases e : s(u, v) = s(x, y)
      · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [k, k.symm]
      · exact Adj.reachable (Or.inl (by simp only [deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨huv, e⟩))
    intro u hu
    obtain ⟨w⟩ := h.conn u hu
    clear hu h
    induction w with
    | nil => rfl
    | cons e _ ih => exact (adj _ _ e).trans ih
  supp := by
    rintro u v (huv | huv)
    · exact h.supp _ _ (deleteEdges_le _ huv)
    · rw [edge_adj] at huv
      obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := huv
      exacts [hp, hq]

/-! ### The three nonsingularity lemmas -/

lemma delta_col {T : SimpleGraph V} {w : V} (hw : ∀ v, ¬ T.Adj w v) (u : V) :
    L T (fun v => if v = w then 1 else 0) u = if u = w then 1 else 0 := by
  have : ∀ v, (if T.Adj u v then (if v = w then (1 : ZMod 2) else 0) else 0) = 0 := by
    intro v; split_ifs with h1 h2
    · subst h2; exact absurd h1.symm (hw u)
    all_goals rfl
  simp [L, this]

lemma col_zero {T : SimpleGraph V} {w v : V} (hw : ∀ v, ¬ T.Adj w v) (hv : v ≠ w)
    {y : V → ZMod 2} (hy : ∀ u, L T y u = if u = v then 1 else 0) : y w = 0 := by
  have := col_symm hy (delta_col hw); simpa [hv] using this

lemma red {T : SimpleGraph V} (hT : NS T) {w v : V} (hw : ∀ v, ¬ T.Adj w v) (hv : w ≠ v)
    (h : ¬ NS (T ⊔ edge w v)) {y : V → ZMod 2} (hy : ∀ u, L T y u = if u = v then 1 else 0) :
    y v = 1 := by
  unfold NS at h; push Not at h
  obtain ⟨f, hf, hf0⟩ := h
  have := bad_edge hT (delta_col hw) hy hf0 fun u => by
    rw [← L_sup T hv (hw v)]; exact hf u
  simpa [hv.symm] using this.symm

lemma NS_of {T : SimpleGraph V} (hT : NS T) {f g : V → ZMod 2} (h : ∀ u, L T f u = L T g u) :
    f = g := by
  have : f + g = 0 := hT _ fun u => by rw [L_add, h, add_self]
  funext u; have := congrFun this u; simp only [Pi.add_apply, Pi.zero_apply] at this
  have h2 := add_self (g u); linear_combination this - h2

lemma NS_two {T : SimpleGraph V} (hT : NS T) {w v v' : V} (hw : ∀ v, ¬ T.Adj w v) (h1 : w ≠ v)
    (h2 : w ≠ v') (h12 : v ≠ v') (b1 : ¬ NS (T ⊔ edge w v)) (b2 : ¬ NS (T ⊔ edge w v')) :
    NS (T ⊔ edge w v ⊔ edge w v') := by
  obtain ⟨y, hy⟩ := exists_col hT v
  obtain ⟨z, hz⟩ := exists_col hT v'
  have r1 := red hT hw h1 b1 hy
  have r2 := red hT hw h2 b2 hz
  have s : y v' = z v := col_symm hy hz
  have y0 := col_zero hw h1.symm hy
  have z0 := col_zero hw h2.symm hz
  intro f hf
  have hf' : ∀ u, L T f u = sw w v f u + sw w v' f u := by
    intro u; have := hf u
    rw [L_sup _ h2, L_sup _ h1 (hw v)] at this
    · have a := add_self (sw w v f u); have b := add_self (sw w v' f u)
      linear_combination this - a - b
    · rintro (a | a)
      · exact hw _ a
      · rw [edge_adj] at a; rcases a.1 with ⟨-, a⟩ | ⟨a, -⟩
        exacts [h12 a.symm, h1 a]
  have e : f = (fun u => f w * y u) + ((fun u => f w * z u) +
      fun u => (f v + f v') * if u = w then 1 else 0) := by
    apply NS_of hT; intro u
    rw [L_add, L_add, L_smul, L_smul, L_smul, hy, hz, delta_col hw, hf']
    simp only [sw]; split_ifs <;> simp_all
  have ew := congrFun e w
  have e1 := congrFun e v
  have e2 := congrFun e v'
  simp only [Pi.add_apply, y0, z0, r1, r2, s, h1.symm, h2.symm, ite_true, ite_false] at ew e1 e2
  have c0 : f w = 0 ∧ f v + f v' = 0 := by
    clear e hf hf' hy hz s
    generalize f w = a at *; generalize f v = b at *; generalize f v' = c at *
    generalize z v = d at *
    revert a b c d; decide
  rw [e, c0.1, c0.2]; funext u; simp

lemma NS_path {T : SimpleGraph V} (hT : NS T) {w v v' : V} (hw : ∀ v, ¬ T.Adj w v)
    (hw' : ∀ v, ¬ T.Adj v' v) (h1 : w ≠ v)
    (h2 : w ≠ v') (h12 : v ≠ v') (b1 : ¬ NS (T ⊔ edge w v)) :
    NS (T ⊔ edge w v ⊔ edge w v') := by
  obtain ⟨y, hy⟩ := exists_col hT v
  have r1 := red hT hw h1 b1 hy
  have y0 := col_zero hw h1.symm hy
  have z0 := col_zero hw' h12 hy
  intro f hf
  have hf' : ∀ u, L T f u = sw w v f u + sw w v' f u := by
    intro u; have := hf u
    rw [L_sup _ h2, L_sup _ h1 (hw v)] at this
    · have a := add_self (sw w v f u); have b := add_self (sw w v' f u)
      linear_combination this - a - b
    · rintro (a | a)
      · exact hw _ a
      · rw [edge_adj] at a; rcases a.1 with ⟨-, a⟩ | ⟨a, -⟩
        exacts [h12 a.symm, h1 a]
  have e : f = (fun u => f w * y u) + ((fun u => f w * if u = v' then 1 else 0) +
      fun u => (f v + f v') * if u = w then 1 else 0) := by
    apply NS_of hT; intro u
    rw [L_add, L_add, L_smul, L_smul, L_smul, hy, delta_col hw, delta_col hw', hf']
    simp only [sw]; split_ifs <;> simp_all
  have ew := congrFun e w
  have e1 := congrFun e v
  have e2 := congrFun e v'
  simp only [Pi.add_apply, y0, z0, r1, h1.symm, h2.symm, h2, h12, ite_true, ite_false] at ew e1 e2
  have c0 : f w = 0 ∧ f v + f v' = 0 := by
    clear e hf hf' hy
    generalize f w = a at *; generalize f v = b at *; generalize f v' = c at *
    revert a b c; decide
  rw [e, c0.1, c0.2]; funext u; simp

end OddTree
