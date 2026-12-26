import GirthOther.Switch

/-! Cubic vertex-transitive graphs in which some vertex is on two 4-cycles: K₃,₃, the cube, and
ladders. All of them have a Hamilton cycle. -/

open SimpleGraph

namespace GirthOther

variable {V : Type*} {X : SimpleGraph V}

/-- A cyclic list of all vertices with consecutive ones adjacent. -/
theorem hamiltonian_of_list [Fintype V] [DecidableEq V] {n : ℕ} (hn : 2 ≤ n) (f : Fin (n + 1) → V)
    (hf : Function.Bijective f) (hadj : ∀ i, X.Adj (f i) (f (i + 1))) : X.IsHamiltonian := by
  have k1 : ∀ i : Fin (n + 1), i - 1 + 1 = i := fun i => by simp
  have k2 : ∀ i : Fin (n + 1), i + 1 ≠ i - 1 := by
    intro i h
    have h2 : (1 : Fin (n + 1)) + 1 = 0 := by
      have := congrArg (· - i + 1) h
      simpa [add_sub_cancel_left, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have := congrArg Fin.val h2
    have e1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, e1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    omega
  let A : SimpleGraph V :=
    { Adj := fun u v => ∃ i, s(u, v) = s(f i, f (i + 1))
      symm := ⟨fun u v ⟨i, h⟩ => ⟨i, by rw [← h, Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨i, h⟩ => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hadj i).ne (h1.symm.trans h2)
        · exact (hadj i).ne (h2.symm.trans h1)⟩ }
  have hA : ∀ i, A.Adj (f i) (f (i + 1)) := fun i => ⟨i, rfl⟩
  have hreg : TwoReg A := by
    intro v
    obtain ⟨i, rfl⟩ := hf.2 v
    have : A.neighborSet (f i) = {f (i + 1), f (i - 1)} := by
      ext u; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, h⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hf.1 h1]; exact Or.inl h2
        · rw [hf.1 h1, h2]; right; congr 1; simp
      · rintro (rfl | rfl)
        · exact hA i
        · have := (hA (i - 1)).symm; rwa [k1] at this
    rw [this, Set.ncard_pair fun h => k2 i (hf.1 h)]
  have hr : ∀ i, A.Reachable (f 0) (f i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih =>
      refine ih.trans ?_
      have := hA i.castSucc
      rw [Fin.coeSucc_eq_succ] at this
      exact this.reachable
  have : Nonempty V := ⟨f 0⟩
  refine hreg.hamiltonian (A := A) (fun u v => ?_) (SimpleGraph.Connected.mk fun u v => ?_)
  · rintro ⟨i, h⟩; rw [← mem_edgeSet, h]; exact hadj i
  · obtain ⟨i, rfl⟩ := hf.2 u; obtain ⟨j, rfl⟩ := hf.2 v; exact (hr i).symm.trans (hr j)

/-- A connected cubic graph with a perfect matching `v – ρ v` such that `ρ` is an automorphism:
the rest is one cycle, or two cycles that can be joined at a square. -/
theorem hamiltonian_of_ladder [Fintype V] [DecidableEq V] (hX : X.Connected)
    (hcub : ∀ v, (X.neighborSet v).ncard = 3) (ρ : V → V) (h2 : ∀ v, ρ (ρ v) = v)
    (hρ : ∀ v, X.Adj v (ρ v)) (haut : ∀ u v, X.Adj u v → v ≠ ρ u → X.Adj (ρ u) (ρ v)) :
    X.IsHamiltonian := by
  let R : SimpleGraph V :=
    { Adj := fun u v => X.Adj u v ∧ v ≠ ρ u
      symm := ⟨fun u v h => ⟨h.1.symm, fun e => h.2 (by rw [e, h2])⟩⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hR : TwoReg R := by
    intro v
    have e : R.neighborSet v = X.neighborSet v \ {ρ v} := rfl
    rw [e, Set.ncard_diff_singleton_of_mem (show ρ v ∈ X.neighborSet v from hρ v), hcub]
  have hle : R ≤ X := fun u v h => h.1
  by_cases hc : R.Connected
  · exact hR.hamiltonian hle hc
  obtain ⟨u, v, huv, hr⟩ := exists_edge hX hc
  have hv : v = ρ u := by by_contra h; exact hr (Adj.reachable (show R.Adj u v from ⟨huv, h⟩))
  subst hv
  obtain ⟨y, hy⟩ := hR.nonempty u
  have hy' : R.Adj u y := hy
  have hy2 : R.Adj (ρ u) (ρ y) := ⟨haut u y hy'.1 hy'.2, fun e => by
    have := congrArg ρ e; rw [h2, h2] at this; exact hy'.2 (this.trans rfl)⟩
  obtain ⟨b1, b2, b3⟩ := exch_spec hR hy' hy2 hr
  have hyw := hρ y
  have : Nonempty V := ⟨u⟩
  refine b1.hamiltonian (fun s t h => ?_) (SimpleGraph.Connected.mk ?_)
  · rw [exch_adj huv.ne hyw.ne] at h
    rcases h with h | h | h
    · exact hle h.1
    · rw [← mem_edgeSet, h]; exact huv
    · rw [← mem_edgeSet, h]; exact hyw
  · -- every vertex is on the cycle of `u` or on the cycle of `ρ u`
    have hall : ∀ g h, X.Walk g h → (R.Reachable u g ∨ R.Reachable (ρ u) g) →
        (R.Reachable u h ∨ R.Reachable (ρ u) h) := by
      intro g h q
      induction q with
      | nil => exact id
      | @cons g t _ ht _ ih =>
        intro hg
        apply ih
        by_cases e : t = ρ g
        · have flip : ∀ s t, R.Walk s t → R.Reachable (ρ s) (ρ t) := by
            intro s t q
            induction q with
            | nil => exact .refl _
            | @cons s t _ h _ ih =>
              refine .trans (Adj.reachable (show R.Adj (ρ s) (ρ t) from
                ⟨haut s t h.1 h.2, fun e => ?_⟩)) ih
              have := congrArg ρ e; rw [h2, h2] at this; exact h.2 this
          rw [e]
          rcases hg with ⟨⟨q⟩⟩ | ⟨⟨q⟩⟩
          · exact Or.inr (flip _ _ q)
          · exact Or.inl (by have := flip _ _ q; rwa [h2] at this)
        · have a : R.Reachable g t := Adj.reachable (show R.Adj g t from ⟨ht, e⟩)
          exact hg.imp (fun h => h.trans a) fun h => h.trans a
    have hB : ∀ g, (exch R u y (ρ u) (ρ y)).Reachable u g := by
      intro g
      obtain ⟨q⟩ := hX.preconnected u g
      rcases hall u g q (Or.inl (.refl _)) with h | h
      · exact b2 _ _ h
      · exact b3.trans (b2 _ _ h)
    exact fun s t => (hB s).symm.trans (hB t)

/-! ### Neighbours in a cubic graph -/

section
variable [Finite V] (hcub : ∀ v, (X.neighborSet v).ncard = 3)
include hcub

lemma nb_iff {v x y z : V} (hx : X.Adj v x) (hy : X.Adj v y) (hz : X.Adj v z) (h1 : x ≠ y)
    (h2 : x ≠ z) (h3 : y ≠ z) (t : V) : X.Adj v t ↔ t = x ∨ t = y ∨ t = z := by
  have hs : ({x, y, z} : Set V) ⊆ X.neighborSet v := by rintro _ (rfl | rfl | rfl) <;> assumption
  have h3' : ({x, y, z} : Set V).ncard = 3 := Set.ncard_eq_three.2 ⟨x, y, z, h1, h2, h3, rfl⟩
  have := Set.eq_of_subset_of_ncard_le hs (by rw [hcub, h3']) (Set.toFinite _)
  change t ∈ X.neighborSet v ↔ _
  rw [← this]; rfl

lemma third {v x y : V} (hx : X.Adj v x) (hy : X.Adj v y) (h1 : x ≠ y) :
    ∃ z, X.Adj v z ∧ x ≠ z ∧ y ≠ z ∧ ∀ t, X.Adj v t ↔ t = x ∨ t = y ∨ t = z := by
  obtain ⟨p, q, r, h12, h13, h23, e⟩ := Set.ncard_eq_three.1 (hcub v)
  have m : ∀ t, X.Adj v t ↔ t = p ∨ t = q ∨ t = r := fun t => by
    change t ∈ X.neighborSet v ↔ _; rw [e]; rfl
  have : ∃ z, X.Adj v z ∧ x ≠ z ∧ y ≠ z := by
    have m1 := (m x).1 hx; have m2 := (m y).1 hy
    rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h1
      | exact ⟨p, (m _).2 (by simp), by tauto, by tauto⟩
      | exact ⟨q, (m _).2 (by simp), by tauto, by tauto⟩
      | exact ⟨r, (m _).2 (by simp), by tauto, by tauto⟩
  obtain ⟨z, hz, a, b⟩ := this
  exact ⟨z, hz, a, b, nb_iff hcub hx hy hz h1 a b⟩

lemma nbs (v : V) : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ t, X.Adj v t ↔ t = x ∨ t = y ∨ t = z := by
  obtain ⟨p, q, r, h12, h13, h23, e⟩ := Set.ncard_eq_three.1 (hcub v)
  exact ⟨p, q, r, h12, h13, h23, fun t => by change t ∈ X.neighborSet v ↔ _; rw [e]; rfl⟩

end

/-! ### The three kinds -/

/-- Two vertices with the same neighbours. -/
def Twin (X : SimpleGraph V) (v w : V) : Prop := v ≠ w ∧ ∀ t, X.Adj v t ↔ X.Adj w t

/-- The edge `vx` is on a common 4-cycle with each other edge at `v`. -/
def Rung (X : SimpleGraph V) (v x : V) : Prop :=
  X.Adj v x ∧ ∀ y, X.Adj v y → y ≠ x → ∃ u, u ≠ v ∧ X.Adj u x ∧ X.Adj u y

section
variable [Fintype V] [DecidableEq V] (hX : X.Connected)
  (hcub : ∀ v, (X.neighborSet v).ncard = 3)
include hX hcub

omit [Fintype V] [DecidableEq V] hcub in
/-- A nonempty set that is closed under neighbours is everything. -/
lemma all_of_closed (S : Set V) {v : V} (hv : v ∈ S) (h : ∀ u ∈ S, ∀ t, X.Adj u t → t ∈ S)
    (w : V) : w ∈ S := by
  obtain ⟨q⟩ := hX.preconnected v w
  induction q with
  | nil => exact hv
  | cons h' _ ih => exact ih (h _ hv _ h')

/-- If every vertex has a twin, the graph is K₃,₃. -/
theorem hamiltonian_of_twins (ht : ∀ v, ∃ w, Twin X v w) : X.IsHamiltonian := by
  obtain ⟨v⟩ := hX.nonempty
  obtain ⟨v', hvv, htw⟩ := ht v
  obtain ⟨x₀, y₀, z₀, n1, n2, n3, N₀⟩ := nbs hcub v
  -- order the neighbours so that the first two are twins
  have : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (∀ t, X.Adj v t ↔ t = x ∨ t = y ∨ t = z) ∧
      ∀ t, X.Adj x t ↔ X.Adj y t := by
    obtain ⟨x', hx, hx'⟩ := ht x₀
    have h : X.Adj v x' := ((hx' v).1 ((N₀ x₀).2 (Or.inl rfl)).symm).symm
    rcases (N₀ _).1 h with rfl | rfl | rfl
    · exact absurd rfl hx
    · exact ⟨x₀, x', z₀, n1, n2, n3, N₀, hx'⟩
    · exact ⟨x₀, x', y₀, n2, n1, n3.symm, fun t => by rw [N₀]; tauto, hx'⟩
  obtain ⟨x, y, z, n1, n2, n3, N, hxy⟩ := this
  have N' : ∀ t, X.Adj v' t ↔ t = x ∨ t = y ∨ t = z := fun t => by rw [← htw, N]
  have ax : X.Adj x v := ((N x).2 (Or.inl rfl)).symm
  have ax' : X.Adj x v' := ((N' x).2 (Or.inl rfl)).symm
  obtain ⟨w, hw, w1, w2, Nx⟩ := third hcub ax ax' hvv
  have Ny : ∀ t, X.Adj y t ↔ t = v ∨ t = v' ∨ t = w := fun t => by rw [← hxy, Nx]
  have az : X.Adj z v := ((N z).2 (Or.inr (Or.inr rfl))).symm
  have Nz : ∀ t, X.Adj z t ↔ t = v ∨ t = v' ∨ t = w := by
    obtain ⟨z', hz, hz'⟩ := ht z
    have h : X.Adj v z' := ((hz' v).1 az).symm
    rcases (N _).1 h with rfl | rfl | rfl
    · exact fun t => by rw [hz', Nx]
    · exact fun t => by rw [hz', Ny]
    · exact absurd rfl hz
  have Nw := nb_iff hcub hw.symm ((Ny w).2 (by simp)).symm ((Nz w).2 (by simp)).symm n1 n2 n3
  have d1 : ∀ t, (t = v ∨ t = v' ∨ t = w) → t ≠ x ∧ t ≠ y ∧ t ≠ z := by
    intro t h
    exact ⟨((Nx t).2 h).ne', ((Ny t).2 h).ne', ((Nz t).2 h).ne'⟩
  have dv := d1 v (by simp); have dv' := d1 v' (by simp); have dw := d1 w (by simp)
  refine hamiltonian_of_list (n := 5) (by norm_num) ![v, x, v', y, w, z] ⟨?_, ?_⟩ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> simp_all
  · intro t
    have := all_of_closed hX {v, x, v', y, w, z} (v := v) (by simp) (by
      intro u hu t h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · have := (N t).1 h; tauto
      · have := (Nx t).1 h; tauto
      · have := (N' t).1 h; tauto
      · have := (Ny t).1 h; tauto
      · have := (Nw t).1 h; tauto
      · have := (Nz t).1 h; tauto) t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · intro i
    fin_cases i
    · exact ax.symm
    · exact ax'
    · exact (N' y).2 (by simp)
    · exact (Ny w).2 (by simp)
    · exact (Nw z).2 (by simp)
    · exact az

variable (htri : ∀ u v w, X.Adj u v → X.Adj v w → ¬ X.Adj u w) (hnt : ∀ v w, ¬ Twin X v w)
include hnt

omit hX [DecidableEq V] in
lemma rung_data {v x : V} (h : Rung X v x) : ∃ y z u w, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ u ≠ w ∧ u ≠ v ∧
    w ≠ v ∧ (∀ t, X.Adj v t ↔ t = x ∨ t = y ∨ t = z) ∧ X.Adj u y ∧ X.Adj w z ∧
    ∀ t, X.Adj x t ↔ t = v ∨ t = u ∨ t = w := by
  obtain ⟨y, hy, hyx⟩ : ∃ y, X.Adj v y ∧ x ≠ y := by
    obtain ⟨p, q, r, h1, h2, h3, N⟩ := nbs hcub v
    by_cases e : x = p
    · exact ⟨q, (N q).2 (by simp), e ▸ h1⟩
    · exact ⟨p, (N p).2 (by simp), e⟩
  obtain ⟨z, hz, h1, h2, N⟩ := third hcub h.1 hy hyx
  obtain ⟨u, hu, u1, u2⟩ := h.2 y hy hyx.symm
  obtain ⟨w, hw, w1, w2⟩ := h.2 z hz h1.symm
  have huw : u ≠ w := by
    rintro rfl
    have N' := nb_iff hcub u1 u2 w2 hyx h1 h2
    exact hnt v u ⟨hu.symm, fun t => by rw [N, N']⟩
  exact ⟨y, z, u, w, hyx, h1, h2, huw, hu, hw, N, u2, w2,
    nb_iff hcub h.1.symm u1.symm w1.symm hu.symm hw.symm huw⟩

omit hX [DecidableEq V] in
lemma rung_symm {v x : V} (h : Rung X v x) : Rung X x v := by
  obtain ⟨y, z, u, w, h1, h2, h3, h4, h5, h6, N, a1, a2, Nx⟩ := rung_data hcub hnt h
  refine ⟨h.1.symm, fun t ht htv => ?_⟩
  rcases (Nx t).1 ht with rfl | rfl | rfl
  · exact absurd rfl htv
  · exact ⟨y, h1.symm, ((N y).2 (by simp)).symm, a1.symm⟩
  · exact ⟨z, h2.symm, ((N z).2 (by simp)).symm, a2.symm⟩

/-- Exactly one rung at each vertex: a ladder. -/
theorem hamiltonian_of_rungs (hr : ∀ v, ∃! x, Rung X v x) : X.IsHamiltonian := by
  choose ρ hρ hun using hr
  have h2 : ∀ v, ρ (ρ v) = v := fun v => (hun _ _ (rung_symm hcub hnt (hρ v))).symm
  refine hamiltonian_of_ladder hX hcub ρ h2 (fun v => (hρ v).1) fun v y hy hne => ?_
  obtain ⟨u, hu, u1, u2⟩ := (hρ v).2 y hy hne
  suffices e : ρ y = u by rw [e]; exact u1.symm
  obtain ⟨t, ht, t1, t2, N⟩ := third hcub hy.symm u2.symm hu.symm
  have hv : ¬ Rung X y v := fun h => hne (hun _ _ (rung_symm hcub hnt h))
  rcases (N _).1 (hρ y).1 with e | e | e
  · exact absurd (e ▸ hρ y) hv
  · exact e
  · exfalso
    have hR := hρ y
    rw [e] at hR
    refine hv ⟨hy.symm, fun s hs hsv => ?_⟩
    rcases (N s).1 hs with rfl | rfl | rfl
    · exact absurd rfl hsv
    · exact ⟨ρ v, hne.symm, (hρ v).1.symm, u1.symm⟩
    · obtain ⟨p, p1, p2, p3⟩ := hR.2 v hy.symm t1
      exact ⟨p, p1, p3, p2⟩

include htri

set_option maxHeartbeats 1000000 in
/-- Any two edges at any vertex are on a 4-cycle: the cube. -/
theorem hamiltonian_of_cube (hsq : ∀ v y z, X.Adj v y → X.Adj v z → y ≠ z →
    ∃ u, u ≠ v ∧ X.Adj u y ∧ X.Adj u z) : X.IsHamiltonian := by
  obtain ⟨v⟩ := hX.nonempty
  have hR : ∀ {v x}, X.Adj v x → Rung X v x := fun h => ⟨h, fun y hy hne => hsq _ _ _ h hy hne.symm⟩
  obtain ⟨x, _, _, _, _, _, N₀⟩ := nbs hcub v
  obtain ⟨y, z, u, w, h1, h2, h3, h4, h5, h6, N, a1, a2, Nx⟩ :=
    rung_data hcub hnt (hR ((N₀ x).2 (Or.inl rfl)))
  have ay : X.Adj v y := (N y).2 (by simp)
  have az : X.Adj v z := (N z).2 (by simp)
  obtain ⟨t, t0, t1, t2⟩ := hsq v y z ay az h3
  have hx : X.Adj v x := (N x).2 (by simp)
  have ux : X.Adj x u := (Nx u).2 (by simp)
  have wx : X.Adj x w := (Nx w).2 (by simp)
  -- `t` differs from `u` and `w`
  have tx : ¬ X.Adj t x := fun h => hnt v t
    ⟨t0.symm, fun s => by rw [N, nb_iff hcub h t1 t2 h1 h2 h3]⟩
  have tu : u ≠ t := fun e => tx (e ▸ ux.symm)
  have tw : w ≠ t := fun e => tx (e ▸ wx.symm)
  have Ny := nb_iff hcub ay.symm a1.symm t1.symm h5.symm t0.symm tu
  have Nz := nb_iff hcub az.symm a2.symm t2.symm h6.symm t0.symm tw
  obtain ⟨s, us, s1, s2, Nu⟩ := third hcub ux.symm a1 h1
  -- the last vertex
  have sw : X.Adj s w := by
    obtain ⟨p, p1, p2, p3⟩ := hsq u x s ux.symm us s1
    rcases (Nx p).1 p2.symm with rfl | rfl | rfl
    · rcases (N s).1 p3 with e | e | e
      · exact absurd e.symm s1
      · exact absurd e.symm s2
      · rw [e] at us
        rcases (Nz u).1 us.symm with e | e | e
        exacts [absurd e h5, absurd e h4, absurd e tu]
    · exact absurd rfl p1
    · exact p3.symm
  have st : X.Adj s t := by
    obtain ⟨p, p1, p2, p3⟩ := hsq u y s a1 us s2
    rcases (Ny p).1 p2.symm with rfl | rfl | rfl
    · rcases (N s).1 p3 with e | e | e
      · exact absurd e.symm s1
      · exact absurd e.symm s2
      · rw [e] at us
        rcases (Nz u).1 us.symm with e | e | e
        exacts [absurd e h5, absurd e h4, absurd e tu]
    · exact absurd rfl p1
    · exact p3.symm
  have zs : z ≠ s := by
    rintro rfl
    rcases (Nz u).1 us.symm with e | e | e
    exacts [absurd e h5, absurd e h4, absurd e tu]
  have Nw := nb_iff hcub wx.symm a2 sw.symm h2 s1 zs
  have Nt := nb_iff hcub t1 t2 st.symm h3 s2 zs
  have Ns := nb_iff hcub us.symm sw st h4 tu tw
  have hvs : v ≠ s := by
    rintro rfl
    exact htri x v u hx.symm us.symm ux
  -- the two classes are disjoint
  have e1 := hx.ne; have e2 := ay.ne; have e3 := az.ne
  have e4 := ux.ne; have e5 := wx.ne; have e6 := a1.ne; have e7 := a2.ne
  have e8 := t1.ne; have e9 := t2.ne; have e10 := us.ne; have e11 := sw.ne; have e12 := st.ne
  have e13 : u ≠ z := by
    rintro rfl; exact htri x v u hx.symm az ux
  have e14 : w ≠ y := by
    rintro rfl; exact htri x v w hx.symm ay wx
  have e15 : t ≠ x := by
    rintro rfl; exact htri t v y hx.symm ay t1
  refine hamiltonian_of_list (n := 7) (by norm_num) ![v, x, w, s, u, y, t, z] ⟨?_, ?_⟩ ?_
  · refine List.nodup_ofFn.1 (show [v, x, w, s, u, y, t, z].Nodup from ?_)
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | (apply Ne.symm; assumption)
  · intro r
    have := all_of_closed hX {v, x, w, s, u, y, t, z} (v := v) (by simp) (by
      intro p hp r h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := (N r).1 h; tauto
      · have := (Nx r).1 h; tauto
      · have := (Nw r).1 h; tauto
      · have := (Ns r).1 h; tauto
      · have := (Nu r).1 h; tauto
      · have := (Ny r).1 h; tauto
      · have := (Nt r).1 h; tauto
      · have := (Nz r).1 h; tauto) r
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  · intro i
    fin_cases i
    exacts [hx, wx, sw.symm, us.symm, a1, t1.symm, t2, az.symm]

end

end GirthOther
