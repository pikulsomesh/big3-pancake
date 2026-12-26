import Girth6.GraphA

/-! Graphs in which every vertex lies on two hexagons. Each vertex is split into two copies, one for
each hexagon, joined by a link. The result for links gives a Hamilton path of the original graph. -/

open Finset SimpleGraph

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {V : Type*} [Fintype V] [DecidableEq V]

/-- The partners in the two matchings. -/
def mA (x : H × Fin 6) : H × Fin 6 := (x.1, ma x.2)
def mB (x : H × Fin 6) : H × Fin 6 := (x.1, mb x.2)

omit [DecidableEq H] [Fintype H] in
lemma nb_iff (x y : H × Fin 6) : nb x y ↔ y = mA x ∨ y = mB x := by
  have key : ∀ i j : Fin 6, (j = i + 1 ∨ i = j + 1) ↔ (j = ma i ∨ j = mb i) := by decide
  obtain ⟨h, i⟩ := x
  obtain ⟨k, j⟩ := y
  simp only [nb, mA, mB, Prod.mk.injEq, key i j, eq_comm (a := h)]
  tauto

omit [DecidableEq H] [Fintype H] in
lemma mA_mA (x : H × Fin 6) : mA (mA x) = x := by
  have h1 : ∀ i, ma (ma i) = i := by decide
  simp [mA, h1]

omit [DecidableEq H] [Fintype H] in
lemma mB_mB (x : H × Fin 6) : mB (mB x) = x := by
  have h1 : ∀ i, mb (mb i) = i := by decide
  simp [mB, h1]

omit [DecidableEq H] [Fintype H] in
lemma mA_ne_mB (x : H × Fin 6) : mA x ≠ mB x := by
  have h1 : ∀ i, ma i ≠ mb i := by decide
  intro h
  exact h1 _ (Prod.mk.inj h).2

/-- A rotation by two steps gives a symmetry without fixed slot. -/
lemma rot_pi (π : Equiv.Perm (Fin 3)) (fl : Bool) (d : Fin 6) (hd : d = 2 ∨ d = 4)
    (h : ∀ i, sa (i + d) = π (if fl then sb i else sa i) ∧
      sb (i + d) = π (if fl then sa i else sb i)) : fl = false ∧ ∀ x, π x ≠ x := by
  revert π fl d
  decide

/-- The data of a graph with two hexagons at each vertex. The matching `mA` consists of the edges
that lie on two hexagons. -/
structure Two (X : SimpleGraph V) (f : H × Fin 6 → V) (τ : H × Fin 6 → H × Fin 6) : Prop where
  fib : ∀ x y, f x = f y ↔ y = x ∨ y = τ x
  ne : ∀ x, τ x ≠ x
  surj : Function.Surjective f
  adj : ∀ u v, X.Adj u v ↔ ∃ x y, f x = u ∧ f y = v ∧ nb x y
  hA : ∀ x, τ (mA x) = mA (τ x)
  hB : ∀ x, ¬ nb (τ x) (τ (mB x))
  inj : ∀ h, Function.Injective fun i => f (h, i)
  tr : ∀ x y, ∃ φ : Equiv.Perm (H × Fin 6), (∀ x, τ (φ x) = φ (τ x)) ∧
    (∀ a b, nb a b ↔ nb (φ a) (φ b)) ∧ (φ x = y ∨ φ x = τ y)

namespace Two

variable {X : SimpleGraph V} {f : H × Fin 6 → V} {τ : H × Fin 6 → H × Fin 6}

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
lemma inv (T : Two X f τ) (x : H × Fin 6) : τ (τ x) = x := by
  have h1 : f (τ x) = f x := ((T.fib x (τ x)).2 (Or.inr rfl)).symm
  exact (((T.fib _ _).1 h1).resolve_left (T.ne x).symm).symm

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
lemma f_tau (T : Two X f τ) (x : H × Fin 6) : f (τ x) = f x :=
  ((T.fib x (τ x)).2 (Or.inr rfl)).symm

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
lemma map_mA (T : Two X f τ) (φ : Equiv.Perm (H × Fin 6)) (h1 : ∀ x, τ (φ x) = φ (τ x))
    (h2 : ∀ a b, nb a b ↔ nb (φ a) (φ b)) (x : H × Fin 6) : φ (mA x) = mA (φ x) := by
  have e1 : nb (φ x) (φ (mA x)) := (h2 _ _).1 ((nb_iff _ _).2 (Or.inl rfl))
  refine ((nb_iff _ _).1 e1).resolve_right fun e2 => ?_
  apply T.hB (φ x)
  rw [← e2, h1, h1, T.hA, ← h2]
  exact (nb_iff _ _).2 (Or.inl rfl)

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
lemma map_mB (T : Two X f τ) (φ : Equiv.Perm (H × Fin 6)) (h1 : ∀ x, τ (φ x) = φ (τ x))
    (h2 : ∀ a b, nb a b ↔ nb (φ a) (φ b)) (x : H × Fin 6) : φ (mB x) = mB (φ x) := by
  have e1 : nb (φ x) (φ (mB x)) := (h2 _ _).1 ((nb_iff _ _).2 (Or.inr rfl))
  refine ((nb_iff _ _).1 e1).resolve_left fun e2 => ?_
  rw [← T.map_mA φ h1 h2] at e2
  exact mA_ne_mB x (φ.injective e2).symm

omit [Fintype V] [DecidableEq V] in
/-- A symmetry that takes a vertex of a hexagon two steps further is a rotation. -/
lemma rot_of (T : Two X f τ) (φ : Equiv.Perm (H × Fin 6)) (h1 : ∀ x, τ (φ x) = φ (τ x))
    (h2 : ∀ a b, nb a b ↔ nb (φ a) (φ b)) (h : H) (i d : Fin 6) (hd : d = 2 ∨ d = 4)
    (he : i = 0 ∨ i = 2) (hφ : φ (h, i) = (h, i + d)) :
    ∃ g : Sym τ, g.σ h = h ∧ g.fl h = false ∧ ∀ x, g.π h x ≠ x := by
  obtain ⟨g, hg⟩ := exists_sym φ φ.injective h1 fun a b => (h2 a b).1
  have hA := T.map_mA φ h1 h2
  have hB := T.map_mB φ h1 h2
  have key : ∀ j, φ (h, j) = (h, j + d) := by
    have sA : ∀ j, φ (h, j) = (h, j + d) → φ (h, ma j) = (h, ma j + d) := by
      intro j hj
      have := hA (h, j)
      rw [hj] at this
      refine this.trans ?_
      have k : ∀ j d : Fin 6, (d = 2 ∨ d = 4) → ma (j + d) = ma j + d := by decide
      exact Prod.ext rfl (k j d hd)
    have sB : ∀ j, φ (h, j) = (h, j + d) → φ (h, mb j) = (h, mb j + d) := by
      intro j hj
      have := hB (h, j)
      rw [hj] at this
      refine this.trans ?_
      have k : ∀ j d : Fin 6, (d = 2 ∨ d = 4) → mb (j + d) = mb j + d := by decide
      exact Prod.ext rfl (k j d hd)
    have h0 : φ (h, 0) = (h, 0 + d) := by
      rcases he with rfl | rfl
      · exact hφ
      · exact sA _ (sB _ hφ)
    have h1 := sA _ h0
    have h2 := sB _ h1
    have h3 := sA _ h2
    have h4 := sB _ h3
    have h5 := sA _ h4
    intro j
    fin_cases j
    exacts [h0, h1, h2, h3, h4, h5]
  have hσ : g.σ h = h := by
    have := (hg (h, 0)).trans (key 0)
    exact congrArg Prod.fst this
  have hj : ∀ j, g.j h j = j + d := fun j => congrArg Prod.snd ((hg (h, j)).trans (key j))
  refine ⟨g, hσ, rot_pi (g.π h) (g.fl h) d hd fun j => ?_⟩
  rw [← hj]
  exact ⟨g.ha h j, g.hb h j⟩

omit [Fintype V] [DecidableEq V] in
lemma rot (T : Two X f τ) (h : H) :
    ∃ g : Sym τ, g.σ h = h ∧ g.fl h = false ∧ ∀ x, g.π h x ≠ x := by
  obtain ⟨φ, a1, a2, a3⟩ := T.tr (h, 0) (h, 2)
  rcases a3 with a3 | a3
  · exact T.rot_of φ a1 a2 h 0 2 (Or.inl rfl) (Or.inl rfl) a3
  obtain ⟨ψ, b1, b2, b3⟩ := T.tr (h, 0) (h, 4)
  rcases b3 with b3 | b3
  · exact T.rot_of ψ b1 b2 h 0 4 (Or.inr rfl) (Or.inl rfl) b3
  -- the quotient of the two symmetries
  have hs : ∀ x, φ.symm (τ x) = τ (φ.symm x) := fun x => by
    rw [Equiv.symm_apply_eq, ← a1, Equiv.apply_symm_apply]
  refine T.rot_of (φ.symm.trans ψ) (fun x => ?_) (fun a b => ?_) h 2 2 (Or.inl rfl) (Or.inr rfl) ?_
  · simp only [Equiv.trans_apply]; rw [b1, hs]
  · simp only [Equiv.trans_apply]; rw [← b2, a2 (φ.symm a), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have e1 : φ.symm (h, 2) = τ (h, 0) := by
      rw [Equiv.symm_apply_eq, ← a1, a3, T.inv]
    rw [Equiv.trans_apply, e1, ← b1, b3, T.inv]
    rfl

/-- The graph on the copies. -/
def up (T : Two X f τ) : SimpleGraph (H × Fin 6) where
  Adj x y := y = τ x ∨ nb x y
  symm := ⟨by
    rintro x y (rfl | h)
    · left; rw [T.inv]
    · right; exact nb_symm h⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact T.ne x h.symm
    · exact nb_ne h rfl⟩

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
lemma up_conn (T : Two X f τ) (hX : X.Connected) : T.up.Connected := by
  have h0 : ∀ x y, f x = f y → T.up.Reachable x y := by
    intro x y h
    rcases (T.fib _ _).1 h with rfl | h
    · exact Reachable.refl _
    · exact (show T.up.Adj x y from Or.inl h).reachable
  have key : ∀ u v, X.Walk u v → ∀ x y, f x = u → f y = v → T.up.Reachable x y := by
    intro u v p
    induction p with
    | nil => intro x y hx hy; exact h0 _ _ (hx.trans hy.symm)
    | cons hadj _ ih =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, hab⟩ := (T.adj _ _).1 hadj
      exact (h0 _ _ (hx.trans ha.symm)).trans
        ((show T.up.Adj a b from Or.inr hab).reachable.trans (ih b y hb hy))
  obtain ⟨v⟩ := hX.nonempty
  obtain ⟨x, _⟩ := T.surj v
  haveI : Nonempty (H × Fin 6) := ⟨x⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := hX.preconnected (f x) (f y)
  exact key _ _ p x y rfl rfl

omit [Fintype V] [DecidableEq V] in
lemma good (T : Two X f τ) (hX : X.Connected) : Good τ where
  inv := T.inv
  ne := T.ne
  conn := conn_of (T.up_conn hX) fun _ _ => Iff.rfl
  trans x y := by
    obtain ⟨φ, a1, a2, a3⟩ := T.tr x y
    obtain ⟨g, hg⟩ := exists_sym φ φ.injective a1 fun a b => (a2 a b).1
    exact ⟨g, by rw [hg]; exact a3⟩
  rot := T.rot
  hex := Or.inr fun h i => (congrArg Prod.fst (T.hA (h, i)) :)

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
lemma f_mate (T : Two X f τ) (c : H → Bool) (x : H × Fin 6) : f (mate c x) ≠ f x := by
  intro h
  have := T.inj x.1 (a₁ := (mate c x).2) (a₂ := x.2) h
  exact nb_ne (nb_mate c x) (Prod.ext rfl this.symm)

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
/-- The chosen edges in the original graph. -/
lemma exists_F (T : Two X f τ) (inv : ∀ x, τ (τ x) = x) (ne : ∀ x, τ x ≠ x) (c : H → Bool) :
    ∃ F : SimpleGraph V, F ≤ X ∧ (∀ u v, F.Adj u v ↔ ∃ x, f x = u ∧ f (mate c x) = v) ∧
      (∀ x, F.neighborSet (f x) = {f (mate c x), f (mate c (τ x))}) ∧
      ∀ x y, (fac inv ne c).Reachable x y → F.Reachable (f x) (f y) := by
  have hfm := T.f_mate c
  let F : SimpleGraph V :=
    { Adj := fun u v => ∃ x, f x = u ∧ f (mate c x) = v
      symm := ⟨by rintro u v ⟨x, h1, h2⟩; exact ⟨mate c x, h2, by rw [mate_mate]; exact h1⟩⟩
      loopless := ⟨by rintro u ⟨x, h1, h2⟩; exact hfm x (h2.trans h1.symm)⟩ }
  have hle : F ≤ X := by
    rintro u v ⟨x, h1, h2⟩
    exact (T.adj u v).2 ⟨x, _, h1, h2, nb_mate c x⟩
  have hns : ∀ x, F.neighborSet (f x) = {f (mate c x), f (mate c (τ x))} := by
    intro x
    ext v
    constructor
    · rintro ⟨y, h1, h2⟩
      rcases (T.fib _ _).1 h1.symm with rfl | rfl
      · exact Or.inl h2.symm
      · exact Or.inr h2.symm
    · rintro (h | h)
      · exact ⟨x, rfl, h.symm⟩
      · exact ⟨τ x, T.f_tau x, h.symm⟩
  have hreach : ∀ x y, (fac inv ne c).Reachable x y → F.Reachable (f x) (f y) := by
    rintro x y ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      refine Reachable.trans ?_ ih
      rcases hab with rfl | rfl
      · rw [T.f_tau]
      · exact (show F.Adj (f a) (f (mate c a)) from ⟨a, rfl, rfl⟩).reachable
  exact ⟨F, hle, fun _ _ => Iff.rfl, hns, hreach⟩

omit [DecidableEq H] [Fintype H] [Fintype V] [DecidableEq V] in
/-- An edge chosen twice is a component of its own. -/
lemma pair (T : Two X f τ) {c : H → Bool} {F : SimpleGraph V}
    (hFadj : ∀ u v, F.Adj u v ↔ ∃ x, f x = u ∧ f (mate c x) = v)
    (hns : ∀ x, F.neighborSet (f x) = {f (mate c x), f (mate c (τ x))}) (x : H × Fin 6)
    (hx : f (mate c x) = f (mate c (τ x))) (z : V) (hz : F.Reachable (f x) z) :
    z = f x ∨ z = f (mate c x) := by
  obtain ⟨p⟩ := hz
  have hτm : mate c (τ x) = τ (mate c x) := by
    refine ((T.fib _ _).1 hx).resolve_left fun h => T.ne x ?_
    have := congrArg (mate c) h
    rwa [mate_mate, mate_mate] at this
  have hn1 : ∀ z, F.Adj (f x) z → z = f (mate c x) := by
    intro z hz
    have : z ∈ F.neighborSet (f x) := hz
    rw [hns, ← hx] at this
    simpa using this
  have hn2 : ∀ z, F.Adj (f (mate c x)) z → z = f x := by
    intro z hz
    have : z ∈ F.neighborSet (f (mate c x)) := hz
    rw [hns, ← hτm, mate_mate, mate_mate, T.f_tau] at this
    simpa using this
  have key : ∀ a b, F.Walk a b → (a = f x ∨ a = f (mate c x)) → (b = f x ∨ b = f (mate c x)) := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hn1 _ hab))
      · exact ih (Or.inl (hn2 _ hab))
  exact key _ _ p (Or.inl rfl)

/-- If the copies are connected by the chosen edges and the links, there is a Hamilton cycle. -/
theorem cycle_of (T : Two X f τ) (hX : X.Connected) (inv : ∀ x, τ (τ x) = x)
    (ne : ∀ x, τ x ≠ x) (c : H → Bool) (hall : ∀ x y, (fac inv ne c).Reachable x y) :
    ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  classical
  obtain ⟨F, hle, hFadj, hns, hreach⟩ := T.exists_F inv ne c
  have hF : ∀ u v, F.Reachable u v := by
    intro u v
    obtain ⟨x, rfl⟩ := T.surj u
    obtain ⟨y, rfl⟩ := T.surj v
    exact hreach _ _ (hall x y)
  have hdg : ∀ x, f (mate c x) ≠ f (mate c (τ x)) := by
    intro x hx
    have h2 : ∀ w, w ∈ ({f x, f (mate c x)} : Finset V) := by
      intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact T.pair hFadj hns x hx w (hF _ _)
    have h1 : Fintype.card (Fin 6) ≤ ({f x, f (mate c x)} : Finset V).card :=
      Finset.card_le_card_of_injOn (s := Finset.univ) (fun i => f (x.1, i)) (fun i _ => h2 _)
        (T.inj x.1).injOn
    have h3 := Finset.card_le_two (a := f x) (b := f (mate c x))
    rw [Fintype.card_fin] at h1
    omega
  have hcyc : F.IsCycles := by
    intro v _
    obtain ⟨x, rfl⟩ := T.surj v
    rw [hns, Set.ncard_pair (hdg x)]
  obtain ⟨v₀⟩ := hX.nonempty
  refine ⟨v₀, ham_cycle hle hcyc (fun v => ?_) v₀ (hF v₀)⟩
  obtain ⟨x, rfl⟩ := T.surj v
  exact ⟨_, (hFadj _ _).2 ⟨x, rfl, rfl⟩⟩

/-- If the graph on the copies is not bipartite, there is a Hamilton cycle. -/
theorem cycle (T : Two X f τ) (hX : X.Connected) (hb : ¬ T.up.IsBipartite) :
    ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨c, hc⟩ := core_factor_one T.up (T.up_conn hX) (T.good hX) (fun _ _ => Iff.rfl) hb
  exact T.cycle_of hX _ _ c hc

theorem path (T : Two X f τ) (hX : X.Connected) : ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨c, hc⟩ := core_factor T.up (T.up_conn hX) (T.good hX) fun _ _ => Iff.rfl
  set A := fac (T.good hX).inv (T.good hX).ne c with hAdef
  have hfm := T.f_mate c
  obtain ⟨F, hle, hFadj, hns, hreach⟩ := T.exists_F (T.good hX).inv (T.good hX).ne c
  have h3 : ∀ u v w, F.Reachable u v ∨ F.Reachable u w ∨ F.Reachable v w := by
    intro u v w
    obtain ⟨x, rfl⟩ := T.surj u
    obtain ⟨y, rfl⟩ := T.surj v
    obtain ⟨z, rfl⟩ := T.surj w
    rcases hc x y z with h | h | h
    exacts [Or.inl (hreach _ _ h), Or.inr (Or.inl (hreach _ _ h)),
      Or.inr (Or.inr (hreach _ _ h))]
  have hnn : ∀ v, (F.neighborSet v).Nonempty := by
    intro v
    obtain ⟨x, rfl⟩ := T.surj v
    exact ⟨_, (hFadj _ _).2 ⟨x, rfl, rfl⟩⟩
  by_cases hdg : ∀ x, f (mate c x) ≠ f (mate c (τ x))
  · -- the chosen edges form a 2-factor
    have hcyc : F.IsCycles := by
      intro v _
      obtain ⟨x, rfl⟩ := T.surj v
      rw [hns, Set.ncard_pair (hdg x)]
    obtain ⟨v₀⟩ := hX.nonempty
    by_cases hall : ∀ w, F.Reachable v₀ w
    · obtain ⟨p, hp⟩ := ham_cycle hle hcyc hnn v₀ hall
      refine ⟨_, _, p.tail, fun z => ?_⟩
      obtain ⟨p1, p2⟩ := tail_support hp.isCycle
      exact List.count_eq_one_of_mem p1 ((p2 z).2 (hp.mem_support z))
    · push Not at hall
      obtain ⟨w, hw⟩ := hall
      exact ham_path hle hcyc hnn hw (fun x => (h3 v₀ w x).resolve_left hw) hX
  · -- one chosen edge is doubled, the others form one cycle
    push Not at hdg
    obtain ⟨x, hx⟩ := hdg
    have hpair := T.pair hFadj hns
    set u := f x with hu
    set u' := f (mate c x) with hu'
    have huu : u' ≠ u := hfm x
    -- a neighbour of `u` on the cycle
    obtain ⟨y, hy, hyu, hyu'⟩ : ∃ y, X.Adj u y ∧ y ≠ u ∧ y ≠ u' := by
      have h1 : ∃ z, nb x z ∧ z ≠ mate c x := by
        by_cases h : mA x = mate c x
        · exact ⟨mB x, (nb_iff _ _).2 (Or.inr rfl), fun h' => mA_ne_mB x (h.trans h'.symm)⟩
        · exact ⟨mA x, (nb_iff _ _).2 (Or.inl rfl), h⟩
      obtain ⟨z, hz, hz'⟩ := h1
      have hadj : X.Adj u (f z) := (T.adj _ _).2 ⟨x, z, rfl, rfl, hz⟩
      refine ⟨f z, hadj, hadj.ne.symm, fun h => hz' ?_⟩
      have hz1 : z = (x.1, z.2) := Prod.ext hz.1.symm rfl
      have := T.inj x.1 (a₁ := z.2) (a₂ := (mate c x).2) (by show f (x.1, z.2) = _; rw [← hz1]; exact h)
      exact hz1.trans (Prod.ext rfl this)
    have hrest : ∀ z, z ≠ u → z ≠ u' → F.Reachable y z := by
      intro z hz hz'
      rcases h3 u y z with h | h | h
      · rcases hpair x hx y h with h | h
        exacts [absurd h hyu, absurd h hyu']
      · rcases hpair x hx z h with h | h
        exacts [absurd h hz, absurd h hz']
      · exact h
    -- there is no second doubled edge
    have hdg : ∀ z, f z ≠ u → f z ≠ u' → f (mate c z) ≠ f (mate c (τ z)) := by
      intro z hz hz' hd
      have hall : ∀ w, w ∈ ({u, u', f z, f (mate c z)} : Finset V) := by
        intro w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : w = u
        · exact Or.inl h1
        by_cases h2 : w = u'
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (hpair z hd w (((hrest _ hz hz').symm).trans (hrest w h1 h2))))
      have h1 : Fintype.card (Fin 6) ≤ ({u, u', f z, f (mate c z)} : Finset V).card :=
        Finset.card_le_card_of_injOn (s := Finset.univ) (fun i => f (x.1, i)) (fun i _ => hall _)
          (T.inj x.1).injOn
      have h2 := Finset.card_le_four (a := u) (b := u') (c := f z) (d := f (mate c z))
      rw [Fintype.card_fin] at h1
      omega
    have hcl : ∀ z w, F.Adj z w → (w = u ∨ w = u') → (z = u ∨ z = u') := by
      intro z w hzw hw
      apply hpair x hx
      have hw' : F.Reachable u w := by
        rcases hw with rfl | rfl
        · exact Reachable.refl _
        · exact (show F.Adj u u' from (hFadj _ _).2 ⟨x, rfl, rfl⟩).reachable
      exact hw'.trans hzw.symm.reachable
    let F0 : SimpleGraph V :=
      { Adj := fun a b => F.Adj a b ∧ ¬ (a = u ∨ a = u') ∧ ¬ (b = u ∨ b = u')
        symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun a h => F.loopless.irrefl a h.1⟩ }
    have hF0 : ∀ z, ¬ (z = u ∨ z = u') → F0.neighborSet z = F.neighborSet z := by
      intro z hz
      ext w
      exact ⟨fun h => h.1, fun h => ⟨h, hz, fun h' => hz (hcl z w h h')⟩⟩
    have hle0 : F0 ≤ X := fun a b h => hle h.1
    have hcyc0 : F0.IsCycles := by
      rintro z ⟨w, hw⟩
      rw [hF0 z hw.2.1]
      obtain ⟨z, rfl⟩ := T.surj z
      have h1 := hw.2.1
      push Not at h1
      rw [hns, Set.ncard_pair (hdg z h1.1 h1.2)]
    have hyn : ¬ (y = u ∨ y = u') := by push Not; exact ⟨hyu, hyu'⟩
    have hreach0 : ∀ a b, F.Walk a b → ¬ (a = u ∨ a = u') → F0.Reachable a b := by
      intro a b p
      induction p with
      | nil => intro _; exact Reachable.refl _
      | @cons a b _ hab _ ih =>
        intro ha
        have hb : ¬ (b = u ∨ b = u') := fun h => ha (hcl _ _ hab h)
        exact (show F0.Adj a b from ⟨hab, ha, hb⟩).reachable.trans (ih hb)
    have hreach1 : ∀ a b, F0.Walk a b → ¬ (a = u ∨ a = u') → ¬ (b = u ∨ b = u') := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hab _ ih => intro _; exact ih hab.2.2
    obtain ⟨p, hp, hps⟩ := comp_cycle hle0 hcyc0 (v := y) (by rw [hF0 y hyn]; exact hnn y)
    obtain ⟨p1, p2⟩ := tail_support hp
    have hu'u : X.Adj u' u := hle (show F.Adj u' u from (show F.Adj u u' from (hFadj _ _).2 ⟨x, rfl, rfl⟩).symm)
    refine ⟨_, _, Walk.cons hu'u (Walk.cons hy p.tail.reverse), fun z => ?_⟩
    have hz1 : ∀ z, z ∈ p.tail.support ↔ ¬ (z = u ∨ z = u') := by
      intro z
      rw [p2, hps]
      constructor
      · rintro ⟨q⟩; exact hreach1 _ _ q hyn
      · intro h
        push Not at h
        obtain ⟨q⟩ := hrest z h.1 h.2
        exact hreach0 _ _ q hyn
    rw [Walk.support_cons, Walk.support_cons, Walk.support_reverse]
    apply List.count_eq_one_of_mem
    · simp only [List.nodup_cons, List.mem_cons, List.mem_reverse, List.nodup_reverse, hz1, not_or,
        not_not]
      exact ⟨by simp [huu], by simp, p1⟩
    · simp only [List.mem_cons, List.mem_reverse, hz1]
      tauto

end Two

end Girth6
