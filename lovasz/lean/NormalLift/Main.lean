import NormalLift.Switch
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! **Lifting through a normal subgroup of odd order.** Let `(ab)³ = 1`. A Hamilton cycle of the
Cayley graph of `G ⧸ N` can be lifted to one of `G` when its untouched hexagons connect the lifted
cycles. -/

open TheoremD SimpleGraph

namespace NormalLift

universe u
variable {G : Type u} [Group G] {a b c : G}

section Colouring
variable [Finite G] (I : Invs a b c) {col : G → G} (hv : Valid a b c col) (N : Subgroup G)
  (hinv : ∀ n ∈ N, ∀ g, col (n * g) = col g)
include hinv

omit [Finite G] in
lemma reach_mul {n : G} (hn : n ∈ N) {g h : G} (hgh : (fac a b c col).Reachable g h) :
    (fac a b c col).Reachable (n * g) (n * h) := by
  refine hgh.map ⟨fun g => n * g, ?_⟩
  rintro g h ⟨s, hs, rfl, h1, h2, h3, h4⟩
  exact ⟨s, hs, by rw [mul_assoc], by rwa [hinv n hn], fun h => h2 (mul_left_cancel h), h3,
    by
    rw [hinv n hn]; exact h4⟩

/-- Multiplication by an element of `N` permutes the cycles. -/
noncomputable def act (n : N) : Pt a b c col ≃ Pt a b c col where
  toFun := ConnectedComponent.lift (fun g => pt a b c col (n * g))
    fun _ _ p _ => pt_eq.2 (reach_mul N hinv n.2 p.reachable)
  invFun := ConnectedComponent.lift (fun g => pt a b c col ((n : G)⁻¹ * g))
    fun _ _ p _ => pt_eq.2 (reach_mul N hinv (N.inv_mem n.2) p.reachable)
  left_inv p := by
    induction p using ConnectedComponent.ind with | _ g => ?_
    simp only [ConnectedComponent.lift_mk, inv_mul_cancel_left]
  right_inv p := by
    induction p using ConnectedComponent.ind with | _ g => ?_
    simp only [ConnectedComponent.lift_mk, mul_inv_cancel_left]

omit [Finite G] in
lemma act_pt (n : N) (g : G) : act N hinv n (pt a b c col g) = pt a b c col (n * g) := rfl

variable (htr : ∀ g, ∃ n ∈ N, (fac a b c col).Reachable n g)
include htr

/-- **Counting the lifted cycles.** Their number divides the order of `N`. So if `N` has prime order,
the cycle lifts to a Hamilton cycle or falls apart into `|N|` cycles. -/
theorem card_cycles_dvd : Nat.card (Pt a b c col) ∣ Nat.card N := by
  classical
  have := Fintype.ofFinite G
  have : Fintype N := Fintype.ofFinite _
  let R : Setoid N := Setoid.ker fun n : N => pt a b c col n
  have : Fintype (Quotient R) := Fintype.ofFinite _
  obtain ⟨m, hm, -⟩ := class_size R fun p q => by
    refine ⟨Equiv.mulLeft (q * p⁻¹), fun x y h => ?_, by simp⟩
    have h : pt a b c col x = pt a b c col y := h
    change pt a b c col ((q * p⁻¹ : N) * x : N) = pt a b c col ((q * p⁻¹ : N) * y : N)
    rw [Subgroup.coe_mul _ _ x, Subgroup.coe_mul _ _ y]
    exact pt_eq.2 (reach_mul N hinv (q * p⁻¹).2 (pt_eq.1 h))
  have he : Nat.card (Quotient R) = Nat.card (Pt a b c col) := by
    refine Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ fun p => ?_)
    induction p using ConnectedComponent.ind with | _ g => ?_
    obtain ⟨n, hn, h⟩ := htr g
    exact ⟨⟨n, hn⟩, pt_eq.2 h⟩
  rw [← he, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨m, hm⟩

include I hv in
/-- **The lifting theorem for 2-factors.** `N` has odd order and permutes the cycles of an invariant
2-factor transitively, and the alternating hexagons that meet three cycles connect the cycles. Then
some of these hexagons can be switched so that a single cycle remains. The `c`-edges in use stay the
same. -/
theorem exists_connected (hbr : a * b * a = b * a * b) (hodd : Odd (Nat.card N))
    (hconn : ∀ R : Setoid (Pt a b c col), (∀ o u e, Alt a b col o u e →
      pt a b c col e ≠ pt a b c col (e * o) → pt a b c col e ≠ pt a b c col (e * u * o) →
      pt a b c col (e * o) ≠ pt a b c col (e * u * o) →
      R (pt a b c col e) (pt a b c col (e * o)) ∧ R (pt a b c col e) (pt a b c col (e * u * o))) →
      ∀ p q, R p q) :
    ∃ col', Valid a b c col' ∧ (∀ g, col' g = c ↔ col g = c) ∧
      ∀ g h, (fac a b c col').Reachable g h := by
  classical
  have := Fintype.ofFinite G
  have : Fintype (Pt a b c col) := Fintype.ofFinite _
  let D : G × G × G → Prop := fun i => Alt a b col i.2.1 i.2.2 i.1 ∧
    pt a b c col i.1 ≠ pt a b c col (i.1 * i.2.1) ∧
    pt a b c col i.1 ≠ pt a b c col (i.1 * i.2.2 * i.2.1) ∧
    pt a b c col (i.1 * i.2.1) ≠ pt a b c col (i.1 * i.2.2 * i.2.1)
  have hD : ∀ n ∈ N, ∀ i : G × G × G, D i ↔ D (n * i.1, i.2) := by
    intro n hn i
    have hp : ∀ g h, pt a b c col g = pt a b c col h ↔
        pt a b c col (n * g) = pt a b c col (n * h) := fun g h =>
      ((act N hinv ⟨n, hn⟩).injective.eq_iff (a := pt a b c col g) (b := pt a b c col h)).symm
    have hA : Alt a b col i.2.1 i.2.2 i.1 ↔ Alt a b col i.2.1 i.2.2 (n * i.1) := by
      have hh : ∀ g, g ∈ hexa i.2.1 i.2.2 i.1 ↔ n * g ∈ hexa i.2.1 i.2.2 (n * i.1) := by
        intro g
        simp only [mem_hexa, mul_assoc, mul_right_inj]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun g hg => ?_⟩
        have h3 := h2 (n⁻¹ * g) ((hh _).2 (by rwa [mul_inv_cancel_left]))
        rwa [hinv _ (N.inv_mem hn)] at h3
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun g hg => by rw [← hinv n hn]; exact h2 _ ((hh g).1 hg)⟩
    simp only [D, hA, mul_assoc, ne_eq, hp i.1, hp (i.1 * i.2.1)]
  have H : TSys (fun i : Subtype D => pt a b c col i.1.1)
      (fun i => pt a b c col (i.1.1 * i.1.2.1))
      (fun i => pt a b c col (i.1.1 * i.1.2.2 * i.1.2.1)) := by
    refine ⟨fun i => i.2.2.1, fun i => i.2.2.2.1, fun i => i.2.2.2.2, fun p q => ?_,
      fun R hR => hconn R fun o u e h1 h2 h3 h4 => hR ⟨(e, o, u), h1, h2, h3, h4⟩⟩
    induction p using ConnectedComponent.ind with | _ g => ?_
    induction q using ConnectedComponent.ind with | _ h => ?_
    obtain ⟨m, hm, h1⟩ := htr g
    obtain ⟨n, hn, h2⟩ := htr h
    have hnm : n * m⁻¹ ∈ N := N.mul_mem hn (N.inv_mem hm)
    refine ⟨((Equiv.mulLeft (n * m⁻¹)).prodCongr (Equiv.refl (G × G))).subtypeEquiv (hD _ hnm),
      act N hinv ⟨n * m⁻¹, hnm⟩, fun i => rfl, fun i => ?_, fun i => ?_, ?_⟩
    · exact congrArg _ (mul_assoc (n * m⁻¹) i.1.1 i.1.2.1)
    · show pt a b c col (n * m⁻¹ * i.1.1 * i.1.2.2 * i.1.2.1) =
        pt a b c col (n * m⁻¹ * (i.1.1 * i.1.2.2 * i.1.2.1))
      simp only [mul_assoc]
    · have h3 : pt a b c col g = pt a b c col m := (pt_eq.2 h1).symm
      change act N hinv ⟨n * m⁻¹, hnm⟩ (pt a b c col g) = pt a b c col h
      rw [h3, act_pt, inv_mul_cancel_right]
      exact pt_eq.2 h2
  have hP : Odd (Fintype.card (Pt a b c col)) := by
    have := card_cycles_dvd N hinv htr
    rw [Nat.card_eq_fintype_card (α := Pt a b c col)] at this
    exact hodd.of_dvd_nat this
  obtain ⟨S, hS⟩ := H.exists_tree _ rfl hP
  exact switch_tree I hbr hv (fun i : Subtype D => i.1.1) (fun i => i.1.2.1) (fun i => i.1.2.2)
    (fun i => i.2.1) S hS

end Colouring

/-! ### Hamilton cycles of the quotient -/

/-- The edges of the Cayley graph of `G` that lie above the walk `w` in the Cayley graph of `G ⧸ N`. -/
def lifted (S : Set G) (N : Subgroup G) [N.Normal] {x y : G ⧸ N}
    (w : (mulCayley ((QuotientGroup.mk' N) '' S)).Walk x y) : SimpleGraph G where
  Adj g h := (mulCayley S).Adj g h ∧ s((g : G ⧸ N), (h : G ⧸ N)) ∈ w.edges
  symm := ⟨fun g h ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun g h => h.1.ne rfl⟩

/-- The hexagon through `g`: the coset `g⟨a, b⟩`. -/
def hexagon (a b g : G) : Set G := {g, g * a, g * b, g * a * b, g * b * a, g * a * b * a}

/-- The hexagon through `g` alternates between edges of `L` and other edges. -/
def Alternates (L : SimpleGraph G) (a b g : G) : Prop :=
  (∀ h ∈ hexagon a b g, L.Adj h (h * a) ∧ ¬ L.Adj h (h * b)) ∨
    ∀ h ∈ hexagon a b g, L.Adj h (h * b) ∧ ¬ L.Adj h (h * a)

/-- Neighbours in a Cayley graph of involutions. -/
lemma adj_letter {Q : Type*} [Group Q] {T : Set Q} (hT : ∀ t ∈ T, t * t = 1) {u v : Q}
    (h : (mulCayley T).Adj u v) : ∃ t ∈ T, v = u * t := by
  rw [mulCayley_adj] at h
  rcases h.2 with h | h
  · exact ⟨_, h, by simp⟩
  · refine ⟨_, h, ?_⟩
    have := inv_eq_of_mul_eq_one_left (hT _ h)
    rw [← this]; simp

/-- The edges above a Hamilton cycle of the quotient form a 2-factor that `N` permutes. -/
lemma exists_colouring [Fintype G] (I : Invs a b c) (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)] (hab : (a : G ⧸ N) ≠ b) (hac : (a : G ⧸ N) ≠ c) (hbc : (b : G ⧸ N) ≠ c)
    {x : G ⧸ N} (w : (mulCayley ((QuotientGroup.mk' N) '' {a, b, c})).Walk x x)
    (hw : w.IsHamiltonianCycle) : ∃ col, Valid a b c col ∧ (∀ n ∈ N, ∀ g, col (n * g) = col g) ∧
      lifted {a, b, c} N w = fac a b c col ∧ ∀ g, ∃ n ∈ N, (fac a b c col).Reachable n g := by
  classical
  let E : G → G → Prop := fun g s => s((g : G ⧸ N), ((g * s : G) : G ⧸ N)) ∈ w.edges
  have hEN : ∀ n ∈ N, ∀ g s, E (n * g) s ↔ E g s := by
    intro n hn g s
    have h1 : ((n * g : G) : G ⧸ N) = g := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul]
    simp only [E, QuotientGroup.mk_mul _ (n * g), h1, QuotientGroup.mk_mul _ g]
  have hEs : ∀ g s, s * s = 1 → (E (g * s) s ↔ E g s) := by
    intro g s hs
    simp only [E, mul_assoc, hs, mul_one]
    rw [Sym2.eq_swap]
  have hT : ∀ t ∈ (QuotientGroup.mk' N) '' {a, b, c}, t * t = 1 := by
    rintro _ ⟨s, hs, rfl⟩
    have : s * s = 1 := by rcases hs with rfl | rfl | rfl; exacts [I.a2, I.b2, I.c2]
    rw [← map_mul, this, map_one]
  -- two of the three edges are used at each vertex
  have hinj : ∀ (g : G) {s t : G}, (s : G ⧸ N) ≠ t → ((g * s : G) : G ⧸ N) ≠ ((g * t : G) : G ⧸ N) :=
    fun g s t h h' => h (by rwa [QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_right_inj] at h')
  have hcount : ∀ g, (E g b ∧ E g c ∧ ¬ E g a) ∨ (E g a ∧ E g c ∧ ¬ E g b) ∨
      (E g a ∧ E g b ∧ ¬ E g c) := by
    intro g
    have h1 := hw.isCycle.ncard_neighborSet_toSubgraph_eq_two (hw.mem_support (g : G ⧸ N))
    have hmem : ∀ v, v ∈ w.toSubgraph.neighborSet (g : G ⧸ N) ↔ s((g : G ⧸ N), v) ∈ w.edges :=
      fun v => by rw [Subgraph.mem_neighborSet, ← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
    have hsub : ∀ v ∈ w.toSubgraph.neighborSet (g : G ⧸ N),
        v = (g * a : G) ∨ v = (g * b : G) ∨ v = (g * c : G) := by
      intro v hv
      obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := adj_letter hT (w.toSubgraph.adj_sub hv)
      rcases hs with rfl | rfl | rfl <;> simp
    have hfin : (w.toSubgraph.neighborSet (g : G ⧸ N)).Finite := Set.toFinite _
    have hone : ∀ v, (∀ v' ∈ w.toSubgraph.neighborSet (g : G ⧸ N), v' = v) → False := by
      intro v hv
      have := Set.ncard_le_ncard (t := {v}) hv (Set.finite_singleton v)
      rw [h1, Set.ncard_singleton] at this
      omega
    have hall : ¬ (E g a ∧ E g b ∧ E g c) := by
      rintro ⟨h2, h3, h4⟩
      have h5 : ({((g * a : G) : G ⧸ N), ((g * b : G) : G ⧸ N), ((g * c : G) : G ⧸ N)} :
          Set (G ⧸ N)) ⊆ w.toSubgraph.neighborSet (g : G ⧸ N) := by
        rintro v (rfl | rfl | rfl)
        exacts [(hmem _).2 h2, (hmem _).2 h3, (hmem _).2 h4]
      have h6 := Set.ncard_le_ncard h5 hfin
      rw [h1, Set.ncard_eq_three.2 ⟨_, _, _, hinj g hab, hinj g hac, hinj g hbc, rfl⟩] at h6
      omega
    have hab' : E g a ∨ E g b := by
      by_contra h
      push Not at h
      refine hone (g * c : G) fun v hv => ?_
      rcases hsub v hv with rfl | rfl | rfl
      exacts [absurd ((hmem _).1 hv) h.1, absurd ((hmem _).1 hv) h.2, rfl]
    have hac' : E g a ∨ E g c := by
      by_contra h
      push Not at h
      refine hone (g * b : G) fun v hv => ?_
      rcases hsub v hv with rfl | rfl | rfl
      exacts [absurd ((hmem _).1 hv) h.1, rfl, absurd ((hmem _).1 hv) h.2]
    have hbc' : E g b ∨ E g c := by
      by_contra h
      push Not at h
      refine hone (g * a : G) fun v hv => ?_
      rcases hsub v hv with rfl | rfl | rfl
      exacts [rfl, absurd ((hmem _).1 hv) h.1, absurd ((hmem _).1 hv) h.2]
    tauto
  let col : G → G := fun g => if ¬ E g a then a else if ¬ E g b then b else c
  have hcol : ∀ g, (col g = a ∨ col g = b ∨ col g = c) ∧
      ∀ s, (s = a ∨ s = b ∨ s = c) → (s ≠ col g ↔ E g s) := by
    intro g
    rcases hcount g with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have : col g = a := by simp [col, h3]
      rw [this]
      refine ⟨by simp, ?_⟩
      rintro s (rfl | rfl | rfl)
      exacts [by simp [h3], by simp [h1, I.ab.symm], by simp [h2, I.ac.symm]]
    · have : col g = b := by simp [col, h1, h3]
      rw [this]
      refine ⟨by simp, ?_⟩
      rintro s (rfl | rfl | rfl)
      exacts [by simp [h1, I.ab], by simp [h3], by simp [h2, I.bc.symm]]
    · have : col g = c := by simp [col, h1, h2]
      rw [this]
      refine ⟨by simp, ?_⟩
      rintro s (rfl | rfl | rfl)
      exacts [by simp [h1, I.ac], by simp [h2, I.bc], by simp [h3]]
  have sq : ∀ s, (s = a ∨ s = b ∨ s = c) → s * s = 1 := by
    rintro s (rfl | rfl | rfl); exacts [I.a2, I.b2, I.c2]
  have hv : Valid a b c col := by
    intro g
    refine ⟨(hcol g).1, ?_⟩
    by_contra hne
    have h1 := ((hcol (g * col g)).2 _ (hcol g).1).1 (Ne.symm hne)
    rw [hEs _ _ (sq _ (hcol g).1)] at h1
    exact ((hcol g).2 _ (hcol g).1).2 h1 rfl
  have hinv : ∀ n ∈ N, ∀ g, col (n * g) = col g := by
    intro n hn g
    simp only [col, hEN n hn]
  have hL : lifted {a, b, c} N w = fac a b c col := by
    ext g h
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs, rfl⟩ := adj_letter (fun t ht => sq t ht) h1
      exact I.adj hv hs g (((hcol g).2 s hs).2 h2)
    · intro h1
      obtain ⟨s, hs, rfl, h2, -⟩ := Invs.adj_iff h1
      refine ⟨?_, ((hcol g).2 s hs).1 h2⟩
      rw [mulCayley_adj]
      exact ⟨h1.ne, Or.inl (by simpa using hs)⟩
  have hstep : ∀ u v : G ⧸ N, w.toSubgraph.spanningCoe.Reachable u v → ∀ g : G, (g : G ⧸ N) = u →
      ∃ h : G, (h : G ⧸ N) = v ∧ (fac a b c col).Reachable g h := by
    rintro u v ⟨q⟩
    induction q with
    | nil => exact fun g hg => ⟨g, hg, .rfl⟩
    | @cons u v' v hadj _ ih =>
      rintro g rfl
      have h1 : s((g : G ⧸ N), v') ∈ w.edges := by
        rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]; exact hadj
      have h2 : ∃ s, (s = a ∨ s = b ∨ s = c) ∧ v' = ((g * s : G) : G ⧸ N) := by
        obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := adj_letter hT (w.toSubgraph.adj_sub hadj)
        exact ⟨s, hs, h2⟩
      obtain ⟨s, hs, rfl⟩ := h2
      obtain ⟨h, hh, hr⟩ := ih (g * s) rfl
      exact ⟨h, hh, (I.adj hv hs g (((hcol g).2 s hs).2 h1)).reachable.trans hr⟩
  have htr : ∀ g, ∃ n ∈ N, (fac a b c col).Reachable n g := by
    intro g
    have h1 : w.toSubgraph.spanningCoe.Reachable (g : G ⧸ N) ((1 : G) : G ⧸ N) := by
      have h2 := w.toSubgraph_connected.preconnected ⟨(g : G ⧸ N), by
        rw [Walk.mem_verts_toSubgraph]; exact hw.mem_support _⟩ ⟨((1 : G) : G ⧸ N), by
        rw [Walk.mem_verts_toSubgraph]; exact hw.mem_support _⟩
      exact h2.map ⟨Subtype.val, fun {u v} h => h⟩
    obtain ⟨n, hn, h2⟩ := hstep _ _ h1 g rfl
    exact ⟨n, (QuotientGroup.eq_one_iff n).1 hn, h2.symm⟩
  exact ⟨col, hv, hinv, hL, htr⟩

/-- The three cycles at an alternating hexagon. -/
lemma alternating (I : Invs a b c) (hbr : a * b * a = b * a * b) {col : G → G}
    (hv : Valid a b c col) {e : G} (he : Alternates (fac a b c col) a b e)
    (h3 : (pt a b c col '' hexagon a b e).ncard = 3) :
    ∃ o u, Alt a b col o u e ∧ pt a b c col e ≠ pt a b c col (e * o) ∧
      pt a b c col e ≠ pt a b c col (e * u * o) ∧
      pt a b c col (e * o) ≠ pt a b c col (e * u * o) ∧ pt a b c col '' hexagon a b e =
        {pt a b c col e, pt a b c col (e * o), pt a b c col (e * u * o)} := by
  have hhex : ∀ o u, Two a b o u → ∀ g, hexa o u g = hexagon a b g := by
    have e : ∀ g, g * b * a * b = g * a * b * a := fun g => by
      simpa only [mul_assoc] using (congrArg (g * ·) hbr).symm
    rintro o u (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) g
    · ext h; simp only [mem_hexa, hexagon, Set.mem_insert_iff, Set.mem_singleton_iff, e]; tauto
    · ext h; simp only [mem_hexa, hexagon, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hstep' : ∀ g s, (s = a ∨ s = b ∨ s = c) → ((fac a b c col).Adj g (g * s) ↔ s ≠ col g) :=
    fun g s hs => ⟨fun h1 h2 => by
      obtain ⟨t, -, h3, h4, -⟩ := Invs.adj_iff h1
      exact h4 (by rw [← mul_left_cancel h3]; exact h2), fun h1 => I.adj hv hs g h1⟩
  obtain ⟨o, u, hA⟩ : ∃ o u, Alt a b col o u e := by
    rcases he with he | he
    · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, fun g hg => ?_⟩
      have := (he g (by rwa [← hhex b a (Or.inr ⟨rfl, rfl⟩)])).2
      rw [hstep' g b (by simp)] at this
      exact (not_not.1 this).symm
    · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, fun g hg => ?_⟩
      have := (he g (by rwa [← hhex a b (Or.inl ⟨rfl, rfl⟩)])).2
      rw [hstep' g a (by simp)] at this
      exact (not_not.1 this).symm
  obtain ⟨-, uu, -, nou, -, -⟩ := Two.facts I hbr hA.two
  have hu : u = a ∨ u = b ∨ u = c := by rcases hA.two with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hpu : ∀ g ∈ hexa o u e, pt a b c col (g * u) = pt a b c col g := fun g hg =>
    pt_step I hv hu (by rw [hA.col g hg]; exact nou.symm)
  have p1 : pt a b c col (e * u) = pt a b c col e := hpu _ (mem_hexa.2 (by simp))
  have p2 : pt a b c col (e * o * u) = pt a b c col (e * o) := hpu _ (mem_hexa.2 (by simp))
  have p3 : pt a b c col (e * u * o * u) = pt a b c col (e * u * o) :=
    hpu _ (mem_hexa.2 (by simp))
  have himg : pt a b c col '' hexagon a b e =
      {pt a b c col e, pt a b c col (e * o), pt a b c col (e * u * o)} := by
    rw [← hhex o u hA.two]
    simp only [hexa, Set.image_insert_eq, Set.image_singleton, p1, p2, p3]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h0 := himg
  rw [himg] at h3
  have hpair : ∀ p q : Pt a b c col, ({p, q} : Set (Pt a b c col)).ncard ≤ 2 := fun p q =>
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have n1 : pt a b c col e ≠ pt a b c col (e * o) := fun h => by
    rw [← h, Set.insert_eq_of_mem (by simp)] at h3
    have := hpair (pt a b c col e) (pt a b c col (e * u * o)); omega
  have n2 : pt a b c col e ≠ pt a b c col (e * u * o) := fun h => by
    rw [← h, Set.insert_eq_of_mem (by simp)] at h3
    have := hpair (pt a b c col (e * o)) (pt a b c col e); omega
  have n3 : pt a b c col (e * o) ≠ pt a b c col (e * u * o) := fun h => by
    rw [← h, Set.pair_eq_singleton] at h3
    have := hpair (pt a b c col e) (pt a b c col (e * o)); omega
  exact ⟨o, u, hA, n1, n2, n3, h0⟩

/-- **Lifting a Hamilton cycle through a normal subgroup of odd order.** Let `G` be a finite group
generated by three involutions with `(ab)³ = 1`, and `N` a normal subgroup of odd order such that the
images of `a, b, c` in `G ⧸ N` are different. Let `w` be a Hamilton cycle of the
Cayley graph of `G ⧸ N`. The edges above `w` form disjoint cycles in the Cayley graph of `G`. If the
alternating hexagons that meet three of these cycles connect all of them, then `G` has a Hamilton
cycle. -/
theorem hamilton_lift [Fintype G] [DecidableEq G] (a b c : G) (ha : orderOf a = 2)
    (hb : orderOf b = 2) (hc : orderOf c = 2) (h3 : (a * b) ^ 3 = 1) (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)] (hodd : Odd (Nat.card N))
    (hab : (a : G ⧸ N) ≠ b) (hac : (a : G ⧸ N) ≠ c) (hbc : (b : G ⧸ N) ≠ c)
    {x : G ⧸ N} (w : (mulCayley ((QuotientGroup.mk' N) '' {a, b, c})).Walk x x)
    (hw : w.IsHamiltonianCycle)
    (hconn : ∀ R : Setoid G, (∀ g h, (lifted {a, b, c} N w).Adj g h → R g h) →
      (∀ g, Alternates (lifted {a, b, c} N w) a b g →
        ((lifted {a, b, c} N w).connectedComponentMk '' hexagon a b g).ncard = 3 →
        ∀ h ∈ hexagon a b g, R g h) → ∀ g h, R g h) :
    ∃ g, ∃ p : (mulCayley ({a, b, c} : Set G)).Walk g g, p.IsHamiltonianCycle := by
  classical
  have I : Invs a b c := PathTheorem.invs_of_order ha hb hc (fun h => hab (by rw [h]))
    (fun h => hac (by rw [h])) (fun h => hbc (by rw [h]))
  have hbr := PathTheorem.braid_of_pow I h3
  obtain ⟨col, hv, hinv, hL, htr⟩ := exists_colouring I N hab hac hbc w hw
  rw [hL] at hconn
  obtain ⟨col', hv', -, hreach⟩ := exists_connected I hv N hinv htr hbr hodd fun R hR p q => by
    induction p using ConnectedComponent.ind with | _ g => ?_
    induction q using ConnectedComponent.ind with | _ h => ?_
    refine hconn (R.comap (pt a b c col)) (fun g h hgh => ?_) (fun e he h3 h hh => ?_) g h
    · rw [Setoid.comap_rel, pt_eq.2 hgh.reachable]
    obtain ⟨o, u, hA, n1, n2, n3, himg⟩ := alternating I hbr hv he h3
    obtain ⟨r1, r2⟩ := hR o u e hA n1 n2 n3
    have hp : pt a b c col h ∈ pt a b c col '' hexagon a b e := Set.mem_image_of_mem _ hh
    rw [himg] at hp
    rw [Setoid.comap_rel]
    rcases hp with hp | hp | hp
    · rw [hp]
    · rw [hp]; exact r1
    · rw [hp]; exact r2
  exact I.hamiltonian hv' (hreach 1)

end NormalLift
