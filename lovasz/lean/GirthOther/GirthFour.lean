import Mathlib.Combinatorics.SimpleGraph.Girth
import GirthOther.Square
import GirthOther.Ladder

/-! Every connected cubic vertex-transitive graph of girth 4 has a Hamilton cycle. The published
classification is not needed: the exceptions are found by hand. -/

open SimpleGraph

namespace GirthOther

variable {V : Type*} {X : SimpleGraph V}

lemma image_mem {k : ℕ} (φ : X ≃g X) {E : Set (Sym2 V)} (hE : E ∈ kCycles X k) :
    Sym2.map φ '' E ∈ kCycles X k := by
  obtain ⟨v, w, hw, hl, rfl⟩ := hE
  refine ⟨φ v, w.map φ.toHom, hw.map φ.injective, by rw [Walk.length_map, hl], ?_⟩
  ext e
  rw [Walk.edges_map]
  simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
  exact Iff.rfl

/-- Two 4-cycles at `v`: a vertex with the same neighbours as another one, or a rung at `v`. -/
lemma two_squares [Finite V] (hcub : ∀ v, (X.neighborSet v).ncard = 3) {v : V}
    {E E' : Set (Sym2 V)} {p p' : Fin 4 → V} (P : Par X E p) (P' : Par X E' p') (h0 : p 0 = v)
    (h0' : p' 0 = v) (hne : E ≠ E') : (∃ x y, Twin X x y) ∨ ∃ x, Rung X v x := by
  have a0 : X.Adj v (p 1) := h0 ▸ P.adj 0
  have a1 : X.Adj (p 1) (p 2) := P.adj 1
  have a2 : X.Adj (p 2) (p 3) := P.adj 2
  have a3 : X.Adj (p 3) v := h0 ▸ P.adj 3
  have b0 : X.Adj v (p' 1) := h0' ▸ P'.adj 0
  have b1 : X.Adj (p' 1) (p' 2) := P'.adj 1
  have b2 : X.Adj (p' 2) (p' 3) := P'.adj 2
  have b3 : X.Adj (p' 3) v := h0' ▸ P'.adj 3
  have n1 : p 1 ≠ p 3 := P.inj.ne (by decide)
  have n1' : p' 1 ≠ p' 3 := P'.inj.ne (by decide)
  have n2 : p 2 ≠ v := h0 ▸ P.inj.ne (by decide)
  have n2' : p' 2 ≠ v := h0' ▸ P'.inj.ne (by decide)
  have mE : ∀ e, e ∈ E ↔ e = s(v, p 1) ∨ e = s(p 1, p 2) ∨ e = s(p 2, p 3) ∨ e = s(p 3, v) := by
    intro e; rw [P.mem, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ,
      Fin.exists_fin_one, ← h0]; rfl
  have mE' : ∀ e, e ∈ E' ↔ e = s(v, p' 1) ∨ e = s(p' 1, p' 2) ∨ e = s(p' 2, p' 3) ∨
      e = s(p' 3, v) := by
    intro e; rw [P'.mem, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ,
      Fin.exists_fin_one, ← h0']; rfl
  generalize p 1 = x at *
  generalize p 2 = u at *
  generalize p 3 = y at *
  generalize p' 1 = x' at *
  generalize p' 2 = u' at *
  generalize p' 3 = y' at *
  have hsame : u' = u → ¬ ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) := by
    rintro rfl h
    apply hne; ext e; rw [mE, mE']
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Sym2.eq_swap (a := x') (b := u'), Sym2.eq_swap (a := u') (b := y'),
        Sym2.eq_swap (a := y') (b := v), Sym2.eq_swap (a := v) (b := x')]; tauto
  -- a rung from two 4-cycles that share one edge at `v`
  have mk : ∀ {r s t q q' : V}, X.Adj v r → X.Adj v s → X.Adj v t → r ≠ s → r ≠ t → s ≠ t →
      q ≠ v → q' ≠ v → X.Adj q r → X.Adj q s → X.Adj q' r → X.Adj q' t → ∃ x, Rung X v x := by
    intro r s t q q' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    refine ⟨r, h1, fun z hz hne => ?_⟩
    rcases (nb_iff hcub h1 h2 h3 h4 h5 h6 z).1 hz with rfl | rfl | rfl
    exacts [absurd rfl hne, ⟨q, h7, h9, h10⟩, ⟨q', h8, h11, h12⟩]
  have tw : ∀ {q : V}, q ≠ v → q ≠ u → X.Adj q x → X.Adj q y → ∃ x y, Twin X x y := by
    intro q h1 h2 h3 h4
    refine ⟨x, y, n1, fun t => ?_⟩
    rw [nb_iff hcub a0.symm a1 h3.symm n2.symm h1.symm h2.symm,
      nb_iff hcub a3 a2.symm h4.symm n2.symm h1.symm h2.symm]
  by_cases e1 : x' = x
  · subst e1
    by_cases e2 : y' = y
    · subst e2; exact Or.inl (tw n2' (fun h => hsame h (by simp)) b1.symm b2)
    · exact Or.inr (mk a0 a3.symm b3.symm n1 n1' (Ne.symm e2) n2 n2' a1.symm a2 b1.symm b2)
  by_cases e2 : x' = y
  · subst e2
    by_cases e3 : y' = x
    · subst e3; exact Or.inl (tw n2' (fun h => hsame h (by simp)) b2 b1.symm)
    · exact Or.inr (mk a3.symm a0 b3.symm n1.symm n1' (Ne.symm e3) n2 n2' a2 a1.symm b1.symm b2)
  -- now `x'` is the third neighbour
  rcases (nb_iff hcub a0 a3.symm b0 n1 (Ne.symm e1) (Ne.symm e2) y').1 b3.symm with rfl | rfl | rfl
  · exact Or.inr (mk a0 a3.symm b0 n1 (Ne.symm e1) (Ne.symm e2) n2 n2' a1.symm a2 b2 b1.symm)
  · exact Or.inr (mk a3.symm a0 b0 n1.symm (Ne.symm e2) (Ne.symm e1) n2 n2' a2 a1.symm b2 b1.symm)
  · exact absurd rfl n1'

/-- A triangle is a cycle of length 3. -/
lemma no_triangle (hg : X.girth = 4) (u v w : V) (h1 : X.Adj u v) (h2 : X.Adj v w) :
    ¬ X.Adj u w := by
  intro h3
  have hc : (Walk.cons h1 (Walk.cons h2 (Walk.cons h3.symm Walk.nil))).IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    have := h1.ne; have := h2.ne; have := h3.ne
    refine ⟨?_, by simp, ?_⟩
    · simp [Sym2.eq_iff]; tauto
    · simp; tauto
  have := hc.girth_le_length
  simp [hg] at this

variable [Fintype V] [DecidableEq V]

/-- **Girth 4.** Every connected cubic vertex-transitive graph of girth 4 has a Hamilton cycle. -/
theorem hamiltonian_of_girth_four (hX : X.Connected) (hcub : ∀ v, (X.neighborSet v).ncard = 3)
    (htr : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hg : X.girth = 4) : X.IsHamiltonian := by
  have hE : ∀ v, ∃ E ∈ kCycles X 4, ∃ p, Par X E p ∧ p 0 = v := by
    intro v
    obtain ⟨a, w, hw, hl⟩ := exists_girth_eq_length.2 (show ¬ X.IsAcyclic from fun h => by
      rw [girth_eq_zero.2 h] at hg; omega)
    obtain ⟨φ, hφ⟩ := htr a v
    have hm : Sym2.map φ '' {e | e ∈ w.edges} ∈ kCycles X 4 :=
      image_mem φ ⟨a, w, hw, by rw [← hl, hg], rfl⟩
    obtain ⟨p, P⟩ := exists_par hm
    have ha : ∃ u, s(a, u) ∈ w.edges := by
      cases w with
      | nil => exact absurd rfl hw.ne_nil
      | cons h q => exact ⟨_, by rw [Walk.edges_cons]; exact List.mem_cons_self⟩
    obtain ⟨u, hu⟩ := ha
    obtain ⟨i, hi⟩ := P.exists_index (v := v) (y := φ u) ⟨s(a, u), hu, by
      rw [Sym2.map_mk]; exact congrArg (fun t => s(t, φ u)) hφ⟩
    exact ⟨_, hm, _, P.shift i, by simpa using hi⟩
  by_cases h1 : OneCycle X 4
  · exact hamiltonian_of_one_square hcub h1 hX
  -- some vertex is on two 4-cycles
  have h2 : ∃ v, (∃ x y, Twin X x y) ∨ ∃ x, Rung X v x := by
    unfold OneCycle at h1; push Not at h1
    obtain ⟨v, hv⟩ := h1
    obtain ⟨E, hE1, p, P, h0⟩ := hE v
    have hEv : ∃ u, s(v, u) ∈ E := ⟨p 1, by rw [P.mem]; exact ⟨0, by rw [h0]; rfl⟩⟩
    by_contra hcon
    refine hv ⟨E, ⟨hE1, hEv⟩, ?_⟩
    rintro E' ⟨hE', u', hu'⟩
    by_contra hne
    obtain ⟨p', P'⟩ := exists_par hE'
    obtain ⟨i, hi⟩ := P'.exists_index hu'
    exact hcon ⟨v, two_squares hcub P (P'.shift i) h0 (by simpa using hi) (Ne.symm hne)⟩
  have adj : ∀ (φ : X ≃g X) u v, X.Adj (φ u) (φ v) ↔ X.Adj u v := fun φ u v => φ.map_adj_iff
  have hRtr : ∀ (φ : X ≃g X) v x, Rung X v x → Rung X (φ v) (φ x) := by
    rintro φ v x ⟨h1, h2⟩
    refine ⟨(adj φ _ _).2 h1, fun y hy hne => ?_⟩
    obtain ⟨y, rfl⟩ := φ.surjective y
    obtain ⟨u, u1, u2, u3⟩ := h2 y ((adj φ _ _).1 hy) fun e => hne (e ▸ rfl)
    exact ⟨φ u, φ.injective.ne u1, (adj φ _ _).2 u2, (adj φ _ _).2 u3⟩
  by_cases ht : ∃ x y, Twin X x y
  · obtain ⟨x, y, hxy, h⟩ := ht
    refine hamiltonian_of_twins hX hcub fun v => ?_
    obtain ⟨φ, rfl⟩ := htr x v
    refine ⟨φ y, φ.injective.ne hxy, fun t => ?_⟩
    obtain ⟨t, rfl⟩ := φ.surjective t
    rw [adj, adj, h]
  have hnt : ∀ x y, ¬ Twin X x y := fun x y h => ht ⟨x, y, h⟩
  obtain ⟨v, hv⟩ := h2
  obtain ⟨x, hx⟩ := hv.resolve_left ht
  have hR : ∀ v, ∃ x, Rung X v x := fun u => by
    obtain ⟨φ, rfl⟩ := htr v u; exact ⟨_, hRtr φ _ _ hx⟩
  by_cases hun : ∀ v x y, Rung X v x → Rung X v y → x = y
  · exact hamiltonian_of_rungs hX hcub hnt fun v => by
      obtain ⟨x, hx⟩ := hR v; exact ⟨x, hx, fun y hy => hun _ _ _ hy hx⟩
  · push Not at hun
    obtain ⟨v, x, y, h1, h2, hxy⟩ := hun
    refine hamiltonian_of_cube hX hcub (no_triangle hg) hnt fun u r s hr hs hrs => ?_
    obtain ⟨φ, rfl⟩ := htr v u
    have k1 := hRtr φ _ _ h1; have k2 := hRtr φ _ _ h2
    obtain ⟨z, hz, n1, n2, N⟩ := third hcub k1.1 k2.1 (φ.injective.ne hxy)
    have sw : ∀ {a b}, (∃ u, u ≠ φ v ∧ X.Adj u a ∧ X.Adj u b) → ∃ u, u ≠ φ v ∧ X.Adj u b ∧ X.Adj u a :=
      fun ⟨u, h, h', h''⟩ => ⟨u, h, h'', h'⟩
    by_cases e1 : r = φ x
    · subst e1; exact k1.2 s hs hrs.symm
    by_cases e2 : s = φ x
    · subst e2; exact sw (k1.2 r hr hrs)
    by_cases e3 : r = φ y
    · subst e3; exact k2.2 s hs hrs.symm
    by_cases e4 : s = φ y
    · subst e4; exact sw (k2.2 r hr hrs)
    exact absurd ((((N r).1 hr).resolve_left e1).resolve_left e3 |>.trans
      (((N s).1 hs).resolve_left e2 |>.resolve_left e4).symm) hrs

end GirthOther
