import Girth6.Signature
import Girth6.Sign

/-! Theorem 3 of `GIRTH6.md`: Hamilton cycles in truncated triangulations. -/

open Finset SimpleGraph

namespace Girth6

variable {V : Type*}

/-- The hexagons of `X` can be oriented coherently: each hexagon `E` gets a cyclic list `p E` of its
vertices, and no two hexagons run through an edge in the same direction. If `X` is a truncated
triangulation and the hexagons are the truncated triangles, this says that the triangles can be
oriented coherently, that is, that the surface is orientable. -/
def Orientable (X : SimpleGraph V) : Prop :=
  ∃ p : hexagons X → Fin 6 → V, (∀ E, Par X E.1 (p E)) ∧
    ∀ E E', E ≠ E' → ∀ i j, ¬ (p E i = p E' j ∧ p E (i + 1) = p E' (j + 1))

/-- The same cycle in the other direction. -/
lemma Par.reverse {X : SimpleGraph V} {E : Set (Sym2 V)} {p : Fin 6 → V} (P : Par X E p) :
    Par X E fun i => p (1 - i) := by
  have k : ∀ i : Fin 6, 1 - (i + 1) + 1 = 1 - i := by decide
  have k2 : ∀ i : Fin 6, 1 - (1 - (i + 1)) = i + 1 := by decide
  refine ⟨fun i j h => ?_, fun i => ?_, fun e => ?_⟩
  · have k3 : ∀ i j : Fin 6, 1 - i = 1 - j → i = j := by decide
    exact k3 _ _ (P.inj h)
  · have := P.adj (1 - (i + 1))
    rw [k] at this
    exact this.symm
  · rw [P.mem]
    constructor
    · rintro ⟨i, rfl⟩
      have k3 : ∀ i : Fin 6, 1 - (0 - i) = i + 1 ∧ 1 - (0 - i + 1) = i := by decide
      refine ⟨0 - i, ?_⟩
      show _ = s(p (1 - (0 - i)), p (1 - (0 - i + 1)))
      rw [(k3 i).1, (k3 i).2]; exact Sym2.eq_swap
    · rintro ⟨i, rfl⟩
      refine ⟨1 - (i + 1), ?_⟩
      show s(p (1 - i), p (1 - (i + 1))) = _
      rw [k]; exact Sym2.eq_swap

/-- A proper two-colouring of the copies orients the hexagons. -/
lemma orientable_of_col {X : SimpleGraph V} {P : hexagons X → Fin 6 → V}
    {τ : hexagons X × Fin 6 → hexagons X × Fin 6} (hP : ∀ E, Par X E.1 (P E))
    (T : Two X (fun x => P x.1 x.2) τ) (col : hexagons X × Fin 6 → Bool)
    (h1 : ∀ x, col (τ x) = !col x) (h2 : ∀ x y, nb x y → col y = !col x) : Orientable X := by
  classical
  -- run through the edges that lie on two hexagons from `true` to `false`
  let idx : hexagons X → Fin 6 → Fin 6 := fun E i => if col (E, 0) = true then i else 1 - i
  have i1 : ∀ E, col (E, 0) = true → ∀ i, idx E i = i := fun E h i => if_pos h
  have i2 : ∀ E, ¬ col (E, 0) = true → ∀ i, idx E i = 1 - i := fun E h i => if_neg h
  refine ⟨fun E i => P E (idx E i), fun E => ?_, ?_⟩
  · by_cases h : col (E, 0) = true
    · simpa only [i1 E h] using hP E
    · simpa only [i2 E h] using (hP E).reverse
  have hcol : ∀ E i, col (E, i) = (if i.val % 2 = 0 then col (E, 0) else !col (E, 0)) := by
    intro E
    have st : ∀ i, col (E, i + 1) = !col (E, i) := fun i => h2 _ _ ⟨rfl, Or.inl rfl⟩
    have c1 : col (E, 1) = !col (E, 0) := st 0
    have c2 : col (E, 2) = !col (E, 1) := st 1
    have c3 : col (E, 3) = !col (E, 2) := st 2
    have c4 : col (E, 4) = !col (E, 3) := st 3
    have c5 : col (E, 5) = !col (E, 4) := st 4
    intro i
    fin_cases i <;> simp [c1, c2, c3, c4, c5]
  have hnb : ∀ E i, nb (E, idx E i) (E, idx E (i + 1)) := by
    intro E i
    refine ⟨rfl, ?_⟩
    by_cases h : col (E, 0) = true
    · rw [i1 E h, i1 E h]; exact Or.inl rfl
    · simp only [i2 E h]
      have k : ∀ i : Fin 6, 1 - i = 1 - (i + 1) + 1 := by decide
      exact Or.inr (k i)
  have hdir : ∀ E i, idx E (i + 1) = ma (idx E i) → col (E, idx E i) = true := by
    intro E i hi
    have k1 : ∀ i : Fin 6, i + 1 = ma i → i.val % 2 = 0 := by decide
    have k2 : ∀ i : Fin 6, 1 - (i + 1) = ma (1 - i) → (1 - i).val % 2 ≠ 0 := by decide
    rw [hcol]
    by_cases h : col (E, 0) = true
    · rw [i1 E h, i1 E h] at hi
      rw [i1 E h, if_pos (k1 _ hi)]; exact h
    · rw [i2 E h, i2 E h] at hi
      rw [i2 E h, if_neg (k2 _ hi)]; simpa using h
  rintro E E' hne i j ⟨e1, e2⟩
  have t1 : (E', idx E' j) = τ (E, idx E i) :=
    ((T.fib (E, idx E i) (E', idx E' j)).1 e1).resolve_left fun h => hne (congrArg Prod.fst h).symm
  have t2 : (E', idx E' (j + 1)) = τ (E, idx E (i + 1)) :=
    ((T.fib (E, idx E (i + 1)) (E', idx E' (j + 1))).1 e2).resolve_left
      fun h => hne (congrArg Prod.fst h).symm
  -- the edge lies on two hexagons
  have h3 : (E, idx E (i + 1)) = mA (E, idx E i) := by
    refine ((nb_iff _ _).1 (hnb E i)).resolve_right fun h => T.hB (E, idx E i) ?_
    rw [← h, ← t1, ← t2]; exact hnb E' j
  have h4 : (E', idx E' (j + 1)) = mA (E', idx E' j) := by rw [t1, t2, h3, T.hA]
  have c1 := hdir E i (congrArg Prod.snd h3)
  have c2 := hdir E' j (congrArg Prod.snd h4)
  rw [t1, h1, c1] at c2
  exact absurd c2 (by decide)

/-- The two colours as truth values. -/
lemma exists_col {W : Type*} {Y : SimpleGraph W} (h : Y.IsBipartite) :
    ∃ col : W → Bool, ∀ x y, Y.Adj x y → col y = !col x := by
  obtain ⟨C⟩ := h
  refine ⟨fun x => decide (C x = 0), fun x y hxy => ?_⟩
  have h1 := C.valid hxy
  have k : ∀ a b : Fin 2, a ≠ b → decide (b = 0) = !decide (a = 0) := by decide
  exact k _ _ h1

/-- Theorem 3 of `GIRTH6.md`, surfaces that are not orientable: if the hexagons cannot be oriented
coherently, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_not_orientable [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (h : HasSignature X 1 1 2)
    (ho : ¬ Orientable X) : ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  classical
  haveI : Fintype (hexagons X) := Fintype.ofFinite _
  obtain ⟨P, τ, hP, T⟩ := h.exists_two X htrans
  refine T.cycle hconn fun hb => ho ?_
  obtain ⟨col, hcol⟩ := exists_col hb
  exact orientable_of_col hP T col (fun x => hcol _ _ (Or.inl rfl)) fun x y hxy =>
    hcol _ _ (Or.inr hxy)

/-- Theorem 3 of `GIRTH6.md`, number of triangles: if the number of hexagons is 2 modulo 4, there is
a Hamilton cycle. -/
theorem hamilton_cycle_of_card_hexagons [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (h : HasSignature X 1 1 2)
    (hn : (hexagons X).ncard % 4 = 2) : ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  classical
  haveI : Fintype (hexagons X) := Fintype.ofFinite _
  obtain ⟨P, τ, hP, T⟩ := h.exists_two X htrans
  by_cases hb : T.up.IsBipartite
  · obtain ⟨col, hcol⟩ := exists_col hb
    obtain ⟨c, hc⟩ := core_factor T.up (T.up_conn hconn) (T.good hconn) fun _ _ => Iff.rfl
    refine T.cycle_of hconn _ _ c (one_of_two _ _ (fun x hx => T.ne x ?_) col
      (fun x => hcol _ _ (Or.inl rfl)) (fun x y hxy => hcol _ _ (Or.inr hxy)) T.hA ?_ c hc)
    · refine Prod.ext hx.1.symm (T.inj x.1 ?_)
      have := T.f_tau x
      simp only [← hx.1] at this
      exact this
    · rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · exact T.cycle hconn hb

end Girth6
