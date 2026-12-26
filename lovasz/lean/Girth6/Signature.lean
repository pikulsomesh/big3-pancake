import Girth6.Graph
import Girth6.TwoHex

/-! Signatures: how many 6-cycles run through the three edges at a vertex. Graphs with signature
(0,1,1) have one hexagon at each vertex, graphs with signature (1,1,2) have two. -/

open Finset SimpleGraph

namespace Girth6

variable {V : Type*}

/-- The 6-cycles of a graph, as sets of edges. -/
def hexagons (X : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {E | ∃ v, ∃ w : X.Walk v v, w.IsCycle ∧ w.length = 6 ∧ E = {e | e ∈ w.edges}}

/-- The number of 6-cycles through an edge. -/
noncomputable def eps (X : SimpleGraph V) (e : Sym2 V) : ℕ := {E ∈ hexagons X | e ∈ E}.ncard

/-- At every vertex the three edges lie on `a`, `b` and `c` 6-cycles, in some order. -/
def HasSignature (X : SimpleGraph V) (a b c : ℕ) : Prop :=
  ∀ v, ∃ x y z, X.neighborSet v = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    eps X s(v, x) = a ∧ eps X s(v, y) = b ∧ eps X s(v, z) = c

/-- `p` lists the vertices of the 6-cycle `E` in cyclic order. -/
structure Par (X : SimpleGraph V) (E : Set (Sym2 V)) (p : Fin 6 → V) : Prop where
  inj : Function.Injective p
  adj : ∀ i, X.Adj (p i) (p (i + 1))
  mem : ∀ e, e ∈ E ↔ ∃ i, e = s(p i, p (i + 1))

variable {X : SimpleGraph V}

lemma exists_par {E : Set (Sym2 V)} (hE : E ∈ hexagons X) : ∃ p, Par X E p := by
  obtain ⟨v, w, hw, hl, rfl⟩ := hE
  have hsucc : ∀ i : Fin 6, w.getVert (i + 1 : Fin 6).val = w.getVert (i.val + 1) := by
    intro i
    have e0 : w.getVert 6 = w.getVert 0 := by rw [← hl, Walk.getVert_length, Walk.getVert_zero]
    fin_cases i
    exacts [rfl, rfl, rfl, rfl, rfl, e0.symm]
  refine ⟨fun i => w.getVert i.val, ?_, ?_, ?_⟩
  · intro i i' hi
    apply Fin.ext
    exact hw.getVert_injOn' (by have := i.2; simp only [Set.mem_setOf_eq]; omega)
      (by have := i'.2; simp only [Set.mem_setOf_eq]; omega) hi
  · intro i
    show X.Adj (w.getVert i.val) (w.getVert (i + 1 : Fin 6).val)
    rw [hsucc]
    exact w.adj_getVert_succ (by rw [hl]; exact i.2)
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      change s(x, y) ∈ w.edges ↔ _
      rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff, hl]
      constructor
      · rintro ⟨i, h1, h2⟩
        exact ⟨⟨i, h2⟩, by rw [hsucc]; exact h1.symm⟩
      · rintro ⟨i, h1⟩
        exact ⟨i.val, by rw [hsucc] at h1; exact h1.symm, i.2⟩

namespace Par

variable {E : Set (Sym2 V)} {p : Fin 6 → V}

lemma mem_iff (P : Par X E p) (i : Fin 6) (y : V) :
    s(p i, y) ∈ E ↔ y = p (i + 1) ∨ y = p (i - 1) := by
  rw [P.mem]
  constructor
  · rintro ⟨j, hj⟩
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [P.inj h1]; exact Or.inl h2
    · right; rw [h2, P.inj h1]; congr 1
      have k : ∀ j : Fin 6, j = j + 1 - 1 := by decide
      exact k j
  · rintro (rfl | rfl)
    · exact ⟨i, rfl⟩
    · refine ⟨i - 1, ?_⟩
      have : i - 1 + 1 = i := by revert i; decide
      rw [this]; exact Sym2.eq_swap

lemma exists_index (P : Par X E p) {v y : V} (h : s(v, y) ∈ E) : ∃ i, p i = v := by
  obtain ⟨j, hj⟩ := (P.mem _).1 h
  rw [Sym2.eq_iff] at hj
  rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [⟨_, h1.symm⟩, ⟨_, h1.symm⟩]

lemma ne_pm (P : Par X E p) (i : Fin 6) : p (i + 1) ≠ p (i - 1) := fun h => by
  have k : ∀ i : Fin 6, i + 1 ≠ i - 1 := by decide
  exact k i (P.inj h)

lemma adj' (P : Par X E p) {v y : V} (h : s(v, y) ∈ E) : X.Adj v y := by
  obtain ⟨j, hj⟩ := (P.mem _).1 h
  have := P.adj j
  rw [← mem_edgeSet, ← hj] at this
  exact this

lemma shift (P : Par X E p) (d : Fin 6) : Par X E fun i => p (i + d) := by
  have k : ∀ i d : Fin 6, i + 1 + d = i + d + 1 := by decide
  refine ⟨fun i j h => ?_, fun i => ?_, fun e => ?_⟩
  · exact add_right_cancel (P.inj h)
  · show X.Adj (p (i + d)) (p (i + 1 + d))
    rw [k]; exact P.adj _
  · rw [P.mem]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i - d, ?_⟩
      have k1 : i - d + d = i := by simp
      have k2 : i - d + 1 + d = i + 1 := by rw [k, k1]
      show _ = s(p (i - d + d), p (i - d + 1 + d))
      rw [k1, k2]
    · rintro ⟨i, rfl⟩
      exact ⟨i + d, by show s(p (i + d), p (i + 1 + d)) = _; rw [k]⟩

end Par

/-- An automorphism maps 6-cycles to 6-cycles. -/
lemma image_mem (φ : X ≃g X) {E : Set (Sym2 V)} (hE : E ∈ hexagons X) :
    Sym2.map φ '' E ∈ hexagons X := by
  obtain ⟨v, w, hw, hl, rfl⟩ := hE
  refine ⟨φ v, w.map φ.toHom, hw.map φ.injective, by rw [Walk.length_map, hl], ?_⟩
  ext e
  rw [Walk.edges_map]
  simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
  exact Iff.rfl

variable [Finite V]

lemma eps_pos {e : Sym2 V} : eps X e ≠ 0 ↔ ∃ E ∈ hexagons X, e ∈ E := by
  unfold eps
  rw [Ne, Set.ncard_eq_zero (Set.toFinite _), ← Ne, ← Set.nonempty_iff_ne_empty]
  rfl

lemma eps_one {e : Sym2 V} (h : eps X e = 1) {E E' : Set (Sym2 V)} (hE : E ∈ hexagons X)
    (hE' : E' ∈ hexagons X) (he : e ∈ E) (he' : e ∈ E') : E = E' := by
  obtain ⟨E₀, h0⟩ := Set.ncard_eq_one.1 h
  have h1 : E ∈ ({E₀} : Set _) := h0 ▸ ⟨hE, he⟩
  have h2 : E' ∈ ({E₀} : Set _) := h0 ▸ ⟨hE', he'⟩
  exact h1.trans h2.symm

/-- Signature (0,1,1) means that every vertex lies on exactly one 6-cycle. -/
theorem HasSignature.oneHexagon (h : HasSignature X 0 1 1) : OneHexagon X := by
  classical
  intro v
  obtain ⟨x, y, z, hn, -, -, -, hx, hy, hz⟩ := h v
  -- every 6-cycle at `v` uses the edge to `y`
  have key : ∀ E ∈ hexagons X, (∃ u, s(v, u) ∈ E) → s(v, y) ∈ E := by
    rintro E hE ⟨u, hu⟩
    obtain ⟨p, P⟩ := exists_par hE
    obtain ⟨i, rfl⟩ := P.exists_index hu
    have hm : ∀ u, s(p i, u) ∈ E → u = y ∨ u = z := by
      intro u hu
      have h1 : u ∈ X.neighborSet (p i) := P.adj' hu
      rw [hn] at h1
      rcases h1 with rfl | h1 | h1
      · exact absurd hx (eps_pos.2 ⟨E, hE, hu⟩)
      · exact Or.inl h1
      · exact Or.inr h1
    have h1 := (P.mem_iff i _).2 (Or.inl rfl)
    have h2 := (P.mem_iff i _).2 (Or.inr rfl)
    rcases hm _ h1 with h3 | h3
    · rwa [h3] at h1
    · rcases hm _ h2 with h4 | h4
      · rwa [h4] at h2
      · exact absurd (h3.trans h4.symm) (P.ne_pm i)
  obtain ⟨E, hE, hyE⟩ := eps_pos.1 (show eps X s(v, y) ≠ 0 by rw [hy]; exact one_ne_zero)
  obtain ⟨v₀, w, hw, hl, rfl⟩ := hE
  have hv : v ∈ w.support := Walk.fst_mem_support_of_mem_edges _ hyE
  refine ⟨w.rotate v hv, hw.rotate hv, by rw [Walk.length_rotate, hl], fun w' hw' hl' e => ?_⟩
  rw [(Walk.rotate_edges _ _ hv).mem_iff]
  have h1 : {e | e ∈ w'.edges} ∈ hexagons X := ⟨v, w', hw', hl', rfl⟩
  have h2 : ∃ u, s(v, u) ∈ w'.edges :=
    ⟨w'.snd, (Walk.mem_edges_toSubgraph _).1 (Walk.toSubgraph_adj_snd w' hw'.not_nil)⟩
  have h3 := eps_one hy h1 ⟨v₀, w, hw, hl, rfl⟩ (key _ h1 h2) hyE
  exact Set.ext_iff.1 h3 e

/-- With signature (1,1,2), let `Z v` be the neighbour along the edge that lies on two 6-cycles.
Both 6-cycles at `v` use this edge. -/
lemma HasSignature.exists_Z (h : HasSignature X 1 1 2) : ∃ Z : V → V,
    (∀ v, eps X s(v, Z v) = 2) ∧ (∀ v w, X.Adj v w → w ≠ Z v → eps X s(v, w) = 1) ∧
    ∀ E ∈ hexagons X, ∀ v w, s(v, w) ∈ E → s(v, Z v) ∈ E := by
  choose x y z hn hxy hxz hyz hx hy hz using h
  refine ⟨z, hz, ?_, ?_⟩
  · intro v w hw hne
    have h1 : w ∈ X.neighborSet v := hw
    rw [hn] at h1
    rcases h1 with rfl | rfl | h1
    exacts [hx v, hy v, absurd h1 hne]
  · intro E hE v w hw
    by_contra hcon
    -- a 6-cycle through `v` that avoids the edge to `z v` uses the two others
    have two : ∀ E ∈ hexagons X, (∃ w, s(v, w) ∈ E) → ∃ a b, a ≠ b ∧ s(v, a) ∈ E ∧ s(v, b) ∈ E ∧
        (a = x v ∨ a = y v ∨ a = z v) ∧ (b = x v ∨ b = y v ∨ b = z v) := by
      rintro E hE ⟨w, hw⟩
      obtain ⟨p, P⟩ := exists_par hE
      obtain ⟨i, rfl⟩ := P.exists_index hw
      have h1 := (P.mem_iff i _).2 (Or.inl rfl)
      have h2 := (P.mem_iff i _).2 (Or.inr rfl)
      have h3 : _ ∈ X.neighborSet (p i) := P.adj' h1
      have h4 : _ ∈ X.neighborSet (p i) := P.adj' h2
      rw [hn] at h3 h4
      exact ⟨_, _, P.ne_pm i, h1, h2, h3, h4⟩
    have hxyE : s(v, x v) ∈ E ∧ s(v, y v) ∈ E := by
      obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := two E hE ⟨w, hw⟩
      rcases ha' with rfl | rfl | rfl
      · rcases hb' with rfl | rfl | rfl
        exacts [absurd rfl hab, ⟨ha, hb⟩, absurd hb hcon]
      · rcases hb' with rfl | rfl | rfl
        exacts [⟨hb, ha⟩, absurd rfl hab, absurd hb hcon]
      · exact absurd ha hcon
    obtain ⟨E₁, hE₁, hz₁⟩ := eps_pos.1 (show eps X s(v, z v) ≠ 0 by rw [hz]; exact two_ne_zero)
    apply hcon
    have hE' : E₁ = E := by
      obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := two E₁ hE₁ ⟨_, hz₁⟩
      rcases ha' with rfl | rfl | rfl
      · exact eps_one (hx v) hE₁ hE ha hxyE.1
      · exact eps_one (hy v) hE₁ hE ha hxyE.2
      · rcases hb' with rfl | rfl | rfl
        · exact eps_one (hx v) hE₁ hE hb hxyE.1
        · exact eps_one (hy v) hE₁ hE hb hxyE.2
        · exact absurd rfl hab
    exact hE' ▸ hz₁

/-- Vertex-transitive graphs with signature (1,1,2) have two hexagons at each vertex. -/
theorem HasSignature.exists_two [Fintype V] (X : SimpleGraph V) [Fintype (hexagons X)]
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (h : HasSignature X 1 1 2) :
    ∃ (P : hexagons X → Fin 6 → V) (τ : hexagons X × Fin 6 → hexagons X × Fin 6),
      (∀ E, Par X E.1 (P E)) ∧ Two X (fun x => P x.1 x.2) τ := by
  classical
  obtain ⟨Z, hZ2, hZ1, hZE⟩ := h.exists_Z
  have hZadj : ∀ v, X.Adj v (Z v) := by
    intro v
    obtain ⟨E, hE, h1⟩ := eps_pos.1 (show eps X s(v, Z v) ≠ 0 by rw [hZ2]; exact two_ne_zero)
    obtain ⟨p, P⟩ := exists_par hE
    exact P.adj' h1
  have hZZ : ∀ v, Z (Z v) = v := by
    intro v
    by_contra hne
    have h1 := hZ1 (Z v) v (hZadj v).symm (Ne.symm hne)
    rw [Sym2.eq_swap, hZ2] at h1
    omega
  let H := hexagons X
  have hpar : ∀ E : H, ∃ p, Par X E.1 p ∧ Z (p 0) = p 1 := by
    intro E
    obtain ⟨p, P⟩ := exists_par E.2
    have h1 := hZE E.1 E.2 _ _ ((P.mem_iff 0 _).2 (Or.inl rfl))
    rcases (P.mem_iff 0 _).1 h1 with h2 | h2
    · exact ⟨p, P, h2⟩
    · refine ⟨_, P.shift 5, ?_⟩
      show Z (p (0 + 5)) = p (1 + 5)
      have h3 : Z (p 0) = p (0 + 5) := h2
      rw [← h3, hZZ]
      rfl
  choose P hP hP0 using hpar
  have hZP : ∀ E i, Z (P E i) = P E (ma i) := by
    intro E
    have st : ∀ i, Z (P E i) = P E (i + 1) ∨ Z (P E i) = P E (i - 1) := fun i =>
      ((hP E).mem_iff i _).1 (hZE E.1 E.2 _ _ (((hP E).mem_iff i _).2 (Or.inl rfl)))
    have inv : ∀ i j, Z (P E i) = P E j → Z (P E j) = P E i := fun i j h => by rw [← h, hZZ]
    have bad : ∀ i j k, Z (P E i) = P E j → Z (P E k) = P E j → i ≠ k → False := by
      intro i j k h1 h2 h3
      apply h3
      apply (hP E).inj
      rw [← inv _ _ h1, ← inv _ _ h2]
    have h0 : Z (P E 0) = P E 1 := hP0 E
    have h1 : Z (P E 1) = P E 0 := inv _ _ h0
    have h2 : Z (P E 2) = P E 3 := (st 2).resolve_right fun h => bad 2 1 0 h h0 (by decide)
    have h3 : Z (P E 3) = P E 2 := inv _ _ h2
    have h4 : Z (P E 4) = P E 5 := (st 4).resolve_right fun h => bad 4 3 2 h h2 (by decide)
    have h5 : Z (P E 5) = P E 4 := inv _ _ h4
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  let f : H × Fin 6 → V := fun x => P x.1 x.2
  have hfA : ∀ x, f (mA x) = Z (f x) := fun x => (hZP x.1 x.2).symm
  have hfi : ∀ x y : H × Fin 6, x.1 = y.1 → f x = f y → x = y := by
    rintro ⟨h, i⟩ ⟨h', i'⟩ rfl h2
    exact Prod.ext rfl ((hP h).inj h2)
  have hnbf : ∀ x y, nb x y ↔ x.1 = y.1 ∧ s(f x, f y) ∈ x.1.1 := by
    rintro ⟨h, i⟩ ⟨h', j⟩
    simp only [nb]
    refine and_congr_right fun h1 => ?_
    subst h1
    show _ ↔ s(P h i, P h j) ∈ h.1
    rw [(hP h).mem_iff, (hP h).inj.eq_iff, (hP h).inj.eq_iff]
    revert i j; decide
  have hmemZ : ∀ x : H × Fin 6, s(f x, Z (f x)) ∈ x.1.1 := fun x =>
    hZE _ x.1.2 _ _ (((hP x.1).mem_iff x.2 _).2 (Or.inl rfl))
  have hat : ∀ (E : H) v w, s(v, w) ∈ E.1 → ∃ i, f (E, i) = v := fun E v w h =>
    (hP E).exists_index h
  have hex2 : ∀ x, ∃ y, y ≠ x ∧ ∀ z, f x = f z ↔ z = x ∨ z = y := by
    intro x
    obtain ⟨E₁, E₂, h12, hset⟩ := Set.ncard_eq_two.1 (hZ2 (f x))
    have hin : ∀ y, f x = f y → y.1.1 = E₁ ∨ y.1.1 = E₂ := by
      intro y hy
      have : y.1.1 ∈ ({E₁, E₂} : Set _) := hset ▸ ⟨y.1.2, hy ▸ hmemZ y⟩
      simpa using this
    have hE : ∀ E ∈ ({E₁, E₂} : Set (Set (Sym2 V))), ∃ y, f x = f y ∧ y.1.1 = E := by
      intro E hE
      rw [← hset] at hE
      obtain ⟨i, hi⟩ := hat ⟨E, hE.1⟩ _ _ hE.2
      exact ⟨_, hi.symm, rfl⟩
    have fin : ∀ E E', E ≠ E' → (∀ y, f x = f y → y.1.1 = E ∨ y.1.1 = E') → x.1.1 = E →
        (∃ y, f x = f y ∧ y.1.1 = E') → ∃ y, y ≠ x ∧ ∀ z, f x = f z ↔ z = x ∨ z = y := by
      rintro E E' hne hin hxE ⟨y, hy, hyE⟩
      refine ⟨y, fun h => hne (by rw [← hxE, ← hyE, h]), fun z => ⟨fun hz => ?_, ?_⟩⟩
      · rcases hin z hz with h1 | h1
        · exact Or.inl (hfi _ _ (Subtype.ext (h1.trans hxE.symm)) hz.symm)
        · exact Or.inr (hfi _ _ (Subtype.ext (h1.trans hyE.symm)) (hz.symm.trans hy))
      · rintro (rfl | rfl)
        exacts [rfl, hy]
    rcases hin x rfl with h1 | h1
    · exact fin E₁ E₂ h12 hin h1 (hE _ (Or.inr rfl))
    · exact fin E₂ E₁ h12.symm (fun y hy => (hin y hy).symm) h1 (hE _ (Or.inl rfl))
  choose τ hτne hτ using hex2
  have hfτ : ∀ x, f (τ x) = f x := fun x => ((hτ x _).2 (Or.inr rfl)).symm
  refine ⟨P, τ, hP, ?_⟩
  show Two X f τ
  · refine ⟨hτ, hτne, ?_, ?_, ?_, ?_, fun h => (hP h).inj, ?_⟩
    · intro v
      obtain ⟨E, hE, h1⟩ := eps_pos.1 (show eps X s(v, Z v) ≠ 0 by rw [hZ2]; exact two_ne_zero)
      obtain ⟨i, hi⟩ := hat ⟨E, hE⟩ _ _ h1
      exact ⟨_, hi⟩
    · intro u v
      constructor
      · intro huv
        have h1 : eps X s(u, v) ≠ 0 := by
          by_cases hv : v = Z u
          · rw [hv, hZ2]; exact two_ne_zero
          · rw [hZ1 u v huv hv]; exact one_ne_zero
        obtain ⟨E, hE, h1⟩ := eps_pos.1 h1
        obtain ⟨i, hi⟩ := hat ⟨E, hE⟩ _ _ h1
        obtain ⟨j, hj⟩ := hat ⟨E, hE⟩ v u (by rw [Sym2.eq_swap]; exact h1)
        refine ⟨_, _, hi, hj, (hnbf _ _).2 ⟨rfl, ?_⟩⟩
        rw [hi, hj]; exact h1
      · rintro ⟨x, y, rfl, rfl, hxy⟩
        exact (hP x.1).adj' ((hnbf x y).1 hxy).2
    · intro x
      have h1 : f (mA x) = f (mA (τ x)) := by rw [hfA, hfA, hfτ]
      refine (((hτ _ _).1 h1).resolve_left fun h2 => hτne x ?_).symm
      rw [← mA_mA (τ x), h2, mA_mA]
    · intro x hx
      have h1 := ((hnbf _ _).1 hx).2
      rw [hfτ, hfτ] at h1
      have h2 : nb x (mB x) := (nb_iff _ _).2 (Or.inr rfl)
      have h3 := ((hnbf _ _).1 h2).2
      have h4 : f (mB x) ≠ Z (f x) := by
        rw [← hfA]
        exact fun h => mA_ne_mB x (hfi _ _ rfl h.symm)
      have h5 := eps_one (hZ1 _ _ ((hP x.1).adj' h3) h4) (τ x).1.2 x.1.2 h1 h3
      exact hτne x (hfi _ _ (Subtype.ext h5) (hfτ x))
    · intro x y
      obtain ⟨φ, hφ⟩ := htrans (f x) (f y)
      let φE : H → H := fun E => ⟨Sym2.map φ '' E.1, image_mem φ E.2⟩
      have hinjS : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
      have hφE : Function.Injective φE := fun E E' h =>
        Subtype.ext (hinjS.image_injective (congrArg Subtype.val h))
      have hl : ∀ x : H × Fin 6, ∃ i, f (φE x.1, i) = φ (f x) := fun x =>
        hat _ _ (φ (Z (f x))) ⟨_, hmemZ x, rfl⟩
      choose j hj using hl
      let ψ : H × Fin 6 → H × Fin 6 := fun x => (φE x.1, j x)
      have hψf : ∀ x, f (ψ x) = φ (f x) := hj
      have hψ : Function.Injective ψ := by
        intro a b hab
        refine hfi _ _ (hφE (congrArg Prod.fst hab)) (φ.injective ?_)
        rw [← hψf, ← hψf, hab]
      refine ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.1 hψ), ?_, ?_, ?_⟩
      · intro a
        show τ (ψ a) = ψ (τ a)
        have h1 : f (ψ a) = f (ψ (τ a)) := by rw [hψf, hψf, hfτ]
        exact (((hτ _ _).1 h1).resolve_left fun h2 => hτne a (hψ h2)).symm
      · intro a b
        show nb a b ↔ nb (ψ a) (ψ b)
        rw [hnbf, hnbf, hψf, hψf]
        refine and_congr hφE.eq_iff.symm ?_
        exact (hinjS.mem_set_image (s := a.1.1) (a := s(f a, f b))).symm
      · show ψ x = y ∨ ψ x = τ y
        exact (hτ y _).1 (by rw [hψf, hφ])

/-- Connected vertex-transitive graphs with signature (1,1,2) have a Hamilton path. -/
theorem hamilton_path_of_signature_one_one_two [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (h : HasSignature X 1 1 2) :
    ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian := by
  classical
  haveI : Fintype (hexagons X) := Fintype.ofFinite _
  obtain ⟨P, τ, -, T⟩ := h.exists_two X htrans
  exact T.path hconn

end Girth6
